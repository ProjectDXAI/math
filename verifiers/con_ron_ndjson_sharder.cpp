// con_ron_ndjson_sharder.cpp
// Standalone zero-dependency C++20 streaming DAG-cone sharder for `lean4export` (3.1.0)
// NDJSON exports (`Challenge.ndjson` + `Solution.ndjson`), designed to keep peak RAM
// below ~20 GB on 100 GB / 1.5B-Expr exports so `con-ron --verified --compare` stays
// strictly within its 2^30 Expr constructor arena on every shard.
//
// Build: g++ -std=c++20 -O3 con_ron_ndjson_sharder.cpp -o con_ron_ndjson_sharder
// Usage: ./con_ron_ndjson_sharder <challenge.ndjson> <solution.ndjson> <targets.json> <num_shards> <out_dir>

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

struct JNode {
    enum Kind : uint8_t { NUL, BOOL, INT, STR, ARR, OBJ } kind = NUL;
    bool bval = false;
    int64_t ival = 0;
    uint32_t str_off = 0, str_len = 0;
    uint32_t first = 0, count = 0; // children in arr_pool or obj_pool
};

struct JArena {
    std::vector<JNode> nodes;
    std::vector<uint32_t> arr_items;
    std::vector<std::pair<std::pair<uint32_t, uint32_t>, uint32_t>> obj_items; // ((k_off,k_len), val_idx)
    std::string chars;

    void clear() {
        nodes.clear();
        arr_items.clear();
        obj_items.clear();
        chars.clear();
    }

    std::string_view str_of(uint32_t off, uint32_t len) const {
        return std::string_view(chars.data() + off, len);
    }
    std::string_view str_of(const JNode& n) const {
        return str_of(n.str_off, n.str_len);
    }

    const JNode* find_key(const JNode& obj, std::string_view key) const {
        if (obj.kind != JNode::OBJ) return nullptr;
        for (uint32_t i = 0; i < obj.count; ++i) {
            const auto& kv = obj_items[obj.first + i];
            if (str_of(kv.first.first, kv.first.second) == key) {
                return &nodes[kv.second];
            }
        }
        return nullptr;
    }

    JNode* find_key_mut(JNode& obj, std::string_view key) {
        if (obj.kind != JNode::OBJ) return nullptr;
        for (uint32_t i = 0; i < obj.count; ++i) {
            const auto& kv = obj_items[obj.first + i];
            if (str_of(kv.first.first, kv.first.second) == key) {
                return &nodes[kv.second];
            }
        }
        return nullptr;
    }
};

struct JParser {
    std::string_view src;
    size_t pos = 0;
    JArena& A;

    void skip_ws() {
        while (pos < src.size() && (src[pos] == ' ' || src[pos] == '\t' || src[pos] == '\r' || src[pos] == '\n')) ++pos;
    }

    std::pair<uint32_t, uint32_t> parse_raw_str() {
        if (pos >= src.size() || src[pos] != '"') throw std::runtime_error("Expected '\"'");
        ++pos;
        uint32_t off = static_cast<uint32_t>(A.chars.size());
        while (pos < src.size()) {
            char c = src[pos++];
            if (c == '"') {
                return {off, static_cast<uint32_t>(A.chars.size()) - off};
            }
            if (c == '\\') {
                if (pos >= src.size()) throw std::runtime_error("Truncated escape");
                char e = src[pos++];
                switch (e) {
                    case '"': A.chars.push_back('"'); break;
                    case '\\': A.chars.push_back('\\'); break;
                    case '/': A.chars.push_back('/'); break;
                    case 'b': A.chars.push_back('\b'); break;
                    case 'f': A.chars.push_back('\f'); break;
                    case 'n': A.chars.push_back('\n'); break;
                    case 'r': A.chars.push_back('\r'); break;
                    case 't': A.chars.push_back('\t'); break;
                    case 'u': {
                        if (pos + 4 > src.size()) throw std::runtime_error("Bad \\u escape");
                        uint32_t cp = 0;
                        for (int k = 0; k < 4; ++k) {
                            char h = src[pos++];
                            cp <<= 4;
                            if (h >= '0' && h <= '9') cp |= (h - '0');
                            else if (h >= 'a' && h <= 'f') cp |= (h - 'a' + 10);
                            else if (h >= 'A' && h <= 'F') cp |= (h - 'A' + 10);
                        }
                        if (cp < 0x80) A.chars.push_back(static_cast<char>(cp));
                        else if (cp < 0x800) {
                            A.chars.push_back(static_cast<char>(0xC0 | (cp >> 6)));
                            A.chars.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
                        } else {
                            A.chars.push_back(static_cast<char>(0xE0 | (cp >> 12)));
                            A.chars.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
                            A.chars.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
                        }
                        break;
                    }
                    default: A.chars.push_back(e); break;
                }
            } else {
                A.chars.push_back(c);
            }
        }
        throw std::runtime_error("Unterminated string");
    }

    uint32_t parse_val() {
        skip_ws();
        if (pos >= src.size()) throw std::runtime_error("Unexpected EOF");
        char c = src[pos];
        if (c == '"') {
            auto [off, len] = parse_raw_str();
            uint32_t id = static_cast<uint32_t>(A.nodes.size());
            JNode n; n.kind = JNode::STR; n.str_off = off; n.str_len = len;
            A.nodes.push_back(n);
            return id;
        }
        if (c == '{') {
            ++pos; skip_ws();
            std::vector<std::pair<std::pair<uint32_t, uint32_t>, uint32_t>> tmp;
            if (pos < src.size() && src[pos] == '}') {
                ++pos;
            } else {
                while (true) {
                    skip_ws();
                    auto k = parse_raw_str();
                    skip_ws();
                    if (pos >= src.size() || src[pos] != ':') throw std::runtime_error("Expected ':'");
                    ++pos;
                    uint32_t v = parse_val();
                    tmp.push_back({k, v});
                    skip_ws();
                    if (pos < src.size() && src[pos] == ',') { ++pos; continue; }
                    if (pos < src.size() && src[pos] == '}') { ++pos; break; }
                    throw std::runtime_error("Expected ',' or '}'");
                }
            }
            uint32_t first = static_cast<uint32_t>(A.obj_items.size());
            for (const auto& kv : tmp) A.obj_items.push_back(kv);
            uint32_t id = static_cast<uint32_t>(A.nodes.size());
            JNode n; n.kind = JNode::OBJ; n.first = first; n.count = static_cast<uint32_t>(tmp.size());
            A.nodes.push_back(n);
            return id;
        }
        if (c == '[') {
            ++pos; skip_ws();
            std::vector<uint32_t> tmp;
            if (pos < src.size() && src[pos] == ']') {
                ++pos;
            } else {
                while (true) {
                    tmp.push_back(parse_val());
                    skip_ws();
                    if (pos < src.size() && src[pos] == ',') { ++pos; continue; }
                    if (pos < src.size() && src[pos] == ']') { ++pos; break; }
                    throw std::runtime_error("Expected ',' or ']'");
                }
            }
            uint32_t first = static_cast<uint32_t>(A.arr_items.size());
            for (uint32_t x : tmp) A.arr_items.push_back(x);
            uint32_t id = static_cast<uint32_t>(A.nodes.size());
            JNode n; n.kind = JNode::ARR; n.first = first; n.count = static_cast<uint32_t>(tmp.size());
            A.nodes.push_back(n);
            return id;
        }
        if (c == 't' && src.substr(pos, 4) == "true") {
            pos += 4;
            uint32_t id = static_cast<uint32_t>(A.nodes.size());
            JNode n; n.kind = JNode::BOOL; n.bval = true;
            A.nodes.push_back(n);
            return id;
        }
        if (c == 'f' && src.substr(pos, 5) == "false") {
            pos += 5;
            uint32_t id = static_cast<uint32_t>(A.nodes.size());
            JNode n; n.kind = JNode::BOOL; n.bval = false;
            A.nodes.push_back(n);
            return id;
        }
        if (c == 'n' && src.substr(pos, 4) == "null") {
            pos += 4;
            uint32_t id = static_cast<uint32_t>(A.nodes.size());
            JNode n; n.kind = JNode::NUL;
            A.nodes.push_back(n);
            return id;
        }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) {
            bool neg = false;
            if (c == '-') { neg = true; ++pos; }
            int64_t v = 0;
            while (pos < src.size() && std::isdigit(static_cast<unsigned char>(src[pos]))) {
                v = v * 10 + (src[pos++] - '0');
            }
            uint32_t id = static_cast<uint32_t>(A.nodes.size());
            JNode n; n.kind = JNode::INT; n.ival = neg ? -v : v;
            A.nodes.push_back(n);
            return id;
        }
        throw std::runtime_error("Invalid JSON token");
    }
};

void append_escaped_json_str(std::string& out, std::string_view sv) {
    out.push_back('"');
    for (unsigned char c : sv) {
        switch (c) {
            case '"': out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\b': out += "\\b"; break;
            case '\f': out += "\\f"; break;
            case '\n': out += "\\n"; break;
            case '\r': out += "\\r"; break;
            case '\t': out += "\\t"; break;
            default:
                if (c < 0x20) {
                    char buf[8];
                    std::snprintf(buf, sizeof(buf), "\\u%04x", c);
                    out += buf;
                } else {
                    out.push_back(static_cast<char>(c));
                }
        }
    }
    out.push_back('"');
}

void dump_json(const JArena& A, uint32_t idx, std::string& out) {
    const JNode& n = A.nodes[idx];
    switch (n.kind) {
        case JNode::NUL: out += "null"; break;
        case JNode::BOOL: out += (n.bval ? "true" : "false"); break;
        case JNode::INT: out += std::to_string(n.ival); break;
        case JNode::STR: append_escaped_json_str(out, A.str_of(n)); break;
        case JNode::ARR:
            out.push_back('[');
            for (uint32_t i = 0; i < n.count; ++i) {
                if (i) out.push_back(',');
                dump_json(A, A.arr_items[n.first + i], out);
            }
            out.push_back(']');
            break;
        case JNode::OBJ:
            out.push_back('{');
            for (uint32_t i = 0; i < n.count; ++i) {
                if (i) out.push_back(',');
                const auto& kv = A.obj_items[n.first + i];
                append_escaped_json_str(out, A.str_of(kv.first.first, kv.first.second));
                out.push_back(':');
                dump_json(A, kv.second, out);
            }
            out.push_back('}');
            break;
    }
}

// Compact memory-mapped / flat-vector DAG representation (~13 bytes per Expr node)
enum ExprTag : uint8_t {
    E_BVAR = 0, E_SORT = 1, E_CONST = 2, E_APP = 3, E_BIND = 4,
    E_LETE = 5, E_PROJ = 6, E_NAT = 7, E_STR = 8, E_MDATA = 9
};

struct LevelRec {
    uint8_t tag = 0; // 0=unused, 1=succ, 2=max/imax, 3=param
    uint32_t a = 0, b = 0;
};

struct DeclRec {
    uint8_t kind = 0; // 1=axiom, 2=quot, 3=thm/def/opaque, 4=inductive
    uint32_t in_off = 0, in_cnt = 0;
    uint32_t ie_off = 0, ie_cnt = 0;
    uint32_t def_off = 0, def_cnt = 0;
};

struct CompactExportIndex {
    std::string path;
    std::string meta_line;
    std::vector<uint32_t> in_pre;
    std::vector<uint32_t> in_off;
    std::vector<uint32_t> in_len;
    std::string in_pool;
    std::unordered_map<std::string, uint32_t> decl_name_to_nid;
    std::vector<int32_t> nid_to_decl;

    std::vector<LevelRec> levels;

    std::vector<uint8_t> ie_tag;
    std::vector<uint32_t> ie_aux;
    std::vector<uint32_t> ie_c0;
    std::vector<uint32_t> ie_c1;
    std::vector<uint32_t> const_us_pool;
    std::vector<std::pair<uint32_t, uint32_t>> lete_pool;

    std::vector<DeclRec> decls;
    std::vector<uint32_t> decl_in_pool;
    std::vector<uint32_t> decl_ie_pool;
    std::vector<uint32_t> decl_def_pool;
    std::vector<uint32_t> quot_decls;

    std::string reconstruct_name(uint32_t nid) const {
        if (nid == 0) return "";
        std::vector<uint32_t> chain;
        uint32_t cur = nid;
        while (cur != 0) {
            chain.push_back(cur);
            cur = in_pre[cur];
        }
        std::string out;
        for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
            if (!out.empty()) out.push_back('.');
            out.append(in_pool.data() + in_off[*it], in_len[*it]);
        }
        return out;
    }
};

CompactExportIndex build_index(const std::string& path) {
    CompactExportIndex idx;
    idx.path = path;
    idx.in_pre.push_back(0);
    idx.in_off.push_back(0);
    idx.in_len.push_back(0);
    idx.levels.push_back({});

    std::ifstream fh(path);
    if (!fh) throw std::runtime_error("Cannot open " + path);
    std::string line;
    JArena A;

    while (std::getline(fh, line)) {
        if (line.empty()) continue;
        A.clear();
        uint32_t root = JParser{line, 0, A}.parse_val();
        const JNode& obj = A.nodes[root];
        if (A.find_key(obj, "meta")) {
            idx.meta_line = line;
            continue;
        }
        if (const JNode* pin = A.find_key(obj, "in")) {
            uint32_t nid = static_cast<uint32_t>(pin->ival);
            if (nid >= idx.in_pre.size()) {
                idx.in_pre.resize(nid + 1, 0);
                idx.in_off.resize(nid + 1, 0);
                idx.in_len.resize(nid + 1, 0);
            }
            if (const JNode* pstr = A.find_key(obj, "str")) {
                idx.in_pre[nid] = static_cast<uint32_t>(A.find_key(*pstr, "pre")->ival);
                auto sv = A.str_of(*A.find_key(*pstr, "str"));
                idx.in_off[nid] = static_cast<uint32_t>(idx.in_pool.size());
                idx.in_len[nid] = static_cast<uint32_t>(sv.size());
                idx.in_pool.append(sv);
            } else if (const JNode* pnum = A.find_key(obj, "num")) {
                idx.in_pre[nid] = static_cast<uint32_t>(A.find_key(*pnum, "pre")->ival);
                std::string ns = std::to_string(A.find_key(*pnum, "i")->ival);
                idx.in_off[nid] = static_cast<uint32_t>(idx.in_pool.size());
                idx.in_len[nid] = static_cast<uint32_t>(ns.size());
                idx.in_pool.append(ns);
            }
        } else if (const JNode* pil = A.find_key(obj, "il")) {
            uint32_t lid = static_cast<uint32_t>(pil->ival);
            if (lid >= idx.levels.size()) idx.levels.resize(lid + 1);
            if (const JNode* ps = A.find_key(obj, "succ")) {
                idx.levels[lid] = {1, static_cast<uint32_t>(ps->ival), 0};
            } else if (const JNode* pm = A.find_key(obj, "max")) {
                idx.levels[lid] = {2, static_cast<uint32_t>(A.nodes[A.arr_items[pm->first]].ival),
                                      static_cast<uint32_t>(A.nodes[A.arr_items[pm->first + 1]].ival)};
            } else if (const JNode* pim = A.find_key(obj, "imax")) {
                idx.levels[lid] = {2, static_cast<uint32_t>(A.nodes[A.arr_items[pim->first]].ival),
                                      static_cast<uint32_t>(A.nodes[A.arr_items[pim->first + 1]].ival)};
            } else if (const JNode* pp = A.find_key(obj, "param")) {
                idx.levels[lid] = {3, static_cast<uint32_t>(pp->ival), 0};
            }
        } else if (const JNode* pie = A.find_key(obj, "ie")) {
            uint32_t eid = static_cast<uint32_t>(pie->ival);
            if (eid >= idx.ie_tag.size()) {
                idx.ie_tag.resize(eid + 1, E_BVAR);
                idx.ie_aux.resize(eid + 1, 0);
                idx.ie_c0.resize(eid + 1, 0);
                idx.ie_c1.resize(eid + 1, 0);
            }
            if (A.find_key(obj, "bvar")) {
                idx.ie_tag[eid] = E_BVAR;
            } else if (const JNode* ps = A.find_key(obj, "sort")) {
                idx.ie_tag[eid] = E_SORT;
                idx.ie_aux[eid] = static_cast<uint32_t>(ps->ival);
            } else if (const JNode* pc = A.find_key(obj, "const")) {
                idx.ie_tag[eid] = E_CONST;
                idx.ie_aux[eid] = static_cast<uint32_t>(A.find_key(*pc, "name")->ival);
                const JNode* pus = A.find_key(*pc, "us");
                idx.ie_c0[eid] = static_cast<uint32_t>(idx.const_us_pool.size());
                idx.ie_c1[eid] = pus->count;
                for (uint32_t i = 0; i < pus->count; ++i) {
                    idx.const_us_pool.push_back(static_cast<uint32_t>(A.nodes[A.arr_items[pus->first + i]].ival));
                }
            } else if (const JNode* pa = A.find_key(obj, "app")) {
                idx.ie_tag[eid] = E_APP;
                idx.ie_c0[eid] = static_cast<uint32_t>(A.find_key(*pa, "fn")->ival);
                idx.ie_c1[eid] = static_cast<uint32_t>(A.find_key(*pa, "arg")->ival);
            } else if (const JNode* pl = A.find_key(obj, "lam")) {
                idx.ie_tag[eid] = E_BIND;
                idx.ie_aux[eid] = static_cast<uint32_t>(A.find_key(*pl, "name")->ival);
                idx.ie_c0[eid] = static_cast<uint32_t>(A.find_key(*pl, "type")->ival);
                idx.ie_c1[eid] = static_cast<uint32_t>(A.find_key(*pl, "body")->ival);
            } else if (const JNode* pf = A.find_key(obj, "forallE")) {
                idx.ie_tag[eid] = E_BIND;
                idx.ie_aux[eid] = static_cast<uint32_t>(A.find_key(*pf, "name")->ival);
                idx.ie_c0[eid] = static_cast<uint32_t>(A.find_key(*pf, "type")->ival);
                idx.ie_c1[eid] = static_cast<uint32_t>(A.find_key(*pf, "body")->ival);
            } else if (const JNode* ple = A.find_key(obj, "letE")) {
                idx.ie_tag[eid] = E_LETE;
                idx.ie_aux[eid] = static_cast<uint32_t>(A.find_key(*ple, "name")->ival);
                idx.ie_c0[eid] = static_cast<uint32_t>(A.find_key(*ple, "type")->ival);
                idx.ie_c1[eid] = static_cast<uint32_t>(idx.lete_pool.size());
                idx.lete_pool.push_back({
                    static_cast<uint32_t>(A.find_key(*ple, "value")->ival),
                    static_cast<uint32_t>(A.find_key(*ple, "body")->ival)
                });
            } else if (const JNode* pp = A.find_key(obj, "proj")) {
                idx.ie_tag[eid] = E_PROJ;
                idx.ie_aux[eid] = static_cast<uint32_t>(A.find_key(*pp, "typeName")->ival);
                idx.ie_c0[eid] = static_cast<uint32_t>(A.find_key(*pp, "struct")->ival);
            } else if (A.find_key(obj, "natVal")) {
                idx.ie_tag[eid] = E_NAT;
            } else if (A.find_key(obj, "strVal")) {
                idx.ie_tag[eid] = E_STR;
            } else if (const JNode* pm = A.find_key(obj, "mdata")) {
                idx.ie_tag[eid] = E_MDATA;
                idx.ie_c0[eid] = static_cast<uint32_t>(A.find_key(*pm, "expr")->ival);
            }
        } else {
            uint32_t didx = static_cast<uint32_t>(idx.decls.size());
            DeclRec dr;
            dr.in_off = static_cast<uint32_t>(idx.decl_in_pool.size());
            dr.ie_off = static_cast<uint32_t>(idx.decl_ie_pool.size());
            dr.def_off = static_cast<uint32_t>(idx.decl_def_pool.size());
            auto add_in = [&](uint32_t x) { idx.decl_in_pool.push_back(x); };
            auto add_ie = [&](uint32_t x) { idx.decl_ie_pool.push_back(x); };
            auto add_def = [&](uint32_t x) { idx.decl_def_pool.push_back(x); };
            auto add_in_arr = [&](const JNode* arr) {
                if (!arr) return;
                for (uint32_t i = 0; i < arr->count; ++i)
                    add_in(static_cast<uint32_t>(A.nodes[A.arr_items[arr->first + i]].ival));
            };

            if (const JNode* b = A.find_key(obj, "axiom")) {
                dr.kind = 1;
                uint32_t nm = static_cast<uint32_t>(A.find_key(*b, "name")->ival);
                add_def(nm); add_in(nm);
                add_in_arr(A.find_key(*b, "levelParams"));
                add_ie(static_cast<uint32_t>(A.find_key(*b, "type")->ival));
            } else if (const JNode* b = A.find_key(obj, "quot")) {
                dr.kind = 2;
                idx.quot_decls.push_back(didx);
                uint32_t nm = static_cast<uint32_t>(A.find_key(*b, "name")->ival);
                add_def(nm); add_in(nm);
                add_in_arr(A.find_key(*b, "levelParams"));
                add_ie(static_cast<uint32_t>(A.find_key(*b, "type")->ival));
            } else if (const JNode* b = (A.find_key(obj, "thm") ? A.find_key(obj, "thm")
                                       : (A.find_key(obj, "def") ? A.find_key(obj, "def") : A.find_key(obj, "opaque")))) {
                dr.kind = 3;
                uint32_t nm = static_cast<uint32_t>(A.find_key(*b, "name")->ival);
                add_def(nm); add_in(nm);
                if (const JNode* pall = A.find_key(*b, "all")) {
                    for (uint32_t i = 0; i < pall->count; ++i) {
                        uint32_t sib = static_cast<uint32_t>(A.nodes[A.arr_items[pall->first + i]].ival);
                        add_in(sib);
                    }
                }
                add_in_arr(A.find_key(*b, "levelParams"));
                add_ie(static_cast<uint32_t>(A.find_key(*b, "type")->ival));
                add_ie(static_cast<uint32_t>(A.find_key(*b, "value")->ival));
            } else if (const JNode* ind = A.find_key(obj, "inductive")) {
                dr.kind = 4;
                const JNode* ts = A.find_key(*ind, "types");
                for (uint32_t i = 0; i < ts->count; ++i) {
                    const JNode& t = A.nodes[A.arr_items[ts->first + i]];
                    uint32_t nm = static_cast<uint32_t>(A.find_key(t, "name")->ival);
                    add_def(nm); add_in(nm);
                    add_in_arr(A.find_key(t, "all"));
                    add_in_arr(A.find_key(t, "ctors"));
                    add_in_arr(A.find_key(t, "levelParams"));
                    add_ie(static_cast<uint32_t>(A.find_key(t, "type")->ival));
                }
                const JNode* cs = A.find_key(*ind, "ctors");
                for (uint32_t i = 0; i < cs->count; ++i) {
                    const JNode& c = A.nodes[A.arr_items[cs->first + i]];
                    uint32_t nm = static_cast<uint32_t>(A.find_key(c, "name")->ival);
                    add_def(nm); add_in(nm);
                    add_in(static_cast<uint32_t>(A.find_key(c, "induct")->ival));
                    add_in_arr(A.find_key(c, "levelParams"));
                    add_ie(static_cast<uint32_t>(A.find_key(c, "type")->ival));
                }
                const JNode* rs = A.find_key(*ind, "recs");
                for (uint32_t i = 0; i < rs->count; ++i) {
                    const JNode& r = A.nodes[A.arr_items[rs->first + i]];
                    uint32_t nm = static_cast<uint32_t>(A.find_key(r, "name")->ival);
                    add_def(nm); add_in(nm);
                    add_in_arr(A.find_key(r, "all"));
                    add_in_arr(A.find_key(r, "levelParams"));
                    add_ie(static_cast<uint32_t>(A.find_key(r, "type")->ival));
                    const JNode* rls = A.find_key(r, "rules");
                    for (uint32_t j = 0; j < rls->count; ++j) {
                        const JNode& rl = A.nodes[A.arr_items[rls->first + j]];
                        add_in(static_cast<uint32_t>(A.find_key(rl, "ctor")->ival));
                        add_ie(static_cast<uint32_t>(A.find_key(rl, "rhs")->ival));
                    }
                }
            }
            dr.in_cnt = static_cast<uint32_t>(idx.decl_in_pool.size()) - dr.in_off;
            dr.ie_cnt = static_cast<uint32_t>(idx.decl_ie_pool.size()) - dr.ie_off;
            dr.def_cnt = static_cast<uint32_t>(idx.decl_def_pool.size()) - dr.def_off;
            idx.decls.push_back(dr);
        }
    }

    idx.nid_to_decl.assign(idx.in_pre.size(), -1);
    for (uint32_t d = 0; d < idx.decls.size(); ++d) {
        const auto& dr = idx.decls[d];
        for (uint32_t i = 0; i < dr.def_cnt; ++i) {
            uint32_t nid = idx.decl_def_pool[dr.def_off + i];
            idx.nid_to_decl[nid] = static_cast<int32_t>(d);
            idx.decl_name_to_nid[idx.reconstruct_name(nid)] = nid;
        }
    }
    return idx;
}

struct ConeMask {
    std::vector<uint8_t> act_in, act_il, act_ie, act_decl;
};

ConeMask compute_cone(const CompactExportIndex& idx, const std::vector<std::string>& seeds) {
    ConeMask M;
    M.act_in.assign(idx.in_pre.size(), 0);
    M.act_il.assign(idx.levels.size(), 0);
    M.act_ie.assign(idx.ie_tag.size(), 0);
    M.act_decl.assign(idx.decls.size(), 0);

    std::vector<uint32_t> q_in, q_il, q_ie, q_decl;
    auto push_in = [&](uint32_t x) { if (x > 0 && !M.act_in[x]) { M.act_in[x] = 1; q_in.push_back(x); } };
    auto push_il = [&](uint32_t x) { if (x > 0 && !M.act_il[x]) { M.act_il[x] = 1; q_il.push_back(x); } };
    auto push_ie = [&](uint32_t x) { if (!M.act_ie[x]) { M.act_ie[x] = 1; q_ie.push_back(x); } };
    auto push_decl_nid = [&](uint32_t nid) {
        if (nid < idx.nid_to_decl.size() && idx.nid_to_decl[nid] >= 0) {
            uint32_t d = static_cast<uint32_t>(idx.nid_to_decl[nid]);
            if (!M.act_decl[d]) { M.act_decl[d] = 1; q_decl.push_back(d); }
        }
    };
    auto push_prim = [&](const std::string& nm) {
        auto it = idx.decl_name_to_nid.find(nm);
        if (it != idx.decl_name_to_nid.end()) push_decl_nid(it->second);
    };

    for (const auto& s : seeds) {
        auto it = idx.decl_name_to_nid.find(s);
        if (it == idx.decl_name_to_nid.end()) throw std::runtime_error("Missing seed declaration: " + s);
        push_decl_nid(it->second);
    }

    while (!q_decl.empty() || !q_ie.empty() || !q_il.empty() || !q_in.empty()) {
        while (!q_decl.empty()) {
            uint32_t d = q_decl.back(); q_decl.pop_back();
            const auto& dr = idx.decls[d];
            if (dr.kind == 2) {
                for (uint32_t qd : idx.quot_decls) {
                    if (!M.act_decl[qd]) { M.act_decl[qd] = 1; q_decl.push_back(qd); }
                }
            }
            for (uint32_t i = 0; i < dr.in_cnt; ++i) {
                uint32_t nid = idx.decl_in_pool[dr.in_off + i];
                push_in(nid);
                push_decl_nid(nid); // handles mutual `all` sibling defs
            }
            for (uint32_t i = 0; i < dr.ie_cnt; ++i) {
                push_ie(idx.decl_ie_pool[dr.ie_off + i]);
            }
        }
        while (!q_ie.empty()) {
            uint32_t e = q_ie.back(); q_ie.pop_back();
            switch (idx.ie_tag[e]) {
                case E_BVAR: break;
                case E_SORT: push_il(idx.ie_aux[e]); break;
                case E_CONST: {
                    uint32_t nid = idx.ie_aux[e];
                    push_in(nid);
                    push_decl_nid(nid);
                    for (uint32_t i = 0; i < idx.ie_c1[e]; ++i)
                        push_il(idx.const_us_pool[idx.ie_c0[e] + i]);
                    break;
                }
                case E_APP: push_ie(idx.ie_c0[e]); push_ie(idx.ie_c1[e]); break;
                case E_BIND: push_in(idx.ie_aux[e]); push_ie(idx.ie_c0[e]); push_ie(idx.ie_c1[e]); break;
                case E_LETE: {
                    push_in(idx.ie_aux[e]);
                    push_ie(idx.ie_c0[e]);
                    auto vb = idx.lete_pool[idx.ie_c1[e]];
                    push_ie(vb.first); push_ie(vb.second);
                    break;
                }
                case E_PROJ: push_in(idx.ie_aux[e]); push_decl_nid(idx.ie_aux[e]); push_ie(idx.ie_c0[e]); break;
                case E_NAT: push_prim("Nat"); break;
                case E_STR: push_prim("String"); push_prim("Char"); push_prim("List"); push_prim("Nat"); break;
                case E_MDATA: push_ie(idx.ie_c0[e]); break;
            }
        }
        while (!q_il.empty()) {
            uint32_t l = q_il.back(); q_il.pop_back();
            const auto& lr = idx.levels[l];
            if (lr.tag == 1) push_il(lr.a);
            else if (lr.tag == 2) { push_il(lr.a); push_il(lr.b); }
            else if (lr.tag == 3) push_in(lr.a);
        }
        while (!q_in.empty()) {
            uint32_t n = q_in.back(); q_in.pop_back();
            push_in(idx.in_pre[n]);
        }
    }
    return M;
}

void stream_write_shard(
    const CompactExportIndex& idx,
    const ConeMask& M,
    const std::string& out_path,
    uint64_t& out_exprs,
    uint64_t& out_decls,
    std::vector<std::string>& out_axioms,
    std::vector<std::string>& out_decl_names
) {
    std::vector<uint32_t> map_in(M.act_in.size(), 0);
    std::vector<uint32_t> map_il(M.act_il.size(), 0);
    std::vector<uint32_t> map_ie(M.act_ie.size(), 0);
    uint32_t next_in = 1, next_il = 1, next_ie = 0;

    std::ifstream fh(idx.path);
    std::ofstream out(out_path);
    if (!out) throw std::runtime_error("Cannot write " + out_path);
    out << idx.meta_line << "\n";

    std::string line, buf;
    JArena A;
    uint32_t cur_decl = 0;
    out_decls = 0;

    auto remap_arr = [&](JNode* arr, const std::vector<uint32_t>& mp) {
        if (!arr) return;
        for (uint32_t i = 0; i < arr->count; ++i) {
            JNode& elem = A.nodes[A.arr_items[arr->first + i]];
            elem.ival = mp[static_cast<uint32_t>(elem.ival)];
        }
    };

    while (std::getline(fh, line)) {
        if (line.empty()) continue;
        A.clear();
        uint32_t root = JParser{line, 0, A}.parse_val();
        JNode& obj = A.nodes[root];
        if (A.find_key(obj, "meta")) continue;

        if (JNode* pin = A.find_key_mut(obj, "in")) {
            uint32_t nid = static_cast<uint32_t>(pin->ival);
            if (!M.act_in[nid]) continue;
            uint32_t nn = next_in++;
            map_in[nid] = nn;
            pin->ival = nn;
            if (JNode* pstr = A.find_key_mut(obj, "str")) {
                JNode* ppre = A.find_key_mut(*pstr, "pre");
                ppre->ival = map_in[static_cast<uint32_t>(ppre->ival)];
            } else if (JNode* pnum = A.find_key_mut(obj, "num")) {
                JNode* ppre = A.find_key_mut(*pnum, "pre");
                ppre->ival = map_in[static_cast<uint32_t>(ppre->ival)];
            }
            buf.clear(); dump_json(A, root, buf); out << buf << "\n";
        } else if (JNode* pil = A.find_key_mut(obj, "il")) {
            uint32_t lid = static_cast<uint32_t>(pil->ival);
            if (!M.act_il[lid]) continue;
            uint32_t nl = next_il++;
            map_il[lid] = nl;
            pil->ival = nl;
            if (JNode* ps = A.find_key_mut(obj, "succ")) ps->ival = map_il[static_cast<uint32_t>(ps->ival)];
            else if (JNode* pm = A.find_key_mut(obj, "max")) remap_arr(pm, map_il);
            else if (JNode* pim = A.find_key_mut(obj, "imax")) remap_arr(pim, map_il);
            else if (JNode* pp = A.find_key_mut(obj, "param")) pp->ival = map_in[static_cast<uint32_t>(pp->ival)];
            buf.clear(); dump_json(A, root, buf); out << buf << "\n";
        } else if (JNode* pie = A.find_key_mut(obj, "ie")) {
            uint32_t eid = static_cast<uint32_t>(pie->ival);
            if (!M.act_ie[eid]) continue;
            uint32_t ne = next_ie++;
            map_ie[eid] = ne;
            pie->ival = ne;
            if (JNode* ps = A.find_key_mut(obj, "sort")) ps->ival = map_il[static_cast<uint32_t>(ps->ival)];
            else if (JNode* pc = A.find_key_mut(obj, "const")) {
                JNode* pn = A.find_key_mut(*pc, "name");
                pn->ival = map_in[static_cast<uint32_t>(pn->ival)];
                remap_arr(A.find_key_mut(*pc, "us"), map_il);
            } else if (JNode* pa = A.find_key_mut(obj, "app")) {
                JNode* pfn = A.find_key_mut(*pa, "fn"); pfn->ival = map_ie[static_cast<uint32_t>(pfn->ival)];
                JNode* par = A.find_key_mut(*pa, "arg"); par->ival = map_ie[static_cast<uint32_t>(par->ival)];
            } else if (JNode* pl = (A.find_key_mut(obj, "lam") ? A.find_key_mut(obj, "lam") : A.find_key_mut(obj, "forallE"))) {
                JNode* pn = A.find_key_mut(*pl, "name"); pn->ival = map_in[static_cast<uint32_t>(pn->ival)];
                JNode* pt = A.find_key_mut(*pl, "type"); pt->ival = map_ie[static_cast<uint32_t>(pt->ival)];
                JNode* pb = A.find_key_mut(*pl, "body"); pb->ival = map_ie[static_cast<uint32_t>(pb->ival)];
            } else if (JNode* ple = A.find_key_mut(obj, "letE")) {
                JNode* pn = A.find_key_mut(*ple, "name"); pn->ival = map_in[static_cast<uint32_t>(pn->ival)];
                JNode* pt = A.find_key_mut(*ple, "type"); pt->ival = map_ie[static_cast<uint32_t>(pt->ival)];
                JNode* pv = A.find_key_mut(*ple, "value"); pv->ival = map_ie[static_cast<uint32_t>(pv->ival)];
                JNode* pb = A.find_key_mut(*ple, "body"); pb->ival = map_ie[static_cast<uint32_t>(pb->ival)];
            } else if (JNode* pp = A.find_key_mut(obj, "proj")) {
                JNode* ptn = A.find_key_mut(*pp, "typeName"); ptn->ival = map_in[static_cast<uint32_t>(ptn->ival)];
                JNode* ps2 = A.find_key_mut(*pp, "struct"); ps2->ival = map_ie[static_cast<uint32_t>(ps2->ival)];
            } else if (JNode* pm = A.find_key_mut(obj, "mdata")) {
                JNode* pe = A.find_key_mut(*pm, "expr"); pe->ival = map_ie[static_cast<uint32_t>(pe->ival)];
            }
            buf.clear(); dump_json(A, root, buf); out << buf << "\n";
        } else {
            uint32_t d = cur_decl++;
            if (!M.act_decl[d]) continue;
            ++out_decls;
            const auto& dr = idx.decls[d];
            for (uint32_t i = 0; i < dr.def_cnt; ++i)
                out_decl_names.push_back(idx.reconstruct_name(idx.decl_def_pool[dr.def_off + i]));

            if (JNode* b = A.find_key_mut(obj, "axiom")) {
                uint32_t old_nm = static_cast<uint32_t>(A.find_key(*b, "name")->ival);
                out_axioms.push_back(idx.reconstruct_name(old_nm));
                A.find_key_mut(*b, "name")->ival = map_in[old_nm];
                remap_arr(A.find_key_mut(*b, "levelParams"), map_in);
                JNode* pt = A.find_key_mut(*b, "type"); pt->ival = map_ie[static_cast<uint32_t>(pt->ival)];
            } else if (JNode* b = A.find_key_mut(obj, "quot")) {
                JNode* pn = A.find_key_mut(*b, "name"); pn->ival = map_in[static_cast<uint32_t>(pn->ival)];
                remap_arr(A.find_key_mut(*b, "levelParams"), map_in);
                JNode* pt = A.find_key_mut(*b, "type"); pt->ival = map_ie[static_cast<uint32_t>(pt->ival)];
            } else if (JNode* b = (A.find_key_mut(obj, "thm") ? A.find_key_mut(obj, "thm")
                                 : (A.find_key_mut(obj, "def") ? A.find_key_mut(obj, "def") : A.find_key_mut(obj, "opaque")))) {
                JNode* pn = A.find_key_mut(*b, "name"); pn->ival = map_in[static_cast<uint32_t>(pn->ival)];
                remap_arr(A.find_key_mut(*b, "all"), map_in);
                remap_arr(A.find_key_mut(*b, "levelParams"), map_in);
                JNode* pt = A.find_key_mut(*b, "type"); pt->ival = map_ie[static_cast<uint32_t>(pt->ival)];
                JNode* pv = A.find_key_mut(*b, "value"); pv->ival = map_ie[static_cast<uint32_t>(pv->ival)];
            } else if (JNode* ind = A.find_key_mut(obj, "inductive")) {
                JNode* ts = A.find_key_mut(*ind, "types");
                for (uint32_t i = 0; i < ts->count; ++i) {
                    JNode& t = A.nodes[A.arr_items[ts->first + i]];
                    JNode* pn = A.find_key_mut(t, "name"); pn->ival = map_in[static_cast<uint32_t>(pn->ival)];
                    remap_arr(A.find_key_mut(t, "all"), map_in);
                    remap_arr(A.find_key_mut(t, "ctors"), map_in);
                    remap_arr(A.find_key_mut(t, "levelParams"), map_in);
                    JNode* pt = A.find_key_mut(t, "type"); pt->ival = map_ie[static_cast<uint32_t>(pt->ival)];
                }
                JNode* cs = A.find_key_mut(*ind, "ctors");
                for (uint32_t i = 0; i < cs->count; ++i) {
                    JNode& c = A.nodes[A.arr_items[cs->first + i]];
                    JNode* pn = A.find_key_mut(c, "name"); pn->ival = map_in[static_cast<uint32_t>(pn->ival)];
                    JNode* pi = A.find_key_mut(c, "induct"); pi->ival = map_in[static_cast<uint32_t>(pi->ival)];
                    remap_arr(A.find_key_mut(c, "levelParams"), map_in);
                    JNode* pt = A.find_key_mut(c, "type"); pt->ival = map_ie[static_cast<uint32_t>(pt->ival)];
                }
                JNode* rs = A.find_key_mut(*ind, "recs");
                for (uint32_t i = 0; i < rs->count; ++i) {
                    JNode& r = A.nodes[A.arr_items[rs->first + i]];
                    JNode* pn = A.find_key_mut(r, "name"); pn->ival = map_in[static_cast<uint32_t>(pn->ival)];
                    remap_arr(A.find_key_mut(r, "all"), map_in);
                    remap_arr(A.find_key_mut(r, "levelParams"), map_in);
                    JNode* pt = A.find_key_mut(r, "type"); pt->ival = map_ie[static_cast<uint32_t>(pt->ival)];
                    JNode* rls = A.find_key_mut(r, "rules");
                    for (uint32_t j = 0; j < rls->count; ++j) {
                        JNode& rl = A.nodes[A.arr_items[rls->first + j]];
                        JNode* pc2 = A.find_key_mut(rl, "ctor"); pc2->ival = map_in[static_cast<uint32_t>(pc2->ival)];
                        JNode* prh = A.find_key_mut(rl, "rhs"); prh->ival = map_ie[static_cast<uint32_t>(prh->ival)];
                    }
                }
            }
            buf.clear(); dump_json(A, root, buf); out << buf << "\n";
        }
    }
    out_exprs = next_ie;
}

} // namespace

int main(int argc, char** argv) {
    if (argc != 6) {
        std::cerr << "Usage: " << argv[0]
                  << " <challenge.ndjson> <solution.ndjson> <comparator.json> <num_shards> <out_dir>\n";
        return 2;
    }
    try {
        std::string chal_path = argv[1];
        std::string sol_path = argv[2];
        std::string comp_path = argv[3];
        int K = std::stoi(argv[4]);
        std::string out_dir = argv[5];
        if (K < 1) throw std::runtime_error("num_shards must be >= 1");
        std::filesystem::create_directories(out_dir);

        // Parse comparator.json (`theorem_names` and `permitted_axioms`)
        std::ifstream cf(comp_path);
        if (!cf) throw std::runtime_error("Cannot open " + comp_path);
        std::string comp_txt((std::istreambuf_iterator<char>(cf)), std::istreambuf_iterator<char>());
        JArena CA;
        uint32_t croot = JParser{comp_txt, 0, CA}.parse_val();
        const JNode* p_thms = CA.find_key(CA.nodes[croot], "theorem_names");
        const JNode* p_axs = CA.find_key(CA.nodes[croot], "permitted_axioms");
        if (!p_thms || p_thms->kind != JNode::ARR || p_thms->count == 0)
            throw std::runtime_error("comparator.json missing non-empty theorem_names");

        std::vector<std::string> targets;
        for (uint32_t i = 0; i < p_thms->count; ++i)
            targets.emplace_back(CA.str_of(CA.nodes[CA.arr_items[p_thms->first + i]]));

        std::unordered_set<std::string> permitted;
        if (p_axs && p_axs->kind == JNode::ARR) {
            for (uint32_t i = 0; i < p_axs->count; ++i)
                permitted.emplace(CA.str_of(CA.nodes[CA.arr_items[p_axs->first + i]]));
        }

        CompactExportIndex chal_idx = build_index(chal_path);
        CompactExportIndex sol_idx = build_index(sol_path);

        for (int k = 0; k < K; ++k) {
            std::vector<std::string> batch;
            for (size_t i = static_cast<size_t>(k); i < targets.size(); i += static_cast<size_t>(K))
                batch.push_back(targets[i]);
            if (batch.empty()) continue;

            ConeMask cm = compute_cone(chal_idx, batch);
            std::string c_out = out_dir + "/challenge_shard_" + std::to_string(k + 1) + ".ndjson";
            uint64_t c_exprs = 0, c_decls = 0;
            std::vector<std::string> c_axs, c_names;
            stream_write_shard(chal_idx, cm, c_out, c_exprs, c_decls, c_axs, c_names);

            for (const auto& t : batch) {
                if (!sol_idx.decl_name_to_nid.count(t))
                    throw std::runtime_error("Target missing from solution export: " + t);
            }
            std::vector<std::string> sol_seeds;
            for (const auto& nm : c_names) {
                if (nm != "sorryAx" && sol_idx.decl_name_to_nid.count(nm))
                    sol_seeds.push_back(nm);
            }
            ConeMask sm = compute_cone(sol_idx, sol_seeds);
            std::string s_out = out_dir + "/solution_shard_" + std::to_string(k + 1) + ".ndjson";
            uint64_t s_exprs = 0, s_decls = 0;
            std::vector<std::string> s_axs, s_names;
            stream_write_shard(sol_idx, sm, s_out, s_exprs, s_decls, s_axs, s_names);

            for (const auto& ax : s_axs) {
                if (ax == "sorryAx") throw std::runtime_error("Solution shard illegally contains sorryAx");
                if (!permitted.count(ax)) throw std::runtime_error("Unpermitted axiom in solution shard: " + ax);
            }
            std::cout << "Shard " << (k + 1) << "/" << K << ": targets=" << batch.size()
                      << " chal_decls=" << c_decls << " chal_exprs=" << c_exprs
                      << " sol_decls=" << s_decls << " sol_exprs=" << s_exprs << "\n";
        }
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "ERROR: " << ex.what() << "\n";
        return 1;
    }
}
