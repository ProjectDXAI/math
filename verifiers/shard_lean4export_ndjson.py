#!/usr/bin/env python3
"""
Zero-trust `lean4export` (format 3.1.0) NDJSON DAG-cone sharder for arena-bounded
verified kernel checkers (`con-ron --verified --compare`).

Operates purely on already-exported `(Challenge.ndjson, Solution.ndjson)` text files
on an isolated verification machine (no `.olean` access or Lean rebuild required):
  1. Partitions the target obligation names `T` (`comparator.json` `theorem_names`)
     into `K` covering batches `T_1, ..., T_K` (`union_k T_k == T`).
  2. For each batch `k`, extracts the exact transitive dependency cone `Challenge_k.ndjson`
     of `T_k` from `Challenge.ndjson`, preserving original emission order and compactly
     renumbering `in` (`1..`), `il` (`1..`), and `ie` (`0..`) tables.
  3. Seeds `Solution_k.ndjson` with all non-`sorryAx` declaration names present in
     `Challenge_k.ndjson`, extracts its exact transitive dependency cone from
     `Solution.ndjson`, asserts `sorryAx` is absent and all axioms lie in
     `permitted_axioms`, and writes `Solution_k.ndjson` for `con-ron --verified --compare`.
"""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
from typing import Any


@dataclass
class ParsedExport:
    meta_line: str
    records: list[tuple[str, int, dict[str, Any]]]  # (kind, id_or_decl_idx, obj)
    names: dict[int, dict[str, Any]]
    full_names: dict[int, str]
    levels: dict[int, dict[str, Any]]
    exprs: dict[int, dict[str, Any]]
    decls: list[tuple[str, dict[str, Any], list[int]]]  # (decl_kind, obj, defined_nids)
    name_to_decl: dict[str, int]
    quot_decls: list[int]


def parse_ndjson_export(path: Path) -> ParsedExport:
    meta_line = ""
    records: list[tuple[str, int, dict[str, Any]]] = []
    names: dict[int, dict[str, Any]] = {}
    full_names: dict[int, str] = {0: ""}
    levels: dict[int, dict[str, Any]] = {}
    exprs: dict[int, dict[str, Any]] = {}
    decls: list[tuple[str, dict[str, Any], list[int]]] = []
    name_to_decl: dict[str, int] = {}
    quot_decls: list[int] = []

    with path.open("r", encoding="utf-8") as fh:
        for raw in fh:
            line = raw.strip()
            if not line:
                continue
            obj = json.loads(line)
            if "meta" in obj:
                meta_line = line
                continue
            if "in" in obj:
                nid = int(obj["in"])
                names[nid] = obj
                if "str" in obj:
                    pre = int(obj["str"]["pre"])
                    s = obj["str"]["str"]
                    full_names[nid] = s if pre == 0 else f"{full_names[pre]}.{s}"
                elif "num" in obj:
                    pre = int(obj["num"]["pre"])
                    num_val = obj["num"]["i"]
                    full_names[nid] = str(num_val) if pre == 0 else f"{full_names[pre]}.{num_val}"
                else:
                    raise ValueError(f"Unknown name record: {obj}")
                records.append(("in", nid, obj))
            elif "il" in obj:
                lid = int(obj["il"])
                levels[lid] = obj
                records.append(("il", lid, obj))
            elif "ie" in obj:
                eid = int(obj["ie"])
                exprs[eid] = obj
                records.append(("ie", eid, obj))
            else:
                d_idx = len(decls)
                if "axiom" in obj:
                    dk, def_nids = "axiom", [int(obj["axiom"]["name"])]
                elif "thm" in obj:
                    dk, def_nids = "thm", [int(obj["thm"]["name"])]
                elif "def" in obj:
                    dk, def_nids = "def", [int(obj["def"]["name"])]
                elif "opaque" in obj:
                    dk, def_nids = "opaque", [int(obj["opaque"]["name"])]
                elif "quot" in obj:
                    dk, def_nids = "quot", [int(obj["quot"]["name"])]
                    quot_decls.append(d_idx)
                elif "inductive" in obj:
                    ind = obj["inductive"]
                    dk = "inductive"
                    def_nids = (
                        [int(t["name"]) for t in ind["types"]]
                        + [int(c["name"]) for c in ind["ctors"]]
                        + [int(r["name"]) for r in ind["recs"]]
                    )
                else:
                    raise ValueError(f"Unknown declaration record: {obj}")
                decls.append((dk, obj, def_nids))
                for nid in def_nids:
                    name_to_decl[full_names[nid]] = d_idx
                records.append(("decl", d_idx, obj))

    if not meta_line:
        raise ValueError(f"Missing meta header in {path}")
    return ParsedExport(
        meta_line=meta_line,
        records=records,
        names=names,
        full_names=full_names,
        levels=levels,
        exprs=exprs,
        decls=decls,
        name_to_decl=name_to_decl,
        quot_decls=quot_decls,
    )


def extract_cone(
    exp: ParsedExport,
    seed_decl_names: set[str],
) -> tuple[set[int], set[int], set[int], set[int]]:
    active_in: set[int] = set()
    active_il: set[int] = set()
    active_ie: set[int] = set()
    active_decl: set[int] = set()

    q_in: list[int] = []
    q_il: list[int] = []
    q_ie: list[int] = []
    q_decl: list[int] = []

    def push_in(nid: int) -> None:
        if nid > 0 and nid not in active_in:
            active_in.add(nid)
            q_in.append(nid)

    def push_il(lid: int) -> None:
        if lid > 0 and lid not in active_il:
            active_il.add(lid)
            q_il.append(lid)

    def push_ie(eid: int) -> None:
        if eid not in active_ie:
            active_ie.add(eid)
            q_ie.append(eid)

    def push_decl_by_name(cname: str) -> None:
        d_idx = exp.name_to_decl.get(cname)
        if d_idx is not None and d_idx not in active_decl:
            active_decl.add(d_idx)
            q_decl.append(d_idx)

    for sname in seed_decl_names:
        if sname not in exp.name_to_decl:
            raise KeyError(f"Seed declaration {sname!r} missing from export")
        push_decl_by_name(sname)

    while q_decl or q_ie or q_il or q_in:
        while q_decl:
            d_idx = q_decl.pop()
            dk, obj, _ = exp.decls[d_idx]
            if dk == "quot":
                for qd in exp.quot_decls:
                    if qd not in active_decl:
                        active_decl.add(qd)
                        q_decl.append(qd)
                body = obj["quot"]
                push_in(int(body["name"]))
                for lp in body["levelParams"]:
                    push_in(int(lp))
                push_ie(int(body["type"]))
            elif dk == "axiom":
                body = obj["axiom"]
                push_in(int(body["name"]))
                for lp in body["levelParams"]:
                    push_in(int(lp))
                push_ie(int(body["type"]))
            elif dk in ("thm", "def", "opaque"):
                body = obj[dk]
                push_in(int(body["name"]))
                for sib in body.get("all", []):
                    sib_i = int(sib)
                    push_in(sib_i)
                    push_decl_by_name(exp.full_names[sib_i])
                for lp in body["levelParams"]:
                    push_in(int(lp))
                push_ie(int(body["type"]))
                push_ie(int(body["value"]))
            elif dk == "inductive":
                ind = obj["inductive"]
                for t in ind["types"]:
                    push_in(int(t["name"]))
                    for a in t["all"]:
                        push_in(int(a))
                    for c in t["ctors"]:
                        push_in(int(c))
                    for lp in t["levelParams"]:
                        push_in(int(lp))
                    push_ie(int(t["type"]))
                for c in ind["ctors"]:
                    push_in(int(c["name"]))
                    push_in(int(c["induct"]))
                    for lp in c["levelParams"]:
                        push_in(int(lp))
                    push_ie(int(c["type"]))
                for r in ind["recs"]:
                    push_in(int(r["name"]))
                    for a in r["all"]:
                        push_in(int(a))
                    for lp in r["levelParams"]:
                        push_in(int(lp))
                    push_ie(int(r["type"]))
                    for rule in r["rules"]:
                        push_in(int(rule["ctor"]))
                        push_ie(int(rule["rhs"]))

        while q_ie:
            eid = q_ie.pop()
            eobj = exp.exprs[eid]
            if "bvar" in eobj:
                pass
            elif "sort" in eobj:
                push_il(int(eobj["sort"]))
            elif "const" in eobj:
                c = eobj["const"]
                nid = int(c["name"])
                push_in(nid)
                push_decl_by_name(exp.full_names[nid])
                for u in c["us"]:
                    push_il(int(u))
            elif "app" in eobj:
                push_ie(int(eobj["app"]["fn"]))
                push_ie(int(eobj["app"]["arg"]))
            elif "lam" in eobj:
                push_in(int(eobj["lam"]["name"]))
                push_ie(int(eobj["lam"]["type"]))
                push_ie(int(eobj["lam"]["body"]))
            elif "forallE" in eobj:
                push_in(int(eobj["forallE"]["name"]))
                push_ie(int(eobj["forallE"]["type"]))
                push_ie(int(eobj["forallE"]["body"]))
            elif "letE" in eobj:
                push_in(int(eobj["letE"]["name"]))
                push_ie(int(eobj["letE"]["type"]))
                push_ie(int(eobj["letE"]["value"]))
                push_ie(int(eobj["letE"]["body"]))
            elif "proj" in eobj:
                tn = int(eobj["proj"]["typeName"])
                push_in(tn)
                push_decl_by_name(exp.full_names[tn])
                push_ie(int(eobj["proj"]["struct"]))
            elif "natVal" in eobj:
                if "Nat" in exp.name_to_decl:
                    push_decl_by_name("Nat")
            elif "strVal" in eobj:
                for prim in ("String", "Char", "List", "Nat"):
                    if prim in exp.name_to_decl:
                        push_decl_by_name(prim)
            elif "mdata" in eobj:
                push_ie(int(eobj["mdata"]["expr"]))
            else:
                raise ValueError(f"Unsupported expr node: {eobj}")

        while q_il:
            lid = q_il.pop()
            lobj = exp.levels[lid]
            if "succ" in lobj:
                push_il(int(lobj["succ"]))
            elif "max" in lobj:
                push_il(int(lobj["max"][0]))
                push_il(int(lobj["max"][1]))
            elif "imax" in lobj:
                push_il(int(lobj["imax"][0]))
                push_il(int(lobj["imax"][1]))
            elif "param" in lobj:
                push_in(int(lobj["param"]))
            else:
                raise ValueError(f"Unsupported level node: {lobj}")

        while q_in:
            nid = q_in.pop()
            nobj = exp.names[nid]
            if "str" in nobj:
                push_in(int(nobj["str"]["pre"]))
            elif "num" in nobj:
                push_in(int(nobj["num"]["pre"]))

    return active_in, active_il, active_ie, active_decl


def write_sharded_ndjson(
    exp: ParsedExport,
    active_in: set[int],
    active_il: set[int],
    active_ie: set[int],
    active_decl: set[int],
    out_path: Path,
) -> dict[str, Any]:
    map_in: dict[int, int] = {0: 0}
    map_il: dict[int, int] = {0: 0}
    map_ie: dict[int, int] = {}
    next_in = 1
    next_il = 1
    next_ie = 0
    axioms_present: list[str] = []
    exported_decl_names: set[str] = set()

    lines_out: list[str] = [exp.meta_line]
    for kind, idx, obj in exp.records:
        if kind == "in" and idx in active_in:
            new_id = next_in
            next_in += 1
            map_in[idx] = new_id
            if "str" in obj:
                rec = {"in": new_id, "str": {"pre": map_in[int(obj["str"]["pre"])], "str": obj["str"]["str"]}}
            else:
                rec = {"in": new_id, "num": {"i": obj["num"]["i"], "pre": map_in[int(obj["num"]["pre"])]}}
            lines_out.append(json.dumps(rec, separators=(",", ":")))
        elif kind == "il" and idx in active_il:
            new_id = next_il
            next_il += 1
            map_il[idx] = new_id
            if "succ" in obj:
                rec = {"il": new_id, "succ": map_il[int(obj["succ"])]}
            elif "max" in obj:
                rec = {"il": new_id, "max": [map_il[int(obj["max"][0])], map_il[int(obj["max"][1])]]}
            elif "imax" in obj:
                rec = {"il": new_id, "imax": [map_il[int(obj["imax"][0])], map_il[int(obj["imax"][1])]]}
            else:
                rec = {"il": new_id, "param": map_in[int(obj["param"])]}
            lines_out.append(json.dumps(rec, separators=(",", ":")))
        elif kind == "ie" and idx in active_ie:
            new_id = next_ie
            next_ie += 1
            map_ie[idx] = new_id
            if "bvar" in obj:
                rec = {"bvar": obj["bvar"], "ie": new_id}
            elif "sort" in obj:
                rec = {"ie": new_id, "sort": map_il[int(obj["sort"])]}
            elif "const" in obj:
                c = obj["const"]
                rec = {"const": {"name": map_in[int(c["name"])], "us": [map_il[int(u)] for u in c["us"]]}, "ie": new_id}
            elif "app" in obj:
                rec = {"app": {"arg": map_ie[int(obj["app"]["arg"])], "fn": map_ie[int(obj["app"]["fn"])]}, "ie": new_id}
            elif "lam" in obj:
                b = obj["lam"]
                rec = {"ie": new_id, "lam": {"binderInfo": b["binderInfo"], "body": map_ie[int(b["body"])], "name": map_in[int(b["name"])], "type": map_ie[int(b["type"])]}}
            elif "forallE" in obj:
                b = obj["forallE"]
                rec = {"forallE": {"binderInfo": b["binderInfo"], "body": map_ie[int(b["body"])], "name": map_in[int(b["name"])], "type": map_ie[int(b["type"])]}, "ie": new_id}
            elif "letE" in obj:
                b = obj["letE"]
                rec = {"ie": new_id, "letE": {"body": map_ie[int(b["body"])], "name": map_in[int(b["name"])], "nondep": b["nondep"], "type": map_ie[int(b["type"])], "value": map_ie[int(b["value"])]}}
            elif "proj" in obj:
                p = obj["proj"]
                rec = {"ie": new_id, "proj": {"idx": p["idx"], "struct": map_ie[int(p["struct"])], "typeName": map_in[int(p["typeName"])]}}
            elif "natVal" in obj:
                rec = {"ie": new_id, "natVal": obj["natVal"]}
            elif "strVal" in obj:
                rec = {"ie": new_id, "strVal": obj["strVal"]}
            else:
                raise ValueError(f"Unsupported expr during write: {obj}")
            lines_out.append(json.dumps(rec, separators=(",", ":")))
        elif kind == "decl" and idx in active_decl:
            dk, _, def_nids = exp.decls[idx]
            for nid in def_nids:
                exported_decl_names.add(exp.full_names[nid])
            if dk == "axiom":
                b = obj["axiom"]
                axioms_present.append(exp.full_names[int(b["name"])])
                rec = {"axiom": {"isUnsafe": b["isUnsafe"], "levelParams": [map_in[int(x)] for x in b["levelParams"]], "name": map_in[int(b["name"])], "type": map_ie[int(b["type"])]}}
            elif dk == "quot":
                b = obj["quot"]
                rec = {"quot": {"kind": b["kind"], "levelParams": [map_in[int(x)] for x in b["levelParams"]], "name": map_in[int(b["name"])], "type": map_ie[int(b["type"])]}}
            elif dk == "thm":
                b = obj["thm"]
                rec = {"thm": {"all": [map_in[int(x)] for x in b["all"]], "levelParams": [map_in[int(x)] for x in b["levelParams"]], "name": map_in[int(b["name"])], "type": map_ie[int(b["type"])], "value": map_ie[int(b["value"])]}}
            elif dk == "def":
                b = obj["def"]
                rec = {"def": {"all": [map_in[int(x)] for x in b["all"]], "hints": b["hints"], "levelParams": [map_in[int(x)] for x in b["levelParams"]], "name": map_in[int(b["name"])], "safety": b["safety"], "type": map_ie[int(b["type"])], "value": map_ie[int(b["value"])]}}
            elif dk == "opaque":
                b = obj["opaque"]
                rec = {"opaque": {"all": [map_in[int(x)] for x in b["all"]], "isUnsafe": b["isUnsafe"], "levelParams": [map_in[int(x)] for x in b["levelParams"]], "name": map_in[int(b["name"])], "type": map_ie[int(b["type"])], "value": map_ie[int(b["value"])]}}
            elif dk == "inductive":
                ind = obj["inductive"]
                rec = {
                    "inductive": {
                        "ctors": [
                            {
                                "cidx": c["cidx"],
                                "induct": map_in[int(c["induct"])],
                                "isUnsafe": c["isUnsafe"],
                                "levelParams": [map_in[int(x)] for x in c["levelParams"]],
                                "name": map_in[int(c["name"])],
                                "numFields": c["numFields"],
                                "numParams": c["numParams"],
                                "type": map_ie[int(c["type"])],
                            }
                            for c in ind["ctors"]
                        ],
                        "recs": [
                            {
                                "all": [map_in[int(x)] for x in r["all"]],
                                "isUnsafe": r["isUnsafe"],
                                "k": r["k"],
                                "levelParams": [map_in[int(x)] for x in r["levelParams"]],
                                "name": map_in[int(r["name"])],
                                "numIndices": r["numIndices"],
                                "numMinors": r["numMinors"],
                                "numMotives": r["numMotives"],
                                "numParams": r["numParams"],
                                "rules": [
                                    {"ctor": map_in[int(rl["ctor"])], "nfields": rl["nfields"], "rhs": map_ie[int(rl["rhs"])]}
                                    for rl in r["rules"]
                                ],
                                "type": map_ie[int(r["type"])],
                            }
                            for r in ind["recs"]
                        ],
                        "types": [
                            {
                                "all": [map_in[int(x)] for x in t["all"]],
                                "ctors": [map_in[int(x)] for x in t["ctors"]],
                                "isRec": t["isRec"],
                                "isReflexive": t["isReflexive"],
                                "isUnsafe": t["isUnsafe"],
                                "levelParams": [map_in[int(x)] for x in t["levelParams"]],
                                "name": map_in[int(t["name"])],
                                "numIndices": t["numIndices"],
                                "numNested": t["numNested"],
                                "numParams": t["numParams"],
                                "type": map_ie[int(t["type"])],
                            }
                            for t in ind["types"]
                        ],
                    }
                }
            else:
                raise ValueError(dk)
            lines_out.append(json.dumps(rec, separators=(",", ":")))

    out_path.write_text("\n".join(lines_out) + "\n", encoding="utf-8")
    return {
        "path": str(out_path),
        "names": next_in - 1,
        "levels": next_il - 1,
        "exprs": next_ie,
        "decls": len(active_decl),
        "axioms": sorted(axioms_present),
        "exported_decl_names": exported_decl_names,
    }


def shard_and_verify_pair(
    challenge_ndjson: Path,
    solution_ndjson: Path,
    target_batches: list[list[str]],
    permitted_axioms: set[str],
    out_dir: Path,
    con_ron_bin: Path | None = None,
) -> dict[str, Any]:
    chal = parse_ndjson_export(challenge_ndjson)
    sol = parse_ndjson_export(solution_ndjson)
    out_dir.mkdir(parents=True, exist_ok=True)

    all_targets = [t for batch in target_batches for t in batch]
    if not all_targets:
        raise ValueError("Target obligation list must be non-empty")

    shard_reports: list[dict[str, Any]] = []
    for k, batch in enumerate(target_batches, start=1):
        bset = set(batch)
        c_in, c_il, c_ie, c_decl = extract_cone(chal, bset)
        c_path = out_dir / f"challenge_shard_{k}.ndjson"
        c_meta = write_sharded_ndjson(chal, c_in, c_il, c_ie, c_decl, c_path)

        for t in bset:
            if t not in sol.name_to_decl:
                raise KeyError(f"Target obligation {t!r} missing from Solution.ndjson")
        sol_seeds = (set(c_meta["exported_decl_names"]) - {"sorryAx"}) & set(sol.name_to_decl)
        s_in, s_il, s_ie, s_decl = extract_cone(sol, sol_seeds)
        s_path = out_dir / f"solution_shard_{k}.ndjson"
        s_meta = write_sharded_ndjson(sol, s_in, s_il, s_ie, s_decl, s_path)

        if "sorryAx" in s_meta["axioms"]:
            raise ValueError(f"Shard {k} solution illegally contains sorryAx")
        bad_ax = set(s_meta["axioms"]) - permitted_axioms
        if bad_ax:
            raise ValueError(f"Shard {k} solution uses unpermitted axioms: {sorted(bad_ax)}")

        con_ron_rc = None
        con_ron_out = ""
        if con_ron_bin is not None:
            proc = subprocess.run(
                [str(con_ron_bin), "--verified", "--compare", str(c_path), str(s_path)],
                capture_output=True,
                text=True,
                check=False,
            )
            con_ron_rc = proc.returncode
            con_ron_out = (proc.stdout + proc.stderr).strip()
            if con_ron_rc != 0:
                raise RuntimeError(f"con-ron --verified --compare failed on shard {k} (rc={con_ron_rc}): {con_ron_out}")

        shard_reports.append({
            "shard": k,
            "targets": batch,
            "challenge_exprs": c_meta["exprs"],
            "challenge_decls": c_meta["decls"],
            "solution_exprs": s_meta["exprs"],
            "solution_decls": s_meta["decls"],
            "solution_axioms": s_meta["axioms"],
            "con_ron_exit": con_ron_rc,
            "con_ron_output": con_ron_out,
        })

    return {
        "num_shards": len(target_batches),
        "covered_targets": sorted(set(all_targets)),
        "max_solution_shard_exprs": max(r["solution_exprs"] for r in shard_reports),
        "full_solution_exprs": len(sol.exprs),
        "shards": shard_reports,
    }
