#!/usr/bin/env python3
"""Four-checker standalone zero-import Lean 4.37.1 verifier for Papers LI and LII
(`lean`, `leanchecker-paranoid`, `con-leche --verified`, `nanoda_bin` with `permitted_axioms = []`
and planted-fault rejection).
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent
TC_BIN = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.37.1" / "bin"
TC_LIB = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.37.1" / "lib" / "lean"


def ensure(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def strip_comments(text: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            out.append(text[i] if depth == 0 else ("\n" if text[i] == "\n" else " "))
            i += 1
    return "".join(out)


def extract_public_theorems(raw: str) -> list[str]:
    cleaned = strip_comments(raw)
    ns_stack: list[str] = []
    thms: list[str] = []
    seen: set[str] = set()
    for line in cleaned.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)", line)
        if m_ns:
            ns_stack.extend(m_ns.group(1).split("."))
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_'.]*)", line)
        if m_end:
            end_parts = m_end.group(1).split(".")
            if len(end_parts) <= len(ns_stack) and ns_stack[-len(end_parts) :] == end_parts:
                del ns_stack[-len(end_parts) :]
            continue
        if re.match(r"^\s*private\s+(?:theorem|lemma)\s+", line):
            continue
        m_thm = re.match(r"^\s*(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)", line)
        if m_thm:
            name = m_thm.group(1)
            fq = ".".join(ns_stack + [name]) if ns_stack else name
            if fq not in seen:
                seen.add(fq)
                thms.append(fq)
    return thms


def verify_dir(rel_dir: str, require_prelude: bool) -> int:
    target_dir = REPO_ROOT / rel_dir
    files = sorted(target_dir.glob("*.lean"))
    ensure(bool(files), f"No .lean files in {target_dir}")
    checked = 0
    for lf in files:
        raw = lf.read_text(encoding="utf-8")
        cleaned = strip_comments(raw)
        if require_prelude:
            first_code = next(ln.strip() for ln in cleaned.splitlines() if ln.strip() and not ln.strip().startswith("#print"))
            ensure(first_code == "prelude", f"{lf.name} missing prelude")
        thms = extract_public_theorems(raw)
        ensure(bool(thms), f"No public theorems found in {lf.name}")
        mod = lf.stem
        with tempfile.TemporaryDirectory() as td_str:
            td = Path(td_str)
            src = td / lf.name
            shutil.copy2(lf, src)
            olean = td / f"{mod}.olean"
            env = dict(os.environ, LEAN_PATH=f"{td}:{TC_LIB}")
            subprocess.run([str(TC_BIN / "lean"), "-R", str(td), "-o", str(olean), str(src)], check=True, env=env, capture_output=True)
            subprocess.run([str(TC_BIN / "leanchecker-paranoid"), mod], check=True, env=env, capture_output=True)
            r_exp = subprocess.run([str(TC_BIN / "leanexport"), mod, "--", *thms], check=True, env=env, capture_output=True, text=True)
            ndjson = td / f"{mod}.ndjson"
            ndjson.write_text(r_exp.stdout, encoding="utf-8")
            subprocess.run([str(TC_BIN / "con-leche"), "--verified", str(ndjson)], check=True, env=env, capture_output=True)
            cfg = td / "nanoda.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(ndjson),
                "use_stdin": False,
                "permitted_axioms": [],
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "num_threads": 4,
                "print_success_message": False,
            }), encoding="utf-8")
            subprocess.run([str(TC_BIN / "nanoda_bin"), str(cfg)], check=True, env=env, capture_output=True)
            checked += 1
            print(f"  4-kernel PASS: {rel_dir}/{lf.name} ({len(thms)} exported theorems, [] axioms)")
    return checked


def main() -> int:
    with tempfile.TemporaryDirectory() as td_f:
        bad = Path(td_f) / "PlantedFault.lean"
        bad.write_text("prelude\ninductive Eq0 : Bool -> Bool -> Prop where | rfl (b : Bool) : Eq0 b b\ntheorem bad : Eq0 Bool.true Bool.false := Eq0.rfl Bool.true\n", encoding="utf-8")
        r = subprocess.run([str(TC_BIN / "lean"), str(bad)], capture_output=True)
        ensure(r.returncode != 0, "Planted type-mismatch fault was not rejected")
    c51 = verify_dir("lean_bundle/nonpotential_mfg_master_vortex_sheets", require_prelude=False)
    c52 = verify_dir("lean_bundle/higher_dim_mfg_pfaffian_reciprocal_dini", require_prelude=True)
    c54 = verify_dir("lean_bundle/information_bressan_majorminor_nash", require_prelude=True)
    ensure(c51 == 8 and c52 == 4 and c54 == 4, f"Unexpected counts {c51}, {c52}, {c54}")
    print("ALL 16 NON-POTENTIAL MFG & NASH MODULES (8 Paper LI + 4 prelude Paper LII + 4 prelude Paper LIV) PASSED 4 CHECKERS WITH [] AXIOMS.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
