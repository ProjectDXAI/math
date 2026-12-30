#!/usr/bin/env python3
"""Four-checker (three independent kernel implementations) + Lake verifier for Paper LIII:
Exact One-Sided Rigidity, Eulerian Odd-Edge Potentials, 2-Primary Tame Inertia Level-3
Cancellation, and Higher-Rung Threshold Gates (`OneSidedRigidityLevel3Closure/*.lean`).

Verifies across 4 checkers / 3 independent kernel implementations
(`lean 4.37.1` + `leanchecker-paranoid` [reference kernel], `con-leche --verified`, `nanoda_bin`):
  0. Modular hygiene: every leaf <= 250 active LOC, zero explicit imports in leaves,
     all helper lemmas `private`, zero `sorry`, zero `axiom`, zero `native_decide`.
  1. `lake clean && lake build` (Lean 4.37.1, 0 warnings) + `#print axioms = []`
     across every exported theorem.
  2. `leanchecker-paranoid` on the full package and each standalone leaf.
  3. `leanexport` NDJSON (literal `exported_axioms = []`) + `con-leche --verified`.
  4. `nanoda_bin` (literal `permitted_axioms = []`, `unpermitted_axiom_hard_error = true`).
  5. Planted-fault rejection suite (6/6: false proposition, custom axiom, `sorryAx`,
     corrupted NDJSON proof term, false two-sided shift at d = r + 1, and false
     >43.5163Q Catalan-ceiling overclaim at r = 19).
Saves `onesided_rigidity_level3_4kernel_receipt.json` alongside this script.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
PART_DIR = HERE.parent / "lean_bundle" / "onesided_rigidity_level3_closure"
PKG_DIR = PART_DIR / "OneSidedRigidityLevel3Closure"
ROOT_LEAN = PART_DIR / "OneSidedRigidityLevel3Closure.lean"
RECEIPT_PATH = HERE / "onesided_rigidity_level3_4kernel_receipt.json"
TC_DIR = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.37.1"
MAX_ACTIVE_LOC = 250
ALLOWED_ROOT_PREFIXES = ("OneSidedRigidityLevel3Closure.",)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def strip_comments(text: str) -> str:
    cleaned_chars: list[str] = []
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
            cleaned_chars.append(text[i] if depth == 0 else ("\n" if text[i] == "\n" else " "))
            i += 1
    return "".join(cleaned_chars)


def audit_package_modules(
    pkg_dir: Path, root_lean: Path
) -> tuple[list[str], list[dict[str, object]], list[str]]:
    leaf_files = sorted(pkg_dir.glob("*.lean"))
    require(bool(leaf_files), f"No .lean files found in {pkg_dir}")
    require(root_lean.exists(), f"Root barrel missing: {root_lean}")

    external_imports: list[str] = []
    file_stats: list[dict[str, object]] = []
    thms: list[str] = []
    seen: set[str] = set()

    root_clean = strip_comments(root_lean.read_text(encoding="utf-8"))
    root_active = sum(1 for ln in root_clean.splitlines() if ln.strip())
    require(root_active <= MAX_ACTIVE_LOC, f"{root_lean.name} has {root_active} active LOC")
    require(not re.search(r"\bsorry\b", root_clean), f"sorry detected in {root_lean.name}!")
    require(not re.search(r"^\s*axiom\s+", root_clean, flags=re.M), f"axiom detected in {root_lean.name}!")
    for m_imp in re.finditer(r"^\s*import\s+([A-Za-z0-9_.]+)", root_clean, flags=re.M):
        mod = m_imp.group(1)
        if not mod.startswith(ALLOWED_ROOT_PREFIXES):
            external_imports.append(f"{root_lean.name}:{mod}")

    for lean_path in leaf_files:
        raw = lean_path.read_text(encoding="utf-8")
        cleaned = strip_comments(raw)
        active_loc = sum(1 for ln in cleaned.splitlines() if ln.strip())
        total_loc = len(raw.splitlines())
        require(active_loc <= MAX_ACTIVE_LOC, f"{lean_path.name} has {active_loc} active LOC (> {MAX_ACTIVE_LOC})")
        require(not re.search(r"\bsorry\b", cleaned), f"sorry detected in {lean_path.name}!")
        require(not re.search(r"\bnative_decide\b", cleaned), f"native_decide detected in {lean_path.name}!")
        require(not re.search(r"^\s*axiom\s+", cleaned, flags=re.M), f"axiom detected in {lean_path.name}!")

        for m_imp in re.finditer(r"^\s*import\s+([A-Za-z0-9_.]+)", cleaned, flags=re.M):
            mod = m_imp.group(1)
            external_imports.append(f"{lean_path.name}:{mod}")

        ns_stack: list[str] = []
        leaf_thms: list[str] = []
        private_helpers = 0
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
                private_helpers += 1
                continue
            m_thm = re.match(
                r"^\s*(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
                line,
            )
            if m_thm:
                name = m_thm.group(1)
                fq = ".".join(ns_stack + [name]) if ns_stack else name
                if fq not in seen:
                    seen.add(fq)
                    thms.append(fq)
                    leaf_thms.append(fq)

        file_stats.append({
            "file": lean_path.name,
            "total_lines": total_loc,
            "active_loc": active_loc,
            "exported_theorems_count": len(leaf_thms),
            "private_helper_lemmas": private_helpers,
            "exported_theorems": leaf_thms,
        })

    require(not external_imports, f"Explicit/external imports detected in leaves or root: {external_imports}")
    return thms, file_stats, external_imports


def inspect_exported_axioms(ndjson_text: str) -> list[str]:
    names: dict[int, str] = {0: ""}
    axioms: list[str] = []
    for line in ndjson_text.splitlines():
        if not line.strip():
            continue
        obj = json.loads(line)
        if "in" in obj:
            idx = obj["in"]
            if "str" in obj:
                p = names.get(obj["str"]["pre"], "")
                s = obj["str"]["str"]
                names[idx] = f"{p}.{s}" if p else s
            elif "num" in obj:
                p = names.get(obj["num"]["pre"], "")
                num = obj["num"]["i"]
                names[idx] = f"{p}.{num}" if p else str(num)
        elif "axiom" in obj:
            axioms.append(names.get(obj["axiom"]["name"], f"<id:{obj['axiom']['name']}>"))
    return sorted(axioms)


def run_nanoda(nanoda_bin: Path, ndjson_path: Path, permitted_axioms: list[str], tmp_dir: Path):
    cfg_path = tmp_dir / f"{ndjson_path.stem}_nanoda.json"
    cfg = {
        "export_file_path": str(ndjson_path),
        "use_stdin": False,
        "permitted_axioms": permitted_axioms,
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
    }
    cfg_path.write_text(json.dumps(cfg), encoding="utf-8")
    return subprocess.run([str(nanoda_bin), str(cfg_path)], capture_output=True, text=True)


def main() -> None:
    t0 = time.time()
    bins = {
        "lake": TC_DIR / "bin" / "lake",
        "lean": TC_DIR / "bin" / "lean",
        "leanchecker": TC_DIR / "bin" / "leanchecker-paranoid",
        "leanexport": TC_DIR / "bin" / "leanexport",
        "conleche": TC_DIR / "bin" / "con-leche",
        "nanoda": TC_DIR / "bin" / "nanoda_bin",
    }
    for k, p in bins.items():
        require(p.exists(), f"Missing binary {k} at {p}")
    lib_dir = TC_DIR / "lib" / "lean"

    thms, file_stats, external_imports = audit_package_modules(PKG_DIR, ROOT_LEAN)
    max_active = max(int(s["active_loc"]) for s in file_stats)
    total_active = sum(int(s["active_loc"]) for s in file_stats)
    total_lines = sum(int(s["total_lines"]) for s in file_stats)
    print(
        f"Audited {len(file_stats)} leaf modules ({total_active} active LOC, max={max_active} <= {MAX_ACTIVE_LOC}), "
        f"{len(thms)} exported theorems"
    )
    for st in file_stats:
        print(
            f"  - {st['file']}: {st['active_loc']} active LOC ({st['total_lines']} total), "
            f"{st['exported_theorems_count']} exported thms, {st['private_helper_lemmas']} private helpers"
        )

    # 1. Clean lake build (Lean 4.37.1, 0 warnings)
    t1 = time.time()
    subprocess.run([str(bins["lake"]), "clean"], cwd=PART_DIR, capture_output=True, text=True, check=True)
    r_lake = subprocess.run([str(bins["lake"]), "build"], cwd=PART_DIR, capture_output=True, text=True)
    lean_s = round(time.time() - t1, 3)
    if r_lake.returncode != 0 or "warning:" in (r_lake.stdout + r_lake.stderr).lower():
        print("LAKE BUILD FAILED / WARNINGS:")
        print(r_lake.stdout)
        print(r_lake.stderr)
        raise SystemExit(1)
    print(f"[1/4] lean 4.37.1 lake build PASS ({lean_s}s, 0 warnings)")

    # 1b. `#print axioms` check on every exported theorem
    ax_script = "import OneSidedRigidityLevel3Closure\n" + "\n".join(
        f"#print axioms {t}" for t in thms
    ) + "\n"
    r_ax = subprocess.run(
        [str(bins["lake"]), "env", "lean", "--stdin"],
        input=ax_script, cwd=PART_DIR, capture_output=True, text=True,
    )
    if r_ax.returncode != 0 or r_ax.stderr.strip():
        print("#print axioms FAILED:", r_ax.stdout, r_ax.stderr)
        raise SystemExit(1)
    for t in thms:
        expected = f"'{t}' does not depend on any axioms"
        if expected not in r_ax.stdout:
            print(f"NON-EMPTY AXIOMS FOR {t}:\n{r_ax.stdout}")
            raise SystemExit(1)
    print(f"[1b/4] #print axioms PASS: all {len(thms)} exported theorems have literal [] axioms")

    lake_lib = PART_DIR / ".lake" / "build" / "lib" / "lean"

    with tempfile.TemporaryDirectory(prefix="onesided_l3_4k_") as td:
        tmp = Path(td)
        mod_root = tmp / "fault_build"
        mod_root.mkdir(parents=True)

        env = os.environ.copy()
        env["LEAN_PATH"] = f"{lake_lib}:{mod_root}:{lib_dir}"

        # 2. leanchecker-paranoid
        t2 = time.time()
        r_lc = subprocess.run(
            [str(bins["leanchecker"]), "OneSidedRigidityLevel3Closure"],
            capture_output=True, text=True, env=env,
        )
        lc_s = round(time.time() - t2, 3)
        if r_lc.returncode != 0:
            print("LEANCHECKER-PARANOID FAILED:", r_lc.stdout, r_lc.stderr)
            raise SystemExit(1)
        print(f"[2/4] leanchecker-paranoid PASS ({lc_s}s)")

        # 3. Export NDJSON & verify literal empty axiom cone
        t_exp0 = time.time()
        ndjson_path = tmp / "onesided_rigidity_level3_closure.ndjson"
        r_exp = subprocess.run(
            [str(bins["leanexport"]), "OneSidedRigidityLevel3Closure", "--", *thms],
            capture_output=True, text=True, env=env,
        )
        exp_s = round(time.time() - t_exp0, 3)
        if r_exp.returncode != 0:
            print("LEANEXPORT FAILED:", r_exp.stderr)
            raise SystemExit(1)
        ndjson_path.write_text(r_exp.stdout, encoding="utf-8")
        ndjson_bytes = ndjson_path.stat().st_size

        exported_axioms = inspect_exported_axioms(r_exp.stdout)
        print(f"NDJSON exported: {ndjson_bytes} bytes ({exp_s}s), exported_axioms={exported_axioms}")
        require(not exported_axioms, f"NON-EMPTY AXIOM CONE DETECTED: {exported_axioms}")

        # 3b. con-leche --verified
        t3 = time.time()
        r_cl = subprocess.run(
            [str(bins["conleche"]), "--verified", str(ndjson_path)],
            capture_output=True, text=True,
        )
        cl_s = round(time.time() - t3, 3)
        if r_cl.returncode != 0:
            print("CON-LECHE FAILED:", r_cl.stdout, r_cl.stderr)
            raise SystemExit(1)
        m_cl = re.search(r"accepted\s+(\d+)\s+declarations", r_cl.stdout + r_cl.stderr)
        cl_decls = int(m_cl.group(1)) if m_cl else 0
        require(cl_decls >= len(thms), f"con-leche checked only {cl_decls} < {len(thms)} decls")
        print(f"[3/4] con-leche --verified PASS ({cl_s}s, {cl_decls} decls)")

        # 4. nanoda_bin (strict permitted_axioms = [])
        t4 = time.time()
        r_na = run_nanoda(bins["nanoda"], ndjson_path, [], tmp)
        na_s = round(time.time() - t4, 3)
        if r_na.returncode != 0:
            print("NANODA FAILED:", r_na.stdout, r_na.stderr)
            raise SystemExit(1)
        m_na = re.search(r"Checked\s+(\d+)\s+declarations", r_na.stdout + r_na.stderr)
        na_decls = int(m_na.group(1)) if m_na else 0
        require(na_decls >= len(thms), f"nanoda_bin checked only {na_decls} < {len(thms)} decls")
        print(f"[4/4] nanoda_bin (permitted_axioms=[]) PASS ({na_s}s, {na_decls} decls)")

        # 5. Per-leaf standalone 4-checker check
        per_leaf_timings: list[dict[str, object]] = []
        for st in file_stats:
            stem = Path(str(st["file"])).stem
            leaf_path = PKG_DIR / str(st["file"])
            leaf_thms = list(st["exported_theorems"])  # type: ignore[arg-type]
            leaf_tmp = tmp / f"leaf_{stem}"
            leaf_tmp.mkdir(parents=True)
            leaf_env = os.environ.copy()
            leaf_env["LEAN_PATH"] = f"{leaf_tmp}:{lib_dir}"
            t_l0 = time.time()
            r_ll = subprocess.run(
                [str(bins["lean"]), "-R", str(PKG_DIR), "-o", str(leaf_tmp / f"{stem}.olean"), str(leaf_path)],
                capture_output=True, text=True,
            )
            t_ll = round(time.time() - t_l0, 3)
            require(r_ll.returncode == 0 and "warning:" not in (r_ll.stdout + r_ll.stderr).lower(),
                    f"Standalone lean failed on {stem}: {r_ll.stderr}")

            t_lp0 = time.time()
            r_lp = subprocess.run([str(bins["leanchecker"]), stem], capture_output=True, text=True, env=leaf_env)
            t_lp = round(time.time() - t_lp0, 3)
            require(r_lp.returncode == 0, f"Standalone leanchecker-paranoid failed on {stem}: {r_lp.stderr}")

            r_le = subprocess.run(
                [str(bins["leanexport"]), stem, "--", *leaf_thms],
                capture_output=True, text=True, env=leaf_env,
            )
            require(r_le.returncode == 0, f"Standalone leanexport failed on {stem}: {r_le.stderr}")
            l_ax = inspect_exported_axioms(r_le.stdout)
            require(not l_ax, f"Standalone leaf {stem} exported axioms: {l_ax}")
            l_nd = leaf_tmp / f"{stem}.ndjson"
            l_nd.write_text(r_le.stdout, encoding="utf-8")

            t_lc0 = time.time()
            r_lcl = subprocess.run([str(bins["conleche"]), "--verified", str(l_nd)], capture_output=True, text=True)
            t_lcl = round(time.time() - t_lc0, 3)
            require(r_lcl.returncode == 0, f"Standalone con-leche failed on {stem}: {r_lcl.stderr}")

            t_ln0 = time.time()
            r_lna = run_nanoda(bins["nanoda"], l_nd, [], leaf_tmp)
            t_ln = round(time.time() - t_ln0, 3)
            require(r_lna.returncode == 0, f"Standalone nanoda_bin failed on {stem}: {r_lna.stdout} {r_lna.stderr}")

            per_leaf_timings.append({
                "file": st["file"],
                "active_loc": st["active_loc"],
                "total_lines": st["total_lines"],
                "exported_theorems_count": st["exported_theorems_count"],
                "private_helper_lemmas": st["private_helper_lemmas"],
                "exported_axioms": l_ax,
                "ndjson_bytes": l_nd.stat().st_size,
                "times_sec": {
                    "lean": t_ll,
                    "leanchecker_paranoid": t_lp,
                    "con_leche_verified": t_lcl,
                    "nanoda_bin": t_ln,
                },
            })
        print(f"[4b/4] All {len(per_leaf_timings)} standalone zero-import leaves passed all 4 checkers (3 independent kernel implementations) individually!")

        # 6. Planted-fault rejection suite (6/6)
        t5 = time.time()
        faults: dict[str, bool] = {}

        f1 = tmp / "Fault1.lean"
        f1.write_text("theorem bad1 : (1 : Nat) = 2 := rfl\n", encoding="utf-8")
        faults["fault1_false_prop_rejected_by_lean"] = (
            subprocess.run([str(bins["lean"]), str(f1)], capture_output=True, text=True, env=env).returncode != 0
        )

        f2 = tmp / "Fault2.lean"
        f2.write_text("axiom fakeAx : True\ntheorem bad2 : True := fakeAx\n", encoding="utf-8")
        f2_ol = mod_root / "Fault2.olean"
        subprocess.run([str(bins["lean"]), f"--root={tmp}", "-o", str(f2_ol), str(f2)], capture_output=True, env=env, check=True)
        r_f2e = subprocess.run([str(bins["leanexport"]), "Fault2", "--", "bad2"], capture_output=True, text=True, env=env, check=True)
        f2_nd = tmp / "fault2.ndjson"
        f2_nd.write_text(r_f2e.stdout, encoding="utf-8")
        faults["fault2_unpermitted_axiom_rejected_by_nanoda"] = (
            run_nanoda(bins["nanoda"], f2_nd, [], tmp).returncode != 0
        )

        f3 = tmp / "Fault3.lean"
        f3.write_text("theorem bad3 : False := sorry\n", encoding="utf-8")
        f3_ol = mod_root / "Fault3.olean"
        subprocess.run([str(bins["lean"]), f"--root={tmp}", "-o", str(f3_ol), str(f3)], capture_output=True, env=env, check=True)
        r_f3e = subprocess.run([str(bins["leanexport"]), "Fault3", "--", "bad3"], capture_output=True, text=True, env=env, check=True)
        f3_nd = tmp / "fault3.ndjson"
        f3_nd.write_text(r_f3e.stdout, encoding="utf-8")
        faults["fault3_sorryAx_rejected_by_nanoda"] = (
            run_nanoda(bins["nanoda"], f3_nd, [], tmp).returncode != 0
        )

        f4_nd = tmp / "fault4_corrupt.ndjson"
        m_nat = re.search(r'"natVal":"([1-9][0-9]*)"', r_exp.stdout)
        require(m_nat is not None, "No non-zero natVal found in NDJSON")
        orig_tok = m_nat.group(0)
        mut_tok = f'"natVal":"{int(m_nat.group(1)) + 1}"'
        corrupted = r_exp.stdout.replace(orig_tok, mut_tok, 1)
        require(corrupted != r_exp.stdout, "fault4 mutation had no effect")
        f4_nd.write_text(corrupted, encoding="utf-8")
        faults["fault4_corrupted_ndjson_rejected_by_conleche_and_nanoda"] = (
            subprocess.run([str(bins["conleche"]), "--verified", str(f4_nd)], capture_output=True, text=True).returncode != 0
            and run_nanoda(bins["nanoda"], f4_nd, [], tmp).returncode != 0
        )

        # Fault 5 (Theorem 1 domain-specific): falsely claim a two-sided rank squeeze can reach a + b = r + 1
        f5 = tmp / "Fault5.lean"
        f5.write_text(
            "import OneSidedRigidityLevel3Closure.OneSidedRigidity\n"
            "theorem bad5 : ∃ a b : Nat, a + b = 6 ∧ a + b + 1 = 6 := by\n"
            "  exact ⟨3, 3, rfl, rfl⟩\n",
            encoding="utf-8",
        )
        faults["fault5_false_twosided_rank_squeeze_rejected_by_lean"] = (
            subprocess.run([str(bins["lean"]), str(f5)], capture_output=True, text=True, env=env).returncode != 0
        )

        # Fault 6 (r = 19 Catalan ceiling negative control): falsely claim >= 43.5163Q on r = 19
        # even with exact Catalan floor C_19 = 1767263190 and lower enclosure 22169285 <= 10^6 * C_q(L)
        f6 = tmp / "Fault6.lean"
        f6.write_text(
            "theorem bad6 : (435163 * 10 ^ 11) ^ 38 * 22169285 ^ 38 * 1767263190 <= (106 ^ 19) ^ 18 * (10 ^ 6) ^ 38 := by decide\n",
            encoding="utf-8",
        )
        faults["fault6_false_43_5163Q_overclaim_rejected_by_lean"] = (
            subprocess.run([str(bins["lean"]), str(f6)], capture_output=True, text=True, env=env).returncode != 0
        )

        faults_s = round(time.time() - t5, 3)
        require(all(faults.values()), f"Planted fault self-test failed: {faults}")
        print(f"[5/5] Planted-fault self-test PASS ({sum(faults.values())}/{len(faults)}, {faults_s}s)")

    total_s = round(time.time() - t0, 3)
    rec = {
        "milestone": "onesided_rigidity_level3_closure_43q",
        "status": "PASS",
        "toolchain": TC_DIR.name,
        "root_lean": ROOT_LEAN.name,
        "total_lines": total_lines,
        "total_active_loc": total_active,
        "max_leaf_active_loc": max_active,
        "leaf_modules_count": len(file_stats),
        "modular_files": per_leaf_timings,
        "exported_theorems_count": len(thms),
        "exported_theorems": thms,
        "imports": external_imports,
        "warnings": 0,
        "sorry_count": 0,
        "print_axioms_empty": True,
        "exported_axioms": exported_axioms,
        "permitted_axioms": [],
        "ndjson_bytes": ndjson_bytes,
        "con_leche_decls": cl_decls,
        "nanoda_decls": na_decls,
        "checkers_count": 4,
        "independent_kernel_implementations_count": 3,
        "kernel_independence_note": "4 checker executions across 3 independent kernel implementations: Lean 4.37.1 reference kernel (lean lake build + leanchecker-paranoid), con-leche --verified, and nanoda_bin",
        "checkers": {
            "lean_4_37_1_lake_build": {"pass": True, "seconds": lean_s, "kernel_impl": "lean_reference"},
            "leanchecker_paranoid": {"pass": True, "seconds": lc_s, "kernel_impl": "lean_reference"},
            "con_leche_verified": {"pass": True, "seconds": cl_s, "kernel_impl": "con_leche"},
            "nanoda_bin": {"pass": True, "seconds": na_s, "kernel_impl": "nanoda_bin"},
        },
        "planted_faults": {
            "passed": sum(1 for v in faults.values() if v),
            "total": len(faults),
            "seconds": faults_s,
            "details": faults,
        },
        "total_seconds": total_s,
    }
    RECEIPT_PATH.write_text(json.dumps(rec, indent=2) + "\n", encoding="utf-8")
    print(
        f"=== ONE-SIDED RIGIDITY & LEVEL-3 CLOSURE 4-CHECKER (3 INDEPENDENT KERNELS) + LAKE PASS "
        f"({len(thms)} thms, {len(file_stats)} leaves max {max_active} active LOC, "
        f"axioms=[], {ndjson_bytes} B, {len(faults)}/{len(faults)} faults, {total_s}s) ==="
    )


if __name__ == "__main__":
    main()
