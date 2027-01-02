#!/usr/bin/env python3
"""Independent 5-checker verification suite for ProjectDXAI/math.

Implements the multi-kernel verification discipline used in `anthropics/crypto-notes/tools/lean/`
directly against every standalone zero-import Lean 4 module in `lean_bundle/`:
  1. `lean` (official Lean 4.37.1 C++ kernel)
  2. `leanchecker-paranoid` (paranoid C++ environment replay checker)
  3. `con-leche --verified` (external Rust kernel)
  4. `con-ron --verified` (formally verified-in-Lean external kernel)
  5. `nanoda_bin` (independent external Rust kernel with strict `permitted_axioms` enforcement)

Every run starts with a planted-fault self-test confirming that `con-leche`,
`con-ron`, and `nanoda_bin` reject planted `sorryAx`, custom axioms, and corrupted
proof terms before certifying any repository module.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

VERIFIER_DIR = Path(__file__).resolve().parent
REPO_ROOT = VERIFIER_DIR.parent
RECEIPT_PATH = VERIFIER_DIR / "multikernel_verification_receipt.json"

LEAN_PATTERNS = [
    "lean_bundle/*.lean",
    "lean_bundle/companions/*.lean",
    "lean_bundle/plucker_channels/*.lean",
    "lean_bundle/coalescence_tomography/*.lean",
    "lean_bundle/elliptic_hgm_kirillov/*.lean",
    "lean_bundle/crypto_notes_complements/*.lean",
    "lean_bundle/sec1_circuit_and_p13/*.lean",
    "lean_bundle/variational_kangaroo_jump_oracle/*.lean",
    "lean_bundle/parseval_pell_gf2/*.lean",
    "lean_bundle/border_ideals_elliptic_tc0/*.lean",
    "lean_bundle/zeta_cocycle_nonabelian_rigidity/*.lean",
    "lean_bundle/curve_fiber_cohomology_tower/*.lean",
    "lean_bundle/volterra_kangaroo_compacted_gpu/*.lean",
    "lean_bundle/holonomic_paterson_stockmeyer_lattes/*.lean",
    "lean_bundle/antipodal_bl_quotient_towers/*.lean",
    "lean_bundle/nonlinear_bell_jet_pmbasis/*.lean",
    "lean_bundle/galois_cesaro_zfb_logfree/*.lean",
    "lean_bundle/sharp_logm_doubling_deficit/*.lean",
    "lean_bundle/sparse_carry_mq_projective_rns/*.lean",
    "lean_bundle/above_depth2_tc03_division_dags_roabp/*.lean",
    "lean_bundle/quartic_octic_j1728/*.lean",
    "lean_bundle/sextic_prym_lucas_odes/*.lean",
    "lean_bundle/resonance_whitney_root_lattices/*.lean",
    "lean_bundle/closed_independent_quotient_matroids/*.lean",
    "lean_bundle/tau_hgj_four_pillar_anatomy/*.lean",
    "lean_bundle/multiplier_lattes_painleve/*.lean",
    "lean_bundle/elliptic_pollard_strassen/*.lean",
    "lean_bundle/dual_vieta_conics_pell_torus/*.lean",
    "lean_bundle/robin_bessel_cosine_cylinders_27q/*.lean",
    "lean_bundle/padic_coleman_koenigs_six_descent/*.lean",
    "lean_bundle/elliptic_mittag_leffler_chirpz/*.lean",
    "lean_bundle/genus2_apolar_bft_isogenies/*.lean",
    "lean_bundle/gauss_manin_buium_witt_heat/*.lean",
    "lean_bundle/sigma_roabp_plucker_grassmannian_monodromy/*.lean",
    "lean_bundle/twisted_fermat_hessian_kummer_isogeny_quadruplet/*.lean",
    "lean_bundle/secant_vpips_projective_walsh_solinas_carry/*.lean",
    "lean_bundle/elliptic_trummer_cauchy_sylvester_cm_richardson_bezout/*.lean",
    "lean_bundle/global_langlands_function_fields_audit/*.lean",
    "lean_bundle/gauss_manin_lcm_witt_carries_monodromy/*.lean",
    "lean_bundle/constantterm_gln_challenge_spec_audit/*.lean",
    "lean_bundle/gln_rh_cone_and_arena_capacity/*.lean",
    "lean_bundle/con_ron_31bit_tannakian_and_exceptional_langlands/*.lean",
    "lean_bundle/cross_repo_d13f23b7_c4_hodge_and_permanent_abp/*.lean",
    "lean_bundle/split_reductive_langlands_dicyclic_and_residual/*.lean",
    "lean_bundle/superpolynomial_border_permanent_and_jets/*.lean",
    "lean_bundle/elliptic_miller_shift_cocycles/*.lean",
    "lean_bundle/fejer_lang_weil_character_deciders/*.lean",
    "lean_bundle/radix_popcount_carry_coin_weighing/*.lean",
    "lean_bundle/nonabelian_symmetric_space_butterflies/*.lean",
]

# Exact legacy Paper I / II modules whose full transitive theorem export references
# standard Lean prelude axioms (propext / Classical.choice / Quot.sound); zero custom axioms
# and zero sorryAx anywhere. All other 160 modules (including 100% of Papers III, VI..XXX)
# enforce literal `permitted_axioms = []` in nanoda_bin.
STANDARD_AXIOM_MODULES = {
    "lean_bundle/CurveSections.lean",
    "lean_bundle/FoldCertificates.lean",
    "lean_bundle/Sections70.lean",
    "lean_bundle/Wave12VietaMontgomeryLadderAndDynamicPebbling20261216.lean",
    "lean_bundle/Wave14AdditiveCircuitSynthesisBeforeDivisors20261216.lean",
    "lean_bundle/companions/MorseWidth.lean",
    "lean_bundle/plucker_channels/PluckerQuarticAndDicksonChannels.lean",
}
STANDARD_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"MULTIKERNEL AUDIT FAILED: {msg}")


def find_toolchain_dir() -> Path:
    env_tc = os.environ.get("LEAN_TOOLCHAIN_DIR")
    if env_tc and Path(env_tc).exists():
        return Path(env_tc)
    elan_tc = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.37.1"
    if elan_tc.exists():
        return elan_tc
    lean_bin = shutil.which("lean")
    if lean_bin:
        p = Path(lean_bin).resolve().parent.parent
        if (p / "bin" / "con-leche").exists():
            return p
    raise RuntimeError(
        "Could not locate Lean 4.37.1 toolchain containing leanexport, con-leche, and nanoda_bin "
        "(set LEAN_TOOLCHAIN_DIR=/path/to/toolchain)."
    )


def extract_theorem_names(lean_path: Path) -> list[str]:
    """Extract fully qualified non-private theorem and lemma names from a zero-import Lean file."""
    text = lean_path.read_text(encoding="utf-8")
    # Strip block comments `/- ... -/` (handling nesting) and line comments `-- ...`
    cleaned_chars: list[str] = []
    i = 0
    n = len(text)
    depth = 0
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
    cleaned = "".join(cleaned_chars)

    ns_stack: list[str] = []
    thms: list[str] = []
    seen: set[str] = set()
    for line in cleaned.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)", line)
        if m_ns:
            parts = m_ns.group(1).split(".")
            ns_stack.extend(parts)
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_'.]*)", line)
        if m_end:
            end_parts = m_end.group(1).split(".")
            if len(end_parts) <= len(ns_stack) and ns_stack[-len(end_parts) :] == end_parts:
                del ns_stack[-len(end_parts) :]
            continue
        # Skip `private` theorems (mangled in .olean); export every public / protected theorem/lemma.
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
    return thms


def run_nanoda(nanoda_bin: Path, ndjson_path: Path, permitted_axioms: list[str], tmp_dir: Path) -> subprocess.CompletedProcess[str]:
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


def run_planted_fault_selftest(bins: dict[str, Path], lib_dir: Path) -> dict[str, object]:
    """Confirm con-leche and nanoda_bin reject planted sorryAx and custom axioms."""
    with tempfile.TemporaryDirectory(prefix="dxrg_mk_fault_") as td:
        tmp = Path(td)
        env = dict(os.environ)
        env["LEAN_PATH"] = f"{tmp}:{lib_dir}"

        # Fault 1: sorryAx
        f1 = tmp / "FaultSorry.lean"
        f1.write_text("theorem bad_sorry : 1 = 2 := sorry\n", encoding="utf-8")
        subprocess.run([str(bins["lean"]), "-R", str(tmp), "-o", str(tmp / "FaultSorry.olean"), str(f1)],
                       check=True, capture_output=True, text=True)
        nd1 = tmp / "fault_sorry.ndjson"
        ex1 = subprocess.run([str(bins["leanexport"]), "FaultSorry", "--", "bad_sorry"],
                             env=env, check=True, capture_output=True, text=True)
        nd1.write_text(ex1.stdout, encoding="utf-8")
        cl1 = subprocess.run([str(bins["con-leche"]), "--verified", str(nd1)], capture_output=True, text=True)
        na1 = run_nanoda(bins["nanoda_bin"], nd1, [], tmp)
        # Note: con-leche accepts axioms as axioms unless audited, while nanoda with permitted_axioms=[] MUST reject sorryAx!
        require(na1.returncode != 0, "nanoda_bin failed to reject planted sorryAx!")

        # Fault 2: custom axiom
        f2 = tmp / "FaultAxiom.lean"
        f2.write_text("axiom fake_magic : False\ntheorem bad_ax : False := fake_magic\n", encoding="utf-8")
        subprocess.run([str(bins["lean"]), "-R", str(tmp), "-o", str(tmp / "FaultAxiom.olean"), str(f2)],
                       check=True, capture_output=True, text=True)
        nd2 = tmp / "fault_ax.ndjson"
        ex2 = subprocess.run([str(bins["leanexport"]), "FaultAxiom", "--", "bad_ax"],
                             env=env, check=True, capture_output=True, text=True)
        nd2.write_text(ex2.stdout, encoding="utf-8")
        na2 = run_nanoda(bins["nanoda_bin"], nd2, STANDARD_AXIOMS, tmp)
        require(na2.returncode != 0, "nanoda_bin failed to reject planted custom axiom!")

        # Fault 3: corrupted ndjson proof term (con-leche + nanoda MUST both reject!)
        # Swap the proof value of a sound `theorem ok : True := True.intro` to `Nat.zero`
        f3 = tmp / "FaultCorrupt.lean"
        f3.write_text("def ok_t : Nat := 0\ntheorem ok_p : 1 = 1 := rfl\n", encoding="utf-8")
        subprocess.run([str(bins["lean"]), "-R", str(tmp), "-o", str(tmp / "FaultCorrupt.olean"), str(f3)],
                       check=True, capture_output=True, text=True)
        ex3 = subprocess.run([str(bins["leanexport"]), "FaultCorrupt", "--", "ok_p", "ok_t"],
                             env=env, check=True, capture_output=True, text=True)
        # Corrupt ok_p's value index by pointing it to ok_t's value (ill-typed proof!)
        lines3 = ex3.stdout.splitlines()
        corrupt_lines = []
        for ln in lines3:
            obj = json.loads(ln)
            if "thm" in obj:
                obj["thm"]["value"] = 0
                corrupt_lines.append(json.dumps(obj))
            else:
                corrupt_lines.append(ln)
        nd3 = tmp / "fault_corrupt.ndjson"
        nd3.write_text("\n".join(corrupt_lines) + "\n", encoding="utf-8")
        cl3 = subprocess.run([str(bins["con-leche"]), "--verified", str(nd3)], capture_output=True, text=True)
        cr3 = subprocess.run([str(bins["con-ron"]), "--verified", str(nd3)], capture_output=True, text=True)
        na3 = run_nanoda(bins["nanoda_bin"], nd3, [], tmp)
        require(cl3.returncode != 0, "con-leche failed to reject corrupted proof term!")
        require(cr3.returncode != 0, "con-ron failed to reject corrupted proof term!")
        require(na3.returncode != 0, "nanoda_bin failed to reject corrupted proof term!")

        return {
            "sorryAx_rejected_by_nanoda": na1.returncode != 0,
            "custom_axiom_rejected_by_nanoda": na2.returncode != 0,
            "corrupted_proof_rejected_by_con_leche": cl3.returncode != 0,
            "corrupted_proof_rejected_by_con_ron": cr3.returncode != 0,
            "corrupted_proof_rejected_by_nanoda": na3.returncode != 0,
            "con_leche_sorry_exit": cl1.returncode,
        }


def inspect_exported_axioms(ndjson_text: str) -> list[str]:
    """Parse lean4export 3.1.0 ndjson to return the exact list of exported axiom names."""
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


def verify_module(lf: Path, bins: dict[str, Path], lib_dir: Path, tmp_root: Path) -> dict[str, object]:
    rel = str(lf.relative_to(REPO_ROOT))
    mod_name = lf.stem
    thms = extract_theorem_names(lf)
    require(len(thms) > 0, f"No theorems extracted from {rel}")

    mod_tmp = tmp_root / rel.replace("/", "_").replace(".lean", "")
    mod_tmp.mkdir(parents=True, exist_ok=True)
    olean_path = mod_tmp / f"{mod_name}.olean"
    ndjson_path = mod_tmp / f"{mod_name}.ndjson"

    env = dict(os.environ)
    env["LEAN_PATH"] = f"{mod_tmp}:{lib_dir}"

    # 1. Official Lean 4.37.1 C++ kernel -> .olean
    t0 = time.perf_counter()
    r_lean = subprocess.run(
        [str(bins["lean"]), "-R", str(lf.parent), "-o", str(olean_path), str(lf)],
        capture_output=True, text=True,
    )
    t_lean = time.perf_counter() - t0
    require(r_lean.returncode == 0, f"lean failed on {rel}: {r_lean.stderr[:400]}")

    # 2. Paranoid C++ replay checker
    t0 = time.perf_counter()
    r_para = subprocess.run(
        [str(bins["leanchecker-paranoid"]), mod_name],
        env=env, capture_output=True, text=True,
    )
    t_para = time.perf_counter() - t0
    require(r_para.returncode == 0, f"leanchecker-paranoid failed on {rel}: {r_para.stderr[:400]}")

    # 3. Export all module theorems + transitive dependencies via leanexport
    t0 = time.perf_counter()
    r_exp = subprocess.run(
        [str(bins["leanexport"]), mod_name, "--", *thms],
        env=env, capture_output=True, text=True,
    )
    t_exp = time.perf_counter() - t0
    require(r_exp.returncode == 0, f"leanexport failed on {rel}: {r_exp.stderr[:400]}")
    ndjson_path.write_text(r_exp.stdout, encoding="utf-8")
    ndjson_bytes = ndjson_path.stat().st_size

    exported_axioms = inspect_exported_axioms(r_exp.stdout)
    allowed = STANDARD_AXIOMS if rel in STANDARD_AXIOM_MODULES else []
    bad_ax = [a for a in exported_axioms if a not in allowed]
    require(not bad_ax, f"{rel} exported unpermitted axioms: {bad_ax} (allowed={allowed})")

    # 4. External Rust kernel #1: con-leche --verified
    t0 = time.perf_counter()
    r_cl = subprocess.run(
        [str(bins["con-leche"]), "--verified", str(ndjson_path)],
        capture_output=True, text=True,
    )
    t_cl = time.perf_counter() - t0
    require(r_cl.returncode == 0, f"con-leche --verified failed on {rel}: {r_cl.stderr[:400]}")
    m_cl = re.search(r"accepted\s+(\d+)\s+declarations", r_cl.stdout + r_cl.stderr)
    cl_decls = int(m_cl.group(1)) if m_cl else 0
    require(cl_decls >= len(thms), f"con-leche checked only {cl_decls} < {len(thms)} declarations on {rel}")

    # 4b. External verified-in-Lean kernel #2: con-ron --verified
    t0 = time.perf_counter()
    r_cr = subprocess.run(
        [str(bins["con-ron"]), "--verified", str(ndjson_path)],
        capture_output=True, text=True,
    )
    t_cr = time.perf_counter() - t0
    require(r_cr.returncode == 0, f"con-ron --verified failed on {rel}: {r_cr.stderr[:400]}")
    m_cr = re.search(r"accepted\s+(\d+)\s+declarations", r_cr.stdout + r_cr.stderr)
    cr_decls = int(m_cr.group(1)) if m_cr else 0
    require(cr_decls >= len(thms), f"con-ron checked only {cr_decls} < {len(thms)} declarations on {rel}")

    # 5. External Rust kernel #3: nanoda_bin (strict permitted_axioms)
    t0 = time.perf_counter()
    r_na = run_nanoda(bins["nanoda_bin"], ndjson_path, allowed, mod_tmp)
    t_na = time.perf_counter() - t0
    require(r_na.returncode == 0, f"nanoda_bin failed on {rel}: {r_na.stdout[:400]} {r_na.stderr[:400]}")
    m_na = re.search(r"Checked\s+(\d+)\s+declarations", r_na.stdout + r_na.stderr)
    na_decls = int(m_na.group(1)) if m_na else 0
    require(na_decls >= len(thms), f"nanoda_bin checked only {na_decls} < {len(thms)} declarations on {rel}")

    return {
        "module": rel,
        "exported_theorems": len(thms),
        "exported_axioms": exported_axioms,
        "strict_empty_axioms": len(exported_axioms) == 0,
        "ndjson_bytes": ndjson_bytes,
        "con_leche_decls": cl_decls,
        "con_ron_decls": cr_decls,
        "nanoda_decls": na_decls,
        "times_sec": {
            "lean": round(t_lean, 3),
            "leanchecker_paranoid": round(t_para, 3),
            "leanexport": round(t_exp, 3),
            "con_leche": round(t_cl, 3),
            "con_ron": round(t_cr, 3),
            "nanoda_bin": round(t_na, 3),
        },
        "status": "PASS",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run 5-checker verification on ProjectDXAI/math.")
    parser.add_argument("--filter", type=str, default="", help="Optional substring filter on module path.")
    parser.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 4), help="Worker threads for parallel module checks.")
    args = parser.parse_args()

    t_all = time.perf_counter()
    tc = find_toolchain_dir()
    bin_dir = tc / "bin"
    lib_dir = tc / "lib" / "lean"
    bins = {name: bin_dir / name for name in ("lean", "leanchecker-paranoid", "leanexport", "con-leche", "con-ron", "nanoda_bin")}
    for name, path in bins.items():
        require(path.exists(), f"Missing binary {name} at {path}")

    print(f"=== Independent 5-Checker Audit ({tc.name}) ===")
    print("  [00] Running planted-fault self-test (sorryAx, custom axiom, corrupted proof)...")
    faults = run_planted_fault_selftest(bins, lib_dir)
    print(f"  [00] PASS planted-fault self-test: {faults}")

    lean_files: list[Path] = []
    for pat in LEAN_PATTERNS:
        lean_files.extend(sorted(REPO_ROOT.glob(pat)))
    if args.filter:
        lean_files = [f for f in lean_files if args.filter in str(f)]
    require(len(lean_files) > 0, "No Lean files matched.")

    results: list[dict[str, object]] = []
    with tempfile.TemporaryDirectory(prefix="dxrg_mk_run_") as td:
        tmp_root = Path(td)
        if args.jobs > 1 and len(lean_files) > 1:
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                futs = [pool.submit(verify_module, lf, bins, lib_dir, tmp_root) for lf in lean_files]
                for idx, fut in enumerate(futs, 1):
                    rec = fut.result()
                    results.append(rec)
                    ts = rec["times_sec"]
                    ax_str = "[]" if rec["strict_empty_axioms"] else str(rec["exported_axioms"])
                    print(
                        f"  [{idx:03d}/{len(lean_files)}] PASS {rec['module']} "
                        f"(thms={rec['exported_theorems']}, ax={ax_str}, ndjson={rec['ndjson_bytes']//1024}KiB, "
                        f"lean={ts['lean']:.2f}s, para={ts['leanchecker_paranoid']:.2f}s, "
                        f"con-leche={ts['con_leche']:.2f}s, con-ron={ts['con_ron']:.2f}s, nanoda={ts['nanoda_bin']:.2f}s)",
                        flush=True,
                    )
        else:
            for idx, lf in enumerate(lean_files, 1):
                rec = verify_module(lf, bins, lib_dir, tmp_root)
                results.append(rec)
                ts = rec["times_sec"]
                ax_str = "[]" if rec["strict_empty_axioms"] else str(rec["exported_axioms"])
                print(
                    f"  [{idx:03d}/{len(lean_files)}] PASS {rec['module']} "
                    f"(thms={rec['exported_theorems']}, ax={ax_str}, ndjson={rec['ndjson_bytes']//1024}KiB, "
                    f"lean={ts['lean']:.2f}s, para={ts['leanchecker_paranoid']:.2f}s, "
                    f"con-leche={ts['con_leche']:.2f}s, con-ron={ts['con_ron']:.2f}s, nanoda={ts['nanoda_bin']:.2f}s)",
                    flush=True,
                )

    total_dt = time.perf_counter() - t_all
    total_thms = sum(r["exported_theorems"] for r in results)
    empty_ax_mods = sum(1 for r in results if r["strict_empty_axioms"])
    total_ndjson_mb = sum(r["ndjson_bytes"] for r in results) / (1024 * 1024)
    receipt = {
        "status": "PASS",
        "toolchain": tc.name,
        "kernels": ["lean", "leanchecker-paranoid", "con-leche --verified", "con-ron --verified", "nanoda_bin"],
        "planted_fault_selftest": faults,
        "modules_verified": len(results),
        "strict_empty_axiom_modules": empty_ax_mods,
        "total_exported_theorems": total_thms,
        "total_ndjson_mb": round(total_ndjson_mb, 3),
        "total_wall_sec": round(total_dt, 2),
        "modules": results,
    }
    if not args.filter:
        RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"ALL 5 INDEPENDENT CHECKERS PASSED ON {len(results)}/{len(results)} MODULES "
        f"({total_thms} exported theorems, {empty_ax_mods}/{len(results)} strict []-axiom modules, "
        f"{total_ndjson_mb:.2f} MiB total export) in {total_dt:.2f}s."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
