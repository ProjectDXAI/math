#!/usr/bin/env python3
"""Unified runner for the ProjectDXAI/math verification suite.

Replays all fifty-five deterministic Python certificate verifiers and (unless --python-only
is passed) all 354 standalone zero-import Lean 4.37.1 modules under bare `lean`.
Pass --multikernel to additionally run the 5-checker audit
(`lean`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) with
planted-fault self-testing.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

VERIFIER_DIR = Path(__file__).resolve().parent
REPO_ROOT = VERIFIER_DIR.parent

PYTHON_VERIFIERS = [
    "verify_flagship_certificates.py",
    "verify_plucker_channels_and_lcp.py",
    "verify_coalescence_fibring_and_tomography.py",
    "verify_nodal_cuspidal_lhalf_audit.py",
    "verify_g18_hgm_kirillov.py",
    "verify_crypto_notes_complements.py",
    "verify_sec1_circuit_and_p13.py",
    "verify_variational_kangaroo_and_jump_oracle.py",
    "verify_parseval_pell_and_gf2_loci.py",
    "verify_border_ideals_and_elliptic_tc0.py",
    "verify_zeta_cocycle_nonabelian_rigidity.py",
    "verify_curve_fiber_cohomology_tower.py",
    "verify_volterra_kangaroo_and_compacted_gpu.py",
    "verify_holonomic_paterson_stockmeyer_lattes.py",
    "verify_antipodal_bl_quotient_towers.py",
    "verify_nonlinear_bell_jet_pmbasis.py",
    "verify_galois_cesaro_zfb_logfree.py",
    "verify_sharp_logm_doubling_deficit.py",
    "verify_sparse_carry_mq_projective_rns.py",
    "verify_above_depth2_tc03_division_dags_roabp.py",
    "verify_quartic_octic_j1728.py",
    "verify_sextic_prym_lucas_odes.py",
    "verify_resonance_whitney_root_lattices.py",
    "verify_closed_independent_quotient_matroids.py",
    "verify_tau_hgj_four_pillar_anatomy.py",
    "verify_multiplier_lattes_painleve_towers.py",
    "verify_elliptic_pollard_strassen_taylor_slp.py",
    "verify_dual_vieta_conics_pell_torus_semaev.py",
    "verify_robin_bessel_cosine_cylinders_27q.py",
    "verify_padic_coleman_koenigs_six_descent.py",
    "verify_elliptic_mittag_leffler_chirpz.py",
    "verify_genus2_apolar_bft_isogenies.py",
    "verify_gauss_manin_buium_witt_heat.py",
    "verify_sigma_roabp_plucker_grassmannian_monodromy.py",
    "verify_twisted_fermat_hessian_kummer_isogeny.py",
    "verify_secant_vpips_projective_walsh_solinas.py",
    "verify_boolean_sign_pencils_rank2_cauchy.py",
    "verify_global_langlands_function_fields_audit.py",
    "verify_gauss_manin_lcm_witt_carries_monodromy.py",
    "verify_constantterm_gln_challenge_spec.py",
    "verify_gln_rh_cone_and_arena_capacity.py",
    "verify_con_ron_31bit_tannakian_and_exceptional_langlands.py",
    "verify_cross_repo_d13f23b7_c4_hodge_and_permanent_abp.py",
    "verify_nonpotential_mfg_master.py",
    "verify_higher_dim_mfg_pfaffian_reciprocal_dini.py",
    "verify_information_bressan_majorminor_nash.py",
    "verify_split_reductive_langlands_dicyclic_and_residual.py",
    "verify_superpolynomial_border_permanent_and_jets.py",
    "verify_strassen_border_vp_and_hierarchy.py",
    "verify_stock_mathlib_gln_unwrapping_and_quasisplit.py",
    "verify_elliptic_miller_shift_cocycles.py",
    "verify_fejer_lang_weil_character_deciders.py",
    "verify_liuxiv_2612_0205_v3_audit_and_spine.py",
    "verify_radix_popcount_carry_coin_weighing.py",
    "verify_nonabelian_symmetric_space_butterflies.py",
]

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
    "lean_bundle/nonpotential_mfg_master_vortex_sheets/*.lean",
    "lean_bundle/higher_dim_mfg_pfaffian_reciprocal_dini/*.lean",
    "lean_bundle/information_bressan_majorminor_nash/*.lean",
    "lean_bundle/split_reductive_langlands_dicyclic_and_residual/*.lean",
    "lean_bundle/superpolynomial_border_permanent_and_jets/*.lean",
    "lean_bundle/elliptic_miller_shift_cocycles/*.lean",
    "lean_bundle/fejer_lang_weil_character_deciders/*.lean",
    "lean_bundle/radix_popcount_carry_coin_weighing/*.lean",
    "lean_bundle/nonabelian_symmetric_space_butterflies/*.lean",
]


def find_lean_binary() -> str | None:
    env_bin = os.environ.get("LEAN")
    if env_bin and Path(env_bin).exists():
        return env_bin
    which_bin = shutil.which("lean")
    if which_bin:
        return which_bin
    elan_bin = Path.home() / ".elan" / "bin" / "lean"
    if elan_bin.exists():
        return str(elan_bin)
    return None


def main() -> int:
    parser = argparse.ArgumentParser(description="Run ProjectDXAI/math verifiers.")
    parser.add_argument("--python-only", action="store_true", help="Run only the 55 Python certificate scripts.")
    parser.add_argument("--lean-only", action="store_true", help="Run only the 354 zero-import Lean 4 modules.")
    parser.add_argument("--multikernel", action="store_true", help="Also run the 5-checker Lean audit.")
    args = parser.parse_args()

    t_start = time.perf_counter()

    if not args.python_only:
        lean_bin = find_lean_binary()
        if not lean_bin:
            raise RuntimeError("Could not find `lean` binary (set LEAN=/path/to/lean or pass --python-only).")
        lean_files: list[Path] = []
        for pat in LEAN_PATTERNS:
            lean_files.extend(sorted(REPO_ROOT.glob(pat)))
        if len(lean_files) != 354:
            raise RuntimeError(f"Expected 354 Lean modules, found {len(lean_files)}.")
        print(f"=== Replaying {len(lean_files)} standalone zero-import Lean 4 modules ({lean_bin}) ===")
        for idx, lf in enumerate(lean_files, 1):
            rel = lf.relative_to(REPO_ROOT)
            t0 = time.perf_counter()
            subprocess.run([lean_bin, str(lf)], cwd=REPO_ROOT, check=True)
            dt = time.perf_counter() - t0
            print(f"  [{idx:02d}/{len(lean_files)}] PASS {rel} ({dt:.2f}s)")

    if not args.lean_only:
        print(f"=== Running {len(PYTHON_VERIFIERS)} deterministic Python certificate verifiers ===")
        for idx, script_name in enumerate(PYTHON_VERIFIERS, 1):
            script_path = VERIFIER_DIR / script_name
            t0 = time.perf_counter()
            subprocess.run([sys.executable, "-O", str(script_path)], cwd=REPO_ROOT, check=True, stdout=subprocess.DEVNULL)
            dt = time.perf_counter() - t0
            print(f"  [{idx:02d}/{len(PYTHON_VERIFIERS)}] PASS verifiers/{script_name} ({dt:.2f}s)")

    if args.multikernel:
        print("=== Running 5-checker Lean audit (lean, paranoid, con-leche, con-ron, nanoda) ===")
        subprocess.run([sys.executable, "-O", str(VERIFIER_DIR / "verify_multikernel.py")], cwd=REPO_ROOT, check=True)

    total_dt = time.perf_counter() - t_start
    print(f"ALL VERIFICATION SUITES PASSED in {total_dt:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
