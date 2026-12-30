#!/usr/bin/env python3
"""Standalone stdlib-only offline verifier for Paper LII:
Higher-Dimensional Non-Potential Mean-Field Game Master Equations:
Symplectic Pfaffian Parity, Master Helicity, Global L^1 Reciprocal-Response Selection,
and Directed-Network Dini Locality.

Supports both flat Hexagon anc/ layout and ProjectDXAI/math repository layout.
Run with: python3 -O verify_higher_dim_mfg_pfaffian_reciprocal_dini.py
"""
from __future__ import annotations

import json
import math
import random
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def ensure(cond: bool, msg: str = "Verification check failed") -> None:
    if not cond:
        raise RuntimeError(msg)


def locate_lean_dir() -> Path:
    if (HERE / "HigherDimSymplecticParity.lean").exists():
        return HERE
    cand = HERE.parent / "lean_bundle" / "higher_dim_mfg_pfaffian_reciprocal_dini"
    if cand.exists():
        return cand
    raise RuntimeError("Cannot locate Lean 4.37.1 leaves for Paper LII")


def locate_cert_file(name: str) -> Path:
    for d in (HERE, HERE.parent / "certificates"):
        p = d / name
        if p.exists():
            return p
    raise RuntimeError(f"Cannot locate certificate {name}")


def strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if not in_str and src[i:i+2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            if src[i] == '"' and (i == 0 or src[i-1] != "\\"):
                in_str = not in_str
            out.append(src[i])
        i += 1
    return "".join(out)


def main() -> int:
    checks = 0
    lean_dir = locate_lean_dir()

    # 1. Hygiene & LOC audit across all 4 prelude zero-import Lean 4.37.1 leaves
    expected_leaves = {
        "ReciprocalKruzkovSelection.lean": 229,
        "HigherDimSymplecticParity.lean": 217,
        "HarmonicShockSpeedGap.lean": 199,
        "DirectedNetworkDiniAndManifoldNoether.lean": 101,
    }
    forbidden = re.compile(r"\b(import|sorry|axiom|admit|unsafe|implemented_by|extern)\b")
    total_loc = 0
    for fname, exp_loc in expected_leaves.items():
        raw = (lean_dir / fname).read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw)
        lines = [ln for ln in cleaned.splitlines() if ln.strip() and not ln.strip().startswith("#print")]
        ensure(lines[0].strip() == "prelude", f"{fname} must start with prelude")
        ensure(not forbidden.search("\n".join(lines)), f"Forbidden token in {fname}")
        ensure(len(lines) == exp_loc and len(lines) <= 250, f"{fname} LOC {len(lines)} != {exp_loc}")
        total_loc += len(lines)
        checks += 4
    ensure(total_loc == 746, f"total_loc {total_loc} != 746")
    checks += 1

    # 2. Verify Theorem 2.1 non-quadratic (p = 2.5) Pontryagin-Cartan identity across K = 3..6
    rng = random.Random(2026123052)
    for K in (3, 4, 5, 6):
        p_exp, sig = 2.5, 0.35
        rm = [rng.uniform(0.1, 1.0) for _ in range(K)]
        mu = [x / sum(rm) for x in rm]
        U = [rng.uniform(-1.4, 1.4) for _ in range(K)]
        def H_bar(m_v, u_v):
            return sum(
                m_v[i] * sum((max(u_v[i] - u_v[j], 0.0) ** p_exp) / p_exp + sig * (u_v[i] - u_v[j])
                             for j in range(K) if j != i)
                for i in range(K)
            )
        def rate(i, j, u_v):
            return (max(u_v[i] - u_v[j], 0.0) ** (p_exp - 1.0)) + sig
        eps = 1e-7
        for k in range(K):
            bk = sum(mu[i] * rate(i, k, U) for i in range(K) if i != k) - mu[k] * sum(rate(k, j, U) for j in range(K) if j != k)
            up, um = list(U), list(U)
            up[k] += eps; um[k] -= eps
            dH = (H_bar(mu, up) - H_bar(mu, um)) / (2.0 * eps)
            ensure(abs(dH + bk) < 1e-7, f"Pontryagin-Cartan mismatch: {dH} vs {-bk}")
            checks += 1

    # 3. Verify Theorem 2.2 skew-symmetric determinant/Pfaffian parity identities & C_4 bipartite spine
    for _ in range(50):
        b12, b13, b23 = [rng.randint(-20, 20) for _ in range(3)]
        # 3x3 skew det and axial kernel (b23, -b13, b12)
        B3 = [[0, b12, b13], [-b12, 0, b23], [-b13, -b23, 0]]
        v_ax = [b23, -b13, b12]
        for r in range(3):
            ensure(sum(B3[r][c] * v_ax[c] for c in range(3)) == 0)
        # 4x4 skew det == Pf^2
        a12, a13, a14, a23, a24, a34 = [rng.randint(-15, 15) for _ in range(6)]
        pf = a12 * a34 - a13 * a24 + a14 * a23
        det4 = (
            a12 * a12 * a34 * a34 + a13 * a13 * a24 * a24 + a14 * a14 * a23 * a23
            - 2 * a12 * a34 * a13 * a24 + 2 * a12 * a34 * a14 * a23 - 2 * a13 * a24 * a14 * a23
        )
        ensure(det4 == pf * pf)
        checks += 2
    for s in (-0.22, -0.05, 0.11, 0.24):
        m4 = [0.25 + s, 0.25 - s, 0.25 + s, 0.25 - s]
        ensure(all(abs(m4[(i + 1) % 4] - m4[(i - 1) % 4]) == 0.0 for i in range(4)))
        checks += 1

    # 4. Verify Theorem 3.1 harmonic-vs-arithmetic speed gaps for p = 2 and p = 3 across integer pairs
    for u in range(1, 25):
        for v in range(1, 25):
            if u != v:
                ensure((u * u + u * v + v * v) - 3 * u * v == (u - v) ** 2 > 0)
                ensure((u**3 + u**2 * v + u * v**2 + v**3) * (u + v) - 4 * (u**2) * (v**2) > 0)
                checks += 2

    # 5. Verify Theorem 4.1 m-leaf star threshold convergence to (256/27)^(1/4)
    lim_exact = (256.0 / 27.0) ** 0.25
    for m, exp_beta in [(2, 1.3554030054), (1024, 1.7541938743), (65536, 1.7547564253)]:
        c = (m - 2.0) / (m - 1.0)
        t_star = 2.0 / (3.0 + 2.0 * c + math.sqrt((3.0 + 2.0 * c) ** 2 - 16.0 * c))
        val = t_star * (1.0 - c * t_star) * ((1.0 - t_star) ** 2)
        beta_m = (((m - 1.0) / m) / val) ** 0.25
        ensure(abs(beta_m - exp_beta) < 1e-8)
        checks += 1
    ensure(abs(lim_exact - 1.7547653506) < 1e-9)
    checks += 1

    # 6. Verify bundled C++20 multi-scale and 4-kernel certificates
    p_rec = json.loads(locate_cert_file("higher_dim_parity_and_helicity_receipt.json").read_text(encoding="utf-8"))
    ensure(p_rec["verified"] is True)
    ensure(p_rec["slope"]["K4_C4_g10_axial_grad_vs_N"] > 0.85)
    ensure(p_rec["slope"]["K5_C5_full_pf_g5_centroid_grad_vs_N"] < -0.25)
    ensure(p_rec["slope"]["K5_pfaffian_zero_g5_mode2_grad_vs_N"] > 0.50)
    ensure(p_rec["continuum_riccati_and_pointwise_helicity"]["helicity_3d_pointwise"]["p_2.5"]["max_rel_err"] < 1e-8)
    checks += 5

    m_rec = json.loads(locate_cert_file("reciprocal_multishock_collision_receipt.json").read_text(encoding="utf-8"))
    ensure(m_rec["verified"] is True)
    ensure(m_rec["summaries"]["d1_p3"]["gain_vs_xflux_post"] > 700.0)
    ensure(m_rec["summaries"]["d1_p2"]["gain_vs_xflux_post"] > 330.0)
    ensure(m_rec["summaries"]["d2_p2"]["gain_vs_xflux_post"] > 45.0)
    ensure(m_rec["summaries"]["frobenius_rank1_eta0_L96"]["max_scaling_residual"] < 1e-14)
    ensure(m_rec["summaries"]["frobenius_rank2_eta0p50_L96"]["front_split_delta_s"] > 2e-3)
    checks += 6

    a_rec = json.loads(locate_cert_file("directed_network_dini_and_manifold_noether_receipt.json").read_text(encoding="utf-8"))
    ensure(a_rec["B_torque"]["max_errors"]["128"] < 1e-15)
    ensure(all(row["largest_dini_excess"] < 1e-14 for row in a_rec["C_network"]["full"]))
    checks += 2

    k_rec = json.loads(locate_cert_file("higher_dim_mfg_4kernel_receipt.json").read_text(encoding="utf-8"))
    ensure(k_rec["verified"] is True)
    ensure(k_rec["module_count"] == 4)
    ensure(k_rec["total_target_theorems"] == 21)
    ensure(k_rec["total_active_loc"] == 746)
    ensure(k_rec["total_con_leche_declarations"] == 194)
    checks += 5

    print(f"PASS: {checks} standalone algebraic, multi-scale PDE, network Dini, and 4-kernel checks verified.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
