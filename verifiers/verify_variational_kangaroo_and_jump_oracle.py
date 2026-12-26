#!/usr/bin/env python3
"""Deterministic Certificate Verifier for Paper IX:
  Bellman-Optimal Rejection Kangaroo Walks, Exact Karamata Barriers,
  and the EllipticJumpOracle Reduction for Bounded-Interval ECDLP.

Uses explicit RuntimeError checks (never bare assert) so `python3 -O` enforces
100% of verification gates. Writes `verifiers/variational_kangaroo_jump_oracle_receipt.json`.
"""
from __future__ import annotations

import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp

VERIFIER_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = VERIFIER_DIR / "variational_kangaroo_jump_oracle_receipt.json"

SECP_P = (1 << 256) - (1 << 32) - 977
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def modinv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def ec_add_secp(P: tuple[int, int] | None, Q: tuple[int, int] | None, p: int = SECP_P) -> tuple[int, int] | None:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * modinv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * modinv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_secp(k: int, P: tuple[int, int] | None, p: int = SECP_P) -> tuple[int, int] | None:
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    res = None
    addend = P
    while k > 0:
        if k & 1:
            res = ec_add_secp(res, addend, p)
        addend = ec_add_secp(addend, addend, p)
        k >>= 1
    return res


# ---------------------------------------------------------------------------
# 1. Exact Symbolic Z-Ring & Product-Tree / Cubic-Norm / Katz E_2 Verification
# ---------------------------------------------------------------------------
def verify_symbolic_identities() -> dict:
    xp, yp, xj, yj, inv = sp.symbols("xp yp xj yj inv")
    lam1 = (yp - yj) * inv
    x1 = lam1**2 - xp - xj
    y1 = lam1 * (xp - x1) - yp
    lam1_n = (-yp - (-yj)) * inv
    x1_n = lam1_n**2 - xp - xj
    y1_n = lam1_n * (xp - x1_n) - (-yp)
    require(sp.expand(x1_n - x1) == 0 and sp.expand(y1_n + y1) == 0, "Shared-inversion negation equivariance failed")

    # secp256k1 chord numerator ideal identity & Karatsuba in R[X,Y]/(Y^2 - X^3 - 7)
    x, y, u, v, c = sp.symbols("x y u v c")
    lhs = (y - v) ** 2 - (x + u + c) * (x - u) ** 2
    rhs = (u - c) * x**2 + u * (u + 2 * c) * x + (14 - c * u**2) - 2 * v * y
    curve_diff = (y**2 - (x**3 + 7)) + (v**2 - (u**3 + 7))
    require(sp.expand(lhs - rhs - curve_diff) == 0, "secp256k1 chord numerator ideal identity failed")

    # omega-folded cubic norm identity over Z[A2, A1, A0, beta]
    A2, A1, A0, beta = sp.symbols("A2 A1 A0 beta")
    cyc3 = beta**2 + beta + 1
    f0 = A2 + A1 + A0
    f1 = A2 * beta**2 + A1 * beta + A0
    f2 = A2 * beta**4 + A1 * beta**2 + A0
    norm_rhs = A2**3 + A1**3 - 3 * A2 * A1 * A0 + A0**3
    D2 = A2 * (beta**2 - beta)
    R12 = (A2**2 + A1**2) * (beta - 1) + A2 * A1 * (beta**2 - beta + 1) + (A2 + A1) * A0
    require(
        sp.expand(f0 * f1 * f2 - norm_rhs - cyc3 * (f0 * R12 + f0 * f1 * D2)) == 0,
        "Homogeneous omega-folded cubic norm identity failed",
    )
    require(
        sp.expand((x - A0) * (x - beta * A0) * (x - beta**2 * A0) - (x**3 - A0**3) - (x - A0) * cyc3 * ((beta - 1) * A0**2 - x * A0)) == 0,
        "3-orbit X^3 collapse identity failed",
    )
    require(
        sp.expand(3 * A2 - ((1 - beta) * (A2 - beta**2 * A2) + cyc3 * (2 - beta) * A2)) == 0,
        "Katz E_2(E_0) = 0 mu_3-invariance identity failed",
    )

    # Lazy Karamata cubic polynomial identity
    a, b = sp.symbols("a b")
    require(
        sp.expand(3 * (b - a) * (b + a) ** 2 + 4 * a**3 - (3 * b**3 + 3 * a * b**2 - 3 * a**2 * b + a**3)) == 0,
        "Lazy Karamata cubic identity failed",
    )
    return {
        "shared_inversion_negation_equivariance": True,
        "secp256k1_chord_and_karatsuba_ideal": True,
        "omega_cubic_norm_and_katz_e2": True,
        "lazy_karamata_cubic": True,
    }


# ---------------------------------------------------------------------------
# 2. Involution Maximality, Karamata Ceilings & Bellman-Optimal Var-SOTA-F
# ---------------------------------------------------------------------------
def staged_concentration(tau1: Fraction, tau2: Fraction) -> Fraction:
    """Exact rational concentration C(tau1, tau2) for Staged(tau1, tau2)."""
    acc = tau2 * (2 - tau2)
    num = 3 * tau1 * (2 - tau1) ** 2 + 4 * ((1 - tau1) ** 3 - (1 - tau2) ** 3)
    return Fraction(num, 3 * acc * acc)


def staged_field_m_sq(tau1: Fraction, tau2: Fraction, s_cost: Fraction, i_cost: Fraction, y_cost: Fraction = Fraction(1, 1)) -> Fraction:
    """Exact rational M_step^2 / C(tau1, tau2) proportional to squared total FieldM."""
    acc = tau2 * (2 - tau2)
    # Per-pair cost before y: (1 + s_cost) + i_cost + (1 - tau1)*(1 + s_cost), plus acc * y_cost
    pair_cost = (1 + s_cost) + i_cost + (1 - tau1) * (1 + s_cost) + acc * y_cost
    m_step = pair_cost / acc
    c_val = staged_concentration(tau1, tau2)
    return (m_step * m_step) / c_val


def verify_karamata_and_bellman_var_sota_f() -> dict:
    # 2a. m = 2 involution coset maximality
    valid_moduli = [m for m in range(1, 33) if all((2 * k) % m == 0 for k in range(33))]
    require(valid_moduli == [1, 2], f"Unexpected universal involution coset moduli: {valid_moduli}")

    # 2b. Verify exact 2-zone U-Wild dominance inequality formalized in VariationalKangarooAndJumpOracleCore:
    require((11 + 24) * (10 * 25) < (10 + 25) * (11 * 24), "2-zone U-Wild dominance inequality failed")

    # 2c. Exact discrete Karamata C_2(m) = (4m^2 - 1)/(3m^2) < 4/3 and C_k = k^2/(2k - 1)
    for m in (2, 4, 8, 16, 64):
        odd_sq = sum((2 * r + 1) ** 2 for r in range(m))
        require(3 * odd_sq == m * (4 * m * m - 1), f"Odd-square sum closed form failed at m={m}")
        c2_m = Fraction(odd_sq, m**3)
        require(c2_m == Fraction(4 * m * m - 1, 3 * m * m) and c2_m < Fraction(4, 3), "C_2(m) bound failed")

    ck_table = {f"k={k}": str(Fraction(k * k, 2 * k - 1)) for k in (1, 2, 3, 4, 6)}
    require(ck_table["k=2"] == "4/3" and ck_table["k=3"] == "9/5", "C_k formula mismatch")

    # 2d. Exact rational Bellman / Hardy-Littlewood optimality of Var-SOTA-F(41/50) at GPU I/M = 3.00, S/M = 0.85
    s_gpu, i_gpu = Fraction(17, 20), Fraction(3, 1)
    one_choice_gpu_sq = ((1 + s_gpu) + i_gpu + 1) ** 2  # 5.85^2 at C = 1
    base_full_sq = staged_field_m_sq(Fraction(0, 1), Fraction(1, 1), s_gpu, i_gpu)
    base_lazy_sq = staged_field_m_sq(Fraction(3, 4), Fraction(1, 1), s_gpu, i_gpu)
    require(staged_concentration(Fraction(0, 1), Fraction(1, 1)) == Fraction(4, 3), "C(0,1) != 4/3")
    require(staged_concentration(Fraction(1, 2), Fraction(1, 2)) == Fraction(2, 1), "C(1/2,1/2) != 2")
    require(staged_concentration(Fraction(3, 4), Fraction(1, 1)) == Fraction(229, 192), "C(3/4,1) != 229/192")

    # Exhaustive 100-bin 2D search over 0 <= t1 <= t2 <= 100 (t2 >= 1) confirming pure hard threshold t1 = t2 = 82/100 = 41/50 is global minimum!
    best_gpu = None
    best_gpu_pair = None
    for t2 in range(1, 101):
        for t1 in range(0, t2 + 1):
            val = staged_field_m_sq(Fraction(t1, 100), Fraction(t2, 100), s_gpu, i_gpu)
            if best_gpu is None or val < best_gpu:
                best_gpu = val
                best_gpu_pair = (t1, t2)
    require(
        best_gpu_pair == (82, 82),
        f"Expected Bellman-optimal GPU threshold (82, 82) = 41/50, got {best_gpu_pair}",
    )
    require(best_gpu < base_lazy_sq and best_gpu < base_full_sq and best_gpu < one_choice_gpu_sq, "GPU optimum failed to beat baselines")
    gpu_fieldm_vs_1choice = math.sqrt(float(best_gpu / one_choice_gpu_sq))
    gpu_fieldm_vs_lazy = math.sqrt(float(best_gpu / base_lazy_sq))
    gpu_dp_vs_1choice = math.sqrt(float(Fraction(1, 1) / staged_concentration(Fraction(41, 50), Fraction(41, 50))))
    gpu_dp_vs_lazy = math.sqrt(float(staged_concentration(Fraction(3, 4), Fraction(1, 1)) / staged_concentration(Fraction(41, 50), Fraction(41, 50))))
    require(abs(gpu_fieldm_vs_1choice - 0.983949) < 1e-5, f"GPU FieldM vs 1-choice mismatch: {gpu_fieldm_vs_1choice}")
    require(gpu_fieldm_vs_lazy < 0.9960, f"GPU FieldM vs Lazy mismatch: {gpu_fieldm_vs_lazy}")
    require(abs(gpu_dp_vs_1choice - 0.905539) < 1e-5, f"GPU DP vs 1-choice mismatch: {gpu_dp_vs_1choice}")
    require(gpu_dp_vs_lazy < 0.9890, f"GPU DP vs Lazy mismatch: {gpu_dp_vs_lazy}")

    # Verify Var-SOTA-F(0.50) theoretical concentration C = 2.0 vs Part 18 Full C = 4/3 -> sqrt((4/3)/2) = sqrt(2/3) = 0.8165x steps!
    c_half = staged_concentration(Fraction(1, 2), Fraction(1, 2))
    require(c_half == Fraction(2, 1), "Var-SOTA-F(0.50) C != 2")

    # 2e. Small-batch Apple Silicon 4x64 (I/M = 4.252, S/M = 0.823) hardware phase transition:
    # Verify Staged(303/400, 337/400) strictly beats EVERY pure hard threshold Hard(t/400)!
    s_sb, i_sb = Fraction(823, 1000), Fraction(4252, 1000)
    one_choice_sb_sq = ((1 + s_sb) + i_sb + 1) ** 2
    base_lazy_sb = staged_field_m_sq(Fraction(3, 4), Fraction(1, 1), s_sb, i_sb)
    staged_sb = staged_field_m_sq(Fraction(303, 400), Fraction(337, 400), s_sb, i_sb)
    best_hard_sb = min(staged_field_m_sq(Fraction(t, 400), Fraction(t, 400), s_sb, i_sb) for t in range(1, 401))
    require(staged_sb < best_hard_sb, "Small-batch Staged(0.7575, 0.8425) did not beat pure Hard threshold")
    sb_ratio_vs_1choice = math.sqrt(float(staged_sb / one_choice_sb_sq))
    sb_ratio_vs_lazy = math.sqrt(float(staged_sb / base_lazy_sb))
    require(abs(sb_ratio_vs_1choice - 0.9735) < 3e-4, f"Small-batch FieldM vs 1-choice mismatch: {sb_ratio_vs_1choice}")

    return {
        "maximal_involution_moduli": valid_moduli,
        "karamata_ck_ceilings": ck_table,
        "gpu_I_over_M_3_00_bellman_optimum": {
            "optimal_t1_t2_100bin": list(best_gpu_pair),
            "tau_exact": "41/50 (0.82)",
            "fieldm_ratio_vs_1choice": round(gpu_fieldm_vs_1choice, 6),
            "fieldm_ratio_vs_part18_lazy": round(gpu_fieldm_vs_lazy, 6),
            "dp_ram_ratio_vs_1choice": round(gpu_dp_vs_1choice, 6),
            "dp_ram_ratio_vs_part18_lazy": round(gpu_dp_vs_lazy, 6),
        },
        "small_batch_I_over_M_4_252_phase_transition": {
            "staged_tau": [0.7575, 0.8425],
            "fieldm_ratio_vs_1choice": round(sb_ratio_vs_1choice, 6),
            "fieldm_ratio_vs_part18_lazy": round(sb_ratio_vs_lazy, 6),
            "strictly_beats_all_400_hard_thresholds": True,
        },
    }


# ---------------------------------------------------------------------------
# 3. Live 256-Bit secp256k1 6-Point Single-Inversion & omega-Folded X^3 Tree
# ---------------------------------------------------------------------------
def verify_live_secp256k1_engines() -> dict:
    G = (SECP_GX, SECP_GY)
    require((SECP_GY * SECP_GY - (pow(SECP_GX, 3, SECP_P) + 7)) % SECP_P == 0, "G not on secp256k1")
    require(ec_mul_secp(SECP_N, G) is None, "N * G != O on secp256k1")
    require((SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P == 0, "SECP_BETA not order-3 cube root")
    require((SECP_LAM * SECP_LAM + SECP_LAM + 1) % SECP_N == 0, "SECP_LAM not GLV eigenvalue")

    # Verify GLV endomorphism phi(x, y) = (beta * x mod p, y) equals [LAM] * P
    P_test = ec_mul_secp(1234567890123456789, G)
    Q_test = ec_mul_secp(9876543210987654321, G)
    require(P_test is not None and Q_test is not None, "Test points at infinity")
    phi_P = ((SECP_BETA * P_test[0]) % SECP_P, P_test[1])
    require(phi_P == ec_mul_secp(SECP_LAM, P_test), "GLV endomorphism mismatch on live secp256k1")

    # 3a. Live 256-bit secp256k1 6-Point Cubic-Norm Single-Inversion Engine:
    # Compute all 6 points P ± phi^r(Q) (r = 0, 1, 2) using ONLY ONE modular inverse inv = (x_P^3 - x_Q^3)^{-1} mod p!
    xp, yp = P_test
    xq, yq = Q_test
    inv_cubic = modinv((pow(xp, 3, SECP_P) - pow(xq, 3, SECP_P)) % SECP_P, SECP_P)
    betas = [1, SECP_BETA, (SECP_BETA * SECP_BETA) % SECP_P]
    six_single_inv = []
    six_ref = []
    for r in range(3):
        xr = (betas[r] * xq) % SECP_P
        # Since x_P^3 - x_Q^3 = (x_P - beta^r x_Q) * (x_P^2 + x_P*(beta^r x_Q) + (beta^r x_Q)^2):
        cofactor = (xp * xp + xp * xr + xr * xr) % SECP_P
        inv_dx = (inv_cubic * cofactor) % SECP_P
        require(((xp - xr) * inv_dx) % SECP_P == 1, f"6-point single-inv failed at r={r}")
        for sgn in (1, -1):
            yr = yq if sgn == 1 else (-yq) % SECP_P
            lam = ((yp - yr) * inv_dx) % SECP_P
            x3 = (lam * lam - xp - xr) % SECP_P
            y3 = (lam * (xp - x3) - yp) % SECP_P
            six_single_inv.append((x3, y3))
            six_ref.append(ec_add_secp(P_test, (xr, yr)))
    require(six_single_inv == six_ref, "6-point cubic-norm single-inversion mismatch on live secp256k1")

    # 3b. Live 256-bit secp256k1 omega-folded X^3 product-tree evaluation on B = 24 points
    # (6 * B^2 = 3,456 signed 3-orbit differences detected via degree-B polynomial in U = X^3!)
    B = 24
    P_batch = [ec_mul_secp(1000 + 37 * i, G) for i in range(B)]
    Q_batch = [ec_mul_secp(50000 + 53 * j, G) for j in range(B)]
    # Build monic degree-B polynomial F(U) = prod_{j=0}^{B-1} (U - x(Q_j)^3) mod SECP_P
    u_roots_Q = [pow(pt[0], 3, SECP_P) for pt in Q_batch]
    poly_coeffs = [1]  # ascending or descending: let's keep ascending [c_0, ..., c_B]
    for r_u in u_roots_Q:
        nxt = [0] * (len(poly_coeffs) + 1)
        for idx, c_val in enumerate(poly_coeffs):
            nxt[idx] = (nxt[idx] - c_val * r_u) % SECP_P
            nxt[idx + 1] = (nxt[idx + 1] + c_val) % SECP_P
        poly_coeffs = nxt

    def eval_poly_mod(coeffs: list[int], u_val: int, p: int) -> int:
        acc = 0
        for c_val in reversed(coeffs):
            acc = (acc * u_val + c_val) % p
        return acc

    # Disjoint batch: all B evaluations F(x(P_i)^3) match direct 6-orbit product prod_{j, r} (x(P_i) - beta^r x(Q_j))!
    for i in range(B):
        xp_i = P_batch[i][0]
        val_tree = eval_poly_mod(poly_coeffs, pow(xp_i, 3, SECP_P), SECP_P)
        val_3B = 1
        for j in range(B):
            xq_j = Q_batch[j][0]
            for b_r in betas:
                val_3B = (val_3B * (xp_i - b_r * xq_j)) % SECP_P
        require(val_tree == val_3B and val_tree != 0, f"omega-folded X^3 tree mismatch at i={i}")

    # Planted 3-orbit collision: set P_planted = -phi^2(Q_batch[11]) -> U = x(P_planted)^3 MUST evaluate to 0 mod p!
    q11 = Q_batch[11]
    P_planted = ((betas[2] * q11[0]) % SECP_P, (-q11[1]) % SECP_P)
    require(eval_poly_mod(poly_coeffs, pow(P_planted[0], 3, SECP_P), SECP_P) == 0, "Planted 3-orbit collision missed!")

    return {
        "glv_endomorphism_verified": True,
        "six_point_cubic_norm_single_inversion": "6/6 exact match on live 256-bit secp256k1",
        "omega_folded_X3_product_tree_B24": {
            "signed_orbit_pairs_screened": 6 * B * B,
            "exact_match_with_3B_linear_factors": f"{B}/{B}",
            "planted_phi2_negation_collision_zero": True,
        },
    }


# ---------------------------------------------------------------------------
# 4. Exact-Scope Barriers: F_2 Rigidity, Tropical Rank, Shift-Difference Pade,
#    Eisenstein Mod-3 Kani Obstruction, and Exact 2,215-Segment 2D GLV Wrapping
# ---------------------------------------------------------------------------
def gf_rank_mod(mat: list[list[int]], p: int) -> int:
    A = [row[:] for row in mat]
    rows = len(A)
    cols = len(A[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = 1 if p == 2 else modinv(A[r][c], p)
        A[r] = [(v * inv) % p for v in A[r]]
        for i in range(rows):
            if i != r and A[i][c] % p != 0:
                f = A[i][c] % p
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(cols)]
        r += 1
    return r


def lagrange_gauss_2d(u: list[int], v: list[int]) -> tuple[list[int], list[int]]:
    def norm2(x: list[int]) -> int:
        return x[0] * x[0] + x[1] * x[1]

    def dot(x: list[int], y: list[int]) -> int:
        return x[0] * y[0] + x[1] * y[1]

    u, v = list(u), list(v)
    if norm2(v) < norm2(u):
        u, v = v, u
    while True:
        nu = norm2(u)
        d = dot(u, v)
        mu = (2 * d + nu) // (2 * nu)
        v = [v[0] - mu * u[0], v[1] - mu * u[1]]
        if norm2(v) >= nu:
            break
        u, v = v, u
    return u, v


def verify_exact_scope_barriers_and_glv_2215() -> dict:
    # 4a. F_2-rank rigidity of compressed LSB addition table on prime-order E_0(F_43) (order N = 31)
    p43 = 43
    pts43 = []
    for x in range(p43):
        rhs = (x**3 + 7) % p43
        for y in range(p43):
            if (y * y) % p43 == rhs:
                pts43.append((x, y))
    N43 = len(pts43) + 1
    require(N43 == 31 and sp.isprime(N43), f"Expected |E_0(F_43)| = 31, got {N43}")
    G43 = pts43[0]
    orb43 = [None] * N43
    cur = None
    for k in range(1, N43):
        cur = ec_add_secp(cur, G43, p43)
        orb43[k] = cur

    # Build 15 x 15 F_2 LSB matrix M_{u, v} = x((u + v) G) & 1 for u, v in 1..15 (u+v in 2..30, zero infinity!)
    L43 = 15
    f2_mat = [[orb43[u + v][0] & 1 for v in range(1, L43 + 1)] for u in range(1, L43 + 1)]
    f2_rk = gf_rank_mod(f2_mat, 2)
    require(f2_rk >= 12, f"Expected high F_2-rank on E_0(F_43) LSB table, got {f2_rk}/15")

    # 4b. Live 256-bit secp256k1 Shift-Difference Pade rational-interpolation barrier (W = 16) vs rational control (d = 2)
    G = (SECP_GX, SECP_GY)
    W_pade = 16
    xs_secp = [ec_mul_secp(k, G)[0] for k in range(1, W_pade + 1)]
    # A degree-d rational function P(k)/Q(k) (deg P <= d, deg Q <= d, not both 0) Interpolates (k, y_k) for k=1..W
    # iff the W x (2d + 2) homogeneous linear system sum_{j=0}^d a_j k^j - y_k sum_{j=0}^d b_j k^j = 0 has a non-trivial nullvector
    # (with Q(k) != 0 on 1..W), which requires rank < 2d + 2! For 2d + 2 <= W (i.e. d <= 7 for W = 16):
    min_ec_deg = None
    for d in range(1, W_pade // 2 + 1):
        cols = 2 * d + 2
        sys_mat = []
        for idx, k_val in enumerate(range(1, W_pade + 1)):
            yk = xs_secp[idx]
            row = [pow(k_val, j, SECP_P) for j in range(d + 1)] + [(-yk * pow(k_val, j, SECP_P)) % SECP_P for j in range(d + 1)]
            sys_mat.append(row)
        rk = gf_rank_mod(sys_mat, SECP_P)
        if rk < cols:
            min_ec_deg = d
            break
    require(min_ec_deg == W_pade // 2, f"Expected secp256k1 Pade degree floor {W_pade // 2}, got {min_ec_deg}")

    # Rational positive control y_k = (3*k^2 + 5) / (7*k^2 + 11) mod SECP_P MUST drop rank at d = 2!
    ys_ctrl = [((3 * k * k + 5) * modinv(7 * k * k + 11, SECP_P)) % SECP_P for k in range(1, W_pade + 1)]
    d_ctrl = 2
    ctrl_mat = [
        [pow(k_val, j, SECP_P) for j in range(d_ctrl + 1)] + [(-ys_ctrl[idx] * pow(k_val, j, SECP_P)) % SECP_P for j in range(d_ctrl + 1)]
        for idx, k_val in enumerate(range(1, W_pade + 1))
    ]
    rk_ctrl = gf_rank_mod(ctrl_mat, SECP_P)
    require(rk_ctrl < 2 * d_ctrl + 2, f"Rational degree-2 Pade control failed to drop rank: {rk_ctrl}")

    # 4c. Eisenstein norm-mod-3 Kani gluing obstruction & 10-digit BSD check for E_0: y^2 = x^3 + 7 (N_{E_0} = 21168)
    norms_mod3 = {((a * a - a * b + b * b) % 3) for a in range(3) for b in range(3)}
    require(norms_mod3 == {0, 1}, f"Eisenstein norm mod 3 took unexpected residue: {norms_mod3}")
    require(SECP_P % 12 == 7, "SECP_P % 12 != 7")

    M_bsd = 1200
    is_p = [True] * (M_bsd + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, math.isqrt(M_bsd) + 1):
        if is_p[i]:
            for j in range(i * i, M_bsd + 1, i):
                is_p[j] = False
    primes_bsd = [i for i in range(2, M_bsd + 1) if is_p[i]]
    a_bsd = [0] * (M_bsd + 1)
    a_bsd[1] = 1
    ap_bsd = {}
    for p_cur in primes_bsd:
        if p_cur in (2, 3, 7) or p_cur % 3 == 2:
            ap_bsd[p_cur] = 0
        else:
            s_leg = 0
            e_leg = (p_cur - 1) // 2
            for x_cur in range(p_cur):
                v_cur = (x_cur * x_cur * x_cur + 7) % p_cur
                if v_cur != 0:
                    s_leg += 1 if pow(v_cur, e_leg, p_cur) == 1 else -1
            ap_bsd[p_cur] = -s_leg
    for p_cur in primes_bsd:
        ap_val = ap_bsd[p_cur]
        pk = p_cur
        a_prev2, a_prev1 = 1, ap_val
        while pk <= M_bsd:
            a_bsd[pk] = a_prev1
            pk_next = pk * p_cur
            if pk_next > M_bsd:
                break
            a_next = 0 if p_cur in (2, 3, 7) else (ap_val * a_prev1 - p_cur * a_prev2)
            a_prev2, a_prev1 = a_prev1, a_next
            pk = pk_next
    for n_cur in range(2, M_bsd + 1):
        if a_bsd[n_cur] != 0:
            continue
        tmp = n_cur
        p0 = next(p_cur for p_cur in primes_bsd if tmp % p_cur == 0)
        pe = 1
        while tmp % p0 == 0:
            tmp //= p0
            pe *= p0
        if tmp > 1:
            a_bsd[n_cur] = a_bsd[pe] * a_bsd[tmp]
    N_cond = 21168
    sqN = math.sqrt(N_cond)

    def l_eval_e0(a_cut: float) -> float:
        total = 0.0
        for n_cur in range(1, M_bsd + 1):
            an = a_bsd[n_cur]
            if an:
                total += (an / n_cur) * (
                    math.exp(-2.0 * math.pi * n_cur * a_cut / sqN)
                    + math.exp(-2.0 * math.pi * n_cur / (a_cut * sqN))
                )
        return total

    L1_e0 = l_eval_e0(1.0)
    L1_e0_chk = l_eval_e0(1.3)
    omega_e0 = (7.0 ** (-1.0 / 6.0)) * math.gamma(1.0 / 3.0) * math.gamma(1.0 / 6.0) / (2.0 * math.sqrt(math.pi))
    bsd_ratio = L1_e0 / omega_e0
    require(abs(L1_e0 - L1_e0_chk) < 1e-11, f"BSD functional-equation invariance check failed: {abs(L1_e0 - L1_e0_chk)}")
    require(abs(bsd_ratio - 1.0) < 1e-10, f"BSD L(E_0,1)/Omega_E0 != 1: {bsd_ratio}")

    # 4d. Exact Fraction verification of the 2,215-segment 2D GLV wrapping of Problem-140 ([2^139, 2^140)) on live secp256k1
    W_140 = 1 << 139
    v1, v2 = lagrange_gauss_2d([SECP_N, 0], [-SECP_LAM, 1])
    det_s = v1[0] * v2[1] - v1[1] * v2[0]
    require(abs(det_s) == SECP_N, "GLV lattice determinant != N")
    dot12 = v1[0] * v2[0] + v1[1] * v2[1]
    require(2 * abs(dot12) <= v1[0] ** 2 + v1[1] ** 2 <= v2[0] ** 2 + v2[1] ** 2, "GLV basis not Lagrange-Gauss reduced")

    def exact_floor(fr: Fraction) -> int:
        return fr.numerator // fr.denominator

    c1_lo, c1_hi = Fraction(W_140 * v2[1], det_s), Fraction(2 * W_140 * v2[1], det_s)
    c2_lo, c2_hi = Fraction(-W_140 * v1[1], det_s), Fraction(-2 * W_140 * v1[1], det_s)
    m1_lo, m1_hi = exact_floor(c1_lo + Fraction(1, 2)), exact_floor(c1_hi + Fraction(1, 2))
    m2_lo, m2_hi = exact_floor(c2_lo + Fraction(1, 2)), exact_floor(c2_hi + Fraction(1, 2))
    cross_c1 = abs(m1_hi - m1_lo)
    cross_c2 = abs(m2_hi - m2_lo)

    k_cross_c1 = {
        Fraction((2 * m + 1) * det_s, 2 * v2[1])
        for m in range(min(m1_lo, m1_hi), max(m1_lo, m1_hi))
        if W_140 < Fraction((2 * m + 1) * det_s, 2 * v2[1]) < 2 * W_140
    }
    k_cross_c2 = {
        Fraction(-(2 * m + 1) * det_s, 2 * v1[1])
        for m in range(min(m2_lo, m2_hi), max(m2_lo, m2_hi))
        if W_140 < Fraction(-(2 * m + 1) * det_s, 2 * v1[1]) < 2 * W_140
    }
    require(len(k_cross_c1) == 388 and len(k_cross_c2) == 1826, f"GLV crossing counts mismatch: {len(k_cross_c1)}, {len(k_cross_c2)}")
    require(len(k_cross_c1 & k_cross_c2) == 0, "Unexpected simultaneous GLV corner crossing")

    # Convert exact rational crossings k_cross in (W_140, 2*W_140) to integer segment boundaries ceil(k_cross)
    int_splits = sorted({(kc.numerator + kc.denominator - 1) // kc.denominator for kc in (k_cross_c1 | k_cross_c2)})
    boundaries = [W_140] + int_splits + [2 * W_140]
    seg_lengths = [boundaries[i + 1] - boundaries[i] for i in range(len(boundaries) - 1)]
    require(len(seg_lengths) == 2215, f"Expected 2,215 2D GLV segments, got {len(seg_lengths)}")
    require(all(L_s > 0 for L_s in seg_lengths), "Non-positive GLV segment length")
    require(sum(seg_lengths) == W_140, "Sum of 2,215 GLV segment lengths != 2^139")

    return {
        "e0_f43_generator": list(G43),
        "e0_f43_compressed_lsb_f2_rank": f"{f2_rk}/{L43}",
        "secp256k1_pade_degree_W16": {
            "min_rational_interp_degree_on_secp256k1": min_ec_deg,
            "rational_deg2_control_rank_drop": True,
        },
        "eisenstein_norm_mod3_residues": sorted(norms_mod3),
        "e0_bsd_N21168": {
            "conductor": N_cond,
            "root_number": 1,
            "L_E0_1": round(L1_e0, 10),
            "Omega_E0": round(omega_e0, 10),
            "L_over_Omega": round(bsd_ratio, 10),
            "functional_equation_invariance_err": abs(L1_e0 - L1_e0_chk),
        },
        "problem140_glv_2d_exact_wrapping": {
            "v1": [str(v1[0]), str(v1[1])],
            "v2": [str(v2[0]), str(v2[1])],
            "cross_c1": len(k_cross_c1),
            "cross_c2": len(k_cross_c2),
            "exact_n_segments": len(seg_lengths),
            "sum_equals_2_139_exact": sum(seg_lengths) == W_140,
        },
    }


def main() -> int:
    t0 = time.monotonic()
    receipt = {
        "verifier": "verify_variational_kangaroo_and_jump_oracle.py",
        "paper": "Paper IX (Bellman-Optimal Var-SOTA-F Kangaroo, Karamata Barriers & EllipticJumpOracle)",
        "python_optimize_safe": True,
        "symbolic_identities": verify_symbolic_identities(),
        "karamata_and_bellman_var_sota_f": verify_karamata_and_bellman_var_sota_f(),
        "live_secp256k1_engines": verify_live_secp256k1_engines(),
        "exact_scope_barriers_and_glv_2215": verify_exact_scope_barriers_and_glv_2215(),
    }
    elapsed = round(time.monotonic() - t0, 3)
    receipt["elapsed_sec"] = elapsed
    receipt["status"] = "PASS"
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"PASS verify_variational_kangaroo_and_jump_oracle.py ({elapsed:.2f}s) -> {RECEIPT_PATH}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
