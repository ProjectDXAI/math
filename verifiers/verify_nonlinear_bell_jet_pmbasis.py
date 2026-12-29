#!/usr/bin/env python3
"""Deterministic 256-bit Python + SymPy certificate verifier for Paper XVII:
Nonlinear Bell-Jet and Sylvester-Schwarzian Differential-Algebraic Annihilators
for Iterated Power Circuits and Sub-Quadratic Multi-Prime Order-Basis Reconstruction.

Uses explicit RuntimeError checks via `require()` rather than `assert`, so
`python3 -O` executes every symbolic and finite-field check.
Writes `verifiers/nonlinear_bell_jet_pmbasis_receipt.json`.
"""
from __future__ import annotations

import json
from pathlib import Path
import random
import time
from typing import Any

import sympy as sp
from sympy.polys.matrices import DomainMatrix

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
# Canonical public E_7(F_{p_secp}) benchmark point Q_0 (matching Paper XV):
BENCH_QX = 0x1F6A332D3C5C4F2DE2378C012F429CD109BA07D69690C6C701B6BB87860D6640

NTT_PRIMES = [
    2305843009448574977,
    2305843010354544641,
    2305843010555871233,
    2305843010992078849,
    2305843011210182657,
    2305843011310845953,
    2305843011461840897,
    2305843011965157377,
    2305843012401364993,
]
NTT_ROOTS = [3, 12, 3, 13, 3, 3, 3, 3, 5]

VERIFIER_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = VERIFIER_DIR / "nonlinear_bell_jet_pmbasis_receipt.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PAPER XVII VERIFIER FAILED: {msg}")


# =============================================================================
# Core Exact F_p Polynomial, Truncated Power Series, Dense GE, and M-Basis Ops
# =============================================================================

def inv_fp(a: int, mod: int = P_SECP) -> int:
    a %= mod
    require(a != 0, "division by zero in prime field")
    return pow(a, mod - 2, mod)


def sqrt_secp(a: int) -> int:
    a %= P_SECP
    r = pow(a, (P_SECP + 1) // 4, P_SECP)
    require((r * r) % P_SECP == a, "element is not a quadratic residue mod P_SECP")
    return r


def poly_trim(a: list[int], mod: int = P_SECP) -> list[int]:
    out = [x % mod for x in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_deg(a: list[int]) -> int:
    i = len(a) - 1
    while i >= 0 and a[i] == 0:
        i -= 1
    return i


def poly_add(a: list[int], b: list[int], mod: int = P_SECP) -> list[int]:
    n = max(len(a), len(b))
    return poly_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % mod for i in range(n)], mod)


def poly_sub(a: list[int], b: list[int], mod: int = P_SECP) -> list[int]:
    n = max(len(a), len(b))
    return poly_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % mod for i in range(n)], mod)


def poly_scale(a: list[int], s: int, mod: int = P_SECP) -> list[int]:
    s %= mod
    if s == 0 or not a:
        return []
    return poly_trim([(x * s) % mod for x in a], mod)


def poly_deriv(a: list[int], mod: int = P_SECP) -> list[int]:
    if len(a) <= 1:
        return []
    return poly_trim([(i * a[i]) % mod for i in range(1, len(a))], mod)


def poly_mul(a: list[int], b: list[int], mod: int = P_SECP) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % mod
    return poly_trim(res, mod)


def poly_pow(base: list[int], e: int, mod: int = P_SECP) -> list[int]:
    res = [1]
    b = poly_trim(base, mod)
    while e > 0:
        if e & 1:
            res = poly_mul(res, b, mod)
        e >>= 1
        if e:
            b = poly_mul(b, b, mod)
    return res


def poly_divmod(a: list[int], b: list[int], mod: int = P_SECP) -> tuple[list[int], list[int]]:
    a = poly_trim(a, mod)
    b = poly_trim(b, mod)
    require(bool(b), "polynomial division by zero")
    db = len(b) - 1
    if len(a) - 1 < db:
        return [], a
    rem = list(a)
    q = [0] * (len(rem) - db)
    ilb = inv_fp(b[-1], mod)
    for i in range(len(rem) - 1, db - 1, -1):
        if rem[i]:
            c = (rem[i] * ilb) % mod
            q[i - db] = c
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - c * b[j]) % mod
    return poly_trim(q, mod), poly_trim(rem, mod)


def poly_mod(a: list[int], b: list[int], mod: int = P_SECP) -> list[int]:
    return poly_divmod(a, b, mod)[1]


def poly_gcd(a: list[int], b: list[int], mod: int = P_SECP) -> list[int]:
    a = poly_trim(a, mod)
    b = poly_trim(b, mod)
    while b:
        a, b = b, poly_mod(a, b, mod)
    if a:
        a = poly_scale(a, inv_fp(a[-1], mod), mod)
    return a


def poly_mod_inv(a: list[int], m: list[int], mod: int = P_SECP) -> list[int]:
    r0, r1 = poly_trim(m, mod), poly_mod(a, m, mod)
    t0, t1 = [], [1]
    while r1:
        q, r2 = poly_divmod(r0, r1, mod)
        r0, r1 = r1, r2
        t0, t1 = t1, poly_sub(t0, poly_mul(q, t1, mod), mod)
    require(len(r0) == 1 and r0[0] != 0, "polynomial not invertible modulo modulus")
    return poly_mod(poly_scale(t0, inv_fp(r0[0], mod), mod), m, mod)


def exact_scalar_ratio(num: list[int], den: list[int], mod: int = P_SECP) -> int:
    q, r = poly_divmod(num, den, mod)
    require(not r and len(q) <= 1, f"expected exact scalar polynomial ratio, got deg(q)={poly_deg(q)}, rem_len={len(r)}")
    return q[0] if q else 0


def ser_mul(a: list[int], b: list[int], M: int, mod: int = P_SECP) -> list[int]:
    res = [0] * M
    la = min(len(a), M)
    lb = min(len(b), M)
    for i in range(la):
        ai = a[i]
        if ai:
            lim = min(lb, M - i)
            for j in range(lim):
                res[i + j] = (res[i + j] + ai * b[j]) % mod
    return res


def ser_inv(a: list[int], M: int, mod: int = P_SECP) -> list[int]:
    require(bool(a) and a[0] % mod != 0, "series constant term zero in ser_inv")
    g = [inv_fp(a[0], mod)]
    k = 1
    while k < M:
        lim = min(2 * k, M)
        fg = ser_mul(a[:lim], g, lim, mod)
        diff = [(-x) % mod for x in fg]
        diff[0] = (diff[0] + 2) % mod
        g = ser_mul(g, diff, lim, mod)
        k = lim
    return g[:M]


def ser_log_deriv(F: list[int], M_out: int, mod: int = P_SECP) -> list[int]:
    require(len(F) >= M_out + 1, "insufficient series length for ser_log_deriv")
    Fp = [((k + 1) * F[k + 1]) % mod for k in range(M_out)]
    return ser_mul(Fp, ser_inv(F, M_out, mod), M_out, mod)


def ser_pow_const1(f: list[int], alpha: int, M: int, mod: int = P_SECP) -> list[int]:
    require(bool(f) and f[0] % mod == 1, "ser_pow_const1 requires f(0) == 1")
    alpha %= mod
    fa = (f + [0] * M)[:M]
    g = [0] * M
    g[0] = 1
    invs = [0] * M
    for i in range(1, M):
        invs[i] = inv_fp(i, mod)
    for k in range(1, M):
        acc = 0
        for j in range(1, min(len(f), k + 1)):
            fj = fa[j]
            if fj:
                acc = (acc + ((alpha * j - (k - j)) % mod) * fj * g[k - j]) % mod
        g[k] = (acc * invs[k]) % mod
    return g


def weighted_nvar(sigma: list[int], B: int) -> int:
    return sum(B + s + 1 for s in sigma if B + s + 1 > 0)


def weighted_rank(w: list[int], sigma: list[int], B: int) -> int:
    nvar = weighted_nvar(sigma, B)
    nullity = sum(B + 1 - wi for wi in w if wi <= B)
    return nvar - nullity


def run_weighted_mbasis_iter(
    S: list[list[int]],
    w_init: list[int],
    N_eq: int,
    track_P: bool = True,
    mod: int = P_SECP,
) -> tuple[list[int], int, list[list[list[int]]]]:
    m = len(S)
    w = list(w_init)
    R = [[(S[i][t] % mod if t < len(S[i]) else 0) for t in range(N_eq)] for i in range(m)]
    P: list[list[list[int]]] = []
    if track_P:
        P = [[[1] if i == j else [] for j in range(m)] for i in range(m)]
    zero_steps = 0
    for k in range(N_eq):
        piv = -1
        for i in range(m):
            if R[i][k] != 0 and (piv == -1 or w[i] < w[piv]):
                piv = i
        if piv == -1:
            zero_steps += 1
            continue
        inv_p = inv_fp(R[piv][k], mod)
        Rpiv = R[piv]
        for i in range(m):
            if i == piv or R[i][k] == 0:
                continue
            lam = (R[i][k] * inv_p) % mod
            Ri = R[i]
            Ri[k] = 0
            for t in range(k + 1, N_eq):
                if Rpiv[t]:
                    Ri[t] = (Ri[t] - lam * Rpiv[t]) % mod
            if track_P:
                for j in range(m):
                    Ppj = P[piv][j]
                    if not Ppj:
                        continue
                    Pij = P[i][j]
                    if len(Pij) < len(Ppj):
                        Pij.extend([0] * (len(Ppj) - len(Pij)))
                    for d, c in enumerate(Ppj):
                        if c:
                            Pij[d] = (Pij[d] - lam * c) % mod
                    while Pij and Pij[-1] == 0:
                        Pij.pop()
        for t in range(N_eq - 1, k, -1):
            Rpiv[t] = Rpiv[t - 1]
        Rpiv[k] = 0
        if track_P:
            for j in range(m):
                if P[piv][j]:
                    P[piv][j].insert(0, 0)
        w[piv] += 1
    return w, zero_steps, P


def weighted_dense_ge_rank(
    S: list[list[int]],
    sigma: list[int],
    B: int,
    N_eq: int,
    mod: int = P_SECP,
) -> int:
    m = len(S)
    nvar = weighted_nvar(sigma, B)
    mat = [[0] * nvar for _ in range(N_eq)]
    col = 0
    for i in range(m):
        Si = S[i]
        for d in range(B + sigma[i] + 1):
            for r in range(d, N_eq):
                if r - d < len(Si):
                    mat[r][col] = Si[r - d] % mod
            col += 1
    require(col == nvar, "column count mismatch in dense GE")
    rk = 0
    for c in range(nvar):
        if rk >= N_eq:
            break
        piv = -1
        for r in range(rk, N_eq):
            if mat[r][c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            mat[rk], mat[piv] = mat[piv], mat[rk]
        iv = inv_fp(mat[rk][c], mod)
        row_rk = mat[rk]
        for r in range(rk + 1, N_eq):
            if mat[r][c] != 0:
                fac = (mat[r][c] * iv) % mod
                row_r = mat[r]
                for j in range(c, nvar):
                    if row_rk[j]:
                        row_r[j] = (row_r[j] - fac * row_rk[j]) % mod
        rk += 1
    return rk


# =============================================================================
# Suite 1: Symbolic Differential-Ring Proof of a1^3*a2 Stripping & S_9 Collapse
# =============================================================================

def verify_suite1_symbolic_sylvester_and_schwarzian() -> dict[str, Any]:
    t0 = time.perf_counter()
    syms = sp.symbols("a1 b1 c1 a1p b1p c1p a2 b2 c2 a2p b2p c2p Q1 Q2 Q L Lp Lpp L1 h hp hpp")
    (
        a1, b1, c1, a1p, b1p, c1p,
        a2, b2, c2, a2p, b2p, c2p,
        Q1, Q2, Q, L, Lp, Lpp, L1, h, hp, hpp,
    ) = syms

    # Branch 1: a1*(L1^2 + Q1*L1') + b1*L1 + c1 = 0
    # Branch 2: a2*((L - L1)^2 + Q2*(Lp - L1')) + b2*(L - L1) + c2 = 0
    # Eliminate L1' via Q2*a2*(Branch 1) + Q1*a1*(Branch 2):
    E2 = sp.expand(
        Q1 * a1 * (a2 * (L - L1) ** 2 + Q2 * a2 * Lp + b2 * (L - L1) + c2)
        + Q2 * a2 * (a1 * L1 ** 2 + b1 * L1 + c1)
    )
    subs_D = [
        (a1, a1p), (b1, b1p), (c1, c1p),
        (a2, a2p), (b2, b2p), (c2, c2p),
        (L, Lp), (Lp, Lpp),
    ]
    D_E2 = sum(sp.diff(E2, s) * ds for s, ds in subs_D)
    E3 = sp.expand(Q1 * a1 * D_E2 - sp.diff(E2, L1) * (a1 * L1 ** 2 + b1 * L1 + c1))

    # 1a. Verify elementary unimodular row-reduction lemma: a1 | (E3 + b1*E2)
    E3_tilde, rem_row = sp.div(sp.expand(E3 + b1 * E2), a1, a1)
    require(rem_row == 0, "a1 failed to divide E3 + b1*E2")
    e3t_lead = sp.Poly(E3_tilde, L1).nth(3)
    require(
        sp.expand(e3t_lead + 2 * (Q1 + Q2) * a1 * a2) == 0,
        "leading L1^3 coefficient of (E3 + b1*E2)/a1 mismatch",
    )

    # 1b. Exact 5x5 Sylvester resultant over ZZ[a_j, b_j, c_j, a_j', b_j', c_j', Q_j, L, Lp, Lpp]
    e2_2, e2_1, e2_0 = sp.Poly(E2, L1).all_coeffs()
    e3_3, e3_2, e3_1, e3_0 = sp.Poly(E3, L1).all_coeffs()
    R = sp.ZZ[a1, b1, c1, a1p, b1p, c1p, a2, b2, c2, a2p, b2p, c2p, Q1, Q2, L, Lp, Lpp]
    sylv_rows = [
        [e2_2, e2_1, e2_0, 0, 0],
        [0, e2_2, e2_1, e2_0, 0],
        [0, 0, e2_2, e2_1, e2_0],
        [e3_3, e3_2, e3_1, e3_0, 0],
        [0, e3_3, e3_2, e3_1, e3_0],
    ]
    dm = DomainMatrix([[R.from_sympy(sp.expand(x)) for x in row] for row in sylv_rows], (5, 5), R)
    det_res = dm.det()

    r22_poly, rem_strip = divmod(det_res, R.from_sympy(a1 ** 3 * a2))
    require(rem_strip == R.zero, "a1^3 * a2 failed to divide Res_{L1}(E2, E3)")
    _, rem_a1_4 = divmod(det_res, R.from_sympy(a1 ** 4))
    _, rem_a2_2 = divmod(det_res, R.from_sympy(a2 ** 2))
    require(rem_a1_4 != R.zero and rem_a2_2 != R.zero, "a1^3 * a2 exponent sharpness check failed")
    q_q12_poly, rem_q12 = divmod(r22_poly, R.from_sympy(Q1 + Q2))
    require(rem_q12 == R.zero, "(Q1 + Q2) failed to divide stripped R_{2,2}")
    r22_div_q12_terms = len(q_q12_poly.to_dict())
    require(r22_div_q12_terms == 806, f"expected 806 terms in R_{{2,2}}/(Q1+Q2), got {r22_div_q12_terms}")

    # Verify exact 23-monomial support, weight sum 97, and tri-homogeneous degree 4*(B1+B2)+10+w
    deg_info = [
        (1, 0, 2), (1, 0, 1), (1, 0, 0), (1, 0, 1), (1, 0, 0), (1, 0, -1),
        (0, 1, 2), (0, 1, 1), (0, 1, 0), (0, 1, 1), (0, 1, 0), (0, 1, -1),
        (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
    ]
    jet_monoms: set[tuple[int, int, int]] = set()
    r22_dict = r22_poly.to_dict()
    for mon in r22_dict:
        cb1 = sum(mon[i] * deg_info[i][0] for i in range(17))
        cb2 = sum(mon[i] * deg_info[i][1] for i in range(17))
        c0 = sum(mon[i] * deg_info[i][2] for i in range(17))
        abc = (mon[14], mon[15], mon[16])
        w = abc[0] + 2 * abc[1] + 3 * abc[2]
        jet_monoms.add(abc)
        require(
            cb1 == 4 and cb2 == 4 and c0 == 10 + w,
            f"tri-homogeneity mismatch on {mon}: got ({cb1},{cb2},{c0})",
        )

    expected_r22_monoms = {
        (a, b, c)
        for w in range(7)
        for c in range(w // 3 + 1)
        for b in range((w - 3 * c) // 2 + 1)
        for a in [w - 3 * c - 2 * b]
    }
    require(jet_monoms == expected_r22_monoms and len(jet_monoms) == 23, "R_{2,2} monomial set != 23")
    require(sum(a + 2 * b + 3 * c for (a, b, c) in jet_monoms) == 97, "R_{2,2} weight sum != 97")

    # Verify all 7 top-weight-6 coefficients of R_{2,2}
    r22_sym = R.to_sympy(r22_poly)
    p_jet = sp.Poly(r22_sym, L, Lp, Lpp)
    C6 = 4 * Q1 ** 3 * Q2 * (Q1 + Q2) * a1 ** 4 * a2 ** 4
    e1, e2 = Q1 + Q2, Q1 * Q2
    expected_wt6 = {
        (6, 0, 0): C6,
        (4, 1, 0): C6 * (3 * e1),
        (3, 0, 1): C6 * (2 * e2),
        (2, 2, 0): C6 * (3 * (e1 ** 2 - e2)),
        (1, 1, 1): C6 * (3 * e1 * e2),
        (0, 3, 0): C6 * ((Q1 - Q2) ** 2 * e1),
        (0, 0, 2): sp.quo(C6 * e1 ** 2 * e2, 4),
    }
    for abc, exp_c in expected_wt6.items():
        got_c = p_jet.coeff_monomial(abc)
        require(sp.expand(got_c - exp_c) == 0, f"weight-6 coefficient mismatch at {abc}")

    # 1c. Exact Q1 + Q2 = 0 (Q1 = Q, Q2 = -Q) Schwarzian-Quartic Quotient Collapse into S_9
    E2_quot = sp.quo(sp.expand(E2.subs({Q1: Q, Q2: -Q})), Q, Q)
    p_e2q = sp.Poly(E2_quot, L1)
    require(p_e2q.degree() == 1, "E2 failed to drop to degree 1 in L1 at Q1 + Q2 = 0")
    A_lin = -p_e2q.nth(1)
    B_lin = p_e2q.nth(0)
    D_A = sum(sp.diff(A_lin, s) * ds for s, ds in subs_D)
    D_B = sum(sp.diff(B_lin, s) * ds for s, ds in subs_D)
    R1_cleared = sp.expand(a1 * (B_lin ** 2 + Q * (D_B * A_lin - B_lin * D_A)) + b1 * B_lin * A_lin + c1 * A_lin ** 2)
    S9_rel, rem_s9 = sp.div(R1_cleared, a1, a1)
    require(rem_s9 == 0, "a1 failed to divide R1_cleared in S_9 collapse")
    _, rem_s9_a1_2 = sp.div(R1_cleared, a1 ** 2, a1)
    require(rem_s9_a1_2 != 0, "a1^2 unexpectedly divided R1_cleared")

    p_s9 = sp.Poly(S9_rel, L, Lp, Lpp)
    s9_monoms = set(p_s9.monoms())
    expected_s9 = {
        (0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0),
        (3, 0, 0), (0, 0, 1), (4, 0, 0), (0, 2, 0), (1, 0, 1),
    }
    require(s9_monoms == expected_s9 and len(s9_monoms) == 9, f"S_9 monomials mismatch: {s9_monoms}")
    require((1, 1, 0) not in s9_monoms and (2, 1, 0) not in s9_monoms, "LL' or L^2 L' present in S_9")

    # Verify exact Schwarzian weight-4 part and 2*V_{(L')^2} + 3*V_{L L''} == 0
    v_L4 = p_s9.coeff_monomial((4, 0, 0))
    v_Lp2 = p_s9.coeff_monomial((0, 2, 0))
    v_LLpp = p_s9.coeff_monomial((1, 0, 1))
    v_L3 = p_s9.coeff_monomial((3, 0, 0))
    v_Lpp = p_s9.coeff_monomial((0, 0, 1))
    require(sp.expand(v_L4 - a1 ** 2 * a2 ** 2) == 0, "S_9 V_{L^4} mismatch")
    require(sp.expand(v_Lp2 - 3 * Q ** 2 * a1 ** 2 * a2 ** 2) == 0, "S_9 V_{(L')^2} mismatch")
    require(sp.expand(v_LLpp + 2 * Q ** 2 * a1 ** 2 * a2 ** 2) == 0, "S_9 V_{L L''} mismatch")
    require(sp.expand(2 * v_Lp2 + 3 * v_LLpp) == 0, "Universal Schwarzian syzygy 2*V_{L'^2} + 3*V_{LL''} != 0")
    require(sp.expand(2 * v_Lpp + Q ** 2 * v_L3) == 0, "Weight-3 S_9 ratio -2*V_{L''}/V_{L^3} != Q^2")

    # Verify symbolic additive gauge-shift closure L -> L - h(u) on S_9
    S9_shifted = sp.expand(S9_rel.subs({L: L - h, Lp: Lp - hp, Lpp: Lpp - hpp}))
    p_s9_shift = sp.Poly(S9_shifted, L, Lp, Lpp)
    require(set(p_s9_shift.monoms()) == expected_s9, "S_9 failed additive gauge-shift closure")

    return {
        "status": "PASS",
        "r22_expanded_terms": len(r22_dict),
        "r22_div_Q1_plus_Q2_terms": r22_div_q12_terms,
        "r22_monomial_dim": len(jet_monoms),
        "r22_weight_sum": 97,
        "stripped_factor_r22": "a1^3 * a2",
        "additional_scalar_factor": "Q1 + Q2",
        "s9_monomial_dim": len(s9_monoms),
        "s9_weight_sum": 23,
        "schwarzian_syzygy_verified": True,
        "gauge_shift_invariance_verified": True,
        "sec": round(time.perf_counter() - t0, 3),
    }


# =============================================================================
# Suite 2: Order-t Euler-Composition, Zero-q_i Fallback, & M-Basis Equivalence
# =============================================================================

def verify_suite2_euler_composition_and_mbasis(rng: random.Random) -> dict[str, Any]:
    t0 = time.perf_counter()
    rfp = lambda: rng.randrange(1, P_SECP - 1)
    rand_poly = lambda d, c0_one=True: [1 if (i == 0 and c0_one) else rfp() for i in range(d + 1)]

    # 2a. Residual M-Basis == Dense GE exact integer rank & shift conservation (including zero-discrepancy)
    S_deg = [0] * 140
    S_deg[0] = 1
    for k in range(30, 140):
        S_deg[k] = rfp()
    dS = [S_deg]
    for _ in range(1, 5):
        prev = dS[-1]
        dS.append([((k + 1) * prev[k + 1]) % P_SECP for k in range(len(prev) - 1)])
    sig_hol = [0, 1, 2, 3, 4]
    N_eq = 120
    w_mb, z_steps, _ = run_weighted_mbasis_iter(dS, [-s for s in sig_hol], N_eq, False)
    require(sum(w_mb) == (N_eq - z_steps) - sum(sig_hol), "M-Basis shift conservation failed on zero-disc control")
    rk_mb = weighted_rank(w_mb, sig_hol, 20)
    rk_ge = weighted_dense_ge_rank(dS, sig_hol, 20, N_eq)
    require(rk_mb == rk_ge, f"M-Basis vs Dense GE mismatch: {rk_mb} != {rk_ge}")

    # 2b. 256-bit blind recovery of H(u) and falling-factorial indicial polynomial for t in {2, 3, 4}
    recovered_cases = 0
    for t, d in [(2, 10), (3, 8), (4, 6)]:
        qs = [rfp() for _ in range(t)]
        B = (2 * t - 1) * (d - 1)
        sig = list(range(t + 1))
        nvar = weighted_nvar(sig, B)
        p15_nvar = (4 * t * t - 2 * t) * d - 2 * t * t + 3 * t
        require(nvar < p15_nvar, "Euler-Composition failed strict column dominance over Paper XV")
        neq = nvar + 16
        M = neq + t
        H = rand_poly(d, True)
        F = [0] * M
        for qi in qs:
            ci = rfp()
            term = ser_pow_const1(H, qi, M)
            for k in range(M):
                F[k] = (F[k] + ci * term[k]) % P_SECP
        dF = [F]
        for _ in range(1, t + 1):
            prev = dF[-1]
            dF.append([((k + 1) * prev[k + 1]) % P_SECP for k in range(len(prev) - 1)])
        w, _, Pmat = run_weighted_mbasis_iter(dF, [-s for s in sig], neq, True)
        rk = weighted_rank(w, sig, B)
        require(rk == nvar - 1, f"expected 1D minimal kernel at t={t}, got rk={rk}/{nvar}")
        bi = min(range(t + 1), key=lambda i: w[i])
        require(w[bi] == B, f"expected w_min == B == {B}, got {w[bi]}")
        U = Pmat[bi]

        g = poly_gcd(U[t], U[0])
        Ht_raw, rem0 = poly_divmod(U[t], g)
        require(not rem0, "gcd(U_t, U_0) failed to divide U_t")
        Ht = poly_scale(Ht_raw, inv_fp(Ht_raw[0]))
        H_rec = poly_trim(ser_pow_const1(Ht, inv_fp(t), d + 1))
        require(H_rec == H, f"blind H(u) recovery mismatch at t={t}")

        Hp = poly_deriv(H_rec)
        c_ind: list[int] = []
        for j in range(t + 1):
            Qj, rj = poly_divmod(U[j], poly_pow(H_rec, j))
            require(not rj, f"H^{j} failed to divide U_{j}")
            inv_Hp = poly_mod_inv(poly_pow(Hp, 2 * t - 1 - j), H_rec)
            val = poly_mod(poly_mul(Qj, inv_Hp), H_rec)
            require(len(val) <= 1, f"indicial quotient c_{j} not scalar")
            c_ind.append(val[0] if val else 0)
        inv_ct = inv_fp(c_ind[t])
        c_ind = [(c * inv_ct) % P_SECP for c in c_ind]

        ind_poly: list[int] = []
        for j in range(t + 1):
            ff = [1]
            for m_idx in range(j):
                ff = poly_mul(ff, [(-m_idx) % P_SECP, 1])
            ind_poly = poly_add(ind_poly, poly_scale(ff, c_ind[j]))
        target_poly = [1]
        for qi in qs:
            target_poly = poly_mul(target_poly, [(-qi) % P_SECP, 1])
        require(ind_poly == target_poly, f"256-bit Stirling indicial polynomial mismatch at t={t}")

        # Matched random control
        Fr = rand_poly(M - 1, True)
        dFr = [Fr]
        for _ in range(1, t + 1):
            prev = dFr[-1]
            dFr.append([((k + 1) * prev[k + 1]) % P_SECP for k in range(len(prev) - 1)])
        wr, _, _ = run_weighted_mbasis_iter(dFr, [-s for s in sig], neq, False)
        require(weighted_rank(wr, sig, B) == nvar, "random control failed full column rank")
        recovered_cases += 1

    # 2c. Explicit zero-exponent fallback (q_1 = 0 and q_2, ..., q_t not in {0, 1} =>
    #     1D minimal kernel at B_min = B_z - d_z, U_0 == 0, U_1 != 0, and U_t^{min} = c_t * (H * H')^{t-1})
    t_z, d_z = 3, 6
    qs_z = [0, rng.randrange(2, P_SECP - 1), rng.randrange(2, P_SECP - 1)]
    require(all(q not in (0, 1) for q in qs_z[1:]), "zero-exponent fallback requires q_2..q_t not in {0, 1}")
    B_z = (2 * t_z - 1) * (d_z - 1)
    B_min_z = B_z - d_z
    sig_z = list(range(t_z + 1))
    neq_z = weighted_nvar(sig_z, B_z) + 14
    M_z = neq_z + t_z
    H_z = rand_poly(d_z, True)
    F_z = [0] * M_z
    for qi in qs_z:
        ci = rfp()
        term = [1] + [0] * (M_z - 1) if qi == 0 else ser_pow_const1(H_z, qi, M_z)
        for k in range(M_z):
            F_z[k] = (F_z[k] + ci * term[k]) % P_SECP
    dFz = [F_z]
    for _ in range(1, t_z + 1):
        prev = dFz[-1]
        dFz.append([((k + 1) * prev[k + 1]) % P_SECP for k in range(len(prev) - 1)])
    wz, _, Pz = run_weighted_mbasis_iter(dFz, [-s for s in sig_z], neq_z, True)
    nvar_min_z = weighted_nvar(sig_z, B_min_z)
    require(
        weighted_rank(wz, sig_z, B_min_z) == nvar_min_z - 1,
        "expected 1D minimal kernel at B_min = B_z - d_z under q_1 = 0, q_2..q_t not in {0, 1}",
    )
    biz = min(range(t_z + 1), key=lambda i: wz[i])
    Uz = Pz[biz]
    require(wz[biz] == B_min_z, f"expected left-H degree drop w_min == {B_min_z}, got {wz[biz]}")
    require(not Uz[0] and bool(Uz[1]), "expected U_0 == 0 and U_1 != 0 when q_1 == 0 and q_2..q_t not in {0, 1}")
    Ut_z = Uz[t_z]
    Dt_z = poly_deg(Ut_z)
    require(Dt_z == (t_z - 1) * (2 * d_z - 1), "unexpected deg(U_t^{min}) under q_1 == 0")
    Ut_rev = [Ut_z[Dt_z - i] for i in range(Dt_z + 1)]
    Ut_rev_monic = poly_scale(Ut_rev, inv_fp(Ut_rev[0]))
    HHp_rev = ser_pow_const1(Ut_rev_monic, inv_fp(t_z - 1), 2 * d_z)
    # Reverse back to monic(H * H') of degree 2*d_z - 1 and integrate 2*d_z * monic(H * H') to get monic(H)^2 - c0:
    HHp_monic = [HHp_rev[2 * d_z - 1 - i] for i in range(2 * d_z)]
    H2_no_c0 = [0] + [(2 * d_z * HHp_monic[k] * inv_fp(k + 1)) % P_SECP for k in range(2 * d_z)]
    H2_rev = [H2_no_c0[2 * d_z - i] for i in range(d_z + 1)]  # exact mod v^{d_z + 1} since d_z + 1 <= 2*d_z!
    H_monic_rev = ser_pow_const1(H2_rev, inv_fp(2), d_z + 1)
    H_monic = [H_monic_rev[d_z - i] for i in range(d_z + 1)]
    Hz_rec = poly_scale(H_monic, inv_fp(H_monic[0]))
    require(Hz_rec == H_z, "zero-exponent fallback (U_t^{min})^{1/(t-1)} == c*(H*H') recovery failed")

    # Boundary sharpness check: when q_2 == 1 as well (qs = [0, 1, q_3]), H^2 factors out on the left
    # and c_1 + c_2*H collapses order to t - 1, dropping w_min strictly below B_min_z:
    F_z_deg = [0] * M_z
    for qi in [0, 1, qs_z[2]]:
        ci = rfp()
        term = [1] + [0] * (M_z - 1) if qi == 0 else ser_pow_const1(H_z, qi, M_z)
        for k in range(M_z):
            F_z_deg[k] = (F_z_deg[k] + ci * term[k]) % P_SECP
    dFz_deg = [F_z_deg]
    for _ in range(1, t_z + 1):
        prev = dFz_deg[-1]
        dFz_deg.append([((k + 1) * prev[k + 1]) % P_SECP for k in range(len(prev) - 1)])
    wz_deg, _, _ = run_weighted_mbasis_iter(dFz_deg, [-s for s in sig_z], neq_z, False)
    require(min(wz_deg) < B_min_z, "expected w_min < B_min when q = (0, 1, q_3) violates q_i != 1 hypothesis")

    # 2d. Common multiplier pullback R = 3 divisibility Q_R * H^t | U_t
    t_r, d_r, R_r = 3, 6, 3
    B_r = (2 * t_r - 1) * (d_r - 1) + R_r
    sig_r = list(range(t_r + 1))
    neq_r = weighted_nvar(sig_r, B_r) + 14
    M_r = neq_r + t_r
    H_r = rand_poly(d_r, True)
    QR_r = rand_poly(R_r, True)
    sum_r = [0] * M_r
    for _ in range(t_r):
        ci, qi = rfp(), rfp()
        term = ser_pow_const1(H_r, qi, M_r)
        for k in range(M_r):
            sum_r[k] = (sum_r[k] + ci * term[k]) % P_SECP
    F_r = ser_mul(sum_r, ser_inv(QR_r, M_r), M_r)
    dFr2 = [F_r]
    for _ in range(1, t_r + 1):
        prev = dFr2[-1]
        dFr2.append([((k + 1) * prev[k + 1]) % P_SECP for k in range(len(prev) - 1)])
    wr2, _, Pr2 = run_weighted_mbasis_iter(dFr2, [-s for s in sig_r], neq_r, True)
    bir2 = min(range(t_r + 1), key=lambda i: wr2[i])
    require(wr2[bir2] <= B_r, "Euler pullback w_min > B_r")
    Ut_r = Pr2[bir2][t_r]
    require(not poly_mod(Ut_r, poly_mul(QR_r, poly_pow(H_r, t_r))), "Q_R * H^t | U_t failed")

    return {
        "status": "PASS",
        "mbasis_vs_dense_ge_zero_disc": f"{rk_mb}/{weighted_nvar(sig_hol, 20)}",
        "blind_256bit_stirling_recoveries": recovered_cases,
        "zero_exponent_fallback_verified": True,
        "pullback_R3_divisibility_verified": True,
        "sec": round(time.perf_counter() - t0, 3),
    }


# =============================================================================
# Suite 3: Depth-4 Linear Lower Bound & Nonlinear Bell-Jet B_s(F'/F) Recovery
# =============================================================================

def gen_partitions(rem: int, max_p: int) -> list[list[int]]:
    if rem == 0:
        return [[]]
    out: list[list[int]] = []
    for p in range(min(rem, max_p), 0, -1):
        for rest in gen_partitions(rem - p, p):
            out.append([p] + rest)
    return out


def make_bell_spec(s: int) -> tuple[list[list[int]], list[int], dict[str, int]]:
    parts: list[list[int]] = [[]]
    weights: list[int] = [0]
    for w in range(1, s + 1):
        for pt in gen_partitions(w, w):
            parts.append(pt)
            weights.append(w)
    idx = {
        "Ls": parts.index([1] * s),
        "Lsm1": parts.index([1] * (s - 1)),
        "Lsm2_Lp": parts.index([2] + [1] * (s - 2)),
        "Lder": parts.index([s]),
    }
    return parts, weights, idx


def build_bell_series(L: list[int], parts: list[list[int]], s: int, N_eq: int) -> list[list[int]]:
    M_L = N_eq + s - 1
    require(len(L) >= M_L, "L too short for build_bell_series")
    dL = [L[:M_L]]
    for _ in range(1, s):
        prev = dL[-1]
        dL.append([((i + 1) * prev[i + 1]) % P_SECP for i in range(len(prev) - 1)])
    out: list[list[int]] = []
    one = [1] + [0] * (N_eq - 1)
    for pt in parts:
        cur = list(one)
        for p in pt:
            cur = ser_mul(cur, dL[p - 1], N_eq)
        out.append(cur)
    return out


def verify_suite3_bell_jet_depth4(rng: random.Random) -> dict[str, Any]:
    t0 = time.perf_counter()
    rfp = lambda: rng.randrange(1, P_SECP - 1)
    rand_poly = lambda d, c0_one=True: [1 if (i == 0 and c0_one) else rfp() for i in range(d + 1)]

    # 3a. Verify exact Bell-Jet partition dimensions & weight sums for s = 2..6
    expected_bell = {2: (4, 5), 3: (7, 14), 4: (12, 34), 5: (19, 69), 6: (30, 135)}
    for s_chk, (edim, ew) in expected_bell.items():
        pts, wts, _ = make_bell_spec(s_chk)
        require(len(pts) == edim and sum(wts) == ew, f"Bell-{s_chk} dim/weight mismatch")

    # 3b. Sharp finite-field linear-holonomic lower-bound witness F(u) = (c1*(1+u)^{q1} + c2)^Q mod p_small
    # At q1 = 17, Q = 3, p_small = 10007: Delta_p(17, 3) = 17, so for 1 <= s <= 3, min B == 17 - s!
    p_sm = 10007
    q1_sm, Q_sm = 17, 3
    for s_sm in range(1, Q_sm + 2):
        found_B = None
        for B_sm in range(20):
            sig_sm = list(range(s_sm + 1))
            nvar_sm = weighted_nvar(sig_sm, B_sm)
            neq_sm = nvar_sm + 14
            M_sm = neq_sm + s_sm
            p1_sm = ser_pow_const1([1, 1], q1_sm, M_sm, p_sm)
            g_sm = [0] * M_sm
            for k in range(M_sm):
                g_sm[k] = (3 * p1_sm[k] + (4 if k == 0 else 0)) % p_sm
            ig0 = inv_fp(g_sm[0], p_sm)
            g_sm = [(x * ig0) % p_sm for x in g_sm]
            F_sm = ser_pow_const1(g_sm, Q_sm, M_sm, p_sm)
            dF_sm = [F_sm]
            for _ in range(1, s_sm + 1):
                prev = dF_sm[-1]
                dF_sm.append([((k + 1) * prev[k + 1]) % p_sm for k in range(len(prev) - 1)])
            w_sm, _, _ = run_weighted_mbasis_iter(dF_sm, [-x for x in sig_sm], neq_sm, False, p_sm)
            if weighted_rank(w_sm, sig_sm, B_sm) < nvar_sm:
                found_B = B_sm
                break
        if s_sm <= Q_sm:
            require(found_B == q1_sm - s_sm, f"sharp B + s >= Delta_p law failed at s={s_sm}: got {found_B}")
        else:
            require(found_B == 0, f"expected B=0 at s=Q+1={s_sm}, got {found_B}")

    # 3c. 256-bit Bell-2 on distinct-H1, H2 + outer A_R^beta (blind Q, blind A_R via square factor, blind beta, blind q1, q2!)
    d, R, s = 5, 2, 2
    q1, q2, Q, beta = rfp(), rfp(), rfp(), rfp()
    B_g = 4 * d - 3
    B = B_g + s * R
    pts, wts, idx = make_bell_spec(s)
    nvar = weighted_nvar(wts, B)
    neq = nvar + 18
    M = neq + s + 1
    H1, H2, AR = rand_poly(d, True), rand_poly(d, True), rand_poly(R, True)
    p1, p2 = ser_pow_const1(H1, q1, M), ser_pow_const1(H2, q2, M)
    c1, c2 = rfp(), rfp()
    g = [((c1 * p1[k] + c2 * p2[k]) % P_SECP) for k in range(M)]
    ig0 = inv_fp(g[0])
    g = [(x * ig0) % P_SECP for x in g]
    F = ser_mul(ser_pow_const1(AR, beta, M), ser_pow_const1(g, Q, M), M)

    # Confirm linear holonomic order 4 at comparable column count hits 100% full rank (completely blind!)
    lin_sig = [0, 1, 2, 3, 4]
    lin_B = 22
    lin_nvar = weighted_nvar(lin_sig, lin_B)
    dF_lin = [F]
    for _ in range(1, 5):
        prev = dF_lin[-1]
        dF_lin.append([((k + 1) * prev[k + 1]) % P_SECP for k in range(len(prev) - 1)])
    w_lin, _, _ = run_weighted_mbasis_iter(dF_lin, [-x for x in lin_sig], lin_nvar + 10, False)
    require(weighted_rank(w_lin, lin_sig, lin_B) == lin_nvar, "linear holonomic unexpectedly dropped rank on Depth-4")

    L = ser_log_deriv(F, neq + s - 1)
    S_vec = build_bell_series(L, pts, s, neq)
    w, _, Pmat = run_weighted_mbasis_iter(S_vec, [-x for x in wts], neq, True)
    rk_mb = weighted_rank(w, wts, B)
    rk_ge = weighted_dense_ge_rank(S_vec, wts, B, neq)
    require(rk_mb == rk_ge == nvar - 1, f"Bell-2 rank mismatch: mb={rk_mb}, ge={rk_ge}, nvar={nvar}")
    bi = min(range(len(wts)), key=lambda i: w[i])
    V = Pmat[bi]

    Q_rec = exact_scalar_ratio(V[idx["Lsm2_Lp"]], V[idx["Ls"]])
    require(Q_rec == Q, "256-bit Bell-2 outer Q recovery failed")
    # Isolate A_R blindly as gcd(V_{L^2}, V_{L^2}') / gcd(...) since H1, H2 divide U_2 simply!
    sq_part = poly_gcd(V[idx["Ls"]], poly_deriv(V[idx["Ls"]]))
    AR_rec = poly_scale(sq_part, inv_fp(sq_part[0]))
    require(AR_rec == AR, "blind squarefree-power isolation of A_R failed")
    U2_rec, r_ar2 = poly_divmod(V[idx["Ls"]], poly_pow(AR_rec, 2))
    require(not r_ar2, "A_R^2 failed to divide V_{L^2}")
    VL_q, r_vl = poly_divmod(V[idx["Lsm1"]], AR_rec)
    require(not r_vl, "A_R failed to divide V_L")
    denom = poly_scale(poly_mul(poly_deriv(AR_rec), U2_rec), 2)
    beta_p = poly_mod(poly_mul(poly_scale(VL_q, P_SECP - 1), poly_mod_inv(denom, AR_rec)), AR_rec)
    require(len(beta_p) == 1 and beta_p[0] == beta, "256-bit Bell-2 outer beta recovery failed")

    # Recover inner q1, q2 from U1_rec = (V_L / A_R + 2*beta*A_R'*U2_rec) / (Q * A_R)!
    num_u1 = poly_add(VL_q, poly_scale(poly_mul(poly_deriv(AR_rec), U2_rec), (2 * beta) % P_SECP))
    U1_raw, r_u1 = poly_divmod(num_u1, AR_rec)
    require(not r_u1, "A_R failed to divide reconstructed Q*A_R*U_1")
    U1_rec = poly_scale(U1_raw, inv_fp(Q_rec))
    U2p = poly_deriv(U2_rec)
    for Hi, qi_true in [(H1, q1), (H2, q2)]:
        require(not poly_mod(U2_rec, Hi), "H_i failed to divide U_2")
        ri = poly_mod(poly_mul(U1_rec, poly_mod_inv(U2p, Hi)), Hi)
        require(len(ri) == 1 and (1 - ri[0]) % P_SECP == qi_true, "256-bit inner q_i recovery failed")

    # 3d. Higher-order Bell-3 (R=2), Bell-4 (R=0), Bell-5 (R=0) 256-bit Q & Q^{s-1} blind recovery
    for s_hi, d_hi, R_hi in [(3, 4, 2), (4, 3, 0), (5, 2, 0)]:
        pts_h, wts_h, idx_h = make_bell_spec(s_hi)
        B_h = (2 * s_hi - 1) * (d_hi - 1) + s_hi * R_hi
        nvar_h = weighted_nvar(wts_h, B_h)
        neq_h = nvar_h + 16
        M_h = neq_h + s_hi + 1
        H_h = rand_poly(d_hi, True)
        AR_h = [1] if R_hi == 0 else rand_poly(R_hi, True)
        Q_h, beta_h = rfp(), rfp()
        g_h = [0] * M_h
        for _ in range(s_hi):
            ci_h, qi_h = rfp(), rfp()
            term_h = ser_pow_const1(H_h, qi_h, M_h)
            for k in range(M_h):
                g_h[k] = (g_h[k] + ci_h * term_h[k]) % P_SECP
        ig_h = inv_fp(g_h[0])
        g_h = [(x * ig_h) % P_SECP for x in g_h]
        F_h = ser_pow_const1(g_h, Q_h, M_h)
        if R_hi > 0:
            F_h = ser_mul(ser_pow_const1(AR_h, beta_h, M_h), F_h, M_h)
        L_h = ser_log_deriv(F_h, neq_h + s_hi - 1)
        S_h = build_bell_series(L_h, pts_h, s_hi, neq_h)
        wh, _, Ph = run_weighted_mbasis_iter(S_h, [-x for x in wts_h], neq_h, True)
        require(weighted_rank(wh, wts_h, B_h) == nvar_h - 1, f"Bell-{s_hi} failed 1D kernel")
        bih = min(range(len(wts_h)), key=lambda i: wh[i])
        Vh = Ph[bih]
        bs2 = s_hi * (s_hi - 1) // 2
        Qh_rec = (exact_scalar_ratio(Vh[idx_h["Lsm2_Lp"]], Vh[idx_h["Ls"]]) * inv_fp(bs2)) % P_SECP
        require(Qh_rec == Q_h, f"Bell-{s_hi} 256-bit Q recovery failed")
        Qpow_rec = exact_scalar_ratio(Vh[idx_h["Lder"]], Vh[idx_h["Ls"]])
        require(Qpow_rec == pow(Q_h, s_hi - 1, P_SECP), f"Bell-{s_hi} Q^{{s-1}} cross-check failed")

    # 3e. Algebraic-Curve Hermite-Pade approximant (r = 3, zero weights) over 256-bit F_{p_secp}
    r_alg, B_alg = 3, 10
    U_true = [rand_poly(B_alg, False) for _ in range(r_alg + 1)]
    U_true[0][0] = (-sum(U_true[j][0] for j in range(1, r_alg + 1))) % P_SECP
    dPy = sum(j * U_true[j][0] for j in range(1, r_alg + 1)) % P_SECP
    require(dPy != 0, "degenerate Hensel derivative")
    inv_dPy = inv_fp(dPy)
    neq_alg = (r_alg + 1) * (B_alg + 1) + 12
    F_alg = [0] * neq_alg
    F_alg[0] = 1
    for k in range(1, neq_alg):
        res_k = U_true[0][k] if k <= B_alg else 0
        Fp_cur = F_alg[: k + 1]
        for j in range(1, r_alg + 1):
            if j > 1:
                Fp_cur = ser_mul(Fp_cur, F_alg[: k + 1], k + 1)
            for i in range(min(k, B_alg) + 1):
                res_k = (res_k + U_true[j][i] * Fp_cur[k - i]) % P_SECP
        F_alg[k] = ((-res_k) * inv_dPy) % P_SECP
    powS = [[1] + [0] * (neq_alg - 1)]
    for _ in range(1, r_alg + 1):
        powS.append(ser_mul(powS[-1], F_alg, neq_alg))
    zsig = [0] * (r_alg + 1)
    wa, _, Pa = run_weighted_mbasis_iter(powS, zsig, neq_alg, True)
    bia = min(range(r_alg + 1), key=lambda i: wa[i])
    sc_a = (U_true[r_alg][0] * inv_fp(Pa[bia][r_alg][0])) % P_SECP
    for j in range(r_alg + 1):
        require(poly_scale(Pa[bia][j], sc_a) == U_true[j], "256-bit algebraic curve recovery mismatch")

    return {
        "status": "PASS",
        "sharp_char_p_lower_bound_verified": True,
        "linear_holonomic_blindness_256bit": f"{lin_nvar}/{lin_nvar}",
        "bell2_to_bell5_256bit_blind_recovery": "PASS",
        "algebraic_curve_r3_256bit_recovery": "PASS",
        "sec": round(time.perf_counter() - t0, 3),
    }


# =============================================================================
# Suite 4: Depth-5 23-Dim Sylvester R_{2,2} & 9-Dim Schwarzian S_9 over F_{p_secp}
# =============================================================================

R22_ABC = [
    (w - 3 * c - 2 * b, b, c)
    for w in range(7)
    for c in range(w // 3 + 1)
    for b in range((w - 3 * c) // 2 + 1)
]
R22_WEIGHTS = [a + 2 * b + 3 * c for (a, b, c) in R22_ABC]

S9_ABC = [(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0), (3, 0, 0), (0, 0, 1), (4, 0, 0), (0, 2, 0), (1, 0, 1)]
S9_WEIGHTS = [a + 2 * b + 3 * c for (a, b, c) in S9_ABC]


def build_triple_jet(L: list[int], abc_list: list[tuple[int, int, int]], N_eq: int) -> list[list[int]]:
    require(len(L) >= N_eq + 2, "L too short for build_triple_jet")
    L0 = L[:N_eq]
    L1 = [((k + 1) * L[k + 1]) % P_SECP for k in range(N_eq)]
    L2 = [((k + 2) * (k + 1) * L[k + 2]) % P_SECP for k in range(N_eq)]
    max_a = max(a for a, _, _ in abc_list)
    max_b = max(b for _, b, _ in abc_list)
    max_c = max(c for _, _, c in abc_list)
    one = [1] + [0] * (N_eq - 1)
    pL = [one]
    for _ in range(max_a):
        pL.append(ser_mul(pL[-1], L0, N_eq))
    pLp = [one]
    for _ in range(max_b):
        pLp.append(ser_mul(pLp[-1], L1, N_eq))
    pLpp = [one]
    for _ in range(max_c):
        pLpp.append(ser_mul(pLpp[-1], L2, N_eq))
    out: list[list[int]] = []
    for a, b, c in abc_list:
        cur = pL[a]
        if b:
            cur = ser_mul(cur, pLp[b], N_eq)
        if c:
            cur = ser_mul(cur, pLpp[c], N_eq)
        out.append(cur)
    return out


def verify_suite4_depth5_sylvester_and_s9(rng: random.Random) -> dict[str, Any]:
    t0 = time.perf_counter()
    rfp = lambda: rng.randrange(1, P_SECP - 1)
    rand_poly = lambda d: [1 if i == 0 else rfp() for i in range(d + 1)]

    def mk_branch(Ha: list[int], Hb: list[int], qa: int, qb: int, M: int) -> list[int]:
        pa, pb = ser_pow_const1(Ha, qa, M), ser_pow_const1(Hb, qb, M)
        ca, cb = rfp(), rfp()
        g = [((ca * pa[k] + cb * pb[k]) % P_SECP) for k in range(M)]
        ig = inv_fp(g[0])
        return [(x * ig) % P_SECP for x in g]

    # 4a. 256-bit Depth-5 R_{2,2} + outer A_R^beta (shared-H d=1 => B1=B2=0, w_min0=6; with R=1 => w_min=12, +6R shift!)
    d, R = 1, 1
    B_res0 = 10
    B_res = B_res0 + 6 * R  # 16
    neq0 = weighted_nvar(R22_WEIGHTS, B_res0) + 16  # 343
    neq = weighted_nvar(R22_WEIGHTS, B_res) + 16    # 481
    M = neq + 8
    q1, q2, q3, q4, Q1, Q2, beta = [rfp() for _ in range(7)]
    H1, H2, AR = rand_poly(d), rand_poly(d), rand_poly(R)
    g1 = mk_branch(H1, H1, q1, q2, M)
    g2 = mk_branch(H2, H2, q3, q4, M)
    F0 = ser_mul(ser_pow_const1(g1, Q1, M), ser_pow_const1(g2, Q2, M), M)
    F = ser_mul(ser_pow_const1(AR, beta, M), F0, M)
    L0 = ser_log_deriv(F0, neq + 4)
    L = ser_log_deriv(F, neq + 4)

    # Confirm Bell-2..5 hit 100% full column rank on F0 (completely blind!)
    for s_bl in range(2, 6):
        pts_b, wts_b, _ = make_bell_spec(s_bl)
        neq_b = 200
        B_b = (neq_b - 12 - sum(wts_b)) // len(wts_b) - 1
        Sb = build_bell_series(L0, pts_b, s_bl, neq_b)
        wb, _, _ = run_weighted_mbasis_iter(Sb, [-x for x in wts_b], neq_b, False)
        require(weighted_rank(wb, wts_b, B_b) == weighted_nvar(wts_b, B_b), f"Bell-{s_bl} unexpectedly detected Depth-5")

    # Verify M-Basis == Dense GE on 23-dim R_{2,2} (R=0, w_min0=6, N_var=258) and measure exact +6R shift with A_R^beta!
    S23_0 = build_triple_jet(L0, R22_ABC, neq0)
    w0, _, _ = run_weighted_mbasis_iter(S23_0, [-x for x in R22_WEIGHTS], neq0, False)
    w_min0 = min(w0)
    rk_mb0 = weighted_rank(w0, R22_WEIGHTS, w_min0)
    rk_ge0 = weighted_dense_ge_rank(S23_0, R22_WEIGHTS, w_min0, neq0)
    require(rk_mb0 == rk_ge0 == weighted_nvar(R22_WEIGHTS, w_min0) - 1, "R_{2,2} M-Basis vs Dense GE mismatch")

    S23 = build_triple_jet(L, R22_ABC, neq)
    w, _, Pmat = run_weighted_mbasis_iter(S23, [-x for x in R22_WEIGHTS], neq, True)
    bi = min(range(23), key=lambda i: w[i])
    w_min = w[bi]
    require(w_min == w_min0 + 6 * R and w_min <= B_res, f"+6R shift failed: w_min0={w_min0}, w_min={w_min}")
    rk_mb = weighted_rank(w, R22_WEIGHTS, w_min)
    require(rk_mb == weighted_nvar(R22_WEIGHTS, w_min) - 1, "R_{2,2} outer-cofactor 1D kernel check failed")

    V = Pmat[bi]
    i_L6 = R22_ABC.index((6, 0, 0))
    i_L5 = R22_ABC.index((5, 0, 0))
    i_L4Lp = R22_ABC.index((4, 1, 0))
    i_L3Lpp = R22_ABC.index((3, 0, 1))
    i_L2Lp2 = R22_ABC.index((2, 2, 0))
    i_LLpLpp = R22_ABC.index((1, 1, 1))
    i_Lp3 = R22_ABC.index((0, 3, 0))
    i_Lpp2 = R22_ABC.index((0, 0, 2))

    e1_rec = (exact_scalar_ratio(V[i_L4Lp], V[i_L6]) * inv_fp(3)) % P_SECP
    e2_rec = (exact_scalar_ratio(V[i_L3Lpp], V[i_L6]) * inv_fp(2)) % P_SECP
    require(e1_rec == (Q1 + Q2) % P_SECP and e2_rec == (Q1 * Q2) % P_SECP, "256-bit (e1, e2) recovery failed")
    require(exact_scalar_ratio(V[i_LLpLpp], V[i_L6]) == (3 * e1_rec * e2_rec) % P_SECP, "V_{LL'L''} syzygy failed")
    require(exact_scalar_ratio(V[i_L2Lp2], V[i_L6]) == (3 * (e1_rec * e1_rec - e2_rec)) % P_SECP, "V_{L^2 L'^2} syzygy failed")
    disc = (e1_rec * e1_rec - 4 * e2_rec) % P_SECP
    require(exact_scalar_ratio(V[i_Lp3], V[i_L6]) == (disc * e1_rec) % P_SECP, "V_{L'^3} discriminant syzygy failed")
    require(exact_scalar_ratio(V[i_Lpp2], V[i_L6]) == (inv_fp(4) * e1_rec * e1_rec * e2_rec) % P_SECP, "V_{L''^2} syzygy failed")

    sd = sqrt_secp(disc)
    inv2 = inv_fp(2)
    rA, rB = ((e1_rec + sd) * inv2) % P_SECP, ((e1_rec - sd) * inv2) % P_SECP
    require({rA, rB} == {Q1, Q2}, "blind 256-bit {Q1, Q2} root recovery failed")

    V6_q, r6 = poly_divmod(V[i_L6], poly_pow(AR, 6))
    V5_q, r5 = poly_divmod(V[i_L5], poly_pow(AR, 5))
    require(not r6 and not r5, "A_R^6 | V_{L^6} or A_R^5 | V_{L^5} failed")
    den_b = poly_scale(poly_mul(poly_deriv(AR), V6_q), 6)
    beta_rec = poly_mod(poly_mul(poly_scale(V5_q, P_SECP - 1), poly_mod_inv(den_b, AR)), AR)
    require(len(beta_rec) == 1 and beta_rec[0] == beta, "256-bit Depth-5 beta recovery failed")

    # 4b. Equal-exponent discriminant vanishing (Q1 == Q2 => V_{(L')^3} == 0)
    Feq = ser_mul(ser_pow_const1(g1, Q1, 290), ser_pow_const1(g2, Q1, 290), 290)
    Leq = ser_log_deriv(Feq, 284)
    weq, _, Peq = run_weighted_mbasis_iter(build_triple_jet(Leq, R22_ABC, 280), [-x for x in R22_WEIGHTS], 280, True)
    bieq = min(range(23), key=lambda i: weq[i])
    require(not Peq[bieq][i_Lp3], "V_{(L')^3} failed to vanish at Q1 == Q2")

    # 4c. 256-bit 9-dim Schwarzian Quotient Collapse S_9 (Q2 = -Q1, 4-distinct-H d = 1, R = 0 and R = 2)
    q_L4, q_Lp2, q_LLpp = S9_ABC.index((4, 0, 0)), S9_ABC.index((0, 2, 0)), S9_ABC.index((1, 0, 1))
    q_L3, q_Lpp = S9_ABC.index((3, 0, 0)), S9_ABC.index((0, 0, 1))
    for R_q in (0, 2):
        d_q = 1
        Bq = 2 * (2 * (4 * d_q - 3)) + 4 + 4 * R_q
        neq_q = weighted_nvar(S9_WEIGHTS, Bq) + 20
        M_q = neq_q + 6
        Qq, beta_q = rfp(), rfp()
        gq1 = mk_branch(rand_poly(d_q), rand_poly(d_q), rfp(), rfp(), M_q)
        gq2 = mk_branch(rand_poly(d_q), rand_poly(d_q), rfp(), rfp(), M_q)
        Fq = ser_mul(ser_pow_const1(gq1, Qq, M_q), ser_pow_const1(gq2, (-Qq) % P_SECP, M_q), M_q)
        ARq = rand_poly(R_q) if R_q > 0 else [1]
        if R_q > 0:
            Fq = ser_mul(ser_pow_const1(ARq, beta_q, M_q), Fq, M_q)
        Lq = ser_log_deriv(Fq, neq_q + 2)
        S9_vec = build_triple_jet(Lq, S9_ABC, neq_q)
        wq, _, Pq = run_weighted_mbasis_iter(S9_vec, [-x for x in S9_WEIGHTS], neq_q, True)
        biq = min(range(9), key=lambda i: wq[i])
        require(wq[biq] <= Bq, "S_9 w_min exceeded theoretical bound")
        rk_q = weighted_rank(wq, S9_WEIGHTS, wq[biq])
        rk_q_ge = weighted_dense_ge_rank(S9_vec, S9_WEIGHTS, wq[biq], neq_q)
        require(rk_q == rk_q_ge == weighted_nvar(S9_WEIGHTS, wq[biq]) - 1, "S_9 M-Basis vs Dense GE mismatch")
        Vq = Pq[biq]
        require(not poly_add(poly_scale(Vq[q_Lp2], 2), poly_scale(Vq[q_LLpp], 3)), "2*V_{L'^2} + 3*V_{LL''} != 0")
        Q2_a = (inv_fp(3) * exact_scalar_ratio(Vq[q_Lp2], Vq[q_L4])) % P_SECP
        Q2_b = ((-inv_fp(2)) * exact_scalar_ratio(Vq[q_LLpp], Vq[q_L4])) % P_SECP
        require(Q2_a == (Qq * Qq) % P_SECP == Q2_b, "S_9 weight-4 Q^2 recovery failed")
        if R_q == 0:
            Q2_c = ((-2) * exact_scalar_ratio(Vq[q_Lpp], Vq[q_L3])) % P_SECP
            require(Q2_c == (Qq * Qq) % P_SECP, "S_9 weight-3 Q^2 recovery failed")
        else:
            V4q, r4q = poly_divmod(Vq[q_L4], poly_pow(ARq, 4))
            V3q, r3q = poly_divmod(Vq[q_L3], poly_pow(ARq, 3))
            require(not r4q and not r3q, "A_R^4 | V_{L^4} or A_R^3 | V_{L^3} failed in S_9")
            den_q = poly_scale(poly_mul(poly_deriv(ARq), V4q), 4)
            bq_rec = poly_mod(poly_mul(poly_scale(V3q, P_SECP - 1), poly_mod_inv(den_q, ARq)), ARq)
            require(len(bq_rec) == 1 and bq_rec[0] == beta_q, "256-bit S_9 beta recovery failed")

    # 4d. Painleve-II ODE capture inside S_9: L'' = 2*L^3 + (c1*u + c0)*L + alpha
    neq_p2, M_p2 = 90, 94
    c1_p, c0_p, al_p = rfp(), rfp(), rfp()
    Lp2 = [0] * M_p2
    Lp2[0], Lp2[1] = rfp(), rfp()
    for k in range(M_p2 - 2):
        l3k = 0
        for a in range(k + 1):
            for b in range(k + 1 - a):
                l3k = (l3k + Lp2[a] * Lp2[b] * Lp2[k - a - b]) % P_SECP
        rhs = (2 * l3k + c0_p * Lp2[k] + (c1_p * Lp2[k - 1] if k > 0 else 0) + (al_p if k == 0 else 0)) % P_SECP
        Lp2[k + 2] = (rhs * inv_fp((k + 2) * (k + 1))) % P_SECP
    wp2, _, Pp2 = run_weighted_mbasis_iter(build_triple_jet(Lp2, S9_ABC, neq_p2), [-x for x in S9_WEIGHTS], neq_p2, True)
    bip2 = min(range(9), key=lambda i: wp2[i])
    require(wp2[bip2] == -1, f"expected Painleve-II L*P_II relation at w_min=-1, got {wp2[bip2]}")
    Vp2 = Pp2[bip2]
    sc_p2 = inv_fp(Vp2[q_LLpp][0])
    require(
        (Vp2[q_L4][0] * sc_p2) % P_SECP == (-2) % P_SECP
        and (Vp2[2][0] * sc_p2) % P_SECP == (-c0_p) % P_SECP
        and (Vp2[2][1] * sc_p2) % P_SECP == (-c1_p) % P_SECP
        and (Vp2[1][0] * sc_p2) % P_SECP == (-al_p) % P_SECP,
        "256-bit Painleve-II parameter recovery inside S_9 failed",
    )

    return {
        "status": "PASS",
        "r22_shift_delta_6R": f"+{w_min - w_min0} == 6*{R} (saves 2R over +8R)",
        "r22_256bit_Q1_Q2_beta_recovery": "PASS",
        "equal_exponent_disc_vanishing": "PASS",
        "s9_quotient_256bit_Q_beta_recovery": "PASS",
        "s9_painleve_ii_256bit_capture": "PASS",
        "sec": round(time.perf_counter() - t0, 3),
    }


# =============================================================================
# Suite 5: 9-Prime 62-Bit NTT + Garner CRT Weighted PM-Basis & E_7 Progressions
# =============================================================================

class NinePrimeNTTEngine:
    def __init__(self) -> None:
        self.primes = NTT_PRIMES
        self.roots = NTT_ROOTS
        self.k_cnt = len(self.primes)
        self.garner_inv: list[int] = []
        self.garner_basis_fp: list[int] = []
        self.p_mod_p = [[0] * self.k_cnt for _ in range(self.k_cnt)]
        prod_all = 1
        for i, pi in enumerate(self.primes):
            require(sp.isprime(pi), f"NTT modulus {pi} is not prime")
            require(pi > (1 << 61), f"NTT prime {pi} <= 2^61")
            pm1 = pi - 1
            v2 = 0
            while (pm1 & 1) == 0:
                v2 += 1
                pm1 >>= 1
            require(v2 >= 24, f"v_2(P_{i} - 1) = {v2} < 24")
            # Verify g_i is a primitive root of order P_i - 1
            gi = self.roots[i]
            require(pow(gi, pi - 1, pi) == 1, "Fermat check failed on NTT root")
            for qf in sp.factorint(pi - 1):
                require(pow(gi, (pi - 1) // qf, pi) != 1, f"g_{i}={gi} not primitive root mod {pi}")
            prod_mod_pi = 1
            prod_fp = 1
            for j in range(i):
                self.p_mod_p[j][i] = self.primes[j] % pi
                prod_mod_pi = (prod_mod_pi * self.p_mod_p[j][i]) % pi
                prod_fp = (prod_fp * self.primes[j]) % P_SECP
            self.garner_inv.append(pow(prod_mod_pi, pi - 2, pi))
            self.garner_basis_fp.append(prod_fp)
            prod_all *= pi

        # Dynamic-range zero-wraparound certification for m <= 64, M <= 524,288
        max_accum = 64 * ((1 << 19) + 64) * (P_SECP - 1) ** 2
        require(prod_all > (1 << 549) and prod_all > max_accum, "9-prime CRT dynamic range insufficient")
        self.prod_bits = prod_all.bit_length()
        self.tw_cache: dict[tuple[int, int, bool], tuple[list[list[int]], int]] = {}

    def _get_twiddles(self, p_idx: int, n: int, invert: bool) -> tuple[list[list[int]], int]:
        key = (p_idx, n, invert)
        if key in self.tw_cache:
            return self.tw_cache[key]
        mod = self.primes[p_idx]
        g = self.roots[p_idx]
        stages: list[list[int]] = []
        length = 2
        while length <= n:
            half = length >> 1
            w = pow(g, (mod - 1) // length, mod)
            if invert:
                w = pow(w, mod - 2, mod)
            row = [1] * half
            cur = 1
            for j in range(half):
                row[j] = cur
                cur = (cur * w) % mod
            stages.append(row)
            length <<= 1
        inv_n = pow(n, mod - 2, mod) if invert else 1
        self.tw_cache[key] = (stages, inv_n)
        return stages, inv_n

    def ntt(self, a: list[int], p_idx: int, invert: bool) -> None:
        n = len(a)
        mod = self.primes[p_idx]
        j = 0
        for i in range(1, n):
            bit = n >> 1
            while j & bit:
                j ^= bit
                bit >>= 1
            j ^= bit
            if i < j:
                a[i], a[j] = a[j], a[i]
        stages, inv_n = self._get_twiddles(p_idx, n, invert)
        length = 2
        for tw in stages:
            half = length >> 1
            for i in range(0, n, length):
                for k in range(half):
                    u = a[i + k]
                    v = (a[i + half + k] * tw[k]) % mod
                    s = u + v
                    a[i + k] = s - mod if s >= mod else s
                    d = u - v
                    a[i + half + k] = d + mod if d < 0 else d
            length <<= 1
        if invert:
            for i in range(n):
                a[i] = (a[i] * inv_n) % mod

    def garner_reconstruct(self, residues: list[int]) -> int:
        d = [0] * self.k_cnt
        for i in range(self.k_cnt):
            pi = self.primes[i]
            val = 0
            for j in range(i - 1, -1, -1):
                val = (val * self.p_mod_p[j][i] + d[j]) % pi
            d[i] = ((residues[i] - val) * self.garner_inv[i]) % pi
        acc = 0
        for i in range(self.k_cnt):
            acc = (acc + d[i] * self.garner_basis_fp[i]) % P_SECP
        return acc

    def poly_mul_ntt(self, a: list[int], b: list[int], max_len: int = -1) -> list[int]:
        if not a or not b:
            return []
        na, nb = len(a), len(b)
        if max_len > 0:
            na, nb = min(na, max_len), min(nb, max_len)
        out_len = na + nb - 1
        if max_len > 0:
            out_len = min(out_len, max_len)
        if na * nb <= 256:
            res = poly_mul(a[:na], b[:nb])
            return res[:out_len]
        n = 1
        while n < na + nb - 1:
            n <<= 1
        conv_p: list[list[int]] = []
        for p_idx, mod in enumerate(self.primes):
            fa = [a[i] % mod for i in range(na)] + [0] * (n - na)
            fb = [b[i] % mod for i in range(nb)] + [0] * (n - nb)
            self.ntt(fa, p_idx, False)
            self.ntt(fb, p_idx, False)
            for i in range(n):
                fa[i] = (fa[i] * fb[i]) % mod
            self.ntt(fa, p_idx, True)
            conv_p.append(fa[:out_len])
        return [self.garner_reconstruct([conv_p[p][t] for p in range(self.k_cnt)]) for t in range(out_len)]

    def matvec_residual(
        self,
        P1: list[list[list[int]]],
        F: list[list[int]],
        M1: int,
        M2: int,
    ) -> list[list[int]]:
        m = len(F)
        D1 = max(0, max(poly_deg(P1[i][j]) for i in range(m) for j in range(m)))
        M = M1 + M2
        lo = max(0, M1 - 1 - D1)
        len_f = M - lo
        n = 1
        while n < D1 + len_f:
            n <<= 1
        chk_off = (M1 - 1 - lo) if M1 > lo else -1
        g_off = M1 - lo

        res_p = [[[0] * (M2 + 1) for _ in range(m)] for _ in range(self.k_cnt)]
        for p_idx, mod in enumerate(self.primes):
            F_hat: list[list[int]] = []
            for j in range(m):
                lim = min(len(F[j]), M)
                fj = [(F[j][t] % mod if t < lim else 0) for t in range(lo, M)] + [0] * (n - len_f)
                self.ntt(fj, p_idx, False)
                F_hat.append(fj)
            for i in range(m):
                acc = [0] * n
                for j in range(m):
                    pij = P1[i][j]
                    if not pij:
                        continue
                    buf = [x % mod for x in pij] + [0] * (n - len(pij))
                    self.ntt(buf, p_idx, False)
                    fhj = F_hat[j]
                    for t in range(n):
                        acc[t] = (acc[t] + buf[t] * fhj[t]) % mod
                self.ntt(acc, p_idx, True)
                res_p[p_idx][i][0] = acc[chk_off] if chk_off >= 0 else 0
                for t in range(M2):
                    res_p[p_idx][i][t + 1] = acc[g_off + t]

        if chk_off >= 0:
            for i in range(m):
                chk_val = self.garner_reconstruct([res_p[p][i][0] for p in range(self.k_cnt)])
                require(chk_val == 0, f"PM-Basis sliced residual self-check (P1*F)[M1-1] != 0 at row {i}")

        G = [[0] * M2 for _ in range(m)]
        for i in range(m):
            for t in range(M2):
                G[i][t] = self.garner_reconstruct([res_p[p][i][t + 1] for p in range(self.k_cnt)])
        return G

    def matmul_poly(
        self,
        A: list[list[list[int]]],
        B: list[list[list[int]]],
    ) -> list[list[list[int]]]:
        m = len(A)
        dA = max(0, max(poly_deg(A[i][j]) for i in range(m) for j in range(m)))
        dB = max(0, max(poly_deg(B[i][j]) for i in range(m) for j in range(m)))
        out_len = dA + dB + 1
        n = 1
        while n < max(1, out_len):
            n <<= 1
        C_p = [[[[0] * out_len for _ in range(m)] for _ in range(m)] for _ in range(self.k_cnt)]
        for p_idx, mod in enumerate(self.primes):
            Ah = [[[] for _ in range(m)] for _ in range(m)]
            Bh = [[[] for _ in range(m)] for _ in range(m)]
            for i in range(m):
                for j in range(m):
                    if A[i][j]:
                        buf = [x % mod for x in A[i][j]] + [0] * (n - len(A[i][j]))
                        self.ntt(buf, p_idx, False)
                        Ah[i][j] = buf
                    if B[i][j]:
                        buf = [x % mod for x in B[i][j]] + [0] * (n - len(B[i][j]))
                        self.ntt(buf, p_idx, False)
                        Bh[i][j] = buf
            for i in range(m):
                for j in range(m):
                    acc = [0] * n
                    for k in range(m):
                        if Ah[i][k] and Bh[k][j]:
                            ak, bk = Ah[i][k], Bh[k][j]
                            for t in range(n):
                                acc[t] = (acc[t] + ak[t] * bk[t]) % mod
                    self.ntt(acc, p_idx, True)
                    C_p[p_idx][i][j] = acc[:out_len]
        C: list[list[list[int]]] = [[[] for _ in range(m)] for _ in range(m)]
        for i in range(m):
            for j in range(m):
                row_poly = [self.garner_reconstruct([C_p[p][i][j][t] for p in range(self.k_cnt)]) for t in range(out_len)]
                C[i][j] = poly_trim(row_poly)
        return C

    def pmbasis(
        self,
        F: list[list[int]],
        w_in: list[int],
        M: int,
        need_P: bool = True,
        M_base: int = 32,
    ) -> tuple[list[int], list[list[list[int]]]]:
        if M <= M_base:
            w, _, P = run_weighted_mbasis_iter(F, w_in, M, need_P)
            return w, P
        M1 = M // 2
        M2 = M - M1
        w1, P1 = self.pmbasis(F, w_in, M1, True, M_base)
        G = self.matvec_residual(P1, F, M1, M2)
        w2, P2 = self.pmbasis(G, w1, M2, need_P, M_base)
        if not need_P:
            return w2, []
        return w2, self.matmul_poly(P2, P1)

    def subproduct_tree(self, xs: list[int]) -> list[int]:
        cur = [[1, (-x) % P_SECP] for x in xs]
        while len(cur) > 1:
            nxt: list[list[int]] = []
            for i in range(0, len(cur), 2):
                if i + 1 < len(cur):
                    nxt.append(self.poly_mul_ntt(cur[i], cur[i + 1]))
                else:
                    nxt.append(cur[i])
            cur = nxt
        return cur[0]

    def newton_inv(self, f: list[int], M: int) -> list[int]:
        g = [inv_fp(f[0])]
        k = 1
        while k < M:
            lim = min(2 * k, M)
            fg = self.poly_mul_ntt(f[:lim], g, lim)
            h = [(-x) % P_SECP for x in fg] + [0] * (lim - len(fg))
            h[0] = (h[0] + 2) % P_SECP
            g = self.poly_mul_ntt(g, h, lim)
            g.extend([0] * (lim - len(g)))
            k = lim
        return g[:M]

    def newton_log_deriv(self, f: list[int], M: int) -> list[int]:
        fp = [((k + 1) * f[k + 1]) % P_SECP for k in range(M)]
        res = self.poly_mul_ntt(fp, self.newton_inv(f, M), M)
        return res + [0] * (M - len(res))

    def newton_pow(self, f: list[int], alpha: int, M: int) -> list[int]:
        invs = [0] + [inv_fp(k) for k in range(1, M + 1)]

        def n_log(ser: list[int], lim: int) -> list[int]:
            if lim <= 1:
                return [0] * lim
            fp = [((k + 1) * ser[k + 1]) % P_SECP if k + 1 < len(ser) else 0 for k in range(lim - 1)]
            ld = self.poly_mul_ntt(fp, self.newton_inv(ser, lim - 1), lim - 1)
            ld.extend([0] * (lim - 1 - len(ld)))
            return [0] + [(ld[k - 1] * invs[k]) % P_SECP for k in range(1, lim)]

        A = [(x * alpha) % P_SECP for x in n_log(f, M)]
        g = [1]
        k = 1
        while k < M:
            lim = min(2 * k, M)
            lg = n_log(g, lim)
            diff = [((A[i] if i < len(A) else 0) - lg[i]) % P_SECP for i in range(lim)]
            diff[0] = (diff[0] + 1) % P_SECP
            g = self.poly_mul_ntt(g, diff, lim)
            g.extend([0] * (lim - len(g)))
            k = lim
        return g[:M]


def ec_add_e7(P1: tuple[int, int] | None, P2: tuple[int, int] | None) -> tuple[int, int] | None:
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P_SECP == 0:
            return None
        lam = (3 * x1 * x1 * inv_fp(2 * y1)) % P_SECP
    else:
        lam = ((y2 - y1) * inv_fp(x2 - x1)) % P_SECP
    x3 = (lam * lam - x1 - x2) % P_SECP
    y3 = (lam * (x1 - x3) - y1) % P_SECP
    return x3, y3


def generate_e7_progression_xs(L: int) -> list[int]:
    qy = sqrt_secp((pow(BENCH_QX, 3, P_SECP) + 7) % P_SECP)
    if (qy & 1) == 0:
        qy = (-qy) % P_SECP
    cur: tuple[int, int] | None = (BENCH_QX, qy)
    G_pt = (SECP_GX, SECP_GY)
    require((qy * qy - pow(BENCH_QX, 3, P_SECP) - 7) % P_SECP == 0, "Q_0 not on E_7")
    require((SECP_GY * SECP_GY - pow(SECP_GX, 3, P_SECP) - 7) % P_SECP == 0, "G not on E_7")
    xs: list[int] = []
    for _ in range(L):
        require(cur is not None, "unexpected point at infinity in progression")
        xs.append(cur[0])
        cur = ec_add_e7(cur, G_pt)
    return xs


def verify_suite5_pmbasis_ntt_and_e7_progressions(rng: random.Random) -> dict[str, Any]:
    t0 = time.perf_counter()
    ntt = NinePrimeNTTEngine()
    rfp = lambda: rng.randrange(1, P_SECP - 1)
    rand_poly = lambda d: [1 if i == 0 else rfp() for i in range(d + 1)]

    # 5a. Generate canonical 256-bit E_7(F_{p_secp}) progression (L = 512) & verify subproduct + Newton series
    L_prog = 512
    xs = generate_e7_progression_xs(L_prog)
    Pi_512 = ntt.subproduct_tree(xs)
    require(len(Pi_512) == L_prog + 1 and Pi_512[0] == 1, "subproduct tree degree/constant term mismatch")
    L_ser = ntt.newton_log_deriv(Pi_512, 340)
    # Cross-check L_ser[0..11] against exact power sums -sum_{j=0}^{L-1} x_j^k
    for k in range(1, 13):
        ps = sum(pow(x, k, P_SECP) for x in xs) % P_SECP
        require(L_ser[k - 1] == (-ps) % P_SECP, f"Newton log-deriv vs power sum mismatch at k={k}")
    G16_ntt = ntt.newton_pow(Pi_512, inv_fp(16), 220)
    G16_ref = ser_pow_const1(Pi_512, inv_fp(16), 220)
    require(G16_ntt == G16_ref, "9-prime NTT Newton fractional power vs reference mismatch")

    # 5b. Bit-for-bit PM-Basis == Iterative M-Basis equivalence & basis annihilation across 4 families
    equiv_checks = [
        ("Bell-2", build_triple_jet(L_ser, [(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0)], 220), [0, 1, 2, 2], 220),
        ("Quotient-S9", build_triple_jet(L_ser, S9_ABC, 200), S9_WEIGHTS, 200),
        ("Depth5-R22", build_triple_jet(L_ser, R22_ABC, 180), R22_WEIGHTS, 180),
    ]
    # Add multi-step zero-discrepancy stress test
    S_stress = [[1 if (i == 0 and t == 0) else (rfp() if t >= 35 else 0) for t in range(195)] for i in range(5)]
    equiv_checks.append(("ZeroDisc-Stress", S_stress, [0, 1, 1, 2, 3], 195))

    for label, S_fam, sig_fam, M_fam in equiv_checks:
        w0 = [-s for s in sig_fam]
        w_mb, _, _ = run_weighted_mbasis_iter(S_fam, w0, M_fam, False)
        w_pm, P_pm = ntt.pmbasis(S_fam, w0, M_fam, True, M_base=24)
        require(sorted(w_mb) == sorted(w_pm), f"PM-Basis vs M-Basis sorted shift mismatch on {label}")
        m_dim = len(sig_fam)
        for i in range(m_dim):
            acc = [0] * M_fam
            for j in range(m_dim):
                require(poly_deg(P_pm[i][j]) <= w_pm[i] - w0[j], f"PM-Basis degree bound violated on {label}")
                if P_pm[i][j]:
                    prod = ntt.poly_mul_ntt(P_pm[i][j], S_fam[j], M_fam)
                    for t_idx, val in enumerate(prod):
                        acc[t_idx] = (acc[t_idx] + val) % P_SECP
            require(all(x == 0 for x in acc), f"PM-Basis annihilation P*F == 0 mod u^M failed on {label}")

    # 5c. Direct 256-bit Depth-5 S_9 + A_R^beta blind recovery from 9-prime NTT PM-Basis
    d_pm, R_pm = 1, 2
    B_pm = 2 * (2 * (4 * d_pm - 3)) + 4 + 4 * R_pm
    neq_pm = weighted_nvar(S9_WEIGHTS, B_pm) + 20
    M_pm = neq_pm + 6
    Q_pm, beta_pm = rfp(), rfp()
    AR_pm = rand_poly(R_pm)

    def mk_b_ntt(qa: int, qb: int) -> list[int]:
        pa = ntt.newton_pow(rand_poly(d_pm), qa, M_pm)
        pb = ntt.newton_pow(rand_poly(d_pm), qb, M_pm)
        ca, cb = rfp(), rfp()
        g = [((ca * pa[k] + cb * pb[k]) % P_SECP) for k in range(M_pm)]
        ig = inv_fp(g[0])
        return [(x * ig) % P_SECP for x in g]

    F_pm = ntt.poly_mul_ntt(
        ntt.newton_pow(AR_pm, beta_pm, M_pm),
        ntt.poly_mul_ntt(ntt.newton_pow(mk_b_ntt(rfp(), rfp()), Q_pm, M_pm), ntt.newton_pow(mk_b_ntt(rfp(), rfp()), (-Q_pm) % P_SECP, M_pm), M_pm),
        M_pm,
    )
    L_pm = ntt.newton_log_deriv(F_pm, neq_pm + 2)
    S9_pm = build_triple_jet(L_pm, S9_ABC, neq_pm)
    w_s9, P_s9 = ntt.pmbasis(S9_pm, [-x for x in S9_WEIGHTS], neq_pm, True, M_base=32)
    bi_s9 = min(range(9), key=lambda i: w_s9[i])
    Vs9 = P_s9[bi_s9]
    q_L4, q_Lp2, q_LLpp, q_L3 = S9_ABC.index((4, 0, 0)), S9_ABC.index((0, 2, 0)), S9_ABC.index((1, 0, 1)), S9_ABC.index((3, 0, 0))
    require(not poly_add(poly_scale(Vs9[q_Lp2], 2), poly_scale(Vs9[q_LLpp], 3)), "PM-Basis S_9 Schwarzian failed")
    Q2_pm = (inv_fp(3) * exact_scalar_ratio(Vs9[q_Lp2], Vs9[q_L4])) % P_SECP
    require(Q2_pm == (Q_pm * Q_pm) % P_SECP, "PM-Basis 256-bit Q^2 recovery failed")
    V4_pm, r4_pm = poly_divmod(Vs9[q_L4], poly_pow(AR_pm, 4))
    V3_pm, r3_pm = poly_divmod(Vs9[q_L3], poly_pow(AR_pm, 3))
    require(not r4_pm and not r3_pm, "PM-Basis A_R^4 | V_{L^4} failed")
    den_pm = poly_scale(poly_mul(poly_deriv(AR_pm), V4_pm), 4)
    beta_pm_rec = poly_mod(poly_mul(poly_scale(V3_pm, P_SECP - 1), poly_mod_inv(den_pm, AR_pm)), AR_pm)
    require(len(beta_pm_rec) == 1 and beta_pm_rec[0] == beta_pm, "PM-Basis 256-bit beta recovery failed")

    # 5d. Live 256-bit E_7(F_{p_secp}) progression full-rank certifications via 9-prime NTT PM-Basis
    # Build series up to N_eq = 320 on Pi_512
    dG16 = [G16_ntt[:210]]
    cur_g = G16_ntt[:216]
    for _ in range(1, 6):
        cur_g = [((k + 1) * cur_g[k + 1]) % P_SECP for k in range(len(cur_g) - 1)]
        dG16.append(cur_g[:210])

    dPi = [Pi_512[:320]]
    cur_p = Pi_512[:326]
    for _ in range(1, 5):
        cur_p = [((k + 1) * cur_p[k + 1]) % P_SECP for k in range(len(cur_p) - 1)]
        dPi.append(cur_p[:320])

    alg3_ser = [[1] + [0] * 319]
    for _ in range(3):
        alg3_ser.append(ntt.poly_mul_ntt(alg3_ser[-1], Pi_512[:320], 320))

    live_specs = [
        ("holonomic_aux_q16", dG16, [0, 1, 2, 3, 4, 5], 210, 31),
        ("euler_sparse_comp_t4", dPi, [0, 1, 2, 3, 4], 320, 61),
        ("algebraic_curve_r3", alg3_ser, [0, 0, 0, 0], 320, 78),
        ("bell2_depth4", build_triple_jet(L_ser, [(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0)], 320), [0, 1, 2, 2], 320, 77),
        ("bell3_depth4", build_triple_jet(L_ser, [(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0), (3, 0, 0), (1, 1, 0), (0, 0, 1)], 320), [0, 1, 2, 2, 3, 3, 3], 320, 42),
        ("quotient_s9_depth5", build_triple_jet(L_ser, S9_ABC, 320), S9_WEIGHTS, 320, 32),
        ("sylvester_r22_depth5", build_triple_jet(L_ser, R22_ABC, 320), R22_WEIGHTS, 320, 8),
    ]
    live_results: list[dict[str, Any]] = []
    for name, S_live, sig_live, neq_live, B_live in live_specs:
        nvar_live = weighted_nvar(sig_live, B_live)
        require(nvar_live <= neq_live, f"underdetermined live tuple {name}")
        w_live, _ = ntt.pmbasis(S_live, [-x for x in sig_live], neq_live, False, M_base=32)
        w_min_live = min(w_live)
        rk_live = weighted_rank(w_live, sig_live, B_live)
        require(w_min_live > B_live and rk_live == nvar_live, f"live E_7 progression failed full rank on {name}")
        live_results.append({
            "family": name,
            "m_dim": len(sig_live),
            "N_eq": neq_live,
            "B": B_live,
            "N_var": nvar_live,
            "w_min": w_min_live,
            "rank": rk_live,
            "full_rank": True,
        })

    return {
        "status": "PASS",
        "ntt_primes_verified": 9,
        "crt_modulus_bits": ntt.prod_bits,
        "pmbasis_vs_mbasis_equivalence_families": len(equiv_checks),
        "pmbasis_256bit_s9_blind_recovery": "PASS",
        "e7_progression_L512_full_rank_exclusions": live_results,
        "sec": round(time.perf_counter() - t0, 3),
    }


def main() -> int:
    t_all = time.perf_counter()
    rng = random.Random(2026122717)
    print("=== Paper XVII Deterministic 256-Bit & Symbolic Certificate Verifier ===")

    s1 = verify_suite1_symbolic_sylvester_and_schwarzian()
    print(f"  [1/5] PASS Symbolic 5x5 Sylvester a1^3*a2 stripping & S_9 Schwarzian ({s1['sec']:.2f}s)")

    s2 = verify_suite2_euler_composition_and_mbasis(rng)
    print(f"  [2/5] PASS Order-t Euler-Composition, zero-q_i fallback & M-Basis == Dense GE ({s2['sec']:.2f}s)")

    s3 = verify_suite3_bell_jet_depth4(rng)
    print(f"  [3/5] PASS Depth-4 linear lower bound & 256-bit Bell-Jet B_2..B_5 + Alg-Curve ({s3['sec']:.2f}s)")

    s4 = verify_suite4_depth5_sylvester_and_s9(rng)
    print(f"  [4/5] PASS Depth-5 23-dim R_{{2,2}} (+6R) & 9-dim Schwarzian S_9 + Painleve-II ({s4['sec']:.2f}s)")

    s5 = verify_suite5_pmbasis_ntt_and_e7_progressions(rng)
    print(f"  [5/5] PASS 9-Prime 62-Bit NTT + Garner CRT PM-Basis & 7/7 E_7(F_p) exclusions ({s5['sec']:.2f}s)")

    total_sec = round(time.perf_counter() - t_all, 3)
    require(total_sec < 300.0, f"verifier exceeded 300s budget ({total_sec:.2f}s)")

    receipt = {
        "status": "PASS",
        "paper": "Paper XVII: Nonlinear Bell-Jet and Sylvester-Schwarzian Differential-Algebraic Annihilators for Iterated Power Circuits and Sub-Quadratic Multi-Prime Order-Basis Reconstruction",
        "field": "F_{p_secp}, p_secp = 2^256 - 2^32 - 977",
        "python_optimize_safe": True,
        "total_wall_sec": total_sec,
        "suites": {
            "suite1_symbolic_sylvester_and_schwarzian": s1,
            "suite2_euler_composition_and_mbasis": s2,
            "suite3_bell_jet_depth4_and_lower_bound": s3,
            "suite4_depth5_sylvester_and_s9": s4,
            "suite5_nine_prime_ntt_pmbasis_and_e7": s5,
        },
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"ALL 5 PAPER XVII VERIFICATION SUITES PASSED (0 failures) in {total_sec:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
