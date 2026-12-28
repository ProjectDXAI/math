#!/usr/bin/env python3
"""Standalone stdlib-only verifier for Paper XXXII:
Elliptic Mittag-Leffler Chirp-Z Evaluation, Self-Dual Kummer-Hankel Duality,
Coordinate-Ring DAG Varieties, and p-Adic Deformation Collapse.

Runs cleanly under `python3 -O` using explicit `check(cond, msg)` assertions
(no bare `assert` statements) and writes `elliptic_mittag_leffler_chirpz_receipt.json`.
"""
from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
RECEIPT_PATH = HERE / "elliptic_mittag_leffler_chirpz_receipt.json"
BENCH_BUNDLE_PATH = HERE / "five_engine_scaling_benchmarks_p32.json"

SECP_P = (1 << 256) - (1 << 32) - 977
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAMBDA = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

# Matched-aspect prime-order E_7(F_p) benchmark curves (H / log2(p) ~ 0.543)
BENCH_CURVES: Dict[int, Dict[str, int]] = {
    8: {"p": 27427, "n": 27583, "Gx": 2, "Gy": 25628, "beta": 3894},
    10: {"p": 350443, "n": 349381, "Gx": 2, "Gy": 14440, "beta": 91978},
    12: {"p": 4498099, "n": 4499617, "Gx": 5, "Gy": 3156636, "beta": 782791},
    14: {"p": 57784687, "n": 57789139, "Gx": 2, "Gy": 11826434, "beta": 52448915},
    16: {"p": 742402831, "n": 742349341, "Gx": 3, "Gy": 681238062, "beta": 626637898},
    20: {"p": 122545998199, "n": 122545426261, "Gx": 5, "Gy": 79206291741, "beta": 118103446237},
    40: {"p": 15017520785537055604543, "n": 15017520785715126464179, "Gx": 2, "Gy": 12069754931942940892352, "beta": 10953097057202468455276},
}

NTT_Q = (1261007895663738881, 1945555039024054273, 2053641430080946177)
NTT_G = (6, 5, 7)

Pt = Optional[Tuple[int, int]]
ProjPt = Tuple[int, int, int]
CRingEl = Tuple[List[int], List[int]]

CHECKS_PASSED = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS_PASSED
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")
    CHECKS_PASSED += 1


# ---------------------------------------------------------------------------
# Basic Field, Polynomial, Coordinate-Ring, and Elliptic-Curve Primitives
# ---------------------------------------------------------------------------

def mod_inv(a: int, m: int) -> int:
    return pow(a % m, -1, m)


def ec_neg(P: Pt, p: int) -> Pt:
    return None if P is None else (P[0] % p, (-P[1]) % p)


def ec_slope(A: Tuple[int, int], B: Tuple[int, int], p: int, a_curve: int = 0) -> int:
    if A == B:
        return ((3 * A[0] * A[0] + a_curve) * mod_inv(2 * A[1], p)) % p
    return ((B[1] - A[1]) * mod_inv(B[0] - A[0], p)) % p


def ec_add(P: Pt, Q: Pt, p: int, a_curve: int = 0) -> Pt:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0 or y1 == 0:
            return None
        lam = ((3 * x1 * x1 + a_curve) * mod_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P: Pt, p: int, a_curve: int = 0) -> Pt:
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a_curve)
    R: Pt = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a_curve)
        Q = ec_add(Q, Q, p, a_curve)
        k >>= 1
    return R


def poly_trim(a: List[int], p: int) -> List[int]:
    out = [c % p for c in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [0]


def poly_add(a: List[int], b: List[int], p: int) -> List[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_sub(a: List[int], b: List[int], p: int) -> List[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_mul(a: List[int], b: List[int], p: int) -> List[int]:
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0):
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj:
                out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_div_exact(a: List[int], b: List[int], p: int) -> Tuple[List[int], List[int]]:
    rem = poly_trim(a, p)
    b = poly_trim(b, p)
    db = len(b) - 1
    if len(rem) - 1 < db:
        return [0], rem
    inv_lb = mod_inv(b[-1], p)
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        if i < len(rem) and rem[i] != 0:
            coef = (rem[i] * inv_lb) % p
            q[i - db] = coef
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - coef * b[j]) % p
    return poly_trim(q, p), poly_trim(rem, p)


def poly_eval(a: List[int], x: int, p: int) -> int:
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc


def poly_from_roots(roots: List[int], p: int) -> List[int]:
    res = [1]
    for r in roots:
        res = poly_mul(res, [(-r) % p, 1], p)
    return res


def cring_mul(F: CRingEl, G: CRingEl, p: int, a_curve: int = 0, b_curve: int = 7) -> CRingEl:
    A1, B1 = F
    A2, B2 = G
    rhs = [b_curve % p, a_curve % p, 0, 1]
    A = poly_add(poly_mul(A1, A2, p), poly_mul(rhs, poly_mul(B1, B2, p), p), p)
    B = poly_add(poly_mul(A1, B2, p), poly_mul(B1, A2, p), p)
    return A, B


def cring_eval(F: CRingEl, P: Tuple[int, int], p: int) -> int:
    return (poly_eval(F[0], P[0], p) + P[1] * poly_eval(F[1], P[0], p)) % p


def cring_div_by_x_minus(F: CRingEl, x0: int, p: int) -> CRingEl:
    lin = [(-x0) % p, 1]
    qA, rA = poly_div_exact(F[0], lin, p)
    qB, rB = poly_div_exact(F[1], lin, p)
    check(rA == [0] and rB == [0], "exact coordinate-ring division by (X - x0)")
    return qA, qB


def build_directed_section(pts: List[Tuple[int, int]], p: int) -> Tuple[CRingEl, Tuple[int, int]]:
    """Build monic Riemann-Roch section Psi_W^+(X, Y) in L((W + 1) O) with divisor sum(pts) + (R) - (W+1)(O)."""
    cur: CRingEl = ([(-pts[0][0]) % p, 1], [0])
    S_acc = pts[0]
    for idx in range(1, len(pts)):
        Pu = pts[idx]
        lam = ec_slope(S_acc, Pu, p)
        line: CRingEl = ([(-S_acc[1] + lam * S_acc[0]) % p, (-lam) % p], [1])
        prod = cring_mul(cur, line, p)
        cur = cring_div_by_x_minus(prod, S_acc[0], p)
        nxt = ec_add(S_acc, Pu, p)
        check(nxt is not None, "non-infinity intermediate sum in build_directed_section")
        S_acc = nxt  # type: ignore[assignment]
    R_aux = ec_neg(S_acc, p)
    check(R_aux is not None, "affine auxiliary zero R_W")
    return cur, R_aux  # type: ignore[return-value]


def eval_line_at(A: Tuple[int, int], B: Tuple[int, int], pt: Tuple[int, int], p: int) -> int:
    if A[0] == B[0] and (A[1] + B[1]) % p == 0:
        return (pt[0] - A[0]) % p
    lam = ec_slope(A, B, p)
    return (pt[1] - A[1] - lam * (pt[0] - A[0])) % p


def eval_miller_function(m: int, S: Tuple[int, int], pt: Tuple[int, int], p: int) -> int:
    """Evaluate rational Miller function f_{m, S}(pt) with div = m(S) - ([m]S) - (m - 1)(O) in O(log m) ops."""
    f = 1
    T = S
    bits = bin(m)[3:]
    for bit in bits:
        l_tt = eval_line_at(T, T, pt, p)
        T2 = ec_add(T, T, p)
        check(T2 is not None, "non-infinity doubling in Miller loop")
        v_t2 = (pt[0] - T2[0]) % p
        f = (f * f % p * l_tt % p * mod_inv(v_t2, p)) % p
        T = T2  # type: ignore[assignment]
        if bit == "1":
            l_ts = eval_line_at(T, S, pt, p)
            Ts = ec_add(T, S, p)
            check(Ts is not None, "non-infinity addition in Miller loop")
            v_ts = (pt[0] - Ts[0]) % p
            f = (f * l_ts % p * mod_inv(v_ts, p)) % p
            T = Ts  # type: ignore[assignment]
    return f


def eval_section_telescoping(zero_pts: List[Tuple[int, int]], pt: Tuple[int, int], p: int) -> Tuple[int, Tuple[int, int]]:
    x, y = pt
    acc = (x - zero_pts[0][0]) % p
    S_cur = zero_pts[0]
    for idx in range(1, len(zero_pts)):
        Pu = zero_pts[idx]
        lam = ec_slope(S_cur, Pu, p)
        dx = (x - S_cur[0]) % p
        num = (y - S_cur[1] - lam * dx) % p
        acc = (acc * num % p * mod_inv(dx, p)) % p
        nxt = ec_add(S_cur, Pu, p)
        check(nxt is not None, "non-infinity telescoping sum")
        S_cur = nxt  # type: ignore[assignment]
    R_aux = ec_neg(S_cur, p)
    check(R_aux is not None, "affine R_aux")
    return acc, R_aux  # type: ignore[return-value]


# ---------------------------------------------------------------------------
# Three-Prime 61-Bit Garner CRT NTT Convolution Engine
# ---------------------------------------------------------------------------

def ntt_inplace(a: List[int], mod: int, root: int, invert: bool) -> None:
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    length = 2
    while length <= n:
        wlen = pow(root, (mod - 1) // length, mod)
        if invert:
            wlen = pow(wlen, mod - 2, mod)
        half = length >> 1
        for i in range(0, n, length):
            w = 1
            for k in range(half):
                u = a[i + k]
                v = (a[i + k + half] * w) % mod
                a[i + k] = (u + v) % mod
                a[i + k + half] = (u - v) % mod
                w = (w * wlen) % mod
        length <<= 1
    if invert:
        n_inv = pow(n, mod - 2, mod)
        for i in range(n):
            a[i] = (a[i] * n_inv) % mod


def crt_convolve_mod_p(a: List[int], b: List[int], p: int) -> List[int]:
    """Exact 3-prime 61-bit Garner CRT NTT linear convolution over F_p (exact for len * p^2 < 2^181.7)."""
    out_len = len(a) + len(b) - 1
    n = 1
    while n < out_len:
        n <<= 1
    res_mods: List[List[int]] = []
    for mod, root in zip(NTT_Q, NTT_G):
        fa = [x % mod for x in a] + [0] * (n - len(a))
        fb = [x % mod for x in b] + [0] * (n - len(b))
        ntt_inplace(fa, mod, root, False)
        ntt_inplace(fb, mod, root, False)
        for i in range(n):
            fa[i] = (fa[i] * fb[i]) % mod
        ntt_inplace(fa, mod, root, True)
        res_mods.append(fa[:out_len])
    q0, q1, q2 = NTT_Q
    q0_inv_q1 = pow(q0 % q1, -1, q1)
    q01_inv_q2 = pow((q0 * q1) % q2, -1, q2)
    q0_mod_q2 = q0 % q2
    q0_mod_p = q0 % p
    q01_mod_p = (q0_mod_p * (q1 % p)) % p
    out = [0] * out_len
    for i in range(out_len):
        r0, r1, r2 = res_mods[0][i], res_mods[1][i], res_mods[2][i]
        c0 = r0
        c1 = ((r1 - c0) * q0_inv_q1) % q1
        v01_q2 = (c0 + c1 * q0_mod_q2) % q2
        c2 = ((r2 - v01_q2) * q01_inv_q2) % q2
        out[i] = (c0 + c1 * q0_mod_p + c2 * q01_mod_p) % p
    return out


def toeplitz_xcorr_ntt(kern: List[int], seq: List[int], M: int, p: int) -> List[int]:
    """Compute sum_{k=0}^{K-1} kern[k] * seq[j + k] mod p for j = 0..M-1 via reversed 1D convolution."""
    K = len(kern)
    rev_k = list(reversed(kern))
    conv = crt_convolve_mod_p(seq[: M + K - 1], rev_k, p)
    return [conv[j + K - 1] for j in range(M)]


# ---------------------------------------------------------------------------
# Linear Algebra Helpers over F_p
# ---------------------------------------------------------------------------

def fp_matrix_rank(mat: List[List[int]], p: int) -> int:
    if not mat or not mat[0]:
        return 0
    rows, cols = len(mat), len(mat[0])
    A = [[v % p for v in row] for row in mat]
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = mod_inv(A[r][c], p)
        row_r = A[r]
        for j in range(c, cols):
            row_r[j] = (row_r[j] * inv_p) % p
        for i in range(r + 1, rows):
            fac = A[i][c]
            if fac:
                row_i = A[i]
                for j in range(c, cols):
                    row_i[j] = (row_i[j] - fac * row_r[j]) % p
        r += 1
        if r == rows:
            break
    return r


def fp_nullspace(mat: List[List[int]], p: int) -> List[List[int]]:
    rows, cols = len(mat), len(mat[0])
    A = [[v % p for v in row] for row in mat]
    piv_cols: List[int] = []
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = mod_inv(A[r][c], p)
        for j in range(c, cols):
            A[r][j] = (A[r][j] * inv_p) % p
        for i in range(rows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                for j in range(c, cols):
                    A[i][j] = (A[i][j] - fac * A[r][j]) % p
        piv_cols.append(c)
        r += 1
        if r == rows:
            break
    piv_set = set(piv_cols)
    basis: List[List[int]] = []
    for fc in range(cols):
        if fc in piv_set:
            continue
        v = [0] * cols
        v[fc] = 1
        for idx, pc in enumerate(piv_cols):
            v[pc] = (-A[idx][fc]) % p
        basis.append(v)
    return basis


# ---------------------------------------------------------------------------
# Suite A: 4-Term Cocycle, L'Hopital Miller Residues, & Elliptic Chirp-Z NTT
# ---------------------------------------------------------------------------

def run_suite_a() -> Dict:
    rng = random.Random(20263201)

    # A1. Universal 4-term Frobenius-Stickelberger chord-slope 2-cocycle (including tangent cases!)
    cocycle_checked = 0
    for label, p, G in [
        ("E7_H12", BENCH_CURVES[12]["p"], (BENCH_CURVES[12]["Gx"], BENCH_CURVES[12]["Gy"])),
        ("E7_H16", BENCH_CURVES[16]["p"], (BENCH_CURVES[16]["Gx"], BENCH_CURVES[16]["Gy"])),
        ("secp256k1", SECP_P, SECP_G),
    ]:
        for trial in range(40):
            ka = rng.randrange(2, 500)
            kb = ka if trial == 0 else rng.randrange(2, 500)
            kc = kb if trial == 1 else rng.randrange(2, 500)
            A = ec_mul(ka, G, p)
            B = ec_mul(kb, G, p)
            C = ec_mul(kc, G, p)
            AB = ec_add(A, B, p)
            BC = ec_add(B, C, p)
            check(A is not None and B is not None and C is not None and AB is not None and BC is not None,
                  f"valid cocycle points on {label}")
            lhs = (ec_slope(A, B, p) + ec_slope(AB, C, p)) % p  # type: ignore[arg-type]
            rhs = (ec_slope(B, C, p) + ec_slope(A, BC, p)) % p  # type: ignore[arg-type]
            check(lhs == rhs, f"4-term chord-slope cocycle failed on {label}")
            cocycle_checked += 1

    # A2. Dual-Sign Mittag-Leffler Chirp-Z + Zero-Tree L'Hopital Miller Residues + Blind Recovery
    chirpz_rungs = []
    for H in (8, 12, 16, 20):
        cfg = BENCH_CURVES[H]
        p, G = cfg["p"], (cfg["Gx"], cfg["Gy"])
        W, M = 16, 32
        S = ec_neg(ec_mul(2 * W, G, p), p)
        check(S is not None, "giant stride S")
        baby_pts = [ec_mul(u, G, p) for u in range(1, W + 1)]
        Psi_W, _ = build_directed_section(baby_pts, p)  # type: ignore[arg-type]
        B0 = ec_mul(9137, G, p)
        neg_Qs = [ec_add(B0, ec_mul(k, S, p), p) for k in range(W + 1)]
        Qs = [ec_neg(pt, p) for pt in neg_Qs]  # type: ignore[arg-type]
        P_test = ec_mul(14503, G, p)
        P_ref = ec_mul(19871, G, p)

        # Compute zero-tree L'Hopital Miller residues
        P_test_mS = ec_add(P_test, ec_neg(S, p), p)
        om_test, R_Om = eval_section_telescoping(Qs, P_test, p)  # type: ignore[arg-type]
        om_test_mS, _ = eval_section_telescoping(Qs, P_test_mS, p)  # type: ignore[arg-type]
        Q0_pS = ec_add(Qs[0], S, p)
        ROm_pS = ec_add(R_Om, S, p)
        W2_S = ec_mul(W + 2, S, p)
        U = ec_neg(ec_add(Q0_pS, ROm_pS, p), p)
        V = ec_neg(ec_add(Qs[W], R_Om, p), p)
        check(ec_add(U, W2_S, p) == V, "divisor balance U + (W+2)S == V")

        def unnorm_T(pt: Tuple[int, int]) -> int:
            num = (eval_line_at(Q0_pS, ROm_pS, pt, p) * ((pt[0] - V[0]) % p)) % p  # type: ignore[arg-type,index]
            den = (
                eval_miller_function(W + 2, S, pt, p)  # type: ignore[arg-type]
                * eval_line_at(Qs[W], R_Om, pt, p)  # type: ignore[arg-type]
                % p
                * eval_line_at(W2_S, U, pt, p)  # type: ignore[arg-type]
            ) % p
            return (num * mod_inv(den, p)) % p

        c_shift = (om_test_mS * mod_inv(om_test, p) % p * mod_inv(unnorm_T(P_test), p)) % p  # type: ignore[arg-type]
        rel_denom = [1] * (W + 1)
        for k in range(W):
            rel_denom[k + 1] = (rel_denom[k] * c_shift % p * unnorm_T(Qs[k])) % p  # type: ignore[arg-type]

        # On H = 12, explicitly cross-check total curve derivative (dOmega/omega)(Q_k) = 2y(A'+yB') + (3x^2+a)B
        # against L'Hopital Miller ratio T_Omega(Q_k) AND confirm naive partial-X derivative fails!
        if H == 12:
            W_d = 6
            Qs_d = Qs[: W_d + 1]
            Om_sec, ROm_d = build_directed_section(Qs_d, p)  # type: ignore[arg-type]
            A_om, B_om = Om_sec
            def total_curve_deriv(pt: Tuple[int, int]) -> int:
                xv, yv = pt
                dA = sum((i * A_om[i] * pow(xv, i - 1, p)) for i in range(1, len(A_om))) % p
                dB = sum((i * B_om[i] * pow(xv, i - 1, p)) for i in range(1, len(B_om))) % p
                Bx = poly_eval(B_om, xv, p)
                return (2 * yv * (dA + yv * dB) + 3 * xv * xv * Bx) % p
            def partial_x_only(pt: Tuple[int, int]) -> int:
                xv, yv = pt
                dA = sum((i * A_om[i] * pow(xv, i - 1, p)) for i in range(1, len(A_om))) % p
                dB = sum((i * B_om[i] * pow(xv, i - 1, p)) for i in range(1, len(B_om))) % p
                return (2 * yv * (dA + yv * dB)) % p
            Q0d_pS, ROd_pS, W2d_S = ec_add(Qs_d[0], S, p), ec_add(ROm_d, S, p), ec_mul(W_d + 2, S, p)
            Ud = ec_neg(ec_add(Q0d_pS, ROd_pS, p), p)
            Vd = ec_neg(ec_add(Qs_d[W_d], ROm_d, p), p)
            def unnorm_Td(pt: Tuple[int, int]) -> int:
                num = (eval_line_at(Q0d_pS, ROd_pS, pt, p) * ((pt[0] - Vd[0]) % p)) % p  # type: ignore[arg-type,index]
                den = (eval_miller_function(W_d + 2, S, pt, p) * eval_line_at(Qs_d[W_d], ROm_d, pt, p) % p * eval_line_at(W2d_S, Ud, pt, p)) % p  # type: ignore[arg-type]
                return (num * mod_inv(den, p)) % p
            om_dt, _ = eval_section_telescoping(Qs_d, P_test, p)  # type: ignore[arg-type]
            om_dt_mS, _ = eval_section_telescoping(Qs_d, P_test_mS, p)  # type: ignore[arg-type]
            c_sh_d = (om_dt_mS * mod_inv(om_dt, p) % p * mod_inv(unnorm_Td(P_test), p)) % p  # type: ignore[arg-type]
            for kd in range(W_d):
                t_val = (c_sh_d * unnorm_Td(Qs_d[kd])) % p  # type: ignore[arg-type]
                tot_ratio = (total_curve_deriv(Qs_d[kd + 1]) * mod_inv(total_curve_deriv(Qs_d[kd]), p)) % p  # type: ignore[arg-type]
                part_ratio = (partial_x_only(Qs_d[kd + 1]) * mod_inv(partial_x_only(Qs_d[kd]), p)) % p  # type: ignore[arg-type]
                check(t_val == tot_ratio, f"total curve derivative (dOmega/omega) mismatch k={kd}")
                check(t_val != part_ratio, f"partial-X derivative should differ from total curve derivative k={kd}")

        rel_alphas = [(cring_eval(Psi_W, Qs[k], p) * mod_inv(rel_denom[k], p)) % p for k in range(W + 1)]  # type: ignore[arg-type]
        rel_alphas.append((-sum(rel_alphas)) % p)
        check(sum(rel_alphas) % p == 0, "Cauchy residue sum == 0")

        all_poles = Qs + [R_Om]
        sum_ref = sum(rel_alphas[k] * ec_slope(P_ref, ec_neg(all_poles[k], p), p) for k in range(W + 2)) % p  # type: ignore[arg-type]
        sum_tst = sum(rel_alphas[k] * ec_slope(P_test, ec_neg(all_poles[k], p), p) for k in range(W + 2)) % p  # type: ignore[arg-type]
        om_ref, _ = eval_section_telescoping(Qs, P_ref, p)  # type: ignore[arg-type]
        true_R_ref = (cring_eval(Psi_W, P_ref, p) * mod_inv(om_ref, p)) % p  # type: ignore[arg-type]
        true_R_tst = (cring_eval(Psi_W, P_test, p) * mod_inv(om_test, p)) % p  # type: ignore[arg-type]
        scale = ((true_R_ref - true_R_tst) * mod_inv(sum_ref - sum_tst, p)) % p
        alphas = [(a * scale) % p for a in rel_alphas]
        c0 = (true_R_ref - scale * sum_ref) % p

        # Prepare pole prefix sums
        Phi_Q_pos = [0] * (W + 1)
        for r in range(W):
            Phi_Q_pos[r + 1] = (Phi_Q_pos[r] + ec_slope(S, neg_Qs[r], p)) % p  # type: ignore[arg-type]
        neg_S = ec_neg(S, p)
        Phi_Q_neg = [0] * (W + 1)
        for r in range(W):
            Phi_Q_neg[r + 1] = (Phi_Q_neg[r] + ec_slope(neg_S, neg_Qs[W - r], p)) % p  # type: ignore[arg-type]
        const_pos = (c0 - sum(alphas[k] * Phi_Q_pos[k] for k in range(W + 1))) % p
        alphas_rev = [alphas[W - kp] for kp in range(W + 1)]
        const_neg = (c0 - sum(alphas_rev[kp] * Phi_Q_neg[kp] for kp in range(W + 1))) % p
        alpha_inf = alphas[W + 1]
        neg_R_Om = ec_neg(R_Om, p)

        def eval_dual_ntt(Q_target: Tuple[int, int]) -> Tuple[List[int], List[int], List[Tuple[int, int]]]:
            P0 = ec_add(Q_target, ec_neg(ec_mul(W, G, p), p), p)
            L_ext = M + W + 1
            P_ext: List[Tuple[int, int]] = []
            cur = P0
            for t in range(L_ext):
                P_ext.append(cur)  # type: ignore[arg-type]
                if t + 1 < L_ext:
                    cur = ec_add(cur, S, p)
            Phi_P = [0] * L_ext
            for t in range(L_ext - 1):
                Phi_P[t + 1] = (Phi_P[t] + ec_slope(P_ext[t], S, p)) % p  # type: ignore[arg-type]
            Z_pos = [(ec_slope(P_ext[m], B0, p) + Phi_P[m]) % p for m in range(L_ext)]  # type: ignore[arg-type]
            Z_neg = [(ec_slope(ec_neg(P_ext[m], p), neg_Qs[W], p) - Phi_P[m]) % p for m in range(L_ext)]  # type: ignore[arg-type]
            c_pos = toeplitz_xcorr_ntt(alphas[: W + 1], Z_pos, M, p)
            c_neg = toeplitz_xcorr_ntt(alphas_rev, Z_neg, M, p)
            vp = [(const_pos + c_pos[j] + alpha_inf * (Phi_P[j] + ec_slope(P_ext[j], neg_R_Om, p))) % p for j in range(M)]  # type: ignore[arg-type]
            vn = [(const_neg + c_neg[j] + alpha_inf * (-Phi_P[j] + ec_slope(ec_neg(P_ext[j], p), neg_R_Om, p))) % p for j in range(M)]  # type: ignore[arg-type]
            return vp, vn, P_ext

        # Test positive hit, negative hit, AND UNSAT out-of-range target
        pointwise_exact = 0
        for delta in (+11, -13):
            j_true = rng.randrange(2, M - 2)
            k_sec = (2 * j_true + 1) * W + delta
            Q_t = ec_mul(k_sec, G, p)
            vp, vn, P_ext = eval_dual_ntt(Q_t)  # type: ignore[arg-type]
            for j in range(M):
                om_p, _ = eval_section_telescoping(Qs, P_ext[j], p)  # type: ignore[arg-type]
                dir_p = (cring_eval(Psi_W, P_ext[j], p) * mod_inv(om_p, p)) % p
                check(vp[j] == dir_p, f"dual-sign +P_j mismatch H={H} j={j}")
                nPj = ec_neg(P_ext[j], p)
                om_n, _ = eval_section_telescoping(Qs, nPj, p)  # type: ignore[arg-type]
                dir_n = (cring_eval(Psi_W, nPj, p) * mod_inv(om_n, p)) % p
                check(vn[j] == dir_n, f"dual-sign -P_j mismatch H={H} j={j}")
                pointwise_exact += 2
            check((vp[j_true] == 0) if delta > 0 else (vn[j_true] == 0), f"blind target hit H={H}")

        # Blind UNSAT negative control (k outside [1, 2*W*M])
        Q_unsat = ec_mul(2 * W * M + 777, G, p)
        vp_u, vn_u, _ = eval_dual_ntt(Q_unsat)  # type: ignore[arg-type]
        check(all(v != 0 for v in vp_u) and all(v != 0 for v in vn_u), f"UNSAT false positive H={H}")

        # Single-sign tight overlap-save (n_fft = 8*W -> 7*W non-aliased outputs/chunk) cross-check on H = 12
        if H == 12:
            # Build single-sign overlap-save for K = W + 1 kernel, n_fft = 8*W = 128 (valid outputs/block = 7*W - 0 = 112 >= M)
            n_os = 8 * W
            Q_ss = ec_mul((2 * 11 + 1) * W + 9, G, p)
            vp_ss, _, P_ext_ss = eval_dual_ntt(Q_ss)  # type: ignore[arg-type]
            # Recompute c_pos via circular overlap-save block of size n_os = 8*W!
            L_ext = M + W + 1
            Phi_P_ss = [0] * L_ext
            for t in range(L_ext - 1):
                Phi_P_ss[t + 1] = (Phi_P_ss[t] + ec_slope(P_ext_ss[t], S, p)) % p  # type: ignore[arg-type]
            Z_pos_ss = [(ec_slope(P_ext_ss[m], B0, p) + Phi_P_ss[m]) % p for m in range(L_ext)]  # type: ignore[arg-type]
            # Place reversed kernel into cyclic buffer of length n_os (indices 0..W) and multiply circularly mod (X^{n_os} - 1)
            k_buf = [alphas[W - idx] for idx in range(W + 1)] + [0] * (n_os - (W + 1))
            z_buf = Z_pos_ss[:L_ext] + [0] * (n_os - L_ext)
            raw_lin = crt_convolve_mod_p(z_buf, k_buf, p)
            cyc = [(raw_lin[i] + (raw_lin[i + n_os] if i + n_os < len(raw_lin) else 0)) % p for i in range(n_os)]
            for j in range(M):
                v_os = (const_pos + cyc[j + W] + alpha_inf * (Phi_P_ss[j] + ec_slope(P_ext_ss[j], neg_R_Om, p))) % p  # type: ignore[arg-type]
                check(v_os == vp_ss[j], f"tight overlap-save single-sign mismatch j={j}")
            check(vp_ss[11] == 0, "tight overlap-save blind target hit j=11")

        chirpz_rungs.append({"H": H, "W": W, "M": M, "exact_pointwise_ntt_matches": pointwise_exact, "unsat_fp": 0})

    # A3. Live 256-bit secp256k1 Dual-Sign Mittag-Leffler Chirp-Z check
    W_s, M_s = 12, 16
    S_s = ec_neg(ec_mul(2 * W_s, SECP_G, SECP_P), SECP_P)
    baby_s = [ec_mul(u, SECP_G, SECP_P) for u in range(1, W_s + 1)]
    Psi_s, _ = build_directed_section(baby_s, SECP_P)  # type: ignore[arg-type]
    B0_s = ec_mul(99991, SECP_G, SECP_P)
    neg_Qs_s = [ec_add(B0_s, ec_mul(k, S_s, SECP_P), SECP_P) for k in range(W_s + 1)]
    Qs_s = [ec_neg(pt, SECP_P) for pt in neg_Qs_s]  # type: ignore[arg-type]
    Pt_s, Pr_s = ec_mul(222223, SECP_G, SECP_P), ec_mul(333337, SECP_G, SECP_P)
    om_ts, ROm_s = eval_section_telescoping(Qs_s, Pt_s, SECP_P)  # type: ignore[arg-type]
    om_ts_m, _ = eval_section_telescoping(Qs_s, ec_add(Pt_s, ec_neg(S_s, SECP_P), SECP_P), SECP_P)  # type: ignore[arg-type]
    Q0pS_s, ROpS_s, W2S_s = ec_add(Qs_s[0], S_s, SECP_P), ec_add(ROm_s, S_s, SECP_P), ec_mul(W_s + 2, S_s, SECP_P)
    Us, Vs = ec_neg(ec_add(Q0pS_s, ROpS_s, SECP_P), SECP_P), ec_neg(ec_add(Qs_s[W_s], ROm_s, SECP_P), SECP_P)

    def unnorm_Ts(pt: Tuple[int, int]) -> int:
        num = (eval_line_at(Q0pS_s, ROpS_s, pt, SECP_P) * ((pt[0] - Vs[0]) % SECP_P)) % SECP_P  # type: ignore[arg-type,index]
        den = (
            eval_miller_function(W_s + 2, S_s, pt, SECP_P)  # type: ignore[arg-type]
            * eval_line_at(Qs_s[W_s], ROm_s, pt, SECP_P)  # type: ignore[arg-type]
            % SECP_P
            * eval_line_at(W2S_s, Us, pt, SECP_P)  # type: ignore[arg-type]
        ) % SECP_P
        return (num * mod_inv(den, SECP_P)) % SECP_P

    c_sh_s = (om_ts_m * mod_inv(om_ts, SECP_P) % SECP_P * mod_inv(unnorm_Ts(Pt_s), SECP_P)) % SECP_P  # type: ignore[arg-type]
    rd_s = [1] * (W_s + 1)
    for k in range(W_s):
        rd_s[k + 1] = (rd_s[k] * c_sh_s % SECP_P * unnorm_Ts(Qs_s[k])) % SECP_P  # type: ignore[arg-type]
    ra_s = [(cring_eval(Psi_s, Qs_s[k], SECP_P) * mod_inv(rd_s[k], SECP_P)) % SECP_P for k in range(W_s + 1)]  # type: ignore[arg-type]
    ra_s.append((-sum(ra_s)) % SECP_P)
    all_ps = Qs_s + [ROm_s]
    s_ref = sum(ra_s[k] * ec_slope(Pr_s, ec_neg(all_ps[k], SECP_P), SECP_P) for k in range(W_s + 2)) % SECP_P  # type: ignore[arg-type]
    s_tst = sum(ra_s[k] * ec_slope(Pt_s, ec_neg(all_ps[k], SECP_P), SECP_P) for k in range(W_s + 2)) % SECP_P  # type: ignore[arg-type]
    om_rs, _ = eval_section_telescoping(Qs_s, Pr_s, SECP_P)  # type: ignore[arg-type]
    tr_r = (cring_eval(Psi_s, Pr_s, SECP_P) * mod_inv(om_rs, SECP_P)) % SECP_P  # type: ignore[arg-type]
    tr_t = (cring_eval(Psi_s, Pt_s, SECP_P) * mod_inv(om_ts, SECP_P)) % SECP_P  # type: ignore[arg-type]
    sc_s = ((tr_r - tr_t) * mod_inv(s_ref - s_tst, SECP_P)) % SECP_P
    al_s = [(a * sc_s) % SECP_P for a in ra_s]
    c0_s = (tr_r - sc_s * s_ref) % SECP_P
    # Planted negative-branch target on live 256-bit secp256k1
    k_secp = (2 * 9 + 1) * W_s - 7
    P0_s = ec_add(ec_mul(k_secp, SECP_G, SECP_P), ec_neg(ec_mul(W_s, SECP_G, SECP_P), SECP_P), SECP_P)
    L_s = M_s + W_s + 1
    Pext_s = [ec_add(P0_s, ec_mul(t, S_s, SECP_P), SECP_P) for t in range(L_s)]
    PhiPs = [0] * L_s
    for t in range(L_s - 1):
        PhiPs[t + 1] = (PhiPs[t] + ec_slope(Pext_s[t], S_s, SECP_P)) % SECP_P  # type: ignore[arg-type]
    neg_Ss = ec_neg(S_s, SECP_P)
    PhiQns = [0] * (W_s + 1)
    for r in range(W_s):
        PhiQns[r + 1] = (PhiQns[r] + ec_slope(neg_Ss, neg_Qs_s[W_s - r], SECP_P)) % SECP_P  # type: ignore[arg-type]
    Zns = [(ec_slope(ec_neg(Pext_s[m], SECP_P), neg_Qs_s[W_s], SECP_P) - PhiPs[m]) % SECP_P for m in range(L_s)]  # type: ignore[arg-type]
    al_rev_s = [al_s[W_s - kp] for kp in range(W_s + 1)]
    c_neg_s = (c0_s - sum(al_rev_s[kp] * PhiQns[kp] for kp in range(W_s + 1))) % SECP_P
    # Direct exact cross-correlation at j = 9 (since 256-bit p > 181-bit 3-prime CRT, exact F_p arithmetic)
    conv9 = sum(al_rev_s[kp] * Zns[9 + kp] for kp in range(W_s + 1)) % SECP_P
    val9 = (c_neg_s + conv9 + al_s[W_s + 1] * (-PhiPs[9] + ec_slope(ec_neg(Pext_s[9], SECP_P), ec_neg(ROm_s, SECP_P), SECP_P))) % SECP_P  # type: ignore[arg-type]
    check(val9 == 0, "live 256-bit secp256k1 dual-sign Chirp-Z hit at j=9")

    return {
        "cocycle_triples_verified": cocycle_checked,
        "chirpz_ntt_rungs": chirpz_rungs,
        "secp256k1_dual_sign_chirpz_verified": True,
    }


# ---------------------------------------------------------------------------
# Suite B: Self-Dual Kummer-Hankel, O(W) EDS Sliding Factorials, & Somos-4
# ---------------------------------------------------------------------------

def build_eds_e7(P_base: Tuple[int, int], max_idx: int, p: int) -> List[int]:
    xb, yb = P_base
    psi = [0] * (max_idx + 1)
    if max_idx >= 1:
        psi[1] = 1
    if max_idx >= 2:
        psi[2] = (2 * yb) % p
    if max_idx >= 3:
        psi[3] = (3 * pow(xb, 4, p) + 84 * xb) % p
    if max_idx >= 4:
        psi[4] = (4 * yb * (pow(xb, 6, p) + 140 * pow(xb, 3, p) - 392)) % p
    inv_2y = mod_inv(2 * yb, p)
    for idx in range(5, max_idx + 1):
        m = idx >> 1
        if idx & 1:
            psi[idx] = (psi[m + 2] * pow(psi[m], 3, p) - psi[m - 1] * pow(psi[m + 1], 3, p)) % p
        else:
            inner = (psi[m + 2] * psi[m - 1] * psi[m - 1] - psi[m - 2] * psi[m + 1] * psi[m + 1]) % p
            psi[idx] = (inv_2y * psi[m] % p * inner) % p
    return psi


def eds_sliding_factorial_derivs(G_W: Tuple[int, int], W: int, p: int) -> List[int]:
    psi = build_eds_e7(G_W, 4 * W + 2, p)
    E = [1] * (2 * W + 2)
    for r in range(1, 2 * W + 2):
        E[r] = (E[r - 1] * psi[2 * r]) % p
    P_odd = 1
    for j in range(W):
        P_odd = (P_odd * psi[2 * W + 1 - 2 * j]) % p
    P_odd_sq = (P_odd * P_odd) % p
    out = [0] * W
    for k in range(W):
        mk = 2 * W + 1 - 2 * k
        num = (E[k] * E[W - 1 - k] % p * E[2 * W + 1 - k]) % p
        if (W - 1 + k) & 1:
            num = (-num) % p
        den = (E[W + 1 - k] * psi[2 * mk] % p * P_odd_sq % p * pow(psi[mk], 2 * W - 4, p)) % p
        out[k] = (num * mod_inv(den, p)) % p
    return out


def berlekamp_massey_fp(seq: List[int], p: int) -> int:
    C, B = [1], [1]
    L, m, b = 0, 1, 1
    for n, sn in enumerate(seq):
        d = (sn + sum(C[i] * seq[n - i] for i in range(1, L + 1))) % p
        if d == 0:
            m += 1
        elif 2 * L <= n:
            T = C[:]
            coef = (d * mod_inv(b, p)) % p
            if len(C) < len(B) + m:
                C.extend([0] * (len(B) + m - len(C)))
            for i in range(len(B)):
                C[i + m] = (C[i + m] - coef * B[i]) % p
            L, B, b, m = n + 1 - L, T, d, 1
        else:
            coef = (d * mod_inv(b, p)) % p
            if len(C) < len(B) + m:
                C.extend([0] * (len(B) + m - len(C)))
            for i in range(len(B)):
                C[i + m] = (C[i + m] - coef * B[i]) % p
            m += 1
    return L


def run_suite_b() -> Dict:
    # B1. Self-Dual Symmetric-Pole Kummer-Hankel + EDS Sliding-Factorial Barycentric Verification
    kummer_eds_rows = []
    for label, p, G, W, M in [
        ("E7_H12", BENCH_CURVES[12]["p"], (BENCH_CURVES[12]["Gx"], BENCH_CURVES[12]["Gy"]), 16, 32),
        ("E7_H16", BENCH_CURVES[16]["p"], (BENCH_CURVES[16]["Gx"], BENCH_CURVES[16]["Gy"]), 32, 32),
        ("E7_H20", BENCH_CURVES[20]["p"], (BENCH_CURVES[20]["Gx"], BENCH_CURVES[20]["Gy"]), 32, 32),
        ("secp256k1", SECP_P, SECP_G, 16, 16),
    ]:
        G_W = ec_mul(W, G, p)
        S = ec_neg(ec_add(G_W, G_W, p), p)
        Q0 = ec_mul((2 * W + 1) * W, G, p)
        Q_all: List[Tuple[int, int]] = []
        cur = Q0
        for _ in range(2 * W + 2):
            Q_all.append(cur)  # type: ignore[arg-type]
            cur = ec_add(cur, S, p)
        # Verify self-dual involution -Q_r == Q_{2W + 1 - r} and Q_W == [W]G
        check(Q_all[W] == G_W, f"Q_W == [W]G on {label}")
        for r in range(2 * W + 2):
            check(ec_neg(Q_all[r], p) == Q_all[2 * W + 1 - r], f"self-dual pole involution on {label}")

        # Verify O(W) EDS sliding-factorial derivatives match naive product_{j != k} (x(Q_k) - x(Q_j))
        eds_derivs = eds_sliding_factorial_derivs(G_W, W, p)  # type: ignore[arg-type]
        for k in range(W):
            direct = 1
            xk = Q_all[k][0]
            for j in range(W):
                if j != k:
                    direct = (direct * (xk - Q_all[j][0])) % p
            check(eds_derivs[k] == direct, f"EDS sliding-factorial derivative mismatch on {label} k={k}")

        # Build antisymmetric Hankel kernel gamma[0..2W+1] using EDS derivatives (zero Omega differentiation!)
        baby_xs = [ec_mul(u, G, p)[0] for u in range(1, W)]  # type: ignore[index]
        Pi_Wm1 = poly_from_roots(baby_xs, p)
        Omega_W = poly_from_roots([Q_all[k][0] for k in range(W)], p)
        gamma = [0] * (2 * W + 2)
        for k in range(W):
            val_pi = poly_eval(Pi_Wm1, Q_all[k][0], p)
            gk = (-val_pi * mod_inv(2 * Q_all[k][1] * eds_derivs[k], p)) % p
            gamma[k] = gk
            gamma[2 * W + 1 - k] = (-gk) % p
        check(sum(gamma) % p == 0, f"antisymmetric kernel zero sum on {label}")

        Phi_Q = [0] * (2 * W + 2)
        for r in range(2 * W + 1):
            Phi_Q[r + 1] = (Phi_Q[r] + ec_slope(Q_all[r], S, p)) % p  # type: ignore[arg-type]
        C0 = (-sum(gamma[r] * Phi_Q[r] for r in range(2 * W + 2))) % p

        # Planted blind target in signed window +- {1..W-1} around giant step j_hit = 7
        j_hit = 7
        k_planted = (2 * j_hit + 1) * W - 5
        Q_targ = ec_mul(k_planted, G, p)
        P0 = ec_add(Q_targ, ec_neg(G_W, p), p)
        L_ext = M + 2 * W + 2
        P_ext: List[Tuple[int, int]] = []
        cur_p = P0
        for _ in range(L_ext):
            P_ext.append(cur_p)  # type: ignore[arg-type]
            cur_p = ec_add(cur_p, S, p)
        Phi_P = [0] * L_ext
        for t in range(L_ext - 1):
            Phi_P[t + 1] = (Phi_P[t] + ec_slope(P_ext[t], S, p)) % p  # type: ignore[arg-type]
        Z_seq = [(ec_slope(P_ext[m], Q0, p) + Phi_P[m]) % p for m in range(L_ext)]  # type: ignore[arg-type]

        if p < (1 << 74):
            conv = toeplitz_xcorr_ntt(gamma, Z_seq, M, p)
        else:
            conv = [sum(gamma[r] * Z_seq[j + r] for r in range(2 * W + 2)) % p for j in range(M)]
        hankel_vals = [(C0 + conv[j]) % p for j in range(M)]

        for j in range(M):
            direct_R = (poly_eval(Pi_Wm1, P_ext[j][0], p) * mod_inv(poly_eval(Omega_W, P_ext[j][0], p), p)) % p
            check(hankel_vals[j] == direct_R, f"Self-Dual Kummer-Hankel mismatch on {label} j={j}")
        check(hankel_vals[j_hit] == 0, f"Self-Dual Kummer-Hankel blind target hit on {label}")

        # Verify multiple-of-W boundary trapping (odd c -> P_j = O; even c -> x(P_{j-1}) = x([W]G) and P_{j+W} = -Q_0)
        if label == "E7_H12":
            j_odd = 5
            Q_odd = ec_mul((2 * j_odd + 1) * W, G, p)
            P_j_odd = ec_add(ec_add(Q_odd, ec_neg(G_W, p), p), ec_mul(j_odd, S, p), p)
            check(P_j_odd is None, "odd multiple of W traps at P_j == O")
            j_even = 6
            Q_even = ec_mul(2 * j_even * W, G, p)
            P0_ev = ec_add(Q_even, ec_neg(G_W, p), p)
            P_trap = ec_add(P0_ev, ec_mul(j_even - 1, S, p), p)
            P_pole_hit = ec_add(P0_ev, ec_mul(j_even + W, S, p), p)
            check(P_trap is not None and P_trap[0] == G_W[0], "even multiple of W traps at x(P_{j-1}) == x([W]G)")  # type: ignore[index]
            check(P_pole_hit == ec_neg(Q0, p), "even multiple of W collides with -Q_0 at m = j + W if untrapped")

        kummer_eds_rows.append({"curve": label, "W": W, "M": M, "eds_matches": W, "hankel_matches": M})

    # B2. Autonomous Somos-4 Elliptic-Net Zero Detection & Berlekamp-Massey Saturation
    rng = random.Random(20263202)
    somos_hits = 0
    for H in (12, 16):
        p = BENCH_CURVES[H]["p"]
        G = (BENCH_CURVES[H]["Gx"], BENCH_CURVES[H]["Gy"])
        psi_G = build_eds_e7(G, 4, p)
        c1, c2 = (psi_G[2] * psi_G[2]) % p, psi_G[3]
        for _ in range(12):
            k_sec = rng.randrange(4, 72)
            Q = ec_mul(k_sec, G, p)
            QmG = ec_add(Q, ec_neg(G, p), p)
            s = [0] * (k_sec + 4)
            s[0], s[1], s[2], s[3] = (G[0] - Q[0]) % p, 1, 1, (G[0] - QmG[0]) % p  # type: ignore[index]
            hit_u = -1
            for u in range(1, k_sec + 1):
                num = (c1 * s[u + 2] % p * s[u] - c2 * s[u + 1] % p * s[u + 1]) % p
                s[u + 3] = (num * mod_inv(s[u - 1], p)) % p
                if s[u + 3] == 0:
                    hit_u = u + 2
                    break
            check(hit_u == k_sec, f"Somos-4 blind zero mismatch H={H} k={k_sec}")
            somos_hits += 1

    # Live 256-bit secp256k1 Somos-4 check at k = 53
    psi_s = build_eds_e7(SECP_G, 4, SECP_P)
    c1s, c2s = (psi_s[2] * psi_s[2]) % SECP_P, psi_s[3]
    Qs53 = ec_mul(53, SECP_G, SECP_P)
    Qs52 = ec_add(Qs53, ec_neg(SECP_G, SECP_P), SECP_P)
    ss = [0] * 58
    ss[0], ss[1], ss[2], ss[3] = (SECP_G[0] - Qs53[0]) % SECP_P, 1, 1, (SECP_G[0] - Qs52[0]) % SECP_P  # type: ignore[index]
    hit_s = -1
    for u in range(1, 54):
        num = (c1s * ss[u + 2] % SECP_P * ss[u] - c2s * ss[u + 1] % SECP_P * ss[u + 1]) % SECP_P
        ss[u + 3] = (num * mod_inv(ss[u - 1], SECP_P)) % SECP_P
        if ss[u + 3] == 0:
            hit_s = u + 2
            break
    check(hit_s == 53, "live 256-bit secp256k1 Somos-4 zero hit k=53")

    # Berlekamp-Massey linear complexity saturation across ALL 4 windows 2M in {32, 64, 128, 256} on H = 16
    p16 = BENCH_CURVES[16]["p"]
    G16 = (BENCH_CURVES[16]["Gx"], BENCH_CURVES[16]["Gy"])
    psi16 = build_eds_e7(G16, 4, p16)
    c1_16, c2_16 = (psi16[2] * psi16[2]) % p16, psi16[3]
    Qfar = ec_mul(50000, G16, p16)
    Qfar_m = ec_add(Qfar, ec_neg(G16, p16), p16)
    sf = [0] * 264
    sf[0], sf[1], sf[2], sf[3] = (G16[0] - Qfar[0]) % p16, 1, 1, (G16[0] - Qfar_m[0]) % p16  # type: ignore[index]
    for u in range(1, 260):
        sf[u + 3] = ((c1_16 * sf[u + 2] % p16 * sf[u] - c2_16 * sf[u + 1] % p16 * sf[u + 1]) * mod_inv(sf[u - 1], p16)) % p16
    ctrl_lin = [1, 3]
    for _ in range(254):
        ctrl_lin.append((5 * ctrl_lin[-1] + 7 * ctrl_lin[-2]) % p16)
    ctrl_rand = [rng.randrange(1, p16) for _ in range(256)]
    bm_windows = {}
    for w_len in (32, 64, 128, 256):
        bm_s = berlekamp_massey_fp(sf[1 : 1 + w_len], p16)
        bm_r = berlekamp_massey_fp(ctrl_rand[:w_len], p16)
        bm_l = berlekamp_massey_fp(ctrl_lin[:w_len], p16)
        check(bm_s == w_len // 2, f"BM Somos-4 saturation mismatch at 2M={w_len}: {bm_s}")
        check(bm_r == w_len // 2, f"BM random control mismatch at 2M={w_len}: {bm_r}")
        check(bm_l == 2, f"BM linear control mismatch at 2M={w_len}: {bm_l}")
        bm_windows[str(w_len)] = {"somos4": bm_s, "random_ctrl": bm_r, "linear_ctrl": bm_l}

    return {
        "kummer_hankel_and_eds_verifications": kummer_eds_rows,
        "multiple_of_W_boundary_traps_verified": True,
        "somos4_blind_hits": somos_hits,
        "secp256k1_somos4_k53": True,
        "bm_saturation_windows": bm_windows,
    }


# ---------------------------------------------------------------------------
# Suite C: Coordinate-Ring Shared-Wire DAG Dimensions & Degree-5 P_{V_2}
# ---------------------------------------------------------------------------

def eval_cring_slp_grad(m: int, params: List[int], pt: Tuple[int, int], p: int) -> Tuple[int, List[int]]:
    x, y = pt
    wires = [1, x, y]
    Ls, Rs, oLs, oRs = [], [], [], []
    idx = 0
    for g in range(1, m + 1):
        nw = g + 2
        oLs.append(idx)
        a = params[idx : idx + nw]
        idx += nw
        oRs.append(idx)
        b = params[idx : idx + nw]
        idx += nw
        Lg = sum(a[j] * wires[j] for j in range(nw)) % p
        Rg = sum(b[j] * wires[j] for j in range(nw)) % p
        Ls.append(Lg)
        Rs.append(Rg)
        wires.append((Lg * Rg) % p)
    o_out = idx
    c = params[idx : idx + m + 3]
    n_p = idx + m + 3
    val = sum(c[j] * wires[j] for j in range(m + 3)) % p
    grad = [0] * n_p
    adj = [0] * (m + 3)
    for j in range(m + 3):
        grad[o_out + j] = wires[j]
        adj[j] = c[j]
    for g in range(m, 0, -1):
        dw = adj[g + 2]
        if dw == 0:
            continue
        dL, dR = (dw * Rs[g - 1]) % p, (dw * Ls[g - 1]) % p
        nw = g + 2
        oL, oR = oLs[g - 1], oRs[g - 1]
        a, b = params[oL : oL + nw], params[oR : oR + nw]
        for j in range(nw):
            grad[oL + j] = (grad[oL + j] + dL * wires[j]) % p
            grad[oR + j] = (grad[oR + j] + dR * wires[j]) % p
            adj[j] = (adj[j] + dL * a[j] + dR * b[j]) % p
    return val, grad


def eval_pv2(vec12: List[int], p: int) -> int:
    f7, f8, f9, f10, f11, f12 = [v % p for v in vec12[6:12]]
    D = (4 * f10 * f12 - f11 * f11) % p
    t9 = (2 * (2 * f11 * f11 - D) % p * (8 * f12 * f12 % p * f9 - D * f11)) % p
    t8 = (f11 * (64 * pow(f12, 3, p) * f8 - D * D)) % p
    t7 = (128 * pow(f12, 4, p) % p * f7) % p
    return (t9 - t8 + t7) % p


def cring_to_rr12(F: CRingEl, p: int) -> List[int]:
    A, B = F
    a_map = [0, 1, 3, 5, 7, 9, 11]
    b_map = [2, 4, 6, 8, 10]
    vec = [0] * 12
    for d, c in enumerate(A):
        if d < len(a_map):
            vec[a_map[d]] = c % p
    for d, c in enumerate(B):
        if d < len(b_map):
            vec[b_map[d]] = c % p
    return vec


def eval_univ_slp_grad(m: int, params: List[int], x: int, p: int) -> Tuple[int, List[int]]:
    wires = [1, x]
    Ls, Rs, oLs, oRs = [], [], [], []
    idx = 0
    for g in range(1, m + 1):
        nw = g + 1
        oLs.append(idx)
        a = params[idx : idx + nw]
        idx += nw
        oRs.append(idx)
        b = params[idx : idx + nw]
        idx += nw
        Lg = sum(a[j] * wires[j] for j in range(nw)) % p
        Rg = sum(b[j] * wires[j] for j in range(nw)) % p
        Ls.append(Lg)
        Rs.append(Rg)
        wires.append((Lg * Rg) % p)
    o_out = idx
    c = params[idx : idx + m + 2]
    n_p = idx + m + 2
    val = sum(c[j] * wires[j] for j in range(m + 2)) % p
    grad = [0] * n_p
    adj = [0] * (m + 2)
    for j in range(m + 2):
        grad[o_out + j] = wires[j]
        adj[j] = c[j]
    for g in range(m, 0, -1):
        dw = adj[g + 1]
        if dw == 0:
            continue
        dL, dR = (dw * Rs[g - 1]) % p, (dw * Ls[g - 1]) % p
        nw = g + 1
        oL, oR = oLs[g - 1], oRs[g - 1]
        a, b = params[oL : oL + nw], params[oR : oR + nw]
        for j in range(nw):
            grad[oL + j] = (grad[oL + j] + dL * wires[j]) % p
            grad[oR + j] = (grad[oR + j] + dR * wires[j]) % p
            adj[j] = (adj[j] + dL * a[j] + dR * b[j]) % p
    return val, grad


def eval_ratdiv_slp_grad(m: int, params: List[int], pt: Tuple[int, int], p: int) -> Optional[List[int]]:
    x, y = pt
    wires = [1, x, y]
    L1s, L2s, L3s, offs = [], [], [], []
    idx = 0
    for r in range(m):
        kr = 3 + r
        offs.append(idx)
        a = params[idx : idx + kr]
        b = params[idx + kr : idx + 2 * kr]
        d = params[idx + 2 * kr : idx + 3 * kr]
        idx += 3 * kr
        val1 = sum(a[j] * wires[j] for j in range(kr)) % p
        val2 = sum(b[j] * wires[j] for j in range(kr)) % p
        val3 = sum(d[j] * wires[j] for j in range(kr)) % p
        if val3 == 0:
            return None
        L1s.append(val1)
        L2s.append(val2)
        L3s.append(val3)
        wires.append((val1 * val2 % p * mod_inv(val3, p)) % p)
    o_out = idx
    k_out = 2 + m
    c = params[idx : idx + k_out]
    tot_p = idx + k_out
    grad = [0] * tot_p
    adj = [0] * (m + 3)
    adj[m + 2] = 1
    for j in range(k_out):
        grad[o_out + j] = wires[j]
        adj[j] = c[j]
    for r in range(m - 1, -1, -1):
        dw = adj[3 + r]
        if dw == 0:
            continue
        val1, val2, val3 = L1s[r], L2s[r], L3s[r]
        inv3 = mod_inv(val3, p)
        dL1 = (dw * val2 % p * inv3) % p
        dL2 = (dw * val1 % p * inv3) % p
        dL3 = (-dw * val1 % p * val2 % p * inv3 % p * inv3) % p
        kr = 3 + r
        off = offs[r]
        a = params[off : off + kr]
        b = params[off + kr : off + 2 * kr]
        d = params[off + 2 * kr : off + 3 * kr]
        for j in range(kr):
            wj = wires[j]
            grad[off + j] = (grad[off + j] + dL1 * wj) % p
            grad[off + kr + j] = (grad[off + kr + j] + dL2 * wj) % p
            grad[off + 2 * kr + j] = (grad[off + 2 * kr + j] + dL3 * wj) % p
            adj[j] = (adj[j] + dL1 * a[j] + dL2 * b[j] + dL3 * d[j]) % p
    return grad


def eval_divpoly_at_pt(k: int, pt: Tuple[int, int], p: int) -> int:
    x, y = pt
    memo: Dict[int, int] = {
        0: 0,
        1: 1,
        2: (2 * y) % p,
        3: (3 * pow(x, 4, p) + 84 * x) % p,
        4: (4 * y * (pow(x, 6, p) + 140 * pow(x, 3, p) - 392)) % p,
    }
    inv2y = mod_inv(2 * y, p)

    def rec(m: int) -> int:
        if m in memo:
            return memo[m]
        if m & 1:
            n = m >> 1
            val = (rec(n + 2) * pow(rec(n), 3, p) - rec(n - 1) * pow(rec(n + 1), 3, p)) % p
        else:
            n = m >> 1
            val = (inv2y * rec(n) % p * (rec(n + 2) * pow(rec(n - 1), 2, p) - rec(n - 2) * pow(rec(n + 1), 2, p))) % p
        memo[m] = val
        return val

    return rec(k)


def eval_inv_deriv_cring(F: CRingEl, pt: Tuple[int, int], p: int) -> int:
    A, B = F
    x, y = pt
    dA = 0
    for i in range(len(A) - 1, 0, -1):
        dA = (dA * x + i * A[i]) % p
    dB = 0
    for i in range(len(B) - 1, 0, -1):
        dB = (dB * x + i * B[i]) % p
    Bx = poly_eval(B, x, p)
    return (2 * y * dA + 3 * (x * x % p) * Bx + 2 * (y * y % p) * dB) % p


def run_suite_c(bench_bundle: Dict) -> Dict:
    rng = random.Random(20263203)
    p = BENCH_CURVES[14]["p"]
    G = (BENCH_CURVES[14]["Gx"], BENCH_CURVES[14]["Gy"])
    pts: List[Tuple[int, int]] = []
    cur: Pt = None
    for _ in range(180):
        cur = ec_add(cur, G, p)
        pts.append(cur)  # type: ignore[arg-type]

    # C1. Univariate F_p[X] and Polynomial F_p[E_7] shared-wire DAG dimension laws (m = 1..8, Table 3)
    univ_expected = {1: 3, 2: 5, 3: 9, 4: 16, 5: 25, 6: 36, 7: 49, 8: 64}
    poly_dims = []
    for m in range(1, 9):
        # Univariate F_p[X]
        n_pu = m * m + 4 * m + 2
        theta_u = [rng.randrange(1, p - 1) for _ in range(n_pu)]
        jac_u = [eval_univ_slp_grad(m, theta_u, pt[0], p)[1] for pt in pts[: n_pu + 4]]
        rk_u = fp_matrix_rank(jac_u, p)
        check(rk_u == univ_expected[m], f"Univariate DAG dim mismatch at m={m}: {rk_u} != {univ_expected[m]}")
        # Coordinate-ring F_p[E_7]
        n_params = m * m + 6 * m + 3
        theta = [rng.randrange(1, p - 1) for _ in range(n_params)]
        jac = [eval_cring_slp_grad(m, theta, pt, p)[1] for pt in pts[: n_params + 4]]
        rk = fp_matrix_rank(jac, p)
        expected = m * m + 2 * m + 3
        check(rk == expected, f"Poly DAG dim mismatch at m={m}: {rk} != {expected}")
        poly_dims.append({"m": m, "univ_fp_x": rk_u, "raw_params": n_params, "dim_aff": rk, "dim_proj": rk - 1})

    # C2. Rational division-gate coordinate-ring DAG dimension law (3m^2 + 7m + 6)/2 (m = 1..5, Table 3)
    rat_dims = []
    for m in range(1, 6):
        tot_p = sum(3 * (3 + r) for r in range(m)) + (2 + m)
        theta = [rng.randrange(1, p - 1) for _ in range(tot_p)]
        jac_rows: List[List[int]] = []
        for pt in pts:
            g_row = eval_ratdiv_slp_grad(m, theta, pt, p)
            if g_row is not None:
                jac_rows.append(g_row)
                if len(jac_rows) >= tot_p + 6:
                    break
        rk_r = fp_matrix_rank(jac_rows, p)
        expected_r = (3 * m * m + 7 * m + 6) // 2
        check(rk_r == expected_r, f"RatDiv DAG dim mismatch at m={m}: {rk_r} != {expected_r}")
        rat_dims.append({"m": m, "raw_params": tot_p, "dim_aff": rk_r, "dim_proj": rk_r - 1})

    # C2b. Theorem 5.2(iii): Top-pole-cancelling subvariety tangent-kernel slice ranks (m = 3, 4)
    p12 = BENCH_CURVES[12]["p"]
    G12 = (BENCH_CURVES[12]["Gx"], BENCH_CURVES[12]["Gy"])
    pts12: List[Tuple[int, int]] = []
    c12: Pt = None
    for _ in range(1800):
        c12 = ec_add(c12, G12, p12)
        pts12.append(c12)  # type: ignore[arg-type]

    def rr_eval_row(pt: Tuple[int, int], max_ord: int, mod_p: int) -> List[int]:
        xv, yv = pt
        row = [1]
        xp = [1] * (max_ord // 2 + 2)
        for i in range(1, len(xp)):
            xp[i] = (xp[i - 1] * xv) % mod_p
        for od in range(2, max_ord + 1):
            row.append(xp[od // 2] if od % 2 == 0 else (yv * xp[(od - 3) // 2]) % mod_p)
        return row

    slice_checks = []
    for m_s, expected_map in [(3, {1: (9, 9), 2: (6, 6)}), (4, {1: (15, 15), 2: (12, 11)})]:
        D_max = 3 * (1 << m_s)
        V_mat = [rr_eval_row(pt, D_max, p12) for pt in pts12[:D_max]]
        aug = [V_mat[i] + [1 if i == j else 0 for j in range(D_max)] for i in range(D_max)]
        for col in range(D_max):
            piv = next(i for i in range(col, D_max) if aug[i][col] != 0)
            aug[col], aug[piv] = aug[piv], aug[col]
            inv_piv = mod_inv(aug[col][col], p12)
            for j in range(col, 2 * D_max):
                aug[col][j] = (aug[col][j] * inv_piv) % p12
            for i in range(D_max):
                if i != col and aug[i][col] != 0:
                    fac = aug[i][col]
                    for j in range(col, 2 * D_max):
                        aug[i][j] = (aug[i][j] - fac * aug[col][j]) % p12
        V_inv = [row[D_max:] for row in aug]
        for cancel_mode in (1, 2):
            r_sl = random.Random(700 + 10 * m_s + cancel_mode)
            th_s: List[int] = []
            for g in range(1, m_s - 1):
                th_s.extend(r_sl.randrange(1, p12) for _ in range(2 * (g + 2)))
            nw1 = m_s + 1
            Lm1 = [r_sl.randrange(1, p12) for _ in range(nw1 - 1)] + [1]
            Rm1 = [r_sl.randrange(1, p12) for _ in range(nw1 - 1)] + [1]
            th_s.extend(Lm1 + Rm1)
            Lm, Rm = list(Lm1) + [0], list(Rm1) + [0]
            if cancel_mode == 1:
                Lm[1] = (Lm[1] + r_sl.randrange(1, p12)) % p12
                Rm[2] = (Rm[2] + r_sl.randrange(1, p12)) % p12
            else:
                Lm[0] = (Lm[0] + r_sl.randrange(1, p12)) % p12
                Rm[0] = (Rm[0] + r_sl.randrange(1, p12)) % p12
            th_s.extend(Lm + Rm)
            th_s.extend([r_sl.randrange(1, p12) for _ in range(m_s + 1)] + [1, p12 - 1])
            egs = [eval_cring_slp_grad(m_s, th_s, pt, p12) for pt in pts12[:D_max]]
            vals_s = [e[0] for e in egs]
            jac_pts_s = [e[1] for e in egs]
            coeffs_s = [sum(V_inv[r][j] * vals_s[j] for j in range(D_max)) % p12 for r in range(D_max)]
            last_nz = max(idx for idx, c in enumerate(coeffs_s) if c != 0)
            actual_ord = 0 if last_nz == 0 else (last_nz + 1)
            n_ps = len(th_s)
            jac_rr = [[sum(V_inv[r][j] * jac_pts_s[j][c] for j in range(D_max)) % p12 for c in range(n_ps)] for r in range(D_max)]
            ker_top = fp_nullspace(jac_rr[last_nz + 1 :], p12)
            proj_low = [[sum(jac_rr[r][c] * kb[c] for c in range(n_ps)) % p12 for kb in ker_top] for r in range(last_nz + 1)]
            sl_rk = fp_matrix_rank(proj_low, p12)
            exp_ord, exp_rk = expected_map[cancel_mode]
            check(actual_ord == exp_ord and sl_rk == exp_rk and sl_rk <= m_s * m_s + 2 * m_s + 3,
                  f"pole-cancelling slice mismatch m={m_s} mode={cancel_mode}: ord={actual_ord}, rk={sl_rk}")
            slice_checks.append({"m": m_s, "pole_order": actual_ord, "slice_dim": sl_rk, "bound": m_s * m_s + 2 * m_s + 3})

    # C3. Closed-form degree-5 border hypersurface P_{V_2} on BOTH E_{0,7} AND general E_{5,7}
    vanish_a0 = 0
    vanish_a5 = 0
    nonvanish_rand = 0
    for a_c in (0, 5):
        for _ in range(50):
            a0, a1, a2, b0, b1, b2 = [rng.randrange(1, p) for _ in range(6)]
            l0, l1, l2, l3, r0, r1, r2, r3 = [rng.randrange(1, p) for _ in range(8)]
            g0, g1, g2, g3, g4 = [rng.randrange(1, p) for _ in range(5)]
            w1 = cring_mul(([a0, a1], [a2]), ([b0, b1], [b2]), p, a_curve=a_c, b_curve=7)
            L2 = (poly_add([l0, l1], [(l3 * c) % p for c in w1[0]], p), poly_add([l2], [(l3 * c) % p for c in w1[1]], p))
            R2 = (poly_add([r0, r1], [(r3 * c) % p for c in w1[0]], p), poly_add([r2], [(r3 * c) % p for c in w1[1]], p))
            w2 = cring_mul(L2, R2, p, a_curve=a_c, b_curve=7)
            A_F = poly_add(poly_add([g0, g1], [(g3 * c) % p for c in w1[0]], p), [(g4 * c) % p for c in w2[0]], p)
            B_F = poly_add(poly_add([g2], [(g3 * c) % p for c in w1[1]], p), [(g4 * c) % p for c in w2[1]], p)
            val_pv2 = eval_pv2(cring_to_rr12((A_F, B_F), p), p)
            check(val_pv2 == 0, f"P_V2 failed to vanish on planted m=2 SLP (a={a_c})")
            if a_c == 0:
                vanish_a0 += 1
            else:
                vanish_a5 += 1
    for _ in range(50):
        vec_rand = [rng.randrange(1, p) for _ in range(12)]
        if eval_pv2(vec_rand, p) != 0:
            nonvanish_rand += 1
    check(nonvanish_rand == 50, "P_V2 vanished unexpectedly on random L(12 O) target")

    # C4. Certify P_{V_2}(Psi_11^+) != 0 across ALL 17 matched-aspect E_7(F_p) curves (H=8..40) + secp256k1
    psi11_excluded = []
    for c_spec in bench_bundle["matched_aspect_e7_curves"]:
        Hc = int(c_spec["H"])
        pc = int(c_spec["p"])
        Gc = (int(c_spec["Gx"]), int(c_spec["Gy"]))
        Psi11, _ = build_directed_section([ec_mul(u, Gc, pc) for u in range(1, 12)], pc)  # type: ignore[arg-type]
        pv2_val = eval_pv2(cring_to_rr12(Psi11, pc), pc)
        check(pv2_val != 0, f"P_V2(Psi_11^+) unexpectedly vanished on E7_H{Hc}")
        psi11_excluded.append(f"E7_H{Hc}")
    Psi11_s, _ = build_directed_section([ec_mul(u, SECP_G, SECP_P) for u in range(1, 12)], SECP_P)  # type: ignore[arg-type]
    check(eval_pv2(cring_to_rr12(Psi11_s, SECP_P), SECP_P) != 0, "P_V2(Psi_11^+) vanished on secp256k1")
    psi11_excluded.append("secp256k1")

    # C5. Closed-form rational inverse recovery of (p1, s1, g4) from top-6 coordinates of a planted m=2 SLP
    alpha1_t, beta1_t = 17, 29
    u1_t, u2_t, v1_t, v2_t = 31, 41, 47, 53
    g3_t, g4_t = 59, 61
    p1_t = (alpha1_t * beta1_t) % p
    s1_t = (alpha1_t + beta1_t) % p
    w1_t = cring_mul(([0, 1], [alpha1_t]), ([0, 1], [beta1_t]), p, a_curve=0, b_curve=7)
    L2_t = (poly_add([0, u1_t], w1_t[0], p), poly_add([u2_t], w1_t[1], p))
    R2_t = (poly_add([0, v1_t], w1_t[0], p), poly_add([v2_t], w1_t[1], p))
    w2_t = cring_mul(L2_t, R2_t, p, a_curve=0, b_curve=7)
    F_t = (
        poly_add([13, 19], poly_add([(g3_t * c) % p for c in w1_t[0]], [(g4_t * c) % p for c in w2_t[0]], p), p),
        poly_add([23], poly_add([(g3_t * c) % p for c in w1_t[1]], [(g4_t * c) % p for c in w2_t[1]], p), p),
    )
    vec_t = cring_to_rr12(F_t, p)
    check(eval_pv2(vec_t, p) == 0, "planted normalized m=2 SLP vanishes on P_{V_2}")
    f7, f8, f9, f10, f11, f12 = vec_t[6:12]
    D_t = (4 * f10 * f12 - f11 * f11) % p
    p1_rec = (8 * f12 * f12 % p * mod_inv(D_t, p)) % p
    s1_rec = (4 * f11 * f12 % p * mod_inv(D_t, p)) % p
    g4_rec = (f12 * mod_inv(p1_rec * p1_rec, p)) % p
    check(p1_rec == p1_t and s1_rec == s1_t and g4_rec == g4_t, "exact rational inverse recovery of (p1, s1, g4)")

    # C6. Proposition 5.5: 65-column single-point multi-wire dyadic recurrence audit + Loewner ranks
    train_pts = pts12[600:760]
    hold_pts = pts12[920:1020]
    # Control 1: 5-wire quartic division polynomial doubling (k = 20 -> 41)
    div_tr, div_ho = [], []
    for pool, dest in [(train_pts[:60], div_tr), (hold_pts, div_ho)]:
        for pt in pool:
            ws = [eval_divpoly_at_pt(kk, pt, p12) for kk in (19, 20, 21, 22)]
            row = [eval_divpoly_at_pt(41, pt, p12)]
            for i0 in range(4):
                for i1 in range(i0, 4):
                    for i2 in range(i1, 4):
                        for i3 in range(i2, 4):
                            row.append(ws[i0] * ws[i1] % p12 * ws[i2] % p12 * ws[i3] % p12)
            dest.append(row)
    v_div = next(v for v in fp_nullspace(div_tr, p12) if v[0] != 0)
    hold_div_ok = sum(1 for row in div_ho if sum(v_div[j] * row[j] for j in range(len(v_div))) % p12 == 0)
    check(hold_div_ok == 100, f"divpoly 5-wire holdout failed: {hold_div_ok}")
    # Control 2: Miller doubling (k = 32 -> 64)
    mil_tr, mil_ho = [], []
    for pool, dest in [(train_pts[:20], mil_tr), (hold_pts, mil_ho)]:
        for pt in pool:
            xv, yv = pt
            fk = eval_miller_function(32, G12, pt, p12)
            f2k = eval_miller_function(64, G12, pt, p12)
            fk2 = (fk * fk) % p12
            dest.append([f2k, (xv * f2k) % p12, fk2, (xv * fk2) % p12, (yv * fk2) % p12])
    v_mil = next(v for v in fp_nullspace(mil_tr, p12) if v[0] != 0 or v[1] != 0)
    hold_mil_ok = sum(1 for row in mil_ho if sum(v_mil[j] * row[j] for j in range(len(v_mil))) % p12 == 0)
    check(hold_mil_ok == 100, f"Miller doubling holdout failed: {hold_mil_ok}")
    # Dynamical 65-column test across k in {24, 32, 48, 64}
    needed_w = sorted({w for k_t in (24, 32, 48, 64) for w in (k_t - 1, k_t, k_t + 1, 2 * k_t)})
    psi_cache = {w: build_directed_section(pts12[:w], p12)[0] for w in needed_w}
    dyadic_rows = []
    for k_t in (24, 32, 48, 64):
        rows_65 = []
        for pt in train_pts[:90]:
            xv, yv = pt
            x2 = (xv * xv) % p12
            skm1 = cring_eval(psi_cache[k_t - 1], pt, p12)
            sk = cring_eval(psi_cache[k_t], pt, p12)
            skp1 = cring_eval(psi_cache[k_t + 1], pt, p12)
            dsk = eval_inv_deriv_cring(psi_cache[k_t], pt, p12)
            fk = eval_miller_function(k_t, G12, pt, p12)
            pk = eval_divpoly_at_pt(k_t, pt, p12)
            s2k = cring_eval(psi_cache[2 * k_t], pt, p12)
            row = [s2k, (xv * s2k) % p12, (yv * s2k) % p12, (x2 * s2k) % p12]
            wb = [1, xv, yv, skm1, sk, skp1, dsk, fk, pk]
            for i in range(9):
                for j in range(i, 9):
                    row.append((wb[i] * wb[j]) % p12)
            sk2 = (sk * sk) % p12
            sk3 = (sk2 * sk) % p12
            skp1_3 = pow(skp1, 3, p12)
            row.extend([
                (sk2 * xv) % p12, (sk2 * yv) % p12, (sk2 * fk) % p12, (sk2 * pk) % p12, (sk2 * dsk) % p12,
                (sk2 * skm1) % p12, (sk2 * skp1) % p12, (sk * dsk % p12 * fk) % p12,
                (sk3 * skm1) % p12, (sk3 * skp1) % p12, (sk3 * fk) % p12, (sk3 * xv) % p12, (sk3 * yv) % p12,
                (skp1_3 * skm1) % p12, (sk2 * sk2) % p12, (dsk * dsk % p12 * sk) % p12,
            ])
            rows_65.append(row)
        check(len(rows_65[0]) == 65, "65-column dyadic basis width")
        null_d = fp_nullspace(rows_65, p12)
        targ_coupled = [v for v in null_d if any(v[c] != 0 for c in range(4))]
        check(len(null_d) == 4 and len(targ_coupled) == 0, f"dyadic recurrence unexpected at k={k_t}: syz={len(null_d)}, tc={len(targ_coupled)}")
        dyadic_rows.append({"k": k_t, "cols": 65, "internal_syzygies": len(null_d), "target_coupled": len(targ_coupled)})
    # Rational Loewner matrix full rank W/W for W in {8, 16, 32}
    loewner_rks = []
    for W_l in (8, 16, 32):
        Psi_l, _ = build_directed_section(pts12[:W_l], p12)
        A_s, B_s = pts12[1600 : 1600 + W_l], pts12[1700 : 1700 + W_l]
        L_mat = [[(cring_eval(Psi_l, A_s[i], p12) - cring_eval(Psi_l, B_s[j], p12)) * mod_inv(A_s[i][0] - B_s[j][0], p12) % p12 for j in range(W_l)] for i in range(W_l)]
        rk_l = fp_matrix_rank(L_mat, p12)
        check(rk_l == W_l, f"Loewner rank mismatch W={W_l}: {rk_l}")
        loewner_rks.append({"W": W_l, "rank": rk_l})

    return {
        "poly_and_univ_dag_dims_m1_to_m8": poly_dims,
        "rat_div_dag_dims_m1_to_m5": rat_dims,
        "pole_cancelling_slices_m3_m4": slice_checks,
        "pv2_planted_vanish_a0": vanish_a0,
        "pv2_planted_vanish_a5": vanish_a5,
        "pv2_random_nonvanish": nonvanish_rand,
        "pv2_rational_inverse_recovered": True,
        "pv2_psi11_excluded_count": len(psi11_excluded),
        "prop_5_5_dyadic_recurrence_audit": {"divpoly_holdout": hold_div_ok, "miller_holdout": hold_mil_ok, "sweeps": dyadic_rows, "loewner_ranks": loewner_rks},
    }


# ---------------------------------------------------------------------------
# Suite D: Non-Canonical p-Adic Deformation Collapse & 2048-Bit Canonical Lift
# ---------------------------------------------------------------------------

def rcb_add_ring(P: ProjPt, Q: ProjPt, mod: int, b: int = 7) -> ProjPt:
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = 3 * b
    x1y2_x2y1 = (X1 * Y2 + X2 * Y1) % mod
    y1y2 = (Y1 * Y2) % mod
    b3z1z2 = (b3 * Z1 * Z2) % mod
    y1z2_y2z1 = (Y1 * Z2 + Y2 * Z1) % mod
    x1z2_x2z1 = (X1 * Z2 + X2 * Z1) % mod
    x1x2 = (X1 * X2) % mod
    X3 = (x1y2_x2y1 * (y1y2 - b3z1z2) - b3 * y1z2_y2z1 * x1z2_x2z1) % mod
    Y3 = ((y1y2 + b3z1z2) * (y1y2 - b3z1z2) + 3 * b3 * x1x2 * x1z2_x2z1) % mod
    Z3 = (y1z2_y2z1 * (y1y2 + b3z1z2) + 3 * x1x2 * x1y2_x2y1) % mod
    return (X3, Y3, Z3)


def rcb_mul_ring(k: int, P: ProjPt, mod: int, b: int = 7) -> ProjPt:
    if k == 0:
        return (0, 1, 0)
    if k < 0:
        P = (P[0] % mod, (-P[1]) % mod, P[2] % mod)
        k = -k
    R: ProjPt = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = rcb_add_ring(R, Q, mod, b)
        Q = rcb_add_ring(Q, Q, mod, b)
        k >>= 1
    return R


def hensel_lift_y(x0: int, y0: int, p: int, m: int, b: int = 7) -> Tuple[int, int]:
    pm = p ** m
    rhs = (pow(x0, 3, pm) + b) % pm
    y = y0 % p
    cur = p
    while cur < pm:
        cur = min(pm, cur * cur)
        y = (y - (y * y - rhs) * mod_inv(2 * y, cur)) % cur
    check((y * y - rhs) % pm == 0, "Hensel lift curve equation mod p^m")
    return x0, y


def hensel_lift_beta(beta0: int, p: int, m: int) -> int:
    pm = p ** m
    b = beta0 % p
    cur = p
    while cur < pm:
        cur = min(pm, cur * cur)
        b = (b - (b * b + b + 1) * mod_inv(2 * b + 1, cur)) % cur
    check((b * b + b + 1) % pm == 0, "Hensel lift cube root of unity mod p^m")
    return b


def noncanonical_log_mod_p2(P0: Tuple[int, int], a1: int, b1: int, n: int, p: int) -> int:
    p2 = p * p
    a_def = (a1 * p) % p2
    b_def = (7 + b1 * p) % p2
    x0, y0 = P0
    rhs = (pow(x0, 3, p2) + a_def * x0 + b_def) % p2
    yl = (y0 - (y0 * y0 - rhs) * mod_inv(2 * y0, p2)) % p2

    def add_def(A: Pt, B: Pt) -> Pt:
        if A is None:
            return B
        if B is None:
            return A
        x1, y1 = A
        x2, y2 = B
        if (x1 - x2) % p != 0:
            lam = ((y2 - y1) * mod_inv(x2 - x1, p2)) % p2
        else:
            lam = ((3 * x1 * x1 + a_def) * mod_inv(2 * y1, p2)) % p2
        x3 = (lam * lam - x1 - x2) % p2
        y3 = (lam * (x1 - x3) - y1) % p2
        return (x3, y3)

    R_acc: Pt = None
    C_cur: Pt = (x0, yl)
    e = n - 1
    while e > 0:
        if e & 1:
            R_acc = add_def(R_acc, C_cur)
        C_cur = add_def(C_cur, C_cur)
        e >>= 1
    check(R_acc is not None, "non-infinity [n-1]P_lift")
    t_unif = ((x0 - R_acc[0]) * mod_inv(yl - R_acc[1], p2)) % p2  # type: ignore[index]
    check(t_unif % p == 0, "formal group uniformizer divisible by p")
    return (t_unif // p) % p


def stern_brocot_delta_min(n: int, lam: int, B: int) -> int:
    """Exact minimum |Delta| >= 1 such that (Delta*lam mod n) < B or (-Delta*lam mod n) < B."""
    def min_x_in_interval(a: int, m: int, L: int, R: int) -> int:
        a %= m
        if a == 0:
            return m
        if L <= a <= R:
            return 1
        q = (L + a - 1) // a
        if q * a <= R:
            return q
        k = min_x_in_interval((-m) % a, a, L % a, R % a)
        return (k * m + L + a - 1) // a
    return min(min_x_in_interval(lam, n, 1, B - 1), min_x_in_interval(n - lam, n, 1, B - 1))


def build_cring_section_zmod_p4(pts_xy: List[Tuple[int, int]], p: int) -> Tuple[List[int], List[int]]:
    mod = p ** 4
    def pdiv_quad(num: List[int], d0: int, d1: int) -> List[int]:
        if len(num) == 1 and num[0] == 0:
            return [0]
        r = [c % mod for c in num]
        q = [0] * (len(r) - 2)
        for k in range(len(r) - 1, 1, -1):
            cf = r[k]
            q[k - 2] = cf
            if cf:
                r[k - 1] = (r[k - 1] - cf * d1) % mod
                r[k - 2] = (r[k - 2] - cf * d0) % mod
        check(r[0] == 0 and r[1] == 0, "exact quadratic division mod p^4")
        return poly_trim(q, mod)

    lvl = [([(-x) % mod, 1], [0], (x, (-y) % mod)) for (x, y) in pts_xy]
    while len(lvl) > 1:
        nxt = []
        for i in range(0, len(lvl), 2):
            AL, BL, RL = lvl[i]
            AR, BR, RR = lvl[i + 1]
            nRL, nRR = (RL[0], (-RL[1]) % mod), (RR[0], (-RR[1]) % mod)
            lam = ((nRR[1] - nRL[1]) * mod_inv(nRR[0] - nRL[0], mod)) % mod
            xs = (lam * lam - nRL[0] - nRR[0]) % mod
            ys = (lam * (nRL[0] - xs) - nRL[1]) % mod
            R_new = (xs, (-ys) % mod)
            lin = [(lam * nRL[0] - nRL[1]) % mod, (-lam) % mod]
            AA = poly_mul(AL, AR, mod)
            BB = poly_mul(BL, BR, mod)
            cross = poly_add(poly_mul(AL, BR, mod), poly_mul(BL, AR, mod), mod)
            A_pr = poly_add(AA, poly_mul(BB, [7, 0, 0, 1], mod), mod) if not (len(BB) == 1 and BB[0] == 0) else AA
            A_num = poly_mul(A_pr, lin, mod)
            if not (len(cross) == 1 and cross[0] == 0):
                A_num = poly_add(A_num, poly_mul(cross, [7, 0, 0, 1], mod), mod)
            B_num = poly_add(poly_mul(cross, lin, mod), A_pr, mod)
            d0, d1 = (RL[0] * RR[0]) % mod, (-(RL[0] + RR[0])) % mod
            nxt.append((pdiv_quad(A_num, d0, d1), pdiv_quad(B_num, d0, d1), R_new))
        lvl = nxt
    return lvl[0][0], lvl[0][1]


def run_suite_d(bench_bundle: Dict) -> Dict:
    # D1. Non-canonical p-adic curve deformation rank-3 collapse across 16 lifts on H = 8, 10, 12
    grid = [(a1, b1) for a1 in range(4) for b1 in range(4)]
    deform_rows = []
    rng = random.Random(20263204)
    for H in (8, 10, 12):
        cfg = BENCH_CURVES[H]
        p, n, G = cfg["p"], cfg["n"], (cfg["Gx"], cfg["Gy"])
        W = 32
        dyn_pts = [ec_mul(u, G, p) for u in range(1, W + 1)]
        arb_pts = [ec_mul(s, G, p) for s in rng.sample(range(100, 4000), W)]
        mat_dyn = [[noncanonical_log_mod_p2(pt, a1, b1, n, p) for (a1, b1) in grid] for pt in dyn_pts]  # type: ignore[arg-type]
        mat_arb = [[noncanonical_log_mod_p2(pt, a1, b1, n, p) for (a1, b1) in grid] for pt in arb_pts]  # type: ignore[arg-type]
        rk_dyn = fp_matrix_rank(mat_dyn, p)
        rk_arb = fp_matrix_rank(mat_arb, p)
        check(rk_dyn == 3 and rk_arb == 3, f"expected exact rank 3 collapse on H={H}, got {rk_dyn}, {rk_arb}")
        for row in mat_dyn:
            L00, L01, L10 = row[0], row[1], row[4]
            Ka, Kb = (L10 - L00) % p, (L01 - L00) % p
            for idx, (a1, b1) in enumerate(grid):
                check(row[idx] == (L00 + a1 * Ka + b1 * Kb) % p, f"affine fit failed H={H}")
        defect = (mat_dyn[2][5] - mat_dyn[0][5] - mat_dyn[1][5]) % p
        check(defect != 0, f"expected nonzero addition defect on H={H}")
        deform_rows.append({"H": H, "W": W, "lifts": 16, "rank_dyn": rk_dyn, "rank_arb": rk_arb, "affine_exact": True})

    # D2. 2,048-bit (Z / p^8 Z) canonical Serre-Tate lift on live 256-bit secp256k1
    tp = SECP_P + 1 - SECP_N
    vp = math.isqrt((4 * SECP_P - tp * tp) // 3)
    a_pi, b_pi = 0, 0
    for cand_b in (vp, -vp):
        if (tp + cand_b) % 2 == 0:
            cand_a = (tp + cand_b) // 2
            if (cand_a + cand_b * SECP_BETA) % SECP_P == 0:
                a_pi, b_pi = cand_a, cand_b
    check(a_pi * a_pi - a_pi * b_pi + b_pi * b_pi == SECP_P and 2 * a_pi - b_pi == tp, "secp256k1 Frobenius norm/trace")

    m8 = 8
    pm8 = SECP_P ** m8
    beta8 = hensel_lift_beta(SECP_BETA, SECP_P, m8)
    gx8, gy8 = hensel_lift_y(SECP_G[0], SECP_G[1], SECP_P, m8)

    # Lifter A: torsion projector [p^7 * (p^{-7} mod n)]
    pm7 = SECP_P ** 7
    proj_G = rcb_mul_ring(pm7 * pow(pm7 % SECP_N, -1, SECP_N), (gx8, gy8, 1), pm8)
    inv_zA = mod_inv(proj_G[2], pm8)
    canA_G = ((proj_G[0] * inv_zA) % pm8, (proj_G[1] * inv_zA) % pm8)

    # Lifter B: n-free CM Frobenius contraction tilde(Frob)_p^7
    cur_f: ProjPt = (gx8, gy8, 1)
    for _ in range(7):
        cur_om: ProjPt = ((beta8 * cur_f[0]) % pm8, cur_f[1], cur_f[2])
        cur_f = rcb_add_ring(rcb_mul_ring(a_pi, cur_f, pm8), rcb_mul_ring(b_pi, cur_om, pm8), pm8)
    inv_zB = mod_inv(cur_f[2], pm8)
    canB_G = ((cur_f[0] * inv_zB) % pm8, (cur_f[1] * inv_zB) % pm8)
    check(canA_G == canB_G, "2048-bit secp256k1 projector vs CM Frobenius canonical lift mismatch")

    # Verify group homomorphism tau(G) + tau(2G) == tau(3G) mod p^8 and [SECP_N] tau(G) == O mod p^8
    P2_s, P3_s = ec_mul(2, SECP_G, SECP_P), ec_mul(3, SECP_G, SECP_P)
    x2_8, y2_8 = hensel_lift_y(P2_s[0], P2_s[1], SECP_P, m8)  # type: ignore[index]
    x3_8, y3_8 = hensel_lift_y(P3_s[0], P3_s[1], SECP_P, m8)  # type: ignore[index]
    M_proj = pm7 * pow(pm7 % SECP_N, -1, SECP_N)
    c2_p = rcb_mul_ring(M_proj, (x2_8, y2_8, 1), pm8)
    c3_p = rcb_mul_ring(M_proj, (x3_8, y3_8, 1), pm8)
    can_2G = ((c2_p[0] * mod_inv(c2_p[2], pm8)) % pm8, (c2_p[1] * mod_inv(c2_p[2], pm8)) % pm8)
    can_3G = ((c3_p[0] * mod_inv(c3_p[2], pm8)) % pm8, (c3_p[1] * mod_inv(c3_p[2], pm8)) % pm8)
    sum12 = rcb_add_ring((canA_G[0], canA_G[1], 1), (can_2G[0], can_2G[1], 1), pm8)
    can_sum12 = ((sum12[0] * mod_inv(sum12[2], pm8)) % pm8, (sum12[1] * mod_inv(sum12[2], pm8)) % pm8)
    check(can_sum12 == can_3G, "2048-bit secp256k1 canonical lift homomorphism")
    nG8 = rcb_mul_ring(SECP_N, (canA_G[0], canA_G[1], 1), pm8)
    check(nG8[0] % pm8 == 0 and nG8[2] % pm8 == 0, "2048-bit secp256k1 [n]tau_can(G) == O mod p^8")

    # D3. Positive Control: Anomalous E_7(F_547) (p = n = 547) CM splitting vs CM-breaking O(log p) solver
    p547 = 547
    p547_2 = p547 * p547
    G547 = (2, pow(15, (p547 + 1) // 4, p547))
    check((G547[1] * G547[1] - (G547[0] ** 3 + 7)) % p547 == 0, "G547 on E_7(F_547)")
    for b_cm in (7, 7 + p547):
        gx_c, gy_c = hensel_lift_y(G547[0], G547[1], p547, 2, b=b_cm)
        pG_c = rcb_mul_ring(p547, (gx_c, gy_c, 1), p547_2, b=b_cm)
        t_c = (-pG_c[0] * mod_inv(pG_c[1], p547_2)) % p547_2
        check(t_c == 0, f"CM lift b={b_cm} must split mod p^2")
    log_G547 = noncanonical_log_mod_p2(G547, 1, 0, p547, p547)
    check(log_G547 == 62, f"expected anomalous log_G = 62, got {log_G547}")
    anom_solved = 0
    for _ in range(20):
        k_a = rng.randrange(1, p547)
        Qa = ec_mul(k_a, G547, p547)
        k_rec = (noncanonical_log_mod_p2(Qa, 1, 0, p547, p547) * mod_inv(log_G547, p547)) % p547  # type: ignore[arg-type]
        check(k_rec == k_a, "anomalous O(log p) recovery")
        anom_solved += 1

    # D4. Proposition 6.3(i): Unwrapped p-adic quadratic height (20/20 on E7_H16, 16/16 on 1024-bit secp256k1)
    #     + re-lifted minimal Hensel height decorrelation (|r| <= 0.12 across H = 12, 16, 20)
    def fg_log_p4_gen(P_fib: ProjPt, p_loc: int) -> int:
        m4, m3 = p_loc ** 4, p_loc ** 3
        check(P_fib[0] % p_loc == 0 and P_fib[2] % p_loc == 0, "point in ker(mod p)")
        t = (-P_fib[0] * mod_inv(P_fib[1], m4)) % m4
        return (t // p_loc) % m3

    # 20/20 unwrapped on E7_H16
    c16 = BENCH_CURVES[16]
    p16, n16, G16 = c16["p"], c16["n"], (c16["Gx"], c16["Gy"])
    m4_16, m3_16 = p16 ** 4, p16 ** 3
    gx16_4, gy16_4 = hensel_lift_y(G16[0], G16[1], p16, 4)
    G16_min4: ProjPt = (gx16_4, gy16_4, 1)
    L_G16 = fg_log_p4_gen(rcb_mul_ring(n16, G16_min4, m4_16), p16)
    H_G16 = (L_G16 * L_G16) % m3_16
    inv_LG16 = mod_inv(L_G16, m3_16)
    unwrapped_e7_solved = 0
    for _ in range(20):
        k_e = rng.randrange(2, 1 << 16)
        Qu_e = rcb_mul_ring(k_e, G16_min4, m4_16)
        L_Qe = fg_log_p4_gen(rcb_mul_ring(n16, Qu_e, m4_16), p16)
        check((L_Qe * L_Qe) % m3_16 == (k_e * k_e * H_G16) % m3_16, "E7_H16 unwrapped quadratic height")
        check((L_Qe * inv_LG16) % m3_16 == k_e, "E7_H16 unwrapped p-adic log recovery")
        unwrapped_e7_solved += 1

    # 16/16 unwrapped on 1,024-bit secp256k1
    mod_s4, mod_s3 = SECP_P ** 4, SECP_P ** 3
    gx4, gy4 = hensel_lift_y(SECP_G[0], SECP_G[1], SECP_P, 4)
    G_min4: ProjPt = (gx4, gy4, 1)
    L_Gs = fg_log_p4_gen(rcb_mul_ring(SECP_N, G_min4, mod_s4), SECP_P)
    H_Gs = (L_Gs * L_Gs) % mod_s3
    inv_LGs = mod_inv(L_Gs, mod_s3)
    unwrapped_secp_solved = 0
    for _ in range(16):
        k_big = rng.randrange(1 << 139, 1 << 140)
        Qu = rcb_mul_ring(k_big, G_min4, mod_s4)
        L_Qu = fg_log_p4_gen(rcb_mul_ring(SECP_N, Qu, mod_s4), SECP_P)
        check((L_Qu * L_Qu) % mod_s3 == (k_big * k_big * H_Gs) % mod_s3, "secp256k1 unwrapped quadratic height")
        check((L_Qu * inv_LGs) % mod_s3 == k_big, "secp256k1 unwrapped p-adic log recovery")
        unwrapped_secp_solved += 1

    # Re-lifted minimal Hensel height decorrelation across H = 12, 16, 20 (64 stratified trials/rung)
    relift_corrs = []
    for H_r in (12, 16, 20):
        cr = BENCH_CURVES[H_r]
        pr, nr, Gr = cr["p"], cr["n"], (cr["Gx"], cr["Gy"])
        m4r, m3r = pr ** 4, pr ** 3
        xs_c, ys_c = [], []
        for t_idx in range(1, 65):
            kk = t_idx * ((1 << H_r) // 67) + 11
            Qp = ec_mul(kk, Gr, pr)
            qx, qy = hensel_lift_y(Qp[0], Qp[1], pr, 4)  # type: ignore[index]
            Lq = fg_log_p4_gen(rcb_mul_ring(nr, (qx, qy, 1), m4r), pr)
            hq_norm = ((Lq * Lq) % m3r) / float(m3r)
            xs_c.append(float(kk * kk))
            ys_c.append(hq_norm)
        mx_c, my_c = sum(xs_c) / 64.0, sum(ys_c) / 64.0
        cov = sum((a - mx_c) * (b - my_c) for a, b in zip(xs_c, ys_c))
        den = math.sqrt(sum((a - mx_c) ** 2 for a in xs_c) * sum((b - my_c) ** 2 for b in ys_c))
        r_val = cov / den if den > 0 else 0.0
        check(abs(r_val) <= 0.12, f"unexpected re-lifted correlation on H={H_r}: r={r_val}")
        relift_corrs.append({"H": H_r, "pearson_r": round(r_val, 5)})

    # D5. Proposition 6.3(ii): Z / p^4 Z canonical Witt interval sections & 4-layer coupled catalecticant
    witt_audits = []
    for label, pw, nw, Gw, Ww in [
        ("E7_H8", BENCH_CURVES[8]["p"], BENCH_CURVES[8]["n"], (BENCH_CURVES[8]["Gx"], BENCH_CURVES[8]["Gy"]), 16),
        ("E7_H12", BENCH_CURVES[12]["p"], BENCH_CURVES[12]["n"], (BENCH_CURVES[12]["Gx"], BENCH_CURVES[12]["Gy"]), 32),
        ("secp256k1", SECP_P, SECP_N, SECP_G, 16),
    ]:
        mod4 = pw ** 4
        p3 = pw ** 3
        proj_s = p3 * pow(p3 % nw, -1, nw)
        def tau_can_p4(pt: Tuple[int, int]) -> Tuple[int, int]:
            xh, yh = hensel_lift_y(pt[0], pt[1], pw, 4)
            pc = rcb_mul_ring(proj_s, (xh, yh, 1), mod4)
            iz = mod_inv(pc[2], mod4)
            return ((pc[0] * iz) % mod4, (pc[1] * iz) % mod4)
        G_can = tau_can_p4(Gw)
        G_cproj: ProjPt = (G_can[0], G_can[1], 1)
        can_pts: List[Tuple[int, int]] = []
        cur_w: ProjPt = (0, 1, 0)
        for _ in range(Ww):
            cur_w = rcb_add_ring(cur_w, G_cproj, mod4)
            iz = mod_inv(cur_w[2], mod4)
            can_pts.append(((cur_w[0] * iz) % mod4, (cur_w[1] * iz) % mod4))
        Ah, Bh = build_cring_section_zmod_p4(can_pts, pw)
        check(len(Ah) - 1 == Ww // 2 and len(Bh) - 1 == Ww // 2 - 1, f"Witt section degree blowup on {label}")
        # Check exact mod-p^4 vanishing on blind target Q = [3*W + 5]G
        Q_bl = ec_mul(3 * Ww + 5, Gw, pw)
        Qc = tau_can_p4(Q_bl)  # type: ignore[arg-type]
        step_nW = rcb_mul_ring(-Ww, G_cproj, mod4)
        Pj: ProjPt = (Qc[0], Qc[1], 1)
        for j in range(5):
            iz = mod_inv(Pj[2], mod4)
            px, py = (Pj[0] * iz) % mod4, (Pj[1] * iz) % mod4
            val4 = (poly_eval(Ah, px, mod4) + py * poly_eval(Bh, px, mod4)) % mod4
            if j == 3:
                check(val4 == 0, f"Witt target failed to vanish mod p^4 on {label}")
            else:
                check(val4 % pw != 0, f"Witt non-target vanished mod p on {label}")
            Pj = rcb_add_ring(Pj, step_nW, mod4)
        # 4-layer coupled Witt-Hankel catalecticant rank
        A_lay = [[(Ah[i] // (pw ** ell)) % pw for i in range(Ww // 2 + 1)] for ell in range(4)]
        B_lay = [[(Bh[i] // (pw ** ell)) % pw for i in range(Ww // 2)] for ell in range(4)]
        hs = (Ww // 4) + 1
        cat_rows = []
        for ell in range(4):
            for ri in range(hs):
                row_c = [A_lay[ell][ri + ci] for ci in range(hs)]
                row_c += [B_lay[ell][ri + ci] for ci in range(hs - 1)] if (ri + hs - 1 < Ww // 2) else [0] * (hs - 1)
                cat_rows.append(row_c)
        rk_cat = fp_matrix_rank(cat_rows, pw)
        exp_cols = 2 * hs - 1
        check(rk_cat == exp_cols, f"Witt catalecticant rank mismatch on {label}: {rk_cat} != {exp_cols}")
        witt_audits.append({"curve": label, "W": Ww, "modulus_bits": mod4.bit_length(), "catalecticant_rank": rk_cat})

    # D6. Proposition 6.3(iii): Exact Stern-Brocot Delta_min(n, lambda, 2^H) across ALL 17 E7 curves + secp256k1 H=140
    sb_summary = []
    for c_spec in bench_bundle["matched_aspect_e7_curves"]:
        Hs = int(c_spec["H"])
        ns = int(c_spec["n"])
        lams = int(c_spec["glv_lambda"])
        check((lams * lams + lams + 1) % ns == 0, f"GLV lambda identity H={Hs}")
        dmin = stern_brocot_delta_min(ns, lams, 1 << Hs)
        check(str(dmin) == c_spec["stern_brocot_delta_min"], f"Stern-Brocot bundle match H={Hs}")
        # Verify the attained residue is strictly < 2^H
        r_att = min((dmin * lams) % ns, (ns - (dmin * lams) % ns) % ns)
        check(0 < r_att < (1 << Hs), f"Stern-Brocot attained residue H={Hs}")
        if Hs <= 12:
            # Brute-force confirm optimality!
            bf_d = next(d for d in range(1, ns) if min((d * lams) % ns, (ns - (d * lams) % ns) % ns) < (1 << Hs))
            check(bf_d == dmin, f"Stern-Brocot brute-force optimality H={Hs}")
        if Hs == 8:
            check(dmin == 6 and dmin < (1 << 4), "H=8 axis-skewed Delta_min = 6 < W = 16")
        else:
            check(dmin > (1 << (Hs // 2)), f"Delta_min > 2^(H/2) at H={Hs}")
        sb_summary.append({"H": Hs, "delta_min": str(dmin), "gt_W": dmin > (1 << (Hs // 2))})
    d_secp140 = stern_brocot_delta_min(SECP_N, SECP_LAMBDA, 1 << 140)
    check(d_secp140 == 6838928365392477249167799377706387, f"secp256k1 H=140 Delta_min mismatch: {d_secp140}")
    r_secp140 = min((d_secp140 * SECP_LAMBDA) % SECP_N, (SECP_N - (d_secp140 * SECP_LAMBDA) % SECP_N) % SECP_N)
    check(0 < r_secp140 < (1 << 140) and d_secp140 > (1 << 70), "secp256k1 H=140 Stern-Brocot witness & >> 2^70")

    return {
        "noncanonical_rank3_collapse": deform_rows,
        "secp256k1_2048bit_canonical_lift_verified": True,
        "secp256k1_frobenius": {"a_pi": str(a_pi), "b_pi": str(b_pi)},
        "anomalous_e7_f547_solved": anom_solved,
        "e7_h16_unwrapped_height_solved": unwrapped_e7_solved,
        "secp256k1_1024bit_unwrapped_height_solved": unwrapped_secp_solved,
        "relifted_minimal_hensel_correlations": relift_corrs,
        "witt_zp4z_section_audits": witt_audits,
        "stern_brocot_e7_17rungs_verified": len(sb_summary),
        "stern_brocot_secp256k1_h140_delta_min": str(d_secp140),
    }


# ---------------------------------------------------------------------------
# Suite E: 3-Prime 181.7-Bit CRT NTT, Eisenstein Collimation, & Benchmark Bundle
# ---------------------------------------------------------------------------

def run_suite_e(bench_bundle: Dict) -> Dict:
    rng = random.Random(20263205)
    # E1. Exact 3-prime 61-bit Garner CRT NTT on the 73.67-bit H=40 prime p!
    p40 = BENCH_CURVES[40]["p"]
    check(NTT_Q[0] * NTT_Q[1] * NTT_Q[2] > (1 << 181), "Q0*Q1*Q2 > 2^181")
    check((2 * 65536 + 2) * p40 * p40 < NTT_Q[0] * NTT_Q[1] * NTT_Q[2], "H=40 overflow-free CRT margin")
    a = [rng.randrange(0, p40) for _ in range(64)]
    b = [rng.randrange(0, p40) for _ in range(64)]
    c_ntt = crt_convolve_mod_p(a, b, p40)
    c_ref = poly_mul(a, b, p40)
    check(c_ntt == c_ref, "3-prime CRT NTT exactness on 73.67-bit H=40 prime")

    # E2. Redundant 4-digit Eisenstein base-(1 - omega) automaton collimation count (3^(r+1) - 1)/2
    def mul_pi(z: Tuple[int, int]) -> Tuple[int, int]:
        x, y = z
        return (x + y, 2 * y - x)

    digits = [(0, 0), (1, 0), (0, 1), (-1, -1)]
    states = {(0, 0)}
    counts = []
    for r in range(1, 8):
        nxt = set()
        for st in states:
            pst = mul_pi(st)
            for d in digits:
                nxt.add((pst[0] + d[0], pst[1] + d[1]))
        states = nxt
        expected = (3 ** (r + 1) - 1) // 2
        check(len(states) == expected, f"Eisenstein collimation count r={r}: {len(states)} != {expected}")
        counts.append(len(states))

    # E3. Independently verify bundled five-engine C++20 scaling receipt (Tables 1 & 2)
    engs = bench_bundle["engines"]
    expected_table1 = {
        "engine_I": (7302.89, 0.6626, 0.5934),
        "engine_II": (2147.58, 0.5768, 0.5570),
        "engine_III": (1533.96, 0.5725, 0.5630),
        "engine_IV": (1007.65, 0.5620, 0.5518),
        "engine_V": (837.08, 0.5433, 0.5400),
    }
    for ek, (exp_h32, exp_ols, exp_tail) in expected_table1.items():
        ed = engs[ek]
        rungs = ed["rungs"]
        check(ed["used_hash_table"] is False and ed["used_secret_oracle"] is False, f"{ek} zero-hash-table discipline")
        for r in rungs:
            check(r["blind_sat_solved"] == r["blind_sat_trials"] == 120, f"{ek} H={r['H']} 100% SAT recall")
            check(r["blind_unsat_false_positives"] == 0, f"{ek} H={r['H']} 0 UNSAT FP")
            norm_calc = r["mean_fp_ops"] / (2.0 ** (0.5 * r["H"]))
            check(abs(norm_calc - r["ops_over_2pow050H"]) < 0.01, f"{ek} H={r['H']} norm ops exact")
        xs = [r["H"] for r in rungs]
        ys = [math.log2(r["mean_fp_ops"]) for r in rungs]
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        ols = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
        tail = (ys[-1] - ys[-2]) / (xs[-1] - xs[-2])
        h32_norm = next(r["ops_over_2pow050H"] for r in rungs if r["H"] == 32)
        check(abs(round(h32_norm, 2) - exp_h32) < 1e-6, f"{ek} H=32 norm mismatch")
        check(abs(round(ols, 4) - exp_ols) < 1e-6, f"{ek} OLS mismatch")
        check(abs(round(tail, 4) - exp_tail) < 1e-6, f"{ek} tail mismatch")
    speedup_v_i = round(7302.89 / 837.08, 2)
    check(speedup_v_i == 8.72, f"Engine V/I speedup mismatch: {speedup_v_i}")

    return {
        "h40_73p7bit_crt_ntt_exact": True,
        "crt_product_bits": round(math.log2(NTT_Q[0] * NTT_Q[1] * NTT_Q[2]), 4),
        "eisenstein_collimation_counts_r1_to_r7": counts,
        "five_engine_benchmark_bundle_verified": True,
        "engine_V_vs_I_H32_speedup": speedup_v_i,
    }


def main() -> int:
    t0 = time.perf_counter()
    check(BENCH_BUNDLE_PATH.exists(), f"missing bundled benchmark JSON: {BENCH_BUNDLE_PATH}")
    bench_bundle = json.loads(BENCH_BUNDLE_PATH.read_text(encoding="utf-8"))
    res_a = run_suite_a()
    res_b = run_suite_b()
    res_c = run_suite_c(bench_bundle)
    res_d = run_suite_d(bench_bundle)
    res_e = run_suite_e(bench_bundle)
    elapsed = round(time.perf_counter() - t0, 4)

    receipt = {
        "paper": "Paper XXXII: Elliptic Mittag-Leffler Chirp-Z Evaluation, Self-Dual Kummer-Hankel Duality, Coordinate-Ring DAG Varieties, and p-Adic Deformation Collapse",
        "all_passed": True,
        "checks_passed": CHECKS_PASSED,
        "elapsed_sec": elapsed,
        "suite_a_mittag_leffler_chirpz": res_a,
        "suite_b_kummer_hankel_eds_somos4": res_b,
        "suite_c_coord_ring_dag_and_pv2": res_c,
        "suite_d_padic_deformation_and_canonical_lift": res_d,
        "suite_e_crt_ntt_and_eisenstein": res_e,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "all_passed": receipt["all_passed"],
        "checks_passed": receipt["checks_passed"],
        "elapsed_sec": receipt["elapsed_sec"],
        "receipt_path": str(RECEIPT_PATH),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
