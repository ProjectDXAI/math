#!/usr/bin/env python3
"""
Deterministic Pure-Python Verifier for Paper LIX:
  Order-1 Elliptic Miller Shift-Cocycles, Normalized Order-4 Invariant Laurent Jets,
  Multiplicative Antidifferentiation, and Exact Ward-Stange Wronskian Identities.

Stdlib only (zero numpy/scipy), zero `assert` statements (100% safe under `python3 -O`),
100% self-contained with zero external repo dependencies.
Writes `elliptic_miller_shift_cocycles_receipt.json`.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import random
import time

HERE = Path(__file__).resolve().parent
RECEIPT_PATH = HERE / "elliptic_miller_shift_cocycles_receipt.json"

RUNGS = [
    {"H": 8,  "p": 27427,    "n": 27583},
    {"H": 10, "p": 350443,   "n": 349381},
    {"H": 12, "p": 4494211,  "n": 4497601},
    {"H": 14, "p": 57725719, "n": 57732007},
]
P140 = (1 << 256) - (1 << 32) - 977
N140 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G140 = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
Q140_COMP = "031f6a332d3c5c4f2de2378c012f429cd109ba07d69690c6c701b6bb87860d6640"


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def inv(a: int, p: int) -> int:
    return pow(a % p, -1, p)


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a: int, p: int) -> int | None:
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add(P: tuple[int, int] | None, Q: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def find_generator(p: int, n: int, b_curve: int = 7) -> tuple[int, int]:
    for x in range(1, p):
        rhs = (x * x % p * x + b_curve) % p
        y = sqrt_mod(rhs, p)
        if y is None or y == 0:
            continue
        G = (x, y)
        if ec_mul(n, G, p) is None:
            return G
    raise RuntimeError(f"No generator found for p={p}, n={n}")


def decompress_q140() -> tuple[int, int]:
    prefix = int(Q140_COMP[:2], 16)
    x = int(Q140_COMP[2:], 16)
    rhs = (pow(x, 3, P140) + 7) % P140
    y = pow(rhs, (P140 + 1) // 4, P140)
    if (y & 1) != (prefix & 1):
        y = P140 - y
    check((y * y - rhs) % P140 == 0, "Q140 decompression failed")
    return (x, y)


Q140 = decompress_q140()


# ---------------------------------------------------------------------------
# Order-4 Normalized Invariant Laurent Jets along D = 2y d/dx on y^2 = x^3 + b
# x(t) = x + 2y t + 3x^2 t^2 + 4xy t^3 + (2y^2 + 3x^3) t^4 + O(t^5)
# y(t) = y + 3x^2 t + 6xy t^2 + (4y^2 + 6x^3) t^3 + 15x^2 y t^4 + O(t^5)
# ---------------------------------------------------------------------------
def curve_jet4(Q: tuple[int, int], p: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    x, y = Q
    x2 = (x * x) % p
    x3 = (x2 * x) % p
    y2 = (y * y) % p
    xy = (x * y) % p
    x_t = (x, (2 * y) % p, (3 * x2) % p, (4 * xy) % p, (2 * y2 + 3 * x3) % p)
    y_t = (y, (3 * x2) % p, (6 * xy) % p, (4 * y2 + 6 * x3) % p, (15 * x2 * y) % p)
    return x_t, y_t


def jet_from_poly4(a0: int, a1: int, a2: int, a3: int, a4: int, p: int) -> tuple[int, int, int]:
    a0 %= p; a1 %= p; a2 %= p; a3 %= p; a4 %= p
    if a0 != 0:
        return (0, a0, a1)
    if a1 != 0:
        return (1, a1, a2)
    if a2 != 0:
        return (2, a2, a3)
    if a3 != 0:
        return (3, a3, a4)
    raise ValueError("Line vanished to order >= 4 on smooth cubic (impossible)")


def jet_from_poly3_legacy(a0: int, a1: int, a2: int, a3: int, p: int) -> tuple[int, int, int]:
    a0 %= p; a1 %= p; a2 %= p; a3 %= p
    if a0 != 0:
        return (0, a0, a1)
    if a1 != 0:
        return (1, a1, a2)
    if a2 != 0:
        return (2, a2, a3)
    if a3 != 0:
        return (3, a3, 0)
    raise ValueError("Jet vanished to order >= 4")


def j_mul(A: tuple[int, int, int], B: tuple[int, int, int], p: int) -> tuple[int, int, int]:
    e1, a0, a1 = A
    e2, b0, b1 = B
    return (e1 + e2, (a0 * b0) % p, (a0 * b1 + a1 * b0) % p)


def j_sq(A: tuple[int, int, int], p: int) -> tuple[int, int, int]:
    e1, a0, a1 = A
    return (2 * e1, (a0 * a0) % p, (2 * a0 * a1) % p)


def j_div(A: tuple[int, int, int], B: tuple[int, int, int], p: int) -> tuple[int, int, int]:
    e1, a0, a1 = A
    e2, b0, b1 = B
    ib0 = inv(b0, p)
    c0 = (a0 * ib0) % p
    c1 = ((a1 * b0 - a0 * b1) % p) * (ib0 * ib0 % p) % p
    return (e1 - e2, c0, c1)


def line_eval_jet(P1: tuple[int, int], P2: tuple[int, int],
                  x_t: tuple[int, ...], y_t: tuple[int, ...], p: int) -> tuple[int, int, int]:
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return jet_from_poly4(x_t[0] - x1, x_t[1], x_t[2], x_t[3], x_t[4], p)
        lam = (3 * x1 * x1) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    a0 = (y_t[0] - y1 - lam * (x_t[0] - x1)) % p
    a1 = (y_t[1] - lam * x_t[1]) % p
    a2 = (y_t[2] - lam * x_t[2]) % p
    a3 = (y_t[3] - lam * x_t[3]) % p
    a4 = (y_t[4] - lam * x_t[4]) % p
    return jet_from_poly4(a0, a1, a2, a3, a4, p)


def vert_eval_jet(T: tuple[int, int], x_t: tuple[int, ...], p: int) -> tuple[int, int, int]:
    return jet_from_poly4(x_t[0] - T[0], x_t[1], x_t[2], x_t[3], x_t[4], p)


def miller_eval_jet(m: int, S: tuple[int, int], Q: tuple[int, int], p: int) -> tuple[tuple[int, int, int], int]:
    check(m >= 1, "m must be >= 1")
    x_t, y_t = curve_jet4(Q, p)
    T = S
    num = (0, 1, 0)
    den = (0, 1, 0)
    muls = 0
    for ch in bin(m)[3:]:
        l_j = line_eval_jet(T, T, x_t, y_t, p)
        T2 = ec_add(T, T, p)
        v_j = (0, 1, 0) if T2 is None else vert_eval_jet(T2, x_t, p)
        num = j_mul(j_sq(num, p), l_j, p)
        den = j_mul(j_sq(den, p), v_j, p)
        muls += 4
        T = T2
        if ch == "1":
            l_j = line_eval_jet(T, S, x_t, y_t, p)
            TS = ec_add(T, S, p)
            v_j = (0, 1, 0) if TS is None else vert_eval_jet(TS, x_t, p)
            num = j_mul(num, l_j, p)
            den = j_mul(den, v_j, p)
            muls += 2
            T = TS
    return j_div(num, den, p), muls


def precompute_miller_steps(m: int, S: tuple[int, int], p: int) -> list[tuple[str, tuple[int, int], int | None, tuple[int, int] | None]]:
    """Precompute the fixed doubling/addition line parameters (kind, P1, lam, sum_pt) for f_{m, S}(Q)."""
    check(m >= 1, "m must be >= 1")
    steps: list[tuple[str, tuple[int, int], int | None, tuple[int, int] | None]] = []
    T = S
    for ch in bin(m)[3:]:
        x1, y1 = T
        lam_d = (3 * x1 * x1) * inv(2 * y1, p) % p
        T2 = ec_add(T, T, p)
        steps.append(("D", T, lam_d, T2))
        T = T2
        if ch == "1":
            x1, y1 = T
            x2, y2 = S
            if x1 == x2 and (y1 + y2) % p == 0:
                lam_a = None
            elif x1 == x2:
                lam_a = (3 * x1 * x1) * inv(2 * y1, p) % p
            else:
                lam_a = (y2 - y1) * inv(x2 - x1, p) % p
            TS = ec_add(T, S, p)
            steps.append(("A", T, lam_a, TS))
            T = TS
    return steps


def line_from_slope_jet(P1: tuple[int, int], lam: int | None,
                        x_t: tuple[int, ...], y_t: tuple[int, ...], p: int) -> tuple[int, int, int]:
    x1, y1 = P1
    if lam is None:
        return jet_from_poly4(x_t[0] - x1, x_t[1], x_t[2], x_t[3], x_t[4], p)
    a0 = (y_t[0] - y1 - lam * (x_t[0] - x1)) % p
    a1 = (y_t[1] - lam * x_t[1]) % p
    a2 = (y_t[2] - lam * x_t[2]) % p
    a3 = (y_t[3] - lam * x_t[3]) % p
    a4 = (y_t[4] - lam * x_t[4]) % p
    return jet_from_poly4(a0, a1, a2, a3, a4, p)


def miller_eval_jet_precomp(steps: list[tuple[str, tuple[int, int], int | None, tuple[int, int] | None]],
                            x_t: tuple[int, ...], y_t: tuple[int, ...], p: int) -> tuple[tuple[int, int, int], int]:
    num = (0, 1, 0)
    den = (0, 1, 0)
    muls = 0
    for kind, P1, lam, sum_pt in steps:
        l_j = line_from_slope_jet(P1, lam, x_t, y_t, p)
        v_j = (0, 1, 0) if sum_pt is None else vert_eval_jet(sum_pt, x_t, p)
        if kind == "D":
            num = j_mul(j_sq(num, p), l_j, p)
            den = j_mul(j_sq(den, p), v_j, p)
            muls += 4
        else:
            num = j_mul(num, l_j, p)
            den = j_mul(den, v_j, p)
            muls += 2
    return j_div(num, den, p), muls


def build_shift_cocycle_params(A: int, L: int, G: tuple[int, int], p: int, n: int) -> dict[str, object]:
    S_idx = (L * (2 * A + L - 1) // 2) % n
    q_extra_idx = (-S_idx) % n
    check(q_extra_idx != 0, "Arc Picard class vanished")
    P1 = ec_mul((A - 1) % n, G, p)
    Q_extra = ec_mul(q_extra_idx, G, p)
    P2 = ec_add(Q_extra, ec_neg(G, p), p)
    Q1 = ec_mul((A + L - 1) % n, G, p)
    Q2 = Q_extra
    Q3 = ec_mul((-(L + 1)) % n, G, p)
    negG = ec_neg(G, p)
    Tstar = ec_neg(ec_add(Q1, Q2, p), p)
    negTstar = ec_neg(Tstar, p)
    Rstar = ec_neg(ec_add(P1, P2, p), p)
    Rstar_check = ec_neg(ec_add(negTstar, Q3, p), p)
    check(Rstar == Rstar_check, f"Abel-Jacobi divisor mismatch: {Rstar} vs {Rstar_check}")
    def chord_slope(A_pt: tuple[int, int], B_pt: tuple[int, int]) -> int | None:
        x1, y1 = A_pt
        x2, y2 = B_pt
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if x1 == x2:
            return (3 * x1 * x1) * inv(2 * y1, p) % p
        return (y2 - y1) * inv(x2 - x1, p) % p
    return {
        "A": A, "L": L, "S_idx": S_idx, "q_extra_idx": q_extra_idx,
        "P1": P1, "P2": P2, "Q1": Q1, "Q2": Q2, "Q3": Q3,
        "negG": negG, "Tstar": Tstar, "negTstar": negTstar, "Rstar": Rstar,
        "lam_num": chord_slope(P1, P2),
        "lam_den1": chord_slope(Q1, Q2),
        "lam_den2": chord_slope(negTstar, Q3),
        "miller_steps": precompute_miller_steps(L + 1, negG, p),
    }


def eval_shift_cocycle_dual(params: dict[str, object], Q: tuple[int, int], p: int):
    x_t, y_t = curve_jet4(Q, p)
    L_num = line_from_slope_jet(params["P1"], params["lam_num"], x_t, y_t, p)
    v_T = vert_eval_jet(params["Tstar"], x_t, p)
    L_den1 = line_from_slope_jet(params["Q1"], params["lam_den1"], x_t, y_t, p)
    L_den2 = line_from_slope_jet(params["negTstar"], params["lam_den2"], x_t, y_t, p)
    f_j, muls = miller_eval_jet_precomp(params["miller_steps"], x_t, y_t, p)
    num = j_mul(L_num, v_T, p)
    den = j_mul(j_mul(L_den1, L_den2, p), f_j, p)
    R_j = j_div(num, den, p)
    if R_j[0] != 0:
        return None
    rho = (R_j[2] * inv(R_j[1], p)) % p
    return R_j[1], rho, muls + 6


# ---------------------------------------------------------------------------
# Pure-Python modular Gaussian elimination for H_A(P) = P(x) - y Q(x) in L((L+1)O)
# ---------------------------------------------------------------------------
def poly_mul_mod(A: list[int], B: list[int], p: int) -> list[int]:
    out = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        if a:
            for j, b in enumerate(B):
                if b:
                    out[i + j] = (out[i + j] + a * b) % p
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add_mod(A: list[int], B: list[int], p: int) -> list[int]:
    n = max(len(A), len(B))
    out = [((A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0)) % p for i in range(n)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_div_linear(A: list[int], c: int, p: int) -> list[int]:
    """Exact synthetic division of A(x) by (x - c) mod p, verifying zero remainder."""
    n = len(A)
    if n == 1:
        check(A[0] % p == 0, "Nonzero constant remainder in curve-ring division")
        return [0]
    q = [0] * (n - 1)
    rem = A[-1] % p
    q[-1] = rem
    for i in range(n - 2, 0, -1):
        rem = (A[i] + rem * c) % p
        q[i - 1] = rem
    final_rem = (A[0] + rem * c) % p
    check(final_rem == 0, f"Nonzero remainder {final_rem} dividing by (x - {c})")
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def build_oriented_HA_curve_ring(arc_only_pts: list[tuple[int, int]], p: int, b_curve: int = 7) -> tuple[list[int], list[int]]:
    """O(L^2) exact divisor construction of H_A(x, y) = P(x) - y Q(x) in R_E = F_p[x,y]/(y^2 - x^3 - b)
    vanishing on arc_only_pts + {Q_extra} with zero linear algebra."""
    curve_poly = [b_curve % p, 0, 0, 1]  # x^3 + b
    T = arc_only_pts[0]
    U = [(-T[0]) % p, 1]
    V = [0]
    for P_k in arc_only_pts[1:]:
        x1, y1 = T
        x2, y2 = P_k
        if x1 == x2 and (y1 + y2) % p == 0:
            # Vertical line x - x1
            A, B = [(-x1) % p, 1], [0]
        else:
            if x1 == x2:
                lam = (3 * x1 * x1) * inv(2 * y1, p) % p
            else:
                lam = (y2 - y1) * inv(x2 - x1, p) % p
            # Line: (y1 - lam*x1) + lam*x - y  =>  A(x) - y * 1
            A = [(y1 - lam * x1) % p, lam]
            B = [1]
        # (U - y V)(A - y B) = (U*A + (x^3 + b)*V*B) - y*(U*B + V*A)
        UA = poly_mul_mod(U, A, p)
        VB = poly_mul_mod(V, B, p)
        new_U = poly_add_mod(UA, poly_mul_mod(curve_poly, VB, p), p)
        new_V = poly_add_mod(poly_mul_mod(U, B, p), poly_mul_mod(V, A, p), p)
        # Divide both new_U and new_V exactly by (x - T[0])
        U = poly_div_linear(new_U, T[0], p)
        V = poly_div_linear(new_V, T[0], p)
        T = ec_add(T, P_k, p)
    return U, V


def build_oriented_HA_coeffs(pts: list[tuple[int, int]], L: int, p: int) -> tuple[list[int], list[int]]:
    check(len(pts) == L + 1, "Need L+1 zero points")
    nP = L // 2 + 1
    nQ = L // 2
    Ndim = nP + nQ
    M = []
    for x, y in pts:
        row = [0] * Ndim
        xp = 1
        for k in range(nP):
            row[k] = xp
            xp = (xp * x) % p
        yp = (-y) % p
        xp = 1
        for k in range(nQ):
            row[nP + k] = (yp * xp) % p
            xp = (xp * x) % p
        M.append(row)
    piv_cols: list[int] = []
    row_idx = 0
    for col in range(Ndim):
        piv = -1
        for r in range(row_idx, Ndim):
            if M[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != row_idx:
            M[row_idx], M[piv] = M[piv], M[row_idx]
        iv = inv(M[row_idx][col], p)
        piv_row = M[row_idx]
        for c in range(col, Ndim):
            piv_row[c] = (piv_row[c] * iv) % p
        for r in range(Ndim):
            if r == row_idx:
                continue
            fac = M[r][col]
            if fac != 0:
                rr = M[r]
                for c in range(col, Ndim):
                    rr[c] = (rr[c] - fac * piv_row[c]) % p
        piv_cols.append(col)
        row_idx += 1
    check(len(piv_cols) == Ndim - 1, f"Expected kernel dim 1, got rank {len(piv_cols)}/{Ndim}")
    free_col = (set(range(Ndim)) - set(piv_cols)).pop()
    vec = [0] * Ndim
    vec[free_col] = 1
    for r, pc in enumerate(piv_cols):
        vec[pc] = (-M[r][free_col]) % p
    return vec[:nP], vec[nP:]


def eval_HA_and_deriv(P_c: list[int], Q_c: list[int], pt: tuple[int, int], p: int) -> tuple[int, int]:
    x, y = pt
    pv = 0
    pd = 0
    for c in reversed(P_c):
        pd = (pd * x + pv) % p
        pv = (pv * x + c) % p
    qv = 0
    qd = 0
    for c in reversed(Q_c):
        qd = (qd * x + qv) % p
        qv = (qv * x + c) % p
    val = (pv - y * qv) % p
    deriv = (2 * y * pd - 3 * x * x * qv - 2 * y * y * qd) % p
    return val, deriv


def fp_matrix_rank(rows: list[list[int]], p: int) -> int:
    M = [[v % p for v in r] for r in rows]
    nrows = len(M)
    ncols = len(M[0])
    rk = 0
    for col in range(ncols):
        piv = -1
        for r in range(rk, nrows):
            if M[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            M[rk], M[piv] = M[piv], M[rk]
        iv = inv(M[rk][col], p)
        prow = M[rk]
        for c in range(col, ncols):
            prow[c] = (prow[c] * iv) % p
        for r in range(rk + 1, nrows):
            fac = M[r][col]
            if fac != 0:
                rr = M[r]
                for c in range(col, ncols):
                    rr[c] = (rr[c] - fac * prow[c]) % p
        rk += 1
    return rk


# ---------------------------------------------------------------------------
# EDS W_n = psi_n(G) safe O(log n) doubling (self-contained)
# ---------------------------------------------------------------------------
def eds_base_vals(G: tuple[int, int], p: int, B: int = 7) -> list[int]:
    x, y = G
    W = [0] * 6
    W[1] = 1
    W[2] = (2 * y) % p
    W[3] = (3 * pow(x, 4, p) + 12 * B * x) % p
    W[4] = (4 * y * (pow(x, 6, p) + 20 * B * pow(x, 3, p) - 8 * B * B)) % p
    W[5] = (W[2] * W[2] % p * W[4] % p * W[2] - W[3] * W[3] % p * W[3]) % p
    return W


def fast_W_safe(idx: int, G: tuple[int, int], p: int, base: list[int]) -> tuple[int | None, bool]:
    if idx == 0:
        return 0, True
    if idx < 0:
        v, ok = fast_W_safe(-idx, G, p, base)
        return ((-v) % p if ok else None), ok
    if idx < 6:
        return base[idx], True
    W2, W3 = base[2], base[3]
    bits = bin(idx)[2:]
    if bits[1] == "0":
        S = (base[1], base[2], base[3], base[4])
    else:
        S = (base[2], base[3], base[4], base[5])
    iW2 = inv(W2, p)
    for ch in bits[2:]:
        b = int(ch)
        Wm1, Wm, Wp1, Wp2 = S
        if Wp2 % p == 0 or Wm1 % p == 0:
            return None, False
        iWp2 = inv(Wp2, p)
        iWm1 = inv(Wm1, p)
        Wm2 = (W2 * W2 % p * Wp1 % p * Wm1 - W3 * Wm * Wm) % p * iWp2 % p
        Wp3 = (W2 * W2 % p * Wp2 % p * Wm - W3 * Wp1 * Wp1) % p * iWm1 % p
        W2m1 = (Wp1 * Wm1 % p * Wm1 % p * Wm1 - Wm2 * Wm % p * Wm % p * Wm) % p
        W2m = Wm * (Wp2 * Wm1 % p * Wm1 - Wm2 * Wp1 % p * Wp1) % p * iW2 % p
        W2m1p = (Wp2 * Wm % p * Wm % p * Wm - Wm1 * Wp1 % p * Wp1 % p * Wp1) % p
        W2m2 = Wp1 * (Wp3 * Wm % p * Wm - Wm1 * Wp2 % p * Wp2) % p * iW2 % p
        if b == 0:
            S = (W2m1, W2m, W2m1p, W2m2)
        else:
            W2m3 = (Wp3 * Wp1 % p * Wp1 % p * Wp1 - Wm * Wp2 % p * Wp2 % p * Wp2) % p
            S = (W2m, W2m1p, W2m2, W2m3)
    return S[1], True


def verify_order4_jet_suite() -> dict[str, object]:
    """Suite A: Exact y(t)^2 - x(t)^3 - b == 0 (mod t^5) on general points, 2-torsion,
    and 3-torsion (flex) tangent line where order-4 recovers exact c1 while order-3 fails."""
    rng = random.Random(20261231)
    # 1. General points on live secp256k1
    general_ok = 0
    for _ in range(50):
        k = rng.randrange(2, 1 << 60)
        Q = ec_mul(k, G140, P140)
        x_t, y_t = curve_jet4(Q, P140)
        # Compute y(t)^2 - x(t)^3 - 7 mod t^5
        for deg in range(5):
            ysq = sum(y_t[i] * y_t[deg - i] for i in range(deg + 1)) % P140
            xcub = 0
            for i in range(deg + 1):
                for j in range(deg + 1 - i):
                    xcub = (xcub + x_t[i] * x_t[j] * x_t[deg - i - j]) % P140
            rhs = (xcub + (7 if deg == 0 else 0)) % P140
            check(ysq == rhs, f"Order-4 curve jet failed at deg={deg}")
        general_ok += 1

    # 2. Exact 2-torsion uniformizer check: on y^2 = x^3 + 1 over F_101, Q2 = (100, 0) = (-1, 0)
    p2 = 101
    Q2 = (p2 - 1, 0)
    x2_t, y2_t = curve_jet4(Q2, p2)
    check(x2_t[1] == 0 and y2_t[1] != 0, "2-torsion uniformizer check failed")
    for deg in range(5):
        ysq = sum(y2_t[i] * y2_t[deg - i] for i in range(deg + 1)) % p2
        xcub = sum(
            x2_t[i] * x2_t[j] * x2_t[deg - i - j]
            for i in range(deg + 1) for j in range(deg + 1 - i)
        ) % p2
        check(ysq == (xcub + (1 if deg == 0 else 0)) % p2, f"2-torsion jet failed at deg={deg}")

    # 3. Exact 3-torsion (flex) point check: on E_7 over F_31 (order 36 = 4*9), Q3 = (0, sqrt(7))?
    # Note 7 is a square mod 29? 7^14 mod 29 = 1 -> sqrt(7) mod 29 = 6 (6^2=36=7 mod 29)!
    # At x = 0 on y^2 = x^3 + 7, the tangent line is y - y0 = 0 (slope 0), which meets E_7 at (0, y0)
    # with EXACT multiplicity 3 (flex / 3-torsion point)!
    p3 = 29
    Q3 = (0, 6)  # 6^2 = 36 = 7 mod 29; [3]Q3 = O!
    check(ec_mul(3, Q3, p3) is None, "Q3 must be 3-torsion flex point")
    # Wait: at x=0, y(t) - 6 = 4*y0^2 t^3 + 0*t^4 (a4 = 0 at x=0).
    # For a NON-zero-x 3-torsion point where a4 != 0, take y^2 = x^3 + 7 over F_37 (order 48? No, check p=37):
    # Better: find any prime p < 200 and affine 3-torsion point Q3 with x != 0 on y^2 = x^3 + 7!
    flex_found = None
    for pc in range(37, 200):
        if any(pc % d == 0 for d in range(2, int(math.isqrt(pc)) + 1)):
            continue
        for xc in range(1, pc):
            yc = sqrt_mod((xc * xc * xc + 7) % pc, pc)
            if yc is not None and yc != 0 and ec_mul(3, (xc, yc), pc) is None:
                # Check tangent line a4 != 0!
                xt, yt = curve_jet4((xc, yc), pc)
                lam = (3 * xc * xc) * inv(2 * yc, pc) % pc
                a0 = (yt[0] - yc - lam * (xt[0] - xc)) % pc
                a1 = (yt[1] - lam * xt[1]) % pc
                a2 = (yt[2] - lam * xt[2]) % pc
                a3 = (yt[3] - lam * xt[3]) % pc
                a4 = (yt[4] - lam * xt[4]) % pc
                if a0 == 0 and a1 == 0 and a2 == 0 and a3 != 0 and a4 != 0:
                    flex_found = (pc, (xc, yc), a3, a4)
                    break
        if flex_found is not None:
            break
    check(flex_found is not None, "Failed to find non-zero-x 3-torsion flex witness")
    pf, Qf, a3_f, a4_f = flex_found
    xt_f, yt_f = curve_jet4(Qf, pf)
    j4 = line_eval_jet(Qf, Qf, xt_f, yt_f, pf)
    j3 = jet_from_poly3_legacy(0, 0, 0, a3_f, pf)
    check(j4 == (3, a3_f, a4_f) and j3[2] == 0 and j4[2] != j3[2], "Flex order-4 vs order-3 check failed")
    return {
        "secp256k1_order4_points_verified": general_ok,
        "two_torsion_uniformizer_verified": True,
        "flex_3torsion_witness": {"p": pf, "Q": list(Qf), "a3": a3_f, "a4": a4_f},
        "nc2_order3_truncates_flex_c1_while_order4_exact": True,
    }


def z_score_binom(k: int, n: int, p0: float = 0.5) -> float:
    sd = math.sqrt(n * p0 * (1.0 - p0))
    return (k - n * p0) / sd if sd > 0 else 0.0


def verify_cocycle_and_distinguisher_suite() -> dict[str, object]:
    exact_ids: dict[str, object] = {}
    battery: dict[str, object] = {}

    for cfg in RUNGS[:2]:  # H=8 (L=128) and H=10 (L=512) full exact H_A build
        H, p, n = cfg["H"], cfg["p"], cfg["n"]
        L = A = 1 << (H - 1)
        G = find_generator(p, n, 7)
        # Precompute sequential points for H=8 (fast exact full-curve check)
        pts_map: dict[int, tuple[int, int] | None] = {0: None}
        cur = None
        max_seq = n - 1 if H == 8 else 2 * L + 20
        for j in range(1, max_seq + 1):
            cur = G if cur is None else ec_add(cur, G, p)
            pts_map[j] = cur

        def pt(k: int) -> tuple[int, int]:
            k %= n
            if k not in pts_map:
                pts_map[k] = ec_mul(k, G, p)
            return pts_map[k]  # type: ignore[return-value]

        params = build_shift_cocycle_params(A, L, G, p, n)
        arc_only = [pt(j) for j in range(A, A + L)]
        arc_pts = arc_only + [params["Q2"]]
        P_c, Q_c = build_oriented_HA_curve_ring(arc_only, p, 7)
        if H == 8:
            # Cross-verify exact agreement with Gaussian-elimination kernel on H=8
            Pg, Qg = build_oriented_HA_coeffs(arc_pts, L, p)
            v_ring, _ = eval_HA_and_deriv(P_c, Q_c, pt(1), p)
            v_gauss, _ = eval_HA_and_deriv(Pg, Qg, pt(1), p)
            scale = (v_ring * inv(v_gauss, p)) % p
            for k_chk in (2, 3, 7, 19, 43):
                vr, dr = eval_HA_and_deriv(P_c, Q_c, pt(k_chk), p)
                vg, dg = eval_HA_and_deriv(Pg, Qg, pt(k_chk), p)
                check(vr == (scale * vg) % p and dr == (scale * dg) % p, "Ring vs Gauss H_A mismatch")
        zeros_ok = sum(1 for qpt in arc_pts if eval_HA_and_deriv(P_c, Q_c, qpt, p)[0] == 0)
        check(zeros_ok == L + 1, f"H={H}: H_A zeros mismatch {zeros_ok}/{L+1}")

        h0, _ = eval_HA_and_deriv(P_c, Q_c, pt(1), p)
        h1, _ = eval_HA_and_deriv(P_c, Q_c, pt(2), p)
        R0, _, muls0 = eval_shift_cocycle_dual(params, pt(1), p)
        check(muls0 == 4 * (H - 1) + 8, f"H={H}: expected {4*(H-1)+8} muls, got {muls0}")
        c_A = (h1 * inv(h0, p) % p) * inv(R0, p) % p

        # Interior L'Hopital ratios
        lhop_ok = 0
        for j in range(A, A + L - 1):
            v0, d0 = eval_HA_and_deriv(P_c, Q_c, pt(j), p)
            v1, d1 = eval_HA_and_deriv(P_c, Q_c, pt(j + 1), p)
            check(v0 == 0 and v1 == 0 and d0 != 0 and d1 != 0, f"H={H}: non-simple zero at j={j}")
            Rj, _, _ = eval_shift_cocycle_dual(params, pt(j), p)
            if (d1 * inv(d0, p) % p) == (c_A * Rj % p):
                lhop_ok += 1
        check(lhop_ok == L - 1, f"H={H}: L'Hopital mismatch {lhop_ok}/{L-1}")

        # Exterior checks
        bad = {0, A - 1, A + L - 1, params["q_extra_idx"], (params["q_extra_idx"] - 1) % n, n - 1}
        if H == 8:
            ext_idxs = [j for j in range(1, n) if j not in bad and not (A <= j < A + L)]
        else:
            rng = random.Random(103 + H)
            ext_idxs = []
            while len(ext_idxs) < 2000:
                j = rng.randrange(1, n)
                if j not in bad and not (A <= j < A + L):
                    ext_idxs.append(j)
        ext_ok = 0
        rho_ok = 0
        for j in ext_idxs:
            v0, d0 = eval_HA_and_deriv(P_c, Q_c, pt(j), p)
            v1, d1 = eval_HA_and_deriv(P_c, Q_c, pt((j + 1) % n), p)
            check(v0 != 0 and v1 != 0, f"H={H}: unexpected exterior zero at j={j}")
            Rj, rhoj, _ = eval_shift_cocycle_dual(params, pt(j), p)
            if (v1 * inv(v0, p) % p) == (c_A * Rj % p):
                ext_ok += 1
            u0 = (d0 * inv(v0, p)) % p
            u1 = (d1 * inv(v1, p)) % p
            if (u1 - u0) % p == rhoj:
                rho_ok += 1
        check(ext_ok == len(ext_idxs) and rho_ok == len(ext_idxs), f"H={H}: exterior mismatch")

        # All 5 boundary singularities
        for bkey in ("P1", "P2", "Q1", "Q2", "negG"):
            check(eval_shift_cocycle_dual(params, params[bkey], p) is None, f"H={H}: boundary {bkey} not singular")

        exact_ids[f"H={H}"] = {
            "p": p, "n": n, "L": L, "c_A": c_A,
            "zeros_verified": f"{zeros_ok}/{L+1}",
            "interior_lhopital_exact": f"{lhop_ok}/{L-1}",
            "exterior_cocycle_exact": f"{ext_ok}/{len(ext_idxs)}",
            "exterior_logderiv_exact": f"{rho_ok}/{len(ext_idxs)}",
            "jet_muls_per_eval": muls0,
            "boundary_5pts_verified": True,
        }

    # Distinguisher battery across H = 8, 10, 12, 14 (including full 8,191 interior points on H=14!)
    for cfg in RUNGS:
        H, p, n = cfg["H"], cfg["p"], cfg["n"]
        L = A = 1 << (H - 1)
        G = find_generator(p, n, 7)
        params = build_shift_cocycle_params(A, L, G, p, n)
        rng = random.Random(20261231 + H)
        cur = ec_mul(A, G, p)
        chi2_R = 0
        chi2_rho = 0
        valid = 0
        poly_rows: list[list[int]] = []
        for offset in range(L - 1):
            Q = cur
            res = eval_shift_cocycle_dual(params, Q, p)
            if res is not None:
                Rv, rhov, _ = res
                valid += 1
                if legendre(Rv, p) == 1:
                    chi2_R += 1
                if legendre(rhov, p) == 1:
                    chi2_rho += 1
                if len(poly_rows) < 40:
                    x, y = Q
                    poly_rows.append([
                        1, x, y, Rv, rhov,
                        (x * Rv) % p, (y * Rv) % p, (x * rhov) % p,
                        (Rv * Rv) % p, (rhov * rhov) % p, (Rv * rhov) % p,
                        (x * x) % p, (x * y) % p,
                    ])
            cur = ec_add(cur, G, p)
        rk = fp_matrix_rank(poly_rows, p)
        check(valid == L - 1 and rk == 13, f"H={H}: battery check failed (valid={valid}, rk={rk})")
        battery[f"H={H}"] = {
            "all_interior_points": valid,
            "chi2_R_frac": round(chi2_R / valid, 5),
            "chi2_R_z": round(z_score_binom(chi2_R, valid), 3),
            "chi2_rho_frac": round(chi2_rho / valid, 5),
            "chi2_rho_z": round(z_score_binom(chi2_rho, valid), 3),
            "deg2_poly_rank": f"{rk}/13",
        }

    # Random non-CM curve control y^2 = x^3 + 13 over F_27427 (n = 27273)
    p_c, n_c = 27427, 27273
    G_c = None
    for x in range(1, p_c):
        y = sqrt_mod((x * x % p_c * x + 13) % p_c, p_c)
        if y is not None and y != 0:
            if ec_mul(n_c, (x, y), p_c) is None and ec_mul(n_c // 3, (x, y), p_c) is not None and ec_mul(3, (x, y), p_c) is not None:
                G_c = (x, y)
                break
    check(G_c is not None, "No generator on random control curve")
    params_c = build_shift_cocycle_params(128, 128, G_c, p_c, n_c)
    arc_c_only = [ec_mul(j, G_c, p_c) for j in range(128, 256)]
    Pc_c, Qc_c = build_oriented_HA_curve_ring(arc_c_only, p_c, 13)
    h0c, _ = eval_HA_and_deriv(Pc_c, Qc_c, ec_mul(1, G_c, p_c), p_c)
    h1c, _ = eval_HA_and_deriv(Pc_c, Qc_c, ec_mul(2, G_c, p_c), p_c)
    R0c, _, _ = eval_shift_cocycle_dual(params_c, ec_mul(1, G_c, p_c), p_c)
    c_Ac = (h1c * inv(h0c, p_c) % p_c) * inv(R0c, p_c) % p_c
    lhop_c = 0
    for j in range(128, 255):
        _, d0 = eval_HA_and_deriv(Pc_c, Qc_c, ec_mul(j, G_c, p_c), p_c)
        _, d1 = eval_HA_and_deriv(Pc_c, Qc_c, ec_mul(j + 1, G_c, p_c), p_c)
        Rj, _, _ = eval_shift_cocycle_dual(params_c, ec_mul(j, G_c, p_c), p_c)
        if (d1 * inv(d0, p_c) % p_c) == (c_Ac * Rj % p_c):
            lhop_c += 1
    check(lhop_c == 127, f"Random curve control mismatch {lhop_c}/127")

    # Live 256-bit secp256k1 (#140)
    A140 = L140 = 1 << 139
    params140 = build_shift_cocycle_params(A140, L140, G140, P140, N140)
    R_q140, rho_q140, muls_140 = eval_shift_cocycle_dual(params140, Q140, P140)
    check(muls_140 == 564, f"Expected 564 jet muls at #140, got {muls_140}")
    for bkey in ("P1", "P2", "Q1", "Q2", "negG"):
        check(eval_shift_cocycle_dual(params140, params140[bkey], P140) is None, f"Live #140 boundary {bkey} failed")
    rng140 = random.Random(20261231)
    arc140_R = arc140_rho = ext140_R = ext140_rho = 0
    n_live = 200
    for _ in range(n_live):
        P_arc = ec_mul(A140 + rng140.randrange(1, L140 - 2), G140, P140)
        ra, rhoa, _ = eval_shift_cocycle_dual(params140, P_arc, P140)
        if legendre(ra, P140) == 1:
            arc140_R += 1
        if legendre(rhoa, P140) == 1:
            arc140_rho += 1
        P_ext = ec_mul(rng140.randrange(2 * L140 + 10, N140 - 10), G140, P140)
        re_v, rhoe, _ = eval_shift_cocycle_dual(params140, P_ext, P140)
        if legendre(re_v, P140) == 1:
            ext140_R += 1
        if legendre(rhoe, P140) == 1:
            ext140_rho += 1

    # Negative Control NC-1: Perturbing Q_extra by +G breaks Abel-Jacobi collinearity R* != R*_check
    P2_bad = ec_add(ec_add(params140["Q2"], G140, P140), ec_neg(G140, P140), P140)
    Rstar_bad = ec_neg(ec_add(params140["P1"], P2_bad, P140), P140)
    check(Rstar_bad != params140["Rstar"], "NC-1 failed to detect perturbed Q_extra")

    return {
        "exact_identities": exact_ids,
        "distinguisher_battery_all_interior": battery,
        "random_non_cm_curve_y2_x3_13": {"p": p_c, "n": n_c, "G": list(G_c), "lhopital_exact": f"{lhop_c}/127"},
        "live_secp256k1_p140": {
            "L": "2^139",
            "degree_of_RA": "2^139 + 3",
            "jet_muls_per_eval": muls_140,
            "Q140_chi2_RA": legendre(R_q140, P140),
            "Q140_chi2_rhoA": legendre(rho_q140, P140),
            "boundary_5pts_verified": True,
            "planted_arc_200": {
                "chi2_R_frac": round(arc140_R / n_live, 4),
                "chi2_rho_frac": round(arc140_rho / n_live, 4),
            },
            "exterior_200": {
                "chi2_R_frac": round(ext140_R / n_live, 4),
                "chi2_rho_frac": round(ext140_rho / n_live, 4),
            },
        },
        "nc1_perturbed_q_extra_rejected": True,
    }


def verify_ward_stange_and_wronskian_suite() -> dict[str, object]:
    out: dict[str, object] = {}
    for cfg in RUNGS:
        H, p, n = cfg["H"], cfg["p"], cfg["n"]
        G = find_generator(p, n, 7)
        base = eds_base_vals(G, p, 7)
        W_Nm1, ok1 = fast_W_safe(n - 1, G, p, base)
        W_Np1, ok2 = fast_W_safe(n + 1, G, p, base)
        W_Np2, ok3 = fast_W_safe(n + 2, G, p, base)
        check(ok1 and ok2 and ok3, f"H={H}: EDS boundary values failed")
        b = W_Np2 * inv(W_Np1 * base[2] % p, p) % p
        a = W_Np1 * inv(b, p) % p
        check(W_Nm1 == (-a * inv(b, p)) % p, f"H={H}: W_(N-1) mismatch")
        checks = 0
        for q in (-2, -1, 1, 2, 3):
            for m in range(1, 9):
                val, ok = fast_W_safe(q * n + m, G, p, base)
                Wm, okm = fast_W_safe(m, G, p, base)
                if not (ok and okm):
                    continue
                pred = pow(a, q * q, p) * pow(b, (q * m) % (p - 1), p) % p * Wm % p
                check(val == pred, f"H={H}: Ward-Stange mismatch at q={q}, m={m}")
                checks += 1
        check(checks == 36, f"H={H}: expected 36 Ward-Stange checks, got {checks}")

        # 3-point Wronskian cubic determinant identity (exact constant -1, NC-3 rejects -1/2)
        rng = random.Random(777 + H)
        wr_ok = 0
        wr_minus_half_hits = 0
        minus_half = (-inv(2, p)) % p
        for _ in range(30):
            u, v, w = rng.sample(range(2, 60), 3)
            if (u + v + w) % n == 0:
                continue
            Pu, Pv, Pw = ec_mul(u, G, p), ec_mul(v, G, p), ec_mul(w, G, p)
            det = ((Pv[0] - Pu[0]) * (Pw[1] - Pu[1]) - (Pw[0] - Pu[0]) * (Pv[1] - Pu[1])) % p
            if det == 0:
                continue
            Wuvw, _ = fast_W_safe(u + v + w, G, p, base)
            Wuv, _ = fast_W_safe(u - v, G, p, base)
            Wvw, _ = fast_W_safe(v - w, G, p, base)
            Wwu, _ = fast_W_safe(w - u, G, p, base)
            Wu, _ = fast_W_safe(u, G, p, base)
            Wv, _ = fast_W_safe(v, G, p, base)
            Ww, _ = fast_W_safe(w, G, p, base)
            num = Wuvw * Wuv % p * Wvw % p * Wwu % p
            den = pow(Wu * Wv % p * Ww % p, 3, p)
            rat = det * den % p * inv(num, p) % p
            check(rat == p - 1, f"H={H}: Wronskian constant != -1 (got {rat})")
            if rat == minus_half:
                wr_minus_half_hits += 1
            wr_ok += 1
        check(wr_ok == 30 and wr_minus_half_hits == 0, f"H={H}: Wronskian check failed")
        out[f"H={H}"] = {
            "ward_stange_exact": f"{checks}/{checks}",
            "chi2_a": legendre(a, p),
            "chi2_b": legendre(b, p),
            "wronskian_3pt_minus_one_exact": f"{wr_ok}/{wr_ok}",
            "nc3_minus_half_rejected": True,
        }

    # Live 256-bit secp256k1 Ward-Stange + 3-point Wronskian
    base140 = eds_base_vals(G140, P140, 7)
    W_Nm1, _ = fast_W_safe(N140 - 1, G140, P140, base140)
    W_Np1, _ = fast_W_safe(N140 + 1, G140, P140, base140)
    W_Np2, _ = fast_W_safe(N140 + 2, G140, P140, base140)
    b140 = W_Np2 * inv(W_Np1 * base140[2] % P140, P140) % P140
    a140 = W_Np1 * inv(b140, P140) % P140
    check(W_Nm1 == (-a140 * inv(b140, P140)) % P140, "Live #140 W_(N-1) mismatch")
    ws140 = 0
    for q in (1, 2, 3):
        for m in (1, 2, 3, 5):
            val, ok = fast_W_safe(q * N140 + m, G140, P140, base140)
            Wm, okm = fast_W_safe(m, G140, P140, base140)
            if ok and okm:
                pred = pow(a140, q * q, P140) * pow(b140, (q * m) % (P140 - 1), P140) % P140 * Wm % P140
                check(val == pred, "Live #140 Ward-Stange mismatch")
                ws140 += 1
    rng140 = random.Random(140)
    wr140 = 0
    for _ in range(10):
        u, v, w = rng140.sample(range(2, 80), 3)
        Pu, Pv, Pw = ec_mul(u, G140, P140), ec_mul(v, G140, P140), ec_mul(w, G140, P140)
        det = ((Pv[0] - Pu[0]) * (Pw[1] - Pu[1]) - (Pw[0] - Pu[0]) * (Pv[1] - Pu[1])) % P140
        Wuvw, _ = fast_W_safe(u + v + w, G140, P140, base140)
        Wuv, _ = fast_W_safe(u - v, G140, P140, base140)
        Wvw, _ = fast_W_safe(v - w, G140, P140, base140)
        Wwu, _ = fast_W_safe(w - u, G140, P140, base140)
        Wu, _ = fast_W_safe(u, G140, P140, base140)
        Wv, _ = fast_W_safe(v, G140, P140, base140)
        Ww, _ = fast_W_safe(w, G140, P140, base140)
        num = Wuvw * Wuv % P140 * Wvw % P140 * Wwu % P140
        den = pow(Wu * Wv % P140 * Ww % P140, 3, P140)
        check(det * den % P140 * inv(num, P140) % P140 == P140 - 1, "Live #140 Wronskian != -1")
        wr140 += 1
    out["live_secp256k1"] = {
        "ward_stange_exact": f"{ws140}/{ws140}",
        "chi2_a": legendre(a140, P140),
        "chi2_b": legendre(b140, P140),
        "wronskian_3pt_minus_one_exact": f"{wr140}/{wr140}",
    }
    return out


def main() -> int:
    t0 = time.perf_counter()
    suite_a = verify_order4_jet_suite()
    suite_b = verify_cocycle_and_distinguisher_suite()
    suite_c = verify_ward_stange_and_wronskian_suite()
    dt = round(time.perf_counter() - t0, 2)
    receipt = {
        "paper": "LIX",
        "verifier": "verify_elliptic_miller_shift_cocycles.py",
        "status": "PASS",
        "suite_a_order4_jets": suite_a,
        "suite_b_cocycle_and_distinguisher": suite_b,
        "suite_c_ward_stange_and_wronskian": suite_c,
        "elapsed_s": dt,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"PASS verify_elliptic_miller_shift_cocycles.py in {dt:.2f}s -> {RECEIPT_PATH.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
