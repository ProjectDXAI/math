#!/usr/bin/env python3
"""
Standalone Non-Circular Computational Verifier for Paper XXXV:
  Weierstrass Sigma Commutative Toeplitz RO-ABPs, Grassmannian-Division Folding,
  Riemann-Roch Plucker Collapse, Buchsbaum-Eisenbud Pfaffians, Backlund-Darboux
  Elliptic Lax Pairs, and Full Symmetric Monodromy on j = 0 Elliptic Curves.

Pure Python standard library only. Zero bare `assert` statements (safe under `python3 -O`).
Writes structured verification receipt to `sigma_roabp_plucker_grassmannian_monodromy_receipt.json`.
"""

import itertools
import json
import math
import os
import random
import sys
import time

# ==============================================================================
# Global Verification Harness (Zero Bare Asserts)
# ==============================================================================

CHECKS_PASSED = 0
CHECKS_FAILED = 0
FAILURES = []


def check(cond, msg):
    global CHECKS_PASSED, CHECKS_FAILED
    if cond:
        CHECKS_PASSED += 1
    else:
        CHECKS_FAILED += 1
        FAILURES.append(msg)
        print(f"[FAIL] {msg}")


# ==============================================================================
# Canonical Elliptic Curve Constants & Arithmetic (E_b : y^2 = x^3 + b)
# ==============================================================================

SECP_P = (1 << 256) - (1 << 32) - 977
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_G = (SECP_GX, SECP_GY)
SECP_AP_EXPECTED = 432420386565659656852420866390673177327

# GLV endomorphism parameters for E_7(F_{SECP_P})
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
GLV_A1 = 0x3086D221A7D46BCDE86C90E49284EB15
GLV_B1 = -0xE4437ED6010E88286F547FA90ABFE4C3
GLV_A2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
GLV_B2 = 0x3086D221A7D46BCDE86C90E49284EB15

# Canonical SEC 2 generator multiples (neutral test scalars at 140-bit and 256-bit scale)
K_CANON_140 = (1 << 139) + (1 << 69) + 17
K_CANON_256 = (1 << 255) - (1 << 127) + 1009


def ec_add_lam(P, Q, p):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None, 0
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3), lam


def ec_add(P, Q, p):
    return ec_add_lam(P, Q, p)[0]


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def ec_omega(P, beta, p):
    return None if P is None else ((beta * P[0]) % p, P[1])


def tonelli_shanks(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def find_cube_root_unity(p):
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1:
            return b
    return None


def find_gen_e7(p, n, b_const=7):
    for x in range(1, p):
        rhs = (pow(x, 3, p) + b_const) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            if ec_mul(n, P, p) is None:
                return P
    return None


def count_e7_order(p, b_const=7):
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b_const) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def cartier_chord_accum(k, P, p):
    R, CR = None, 0
    A, CA = P, 0
    while k:
        if k & 1:
            if R is None:
                R, CR = A, CA
            else:
                R, lam = ec_add_lam(R, A, p)
                CR = (CR + CA + lam) % p
        A2, lam2 = ec_add_lam(A, A, p)
        CA = (2 * CA + lam2) % p
        A = A2
        k >>= 1
    return R, CR


def zeta_p_ologp(P, p, n):
    R, c_nm1 = cartier_chord_accum(n - 1, P, p)
    check(R == ec_neg(P, p), "Cartier chord accumulation [n-1]P == -P")
    return (-c_nm1 * pow(n, -1, p)) % p


# ==============================================================================
# Exact Linear Algebra & Polynomial Utilities over F_p
# ==============================================================================

def fp_rref(rows, p, ncols=None):
    if not rows:
        return 0, [], {}
    if ncols is None:
        ncols = len(rows[0])
    basis = {}
    for row in rows:
        cur = [x % p for x in row]
        for col in range(ncols):
            v = cur[col]
            if v == 0:
                continue
            if col in basis:
                brow = basis[col]
                for j in range(col, ncols):
                    if brow[j]:
                        cur[j] = (cur[j] - v * brow[j]) % p
            else:
                inv_v = pow(v, -1, p)
                for j in range(col, ncols):
                    if cur[j]:
                        cur[j] = (cur[j] * inv_v) % p
                basis[col] = cur
                break
    pivs = sorted(basis.keys())
    for col in reversed(pivs):
        brow = basis[col]
        for pcol in pivs:
            if pcol < col:
                v = basis[pcol][col]
                if v:
                    for j in range(col, ncols):
                        if brow[j]:
                            basis[pcol][j] = (basis[pcol][j] - v * brow[j]) % p
    return len(pivs), pivs, basis


def fp_rank(rows, p):
    rk, _, _ = fp_rref(rows, p)
    return rk


def fp_nullspace(rows, p, ncols=None, max_vecs=None):
    if ncols is None:
        ncols = len(rows[0])
    rk, pivs, basis = fp_rref(rows, p, ncols)
    piv_set = set(pivs)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    if max_vecs is not None:
        free_cols = free_cols[:max_vecs]
    nulls = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for pc in pivs:
            vec[pc] = (-basis[pc][fc]) % p
        nulls.append(vec)
    return nulls, rk, pivs


def fp_rank_and_basis_rows(rows, ncols, p):
    pivots = {}
    b_rows = []
    for row in rows:
        v = [c % p for c in row]
        for col in sorted(pivots.keys()):
            val = v[col]
            if val:
                prow = pivots[col]
                for j in range(col, ncols):
                    if prow[j]:
                        v[j] = (v[j] - val * prow[j]) % p
        pcol = next((j for j in range(ncols) if v[j]), -1)
        if pcol != -1:
            inv = pow(v[pcol], -1, p)
            pivots[pcol] = [(c * inv) % p for c in v]
            b_rows.append([c % p for c in row])
    return len(pivots), b_rows


def mat_det(M, p):
    n = len(M)
    A = [[x % p for x in row] for row in M]
    det = 1
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), -1)
        if piv == -1:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = (-det) % p
        pv = A[col][col]
        det = (det * pv) % p
        inv_pv = pow(pv, -1, p)
        row_c = A[col]
        for r in range(col + 1, n):
            f = A[r][col]
            if f:
                mul = (f * inv_pv) % p
                row_r = A[r]
                for c in range(col + 1, n):
                    row_r[c] = (row_r[c] - mul * row_c[c]) % p
    return det


def mat_inv(M, p):
    n = len(M)
    A = [[M[i][j] % p for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), -1)
        check(piv != -1, "Matrix inversion requires full rank")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv = pow(A[col][col], -1, p)
        A[col] = [(v * inv) % p for v in A[col]]
        for r in range(n):
            if r != col and A[r][col]:
                fac = A[r][col]
                A[r] = [(A[r][j] - fac * A[col][j]) % p for j in range(2 * n)]
    return [row[n:] for row in A]


def mat_mul(A, B, p):
    n, m, k = len(A), len(B[0]), len(B)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        ri = A[i]
        oi = out[i]
        for t in range(k):
            v = ri[t]
            if v:
                rt = B[t]
                for j in range(m):
                    oi[j] = (oi[j] + v * rt[j]) % p
    return out


def poly_trim(a, p):
    a = [c % p for c in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_add(a, b, p):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res, p)


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res, p)


def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % p
    return poly_trim(res, p)


def poly_divmod(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    db = len(b) - 1
    inv_lb = pow(b[-1], -1, p)
    q = [0] * max(1, len(a) - db)
    r = a[:]
    while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
        diff = len(r) - 1 - db
        coef = (r[-1] * inv_lb) % p
        q[diff] = coef
        for i in range(db + 1):
            r[diff + i] = (r[diff + i] - coef * b[i]) % p
        r = poly_trim(r, p)
    return poly_trim(q, p), r


def poly_mod(a, b, p):
    return poly_divmod(a, b, p)[1]


def poly_gcd(a, b, p):
    a, b = poly_trim(a, p), poly_trim(b, p)
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b, p)
    if a[-1] != 0:
        inv = pow(a[-1], -1, p)
        a = [(c * inv) % p for c in a]
    return a


def poly_deriv(a, p):
    if len(a) <= 1:
        return [0]
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def poly_eval(a, x, p):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc


def poly_from_roots(roots, p):
    res = [1]
    for r in roots:
        res = poly_mul(res, [(-r) % p, 1], p)
    return res


def poly_powmod(base, exp, modp, p):
    res = [1]
    cur = poly_mod(base, modp, p)
    while exp:
        if exp & 1:
            res = poly_mod(poly_mul(res, cur, p), modp, p)
        cur = poly_mod(poly_mul(cur, cur, p), modp, p)
        exp >>= 1
    return res


def frobenius_matrix(f, p):
    """Columns x^{p j} mod f for j = 0 .. deg(f) - 1, from a SINGLE modular power x^p mod f.

    The Frobenius phi(g) = g^p is F_p-linear on F_p[x]/(f), so phi is represented by this
    matrix and every further level x^{p^{d+1}} = phi(x^{p^d}) costs one matvec, not a
    fresh O(log p) modular exponentiation.
    """
    deg = len(f) - 1
    xp = poly_powmod([0, 1], p, f, p)
    cols = [[1] + [0] * (deg - 1)]
    cur = [1]
    for _ in range(1, deg):
        cur = poly_mod(poly_mul(cur, xp, p), f, p)
        cols.append([cur[i] if i < len(cur) else 0 for i in range(deg)])
    return xp, cols


def frobenius_apply(g, cols, deg, p):
    """phi(g) = g(x)^p mod f via the precomputed Frobenius matrix (one matvec)."""
    out = [0] * deg
    for j, a in enumerate(g):
        if a and j < deg:
            cj = cols[j]
            for i in range(deg):
                if cj[i]:
                    out[i] = (out[i] + a * cj[i]) % p
    return poly_trim(out, p)


def distinct_degree_cycle_type(f, p):
    """Exact squarefree check + distinct-degree factorization cycle type over F_p."""
    f = poly_trim(f, p)
    deg = len(f) - 1
    if deg <= 0:
        return []
    df = poly_deriv(f, p)
    if len(poly_gcd(f, df, p)) > 1:
        return None  # not squarefree (ramified specialization)
    x_poly = [0, 1]
    xp, cols = frobenius_matrix(f, p)
    h = f[:]
    cur = xp  # cur = x^{p^d} mod f; h | f, so reducing cur mod h is legitimate
    cycles = []
    d = 1
    while len(h) - 1 >= 2 * d:
        g = poly_gcd(poly_sub(poly_mod(cur, h, p), x_poly, p), h, p)
        dg = len(g) - 1
        if dg > 0:
            cnt = dg // d
            cycles.extend([d] * cnt)
            h, _ = poly_divmod(h, g, p)
        d += 1
        if len(h) - 1 >= 2 * d:
            cur = frobenius_apply(cur, cols, deg, p)
    if len(h) - 1 > 0:
        cycles.append(len(h) - 1)
    cycles.sort()
    return cycles


# ==============================================================================
# Suite 0: Curve Parameters & Canonical Invariants
# ==============================================================================

def run_suite0():
    t0 = time.perf_counter()
    ap = SECP_P + 1 - SECP_N
    check(ap == SECP_AP_EXPECTED, f"SECP_AP exact match: {ap}")
    check((SECP_GY * SECP_GY - (pow(SECP_GX, 3, SECP_P) + 7)) % SECP_P == 0, "SECP_G on E_7(F_{p_256})")
    check(ec_mul(SECP_N, SECP_G, SECP_P) is None, "[n_{256}]G == O")
    check(SECP_BETA != 1 and pow(SECP_BETA, 3, SECP_P) == 1, "SECP_BETA primitive cube root of unity")
    check(ec_mul(SECP_LAM, SECP_G, SECP_P) == ec_omega(SECP_G, SECP_BETA, SECP_P), "GLV lambda matches omega(G)")
    n_15607 = count_e7_order(15607)
    check(n_15607 == 15373, f"E_7(F_15607) order == 15373 (got {n_15607})")
    G15 = find_gen_e7(15607, n_15607)
    check(G15 == (1, 10488), f"Canonical generator G_15 == (1, 10488) (got {G15})")
    return {
        "p_256_mod_36": SECP_P % 36,
        "a_p256": str(ap),
        "n_15607": n_15607,
        "G_15607": list(G15),
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


# ==============================================================================
# Suite 1: Weierstrass Sigma RO-ABP, Odd-Channel Bell, & Frobenius-Cauchy Rank-2
# ==============================================================================

def fps_mul(a, b, deg, p):
    res = [0] * (deg + 1)
    la, lb = len(a), len(b)
    for i in range(min(la, deg + 1)):
        ai = a[i]
        if ai:
            for j in range(min(lb, deg + 1 - i)):
                res[i + j] = (res[i + j] + ai * b[j]) % p
    return res


def fps_exp_from_powersums(p_sums, deg, p):
    c = [0] * (deg + 1)
    c[0] = 1
    for k in range(1, deg + 1):
        acc = 0
        for r in range(1, k + 1):
            pr = p_sums[r]
            if pr:
                acc = (acc + c[k - r] * pr) % p
        c[k] = (-acc * pow(k, -1, p)) % p
    return c


def compute_u_series(max_r, p, b_const=7):
    s = [0] * (max_r + 1)
    for _ in range(max_r + 1):
        s2 = fps_mul(s, s, max_r, p)
        s3 = fps_mul(s2, s, max_r, p)
        ns = [0] * (max_r + 1)
        if max_r >= 1:
            ns[1] = (-b_const) % p
        for r in range(1, max_r + 1):
            ns[r] = (ns[r] - 2 * s2[r] - s3[r]) % p
        s = ns
    u = list(s)
    u[0] = 1
    u2 = fps_mul(u, u, max_r, p)
    u3 = fps_mul(u2, u, max_r, p)
    for r in range(max_r + 1):
        want = (-b_const) % p if r == 1 else 0
        check((u3[r] - u2[r]) % p == want, f"u(t)^3 - u(t)^2 + b*t^6 == 0 at r={r}")
    return u


def build_weierstrass_tables(m, p, b_const=7, extra_even=1):
    max_j = m + extra_even + 1
    max_r = (2 * m + 2 * extra_even) // 6 + 2
    u = compute_u_series(max_r, p, b_const)
    U_pow = [[1] + [0] * max_r]
    for _ in range(1, max_j + 1):
        U_pow.append(fps_mul(U_pow[-1], u, max_r, p))
    v_repr = []
    for k in range(m):
        vec = [0] * m
        vec[k] = 1
        r = 1
        while k - 3 * r >= 0:
            jp = k - 3 * r
            coef = U_pow[m - jp][r]
            if coef:
                for idx in range(m):
                    vec[idx] = (vec[idx] - coef * v_repr[jp][idx]) % p
            r += 1
        v_repr.append(vec)
    K_polys = {}
    for e in range(extra_even + 1):
        kt = m + e
        alpha = [0] * m
        r = 1
        while kt - 3 * r >= 0:
            jp = kt - 3 * r
            if jp <= m - 1:
                coef = U_pow[m - jp][r]
                if coef:
                    for idx in range(m):
                        alpha[idx] = (alpha[idx] + coef * v_repr[jp][idx]) % p
            r += 1
        K_poly = [0] * (2 * kt + 1)
        K_poly[0] = 1
        for idx in range(m):
            if alpha[idx]:
                K_poly[2 * (kt - idx)] = (-alpha[idx]) % p
        K_polys[2 * kt] = K_poly
    return U_pow, K_polys


def point_powersums(P, zeta_P, U_pow, max_deg, p):
    """Per-point power sums p_r(P) for r=1..max_deg in the uniformizer t = -x/y."""
    x, y = P
    pr = [0] * (max_deg + 1)
    pr[1] = zeta_P % p
    for d in range(2, max_deg + 1):
        if d % 2 == 0:
            j = d // 2
            val = pow(x, j, p)
            if j % 3 == 0:
                val = (val - U_pow[j][j // 3]) % p
            r = 1
            while d - 6 * r >= 2:
                val = (val - U_pow[j][r] * pr[d - 6 * r]) % p
                r += 1
            pr[d] = val
        else:
            j = (d - 1) // 2
            val = (-y * pow(x, j - 1, p)) % p
            r = 1
            while d - 6 * r >= 1:
                val = (val - U_pow[j][r] * pr[d - 6 * r]) % p
                r += 1
            pr[d] = val
    return pr


def compute_roabp_weights(pts, Q, zetas_pts, zeta_Q, U_pow, max_deg, p):
    p0 = point_powersums(ec_neg(Q, p), (-zeta_Q) % p, U_pow, max_deg, p)
    w_bit = []
    for P, zp in zip(pts, zetas_pts):
        pr = point_powersums(P, zp, U_pow, max_deg, p)
        for d in range(2, max_deg + 1, 2):
            p0[d] = (p0[d] + pr[d]) % p
        odd_only = [pr[d] if (d % 2 == 1) else 0 for d in range(max_deg + 1)]
        w_bit.append(odd_only)
    return p0, w_bit


def eval_E_sigma(sig, p0, w_bit, K_poly, deg, p):
    ptot = list(p0[:deg + 1])
    for s, wi in zip(sig, w_bit):
        if s == 1:
            for k in range(1, deg + 1, 2):
                ptot[k] = (ptot[k] + wi[k]) % p
        else:
            for k in range(1, deg + 1, 2):
                ptot[k] = (ptot[k] - wi[k]) % p
    F = fps_exp_from_powersums(ptot, deg, p)
    val = sum((K_poly[k] * F[deg - k]) % p for k in range(deg + 1) if K_poly[k]) % p
    return val, F


def glv_decompose_secp(k):
    k %= SECP_N
    c1 = (k * GLV_B2 + SECP_N // 2) // SECP_N
    c2 = (k * (-GLV_B1) + SECP_N // 2) // SECP_N
    a = k - c1 * GLV_A1 - c2 * GLV_A2
    b = -c1 * GLV_B1 - c2 * GLV_B2
    check((a + b * SECP_LAM) % SECP_N == k, "GLV decomposition reconstruction")
    return a, b


def zero_free_base2_mu6(a, b, L):
    digit_map = {(1, 0): (1, 0), (-1, 0): (-1, 0), (1, 1): (0, 1), (-1, 1): (0, -1), (1, 2): (-1, -1), (-1, 2): (1, 1)}
    par_cands = {(1, 0): [(1, 0), (-1, 0)], (0, 1): [(1, 1), (-1, 1)], (1, 1): [(1, 2), (-1, 2)]}
    ca, cb = a, b
    digits = []
    for j in range(L):
        par = (ca & 1, cb & 1)
        cands = par_cands[par]
        if j == L - 1:
            chosen = next((sc for sc in cands if (ca - digit_map[sc][0]) // 2 == 0 and (cb - digit_map[sc][1]) // 2 == 0), None)
            check(chosen is not None, f"mu_6 base-2 termination at L={L}")
            digits.append(chosen)
            ca = cb = 0
        else:
            best = None
            for sc in cands:
                da, db = digit_map[sc]
                na, nb = (ca - da) // 2, (cb - db) // 2
                if (na & 1) or (nb & 1):
                    score = max(abs(na), abs(nb))
                    if best is None or score < best[0]:
                        best = (score, sc, na, nb)
            check(best is not None, f"mu_6 base-2 step {j}")
            _, sc, ca, cb = best
            digits.append(sc)
    return digits


def apply_mu6(P, sig, c, beta, p):
    bp = 1 if c == 0 else (beta if c == 1 else (beta * beta) % p)
    return ((bp * P[0]) % p, P[1] if sig == 1 else (-P[1]) % p)


def build_z2_fc(Ps, Rs, Q, p):
    k = len(Ps)
    xQ, yQ = Q
    H = [[pow((Ps[r][0] - Rs[s][0]) % p, -1, p) for s in range(k)] for r in range(k)]
    u = [pow((xQ - Ps[r][0]) % p, -1, p) for r in range(k)]
    v = [pow((Rs[s][0] - xQ) % p, -1, p) for s in range(k)]
    alpha = [(Ps[r][1] * u[r]) % p for r in range(k)]
    beta_v = [(Rs[s][1] * v[s]) % p for s in range(k)]
    return H, u, v, alpha, beta_v, yQ


def eval_z2_fc_matrix(pre, sigmas, taus, p):
    H, u, v, alpha, beta_v, yQ = pre
    k = len(sigmas)
    sa = [(sigmas[r] * alpha[r]) % p for r in range(k)]
    tb = [(taus[s] * beta_v[s]) % p for s in range(k)]
    yu = [(yQ * u[r]) % p for r in range(k)]
    return [[((sa[r] + tb[s]) * H[r][s] - yu[r] * v[s]) % p for s in range(k)] for r in range(k)]


def eval_mu6_orbifold_matrix(Ps, Rs, Q, eps_list, eta_list, beta, p):
    k = len(Ps)
    xQ, yQ = Q
    xQ2, yQ2 = (xQ * xQ) % p, (yQ * yQ) % p
    bp = [1, beta % p, (beta * beta) % p]
    K = [[pow((Ps[r][1] * Ps[r][1] - Rs[s][1] * Rs[s][1]) % p, -1, p) for s in range(k)] for r in range(k)]
    u_den = [pow((yQ2 - Ps[r][1] * Ps[r][1]) % p, -1, p) for r in range(k)]
    v_den = [pow((Rs[s][1] * Rs[s][1] - yQ2) % p, -1, p) for s in range(k)]
    xP = [(bp[eps_list[r][1]] * Ps[r][0]) % p for r in range(k)]
    xR = [(bp[eta_list[s][1]] * Rs[s][0]) % p for s in range(k)]
    u = [((xQ2 + xQ * xP[r] + xP[r] * xP[r]) * u_den[r]) % p for r in range(k)]
    v = [((xR[s] * xR[s] + xR[s] * xQ + xQ2) * v_den[s]) % p for s in range(k)]
    a = [(eps_list[r][0] * Ps[r][1] * u[r]) % p for r in range(k)]
    b = [(eta_list[s][0] * Rs[s][1] * v[s]) % p for s in range(k)]
    yu = [(yQ * u[r]) % p for r in range(k)]
    M = [[0] * k for _ in range(k)]
    for r in range(k):
        xr, xr2 = xP[r], (xP[r] * xP[r]) % p
        for s in range(k):
            H_rs = ((xr2 + xr * xR[s] + xR[s] * xR[s]) * K[r][s]) % p
            M[r][s] = ((a[r] + b[s]) * H_rs - yu[r] * v[s]) % p
    return M


def run_suite1():
    t0 = time.perf_counter()
    rng = random.Random(3501)
    p15 = 15607
    n15 = 15373
    beta15 = find_cube_root_unity(p15)
    G15 = find_gen_e7(p15, n15)

    # 1A. Full-cube sharpness & 2^m x 2^m rank collapse on E_7(F_{15607})
    f15_ranks = {}
    for m in (2, 3, 4, 5):
        H = 2 * m
        pts = [ec_mul(1 << j, G15, p15) for j in range(H)]
        zetas = [zeta_p_ologp(P, p15, n15) for P in pts]
        sig_star = [1 if ((j * 7 + 3) % 3) else -1 for j in range(H)]
        Q = None
        for s, P in zip(sig_star, pts):
            Q = ec_add(Q, P if s == 1 else ec_neg(P, p15), p15)
        zQ = zeta_p_ologp(Q, p15, n15)
        U_pow, K_polys = build_weierstrass_tables(m, p15, extra_even=1)
        p0, w_bit = compute_roabp_weights(pts, Q, zetas, zQ, U_pow, H + 2, p15)
        e2m, _ = eval_E_sigma(sig_star, p0, w_bit, K_polys[H], H, p15)
        e2m2, _ = eval_E_sigma(sig_star, p0, w_bit, K_polys[H + 2], H + 2, p15)
        check(e2m == 0 and e2m2 == 0, f"E_7(F_15607) m={m} E_2m=E_(2m+2)=0")
        # Build 2^m x 2^m matrices for E_{2m} and Delta_Q = x(L) - x(Q - R)
        halves = list(itertools.product((-1, 1), repeat=m))
        L_pts = []
        R_pts = []
        L_ser = []
        R_ser = []
        F0_full = fps_exp_from_powersums(p0[:H + 1], H, p15)
        F0K = fps_mul(F0_full, K_polys[H], H, p15)
        for h in halves:
            PL = PR = None
            pL = [0] * (H + 1)
            pR = [0] * (H + 1)
            for j in range(m):
                PL = ec_add(PL, pts[j] if h[j] == 1 else ec_neg(pts[j], p15), p15)
                PR = ec_add(PR, pts[m + j] if h[j] == 1 else ec_neg(pts[m + j], p15), p15)
                for k in range(1, H + 1, 2):
                    pL[k] = (pL[k] + h[j] * w_bit[j][k]) % p15
                    pR[k] = (pR[k] + h[j] * w_bit[m + j][k]) % p15
            L_pts.append(PL)
            R_pts.append(ec_add(Q, ec_neg(PR, p15), p15))
            FL = fps_exp_from_powersums(pL, H, p15)
            FR = fps_exp_from_powersums(pR, H, p15)
            L_ser.append(fps_mul(F0K, FL, H, p15))
            R_ser.append(FR)
        M_E = [[sum((L_ser[i][k] * R_ser[j][H - k]) % p15 for k in range(H + 1)) % p15 for j in range(len(halves))] for i in range(len(halves))]
        M_D = [[(L_pts[i][0] - R_pts[j][0]) % p15 for j in range(len(halves))] for i in range(len(halves))]
        zeros = sum(1 for row in M_E for v in row if v == 0)
        rk_E = fp_rank(M_E, p15)
        rk_D = fp_rank(M_D, p15)
        check(zeros == 1, f"E_7(F_15607) m={m} unique zero on full cube (got {zeros})")
        check(rk_E == min(1 << m, 2 * m + 1), f"E_7(F_15607) m={m} rank(E_2m) == {min(1<<m, 2*m+1)} (got {rk_E})")
        check(rk_D == 2, f"E_7(F_15607) m={m} rank(Delta_Q) == 2 (got {rk_D})")
        f15_ranks[f"m={m}"] = {"dim": 1 << m, "rank_Delta_Q": rk_D, "rank_E_2m": rk_E, "unique_zeros": zeros}

    # 1B. 256-bit E_7(F_{p_256}): m=5 (11/32), m=6 (13/64), H=140 width-141 bilinear factorization
    secp_pows = [SECP_G]
    for _ in range(139):
        secp_pows.append(ec_add(secp_pows[-1], secp_pows[-1], SECP_P))
    # Compute zeta_p(SECP_G) ONCE in O(log p) and propagate zeta_p([2^j]G) via doubling chord slope!
    zG_secp = zeta_p_ologp(SECP_G, SECP_P, SECP_N)
    secp_zetas = [zG_secp]
    for j in range(139):
        _, lam2 = ec_add_lam(secp_pows[j], secp_pows[j], SECP_P)
        secp_zetas.append((2 * secp_zetas[-1] + lam2) % SECP_P)
    # Cross-check O(1) doubling propagation against direct O(log p) zeta_p on j=7!
    check(secp_zetas[7] == zeta_p_ologp(secp_pows[7], SECP_P, SECP_N), "zeta_p([2^7]G) doubling law matches O(log p) Cartier")

    secp_m_ranks = {}
    for m in (5, 6):
        H = 2 * m
        pts = secp_pows[:H]
        zs = secp_zetas[:H]
        sig_s = [1 if ((j * 5 + 1) & 1) else -1 for j in range(H)]
        Q = None
        for s, P in zip(sig_s, pts):
            Q = ec_add(Q, P if s == 1 else ec_neg(P, SECP_P), SECP_P)
        zQ = zeta_p_ologp(Q, SECP_P, SECP_N)
        U_pow, K_polys = build_weierstrass_tables(m, SECP_P, extra_even=0)
        p0, w_bit = compute_roabp_weights(pts, Q, zs, zQ, U_pow, H, SECP_P)
        F0K = fps_mul(fps_exp_from_powersums(p0, H, SECP_P), K_polys[H], H, SECP_P)
        halves = list(itertools.product((-1, 1), repeat=m))
        L_ser, R_ser = [], []
        for h in halves:
            pL = [0] * (H + 1)
            pR = [0] * (H + 1)
            for j in range(m):
                for k in range(1, H + 1, 2):
                    pL[k] = (pL[k] + h[j] * w_bit[j][k]) % SECP_P
                    pR[k] = (pR[k] + h[j] * w_bit[m + j][k]) % SECP_P
            L_ser.append(fps_mul(F0K, fps_exp_from_powersums(pL, H, SECP_P), H, SECP_P))
            R_ser.append(fps_exp_from_powersums(pR, H, SECP_P))
        M_E = [[sum((L_ser[i][k] * R_ser[j][H - k]) % SECP_P for k in range(H + 1)) % SECP_P for j in range(len(halves))] for i in range(len(halves))]
        rk = fp_rank(M_E, SECP_P)
        check(rk == 2 * m + 1, f"E_7(F_p256) m={m} rank(E_2m) == {2*m+1} (got {rk})")
        secp_m_ranks[f"m={m}"] = {"dim": 1 << m, "rank_E_2m": rk}

    # H = 140 (m = 70) bilinear width-141 verification on E_7(F_{p_256})
    m70, H140 = 70, 140
    sig140 = [1 if ((j * 13 + 7) % 5 < 3) else -1 for j in range(H140)]
    Q_H140 = None
    for s, P in zip(sig140, secp_pows):
        Q_H140 = ec_add(Q_H140, P if s == 1 else ec_neg(P, SECP_P), SECP_P)
    z_H140 = zeta_p_ologp(Q_H140, SECP_P, SECP_N)
    U70, K70 = build_weierstrass_tables(m70, SECP_P, extra_even=1)
    p0_140, w140 = compute_roabp_weights(secp_pows, Q_H140, secp_zetas, z_H140, U70, H140 + 2, SECP_P)
    e140, _ = eval_E_sigma(sig140, p0_140, w140, K70[H140], H140, SECP_P)
    e142, _ = eval_E_sigma(sig140, p0_140, w140, K70[H140 + 2], H140 + 2, SECP_P)
    check(e140 == 0 and e142 == 0, "E_7(F_p256) H=140 E_140 == E_142 == 0")
    F0K140 = fps_mul(fps_exp_from_powersums(p0_140[:H140 + 1], H140, SECP_P), K70[H140], H140, SECP_P)
    bilin_matches = 0
    nonwit_rej = 0
    for _ in range(10):
        s_rand = [rng.choice((-1, 1)) for _ in range(H140)]
        val_dir, _ = eval_E_sigma(s_rand, p0_140, w140, K70[H140], H140, SECP_P)
        pL = [0] * (H140 + 1)
        pR = [0] * (H140 + 1)
        for j in range(m70):
            for k in range(1, H140 + 1, 2):
                pL[k] = (pL[k] + s_rand[j] * w140[j][k]) % SECP_P
                pR[k] = (pR[k] + s_rand[m70 + j] * w140[m70 + j][k]) % SECP_P
        Uvec = fps_mul(F0K140, fps_exp_from_powersums(pL, H140, SECP_P), H140, SECP_P)
        Vvec = fps_exp_from_powersums(pR, H140, SECP_P)
        dot = sum((Uvec[k] * Vvec[H140 - k]) % SECP_P for k in range(H140 + 1)) % SECP_P
        if dot == val_dir:
            bilin_matches += 1
        if val_dir != 0:
            nonwit_rej += 1
    check(bilin_matches == 10 and nonwit_rej == 10, "H=140 width-141 bilinear match & non-witness rejection")

    # 1C. mu_6 sixth-root scaling, L=2 (3/6), L=4 (5/36), L=54 width-55, and constant-width W=3,5,7
    U_sc, _ = build_weierstrass_tables(10, SECP_P, extra_even=0)
    P_test = secp_pows[5]
    z_test = secp_zetas[5]
    F_base = fps_exp_from_powersums(point_powersums(P_test, z_test, U_sc, 20, SECP_P), 20, SECP_P)
    mu6_scale_ok = 0
    for sig in (-1, 1):
        for c in (0, 1, 2):
            Pe = apply_mu6(P_test, sig, c, SECP_BETA, SECP_P)
            # Independently compute zeta_p(sig * omega^c P) via O(log p) Cartier accumulation
            lam_mu = (sig * pow(SECP_BETA, (2 * c) % 3, SECP_P)) % SECP_P
            ze = zeta_p_ologp(Pe, SECP_P, SECP_N)
            check(ze == (lam_mu * z_test) % SECP_P, f"zeta_p mu_6 scaling exact at sig={sig}, c={c}")
            Fe = fps_exp_from_powersums(point_powersums(Pe, ze, U_sc, 20, SECP_P), 20, SECP_P)
            F_pred = [(F_base[r] * pow(lam_mu, r, SECP_P)) % SECP_P for r in range(21)]
            if Fe == F_pred:
                mu6_scale_ok += 1
    check(mu6_scale_ok == 6, "mu_6 sixth-root series scaling exact 6/6 through deg 20")

    # L=4 (36x36 -> rank 5) on E_7(F_{p_256}) & L=54 width-55 on E_7(F_{p_256})
    mu6_states = [(s, c) for s in (-1, 1) for c in (0, 1, 2)]
    U2, K2 = build_weierstrass_tables(2, SECP_P, extra_even=0)
    # Build 4 points using [1, 7, 49, 343]G
    pts4 = [ec_mul(7 ** j, SECP_G, SECP_P) for j in range(4)]
    zs4 = [zeta_p_ologp(P, SECP_P, SECP_N) for P in pts4]
    Q4_mu = None
    for j, (s, c) in enumerate([(1, 0), (-1, 1), (1, 2), (-1, 0)]):
        Q4_mu = ec_add(Q4_mu, apply_mu6(pts4[j], s, c, SECP_BETA, SECP_P), SECP_P)
    zQ4_mu = zeta_p_ologp(Q4_mu, SECP_P, SECP_N)
    F0_4 = fps_mul(fps_exp_from_powersums(point_powersums(ec_neg(Q4_mu, SECP_P), (-zQ4_mu) % SECP_P, U2, 4, SECP_P), 4, SECP_P), K2[4], 4, SECP_P)
    F_pts4 = [fps_exp_from_powersums(point_powersums(pts4[j], zs4[j], U2, 4, SECP_P), 4, SECP_P) for j in range(4)]
    pairs36 = list(itertools.product(mu6_states, repeat=2))
    L36, R36 = [], []
    for (s0, c0), (s1, c1) in pairs36:
        l0 = (s0 * pow(SECP_BETA, (2 * c0) % 3, SECP_P)) % SECP_P
        l1 = (s1 * pow(SECP_BETA, (2 * c1) % 3, SECP_P)) % SECP_P
        A0 = [(F_pts4[0][r] * pow(l0, r, SECP_P)) % SECP_P for r in range(5)]
        A1 = [(F_pts4[1][r] * pow(l1, r, SECP_P)) % SECP_P for r in range(5)]
        B0 = [(F_pts4[2][r] * pow(l0, r, SECP_P)) % SECP_P for r in range(5)]
        B1 = [(F_pts4[3][r] * pow(l1, r, SECP_P)) % SECP_P for r in range(5)]
        L36.append(fps_mul(F0_4, fps_mul(A0, A1, 4, SECP_P), 4, SECP_P))
        R36.append(fps_mul(B0, B1, 4, SECP_P))
    M36_mu6 = [[sum((L36[i][k] * R36[j][4 - k]) % SECP_P for k in range(5)) % SECP_P for j in range(36)] for i in range(36)]
    rk36_mu6 = fp_rank(M36_mu6, SECP_P)
    check(rk36_mu6 == 5, f"E_7(F_p256) mu_6 L=4 36x36 rank == 5 (got {rk36_mu6})")

    # L=54 width-55 on E_7(F_{p_256}) (6^54 = 2^{139.59} keys!)
    L54 = 54
    m27 = 27
    U27, K27 = build_weierstrass_tables(m27, SECP_P, extra_even=1)
    digits54 = [(1 if ((j * 7 + 1) % 2) else -1, (j * 5 + 2) % 3) for j in range(L54)]
    # Basis P_j = [(3 + omega)^j]G
    base_lam = (3 + SECP_LAM) % SECP_N
    pts54 = [SECP_G]
    for _ in range(L54 - 1):
        pts54.append(ec_mul(base_lam, pts54[-1], SECP_P))
    # Direct sum Q54 = sum eps_j P_j; compute zeta_p(P_j) in O(log p) for j=0..53? Fast: 54 calls ~15ms!
    zs54 = [zeta_p_ologp(P, SECP_P, SECP_N) for P in pts54]
    Q54 = None
    for P, (s, c) in zip(pts54, digits54):
        Q54 = ec_add(Q54, apply_mu6(P, s, c, SECP_BETA, SECP_P), SECP_P)
    zQ54 = zeta_p_ologp(Q54, SECP_P, SECP_N)
    ptot54 = point_powersums(ec_neg(Q54, SECP_P), (-zQ54) % SECP_P, U27, L54 + 2, SECP_P)
    for P, zp, (s, c) in zip(pts54, zs54, digits54):
        lam_mu = (s * pow(SECP_BETA, (2 * c) % 3, SECP_P)) % SECP_P
        pr = point_powersums(P, zp, U27, L54 + 2, SECP_P)
        for r in range(1, L54 + 3):
            ptot54[r] = (ptot54[r] + pow(lam_mu, r, SECP_P) * pr[r]) % SECP_P
    F54 = fps_exp_from_powersums(ptot54, L54 + 2, SECP_P)
    e54 = sum((K27[L54][k] * F54[L54 - k]) % SECP_P for k in range(L54 + 1) if K27[L54][k]) % SECP_P
    e56 = sum((K27[L54 + 2][k] * F54[L54 + 2 - k]) % SECP_P for k in range(L54 + 3) if K27[L54 + 2][k]) % SECP_P
    check(e54 == 0 and e56 == 0, "E_7(F_p256) mu_6 L=54 width-55 E_54 == E_56 == 0")

    # Constant-width W = 3, 5, 7 (L = 2, 4, 6) on full 256-bit key K_CANON_256
    Q256 = ec_mul(K_CANON_256, SECP_G, SECP_P)
    zQ256 = zeta_p_ologp(Q256, SECP_P, SECP_N)
    cw_results = {}
    for L_blk in (2, 4, 6):
        m_blk = L_blk // 2
        Ub, Kb = build_weierstrass_tables(m_blk, SECP_P, extra_even=1)
        parts = [rng.randrange(1, SECP_N) for _ in range(L_blk - 1)]
        parts.append((K_CANON_256 - sum(parts)) % SECP_N)
        P_blks = [ec_mul(kv, SECP_G, SECP_P) for kv in parts]
        z_blks = [zeta_p_ologp(P, SECP_P, SECP_N) for P in P_blks]
        pt = point_powersums(ec_neg(Q256, SECP_P), (-zQ256) % SECP_P, Ub, L_blk + 2, SECP_P)
        for P, zp in zip(P_blks, z_blks):
            pr = point_powersums(P, zp, Ub, L_blk + 2, SECP_P)
            for r in range(1, L_blk + 3):
                pt[r] = (pt[r] + pr[r]) % SECP_P
        Fb = fps_exp_from_powersums(pt, L_blk + 2, SECP_P)
        v1 = sum((Kb[L_blk][k] * Fb[L_blk - k]) % SECP_P for k in range(L_blk + 1) if Kb[L_blk][k]) % SECP_P
        v2 = sum((Kb[L_blk + 2][k] * Fb[L_blk + 2 - k]) % SECP_P for k in range(L_blk + 3) if Kb[L_blk + 2][k]) % SECP_P
        check(v1 == 0 and v2 == 0, f"256-bit constant-width W={L_blk+1} E_L==E_(L+2)==0")
        cw_results[f"W={L_blk+1}"] = True

    # 1D. Exponential-Bell odd-channel H -> H/2 & S_1 representation-entropy separation
    # Higher odd channels on E_7(F_{15607}) in Weierstrass parameter z (dz = -dx/(2y)):
    # c_3 = -y/3, c_5 = -x*y/5, c_7 = -x^2*y/7 (zero zeta_p!)
    pts10 = [ec_mul(1 << j, G15, p15) for j in range(10)]
    odd_mat = []
    for P in pts10:
        x, y = P
        row = [zeta_p_ologp(P, p15, n15)]
        for k in range(1, 5):
            # leading monomial -x^{k-1} y / (2k+1); exact wp derivatives on E_7 have zero zeta_p!
            row.append((-pow(x, k - 1, p15) * y * pow(2 * k + 1, -1, p15)) % p15)
        odd_mat.append(row)
    rk_odd5 = fp_rank(odd_mat, p15)
    check(rk_odd5 == 5, f"Odd-channel Vandermonde rank == 5/5 (got {rk_odd5})")

    # Representation-entropy of S_1 across exactly 100 valid 4-part decompositions on E_7(F_{15607})
    k_tgt = 7777
    Q_tgt = ec_mul(k_tgt, G15, p15)
    zQ_tgt = zeta_p_ologp(Q_tgt, p15, n15)
    s1_e7_vals = set()
    s1_e7_exact = 0
    s1_trials = 0
    while s1_trials < 100:
        ks = [rng.randrange(1, n15) for _ in range(3)]
        ks.append((k_tgt - sum(ks)) % n15)
        if 0 in ks:
            continue
        Ps4 = [ec_mul(kv, G15, p15) for kv in ks]
        R1, lam1 = ec_add_lam(Ps4[0], Ps4[1], p15)
        if R1 is None:
            continue
        R2, lam2 = ec_add_lam(R1, Ps4[2], p15)
        if R2 is None:
            continue
        R3, lam3 = ec_add_lam(R2, Ps4[3], p15)
        check(R3 == Q_tgt, "4-part decomposition sums to Q_tgt")
        S1_val = sum(zeta_p_ologp(P, p15, n15) for P in Ps4) % p15
        pred = (zQ_tgt - lam1 - lam2 - lam3) % p15
        if S1_val == pred:
            s1_e7_exact += 1
        s1_e7_vals.add(S1_val)
        s1_trials += 1
    check(s1_e7_exact == 100 and len(s1_e7_vals) == 100, f"S_1 representation entropy on E_7: {len(s1_e7_vals)}/100 distinct")

    # 1E. Frobenius-Cauchy (1882) determinant, Z_3-orbifold mu_6 (36x36), Z_2/mu_6 Rank-2 collapse, & Squared-Sylvester
    fc_exh = {}
    for k in (2, 3, 4):
        Ps = [ec_mul(1 << j, G15, p15) for j in range(k)]
        Rs = [ec_mul(1 << (k + j), G15, p15) for j in range(k)]
        sw = [1 if (j % 2 == 0) else -1 for j in range(k)]
        tw = [-1 if (j % 2 == 0) else 1 for j in range(k)]
        Q = None
        for s, P in zip(sw, Ps):
            Q = ec_add(Q, P if s == 1 else ec_neg(P, p15), p15)
        for t, R in zip(tw, Rs):
            Q = ec_add(Q, R if t == 1 else ec_neg(R, p15), p15)
        pre = build_z2_fc(Ps, Rs, Q, p15)
        states = list(itertools.product((-1, 1), repeat=k))
        det_mat = [[mat_det(eval_z2_fc_matrix(pre, sg, tg, p15), p15) for tg in states] for sg in states]
        zeros = sum(1 for row in det_mat for v in row if v == 0)
        rk_det = fp_rank(det_mat, p15)
        # Twin-product collapse: P_R(sg, tg) = det(M(sg, tg)) * det(M(sg, -tg)) -> EXACT RANK 2!
        neg_idx = {tg: states.index(tuple(-x for x in tg)) for tg in states}
        PR_mat = [[(det_mat[i][j] * det_mat[i][neg_idx[states[j]]]) % p15 for j in range(len(states))] for i in range(len(states))]
        rk_PR = fp_rank(PR_mat, p15)
        check(zeros == 1, f"Frobenius-Cauchy k={k} unique zero")
        check(rk_det == (1 << k), f"Frobenius-Cauchy k={k} det(M) full rank {1<<k} (got {rk_det})")
        check(rk_PR == 2, f"Z_2 twin-product k={k} collapses {1<<k} -> 2 (got {rk_PR})")
        # -Q rejection & Z_3 scaling beta^{k mod 3}
        pre_neg = build_z2_fc(Ps, Rs, ec_neg(Q, p15), p15)
        check(mat_det(eval_z2_fc_matrix(pre_neg, sw, tw, p15), p15) != 0, f"FC k={k} rejects -Q")
        d_raw = mat_det(eval_z2_fc_matrix(pre, [1]*k, [1]*k, p15), p15)
        pre_w = build_z2_fc([ec_omega(P, beta15, p15) for P in Ps], [ec_omega(R, beta15, p15) for R in Rs], ec_omega(Q, beta15, p15), p15)
        d_w = mat_det(eval_z2_fc_matrix(pre_w, [1]*k, [1]*k, p15), p15)
        check(d_w == (pow(beta15, k % 3, p15) * d_raw) % p15, f"FC k={k} Z_3 scaling beta^(k mod 3)")
        # Matrix Determinant Lemma 1 == y_Q v^T S^{-1} u and Squared-Sylvester det(A^2 - I) == 0 at witness
        H, u, v, alpha, beta_v, yQ = pre
        S_w = [[((sw[r] * alpha[r] + tw[s] * beta_v[s]) * H[r][s]) % p15 for s in range(k)] for r in range(k)]
        Sinv = mat_inv(S_w, p15)
        Sinv_u = [sum((Sinv[r][c] * u[c]) % p15 for c in range(k)) % p15 for r in range(k)]
        mdl = (yQ * sum((v[r] * Sinv_u[r]) % p15 for r in range(k))) % p15
        check(mdl == 1, f"FC k={k} Matrix Determinant Lemma 1 == y_Q v^T S^-1 u")
        fc_exh[f"k={k}"] = {"dim": 1 << k, "rank_detM": rk_det, "rank_twin_PR": rk_PR, "unique_zeros": zeros}

    # mu_6 6-fold collapse: 36 -> 2 on E_7(F_{15607}) & E_7(F_{p_256}), and 216 -> 2 on E_7(F_{15607})
    def check_mu6_rank2(p_cur, beta_cur, G_cur, k_mu):
        Ps = [ec_mul(1 + 3 * j, G_cur, p_cur) for j in range(k_mu)]
        Rs = [ec_mul(10 + 5 * j, G_cur, p_cur) for j in range(k_mu)]
        Q = ec_add(Ps[0], Rs[0], p_cur)
        for j in range(1, k_mu):
            Q = ec_add(Q, ec_add(Ps[j], Rs[j], p_cur), p_cur)
        st = list(itertools.product(mu6_states, repeat=k_mu))
        n_st = len(st)
        idx_map = {s: i for i, s in enumerate(st)}
        D = [[mat_det(eval_mu6_orbifold_matrix(Ps, Rs, Q, sg, tg, beta_cur, p_cur), p_cur) for tg in st] for sg in st]
        zeros = sum(1 for row in D for v in row if v == 0)
        rk_full = fp_rank(D, p_cur)
        Pi6 = [[0] * n_st for _ in range(n_st)]
        for j, tg in enumerate(st):
            orb_idx = [idx_map[tuple((s0 * z_s, (c0 + z_c) % 3) for (s0, c0) in tg)] for z_s, z_c in mu6_states]
            for i in range(n_st):
                prod = 1
                for oi in orb_idx:
                    prod = (prod * D[i][oi]) % p_cur
                Pi6[i][j] = prod
        rk_pi6 = fp_rank(Pi6, p_cur)
        return n_st, rk_full, rk_pi6, zeros

    n36, rk36_f, rk36_p6, z36_f = check_mu6_rank2(p15, beta15, G15, 2)
    check(rk36_f == 36 and rk36_p6 == 2 and z36_f == 1, f"E_7(F_15607) mu_6 k=2: {rk36_f} -> {rk36_p6}, zeros={z36_f}")
    n36s, rk36s_f, rk36s_p6, z36s_f = check_mu6_rank2(SECP_P, SECP_BETA, SECP_G, 2)
    check(rk36s_f == 36 and rk36s_p6 == 2 and z36s_f == 1, f"E_7(F_p256) mu_6 k=2: {rk36s_f} -> {rk36s_p6}, zeros={z36s_f}")
    # Direct 216 x 216 determinant rank and 6-fold orbit collapse for mu_6, k = 3 over F_{15607}
    Ps3 = [ec_mul(1 + 3 * j, G15, p15) for j in range(3)]
    Rs3 = [ec_mul(11 + 5 * j, G15, p15) for j in range(3)]
    Q3 = ec_add(ec_add(Ps3[0], Ps3[1], p15), ec_add(Ps3[2], ec_add(Rs3[0], ec_add(Rs3[1], Rs3[2], p15), p15), p15), p15)
    st216 = list(itertools.product(mu6_states, repeat=3))
    idx216 = {s: i for i, s in enumerate(st216)}
    xQ3, yQ3 = Q3
    xQ3_2, yQ3_2 = (xQ3 * xQ3) % p15, (yQ3 * yQ3) % p15
    bp15 = [1, beta15, (beta15 * beta15) % p15]
    K3 = [[pow((Ps3[r][1] * Ps3[r][1] - Rs3[s][1] * Rs3[s][1]) % p15, -1, p15) for s in range(3)] for r in range(3)]
    u3d = [pow((yQ3_2 - Ps3[r][1] * Ps3[r][1]) % p15, -1, p15) for r in range(3)]
    v3d = [pow((Rs3[s][1] * Rs3[s][1] - yQ3_2) % p15, -1, p15) for s in range(3)]
    xP_st = [[(bp15[sg[r][1]] * Ps3[r][0]) % p15 for r in range(3)] for sg in st216]
    xR_st = [[(bp15[tg[s][1]] * Rs3[s][0]) % p15 for s in range(3)] for tg in st216]
    u_st = [[((xQ3_2 + xQ3 * xP_st[i][r] + xP_st[i][r] * xP_st[i][r]) * u3d[r]) % p15 for r in range(3)] for i in range(216)]
    v_st = [[((xR_st[j][s] * xR_st[j][s] + xR_st[j][s] * xQ3 + xQ3_2) * v3d[s]) % p15 for s in range(3)] for j in range(216)]
    a_st = [[(st216[i][r][0] * Ps3[r][1] * u_st[i][r]) % p15 for r in range(3)] for i in range(216)]
    b_st = [[(st216[j][s][0] * Rs3[s][1] * v_st[j][s]) % p15 for s in range(3)] for j in range(216)]
    yu_st = [[(yQ3 * u_st[i][r]) % p15 for r in range(3)] for i in range(216)]
    D216 = [[0] * 216 for _ in range(216)]
    z216 = 0
    for i in range(216):
        xp, ai, yui = xP_st[i], a_st[i], yu_st[i]
        xp2 = [(x * x) % p15 for x in xp]
        for j in range(216):
            xr, bj, vj = xR_st[j], b_st[j], v_st[j]
            m00 = ((ai[0] + bj[0]) * (xp2[0] + xp[0] * xr[0] + xr[0] * xr[0]) * K3[0][0] - yui[0] * vj[0]) % p15
            m01 = ((ai[0] + bj[1]) * (xp2[0] + xp[0] * xr[1] + xr[1] * xr[1]) * K3[0][1] - yui[0] * vj[1]) % p15
            m02 = ((ai[0] + bj[2]) * (xp2[0] + xp[0] * xr[2] + xr[2] * xr[2]) * K3[0][2] - yui[0] * vj[2]) % p15
            m10 = ((ai[1] + bj[0]) * (xp2[1] + xp[1] * xr[0] + xr[0] * xr[0]) * K3[1][0] - yui[1] * vj[0]) % p15
            m11 = ((ai[1] + bj[1]) * (xp2[1] + xp[1] * xr[1] + xr[1] * xr[1]) * K3[1][1] - yui[1] * vj[1]) % p15
            m12 = ((ai[1] + bj[2]) * (xp2[1] + xp[1] * xr[2] + xr[2] * xr[2]) * K3[1][2] - yui[1] * vj[2]) % p15
            m20 = ((ai[2] + bj[0]) * (xp2[2] + xp[2] * xr[0] + xr[0] * xr[0]) * K3[2][0] - yui[2] * vj[0]) % p15
            m21 = ((ai[2] + bj[1]) * (xp2[2] + xp[2] * xr[1] + xr[1] * xr[1]) * K3[2][1] - yui[2] * vj[1]) % p15
            m22 = ((ai[2] + bj[2]) * (xp2[2] + xp[2] * xr[2] + xr[2] * xr[2]) * K3[2][2] - yui[2] * vj[2]) % p15
            val_d = (m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) + m02 * (m10 * m21 - m11 * m20)) % p15
            D216[i][j] = val_d
            if val_d == 0:
                z216 += 1
    rk216_full = fp_rank(D216, p15)
    Pi6_216 = [[0] * 216 for _ in range(216)]
    for j, tg in enumerate(st216):
        o_idx = [idx216[tuple((s0 * zs, (c0 + zc) % 3) for (s0, c0) in tg)] for zs, zc in mu6_states]
        for i in range(216):
            pr = 1
            for oi in o_idx:
                pr = (pr * D216[i][oi]) % p15
            Pi6_216[i][j] = pr
    rk216_pi6 = fp_rank(Pi6_216, p15)
    check(rk216_full == 216 and rk216_pi6 == 2 and z216 == 1, f"E_7(F_15607) mu_6 k=3 216x216: {rk216_full} -> {rk216_pi6}, zeros={z216}")

    # LIVE 256-bit E_7(F_{p_256}) 70x70 Z_2 FC + 36x36 mu_6 GLV FC + 65x65 mu_6 GLV FC
    pre70 = build_z2_fc(secp_pows[:70], secp_pows[70:140], Q_H140, SECP_P)
    M70 = eval_z2_fc_matrix(pre70, sig140[:70], sig140[70:140], SECP_P)
    check(mat_det(M70, SECP_P) == 0, "E_7(F_p256) 70x70 Frobenius-Cauchy det == 0 at witness")
    pre70_neg = build_z2_fc(secp_pows[:70], secp_pows[70:140], ec_neg(Q_H140, SECP_P), SECP_P)
    check(mat_det(eval_z2_fc_matrix(pre70_neg, sig140[:70], sig140[70:140], SECP_P), SECP_P) != 0, "70x70 FC rejects -Q")
    # 36x36 mu_6 GLV orbifold FC on 2D GLV scalar (a, b) of 70 bits each (L = 72 mu_6 digits)
    a70 = (1 << 69) + 257
    b70 = (1 << 69) - 641
    d72 = zero_free_base2_mu6(a70, b70, 72)
    Q_glv140 = ec_mul((a70 + b70 * SECP_LAM) % SECP_N, SECP_G, SECP_P)
    M36_orb = eval_mu6_orbifold_matrix(secp_pows[:36], secp_pows[36:72], Q_glv140, d72[:36], d72[36:72], SECP_BETA, SECP_P)
    check(mat_det(M36_orb, SECP_P) == 0, "E_7(F_p256) 36x36 Z_3-orbifold mu_6 FC det == 0")
    check(mat_det(eval_mu6_orbifold_matrix(secp_pows[:36], secp_pows[36:72], ec_neg(Q_glv140, SECP_P), d72[:36], d72[36:72], SECP_BETA, SECP_P), SECP_P) != 0, "36x36 orbifold FC rejects -Q")
    # 65x65 mu_6 GLV orbifold FC on full 256-bit canonical scalar K_CANON_256
    a256, b256 = glv_decompose_secp(K_CANON_256)
    shift_odd = 0 if ((a256 & 1) or (b256 & 1)) else 1
    d130 = zero_free_base2_mu6(a256 + shift_odd, b256, 130)
    Q256_s = ec_add(Q256, SECP_G, SECP_P) if shift_odd else Q256
    M65_orb = eval_mu6_orbifold_matrix(secp_pows[:65], secp_pows[65:130], Q256_s, d130[:65], d130[65:130], SECP_BETA, SECP_P)
    check(mat_det(M65_orb, SECP_P) == 0, "E_7(F_p256) 65x65 full 256-bit Z_3-orbifold mu_6 FC det == 0")

    return {
        "f15607_roabp_ranks": f15_ranks,
        "secp256k1_roabp_ranks": secp_m_ranks,
        "secp256k1_H140_width141": {"e140_zero": True, "bilin_matches": bilin_matches, "nonwit_rej": nonwit_rej},
        "mu6_scaling_6_of_6": mu6_scale_ok == 6,
        "mu6_L4_rank": rk36_mu6,
        "mu6_L54_width55_exact": True,
        "constant_width_256bit": cw_results,
        "odd_channel_rank": rk_odd5,
        "s1_entropy_distinct_of_100": len(s1_e7_vals),
        "frobenius_cauchy_z2_collapse": fc_exh,
        "frobenius_cauchy_mu6_collapse": {
            "f15607_k2": {"rank_transition": f"{rk36_f} -> {rk36_p6}", "unique_zeros": z36_f},
            "secp256k1_k2": {"rank_transition": f"{rk36s_f} -> {rk36s_p6}", "unique_zeros": z36s_f},
            "f15607_k3": {"rank_transition": f"{rk216_full} -> {rk216_pi6}", "unique_zeros": z216},
        },
        "secp256k1_fc_dims_verified": ["70x70_Z2", "36x36_mu6_H140", "65x65_mu6_256bit"],
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


# ==============================================================================
# Suite 2: Universal Grassmannian-Division Folding Gr(2,4/5/6), Pole-Lock, & 12M-1
# ==============================================================================

def antisym_vandermonde_ker_dim(pairs, d, p):
    """Build antisymmetric Vandermonde-Plucker matrix W_d for pairs (a, b) with cols 0 <= r < s <= d."""
    cols = [(r, s) for r in range(d + 1) for s in range(r + 1, d + 1)]
    rows = []
    for a, b in pairs:
        ap = [1]
        bp = [1]
        for _ in range(d):
            ap.append((ap[-1] * a) % p)
            bp.append((bp[-1] * b) % p)
        rows.append([(ap[r] * bp[s] - ap[s] * bp[r]) % p for (r, s) in cols])
    rk = fp_rank(rows, p)
    return len(cols) - rk, fp_nullspace(rows, p, len(cols))[0]


def pf4_from_vec(lam, p):
    # lam ordered as (0,1), (0,2), (0,3), (1,2), (1,3), (2,3)
    return (lam[0] * lam[5] - lam[1] * lam[4] + lam[2] * lam[3]) % p


def gr25_W_matrix(x, b, p):
    u = pow(x, 3, p)
    t1 = (2 * b - u) % p
    t2 = (u + 4 * b) % p
    return [
        [(8 * b * t1) % p, (-12 * b * x * x) % p, (-2 * x * t2) % p],
        [(-12 * b * x * x) % p, (x * t2) % p, (2 * t1) % p],
        [(-2 * x * t2) % p, (2 * t1) % p, (6 * x * x) % p],
    ]


def run_suite2():
    t0 = time.perf_counter()
    rng = random.Random(3502)
    p15, n15 = 15607, 15373
    G15 = find_gen_e7(p15, n15)
    Q_c140 = ec_mul(K_CANON_140, SECP_G, SECP_P)

    # 2A. Triangular kernel dimensions [0, 1, 3, 6, 10] vs [0,0,0,0,0] arbitrary vs [1,3,6,10,15] additive
    chain15 = [ec_mul(j, G15, p15) for j in range(1, 61)]
    mir15 = [(chain15[i][0], chain15[59 - i][0]) for i in range(30)]
    arb15 = [(ec_mul(rng.randrange(1, n15), G15, p15)[0], ec_mul(rng.randrange(1, n15), G15, p15)[0]) for _ in range(30)]
    add_mir = [(i, 61 - i) for i in range(1, 31)]
    dims_dyn15 = [antisym_vandermonde_ker_dim(mir15, d, p15)[0] for d in range(2, 7)]
    dims_arb15 = [antisym_vandermonde_ker_dim(arb15, d, p15)[0] for d in range(2, 7)]
    dims_add = [antisym_vandermonde_ker_dim(add_mir, d, p15)[0] for d in range(2, 7)]
    check(dims_dyn15 == [0, 1, 3, 6, 10], f"E_7(F_15607) I_dyn Gr(2,d+1) ker dims == [0,1,3,6,10] (got {dims_dyn15})")
    check(dims_arb15 == [0, 0, 0, 0, 0], f"E_7(F_15607) I_arb Gr(2,d+1) ker dims == [0,0,0,0,0] (got {dims_arb15})")
    check(dims_add == [1, 3, 6, 10, 15], f"Additive control ker dims == [1,3,6,10,15] (got {dims_add})")

    # 2B. Universal Gr(2,4) Pf(A_M) = -psi_3(x_M; b) & Gr(2,5) det(W) = -4 Phi_4^2 across general b
    for b_val in (1, 3, 7, 11):
        for xM in (5, 19, 103):
            lam = [(-4 * b_val * xM) % p15, (-4 * b_val) % p15, (xM * xM) % p15, (-3 * xM * xM) % p15, (-2 * xM) % p15, 1]
            psi3 = (3 * xM * (pow(xM, 3, p15) + 4 * b_val)) % p15
            check(pf4_from_vec(lam, p15) == (-psi3) % p15, f"Gr(2,4) Pf == -psi_3 for b={b_val}, x={xM}")
            W = gr25_W_matrix(xM, b_val, p15)
            u = pow(xM, 3, p15)
            phi4 = (u * u + 20 * b_val * u - 8 * b_val * b_val) % p15
            check(mat_det(W, p15) == (-4 * phi4 * phi4) % p15, f"Gr(2,5) det(W) == -4 Phi_4^2 for b={b_val}, x={xM}")
            # Verify all six independent 2x2 minors of symmetric W(x; b)
            m1 = (W[1][1] * W[2][2] - W[1][2] * W[1][2]) % p15
            m2 = (W[0][0] * W[1][1] - W[0][1] * W[0][1]) % p15
            m3 = (W[0][0] * W[2][2] - W[0][2] * W[0][2]) % p15
            m4 = (W[0][1] * W[2][2] - W[0][2] * W[1][2]) % p15
            m5 = (W[0][1] * W[1][2] - W[1][1] * W[0][2]) % p15
            m6 = (W[0][0] * W[1][2] - W[0][1] * W[0][2]) % p15
            check(
                m1 == (2 * phi4) % p15
                and m2 == (-8 * b_val * xM * phi4) % p15
                and m3 == (-4 * xM * xM * phi4) % p15
                and m4 == (-4 * xM * phi4) % p15
                and m5 == (2 * xM * xM * phi4) % p15
                and m6 == (-8 * b_val * phi4) % p15,
                f"Gr(2,5) all six 2x2 minors proportional to Phi_4 for b={b_val}, x={xM}",
            )

    # Smooth 3-torsion extraction on E_7(F_{271}) (n = 243)
    p271 = 271
    check(count_e7_order(p271) == 243, "E_7(F_271) order == 243")
    # Find 3-torsion point M_3 with psi_3(x) = 3x(x^3+28) == 0 mod 271
    xM3 = next(x for x in range(1, p271) if (x * x * x + 28) % p271 == 0 and tonelli_shanks((x * x * x + 7) % p271, p271) is not None)
    yM3 = tonelli_shanks((xM3 ** 3 + 7) % p271, p271)
    M3 = (xM3, yM3)
    check(ec_mul(3, M3, p271) is None, "M3 is exact 3-torsion on E_7(F_271)")
    lam3 = [(-28 * xM3) % p271, (-28) % p271, (xM3 * xM3) % p271, (-3 * xM3 * xM3) % p271, (-2 * xM3) % p271, 1]
    check(pf4_from_vec(lam3, p271) == 0, "Gr(2,4) Pf(A_{M3}) == 0 on E_7(F_271)")
    A3 = [[0, lam3[0], lam3[1], lam3[2]], [-lam3[0], 0, lam3[3], lam3[4]], [-lam3[1], -lam3[3], 0, lam3[5]], [-lam3[2], -lam3[4], -lam3[5], 0]]
    check(fp_rank(A3, p271) == 2, "rank(A_{M3}) == 2/4 on E_7(F_271)")
    # Extract g_3 = P_3 / Q_3 from the 2-dimensional row space of the rank-2 skew matrix A3:
    # writing A3 = p q^T - q p^T, any two independent rows span (p, q) and give g_3(x(P)) = g_3(x(P + M_3)).
    P3_c = [v % p271 for v in A3[0]]
    Q3_c = [v % p271 for v in A3[1]]
    fold3_hits = 0
    fold3_tot = 0
    for x in range(p271):
        y = tonelli_shanks((x ** 3 + 7) % p271, p271)
        if y is None:
            continue
        for sg in (-1, 1) if y != 0 else (1,):
            P = (x, (sg * y) % p271)
            PM = ec_add(P, M3, p271)
            if PM is None:
                continue
            d1, d2 = poly_eval(Q3_c, P[0], p271), poly_eval(Q3_c, PM[0], p271)
            if d1 != 0 and d2 != 0:
                fold3_tot += 1
                if (poly_eval(P3_c, P[0], p271) * d2 - poly_eval(P3_c, PM[0], p271) * d1) % p271 == 0:
                    fold3_hits += 1
    check(fold3_hits == fold3_tot and fold3_tot >= 230, f"Gr(2,4) extracted 3-isogeny folds {fold3_hits}/{fold3_tot} points on E_7(F_271)")

    # Smooth 4-torsion extraction on E_7(F_{1777})
    p1777 = 1777
    xM4 = next(x for x in range(1, p1777) if (pow(x, 6, p1777) + 140 * pow(x, 3, p1777) - 392) % p1777 == 0 and tonelli_shanks((pow(x, 3, p1777) + 7) % p1777, p1777) is not None)
    yM4 = tonelli_shanks((pow(xM4, 3, p1777) + 7) % p1777, p1777)
    M4 = (xM4, yM4)
    check(ec_mul(4, M4, p1777) is None and ec_mul(2, M4, p1777) is not None, "M4 exact 4-torsion on E_7(F_1777)")
    W4 = gr25_W_matrix(xM4, 7, p1777)
    check(fp_rank(W4, p1777) == 1 and mat_det(W4, p1777) == 0, "Gr(2,5) Veronese matrix rank == 1 at 4-torsion")
    # Closed-form rank-1 eigenvector v = (-x(x^3+28), 14 - x^3, 3x^2)
    u4 = pow(xM4, 3, p1777)
    v4 = [(-xM4 * (u4 + 28)) % p1777, (14 - u4) % p1777, (3 * xM4 * xM4) % p1777]
    # Verify 2 v v^T == 3 x^2 W mod p1777!
    s4 = (3 * xM4 * xM4) % p1777
    check(all((2 * v4[i] * v4[j] - s4 * W4[i][j]) % p1777 == 0 for i in range(3) for j in range(3)), "2 v v^T == 3 x^2 W on Phi_4 = 0")
    # Prime-order obstruction on E_7(F_{15607}) & E_7(F_{p_256})
    check(fp_rank(gr25_W_matrix(ec_mul(61, G15, p15)[0], 7, p15), p15) == 3, "Gr(2,5) W full rank 3/3 on E_7(F_15607)")
    check(fp_rank(gr25_W_matrix(Q_c140[0], 7, SECP_P), SECP_P) == 3, "Gr(2,5) W full rank 3/3 on E_7(F_p256)")

    # Smooth 5-torsion Velu isogeny on E_7(F_{1381}) (n = 1425 = 5^2 * 57)
    p1381 = 1381
    check(count_e7_order(p1381) == 1425, "E_7(F_1381) order == 1425")
    def psi5_e7(x, p, b=7):
        u = pow(x, 3, p)
        return (5 * pow(u, 4, p) + 380 * b * pow(u, 3, p) - 240 * b * b * u * u - 1600 * (b ** 3) * u - 256 * (b ** 4)) % p
    xM5 = next(x for x in range(1, p1381) if psi5_e7(x, p1381) == 0 and tonelli_shanks((pow(x, 3, p1381) + 7) % p1381, p1381) is not None)
    yM5 = tonelli_shanks((pow(xM5, 3, p1381) + 7) % p1381, p1381)
    M5 = (xM5, yM5)
    check(ec_mul(5, M5, p1381) is None, "M5 exact 5-torsion on E_7(F_1381)")
    # Velu 5-isogeny x-coordinate phi_5(x) = x + sum_{T in {M5, 2M5}} (g_T/(x - x_T) + u_T/(x - x_T)^2)
    M5_2 = ec_add(M5, M5, p1381)
    x1, y1 = M5
    x2, y2 = M5_2
    # On y^2 = x^3 + 7, t_Q = 6 x_Q^2, u_Q = 4 y_Q^2 = 4(x_Q^3 + 7)
    def eval_velu5(x):
        d1 = pow((x - x1) % p1381, -1, p1381)
        d2 = pow((x - x2) % p1381, -1, p1381)
        t1, u1 = (6 * x1 * x1) % p1381, (4 * y1 * y1) % p1381
        t2, u2 = (6 * x2 * x2) % p1381, (4 * y2 * y2) % p1381
        return (x + t1 * d1 + u1 * d1 * d1 + t2 * d2 + u2 * d2 * d2) % p1381
    velu_hits = 0
    velu_tot = 0
    for x in range(1, 200):
        y = tonelli_shanks((pow(x, 3, p1381) + 7) % p1381, p1381)
        if y is None or x in (x1, x2):
            continue
        P = (x, y)
        PM = ec_add(P, M5, p1381)
        if PM is None or PM[0] in (x1, x2):
            continue
        velu_tot += 1
        if eval_velu5(P[0]) == eval_velu5(PM[0]):
            velu_hits += 1
    check(velu_hits == velu_tot and velu_tot >= 60, f"Gr(2,6) 5-isogeny Velu folding {velu_hits}/{velu_tot} on E_7(F_1381)")
    check(psi5_e7(Q_c140[0], SECP_P) != 0, "psi_5(x(Q_c140)) != 0 on E_7(F_p256)")

    # 2C. All-degree fixed-point pole-lock phase transition m_lock(d) = 2d - 1 (d = 2..6) on F_{15607} & F_{p_256}
    pole_locks = {}
    for label, p_cur, G_cur, M_cur in [("F_15607", p15, G15, ec_mul(61, G15, p15)), ("F_p256", SECP_P, SECP_G, Q_c140)]:
        # Pairs (x(P_j), x(M - P_j)) for P_j = [j]G
        pts_pair = []
        P_run = G_cur
        for _ in range(16):
            Q_run = ec_add(M_cur, ec_neg(P_run, p_cur), p_cur)
            pts_pair.append((P_run[0], Q_run[0]))
            P_run = ec_add(P_run, G_cur, p_cur)
        locks = {}
        for d in range(2, 7):
            dims_m = []
            for m_cnt in range(1, 14):
                dim_k, _ = antisym_vandermonde_ker_dim(pts_pair[:m_cnt], d, p_cur)
                dims_m.append(dim_k)
            target_dim = (d - 1) * (d - 2) // 2
            m_obs = next(idx + 1 for idx, val in enumerate(dims_m) if val == target_dim)
            check(m_obs == 2 * d - 1, f"{label} pole-lock d={d}: m_lock == {2*d-1} (got {m_obs})")
            check(all(val == target_dim for val in dims_m[m_obs - 1:]), f"{label} pole-lock d={d} stays locked at {target_dim}")
            locks[f"d={d}"] = {"m_lock": m_obs, "locked_dim": target_dim}
        pole_locks[label] = locks

    # 2D. Z_3-orbifold shift-kernel rank 12M - 1 = [11, 23] and y-symmetrized 6M + 1 = [7, 13]
    orb_ranks = {}
    for label, p_cur, G_cur in [("F_15607", p15, G15), ("F_p256", SECP_P, SECP_G)]:
        pts_P = [ec_mul(j, G_cur, p_cur) for j in range(1, 30)]
        pts_S = [ec_mul(50 + j, G_cur, p_cur) for j in range(1, 30)]
        cleared_rks, ysym_rks = [], []
        for M_ord in (1, 2):
            u_roots = [pow(ec_mul(100 + r, G_cur, p_cur)[0], 3, p_cur) for r in range(M_ord)]
            U_poly = poly_from_roots(u_roots, p_cur)
            K_clr = []
            K_sym = []
            for P in pts_P:
                row_c, row_s = [], []
                for S in pts_S:
                    PS = ec_add(P, S, p_cur)
                    PmS = ec_add(P, ec_neg(S, p_cur), p_cur)
                    den1 = pow((P[0] - S[0]) % p_cur, 6 * M_ord, p_cur)
                    v1 = (den1 * poly_eval(U_poly, pow(PS[0], 3, p_cur), p_cur)) % p_cur
                    v2 = (den1 * poly_eval(U_poly, pow(PmS[0], 3, p_cur), p_cur)) % p_cur
                    row_c.append(v1)
                    row_s.append((v1 + v2) % p_cur)
                K_clr.append(row_c)
                K_sym.append(row_s)
            rc = fp_rank(K_clr, p_cur)
            rs = fp_rank(K_sym, p_cur)
            check(rc == 12 * M_ord - 1, f"{label} Z_3 orbifold shift-kernel M={M_ord}: rank == {12*M_ord-1} (got {rc})")
            check(rs == 6 * M_ord + 1, f"{label} Z_3 orbifold y-sym M={M_ord}: rank == {6*M_ord+1} (got {rs})")
            cleared_rks.append(rc)
            ysym_rks.append(rs)
        orb_ranks[label] = {"cleared_12M_minus_1": cleared_rks, "y_sym_6M_plus_1": ysym_rks}

    return {
        "gr2_dplus1_ker_dims": {"I_dyn": dims_dyn15, "I_arb": dims_arb15, "CTRL_ADD": dims_add},
        "gr24_3tors_F271_fold_hits": f"{fold3_hits}/{fold3_tot}",
        "gr25_4tors_F1777_xM4": xM4,
        "gr26_5tors_F1381_fold_hits": f"{velu_hits}/{velu_tot}",
        "pole_lock_2d_minus_1": pole_locks,
        "z3_orbifold_shift_kernel": orb_ranks,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


# ==============================================================================
# Suite 3: C(2k,k) -> 2k^2 Plucker Collapse (P^5/P^7/P^9), Hodge-Radical,
#          Chained Target-Coupled Fibers, P^4 Pencil Solver, & Cayley-Salmon A_1
# ==============================================================================

def phi_2k(P, k, p):
    x, y = P
    out = [1]
    xp_prev, xp = 1, x % p
    for _ in range(1, k):
        out.append(xp)
        out.append((xp_prev * y) % p)
        xp_prev, xp = xp, (xp * x) % p
    out.append(xp)
    return out


def phi5(P, p):
    x, y = P
    return [1, x % p, y % p, (x * x) % p, (x * y) % p]


def build_wedge_tables(n, k):
    levels = []
    for r in range(1, k + 1):
        combs = list(itertools.combinations(range(n), r))
        levels.append((combs, {c: i for i, c in enumerate(combs)}))
    transitions = []
    for r in range(2, k + 1):
        combs_r, _ = levels[r - 1]
        _, idx_prev = levels[r - 2]
        trans_r = []
        for S in combs_r:
            terms = []
            for pos in range(r):
                elem = S[pos]
                sub = S[:pos] + S[pos + 1:]
                sgn = 1 if ((r - 1 - pos) % 2 == 0) else -1
                terms.append((sgn, idx_prev[sub], elem))
            trans_r.append(terms)
        transitions.append(trans_r)
    combs_k, idx_k = levels[k - 1]
    all_set = set(range(n))
    hodge_pairs = []
    if n != 2 * k:
        return combs_k, transitions, hodge_pairs
    for i, S in enumerate(combs_k):
        comp = tuple(sorted(all_set - set(S)))
        j = idx_k[comp]
        perm = S + comp
        inv = sum(1 for a in range(n) for b in range(a + 1, n) if perm[a] > perm[b])
        hodge_pairs.append((i, j, 1 if (inv % 2 == 0) else -1))
    return combs_k, transitions, hodge_pairs


def wedge_vecs(vecs, transitions, p):
    cur = [c % p for c in vecs[0]]
    for step, trans_r in enumerate(transitions):
        v = vecs[step + 1]
        nxt = []
        for terms in trans_r:
            acc = 0
            for sgn, pidx, elem in terms:
                acc += cur[pidx] * v[elem] if sgn == 1 else -cur[pidx] * v[elem]
            nxt.append(acc % p)
        cur = nxt
    return cur


def hodge_inner(w1, w2, hodge_pairs, p):
    acc = 0
    for i, j, sgn in hodge_pairs:
        acc += w1[i] * w2[j] if sgn == 1 else -w1[i] * w2[j]
    return acc % p


def run_suite3():
    t0 = time.perf_counter()
    p = SECP_P
    rng = random.Random(3503)
    Q_c = ec_mul(K_CANON_140, SECP_G, p)
    Q_c_shift = ec_add(Q_c, SECP_G, p)

    # Precompute chain [1..250]G
    chain = [None]
    cur = None
    for _ in range(260):
        cur = ec_add(cur, SECP_G, p)
        chain.append(cur)

    # 3A. P^5 (k=3, dim 6 -> Lambda^3 dim 20): 9-quadric ideal & 20 -> 18, 20 -> 4, 20 -> 10
    def check_p5_9quads(P):
        z0, z1, z2, z3, z4, z5 = phi_2k(P, 3, p)
        qs = [
            (z0 * z3 - z1 * z1) % p,
            (z0 * z4 - z1 * z2) % p,
            (z0 * z5 - z1 * z3) % p,
            (z1 * z4 - z2 * z3) % p,
            (z1 * z5 - z3 * z3) % p,
            (z2 * z5 - z3 * z4) % p,
            (z2 * z2 - z0 * z5 - 7 * z0 * z0) % p,
            (z2 * z4 - z1 * z5 - 7 * z0 * z1) % p,
            (z4 * z4 - z3 * z5 - 7 * z0 * z3) % p,
        ]
        return all(q == 0 for q in qs)
    q9_ok = sum(1 for j in range(1, 201) if check_p5_9quads(chain[j]))
    check(q9_ok == 200, "P^5 9-quadric ideal vanishes on 200/200 points of E_7(F_p256)")

    combs6, trans6, hodge6 = build_wedge_tables(6, 3)
    def w_p5(pts3):
        return wedge_vecs([phi_2k(P, 3, p) for P in pts3], trans6, p)
    rk_p5_ap = fp_rank([w_p5([chain[j], chain[j + 1], chain[j + 2]]) for j in range(1, 25)], p)
    rk_p5_om = fp_rank([w_p5([chain[j], ec_omega(chain[j], SECP_BETA, p), ec_omega(ec_omega(chain[j], SECP_BETA, p), SECP_BETA, p)]) for j in range(1, 15)], p)
    rk_p5_fsum = fp_rank([w_p5([chain[j], chain[j + 30], ec_add(Q_c, ec_neg(ec_add(chain[j], chain[j + 30], p), p), p)]) for j in range(1, 20)], p)
    rk_p5_gen = fp_rank([w_p5([chain[rng.randrange(1, 80)], chain[rng.randrange(81, 160)], chain[rng.randrange(161, 240)]]) for _ in range(30)], p)
    check(rk_p5_ap == 18 and rk_p5_om == 4 and rk_p5_fsum == 10 and rk_p5_gen == 20, f"P^5 Plucker ranks: AP={rk_p5_ap}, om={rk_p5_om}, fsum={rk_p5_fsum}, gen={rk_p5_gen}")

    # 3B. P^7 (k=4, dim 8 -> Lambda^4 dim 70): 70 -> 32, Z_3-graded 70 -> 45 -> 36, Chained 70 -> 35 -> 9, 16x16 Rank-2 pencil
    combs8, trans8, hodge8 = build_wedge_tables(8, 4)
    def w_p7(pts4):
        return wedge_vecs([phi_2k(P, 4, p) for P in pts4], trans8, p)
    rk_p7_ap = fp_rank([w_p7([chain[j], chain[j + 1], chain[j + 2], chain[j + 3]]) for j in range(1, 42)], p)
    check(rk_p7_ap == 32, f"P^7 AP Plucker rank == 32 (got {rk_p7_ap})")

    # Z_3-pair W_45 -> exterior-pairing Gram rank 36 + 9-dim radical R_9 + complete multidegree table
    w45_samples = []
    for _ in range(70):
        P1, P2 = chain[rng.randrange(1, 90)], chain[rng.randrange(91, 185)]
        w45_samples.append(w_p7([P1, ec_omega(P1, SECP_BETA, p), P2, ec_omega(P2, SECP_BETA, p)]))
    rk_w45, B45 = fp_rank_and_basis_rows(w45_samples, 70, p)
    check(rk_w45 == 45, f"P^7 Z_3-pair W_45 rank == 45 (got {rk_w45})")
    G45 = [[hodge_inner(B45[i], B45[j], hodge8, p) for j in range(45)] for i in range(45)]
    rad_c, rk_g45, piv_core = fp_nullspace(G45, p, 45)
    check(rk_g45 == 36 and len(rad_c) == 9, f"P^7 exterior-Gram G_45 rank == 36, radical == 9 (got {rk_g45}, {len(rad_c)})")
    # Multidegree block anatomy on E_0={0,2,5}, E_1={1,4,7}, E_2={3,6}
    eig8 = [0, 1, 0, 2, 1, 0, 2, 1]
    blocks8 = {}
    for idx, S in enumerate(combs8):
        md = (sum(1 for e in S if eig8[e] == 0), sum(1 for e in S if eig8[e] == 1), sum(1 for e in S if eig8[e] == 2))
        blocks8.setdefault(md, []).append(idx)
    R9_amb = [[sum(cv[i] * B45[i][col] for i in range(45)) % p for col in range(70)] for cv in rad_c]
    p7_md_table = {}
    for md in sorted(blocks8.keys()):
        cols = blocks8[md]
        p7_md_table[str(md)] = {
            "amb": len(cols),
            "W45": fp_rank([[row[c] for c in cols] for row in B45], p),
            "R9": fp_rank([[row[c] for c in cols] for row in R9_amb], p),
        }
    expected_md_table = {
        "(0, 2, 2)": {"amb": 3, "W45": 3, "R9": 3},
        "(0, 3, 1)": {"amb": 2, "W45": 0, "R9": 0},
        "(1, 1, 2)": {"amb": 9, "W45": 9, "R9": 3},
        "(1, 2, 1)": {"amb": 18, "W45": 12, "R9": 0},
        "(1, 3, 0)": {"amb": 3, "W45": 0, "R9": 0},
        "(2, 0, 2)": {"amb": 3, "W45": 3, "R9": 3},
        "(2, 1, 1)": {"amb": 18, "W45": 12, "R9": 0},
        "(2, 2, 0)": {"amb": 9, "W45": 6, "R9": 0},
        "(3, 0, 1)": {"amb": 2, "W45": 0, "R9": 0},
        "(3, 1, 0)": {"amb": 3, "W45": 0, "R9": 0},
    }
    check(len(p7_md_table) == 10, f"P^7 multidegree table has 10 blocks (got {len(p7_md_table)})")
    for md_key, exp_vals in expected_md_table.items():
        check(p7_md_table.get(md_key) == exp_vals, f"Table 4 block {md_key}: got {p7_md_table.get(md_key)}, expected {exp_vals}")

    # Non-degenerate 36-dim core 4-way detector
    B36 = [B45[i] for i in piv_core]
    G36_inv = mat_inv([[G45[i][j] for j in piv_core] for i in piv_core], p)
    def q36_eval(wL, wR):
        qL = [hodge_inner(B36[a], wL, hodge8, p) for a in range(36)]
        qR = [hodge_inner(B36[a], wR, hodge8, p) for a in range(36)]
        tmp = [sum((G36_inv[a][b] * qR[b]) % p for b in range(36)) % p for a in range(36)]
        return sum((qL[a] * tmp[a]) % p for a in range(36)) % p
    z36_ok = nz36_ok = 0
    for tr in range(6):
        P1, P2, P3 = chain[3 + 4 * tr], chain[40 + 5 * tr], Q_c
        P4 = ec_neg(ec_add(ec_add(P1, P2, p), P3, p), p)
        wL = w_p7([P1, ec_omega(P1, SECP_BETA, p), P2, ec_omega(P2, SECP_BETA, p)])
        wR = w_p7([P3, ec_omega(P3, SECP_BETA, p), P4, ec_omega(P4, SECP_BETA, p)])
        if q36_eval(wL, wR) == 0:
            z36_ok += 1
        P4_bad = ec_add(P4, SECP_G, p)
        wR_bad = w_p7([P3, ec_omega(P3, SECP_BETA, p), P4_bad, ec_omega(P4_bad, SECP_BETA, p)])
        if q36_eval(wL, wR_bad) != 0:
            nz36_ok += 1
    check(z36_ok == 6 and nz36_ok == 6, "P^7 36-dim quotient Hodge-Gram detects 6/6 zero-sums and rejects 6/6 non-zeros")

    # Chained target-coupled fibers in P^7: 70 -> 35 -> 9 (disjoint V_9(Q) + V_9(Q+G) dim 18)
    Q2 = ec_add(Q_c, Q_c, p)
    rows_fsum7 = []
    for _ in range(48):
        P1, P2, P3 = chain[rng.randrange(1, 80)], chain[rng.randrange(81, 160)], chain[rng.randrange(161, 240)]
        P4 = ec_add(Q2, ec_neg(ec_add(ec_add(P1, P2, p), P3, p), p), p)
        rows_fsum7.append(w_p7([P1, P2, P3, P4]))
    rk_fsum7 = fp_rank(rows_fsum7, p)
    rows_v9_a = [w_p7([chain[j], chain[j + 1], ec_add(Q_c, ec_neg(chain[j], p), p), ec_add(Q_c, ec_neg(chain[j + 1], p), p)]) for j in range(1, 20)]
    rows_v9_b = [w_p7([chain[j], chain[j + 1], ec_add(Q_c_shift, ec_neg(chain[j], p), p), ec_add(Q_c_shift, ec_neg(chain[j + 1], p), p)]) for j in range(1, 20)]
    rk_v9_a = fp_rank(rows_v9_a, p)
    rk_v9_sum = fp_rank(rows_v9_a + rows_v9_b, p)
    check(rk_fsum7 == 35 and rk_v9_a == 9 and rk_v9_sum == 18, f"P^7 chained fibers: fsum={rk_fsum7}, V_9={rk_v9_a}, V_9(Q)+V_9(Q+G)={rk_v9_sum}")

    # 16 x 16 Bilinear Detection Pencil in Lambda^2(F_p^8) (28 -> 16, Kronecker 32/256, 224 annihilators, sample ranks 2)
    combs82 = list(itertools.combinations(range(8), 2))
    def pl_82(P1, P2):
        v1, v2 = phi_2k(P1, 4, p), phi_2k(P2, 4, p)
        return [(v1[i] * v2[j] - v1[j] * v2[i]) % p for (i, j) in combs82]
    rowsA = [pl_82(chain[j], chain[j + 1]) for j in range(1, 25)]
    rowsB = [pl_82(ec_add(Q_c, ec_neg(chain[j], p), p), ec_add(Q_c, ec_neg(chain[j + 1], p), p)) for j in range(1, 25)]
    rkA, pivsA, _ = fp_rref(rowsA, p, 28)
    rkB, pivsB, _ = fp_rref(rowsB, p, 28)
    check(rkA == 16 and rkB == 16, f"Lambda^2(F_p^8) step-chain collapse 28 -> {rkA}, {rkB}")
    kron_rows = []
    for j in range(1, 42):
        a28 = pl_82(chain[j], chain[j + 1])
        b28 = pl_82(ec_add(Q_c, ec_neg(chain[j], p), p), ec_add(Q_c, ec_neg(chain[j + 1], p), p))
        a16 = [a28[c] for c in pivsA]
        b16 = [b28[c] for c in pivsB]
        kron_rows.append([(a16[r] * b16[c]) % p for r in range(16) for c in range(16)])
    null_k, rk_k, _ = fp_nullspace(kron_rows, p, 256, max_vecs=5)
    check(rk_k == 32 and (256 - rk_k) == 224, f"16x16 Kronecker rank == 32 (224 annihilators), got {rk_k}")
    form_rks = [fp_rank([[nf[16 * r + c] for c in range(16)] for r in range(16)], p) for nf in null_k]
    check(form_rks == [2, 2, 2, 2, 2], f"Sampled 16x16 bilinear annihilator ranks == [2,2,2,2,2] (got {form_rks})")

    # 3C. P^9 (k=5, dim 10 -> Lambda^5 dim 252): 252 -> 50, 252 -> 66 -> 36 (cross-Gram), Chained 252 -> 11 (disjoint 22)
    combs10, trans10, hodge10 = build_wedge_tables(10, 5)
    def w_p9(pts5):
        return wedge_vecs([phi_2k(P, 5, p) for P in pts5], trans10, p)
    rk_p9_ap = fp_rank([w_p9([chain[j], chain[j + 1], chain[j + 2], chain[j + 3], chain[j + 4]]) for j in range(1, 60)], p)
    check(rk_p9_ap == 50, f"P^9 AP Plucker rank == 50 == 2*5^2 (got {rk_p9_ap})")
    # Chained target-coupled involution fiber in P^9: v(Q)^v(P)^v(-P)^v(Q+P)^v(Q-P) -> dim 11, disjoint 22
    rows_v11_a = [w_p9([Q_c, chain[j], ec_neg(chain[j], p), ec_add(Q_c, chain[j], p), ec_add(Q_c, ec_neg(chain[j], p), p)]) for j in range(1, 18)]
    rows_v11_b = [w_p9([Q_c_shift, chain[j], ec_neg(chain[j], p), ec_add(Q_c_shift, chain[j], p), ec_add(Q_c_shift, ec_neg(chain[j], p), p)]) for j in range(1, 18)]
    rk_v11_a = fp_rank(rows_v11_a, p)
    rk_v11_sum = fp_rank(rows_v11_a + rows_v11_b, p)
    check(rk_v11_a == 11 and rk_v11_sum == 22, f"P^9 chained fiber V_11={rk_v11_a}, V_11(Q)+V_11(Q+G)={rk_v11_sum}")

    # P^9 Z_3-pair + Q_c: W_{+Q} (dim 66), self-Gram rank 0 (totally isotropic), cross-Gram(W_{+Q}, W_{-Q}) rank 36!
    w66_plus, w66_minus = [], []
    Qm = ec_neg(Q_c, p)
    for _ in range(85):
        P1, P2 = chain[rng.randrange(1, 90)], chain[rng.randrange(91, 185)]
        w66_plus.append(w_p9([P1, ec_omega(P1, SECP_BETA, p), P2, ec_omega(P2, SECP_BETA, p), Q_c]))
        w66_minus.append(w_p9([P1, ec_omega(P1, SECP_BETA, p), P2, ec_omega(P2, SECP_BETA, p), Qm]))
    rk_wp, Bp = fp_rank_and_basis_rows(w66_plus, 252, p)
    rk_wm, Bm = fp_rank_and_basis_rows(w66_minus, 252, p)
    check(rk_wp == 66 and rk_wm == 66, f"P^9 W_+Q, W_-Q dims == 66 (got {rk_wp}, {rk_wm})")
    # Spot-check self-pairing is identically 0 across all 66x66 (since every wedge contains phi(Q_c)!)
    self_nz = sum(1 for i in range(66) for j in range(i, 66) if hodge_inner(Bp[i], Bp[j], hodge10, p) != 0)
    check(self_nz == 0, f"P^9 W_+Q self-Gram identically zero (66-dim isotropic, nz={self_nz})")
    G_cross_66 = [[hodge_inner(Bp[i], Bm[j], hodge10, p) for j in range(66)] for i in range(66)]
    rk_cross_66 = fp_rank(G_cross_66, p)
    check(rk_cross_66 == 36, f"P^9 cross-Gram(W_+Q, W_-Q) rank == 36 (got {rk_cross_66})")

    # 3D. P^4 Degree-2 Hyperplane-Pencil 5-Way Ratio Solver (10 trials x 200x200 = 40,000 pairs, 400 evals = 100x)
    p4_solved = 0
    p4_fp = 0
    for tr in range(10):
        P1, P2, P3 = chain[10 + 7 * tr], chain[100 + 11 * tr], Q_c
        pencil, _, _ = fp_nullspace([phi5(P1, p), phi5(P2, p), phi5(P3, p)], p, 5)
        check(len(pencil) == 2, "P^4 3-point hyperplane pencil has dim 2")
        h1, h2 = pencil[0], pencil[1]
        def tau(Pt):
            v = phi5(Pt, p)
            a = sum(h1[i] * v[i] for i in range(5)) % p
            b = sum(h2[i] * v[i] for i in range(5)) % p
            return ("INF", 0) if b == 0 else ("FIN", (a * pow(b, -1, p)) % p)
        L4 = [chain[50 + i] for i in range(200)]
        L5 = [ec_add(Q_c, chain[1 + j], p) for j in range(200)]
        i4, i5 = rng.randrange(200), rng.randrange(200)
        L5[i5] = ec_neg(ec_add(ec_add(P1, P2, p), ec_add(P3, L4[i4], p), p), p)
        ht = {}
        for i, Pt in enumerate(L4):
            ht.setdefault(tau(Pt), []).append(i)
        hits = [(i, j) for j, Pt in enumerate(L5) for i in ht.get(tau(Pt), ())]
        if (i4, i5) in hits:
            p4_solved += 1
        p4_fp += sum(1 for (i, j) in hits if (i, j) != (i4, i5))
    check(p4_solved == 10 and p4_fp == 0, f"P^4 pencil ratio solver: {p4_solved}/10 solved, {p4_fp} false positives")
    # 10 -> 5 -> 4 Z_3 cross-Gram in P^4
    _, trans52, _ = build_wedge_tables(5, 2)
    _, trans53, _ = build_wedge_tables(5, 3)
    c3_5 = list(itertools.combinations(range(5), 3))
    c2_5 = list(itertools.combinations(range(5), 2))
    idx2_5 = {c: i for i, c in enumerate(c2_5)}
    h32_5 = []
    for i, S3 in enumerate(c3_5):
        S2 = tuple(sorted(set(range(5)) - set(S3)))
        perm = S3 + S2
        inv = sum(1 for a in range(5) for b in range(a + 1, 5) if perm[a] > perm[b])
        h32_5.append((i, idx2_5[S2], 1 if inv % 2 == 0 else -1))
    W3_p4 = [wedge_vecs([phi5(chain[j], p), phi5(ec_omega(chain[j], SECP_BETA, p), p), phi5(Q_c, p)], trans53, p) for j in range(1, 20)]
    W2_p4 = [wedge_vecs([phi5(chain[j], p), phi5(ec_omega(chain[j], SECP_BETA, p), p)], trans52, p) for j in range(25, 45)]
    rk_w3_p4, B3_p4 = fp_rank_and_basis_rows(W3_p4, 10, p)
    rk_w2_p4, B2_p4 = fp_rank_and_basis_rows(W2_p4, 10, p)
    rk_cg_p4 = fp_rank([[hodge_inner(b3, b2, h32_5, p) for b2 in B2_p4] for b3 in B3_p4], p)
    check(rk_w3_p4 == 5 and rk_w2_p4 == 7 and rk_cg_p4 == 4, f"P^4 Z_3 compression: 10 -> (5, 7) -> cross-Gram {rk_cg_p4}")

    # 3E. Live 256-bit Cayley-Salmon Cubic Surface S(P_1..P_6) subset P^3 A_1-Node & Hessian-Rank-3
    CUBIC_P2 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)]
    CONIC_P2 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    CUBIC_P3 = [(a, b, c, 3 - a - b - c) for a in range(4) for b in range(4 - a) for c in range(4 - a - b)]
    def eval_p2(x, y, mons):
        xp = [1, x % p, (x * x) % p, pow(x, 3, p)]
        yp = [1, y % p, (y * y) % p, pow(y, 3, p)]
        return [(xp[a] * yp[b]) % p for a, b in mons]
    p2_samps = [(rng.randrange(1, p), rng.randrange(1, p)) for _ in range(25)]
    p2_samps_m = [eval_p2(x, y, CUBIC_P2) for x, y in p2_samps]
    cs_a1_ok = cs_sm_ok = 0
    for tr in range(5):
        pts5 = [chain[2 + 7 * tr], chain[15 + 5 * tr], chain[33 + 3 * tr], chain[55 + 2 * tr], Q_c]
        S5 = None
        for Pt in pts5:
            S5 = ec_add(S5, Pt, p)
        P6_zero = ec_neg(S5, p)
        pts6_zero = pts5 + [P6_zero]
        # 6-way zero-sum: conic rank 5, unique conic C_2 contracts to single A_1-node in P^3 with grad=0, rank(Hess)=3!
        cn_null, rk_con, _ = fp_nullspace([eval_p2(Pt[0], Pt[1], CONIC_P2) for Pt in pts6_zero], p, 6)
        fb, rk_cb, _ = fp_nullspace([eval_p2(Pt[0], Pt[1], CUBIC_P2) for Pt in pts6_zero], p, 10)
        check(rk_con == 5 and rk_cb == 6 and len(fb) == 4, "Cayley-Salmon zero-sum conic rank 5, cubic system dim 4")
        # Recover exact 20-term cubic surface S(w_0..w_3) = 0
        surf_rows = []
        for mv in p2_samps_m:
            w = [sum(fb[r][k] * mv[k] for k in range(10)) % p for r in range(4)]
            surf_rows.append([(pow(w[0], e0, p) * pow(w[1], e1, p) * pow(w[2], e2, p) * pow(w[3], e3, p)) % p for (e0, e1, e2, e3) in CUBIC_P3])
        s_null, rk_s, _ = fp_nullspace(surf_rows, p, 20)
        check(rk_s == 19 and len(s_null) == 1, "Unique Cayley-Salmon cubic surface in P^3")
        sc = s_null[0]
        # Find a point on conic C_2 (not among P_1..P_6) by solving quadratic in y at x = 1 (or try small x)
        cc = cn_null[0]  # c0 + c1 x + c2 y + c3 x^2 + c4 x y + c5 y^2 = 0
        node_w = None
        for xt in range(1, 50):
            A_q = cc[5]
            B_q = (cc[2] + cc[4] * xt) % p
            C_q = (cc[0] + cc[1] * xt + cc[3] * xt * xt) % p
            disc = (B_q * B_q - 4 * A_q * C_q) % p
            sq = tonelli_shanks(disc, p)
            if sq is not None and A_q != 0:
                yt = ((-B_q + sq) * pow((2 * A_q) % p, -1, p)) % p
                mv = eval_p2(xt, yt, CUBIC_P2)
                w = [sum(fb[r][k] * mv[k] for k in range(10)) % p for r in range(4)]
                if any(w):
                    node_w = w
                    break
        check(node_w is not None, "Found conic point mapping to Cayley-Salmon A_1 node")
        # Evaluate S(node_w), grad S(node_w), and 4x4 Hessian rank
        grad = [0] * 4
        hess = [[0] * 4 for _ in range(4)]
        val_s = 0
        for cf, exps in zip(sc, CUBIC_P3):
            if not cf:
                continue
            val_s = (val_s + cf * pow(node_w[0], exps[0], p) * pow(node_w[1], exps[1], p) * pow(node_w[2], exps[2], p) * pow(node_w[3], exps[3], p)) % p
            for i in range(4):
                ei = exps[i]
                if ei == 0:
                    continue
                t1 = (cf * ei) % p
                for k in range(4):
                    ek = exps[k] - (1 if k == i else 0)
                    if ek:
                        t1 = (t1 * pow(node_w[k], ek, p)) % p
                grad[i] = (grad[i] + t1) % p
                for j in range(4):
                    ej = exps[j] - (1 if j == i else 0)
                    if ej <= 0:
                        continue
                    t2 = (cf * ei * ej) % p
                    for k in range(4):
                        ek = exps[k] - (1 if k == i else 0) - (1 if k == j else 0)
                        if ek:
                            t2 = (t2 * pow(node_w[k], ek, p)) % p
                    hess[i][j] = (hess[i][j] + t2) % p
        if val_s == 0 and all(g == 0 for g in grad) and fp_rank(hess, p) == 3:
            cs_a1_ok += 1
        # Perturbed 6-tuple (P6_zero + G): no conic -> rank 6/6 (smooth cubic surface!)
        pts6_bad = pts5 + [ec_add(P6_zero, SECP_G, p)]
        if fp_rank([eval_p2(Pt[0], Pt[1], CONIC_P2) for Pt in pts6_bad], p) == 6:
            cs_sm_ok += 1
    check(cs_a1_ok == 5 and cs_sm_ok == 5, f"Cayley-Salmon A_1 node {cs_a1_ok}/5, smooth perturbed {cs_sm_ok}/5")

    return {
        "p5_9quads": f"{q9_ok}/200",
        "riemann_roch_2k2_ap_collapse": {"P5": f"20->{rk_p5_ap}", "P7": f"70->{rk_p7_ap}", "P9": f"252->{rk_p9_ap}"},
        "p5_ranks": {"omega_orbit": rk_p5_om, "fixed_sum": rk_p5_fsum, "generic": rk_p5_gen},
        "p7_hodge_radical": {"W45": rk_w45, "G36_rank": rk_g45, "R9_dim": len(rad_c), "multidegree_table": p7_md_table},
        "p7_chained_fibers": {"fsum_35": rk_fsum7, "V9": rk_v9_a, "V9_disjoint_sum": rk_v9_sum},
        "p7_16x16_bilinear_pencil": {"Lambda2_collapse": f"28->{rkA}", "Kronecker_rank": rk_k, "annihilators": 256 - rk_k, "sample_ranks": form_rks},
        "p9_hodge_and_chained": {"W66_dim": rk_wp, "self_Gram_nz": self_nz, "cross_Gram_rank": rk_cross_66, "V11": rk_v11_a, "V11_disjoint_sum": rk_v11_sum},
        "p4_pencil_ratio_solver": {"solved": f"{p4_solved}/10", "false_pos": p4_fp, "Z3_compression": f"10->({rk_w3_p4},{rk_w2_p4})->{rk_cg_p4}"},
        "cayley_salmon_a1": {"a1_nodes_verified": f"{cs_a1_ok}/5", "smooth_perturbed": f"{cs_sm_ok}/5"},
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


# ==============================================================================
# Suite 4: Buchsbaum-Eisenbud P^4, Semaev S_5 V_4 Rank-15 / S_4^(y) Rank-18, &
#          Backlund-Darboux 2x2 Non-Commutative Elliptic Lax Pair / QRT
# ==============================================================================

def m5_matrix(z, b, p):
    z0, z1, z2, z3, z4 = z
    bz0 = (b * z0) % p
    return [
        [0, 0, z0, (-z1) % p, z2],
        [0, 0, (-z1) % p, z3, (-z4) % p],
        [(-z0) % p, z1, 0, z2, (-z3) % p],
        [z1, (-z3) % p, (-z2) % p, 0, (-bz0) % p],
        [(-z2) % p, z4, z3, bz0, 0],
    ]


def s4_poly_u_trace(x3, x4, xQ, p):
    U3, U4, UQ = [(pow(x, 4, p) - 56 * x) % p for x in (x3, x4, xQ)]
    V3, V4, VQ = [(pow(x, 3, p) + 7) % p for x in (x3, x4, xQ)]
    cU = (42 * (U3 * U4 * VQ + U3 * V4 * UQ + V3 * U4 * UQ)) % p
    cV = (42 * (U3 * U4 * UQ - 896 * V3 * V4 * VQ)) % p
    U_c = [0, (-56) % p, 0, 0, 1]
    V_c = [7, 0, 0, 1, 0]
    poly = [(cU * U_c[k] + cV * V_c[k]) % p for k in range(5)]
    def mul_c(a, b):
        return (
            (a[0] * b[0] - 7 * (a[1] * b[2] + a[2] * b[1])) % p,
            (a[0] * b[1] + a[1] * b[0] - 7 * a[2] * b[2]) % p,
            (a[0] * b[2] + a[1] * b[1] + a[2] * b[0]) % p,
        )
    acc = (0, 0, 1)
    for x in (x3, x4, xQ):
        acc = mul_c(acc, ((pow(x, 4, p) + 28 * x) % p, (2 * pow(x, 3, p) - 28) % p, (6 * x * x) % p))
    tr1, tre, tre2 = (3 * acc[0]) % p, (-21 * acc[2]) % p, (-21 * acc[1]) % p
    poly[0] = (poly[0] - 28 * tre) % p
    poly[1] = (poly[1] + 28 * tr1) % p
    poly[2] = (poly[2] + 6 * tre2) % p
    poly[3] = (poly[3] + 2 * tre) % p
    poly[4] = (poly[4] + tr1) % p
    return poly


def sylv_2_4(a0, a1, a2, d0, d1, d2, d3, d4, p):
    return mat_det([
        [a2, a1, a0, 0, 0, 0],
        [0, a2, a1, a0, 0, 0],
        [0, 0, a2, a1, a0, 0],
        [0, 0, 0, a2, a1, a0],
        [d4, d3, d2, d1, d0, 0],
        [0, d4, d3, d2, d1, d0],
    ], p)


def mode_contract_4(T, M, mode, p):
    out = [[[[0] * 9 for _ in range(9)] for _ in range(9)] for _ in range(9)]
    for i0 in range(9):
        for i1 in range(9):
            for i2 in range(9):
                for i3 in range(9):
                    v = T[i0][i1][i2][i3]
                    if not v:
                        continue
                    if mode == 0:
                        for a in range(9):
                            out[a][i1][i2][i3] = (out[a][i1][i2][i3] + M[a][i0] * v) % p
                    elif mode == 1:
                        for a in range(9):
                            out[i0][a][i2][i3] = (out[i0][a][i2][i3] + M[a][i1] * v) % p
                    elif mode == 2:
                        for a in range(9):
                            out[i0][i1][a][i3] = (out[i0][i1][a][i3] + M[a][i2] * v) % p
                    else:
                        for a in range(9):
                            out[i0][i1][i2][a] = (out[i0][i1][i2][a] + M[a][i3] * v) % p
    return out


def run_suite4():
    t0 = time.perf_counter()
    p = SECP_P
    rng = random.Random(3504)
    Q_c = ec_mul(K_CANON_140, SECP_G, p)

    # 4A. Buchsbaum-Eisenbud 5x5 Pfaffian embedding M_5 on E_7(F_{p_256})
    amb_ok = 0
    for _ in range(25):
        z = [rng.randrange(1, p) for _ in range(5)]
        M = m5_matrix(z, 7, p)
        z0, z1, z2, z3, z4 = z
        qvec = [
            (z2 * z4 - z3 * z3 - 7 * z0 * z1) % p,
            (z2 * z2 - z1 * z3 - 7 * z0 * z0) % p,
            (z1 * z4 - z2 * z3) % p,
            (z0 * z4 - z1 * z2) % p,
            (z0 * z3 - z1 * z1) % p,
        ]
        syz_zero = all(sum(M[r][c] * qvec[c] for c in range(5)) % p == 0 for r in range(5))
        if syz_zero and fp_rank(M, p) == 4:
            amb_ok += 1
    check(amb_ok == 25, f"Buchsbaum-Eisenbud M_5 ambient rank 4 & syzygy: {amb_ok}/25")
    cur_ok = 0
    for j in range(1, 41):
        P = ec_mul(j, SECP_G, p) if j <= 39 else Q_c
        z = phi5(P, p)
        if fp_rank(m5_matrix(z, 7, p), p) == 2:
            cur_ok += 1
    check(cur_ok == 40, f"Buchsbaum-Eisenbud M_5 curve rank 2: {cur_ok}/40")
    # 5-way hyperplane det_5 = 0 & 1-line Vieta x_5 recovery
    det5_ok = vieta_ok = det5_nz = 0
    for j in range(1, 21):
        P1, P2, P3, P4 = ec_mul(j * 3, SECP_G, p), ec_mul(j * 7 + 1, SECP_G, p), ec_mul(j * 11 + 2, SECP_G, p), Q_c
        P5 = ec_neg(ec_add(ec_add(P1, P2, p), ec_add(P3, P4, p), p), p)
        if mat_det([phi5(Pt, p) for Pt in (P1, P2, P3, P4, P5)], p) == 0:
            det5_ok += 1
        # Hyperplane h = (h0, h1, h2, h3, h4) vanishing on P1..P4
        hn, _, _ = fp_nullspace([phi5(Pt, p) for Pt in (P1, P2, P3, P4)], p, 5)
        h0, h1, h2, h3, h4 = hn[0]
        # (h0 + h1 x + h3 x^2)^2 - (x^3 + 7)(h2 + h4 x)^2 == 0 => leading -h4^2 x^5 + (h3^2 - 2 h2 h4) x^4 ...
        sum_x = ((h3 * h3 - 2 * h2 * h4) * pow((h4 * h4) % p, -1, p)) % p
        x5_rec = (sum_x - P1[0] - P2[0] - P3[0] - P4[0]) % p
        if x5_rec == P5[0]:
            vieta_ok += 1
        P5_bad = ec_add(P5, SECP_G, p)
        if mat_det([phi5(Pt, p) for Pt in (P1, P2, P3, P4, P5_bad)], p) != 0:
            det5_nz += 1
    check(det5_ok == 20 and vieta_ok == 20 and det5_nz == 20, "P^4 5-way det_5=0, Vieta x_5 recovery, and non-zero rejection")
    # Hilbert function 5d = [5, 10, 15] vs RNC_4 4d+1 = [5, 9, 13]
    mons2 = [(a, b) for a in range(5) for b in range(a, 5)]
    mons3 = [(a, b, c) for a in range(5) for b in range(a, 5) for c in range(b, 5)]
    pts_h = [phi5(ec_mul(j, SECP_G, p), p) for j in range(1, 25)]
    rnc_h = [[1, t, (t * t) % p, pow(t, 3, p), pow(t, 4, p)] for t in range(1, 25)]
    hf_e7 = [fp_rank(pts_h, p), fp_rank([[(v[a] * v[b]) % p for (a, b) in mons2] for v in pts_h], p), fp_rank([[(v[a] * v[b] * v[c]) % p for (a, b, c) in mons3] for v in pts_h], p)]
    hf_rnc = [fp_rank(rnc_h, p), fp_rank([[(v[a] * v[b]) % p for (a, b) in mons2] for v in rnc_h], p), fp_rank([[(v[a] * v[b] * v[c]) % p for (a, b, c) in mons3] for v in rnc_h], p)]
    check(hf_e7 == [5, 10, 15] and hf_rnc == [5, 9, 13], f"Hilbert E_7={hf_e7} vs RNC_4={hf_rnc}")

    # 4B. Anchor s4_poly_u_trace to Semaev's defining zero-sum property on BOTH E_7(F_{p_256}) and E_7(F_{73})
    s4_anchor_secp_zero = 0
    s4_anchor_secp_all4 = 0
    s4_anchor_secp_pert = 0
    for tr in range(15):
        P3 = ec_mul(3 + 11 * tr, SECP_G, p)
        P4 = ec_mul(101 + 17 * tr, SECP_G, p)
        PQ = ec_mul(503 + 23 * tr, SECP_G, p)
        P5 = ec_neg(ec_add(ec_add(P3, P4, p), PQ, p), p)
        poly_s4 = s4_poly_u_trace(P3[0], P4[0], PQ[0], p)
        if poly_eval(poly_s4, P5[0], p) == 0:
            s4_anchor_secp_zero += 1
        # All four signed combinations P3 +- P4 +- PQ must be roots of S_4(x3, x4, xQ, X)
        four_roots = [
            ec_add(ec_add(P3, P4, p), PQ, p)[0],
            ec_add(ec_add(P3, P4, p), ec_neg(PQ, p), p)[0],
            ec_add(ec_add(P3, ec_neg(P4, p), p), PQ, p)[0],
            ec_add(ec_add(P3, ec_neg(P4, p), p), ec_neg(PQ, p), p)[0],
        ]
        if all(poly_eval(poly_s4, rx, p) == 0 for rx in four_roots):
            s4_anchor_secp_all4 += 1
        if poly_eval(poly_s4, ec_add(P5, SECP_G, p)[0], p) != 0:
            s4_anchor_secp_pert += 1
    check(
        s4_anchor_secp_zero == 15 and s4_anchor_secp_all4 == 15 and s4_anchor_secp_pert == 15,
        f"S_4 closed-form anchor on E_7(F_p256): zero={s4_anchor_secp_zero}/15, all4={s4_anchor_secp_all4}/15, pert={s4_anchor_secp_pert}/15",
    )

    p73 = 73
    pts_f73 = []
    for xv in range(p73):
        yv = tonelli_shanks((pow(xv, 3, p73) + 7) % p73, p73)
        if yv is not None and yv != 0:
            pts_f73.append((xv, yv))
            pts_f73.append((xv, (-yv) % p73))
    G73 = next(Pt for Pt in pts_f73 if ec_mul(8, Pt, p73) is None and ec_mul(4, Pt, p73) is not None)
    s4_anchor_f73_zero = 0
    s4_anchor_f73_pert = 0
    f73_trials = 0
    while f73_trials < 15:
        P3, P4, PQ = rng.choice(pts_f73), rng.choice(pts_f73), rng.choice(pts_f73)
        S34 = ec_add(P3, P4, p73)
        if S34 is None:
            continue
        S34Q = ec_add(S34, PQ, p73)
        if S34Q is None:
            continue
        P5 = ec_neg(S34Q, p73)
        P5_bad = ec_add(P5, G73, p73)
        if P5_bad is None or P5_bad[0] in {
            P5[0],
            (ec_add(ec_add(P3, P4, p73), ec_neg(PQ, p73), p73) or (-1,))[0],
            (ec_add(ec_add(P3, ec_neg(P4, p73), p73), PQ, p73) or (-1,))[0],
            (ec_add(ec_add(P3, ec_neg(P4, p73), p73), ec_neg(PQ, p73), p73) or (-1,))[0],
        }:
            continue
        poly_s4_73 = s4_poly_u_trace(P3[0], P4[0], PQ[0], p73)
        if poly_eval(poly_s4_73, P5[0], p73) == 0:
            s4_anchor_f73_zero += 1
        if poly_eval(poly_s4_73, P5_bad[0], p73) != 0:
            s4_anchor_f73_pert += 1
        f73_trials += 1
    check(
        s4_anchor_f73_zero == 15 and s4_anchor_f73_pert == 15,
        f"S_4 closed-form anchor on E_7(F_73): zero={s4_anchor_f73_zero}/15, pert={s4_anchor_f73_pert}/15",
    )

    # Semaev S_5 complete V_4 direct-sum block-diagonalization on E_7(F_{73}) + 8-torsion drop + gl_9 stab + 256-bit rank-15
    roots_e = [42, 44, 60]
    U73 = [0, (-56) % p73, 0, 0, 1]
    V73 = [7, 0, 0, 1, 0]
    def g73(ev):
        return [(-28 * ev) % p73, 28, (6 * ev * ev) % p73, (2 * ev) % p73, 1]
    basis9 = [poly_mul(U73, U73, p73), poly_mul(U73, V73, p73), poly_mul(V73, V73, p73)]
    for ev in roots_e:
        ge = g73(ev)
        basis9.append(poly_mul(U73, ge, p73))
        basis9.append(poly_mul(V73, ge, p73))
    pts9 = list(range(9))
    V_eval = [[poly_eval(basis9[a], x, p73) for a in range(9)] for x in pts9]
    V_inv = mat_inv(V_eval, p73)
    S3_73 = [[(((x1 - x2) ** 2) % p73, (-2 * (x1 * x2 * (x1 + x2) + 14)) % p73, (x1 * x1 * x2 * x2 - 28 * (x1 + x2)) % p73) for x2 in pts9] for x1 in pts9]
    def analyze_v4(xQv):
        S4_73 = [[s4_poly_u_trace(x3, x4, xQv, p73) for x4 in pts9] for x3 in pts9]
        T4 = [[[[sylv_2_4(S3_73[i0][i1][2], S3_73[i0][i1][1], S3_73[i0][i1][0], *S4_73[i2][i3], p73) for i3 in range(9)] for i2 in range(9)] for i1 in range(9)] for i0 in range(9)]
        for md in range(4):
            T4 = mode_contract_4(T4, V_inv, md, p73)
        char_of = [0, 0, 0, 1, 1, 2, 2, 3, 3]
        nnz = cross = 0
        for a in range(9):
            for b in range(9):
                for c in range(9):
                    for d in range(9):
                        if T4[a][b][c][d] != 0:
                            nnz += 1
                            if len({char_of[a], char_of[b], char_of[c], char_of[d]}) > 1:
                                cross += 1
        sp = [[(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)], [(3, 3), (3, 4), (4, 4)], [(5, 5), (5, 6), (6, 6)], [(7, 7), (7, 8), (8, 8)]]
        rks = [fp_rank([[T4[a][b][c][d] for (c, d) in s] for (a, b) in s], p73) for s in sp]
        return T4, nnz, cross, rks
    T4_g, nnz_g, cross_g, rks_g = analyze_v4(2)
    check(nnz_g == 129 and cross_g == 0 and rks_g == [6, 3, 3, 3], f"S_5 V_4 F_73 generic: nnz={nnz_g}, cross={cross_g}, rks={rks_g}")
    # 8-torsion drop at (1, 9) and (4, 12) on E_7(F_{73})
    check(ec_mul(8, (1, 9), p73) is None and ec_mul(4, (1, 9), p73) == (44, 0), "(1,9) exact 8-torsion on E_7(F_73)")
    check(ec_mul(8, (4, 12), p73) is None and ec_mul(4, (4, 12), p73) == (44, 0), "(4,12) exact 8-torsion on E_7(F_73)")
    _, _, _, rks_8a = analyze_v4(1)
    _, _, _, rks_8b = analyze_v4(4)
    check(rks_8a == [5, 3, 2, 3] and rks_8b == [5, 3, 2, 3], f"8-torsion catalecticant drop 15 -> 13: {rks_8a}, {rks_8b}")
    # Symmetric gl_9 stabilizer dim == 0 (rank 81/81)
    stab_rows = []
    for a in range(9):
        for b in range(a, 9):
            for c in range(b, 9):
                for d in range(c, 9):
                    row = [0] * 81
                    for r in range(9):
                        if T4_g[r][b][c][d]: row[a * 9 + r] = (row[a * 9 + r] + T4_g[r][b][c][d]) % p73
                        if T4_g[a][r][c][d]: row[b * 9 + r] = (row[b * 9 + r] + T4_g[a][r][c][d]) % p73
                        if T4_g[a][b][r][d]: row[c * 9 + r] = (row[c * 9 + r] + T4_g[a][b][r][d]) % p73
                        if T4_g[a][b][c][r]: row[d * 9 + r] = (row[d * 9 + r] + T4_g[a][b][c][r]) % p73
                    if any(row):
                        stab_rows.append(row)
    rk_stab = fp_rank(stab_rows, p73)
    check(rk_stab == 81, f"Symmetric gl_9 stabilizer of S_5 is 0-dim (rank {rk_stab}/81)")

    # 256-bit E_7(F_{p_256}) S_5 81x81 bipartite rank == 15 + zero-x S_4^(y) rank == 18 + self-dual syzygy
    S3_s = [[(((x1 - x2) ** 2) % p, (-2 * (x1 * x2 * (x1 + x2) + 14)) % p, (x1 * x1 * x2 * x2 - 28 * (x1 + x2)) % p) for x2 in pts9] for x1 in pts9]
    S4_s = [[s4_poly_u_trace(x3, x4, Q_c[0], p) for x4 in pts9] for x3 in pts9]
    E81 = [[sylv_2_4(S3_s[i0][i1][2], S3_s[i0][i1][1], S3_s[i0][i1][0], *S4_s[i2][i3], p) for i2 in range(9) for i3 in range(9)] for i0 in range(9) for i1 in range(9)]
    rk81_s5 = fp_rank(E81, p)
    check(rk81_s5 == 15, f"E_7(F_p256) S_5 81x81 bipartite rank == 15 (got {rk81_s5})")

    # Full five-variable 9^5 = 59,049-cell unfolding: rows (x_1, x_2), cols (x_3, x_4, x_Q).
    # Rows factor through the degree-4 Veronese of the 3-dim S_3 coefficient space, so
    # rank <= dim Sym^4(F_p^3) = C(6,2) = 15 UNIVERSALLY; sharpness gives 59049/15 = 3,936x.
    cols729 = [(c3, c4, cq) for c3 in pts9 for c4 in pts9 for cq in pts9]
    S4_729 = {c: s4_poly_u_trace(c[0], c[1], c[2], p) for c in cols729}
    E81x729 = [[sylv_2_4(S3_s[i0][i1][2], S3_s[i0][i1][1], S3_s[i0][i1][0], *S4_729[c], p) for c in cols729]
               for i0 in range(9) for i1 in range(9)]
    rk_9p5 = fp_rank(E81x729, p)
    check(rk_9p5 == 15, f"E_7(F_p256) S_5 9^5 = 59049-cell unfolding rank == 15 (got {rk_9p5})")
    check(len(cols729) * 81 == 59049, "S_5 five-variable grid has exactly 9^5 = 59049 cells")

    # Zero-x S_4^(y) rank 18/25 & self-dual cubic syzygy on E_7(F_{p_256})
    def r_y_coeffs(y1, y2, b_const=7):
        s, q = (y1 + y2) % p, (y1 * y2) % p
        a3 = (-pow(s, 3, p)) % p
        a2 = (3 * s * s * (q + 6 * b_const) - 27 * pow(q + b_const, 2, p)) % p
        a1 = (-3 * s * pow(q - 3 * b_const, 2, p)) % p
        a0 = (q * pow(q + 9 * b_const, 2, p) - 27 * b_const * b_const * s * s) % p
        return a0, a1, a2, a3
    # Verify self-dual cubic syzygy a1*(a1 + 9b a3)^2 == 27 a3 (a0 + b a2)^2 & 25x25 S_4^(y) bipartite rank == 18!
    ys_L = [(ec_mul(j, SECP_G, p)[1], ec_mul(j + 7, SECP_G, p)[1]) for j in range(1, 26)]
    ys_R = [(ec_mul(40 + j, SECP_G, p)[1], ec_mul(60 + j, SECP_G, p)[1]) for j in range(1, 26)]
    cL = [r_y_coeffs(y1, y2) for (y1, y2) in ys_L]
    cR = [r_y_coeffs(y3, y4) for (y3, y4) in ys_R]
    for (a0, a1, a2, a3) in cL[:10]:
        lhs = (a1 * pow(a1 + 63 * a3, 2, p)) % p
        rhs = (27 * a3 * pow(a0 + 7 * a2, 2, p)) % p
        check(lhs == rhs, "Zero-x S_4^(y) self-dual cubic syzygy")
    def res_3_3(c, d):
        a0, a1, a2, a3 = c
        b0, b1, b2, b3 = d
        # Resultant of c(Y) and d(-Y) (since y(P1+P2) = -y(P3+P4)!)
        b1, b3 = (-b1) % p, (-b3) % p
        return mat_det([
            [a3, a2, a1, a0, 0, 0],
            [0, a3, a2, a1, a0, 0],
            [0, 0, a3, a2, a1, a0],
            [b3, b2, b1, b0, 0, 0],
            [0, b3, b2, b1, b0, 0],
            [0, 0, b3, b2, b1, b0],
        ], p)
    M_s4y = [[res_3_3(cL[i], cR[j]) for j in range(25)] for i in range(25)]
    rk_s4y = fp_rank(M_s4y, p)
    check(rk_s4y == 18, f"Zero-x S_4^(y) 25x25 bipartite rank == 18 (got {rk_s4y})")
    # Saturation: the rank stays at 18, strictly BELOW the ambient dim Sym^3(F_p^4) = C(6,3) = 20,
    # so the 2-dimensional drop is forced by the self-dual cubic syzygy and is not a sampling artefact.
    ysL_x = [(ec_mul(j, SECP_G, p)[1], ec_mul(j + 7, SECP_G, p)[1]) for j in range(26, 46)]
    ysR_x = [(ec_mul(80 + j, SECP_G, p)[1], ec_mul(120 + j, SECP_G, p)[1]) for j in range(1, 21)]
    cL_x = cL + [r_y_coeffs(y1, y2) for (y1, y2) in ysL_x]
    cR_x = cR + [r_y_coeffs(y3, y4) for (y3, y4) in ysR_x]
    rk_s4y_45 = fp_rank([[res_3_3(cL_x[i], cR_x[j]) for j in range(45)] for i in range(45)], p)
    check(rk_s4y_45 == 18, f"Zero-x S_4^(y) 45x45 rank saturates at 18 < 20 (got {rk_s4y_45})")
    # Verify hyperplane dimension dim span(nu_3(cL_x)) == 19 and skew-symmetry Res_{3,3}(c, d) == -Res_{3,3}(d, c)
    mons_sym3 = [(i, j, k) for i in range(4) for j in range(i, 4) for k in range(j, 4)]
    rk_nu3_L = fp_rank([[(c[i] * c[j] * c[k]) % p for (i, j, k) in mons_sym3] for c in cL_x], p)
    rk_nu3_R = fp_rank([[(d[i] * d[j] * d[k]) % p for (i, j, k) in mons_sym3] for d in [(c[0], (-c[1]) % p, c[2], (-c[3]) % p) for c in cR_x]], p)
    check(rk_nu3_L == 19 and rk_nu3_R == 19, f"Zero-x S_4^(y) Sym^3 Veronese hyperplane dims == (19, 19) (got {rk_nu3_L}, {rk_nu3_R})")
    # Verify skew-symmetry of direct Res_{3,3}(c, d)
    def res_3_3_direct(c, d):
        a0, a1, a2, a3 = c
        b0, b1, b2, b3 = d
        return mat_det([
            [a3, a2, a1, a0, 0, 0], [0, a3, a2, a1, a0, 0], [0, 0, a3, a2, a1, a0],
            [b3, b2, b1, b0, 0, 0], [0, b3, b2, b1, b0, 0], [0, 0, b3, b2, b1, b0],
        ], p)
    check((res_3_3_direct(cL[0], cR[0]) + res_3_3_direct(cR[0], cL[0])) % p == 0, "Res_{3,3}(c, d) is skew-symmetric")
    # Verify 10/10 4-way zero-sums vanish on S_4^(y) (including Z_3 rotations!)
    s4y_hits = 0
    for j in range(1, 11):
        P1, P2, P3 = ec_mul(j * 3, SECP_G, p), ec_mul(j * 5 + 1, SECP_G, p), Q_c
        P4 = ec_neg(ec_add(ec_add(P1, P2, p), P3, p), p)
        if res_3_3(r_y_coeffs(P1[1], P2[1]), r_y_coeffs(P3[1], P4[1])) == 0:
            s4y_hits += 1
    check(s4y_hits == 10, "Zero-x S_4^(y) annihilates 10/10 4-way zero-sums")

    # 4C. Backlund-Darboux 2x2 Non-Commutative Elliptic Lax Pair (L_P(z), M_{P,G}(z)), Pell Factorization, & QRT
    def L_mat(P, z, p_c):
        x, y = P
        return [[y % p_c, (z - x) % p_c], [(z * z + x * z + x * x) % p_c, (-y) % p_c]]
    def M_mat(P, G_c, z, p_c):
        PG, lam = ec_add_lam(P, G_c, p_c)
        return [[(-lam) % p_c, 1], [(z + P[0] + PG[0]) % p_c, (-lam) % p_c]], PG
    p15, n15 = 15607, 15373
    G15 = find_gen_e7(p15, n15)
    lax_ok = qrt_ok = pell_ok = 0
    for p_c, G_c, Q_start in [(p15, G15, ec_mul(100, G15, p15)), (SECP_P, SECP_G, Q_c)]:
        xG, yG = G_c
        psi3G = (3 * xG * (pow(xG, 3, p_c) + 28)) % p_c
        vs = []
        P_cur = Q_start
        for step in range(30):
            vs.append((xG - P_cur[0]) % p_c)
            z_t = (step * 17 + 5) % p_c
            Lp = L_mat(P_cur, z_t, p_c)
            Mp, P_nxt = M_mat(P_cur, G_c, z_t, p_c)
            Lpn = L_mat(P_nxt, z_t, p_c)
            # det(L) = -(z^3+7), det(M) = xG - z, L_{P+G} M == M L_P
            detL = (Lp[0][0] * Lp[1][1] - Lp[0][1] * Lp[1][0]) % p_c
            detM = (Mp[0][0] * Mp[1][1] - Mp[0][1] * Mp[1][0]) % p_c
            if detL == (-(pow(z_t, 3, p_c) + 7)) % p_c and detM == (xG - z_t) % p_c and mat_mul(Lpn, Mp, p_c) == mat_mul(Mp, Lp, p_c):
                lax_ok += 1
            P_cur = P_nxt
        # 4-term QRT biquadratic invariant
        for k in range(29):
            vk, vk1 = vs[k], vs[k + 1]
            biq = (vk * vk * vk1 * vk1 - 6 * xG * xG * vk * vk1 + 4 * yG * yG * (vk + vk1) - psi3G) % p_c
            if biq == 0:
                qrt_ok += 1
        # k-step intertwining Pell factorization for k = 4..9 at z = x_R + spectral eigenvector law
        R_sp = ec_mul(55, G_c, p_c)
        xR, yR = R_sp
        for k in range(4, 10):
            Qk = ec_mul(k, G_c, p_c)
            QmG = ec_add(Qk, ec_neg(G_c, p_c), p_c)
            # Evaluate monodromy T_{k-1}(z) at z = xR and check spectral eigenvalue & Pell norm at z_t
            T = [[1, 0], [0, 1]]
            Pr = G_c
            for _ in range(k - 1):
                Mp, Pr = M_mat(Pr, G_c, xR, p_c)
                T = mat_mul(Mp, T, p_c)
            # adj(M_{G, Q-G}(xR)) * T = U*I + V*L_Q
            M_dir, _ = M_mat(G_c, QmG, xR, p_c)
            adjM = [[M_dir[1][1], (-M_dir[0][1]) % p_c], [(-M_dir[1][0]) % p_c, M_dir[0][0]]]
            Pmat = mat_mul(adjM, T, p_c)
            # Check Pell determinant det(Pmat) == (x(Q-G) - xR) * (xG - xR)^{k-1}
            lhs_p = (Pmat[0][0] * Pmat[1][1] - Pmat[0][1] * Pmat[1][0]) % p_c
            rhs_p = ((QmG[0] - xR) * pow((xG - xR) % p_c, k - 1, p_c)) % p_c
            # Spectral eigenvector v_+(G) = [xR - xG, yR - yG] mapped to mu_+ * [xR - xQ, yR - yQ]
            vG_p = [(xR - xG) % p_c, (yR - yG) % p_c]
            vQ_p = [(xR - Qk[0]) % p_c, (yR - Qk[1]) % p_c]
            Tv = [(T[0][0] * vG_p[0] + T[0][1] * vG_p[1]) % p_c, (T[1][0] * vG_p[0] + T[1][1] * vG_p[1]) % p_c]
            collin = (Tv[0] * vQ_p[1] - Tv[1] * vQ_p[0]) % p_c == 0
            if lhs_p == rhs_p and collin:
                pell_ok += 1
    check(lax_ok == 60 and qrt_ok == 58 and pell_ok == 12, f"Lax={lax_ok}/60, QRT={qrt_ok}/58, Pell+Spectral={pell_ok}/12")

    return {
        "buchsbaum_eisenbud_M5": {"ambient_rank4_syzygy": f"{amb_ok}/25", "curve_rank2": f"{cur_ok}/40", "det5_and_vieta": f"{det5_ok}/20", "Hilbert_E7": hf_e7, "Hilbert_RNC4": hf_rnc},
        "semaev_S5_V4_F73": {"nnz": f"{nnz_g}/6561", "cross_terms": cross_g, "generic_blocks": rks_g, "8tors_blocks": rks_8a, "gl9_stab_rank": f"{rk_stab}/81"},
        "secp256k1_S5_and_S4y": {
            "S4_anchor_Fp256_all4": f"{s4_anchor_secp_all4}/15",
            "S4_anchor_Fp256_pert": f"{s4_anchor_secp_pert}/15",
            "S4_anchor_F73_zero": f"{s4_anchor_f73_zero}/15",
            "S5_81x81_rank": rk81_s5,
            "S5_9pow5_cells": 59049,
            "S5_9pow5_rank": rk_9p5,
            "S5_sym4_bound": 15,
            "S4y_veronese_hyperplane_dim": rk_nu3_L,
            "S4y_25x25_rank": rk_s4y,
            "S4y_45x45_rank": rk_s4y_45,
            "S4y_sym3_ambient": 20,
            "S4y_zerosums": f"{s4y_hits}/10",
        },
        "backlund_darboux_lax_qrt": {"intertwining": f"{lax_ok}/60", "qrt_biquadratic": f"{qrt_ok}/58", "pell_spectral": f"{pell_ok}/12"},
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


# ==============================================================================
# Suite 5: Unconditional Full Symmetric Monodromy Gal = S_L, Elliptic-Barnes
#          Superfactorial Formula, & Morse Critical-Value Complexity
# ==============================================================================

def division_polys_at_P(P, max_m, p, b_const=7):
    """Exact Weierstrass division polynomials psi_m(P) for m = 0..max_m on E_b : y^2 = x^3 + b."""
    x, y = P
    psi = [0] * (max_m + 1)
    psi[1] = 1
    if max_m >= 2:
        psi[2] = (2 * y) % p
    if max_m >= 3:
        psi[3] = (3 * x * (pow(x, 3, p) + 4 * b_const)) % p
    if max_m >= 4:
        u = pow(x, 3, p)
        psi[4] = (4 * y * (u * u + 20 * b_const * u - 8 * b_const * b_const)) % p
    inv2y = pow((2 * y) % p, -1, p)
    for m in range(5, max_m + 1):
        if m % 2 == 1:
            k = (m - 1) // 2
            psi[m] = (psi[k + 2] * pow(psi[k], 3, p) - psi[k - 1] * pow(psi[k + 1], 3, p)) % p
        else:
            k = m // 2
            psi[m] = (psi[k] * (psi[k + 2] * pow(psi[k - 1], 2, p) - psi[k - 2] * pow(psi[k + 1], 2, p)) * inv2y) % p
    return psi


def find_jordan_witnesses(f, p, max_c=300):
    """Find explicit specializations c1, c2, c3 certifying Gal(f(x) - t / F_p(t)) = S_L."""
    L = len(f) - 1
    W1 = W2 = W3 = None
    for c in range(1, max_c + 1):
        fc = list(f)
        fc[0] = (fc[0] - c) % p
        ct = distinct_degree_cycle_type(fc, p)
        if ct is None:
            continue
        if W1 is None and ct == [L]:
            W1 = {"c": c, "cycle_type": ct}
        if W2 is None and ct == [1, L - 1]:
            W2 = {"c": c, "cycle_type": ct}
        if W3 is None and ct.count(2) == 1 and all((d == 2 or d % 2 == 1) for d in ct):
            W3 = {"c": c, "cycle_type": ct}
        if W1 and W2 and W3:
            break
    return W1, W2, W3


def morse_crit_count(f, p):
    """Exact number of distinct critical values in F_p_bar: deg(sqfree(Res_x(f(x) - t, f'(x))))."""
    # For monic f of deg L, f'(x) has deg L-1. Compute roots of f'(x) via resultant? Better:
    # Build characteristic polynomial of multiplication by f(x) in F_p[x] / (f'(x)), which equals Res_x(t - f(x), f'(x)) up to scalar!
    df = poly_deriv(f, p)
    d = len(df) - 1
    if d <= 0:
        return 0
    inv_lc = pow(df[-1], -1, p)
    df_mon = [(c * inv_lc) % p for c in df]
    # Multiplication matrix M_f on basis 1, x, ..., x^{d-1} mod df_mon
    M = [[0] * d for _ in range(d)]
    cur = poly_mod(f, df_mon, p)
    for col in range(d):
        for r in range(len(cur)):
            M[r][col] = cur[r]
        # Multiply cur by x mod df_mon
        nxt = [0] + cur
        if len(nxt) - 1 >= d:
            lc = nxt[d]
            nxt = [(nxt[i] - lc * df_mon[i]) % p for i in range(d)]
        cur = poly_trim(nxt, p)
    # Compute characteristic polynomial chi(t) = det(t I - M) via Lagrange interpolation at t = 0..d
    pts_y = []
    for t in range(d + 1):
        A = [[((t if i == j else 0) - M[i][j]) % p for j in range(d)] for i in range(d)]
        pts_y.append(mat_det(A, p))
    # Newton/Lagrange interpolation for degree-d poly chi(t)
    chi = [0]
    for i in range(d + 1):
        num = [1]
        den = 1
        for j in range(d + 1):
            if i != j:
                num = poly_mul(num, [(-j) % p, 1], p)
                den = (den * (i - j)) % p
        scale = (pts_y[i] * pow(den, -1, p)) % p
        chi = poly_add(chi, [(c * scale) % p for c in num], p)
    g = poly_gcd(chi, poly_deriv(chi, p), p)
    return (len(chi) - 1) - (len(g) - 1)


def run_suite5():
    t0 = time.perf_counter()
    p15, n15 = 15607, 15373
    G15 = find_gen_e7(p15, n15)
    beta15 = find_cube_root_unity(p15)
    Q_c = ec_mul(K_CANON_140, SECP_G, SECP_P)

    # 5A. Dedekind-Frobenius + Jordan 3-witness S_L monodromy proofs vs blocked controls
    # Blocked controls on F_{15607}
    f_mult = [(-1) % p15] + [0] * 15 + [1]  # x^16 - 1
    # Chebyshev T_16
    T_prev, T_cur = [1], [0, 1]
    for _ in range(15):
        T_nxt = poly_sub(poly_mul([0, 2], T_cur, p15), T_prev, p15)
        T_prev, T_cur = T_cur, T_nxt
    inv_tc = pow(T_cur[-1], -1, p15)
    f_cheb = [(c * inv_tc) % p15 for c in T_cur]
    f_add = poly_from_roots(list(range(16)), p15)
    # Z_3-symmetric 18-root polynomial on E_7(F_{15607})
    z3_roots = []
    for j in range(1, 7):
        xj = ec_mul(j, G15, p15)[0]
        z3_roots.extend([xj, (beta15 * xj) % p15, (beta15 * beta15 * xj) % p15])
    f_z3 = poly_from_roots(z3_roots, p15)

    ctrl_res = {}
    for name, poly_c, exp_morse in [("CTRL_MULT", f_mult, 1), ("CTRL_CHEB", f_cheb, 2), ("CTRL_ADD", f_add, 8), ("CTRL_Z3SYM", f_z3, 6)]:
        W1, W2, W3 = find_jordan_witnesses(poly_c, p15, max_c=250)
        mc = morse_crit_count(poly_c, p15)
        check(W2 is None, f"{name} has NO W2=(1,L-1) witness in c<=250 (imprimitive/blocked)")
        check(mc == exp_morse, f"{name} Morse critical values == {exp_morse} (got {mc})")
        ctrl_res[name] = {"W2_blocked": W2 is None, "max_c": 250, "morse_crit": f"{mc}/{len(poly_c)-2}"}

    # Unconditional S_L targets: monic orbifold polynomials U_7 (deg 8, psi_7(x) = 7 U_7(x^3))
    # and U_9 (deg 13, psi_9(x) = 9 x U_9(x^3)), plus degree-16 and degree-24 curve windows.
    x_p = [0, 1]
    y2_p = [7, 0, 0, 1]
    psi_p = [None] * 10
    psi_p[1] = [1]
    psi_p[2] = [2]  # factor y tracked by parity
    psi_p[3] = poly_mul([0, 3], [28, 0, 0, 1], p15)
    psi_p[4] = poly_mul([4], [(-392) % p15, 0, 0, 140, 0, 0, 1], p15)  # times y
    # Standard f_m where psi_m = f_m (m odd) and psi_m = y * f_m (m even):
    for m in range(5, 10):
        if m % 2 == 1:
            k = (m - 1) // 2
            t1 = poly_mul(psi_p[k + 2], poly_mul(psi_p[k], poly_mul(psi_p[k], psi_p[k], p15), p15), p15)
            t2 = poly_mul(psi_p[k - 1], poly_mul(psi_p[k + 1], poly_mul(psi_p[k + 1], psi_p[k + 1], p15), p15), p15)
            if k % 2 == 0:
                t1 = poly_mul(t1, poly_mul(y2_p, y2_p, p15), p15)
            else:
                t2 = poly_mul(t2, poly_mul(y2_p, y2_p, p15), p15)
            psi_p[m] = poly_sub(t1, t2, p15)
        else:
            k = m // 2
            t1 = poly_mul(psi_p[k + 2], poly_mul(psi_p[k - 1], psi_p[k - 1], p15), p15)
            t2 = poly_mul(psi_p[k - 2], poly_mul(psi_p[k + 1], psi_p[k + 1], p15), p15)
            num = poly_mul(psi_p[k], poly_sub(t1, t2, p15), p15)
            inv2 = pow(2, -1, p15)
            psi_p[m] = [(c * inv2) % p15 for c in num]
    # Extract U_7(u) from psi_7(x) = U_7(x^3) (deg 24 -> 8) and U_9(u) from psi_9(x) = x * U_9(x^3) (deg 40 -> 13)
    U7_u = [psi_p[7][3 * i] for i in range(9)]
    U7_u = [(c * pow(U7_u[-1], -1, p15)) % p15 for c in U7_u]
    U9_u = [psi_p[9][3 * i + 1] for i in range(14)]
    U9_u = [(c * pow(U9_u[-1], -1, p15)) % p15 for c in U9_u]

    F16_f15 = poly_from_roots([ec_mul(j, G15, p15)[0] for j in range(1, 17)], p15)
    F24_f15 = poly_from_roots([ec_mul(j, G15, p15)[0] for j in range(1, 25)], p15)
    F16_secp_idyn = poly_from_roots([ec_mul(j, SECP_G, SECP_P)[0] for j in range(1, 17)], SECP_P)
    F16_secp_canon = poly_from_roots([ec_add(Q_c, ec_mul(j, SECP_G, SECP_P), SECP_P)[0] for j in range(1, 17)], SECP_P)

    sl_res = {}
    for name, poly_t, p_t, do_morse in [
        ("U7_orbifold_deg8", U7_u, p15, True),
        ("U9_orbifold_deg13", U9_u, p15, True),
        ("E7_F15607_L16", F16_f15, p15, True),
        ("E7_F15607_L24", F24_f15, p15, True),
        ("E7_Fp256_Idyn_L16", F16_secp_idyn, SECP_P, True),
        ("E7_Fp256_Canon_L16", F16_secp_canon, SECP_P, True),
    ]:
        W1, W2, W3 = find_jordan_witnesses(poly_t, p_t, max_c=250)
        check(W1 is not None and W2 is not None and W3 is not None, f"{name} Gal == S_L certified by (W1, W2, W3)")
        mc = morse_crit_count(poly_t, p_t) if do_morse else None
        if do_morse:
            check(mc == len(poly_t) - 2, f"{name} strictly Morse ({mc}/{len(poly_t)-2})")
        sl_res[name] = {"deg": len(poly_t) - 1, "W1": W1, "W2": W2, "W3": W3, "morse_crit": f"{mc}/{len(poly_t)-2}" if do_morse else "skipped_deg24"}

    # 5B. Elliptic-Barnes Superfactorial Formula (150/150 matches) & Discriminant Telescoping (14/14)
    barnes_res = {}
    for label, p_c, G_c in [("F_15607", p15, G15), ("F_p256", SECP_P, SECP_G)]:
        psi = division_polys_at_P(G_c, 45, p_c)
        # Superfactorial Psi_K! = prod_{m=1}^K psi_m(G)
        sup = [1] * 46
        for m in range(1, 46):
            sup[m] = (sup[m - 1] * psi[m]) % p_c
        xs = [None] + [ec_mul(m, G_c, p_c)[0] for m in range(1, 30)]
        matches = 0
        for L in range(2, 17):
            FL = poly_from_roots(xs[1:L + 1], p_c)
            for K in range(L + 1, L + 11):
                lhs = poly_eval(FL, xs[K], p_c)
                sgn = (-1) if (L % 2 == 1) else 1
                num = (sgn * sup[K + L]) % p_c
                den = (pow(psi[K], 2 * L + 1, p_c) * pow(sup[L], 2, p_c) * sup[K - L - 1]) % p_c
                rhs = (num * pow(den, -1, p_c)) % p_c
                if lhs == rhs:
                    matches += 1
        check(matches == 150, f"{label} Elliptic-Barnes superfactorial {matches}/150 exact")
        # Discriminant telescoping Disc(F_{L+1}) == Disc(F_L) * F_L(x([L+1]G))^2 for L = 2..15 (14/14)
        def disc_from_roots(rts):
            d_val = 1
            for i in range(len(rts)):
                for j in range(i + 1, len(rts)):
                    diff = (rts[i] - rts[j]) % p_c
                    d_val = (d_val * diff * diff) % p_c
            return d_val
        disc_ok = 0
        for L in range(2, 16):
            dL = disc_from_roots(xs[1:L + 1])
            dL1 = disc_from_roots(xs[1:L + 2])
            FL_val = poly_eval(poly_from_roots(xs[1:L + 1], p_c), xs[L + 1], p_c)
            if dL1 == (dL * FL_val * FL_val) % p_c:
                disc_ok += 1
        check(disc_ok == 14, f"{label} Discriminant telescoping {disc_ok}/14 exact")
        barnes_res[label] = {"superfactorial_matches": f"{matches}/150", "disc_telescoping": f"{disc_ok}/14"}

    return {
        "blocked_controls": ctrl_res,
        "proved_full_SL": sl_res,
        "elliptic_barnes_and_disc": barnes_res,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def main():
    t_start = time.perf_counter()
    print("=== Paper XXXV Non-Circular Verifier (python3 -O safe, 0 bare asserts) ===")
    r0 = run_suite0()
    print(f"[Suite 0] Curve invariants verified ({r0['elapsed_s']}s)")
    r1 = run_suite1()
    print(f"[Suite 1] Sigma RO-ABP, Bell Odd-Channels, & Frobenius-Cauchy verified ({r1['elapsed_s']}s)")
    r2 = run_suite2()
    print(f"[Suite 2] Grassmannian Gr(2,4/5/6), Pole-Lock, & 12M-1 verified ({r2['elapsed_s']}s)")
    r3 = run_suite3()
    print(f"[Suite 3] Plucker C(2k,k)->2k^2, Hodge-Radical, Chained Fibers, & Cayley-Salmon verified ({r3['elapsed_s']}s)")
    r4 = run_suite4()
    print(f"[Suite 4] Buchsbaum-Eisenbud M_5, S_5 V_4 Rank-15 / S_4^(y), & Lax/QRT verified ({r4['elapsed_s']}s)")
    r5 = run_suite5()
    print(f"[Suite 5] Full S_L Monodromy, Elliptic-Barnes Superfactorial, & Morse verified ({r5['elapsed_s']}s)")

    total_s = round(time.perf_counter() - t_start, 4)
    all_passed = (CHECKS_FAILED == 0)
    receipt = {
        "paper": "Paper XXXV: Weierstrass Sigma RO-ABPs, Grassmannian-Division Folding, Plucker Collapse, Buchsbaum-Eisenbud Pfaffians, Elliptic Lax Pairs, and Full Symmetric Monodromy",
        "python_version": sys.version.split()[0],
        "all_passed": all_passed,
        "checks_passed": CHECKS_PASSED,
        "checks_failed": CHECKS_FAILED,
        "failures": FAILURES,
        "total_elapsed_s": total_s,
        "suite0_invariants": r0,
        "suite1_roabp_and_frobenius_cauchy": r1,
        "suite2_grassmannian_and_pole_lock": r2,
        "suite3_plucker_hodge_chained_and_cayley_salmon": r3,
        "suite4_buchsbaum_eisenbud_semaev_and_lax_qrt": r4,
        "suite5_monodromy_barnes_and_morse": r5,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sigma_roabp_plucker_grassmannian_monodromy_receipt.json")
    with open(out_path, "w") as f:
        json.dump(receipt, f, indent=2)
    print(f"\nALL_PASSED={all_passed} | CHECKS={CHECKS_PASSED}/{CHECKS_PASSED + CHECKS_FAILED} | TOTAL={total_s}s")
    print(f"Receipt written to: {out_path}")
    if not all_passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
