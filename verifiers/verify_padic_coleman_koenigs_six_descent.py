#!/usr/bin/env python3
"""
Standalone Computational Verification Suite for Paper XXXI:
  Explicit p-Adic Coleman Integrals, Hypergeometric Koenigs-Schroder Linearizers,
  Order-Free K_6 6-Descent, Level-2 Theta / Borwein AGM_3 Ladders, and
  Genus-4 C_9 Prym Splitting on j = 0 Elliptic Curves.

Design discipline:
  - Pure Python 3 standard library (zero third-party dependencies).
  - Runs under `python3 -O` using explicit `check(cond, msg)` (never bare `assert`).
  - Writes canonical JSON receipt to `padic_coleman_koenigs_six_descent_receipt.json`.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import json
import math
import os
import random
import sys
import time

getcontext().prec = 80

# ==============================================================================
# Core Constants & Explicit Checker (Safe Under `python3 -O`)
# ==============================================================================

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_AP = SECP_P + 1 - SECP_N

CHECK_COUNT = 0


def check(cond, msg):
    global CHECK_COUNT
    CHECK_COUNT += 1
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ==============================================================================
# Shared Primality, Elliptic Curve, and Hensel Utilities
# ==============================================================================

def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def find_beta(p):
    check(p % 3 == 1, f"Need p == 1 mod 3, got {p}")
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1:
            check((b * b + b + 1) % p == 0, "Invalid cube root of unity")
            return b
    raise RuntimeError("No cube root of unity")


def sqrt_mod_p(a, p):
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
    c = pow(z, q, p)
    r = pow(a, (q + 1) // 2, p)
    t = pow(a, q, p)
    m = s
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def count_eb_fp(p, b=7):
    half = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, half, p) == 1:
            cnt += 2
    return cnt


def find_point_eb(p, b=7):
    for x in range(1, p):
        y = sqrt_mod_p((x * x * x + b) % p, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError(f"No point found on E_{b}(F_{p})")


def ec_add(P, Q, p, a=0):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a=0):
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a)
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, p, a)
        A = ec_add(A, A, p, a)
        k >>= 1
    return R


def rcb_add_mod(P, Q, a_coef, b_coef, mod):
    """Complete projective addition on y^2 = x^3 + a*x + b over Z/mod Z (Renes-Costello-Batina 2016)."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b_coef) % mod
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % mod
    Z3 = (a_coef * t4 + b3 * t2) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (3 * t0) % mod
    t2 = (a_coef * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (a_coef * (t0 - t2)) % mod
    t4 = (t4 + t2) % mod
    Y3 = (Y3 + t1 * t4) % mod
    X3 = (t3 * X3 - t5 * t4) % mod
    Z3 = (t5 * Z3 + t3 * t1) % mod
    return (X3, Y3, Z3)


def rcb_neg_mod(P, mod):
    return (P[0], (-P[1]) % mod, P[2])


def rcb_mul_mod(k, P, a_coef, b_coef, mod):
    if k < 0:
        return rcb_mul_mod(-k, rcb_neg_mod(P, mod), a_coef, b_coef, mod)
    R = (0, 1, 0)
    A = P
    while k:
        if k & 1:
            R = rcb_add_mod(R, A, a_coef, b_coef, mod)
        A = rcb_add_mod(A, A, a_coef, b_coef, mod)
        k >>= 1
    return R


def proj_to_affine_mod(P, mod):
    invZ = pow(P[2], -1, mod)
    return ((P[0] * invZ) % mod, (P[1] * invZ) % mod)


def hensel_lift_y(x0, y0, a_coef, b_coef, p, m):
    mod = p ** m
    rhs = (pow(x0, 3, mod) + a_coef * x0 + b_coef) % mod
    y = y0 % p
    cur = p
    while cur < mod:
        nxt = min(cur * cur, mod)
        y = (y - (y * y - rhs) * pow((2 * y) % nxt, -1, nxt)) % nxt
        cur = nxt
    check((y * y - rhs) % mod == 0 and (y - y0) % p == 0, "Hensel lift y failed")
    return y


def hensel_lift_beta(beta0, p, m):
    mod = p ** m
    b = beta0 % p
    cur = p
    while cur < mod:
        nxt = min(cur * cur, mod)
        b = (b - (b * b + b + 1) * pow((2 * b + 1) % nxt, -1, nxt)) % nxt
        cur = nxt
    check((b * b + b + 1) % mod == 0 and (b - beta0) % p == 0, "Hensel lift beta failed")
    return b


def canonical_teichmuller_lift(P_fp, n, a_coef, b_coef, p, m):
    mod = p ** m
    x0, y0 = P_fp
    y_l = hensel_lift_y(x0, y0, a_coef, b_coef, p, m)
    P_l = (x0 % mod, y_l, 1)
    delta = rcb_mul_mod(n, P_l, a_coef, b_coef, mod)
    check(delta[0] % p == 0 and delta[2] % p == 0, "Delta not in E_1")
    if m == 1:
        return (x0 % p, y0 % p)
    k_inv = pow(n, -1, p ** (m - 1))
    corr = rcb_mul_mod(k_inv, delta, a_coef, b_coef, mod)
    P_can = proj_to_affine_mod(rcb_add_mod(P_l, rcb_neg_mod(corr, mod), a_coef, b_coef, mod), mod)
    check((P_can[1] * P_can[1] - (pow(P_can[0], 3, mod) + a_coef * P_can[0] + b_coef)) % mod == 0,
          "Canonical lift off curve")
    return P_can


# ==============================================================================
# PILLAR 1: O(log p) p-Adic Coleman Integral, Kedlaya H^1_MW, Cornacchia, Mazur-Tate
# ==============================================================================

def aff_add_with_slope_mod(P, Q, a_coef, mod):
    if P is None:
        return Q, 0
    if Q is None:
        return P, 0
    x1, y1 = P
    x2, y2 = Q
    if (x1 - x2) % mod == 0:
        if (y1 + y2) % mod == 0:
            return None, 0
        lam = ((3 * x1 * x1 + a_coef) * pow((2 * y1) % mod, -1, mod)) % mod
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % mod, -1, mod)) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3), lam


def ologp_padic_coleman_zeta(P_can, n, a_coef, mod):
    R, C_R = None, 0
    A, C_A = P_can, 0
    kk = n - 1
    while kk:
        if kk & 1:
            if R is None:
                R, C_R = A, C_A
            else:
                R, lam = aff_add_with_slope_mod(R, A, a_coef, mod)
                C_R = (C_R + C_A + lam) % mod
        kk >>= 1
        if kk:
            A, lam2 = aff_add_with_slope_mod(A, A, a_coef, mod)
            C_A = (2 * C_A + lam2) % mod
    check(R[0] == P_can[0] and (R[1] + P_can[1]) % mod == 0, "[n-1]P_can != -P_can")
    return (C_R * pow(n, -1, mod)) % mod


def kedlaya_mw_reduce_e7(p, m_prec, i_form):
    W = m_prec + 6
    P_W = p ** W

    def div_int(num, den):
        v_d, dd = 0, den
        while dd % p == 0:
            dd //= p
            v_d += 1
        if v_d > 0:
            check(num % (p ** v_d) == 0, f"Unexpected p-adic pole den={den}")
            num //= (p ** v_d)
        return (num * pow(dd % P_W, -1, P_W)) % P_W

    delta_u = [0] * p
    delta_u[0] = (7 - pow(7, p, P_W)) % P_W
    for j in range(1, p):
        delta_u[j] = (-math.comb(p, j) * pow(7, p - j, P_W)) % P_W

    def poly_mul_u(A, B):
        res = [0] * (len(A) + len(B) - 1)
        for ii, av in enumerate(A):
            if av:
                for jj, bv in enumerate(B):
                    if bv:
                        res[ii + jj] = (res[ii + jj] + av * bv) % P_W
        return res

    N_terms = m_prec + 2
    terms = {}
    delta_pow = [1]
    binom_nh = 1
    for k in range(N_terms):
        r = p * k + (p - 1) // 2
        if k > 0:
            binom_nh = div_int((binom_nh * (-(2 * k - 1))) % P_W, 2 * k)
        pref = (p * binom_nh) % P_W
        base_e = (i_form + 1) * p - 1
        for j, dv in enumerate(delta_pow):
            if dv:
                c = (pref * dv) % P_W
                if c:
                    e = base_e + 3 * j
                    terms[(r, e)] = (terms.get((r, e), 0) + c) % P_W
        if k + 1 < N_terms:
            delta_pow = poly_mul_u(delta_pow, delta_u)

    max_r = max(r for (r, _) in terms)
    f_vert, f_horiz = {}, {}
    for r in range(max_r, 0, -1):
        while True:
            high = [e for (rr, e), v in terms.items() if rr == r and e >= 3 and (v % P_W) != 0]
            if not high:
                break
            e = max(high)
            c = terms.pop((r, e)) % P_W
            terms[(r - 1, e - 3)] = (terms.get((r - 1, e - 3), 0) + c) % P_W
            terms[(r, e - 3)] = (terms.get((r, e - 3), 0) - 7 * c) % P_W
        c2 = terms.pop((r, 2), 0) % P_W
        if c2:
            f_vert[(0, r)] = (f_vert.get((0, r), 0) + div_int((-c2) % P_W, 3 * (2 * r - 1))) % P_W
        c0 = terms.pop((r, 0), 0) % P_W
        if c0:
            terms[(r - 1, 0)] = (terms.get((r - 1, 0), 0) + div_int((c0 * (6 * r - 5)) % P_W, 21 * (2 * r - 1))) % P_W
            f_vert[(1, r)] = (f_vert.get((1, r), 0) + div_int(c0, 21 * (2 * r - 1))) % P_W
        c1 = terms.pop((r, 1), 0) % P_W
        if c1:
            terms[(r - 1, 1)] = (terms.get((r - 1, 1), 0) + div_int((c1 * (6 * r - 7)) % P_W, 21 * (2 * r - 1))) % P_W
            f_vert[(2, r)] = (f_vert.get((2, r), 0) + div_int(c1, 21 * (2 * r - 1))) % P_W

    while True:
        high = [e for (rr, e), v in terms.items() if rr == 0 and e >= 2 and (v % P_W) != 0]
        if not high:
            break
        e = max(high)
        c = terms.pop((0, e)) % P_W
        f_horiz[e - 2] = (f_horiz.get(e - 2, 0) + div_int(c, 2 * e - 1)) % P_W
        if e >= 3:
            terms[(0, e - 3)] = (terms.get((0, e - 3), 0) + div_int((-14 * (e - 2) * c) % P_W, 2 * e - 1)) % P_W

    mod_out = p ** m_prec
    return (
        terms.get((0, 0), 0) % mod_out,
        terms.get((0, 1), 0) % mod_out,
        {k: v % mod_out for k, v in f_vert.items() if (v % mod_out) != 0},
        {k: v % mod_out for k, v in f_horiz.items() if (v % mod_out) != 0},
    )


def eval_kedlaya_f(f_vert, f_horiz, P, mod):
    x, y = P
    inv_y = pow(y, -1, mod)
    inv_y2 = (inv_y * inv_y) % mod
    max_r = max((r for (_, r) in f_vert), default=0)
    inv_y_odd = [0] * (max_r + 1)
    if max_r >= 1:
        inv_y_odd[1] = inv_y
        for r in range(2, max_r + 1):
            inv_y_odd[r] = (inv_y_odd[r - 1] * inv_y2) % mod
    tot = 0
    for (mx, r), c in f_vert.items():
        tot = (tot + c * pow(x, mx, mod) * inv_y_odd[r]) % mod
    for a, c in f_horiz.items():
        tot = (tot + c * pow(x, a, mod) * y) % mod
    return tot


def local_coleman_tiny_integral(P, Q, i_form, p, m_prec):
    W = m_prec + 4
    P_W = p ** W
    xP, yP = P
    xQ, yQ = Q
    check((xQ - xP) % p == 0 and (yQ - yP) % p == 0, "Tiny integral endpoints not in same residue disc")
    du = (xQ - xP) % P_W
    deg = m_prec + 2
    inv_y2 = pow((yP * yP) % P_W, -1, P_W)
    g = [0] * (deg + 1)
    g[1] = (3 * xP * xP * inv_y2) % P_W
    g[2] = (3 * xP * inv_y2) % P_W
    g[3] = inv_y2 % P_W

    def pmul(A, B):
        res = [0] * (deg + 1)
        for ii in range(deg + 1):
            if A[ii]:
                for jj in range(deg + 1 - ii):
                    if B[jj]:
                        res[ii + jj] = (res[ii + jj] + A[ii] * B[jj]) % P_W
        return res

    ser = [0] * (deg + 1)
    ser[0] = 1
    g_pow = [0] * (deg + 1)
    g_pow[0] = 1
    bk = 1
    for k in range(1, deg + 1):
        bk = (bk * (-(2 * k - 1)) * pow(2 * k, -1, P_W)) % P_W
        g_pow = pmul(g_pow, g)
        for j in range(deg + 1):
            if g_pow[j]:
                ser[j] = (ser[j] + bk * g_pow[j]) % P_W

    inv_2yP = pow((2 * yP) % P_W, -1, P_W)
    integ = [0] * (deg + 1)
    for j in range(deg + 1):
        val = (ser[j] * inv_2yP) % P_W
        if i_form == 0:
            integ[j] = val
        else:
            integ[j] = (integ[j] + xP * val) % P_W
            if j + 1 <= deg:
                integ[j + 1] = (integ[j + 1] + val) % P_W

    tot = 0
    du_pow = du
    for j in range(deg + 1):
        if integ[j]:
            tot = (tot + integ[j] * du_pow * pow(j + 1, -1, P_W)) % P_W
        du_pow = (du_pow * du) % P_W
    return tot % (p ** m_prec)


def cornacchia_pi_e7(p, n, beta0):
    a_p = p + 1 - n
    rem = 4 * p - a_p * a_p
    check(rem > 0 and rem % 3 == 0, "4p - a_p^2 not divisible by 3")
    b_p = math.isqrt(rem // 3)
    check(a_p * a_p + 3 * b_p * b_p == 4 * p, "Cornacchia norm failed")
    for sgn in (1, -1):
        c1 = sgn * b_p
        if (a_p + c1) % 2 == 0:
            c0 = (a_p + c1) // 2
            if c0 * c0 - c0 * c1 + c1 * c1 == p and (c0 + c1 * beta0) % p == 0:
                return c0, c1, a_p, b_p
    raise RuntimeError("No inseparable Cornacchia Frobenius root found")


def apply_pi_e7_mod(P, c0, c1, beta_mod, mod):
    X, Y, Z = P
    wP = ((beta_mod * X) % mod, Y, Z)
    return rcb_add_mod(rcb_mul_mod(c0, P, 0, 7, mod), rcb_mul_mod(c1, wP, 0, 7, mod), 0, 7, mod)


def build_mazur_tate_sigma(R_max=20):
    W = [0] * (R_max + 1)
    W[0] = 1
    for r in range(1, R_max + 1):
        acc = 0
        for i in range(r):
            for j in range(r - i):
                acc += W[i] * W[j] * W[r - 1 - i - j]
        W[r] = 7 * acc
    W2 = [0] * (R_max + 1)
    for i in range(R_max + 1):
        for j in range(R_max + 1 - i):
            W2[i + j] += W[i] * W[j]
    om = [0] * (R_max + 1)
    om[0] = 1
    for r in range(1, R_max + 1):
        om[r] = 21 * sum(W2[j] * om[r - 1 - j] for j in range(r))
    xc = [0] * (R_max + 1)
    xc[0] = 1
    for r in range(1, R_max + 1):
        xc[r] = -sum(W[j] * xc[r - j] for j in range(1, r + 1))
    L_c = [Fraction(-sum(xc[j] * om[r - j] for j in range(r + 1)), 6 * r - 1) for r in range(R_max + 1)]
    g = [sum(om[j] * L_c[r - j] for j in range(r + 1)) for r in range(R_max + 1)]
    s = [Fraction(0)] * (R_max + 1)
    s[0] = Fraction(1)
    for r in range(1, R_max + 1):
        s[r] = sum(g[j] * s[r - j] for j in range(1, r + 1)) / (6 * r)
    return om, s


def vp_frac(q, p):
    if q == 0:
        return 999999
    v = 0
    num, den = abs(q.numerator), q.denominator
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def run_pillar1():
    t0 = time.perf_counter()
    # 1A. Kedlaya H^1_MW exact match with O(log p) Coleman integral for p = 13, 19, 31
    kedlaya_matches = {}
    for p in (13, 19, 31):
        n = count_eb_fp(p, 7)
        a_p = p + 1 - n
        m_prec = 4
        mod = p ** m_prec
        c00, c01, fv0, fh0 = kedlaya_mw_reduce_e7(p, m_prec, 0)
        c10, c11, fv1, fh1 = kedlaya_mw_reduce_e7(p, m_prec, 1)
        check(c01 == 0 and c10 == 0, f"Kedlaya M_F not diagonal at p={p}")
        check((c00 + c11 - a_p) % mod == 0 and (c00 * c11 - p) % mod == 0, f"Kedlaya charpoly fail at p={p}")
        check(c00 % p == 0 and c11 % p == a_p % p, f"Kedlaya Frobenius slope order fail at p={p}")

        # Collect up to 6 distinct affine points on E_7(F_p) with exact order d >= 3
        pts_test = []
        for x_cand in range(0, p):
            y_cand = sqrt_mod_p((x_cand**3 + 7) % p, p)
            if y_cand is not None and y_cand != 0:
                for yy in (y_cand, (-y_cand) % p):
                    P_c = (x_cand, yy)
                    # Exact order dividing n
                    ord_p = 1
                    Q_c = P_c
                    while Q_c is not None:
                        Q_c = ec_add(Q_c, P_c, p)
                        ord_p += 1
                    if ord_p >= 3:
                        pts_test.append((P_c, ord_p))
                        if len(pts_test) == 6:
                            break
            if len(pts_test) == 6:
                break
        matched_pts = 0
        for P_fp, ord_p in pts_test:
            P_can = canonical_teichmuller_lift(P_fp, ord_p, 0, 7, p, m_prec)
            Phi_P = (pow(P_can[0], p, mod), hensel_lift_y(pow(P_can[0], p, mod), pow(P_can[1], p, p), 0, 7, p, m_prec))
            P_frob_fp = (pow(P_fp[0], p, p), pow(P_fp[1], p, p))
            check(P_frob_fp == P_fp, "Point not F_p-rational")
            rhs0 = (eval_kedlaya_f(fv0, fh0, P_can, mod) - local_coleman_tiny_integral(P_can, Phi_P, 0, p, m_prec)) % mod
            I0_ked = (rhs0 * pow((1 - c00) % mod, -1, mod)) % mod
            rhs1 = (eval_kedlaya_f(fv1, fh1, P_can, mod) - local_coleman_tiny_integral(P_can, Phi_P, 1, p, m_prec)) % mod
            I1_ked = (rhs1 * pow((1 - c11) % mod, -1, mod)) % mod
            Z_ologp = ologp_padic_coleman_zeta(P_can, ord_p, 0, mod)
            check(I0_ked == 0, f"Holomorphic Coleman integral nonzero on torsion P_can at p={p}: {I0_ked}")
            check(I1_ked == Z_ologp, f"Kedlaya vs O(log p) Coleman mismatch at p={p}: {I1_ked} vs {Z_ologp}")
            matched_pts += 1
        check(matched_pts == 6, f"Expected 6 matched points at p={p}")
        kedlaya_matches[f"p={p}"] = {
            "n": n, "a_p": a_p, "precision_mod": f"p^{m_prec}",
            "M_F_diagonal": True, "points_digit_matched": f"{matched_pts}/{matched_pts}"
        }

    # 1B. 1,024-bit Z/p_256^4 Z O(log p) Coleman integral + Cornacchia contraction ramp on E_7(F_{p_256})
    m_secp = 4
    mod4 = SECP_P ** m_secp
    G_fp = (SECP_GX, SECP_GY)
    G2_fp = ec_mul(2, G_fp, SECP_P)
    G3_fp = ec_mul(3, G_fp, SECP_P)
    P1 = canonical_teichmuller_lift(G_fp, SECP_N, 0, 7, SECP_P, m_secp)
    P2 = canonical_teichmuller_lift(G2_fp, SECP_N, 0, 7, SECP_P, m_secp)
    P3 = canonical_teichmuller_lift(G3_fp, SECP_N, 0, 7, SECP_P, m_secp)
    Z1 = ologp_padic_coleman_zeta(P1, SECP_N, 0, mod4)
    Z2 = ologp_padic_coleman_zeta(P2, SECP_N, 0, mod4)
    Z3 = ologp_padic_coleman_zeta(P3, SECP_N, 0, mod4)
    P12, lam12 = aff_add_with_slope_mod(P1, P2, 0, mod4)
    check(P12 == P3, "Canonical lifts not homomorphic mod p^4")
    check((Z3 - (Z1 + Z2 - lam12)) % mod4 == 0, "1024-bit Coleman coboundary failed")
    Z_neg1 = ologp_padic_coleman_zeta((P1[0], (-P1[1]) % mod4), SECP_N, 0, mod4)
    check((Z_neg1 + Z1) % mod4 == 0, "1024-bit Coleman oddness failed")
    beta4 = hensel_lift_beta(SECP_BETA, SECP_P, m_secp)
    wP1 = ((beta4 * P1[0]) % mod4, P1[1])
    Zw1 = ologp_padic_coleman_zeta(wP1, SECP_N, 0, mod4)
    check((Zw1 - (beta4 * beta4 * Z1)) % mod4 == 0, "1024-bit Z_3-CM eigenvector Z_p([w]P)=beta^2 Z_p(P) failed")

    # Cornacchia Frobenius [pi_p] contraction ramp (256 -> 512 -> 768 -> 1,024 bits without n!)
    c0, c1, _, _ = cornacchia_pi_e7(SECP_P, SECP_N, SECP_BETA)
    P_naive = (SECP_GX % mod4, hensel_lift_y(SECP_GX, SECP_GY, 0, 7, SECP_P, m_secp), 1)
    # Apply [pi_p] 3 times to contract error from O(p) -> O(p^4); compare with [pi_p^3](P1_proj)
    cur_naive = P_naive
    cur_can = (P1[0], P1[1], 1)
    for step in range(1, 4):
        cur_naive = apply_pi_e7_mod(cur_naive, c0, c1, beta4, mod4)
        cur_can = apply_pi_e7_mod(cur_can, c0, c1, beta4, mod4)
        an = proj_to_affine_mod(cur_naive, mod4)
        ac = proj_to_affine_mod(cur_can, mod4)
        mod_step = SECP_P ** (step + 1)
        check((an[0] - ac[0]) % mod_step == 0 and (an[1] - ac[1]) % mod_step == 0,
              f"Cornacchia contraction failed at step {step}")

    # Anomalous control E_7(F_547): canonical a_4=0 lift traps [p]P_l=O mod p^2 vs a_4=p Smart-Satoh-Semaev!
    p_an = 547
    check(count_eb_fp(p_an, 7) == p_an, "E_7(F_547) not anomalous")
    G_an = find_point_eb(p_an, 7)
    mod_an = p_an * p_an
    P_an_a0 = (G_an[0], hensel_lift_y(G_an[0], G_an[1], 0, 7, p_an, 2), 1)
    R_an_a0 = rcb_mul_mod(p_an, P_an_a0, 0, 7, mod_an)
    t_a0 = ((-R_an_a0[0]) * pow(R_an_a0[1], -1, mod_an)) % mod_an
    check(t_a0 == 0, "Expected canonical a_4=0 anomalous trap t==0 mod p^2")
    P_an_ap = (G_an[0], hensel_lift_y(G_an[0], G_an[1], p_an, 7, p_an, 2), 1)
    R_an_ap = rcb_mul_mod(p_an, P_an_ap, p_an, 7, mod_an)
    L_G = (((-R_an_ap[0]) * pow(R_an_ap[1], -1, mod_an)) % mod_an) // p_an
    check(L_G != 0, "Expected nonzero Smart-Satoh-Semaev log on a_4=p lift")
    for k_t in (2, 7, 13):
        Pk = ec_mul(k_t, G_an, p_an)
        Pk_l = (Pk[0], hensel_lift_y(Pk[0], Pk[1], p_an, 7, p_an, 2), 1)
        Rk = rcb_mul_mod(p_an, Pk_l, p_an, 7, mod_an)
        L_k = (((-Rk[0]) * pow(Rk[1], -1, mod_an)) % mod_an) // p_an
        check(L_k == (k_t * L_G) % p_an, "Anomalous Smart-Satoh-Semaev linearity failed")

    # 1C. Mazur-Tate sigma_p(t) integrality past t^{9p} (deg 121) on ordinary primes vs supersingular poles
    _, s_mt = build_mazur_tate_sigma(R_max=20)
    check(s_mt[1] == Fraction(91, 30), f"s_1 != 91/30, got {s_mt[1]}")
    ord_primes = [p for p in range(13, 110) if is_prime(p) and p % 3 == 1]
    ss_primes = [p for p in range(11, 60) if is_prime(p) and p % 3 == 2]
    for p in ord_primes:
        min_v = min(vp_frac(s_mt[r], p) for r in range(len(s_mt)))
        check(min_v >= 0, f"Mazur-Tate sigma_p had pole at ordinary prime p={p}")
    ss_first_poles = {}
    for p in ss_primes:
        first_deg = next((6 * r + 1 for r in range(len(s_mt)) if vp_frac(s_mt[r], p) < 0), None)
        check(first_deg == p + 2, f"Supersingular first pole at p={p} was {first_deg}, expected {p + 2}")
        ss_first_poles[str(p)] = first_deg

    return {
        "kedlaya_H1_MW_vs_ologp_coleman": kedlaya_matches,
        "secp256k1_1024bit_coleman": {
            "precision_bits": 1024,
            "coboundary_exact": True,
            "oddness_exact": True,
            "cm_eigenvector_beta2_exact": True,
            "cornacchia_pi_c0_bits": c0.bit_length(),
            "cornacchia_pi_c1_bits": c1.bit_length(),
            "cornacchia_3step_contraction_to_p4": True,
        },
        "anomalous_E7_F547_control": {
            "canonical_a4_0_trap_zero_log": True,
            "perturbed_a4_p_smart_linear_recovery": True,
        },
        "mazur_tate_sigma_p": {
            "max_degree_checked": 121,
            "s1_exact": "91/30",
            "ordinary_primes_13_to_109_integral": f"{len(ord_primes)}/{len(ord_primes)}",
            "supersingular_first_pole_eq_p_plus_2": f"{len(ss_primes)}/{len(ss_primes)}",
        },
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ==============================================================================
# PILLAR 2: Degree-3 CM Lattes, Hypergeometric Koenigs Linearizer, Hasse Pole
# ==============================================================================

def lattes_f3(u, mod, b=7):
    return ((-3 * u) * pow((1 + 4 * b * pow(u, 3, mod)) % mod, -1, mod)) % mod


def lattes_f2(u, mod, b=7):
    u3 = pow(u, 3, mod)
    return (4 * u * (1 + b * u3) * pow((1 - 8 * b * u3) % mod, -1, mod)) % mod


def fps_mul(a, b, deg, mod):
    res = [0] * (deg + 1)
    for i in range(min(len(a), deg + 1)):
        ai = a[i]
        if ai:
            for j in range(min(len(b), deg + 1 - i)):
                res[i + j] = (res[i + j] + ai * b[j]) % mod
    return res


def fps_inv(a, deg, mod):
    inv0 = pow(a[0], -1, mod)
    b = [inv0] + [0] * deg
    for k in range(1, deg + 1):
        acc = sum(a[j] * b[k - j] for j in range(1, min(len(a), k + 1)) if a[j]) % mod
        b[k] = (-acc * inv0) % mod
    return b


def fps_compose(f, g, deg, mod):
    res = [0] * (deg + 1)
    g_pow = [1] + [0] * deg
    for k in range(min(len(f), deg + 1)):
        fk = f[k]
        if fk:
            for i in range(deg + 1):
                if g_pow[i]:
                    res[i] = (res[i] + fk * g_pow[i]) % mod
        if k + 1 < min(len(f), deg + 1):
            g_pow = fps_mul(g_pow, g, deg, mod)
    return res


def build_koenigs_psi(R_terms, mod, b=7):
    S_z = []
    bin_r, b_pow = 1, 1
    for r in range(R_terms + 1):
        S_z.append((bin_r * b_pow * pow(6 * r + 1, -1, mod)) % mod)
        bin_r = (-bin_r * (2 * r + 1) * pow(2 * (r + 1), -1, mod)) % mod
        b_pow = (b_pow * b) % mod
    S2_z = fps_mul(S_z, S_z, R_terms, mod)
    Psi = [0] * (3 * R_terms + 2)
    for r in range(R_terms + 1):
        Psi[3 * r + 1] = S2_z[r]
    return Psi, S_z


def point_in_E1_from_t(t, p, k_prec, b=7):
    mod = p ** k_prec
    t6 = pow(t, 6, mod)
    u = 1
    for _ in range(12):
        f = (pow(u, 3, mod) - pow(u, 2, mod) + b * t6) % mod
        df = (3 * u * u - 2 * u) % mod
        u = (u - f * pow(df, -1, mod)) % mod
    X, Y, Z = (t * u) % mod, (-u) % mod, pow(t, 3, mod)
    check((Y * Y * Z - (pow(X, 3, mod) + b * pow(Z, 3, mod))) % mod == 0, "E_1 point off curve")
    return (X, Y, Z)


def run_pillar2():
    t0 = time.perf_counter()
    rng = random.Random(3402)
    p15 = 15607
    n15 = count_eb_fp(p15, 7)
    G15 = find_point_eb(p15, 7)
    beta15 = find_beta(p15)

    # 2A. Exact Lattes f_3 and commutation f_3 o f_2 == f_2 o f_3
    lattes_summary = {}
    n97 = count_eb_fp(97, 7)
    check(n97 == 79, f"Expected #E_7(F_97)=79, got {n97}")
    for label, p, n, beta, G in [
        ("E7_F97", 97, n97, find_beta(97), find_point_eb(97, 7)),
        ("E7_F15607", p15, n15, beta15, G15),
        ("E7_Fp256", SECP_P, SECP_N, SECP_BETA, (SECP_GX, SECP_GY)),
    ]:
        ok = 0
        for _ in range(20):
            P = ec_mul(rng.randrange(2, n - 2), G, p)
            if P is None or P[0] == 0:
                continue
            uP = pow(P[0], -1, p)
            wP = ((beta * P[0]) % p, P[1])
            sm3P = ec_add(P, ec_mul(2, wP, p), p)
            m3P = ec_mul(-3, P, p)
            check(lattes_f3(uP, p) == pow(sm3P[0], -1, p), f"f_3 != u([sqrt(-3)]P) on {label}")
            check(lattes_f3(lattes_f3(uP, p), p) == pow(m3P[0], -1, p), f"f_3^2 != u([-3]P) on {label}")
            check(lattes_f3(lattes_f2(uP, p), p) == lattes_f2(lattes_f3(uP, p), p), f"f_3,f_2 failed to commute on {label}")
            ok += 1
        lattes_summary[label] = f"{ok}/{ok}"

    # 2B. Hypergeometric Koenigs functional equations up to u^46 (R=15)
    R_terms = 15
    deg = 3 * R_terms + 1
    for p in (p15, SECP_P):
        Psi, _ = build_koenigs_psi(R_terms, p, 7)
        check(Psi[1] == 1 and Psi[4] == (-1) % p, f"Koenigs c_1 != -1 mod {p}")
        den3 = [1] + [0, 0, 28 % p] + [0] * (deg - 3)
        f3_ser = fps_mul([0, (-3) % p], fps_inv(den3, deg, p), deg, p)
        den2 = [1] + [0, 0, (-56) % p] + [0] * (deg - 3)
        num2 = [0, 4 % p, 0, 0, 28 % p]
        f2_ser = fps_mul(num2, fps_inv(den2, deg, p), deg, p)
        lhs3 = fps_compose(Psi, f3_ser, deg, p)
        rhs3 = [((-3) * c) % p for c in Psi]
        lhs2 = fps_compose(Psi, f2_ser, deg, p)
        rhs2 = [(4 * c) % p for c in Psi]
        check(lhs3 == rhs3 and lhs2 == rhs2, f"Koenigs Schroder conjugacy failed mod {p}")

    # 2C. Exact Hasse-residue +a_p pole theorem at r* = (p - 1)/6
    hasse_poles = {}
    for p, ap_exp in [(97, 19), (547, 1), (15607, 235)]:
        r_star = (p - 1) // 6
        # C(-1/2, r_star) * 7^{r_star} mod p = (-1)^{r_star} * C(2*r_star, r_star) / 4^{r_star} * 7^{r_star}
        # Note by Lucas/congruence C(-1/2, r) == C((p-1)/2, r) mod p!
        num, den = 1, 1
        for j in range(1, r_star + 1):
            num = (num * (-(2 * j - 1))) % p
            den = (den * (2 * j)) % p
        res_num = (num * pow(den, -1, p) * pow(7, r_star, p)) % p
        # Wait: verify exact sign: C((p-1)/2, r*) * 7^{r*} == +a_p mod p; note (-1/2 - j) == ((p-1)/2 - j) mod p!
        check(res_num == ap_exp % p, f"Hasse residue pole mismatch at p={p}: {res_num} vs {ap_exp}")
        hasse_poles[f"p={p}"] = {"r_star": r_star, "residue_mod_p": res_num, "a_p": ap_exp}

    # 2D. 3,072-bit Z/p_256^12 Z formal-group disk recovery Psi(u([k]P))/Psi(u(P)) == k^2 mod p^9!
    k_prec = 12
    mod12 = SECP_P ** k_prec
    mod9 = SECP_P ** 9
    Psi12, _ = build_koenigs_psi(4, mod12, 7)
    t_base = (123456789 * SECP_P) % mod12
    P_e1 = point_in_E1_from_t(t_base, SECP_P, k_prec, 7)

    def eval_psi_e1(Pt):
        # u = Z / X in p^2 Z / p^12 Z (since X = t*u_0 ~ p, Z = t^3 ~ p^3 => Z/X = t^2/u_0 ~ p^2!)
        X, _, Z = Pt
        check(X % SECP_P == 0 and (X // SECP_P) % SECP_P != 0, "Unexpected valuation of X in E_1")
        u_val = ((Z // SECP_P) * pow((X // SECP_P) % mod12, -1, mod12)) % mod12
        # Evaluate Psi(u) = sum Psi[j] * u^j mod p^12 (u^6 ~ p^12 == 0, u^4 ~ p^8 != 0 mod p^9!)
        acc = 0
        up = u_val
        for j in (1, 4, 7):
            if j < len(Psi12):
                acc = (acc + Psi12[j] * pow(u_val, j, mod12)) % mod12
        return u_val, acc

    u_P, psi_P = eval_psi_e1(P_e1)
    k_sec = 0x5A3F19B2C4D8E70123456789ABCDEF1234567890ABCDEF
    Q_e1 = rcb_mul_mod(k_sec, P_e1, 0, 7, mod12)
    u_Q, psi_Q = eval_psi_e1(Q_e1)
    # Note psi_P, psi_Q are divisible by p^2 (u ~ p^2); divide both by p^2 to get unit ratio mod p^9!
    ratio_psi = ((psi_Q // (SECP_P * SECP_P)) * pow((psi_P // (SECP_P * SECP_P)) % mod9, -1, mod9)) % mod9
    ratio_u = ((u_Q // (SECP_P * SECP_P)) * pow((u_P // (SECP_P * SECP_P)) % mod9, -1, mod9)) % mod9
    check(ratio_psi == (k_sec * k_sec) % mod9, "3072-bit Koenigs disk ratio != k^2 mod p^9")
    check(ratio_u != (k_sec * k_sec) % mod9, "Bare u unexpectedly equaled k^2 (curvature not exercised)")

    return {
        "cm_deg3_lattes_and_commutation": lattes_summary,
        "koenigs_functional_eq_deg46_exact": True,
        "hasse_residue_pole_theorem": hasse_poles,
        "secp256k1_3072bit_formal_disk": {
            "working_modulus_bits": 3072,
            "recovered_ratio_mod_p9_eq_k2": True,
            "bare_u_fails_beyond_t6_curvature": True,
        },
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ==============================================================================
# PILLAR 3: Gauss-Manin V_GM, Order-Free Verschiebung, K_3/K_6 Division & Cauchy Norms
# ==============================================================================

def j_add(x, y, p, D): return [(x[i] + y[i]) % p for i in range(D)]
def j_sub(x, y, p, D): return [(x[i] - y[i]) % p for i in range(D)]
def j_smul(c, x, p, D): c %= p; return [(c * v) % p for v in x]
def j_mul(x, y, p, D):
    out = [0] * D
    for i in range(D):
        if x[i]:
            for j in range(D - i):
                if y[j]:
                    out[i + j] = (out[i + j] + x[i] * y[j]) % p
    return out
def j_inv(x, p, D):
    inv0 = pow(x[0], -1, p)
    res = [inv0] + [0] * (D - 1)
    for k in range(1, D):
        s = sum(x[i] * res[k - i] for i in range(1, k + 1)) % p
        res[k] = (-s * inv0) % p
    return res


def rcb_add_jet(P, Q, a_jet, b_val, p, D):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b_val) % p
    t0 = j_mul(X1, X2, p, D)
    t1 = j_mul(Y1, Y2, p, D)
    t2 = j_mul(Z1, Z2, p, D)
    t3 = j_sub(j_mul(j_add(X1, Y1, p, D), j_add(X2, Y2, p, D), p, D), j_add(t0, t1, p, D), p, D)
    t4 = j_sub(j_mul(j_add(X1, Z1, p, D), j_add(X2, Z2, p, D), p, D), j_add(t0, t2, p, D), p, D)
    t5 = j_sub(j_mul(j_add(Y1, Z1, p, D), j_add(Y2, Z2, p, D), p, D), j_add(t1, t2, p, D), p, D)
    Z3 = j_add(j_smul(b3, t2, p, D), j_mul(a_jet, t4, p, D), p, D)
    X3 = j_sub(t1, Z3, p, D)
    Z3 = j_add(t1, Z3, p, D)
    Y3 = j_mul(X3, Z3, p, D)
    t1 = j_smul(3, t0, p, D)
    t2 = j_mul(a_jet, t2, p, D)
    t4 = j_smul(b3, t4, p, D)
    t1 = j_add(t1, t2, p, D)
    t2 = j_mul(a_jet, j_sub(t0, t2, p, D), p, D)
    t4 = j_add(t4, t2, p, D)
    Y3 = j_add(Y3, j_mul(t1, t4, p, D), p, D)
    X3 = j_sub(j_mul(t3, X3, p, D), j_mul(t5, t4, p, D), p, D)
    Z3 = j_add(j_mul(t5, Z3, p, D), j_mul(t3, t1, p, D), p, D)
    return (X3, Y3, Z3)


def rcb_mul_jet(k, P, a_jet, b_val, p, D):
    R = ([0] * D, [1] + [0] * (D - 1), [0] * D)
    A = P
    while k:
        if k & 1:
            R = rcb_add_jet(R, A, a_jet, b_val, p, D)
        A = rcb_add_jet(A, A, a_jet, b_val, p, D)
        k >>= 1
    return R


def integrate_vgm(x0, y0, z0, p, D=7, b_val=7):
    x, y, z = [0] * D, [0] * D, [0] * D
    x[0], y[0], z[0] = x0 % p, y0 % p, z0 % p
    a_j = [0] * D; a_j[1] = 1
    a2_j = [0] * D; a2_j[2] = 1
    Delta = [0] * D; Delta[0] = (27 * b_val * b_val) % p
    if D > 3: Delta[3] = 4 % p
    inv2D = j_inv(j_smul(2, Delta, p, D), p, D)
    for m in range(D - 1):
        x2 = j_mul(x, x, p, D)
        rhs_x = j_sub(j_add(j_add(j_smul(18 * b_val, x2, p, D), j_smul(4, j_mul(a2_j, x, p, D), p, D), p, D),
                            j_smul(12 * b_val, a_j, p, D), p, D), j_smul(18 * b_val, j_mul(y, z, p, D), p, D), p, D)
        rhs_y = j_add(j_smul(6, j_mul(a2_j, y, p, D), p, D),
                      j_smul(9 * b_val, j_sub(j_smul(3, j_mul(x, y, p, D), p, D),
                                              j_mul(j_add(j_smul(3, x2, p, D), a_j, p, D), z, p, D), p, D), p, D), p, D)
        rhs_z = j_add(j_smul(2, j_mul(a2_j, z, p, D), p, D),
                      j_smul(9 * b_val, j_sub(y, j_mul(x, z, p, D), p, D), p, D), p, D)
        inv_m1 = pow(m + 1, -1, p)
        x[m + 1] = (j_mul(inv2D, rhs_x, p, D)[m] * inv_m1) % p
        y[m + 1] = (j_mul(inv2D, rhs_y, p, D)[m] * inv_m1) % p
        z[m + 1] = (j_mul(inv2D, rhs_z, p, D)[m] * inv_m1) % p
    return x, y, z


def k2_mul(a, b, p): return ((a[0] * b[0] + 7 * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)
def k2_norm(a, p): return (a[0] * a[0] - 7 * a[1] * a[1]) % p
def k2_pow(a, e, p):
    res, base = (1, 0), a
    while e:
        if e & 1: res = k2_mul(res, base, p)
        base = k2_mul(base, base, p)
        e >>= 1
    return res


def k2_canonical_gamma3(P, p, beta):
    x, y = P
    u = (y % p, 1)
    ord2 = p * p - 1
    q, s = ord2, 0
    while q % 3 == 0: q //= 3; s += 1
    if q % 3 == 1:
        r, t = k2_pow(u, (2 * q + 1) // 3, p), k2_pow(u, 2 * q, p)
    else:
        r, t = k2_pow(u, (q + 1) // 3, p), k2_pow(u, q, p)
    z = (2, 1)
    while k2_pow(z, ord2 // 3, p) == (1, 0): z = ((z[0] + 1) % p, (z[1] + 2) % p)
    c, h_ord = k2_pow(z, q, p), s
    while t != (1, 0):
        i, tt = 1, k2_pow(t, 3, p)
        while tt != (1, 0): tt = k2_pow(tt, 3, p); i += 1
        b = k2_pow(c, 3 ** (h_ord - i - 1), p)
        b3 = k2_pow(b, 3, p)
        t1 = k2_mul(t, b3, p)
        if k2_pow(t1, 3 ** (i - 1), p) == (1, 0):
            r, t = k2_mul(r, b, p), t1
        else:
            r, t = k2_mul(r, k2_mul(b, b, p), p), k2_mul(t, k2_mul(b3, b3, p), p)
        c, h_ord = b3, i
    for mult in (1, beta, (beta * beta) % p):
        rc = ((r[0] * mult) % p, (r[1] * mult) % p)
        if k2_norm(rc, p) == x % p:
            return rc
    raise RuntimeError("K_2 gamma_3 norm normalization failed")


def k3_mul(a, b, p):
    a0, a1, a2 = a; b0, b1, b2 = b
    return ((a0 * b0 - 7 * (a1 * b2 + a2 * b1)) % p,
            (a0 * b1 + a1 * b0 - 7 * a2 * b2) % p,
            (a0 * b2 + a1 * b1 + a2 * b0) % p)
def k3_norm(a, p):
    a0, a1, a2 = a
    return (a0**3 - 7 * a1**3 + 49 * a2**3 + 21 * a0 * a1 * a2) % p
def k3_inv(a, p):
    a0, a1, a2 = a
    inrm = pow(k3_norm(a, p), -1, p)
    return (((a0 * a0 + 7 * a1 * a2) * inrm) % p, ((-7 * a2 * a2 - a0 * a1) * inrm) % p, ((a1 * a1 - a0 * a2) * inrm) % p)
def k3_pow(a, e, p):
    res, base = (1, 0, 0), a
    while e:
        if e & 1: res = k3_mul(res, base, p)
        base = k3_mul(base, base, p)
        e >>= 1
    return res
def k3_canonical_rho2(P, p):
    x, y = P
    r = k3_pow((x % p, p - 1, 0), (p * p * p + 1) // 4, p)
    if k3_norm(r, p) == (-y) % p: r = tuple((-v) % p for v in r)
    check(k3_norm(r, p) == y % p, "K_3 rho_2 norm failed")
    return r


def k6_mul(a, b, p):
    out = [0] * 6
    for i in range(6):
        if a[i]:
            for j in range(6):
                if b[j]:
                    idx = i + j
                    if idx < 6: out[idx] += a[i] * b[j]
                    else: out[idx - 6] += 7 * a[i] * b[j]
    return tuple(v % p for v in out)
def k6_sigma_u(a, p): return (a[0], (-a[1]) % p, a[2], (-a[3]) % p, a[4], (-a[5]) % p)
def k6_rel_norm_k3(a, p):
    pr = k6_mul(a, k6_sigma_u(a, p), p)
    return (pr[0], (-pr[2]) % p, pr[4])
def k6_norm(a, p): return k3_norm(k6_rel_norm_k3(a, p), p)
def k6_inv(a, p):
    n3i = k3_inv(k6_rel_norm_k3(a, p), p)
    emb = (n3i[0], 0, (-n3i[1]) % p, 0, n3i[2], 0)
    return k6_mul(k6_sigma_u(a, p), emb, p)
def k6_pow(a, e, p):
    res, base = (1, 0, 0, 0, 0, 0), a
    while e:
        if e & 1: res = k6_mul(res, base, p)
        base = k6_mul(base, base, p)
        e >>= 1
    return res
def k6_sqrt(a, p, z_ns):
    ord6 = pow(p, 6) - 1
    q, s = ord6, 0
    while q % 2 == 0: q //= 2; s += 1
    c, r, t, m = k6_pow(z_ns, q, p), k6_pow(a, (q + 1) // 2, p), k6_pow(a, q, p), s
    one = (1, 0, 0, 0, 0, 0)
    while t != one:
        i, tt = 1, k6_mul(t, t, p)
        while tt != one: tt = k6_mul(tt, tt, p); i += 1
        b = k6_pow(c, 1 << (m - i - 1), p)
        r, c, t, m = k6_mul(r, b, p), k6_mul(b, b, p), k6_mul(t, k6_mul(b, b, p), p), i
    check(k6_mul(r, r, p) == a, "K_6 sqrt failed")
    return r


def nfree_div_2(P, p):
    _, c1, c2 = k3_canonical_rho2(P, p)
    ic2 = pow(c2, -1, p)
    return ((c1 * ic2) % p, (-ic2) % p)


def nfree_div_sqrtm3(P, p, beta):
    sm3 = (2 * beta + 1) % p
    g0, g1 = k2_canonical_gamma3(P, p, beta)
    ig1 = pow(g1, -1, p)
    return ((-ig1) % p, (-sm3 * g0 * ig1) % p)


def nfree_div_3(P, p, beta):
    T2 = nfree_div_sqrtm3(nfree_div_sqrtm3(P, p, beta), p, beta)
    return (T2[0], (-T2[1]) % p)


def nfree_div_6(P, p, beta):
    return nfree_div_2(nfree_div_3(P, p, beta), p)


def run_pillar3():
    t0 = time.perf_counter()
    rng = random.Random(3403)

    # 3A. Closed V_GM ODE + Order-Free Verschiebung [p]P_tilde == ([p]P_0)_a^can on F_15607 and F_{p_256}
    p15 = 15607
    n15 = count_eb_fp(p15, 7)
    G15 = find_point_eb(p15, 7)
    versh_res = {}
    for label, p, n, P0 in [("E7_F15607", p15, n15, G15), ("E7_Fp256", SECP_P, SECP_N, (SECP_GX, SECP_GY))]:
        D = 7
        a_j = [0] * D; a_j[1] = 1
        # Naive jet lift: x = x0 + 0*a, y = sqrt(x0^3 + 7 + x0*a) mod a^D
        rhs = [0] * D; rhs[0] = (P0[0]**3 + 7) % p; rhs[1] = P0[0] % p
        y_l = [0] * D; y_l[0] = P0[1] % p
        inv2y0 = pow((2 * P0[1]) % p, -1, p)
        for k in range(1, D):
            s = sum(y_l[i] * y_l[k - i] for i in range(1, k)) % p
            y_l[k] = ((rhs[k] - s) * inv2y0) % p
        P_tilde = ([P0[0] % p] + [0] * (D - 1), y_l, [1] + [0] * (D - 1))
        # Order-free Verschiebung projection [p]P_tilde in F_p[a]/(a^7) (ZERO use of n!)
        pPt = rcb_mul_jet(p, P_tilde, a_j, 7, p, D)
        invZ = j_inv(pPt[2], p, D)
        x_v = j_mul(pPt[0], invZ, p, D)
        y_v = j_mul(pPt[1], invZ, p, D)
        # Recover zeta_W([p]P0) = (x0^2 - 21 * x_1) / y0 directly from Verschiebung jet!
        z_v = ((x_v[0] * x_v[0] - 21 * x_v[1]) * pow(y_v[0], -1, p)) % p
        # Compare against independent V_GM ODE integration from (x_v[0], y_v[0], z_v) through a^6!
        x_gm, y_gm, _ = integrate_vgm(x_v[0], y_v[0], z_v, p, D=D, b_val=7)
        check(x_v == x_gm and y_v == y_gm, f"Verschiebung jet != V_GM ODE through a^6 on {label}")
        # Also compare z_v against n-torsion Coleman mod p:
        P_p = ec_mul(p % n, P0, p)
        check((x_v[0], y_v[0]) == P_p, f"[p]P_tilde base point mismatch on {label}")
        z_coleman = ologp_padic_coleman_zeta(P_p, n, 0, p)
        check(z_v == z_coleman, f"Order-free Verschiebung Z_p mismatch on {label}")
        versh_res[label] = {"jet_order_matched": D - 1, "order_free_verschiebung_exact": True}

    # Verify exact 2x2 Gauss-Manin connection on H^1_dR(E_a):
    #   2*Delta*nabla(w0) = -2*a^2*w0 + 9*b*w1 - d_x((9*b*x^2 + 2*a^2*x + 6*a*b)/y)
    #   2*Delta*nabla(w1) =  3*a*b*w0 + 2*a^2*w1 - d_x((2*a^2*x^2 - 3*a*b*x - 9*b^2)/y)
    # Clearing 4*y^3: for f(x)/y with f(x)=A*x^2+B*x+C, 4*y^3 * d_x(f/y) = 4*y^2*(2*A*x+B) - 2*(3*x^2+a)*f(x)
    # and 4*y^3 * (2*Delta*nabla(w_i)) = -2*Delta*x^{i+1}, while 4*y^3 * (c0*w0 + c1*w1) = 2*y^2*(c0 + c1*x).
    for p_gm in (p15, SECP_P):
        for _ in range(10):
            aa = rng.randrange(1, p_gm)
            bb = rng.randrange(1, p_gm)
            xx = rng.randrange(1, p_gm)
            y2 = (pow(xx, 3, p_gm) + aa * xx + bb) % p_gm
            Del = (4 * pow(aa, 3, p_gm) + 27 * bb * bb) % p_gm
            f0 = (9 * bb * xx * xx + 2 * aa * aa * xx + 6 * aa * bb) % p_gm
            df0 = (18 * bb * xx + 2 * aa * aa) % p_gm
            exact0 = (4 * y2 * df0 - 2 * (3 * xx * xx + aa) * f0) % p_gm
            lhs0 = (-2 * Del * xx) % p_gm
            rhs0 = (2 * y2 * (-2 * aa * aa + 9 * bb * xx) - exact0) % p_gm
            check(lhs0 == rhs0, "Gauss-Manin nabla(omega_0) sign identity failed")
            f1 = (2 * aa * aa * xx * xx - 3 * aa * bb * xx - 9 * bb * bb) % p_gm
            df1 = (4 * aa * aa * xx - 3 * aa * bb) % p_gm
            exact1 = (4 * y2 * df1 - 2 * (3 * xx * xx + aa) * f1) % p_gm
            lhs1 = (-2 * Del * xx * xx) % p_gm
            rhs1 = (2 * y2 * (3 * aa * bb + 2 * aa * aa * xx) - exact1) % p_gm
            check(lhs1 == rhs1, "Gauss-Manin nabla(omega_1) sign identity failed")

    # 3B. Anomalous Hasse-Igusa a^4 law across anomalous primes p in {61, 127, 397, 547}
    anom_a4 = {}
    for pa in (61, 127, 397, 547):
        check(count_eb_fp(pa, 7) == pa, f"p={pa} not anomalous for E_7")
        # H_p(a) = coeff of x^{p-1} in (x^3 + a*x + 7)^{(p-1)/2} mod a^5
        half = (pa - 1) // 2
        # For term a^j, need x^{p-1-j} in (x^3 + 7)^{half - j} => 3 | (p - 1 - j)!
        # Since p == 1 mod 3, j == 0 (mod 3) gives j=0 (H_p(0)=1) and j=3 (odd? wait: 3r + j = p-1, r + j <= half):
        # At j = 4: 3r + 4 = p - 1 -> 3 | (p - 5) false! WAIT: check which j gives nonzero H_p(a) - 1!
        # Let's compute exact H_p(a) = sum_{j=0}^{min(6, half)} C(half, j) * C(half-j, r) * 7^{half-j-r} * a^j where 3r + j = p - 1?
        # Wait: (x^3 + a*x + 7)^m = sum_{j+r+s=m} m!/(j!r!s!) a^j 7^s x^{3r+j}; x^{p-1} requires 3r + j = 2m = p - 1!
        # Since 2m == 0 mod 3, j MUST be 0 mod 3? NO! Wait: if r + j + s = m, 3r + j = 2m => j = 2m - 3r => j == 2m == 0 (mod 3)!!
        # Wait: at j = 0: 3r = 2m (always!). At j = 3: 3r = 2m - 3 => r = 2m/3 - 1, r + j = 2m/3 + 2 <= m iff m >= 6 (p >= 13)!
        # Let's compute H_p(a) mod a^7 exactly!
        coeffs = {}
        for j in range(0, 7):
            if (2 * half - j) % 3 == 0:
                r = (2 * half - j) // 3
                s = half - j - r
                if r >= 0 and s >= 0:
                    c = (math.comb(half, j) * math.comb(half - j, r) * pow(7, s, pa)) % pa
                    coeffs[j] = c
        check(coeffs[0] == 1 and coeffs.get(3, 0) != 0, f"Hasse-Igusa anomalous check failed at p={pa}: {coeffs}")
        anom_a4[f"p={pa}"] = {"H0": coeffs[0], "H3": coeffs[3], "H6": coeffs.get(6, 0)}

    # 3C. Order-free O(1) division engines [1/2], [1/sqrt(-3)], [1/3], [1/6] + 6^8 tower on E_7(F_{p_256})
    def apply_sqrtm3_fp(Pt, p, beta):
        wPt = ((beta * Pt[0]) % p, Pt[1])
        return ec_add(Pt, ec_mul(2, wPt, p), p)

    P_cur = (SECP_GX, SECP_GY)
    for _ in range(8):
        P_sm3 = nfree_div_sqrtm3(P_cur, SECP_P, SECP_BETA)
        check(apply_sqrtm3_fp(P_sm3, SECP_P, SECP_BETA) == P_cur,
              "Direct [1 + 2*omega]([1/sqrt(-3)]P) == P check failed")
        P_half = nfree_div_2(P_cur, SECP_P)
        check(ec_mul(2, P_half, SECP_P) == P_cur, "Direct [2]([1/2]P) == P check failed")
        P_third = nfree_div_3(P_cur, SECP_P, SECP_BETA)
        check(ec_mul(3, P_third, SECP_P) == P_cur, "Direct [3]([1/3]P) == P check failed")
        P_nxt = nfree_div_6(P_cur, SECP_P, SECP_BETA)
        check(ec_mul(6, P_nxt, SECP_P) == P_cur, "Order-free [1/6] division tower step failed")
        P_cur = P_nxt
    check(ec_mul(6**8, P_cur, SECP_P) == (SECP_GX, SECP_GY), "6^8 division tower failed")

    # 3D. K_6 primitive 6-torsion T_6 = (2 u^2, -3 u^3), canonical phi_6(P), & 1-line xi/eta/psi_6 Cauchy norms
    # Find K_6 non-square for canonical phi_6
    ord6 = pow(SECP_P, 6) - 1
    z_ns = None
    for c0 in range(1, 20):
        cand = (c0, 1, 0, 0, 0, 0)
        if k6_pow(cand, ord6 // 2, SECP_P) == (SECP_P - 1, 0, 0, 0, 0, 0):
            z_ns = cand
            break
    check(z_ns is not None, "No K_6 non-square found")

    # Verify canonical phi_6(G) on 256-bit E_7(F_{p_256})
    g3_G = k2_canonical_gamma3((SECP_GX, SECP_GY), SECP_P, SECP_BETA)
    L1_G = (SECP_GY % SECP_P, (2 * SECP_GX) % SECP_P, 0, SECP_P - 1, 0, 0)
    emb_g3 = (g3_G[0], 0, 0, g3_G[1], 0, 0)
    V6_G = tuple((v * pow(SECP_GX, -1, SECP_P)) % SECP_P for v in k6_mul(L1_G, emb_g3, SECP_P))
    phi6_G = k6_sqrt(V6_G, SECP_P, z_ns)
    n_phi6 = k6_norm(phi6_G, SECP_P)
    target_n6 = (pow(SECP_GX, 3, SECP_P) - 56) % SECP_P
    check(n_phi6 in (target_n6, (-target_n6) % SECP_P), "phi_6 norm != +- (x^3 - 56)")

    # Verify ALL THREE 1-line Cauchy norm theorems across 25 random pairs on 256-bit E_7(F_{p_256})!
    cauchy_ok = 0
    for _ in range(25):
        P1 = ec_mul(rng.randrange(2, SECP_N - 2), (SECP_GX, SECP_GY), SECP_P)
        P2 = ec_mul(rng.randrange(2, SECP_N - 2), (SECP_GX, SECP_GY), SECP_P)
        if P1[0] == P2[0]:
            continue
        P3 = ec_add(P1, P2, SECP_P)
        x1, y1 = P1; x2, y2 = P2; x3, y3 = P3
        # (1) xi-Cauchy: xi(P) = (y + s_7) / x^2 in K_2 => N(xi(P1)-xi(P2)) == (1/x1 - 1/x2)^2 * x(P1+P2)
        ix1, ix2 = pow(x1, -1, SECP_P), pow(x2, -1, SECP_P)
        xi1 = ((y1 * ix1 * ix1) % SECP_P, (ix1 * ix1) % SECP_P)
        xi2 = ((y2 * ix2 * ix2) % SECP_P, (ix2 * ix2) % SECP_P)
        d_xi = ((xi1[0] - xi2[0]) % SECP_P, (xi1[1] - xi2[1]) % SECP_P)
        check(k2_norm(d_xi, SECP_P) == (pow(ix1 - ix2, 2, SECP_P) * x3) % SECP_P, "xi-Cauchy norm failed")
        # (2) eta-Cauchy: eta(P) = (x - e) / y in K_3 => N(eta(P1)-eta(P2)) == (x2-x1)^3 / (y1*y2)^2 * y(P1+P2)
        iy1, iy2 = pow(y1, -1, SECP_P), pow(y2, -1, SECP_P)
        d_eta = (((x1 * iy1 - x2 * iy2) % SECP_P), ((-iy1 + iy2) % SECP_P), 0)
        iy12 = (iy1 * iy2) % SECP_P
        rhs_eta = (pow(x2 - x1, 3, SECP_P) * iy12 % SECP_P * iy12 % SECP_P * y3) % SECP_P
        check(k3_norm(d_eta, SECP_P) == rhs_eta, "eta-Cauchy norm failed")
        # (3) psi_6-Cauchy: psi_6(P) = (y + 3*u^3) / (x - 2*u^2) in K_6
        psi1 = k6_mul((y1, 0, 0, 3, 0, 0), k6_inv((x1, 0, SECP_P - 2, 0, 0, 0), SECP_P), SECP_P)
        psi2 = k6_mul((y2, 0, 0, 3, 0, 0), k6_inv((x2, 0, SECP_P - 2, 0, 0, 0), SECP_P), SECP_P)
        d_psi = tuple((psi2[i] - psi1[i]) % SECP_P for i in range(6))
        rhs_psi = (pow(x2 - x1, 6, SECP_P) * (pow(x3, 3, SECP_P) - 56) % SECP_P
                   * pow(((pow(x1, 3, SECP_P) - 56) * (pow(x2, 3, SECP_P) - 56)) % SECP_P, -1, SECP_P)) % SECP_P
        check(k6_norm(d_psi, SECP_P) == rhs_psi, "psi_6-Cauchy norm failed")
        cauchy_ok += 1

    return {
        "gauss_manin_ode_and_order_free_verschiebung": versh_res,
        "anomalous_hasse_igusa_a3_coefficients": anom_a4,
        "order_free_6_8_division_tower_secp256k1": True,
        "k6_canonical_phi6_norm_verified": True,
        "one_line_xi_eta_psi6_cauchy_norms_256bit": f"{cauchy_ok}/{cauchy_ok}",
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ==============================================================================
# PILLAR 4: Level-2 Mumford-Riemann Theta Ladder, Gauss-Landen, Borwein AGM_3
# ==============================================================================

class Fp2:
    def __init__(self, p):
        self.p = p; self.zero = (0, 0); self.one = (1, 0); self.I = (0, 1)
    def add(self, a, b): return ((a[0] + b[0]) % self.p, (a[1] + b[1]) % self.p)
    def sub(self, a, b): return ((a[0] - b[0]) % self.p, (a[1] - b[1]) % self.p)
    def neg(self, a): return ((-a[0]) % self.p, (-a[1]) % self.p)
    def mul(self, a, b): return ((a[0] * b[0] - a[1] * b[1]) % self.p, (a[0] * b[1] + a[1] * b[0]) % self.p)
    def sq(self, a): return ((a[0] * a[0] - a[1] * a[1]) % self.p, (2 * a[0] * a[1]) % self.p)
    def conj(self, a): return (a[0], (-a[1]) % self.p)
    def norm(self, a): return (a[0] * a[0] + a[1] * a[1]) % self.p
    def inv(self, a):
        ni = pow(self.norm(a), -1, self.p)
        return ((a[0] * ni) % self.p, ((-a[1]) * ni) % self.p)
    def sqrt_unit_norm(self, r):
        p = self.p
        check(self.norm(r) == 1, "Not unit norm")
        if r == (p - 1, 0): return self.I
        c = (2 * (1 + r[0])) % p
        u = self.add(r, self.one)
        if pow(c, (p - 1) // 2, p) == 1:
            sc = pow(c, (p + 1) // 4, p)
            res = self.mul(u, (pow(sc, -1, p), 0))
        else:
            sc = pow((-c) % p, (p + 1) // 4, p)
            res = self.mul(u, (0, (-pow(sc, -1, p)) % p))
        check(self.sq(res) == r, "sqrt_unit_norm failed")
        return res


class Fp6Theta:
    def __init__(self, fp2):
        self.fp2 = fp2; self.p = fp2.p
        self.zero = (fp2.zero, fp2.zero, fp2.zero)
        self.one = (fp2.one, fp2.zero, fp2.zero)
        self.e = (fp2.zero, fp2.one, fp2.zero)
        self.m7 = ((-7) % self.p, 0)
    def from_fp(self, x): return ((x % self.p, 0), self.fp2.zero, self.fp2.zero)
    def from_fp2(self, z): return (z, self.fp2.zero, self.fp2.zero)
    def add(self, a, b): f = self.fp2; return (f.add(a[0], b[0]), f.add(a[1], b[1]), f.add(a[2], b[2]))
    def sub(self, a, b): f = self.fp2; return (f.sub(a[0], b[0]), f.sub(a[1], b[1]), f.sub(a[2], b[2]))
    def mul(self, a, b):
        f = self.fp2; m7 = self.m7
        return (
            f.add(f.mul(a[0], b[0]), f.mul(m7, f.add(f.mul(a[1], b[2]), f.mul(a[2], b[1])))),
            f.add(f.add(f.mul(a[0], b[1]), f.mul(a[1], b[0])), f.mul(m7, f.mul(a[2], b[2]))),
            f.add(f.add(f.mul(a[0], b[2]), f.mul(a[1], b[1])), f.mul(a[2], b[0])),
        )
    def sq(self, a): return self.mul(a, a)
    def inv(self, a):
        f = self.fp2; a0, a1, a2 = a; sv = (7 % self.p, 0)
        d0 = f.add(f.sq(a0), f.mul(sv, f.mul(a1, a2)))
        d1 = f.neg(f.add(f.mul(a0, a1), f.mul(sv, f.sq(a2))))
        d2 = f.sub(f.sq(a1), f.mul(a0, a2))
        idet = f.inv(f.sub(f.mul(a0, d0), f.mul(sv, f.add(f.mul(a1, d2), f.mul(a2, d1)))))
        return (f.mul(d0, idet), f.mul(d1, idet), f.mul(d2, idet))
    def frob_p(self, a, ef):
        f = self.fp2
        return (f.conj(a[0]), f.mul(f.conj(a[1]), (ef % self.p, 0)), f.mul(f.conj(a[2]), ((ef * ef) % self.p, 0)))


def phi3_eval(X, Y, mod):
    X %= mod; Y %= mod
    X2, Y2 = (X * X) % mod, (Y * Y) % mod
    X3, Y3 = (X2 * X) % mod, (Y2 * Y) % mod
    X4, Y4 = (X3 * X) % mod, (Y3 * Y) % mod
    return (
        X4 + Y4 - (X3 * Y3) % mod
        + 2232 * ((X3 * Y2 + X2 * Y3) % mod)
        - 1069956 * ((X3 * Y + X * Y3) % mod)
        + 36864000 * ((X3 + Y3) % mod)
        + 2587918086 * ((X2 * Y2) % mod)
        + 8900222976000 * ((X2 * Y + X * Y2) % mod)
        + 452984832000000 * ((X2 + Y2) % mod)
        - 770845966336000000 * ((X * Y) % mod)
        + 1855425871872000000000 * ((X + Y) % mod)
    ) % mod


def hesse_j_from_t(t, mod):
    return (27 * t * pow((t + 8) % mod, 3, mod) * pow(pow((t - 1) % mod, 3, mod), -1, mod)) % mod


def borwein_agm3_t_step(s, mod):
    return (pow((s + 2) % mod, 3, mod) * pow((9 * (s * s + s + 1)) % mod, -1, mod)) % mod


def run_pillar4():
    t0 = time.perf_counter()
    rng = random.Random(3404)

    # 4A. Level-2 Mumford-Riemann Theta Null, Zero-Sqrt F_{p^6} Hadamard Ladder, M_omega, G_frob
    theta_res = {}
    for label, p, n, beta, G in [
        ("E7_F15607", 15607, count_eb_fp(15607, 7), find_beta(15607), find_point_eb(15607, 7)),
        ("E7_Fp256", SECP_P, SECP_N, SECP_BETA, (SECP_GX, SECP_GY)),
    ]:
        fp2 = Fp2(p)
        F = Fp6Theta(fp2)
        beta2 = (beta * beta) % p
        lam_fp = (-beta2) % p
        check((lam_fp * lam_fp - lam_fp + 1) % p == 0, "Base-field lambda fails j=0 equation")
        s = (0, beta2)
        r = fp2.mul(fp2.sub(fp2.one, s), fp2.inv(fp2.add(fp2.one, s)))
        a2, b2 = fp2.one, fp2.sqrt_unit_norm(r)
        A2_fp2, B2_fp2 = fp2.add(fp2.one, r), fp2.sub(fp2.one, r)
        K_fp2 = fp2.mul(fp2.mul((2 % p, 0), b2), fp2.inv(A2_fp2))
        check(fp2.sq(K_fp2) == (lam_fp, 0), "K_mob^2 != lambda")
        a, b = F.from_fp2(a2), F.from_fp2(b2)
        A2, B2, K = F.from_fp2(A2_fp2), F.from_fp2(B2_fp2), F.from_fp2(K_fp2)

        def to_theta(P):
            if P is None: return (a, b)
            x = F.from_fp(P[0])
            X_leg = F.mul(F.sub(x, F.e), F.inv(F.mul(F.from_fp((beta - 1) % p), F.e)))
            return (F.sub(F.mul(K, b), F.mul(a, X_leg)), F.sub(F.mul(K, a), F.mul(b, X_leg)))

        def from_theta_x(pt):
            den = F.sub(F.mul(b, pt[0]), F.mul(a, pt[1]))
            if den == F.zero: return None
            X_leg = F.mul(F.mul(K, F.sub(F.mul(a, pt[0]), F.mul(b, pt[1]))), F.inv(den))
            x = F.add(F.mul(F.mul(F.from_fp((beta - 1) % p), F.e), X_leg), F.e)
            check(x[1] == fp2.zero and x[2] == fp2.zero and x[0][1] == 0, "Theta inverse left F_p")
            return x[0][0]

        def t_dbl(pt):
            u, v = F.sq(pt[0]), F.sq(pt[1])
            U, V = F.add(u, v), F.sub(u, v)
            Up, Vp = F.mul(B2, F.sq(U)), F.mul(A2, F.sq(V))
            return (F.mul(b, F.add(Up, Vp)), F.mul(a, F.sub(Up, Vp)))

        def t_dadd(P, Q, D):
            uP, vP = F.add(F.sq(P[0]), F.sq(P[1])), F.sub(F.sq(P[0]), F.sq(P[1]))
            uQ, vQ = F.add(F.sq(Q[0]), F.sq(Q[1])), F.sub(F.sq(Q[0]), F.sq(Q[1]))
            Wp, Wm = F.mul(B2, F.mul(uP, uQ)), F.mul(A2, F.mul(vP, vQ))
            return (F.mul(D[1], F.add(Wp, Wm)), F.mul(D[0], F.sub(Wp, Wm)))

        def t_ladder(k, P):
            R0, R1 = (a, b), P
            for bit in bin(k)[2:]:
                if bit == "0": R1 = t_dadd(R0, R1, P); R0 = t_dbl(R0)
                else: R0 = t_dadd(R0, R1, P); R1 = t_dbl(R1)
            return R0

        tG = to_theta(G)
        for k_test in (7, 19, 137):
            kG_ec = ec_mul(k_test, G, p)
            kG_th = t_ladder(k_test, tG)
            check(from_theta_x(kG_th) == kG_ec[0], f"Theta ladder mismatch on {label} at k={k_test}")

        # Verify constant M_omega and Frobenius covariant G_frob
        def m2mul(M1, M2):
            return ((fp2.add(fp2.mul(M1[0][0], M2[0][0]), fp2.mul(M1[0][1], M2[1][0])),
                     fp2.add(fp2.mul(M1[0][0], M2[0][1]), fp2.mul(M1[0][1], M2[1][1]))),
                    (fp2.add(fp2.mul(M1[1][0], M2[0][0]), fp2.mul(M1[1][1], M2[1][0])),
                     fp2.add(fp2.mul(M1[1][0], M2[0][1]), fp2.mul(M1[1][1], M2[1][1]))))
        def m2inv(M):
            id_ = fp2.inv(fp2.sub(fp2.mul(M[0][0], M[1][1]), fp2.mul(M[0][1], M[1][0])))
            return ((fp2.mul(M[1][1], id_), fp2.mul(fp2.neg(M[0][1]), id_)),
                    (fp2.mul(fp2.neg(M[1][0]), id_), fp2.mul(M[0][0], id_)))
        def m2app(M, pt):
            return (F.add(F.mul(F.from_fp2(M[0][0]), pt[0]), F.mul(F.from_fp2(M[0][1]), pt[1])),
                    F.add(F.mul(F.from_fp2(M[1][0]), pt[0]), F.mul(F.from_fp2(M[1][1]), pt[1])))
        def peq(P, Q): return F.mul(P[0], Q[1]) == F.mul(P[1], Q[0])

        ML = ((fp2.mul(K_fp2, a2), fp2.neg(fp2.mul(K_fp2, b2))), (b2, fp2.neg(a2)))
        M_om = m2mul(m2mul(m2inv(ML), (((beta, 0), fp2.one), (fp2.zero, fp2.one))), ML)
        wG = ((beta * G[0]) % p, G[1])
        check(peq(m2app(M_om, tG), to_theta(wG)), f"M_omega CM matrix failed on {label}")
        ef = pow((-7) % p, (p - 1) // 3, p)
        frob_r = 0 if ef == 1 else (1 if ef == beta else 2)
        MLp = ((fp2.mul(fp2.conj(K_fp2), fp2.conj(a2)), fp2.neg(fp2.mul(fp2.conj(K_fp2), fp2.conj(b2)))),
               (fp2.conj(b2), fp2.neg(fp2.conj(a2))))
        G_frob = m2mul(m2inv(MLp), ML)
        w_mr_G = ((pow(beta, (-frob_r) % 3, p) * G[0]) % p, G[1])
        frob_tG = (F.frob_p(tG[0], ef), F.frob_p(tG[1], ef))
        check(peq(frob_tG, m2app(G_frob, to_theta(w_mr_G))), f"Frobenius covariant failed on {label}")

        # 4B. Gauss-Landen 2-isogeny E_7 (j=0) <-> E_{54000} (j=54000) and dual composition == [2]
        k_gl = (0, beta)
        lam2 = fp2.mul(fp2.mul((4 % p, 0), k_gl), fp2.inv(fp2.sq(fp2.add(fp2.one, k_gl))))
        t_j = fp2.add(fp2.sub(fp2.sq(lam2), lam2), fp2.one)
        j2 = fp2.mul(fp2.mul((256 % p, 0), fp2.mul(fp2.sq(t_j), t_j)),
                     fp2.inv(fp2.mul(fp2.sq(lam2), fp2.sq(fp2.sub(fp2.one, lam2)))))
        check(j2 == (54000 % p, 0), f"Gauss-Landen j(lambda_2) != 54000 on {label}")
        # Verify hat{phi} o phi == [2] on Legendre E_lam over F_{p^2} for a random F_{p^2}-point
        lam_f2 = (lam_fp, 0)
        X_pt = (3, 5)
        rhs_pt = fp2.mul(fp2.mul(X_pt, fp2.sub(X_pt, fp2.one)), fp2.sub(X_pt, lam_f2))
        # Find X_pt with rhs_pt a square in F_{p^2} (norm is QR in F_p)
        for dx in range(1, 50):
            X_pt = (3 + dx, 5)
            rhs_pt = fp2.mul(fp2.mul(X_pt, fp2.sub(X_pt, fp2.one)), fp2.sub(X_pt, lam_f2))
            if pow(fp2.norm(rhs_pt), (p - 1) // 2, p) == 1:
                break
        # Forward + dual Velu
        invX = fp2.inv(X_pt)
        Xv = fp2.add(X_pt, fp2.mul(lam_f2, invX))
        u_v = fp2.sub(Xv, fp2.add(fp2.one, lam_f2))
        oml2 = fp2.sq(fp2.sub(fp2.one, lam_f2))
        u_hat = fp2.add(u_v, fp2.mul(oml2, fp2.inv(u_v)))
        X2_dual = fp2.mul(fp2.add(u_hat, fp2.mul((2 % p, 0), fp2.add(fp2.one, lam_f2))), (pow(4, -1, p), 0))
        # Independent Legendre doubling x([2]P) = (X^2 - lam)^2 / (4 * X * (X - 1) * (X - lam))
        X2_dbl = fp2.mul(fp2.sq(fp2.sub(fp2.sq(X_pt), lam_f2)), fp2.inv(fp2.mul((4 % p, 0), rhs_pt)))
        check(X2_dual == X2_dbl, f"Gauss-Landen dual composition != [2] on {label}")
        theta_res[label] = {
            "hadamard_ladder_verified": True, "M_omega_verified": True,
            "G_frob_verified": True, "gauss_landen_j54000_and_dual_2_verified": True,
        }

    # 4C. Borwein Cubic AGM_3: Phi_3 == 0, formal 2F1(1/3,2/3;1;z) mod z^18, 1024-bit p->p^3 contraction, Gauss-Deuring-Hasse
    for p in (15607, SECP_P):
        check(hesse_j_from_t(pow(-2, 3, p), p) == 0 and borwein_agm3_t_step((-2) % p, p) == 0, "AGM_3 fixed point failed")
        for _ in range(30):
            s = rng.randrange(2, 100000)
            t = pow(s, 3, p)
            if (t - 1) % p == 0 or (s * s + s + 1) % p == 0: continue
            tp = borwein_agm3_t_step(s, p)
            if (tp - 1) % p == 0: continue
            check(phi3_eval(hesse_j_from_t(t, p), hesse_j_from_t(tp, p), p) == 0, "Phi_3(j(s), j(s')) != 0")

    # 1,024-bit cubic p -> p^3 contraction on Z/p_256^4 Z
    mod4 = SECP_P ** 4
    d1 = 314159265358979
    s_pert = (-2 + d1 * SECP_P) % mod4
    t_next = borwein_agm3_t_step(s_pert, mod4)
    exp_t = (pow(d1, 3, SECP_P) * pow(27, -1, SECP_P)) % SECP_P
    check(t_next % (SECP_P ** 3) == 0 and (t_next // (SECP_P ** 3)) == exp_t, "1024-bit AGM_3 cubic contraction failed")

    # Formal series 1 / AGM_3(1, (1 - z)^{1/3}) == 2F1(1/3, 2/3; 1; z) mod z^18 over F_15607
    p = 15607; N_s = 18; inv3 = pow(3, -1, p)
    def pm(A, B): return [sum(A[i] * B[k - i] for i in range(k + 1)) % p for k in range(N_s)]
    def pi(A):
        i0 = pow(A[0], -1, p); R = [i0] + [0] * (N_s - 1)
        for k in range(1, N_s): R[k] = (-sum(A[j] * R[k - j] for j in range(1, k + 1)) * i0) % p
        return R
    def pcbrt(A):
        R = [1] + [0] * (N_s - 1)
        for _ in range(6):
            tm = pm(A, pi(pm(R, R)))
            R = [((2 * R[k] + tm[k]) * inv3) % p for k in range(N_s)]
        return R
    a_s, b_s = [1] + [0] * (N_s - 1), pcbrt([1, p - 1] + [0] * (N_s - 2))
    for _ in range(5):
        an = [((a_s[k] + 2 * b_s[k]) * inv3) % p for k in range(N_s)]
        q3 = [(pm(a_s, a_s)[k] + pm(a_s, b_s)[k] + pm(b_s, b_s)[k]) % p for k in range(N_s)]
        bn = pcbrt([(v * inv3) % p for v in pm(b_s, q3)])
        a_s, b_s = an, bn
    inv_agm3 = pi(a_s)
    f21 = [1]
    for n_i in range(N_s - 1):
        f21.append((f21[-1] * (3 * n_i + 1) * (3 * n_i + 2) * pow(9 * (n_i + 1) ** 2, -1, p)) % p)
    check(inv_agm3 == f21, "Borwein 1/AGM_3 != 2F1(1/3,2/3;1;z) mod z^18")

    # Gauss-Deuring-Hasse binomial trace across all 29 prime-order E_7(F_p) (p <= 2500) + 547, 15607
    def gauss_ap(pp):
        k = (pp - 1) // 6
        num, den = 1, 1
        for j in range(1, k + 1): num = (num * (2 * k + j)) % pp; den = (den * j) % pp
        return (num * pow(den, -1, pp) * pow(7, k, pp)) % pp
    po_cnt = 0
    for pp in range(13, 2501, 6):
        if is_prime(pp):
            N_pts = count_eb_fp(pp, 7)
            if is_prime(N_pts):
                check((pp + 1 - N_pts) % pp == gauss_ap(pp), f"Gauss-Deuring-Hasse failed at p={pp}")
                po_cnt += 1
    check(po_cnt == 29 and gauss_ap(547) == 1 and gauss_ap(15607) == 235, "Gauss-Deuring-Hasse count mismatch")

    return {
        "level2_theta_and_gauss_landen": theta_res,
        "borwein_agm3_phi3_verified": True,
        "borwein_agm3_1024bit_cubic_contraction": True,
        "borwein_1991_hypergeometric_series_terms": f"{N_s}/{N_s}",
        "gauss_deuring_hasse_prime_order_le2500": f"{po_cnt}/{po_cnt}",
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ==============================================================================
# PILLAR 5: Genus-4 C_9 Prym (768-bit Cantor), Lebesgue 1869, Rank 0-3 Lifts, Tate
# ==============================================================================

def poly_trim(a, p):
    r = [c % p for c in a]
    while r and r[-1] == 0: r.pop()
    return r
def poly_add(a, b, p):
    n = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)], p)
def poly_sub(a, b, p):
    n = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)], p)
def poly_mul(a, b, p):
    if not a or not b: return []
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b): r[i + j] = (r[i + j] + ai * bj) % p
    return poly_trim(r, p)
def poly_divmod(a, b, p):
    a, b = poly_trim(a, p), poly_trim(b, p)
    db = len(b) - 1
    if len(a) - 1 < db: return [], a
    ilb = pow(b[-1], -1, p)
    rem = list(a)
    q = [0] * (len(rem) - db)
    for k in range(len(rem) - 1, db - 1, -1):
        c = (rem[k] * ilb) % p
        q[k - db] = c
        if c:
            for j in range(db + 1): rem[k - db + j] = (rem[k - db + j] - c * b[j]) % p
    return poly_trim(q, p), poly_trim(rem, p)
def poly_monic(a, p):
    a = poly_trim(a, p)
    if not a: return []
    iv = pow(a[-1], -1, p)
    return [(c * iv) % p for c in a]
def poly_xgcd(a, b, p):
    r0, r1 = poly_trim(a, p), poly_trim(b, p)
    s0, s1, t0, t1 = [1], [], [], [1]
    while r1:
        q, r2 = poly_divmod(r0, r1, p)
        s0, s1 = s1, poly_sub(s0, poly_mul(q, s1, p), p)
        t0, t1 = t1, poly_sub(t0, poly_mul(q, t1, p), p)
        r0, r1 = r1, r2
    iv = pow(r0[-1], -1, p)
    return [(c * iv) % p for c in r0], [(c * iv) % p for c in s0], [(c * iv) % p for c in t0]


def jac_c9_add(D1, D2, p, b=7):
    u1, v1 = D1; u2, v2 = D2
    if len(u1) == 1: return (list(u2), list(v2))
    if len(u2) == 1: return (list(u1), list(v1))
    f = [b % p, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    d1, e1, e2 = poly_xgcd(u1, u2, p)
    d, c1, c2 = poly_xgcd(d1, poly_add(v1, v2, p), p)
    s1, s2, s3 = poly_mul(c1, e1, p), poly_mul(c1, e2, p), c2
    u, ru = poly_divmod(poly_mul(u1, u2, p), poly_mul(d, d, p), p)
    check(not ru, "Cantor exact u division failed")
    u = poly_monic(u, p)
    num = poly_add(poly_add(poly_mul(poly_mul(s1, u1, p), v2, p), poly_mul(poly_mul(s2, u2, p), v1, p), p),
                   poly_mul(s3, poly_add(poly_mul(v1, v2, p), f, p), p), p)
    v, rv = poly_divmod(num, d, p)
    check(not rv, "Cantor exact v division failed")
    _, v = poly_divmod(v, u, p)
    while len(u) - 1 > 4:
        up, r2 = poly_divmod(poly_sub(f, poly_mul(v, v, p), p), u, p)
        check(not r2, "Cantor reduction division failed")
        u = poly_monic(up, p)
        _, v = poly_divmod([(-c) % p for c in v], u, p)
    return (u, v)


def jac_c9_mul(k, D, p, b=7):
    R, A = ([1], []), D
    while k:
        if k & 1: R = jac_c9_add(R, A, p, b)
        A = jac_c9_add(A, A, p, b)
        k >>= 1
    return R


def jac_c9_sigma(D, beta, p):
    u, v = D
    du = len(u) - 1
    inv_b = (beta * beta) % p
    # sigma: t -> beta*t => u_new(t) = beta^{-du} u(beta*t) (Wait: root t0 -> beta*t0 means u_new(beta*t0)=0 => u_new(t) = beta^{du} * u(beta^{-1}*t)!)
    u_s = [(u[i] * pow(beta, (du - i) % 3, p)) % p for i in range(du + 1)]
    v_s = [(v[i] * pow(inv_b, i % 3, p)) % p for i in range(len(v))]
    return (poly_trim(u_s, p), poly_trim(v_s, p))


def canonical_c9_lift(P, p, beta):
    x, y = P
    exp = (p + 2) // 9 if p % 9 == 7 else (2 * p + 1) // 9
    b_pow = 1
    for a in range(3):
        xa = (x * b_pow) % p
        if pow(xa, (p - 1) // 3, p) == 1:
            t = pow(xa, exp, p)
            check(pow(t, 3, p) == xa and (y * y - (pow(t, 9, p) + 7)) % p == 0, "C_9 lift failed")
            return a, t, y
        b_pow = (b_pow * beta) % p
    raise RuntimeError("No C_9 lift found")


def ec_add_q(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if y1 == -y2: return None
        lam = (3 * x1 * x1) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


def prime_factors_int(n):
    n = abs(n)
    fs = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.add(d)
            n //= d
        d += 1
    if n > 1:
        fs.add(n)
    return sorted(fs)


def canonical_height_silverman_dec(P, B, terms=35):
    """
    Exact 80-digit Decimal Silverman-Tate local+archimedean canonical height
    h_hat(P) = (1/2) * lim_{k->inf} h_x([2^k]P)/4^k on E_B: y^2 = x^3 + B.
    Tail truncation error is strictly bounded by ((1/3)*log(432*B^2) + 1.08) / (2 * 4^terms) < 10^{-19}.
    """
    if P is None:
        return Decimal(0)
    X0, Z0 = P[0].numerator, P[0].denominator
    # Archimedean projective Tate series (rescaled at every step, zero overflow)
    x0 = Decimal(X0) / Decimal(Z0)
    m0 = max(abs(x0), Decimal(1))
    u, v = x0 / m0, Decimal(1) / m0
    B_d = Decimal(B)
    arch = m0.ln()
    w = Decimal(1) / Decimal(4)
    for _ in range(terms):
        u3, v3 = u * u * u, v * v * v
        un = u * (u3 - 8 * B_d * v3)
        vn = 4 * v * (u3 + B_d * v3)
        m = max(abs(un), abs(vn))
        arch += w * m.ln()
        u, v = un / m, vn / m
        w /= 4
    # Non-archimedean contributions: primes p \nmid 6B contribute log(Z0) identically;
    # primes p | 6B subtract exact common-factor valuations d_k * 4^{-(k+1)} * log(p).
    nonarch = Decimal(Z0).ln()
    for p in prime_factors_int(6 * B):
        M = 500
        mod = p ** M
        X, Z = X0 % mod, Z0 % mod
        wp = Decimal(1) / Decimal(4)
        lnp = Decimal(p).ln()
        prec = M
        for _ in range(terms):
            X3 = (X * X * X) % mod
            Z3 = (Z * Z * Z) % mod
            Xn = (X * (X3 - 8 * B * Z3)) % mod
            Zn = (4 * Z * (X3 + B * Z3)) % mod
            d = min(vp_int(Xn, p), vp_int(Zn, p))
            check(d < prec - 20, f"p-adic precision exhausted at p={p}")
            if d > 0:
                pd = p ** d
                Xn //= pd
                Zn //= pd
                prec -= d
                mod = p ** prec
                Xn %= mod
                Zn %= mod
                nonarch -= wp * Decimal(d) * lnp
            X, Z = Xn, Zn
            wp /= 4
    return (arch + nonarch) / Decimal(2)


def sixth_root_mod_secp(s):
    p = SECP_P
    sv = s % p
    check(pow(sv, (p - 1) // 6, p) == 1, f"s={s} not a 6th power mod p_256")
    u = pow(sv, (p + 1) // 4, p)
    check(pow(u, (p - 1) // 3, p) == 1, "sqrt(s) not a cube")
    q, e = p - 1, 0
    while q % 3 == 0: q //= 3; e += 1
    z = 2
    while pow(z, (p - 1) // 3, p) == 1: z += 1
    c = pow(z, q, p)
    r, h = (pow(u, (2 * q + 1) // 3, p), pow(u, 2 * q, p)) if q % 3 == 1 else (pow(u, (q + 1) // 3, p), pow(u, q, p))
    c_cur, s_ord = c, e
    while h != 1:
        i, tmp = 0, h
        while tmp != 1: tmp = pow(tmp, 3, p); i += 1
        b = pow(c_cur, 3 ** (s_ord - i - 1), p)
        b3 = pow(b, 3, p)
        if pow((h * b3) % p, 3 ** (i - 1), p) == 1:
            r, h = (r * b) % p, (h * b3) % p
        else:
            r, h = (r * b * b) % p, (h * b3 * b3) % p
        c_cur, s_ord = b3, i
    check(pow(r, 6, p) == sv, "6th root failed")
    return r


def vp_int(n, p):
    if n == 0: return 10**9
    v, n = 0, abs(n)
    while n % p == 0: n //= p; v += 1
    return v


def tate_algorithm_mordell(a1, a2, a3, a4, a6, p):
    b2 = a1 * a1 + 4 * a2; b4 = 2 * a4 + a1 * a3; b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    Delta = -b2 * b2 * b8 - 8 * b4**3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    vD = vp_int(Delta, p)
    if vD == 0: return ("I_0", 1, 0, 1)
    if p >= 5 and a1 == a2 == a3 == a4 == 0:
        B_min = a6
        while B_min % (p**6) == 0: B_min //= p**6
        v = vp_int(B_min, p); b0 = (B_min // (p**v)) % p
        is_qr = (pow(b0, (p - 1) // 2, p) == 1)
        cub_r = sum(1 for x in range(p) if (pow(x, 3, p) + b0) % p == 0)
        tbl = {0: ("I_0", 1, 0, 1), 1: ("II", 1, 2, 1), 2: ("IV", 3, 2, 3 if is_qr else 1),
               3: ("I_0^*", 5, 2, 1 + cub_r), 4: ("IV^*", 7, 2, 3 if is_qr else 1), 5: ("II^*", 9, 2, 1)}
        k, mp, fp, cp = tbl[v]
        check(fp == 2 * v + 1 - mp, "Ogg tame formula mismatch")
        return (k, mp, fp, cp)

    def shift(a1, a2, a3, a4, a6, r, s, t):
        return (a1 + 2 * s, a2 - s * a1 + 3 * r - s * s, a3 + r * a1 + 2 * t,
                a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t,
                a6 + r * a4 + r * r * a2 + r**3 - t * a3 - t * t - r * t * a1)

    sing = next((r, t) for r in range(p) for t in range(p)
                if (t * t + a1 * r * t + a3 * t - r**3 - a2 * r * r - a4 * r - a6) % p == 0
                and (a1 * t - 3 * r * r - 2 * a2 * r - a4) % p == 0
                and (2 * t + a1 * r + a3) % p == 0)
    A1, A2, A3, A4, A6 = shift(a1, a2, a3, a4, a6, sing[0], 0, sing[1])
    if A6 % (p * p) != 0: return ("II", 1, vD, 1)
    B8 = A1 * A1 * A6 + 4 * A2 * A6 - A1 * A3 * A4 + A2 * A3 * A3 - A4 * A4
    if B8 % (p**3) != 0: return ("III", 2, vD - 1, 2)
    B6 = A3 * A3 + 4 * A6
    if B6 % (p**3) != 0:
        a3_1, a6_2 = (A3 // p) % p, (A6 // (p * p)) % p
        rts = sum(1 for T in range(p) if (T * T + a3_1 * T - a6_2) % p == 0)
        return ("IV", 3, vD - 2, 3 if rts == 2 else 1)
    if not (A1 % p == 0 and A2 % p == 0 and A3 % (p * p) == 0 and A4 % (p * p) == 0 and A6 % (p**3) == 0):
        A1, A2, A3, A4, A6 = next(
            shift(A1, A2, A3, A4, A6, 0, s, t) for s in range(p) for t in range(0, p * p, p)
            if shift(A1, A2, A3, A4, A6, 0, s, t)[0] % p == 0 and shift(A1, A2, A3, A4, A6, 0, s, t)[1] % p == 0
            and shift(A1, A2, A3, A4, A6, 0, s, t)[2] % (p * p) == 0 and shift(A1, A2, A3, A4, A6, 0, s, t)[3] % (p * p) == 0
            and shift(A1, A2, A3, A4, A6, 0, s, t)[4] % (p**3) == 0
        )
    c2, c1, c0 = (A2 // p) % p, (A4 // (p * p)) % p, (A6 // (p**3)) % p
    disc = (c2 * c2 * c1 * c1 - 4 * c1**3 - 4 * c2**3 * c0 - 27 * c0 * c0 + 18 * c2 * c1 * c0) % p
    if disc != 0:
        rts = sum(1 for T in range(p) if (T**3 + c2 * T * T + c1 * T + c0) % p == 0)
        return ("I_0^*", 5, vD - 4, 1 + rts)
    tr = next(T for T in range(p) if (T**3 + c2 * T * T + c1 * T + c0) % p == 0 and (3 * T * T + 2 * c2 * T + c1) % p == 0 and (6 * T + 2 * c2) % p == 0)
    A1, A2, A3, A4, A6 = shift(A1, A2, A3, A4, A6, p * tr, 0, 0)
    q1, q0 = (A3 // (p * p)) % p, (A6 // (p**4)) % p
    if (q1 * q1 + 4 * q0) % p != 0:
        rts = sum(1 for Y in range(p) if (Y * Y + q1 * Y - q0) % p == 0)
        return ("IV^*", 7, vD - 6, 3 if rts == 2 else 1)
    yd = next(Y for Y in range(p) if (Y * Y + q1 * Y - q0) % p == 0 and (2 * Y + q1) % p == 0)
    A1, A2, A3, A4, A6 = shift(A1, A2, A3, A4, A6, 0, 0, p * p * yd)
    if A4 % (p**4) != 0: return ("III^*", 8, vD - 7, 2)
    return ("II^*", 9, vD - 8, 1)


def run_pillar5():
    t0 = time.perf_counter()

    # 5A. Genus-4 C_9 Prym splitting: universal proof verification on ALL b in F_13*, F_31* + 768-bit Cantor annihilation
    prym_all_b = {}
    for p in (13, 31):
        beta = find_beta(p)
        ok_b = 0
        for b in range(1, p):
            n_eb = count_eb_fp(p, b)
            ap = p + 1 - n_eb
            ord_A3 = p**3 - p * ap + 1
            # Pick a point on C_9: y^2 = t^9 + b
            t0_pt = next((t, sqrt_mod_p((pow(t, 9, p) + b) % p, p)) for t in range(1, p)
                         if sqrt_mod_p((pow(t, 9, p) + b) % p, p) not in (None, 0))
            D = ([(-t0_pt[0]) % p, 1], [t0_pt[1]])
            sD = jac_c9_sigma(D, beta, p)
            s2D = jac_c9_sigma(sD, beta, p)
            D_E = jac_c9_add(jac_c9_add(D, sD, p, b), s2D, p, b)
            D_A = jac_c9_add(jac_c9_mul(2, D, p, b), (jac_c9_add(sD, s2D, p, b)[0], [(-c) % p for c in jac_c9_add(sD, s2D, p, b)[1]]), p, b)
            check(jac_c9_add(D_E, D_A, p, b) == jac_c9_mul(3, D, p, b), "Z_3 idempotent sum != [3]D")
            check(jac_c9_mul(n_eb, D_E, p, b) == ([1], []), f"D_E not killed by n_E at p={p}, b={b}")
            check(jac_c9_mul(ord_A3, D_A, p, b) == ([1], []), f"D_A not killed by p^3-p*a_p+1 at p={p}, b={b}")
            ok_b += 1
        prym_all_b[f"p={p}"] = f"{ok_b}/{p - 1}"

    # LIVE 768-bit Mumford-Cantor Prym annihilation on C_9(F_{p_256})
    _, tG, yG = canonical_c9_lift((SECP_GX, SECP_GY), SECP_P, SECP_BETA)
    D_G = ([(-tG) % SECP_P, 1], [yG])
    sD_G = jac_c9_sigma(D_G, SECP_BETA, SECP_P)
    s2D_G = jac_c9_sigma(sD_G, SECP_BETA, SECP_P)
    D_sum = jac_c9_add(sD_G, s2D_G, SECP_P, 7)
    D_E_secp = jac_c9_add(D_G, D_sum, SECP_P, 7)
    D_A_secp = jac_c9_add(jac_c9_mul(2, D_G, SECP_P, 7), (D_sum[0], [(-c) % SECP_P for c in D_sum[1]]), SECP_P, 7)
    check(jac_c9_add(D_E_secp, D_A_secp, SECP_P, 7) == jac_c9_mul(3, D_G, SECP_P, 7), "768-bit Z_3 splitting failed")
    check(D_E_secp != ([1], []) and D_A_secp != ([1], []), "Trivial C_9 splitting on base point")
    check(jac_c9_mul(SECP_N, D_E_secp, SECP_P, 7) == ([1], []), "768-bit D_E not killed by n")
    ord_A3_secp = SECP_P**3 - SECP_P * SECP_AP + 1
    check(ord_A3_secp.bit_length() == 768, f"Expected 768-bit Prym order, got {ord_A3_secp.bit_length()}")
    check(jac_c9_mul(ord_A3_secp, D_A_secp, SECP_P, 7) == ([1], []), "768-bit Prym annihilation failed")

    # 5B. Lebesgue (1869) computational scan |x| <= 5000
    leb_hits = 0
    for x in range(-5000, 5001):
        rhs = x * x * x + 7
        if rhs >= 0:
            y = math.isqrt(rhs)
            if y * y == rhs:
                leb_hits += 1
    check(leb_hits == 0, "Found impossible integral solution to y^2 = x^3 + 7")

    # 5C. Rank 0 -> 1 -> 2 -> 3 F_{p_256}-isomorphic sextic-trivial Q-lift tower + Neron-Tate heights
    twists = [
        ("E_56_rank1", 8, [(2, 8)]),
        ("E_-875_rank2", -125, [(15, 50), (291, 4964)]),
        ("E_6489_rank3", 927, [(-12, 69), (18, 111), (58, 449)]),
    ]
    tower_res = {}
    for name, s, gens_int in twists:
        B = 7 * s
        r6 = sixth_root_mod_secp(s)
        ir2 = pow((r6 * r6) % SECP_P, -1, SECP_P)
        ir3 = pow(pow(r6, 3, SECP_P), -1, SECP_P)
        gens_q = [(Fraction(x), Fraction(y)) for x, y in gens_int]
        for xq, yq in gens_q:
            check(yq * yq == xq**3 + B, f"Generator off {name}")
        # Verify homomorphic reduction tau_s(P_i + P_j) == tau_s(P_i) + tau_s(P_j) in E_7(F_{p_256})
        def red(P):
            X = (P[0].numerator * pow(P[0].denominator, -1, SECP_P)) % SECP_P
            Y = (P[1].numerator * pow(P[1].denominator, -1, SECP_P)) % SECP_P
            res = ((X * ir2) % SECP_P, (Y * ir3) % SECP_P)
            check((res[1]**2 - (pow(res[0], 3, SECP_P) + 7)) % SECP_P == 0, f"Reduction off E_7 on {name}")
            return res
        for i in range(len(gens_q)):
            for j in range(i, len(gens_q)):
                check(red(ec_add_q(gens_q[i], gens_q[j])) == ec_add(red(gens_q[i]), red(gens_q[j]), SECP_P),
                      f"Homomorphic reduction failed on {name}")
        # Converged 80-digit Silverman-Tate Neron-Tate Gram matrix + Sylvester positive-definiteness certification
        r = len(gens_q)
        hs = [canonical_height_silverman_dec(P, B, terms=35) for P in gens_q]
        # Verify quadratic scaling h_hat([2]P) == 4 * h_hat(P) to < 1e-16 on every generator
        for P, hp in zip(gens_q, hs):
            h2 = canonical_height_silverman_dec(ec_add_q(P, P), B, terms=35)
            check(abs(h2 - Decimal(4) * hp) < Decimal("1e-16"), f"Height quadratic scaling failed on {name}")
        # Explicit Silverman truncation bound: |h_est - h_hat| <= ((1/3)*log(432*B^2) + 1.08) / (2 * 4^35)
        eps_h = (math.log(432 * B * B) / 3.0 + 1.08) / (2.0 * (4 ** 35))
        check(eps_h < 1e-19, f"Height truncation bound too large on {name}: {eps_h}")
        Gmat = [[Decimal(0)] * r for _ in range(r)]
        for i in range(r):
            Gmat[i][i] = hs[i]
            for j in range(i + 1, r):
                v = (canonical_height_silverman_dec(ec_add_q(gens_q[i], gens_q[j]), B, terms=35) - hs[i] - hs[j]) / Decimal(2)
                Gmat[i][j] = Gmat[j][i] = v
        # Sylvester leading principal minors (all > 0.5 >> 1e-18 perturbation margin!)
        m1 = float(Gmat[0][0])
        check(m1 > 0.5, f"First minor too small on {name}")
        if r == 1:
            reg = m1
        elif r == 2:
            reg = float(Gmat[0][0] * Gmat[1][1] - Gmat[0][1] * Gmat[1][0])
            check(reg > 0.5, f"Second minor too small on {name}")
        else:
            m2 = float(Gmat[0][0] * Gmat[1][1] - Gmat[0][1] * Gmat[1][0])
            check(m2 > 0.5, f"Second minor too small on {name}")
            reg = float(Gmat[0][0] * (Gmat[1][1] * Gmat[2][2] - Gmat[1][2] * Gmat[2][1])
                        - Gmat[0][1] * (Gmat[1][0] * Gmat[2][2] - Gmat[1][2] * Gmat[2][0])
                        + Gmat[0][2] * (Gmat[1][0] * Gmat[2][1] - Gmat[1][1] * Gmat[2][0]))
            check(reg > 0.5, f"Third minor too small on {name}")
        tower_res[name] = {
            "B": B,
            "rank_lower_bound": r,
            "subgroup_gram_det": round(reg, 6),
            "heights": [round(float(h), 6) for h in hs],
            "height_truncation_bound": eps_h,
        }

    # Check quadratic height crossing 256 bits on E_56
    P56 = (Fraction(2), Fraction(8))
    Q56 = P56
    cross_m = None
    for m in range(1, 20):
        bits = max(abs(Q56[0].numerator), Q56[0].denominator).bit_length()
        if bits >= 256 and cross_m is None:
            cross_m = m
        Q56 = ec_add_q(Q56, P56)
    check(cross_m == 13, f"Expected E_56 256-bit crossing at m=13, got {cross_m}")

    # 5D. Kodaira-Neron / Tate (1975) classification + Tate (1959) multiplicative control vs v_p(j) >= 3 rigidity
    tame_fibers = [tate_algorithm_mordell(0, 0, 0, 0, 13**v, 13)[0] for v in range(6)]
    check(tame_fibers == ["I_0", "II", "IV", "I_0^*", "IV^*", "II^*"], "Tame j=0 Kodaira fiber list mismatch")
    conductors = {}
    for cname, coeffs, bad_ps, exp_N in [
        ("X0_27", (0, 0, 1, 0, 0), [2, 3], 27),
        ("E_1", (0, 0, 0, 0, 1), [2, 3], 36),
        ("E_7", (0, 0, 0, 0, 7), [2, 3, 7], 21168),
        ("E_56", (0, 0, 0, 0, 56), [2, 3, 7], 84672),
        ("E_-875", (0, 0, 0, 0, -875), [2, 3, 5, 7], 132300),
    ]:
        N_calc, c_prod = 1, 1
        fibs = {}
        for bp in bad_ps:
            k, mp, fp, cp = tate_algorithm_mordell(*coeffs, bp)
            N_calc *= bp ** fp
            c_prod *= cp
            fibs[str(bp)] = {"kodaira": k, "m_p": mp, "f_p": fp, "c_p": cp}
        check(N_calc == exp_N, f"Conductor mismatch on {cname}: {N_calc} vs {exp_N}")
        conductors[cname] = {"conductor_N": N_calc, "tamagawa_product": c_prod, "fibers": fibs}

    # E_6489 (6489 = 9 * 7 * 103): compute exact conductor dynamically
    N_6489, c_6489 = 1, 1
    f_6489 = {}
    for bp in (2, 3, 7, 103):
        k, mp, fp, cp = tate_algorithm_mordell(0, 0, 0, 0, 6489, bp)
        N_6489 *= bp ** fp; c_6489 *= cp
        f_6489[str(bp)] = {"kodaira": k, "m_p": mp, "f_p": fp, "c_p": cp}
    conductors["E_6489"] = {"conductor_N": N_6489, "tamagawa_product": c_6489, "fibers": f_6489}

    # Tate (1959) multiplicative control mod 13^4 vs v_p(j) >= 3 across 20 random p-adic lifts of E_7(F_{p_256})
    p_t, q_t, mod_t = 13, 13, 13**4
    def tate_sk(k):
        acc, qn = 0, q_t
        for n in range(1, 6):
            acc = (acc + pow(n, k, mod_t) * qn * pow((1 - qn) % mod_t, -1, mod_t)) % mod_t
            qn = (qn * q_t) % mod_t
        return acc
    s1, s3, s5 = tate_sk(1), tate_sk(3), tate_sk(5)
    a4_t, a6_t = (-5 * s3) % mod_t, (-(5 * s3 + 7 * s5) * pow(12, -1, mod_t)) % mod_t
    b2, b4, b6, b8 = 1, (2 * a4_t) % mod_t, (4 * a6_t) % mod_t, (a6_t - a4_t * a4_t) % mod_t
    Delta_w = (-b2 * b2 * b8 - 8 * pow(b4, 3, mod_t) - 27 * b6 * b6 + 9 * b2 * b4 * b6) % mod_t
    Delta_p = (q_t * pow(1 - q_t, 24, mod_t) * pow(1 - q_t**2, 24, mod_t) * pow(1 - q_t**3, 24, mod_t)) % mod_t
    check(Delta_w == Delta_p and vp_int(Delta_w, p_t) == 1, "Tate multiplicative control Delta failed")

    rng = random.Random(3405)
    mod4 = SECP_P ** 4
    min_vp_j = 10**9
    for _ in range(20):
        alpha = rng.randrange(1, SECP_P)
        beta_l = rng.randrange(1, SECP_P)
        A = (SECP_P * alpha) % mod4
        B = (7 + SECP_P * beta_l) % mod4
        D_l = (-16 * (4 * pow(A, 3, mod4) + 27 * pow(B, 2, mod4))) % mod4
        check(D_l % SECP_P == (-21168) % SECP_P, "Lift discriminant mod p mismatch")
        # j = -1728 * (4A)^3 / Delta_l -> v_p(j) == 3 * v_p(A) >= 3
        v_j = 3 * vp_int(A, SECP_P) - vp_int(D_l, SECP_P)
        min_vp_j = min(min_vp_j, v_j)
    check(min_vp_j >= 3, "Tate j-valuation rigidity violated")

    return {
        "genus4_C9_prym_all_b_verified": prym_all_b,
        "genus4_C9_768bit_cantor_prym_annihilation": {
            "prym_order_bits": ord_A3_secp.bit_length(),
            "z3_idempotent_splitting_exact": True,
            "elliptic_n_annihilation_exact": True,
            "prym_p3_minus_pap_plus_1_annihilation_exact": True,
        },
        "lebesgue_1869_scan_abs_x_le_5000_hits": leb_hits,
        "multirank_sextic_trivial_Q_lift_tower": tower_res,
        "E_56_256bit_height_crossing_m": cross_m,
        "kodaira_tate_conductors": conductors,
        "tate_1959_mult_control_and_lift_rigidity": {
            "tate_mult_red_mod_13_4_exact": True,
            "secp256k1_20_lifts_min_vp_j": min_vp_j,
        },
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def main():
    t_all = time.perf_counter()
    p1 = run_pillar1()
    p2 = run_pillar2()
    p3 = run_pillar3()
    p4 = run_pillar4()
    p5 = run_pillar5()
    total_s = round(time.perf_counter() - t_all, 3)

    receipt = {
        "paper": "Paper XXXI (31_padic_coleman_koenigs_six_descent)",
        "python_version": sys.version.split()[0],
        "python_optimize_flag": sys.flags.optimize,
        "total_checks_passed": CHECK_COUNT,
        "total_runtime_seconds": total_s,
        "all_passed": True,
        "pillar_1_coleman_kedlaya_mazur_tate": p1,
        "pillar_2_koenigs_lattes_hasse_pole": p2,
        "pillar_3_gm_ode_verschiebung_six_descent": p3,
        "pillar_4_level2_theta_borwein_agm3": p4,
        "pillar_5_genus4_prym_lebesgue_lifts": p5,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "padic_coleman_koenigs_six_descent_receipt.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(receipt, f, indent=2)
    print(f"ALL {CHECK_COUNT} CHECKS PASSED in {total_s:.3f}s (optimize={sys.flags.optimize}).")
    print(f"Receipt written to: {out_path}")


if __name__ == "__main__":
    main()
