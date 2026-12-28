#!/usr/bin/env python3
"""
Standalone deterministic verifier for Paper XXXIV:
  Equicharacteristic Gauss-Manin Closure vs. Mixed-Characteristic q-Adic
  Buium-Witt Jet Towers, the Universal Finite-Field Weierstrass Heat Equation,
  Weil-Reciprocity Theta-Product Duality, Rank-3 Appell-Lerch Twisted BVPs,
  Odd-Power Lambda-Sobolev Towers, Atkin-Ruelle Unitarity, Characteristic-q
  Tate-Pairing Fourier Diagonalization, and Blind Odd-Moment Pole-Laurent
  Hankel Generator Recovery.

Runs cleanly under `python3 -O` using explicit `check(cond, msg)` gates
(no bare `assert` statements), zero third-party dependencies, and writes
`gauss_manin_buium_witt_heat_receipt.json` alongside this script.
"""

from __future__ import annotations

import json
import math
import os
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

# ============================================================================
# Explicit Verification Gate (Safe under `python3 -O`)
# ============================================================================

CHECKS_PASSED = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS_PASSED
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")
    CHECKS_PASSED += 1


# ============================================================================
# Basic Number Theory & Elliptic Curve Arithmetic on E_b: y^2 = x^3 + b
# ============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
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


def sqrt_mod(a: int, p: int) -> Optional[int]:
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    Q = p - 1
    S = 0
    while (Q & 1) == 0:
        Q >>= 1
        S += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    c = pow(z, Q, p)
    R = pow(a, (Q + 1) // 2, p)
    t = pow(a, Q, p)
    M = S
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (M - i - 1), p)
        R = (R * b) % p
        c = (b * b) % p
        t = (t * c) % p
        M = i
    return R


def find_omega(q: int) -> int:
    check(q % 3 == 1, f"q={q} must satisfy q == 1 mod 3")
    for g in range(2, q):
        w = pow(g, (q - 1) // 3, q)
        if w != 1:
            check((w * w + w + 1) % q == 0, "primitive cube root of unity")
            return w
    raise RuntimeError("omega not found")


Pt = Optional[Tuple[int, int]]


def ec_neg(P: Pt, q: int) -> Pt:
    if P is None:
        return None
    return (P[0], (-P[1]) % q)


def ec_cm_w(P: Pt, w: int, q: int) -> Pt:
    if P is None:
        return None
    return ((P[0] * w) % q, P[1])


def ec_slope(P: Pt, Q: Pt, q: int) -> int:
    if P is None or Q is None:
        return 0
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 != y2 or y1 == 0:
            return 0
        return (3 * x1 * x1 * pow(2 * y1, -1, q)) % q
    return ((y2 - y1) * pow((x2 - x1) % q, -1, q)) % q


def ec_add(P: Pt, Q: Pt, q: int) -> Pt:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 != y2 or y1 == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, q)) % q
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % q, -1, q)) % q
    x3 = (lam * lam - x1 - x2) % q
    y3 = (lam * (x1 - x3) - y1) % q
    return (x3, y3)


def ec_sub(P: Pt, Q: Pt, q: int) -> Pt:
    return ec_add(P, ec_neg(Q, q), q)


def ec_mul(k: int, P: Pt, q: int) -> Pt:
    if k < 0:
        return ec_mul(-k, ec_neg(P, q), q)
    R: Pt = None
    cur = P
    while k:
        if k & 1:
            R = ec_add(R, cur, q)
        cur = ec_add(cur, cur, q)
        k >>= 1
    return R


def find_eb_prime_order(q: int, b_param: int = 7, allow_anomalous: bool = False) -> Tuple[int, Pt]:
    """Find prime group order n and a generator G on E_b: y^2 = x^3 + b over F_q."""
    check(q % 3 == 1 and is_prime(q), f"q={q} must be prime == 1 mod 3")
    r0 = sqrt_mod(q - 3, q)
    check(r0 is not None, "sqrt(-3) exists mod q")
    if (r0 & 1) == 0:
        r0 = q - r0
    a0, b0 = 2 * q, r0
    while b0 * b0 >= 4 * q:
        a0, b0 = b0, a0 % b0
    v2 = (4 * q - b0 * b0) // 3
    v = math.isqrt(v2)
    check(v * v == v2, "Cornacchia norm decomposition")
    A, B = b0, v
    cands = [A, -A, (A + 3 * B) // 2, -(A + 3 * B) // 2, (A - 3 * B) // 2, -(A - 3 * B) // 2]
    pts: List[Pt] = []
    for x in range(2, min(q, 500)):
        y = sqrt_mod((x * x * x + b_param) % q, q)
        if y is not None and y != 0:
            pts.append((x, y))
            if len(pts) >= 4:
                break
    check(len(pts) >= 3, "enough affine sample points")
    for t in cands:
        n = q + 1 - t
        if not is_prime(n):
            continue
        if not allow_anomalous and n == q:
            continue
        if all(ec_mul(n, P, q) is None for P in pts):
            G = ec_mul((0x1337BEEF % (n - 2)) + 2, pts[0], q)
            check(G is not None, "valid generator")
            return n, G
    raise RuntimeError(f"Prime-order E_{b_param}(F_{q}) not found")


# ============================================================================
# Linear Algebra over F_q (Rank, Nullity, Univariate Rational Pade Degree)
# ============================================================================

def mat_rank_fq(M: List[List[int]], q: int) -> int:
    if not M:
        return 0
    A = [row[:] for row in M]
    rows = len(A)
    cols = len(A[0])
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = -1
        for i in range(r, rows):
            if A[i][c] % q != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        invp = pow(A[r][c] % q, -1, q)
        row_r = [(v * invp) % q for v in A[r]]
        A[r] = row_r
        for i in range(r + 1, rows):
            f = A[i][c] % q
            if f:
                row_i = A[i]
                for j in range(c, cols):
                    row_i[j] = (row_i[j] - f * row_r[j]) % q
        r += 1
    return r


def mat_nullspace_fq(M: List[List[int]], q: int) -> List[List[int]]:
    if not M:
        return []
    A = [[v % q for v in row] for row in M]
    rows = len(A)
    cols = len(A[0])
    piv_cols: List[int] = []
    is_piv = [False] * cols
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = -1
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        invp = pow(A[r][c], -1, q)
        A[r] = [(v * invp) % q for v in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                for j in range(c, cols):
                    A[i][j] = (A[i][j] - f * A[r][j]) % q
        piv_cols.append(c)
        is_piv[c] = True
        r += 1
    basis: List[List[int]] = []
    for c in range(cols):
        if is_piv[c]:
            continue
        v = [0] * cols
        v[c] = 1
        for i, pc in enumerate(piv_cols):
            v[pc] = (-A[i][c]) % q
        basis.append(v)
    return basis


def mat_det_fq(M: List[List[int]], q: int) -> int:
    n = len(M)
    A = [[v % q for v in row] for row in M]
    det = 1
    for i in range(n):
        piv = -1
        for r in range(i, n):
            if A[r][i] != 0:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = (-det) % q
        val = A[i][i]
        det = (det * val) % q
        invp = pow(val, -1, q)
        for r in range(i + 1, n):
            if A[r][i] != 0:
                f = (A[r][i] * invp) % q
                for c in range(i, n):
                    A[r][c] = (A[r][c] - f * A[i][c]) % q
    return det


def min_rat_pade_deg(xs: Sequence[int], ys: Sequence[int], q: int) -> int:
    """Minimal degree d <= (N-1)//2 such that P(x_i) - y_i Q(x_i) == 0 with Q != 0."""
    N = len(xs)
    maxd = N // 2

    def has_deg(d: int) -> bool:
        cols = 2 * d + 2
        if N < cols:
            return True
        A: List[List[int]] = []
        for x, y in zip(xs, ys):
            row = [0] * cols
            xp = 1
            for j in range(d + 1):
                row[j] = xp
                row[d + 1 + j] = (-y * xp) % q
                xp = (xp * x) % q
            A.append(row)
        return mat_rank_fq(A, q) < cols

    lo, hi = 0, maxd
    while lo < hi:
        mid = (lo + hi) // 2
        if has_deg(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


# ============================================================================
# Finite-Field Weierstrass Zeta, Barsotti-Weil Theta_T, & Truncated Series
# ============================================================================

def zeta_fq(P: Pt, q: int, n: int) -> int:
    """O(log n) evaluation via Universal Vectorial Extension E_b^nat = E_b x_lam G_a."""
    if P is None:
        return 0
    R: Pt = None
    aR = 0
    B: Pt = P
    aB = 0
    k = n
    while k:
        if k & 1:
            lam = ec_slope(R, B, q)
            R = ec_add(R, B, q)
            aR = (aR + aB + lam) % q
        if k > 1:
            lam = ec_slope(B, B, q)
            B = ec_add(B, B, q)
            aB = (aB + aB + lam) % q
        k >>= 1
    check(R is None, "n*P == O in zeta_fq")
    return (-aR * pow(n % q, -1, q)) % q


def eval_cT(A: Pt, B: Pt, T: Pt, q: int) -> Optional[int]:
    if A is None or B is None:
        return 1
    if A[0] == B[0] and (A[1] != B[1] or A[1] == 0):
        v = (T[0] - A[0]) % q
        return None if v == 0 else v
    S = ec_add(A, B, q)
    if S == T:
        return None
    if S == ec_neg(T, q):
        BmT = ec_sub(B, T, q)
        if BmT is None or A == ec_neg(BmT, q) or T == ec_neg(BmT, q):
            return None
        return (ec_slope(T, BmT, q) - ec_slope(A, BmT, q)) % q
    lam = ec_slope(A, B, q)
    ell = (T[1] - A[1] - lam * (T[0] - A[0])) % q
    ver = (T[0] - S[0]) % q
    if ver == 0:
        return None
    return (ell * pow(ver, -1, q)) % q


def theta_T_direct(P: Pt, T: Pt, q: int, n: int) -> Optional[int]:
    if T is None:
        return None
    if P is None:
        return 1
    if P[0] == T[0]:
        return None
    curR: Pt = None
    fR = 1
    baseP: Pt = P
    fB = 1
    k = n
    while k:
        if k & 1:
            c = eval_cT(curR, baseP, T, q)
            if c is None:
                return None
            fR = (fR * fB * c) % q
            curR = ec_add(curR, baseP, q)
        if k > 1:
            c = eval_cT(baseP, baseP, T, q)
            if c is None:
                return None
            fB = (fB * fB * c) % q
            baseP = ec_add(baseP, baseP, q)
        k >>= 1
    check(curR is None, "n*P == O in theta_T_direct")
    inv_n_qm1 = pow(n % (q - 1), -1, q - 1)
    return pow(fR, (q - 1) - inv_n_qm1, q)


def theta_T_total(P: Pt, T: Pt, G: Pt, q: int, n: int) -> int:
    check(T is not None and P != T, "Theta_T pole avoided")
    if P is None:
        return 1
    val = theta_T_direct(P, T, q, n)
    if val is not None:
        return val
    R = G
    for _ in range(64):
        PR = ec_add(P, R, q)
        if R is not None and PR is not None and T is not None and R[0] != T[0] and PR[0] != T[0]:
            c = eval_cT(P, R, T, q)
            thR = theta_T_direct(R, T, q, n)
            thPR = theta_T_direct(PR, T, q, n)
            if c is not None and c != 0 and thR is not None and thPR is not None:
                return (thPR * pow((thR * c) % q, -1, q)) % q
        R = ec_add(R, G, q)
    raise RuntimeError("theta_T_total fallback exhausted")


def theta_T_and_dlog_T(P: Pt, T: Pt, q: int, n: int) -> Tuple[int, int]:
    """Dual-number computation of (Theta_T(P), D_T log Theta_T(P)) on E_b."""
    check(P is not None and T is not None and P[0] != T[0], "distinct abscissas for dual Theta_T")
    xT = (T[0], (2 * T[1]) % q)
    yT = (T[1], (3 * T[0] * T[0]) % q)

    def d_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return ((a[0] * b[0]) % q, (a[0] * b[1] + a[1] * b[0]) % q)

    def d_inv(a: Tuple[int, int]) -> Tuple[int, int]:
        iv = pow(a[0], -1, q)
        return (iv, (-a[1] * iv * iv) % q)

    def d_sub(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return ((a[0] - b[0]) % q, (a[1] - b[1]) % q)

    def eval_c_dual(A: Pt, B: Pt) -> Tuple[int, int]:
        if A is None or B is None:
            return (1, 0)
        if A[0] == B[0] and (A[1] != B[1] or A[1] == 0):
            return d_sub(xT, (A[0], 0))
        lam = ec_slope(A, B, q)
        S = ec_add(A, B, q)
        ell = d_sub(d_sub(yT, (A[1], 0)), d_mul((lam, 0), d_sub(xT, (A[0], 0))))
        ver = d_sub(xT, (S[0], 0))
        return d_mul(ell, d_inv(ver))

    curR: Pt = None
    fR = (1, 0)
    baseP: Pt = P
    fB = (1, 0)
    k = n
    while k:
        if k & 1:
            c = eval_c_dual(curR, baseP)
            fR = d_mul(d_mul(fR, fB), c)
            curR = ec_add(curR, baseP, q)
        if k > 1:
            c = eval_c_dual(baseP, baseP)
            fB = d_mul(d_mul(fB, fB), c)
            baseP = ec_add(baseP, baseP, q)
        k >>= 1
    check(curR is None, "n*P == O in theta_T_and_dlog_T")
    inv_n_qm1 = pow(n % (q - 1), -1, q - 1)
    th = pow(fR[0], (q - 1) - inv_n_qm1, q)
    dlog = (-fR[1] * pow(fR[0], -1, q) * pow(n % q, -1, q)) % q
    return th, dlog


# ============================================================================
# Truncated Power Series F_q[eps]/(eps^5) for Equicharacteristic Gauss-Manin
# ============================================================================

def s5_add(a: List[int], b: List[int], q: int) -> List[int]:
    return [(a[i] + b[i]) % q for i in range(5)]


def s5_sub(a: List[int], b: List[int], q: int) -> List[int]:
    return [(a[i] - b[i]) % q for i in range(5)]


def s5_mul(a: List[int], b: List[int], q: int) -> List[int]:
    r = [0] * 5
    for i in range(5):
        if a[i]:
            for j in range(5 - i):
                if b[j]:
                    r[i + j] = (r[i + j] + a[i] * b[j]) % q
    return r


def s5_scale(s: int, a: List[int], q: int) -> List[int]:
    return [(s * v) % q for v in a]


def s5_inv(a: List[int], q: int) -> List[int]:
    r = [0] * 5
    inv0 = pow(a[0], -1, q)
    r[0] = inv0
    for k in range(1, 5):
        s = 0
        for j in range(1, k + 1):
            s = (s + a[j] * r[k - j]) % q
        r[k] = (-s * inv0) % q
    return r


S5Pt = Optional[Tuple[List[int], List[int]]]


def s5_ec_add(P: S5Pt, Q: S5Pt, q: int) -> S5Pt:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1[0] == x2[0]:
        check(y1[0] == y2[0] and y1[0] != 0, "no antipodal collision in s5_ec_add")
        num = s5_add(s5_scale(3, s5_mul(x1, x1, q), q), [0, 1, 0, 0, 0], q)
        lam = s5_mul(num, s5_inv(s5_add(y1, y1, q), q), q)
    else:
        lam = s5_mul(s5_sub(y2, y1, q), s5_inv(s5_sub(x2, x1, q), q), q)
    x3 = s5_sub(s5_sub(s5_mul(lam, lam, q), x1, q), x2, q)
    y3 = s5_sub(s5_mul(lam, s5_sub(x1, x3, q), q), y1, q)
    return (x3, y3)


def s5_ec_mul(k: int, P: S5Pt, q: int) -> S5Pt:
    R: S5Pt = None
    cur = P
    while k:
        if k & 1:
            R = s5_ec_add(R, cur, q)
        if k > 1:
            cur = s5_ec_add(cur, cur, q)
        k >>= 1
    return R


def canonical_lift_eps5(P: Pt, b_param: int, q: int, n: int) -> S5Pt:
    check(P is not None, "affine point for canonical_lift_eps5")
    q_inv_n = pow(q % n, -1, n)
    Q = ec_mul(q_inv_n, P, q)
    xQ = [Q[0], 0, 0, 0, 0]
    yQ = [Q[1], 0, 0, 0, 0]
    rhs = [(Q[1] * Q[1]) % q, Q[0] % q, 0, 0, 0]
    inv2y = pow(2 * Q[1], -1, q)
    for k in range(1, 5):
        sq = sum(yQ[j] * yQ[k - j] for j in range(1, k)) % q
        yQ[k] = ((rhs[k] - sq) * inv2y) % q
    tauP = s5_ec_mul(q, (xQ, yQ), q)
    check(tauP is not None and tauP[0][0] == P[0] and tauP[1][0] == P[1], "canonical lift mod eps^5 reduces to P")
    return tauP


def gauss_manin_ode_eps5(x0: int, y0: int, z0: int, b_param: int, q: int) -> Tuple[List[int], List[int], List[int]]:
    """Integrate the exact closed polynomial Gauss-Manin ODE on A^3_{(x,y,zeta)} mod eps^5 for general b."""
    Ddel = [(27 * b_param * b_param) % q, 0, 0, 4 % q, 0]
    invD = s5_inv(Ddel, q)
    inv2 = pow(2, -1, q)
    c9b = (9 * b_param) % q
    c6b = (6 * b_param) % q
    c9b_2 = (c9b * inv2) % q
    c27b_2 = (27 * b_param * inv2) % q
    xs = [x0, 0, 0, 0, 0]
    ys = [y0, 0, 0, 0, 0]
    zs = [z0, 0, 0, 0, 0]
    eps1 = [0, 1, 0, 0, 0]
    eps2 = [0, 0, 1, 0, 0]
    for step in range(4):
        x2 = s5_mul(xs, xs, q)
        rx = s5_add(
            s5_add(s5_scale(c9b, s5_add(s5_mul(ys, zs, q), x2, q), q), s5_scale(c6b, eps1, q), q),
            s5_scale(2, s5_mul(eps2, xs, q), q),
            q,
        )
        ry = s5_add(
            s5_mul(s5_scale(c9b_2, s5_add(s5_scale(3, x2, q), eps1, q), q), zs, q),
            s5_mul(s5_add(s5_scale(c27b_2, xs, q), s5_scale(3, eps2, q), q), ys, q),
            q,
        )
        rz = s5_sub(
            s5_mul(s5_sub(eps2, s5_scale(c9b_2, xs, q), q), zs, q),
            s5_scale(c9b_2, ys, q),
            q,
        )
        dx = s5_mul(rx, invD, q)
        dy = s5_mul(ry, invD, q)
        dz = s5_mul(rz, invD, q)
        k = step + 1
        invk = pow(k, -1, q)
        xs[k] = (dx[step] * invk) % q
        ys[k] = (dy[step] * invk) % q
        zs[k] = (dz[step] * invk) % q
    return xs, ys, zs


# ============================================================================
# Exact Z / q^r Z Arithmetic (r = 2, 3) & RCB Complete Projective Addition
# ============================================================================

def teich_mod_qr(a: int, q: int, r: int) -> int:
    mod = q ** r
    a %= q
    if a == 0:
        return 0
    x = a
    for _ in range(r - 1):
        x = pow(x, q, mod)
    return x


def sqrt_hensel_mod_qr(A: int, y0: int, q: int, r: int) -> int:
    mod = q ** r
    y = y0 % mod
    for _ in range(r):
        num = (y * y - A) % mod
        den = (2 * y) % mod
        y = (y - num * pow(den, -1, mod)) % mod
    return y


def rcb_add_mod(P: Tuple[int, int, int], Q: Tuple[int, int, int], a: int, b: int, mod: int) -> Tuple[int, int, int]:
    """Complete Renes-Costello-Batina projective addition on Y^2 Z = X^3 + a X Z^2 + b Z^3 mod M."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % mod
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % mod
    Z3 = (a * t4 + b3 * t2) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1_3 = (3 * t0 + a * t2) % mod
    t4_b = (b3 * t4 + a * (t0 - a * t2)) % mod
    Y3 = (Y3 + t1_3 * t4_b) % mod
    X3_out = (t3 * X3 - t5 * t4_b) % mod
    Z3_out = (t5 * Z3 + t3 * t1_3) % mod
    return (X3_out, Y3, Z3_out)


def rcb_neg_mod(P: Tuple[int, int, int], mod: int) -> Tuple[int, int, int]:
    return (P[0], (-P[1]) % mod, P[2])


def rcb_norm_mod(P: Tuple[int, int, int], q: int, mod: int) -> Tuple[int, int, int]:
    X, Y, Z = P
    if Z % q != 0:
        iz = pow(Z, -1, mod)
        return ((X * iz) % mod, (Y * iz) % mod, 1)
    iy = pow(Y, -1, mod)
    return ((X * iy) % mod, 1, (Z * iy) % mod)


def rcb_mul_mod(k: int, P: Tuple[int, int, int], a: int, b: int, mod: int) -> Tuple[int, int, int]:
    if k < 0:
        return rcb_neg_mod(rcb_mul_mod(-k, P, a, b, mod), mod)
    R = (0, 1, 0)
    cur = P
    while k:
        if k & 1:
            R = rcb_add_mod(R, cur, a, b, mod)
        if k > 1:
            cur = rcb_add_mod(cur, cur, a, b, mod)
        k >>= 1
    return R


def canonical_lift_qr(P: Pt, a_coeff: int, b_can: int, q: int, n: int, r: int) -> Tuple[int, int, int]:
    """Unique n-torsion lift of P on Y^2 Z = X^3 + a_coeff X Z^2 + b_can Z^3 mod q^r."""
    mod = q ** r
    if P is None:
        return (0, 1, 0)
    qinv_n = pow(q % n, -1, n)
    Q = ec_mul(pow(qinv_n, r - 1, n), P, q)
    tx = teich_mod_qr(Q[0], q, r)
    rhs = (tx * tx * tx + a_coeff * tx + b_can) % mod
    ty = sqrt_hensel_mod_qr(rhs, Q[1], q, r)
    cur = (tx, ty, 1)
    for _ in range(r - 1):
        cur = rcb_mul_mod(q, cur, a_coeff, b_can, mod)
    return rcb_norm_mod(cur, q, mod)


def compute_buium_jet_z3(P: Pt, b_can: int, q: int, n: int) -> Tuple[int, int, int, int]:
    """Returns (beta_q, beta_{q,2}, gamma_q, eta_q) on E_b^{can} mod q^3."""
    if P is None:
        return (0, 0, 0, 0)
    mod = q ** 3
    Ph = canonical_lift_qr(P, 0, b_can, q, n, 3)
    tx = teich_mod_qr(P[0], q, 3)
    ty = teich_mod_qr(P[1], q, 3)
    dx = (Ph[0] - tx) % mod
    dy = (Ph[1] - ty) % mod
    check(dx % q == 0 and dy % q == 0, "canonical lift matches Teichmuller mod q")
    beta1 = (dx // q) % q
    beta2 = (dx // (q * q)) % q
    gamma1 = (dy // q) % q
    eta1 = (beta1 * pow(2 * P[1], -1, q)) % q
    return beta1, beta2, gamma1, eta1


def buium_cocycle_z2(P: Pt, Q: Pt, b_can: int, q: int) -> int:
    mod = q * q
    S = ec_add(P, Q, q)

    def tlift(R: Pt) -> Tuple[int, int, int]:
        if R is None:
            return (0, 1, 0)
        tx = teich_mod_qr(R[0], q, 2)
        ty = sqrt_hensel_mod_qr((tx * tx * tx + b_can) % mod, R[1], q, 2)
        return (tx, ty, 1)

    diff = rcb_norm_mod(
        rcb_add_mod(rcb_add_mod(tlift(P), tlift(Q), 0, b_can, mod), rcb_neg_mod(tlift(S), mod), 0, b_can, mod),
        q,
        mod,
    )
    check(diff[0] % q == 0 and diff[1] == 1 and diff[2] % q == 0, "Buium cocycle lands in formal group")
    return (-(diff[0] // q)) % q


def zeta_q2(Phat: Tuple[int, int, int], q: int, n: int) -> int:
    """Exact O(log n) q-adic Universal Vectorial Extension zeta_{q^2}(P_hat) in Z/q^2 Z."""
    mod = q * q
    P = (Phat[0], Phat[1])

    def z2_slope(A: Optional[Tuple[int, int]], B: Optional[Tuple[int, int]]) -> int:
        if A is None or B is None:
            return 0
        if A[0] % q == B[0] % q:
            if A[1] % q != B[1] % q or A[1] % q == 0:
                return 0
            return (3 * A[0] * A[0] * pow((2 * A[1]) % mod, -1, mod)) % mod
        return ((B[1] - A[1]) * pow((B[0] - A[0]) % mod, -1, mod)) % mod

    def z2_add_pt(A: Optional[Tuple[int, int]], B: Optional[Tuple[int, int]]) -> Tuple[Optional[Tuple[int, int]], int]:
        if A is None:
            return B, 0
        if B is None:
            return A, 0
        if A[0] % q == B[0] % q and (A[1] % q != B[1] % q or A[1] % q == 0):
            return None, 0
        lam = z2_slope(A, B)
        x3 = (lam * lam - A[0] - B[0]) % mod
        y3 = (lam * (A[0] - x3) - A[1]) % mod
        return (x3, y3), lam

    R: Optional[Tuple[int, int]] = None
    aR = 0
    B: Optional[Tuple[int, int]] = P
    aB = 0
    k = n
    while k:
        if k & 1:
            R, lam = z2_add_pt(R, B)
            aR = (aR + aB + lam) % mod
        if k > 1:
            B, lam = z2_add_pt(B, B)
            aB = (aB + aB + lam) % mod
        k >>= 1
    check(R is None, "[n]P_hat == O mod q^2 in zeta_q2")
    return (-aR * pow(n % mod, -1, mod)) % mod


# ============================================================================
# Suite 1: Equicharacteristic All-Orders Gauss-Manin Closure & Triple Equivalence
# ============================================================================

def run_suite_1() -> Dict:
    # Includes E_7 at q=15973, 130579, general b=11 at q=16381, and live 256-bit E_7!
    p_256 = (1 << 256) - (1 << 32) - 977
    n_256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G_256 = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    curves = [
        ("E7_q15973", 7, 15973, *find_eb_prime_order(15973, 7)),
        ("E7_q130579", 7, 130579, *find_eb_prime_order(130579, 7)),
        ("E11_q16381", 11, 16381, *find_eb_prime_order(16381, 11)),
        ("E7_256bit", 7, p_256, n_256, G_256),
    ]
    scale_reports = []
    for label, b_param, q, n, G in curves:
        w = find_omega(q)
        T1 = ec_mul((n // 5) + 11, G, q)
        zG = zeta_fq(G, q, n)
        ntest = 8 if q.bit_length() <= 64 else 4
        triple_ok = 0
        gm_eps5_ok = 0
        eps2_closed_ok = 0
        mu6_ok = 0
        cob_ok = 0
        inv_12b2 = pow((12 * b_param * b_param) % q, -1, q)
        for i in range(1, ntest + 1):
            P = ec_mul(50 + 31 * i, G, q)
            tauP = canonical_lift_eps5(P, b_param, q, n)
            x_ser, y_ser = tauP
            # Triple equivalence:
            z1 = (((3 * b_param) * x_ser[1] - P[0] * P[0]) * pow(P[1], -1, q)) % q
            z2 = zeta_fq(P, q, n)
            _, dlog_th = theta_T_and_dlog_T(P, T1, q, n)
            z3 = (dlog_th + ec_slope(T1, ec_neg(P, q), q)) % q
            if z1 == z2 == z3:
                triple_ok += 1
            # Closed eps^2 check: xi_2 == (x^2 z^2 + 2xy z + x^3 + b)/(12 b^2)
            xi2_rhs = ((P[0] * P[0] * z2 * z2 + 2 * P[0] * P[1] * z2 + P[0] ** 3 + b_param) * inv_12b2) % q
            if x_ser[2] == xi2_rhs:
                eps2_closed_ok += 1
            # Full mod eps^5 ODE integration check:
            xg, yg, _ = gauss_manin_ode_eps5(P[0], P[1], z2, b_param, q)
            if xg == x_ser and yg == y_ser:
                gm_eps5_ok += 1
            # mu_6 omega^2 equivariance & oddness:
            zwP = zeta_fq(ec_cm_w(P, w, q), q, n)
            znP = zeta_fq(ec_neg(P, q), q, n)
            if zwP == (w * w * z2) % q and znP == (-z2) % q:
                mu6_ok += 1
            # Coboundary:
            if (zeta_fq(ec_add(P, G, q), q, n) - z2 - zG) % q == ec_slope(P, G, q):
                cob_ok += 1
        check(triple_ok == ntest, f"{label}: triple equivalence")
        check(gm_eps5_ok == ntest, f"{label}: Gauss-Manin eps^5 closure")
        check(eps2_closed_ok == ntest, f"{label}: closed eps^2 formula")
        check(mu6_ok == ntest, f"{label}: zeta mu_6 w^2 equivariance")
        check(cob_ok == ntest, f"{label}: zeta coboundary")
        scale_reports.append({
            "label": label,
            "b": b_param,
            "q_bits": q.bit_length(),
            "triple_equiv": f"{triple_ok}/{ntest}",
            "gm_eps5_closure": f"{gm_eps5_ok}/{ntest}",
            "eps2_closed_form": f"{eps2_closed_ok}/{ntest}",
            "mu6_w2_equiv": f"{mu6_ok}/{ntest}",
            "coboundary": f"{cob_ok}/{ntest}",
        })

    # Padé-vs-O(log n) circuit separation on E_7(F_163) and E_7(F_349)
    pade_sep = []
    for q in (163, 349):
        n, G = find_eb_prime_order(q, 7)
        w = find_omega(q)
        pts: List[Pt] = [None]
        for k in range(1, n):
            pts.append(ec_add(pts[-1], G, q))
        wG = ec_cm_w(G, w, q)
        lam_w = next(k for k in range(1, n) if pts[k] == wG)
        vis = [False] * n
        ts, vals, ctrl = [], [], []
        for k in range(1, n):
            if vis[k]:
                continue
            kw = (k * lam_w) % n
            kw2 = (kw * lam_w) % n
            for u in (k, n - k, kw, n - kw, kw2, n - kw2):
                vis[u] = True
            Pk = pts[k]
            xk, yk = Pk
            t = pow(xk, 3, q)
            zf = zeta_fq(Pk, q, n)
            ts.append(t)
            vals.append((yk * pow((xk * xk) % q, -1, q) * zf) % q)
        c_den = 11
        while any((t ** 3 + 2 * t + c_den) % q == 0 for t in ts):
            c_den += 1
        ctrl = [((3 * t ** 3 + 5 * t + 7) * pow((t ** 3 + 2 * t + c_den) % q, -1, q)) % q for t in ts]
        d_ctrl = min_rat_pade_deg(ts, ctrl, q)
        d_zeta = min_rat_pade_deg(ts, vals, q)
        M6 = (n - 1) // 6
        check(d_ctrl == 3 and d_zeta == M6 // 2, f"zeta orbifold Pade ceiling at q={q}")
        pade_sep.append({"q": q, "n": n, "M6": M6, "ceiling": M6 // 2, "ctrl_deg": d_ctrl, "A_zeta_pade": d_zeta})

    return {"scales": scale_reports, "orbifold_pade_separation": pade_sep}


# ============================================================================
# Suite 2: Mixed-Characteristic q-Adic Buium-Witt Jet Tower & Non-Closure
# ============================================================================

def run_suite_2() -> Dict:
    p_256 = (1 << 256) - (1 << 32) - 977
    n_256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G_256 = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    curves = [
        ("E7_q15973", 7, 15973, *find_eb_prime_order(15973, 7), True),
        ("E7_q130579", 7, 130579, *find_eb_prime_order(130579, 7), True),
        ("E5_q16417", 5, 16417, *find_eb_prime_order(16417, 5), False),
        ("E7_256bit", 7, p_256, n_256, G_256, False),
    ]
    reports = []
    for label, b_param, q, n, G, run_nonclosure in curves:
        w = find_omega(q)
        mod2 = q * q
        mod3 = q * q * q
        b_can3 = teich_mod_qr(b_param, q, 3)
        b_can2 = b_can3 % mod2
        w_tau2 = teich_mod_qr(w, q, 2)
        w2_tau2 = (w_tau2 * w_tau2) % mod2
        w_tau3 = teich_mod_qr(w, q, 3)

        # Find Frobenius pi = a + b*w in Z[w] with Tr(pi) = q + 1 - n, N(pi) = q
        t_q = q + 1 - n
        v2 = (4 * q - t_q * t_q) // 3
        pi_b = math.isqrt(v2)
        check(pi_b * pi_b == v2, f"{label}: Frobenius Cornacchia")
        pi_a = (t_q + pi_b) // 2

        def apply_cm_z3(a_c: int, b_c: int, Pz: Tuple[int, int, int]) -> Tuple[int, int, int]:
            aP = rcb_mul_mod(a_c, Pz, 0, b_can3, mod3)
            wP = ((w_tau3 * Pz[0]) % mod3, Pz[1], Pz[2])
            bwP = rcb_mul_mod(b_c, wP, 0, b_can3, mod3)
            return rcb_norm_mod(rcb_add_mod(aP, bwP, 0, b_can3, mod3), q, mod3)

        Ghat3 = canonical_lift_qr(G, 0, b_can3, q, n, 3)
        if apply_cm_z3(pi_a, pi_b, Ghat3) != Ghat3:
            pi_b = -pi_b
            pi_a = (t_q + pi_b) // 2

        # Sextic twist isomorphism E_b^int -> E_b^can mod q^2
        ratio_b = (b_can2 * pow(b_param % mod2, -1, mod2)) % mod2
        check(ratio_b % q == 1, "b_can / b == 1 mod q")
        u1 = ((ratio_b // q) * pow(6, -1, q)) % q
        u_tw = (1 + q * u1) % mod2
        u2_tw = (u_tw * u_tw) % mod2
        u3_tw = (u2_tw * u_tw) % mod2

        ntest = 6 if q.bit_length() <= 64 else 2
        canon_ok = frob_ok = twist_ok = mu6_ok = witt_ok = cob_ok = noncan_ok = zq2_ok = 0
        inv_3b = pow((3 * b_param) % q, -1, q)
        inv_6b = pow((6 * b_param) % q, -1, q)
        for i in range(1, ntest + 1):
            P = ec_mul(17 * i + 3, G, q)
            Q = ec_mul(23 * i + 5, G, q)
            Ph3 = canonical_lift_qr(P, 0, b_can3, q, n, 3)
            nPh3 = rcb_norm_mod(rcb_mul_mod(n, Ph3, 0, b_can3, mod3), q, mod3)
            if nPh3 == (0, 1, 0):
                canon_ok += 1
            if apply_cm_z3(pi_a, pi_b, Ph3) == Ph3:
                frob_ok += 1
            # Sextic twist mod q^2:
            Ph_int2 = canonical_lift_qr(P, 0, b_param % mod2, q, n, 2)
            if (u2_tw * Ph_int2[0]) % mod2 == Ph3[0] % mod2 and (u3_tw * Ph_int2[1]) % mod2 == Ph3[1] % mod2:
                twist_ok += 1
            # Buium jet & mu_6 omega-eigenspace:
            b1, _, g1, e1 = compute_buium_jet_z3(P, b_can3, q, n)
            wb1, _, _, we1 = compute_buium_jet_z3(ec_cm_w(P, w, q), b_can3, q, n)
            nb1, _, _, ne1 = compute_buium_jet_z3(ec_neg(P, q), b_can3, q, n)
            if wb1 == (w * b1) % q and nb1 == b1 and we1 == (w * e1) % q and ne1 == (-e1) % q:
                mu6_ok += 1
            # Witt-carry curve equation:
            tx2 = teich_mod_qr(P[0], q, 2)
            ty2 = teich_mod_qr(P[1], q, 2)
            wdiff = (tx2 ** 3 + b_can2 - ty2 * ty2) % mod2
            check(wdiff % q == 0, "Witt curve diff divisible by q")
            if (2 * P[1] * g1 - 3 * P[0] * P[0] * b1) % q == (wdiff // q) % q:
                witt_ok += 1
            # Buium coboundary:
            _, _, _, eQ = compute_buium_jet_z3(Q, b_can3, q, n)
            _, _, _, ePQ = compute_buium_jet_z3(ec_add(P, Q, q), b_can3, q, n)
            if (ePQ - e1 - eQ) % q == buium_cocycle_z2(P, Q, b_can2, q):
                cob_ok += 1
            # Non-Canonical q-Adic Tangent-Space Theorem (a = 5):
            a_nc = 5
            Ph_nc = canonical_lift_qr(P, (a_nc * q) % mod2, b_can2, q, n, 2)
            beta_nc = ((Ph_nc[0] - tx2) % mod2) // q
            zP = zeta_fq(P, q, n)
            dbeta_exp = (a_nc * inv_3b * (P[1] * zP + P[0] * P[0])) % q
            if (beta_nc - b1) % q == dbeta_exp:
                # Also verify eta shift
                ty_nc = sqrt_hensel_mod_qr((tx2 ** 3 + a_nc * q * tx2 + b_can2) % mod2, P[1], q, 2)
                D_nc = rcb_norm_mod(
                    rcb_add_mod(Ph_nc, rcb_neg_mod((tx2, ty_nc, 1), mod2), (a_nc * q) % mod2, b_can2, mod2),
                    q,
                    mod2,
                )
                eta_nc = (-(D_nc[0] // q)) % q
                deta_exp = (a_nc * inv_6b * (zP + P[0] * P[0] * pow(P[1], -1, q))) % q
                if (eta_nc - e1) % q == deta_exp:
                    noncan_ok += 1
            # q-adic Universal Vectorial Extension zeta_{q^2}(P_hat) mod q^2:
            Ph2 = (Ph3[0] % mod2, Ph3[1] % mod2, 1)
            Qh2 = canonical_lift_qr(Q, 0, b_can2, q, n, 2)
            PQh2 = rcb_norm_mod(rcb_add_mod(Ph2, Qh2, 0, b_can2, mod2), q, mod2)
            z2P = zeta_q2(Ph2, q, n)
            z2Q = zeta_q2(Qh2, q, n)
            z2PQ = zeta_q2(PQh2, q, n)
            lam2 = ((Qh2[1] - Ph2[1]) * pow((Qh2[0] - Ph2[0]) % mod2, -1, mod2)) % mod2
            wPh2 = ((w_tau2 * Ph2[0]) % mod2, Ph2[1], 1)
            z2wP = zeta_q2(wPh2, q, n)
            if z2P % q == zP and (z2PQ - z2P - z2Q) % mod2 == lam2 and z2wP == (w2_tau2 * z2P) % mod2:
                zq2_ok += 1

        check(canon_ok == ntest and frob_ok == ntest, f"{label}: canonical lift & Frobenius eigencondition")
        check(twist_ok == ntest and mu6_ok == ntest and witt_ok == ntest, f"{label}: twist/mu6/Witt curve")
        check(cob_ok == ntest and noncan_ok == ntest and zq2_ok == ntest, f"{label}: coboundary/noncan/zeta_q2")

        # Order-q^2 Non-Closure of beta_{q,2} & zeta_{q,1} (56 deg<=3 monomials -> nullity == 1) + Cauchy destruction
        nonclosure_beta2_null = None
        nonclosure_zq1_null = None
        rk_disp_beta = None
        rk_disp_beta_ctr = None
        rk_disp_eta_ctr = None
        if run_nonclosure:
            M_b2: List[List[int]] = []
            M_z1: List[List[int]] = []
            for r_idx in range(66):
                Pr = ec_mul(19 * r_idx + 11, G, q)
                b1, b2, _, _ = compute_buium_jet_z3(Pr, b_can3, q, n)
                zf = zeta_fq(Pr, q, n)
                Ph2 = canonical_lift_qr(Pr, 0, b_can2, q, n, 2)
                z2v = zeta_q2(Ph2, q, n)
                zq1 = ((z2v - teich_mod_qr(z2v % q, q, 2)) % mod2) // q

                def mon56(vs: List[int]) -> List[int]:
                    row = [1] + vs[:]
                    for a_i in range(5):
                        for b_i in range(a_i, 5):
                            row.append((vs[a_i] * vs[b_i]) % q)
                    for a_i in range(5):
                        for b_i in range(a_i, 5):
                            for c_i in range(b_i, 5):
                                row.append((vs[a_i] * vs[b_i] * vs[c_i]) % q)
                    return row

                M_b2.append(mon56([Pr[0], Pr[1], zf, b1, b2]))
                M_z1.append(mon56([Pr[0], Pr[1], zf, b1, zq1]))
            nonclosure_beta2_null = 56 - mat_rank_fq(M_b2, q)
            nonclosure_zq1_null = 56 - mat_rank_fq(M_z1, q)
            check(nonclosure_beta2_null == 1, f"{label}: beta_{{q,2}} non-closure nullity == 1")
            check(nonclosure_zq1_null == 1, f"{label}: zeta_{{q,1}} non-closure nullity == 1")
            if label == "E7_q15973":
                # Cauchy displacement destruction check (D=16): raw, centered beta, and centered eta
                D = 16
                Ps = [ec_mul(300 + i, G, q) for i in range(D)]
                Qs = [ec_mul(1000 + 37 * j, G, q) for j in range(D)]
                bP = [compute_buium_jet_z3(Pi, b_can3, q, n) for Pi in Ps]
                bQ = [compute_buium_jet_z3(Qj, b_can3, q, n) for Qj in Qs]
                Disp_beta: List[List[int]] = []
                Disp_beta_ctr: List[List[int]] = []
                Disp_eta_ctr: List[List[int]] = []
                for idx_i, Pi in enumerate(Ps):
                    row_raw, row_bctr, row_ectr = [], [], []
                    for idx_j, Qj in enumerate(Qs):
                        S = ec_add(Pi, Qj, q)
                        b1_s, _, _, e1_s = compute_buium_jet_z3(S, b_can3, q, n)
                        dx_pq = (Pi[0] - Qj[0]) % q
                        row_raw.append((dx_pq * b1_s) % q)
                        row_bctr.append((dx_pq * (b1_s - bP[idx_i][0] - bQ[idx_j][0])) % q)
                        row_ectr.append((dx_pq * (e1_s - bP[idx_i][3] - bQ[idx_j][3])) % q)
                    Disp_beta.append(row_raw)
                    Disp_beta_ctr.append(row_bctr)
                    Disp_eta_ctr.append(row_ectr)
                rk_disp_beta = mat_rank_fq(Disp_beta, q)
                rk_disp_beta_ctr = mat_rank_fq(Disp_beta_ctr, q)
                rk_disp_eta_ctr = mat_rank_fq(Disp_eta_ctr, q)
                check(
                    rk_disp_beta == D and rk_disp_beta_ctr == D and rk_disp_eta_ctr == D,
                    "Witt carries destroy rational Cauchy displacement (raw, centered beta, centered eta)",
                )

        reports.append({
            "label": label,
            "b": b_param,
            "q_bits": q.bit_length(),
            "canon_n_torsion_z3": f"{canon_ok}/{ntest}",
            "frob_eigen_z3": f"{frob_ok}/{ntest}",
            "sextic_twist_iso": f"{twist_ok}/{ntest}",
            "mu6_w_equiv": f"{mu6_ok}/{ntest}",
            "witt_curve_eq": f"{witt_ok}/{ntest}",
            "buium_coboundary": f"{cob_ok}/{ntest}",
            "noncan_tangent_theorem": f"{noncan_ok}/{ntest}",
            "zeta_q2_exact": f"{zq2_ok}/{ntest}",
            "nonclosure_beta2_5var_deg3_null": nonclosure_beta2_null,
            "nonclosure_zq1_5var_deg3_null": nonclosure_zq1_null,
            "rk_Disp_beta": rk_disp_beta,
            "rk_Disp_beta_ctr": rk_disp_beta_ctr,
            "rk_Disp_eta_ctr": rk_disp_eta_ctr,
        })

    # Anomalous (q=n=547, t_q=1) vs Near-Anomalous (q=823, n=829, t_q=-5) & Padé separation (q=163, 349)
    # 1) Anomalous q = 547: canonical lift (a_4 = 0) splits [547]P == O mod 547^2, while a_4 = q gives Smart dlog!
    q_anom = 547
    n_anom, G_anom = find_eb_prime_order(q_anom, 7, allow_anomalous=True)
    check(n_anom == q_anom, "anomalous curve q=n=547")
    mod2_a = q_anom * q_anom
    b_can_a = teich_mod_qr(7, q_anom, 2)

    def tlift_anom(P: Pt, a4: int) -> Tuple[int, int, int]:
        tx = teich_mod_qr(P[0], q_anom, 2)
        ty = sqrt_hensel_mod_qr((tx ** 3 + a4 * tx + b_can_a) % mod2_a, P[1], q_anom, 2)
        return (tx, ty, 1)

    qG_can = rcb_norm_mod(rcb_mul_mod(q_anom, tlift_anom(G_anom, 0), 0, b_can_a, mod2_a), q_anom, mod2_a)
    canon_splits_anom = (qG_can == (0, 1, 0))
    check(canon_splits_anom, "Serre-Tate canonical lift splits on anomalous q=547")

    qG_nc = rcb_norm_mod(rcb_mul_mod(q_anom, tlift_anom(G_anom, q_anom), q_anom, b_can_a, mod2_a), q_anom, mod2_a)
    phi_G = (-(qG_nc[0] // q_anom)) % q_anom
    check(phi_G != 0, "Smart lift non-canonical anomalous log nonzero")
    smart_ok = 0
    for k in range(1, 21):
        kG = ec_mul(k, G_anom, q_anom)
        qkG = rcb_norm_mod(rcb_mul_mod(q_anom, tlift_anom(kG, q_anom), q_anom, b_can_a, mod2_a), q_anom, mod2_a)
        phi_kG = (-(qkG[0] // q_anom)) % q_anom
        if (phi_kG * pow(phi_G, -1, q_anom)) % q_anom == k:
            smart_ok += 1
    check(smart_ok == 20, "Smart anomalous dlog 20/20 on a4=q")

    # 2) Padé separation of B_beta(x^3) = beta_q / x on q=163, 349, and near-anomalous q=823 (t_q = -5)
    beta_pade_rows = []
    for q in (163, 349, 823):
        n, G = find_eb_prime_order(q, 7)
        w = find_omega(q)
        b_can3 = teich_mod_qr(7, q, 3)
        pts: List[Pt] = [None]
        for _ in range(1, n):
            pts.append(ec_add(pts[-1], G, q))
        wG = ec_cm_w(G, w, q)
        lam_w = next(k for k in range(1, n) if pts[k] == wG)
        vis = [False] * n
        ts, bvals = [], []
        for k in range(1, n):
            if vis[k]:
                continue
            kw = (k * lam_w) % n
            kw2 = (kw * lam_w) % n
            for u in (k, n - k, kw, n - kw, kw2, n - kw2):
                vis[u] = True
            Pk = pts[k]
            b1 = compute_buium_jet_z3(Pk, b_can3, q, n)[0]
            ts.append(pow(Pk[0], 3, q))
            bvals.append((b1 * pow(Pk[0], -1, q)) % q)
        M6 = (n - 1) // 6
        d_beta = min_rat_pade_deg(ts, bvals, q)
        check(d_beta == M6 // 2, f"B_beta(x^3) Pade ceiling at q={q}")
        beta_pade_rows.append({"q": q, "n": n, "t_q": q + 1 - n, "M6": M6, "ceiling": M6 // 2, "B_beta_pade": d_beta})

    return {
        "scales": reports,
        "anomalous_q547": {"canon_lift_splits_mod_q2": canon_splits_anom, "smart_a4_eq_q_dlog": f"{smart_ok}/20"},
        "beta_orbifold_pade": beta_pade_rows,
    }


# ============================================================================
# Suite 3: Universal Weierstrass Heat Equation & Weil-Reciprocity Theta-Product
# ============================================================================

def compute_fs_alphas(pts: Sequence[Pt], q: int) -> List[int]:
    L = len(pts)
    lam12 = ec_slope(pts[0], pts[1], q)
    alphas = [0] * L
    fm_prev = [0] * L
    fm_curr = [0] * L
    for j in range(L):
        Pj = pts[j]
        dx = (Pj[0] - pts[0][0]) % q
        fm_prev[j] = dx
        fm_curr[j] = (Pj[1] - pts[0][1] - lam12 * dx) % q
    for m in range(1, L - 1):
        Pm1 = pts[m + 1]
        Pm = pts[m]
        am = ((Pm1[0] - Pm[0]) * fm_prev[m + 1] * pow(fm_curr[m + 1], -1, q)) % q
        alphas[m] = am
        fm_next = [0] * L
        for j in range(m + 2, L):
            Pj = pts[j]
            fm_next[j] = ((Pj[0] - Pm[0]) * fm_prev[j] - am * fm_curr[j]) % q
        fm_prev, fm_curr = fm_curr, fm_next
    return alphas


def eval_FL_pt(pts: Sequence[Pt], alphas: Sequence[int], P: Pt, q: int) -> int:
    lam12 = ec_slope(pts[0], pts[1], q)
    dx = (P[0] - pts[0][0]) % q
    fm_prev = dx
    fm_curr = (P[1] - pts[0][1] - lam12 * dx) % q
    for m in range(1, len(pts) - 1):
        Pm = pts[m]
        fm_next = ((P[0] - Pm[0]) * fm_prev - alphas[m] * fm_curr) % q
        fm_prev, fm_curr = fm_curr, fm_next
    return fm_curr


def run_suite_3() -> Dict:
    # 1) Universal WFS Heat Equation on Psi_3, Psi_5, Psi_7 for BOTH b=7 (q=130579) and b=11 (q=16381)
    def eval_psi_biv_at_eps0(m: int, x: int, y: int, b_param: int, q: int) -> Tuple[int, int, int, int]:
        """Return (Psi_m, D_P Psi_m, D_P^2 Psi_m, d_eps Psi_m) at eps=0 via exact polynomial division polys."""
        # Represent polynomials in x with eps^0 and eps^1 parts: (P0(x), P1(x))
        def padd(A: List[int], B: List[int]) -> List[int]:
            L = max(len(A), len(B))
            return [((A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0)) % q for i in range(L)]

        def psub(A: List[int], B: List[int]) -> List[int]:
            L = max(len(A), len(B))
            return [((A[i] if i < len(A) else 0) - (B[i] if i < len(B) else 0)) % q for i in range(L)]

        def pmul(A: List[int], B: List[int]) -> List[int]:
            R = [0] * (len(A) + len(B) - 1)
            for i, a in enumerate(A):
                if a:
                    for j, bv in enumerate(B):
                        if bv:
                            R[i + j] = (R[i + j] + a * bv) % q
            return R

        def dadd(U: Tuple[List[int], List[int]], V: Tuple[List[int], List[int]]) -> Tuple[List[int], List[int]]:
            return (padd(U[0], V[0]), padd(U[1], V[1]))

        def dsub(U: Tuple[List[int], List[int]], V: Tuple[List[int], List[int]]) -> Tuple[List[int], List[int]]:
            return (psub(U[0], V[0]), psub(U[1], V[1]))

        def dmul(U: Tuple[List[int], List[int]], V: Tuple[List[int], List[int]]) -> Tuple[List[int], List[int]]:
            return (pmul(U[0], V[0]), padd(pmul(U[0], V[1]), pmul(U[1], V[0])))

        # Even/odd reduced psi polynomials: psi_1=1, psi_2/(2y)=1, psi_3, psi_4/(2y), f4y2 = 4(x^3+eps*x+b)
        f4y2 = ([4 * b_param % q, 0, 0, 4 % q], [0, 4 % q])
        f16y4 = dmul(f4y2, f4y2)
        p1 = ([1], [0])
        p2r = ([1], [0])
        p3 = ([0, (12 * b_param) % q, 0, 0, 3 % q], [0, 0, 6 % q])
        p4r = (
            [(-16 * b_param * b_param) % q, 0, 0, (40 * b_param) % q, 0, 0, 2 % q],
            [0, (-8 * b_param) % q, 0, 0, 10 % q],
        )  # psi_4 / (2y) = 2*(x^6 + 5 eps x^4 + 20 b x^3 - 4 b eps x - 8 b^2) mod eps^2
        p5 = dsub(dmul(dmul(p4r, f16y4), dmul(p2r, dmul(p2r, p2r))), dmul(p1, dmul(p3, dmul(p3, p3))))
        p7 = dsub(dmul(p5, dmul(p3, dmul(p3, p3))), dmul(p2r, dmul(f16y4, dmul(p4r, dmul(p4r, p4r)))))
        target = {3: p3, 5: p5, 7: p7}[m]
        inv_m = pow(m, -1, q)
        P0 = [(c * inv_m) % q for c in target[0]]
        P1 = [(c * inv_m) % q for c in target[1]]

        def peval(P: List[int], xv: int) -> int:
            acc = 0
            for c in reversed(P):
                acc = (acc * xv + c) % q
            return acc

        dP0 = [(i * P0[i]) % q for i in range(1, len(P0))]
        ddP0 = [(i * dP0[i]) % q for i in range(1, len(dP0))]
        f0 = peval(P0, x)
        fx = peval(dP0, x)
        fxx = peval(ddP0, x)
        feps = peval(P1, x)
        D1 = (2 * y * fx) % q
        D2 = (4 * (x ** 3 + b_param) * fxx + 6 * x * x * fx) % q
        return f0, D1, D2, feps

    heat_reports = []
    for label, b_param, q in [("E7_q130579", 7, 130579), ("E11_q16381", 11, 16381)]:
        n, G = find_eb_prime_order(q, b_param)
        ok_m = {}
        for m in (3, 5, 7):
            all_zero = True
            for s in range(1, 12):
                P = ec_mul(37 * s + 19, G, q)
                f0, D1, D2, feps = eval_psi_biv_at_eps0(m, P[0], P[1], b_param, q)
                m2 = (m * m) % q
                lhs = (
                    2 * P[1] * D2
                    - 4 * m2 * P[0] * P[0] * D1
                    + 2 * m2 * (m2 - 1) * P[0] * P[1] * f0
                    - 24 * b_param * m2 * P[1] * feps
                ) % q
                if lhs != 0:
                    all_zero = False
            check(all_zero, f"{label}: WFS Heat Equation on Psi_{m}")
            ok_m[f"psi_{m}"] = all_zero

        # Pure-Boundary Heat Residue Defect Theorem & Modular-Heat BVP on Pi_L (L = 16)
        L = 16
        G_eps = canonical_lift_eps5(G, b_param, q, n)
        kG_eps: List[S5Pt] = [G_eps]
        for _ in range(1, L):
            kG_eps.append(s5_ec_add(kG_eps[-1], G_eps, q))
        rG: List[Pt] = [None]
        z_rG = [0] * (2 * L + 1)
        zG = zeta_fq(G, q, n)
        for r in range(1, 2 * L + 1):
            rG.append(ec_add(rG[-1], G, q))
            if r == 1:
                z_rG[1] = zG
            else:
                z_rG[r] = (z_rG[r - 1] + zG + ec_slope(rG[r - 1], G, q)) % q
        res_ok = 0
        twoL1 = (2 * L + 1) % q
        for j in range(1, L + 1):
            Pj = rG[j]
            xj, yj = Pj
            sum_inv = 0
            for k in range(1, L + 1):
                if k != j:
                    Pk = rG[k]
                    sum_inv = (sum_inv + pow((xj - Pk[0]) % q, -1, q)) % q
            res_D2 = (8 * yj * yj * sum_inv + 6 * xj * xj) % q
            res_x2p = (-4 * twoL1 * xj * xj) % q
            kGj = kG_eps[j - 1]
            res_de = (12 * b_param * twoL1 * kGj[0][1]) % q
            res_H = (res_D2 + res_x2p + res_de) % q
            bdy_z = sum(z_rG[r] for r in range(L - j + 1, L + j + 1)) % q
            if res_H == (4 * yj * bdy_z) % q:
                res_ok += 1
        check(res_ok == L, f"{label}: Pure-Boundary Heat Residue Defect {res_ok}/{L}")

        # Non-canonical lift = canonical + delta * D_G decomposition AND direct Corollary 4.3 heat residue shift +12*b*(2L+1)*delta_j
        delta_nc = 11
        G_nc_x = G_eps[0][:]
        G_nc_y = G_eps[1][:]
        G_nc_x[1] = (G_nc_x[1] + delta_nc * 2 * G[1]) % q
        G_nc_y[1] = (G_nc_y[1] + delta_nc * 3 * G[0] * G[0]) % q
        cur_nc: S5Pt = (G_nc_x, G_nc_y)
        nc_ok = True
        nc_heat_shift_ok = 0
        for k in range(1, L + 1):
            diff_x1 = (cur_nc[0][1] - kG_eps[k - 1][0][1]) % q  # type: ignore[index]
            if diff_x1 != (k * delta_nc * 2 * rG[k][1]) % q:  # type: ignore[index]
                nc_ok = False
            # Direct heat residue shift on non-canonical lift:
            Pk_pt = rG[k]
            xk, yk = Pk_pt
            sum_inv_k = sum(pow((xk - rG[m_i][0]) % q, -1, q) for m_i in range(1, L + 1) if m_i != k) % q
            res_base_k = (8 * yk * yk * sum_inv_k + 6 * xk * xk - 4 * twoL1 * xk * xk) % q
            res_H_can_k = (res_base_k + 12 * b_param * twoL1 * kG_eps[k - 1][0][1]) % q
            res_H_nc_k = (res_base_k + 12 * b_param * twoL1 * cur_nc[0][1]) % q  # type: ignore[index]
            if (res_H_nc_k - res_H_can_k) % q == (12 * b_param * twoL1 * diff_x1) % q:
                nc_heat_shift_ok += 1
            if k < L:
                cur_nc = s5_ec_add(cur_nc, (G_nc_x, G_nc_y), q)
        check(nc_ok and nc_heat_shift_ok == L, f"{label}: non-canonical lift decomposition & Corollary 4.3 heat shift")
        heat_reports.append({
            "label": label,
            "b": b_param,
            "q": q,
            "wfs_heat": ok_m,
            "heat_residue_defect": f"{res_ok}/{L}",
            "noncan_decomp_exact": nc_ok,
            "noncan_heat_shift": f"{nc_heat_shift_ok}/{L}",
        })

    # 2) Parameter-Free Weil-Reciprocity Theta-Product Duality & Frobenius-Fay Cauchy Determinant
    p_256 = (1 << 256) - (1 << 32) - 977
    n_256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G_256 = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    weil_reports = []
    for label, q, n, G, L in [
        ("E7_q15973", 15973, *find_eb_prime_order(15973, 7), 16),
        ("E7_q130579", 130579, *find_eb_prime_order(130579, 7), 32),
        ("E7_256bit", p_256, n_256, G_256, 16),
    ]:
        # Weil antisymmetry Theta_A(Q) == -Theta_Q(A)
        ntest = 6 if q.bit_length() <= 64 else 3
        antisym_ok = 0
        for i in range(1, ntest + 1):
            A = ec_mul(50 + 29 * i, G, q)
            Q = ec_mul(300 + 41 * i, G, q)
            if (theta_T_total(Q, A, G, q, n) + theta_T_total(A, Q, G, q, n)) % q == 0:
                antisym_ok += 1
        check(antisym_ok == ntest, f"{label}: Weil antisymmetry")

        # Parameter-free Weil-reciprocity product F_L(Q) * Theta_Q(R_L) * prod Theta_Q(kG) == c_sign in {+1, -1}
        kG: List[Pt] = [G]
        for _ in range(1, L):
            kG.append(ec_add(kG[-1], G, q))
        alphas = compute_fs_alphas(kG, q)
        RL = ec_neg(ec_mul((L * (L + 1) // 2) % n, G, q), q)
        wr_ok = 0
        c_sign_ref = None
        for i in range(1, ntest + 1):
            Q = ec_mul(3 * L + 211 + 37 * i, G, q)
            fq = eval_FL_pt(kG, alphas, Q, q)
            thG = theta_T_total(G, Q, G, q, n)
            th_cur = thG
            prod_th = thG
            for k in range(1, L):
                c = eval_cT(kG[k - 1], G, Q, q)
                check(c is not None, "c_Q defined in WR product")
                th_cur = (th_cur * thG * c) % q
                prod_th = (prod_th * th_cur) % q
            th_RL = theta_T_total(RL, Q, G, q, n)
            prod_all = (fq * th_RL * prod_th) % q
            if c_sign_ref is None:
                c_sign_ref = prod_all
            if prod_all in (1, q - 1) and prod_all == c_sign_ref:
                wr_ok += 1
        check(wr_ok == ntest and c_sign_ref == 1, f"{label}: Parameter-Free Weil-Reciprocity Theta-Product == +1")

        # Explicit odd-L verification (L in {1, 3, 5, 17}): c_sign == +1 unconditionally for all L
        odd_L_list = [1, 3, 5, 17] if q.bit_length() <= 64 else [1, 3, 17]
        odd_wr_ok = 0
        for Lo in odd_L_list:
            Q_o = ec_mul(3 * Lo + 317, G, q)
            kGo: List[Pt] = [G]
            for _ in range(1, Lo):
                kGo.append(ec_add(kGo[-1], G, q))
            if Lo == 1:
                fq_o = (Q_o[0] - G[0]) % q
            else:
                alp_o = compute_fs_alphas(kGo, q)
                fq_o = eval_FL_pt(kGo, alp_o, Q_o, q)
            RLo = ec_neg(ec_mul((Lo * (Lo + 1) // 2) % n, G, q), q)
            thGo = theta_T_total(G, Q_o, G, q, n)
            th_c = thGo
            pr_th = thGo
            for k_i in range(1, Lo):
                c_i = eval_cT(kGo[k_i - 1], G, Q_o, q)
                check(c_i is not None, "c_Q defined in odd-L WR product")
                th_c = (th_c * thGo * c_i) % q
                pr_th = (pr_th * th_c) % q
            th_RLo = theta_T_total(RLo, Q_o, G, q, n)
            if (fq_o * th_RLo * pr_th) % q == 1:
                odd_wr_ok += 1
        check(odd_wr_ok == len(odd_L_list), f"{label}: odd-L Weil-Reciprocity product == +1")

        # Unshifted Baby-Giant Weil-Reciprocity Identity eq. (20) across even & odd (L, M): (-1)^{(L+1)(M+1)}
        unshifted_pairs = [(4, 4), (3, 4), (5, 3)] if q.bit_length() <= 64 else [(4, 4), (3, 4)]
        bg_unshifted_ok = 0
        for Lb, Mb in unshifted_pairs:
            Sb = ec_mul(2 * Lb + 5, G, q)
            A_pts = [ec_mul(a_i + 1, G, q) for a_i in range(Lb)]
            B_pts = [ec_mul(b_i + 1, Sb, q) for b_i in range(Mb)]
            alp_A = compute_fs_alphas(A_pts, q)
            alp_B2 = compute_fs_alphas(B_pts, q)
            RA = ec_neg(ec_mul(Lb * (Lb + 1) // 2, G, q), q)
            RB2 = ec_neg(ec_mul(Mb * (Mb + 1) // 2, Sb, q), q)
            num_u = eval_FL_pt(A_pts, alp_A, RB2, q)
            for bp in B_pts:
                num_u = (num_u * eval_FL_pt(A_pts, alp_A, bp, q)) % q
            den_u = eval_FL_pt(B_pts, alp_B2, RA, q)
            for ap in A_pts:
                den_u = (den_u * eval_FL_pt(B_pts, alp_B2, ap, q)) % q
            exp_sign = 1 if ((Lb + 1) * (Mb + 1)) % 2 == 0 else (q - 1)
            if (num_u * pow(den_u, -1, q)) % q == exp_sign:
                bg_unshifted_ok += 1
        check(bg_unshifted_ok == len(unshifted_pairs), f"{label}: unshifted Baby-Giant Weil reciprocity (-1)^((L+1)(M+1))")

        # Baby-Giant Weil-Reciprocity Q-Shifted Cross-Evaluation Duality (B=4, M=4) -> +1
        B_bg, M_bg = 4, 4
        S_bg = ec_mul(2 * B_bg + 1, G, q)
        b_pts = [ec_mul(b + 1, G, q) for b in range(B_bg)]
        m_pts = [ec_mul(j + 1, S_bg, q) for j in range(M_bg)]
        alp_B = compute_fs_alphas(b_pts, q)
        alp_M = compute_fs_alphas(m_pts, q)
        RB = ec_neg(ec_mul(B_bg * (B_bg + 1) // 2, G, q), q)
        RM = ec_neg(ec_mul(M_bg * (M_bg + 1) // 2, S_bg, q), q)
        bg_ok = 0
        c_dual_ref = None
        for i in range(1, ntest + 1):
            Q = ec_mul(5 * L + 401 + 53 * i, G, q)
            numL = eval_FL_pt(b_pts, alp_B, ec_add(Q, RM, q), q)
            for mp in m_pts:
                numL = (numL * eval_FL_pt(b_pts, alp_B, ec_add(Q, mp, q), q)) % q
            denL = pow(eval_FL_pt(b_pts, alp_B, Q, q), M_bg + 1, q)
            lhs = (numL * pow(denL, -1, q)) % q

            numR = eval_FL_pt(m_pts, alp_M, ec_sub(RB, Q, q), q)
            for bp in b_pts:
                numR = (numR * eval_FL_pt(m_pts, alp_M, ec_sub(bp, Q, q), q)) % q
            denR = pow(eval_FL_pt(m_pts, alp_M, ec_neg(Q, q), q), B_bg + 1, q)
            rhs = (numR * pow(denR, -1, q)) % q
            ratio = (lhs * pow(rhs, -1, q)) % q
            if c_dual_ref is None:
                c_dual_ref = ratio
            if ratio in (1, q - 1) and ratio == c_dual_ref:
                bg_ok += 1
        check(bg_ok == ntest, f"{label}: Baby-Giant Weil-Reciprocity Duality")

        # Frobenius-Fay Elliptic Cauchy Determinant (m = 2..5 on small curves, m = 2..3 on 256-bit)
        T1 = ec_mul((n // 5) + 11, G, q)
        T2 = ec_mul((n // 7) + 19, G, q)
        max_m = 5 if q.bit_length() <= 64 else 3
        fay_ok = True
        for m in range(2, max_m + 1):
            Ps = [ec_mul(37 * i + 5, G, q) for i in range(m)]
            Qs = [ec_mul(53 * i + 17, G, q) for i in range(m)]
            S_sum: Pt = None
            for i in range(m):
                S_sum = ec_add(S_sum, ec_sub(Ps[i], Qs[i], q), q)
            M1 = [[pow(theta_T_total(ec_sub(Ps[i], Qs[j], q), T1, G, q, n), -1, q) for j in range(m)] for i in range(m)]
            M2 = [[pow(theta_T_total(ec_sub(Ps[i], Qs[j], q), T2, G, q, n), -1, q) for j in range(m)] for i in range(m)]
            lhs = (mat_det_fq(M1, q) * pow(mat_det_fq(M2, q), -1, q)) % q
            rhs = (theta_T_total(S_sum, T2, G, q, n) * pow(theta_T_total(S_sum, T1, G, q, n), -1, q)) % q
            if lhs != rhs:
                fay_ok = False
        check(fay_ok, f"{label}: Frobenius-Fay Elliptic Cauchy Determinant")

        weil_reports.append({
            "label": label,
            "L": L,
            "theta_antisym": f"{antisym_ok}/{ntest}",
            "wr_FL_theta_prod": f"{wr_ok}/{ntest}",
            "wr_odd_L_plus1": f"{odd_wr_ok}/{len(odd_L_list)}",
            "c_sign": "+1" if c_sign_ref == 1 else "-1",
            "wr_bg_unshifted_exact": f"{bg_unshifted_ok}/{len(unshifted_pairs)}",
            "wr_bg_duality": f"{bg_ok}/{ntest}",
            "c_dual": "+1" if c_dual_ref == 1 else "-1",
            "fay_cauchy_det_exact": fay_ok,
        })

    return {"heat_equation": heat_reports, "weil_reciprocity_and_fay": weil_reports}


# ============================================================================
# Suite 4: Rank-3 Appell-Lerch, Affine Gauss Sum, Cubic Green, & Lambda-Sobolev
# ============================================================================

def run_suite_4() -> Dict:
    # 1) Rank-3 Appell-Lerch Twisted BVP & Kronecker-Szego Rank-2 Kernel (q = 15973, 130579)
    al_reports = []
    for q, L in [(15973, 16), (130579, 32)]:
        n, G = find_eb_prime_order(q, 7)
        w = find_omega(q)
        T = ec_mul((n // 3 + 37) % (n - 2) + 2, G, q)
        LG = ec_mul(L, G, q)
        ks_ok = refl_ok = mu6_ok = 0
        for i in range(1, 9):
            P = ec_mul(100 + 29 * i, G, q)
            A = ec_mul(300 + 41 * i, G, q)
            c_val = eval_cT(P, A, T, q)
            AmT = ec_sub(A, T, q)
            if c_val == (ec_slope(T, AmT, q) - ec_slope(P, AmT, q)) % q:
                ks_ok += 1
            thP = theta_T_total(P, T, G, q, n)
            thmP = theta_T_total(ec_neg(P, q), T, G, q, n)
            if (thP * thmP * (T[0] - P[0])) % q == 1:
                refl_ok += 1
            if theta_T_total(ec_cm_w(P, w, q), ec_cm_w(T, w, q), G, q, n) == (w * thP) % q:
                mu6_ok += 1
        check(ks_ok == 8 and refl_ok == 8 and mu6_ok == 8, f"q={q}: Kronecker-Szego / refl / mu6")

        # Rank-3 matrix audit (D = 16)
        D = 16
        mu_rk = 17 % q
        muL = pow(mu_rk, L, q)
        Ps = [ec_mul((n // 7 + 11 + 19 * i) % (n - 2) + 2, G, q) for i in range(D)]
        Ts = [ec_mul(((3 * n) // 7 + 23 + 23 * j) % (n - 2) + 2, G, q) for j in range(D)]
        kG: List[Pt] = [None]
        for _ in range(L):
            kG.append(ec_add(kG[-1], G, q))
        # Deterministic scrambled A_arb
        A_arb: List[Pt] = [None]
        rng = 0xCAFEBABE12345678 ^ q
        for _ in range(1, L):
            while True:
                rng = ((rng ^ (rng << 13)) & 0xFFFFFFFFFFFFFFFF)
                rng ^= (rng >> 7)
                rng = ((rng ^ (rng << 17)) & 0xFFFFFFFFFFFFFFFF)
                cand = ec_mul((rng % (n - 10)) + 5, G, q)
                bad = False
                for Tj in Ts:
                    if cand[0] == Tj[0]:
                        bad = True
                        break
                    for Pi in Ps:
                        S1 = ec_add(Pi, cand, q)
                        S2 = ec_add(ec_add(Pi, G, q), cand, q)
                        if S1 is None or S2 is None or S1[0] == Tj[0] or S2[0] == Tj[0]:
                            bad = True
                            break
                    if bad:
                        break
                if not bad:
                    A_arb.append(cand)
                    break

        K_raw = [[0] * D for _ in range(D)]
        K_clr = [[0] * D for _ in range(D)]
        N_dyn = [[0] * D for _ in range(D)]
        NTdiff_dyn_clr = [[0] * D for _ in range(D)]
        NTdiff_arb_clr = [[0] * D for _ in range(D)]
        for j in range(D):
            Tj = Ts[j]
            thG_j = theta_T_total(G, Tj, G, q, n)
            w_dyn = []
            w_arb = []
            mup = 1
            for k in range(L):
                w_dyn.append((mup * theta_T_total(kG[k], Tj, G, q, n)) % q)
                w_arb.append((mup * theta_T_total(A_arb[k], Tj, G, q, n)) % q)
                mup = (mup * mu_rk) % q
            LGmTj = ec_sub(LG, Tj, q)
            thLG_j = theta_T_total(LG, Tj, G, q, n)
            for i in range(D):
                Pi = Ps[i]
                PiG = ec_add(Pi, G, q)
                cKL = eval_cT(Pi, LG, Tj, q)
                cPiG = eval_cT(Pi, G, Tj, q)
                cf = (Pi[0] - LGmTj[0]) % q
                K_raw[i][j] = cKL
                K_clr[i][j] = (cf * cKL) % q
                sd0 = sd1 = sa0 = sa1 = 0
                for k in range(L):
                    cd0 = eval_cT(Pi, kG[k], Tj, q)
                    cd1 = eval_cT(PiG, kG[k], Tj, q)
                    ca0 = eval_cT(Pi, A_arb[k], Tj, q)
                    ca1 = eval_cT(PiG, A_arb[k], Tj, q)
                    sd0 = (sd0 + w_dyn[k] * cd0) % q
                    sd1 = (sd1 + w_dyn[k] * cd1) % q
                    sa0 = (sa0 + w_arb[k] * ca0) % q
                    sa1 = (sa1 + w_arb[k] * ca1) % q
                N_dyn[i][j] = sd0
                tw = (mu_rk * thG_j * cPiG) % q
                td_dyn = (tw * sd1 - sd0) % q
                td_arb = (tw * sa1 - sa0) % q
                check(td_dyn == (muL * thLG_j * cKL - 1) % q, "Appell-Lerch twisted BVP exact")
                NTdiff_dyn_clr[i][j] = (cf * td_dyn) % q
                NTdiff_arb_clr[i][j] = (cf * td_arb) % q

        rk_K_raw = mat_rank_fq(K_raw, q)
        rk_K_clr = mat_rank_fq(K_clr, q)
        rk_N_dyn = mat_rank_fq(N_dyn, q)
        rk_NT_dyn = mat_rank_fq(NTdiff_dyn_clr, q)
        rk_NT_arb = mat_rank_fq(NTdiff_arb_clr, q)
        check(rk_K_raw == D and rk_K_clr == 2, f"q={q}: Kronecker-Szego rank 16->2")
        check(rk_N_dyn == D and rk_NT_dyn == 3 and rk_NT_arb == D, f"q={q}: Appell-Lerch rank 3 vs 16")
        al_reports.append({
            "q": q,
            "L": L,
            "rk_K_raw": rk_K_raw,
            "rk_K_clr": rk_K_clr,
            "rk_N_dyn": rk_N_dyn,
            "rk_NTdiff_dyn_clr": rk_NT_dyn,
            "rk_NTdiff_arb_clr": rk_NT_arb,
        })

    # 2) Purely-Odd Affine Elliptic Gauss Sum C_aff(T) = x y C_odd(x^3) & Cubic Green G_{1,w,w^2} + Anomalous Linear DLog
    gauss_cubic_reports = []
    for q, is_anom in [(163, False), (349, False), (547, True)]:
        n, G = find_eb_prime_order(q, 7, allow_anomalous=is_anom)
        w = find_omega(q)
        pts: List[Pt] = [None]
        for _ in range(1, n):
            pts.append(ec_add(pts[-1], G, q))
        wG = ec_cm_w(G, w, q)
        lam_w = next(k for k in range(1, n) if pts[k] == wG)
        lam_w2 = (lam_w * lam_w) % n
        M6 = (n - 1) // 6

        # Unique x^3-orbifold representatives
        vis = [False] * n
        orb_k: List[int] = []
        orb_t: List[int] = []
        for k in range(1, n):
            if vis[k]:
                continue
            orb_k.append(k)
            Pk = pts[k]
            orb_t.append(pow(Pk[0], 3, q))
            kw = (k * lam_w) % n
            kw2 = (kw * lam_w) % n
            for u in (k, n - k, kw, n - kw, kw2, n - kw2):
                vis[u] = True
        check(len(orb_k) == M6, f"q={q}: M6 orbifold count")

        # Affine Elliptic Gauss sum C_aff(T) = sum_{P != O, T} Theta_T(P)
        def eval_c_aff_at(kT: int) -> int:
            T = pts[kT]
            th = [0] * n
            th[0] = 1
            if kT == 1:
                for k in range(2, n):
                    th[k] = theta_T_total(pts[k], T, pts[2], q, n)
            else:
                thG = theta_T_total(G, T, G, q, n)
                th[1] = thG
                for k in range(1, n - 1):
                    if k == kT or k + 1 == kT:
                        if k + 1 != kT:
                            th[k + 1] = theta_T_total(pts[k + 1], T, G, q, n)
                        continue
                    c = eval_cT(pts[k], G, T, q)
                    if c is not None:
                        th[k + 1] = (th[k] * thG * c) % q
                    else:
                        th[k + 1] = theta_T_total(pts[k + 1], T, G, q, n)
            th[kT] = 0
            return sum(th[1:]) % q

        # Verify purely odd & w-equivariant on sample + all M6 orbifold representatives
        c_odd_vals = []
        c_even_zero = True
        c_mu6_ok = True
        for idx, k in enumerate(orb_k):
            ck = eval_c_aff_at(k)
            if idx < 8:
                cnk = eval_c_aff_at(n - k)
                ckw = eval_c_aff_at((k * lam_w) % n)
                if (ck + cnk) % q != 0:
                    c_even_zero = False
                if ckw != (w * ck) % q:
                    c_mu6_ok = False
            Pk = pts[k]
            c_odd_vals.append((ck * pow((Pk[0] * Pk[1]) % q, -1, q)) % q)
        check(c_even_zero and c_mu6_ok and any(v != 0 for v in c_odd_vals), f"q={q}: C_aff purely odd & mu6")
        c_odd_pade = min_rat_pade_deg(orb_t, c_odd_vals, q)
        check(c_odd_pade == (M6 - 1) // 2 or c_odd_pade == M6 // 2, f"q={q}: C_odd Pade saturation")

        # Purely-Odd Cubic Green G_{1, w, w^2} (ordinary) vs Anomalous Linear DLog Kernel (q=n=547)
        row_gc: Dict = {
            "q": q,
            "n": n,
            "anomalous": is_anom,
            "M6": M6,
            "C_aff_purely_odd": c_even_zero,
            "C_aff_mu6_w": c_mu6_ok,
            "C_odd_pade": c_odd_pade,
        }
        if not is_anom:
            x_vec = [0] + [pts[k][0] for k in range(1, n)]  # type: ignore[index]

            def inv_diff(f: List[int], step: int) -> List[int]:
                check(sum(f) % q == 0, "mean zero for cyclic diff")
                g = [0] * n
                cur = 0
                for m in range(n - 1):
                    idx = (m * step) % n
                    cur = (cur + f[idx]) % q
                    g[(idx + step) % n] = cur
                mean = (sum(g) * pow(n % q, -1, q)) % q
                return [(v - mean) % q for v in g]

            G1 = inv_diff(x_vec, 1)
            G1w = inv_diff(G1, lam_w)
            G3 = inv_diff(G1w, lam_w2)
            g3_odd = all((G3[k] + G3[(n - k) % n]) % q == 0 for k in range(n))
            g3_w = all(G3[(k * lam_w) % n] == (w * G3[k]) % q for k in range(n))
            # Verify Delta_3 G3 == x
            d3_ok = all(
                (G3[(k + 1) % n] + G3[(k + lam_w) % n] + G3[(k + lam_w2) % n]
                 - G3[(k - 1) % n] - G3[(k - lam_w) % n] - G3[(k - lam_w2) % n]) % q == x_vec[k]
                for k in range(n)
            )
            check(g3_odd and g3_w and d3_ok, f"q={q}: G_{{1,w,w^2}} purely odd & Delta_3 exact")
            c3_vals = [(G3[k] * pow((pts[k][0] * pts[k][1]) % q, -1, q)) % q for k in orb_k]  # type: ignore[index]
            c3_pade = min_rat_pade_deg(orb_t, c3_vals, q)
            check(c3_pade == M6 // 2, f"q={q}: C_3 Pade ceiling")
            row_gc.update({"G3_purely_odd": True, "G3_C3_pade": c3_pade})
        else:
            # Anomalous q = n = 547: lam_w == w^2 mod q; Delta_3 has full rank 91/91 on V_w^{odd}
            # and drops rank by 1 to 90/91 on V_{w^2}^{odd}, recovering c * k mod 547 on 547/547 points!
            chi_lin = lam_w % q
            check(chi_lin == (w * w) % q, "anomalous curve satisfies lam_w == w^2 mod q")

            def build_d3_sector(chi_val: int) -> Tuple[List[List[int]], List[int], List[int]]:
                k2o = [-1] * n
                k2f = [0] * n
                for i, k0 in enumerate(orb_k):
                    pk, pf = k0, 1
                    for _ in range(3):
                        k2o[pk] = i
                        k2f[pk] = pf
                        npk = (n - pk) % n
                        k2o[npk] = i
                        k2f[npk] = (-pf) % q
                        pk = (pk * lam_w) % n
                        pf = (pf * chi_val) % q
                mat = [[0] * M6 for _ in range(M6)]
                for i, k0 in enumerate(orb_k):
                    for sh in (1, lam_w, lam_w2):
                        j = (k0 + sh) % n
                        if j != 0:
                            mat[i][k2o[j]] = (mat[i][k2o[j]] + k2f[j]) % q
                    for sh in (n - 1, n - lam_w, n - lam_w2):
                        j = (k0 + sh) % n
                        if j != 0:
                            mat[i][k2o[j]] = (mat[i][k2o[j]] - k2f[j]) % q
                return mat, k2o, k2f

            D3_w_mat, _, _ = build_d3_sector(w)
            rk_w_anom = mat_rank_fq(D3_w_mat, q)
            check(rk_w_anom == M6, f"anomalous Delta_3 full rank {rk_w_anom}/{M6} on V_w^odd")

            D3_mat, k_to_orb, k_to_fac = build_d3_sector(chi_lin)
            ns = mat_nullspace_fq(D3_mat, q)
            check(len(ns) == 1, "anomalous Delta_3 nullity == 1 on V_{w^2}^odd")
            f_full = [0] + [(k_to_fac[k] * ns[0][k_to_orb[k]]) % q for k in range(1, n)]
            c_sc = f_full[1]
            check(c_sc != 0, "nonzero anomalous linear dlog nullvector")
            exact_pts = sum(1 for k in range(n) if f_full[k] == (c_sc * k) % q)
            check(exact_pts == n, f"anomalous Delta_3 recovers c*k mod 547 on {exact_pts}/{n}")
            row_gc.update({
                "anom_lam_w_eq_w2": True,
                "anom_Delta3_rank_Vw_odd": rk_w_anom,
                "anom_Delta3_rank_Vw2_odd": M6 - 1,
                "anom_Delta3_null": 1,
                "anom_linear_dlog_exact_pts": f"{exact_pts}/{n}",
            })
        gauss_cubic_reports.append(row_gc)

    # 3) Odd-Power Lambda-Sobolev Tower (m=1..5) & Non-Vanishing 3-Cocycle Obstruction delta(lam^2)
    p_256 = (1 << 256) - (1 << 32) - 977
    n_256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G_256 = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    sobolev_reports = []
    for label, q, n, G, L in [
        ("E7_q15973", 15973, *find_eb_prime_order(15973, 7), 16),
        ("E7_q130579", 130579, *find_eb_prime_order(130579, 7), 32),
        ("E7_256bit", p_256, n_256, G_256, 17),
    ]:
        zG = zeta_fq(G, q, n)
        P0 = ec_mul(3 * L + 37, G, q)
        z0 = zeta_fq(P0, q, n)
        cur = P0
        zcur = z0
        s1 = s2 = s3 = s4 = s5 = s_o1 = s_xadj = s_aq = s_U = s_x2 = 0
        for k in range(L):
            nxt = ec_add(cur, G, q)
            lam = ec_slope(cur, G, q)
            znxt = (zcur + lam) % q
            l2 = (lam * lam) % q
            l3 = (l2 * lam) % q
            l4 = (l2 * l2) % q
            l5 = (l3 * l2) % q
            s1 = (s1 + lam) % q
            s2 = (s2 + l2) % q
            s3 = (s3 + l3) % q
            s4 = (s4 + l4 - 4 * G[0] * l2 + 4 * G[1] * lam - G[0] * G[0]) % q
            s5 = (s5 + l5) % q
            s_o1 = (s_o1 + lam * (cur[1] + nxt[1])) % q
            s_xadj = (s_xadj + cur[0] * nxt[0]) % q
            sign_k = 1 if (k % 2 == 0) else -1
            s_aq = (s_aq + sign_k * zcur * znxt) % q
            s_U = (s_U + cur[0]) % q
            s_x2 = (s_x2 + cur[0] * cur[0]) % q
            cur, zcur = nxt, znxt
        PL = cur
        zL = (zeta_fq(PL, q, n) - L * zG) % q
        check(zcur == zL and s1 == (zL - z0) % q, f"{label}: m=1 slope sum")
        check(s2 == (2 * s_U + PL[0] - P0[0] + L * G[0]) % q, f"{label}: m=2 Dirichlet energy")
        check(s3 == (P0[1] - PL[1] - 2 * L * G[1] + 3 * G[0] * (zL - z0)) % q, f"{label}: m=3 cubic Sobolev")
        check(s4 == (2 * s_x2 + PL[0] * PL[0] - P0[0] * P0[0]) % q, f"{label}: m=4 quartic Sobolev")
        check(
            s5 == (P0[0] * P0[1] - PL[0] * PL[1] + L * G[0] * G[1] + 5 * G[0] * s3 - 5 * G[1] * s2) % q,
            f"{label}: m=5 quintic reduction",
        )
        check(s_o1 == (P0[0] ** 2 - PL[0] ** 2 + G[0] * (P0[0] - PL[0])) % q, f"{label}: O(1) slope-y telescoping")
        check(
            s_xadj == (2 * G[0] * s_U + G[0] * (PL[0] - P0[0] + 2 * L * G[0]) - 2 * G[1] * (zL - z0)) % q,
            f"{label}: Vieta adjacent product",
        )
        signL = 1 if ((L - 1) % 2 == 0) else -1
        rhs_aq = (z0 * z0 + signL * zL * zL - P0[0] - signL * PL[0] - (L & 1) * G[0]) % q
        check((2 * s_aq) % q == rhs_aq, f"{label}: alternating quadratic zeta-correlation")

        # 3-cocycle obstruction delta(lam^2)(P, Q, R) == 2(x(P+Q) - x(Q+R)) != 0
        c3_ok = 0
        for t in range(1, 17):
            P = ec_mul(17 * t + 3, G, q)
            Q = ec_mul(29 * t + 5, G, q)
            R = ec_mul(43 * t + 7, G, q)
            PQ = ec_add(P, Q, q)
            QR = ec_add(Q, R, q)
            lPQ = ec_slope(P, Q, q)
            lPQR = ec_slope(PQ, R, q)
            lQR = ec_slope(Q, R, q)
            lP_QR = ec_slope(P, QR, q)
            defect = (lPQ * lPQ + lPQR * lPQR - lQR * lQR - lP_QR * lP_QR) % q
            exp_def = (2 * (PQ[0] - QR[0])) % q
            if defect == exp_def and defect != 0:
                c3_ok += 1
        check(c3_ok == 16, f"{label}: 3-cocycle obstruction 16/16")
        sobolev_reports.append({
            "label": label,
            "L": L,
            "m1_to_m5_all_exact": True,
            "o1_vieta_altquad_exact": True,
            "cocycle3_obstruction": f"{c3_ok}/16",
        })

    return {
        "appell_lerch_rank3": al_reports,
        "gauss_sum_and_cubic_green": gauss_cubic_reports,
        "sobolev_and_3cocycle": sobolev_reports,
    }


# ============================================================================
# Suite 5: Atkin-Ruelle Unitarity, Char-q Tate Fourier, & Blind Pole-Laurent
# ============================================================================

def mult_order(a: int, m: int) -> int:
    cur = a % m
    ord_v = 1
    while cur != 1:
        cur = (cur * a) % m
        ord_v += 1
    return ord_v


def run_suite_5() -> Dict:
    # 1) Atkin-Ruelle Lattes Transfer Pushforwards & Exact Finite-Order Unitarity Mtilde_2^{ord_n(2)} == I
    ar_reports = []
    for q, is_anom in [(163, False), (349, False), (547, True)]:
        n, G = find_eb_prime_order(q, 7, allow_anomalous=is_anom)
        pts: List[Pt] = [None]
        for _ in range(1, n):
            pts.append(ec_add(pts[-1], G, q))
        xvec = [0] + [pts[k][0] for k in range(1, n)]  # type: ignore[index]
        check(sum(xvec) % q == 0, f"q={q}: CM zero sum of x")

        def apply_Mtilde2(f: List[int]) -> List[int]:
            return [(f[(2 * k) % n] + f[(2 * k + 1) % n]) % q for k in range(n)]

        # 2^r interval generation (r = 1..6)
        inv2_n = (n + 1) // 2
        cur_f = xvec[:]
        inv2_r = 1
        interval_ok = True
        for r in range(1, 7):
            cur_f = apply_Mtilde2(cur_f)
            inv2_r = (inv2_r * inv2_n) % n
            length = 1 << r
            if length >= n:
                break
            kP = 19 % (n - 2) + 1
            lhs = sum(xvec[(kP + j) % n] for j in range(length)) % q
            if lhs != cur_f[(kP * inv2_r) % n]:
                interval_ok = False
        check(interval_ok, f"q={q}: Mtilde_2^r interval generation")

        # Exact unitary periodicity Mtilde_2^d == I
        d_ord2 = mult_order(2, n)
        per_f = xvec[:]
        for _ in range(d_ord2):
            per_f = apply_Mtilde2(per_f)
        unitary_ok = (per_f == xvec)
        check(unitary_ok, f"q={q}: Mtilde_2^{d_ord2} == I")

        # Rational-pole pushforwards U_2(1/(x-a)) and U_{sqrt(-3)}(1/(x-a)) via F_{q^3} & F_{q^2}
        # Verify directly via trace formulas on E_7:
        # F_2(X) = X^4 - 4x X^3 - 56 X - 28 x -> -F_2'(a)/F_2(a) == -3 a^2/(a^3+7) + Phi_2'(a)/(x - Phi_2(a))
        a = 19 % q
        xP = pts[17][0]  # type: ignore[index]
        F2_a = (pow(a, 4, q) - 4 * xP * pow(a, 3, q) - 56 * a - 28 * xP) % q
        F2p_a = (4 * pow(a, 3, q) - 12 * xP * a * a - 56) % q
        den_a = (pow(a, 3, q) + 7) % q
        phi2_a = ((pow(a, 4, q) - 56 * a) * pow((4 * den_a) % q, -1, q)) % q
        phi2p_a = ((pow(a, 6, q) + 140 * pow(a, 3, q) - 392) * pow((4 * den_a * den_a) % q, -1, q)) % q
        u2_pole_ok = ((-F2p_a * pow(F2_a, -1, q)) % q == (-3 * a * a * pow(den_a, -1, q) + phi2p_a * pow((xP - phi2_a) % q, -1, q)) % q)

        Fs3_a = (pow(a, 3, q) + 3 * xP * a * a + 28) % q
        Fs3p_a = (3 * a * a + 6 * xP * a) % q
        phis3_a = (-(pow(a, 3, q) + 28) * pow((3 * a * a) % q, -1, q)) % q
        phis3p_a = (-(pow(a, 3, q) - 56) * pow((3 * pow(a, 3, q)) % q, -1, q)) % q
        u3_pole_ok = ((-Fs3p_a * pow(Fs3_a, -1, q)) % q == (-2 * pow(a, -1, q) + phis3p_a * pow((xP - phis3_a) % q, -1, q)) % q)
        check(u2_pole_ok and u3_pole_ok, f"q={q}: Atkin-Ruelle pole pushforwards")

        ar_reports.append({
            "q": q,
            "n": n,
            "anomalous": is_anom,
            "d_ord2": d_ord2,
            "mtilde2_interval_exact": interval_ok,
            "mtilde2_unitary_periodic_exact": unitary_ok,
            "u2_u3_pole_pushforward_exact": True,
        })

    # 2) Characteristic-q Tate-Pairing Fourier Diagonalization on Prime-Order BN-E_7 (q=2143, n=2089, k=12)
    q_bn, n_bn = 2143, 2089
    n_chk, G_bn = find_eb_prime_order(q_bn, 7)
    check(n_chk == n_bn, "BN-E_7 order n=2089 at q=2143")
    w_bn = find_omega(q_bn)
    w2_bn = (w_bn * w_bn) % q_bn
    # F_{q^2} = F_q[u]/(u^2 + 1) since 2143 == 3 mod 4
    def f2_add(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return ((a[0] + b[0]) % q_bn, (a[1] + b[1]) % q_bn)

    def f2_sub(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return ((a[0] - b[0]) % q_bn, (a[1] - b[1]) % q_bn)

    def f2_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return ((a[0] * b[0] - a[1] * b[1]) % q_bn, (a[0] * b[1] + a[1] * b[0]) % q_bn)

    def f2_inv(a: Tuple[int, int]) -> Tuple[int, int]:
        norm = (a[0] * a[0] + a[1] * a[1]) % q_bn
        iv = pow(norm, -1, q_bn)
        return ((a[0] * iv) % q_bn, (-a[1] * iv) % q_bn)

    def f2_pow(a: Tuple[int, int], e: int) -> Tuple[int, int]:
        r = (1, 0)
        cur = a
        while e:
            if e & 1:
                r = f2_mul(r, cur)
            cur = f2_mul(cur, cur)
            e >>= 1
        return r

    def f2_sqrt(a: Tuple[int, int]) -> Optional[Tuple[int, int]]:
        norm = (a[0] * a[0] + a[1] * a[1]) % q_bn
        s = sqrt_mod(norm, q_bn)
        if s is None:
            return None
        inv2 = (q_bn + 1) // 2
        r = sqrt_mod(((a[0] + s) * inv2) % q_bn, q_bn)
        if r is None:
            r = sqrt_mod(((a[0] - s) * inv2) % q_bn, q_bn)
        if r is None:
            return None
        if r == 0:
            bi = sqrt_mod((-a[0]) % q_bn, q_bn)
            return None if bi is None else (0, bi)
        bi = (a[1] * pow((2 * r) % q_bn, -1, q_bn)) % q_bn
        return (r, bi)

    def ec_f2_add(P: Optional[Tuple[Tuple[int, int], Tuple[int, int]]], Q: Optional[Tuple[Tuple[int, int], Tuple[int, int]]]):
        if P is None:
            return Q
        if Q is None:
            return P
        if P[0] == Q[0]:
            if P[1] != Q[1] or P[1] == (0, 0):
                return None
            x2 = f2_mul(P[0], P[0])
            lam = f2_mul(((3 * x2[0]) % q_bn, (3 * x2[1]) % q_bn), f2_inv(f2_add(P[1], P[1])))
        else:
            lam = f2_mul(f2_sub(Q[1], P[1]), f2_inv(f2_sub(Q[0], P[0])))
        x3 = f2_sub(f2_sub(f2_mul(lam, lam), P[0]), Q[0])
        y3 = f2_sub(f2_mul(lam, f2_sub(P[0], x3)), P[1])
        return (x3, y3)

    def ec_f2_mul(k: int, P):
        R = None
        cur = P
        while k:
            if k & 1:
                R = ec_f2_add(R, cur)
            cur = ec_f2_add(cur, cur)
            k >>= 1
        return R

    # Find sextic non-residue xi in F_{q^2} and Qtw of order n_bn on E'_7: y'^2 = x'^3 + 7/xi
    tw_cof = 2197
    xi = None
    Qtw = None
    ord2 = q_bn * q_bn - 1
    for b_i in range(1, 20):
        for a_i in range(1, 20):
            cand = (a_i, b_i)
            if f2_pow(cand, ord2 // 2) == (1, 0) or f2_pow(cand, ord2 // 3) == (1, 0):
                continue
            b_tw = f2_mul((7, 0), f2_inv(cand))
            for tx in range(1, 25):
                xpt = (tx, 1)
                rhs = f2_add(f2_mul(f2_mul(xpt, xpt), xpt), b_tw)
                ypt = f2_sqrt(rhs)
                if ypt is None:
                    continue
                Psub = ec_f2_mul(tw_cof, (xpt, ypt))
                if Psub is not None and ec_f2_mul(n_bn, Psub) is None:
                    xi = cand
                    Qtw = Psub
                    break
            if xi is not None:
                break
        if xi is not None:
            break
    check(xi is not None and Qtw is not None, "BN-E_7 sextic twist point found")

    # F_{q^12} = F_{q^2}[v]/(v^6 - xi) represented as flat tuple of 12 ints [a0, b0, a1, b1, ..., a5, b5]
    xi_a, xi_b = xi
    gam1 = f2_pow(xi, (q_bn - 1) // 6)
    gam = [(1, 0)]
    for _ in range(5):
        gam.append(f2_mul(gam[-1], gam1))

    def f12_zero() -> Tuple[int, ...]:
        return (0,) * 12

    def f12_one() -> Tuple[int, ...]:
        return (1,) + (0,) * 11

    def f12_add(A: Tuple[int, ...], B: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((A[i] + B[i]) % q_bn for i in range(12))

    def f12_sub(A: Tuple[int, ...], B: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((A[i] - B[i]) % q_bn for i in range(12))

    def f12_scale(A: Tuple[int, ...], s: int) -> Tuple[int, ...]:
        return tuple((v * s) % q_bn for v in A)

    def f12_mul(A: Tuple[int, ...], B: Tuple[int, ...]) -> Tuple[int, ...]:
        tmp = [0] * 22
        for i in range(6):
            ai, bi = A[2 * i], A[2 * i + 1]
            if ai == 0 and bi == 0:
                continue
            for j in range(6):
                aj, bj = B[2 * j], B[2 * j + 1]
                if aj == 0 and bj == 0:
                    continue
                idx = 2 * (i + j)
                tmp[idx] += ai * aj - bi * bj
                tmp[idx + 1] += ai * bj + bi * aj
        out = [0] * 12
        for i in range(6):
            out[2 * i] = tmp[2 * i] % q_bn
            out[2 * i + 1] = tmp[2 * i + 1] % q_bn
        for i in range(6, 11):
            ta = tmp[2 * i] % q_bn
            tb = tmp[2 * i + 1] % q_bn
            idx = 2 * (i - 6)
            out[idx] = (out[idx] + ta * xi_a - tb * xi_b) % q_bn
            out[idx + 1] = (out[idx + 1] + ta * xi_b + tb * xi_a) % q_bn
        return tuple(out)

    def f12_conj6(A: Tuple[int, ...]) -> Tuple[int, ...]:
        r = list(A)
        for i in (1, 3, 5):
            r[2 * i] = (-r[2 * i]) % q_bn
            r[2 * i + 1] = (-r[2 * i + 1]) % q_bn
        return tuple(r)

    def f12_frob(A: Tuple[int, ...]) -> Tuple[int, ...]:
        r = [0] * 12
        for i in range(6):
            ca, cb = A[2 * i], (-A[2 * i + 1]) % q_bn
            ga, gb = gam[i]
            r[2 * i] = (ca * ga - cb * gb) % q_bn
            r[2 * i + 1] = (ca * gb + cb * ga) % q_bn
        return tuple(r)

    def f12_pow(A: Tuple[int, ...], e: int) -> Tuple[int, ...]:
        R = f12_one()
        cur = A
        while e:
            if e & 1:
                R = f12_mul(R, cur)
            cur = f12_mul(cur, cur)
            e >>= 1
        return R

    def f12_inv(A: Tuple[int, ...]) -> Tuple[int, ...]:
        c6 = f12_conj6(A)
        e = f12_mul(A, c6)
        e0 = (e[0], e[1])
        e1 = (e[4], e[5])
        e2 = (e[8], e[9])
        A0 = f2_sub(f2_mul(e0, e0), f2_mul(xi, f2_mul(e1, e2)))
        A1 = f2_sub(f2_mul(xi, f2_mul(e2, e2)), f2_mul(e0, e1))
        A2 = f2_sub(f2_mul(e1, e1), f2_mul(e0, e2))
        norm = f2_add(f2_mul(e0, A0), f2_mul(xi, f2_add(f2_mul(e2, A1), f2_mul(e1, A2))))
        invn = f2_inv(norm)
        r0 = f2_mul(A0, invn)
        r1 = f2_mul(A1, invn)
        r2 = f2_mul(A2, invn)
        einv = (r0[0], r0[1], 0, 0, r1[0], r1[1], 0, 0, r2[0], r2[1], 0, 0)
        return f12_mul(c6, einv)

    qx, qy = Qtw

    def tate_f12(P: Pt) -> Tuple[int, ...]:
        if P is None:
            return f12_one()

        def eval_l(A: Pt, B: Pt) -> Tuple[int, ...]:
            if A is None or B is None:
                return f12_one()
            if A[0] == B[0] and A[1] != B[1]:
                return ((-A[0]) % q_bn, 0, 0, 0, qx[0], qx[1], 0, 0, 0, 0, 0, 0)
            lam = ec_slope(A, B, q_bn)
            c0 = (lam * A[0] - A[1]) % q_bn
            return (c0, 0, 0, 0, (-lam * qx[0]) % q_bn, (-lam * qx[1]) % q_bn, qy[0], qy[1], 0, 0, 0, 0)

        def eval_v(R: Pt) -> Tuple[int, ...]:
            if R is None:
                return f12_one()
            return ((-R[0]) % q_bn, 0, 0, 0, qx[0], qx[1], 0, 0, 0, 0, 0, 0)

        f = f12_one()
        R = P
        for bit in range(n_bn.bit_length() - 2, -1, -1):
            l = eval_l(R, R)
            R = ec_add(R, R, q_bn)
            v = eval_v(R)
            f = f12_mul(f12_mul(f, f), f12_mul(l, f12_inv(v)))
            if (n_bn >> bit) & 1:
                l2 = eval_l(R, P)
                R = ec_add(R, P, q_bn)
                v2 = eval_v(R)
                f = f12_mul(f, f12_mul(l2, f12_inv(v2)))
        check(R is None, "BN Miller loop ends at O")
        g = f12_mul(f12_conj6(f), f12_inv(f))
        g = f12_mul(g, f12_frob(f12_frob(g)))
        phi12 = q_bn ** 4 - q_bn ** 2 + 1
        check(phi12 % n_bn == 0, "n_bn divides Phi_12(q_bn)")
        return f12_pow(g, phi12 // n_bn)

    pts_bn: List[Pt] = [None]
    for _ in range(1, n_bn):
        pts_bn.append(ec_add(pts_bn[-1], G_bn, q_bn))
    wG_bn = ec_cm_w(G_bn, w_bn, q_bn)
    lam_w_bn = next(k for k in range(1, n_bn) if pts_bn[k] == wG_bn)

    zeta_bn = tate_f12(G_bn)
    check(zeta_bn != f12_one() and f12_pow(zeta_bn, n_bn) == f12_one(), "BN Tate primitive n-th root")
    zpow_bn = [f12_one()]
    for _ in range(1, n_bn):
        zpow_bn.append(f12_mul(zpow_bn[-1], zeta_bn))
    miller_chk = sum(1 for i in range(16) if tate_f12(pts_bn[(1 + i * 130) % n_bn]) == zpow_bn[(1 + i * 130) % n_bn])
    check(miller_chk == 16, "BN-E_7 Tate pairing 16/16 exact")

    # Build x, zeta_Fq, G_1, U_L (L=128) on BN-E_7 and compute full char-q Fourier transform via Frobenius-orbit compression
    x_bn = [0] + [pts_bn[k][0] for k in range(1, n_bn)]  # type: ignore[index]
    z_bn = [0] + [zeta_fq(pts_bn[k], q_bn, n_bn) for k in range(1, n_bn)]
    g1_bn = [0] * n_bn
    cur_g = 0
    for k in range(n_bn - 1):
        cur_g = (cur_g + x_bn[k]) % q_bn
        g1_bn[k + 1] = cur_g
    mg_bn = (sum(g1_bn) * pow(n_bn % q_bn, -1, q_bn)) % q_bn
    g1_bn = [(v - mg_bn) % q_bn for v in g1_bn]
    L_bn = 128
    ul_bn = [(g1_bn[(k + L_bn + 1) % n_bn] - g1_bn[(k - L_bn) % n_bn]) % q_bn for k in range(n_bn)]

    inv_n_bn = pow(n_bn % q_bn, -1, q_bn)
    q_mod_n = q_bn % n_bn

    def dft_f12_fast(f_vals: List[int]) -> List[Tuple[int, ...]]:
        hat: List[Optional[Tuple[int, ...]]] = [None] * n_bn
        hat[0] = ((sum(f_vals) * inv_n_bn) % q_bn,) + (0,) * 11
        # Use both Frobenius (order 12) and compute each orbit once
        for m in range(1, n_bn):
            if hat[m] is not None:
                continue
            acc = [0] * 12
            idx = 0
            for k in range(n_bn):
                fk = f_vals[k]
                if fk:
                    zp = zpow_bn[idx]
                    for t in range(12):
                        acc[t] += zp[t] * fk
                idx -= m
                if idx < 0:
                    idx += n_bn
            val = tuple((c * inv_n_bn) % q_bn for c in acc)
            cur_m = m
            while hat[cur_m] is None:
                hat[cur_m] = val
                cur_m = (cur_m * q_mod_n) % n_bn
                val = f12_frob(val)
        return [v for v in hat if v is not None]

    xh_bn = dft_f12_fast(x_bn)
    zh_bn = dft_f12_fast(z_bn)
    g1h_bn = dft_f12_fast(g1_bn)
    ulh_bn = dft_f12_fast(ul_bn)

    # Verify Frobenius orbit, CM mu_6 equivariance, Green diagonalization, Dirichlet BVP, Hamming weight, & BM complexity
    frob_ok = all(xh_bn[(m * q_mod_n) % n_bn] == f12_frob(xh_bn[m]) for m in (1, 2, 5, 17, 43, 101))
    cm_ok = all(
        xh_bn[(m * lam_w_bn) % n_bn] == f12_scale(xh_bn[m], w2_bn)
        and zh_bn[(m * lam_w_bn) % n_bn] == f12_scale(zh_bn[m], w_bn)
        for m in range(1, n_bn)
    )
    green_ok = all(f12_mul(g1h_bn[m], f12_sub(zpow_bn[m], f12_one())) == xh_bn[m] for m in range(1, n_bn))
    bvp_ok = True
    for m in range(1, 65):
        num = f12_sub(zpow_bn[(m * (L_bn + 1)) % n_bn], zpow_bn[(-m * L_bn) % n_bn])
        den = f12_sub(zpow_bn[m], f12_one())
        DL = f12_mul(num, f12_inv(den))
        if f12_mul(xh_bn[m], DL) != ulh_bn[m]:
            bvp_ok = False
    nnz_x = sum(1 for m in range(1, n_bn) if xh_bn[m] != f12_zero())
    nnz_z = sum(1 for m in range(1, n_bn) if zh_bn[m] != f12_zero())
    nnz_g1 = sum(1 for m in range(1, n_bn) if g1h_bn[m] != f12_zero())

    def bm_f12(seq: List[Tuple[int, ...]]) -> int:
        C = [f12_one()]
        B = [f12_one()]
        L_bm, m_bm = 0, 1
        b_bm = f12_one()
        for idx, sv in enumerate(seq):
            d = sv
            for i in range(1, L_bm + 1):
                d = f12_add(d, f12_mul(C[i], seq[idx - i]))
            if d == f12_zero():
                m_bm += 1
            else:
                T_old = C[:]
                coef = f12_mul(d, f12_inv(b_bm))
                if len(C) < len(B) + m_bm:
                    C.extend([f12_zero()] * (len(B) + m_bm - len(C)))
                for i, bv in enumerate(B):
                    C[i + m_bm] = f12_sub(C[i + m_bm], f12_mul(coef, bv))
                if 2 * L_bm <= idx:
                    L_bm = idx + 1 - L_bm
                    B = T_old
                    b_bm = d
                    m_bm = 1
                else:
                    m_bm += 1
        return L_bm

    bm_x = bm_f12(xh_bn[1:65])
    bm_z = bm_f12(zh_bn[1:65])
    bm_g1 = bm_f12(g1h_bn[1:65])
    check(frob_ok and cm_ok and green_ok and bvp_ok, "BN-E_7 Tate Fourier identities")
    check(nnz_x == n_bn - 1 and nnz_z == n_bn - 1 and nnz_g1 == n_bn - 1, "BN-E_7 full Hamming weight")
    check(bm_x == 32 and bm_z == 32 and bm_g1 == 32, "BN-E_7 saturated BM complexity 32/32")

    # 3) Blind Odd-Moment Pole-Laurent Rank-2j Hankel Recovery + Adjacent-2-Pole Curve Tower & Stride-2 Elimination
    p_256 = (1 << 256) - (1 << 32) - 977
    n_256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G_256 = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    pole_reports = []
    for label, b_param, q, n, G, L in [
        ("E7_q15973", 7, 15973, *find_eb_prime_order(15973, 7), 16),
        ("E7_q130579", 7, 130579, *find_eb_prime_order(130579, 7), 32),
        ("E7_256bit", 7, p_256, n_256, G_256, 16),
    ]:
        pts_dyn: List[Pt] = [G]
        for _ in range(1, L):
            pts_dyn.append(ec_add(pts_dyn[-1], G, q))
        Lp1G = ec_add(pts_dyn[-1], G, q)
        x_dyn = [P[0] for P in pts_dyn]  # type: ignore[index]

        # Build unordered polynomial Pi_L(x) = prod (x - x(kG))
        def poly_from_roots(roots: List[int]) -> List[int]:
            poly = [1]
            for r in roots:
                nxt = [0] * (len(poly) + 1)
                for i, c in enumerate(poly):
                    nxt[i + 1] = (nxt[i + 1] + c) % q
                    nxt[i] = (nxt[i] - r * c) % q
                poly = nxt
            return poly

        Pi_dyn = poly_from_roots(x_dyn)
        # Scrambled I_arb
        pts_arb = [ec_mul(1000 + 73 * k, G, q) for k in range(1, L + 1)]
        Pi_arb = poly_from_roots([P[0] for P in pts_arb])  # type: ignore[index]

        # Build lower-triangular odd-Weierstrass matrix Gamma[m][s] on y^2 = x^3 + b
        hdim = 6
        R = 2 * hdim
        Gamma = [[0] * R for _ in range(R)]
        cur_even = [0, 1]  # D^0(x) = x
        fact = 1
        for m in range(R):
            odd_q = [(2 * s * cur_even[s]) % q for s in range(1, len(cur_even))]
            fact = (fact * (2 * m + 1)) % q
            invf = pow(fact, -1, q)
            for s in range(min(m + 1, len(odd_q))):
                Gamma[m][s] = (odd_q[s] * invf) % q
            check(Gamma[m][m] == (2 * m + 2) % q, f"{label}: Gamma[m][m] == 2m+2")
            even_p = [0] * (len(odd_q) + 3)
            for s, c in enumerate(odd_q):
                if c:
                    even_p[s + 2] = (even_p[s + 2] + c * (2 * s + 3)) % q
                    if s >= 1:
                        even_p[s - 1] = (even_p[s - 1] + c * (2 * b_param * s)) % q
            while even_p and even_p[-1] == 0:
                even_p.pop()
            cur_even = even_p
            fact = (fact * (2 * m + 2)) % q

        def extract_mu(F_poly: List[int], Pj: Pt) -> List[int]:
            N_jet = 2 * R + 3
            X = [0] * N_jet
            X[0] = Pj[0]
            X[1] = (2 * Pj[1]) % q
            for s in range(N_jet - 2):
                conv = sum(X[i] * X[s - i] for i in range(s + 1)) % q
                X[s + 2] = (6 * conv * pow((s + 2) * (s + 1), -1, q)) % q
            # Horner eval F_poly(X) mod u^{N_jet}
            f = [0] * N_jet
            f[0] = F_poly[-1]
            for c in reversed(F_poly[:-1]):
                nxt = [0] * N_jet
                for i in range(N_jet):
                    if f[i]:
                        for j in range(N_jet - i):
                            if X[j]:
                                nxt[i + j] = (nxt[i + j] + f[i] * X[j]) % q
                nxt[0] = (nxt[0] + c) % q
                f = nxt
            check(f[0] == 0 and f[1] != 0, "simple root of Pi_L")
            g = f[1:]
            gp = [(k * g[k]) % q for k in range(1, len(g))]
            h = [0] * len(gp)
            invg0 = pow(g[0], -1, q)
            for k in range(len(gp)):
                s = gp[k]
                for j in range(1, k + 1):
                    s = (s - g[j] * h[k - j]) % q
                h[k] = (s * invg0) % q
            mult = (2 * (len(F_poly) - 1) + 1) % q
            c_odd = [((mult * X[2 * m + 1] - (2 * m + 2) * h[2 * m + 2]) % q) for m in range(R)]
            mu = [0] * R
            for m in range(R):
                s = c_odd[m]
                for j in range(m):
                    s = (s - Gamma[m][j] * mu[j]) % q
                mu[m] = (s * pow(Gamma[m][m], -1, q)) % q
            return mu

        # Scan all L roots of Pi_dyn blindly (in reversed/scrambled order!)
        rk2j_exact = True
        j1_hits = 0
        blind_xG = None
        prony_ok = False
        for idx in reversed(range(L)):
            mu = extract_mu(Pi_dyn, pts_dyn[idx])
            H_mat = [[mu[i + j] for j in range(hdim)] for i in range(hdim)]
            rk = mat_rank_fq(H_mat, q)
            if rk != min(hdim, 2 * (idx + 1)):
                rk2j_exact = False
            if rk == 2:
                j1_hits += 1
                blind_xG = pts_dyn[idx][0]  # type: ignore[index]
                det2 = (mu[0] * mu[2] - mu[1] * mu[1]) % q
                invd = pow(det2, -1, q)
                c0 = ((mu[1] * mu[3] - mu[2] * mu[2]) * invd) % q
                c1 = ((mu[1] * mu[2] - mu[0] * mu[3]) * invd) % q
                xL, xLp1 = pts_dyn[-1][0], Lp1G[0]
                prony_ok = (c0 == (xL * xLp1) % q and c1 == (-(xL + xLp1)) % q)
        arb_full = all(
            mat_rank_fq([[mu[i + j] for j in range(hdim)] for i in range(hdim)], q) == hdim
            for mu in (extract_mu(Pi_arb, pts_arb[k]) for k in range(6))
        )
        check(rk2j_exact and j1_hits == 1 and blind_xG == G[0] and prony_ok and arb_full, f"{label}: blind Hankel recovery")  # type: ignore[index]

        # Adjacent-2-Pole Curve Tower, Collinear-Triangle Bilinear Identity, & Stride-2 x(G) Elimination on U_L^+
        c0_u = [0] * L
        c1_u = [0] * L
        c2_u = [0] * L
        for j in range(L):
            negQj = ec_neg(pts_dyn[j], q)
            for k in range(L):
                if k == j:
                    continue
                D_pt = ec_add(pts_dyn[k], negQj, q)
                c0_u[j] = (c0_u[j] + D_pt[0]) % q
                c1_u[j] = (c1_u[j] + 2 * D_pt[1]) % q
                c2_u[j] = (c2_u[j] + 3 * D_pt[0] * D_pt[0]) % q
        inv2 = pow(2, -1, q)
        inv3 = pow(3, -1, q)
        adj_curve_ok = adj_c2_ok = tri_ok = 0
        D1 = G
        D2 = pts_dyn[-1]
        D3 = ec_neg(Lp1G, q)
        iy1, iy2, iy3 = pow(D1[1], -1, q), pow(D2[1], -1, q), pow(D3[1], -1, q)
        tri_rhs = (3 * D1[0] ** 2 * iy1 + 3 * D2[0] ** 2 * iy2 + (D1[0] - D3[0]) * (D2[0] - D3[0]) * iy3) % q
        for j in range(L - 1):
            Pj = pts_dyn[j]
            Pj1 = pts_dyn[j + 1]
            Xj = (Pj[0] + c0_u[j] - c0_u[j + 1]) % q
            Yj = (inv2 * (c1_u[j] - c1_u[j + 1]) - Pj[1]) % q
            if (Yj * Yj) % q == (Xj ** 3 + b_param) % q:
                adj_curve_ok += 1
            if (c2_u[j] - c2_u[j + 1]) % q == (3 * (Xj * Xj - Pj[0] * Pj[0])) % q:
                adj_c2_ok += 1
            tri_lhs = (
                (Pj[0] - D1[0]) * (Pj1[0] - D1[0]) * iy1
                + (Pj[0] - D2[0]) * (Xj - D2[0]) * iy2
                + (Pj1[0] - D3[0]) * (Xj - D3[0]) * iy3
            ) % q
            if tri_lhs == tri_rhs:
                tri_ok += 1
        s2_ok = 0
        for j in range(L - 2):
            Pj, Pj1 = pts_dyn[j], pts_dyn[j + 1]
            Sx = (Pj[0] + Pj1[0] + c0_u[j] - c0_u[j + 2]) % q
            Sy = (inv2 * (c1_u[j] - c1_u[j + 2]) - Pj[1] - Pj1[1]) % q
            Sx2 = (inv3 * (c2_u[j] - c2_u[j + 2]) + Pj[0] ** 2 + Pj1[0] ** 2) % q
            if ((2 * Sx2 - Sx * Sx) * (Sx + D1[0])) % q == (Sy * Sy) % q:
                s2_ok += 1
        check(adj_curve_ok == L - 1 and adj_c2_ok == L - 1 and tri_ok == L - 1 and s2_ok == L - 2, f"{label}: 2-pole tower & stride-2")

        pole_reports.append({
            "label": label,
            "L": L,
            "rank_2j_exact": rk2j_exact,
            "blind_xG_recovered": True,
            "prony_endpoints_recovered": prony_ok,
            "arb_full_rank": arb_full,
            "adj_2pole_curve_tower": f"{adj_curve_ok}/{L - 1}",
            "adj_2pole_collinear_triangle": f"{tri_ok}/{L - 1}",
            "stride2_xG_elimination": f"{s2_ok}/{L - 2}",
        })

    return {
        "atkin_ruelle_unitarity": ar_reports,
        "bn_e7_char_q_tate_fourier": {
            "q": q_bn,
            "n": n_bn,
            "k": 12,
            "twist_cofactor": tw_cof,
            "tate_miller_exact": f"{miller_chk}/16",
            "frob_orbit_ok": frob_ok,
            "cm_mu6_spectral_equiv_ok": cm_ok,
            "char_q_green_spec_ok": green_ok,
            "char_q_dirichlet_bvp_ok": bvp_ok,
            "nnz_x": nnz_x,
            "nnz_zeta_Fq": nnz_z,
            "nnz_G1": nnz_g1,
            "max_nnz": n_bn - 1,
            "bm_len": 64,
            "bm_x": bm_x,
            "bm_zeta_Fq": bm_z,
            "bm_G1": bm_g1,
        },
        "blind_pole_laurent_and_2pole_tower": pole_reports,
    }


def main() -> int:
    t0 = time.perf_counter()
    s1 = run_suite_1()
    t1 = time.perf_counter()
    s2 = run_suite_2()
    t2 = time.perf_counter()
    s3 = run_suite_3()
    t3 = time.perf_counter()
    s4 = run_suite_4()
    t4 = time.perf_counter()
    s5 = run_suite_5()
    t5 = time.perf_counter()

    receipt = {
        "paper": "Paper XXXIV — Gauss-Manin Closure, Buium-Witt Towers, Weierstrass Heat, Appell-Lerch BVPs, Atkin-Ruelle Unitarity, and Pole-Laurent Recovery",
        "all_passed": True,
        "checks_passed": CHECKS_PASSED,
        "timings_sec": {
            "suite_1_gauss_manin_closure": round(t1 - t0, 3),
            "suite_2_buium_witt_tower": round(t2 - t1, 3),
            "suite_3_heat_and_weil_reciprocity": round(t3 - t2, 3),
            "suite_4_appell_lerch_gauss_sobolev": round(t4 - t3, 3),
            "suite_5_atkin_ruelle_tate_pole_laurent": round(t5 - t4, 3),
            "total_sec": round(t5 - t0, 3),
        },
        "suite_1_gauss_manin_closure": s1,
        "suite_2_buium_witt_tower": s2,
        "suite_3_heat_and_weil_reciprocity": s3,
        "suite_4_appell_lerch_gauss_sobolev": s4,
        "suite_5_atkin_ruelle_tate_pole_laurent": s5,
    }

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "gauss_manin_buium_witt_heat_receipt.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(receipt, fh, indent=2)
    print(f"ALL PASSED ({CHECKS_PASSED} checks) in {t5 - t0:.2f}s -> {out_path}")
    print(json.dumps(receipt["timings_sec"], indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
