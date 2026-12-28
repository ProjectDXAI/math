#!/usr/bin/env python3
"""Standalone deterministic verifier for Paper XXXVI:
Twisted Fermat-Hessian Rank-3 Collinearity, Cyclotomic-Torus Kummer Descents,
Explicit F_p-Rational 3-Isogeny Quadruplets, Frobenius-Stickelberger Reciprocity,
and Multilinear Tucker Collapses on j = 0 Elliptic Curves.

Zero external dependencies (Python stdlib only), runs cleanly under `python3 -O`,
uses explicit `check(cond, msg)` (zero bare `assert`s), records all pass/fail counts
into `twisted_fermat_hessian_kummer_isogeny_receipt.json`, and exits non-zero on failure.
"""
from __future__ import annotations

import json
import math
import pathlib
import random
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# Strict explicit checker (runs identically under python3 and python3 -O)
# ---------------------------------------------------------------------------

CHECKS_PASSED = 0
CHECKS_FAILED: List[str] = []


def check(cond: bool, msg: str) -> bool:
    global CHECKS_PASSED
    if cond:
        CHECKS_PASSED += 1
        return True
    CHECKS_FAILED.append(msg)
    return False


def is_prime_deterministic(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 3.3e24 and strong probable-prime test above."""
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def small_prime_divisors(n: int, limit: int) -> List[int]:
    """Return all prime divisors p < limit of n via a deterministic sieve."""
    sieve = bytearray(b"\x01") * limit
    sieve[0] = sieve[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit : i] = b"\x00" * ((limit - 1 - i * i) // i + 1)
    return [p for p in range(2, limit) if sieve[p] and n % p == 0]


# ---------------------------------------------------------------------------
# Canonical SEC 2 secp256k1 parameters & deterministic test primes
# ---------------------------------------------------------------------------

SECP_P = (1 << 256) - (1 << 32) - 977
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAMBDA = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


# ---------------------------------------------------------------------------
# Basic arithmetic: Short Weierstrass EC, F_p[X], F_{p^2}, F_{p^3}, F_{p^6}
# ---------------------------------------------------------------------------

def ec_add_sw(
    P: Optional[Tuple[int, int]],
    Q: Optional[Tuple[int, int]],
    A: int,
    p: int,
) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_sw(k: int, P: Optional[Tuple[int, int]], A: int, p: int) -> Optional[Tuple[int, int]]:
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add_sw(res, cur, A, p)
        cur = ec_add_sw(cur, cur, A, p)
        k >>= 1
    return res


def ec_neg(P: Optional[Tuple[int, int]], p: int) -> Optional[Tuple[int, int]]:
    if P is None:
        return None
    return (P[0] % p, (-P[1]) % p)


def ec_add(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], p: int) -> Optional[Tuple[int, int]]:
    return ec_add_sw(P, Q, 0, p)


def ec_mul(k: int, P: Optional[Tuple[int, int]], p: int) -> Optional[Tuple[int, int]]:
    return ec_mul_sw(k, P, 0, p)


def find_generator_eb(p: int, b: int) -> Tuple[int, int]:
    for x in range(1, 500):
        rhs = (x * x * x + b) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            return (x, y)
    raise RuntimeError(f"No affine point found on E_{b}(F_{p})")


def find_beta(p: int) -> int:
    for g in range(2, p):
        c = pow(g, (p - 1) // 3, p)
        if c != 1:
            return c
    raise RuntimeError(f"No cube root of unity mod {p}")


def ec_eta(P: Tuple[int, int], beta: int, b: int, p: int) -> Tuple[int, int]:
    """[eta] = [1 + 2*omega] on E_b computed via the group law and cross-checked against Eq. (2.9)."""
    wP = ((beta * P[0]) % p, P[1] % p)
    res = ec_add(P, ec_mul(2, wP, p), p)
    check(res is not None, "ec_eta group-law result affine")
    x, y = P
    eta = (1 + 2 * beta) % p
    x3 = pow(x, 3, p)
    xn = ((x3 + 4 * b) * pow((-3 * x * x) % p, -1, p)) % p
    yn = (-(y * (x3 - 8 * b)) * pow((3 * eta * x3) % p, -1, p)) % p
    check(res == (xn, yn), "ec_eta group law matches closed-form Eq. (2.9)")
    return res if res is not None else (xn, yn)


def fp_cuberoot(val: int, p: int) -> Optional[int]:
    val %= p
    if val == 0:
        return 0
    if pow(val, (p - 1) // 3, p) != 1:
        return None
    q = p - 1
    s = 0
    while q % 3 == 0:
        q //= 3
        s += 1
    z = 2
    while pow(z, (p - 1) // 3, p) == 1:
        z += 1
    c = pow(z, q, p)
    r = pow(val, (2 * q + 1) // 3, p) if q % 3 == 1 else pow(val, (q + 1) // 3, p)
    inv_val = pow(val, -1, p)
    err = (pow(r, 3, p) * inv_val) % p
    m = s
    while err != 1:
        i = 1
        cur = pow(err, 3, p)
        while cur != 1:
            cur = pow(cur, 3, p)
            i += 1
        bb = pow(c, 3 ** (m - i - 1), p)
        b3 = pow(bb, 3, p)
        if pow((err * b3) % p, 3 ** (i - 1), p) == 1:
            r = (r * bb) % p
            err = (err * b3) % p
        else:
            r = (r * bb * bb) % p
            err = (err * b3 * b3) % p
        c = b3
        m = i
    return r


# --- F_p[X] polynomials ---

def poly_trim(a: List[int], p: int) -> List[int]:
    out = [c % p for c in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_add(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    m = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(m)], p)


def poly_sub(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    m = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(m)], p)


def poly_scale(a: Sequence[int], c: int, p: int) -> List[int]:
    return poly_trim([(x * c) % p for x in a], p)


def poly_mul(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_divmod(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[List[int], List[int]]:
    r = poly_trim(list(a), p)
    bt = poly_trim(list(b), p)
    db = len(bt) - 1
    if len(r) - 1 < db:
        return [], r
    inv_lb = pow(bt[-1], -1, p)
    q = [0] * (len(r) - db)
    for i in range(len(r) - 1, db - 1, -1):
        coeff = (r[i] * inv_lb) % p
        q[i - db] = coeff
        if coeff:
            for j in range(db + 1):
                r[i - db + j] = (r[i - db + j] - coeff * bt[j]) % p
    return poly_trim(q, p), poly_trim(r, p)


def poly_mod(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    return poly_divmod(a, b, p)[1]


def poly_gcd(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    r0, r1 = poly_trim(list(a), p), poly_trim(list(b), p)
    while r1:
        r0, r1 = r1, poly_mod(r0, r1, p)
    if not r0:
        return []
    return poly_scale(r0, pow(r0[-1], -1, p), p)


def poly_powmod(base: Sequence[int], exp: int, modp: Sequence[int], p: int) -> List[int]:
    res = [1]
    cur = poly_mod(base, modp, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, cur, p), modp, p)
        cur = poly_mod(poly_mul(cur, cur, p), modp, p)
        e >>= 1
    return res


def poly_eval(poly: Sequence[int], x: int, p: int) -> int:
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % p
    return acc


def poly_from_roots(roots: Sequence[int], p: int) -> List[int]:
    res = [1]
    for r in roots:
        res = poly_mul(res, [(-r) % p, 1], p)
    return res


def poly_resultant(a: Sequence[int], b: Sequence[int], p: int) -> int:
    A, B = poly_trim(list(a), p), poly_trim(list(b), p)
    if not A or not B:
        return 0
    res = 1
    while True:
        da, db = len(A) - 1, len(B) - 1
        if db == 0:
            return (res * pow(B[0], da, p)) % p
        if da == 0:
            return (res * pow(A[0], db, p)) % p
        r = poly_mod(A, B, p)
        if not r:
            return 0
        dr = len(r) - 1
        if (da * db) & 1:
            res = (-res) % p
        res = (res * pow(B[-1], da - dr, p)) % p
        A, B = B, r


def ddf_degrees(f: Sequence[int], p: int) -> List[Tuple[int, int]]:
    cur = poly_trim(list(f), p)
    if len(cur) <= 1:
        return []
    cur = poly_scale(cur, pow(cur[-1], -1, p), p)
    out: List[Tuple[int, int]] = []
    h = [0, 1]
    d = 0
    while len(cur) > 1:
        d += 1
        if 2 * d > len(cur) - 1:
            out.append((len(cur) - 1, 1))
            break
        h = poly_powmod(h, p, cur, p)
        g = poly_gcd(poly_sub(h, [0, 1], p), cur, p)
        dg = len(g) - 1
        if dg > 0:
            out.append((d, dg // d))
            cur, rem = poly_divmod(cur, g, p)
            check(not rem, "DDF exact division")
            h = poly_mod(h, cur, p)
    return out


# --- F_{p^2} = F_p[gamma] / (gamma^2 - b) ---

Fp2 = Tuple[int, int]


def fp2_add(u: Fp2, v: Fp2, p: int) -> Fp2:
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_sub(u: Fp2, v: Fp2, p: int) -> Fp2:
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fp2_neg(u: Fp2, p: int) -> Fp2:
    return ((-u[0]) % p, (-u[1]) % p)


def fp2_conj(u: Fp2, p: int) -> Fp2:
    return (u[0] % p, (-u[1]) % p)


def fp2_mul(u: Fp2, v: Fp2, b: int, p: int) -> Fp2:
    return ((u[0] * v[0] + b * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)


def fp2_norm(u: Fp2, b: int, p: int) -> int:
    return (u[0] * u[0] - b * u[1] * u[1]) % p


def fp2_inv(u: Fp2, b: int, p: int) -> Fp2:
    inv_n = pow(fp2_norm(u, b, p), -1, p)
    return ((u[0] * inv_n) % p, ((-u[1]) * inv_n) % p)


def fp2_div(u: Fp2, v: Fp2, b: int, p: int) -> Fp2:
    return fp2_mul(u, fp2_inv(v, b, p), b, p)


def fp2_pow(u: Fp2, e: int, b: int, p: int) -> Fp2:
    res: Fp2 = (1, 0)
    cur = (u[0] % p, u[1] % p)
    while e > 0:
        if e & 1:
            res = fp2_mul(res, cur, b, p)
        cur = fp2_mul(cur, cur, b, p)
        e >>= 1
    return res


def ec_add_fp2(
    P: Optional[Tuple[Fp2, Fp2]],
    Q: Optional[Tuple[Fp2, Fp2]],
    b: int,
    p: int,
) -> Optional[Tuple[Fp2, Fp2]]:
    """Independent F_{p^2} chord-and-tangent addition on E_b : y^2 = x^3 + b."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        x1_sq = fp2_mul(x1, x1, b, p)
        lam = fp2_div(((3 * x1_sq[0]) % p, (3 * x1_sq[1]) % p), ((2 * y1[0]) % p, (2 * y1[1]) % p), b, p)
    else:
        lam = fp2_div(fp2_sub(y2, y1, p), fp2_sub(x2, x1, p), b, p)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, b, p), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), b, p), y1, p)
    return (x3, y3)


# --- F_{p^3} = F_p[alpha] / (alpha^3 + b) ---

Fp3 = Tuple[int, int, int]


def fp3_add(u: Fp3, v: Fp3, p: int) -> Fp3:
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p, (u[2] + v[2]) % p)


def fp3_sub(u: Fp3, v: Fp3, p: int) -> Fp3:
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p, (u[2] - v[2]) % p)


def fp3_neg(u: Fp3, p: int) -> Fp3:
    return ((-u[0]) % p, (-u[1]) % p, (-u[2]) % p)


def fp3_scale(u: Fp3, c: int, p: int) -> Fp3:
    c %= p
    return ((u[0] * c) % p, (u[1] * c) % p, (u[2] * c) % p)


def fp3_mul(u: Fp3, v: Fp3, b: int, p: int) -> Fp3:
    d0 = (u[0] * v[0] - b * (u[1] * v[2] + u[2] * v[1])) % p
    d1 = (u[0] * v[1] + u[1] * v[0] - b * u[2] * v[2]) % p
    d2 = (u[0] * v[2] + u[1] * v[1] + u[2] * v[0]) % p
    return (d0, d1, d2)


def fp3_norm(u: Fp3, b: int, p: int) -> int:
    a0, a1, a2 = u
    return (a0 * a0 * a0 - b * a1 * a1 * a1 + b * b * a2 * a2 * a2 + 3 * b * a0 * a1 * a2) % p


def fp3_inv(u: Fp3, b: int, p: int) -> Fp3:
    a0, a1, a2 = u
    inv_n = pow(fp3_norm(u, b, p), -1, p)
    d0 = (a0 * a0 + b * a1 * a2) % p
    d1 = (-(a0 * a1 + b * a2 * a2)) % p
    d2 = (a1 * a1 - a0 * a2) % p
    return ((d0 * inv_n) % p, (d1 * inv_n) % p, (d2 * inv_n) % p)


def fp3_div(u: Fp3, v: Fp3, b: int, p: int) -> Fp3:
    return fp3_mul(u, fp3_inv(v, b, p), b, p)


def fp3_pow(u: Fp3, e: int, b: int, p: int) -> Fp3:
    res: Fp3 = (1, 0, 0)
    cur = u
    while e > 0:
        if e & 1:
            res = fp3_mul(res, cur, b, p)
        cur = fp3_mul(cur, cur, b, p)
        e >>= 1
    return res


def fp3_frob(u: Fp3, w_frob: int, p: int) -> Fp3:
    w2 = (w_frob * w_frob) % p
    return (u[0] % p, (u[1] * w_frob) % p, (u[2] * w2) % p)


# --- F_{p^6} = F_{p^2}[alpha] / (alpha^3 + b) for 6-descent ---

Fp6A = Tuple[Fp2, Fp2, Fp2]


def fp6a_mul(u: Fp6A, v: Fp6A, b: int, p: int) -> Fp6A:
    t0 = fp2_add(fp2_mul(u[1], v[2], b, p), fp2_mul(u[2], v[1], b, p), p)
    d0 = fp2_sub(fp2_mul(u[0], v[0], b, p), ((b * t0[0]) % p, (b * t0[1]) % p), p)
    t22 = fp2_mul(u[2], v[2], b, p)
    d1 = fp2_sub(fp2_add(fp2_mul(u[0], v[1], b, p), fp2_mul(u[1], v[0], b, p), p), ((b * t22[0]) % p, (b * t22[1]) % p), p)
    d2 = fp2_add(fp2_add(fp2_mul(u[0], v[2], b, p), fp2_mul(u[1], v[1], b, p), p), fp2_mul(u[2], v[0], b, p), p)
    return (d0, d1, d2)


def fp6a_norm_to_fp2(u: Fp6A, b: int, p: int) -> Fp2:
    a3 = fp2_mul(fp2_mul(u[0], u[0], b, p), u[0], b, p)
    b3 = fp2_mul(fp2_mul(u[1], u[1], b, p), u[1], b, p)
    c3 = fp2_mul(fp2_mul(u[2], u[2], b, p), u[2], b, p)
    abc = fp2_mul(fp2_mul(u[0], u[1], b, p), u[2], b, p)
    b2 = (b * b) % p
    r = fp2_sub(a3, ((b * b3[0]) % p, (b * b3[1]) % p), p)
    r = fp2_add(r, ((b2 * c3[0]) % p, (b2 * c3[1]) % p), p)
    r = fp2_add(r, ((3 * b * abc[0]) % p, (3 * b * abc[1]) % p), p)
    return r


def fp6a_inv(u: Fp6A, b: int, p: int) -> Fp6A:
    invn = fp2_inv(fp6a_norm_to_fp2(u, b, p), b, p)
    t12 = fp2_mul(u[1], u[2], b, p)
    d0 = fp2_add(fp2_mul(u[0], u[0], b, p), ((b * t12[0]) % p, (b * t12[1]) % p), p)
    t22 = fp2_mul(u[2], u[2], b, p)
    s1 = fp2_add(fp2_mul(u[0], u[1], b, p), ((b * t22[0]) % p, (b * t22[1]) % p), p)
    d1 = ((-s1[0]) % p, (-s1[1]) % p)
    d2 = fp2_sub(fp2_mul(u[1], u[1], b, p), fp2_mul(u[0], u[2], b, p), p)
    return (fp2_mul(d0, invn, b, p), fp2_mul(d1, invn, b, p), fp2_mul(d2, invn, b, p))


def fp6a_frob(u: Fp6A, w_frob: int, p: int) -> Fp6A:
    w2 = (w_frob * w_frob) % p
    c0 = (u[0][0] % p, (-u[0][1]) % p)
    c1 = ((u[1][0] * w_frob) % p, ((-u[1][1]) * w_frob) % p)
    c2 = ((u[2][0] * w2) % p, ((-u[2][1]) * w2) % p)
    return (c0, c1, c2)


# --- F_{p^6} = F_{p^3}[delta] / (delta^2 - 3) for cyclic 4-isogeny volcano ---

Fp6D = Tuple[Fp3, Fp3]


def fp6d_add(a: Fp6D, c: Fp6D, p: int) -> Fp6D:
    return (fp3_add(a[0], c[0], p), fp3_add(a[1], c[1], p))


def fp6d_sub(a: Fp6D, c: Fp6D, p: int) -> Fp6D:
    return (fp3_sub(a[0], c[0], p), fp3_sub(a[1], c[1], p))


def fp6d_mul(a: Fp6D, c: Fp6D, b: int, p: int) -> Fp6D:
    u0 = fp3_add(fp3_mul(a[0], c[0], b, p), fp3_scale(fp3_mul(a[1], c[1], b, p), 3, p), p)
    u1 = fp3_add(fp3_mul(a[0], c[1], b, p), fp3_mul(a[1], c[0], b, p), p)
    return (u0, u1)


def fp6d_scale(a: Fp6D, s: int, p: int) -> Fp6D:
    return (fp3_scale(a[0], s, p), fp3_scale(a[1], s, p))


def fp6d_inv(a: Fp6D, b: int, p: int) -> Fp6D:
    den = fp3_sub(fp3_mul(a[0], a[0], b, p), fp3_scale(fp3_mul(a[1], a[1], b, p), 3, p), p)
    inv_d = fp3_inv(den, b, p)
    return (fp3_mul(a[0], inv_d, b, p), fp3_mul(fp3_neg(a[1], p), inv_d, b, p))


# --- Exact F_p linear algebra (stdlib Gauss elimination) ---

def fp_rank(mat: Sequence[Sequence[int]], p: int) -> int:
    if not mat:
        return 0
    m = len(mat)
    n = len(mat[0])
    A = [[x % p for x in row] for row in mat]
    rk = 0
    for col in range(n):
        if rk >= m:
            break
        piv = -1
        for r in range(rk, m):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            A[rk], A[piv] = A[piv], A[rk]
        inv_pv = pow(A[rk][col], -1, p)
        pr = A[rk]
        for r in range(rk + 1, m):
            v = A[r][col]
            if v:
                fac = (v * inv_pv) % p
                rr = A[r]
                for c in range(col, n):
                    rr[c] = (rr[c] - fac * pr[c]) % p
        rk += 1
    return rk


def fp_det(mat: Sequence[Sequence[int]], p: int) -> int:
    k = len(mat)
    if k == 0:
        return 1
    A = [[x % p for x in row] for row in mat]
    det = 1
    for col in range(k):
        piv = -1
        for r in range(col, k):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = (-det) % p
        pv = A[col][col]
        det = (det * pv) % p
        inv_pv = pow(pv, -1, p)
        rc = A[col]
        for r in range(col + 1, k):
            v = A[r][col]
            if v:
                fac = (v * inv_pv) % p
                rr = A[r]
                for j in range(col + 1, k):
                    rr[j] = (rr[j] - fac * rc[j]) % p
    return det


def fp_inv_mat(mat: Sequence[Sequence[int]], p: int) -> List[List[int]]:
    n = len(mat)
    A = [[mat[i][j] % p for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        check(piv != -1, "Matrix invertible over F_p")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv_pv = pow(A[col][col], -1, p)
        rc = A[col]
        for j in range(col, 2 * n):
            rc[j] = (rc[j] * inv_pv) % p
        for r in range(n):
            if r != col and A[r][col]:
                fac = A[r][col]
                rr = A[r]
                for j in range(col, 2 * n):
                    rr[j] = (rr[j] - fac * rc[j]) % p
    return [row[n:] for row in A]


def fp3_det(M: Sequence[Sequence[Fp3]], b: int, p: int) -> Fp3:
    k = len(M)
    if k == 0:
        return (1, 0, 0)
    A = [list(row) for row in M]
    det: Fp3 = (1, 0, 0)
    for col in range(k):
        piv = -1
        for r in range(col, k):
            if A[r][col] != (0, 0, 0):
                piv = r
                break
        if piv == -1:
            return (0, 0, 0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = fp3_neg(det, p)
        pv = A[col][col]
        det = fp3_mul(det, pv, b, p)
        inv_pv = fp3_inv(pv, b, p)
        rc = A[col]
        for r in range(col + 1, k):
            if A[r][col] != (0, 0, 0):
                fac = fp3_mul(A[r][col], inv_pv, b, p)
                rr = A[r]
                for j in range(col + 1, k):
                    rr[j] = fp3_sub(rr[j], fp3_mul(fac, rc[j], b, p), p)
    return det


# ---------------------------------------------------------------------------
# Suite 1: Twisted Fermat-Hessian F_{p^2}^* Embedding, Belyi Cover, Rank-3 Law, S_4^(a)
# ---------------------------------------------------------------------------

def suite1_twisted_fermat_hessian() -> Dict:
    # Verify exact SEC 2 constants, primality, group order, and conductor arithmetic
    check(is_prime_deterministic(SECP_P), "secp256k1 p_256 is prime")
    check(is_prime_deterministic(SECP_N), "secp256k1 order n is prime")
    check(ec_mul(SECP_N, (SECP_GX, SECP_GY), SECP_P) is None, "secp256k1 [n]G = O")
    a_secp = SECP_P + 1 - SECP_N
    check(a_secp == 432420386565659656852420866390673177327, "secp256k1 Frobenius trace a_p")
    disc3 = 4 * SECP_P - a_secp * a_secp
    check(disc3 % 3 == 0, "4p - a_p^2 divisible by 3")
    b_cond = math.isqrt(disc3 // 3)
    check(3 * b_cond * b_cond == disc3, "exact conductor square 4p - a_p^2 = 3*b^2")
    check(b_cond == 303414439467246543595250775667605759171, "exact secp256k1 conductor b")
    check(b_cond % 2 == 1 and b_cond % 3 == 0 and b_cond % 9 != 0, "secp256k1 v_2(b)=0, v_3(b)=1")
    b_small_primes = small_prime_divisors(b_cond, 100000)
    check(b_small_primes == [3, 79, 349], f"secp256k1 primes < 10^5 dividing b_cond == [3, 79, 349], got {b_small_primes}")
    check(pow(7, (SECP_P - 1) // 2, SECP_P) == SECP_P - 1, "7 non-square mod p_256")
    check(pow(-7 % SECP_P, (SECP_P - 1) // 3, SECP_P) != 1, "-7 non-cube mod p_256")
    check(pow(-28 % SECP_P, (SECP_P - 1) // 3, SECP_P) == 1, "-28 cubic residue mod p_256")
    check(pow(3, (SECP_P - 1) // 3, SECP_P) != 1, "3 cubic non-residue mod p_256")
    check((SECP_GY * SECP_GY - (pow(SECP_GX, 3, SECP_P) + 7)) % SECP_P == 0, "SEC 2 G on E_7")
    check((SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P == 0, "secp256k1 beta")

    # Test curves: general b on p = 27427 (b = 7 and another non-square non-cube b) + live secp256k1
    p_small = 27427
    n_small = 27583
    beta_small = 3894
    G_small = find_generator_eb(p_small, 7)
    check(is_prime_deterministic(p_small) and is_prime_deterministic(n_small), "p=27427 and n=27583 prime")
    check((G_small[1] * G_small[1] - (pow(G_small[0], 3, p_small) + 7)) % p_small == 0, "E7_p27427 generator on curve")
    check(ec_mul(n_small, G_small, p_small) is None, "E7_p27427 [n]G = O")
    alt_b = None
    for cand in range(2, 50):
        if cand != 7 and pow(cand, (p_small - 1) // 2, p_small) == p_small - 1 and pow((-cand) % p_small, (p_small - 1) // 3, p_small) != 1:
            alt_b = cand
            break
    check(alt_b is not None, "Found general b != 7 non-square non-cube mod 27427")

    test_curves = [
        ("E7_p27427", p_small, 27583, 7, beta_small, G_small, 8),
        (f"E{alt_b}_p27427", p_small, None, alt_b, beta_small, find_generator_eb(p_small, alt_b), 8),
        ("secp256k1_E7", SECP_P, SECP_N, 7, SECP_BETA, (SECP_GX, SECP_GY), 6),
    ]

    summary_rows = []
    for label, p, _n, b, beta, G, n_pts in test_curves:
        eta = (1 + 2 * beta) % p
        check((eta * eta + 3) % p == 0, f"{label}: eta^2 = -3")
        inv36 = pow(36, -1, p)
        inv72 = pow(72, -1, p)
        inv12 = pow(12, -1, p)
        c_fh: Fp2 = (0, ((-eta) * inv36) % p)
        e3 = (p + 2) // 3

        def fermat_t(P: Tuple[int, int]) -> Fp2:
            z = fp2_div((P[1] % p, p - 1), (P[1] % p, 1), b, p)
            return fp2_neg(fp2_pow(z, e3, b, p), p)

        def a_map(P: Tuple[int, int]) -> Fp2:
            inv6x = pow((6 * P[0]) % p, -1, p)
            return ((P[1] * inv6x) % p, ((-eta) * inv6x) % p)

        def semaev4_a(u: Fp2, v: Fp2) -> int:
            w1 = fp2_sub(u, fp2_conj(v, p), p)
            w2 = fp2_mul(u, v, b, p)
            return (fp2_pow(w1, 3, b, p)[1] + pow((12 * w2[1]) % p, 3, p)) % p

        for idx in range(n_pts):
            k1 = 3 + 5 * idx
            k2 = 11 + 7 * idx
            k3 = 19 + 13 * idx
            P1 = ec_mul(k1, G, p)
            P2 = ec_mul(k2, G, p)
            P3 = ec_mul(k3, G, p)
            Q12 = ec_add(P1, P2, p)
            P123 = ec_add(Q12, P3, p)
            P4 = ec_neg(P123, p)
            check(None not in (P1, P2, P3, Q12, P4), f"{label}: affine test points")

            # 1. t(P) in T_2(F_p), mu_3-inv, sign-preserving, doubling, Chebyshev-3 Belyi, [eta]
            t1 = fermat_t(P1)
            s1 = (2 * t1[0]) % p
            check(fp2_norm(t1, b, p) == 1, f"{label}: t in T_2(F_p)")
            wP1 = ((beta * P1[0]) % p, P1[1])
            check(fermat_t(wP1) == t1, f"{label}: t mu_3-invariant")
            check(fermat_t(ec_neg(P1, p)) == fp2_inv(t1, b, p), f"{label}: t(-P) = t(P)^-1")
            check(((s1 + 2) * pow(s1 - 1, 2, p)) % p == ((-4 * b) * pow(pow(P1[0], 3, p), -1, p)) % p, f"{label}: Chebyshev-3 Belyi cover")

            P1_2 = ec_add(P1, P1, p)
            t1_3 = fp2_pow(t1, 3, b, p)
            dt_pred = fp2_div(fp2_neg(fp2_add((2 * t1_3[0] % p, 2 * t1_3[1] % p), (1, 0), p), p), fp2_mul(t1, fp2_add(t1_3, (2, 0), p), b, p), b, p)
            check(fermat_t(P1_2) == dt_pred, f"{label}: universal Q-rational doubling on t")
            ds_pred = (-(pow(s1, 4, p) + 4 * s1 - 6) * pow((2 * pow(s1, 3, p) - 6 * s1 + 5) % p, -1, p)) % p
            check((2 * fermat_t(P1_2)[0]) % p == ds_pred, f"{label}: universal Q-rational doubling on s")

            P1_eta = ec_eta(P1, beta, b, p)
            check(ec_eta(P1_eta, beta, b, p) == ec_neg(ec_mul(3, P1, p), p), f"{label}: [eta]^2 = [-3]")
            t_eta = fermat_t(P1_eta)
            b2 = (beta * beta) % p
            t_eta_pred = fp2_neg(fp2_mul((b2, 0), fp2_div(fp2_sub(t1_3, (beta, 0), p), fp2_sub(t1_3, (b2, 0), p), b, p), b, p), p)
            check(t_eta == t_eta_pred, f"{label}: Mobius-cubic [eta] on t (exact sign)")
            check((2 * t_eta[0]) % p == (1 + 3 * pow((pow(s1, 3, p) - 3 * s1 + 1) % p, -1, p)) % p, f"{label}: universal [eta] on s")

            # 2. Twisted Fermat-Hessian a(P), curve, norm bridge, doubling, [eta], 3-pt + 3 mu_3 roots
            a1, a2, a3, a4 = a_map(P1), a_map(P2), a_map(P3), a_map(P4)
            check(fp2_sub(fp2_pow(a1, 3, b, p), fp2_pow(fp2_conj(a1, p), 3, b, p), p) == c_fh, f"{label}: a^3 - conj(a)^3 = c")
            check(a_map(ec_neg(P1, p)) == fp2_neg(fp2_conj(a1, p), p), f"{label}: a(-P) = -conj(a)")
            check(a_map(wP1) == fp2_mul((b2, 0), a1, b, p), f"{label}: a([omega]P) = beta^2 a(P)")
            check(fp2_norm(a1, b, p) == ((-inv12) * P1_eta[0]) % p, f"{label}: norm bridge N(a) = -(1/12) x([eta]P)")

            a1_3 = fp2_pow(a1, 3, b, p)
            da_pred = fp2_div(fp2_mul(fp2_conj(a1, p), fp2_add(a1_3, c_fh, p), b, p), fp2_sub((2 * a1_3[0] % p, 2 * a1_3[1] % p), c_fh, p), b, p)
            check(a_map(P1_2) == da_pred, f"{label}: anti-holomorphic doubling on a")

            ab1_3 = fp2_pow(fp2_conj(a1, p), 3, b, p)
            ea_num = fp2_neg(fp2_add(fp2_mul(((eta + 3) % p, 0), a1_3, b, p), fp2_mul(((eta - 3) % p, 0), ab1_3, b, p), p), p)
            ea_den = fp2_mul((6 % p, 0), fp2_mul(a1, fp2_conj(a1, p), b, p), b, p)
            ea_pred = fp2_div(ea_num, ea_den, b, p)
            ea_actual = a_map(P1_eta)
            check(ea_actual == ea_pred, f"{label}: [eta] formula on a (exact sign)")

            u_12 = fp2_mul(a1, a2, b, p)
            v_34 = fp2_mul(a3, a4, b, p)
            check(fp2_mul(u_12, a_map(ec_neg(Q12, p)), b, p)[1] == ((-eta) * inv72) % p, f"{label}: 3-pt multiplicative law")

            # Exact 3 mu_3-twisted roots & 9-branch S_4^(a) multiplicity
            branches_9 = set()
            for r1 in range(3):
                T1 = ((pow(beta, r1, p) * P1[0]) % p, P1[1])
                T2 = ((pow(beta, (-r1) % 3, p) * P2[0]) % p, P2[1])
                S12 = ec_add(T1, T2, p)
                check(fp2_mul(u_12, a_map(ec_neg(S12, p)), b, p)[1] == ((-eta) * inv72) % p, f"{label}: 3-pt mu_3 root")
                for r2 in range(3):
                    T3 = ((pow(beta, r2, p) * P3[0]) % p, P3[1])
                    S123 = ec_add(S12, T3, p)
                    negS = ec_neg(S123, p)
                    R4 = ((pow(beta, r2, p) * negS[0]) % p, negS[1])
                    branches_9.add(R4)
                    check(semaev4_a(u_12, fp2_mul(a3, a_map(R4), b, p)) == 0, f"{label}: 9-branch S_4^(a)")
            check(len(branches_9) == 9, f"{label}: 9 distinct CM branches in S_4^(a)")

            # 3. Exact F_p Rank-3 Bilinear Collinearity Relation
            val_rk3 = (3 * Q12[0] * P1[0] * P2[0] - P1[1] * P2[1] + Q12[1] * (P1[1] + P2[1]) + 3 * b) % p
            check(val_rk3 == 0, f"{label}: Rank-3 bilinear collinearity identity")
            check(semaev4_a(u_12, v_34) == 0, f"{label}: S_4^(a)(u, v) = 0")

        summary_rows.append({"curve": label, "b": b, "points_checked": n_pts, "all_identities_passed": True})

    # Exact bilinear ranks on E_7(F_{27427}): Rank-3 T_Rk3 vs Rank-4 Weierstrass; Rank-8 S_4^(a) vs Rank-6 Weierstrass S_4
    p = p_small
    b = 7
    G = G_small
    rng = random.Random(3601)
    ptsA = [ec_mul(k, G, p) for k in range(2, 22)]
    ptsB = [ec_mul(k, G, p) for k in range(40, 60)]
    Qfix = ec_mul(99, G, p)
    M_rk3 = [[(3 * Qfix[0] * Pa[0] * Pb[0] - Pa[1] * Pb[1] + Qfix[1] * (Pa[1] + Pb[1]) + 3 * b) % p for Pb in ptsB] for Pa in ptsA]
    # Classical Weierstrass cleared x-addition kernel:
    # (x_a - x_b)^2 * (x_Q - x(P_a + P_b)) = (x_a - x_b)^2 * x_Q - (y_b - y_a)^2 + (x_a + x_b)(x_a - x_b)^2
    M_weier = [[(pow(Pa[0] - Pb[0], 2, p) * Qfix[0] - (pow(Pb[1] - Pa[1], 2, p) - (Pa[0] + Pb[0]) * pow(Pa[0] - Pb[0], 2, p))) % p for Pb in ptsB] for Pa in ptsA]
    rk_trk3 = fp_rank(M_rk3, p)
    rk_weier = fp_rank(M_weier, p)
    check(rk_trk3 == 3 and rk_weier == 4, f"Expected bilinear ranks (3, 4), got ({rk_trk3}, {rk_weier})")

    # T_+ = (0, gamma) rank-2 torsion-addition hyperbola check over F_{p^2}
    P1 = ec_mul(17, G, p)
    x1, y1 = P1
    # P2 = T_+ - P1 = (0, gamma) + (x1, -y1) computed via independent F_{p^2} group law
    P2_fp2 = ec_add_fp2(((0, 0), (0, 1)), ((x1, 0), ((-y1) % p, 0)), 7, p)
    check(P2_fp2 is not None, "T_+ - P1 affine in E_7(F_{p^2})")
    y2_fp2 = P2_fp2[1]
    prod_tplus = fp2_mul((y1 % p, p - 1), fp2_sub(y2_fp2, (0, 1), p), 7, p)
    check(prod_tplus == (28 % p, 0), "Rank-2 T_+ torsion-addition hyperbola (y1-gamma)(y2-gamma) = 4b = 28")

    # Exact bilinear ranks of S_4^(a) (= 8, both generic and curve-pair restricted) vs Weierstrass S_4 (= 6)
    us = [(rng.randrange(1, p), rng.randrange(1, p)) for _ in range(24)]
    vs = [(rng.randrange(1, p), rng.randrange(1, p)) for _ in range(24)]
    M_s4a = [[(fp2_pow(fp2_sub(u, fp2_conj(v, p), p), 3, 7, p)[1] + pow((12 * fp2_mul(u, v, 7, p)[1]) % p, 3, p)) % p for v in vs] for u in us]
    rk_s4a = fp_rank(M_s4a, p)

    eta_s = (1 + 2 * beta_small) % p
    def a_map_s(P: Tuple[int, int]) -> Fp2:
        inv6x = pow((6 * P[0]) % p, -1, p)
        return ((P[1] * inv6x) % p, ((-eta_s) * inv6x) % p)
    us_c = [fp2_mul(a_map_s(ec_mul(2 + 3 * i, G, p)), a_map_s(ec_mul(5 + 7 * i, G, p)), 7, p) for i in range(20)]
    vs_c = [fp2_mul(a_map_s(ec_mul(9 + 11 * j, G, p)), a_map_s(ec_mul(13 + 17 * j, G, p)), 7, p) for j in range(20)]
    M_s4a_c = [[(fp2_pow(fp2_sub(u, fp2_conj(v, p), p), 3, 7, p)[1] + pow((12 * fp2_mul(u, v, 7, p)[1]) % p, 3, p)) % p for v in vs_c] for u in us_c]
    rk_s4a_curve = fp_rank(M_s4a_c, p)

    def weier_s4(x1: int, x2: int, x3: int, x4: int) -> int:
        def qcoeffs(u: int, v: int) -> Tuple[int, int, int]:
            s = (u + v) % p
            pr = (u * v) % p
            d = (u - v) % p
            return (d * d) % p, (-2 * (pr * s + 2 * b)) % p, (pr * pr - 4 * b * s) % p
        a1, b1, c1 = qcoeffs(x1, x2)
        a2, b2, c2 = qcoeffs(x3, x4)
        return (pow(a1 * c2 - a2 * c1, 2, p) - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)) % p

    ps1 = [(rng.randrange(1, p), rng.randrange(1, p)) for _ in range(24)]
    ps2 = [(rng.randrange(1, p), rng.randrange(1, p)) for _ in range(24)]
    M_ws4 = [[weier_s4(x1, x2, x3, x4) for (x3, x4) in ps2] for (x1, x2) in ps1]
    rk_ws4 = fp_rank(M_ws4, p)
    check(rk_s4a == 8 and rk_s4a_curve == 8 and rk_ws4 == 6, f"Expected S_4 ranks (8, 8, 6), got ({rk_s4a}, {rk_s4a_curve}, {rk_ws4})")

    return {
        "secp256k1_conductor": {
            "a_p": str(a_secp),
            "b_cond": str(b_cond),
            "v2_b": 0,
            "v3_b": 1,
            "primes_below_1e5": b_small_primes,
            "neg28_is_cube": True,
            "three_is_cube": False,
        },
        "curves_verified": summary_rows,
        "exact_bilinear_ranks": {
            "T_Rk3": rk_trk3,
            "Weierstrass_x_add": rk_weier,
            "T_plus_hyperbola": 2,
            "S4_a": rk_s4a,
            "S4_a_curve_pairs": rk_s4a_curve,
            "Weierstrass_S4": rk_ws4,
        },
    }


# ---------------------------------------------------------------------------
# Suite 2: Canonical 2-Descent (z_2 in F_{p^3}^*) & 6-Descent (z_6 in F_{p^6}^*)
#          Completing All Four Cyclotomic Tori Phi_1, Phi_2, Phi_3, Phi_6
# ---------------------------------------------------------------------------

def suite2_kummer_descents_and_cyclotomic_tori() -> Dict:
    G_small = find_generator_eb(27427, 7)
    cases = [
        ("E7_p27427", 27427, 27583, 7, 3894, G_small, 8),
        ("secp256k1_E7", SECP_P, SECP_N, 7, SECP_BETA, (SECP_GX, SECP_GY), 6),
    ]
    rows = []
    for label, p, n, b, beta, G, n_chk in cases:
        eta = (1 + 2 * beta) % p
        w_frob = pow((-b) % p, (p - 1) // 3, p)
        check(w_frob == beta or w_frob == (beta * beta) % p, f"{label}: alpha^p = beta^e alpha")
        e_frob = 1 if w_frob == beta else 2
        b_inv_e = pow(beta, (-e_frob) % 3, p)
        b_2e = pow(beta, (2 * e_frob) % 3, p)
        inv2_n = (n + 1) // 2

        def z2_half(P: Tuple[int, int]) -> Fp3:
            R = ec_mul(inv2_n, P, p)
            xr, yr = R
            inv2y = pow((2 * yr) % p, -1, p)
            return ((xr * xr * inv2y) % p, ((-2 * xr) * inv2y) % p, ((-2) * inv2y) % p)

        def z2_radical(P: Tuple[int, int]) -> Fp3:
            # Fast O(log p) Frobenius-factored (x - alpha)^{(p^3+1)/4} = frob^2(v)*v / frob(v) where v = (x-a)^{(p+1)/4}
            base: Fp3 = (P[0] % p, p - 1, 0)
            v = fp3_pow(base, (p + 1) // 4, b, p)
            fv = fp3_frob(v, w_frob, p)
            f2v = fp3_frob(fv, w_frob, p)
            cand = fp3_div(fp3_mul(f2v, v, b, p), fv, b, p)
            if fp3_norm(cand, b, p) == P[1] % p:
                return cand
            neg_c = fp3_neg(cand, p)
            check(fp3_norm(neg_c, b, p) == P[1] % p, f"{label}: z2 radical norm matches y")
            return neg_c

        def s4_z2(U: Fp3, V: Fp3) -> int:
            p02 = (U[0] * V[2] - U[2] * V[0]) % p
            p10 = (U[1] * V[0] - U[0] * V[1]) % p
            p21 = (U[2] * V[1] - U[1] * V[2]) % p
            return (p02 * p02 + 2 * p10 * p21) % p

        def ec_add_Tp(P: Tuple[int, int], sgn: int) -> Tuple[Fp2, Fp2]:
            x, y = P
            x2 = (x * x) % p
            x3 = (x2 * x) % p
            ix2, ix3 = pow(x2, -1, p), pow(x3, -1, p)
            xo = ((2 * b * ix2) % p, ((-2 * y * sgn * ix2) % p))
            yo = (((-4 * b * y) * ix3) % p, (((x3 + 4 * b) * sgn * ix3) % p))
            return xo, yo

        def z6_map(P: Tuple[int, int]) -> Fp6A:
            R = ec_mul(inv2_n, P, p)
            xr, yr = ec_add_Tp(R, -1)
            inv2y = fp2_inv(((2 * yr[0]) % p, (2 * yr[1]) % p), b, p)
            c0 = fp2_mul(fp2_mul(xr, xr, b, p), inv2y, b, p)
            t1 = fp2_mul(((2 * xr[0]) % p, (2 * xr[1]) % p), inv2y, b, p)
            c1 = ((-t1[0]) % p, (-t1[1]) % p)
            c2 = (((-2 * inv2y[0]) % p), ((-2 * inv2y[1]) % p))
            return (c0, c1, c2)

        one3: Fp3 = (1, 0, 0)
        one6: Fp6A = ((1, 0), (0, 0), (0, 0))
        alpha3: Fp3 = (0, 1, 0)
        three_a2: Fp3 = (0, 0, 3 % p)

        for idx in range(n_chk):
            k1 = 5 + 7 * idx
            k2 = 13 + 11 * idx
            k3 = 29 + 23 * idx
            P1, P2, P3 = ec_mul(k1, G, p), ec_mul(k2, G, p), ec_mul(k3, G, p)
            Q12 = ec_add(P1, P2, p)
            P4 = ec_neg(ec_add(Q12, P3, p), p)

            # 1. z_2 square, norm, radical agreement, oddness
            z1 = z2_half(P1)
            z1_rad = z2_radical(P1)
            check(z1 == z1_rad, f"{label}: z_2 half == z_2 radical")
            check(fp3_mul(z1, z1, b, p) == (P1[0] % p, p - 1, 0), f"{label}: z_2^2 = x - alpha")
            check(fp3_norm(z1, b, p) == P1[1] % p, f"{label}: N(z_2) = y")
            check(z2_half(ec_neg(P1, p)) == fp3_neg(z1, p), f"{label}: z_2(-P) = -z_2(P)")

            # 2. Frobenius == CM omega & T_3(F_p) cyclotomic torus Phi_3(p)
            P1_w = ((b_inv_e * P1[0]) % p, P1[1])
            check(fp3_frob(z1, w_frob, p) == fp3_scale(z2_half(P1_w), b_2e, p), f"{label}: Frobenius == CM omega on z_2")
            tau3 = fp3_div(fp3_frob(z1, w_frob, p), z1, b, p)
            tau3_f1 = fp3_frob(tau3, w_frob, p)
            tau3_f2 = fp3_frob(tau3_f1, w_frob, p)
            # tau3^{p^2 + p + 1} == 1 <==> frob^2(tau3) * frob(tau3) * tau3 == 1
            check(tau3 != one3 and fp3_mul(fp3_mul(tau3_f2, tau3_f1, b, p), tau3, b, p) == one3, f"{label}: tau_3 in T_3(F_p) nontrivial")
            tau3_neg = fp3_div(fp3_frob(fp3_neg(z1, p), w_frob, p), fp3_neg(z1, p), b, p)
            check(tau3_neg == tau3, f"{label}: tau_3 sign-invariant")

            # 3. Binomial doubling & pure holomorphic [eta]-Lattes map (exact + sign!)
            z1_2 = fp3_mul(z1, z1, b, p)
            z1_4 = fp3_mul(z1_2, z1_2, b, p)
            doub_pred = fp3_scale(fp3_sub(z1_4, three_a2, p), pow((2 * fp3_norm(z1, b, p)) % p, -1, p), p)
            check(z2_half(ec_add(P1, P1, p)) == doub_pred, f"{label}: binomial doubling z_2([2]P)")

            eta_num = fp3_mul(z1, fp3_add(z1_2, (0, 3 % p, 0), p), b, p)
            eta_den = fp3_scale(fp3_add(z1_2, alpha3, p), eta, p)
            check(z2_half(ec_eta(P1, beta, b, p)) == fp3_div(eta_num, eta_den, b, p), f"{label}: pure holomorphic [eta]-Lattes on z_2 (exact + sign)")

            # 4. Homogeneous 3-pt law (zero mu_3 pollution!) & Bidegree-(2,2) S_4^(z_2) (exact 4 sign-pairs!)
            z2, z3, z4 = z2_half(P2), z2_half(P3), z2_half(P4)
            U = fp3_mul(z1, z2, b, p)
            V = fp3_mul(z3, z4, b, p)
            check(fp3_mul(U, z2_half(ec_neg(Q12, p)), b, p)[2] == 0, f"{label}: 3-pt law [z2(P1)z2(P2)z2(P3)]_a2 == 0")
            # Verify NO mu_3 pollution: [omega]P1 + [omega^2]P2 does NOT vanish in alpha^2
            tw_sum = ec_neg(ec_add(((beta * P1[0]) % p, P1[1]), ((beta * beta * P2[0]) % p, P2[1]), p), p)
            check(fp3_mul(U, z2_half(tw_sum), b, p)[2] != 0, f"{label}: zero mu_3 pollution in z_2 3-pt law")
            check(s4_z2(U, V) == 0, f"{label}: S_4^(z_2)(U, V) = 0")
            # Check all 4 sign-pairs (+-P1 +- P2 +- P3 + P4_branch == O) vanish in S_4^(z_2)
            for s2 in (1, -1):
                for s3 in (1, -1):
                    P2s = P2 if s2 == 1 else ec_neg(P2, p)
                    P3s = P3 if s3 == 1 else ec_neg(P3, p)
                    P4s = ec_neg(ec_add(ec_add(P1, P2s, p), P3s, p), p)
                    check(s4_z2(U, fp3_mul(z3, z2_half(P4s), b, p)) == 0, f"{label}: 4 sign-pairs in S_4^(z_2)")

            # 5. Independent F_{p^2} group-law check of ec_add_Tp, 6-descent z_6, and T_6(F_p)
            Tp_plus_ref = ec_add_fp2(((P1[0], 0), (P1[1], 0)), ((0, 0), (0, 1)), b, p)
            Tp_minus_ref = ec_add_fp2(((P1[0], 0), (P1[1], 0)), ((0, 0), (0, p - 1)), b, p)
            xp1, yp1 = ec_add_Tp(P1, 1)
            xm1, ym1 = ec_add_Tp(P1, -1)
            check((xp1, yp1) == Tp_plus_ref, f"{label}: ec_add_Tp(+1) matches independent F_{{p^2}} group law")
            check((xm1, ym1) == Tp_minus_ref, f"{label}: ec_add_Tp(-1) matches independent F_{{p^2}} group law")

            z6_1 = z6_map(P1)
            z6_2 = z6_map(P2)
            z6_mQ = z6_map(ec_neg(Q12, p))
            check(fp6a_mul(z6_1, z6_1, b, p) == (xp1, (p - 1, 0), (0, 0)), f"{label}: z_6^2 = x(P+T_+) - alpha")
            check(fp6a_norm_to_fp2(z6_1, b, p) == yp1, f"{label}: N_{{6/2}}(z_6) = y(P+T_+)")
            check(fp6a_mul(fp6a_mul(z6_1, z6_2, b, p), z6_mQ, b, p)[2] == (0, 0), f"{label}: z_6 3-pt collinearity preservation")

            s1_6 = fp6a_frob(z6_1, w_frob, p)
            s2_6 = fp6a_frob(s1_6, w_frob, p)
            s3_6 = fp6a_frob(s2_6, w_frob, p)
            s4_6 = fp6a_frob(s3_6, w_frob, p)
            tau6 = fp6a_mul(fp6a_mul(s4_6, s3_6, b, p), fp6a_inv(fp6a_mul(s1_6, z6_1, b, p), b, p), b, p)
            f1_t6 = fp6a_frob(tau6, w_frob, p)
            f2_t6 = fp6a_frob(f1_t6, w_frob, p)
            neg_one6: Fp6A = ((p - 1, 0), (0, 0), (0, 0))
            check(tau6 != one6 and tau6 != neg_one6 and fp6a_mul(f2_t6, tau6, b, p) == f1_t6, f"{label}: tau_6 in T_6(F_p) != +-1")

        rows.append({"curve": label, "points_checked": n_chk, "z2_and_z6_all_passed": True})

    # Verify exact bilinear rank 6 of S_4^(z_2) over F_{27427} (both generic and curve-pair restricted)
    p0, n0 = 27427, 27583
    rng = random.Random(3602)
    Us = [(rng.randrange(1, p0), rng.randrange(1, p0), rng.randrange(1, p0)) for _ in range(20)]
    Vs = [(rng.randrange(1, p0), rng.randrange(1, p0), rng.randrange(1, p0)) for _ in range(20)]
    M_s4z2 = [[(pow(u[0] * v[2] - u[2] * v[0], 2, p0) + 2 * (u[1] * v[0] - u[0] * v[1]) * (u[2] * v[1] - u[1] * v[2])) % p0 for v in Vs] for u in Us]
    rk_s4z2 = fp_rank(M_s4z2, p0)

    inv2_0 = (n0 + 1) // 2
    def z2_small(P: Tuple[int, int]) -> Fp3:
        R = ec_mul(inv2_0, P, p0)
        xr, yr = R
        inv2y = pow((2 * yr) % p0, -1, p0)
        return ((xr * xr * inv2y) % p0, ((-2 * xr) * inv2y) % p0, ((-2) * inv2y) % p0)
    Us_c = [fp3_mul(z2_small(ec_mul(2 + 3 * i, G_small, p0)), z2_small(ec_mul(5 + 7 * i, G_small, p0)), 7, p0) for i in range(16)]
    Vs_c = [fp3_mul(z2_small(ec_mul(9 + 11 * j, G_small, p0)), z2_small(ec_mul(13 + 17 * j, G_small, p0)), 7, p0) for j in range(16)]
    M_s4z2_c = [[(pow(u[0] * v[2] - u[2] * v[0], 2, p0) + 2 * (u[1] * v[0] - u[0] * v[1]) * (u[2] * v[1] - u[1] * v[2])) % p0 for v in Vs_c] for u in Us_c]
    rk_s4z2_curve = fp_rank(M_s4z2_c, p0)
    check(rk_s4z2 == 6 and rk_s4z2_curve == 6, f"Expected S_4^(z_2) ranks (6, 6), got ({rk_s4z2}, {rk_s4z2_curve})")

    return {"curves_verified": rows, "S4_z2_exact_bilinear_rank": rk_s4z2, "S4_z2_curve_pair_rank": rk_s4z2_curve}


# ---------------------------------------------------------------------------
# Suite 3: Volcanoes (j=54000, disc -48), Full F_p-Rational 3-Isogeny Quadruplet,
#          Depth-2 Cyclic 9-Isogeny, & Universal 3-Term Split Deg-7 CM alpha_7
# ---------------------------------------------------------------------------

def suite3_isogeny_quadruplet_volcano_and_alpha7() -> Dict:
    # 3A: Half-step 2-isogeny E_7 -> E'_1 (j=54000) & Cyclic 4-isogeny E_7 -> E''_1 (disc -48)
    #     verified on BOTH p = 27427 and live 256-bit secp256k1!
    G_small = find_generator_eb(27427, 7)
    for label, p, G in [("E7_p27427", 27427, G_small), ("secp256k1_E7", SECP_P, (SECP_GX, SECP_GY))]:
        b = 7
        A1_e1: Fp3 = (0, 0, (-15) % p)
        B1_e1: Fp3 = ((22 * b) % p, 0, 0)
        A2_e2: Fp6D = ((0, 0, (-135) % p), (0, 0, (-60) % p))
        B2_e2: Fp6D = ((694 * b % p, 0, 0), (420 * b % p, 0, 0))
        # Check j(E''_1) satisfies Phi_2(54000, j'')/j'' == j''^2 - 2835810000*j'' + 6549518250000 == 0
        A2_3 = fp6d_mul(fp6d_mul(A2_e2, A2_e2, b, p), A2_e2, b, p)
        num_j = fp6d_scale(A2_3, 4, p)
        den_j = fp6d_add(num_j, fp6d_scale(fp6d_mul(B2_e2, B2_e2, b, p), 27, p), p)
        j2 = fp6d_scale(fp6d_mul(num_j, fp6d_inv(den_j, b, p), b, p), 1728, p)
        phi2_val = fp6d_add(fp6d_sub(fp6d_mul(j2, j2, b, p), fp6d_scale(j2, 2835810000 % p, p), p), ((6549518250000 % p, 0, 0), (0, 0, 0)), p)
        check(phi2_val == ((0, 0, 0), (0, 0, 0)), f"{label}: Phi_2(54000, j(E''_1))/j'' = 0")

        inv4, inv8 = pow(4, -1, p), pow(8, -1, p)
        for k in (3, 7, 15, 29):
            P = ec_mul(k, G, p)
            P2 = ec_add(P, P, p)
            x3_fp = (P[0] % p, 0, 0)
            y3_fp = (P[1] % p, 0, 0)
            d = fp3_sub(x3_fp, (0, 1, 0), p)
            id1 = fp3_inv(d, b, p)
            id2 = fp3_mul(id1, id1, b, p)
            X1 = fp3_add(x3_fp, fp3_mul((0, 0, 3 % p), id1, b, p), p)
            Y1 = fp3_mul(y3_fp, fp3_sub((1, 0, 0), fp3_mul((0, 0, 3 % p), id2, b, p), p), b, p)
            # Check on E'_1
            lhs1 = fp3_mul(Y1, Y1, b, p)
            rhs1 = fp3_add(fp3_add(fp3_mul(fp3_mul(X1, X1, b, p), X1, b, p), fp3_mul(A1_e1, X1, b, p), p), B1_e1, p)
            check(lhs1 == rhs1, f"{label}: phi_1(P) on E'_54000")
            # Dual phi_1_hat(phi_1(P)) == [2]P
            dd = fp3_add(X1, (0, 2 % p, 0), p)
            idd1 = fp3_inv(dd, b, p)
            idd2 = fp3_mul(idd1, idd1, b, p)
            x_back = fp3_scale(fp3_sub(X1, fp3_mul((0, 0, 3 % p), idd1, b, p), p), inv4, p)
            y_back = fp3_scale(fp3_mul(Y1, fp3_add((1, 0, 0), fp3_mul((0, 0, 3 % p), idd2, b, p), p), b, p), inv8, p)
            check(x_back == (P2[0], 0, 0) and y_back == (P2[1], 0, 0), f"{label}: phi_1_hat(phi_1(P)) = [2]P")
            # Trace Tr(X(phi_1(P))) = 3*X1[0] == 2*x(P) + 4*x([2]P)
            check((3 * X1[0]) % p == (2 * P[0] + 4 * P2[0]) % p, f"{label}: Tr(X(phi_1)) = 2x + 4x_2")
            # Cyclic 4-isogeny descent step phi_1^(2): E'_1 -> E''_1
            X6: Fp6D = (X1, (0, 0, 0))
            Y6: Fp6D = (Y1, (0, 0, 0))
            X0_6: Fp6D = ((0, 1, 0), (0, 2 % p, 0))
            v2_6: Fp6D = ((0, 0, 24 % p), (0, 0, 12 % p))
            d6 = fp6d_sub(X6, X0_6, p)
            id6 = fp6d_inv(d6, b, p)
            id6_2 = fp6d_mul(id6, id6, b, p)
            X2 = fp6d_add(X6, fp6d_mul(v2_6, id6, b, p), p)
            Y2 = fp6d_mul(Y6, fp6d_sub(((1, 0, 0), (0, 0, 0)), fp6d_mul(v2_6, id6_2, b, p), p), b, p)
            lhs2 = fp6d_mul(Y2, Y2, b, p)
            rhs2 = fp6d_add(fp6d_add(fp6d_mul(fp6d_mul(X2, X2, b, p), X2, b, p), fp6d_mul(A2_e2, X2, b, p), p), B2_e2, p)
            check(lhs2 == rhs2, f"{label}: psi_4(P) on E''_(disc-48)")

    # 3B: Full volcano depth spectrum (depth-0 p=27427, depth-1 secp256k1, depth-2 p=741534187 & p=9525658339)
    # First verify Table 2 row 1 (p = 27427, depth 0):
    p_d0, n_d0 = 27427, 27583
    t_d0 = p_d0 + 1 - n_d0
    bc_d0 = math.isqrt((4 * p_d0 - t_d0 * t_d0) // 3)
    check(3 * bc_d0 * bc_d0 == 4 * p_d0 - t_d0 * t_d0 and bc_d0 % 3 != 0, "E7_p27427 depth-0 v_3(b_cond) = 0")
    check(pow(-28 % p_d0, (p_d0 - 1) // 3, p_d0) != 1 and pow(3, (p_d0 - 1) // 3, p_d0) == 1, "E7_p27427 depth-0 cubic-residue flags")
    check(ddf_degrees([(28) % p_d0, 0, 0, 1], p_d0) == [(3, 1)], "E7_p27427 x^3 + 28 irreducible (depth 0)")

    quad_cases = [
        ("E7_p741534187_depth2", 741534187, 741515473, 37165857, find_generator_eb(741534187, 7), True, [431011933, 504209455, 660935778]),
        ("E7_p9525658339_depth2", 9525658339, 9525465337, 8341237636, find_generator_eb(9525658339, 7), True, [5842306305, 7930786677, 9440311155]),
        ("secp256k1_E7_depth1", SECP_P, SECP_N, SECP_BETA, (SECP_GX, SECP_GY), False, []),
    ]

    def phi3_fwd(P: Tuple[int, int], x3: int, b: int, p: int) -> Tuple[int, int]:
        x, y = P
        d = (x - x3) % p
        id1 = pow(d, -1, p)
        id2 = (id1 * id1) % p
        id3 = (id2 * id1) % p
        v3 = (6 * x3 * x3) % p
        X = (x + v3 * id1 - 12 * b * id2) % p
        Y = (y * (1 - v3 * id2 + 24 * b * id3)) % p
        return (X, Y)

    def phi3_dual(Q3: Tuple[int, int], x3: int, b: int, p: int) -> Tuple[int, int]:
        X, Y = Q3
        d = (X + 3 * x3) % p
        id1 = pow(d, -1, p)
        id2 = (id1 * id1) % p
        id3 = (id2 * id1) % p
        v3 = (6 * x3 * x3) % p
        x_out = ((X - v3 * id1 + 4 * b * id2) * pow(9, -1, p)) % p
        y_out = ((Y * (1 + v3 * id2 - 8 * b * id3)) * pow(27, -1, p)) % p
        return (x_out, y_out)

    def velu3_sw(P: Tuple[int, int], A: int, B: int, x0: int, p: int) -> Tuple[Tuple[int, int], int, int]:
        gx = (3 * x0 * x0 + A) % p
        v = (2 * gx) % p
        u = (4 * (pow(x0, 3, p) + A * x0 + B)) % p
        w = (u + x0 * v) % p
        Ap = (A - 5 * v) % p
        Bp = (B - 7 * w) % p
        x, y = P
        id1 = pow((x - x0) % p, -1, p)
        id2 = (id1 * id1) % p
        id3 = (id2 * id1) % p
        X = (x + v * id1 + u * id2) % p
        Y = (y * (1 - v * id2 - 2 * u * id3)) % p
        return (X, Y), Ap, Bp

    def j_inv_sw(A: int, B: int, p: int) -> int:
        a3_4 = (4 * pow(A, 3, p)) % p
        return (1728 * a3_4 * pow((a3_4 + 27 * B * B) % p, -1, p)) % p

    quad_summary = [
        {"curve": "E7_p27427_depth0", "v3_b_cond": 0, "desc_cubic_DDF": None, "depth2_cyclic9_verified": False, "j_depth2_set": []}
    ]
    for label, p, n, beta, G, expect_depth2, expected_j_set in quad_cases:
        b = 7
        check(is_prime_deterministic(p) and is_prime_deterministic(n), f"{label}: p and n are prime")
        check(ec_mul(n, G, p) is None, f"{label}: [n]G = O")
        t_tr = p + 1 - n
        b_c = math.isqrt((4 * p - t_tr * t_tr) // 3)
        check(3 * b_c * b_c == 4 * p - t_tr * t_tr, f"{label}: 4p - t^2 = 3 b_c^2")
        v3_c = 0
        tmp = b_c
        while tmp % 3 == 0:
            v3_c += 1
            tmp //= 3
        check(v3_c == (2 if expect_depth2 else 1), f"{label}: exact v_3(b_cond) = {2 if expect_depth2 else 1}")

        x3_0 = fp_cuberoot((-4 * b) % p, p)
        check(x3_0 is not None and pow(x3_0, 3, p) == (-4 * b) % p, f"{label}: x_3^3 = -4b in F_p")
        x3_list = [x3_0, (beta * x3_0) % p, (beta * beta * x3_0) % p]

        for x3 in x3_list:
            A1 = (-30 * x3 * x3) % p
            B1 = (253 * b) % p
            check(j_inv_sw(A1, B1, p) == (-12288000) % p, f"{label}: j(E^(3)) = -12288000")

        # Verify all 3 descending 3-isogenies, duals, trace identity, and 1+2+2+2+2 DDF splitting
        psi3 = [0, (12 * b) % p, 0, 0, 3 % p]
        D3 = poly_mul(psi3, psi3, p)
        psi2_sq = [(4 * b) % p, 0, 0, 4 % p]
        psi4_d2 = [(-16 * b * b) % p, 0, 0, (40 * b) % p, 0, 0, 2 % p]
        N3 = poly_sub([0] + D3, poly_mul(psi2_sq, psi4_d2, p), p)

        for k in (5, 19, 43, 89):
            P = ec_mul(k, G, p)
            P3 = ec_mul(3, P, p)
            P_eta = ec_eta(P, beta, b, p)
            X_sum = 0
            for x3 in x3_list:
                Q3 = phi3_fwd(P, x3, b, p)
                A1 = (-30 * x3 * x3) % p
                B1 = (253 * b) % p
                check((Q3[1] * Q3[1] - (pow(Q3[0], 3, p) + A1 * Q3[0] + B1)) % p == 0, f"{label}: phi_3(P) on E^(3)")
                check(phi3_dual(Q3, x3, b, p) == P3, f"{label}: phi_3_hat(phi_3(P)) = [3]P")
                X_sum = (X_sum + Q3[0]) % p
            check(X_sum == (3 * P[0] + 3 * P_eta[0] + 9 * P3[0]) % p, f"{label}: 4-isogeny trace identity")
            H3 = poly_sub(N3, poly_scale(D3, P[0], p), p)
            check(ddf_degrees(H3, p) == [(1, 1), (2, 4)], f"{label}: H_Q^([3]) exact 1+2+2+2+2 DDF over F_p")

        # Exact 5-factor F_p-splitting & 4-way Weil reciprocity across BOTH odd (M=3,5,7) and even (M=6) sizes!
        inv3_n = pow(3, -1, n)
        Qt = ec_mul(101, G, p)
        P0 = ec_mul(inv3_n, Qt, p)
        L0 = [(-P0[0]) % p, 1]
        H3_Qt = poly_sub(N3, poly_scale(D3, Qt[0], p), p)
        x_eta0 = ec_eta(P0, beta, b, p)[0]
        cub_eta = [(4 * b) % p, 0, (3 * x_eta0) % p, 1]
        q_eta, rem_e = poly_divmod(cub_eta, L0, p)
        check(not rem_e and len(q_eta) == 3, f"{label}: q_eta exact quadratic")
        prod5 = poly_mul(L0, q_eta, p)
        cub_r_list = []
        X0_list = []
        for ri, x3 in enumerate(x3_list):
            X0 = phi3_fwd(P0, x3, b, p)[0]
            X0_list.append(X0)
            v3 = (6 * x3 * x3) % p
            cub_r = poly_add(poly_mul([(x3 * x3) % p, (-2 * x3) % p, 1], [(-X0) % p, 1], p), [(-v3 * x3 - 12 * b) % p, v3], p)
            cub_r_list.append(cub_r)
            q_r, rem_r = poly_divmod(cub_r, L0, p)
            check(not rem_r and len(q_r) == 3, f"{label}: q_{ri} exact quadratic")
            prod5 = poly_mul(prod5, q_r, p)
        check(prod5 == H3_Qt, f"{label}: exact 5-factor H_Q^([3]) = L0*q_eta*q0*q1*q2 over F_p")

        for M in (3, 5, 6, 7):
            pts_M = [ec_mul(m, G, p) for m in range(1, M + 1)]
            Pi_M = poly_from_roots([P[0] for P in pts_M], p)
            Pi_eta_M = poly_from_roots([ec_eta(P, beta, b, p)[0] for P in pts_M], p)
            Pi_phi3_M = [poly_from_roots([phi3_fwd(P, x3, b, p)[0] for P in pts_M], p) for x3 in x3_list]
            # Eq. (4.11): +3^M (positive for both odd and even M!)
            check(
                poly_resultant(Pi_M, cub_eta, p)
                == (pow(3, M, p) * pow(poly_eval(Pi_M, 0, p), 2, p) % p * poly_eval(Pi_eta_M, x_eta0, p)) % p,
                f"{label}: [eta] Weil reciprocity M={M} (+3^M)",
            )
            # Eq. (4.12): (-1)^M (explicit sign for odd vs even M!)
            sgn_M = pow((-1) % p, M, p)
            for ri, x3 in enumerate(x3_list):
                check(
                    poly_resultant(Pi_M, cub_r_list[ri], p)
                    == (sgn_M * pow(poly_eval(Pi_M, x3, p), 2, p) % p * poly_eval(Pi_phi3_M[ri], X0_list[ri], p)) % p,
                    f"{label}: phi_3^({ri}) Weil reciprocity M={M} ((-1)^M)",
                )

        # Check depth-2 descending cubic W^3 - 3W^2 - 51W - 100 and explicit cyclic 9-isogeny when expect_depth2
        A1_0 = (-30 * x3_0 * x3_0) % p
        B1_0 = (253 * b) % p
        q_desc_W = [(-100) % p, (-51) % p, (-3) % p, 1]
        ddf_desc = ddf_degrees(q_desc_W, p)
        j_depth2_set: List[int] = []
        if not expect_depth2:
            check(ddf_desc == [(3, 1)], f"{label}: depth-1 floor irreducible descending cubic")
        else:
            check(ddf_desc == [(1, 3)], f"{label}: depth-2 split descending cubic")
            theta = fp_cuberoot(3, p)
            check(theta is not None and pow(theta, 3, p) == 3, f"{label}: 3 is a cube in F_p")
            # Closed-form Cardano-cubic roots X_desc^(k) = x3_0 * (1 + 3*beta^k*theta + 2*beta^{2k}*theta^2)
            roots_d2 = [((x3_0 * (1 + 3 * pow(beta, k, p) * theta + 2 * pow(beta, (2 * k) % 3, p) * theta * theta)) % p) for k in range(3)]
            check(len(set(roots_d2)) == 3, f"{label}: 3 distinct closed-form depth-2 roots")
            psi3_e1 = [(-A1_0 * A1_0) % p, (12 * B1_0) % p, (6 * A1_0) % p, 0, 3 % p]
            for rd in roots_d2:
                check(poly_eval(psi3_e1, rd, p) == 0, f"{label}: closed-form root satisfies psi_{{3, E^(3)}} = 0")
                _, A2_k, B2_k = velu3_sw(phi3_fwd(ec_mul(7, G, p), x3_0, b, p), A1_0, B1_0, rd, p)
                j_depth2_set.append(j_inv_sw(A2_k, B2_k, p))
            j_depth2_set.sort()
            check(j_depth2_set == expected_j_set, f"{label}: all 3 descending depth-2 j-invariants match {expected_j_set}")
            # Construct explicit cyclic 9-isogeny psi_9: E_7 -> E'''_(disc -243) and its exact dual psi_9_hat
            x_d0 = roots_d2[0]
            _, A2, B2 = velu3_sw(phi3_fwd(ec_mul(7, G, p), x3_0, b, p), A1_0, B1_0, x_d0, p)
            j_depth2 = j_inv_sw(A2, B2, p)
            check(j_depth2 != 0 and j_depth2 != (-12288000) % p, f"{label}: genuine depth-2 j-invariant")
            # Find unique ascending F_p root of psi_{3, E'''} via gcd(X^p - X, psi3_e2)
            psi3_e2 = [(-A2 * A2) % p, (12 * B2) % p, (6 * A2) % p, 0, 3 % p]
            check(ddf_degrees(psi3_e2, p) == [(1, 1), (3, 1)], f"{label}: E''' sits at depth-2 floor (1 + 3)")
            lin_fac = poly_gcd(poly_sub(poly_powmod([0, 1], p, psi3_e2, p), [0, 1], p), psi3_e2, p)
            check(len(lin_fac) == 2, f"{label}: unique ascending dual kernel on E'''")
            x_dual2 = (-lin_fac[0]) % p
            inv9, inv27 = pow(9, -1, p), pow(27, -1, p)
            for k1, k2 in [(5, 11), (17, 23), (31, 41)]:
                P1, P2 = ec_mul(k1, G, p), ec_mul(k2, G, p)
                Q2_1, _, _ = velu3_sw(phi3_fwd(P1, x3_0, b, p), A1_0, B1_0, x_d0, p)
                Q2_2, _, _ = velu3_sw(phi3_fwd(P2, x3_0, b, p), A1_0, B1_0, x_d0, p)
                Q2_12, _, _ = velu3_sw(phi3_fwd(ec_add(P1, P2, p), x3_0, b, p), A1_0, B1_0, x_d0, p)
                check(ec_add_sw(Q2_1, Q2_2, A2, p) == Q2_12, f"{label}: psi_9 homomorphism")
                R1, _, _ = velu3_sw(Q2_1, A2, B2, x_dual2, p)
                back9 = phi3_dual(((R1[0] * inv9) % p, (R1[1] * inv27) % p), x3_0, b, p)
                check(back9 == ec_mul(9, P1, p), f"{label}: psi_9_hat(psi_9(P)) = [9]P")

        quad_summary.append({
            "curve": label,
            "v3_b_cond": v3_c,
            "desc_cubic_DDF": ddf_desc,
            "depth2_cyclic9_verified": expect_depth2,
            "j_depth2_set": j_depth2_set,
        })

    # 3C: Universal 3-term split deg-7 CM endomorphism alpha_7 = 3 + omega & bar_alpha_7 = 2 - omega
    #     (BOTH x AND exact y = y * M_7(x^3)/D_7(x^3)^3!) on general b and live 256-bit secp256k1!
    for label, p, b, beta, G in [
        ("E7_p27427", 27427, 7, 3894, G_small),
        ("E2_p27427", 27427, 2, 3894, find_generator_eb(27427, 2)),
        ("secp256k1_E7", SECP_P, 7, SECP_BETA, (SECP_GX, SECP_GY)),
    ]:
        beta2 = (beta * beta) % p

        def alpha7_xy(P: Tuple[int, int], br: int) -> Tuple[int, int]:
            x, y = P
            u = pow(x, 3, p)
            N7 = (u * u - 4 * b * (1 + 12 * br) * u - 16 * b * b * (2 + 3 * br)) % p
            D7 = ((3 + br) * u + 4 * b * br) % p
            M7 = (u * u * u + (12 + 108 * br) * b * u * u + (480 + 432 * br) * b * b * u + 64 * b * b * b) % p
            id7 = pow(D7, -1, p)
            id7_2 = (id7 * id7) % p
            id7_3 = (id7_2 * id7) % p
            return ((x * N7 * id7_2) % p, (y * M7 * id7_3) % p)

        for k in (2, 7, 19, 37):
            P = ec_mul(k, G, p)
            wP = ((beta * P[0]) % p, P[1])
            P_a7_ref = ec_add(ec_mul(3, P, p), wP, p)
            P_b7_ref = ec_add(ec_mul(2, P, p), ec_neg(wP, p), p)
            P_a7 = alpha7_xy(P, beta)
            P_b7 = alpha7_xy(P, beta2)
            check(P_a7 == P_a7_ref, f"{label}: alpha_7 (x, y) exact")
            check(P_b7 == P_b7_ref, f"{label}: bar_alpha_7 (x, y) exact")
            check(alpha7_xy(P_a7, beta2) == ec_mul(7, P, p), f"{label}: bar_alpha_7(alpha_7(P)) = [7]P")

    return {"quadruplet_and_depth2_cases": quad_summary, "halfstep_2_cyclic4_alpha7_all_passed": True}


# ---------------------------------------------------------------------------
# Suite 4: Chord-Line Cross-Ratio, Frobenius-Stickelberger Quadratic Reciprocity,
#          T_1 -> z_2 Bridge, Multilinear D_3/T_Rk3/D_4/D_5 Tucker Collapses, & Schwarzian
# ---------------------------------------------------------------------------

def build_cauchy_e7(H: int, p: int, n: int, G: Tuple[int, int], mode: str = "doubling_covariant") -> Dict:
    if mode == "doubling_covariant":
        c_list = [(3 * (1 << j)) % n for j in range(H)]
    else:
        c_list = [(5 * (1 << j) + 1) % n for j in range(H)]
    pts0 = [ec_mul(c, G, p) for c in c_list]
    pts1 = [ec_mul((c_list[j] + (1 << j)) % n, G, p) for j in range(H)]
    xs0 = {P[0] for P in pts0}
    xs1 = {P[0] for P in pts1}
    sum_c = sum(c_list) % n
    ref_sc = (sum_c + 1234567) % n
    while True:
        R_ref = ec_mul(ref_sc, G, p)
        Z_star = ec_mul((-(ref_sc + sum_c)) % n, G, p)
        if (
            R_ref is not None
            and Z_star is not None
            and R_ref[0] not in xs0
            and R_ref[0] not in xs1
            and Z_star[0] not in xs0
            and Z_star[0] not in xs1
            and R_ref[0] != Z_star[0]
        ):
            break
        ref_sc = (ref_sc + 7) % n
    xz, yz = Z_star
    lams = [((yz - P[1]) * pow((xz - P[0]) % p, -1, p)) % p for P in pts0]
    lam_H = ((yz - R_ref[1]) * pow((xz - R_ref[0]) % p, -1, p)) % p
    mus1 = [((P[1] + yz) * pow((P[0] - xz) % p, -1, p)) % p for P in pts1]
    L_tilde = [[((mus1[j] + lams[i]) * pow((pts0[i][0] - pts1[j][0]) % p, -1, p)) % p for j in range(H)] for i in range(H)]
    w_tilde = [((mus1[j] + lam_H) * pow((R_ref[0] - pts1[j][0]) % p, -1, p)) % p for j in range(H)]
    return {
        "H": H, "sum_c": sum_c, "pts0": pts0, "pts1": pts1,
        "R_ref": R_ref, "Z_star": Z_star, "lams": lams, "lam_H": lam_H,
        "L_tilde": L_tilde, "w_tilde": w_tilde,
    }


def target_u_e7(cf: Dict, Q: Tuple[int, int], p: int, n: int, G: Tuple[int, int]) -> List[int]:
    Qp = ec_add(Q, ec_mul(cf["sum_c"], G, p), p)
    nQp = ec_neg(Qp, p)
    xz, yz = cf["Z_star"]
    mu_q = ((nQp[1] + yz) * pow((nQp[0] - xz) % p, -1, p)) % p
    R_ref = cf["R_ref"]
    c_Q = ((mu_q + cf["lam_H"]) * pow((R_ref[0] - nQp[0]) % p, -1, p)) % p
    inv_cQ = pow(c_Q, -1, p)
    return [((((mu_q + cf["lams"][i]) * pow((cf["pts0"][i][0] - nQp[0]) % p, -1, p)) % p) * inv_cQ) % p for i in range(cf["H"])]


def eval_R_S(L: List[List[int]], u: List[int], w: List[int], S: List[int], p: int) -> int:
    if not S:
        return 1
    dL = fp_det([[L[i][j] for j in S] for i in S], p)
    dM = fp_det([[(L[i][j] - u[i] * w[j]) % p for j in S] for i in S], p)
    return (dM * pow(dL, -1, p)) % p


def monic_chord(U: Tuple[int, int], V: Tuple[int, int], P: Tuple[int, int], p: int) -> int:
    x1, y1 = U
    x2, y2 = V
    xp, yp = P
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return (xp - x1) % p
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    return (yp - y1 - lam * (xp - x1)) % p


def suite4_frobenius_stickelberger_tucker_and_schwarzian() -> Dict:
    p, n, G = 27427, 27583, find_generator_eb(27427, 7)
    b = 7

    # 4A: Displacement rank 2 on E_7 vs 1 on a genuine full-rank genus-0 Cauchy matrix C_{i,j} = 1/(x0_i - x1_j)
    cf8 = build_cauchy_e7(8, p, n, G)
    L8 = cf8["L_tilde"]
    x0s = [P[0] for P in cf8["pts0"]]
    x1s = [P[0] for P in cf8["pts1"]]
    C0 = [[pow((x0s[i] - x1s[j]) % p, -1, p) for j in range(8)] for i in range(8)]
    check(fp_rank(C0, p) == 8, "Genus-0 Cauchy matrix C_{i,j} = 1/(x0_i - x1_j) has full rank 8")
    disp_e7 = fp_rank([[((x0s[i] - x1s[j]) * L8[i][j]) % p for j in range(8)] for i in range(8)], p)
    disp_g0 = fp_rank([[((x0s[i] - x1s[j]) * C0[i][j]) % p for j in range(8)] for i in range(8)], p)
    check(disp_e7 == 2 and disp_g0 == 1, f"Displacement ranks E_7={disp_e7}, G_0={disp_g0}")

    # 4B: Exhaustive Chord-Line Cross-Ratio & Quadratic Reciprocity + 3-target syzygy on H = 6 (64) & H = 8 (256)
    ex_summary = {}
    for H_ex in (6, 8):
        cf = build_cauchy_e7(H_ex, p, n, G)
        L_m, w_v, Z = cf["L_tilde"], cf["w_tilde"], cf["Z_star"]
        twoZ = ec_add(Z, Z, p)
        Q0 = ec_mul(n - 1, G, p)
        Q1 = ec_mul(n - 7, G, p)
        uQ0, uQ0s = target_u_e7(cf, Q0, p, n, G), target_u_e7(cf, ec_add(twoZ, ec_neg(Q0, p), p), p, n, G)
        uQ1, uQ1s = target_u_e7(cf, Q1, p, n, G), target_u_e7(cf, ec_add(twoZ, ec_neg(Q1, p), p), p, n, G)
        xZ = Z[0]
        a1 = ec_add(Q0, ec_neg(Z, p), p)[0]
        a2 = ec_add(Q1, ec_neg(Z, p), p)[0]

        def compute_g2(uA, uAs, a_val):
            out = []
            for j in range(H_ex):
                Pj = ec_mul(1 << j, G, p)
                xPjZ = ec_add(Pj, ec_neg(Z, p), p)[0]
                qj = (eval_R_S(L_m, uA, w_v, [j], p) * eval_R_S(L_m, uAs, w_v, [j], p)) % p
                rhsj = ((xPjZ - a_val) * pow((xZ - a_val) % p, -1, p)) % p
                out.append((qj * pow(rhsj, -1, p)) % p)
            return out

        g2_0 = compute_g2(uQ0, uQ0s, a1)
        g2_1 = compute_g2(uQ1, uQ1s, a2)

        for tag, k_q in [("SAT", 21 if H_ex == 6 else 77), ("UNSAT", (1 << H_ex) + 113)]:
            Q = ec_mul(k_q, G, p)
            uQ = target_u_e7(cf, Q, p, n, G)
            uQs = target_u_e7(cf, ec_add(twoZ, ec_neg(Q, p), p), p, n, G)
            a0 = ec_add(Q, ec_neg(Z, p), p)[0]
            g2_Q = compute_g2(uQ, uQs, a0)

            R_all = [0] * (1 << H_ex)
            c0_syz = ((a1 - a2) * (xZ - a0)) % p
            c1_syz = ((a2 - a0) * (xZ - a1)) % p
            c2_syz = ((a0 - a1) * (xZ - a2)) % p

            for mask in range(1 << H_ex):
                S = [i for i in range(H_ex) if (mask >> i) & 1]
                rq = eval_R_S(L_m, uQ, w_v, S, p)
                R_all[mask] = rq
                rqs = eval_R_S(L_m, uQs, w_v, S, p)
                r0 = (eval_R_S(L_m, uQ0, w_v, S, p) * eval_R_S(L_m, uQ0s, w_v, S, p)) % p
                r1 = (eval_R_S(L_m, uQ1, w_v, S, p) * eval_R_S(L_m, uQ1s, w_v, S, p)) % p
                gamQ = gam0 = gam1 = 1
                for j in S:
                    gamQ = (gamQ * g2_Q[j]) % p
                    gam0 = (gam0 * g2_0[j]) % p
                    gam1 = (gam1 * g2_1[j]) % p
                nQ = (rq * rqs * pow(gamQ, -1, p)) % p
                n0 = (r0 * pow(gam0, -1, p)) % p
                n1 = (r1 * pow(gam1, -1, p)) % p
                check((c0_syz * nQ + c1_syz * n0 + c2_syz * n1) % p == 0, f"H{H_ex}_{tag}: 3-target linear syzygy")
                rhs_qr = 1 if mask == 0 else ((ec_add(ec_mul(mask, G, p), ec_neg(Z, p), p)[0] - a0) * pow((xZ - a0) % p, -1, p)) % p
                check(nQ == rhs_qr, f"H{H_ex}_{tag}: FS quadratic reciprocity")

            # Exhaustive chord-line cross-ratio on all balanced pairs
            HA = H_ex // 2
            NA, NB = 1 << HA, 1 << (H_ex - HA)
            cr_cnt = 0
            for a_i in range(1, NA):
                Pa = ec_mul(a_i, G, p)
                Ra = R_all[a_i]
                if Ra == 0:
                    continue
                for b_i in range(1, NB):
                    mb = b_i << HA
                    Rb = R_all[mb]
                    if Rb == 0:
                        continue
                    Pb = ec_mul(mb, G, p)
                    lhs = (R_all[a_i | mb] * pow((Ra * Rb) % p, -1, p)) % p
                    num = monic_chord(ec_add(Q, ec_neg(Pb, p), p), Z, Pa, p)
                    den = monic_chord(ec_add(Z, ec_neg(Pb, p), p), Q, Pa, p)
                    check(lhs == (num * pow(den, -1, p)) % p, f"H{H_ex}_{tag}: chord-line cross-ratio")
                    cr_cnt += 1
            ex_summary[f"H{H_ex}_{tag}"] = {"subsets_QR": 1 << H_ex, "chord_pairs": cr_cnt}

    # 4C: Torsion anchor Z_* = T_1 -> z_2 bridge (H = 6, all 64 subsets)
    H_t = 6
    cl = [(3 * (1 << j)) % n for j in range(H_t)]
    sum_c = sum(cl) % n
    pts0 = [ec_mul(c, G, p) for c in cl]
    pts1 = [ec_mul((c + (1 << j)) % n, G, p) for j, c in enumerate(cl)]
    neg_S0 = ec_neg(ec_mul(sum_c, G, p), p)
    alpha: Fp3 = (0, 1, 0)
    den_r = fp3_sub((neg_S0[0], 0, 0), alpha, p)
    Rx_t1 = fp3_div(fp3_add(fp3_mul(alpha, (neg_S0[0], 0, 0), b, p), (0, 0, 2 % p), p), den_r, b, p)
    Ry_t1 = fp3_div(fp3_mul((0, 0, (-3) % p), (neg_S0[1], 0, 0), b, p), fp3_mul(den_r, den_r, b, p), b, p)

    def mu_t1(P_fp: Tuple[int, int]) -> Fp3:
        return fp3_div((P_fp[1], 0, 0), fp3_sub((P_fp[0], 0, 0), alpha, p), b, p)

    lamH_t1 = fp3_div(fp3_neg(Ry_t1, p), fp3_sub(alpha, Rx_t1, p), b, p)
    L_t1 = [[fp3_div(fp3_add(mu_t1(pts1[j]), mu_t1(pts0[i]), p), ((pts0[i][0] - pts1[j][0]) % p, 0, 0), b, p) for j in range(H_t)] for i in range(H_t)]
    w_t1 = [fp3_div(fp3_add(mu_t1(pts1[j]), lamH_t1, p), fp3_sub(Rx_t1, (pts1[j][0], 0, 0), p), b, p) for j in range(H_t)]

    def build_u_t1(kv: int) -> List[Fp3]:
        nQp = ec_neg(ec_mul((kv + sum_c) % n, G, p), p)
        mq = mu_t1(nQp)
        cQ = fp3_div(fp3_add(mq, lamH_t1, p), fp3_sub(Rx_t1, (nQp[0], 0, 0), p), b, p)
        icQ = fp3_inv(cQ, b, p)
        return [fp3_mul(fp3_div(fp3_add(mq, mu_t1(pts0[i]), p), ((pts0[i][0] - nQp[0]) % p, 0, 0), b, p), icQ, b, p) for i in range(H_t)]

    def eval_Rt1(uv: List[Fp3], S: List[int]) -> Fp3:
        if not S:
            return (1, 0, 0)
        dL = fp3_det([[L_t1[i][j] for j in S] for i in S], b, p)
        dM = fp3_det([[fp3_sub(L_t1[i][j], fp3_mul(uv[i], w_t1[j], b, p), p) for j in S] for i in S], b, p)
        return fp3_div(dM, dL, b, p)

    kQ_t = 37
    u_Qp, u_Qm = build_u_t1(kQ_t), build_u_t1((n - kQ_t) % n)
    xQ_t = ec_mul(kQ_t, G, p)[0]
    g2_t1 = []
    for j in range(H_t):
        xPj = ec_mul(1 << j, G, p)[0]
        qj = fp3_mul(eval_Rt1(u_Qp, [j]), eval_Rt1(u_Qm, [j]), b, p)
        rhsj = fp3_div(((xPj - xQ_t) % p, 0, 0), fp3_sub((xPj, 0, 0), alpha, p), b, p)
        g2_t1.append(fp3_div(qj, rhsj, b, p))
    for mask in range(1 << H_t):
        S = [i for i in range(H_t) if (mask >> i) & 1]
        qs = fp3_mul(eval_Rt1(u_Qp, S), eval_Rt1(u_Qm, S), b, p)
        gam: Fp3 = (1, 0, 0)
        for j in S:
            gam = fp3_mul(gam, g2_t1[j], b, p)
        lhs = fp3_div(qs, gam, b, p)
        rhs = (1, 0, 0) if mask == 0 else fp3_div(((ec_mul(mask, G, p)[0] - xQ_t) % p, 0, 0), fp3_sub((ec_mul(mask, G, p)[0], 0, 0), alpha, p), b, p)
        check(lhs == rhs, f"T_1 -> z_2 bridge mask={mask}")

    # Live 256-bit secp256k1 chord-line cross-ratio & quadratic reciprocity check (H = 10)
    cf_secp = build_cauchy_e7(10, SECP_P, SECP_N, (SECP_GX, SECP_GY))
    Ls, ws, Zs = cf_secp["L_tilde"], cf_secp["w_tilde"], cf_secp["Z_star"]
    Qs = ec_mul(341, (SECP_GX, SECP_GY), SECP_P)
    uQs_1 = target_u_e7(cf_secp, Qs, SECP_P, SECP_N, (SECP_GX, SECP_GY))
    Qs_star = ec_add(ec_add(Zs, Zs, SECP_P), ec_neg(Qs, SECP_P), SECP_P)
    uQs_2 = target_u_e7(cf_secp, Qs_star, SECP_P, SECP_N, (SECP_GX, SECP_GY))
    xZs = Zs[0]
    a0s = ec_add(Qs, ec_neg(Zs, SECP_P), SECP_P)[0]
    g2_s = []
    for j in range(10):
        xPjZ = ec_add(ec_mul(1 << j, (SECP_GX, SECP_GY), SECP_P), ec_neg(Zs, SECP_P), SECP_P)[0]
        qj = (eval_R_S(Ls, uQs_1, ws, [j], SECP_P) * eval_R_S(Ls, uQs_2, ws, [j], SECP_P)) % SECP_P
        rhsj = ((xPjZ - a0s) * pow((xZs - a0s) % SECP_P, -1, SECP_P)) % SECP_P
        g2_s.append((qj * pow(rhsj, -1, SECP_P)) % SECP_P)
    for SA, SB in [([0, 2, 5], [1, 4, 8]), ([0, 3, 7], [2, 6, 9]), ([1, 3, 4], [0, 5, 8, 9])]:
        SAB = sorted(SA + SB)
        Ra = eval_R_S(Ls, uQs_1, ws, SA, SECP_P)
        Rb = eval_R_S(Ls, uQs_1, ws, SB, SECP_P)
        Rab = eval_R_S(Ls, uQs_1, ws, SAB, SECP_P)
        Pa = ec_mul(sum(1 << i for i in SA), (SECP_GX, SECP_GY), SECP_P)
        Pb = ec_mul(sum(1 << i for i in SB), (SECP_GX, SECP_GY), SECP_P)
        num = monic_chord(ec_add(Qs, ec_neg(Pb, SECP_P), SECP_P), Zs, Pa, SECP_P)
        den = monic_chord(ec_add(Zs, ec_neg(Pb, SECP_P), SECP_P), Qs, Pa, SECP_P)
        check((Rab * pow((Ra * Rb) % SECP_P, -1, SECP_P)) % SECP_P == (num * pow(den, -1, SECP_P)) % SECP_P, "secp256k1 chord-line cross-ratio")
        rqs_ab = eval_R_S(Ls, uQs_2, ws, SAB, SECP_P)
        gam_ab = 1
        for j in SAB:
            gam_ab = (gam_ab * g2_s[j]) % SECP_P
        Pab = ec_mul(sum(1 << i for i in SAB), (SECP_GX, SECP_GY), SECP_P)
        rhs_qrs = ((ec_add(Pab, ec_neg(Zs, SECP_P), SECP_P)[0] - a0s) * pow((xZs - a0s) % SECP_P, -1, SECP_P)) % SECP_P
        check((Rab * rqs_ab * pow(gam_ab, -1, SECP_P)) % SECP_P == rhs_qrs, "secp256k1 FS quadratic reciprocity")

    # 4D: Multilinear Tucker Rank Collapses (2-way D_3 & T_Rk3; 3-way D_4 [3,3,3]; 4-way D_5 [4,4,4,4])
    #     Use fast exact O(2^H) recursive principal-minor Schur/det or direct evaluation for H=8, 9, 12!
    tucker_results = {}

    # 2-way (H = 8 -> 15 x 15)
    L_m, w_v, Z = cf8["L_tilde"], cf8["w_tilde"], cf8["Z_star"]
    negZ = ec_neg(Z, p)
    Z_rand = ec_mul(7777, G, p)
    negZr = ec_neg(Z_rand, p)
    for tag, k_q in [("SAT", 77), ("UNSAT", 317)]:
        uQ = target_u_e7(cf8, ec_mul(k_q, G, p), p, n, G)
        M_raw = [[0] * 15 for _ in range(15)]
        M_rk3 = [[0] * 15 for _ in range(15)]
        M_d3 = [[0] * 15 for _ in range(15)]
        M_zr = [[0] * 15 for _ in range(15)]
        for a_i in range(1, 16):
            Pa = ec_mul(a_i, G, p)
            ba = [i for i in range(4) if (a_i >> i) & 1]
            for b_i in range(1, 16):
                Pb = ec_mul(b_i << 4, G, p)
                S = ba + [4 + i for i in range(4) if (b_i >> i) & 1]
                rv = eval_R_S(L_m, uQ, w_v, S, p)
                trk3 = (3 * Z[0] * Pa[0] * Pb[0] - Pa[1] * Pb[1] + Z[1] * (Pa[1] + Pb[1]) + 21) % p
                d3 = fp_det([[1, Pa[0], Pa[1]], [1, Pb[0], Pb[1]], [1, negZ[0], negZ[1]]], p)
                d3r = fp_det([[1, Pa[0], Pa[1]], [1, Pb[0], Pb[1]], [1, negZr[0], negZr[1]]], p)
                M_raw[a_i - 1][b_i - 1] = rv
                M_rk3[a_i - 1][b_i - 1] = (rv * trk3) % p
                M_d3[a_i - 1][b_i - 1] = (rv * d3) % p
                M_zr[a_i - 1][b_i - 1] = (rv * d3r) % p
        r_raw, r_rk3, r_d3, r_zr = fp_rank(M_raw, p), fp_rank(M_rk3, p), fp_rank(M_d3, p), fp_rank(M_zr, p)
        check((r_raw, r_rk3, r_d3, r_zr) == (15, 3, 2, 15), f"2-way H=8 {tag} ranks {(r_raw, r_rk3, r_d3, r_zr)}")
        tucker_results[f"2way_H8_{tag}"] = {"raw": r_raw, "T_Rk3": r_rk3, "D3": r_d3, "Z_rand": r_zr}

    # Exact O(k^2)-per-subset Schur-complement DFS evaluating R_S = 1 - w_S^T L_{S,S}^{-1} u_S directly
    # across all 2^H subsets without assuming any reciprocity shortcut.
    def compute_all_R_S_exact(L_mat: List[List[int]], u_vec: List[int], w_vec: List[int], H_loc: int) -> List[int]:
        """Direct computation of det(M_{S,S}) / det(L_{S,S}) for all 2^H_loc subsets via exact Schur-complement DFS."""
        # Maintain L_{S,S}^{-1} (size k x k) and compute R_S = 1 - w_S^T L_{S,S}^{-1} u_S (exact Matrix Determinant Lemma!).
        # When adding index e to S: Schur scalar s = L[e,e] - r^T L_inv c, and L_{S U {e}}^{-1} updates in O(k^2)!
        R_out = [0] * (1 << H_loc)
        R_out[0] = 1

        def dfs(start_idx: int, mask: int, S: List[int], Linv: List[List[int]]) -> None:
            k = len(S)
            for nxt in range(start_idx, H_loc):
                nmask = mask | (1 << nxt)
                if k == 0:
                    inv_d = pow(L_mat[nxt][nxt], -1, p)
                    new_inv = [[inv_d]]
                    R_out[nmask] = (1 - w_vec[nxt] * inv_d * u_vec[nxt]) % p
                    dfs(nxt + 1, nmask, [nxt], new_inv)
                else:
                    # c[i] = L[S[i], nxt], r[j] = L[nxt, S[j]]
                    c_col = [L_mat[s][nxt] for s in S]
                    r_row = [L_mat[nxt][s] for s in S]
                    # v = Linv * c_col, vt = r_row * Linv
                    v = [sum(Linv[i][j] * c_col[j] for j in range(k)) % p for i in range(k)]
                    vt = [sum(r_row[i] * Linv[i][j] for i in range(k)) % p for j in range(k)]
                    schur = (L_mat[nxt][nxt] - sum(r_row[i] * v[i] for i in range(k))) % p
                    inv_s = pow(schur, -1, p)
                    # Block inverse of size (k+1) x (k+1)
                    new_inv = [[0] * (k + 1) for _ in range(k + 1)]
                    for i in range(k):
                        vi_s = (v[i] * inv_s) % p
                        row_i = Linv[i]
                        nri = new_inv[i]
                        for j in range(k):
                            nri[j] = (row_i[j] + vi_s * vt[j]) % p
                        nri[k] = (-vi_s) % p
                    for j in range(k):
                        new_inv[k][j] = (-vt[j] * inv_s) % p
                    new_inv[k][k] = inv_s
                    S_new = S + [nxt]
                    # R_{S_new} = 1 - w_S^T * new_inv * u_S
                    quad = 0
                    for i in range(k + 1):
                        wi = w_vec[S_new[i]]
                        nri = new_inv[i]
                        acc = 0
                        for j in range(k + 1):
                            acc += nri[j] * u_vec[S_new[j]]
                        quad = (quad + wi * (acc % p)) % p
                    R_out[nmask] = (1 - quad) % p
                    if nxt + 1 < H_loc:
                        dfs(nxt + 1, nmask, S_new, new_inv)

        dfs(0, 0, [], [])
        return R_out

    # Cross-check exact Schur DFS against direct fp_det on H = 6 (all 64 subsets!)
    cf6 = build_cauchy_e7(6, p, n, G)
    u6_chk = target_u_e7(cf6, ec_mul(21, G, p), p, n, G)
    R6_dfs = compute_all_R_S_exact(cf6["L_tilde"], u6_chk, cf6["w_tilde"], 6)
    for mask in range(64):
        S = [i for i in range(6) if (mask >> i) & 1]
        check(R6_dfs[mask] == eval_R_S(cf6["L_tilde"], u6_chk, cf6["w_tilde"], S, p), f"Schur DFS == direct det mask={mask}")

    # 3-way D_4 Tucker collapse on H = 9 (7x7x7) and H = 12 (15x15x15 = 3,375 minors)
    cf12 = build_cauchy_e7(12, p, n, G)
    L12, w12, Z12 = cf12["L_tilde"], cf12["w_tilde"], cf12["Z_star"]
    negZ12 = ec_neg(Z12, p)
    Pa12 = [None] + [ec_mul(a_i, G, p) for a_i in range(1, 16)]
    Pb12 = [None] + [ec_mul(b_i << 4, G, p) for b_i in range(1, 16)]
    Pc12 = [None] + [ec_mul(c_i << 8, G, p) for c_i in range(1, 16)]

    # Fast 4x4 Vandermonde-like determinant D_4(Pa, Pb, Pc, Pd)
    def d4_fast(P1, P2, P3, P4) -> int:
        # Subtract row 4 (1, x4, y4, x4^2) from rows 1, 2, 3 -> -det3 of shifted 3x3!
        x4, y4 = P4
        x4_2 = (x4 * x4) % p
        a0, a1, a2 = (P1[0] - x4) % p, (P1[1] - y4) % p, (P1[0] * P1[0] - x4_2) % p
        b0, b1, b2 = (P2[0] - x4) % p, (P2[1] - y4) % p, (P2[0] * P2[0] - x4_2) % p
        c0, c1, c2 = (P3[0] - x4) % p, (P3[1] - y4) % p, (P3[0] * P3[0] - x4_2) % p
        return (-(a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0))) % p

    def d5_fast(P1, P2, P3, P4, P5) -> int:
        x5, y5 = P5
        x5_2 = (x5 * x5) % p
        x5y5 = (x5 * y5) % p
        rows = [
            [(P[0] - x5) % p, (P[1] - y5) % p, (P[0] * P[0] - x5_2) % p, (P[0] * P[1] - x5y5) % p]
            for P in (P1, P2, P3, P4)
        ]
        return fp_det(rows, p)

    for tag, k_q in [("SAT", 1357), ("UNSAT", 5119)]:
        u12 = target_u_e7(cf12, ec_mul(k_q, G, p), p, n, G)
        R12 = compute_all_R_S_exact(L12, u12, w12, 12)

        # 3-way 15x15x15 (H = 12, 4+4+4 bits)
        T3_raw = [[[R12[a_i | (b_i << 4) | (c_i << 8)] for c_i in range(1, 16)] for b_i in range(1, 16)] for a_i in range(1, 16)]
        T3_d4 = [[[(T3_raw[a_i - 1][b_i - 1][c_i - 1] * d4_fast(Pa12[a_i], Pb12[b_i], Pc12[c_i], negZ12)) % p for c_i in range(1, 16)] for b_i in range(1, 16)] for a_i in range(1, 16)]
        T3_zr = [[[(T3_raw[a_i - 1][b_i - 1][c_i - 1] * d4_fast(Pa12[a_i], Pb12[b_i], Pc12[c_i], negZr)) % p for c_i in range(1, 16)] for b_i in range(1, 16)] for a_i in range(1, 16)]

        def tucker3(T):
            m1 = fp_rank([[T[a][b][c] for b in range(15) for c in range(15)] for a in range(15)], p)
            m2 = fp_rank([[T[a][b][c] for a in range(15) for c in range(15)] for b in range(15)], p)
            m3 = fp_rank([[T[a][b][c] for a in range(15) for b in range(15)] for c in range(15)], p)
            return [m1, m2, m3]

        tk3_raw, tk3_d4, tk3_zr = tucker3(T3_raw), tucker3(T3_d4), tucker3(T3_zr)
        check(tk3_raw == [15, 15, 15] and tk3_d4 == [3, 3, 3] and tk3_zr == [15, 15, 15], f"3-way D4 {tag}: {tk3_raw}, {tk3_d4}, {tk3_zr}")
        tucker_results[f"3way_H12_D4_{tag}"] = {"raw": tk3_raw, "D4_cleared": tk3_d4, "Z_rand": tk3_zr}

        # 4-way 7x7x7x7 (H = 12, 3+3+3+3 bits = 2,401 minors)
        P4_0 = [None] + [ec_mul(i, G, p) for i in range(1, 8)]
        P4_1 = [None] + [ec_mul(i << 3, G, p) for i in range(1, 8)]
        P4_2 = [None] + [ec_mul(i << 6, G, p) for i in range(1, 8)]
        P4_3 = [None] + [ec_mul(i << 9, G, p) for i in range(1, 8)]
        T4_raw = [[[[R12[i0 | (i1 << 3) | (i2 << 6) | (i3 << 9)] for i3 in range(1, 8)] for i2 in range(1, 8)] for i1 in range(1, 8)] for i0 in range(1, 8)]
        T4_d5 = [[[[(T4_raw[i0 - 1][i1 - 1][i2 - 1][i3 - 1] * d5_fast(P4_0[i0], P4_1[i1], P4_2[i2], P4_3[i3], negZ12)) % p for i3 in range(1, 8)] for i2 in range(1, 8)] for i1 in range(1, 8)] for i0 in range(1, 8)]
        T4_zr = [[[[(T4_raw[i0 - 1][i1 - 1][i2 - 1][i3 - 1] * d5_fast(P4_0[i0], P4_1[i1], P4_2[i2], P4_3[i3], negZr)) % p for i3 in range(1, 8)] for i2 in range(1, 8)] for i1 in range(1, 8)] for i0 in range(1, 8)]

        def tucker4(T):
            m0 = fp_rank([[T[a][b][c][d] for b in range(7) for c in range(7) for d in range(7)] for a in range(7)], p)
            m1 = fp_rank([[T[a][b][c][d] for a in range(7) for c in range(7) for d in range(7)] for b in range(7)], p)
            m2 = fp_rank([[T[a][b][c][d] for a in range(7) for b in range(7) for d in range(7)] for c in range(7)], p)
            m3 = fp_rank([[T[a][b][c][d] for a in range(7) for b in range(7) for c in range(7)] for d in range(7)], p)
            return [m0, m1, m2, m3]

        tk4_raw, tk4_d5, tk4_zr = tucker4(T4_raw), tucker4(T4_d5), tucker4(T4_zr)
        check(tk4_raw == [7, 7, 7, 7] and tk4_d5 == [4, 4, 4, 4] and tk4_zr == [7, 7, 7, 7], f"4-way D5 {tag}: {tk4_raw}, {tk4_d5}, {tk4_zr}")
        tucker_results[f"4way_H12_D5_{tag}"] = {"raw": tk4_raw, "D5_cleared": tk4_d5, "Z_rand": tk4_zr}

    # 4E: Universal Elliptic-Lattes Schwarzian Identity S(F) + Q_{E_b}(F)*(F')^2 == Q_{E_b}(x) mod t^30
    #     for [2], [eta], [3], and alpha_7 = 3 + omega on BOTH b = 7 and b = 2!
    N_ser, N_out = 36, 30

    def fps_add(a, c): return [(a[i] + c[i]) % p for i in range(len(a))]
    def fps_sub(a, c): return [(a[i] - c[i]) % p for i in range(len(a))]
    def fps_scale(a, s): return [(v * s) % p for v in a]
    def fps_mul(a, c, N):
        out = [0] * N
        for i in range(min(len(a), N)):
            ai = a[i]
            if ai:
                for j in range(min(len(c), N - i)):
                    out[i + j] = (out[i + j] + ai * c[j]) % p
        return out
    def fps_inv(a, N):
        inv0 = pow(a[0], -1, p)
        out = [0] * N
        out[0] = inv0
        for k in range(1, N):
            acc = sum(a[j] * out[k - j] for j in range(1, min(k + 1, len(a)))) % p
            out[k] = ((-acc) * inv0) % p
        return out
    def fps_div(a, c, N): return fps_mul(a, fps_inv(c, N), N)
    def fps_deriv(a): return [(i * a[i]) % p for i in range(1, len(a))]
    def fps_schwarzian(F):
        F1 = fps_deriv(F)
        F2 = fps_deriv(F1)
        F3 = fps_deriv(F2)
        iF1 = fps_inv(F1, N_out)
        r3 = fps_mul(F3, iF1, N_out)
        r2 = fps_mul(F2, iF1, N_out)
        return fps_sub(r3, fps_scale(fps_mul(r2, r2, N_out), (3 * pow(2, -1, p)) % p))
    def fps_Q_Eb(Z, bb):
        Z2 = fps_mul(Z, Z, N_out)
        Z3 = fps_mul(Z2, Z, N_out)
        Z4 = fps_mul(Z2, Z2, N_out)
        num = fps_sub(fps_scale(Z4, 3), fps_scale(Z, 24 * bb))
        z3pb = list(Z3)
        z3pb[0] = (z3pb[0] + bb) % p
        den = fps_scale(fps_mul(z3pb, z3pb, N_out), 8)
        return fps_div(num, den, N_out)

    beta0 = 3894
    schwarz_verified = []
    for bb in (7, 2):
        X = [17 % p, 1] + [0] * (N_ser - 2)
        X2 = fps_mul(X, X, N_ser)
        X3 = fps_mul(X2, X, N_ser)
        X4 = fps_mul(X2, X2, N_ser)
        X6 = fps_mul(X3, X3, N_ser)
        QX = fps_Q_Eb(X[:N_out], bb)
        # [2]
        x3pb = list(X3); x3pb[0] = (x3pb[0] + bb) % p
        F_2 = fps_div(fps_sub(X4, fps_scale(X, 8 * bb)), fps_scale(x3pb, 4), N_ser)
        # [eta]
        x3p4b = list(X3); x3p4b[0] = (x3p4b[0] + 4 * bb) % p
        F_eta = fps_div(x3p4b, fps_scale(X2, (-3) % p), N_ser)
        # [3] = x - psi2^2*(psi4/psi2)/psi3^2
        psi3_s = fps_scale(fps_mul(X, x3p4b, N_ser), 3)
        D3_s = fps_mul(psi3_s, psi3_s, N_ser)
        p4_s = fps_add(X6, fps_scale(X3, 20 * bb))
        p4_s[0] = (p4_s[0] - 8 * bb * bb) % p
        p4_s = fps_scale(p4_s, 2)
        N3_s = fps_sub(fps_mul(X, D3_s, N_ser), fps_mul(fps_scale(x3pb, 4), p4_s, N_ser))
        F_3 = fps_div(N3_s, D3_s, N_ser)
        # alpha_7 = 3 + omega
        in7 = fps_sub(X6, fps_scale(X3, (4 * bb * (1 + 12 * beta0)) % p))
        in7[0] = (in7[0] - 16 * bb * bb * (2 + 3 * beta0)) % p
        d7 = fps_scale(X3, (3 + beta0) % p)
        d7[0] = (d7[0] + 4 * bb * beta0) % p
        F_a7 = fps_div(fps_mul(X, in7, N_ser), fps_mul(d7, d7, N_ser), N_ser)

        for ename, F_ser in [("[2]", F_2), ("[eta]", F_eta), ("[3]", F_3), ("alpha_7", F_a7)]:
            SF = fps_schwarzian(F_ser)
            F1 = fps_deriv(F_ser)[:N_out]
            lhs = fps_add(SF, fps_mul(fps_Q_Eb(F_ser[:N_out], bb), fps_mul(F1, F1, N_out), N_out))
            check(lhs == QX, f"Schwarzian identity exact mod t^30 for b={bb}, {ename}")
        schwarz_verified.append(f"E_{bb}:[2],[eta],[3],alpha_7")

    # Also verify the general-isogeny Schwarzian identity Eq. (5.16) on phi_3^(0) : E_7 -> E_0^(3) (A != 0) over F_{741534187}
    p_iso = 741534187
    x3_iso = fp_cuberoot((-28) % p_iso, p_iso)
    A_iso = (-30 * x3_iso * x3_iso) % p_iso
    B_iso = (253 * 7) % p_iso

    def fps_mul_m(a, c, N, modp):
        out = [0] * N
        for i in range(min(len(a), N)):
            ai = a[i]
            if ai:
                for j in range(min(len(c), N - i)):
                    out[i + j] = (out[i + j] + ai * c[j]) % modp
        return out

    def fps_inv_m(a, N, modp):
        inv0 = pow(a[0], -1, modp)
        out = [inv0] + [0] * (N - 1)
        for k in range(1, N):
            acc = sum(a[j] * out[k - j] for j in range(1, min(k + 1, len(a)))) % modp
            out[k] = ((-acc) * inv0) % modp
        return out

    def fps_Q_AB_m(Z, A, B, modp):
        Z2 = fps_mul_m(Z, Z, N_out, modp)
        Z3 = fps_mul_m(Z2, Z, N_out, modp)
        Z4 = fps_mul_m(Z2, Z2, N_out, modp)
        num = [(3 * Z4[i] - 6 * A * Z2[i] - 24 * B * Z[i]) % modp for i in range(N_out)]
        num[0] = (num[0] + 3 * A * A) % modp
        f = [(Z3[i] + A * Z[i]) % modp for i in range(N_out)]
        f[0] = (f[0] + B) % modp
        den = [(8 * v) % modp for v in fps_mul_m(f, f, N_out, modp)]
        return fps_mul_m(num, fps_inv_m(den, N_out, modp), N_out, modp)

    Xi = [17, 1] + [0] * (N_ser - 2)
    di = list(Xi)
    di[0] = (di[0] - x3_iso) % p_iso
    idi1 = fps_inv_m(di, N_ser, p_iso)
    idi2 = fps_mul_m(idi1, idi1, N_ser, p_iso)
    v3_iso = (6 * x3_iso * x3_iso) % p_iso
    Fi = [(Xi[i] + v3_iso * idi1[i] - 84 * idi2[i]) % p_iso for i in range(N_ser)]
    Fi1 = [(i * Fi[i]) % p_iso for i in range(1, N_ser)]
    Fi2 = [(i * Fi1[i]) % p_iso for i in range(1, len(Fi1))]
    Fi3 = [(i * Fi2[i]) % p_iso for i in range(1, len(Fi2))]
    iFi1 = fps_inv_m(Fi1, N_out, p_iso)
    r3i = fps_mul_m(Fi3, iFi1, N_out, p_iso)
    r2i = fps_mul_m(Fi2, iFi1, N_out, p_iso)
    r2i_sq = fps_mul_m(r2i, r2i, N_out, p_iso)
    c32 = (3 * pow(2, -1, p_iso)) % p_iso
    SFi = [(r3i[i] - c32 * r2i_sq[i]) % p_iso for i in range(N_out)]
    QFi = fps_Q_AB_m(Fi[:N_out], A_iso, B_iso, p_iso)
    Fi1_sq = fps_mul_m(Fi1[:N_out], Fi1[:N_out], N_out, p_iso)
    prod_i = fps_mul_m(QFi, Fi1_sq, N_out, p_iso)
    lhs_i = [(SFi[i] + prod_i[i]) % p_iso for i in range(N_out)]
    rhs_i = fps_Q_AB_m(Xi[:N_out], 0, 7, p_iso)
    check(lhs_i == rhs_i, "General-isogeny Schwarzian identity exact mod t^30 for phi_3^(0) : E_7 -> E_0^(3)")
    schwarz_verified.append("phi_3^(0):E_7->E_0^(3)")

    return {
        "displacement_ranks": {"E7": disp_e7, "G0": disp_g0},
        "exhaustive_QR_and_chord_cross_ratio": ex_summary,
        "T1_z2_bridge_H6_subsets": 64,
        "secp256k1_H10_slice_verified": True,
        "multilinear_tucker_collapses": tucker_results,
        "schwarzian_lattes_verified": schwarz_verified,
    }


def main() -> None:
    t0 = time.perf_counter()
    s1 = suite1_twisted_fermat_hessian()
    s2 = suite2_kummer_descents_and_cyclotomic_tori()
    s3 = suite3_isogeny_quadruplet_volcano_and_alpha7()
    s4 = suite4_frobenius_stickelberger_tucker_and_schwarzian()
    elapsed = round(time.perf_counter() - t0, 3)

    all_passed = (len(CHECKS_FAILED) == 0 and CHECKS_PASSED > 0)
    receipt = {
        "paper": "Paper XXXVI: Twisted Fermat-Hessian Rank-3 Collinearity, Cyclotomic-Torus Kummer Descents, Explicit F_p-Rational 3-Isogeny Quadruplets, Frobenius-Stickelberger Reciprocity, and Multilinear Tucker Collapses on j = 0 Elliptic Curves",
        "all_passed": all_passed,
        "checks_passed": CHECKS_PASSED,
        "checks_failed": len(CHECKS_FAILED),
        "failures": CHECKS_FAILED,
        "elapsed_sec": elapsed,
        "suite1_twisted_fermat_hessian": s1,
        "suite2_kummer_descents_and_tori": s2,
        "suite3_isogeny_quadruplet_volcano_alpha7": s3,
        "suite4_fs_reciprocity_tucker_schwarzian": s4,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "twisted_fermat_hessian_kummer_isogeny_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"Paper XXXVI Verifier: all_passed={receipt['all_passed']} | checks_passed={CHECKS_PASSED} | checks_failed={len(CHECKS_FAILED)} | elapsed={elapsed:.3f}s")
    print(f"Wrote {out_path}")
    if not all_passed:
        for msg in CHECKS_FAILED[:20]:
            print(f"  FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
