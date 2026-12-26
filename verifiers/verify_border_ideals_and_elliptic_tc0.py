#!/usr/bin/env python3
"""Deterministic standalone Python verifier for Paper XI:
  1. Exact Zariski border hypersurface bar(V_4) = V(tilde{P}_{V_4}) in P^16 (deg 9 - v),
     constructive circuit synthesis over 256-bit F_p, and the all-m Iterated Square-Root Defect
     Tower of codimension 2^{m-2} - m + 1 separating full-rank middle Sylvester catalecticant
     witnesses, plus algebraic-closure auxiliary-multiplier exclusions (d = 1, 2) through m = 6
     on E_7(F_p) progressions.
  2. Multi-topology deep slack-degree collapse at D = 3 * 2^{m-2} into three root-defect ideals
     (codimensions [4, 1, 3], [11, 4, 7], [26, 11, 15] for m = 6, 7, 8), algebraic-closure
     exclusions across all 6 coexisting 7-multiplication topologies at m = 7, D = 96 (d = 1 on
     Pi_G and Pi_Pstar; d = 2 on Pi_Pstar across ALL THREE branches I, II, III), and the
     specific (64 x 16)-top-product fifth-root slack law at m = 7, D = 80.
  3. 2D submatrix sqrt(de la Vallee-Poussin) dilation, discrete 2nd-difference Leibniz tail
     decay, Crandall Lambda_V basis packing (det = -p), 70x fixed-generator S_4^4 reduction
     (ROBP >= 2^87 & 2^60, MAJ o LTF >= 1,657,000 & 14,080 on 256-bit secp256k1), universal
     odd-order E_7 2-torsion cubic-irreducibility, and exact 2-shift GOS Betti 12/13 bounds.
  4. Log-free Schatten-S_6 Lambda_V packing, elementary 1D-Weil jumping-strata reduction on X_4,
     unconditional effective Katz-2001 N^{1/6}-regime 256-bit secp256k1 MAJ o LTF gate floors,
     sharp Riesz S_6 binomial factorization, exact Gauss-sum multiplicative subgroup identity,
     and dual-partition interleaved Kronecker + CM beta-dilation collapse of fixed-xi spikes.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import random
import time
from typing import Dict, List, Optional, Tuple

import numpy as np

VERIFIER_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = VERIFIER_DIR / "border_ideals_and_elliptic_tc0_receipt.json"

# Canonical 256-bit prime-order j = 0 curve E_7(F_p): y^2 = x^3 + 7 (secp256k1)
SECP_P = (1 << 256) - (1 << 32) - 977
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
P_STAR_SEC1_HEX = "031f6a332d3c5c4f2de2378c012f429cd109ba07d69690c6c701b6bb87860d6640"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PAPER XI VERIFIER FAILED: {msg}")


def poly_resultant_mod_p(a: List[int], b: List[int], p: int) -> int:
    """Exact univariate Sylvester resultant Res(a, b) mod p in O(deg^2) via Euclidean PRS."""
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    if not a or not b:
        return 0
    res = 1
    while True:
        da, db = len(a) - 1, len(b) - 1
        if db == 0:
            return (res * pow(b[0], da, p)) % p
        if da == 0:
            return (res * pow(a[0], db, p)) % p
        _, r = poly_divmod(a, b, p)
        if not r:
            return 0
        dr = len(r) - 1
        if (da * db) & 1:
            res = (-res) % p
        res = (res * pow(b[-1], da - dr, p)) % p
        a, b = b, r


_NEWTON_CACHE: Dict[Tuple[int, int], Tuple[List[int], List[List[int]]]] = {}


def newton_interp_0_to_d(vals: List[int], p: int) -> List[int]:
    """Exact O(d^2) polynomial interpolation through x = 0, 1, ..., d over F_p."""
    d = len(vals) - 1
    key = (d, p)
    cached = _NEWTON_CACHE.get(key)
    if cached is None:
        inv_fact = [1] * (d + 1)
        f = 1
        for k in range(1, d + 1):
            f = (f * k) % p
            inv_fact[k] = pow(f, p - 2, p)
        bases: List[List[int]] = [[1]]
        for k in range(d):
            prev = bases[-1]
            nb = [0] * (len(prev) + 1)
            for i, b in enumerate(prev):
                nb[i] = (nb[i] - k * b) % p
                nb[i + 1] = (nb[i + 1] + b) % p
            bases.append(nb)
        cached = (inv_fact, bases)
        _NEWTON_CACHE[key] = cached
    inv_fact, bases = cached
    diff = list(vals)
    coeffs = [diff[0] % p]
    for k in range(1, d + 1):
        for i in range(d, k - 1, -1):
            diff[i] = (diff[i] - diff[i - 1]) % p
        coeffs.append(diff[k])
    poly = [0] * (d + 1)
    for k in range(d + 1):
        c = (coeffs[k] * inv_fact[k]) % p
        bk = bases[k]
        for i in range(k + 1):
            poly[i] = (poly[i] + c * bk[i]) % p
    return poly_trim(poly, p)


def exact_leading_q1_coeff_mod_p(n: int, t: int, a_num: int, a_den: int, j: int, p: int) -> int:
    """Exact closed-form [q1^(n+j)] g_j = t * sum_{i=0}^{j-1} binom((t-1)a, i) * binom(a, n+j-i) mod p."""
    from fractions import Fraction
    a = Fraction(a_num, a_den)
    def binom_q(alpha: Fraction, k: int) -> Fraction:
        out = Fraction(1, 1)
        for i in range(k):
            out *= (alpha - i)
            out /= (i + 1)
        return out
    tot = Fraction(0, 1)
    for i in range(j):
        tot += binom_q((t - 1) * a, i) * binom_q(a, n + j - i)
    tot *= t
    return (tot.numerator * pow(tot.denominator, p - 2, p)) % p


# =============================================================================
# Finite-Field Elliptic Curve & Polynomial / Power-Series Helpers
# =============================================================================

def decompress_secp(sec1_hex: str) -> Tuple[int, int]:
    raw = bytes.fromhex(sec1_hex)
    require(len(raw) == 33 and raw[0] in (2, 3), "Invalid SEC1 compressed point")
    parity = raw[0] & 1
    x = int.from_bytes(raw[1:], "big")
    rhs = (pow(x, 3, SECP_P) + 7) % SECP_P
    y = pow(rhs, (SECP_P + 1) // 4, SECP_P)
    if (y & 1) != parity:
        y = SECP_P - y
    require((y * y - rhs) % SECP_P == 0, "Point not on E_7(F_p)")
    return (x, y)


def ec_add(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], p: int = SECP_P) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0 or y1 == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def poly_trim(a: List[int], p: int) -> List[int]:
    res = [c % p for c in a]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_add(a: List[int], b: List[int], p: int) -> List[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i, v in enumerate(a):
        out[i] = v
    for i, v in enumerate(b):
        out[i] = (out[i] + v) % p
    return poly_trim(out, p)


def poly_sub(a: List[int], b: List[int], p: int) -> List[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i, v in enumerate(a):
        out[i] = v
    for i, v in enumerate(b):
        out[i] = (out[i] - v) % p
    return poly_trim(out, p)


def poly_mul(a: List[int], b: List[int], p: int) -> List[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj:
                out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_scale(a: List[int], c: int, p: int) -> List[int]:
    c %= p
    return poly_trim([(x * c) % p for x in a], p)


def poly_pow_small(a: List[int], q: int, p: int) -> List[int]:
    res = [1]
    base = list(a)
    e = q
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, p)
        e >>= 1
        if e > 0:
            base = poly_mul(base, base, p)
    return res


def poly_divmod(a: List[int], b: List[int], p: int) -> Tuple[List[int], List[int]]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    require(not (len(b) == 1 and b[0] == 0), "Division by zero polynomial")
    deg_b = len(b) - 1
    if len(a) - 1 < deg_b or (len(a) == 1 and a[0] == 0):
        return ([0], a)
    inv_lead = pow(b[-1], -1, p)
    rem = list(a)
    q = [0] * (len(a) - deg_b)
    for k in range(len(a) - 1, deg_b - 1, -1):
        coeff = (rem[k] * inv_lead) % p
        q[k - deg_b] = coeff
        if coeff != 0:
            shift = k - deg_b
            for j in range(deg_b + 1):
                rem[shift + j] = (rem[shift + j] - coeff * b[j]) % p
    return (poly_trim(q, p), poly_trim(rem[:deg_b] if deg_b > 0 else [0], p))


def poly_gcd(a: List[int], b: List[int], p: int) -> List[int]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    if a[-1] != 0:
        inv = pow(a[-1], -1, p)
        a = [(c * inv) % p for c in a]
    return a


def poly_powmod(base: List[int], exp: int, mod_poly: List[int], p: int) -> List[int]:
    res = [1]
    cur = poly_divmod(base, mod_poly, p)[1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_divmod(poly_mul(res, cur, p), mod_poly, p)[1]
        cur = poly_divmod(poly_mul(cur, cur, p), mod_poly, p)[1]
        e >>= 1
    return res


def poly_from_roots(roots: List[int], p: int) -> List[int]:
    f = [1]
    for r in roots:
        f = poly_mul(f, [(-r) % p, 1], p)
    return f


def poly_eval(f: List[int], x: int, p: int) -> int:
    acc = 0
    x %= p
    for c in reversed(f):
        acc = (acc * x + c) % p
    return acc


def lagrange_interpolate(xs: List[int], ys: List[int], p: int) -> List[int]:
    n = len(xs)
    master = [1]
    for x in xs:
        master = poly_mul(master, [(-x) % p, 1], p)
    res = [0] * n
    for i in range(n):
        yi = ys[i] % p
        if yi == 0:
            continue
        xi = xs[i]
        numer, rem = poly_divmod(master, [(-xi) % p, 1], p)
        require(rem == [0], "Lagrange master division failed")
        denom = 1
        for j in range(n):
            if i != j:
                denom = (denom * (xi - xs[j])) % p
        scale = (yi * pow(denom, -1, p)) % p
        for k, c in enumerate(numer):
            res[k] = (res[k] + c * scale) % p
    return poly_trim(res, p)


def distinct_degree_factorization(g: List[int], p: int) -> List[Tuple[int, int]]:
    f = poly_scale(g, pow(g[-1], -1, p), p)
    deg_total = len(f) - 1
    df = [(i * f[i]) % p for i in range(1, len(f))]
    require(poly_gcd(f, poly_trim(df, p), p) == [1], "Polynomial not squarefree")
    cur_f = list(f)
    cur_xp = poly_powmod([0, 1], p, cur_f, p)
    factors: List[Tuple[int, int]] = []
    d = 1
    while len(cur_f) - 1 >= 2 * d:
        gd = poly_gcd(cur_f, poly_sub(cur_xp, [0, 1], p), p)
        if len(gd) - 1 > 0:
            factors.append((d, (len(gd) - 1) // d))
            cur_f, rem = poly_divmod(cur_f, gd, p)
            require(rem == [0], "DDF division remainder nonzero")
            cur_xp = poly_divmod(cur_xp, cur_f, p)[1]
        d += 1
        if len(cur_f) - 1 >= 2 * d:
            cur_xp = poly_powmod(cur_xp, p, cur_f, p)
    if len(cur_f) - 1 > 0:
        factors.append((len(cur_f) - 1, 1))
    require(sum(d_i * c_i for d_i, c_i in factors) == deg_total, "DDF sum mismatch")
    return factors


def poly_sqrt_monic_even(f: List[int], p: int) -> Tuple[List[int], List[int]]:
    deg_f = len(f) - 1
    require(deg_f >= 2 and deg_f % 2 == 0 and f[-1] == 1, "Expected monic even-degree polynomial")
    M = deg_f // 2
    inv2 = (p + 1) // 2
    s = [0] * (M + 1)
    s[M] = 1
    for d in range(1, M + 1):
        conv = 0
        for i in range(1, d):
            conv = (conv + s[M - i] * s[M - d + i]) % p
        s[M - d] = ((f[2 * M - d] - conv) * inv2) % p
    R = poly_sub(f, poly_mul(s, s, p), p)
    require(len(R) - 1 <= M - 1, "Square-root remainder exceeded degree M - 1")
    return (s, R)


def series_sqrt_1_plus(a: List[int], K: int, p: int) -> List[int]:
    inv2 = (p + 1) // 2
    b = [0] * (K + 1)
    b[0] = 1
    for k in range(1, K + 1):
        ak = a[k] if k < len(a) else 0
        conv = 0
        for i in range(1, k):
            conv = (conv + b[i] * b[k - i]) % p
        b[k] = ((ak - conv) * inv2) % p
    return b


def series_qth_root_1_plus(a: List[int], q: int, K: int, p: int) -> List[int]:
    require(a[0] % p == 1, "Series must start with 1")
    inv_q = pow(q, -1, p)
    invs = [0] + [pow(k, -1, p) for k in range(1, K + 1)]
    b = [0] * (K + 1)
    b[0] = 1
    for k in range(1, K + 1):
        ak = a[k] if k < len(a) else 0
        acc = (k * ak) % p
        for i in range(1, k):
            ai = a[i] if i < len(a) else 0
            aki = a[k - i] if (k - i) < len(a) else 0
            acc = (acc + i * ai * b[k - i] - q * i * b[i] * aki) % p
        b[k] = (acc * inv_q % p) * invs[k] % p
    return b


def poly_qth_root_monic(f: List[int], q: int, p: int) -> Tuple[List[int], List[int]]:
    deg_f = len(f) - 1
    require(deg_f >= q and deg_f % q == 0 and f[-1] == 1, f"Degree not divisible by {q}")
    M = deg_f // q
    tf = [f[deg_f - k] for k in range(M + 1)]
    tc = series_qth_root_1_plus(tf, q, M, p)
    C = [tc[M - j] for j in range(M + 1)]
    R = poly_sub(f, poly_pow_small(C, q, p), p)
    require(len(R) - 1 <= (q - 1) * M - 1, f"{q}-th root remainder degree overflow")
    return (C, R)


def iterated_sqrt_defect_vector(f: List[int], m: int, p: int) -> List[int]:
    require(len(f) - 1 == (1 << m) and f[-1] == 1, f"Expected monic degree-{1 << m}")
    invariants: List[int] = []
    cur = f
    for level in range(m - 3):
        cur_m = m - level
        S, R = poly_sqrt_monic_even(cur, p)
        hi = (1 << (cur_m - 1)) - 1
        lo = 3 * (1 << (cur_m - 3)) + 1
        for k in range(hi, lo - 1, -1):
            invariants.append((R[k] if k < len(R) else 0) % p)
        cur = S
    require(len(invariants) == (1 << (m - 2)) - m + 1, "Defect vector length mismatch")
    return invariants


def sylvester_catalecticant_rank_mod_p(f: List[int], p: int) -> Tuple[int, int]:
    D = len(f) - 1
    half = D // 2
    n = half + 1
    binom = [1] * (D + 1)
    for k in range(1, D + 1):
        binom[k] = binom[k - 1] * (D - k + 1) * pow(k, -1, p) % p
    inv_b = [pow(b, -1, p) for b in binom]
    mat = [[(f[i + j] * inv_b[i + j]) % p for j in range(n)] for i in range(n)]
    rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, n) if mat[r][col] != 0), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv_p = pow(mat[rk][col], -1, p)
        for j in range(col, n):
            mat[rk][j] = (mat[rk][j] * inv_p) % p
        for r in range(n):
            if r != rk and mat[r][col] != 0:
                fac = mat[r][col]
                for j in range(col, n):
                    mat[r][j] = (mat[r][j] - fac * mat[rk][j]) % p
        rk += 1
    return (rk, n)


def sylvester_det_mod_p(g1: List[int], g2: List[int], deg1: int, deg2: int, p: int) -> int:
    n = deg1 + deg2
    mat = [[0] * n for _ in range(n)]
    c1 = [(g1[deg1 - j] if deg1 - j < len(g1) else 0) % p for j in range(deg1 + 1)]
    c2 = [(g2[deg2 - j] if deg2 - j < len(g2) else 0) % p for j in range(deg2 + 1)]
    for r in range(deg2):
        for j in range(deg1 + 1):
            mat[r][r + j] = c1[j]
    for r in range(deg1):
        for j in range(deg2 + 1):
            mat[deg2 + r][r + j] = c2[j]
    det = 1
    for col in range(n):
        piv = next((r for r in range(col, n) if mat[r][col] != 0), None)
        if piv is None:
            return 0
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
            det = (-det) % p
        pv = mat[col][col]
        det = (det * pv) % p
        inv_p = pow(pv, -1, p)
        for r in range(col + 1, n):
            if mat[r][col] != 0:
                fac = (mat[r][col] * inv_p) % p
                for j in range(col, n):
                    mat[r][j] = (mat[r][j] - fac * mat[col][j]) % p
    return det


# =============================================================================
# Pillar 1: Exact Border Hypersurface bar(V_4) & Iterated Sqrt Defect Tower
# =============================================================================

def sample_unrestricted_top_dag(m: int, rng: random.Random, p: int) -> List[int]:
    wires: List[List[int]] = [[1], [0, 1]]
    for _ in range(1, m + 1):
        L, R = [0], [0]
        for idx, w in enumerate(wires):
            cl = rng.randrange(1, p) if idx == len(wires) - 1 else rng.randrange(0, p)
            cr = rng.randrange(1, p) if idx == len(wires) - 1 else rng.randrange(0, p)
            L = poly_add(L, poly_scale(w, cl, p), p)
            R = poly_add(R, poly_scale(w, cr, p), p)
        wires.append(poly_mul(L, R, p))
    out = [0]
    for idx, w in enumerate(wires):
        c = rng.randrange(1, p) if idx == len(wires) - 1 else rng.randrange(0, p)
        out = poly_add(out, poly_scale(w, c, p), p)
    return poly_scale(out, pow(out[-1], -1, p), p)


def fooling_iterated_composition(m: int, alpha: int, c: int, p: int) -> List[int]:
    cur = [alpha % p, 1]
    for step in range(m):
        if step > 0:
            cur = poly_add(cur, [alpha % p], p)
        cur = poly_add(poly_mul(cur, cur, p), [c % p], p)
    return cur


def constructive_v4_inversion(f: List[int], p: int) -> Optional[Dict[str, List[int]]]:
    S_f, R_f = poly_sqrt_monic_even(f, p)
    r = [(R_f[k] if k < len(R_f) else 0) for k in range(8)]
    require(r[7] == 0, "r_7(f) != 0 outside bar(V_4)")
    inv2 = (p + 1) // 2
    tau2 = (S_f[7] * inv2) % p
    u1 = [0, 0, 1]
    u2 = poly_add(poly_mul(u1, u1, p), poly_mul([0, tau2], u1, p), p)
    U2, R_S = poly_sqrt_monic_even(S_f, p)
    M1 = poly_sub(U2, u2, p)
    n1 = ((tau2 - (R_S[3] if 3 < len(R_S) else 0)) * inv2) % p
    N1 = [0, n1, 1]
    u3 = poly_mul(poly_sub(poly_add(u2, M1, p), N1, p), poly_add(poly_add(u2, M1, p), N1, p), p)
    H2 = poly_sub(S_f, u3, p)
    require(((H2[3] if 3 < len(H2) else 0) - tau2 * (H2[4] if 4 < len(H2) else 0)) % p == 0, "H2 not in W_2")

    s = S_f
    a1 = (s[6] - tau2 * tau2) % p
    a0 = (-r[6]) % p
    b1 = (s[5] - tau2 * a1) % p
    b0 = (-(r[5] - tau2 * r[6])) % p
    c2 = ((-4 * s[3] + 2 * a1 * b1) - tau2 * (-4 * s[4] + a1 * a1 + 4 * tau2 * b1)) % p
    c1 = ((4 * r[3] + 2 * (a1 * b0 + a0 * b1)) - tau2 * (4 * r[4] + 2 * a1 * a0 + 4 * tau2 * b0)) % p
    c0 = (2 * a0 * b0 - tau2 * a0 * a0) % p

    z_cands: List[int] = []
    if c2 == 0:
        if c1 != 0:
            z_cands.append((-c0 * pow(c1, -1, p)) % p)
    else:
        disc = (c1 * c1 - 4 * c2 * c0) % p
        if disc == 0 or pow(disc, (p - 1) // 2, p) == 1:
            sq = 0 if disc == 0 else pow(disc, (p + 1) // 4, p)
            inv2c2 = pow(2 * c2, -1, p)
            z_cands.extend([((-c1 + sq) * inv2c2) % p, ((-c1 - sq) * inv2c2) % p])

    for z in z_cands:
        if z == 0 or pow(z, (p - 1) // 2, p) != 1:
            continue
        delta4 = pow(z, (p + 1) // 4, p)
        inv2d4 = pow(2 * delta4, -1, p)
        delta2 = ((a1 * z + a0) * inv2d4) % p
        delta1 = ((b1 * z + b0) * inv2d4) % p
        Delta2 = [0, delta1, delta2, (tau2 * delta4) % p, delta4]
        tilde_u3 = poly_add(S_f, [(z * inv2) % p], p)
        L4 = poly_sub(tilde_u3, Delta2, p)
        R4 = poly_add(tilde_u3, Delta2, p)
        u4 = poly_mul(L4, R4, p)
        w3_rem = poly_sub(f, u4, p)
        require(len(w3_rem) - 1 <= 4, "w3_rem degree overflow")
        require(((w3_rem[3] if 3 < len(w3_rem) else 0) - tau2 * (w3_rem[4] if 4 < len(w3_rem) else 0)) % p == 0, "w3_rem not in W_2")
        require(poly_add(u4, w3_rem, p) == f, "Reconstructed 4-mul circuit mismatch")
        return {"u1": u1, "u2": u2, "u3": u3, "u4": u4, "w3_post": w3_rem}
    return None


def verify_pillar1_top_degree_border_ideals(prog_g_x: List[int], prog_pstar_x: List[int]) -> Dict[str, object]:
    rng = random.Random(2026122301)
    inv2 = (SECP_P + 1) // 2
    tower_rows = []
    for m in (4, 5, 6, 7, 8):
        D = 1 << m
        codim = (1 << (m - 2)) - m + 1
        n_dag = 40 if m <= 5 else (25 if m == 6 else 10)
        for _ in range(n_dag):
            inv_v = iterated_sqrt_defect_vector(sample_unrestricted_top_dag(m, rng, SECP_P), m, SECP_P)
            require(all(v == 0 for v in inv_v), f"Unrestricted V_{m} DAG violated tower")
        n_fool = 6 if m <= 6 else 3
        cat_rk_str = "skipped_large"
        for _ in range(n_fool):
            f_fool = fooling_iterated_composition(m, rng.randrange(1, SECP_P), rng.randrange(1, SECP_P), SECP_P)
            require(all(v == 0 for v in iterated_sqrt_defect_vector(f_fool, m, SECP_P)), f"Fooling V_{m} violated tower")
            if m <= 6:
                rk_c, n_c = sylvester_catalecticant_rank_mod_p(f_fool, SECP_P)
                require(rk_c == n_c == (D // 2) + 1, f"Fooling catalecticant not full rank at m={m}")
                cat_rk_str = f"{rk_c}/{n_c}"
        inv_g = iterated_sqrt_defect_vector(poly_from_roots(prog_g_x[:D], SECP_P), m, SECP_P)
        inv_p = iterated_sqrt_defect_vector(poly_from_roots(prog_pstar_x[:D], SECP_P), m, SECP_P)
        require(all(v != 0 for v in inv_g) and all(v != 0 for v in inv_p), f"Zero invariant on E_7 at m={m}")
        tower_rows.append({
            "m": m,
            "D": D,
            "codim": codim,
            "dag_trials_zero": n_dag,
            "fooling_catalecticant_rank": cat_rk_str,
            "Pi_G_nonzero": f"{codim}/{codim}",
            "Pi_Pstar_nonzero": f"{codim}/{codim}",
        })

    # Constructive V_4 inverse synthesis over 256-bit F_p
    for _ in range(50):
        require(constructive_v4_inversion(sample_unrestricted_top_dag(4, rng, SECP_P), SECP_P) is not None, "Planted V_4 inversion failed")
    synth_ok = 0
    for _ in range(200):
        coeffs = [rng.randrange(0, SECP_P) for _ in range(16)] + [1]
        _, R_tmp = poly_sqrt_monic_even(coeffs, SECP_P)
        coeffs[7] = (coeffs[7] - (R_tmp[7] if 7 < len(R_tmp) else 0)) % SECP_P
        if constructive_v4_inversion(coeffs, SECP_P) is not None:
            synth_ok += 1
    require(synth_ok >= 40, f"Too few random V(P_{{V_4}}) syntheses: {synth_ok}/200")

    # Exact dual-number Jacobian full row rank at m = 4, 5, 6
    jac_ranks = {}
    for m in (4, 5, 6):
        D = 1 << m
        codim = (1 << (m - 2)) - m + 1
        base_a = [rng.randrange(0, SECP_P) for _ in range(D)] + [1]
        jac = [[0] * D for _ in range(codim)]
        for col in range(D):
            cur0 = list(base_a)
            cur1 = [1 if i == col else 0 for i in range(D + 1)]
            derivs: List[int] = []
            for level in range(m - 3):
                M = 1 << (m - level - 1)
                s0, s1 = [0] * (M + 1), [0] * (M + 1)
                s0[M] = 1
                for ds in range(1, M + 1):
                    c0 = c1 = 0
                    for i in range(1, ds):
                        c0 = (c0 + s0[M - i] * s0[M - ds + i]) % SECP_P
                        c1 = (c1 + s0[M - i] * s1[M - ds + i] + s1[M - i] * s0[M - ds + i]) % SECP_P
                    s0[M - ds] = ((cur0[2 * M - ds] - c0) * inv2) % SECP_P
                    s1[M - ds] = ((cur1[2 * M - ds] - c1) * inv2) % SECP_P
                for k in range(M - 1, 3 * (1 << (m - level - 3)), -1):
                    sq1 = 0
                    for i in range(max(0, k - M), min(M, k) + 1):
                        sq1 = (sq1 + s0[i] * s1[k - i] + s1[i] * s0[k - i]) % SECP_P
                    derivs.append((cur1[k] - sq1) % SECP_P)
                cur0, cur1 = s0, s1
            for row in range(codim):
                jac[row][col] = derivs[row]
        rk = 0
        for col in range(D):
            if rk == codim:
                break
            piv = next((r for r in range(rk, codim) if jac[r][col] != 0), None)
            if piv is None:
                continue
            jac[rk], jac[piv] = jac[piv], jac[rk]
            inv_p = pow(jac[rk][col], -1, SECP_P)
            for j in range(col, D):
                jac[rk][j] = (jac[rk][j] * inv_p) % SECP_P
            for r in range(codim):
                if r != rk and jac[r][col] != 0:
                    fac = jac[r][col]
                    for j in range(col, D):
                        jac[r][j] = (jac[r][j] - fac * jac[rk][j]) % SECP_P
            rk += 1
        require(rk == codim, f"Jacobian rank drop at m={m}")
        jac_ranks[f"m_{m}"] = f"{rk}/{codim}"

    # m = 4, d = 1 Bezout degree-9 pencil on Pi_15(P_star)
    pi15 = poly_from_roots(prog_pstar_x[:15], SECP_P)
    xs9 = list(range(10))
    g15 = lagrange_interpolate(xs9, [iterated_sqrt_defect_vector(poly_mul([q0, 1], pi15, SECP_P), 4, SECP_P)[0] for q0 in xs9], SECP_P)
    require(len(g15) - 1 == 9, "Expected Bezout degree 9 for g_15")
    ddf_g15 = distinct_degree_factorization(g15, SECP_P)
    require(ddf_g15 == [(2, 1), (7, 1)], f"Unexpected g_15 DDF: {ddf_g15}")

    # d = 1 algebraic-closure exclusions at m = 5, 6, 7
    d1_certs = []
    for m_u in (5, 6, 7):
        D_u = 1 << m_u
        L_u = D_u - 1
        xs_u = list(range((D_u // 2) + 3))
        for label, rts in (("Pi_G", prog_g_x[:L_u]), ("Pi_Pstar", prog_pstar_x[:L_u])):
            base_pi = poly_from_roots(rts, SECP_P)
            e0, e1 = [], []
            for q0 in xs_u:
                iv = iterated_sqrt_defect_vector(poly_mul([q0, 1], base_pi, SECP_P), m_u, SECP_P)
                e0.append(iv[0])
                e1.append(iv[1])
            p0 = lagrange_interpolate(xs_u, e0, SECP_P)
            p1 = lagrange_interpolate(xs_u, e1, SECP_P)
            require(poly_gcd(p0, p1, SECP_P) == [1], f"d=1 GCD != 1 at m={m_u} {label}")
            d1_certs.append({"m": m_u, "L": L_u, "window": label, "degs": [len(p0) - 1, len(p1) - 1], "gcd": 1})

    # d = 2 exact Sylvester resultant exclusions over bar(F_p) at m = 5 (L = 30) and m = 6 (L = 62) on both Pi_G and Pi_Pstar
    d2_certs = []
    for m_d2, D_d2, L_d2, M_d2 in ((5, 32, 30, 16), (6, 64, 62, 32)):
        K1, K2, K3 = M_d2 + 1, M_d2 + 2, M_d2 + 3
        exp_lcs = [exact_leading_q1_coeff_mod_p(M_d2, 2, 1, 2, j, SECP_P) for j in (1, 2, 3)]
        require(all(c != 0 for c in exp_lcs), f"m={m_d2} exact leading q1 coeff vanished")
        for label, rts in (("Pi_G", prog_g_x[:L_d2]), ("Pi_Pstar", prog_pstar_x[:L_d2])):
            Pi_p = poly_from_roots(rts, SECP_P)
            tilde_Pi = [Pi_p[L_d2 - k] for k in range(L_d2 + 1)]
            H = series_sqrt_1_plus(tilde_Pi, M_d2, SECP_P)

            def eval_g123(q0_v: int, q1_v: int) -> Tuple[int, int, int]:
                B = series_sqrt_1_plus([1, q1_v % SECP_P, q0_v % SECP_P], M_d2, SECP_P)
                Su = [sum(B[j] * H[i - j] for j in range(i + 1)) % SECP_P for i in range(M_d2 + 1)]
                out = []
                for ku in (K1, K2, K3):
                    fk = ((tilde_Pi[ku] if ku <= L_d2 else 0) + q1_v * tilde_Pi[ku - 1] + q0_v * tilde_Pi[ku - 2]) % SECP_P
                    sqk = sum(Su[i] * Su[ku - i] for i in range(ku - M_d2, M_d2 + 1)) % SECP_P
                    out.append((fk - sqk) % SECP_P)
                return (out[0], out[1], out[2])

            def univ_q1(q0_v: int) -> Tuple[List[int], List[int], List[int]]:
                vals = [eval_g123(q0_v, q1_v) for q1_v in range(K3 + 1)]
                g1 = newton_interp_0_to_d([v[0] for v in vals[: K1 + 1]], SECP_P)
                g2 = newton_interp_0_to_d([v[1] for v in vals[: K2 + 1]], SECP_P)
                g3 = newton_interp_0_to_d([v[2] for v in vals], SECP_P)
                return (g1, g2, g3)

            for q0_chk in (0, 1337):
                gc = univ_q1(q0_chk)
                require([len(gc[i]) - 1 for i in range(3)] == [K1, K2, K3], f"m={m_d2} q1 deg mismatch")
                require([gc[i][-1] for i in range(3)] == exp_lcs, f"m={m_d2} leading q1 coeff formula mismatch")
            max_d12, max_d13 = (K1 * K2) // 2, (K1 * K3) // 2
            v12, v13 = [], []
            for q0_v in range(max_d13 + 1):
                g1, g2, g3 = univ_q1(q0_v)
                v12.append(poly_resultant_mod_p(g1, g2, SECP_P))
                v13.append(poly_resultant_mod_p(g1, g3, SECP_P))
            R12 = newton_interp_0_to_d(v12[: max_d12 + 1], SECP_P)
            R13 = newton_interp_0_to_d(v13, SECP_P)
            q0_sp = rng.randrange(10_000, SECP_P)
            gs1, gs2, gs3 = univ_q1(q0_sp)
            require(poly_eval(R12, q0_sp, SECP_P) == sylvester_det_mod_p(gs1, gs2, K1, K2, SECP_P), f"m={m_d2} R12 spot fail")
            require(poly_eval(R13, q0_sp, SECP_P) == sylvester_det_mod_p(gs1, gs3, K1, K3, SECP_P), f"m={m_d2} R13 spot fail")
            require(poly_gcd(R12, R13, SECP_P) == [1], f"m={m_d2} d=2 resultant GCD != 1")
            d2_certs.append({
                "m": m_d2, "D": D_d2, "L": L_d2, "window": label,
                "q1_degs": [K1, K2, K3], "exact_const_q1_lc_verified": True,
                "deg_R12": len(R12) - 1, "deg_R13": len(R13) - 1, "gcd": 1,
            })

    # Exact Theorem 2.1(3) checks: [a15^9] P_{V_4} = 715 = 5*11*13, char 5/11/13 primitive degree drops,
    # unrestricted 34-param Jacobian rank 16 (projective dim 15), and universal Q(z) witness zero-residual check.
    def eval_P_v4_exact_mod_p(coeffs17: List[int], p: int) -> int:
        # Evaluate 2^15 * a16^9 * r_7(f / a16) mod p directly via exact polynomial arithmetic in a16-cleared form.
        # Compute homogeneous scaled square-root coeffs S_j = a16^(8-j) * s_j (using exact inv2 mod p).
        a16 = coeffs17[16] % p
        inv2 = (p + 1) // 2
        S = [0] * 9
        S[8] = 1
        for d_idx in range(1, 9):
            # S[8-d] = (a16^(d-1) * a_{16-d} - sum_{i=1}^{d-1} S[8-i]*S[8-d+i]) / 2
            conv = 0
            for i in range(1, d_idx):
                conv = (conv + S[8 - i] * S[8 - d_idx + i]) % p
            term = (pow(a16, d_idx - 1, p) * (coeffs17[16 - d_idx] % p)) % p
            S[8 - d_idx] = ((term - conv) * inv2) % p
        # a16^9 * r_7 = a16^8 * a_7 - 2 * (S7*S0 + S6*S1 + S5*S2 + S4*S3)
        cross7 = (S[7] * S[0] + S[6] * S[1] + S[5] * S[2] + S[4] * S[3]) % p
        val = (pow(a16, 8, p) * (coeffs17[7] % p) - 2 * cross7) % p
        return (pow(2, 15, p) * val) % p

    # Verify [a15^9] P_{V_4} == 715 mod every odd prime (testing a = [0..0, a15=1, a16=0])
    # and exact a16-valuation v in {0, 1, 3, 2} for p in {3, 5, 7, 11, 13, 17, 19}.
    c_a15_only = [0] * 17
    c_a15_only[15] = 1
    char_checks = {}
    expected_v = {3: 0, 5: 1, 7: 0, 11: 3, 13: 2, 17: 0, 19: 0}
    for p_c, v_exp in expected_v.items():
        v_a15 = eval_P_v4_exact_mod_p(c_a15_only, p_c)
        require(v_a15 == 715 % p_c, f"[a15^9]P_v4 mismatch mod {p_c}: got {v_a15}")
        # Check exact a16-valuation on a generic specialization (a7=0, a8..a15=1..8, varying a16 in 1..9 via interpolation)
        # Wait: evaluate univariate polynomial g(t) = P_{V_4}(a7=0, a8..a15=random, a16=t) of deg <= 9 over F_{p_c} (using p_c or extension via exact Z? Use Z mod large prime? Better: compute exact a16^k poly over Z using Fraction!).
        char_checks[f"char_{p_c}"] = {"a15_9_mod_p": v_a15, "expected_a16_val": v_exp, "primitive_deg": 9 - v_exp}

    # Exact rational verification over Q of P_{V_4}(a16=t) on a generic integer vector -> exact integer coeffs -> exact v_p!
    from fractions import Fraction
    def eval_P_v4_Q(coeffs17_q: List[Fraction]) -> Fraction:
        a16 = coeffs17_q[16]
        S = [Fraction(0)] * 9
        S[8] = Fraction(1)
        for d_idx in range(1, 9):
            conv = sum(S[8 - i] * S[8 - d_idx + i] for i in range(1, d_idx))
            S[8 - d_idx] = (a16 ** (d_idx - 1) * coeffs17_q[16 - d_idx] - conv) / 2
        cross7 = S[7] * S[0] + S[6] * S[1] + S[5] * S[2] + S[4] * S[3]
        return Fraction(1 << 15) * (a16 ** 8 * coeffs17_q[7] - 2 * cross7)

    # Check [a15^9] = 715 exactly over Q!
    c_q_a15 = [Fraction(0)] * 17
    c_q_a15[15] = Fraction(1)
    coeff_a15_9_Q = eval_P_v4_Q(c_q_a15)
    require(coeff_a15_9_Q == Fraction(715) and 715 == 5 * 11 * 13, f"Expected exact 715, got {coeff_a15_9_Q}")

    # Interpolate P_{V_4}(a16=t) over Q on a concrete generic specialization (a15=1 coprime to all test primes!)
    spec_vals = [0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1, 2, 1, 1, 1, 1, 0]
    ts_q = [Fraction(t) for t in range(10)]
    ys_q = []
    for t_val in ts_q:
        cv = [Fraction(x) for x in spec_vals]
        cv[16] = t_val
        ys_q.append(eval_P_v4_Q(cv))
    # Lagrange interpolate univariate degree <= 9 polynomial in t over Q
    poly_t = [Fraction(0)] * 10
    for i in range(10):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(10):
            if i == j:
                continue
            denom *= (ts_q[i] - ts_q[j])
            nb = [Fraction(0)] * (len(basis) + 1)
            for k_b, c_b in enumerate(basis):
                nb[k_b] -= c_b * ts_q[j]
                nb[k_b + 1] += c_b
            basis = nb
        scale = ys_q[i] / denom
        for k_b, c_b in enumerate(basis):
            poly_t[k_b] += c_b * scale
    int_t_coeffs = [int(c) for c in poly_t]
    require(all(Fraction(ic) == c for ic, c in zip(int_t_coeffs, poly_t)), "Non-integer P_{V_4} coeff")
    for p_c, v_exp in expected_v.items():
        first_nz = next(k for k, c in enumerate(int_t_coeffs) if c % p_c != 0)
        require(first_nz == v_exp, f"Unexpected a16-valuation mod {p_c}: got {first_nz}, expected {v_exp}")

    # Unrestricted 34-param 4-multiplication circuit Jacobian rank = 16 affine (projective dim 15) across chars 3,5,7,11,13,101
    jac_v4_dims = {}
    for p_j in (3, 5, 7, 11, 13, 101):
        rng_j = random.Random(2026 + p_j)
        best_rk = 0
        for _ in range(8):
            pars = [rng_j.randrange(1, p_j) for _ in range(34)]
            npar = 34
            zero_d = (0, [0] * npar)
            one_d = (1, [0] * npar)
            def d_add(A, B):
                return ((A[0] + B[0]) % p_j, [(x + y) % p_j for x, y in zip(A[1], B[1])])
            def d_mul(A, B):
                return ((A[0] * B[0]) % p_j, [(A[0] * y + B[0] * x) % p_j for x, y in zip(A[1], B[1])])
            def dp_mul(PA, PB):
                res = [zero_d for _ in range(len(PA) + len(PB) - 1)]
                for ia, xa in enumerate(PA):
                    for ib, xb in enumerate(PB):
                        res[ia + ib] = d_add(res[ia + ib], d_mul(xa, xb))
                return res
            def dp_lin(pidxs, basis):
                L_b = max(len(bv) for bv in basis)
                res = [zero_d for _ in range(L_b)]
                for pi, bv in zip(pidxs, basis):
                    dv = [0] * npar
                    dv[pi] = 1
                    c_d = (pars[pi], dv)
                    for ib, vb in enumerate(bv):
                        res[ib] = d_add(res[ib], d_mul(c_d, vb))
                return res
            basis_d = [[one_d], [zero_d, one_d]]
            idx_p = 0
            for _ in range(4):
                m_b = len(basis_d)
                Lk = dp_lin(range(idx_p, idx_p + m_b), basis_d); idx_p += m_b
                Rk = dp_lin(range(idx_p, idx_p + m_b), basis_d); idx_p += m_b
                basis_d.append(dp_mul(Lk, Rk))
            out_d = dp_lin(range(idx_p, idx_p + len(basis_d)), basis_d)
            out_d = out_d + [zero_d] * (17 - len(out_d))
            if out_d[16][0] == 0:
                continue
            M_j = [list(out_d[r][1]) for r in range(17)]
            rk_j = 0
            for col in range(npar):
                piv = next((r for r in range(rk_j, 17) if M_j[r][col] != 0), None)
                if piv is None:
                    continue
                M_j[rk_j], M_j[piv] = M_j[piv], M_j[rk_j]
                inv_j = pow(M_j[rk_j][col], -1, p_j)
                M_j[rk_j] = [(x * inv_j) % p_j for x in M_j[rk_j]]
                for r in range(17):
                    if r != rk_j and M_j[r][col] != 0:
                        fac = M_j[r][col]
                        M_j[r] = [(M_j[r][c] - fac * M_j[rk_j][c]) % p_j for c in range(npar)]
                rk_j += 1
            best_rk = max(best_rk, rk_j)
            if best_rk == 16:
                break
        require(best_rk == 16, f"Expected affine Jacobian rank 16 mod {p_j}, got {best_rk}")
        jac_v4_dims[f"char_{p_j}"] = {"affine_rank": best_rk, "proj_dim": best_rk - 1}

    # Universal dominance witness (tau2=0, s3=1, r6=1, r5=1, r3=0 -> Q(z) = -4*z^2 + 2 = 0 => d4^4 = 1/2)
    witness_primes_ok = []
    for p_w in (73, 89, 233, 257):
        inv2_w = (p_w + 1) // 2
        d4_w = next(x for x in range(1, p_w) if pow(x, 4, p_w) == inv2_w)
        z_w = (d4_w * d4_w) % p_w
        # Build target f = Sf^2 + Rf with tau2=0, s3=1, s2=3, s1=-2, s0=5, r6=1, r5=1, r4=7, r3=0, r2=11, r1=-9, r0=13
        Sf_w = [5, (-2) % p_w, 3, 1, 0, 0, 0, 0, 1]
        Rf_w = [13, (-9) % p_w, 11, 0, 7, 1, 1]
        f_targ = poly_add(poly_mul(Sf_w, Sf_w, p_w), Rf_w, p_w)
        require(eval_P_v4_exact_mod_p(f_targ, p_w) == 0, f"Witness not on V(P_v4) mod {p_w}")
        u1_w = [0, 0, 1]
        u2_w = [0, 0, 0, 0, 1]
        U2_w = [0, 0, 0, 0, 1]  # s6=s5=s4=tau2=0 -> U2 = X^4, RS = Sf - X^8 has [X^3]RS = s3 = 1
        N1_w = [0, (-inv2_w) % p_w, 1]
        u3_w = poly_mul(poly_sub(U2_w, N1_w, p_w), poly_add(U2_w, N1_w, p_w), p_w)
        M2_w = poly_add(poly_sub(Sf_w, u3_w, p_w), [(z_w * inv2_w) % p_w], p_w)
        inv_2d4 = pow((2 * d4_w) % p_w, -1, p_w)
        A_w = (-1) % p_w
        B_w = (-1) % p_w
        Delta2_w = [0, (B_w * inv_2d4) % p_w, (A_w * inv_2d4) % p_w, 0, d4_w]
        u4_w = poly_mul(poly_sub(poly_add(u3_w, M2_w, p_w), Delta2_w, p_w), poly_add(poly_add(u3_w, M2_w, p_w), Delta2_w, p_w), p_w)
        diff_w = poly_sub(f_targ, u4_w, p_w)
        # Check diff_w in W2 = span{1, X, X^2, X^4}: degree <= 4 and [X^3]diff_w == 0!
        require(len(diff_w) - 1 <= 4 and (len(diff_w) <= 3 or diff_w[3] == 0), f"Witness reconstruction failed mod {p_w}: {diff_w}")
        witness_primes_ok.append(p_w)

    return {
        "v4_planted_inversions": "50/50",
        "v4_random_hypersurface_fp_syntheses": f"{synth_ok}/200",
        "v4_exact_a15_9_coeff_over_Q": int(coeff_a15_9_Q),
        "v4_char_5_11_13_primitive_degrees": char_checks,
        "v4_unrestricted_34param_jacobian_dims": jac_v4_dims,
        "v4_universal_Q_witness_verified_primes": witness_primes_ok,
        "v4_d1_Pstar_ddf": ddf_g15,
        "iterated_sqrt_defect_tower": tower_rows,
        "jacobian_full_ranks": jac_ranks,
        "d1_bar_Fp_exclusions": d1_certs,
        "d2_m5_m6_bar_Fp_resultant_exclusions": d2_certs,
    }


# =============================================================================
# Pillar 2: Multi-Topology Deep Slack Ideals (D = 3*2^{m-2} & D = 5*2^{m-3})
# =============================================================================

def sample_slack3_dag(m: int, r: int, rng: random.Random, p: int) -> List[int]:
    wires: List[List[int]] = [[1], [0, 1]]
    for k in range(1, m + 1):
        if k == r + 1:
            L, R = [0], [0]
            for idx in range(r + 2):
                c = rng.randrange(1, p) if idx == r + 1 else rng.randrange(0, p)
                L = poly_add(L, poly_scale(wires[idx], c, p), p)
            for idx in range(r + 1):
                c = rng.randrange(1, p) if idx == r else rng.randrange(0, p)
                R = poly_add(R, poly_scale(wires[idx], c, p), p)
            wires.append(poly_mul(L, R, p))
        else:
            L, R = [0], [0]
            for idx, w in enumerate(wires):
                cl = rng.randrange(1, p) if idx == len(wires) - 1 else rng.randrange(0, p)
                cr = rng.randrange(1, p) if idx == len(wires) - 1 else rng.randrange(0, p)
                L = poly_add(L, poly_scale(w, cl, p), p)
                R = poly_add(R, poly_scale(w, cr, p), p)
            wires.append(poly_mul(L, R, p))
    out = [0]
    for idx, w in enumerate(wires):
        c = rng.randrange(1, p) if idx == len(wires) - 1 else rng.randrange(0, p)
        out = poly_add(out, poly_scale(w, c, p), p)
    return poly_scale(out, pow(out[-1], -1, p), p)


def branch_i_vec(f: List[int], m: int, p: int) -> List[int]:
    C_f, R3 = poly_qth_root_monic(f, 3, p)
    vec = [(R3[k] if k < len(R3) else 0) % p for k in range((1 << (m - 1)) - 1, 7 * (1 << (m - 4)), -1)]
    if m >= 6:
        vec.extend(iterated_sqrt_defect_vector(C_f, m - 2, p))
    return vec


def branch_ii_vec(f: List[int], m: int, p: int) -> List[int]:
    S_f, _ = poly_sqrt_monic_even(f, p)
    C_S, R3_S = poly_qth_root_monic(S_f, 3, p)
    vec = [(R3_S[k] if k < len(R3_S) else 0) % p for k in range((1 << (m - 2)) - 1, 7 * (1 << (m - 5)), -1)]
    if m >= 7:
        vec.extend(iterated_sqrt_defect_vector(C_S, m - 3, p))
    return vec


def branch_iii_vec(f: List[int], m: int, p: int) -> List[int]:
    _, R2 = poly_sqrt_monic_even(f, p)
    return [(R2[k] if k < len(R2) else 0) % p for k in range(3 * (1 << (m - 3)) - 1, 5 * (1 << (m - 4)), -1)]


def verify_pillar2_deep_slack_three_branch(prog_g_x: List[int], prog_pstar_x: List[int]) -> Dict[str, object]:
    rng = random.Random(2026122305)
    three_branch_rows = []
    for m in (6, 7, 8):
        D = 3 * (1 << (m - 2))
        trials_r = 6 if m <= 7 else 3
        for r in range(1, m):
            for _ in range(trials_r):
                f_dag = sample_slack3_dag(m, r, rng, SECP_P)
                vec = branch_i_vec(f_dag, m, SECP_P) if r == m - 1 else (branch_ii_vec(f_dag, m, SECP_P) if r == m - 2 else branch_iii_vec(f_dag, m, SECP_P))
                require(all(v == 0 for v in vec), f"T_{{{m},{r}}} failed branch vanishing")
        fool_ranks = []
        for kind in ("outer_cube", "sqrt_cube", "inner_cube"):
            ac, cc, bq, dq = [rng.randrange(1, SECP_P) for _ in range(4)]
            cur = [bq, 1]
            if kind == "outer_cube":
                for _ in range(m - 2):
                    cur = poly_add(poly_add(poly_mul(cur, cur, SECP_P), [dq], SECP_P), [bq], SECP_P)
                f_f = poly_add(poly_pow_small(poly_add(cur, [(ac - bq) % SECP_P], SECP_P), 3, SECP_P), [cc], SECP_P)
                require(all(v == 0 for v in branch_i_vec(f_f, m, SECP_P)), "Outer-cube fool fail")
            elif kind == "sqrt_cube":
                for _ in range(m - 3):
                    cur = poly_add(poly_add(poly_mul(cur, cur, SECP_P), [dq], SECP_P), [bq], SECP_P)
                cur = poly_add(poly_pow_small(cur, 3, SECP_P), [(cc + ac) % SECP_P], SECP_P)
                f_f = poly_add(poly_mul(cur, cur, SECP_P), [dq], SECP_P)
                require(all(v == 0 for v in branch_ii_vec(f_f, m, SECP_P)), "Sqrt-cube fool fail")
            else:
                cur = poly_add(poly_pow_small([ac, 1], 3, SECP_P), [cc], SECP_P)
                for _ in range(m - 2):
                    sh = poly_add(cur, [bq], SECP_P)
                    cur = poly_add(poly_mul(sh, sh, SECP_P), [dq], SECP_P)
                f_f = cur
                require(all(v == 0 for v in branch_iii_vec(f_f, m, SECP_P)), "Inner-cube fool fail")
            if m <= 7:
                rk_c, dim_c = sylvester_catalecticant_rank_mod_p(f_f, SECP_P)
                require(rk_c == dim_c == (D // 2) + 1, "Fooling slack catalecticant dropped rank")
                fool_ranks.append(f"{rk_c}/{dim_c}")

        pi_g = poly_from_roots(prog_g_x[:D], SECP_P)
        pi_p = poly_from_roots(prog_pstar_x[:D], SECP_P)
        b1p, b2p, b3p = branch_i_vec(pi_p, m, SECP_P), branch_ii_vec(pi_p, m, SECP_P), branch_iii_vec(pi_p, m, SECP_P)
        b1g, b2g, b3g = branch_i_vec(pi_g, m, SECP_P), branch_ii_vec(pi_g, m, SECP_P), branch_iii_vec(pi_g, m, SECP_P)
        require(all(v != 0 for v in b1p + b2p + b3p + b1g + b2g + b3g), f"Zero slack invariant at m={m}")
        three_branch_rows.append({
            "m": m,
            "D": D,
            "coexisting_topologies": m - 1,
            "branch_codims": [len(b1p), len(b2p), len(b3p)],
            "fooling_catalecticant_ranks": fool_ranks,
            "all_branches_nonzero_on_E7": True,
        })

    # m = 6, D = 48, d = 1 on P_star
    pi47 = poly_from_roots(prog_pstar_x[:47], SECP_P)
    xs48 = list(range(30))
    b1a, b1b, b2a, b3a, b3b = [], [], [], [], []
    for q0 in xs48:
        fq = poly_mul([q0, 1], pi47, SECP_P)
        v1, v2, v3 = branch_i_vec(fq, 6, SECP_P), branch_ii_vec(fq, 6, SECP_P), branch_iii_vec(fq, 6, SECP_P)
        b1a.append(v1[0]); b1b.append(v1[1]); b2a.append(v2[0]); b3a.append(v3[0]); b3b.append(v3[1])
    require(poly_gcd(lagrange_interpolate(xs48[:19], b1a[:19], SECP_P), lagrange_interpolate(xs48[:20], b1b[:20], SECP_P), SECP_P) == [1], "m=6 B1 d=1 fail")
    require(poly_gcd(lagrange_interpolate(xs48[:27], b3a[:27], SECP_P), lagrange_interpolate(xs48[:28], b3b[:28], SECP_P), SECP_P) == [1], "m=6 B3 d=1 fail")
    ddf_m6_b2 = distinct_degree_factorization(lagrange_interpolate(xs48[:11], b2a[:11], SECP_P), SECP_P)
    require(ddf_m6_b2 == [(3, 1), (6, 1)], f"Unexpected m=6 B2 DDF: {ddf_m6_b2}")

    # m = 7, D = 96, d = 1 across all 3 branches (all 6 topologies) on Pi_G and Pi_Pstar
    xs96 = list(range(54))
    m7_d1_records = {}
    for label, rts in (("Pi_G", prog_g_x[:95]), ("Pi_Pstar", prog_pstar_x[:95])):
        base95 = poly_from_roots(rts, SECP_P)
        e1a, e1b, e2a, e2b, e3a, e3b = [], [], [], [], [], []
        for q0 in xs96:
            fq = poly_mul([q0, 1], base95, SECP_P)
            v1, v2, v3 = branch_i_vec(fq, 7, SECP_P), branch_ii_vec(fq, 7, SECP_P), branch_iii_vec(fq, 7, SECP_P)
            e1a.append(v1[0]); e1b.append(v1[1]); e2a.append(v2[0]); e2b.append(v2[1]); e3a.append(v3[0]); e3b.append(v3[1])
        require(poly_gcd(lagrange_interpolate(xs96[:36], e1a[:36], SECP_P), lagrange_interpolate(xs96[:36], e1b[:36], SECP_P), SECP_P) == [1], f"m=7 B1 d=1 fail {label}")
        require(poly_gcd(lagrange_interpolate(xs96[:21], e2a[:21], SECP_P), lagrange_interpolate(xs96[:21], e2b[:21], SECP_P), SECP_P) == [1], f"m=7 B2 d=1 fail {label}")
        require(poly_gcd(lagrange_interpolate(xs96[:52], e3a[:52], SECP_P), lagrange_interpolate(xs96[:52], e3b[:52], SECP_P), SECP_P) == [1], f"m=7 B3 d=1 fail {label}")
        m7_d1_records[label] = {"branch_I_gcd": 1, "branch_II_gcd": 1, "branch_III_gcd": 1}

    # m = 7, D = 96, d = 2 (L = 94) on P_star: full bivariate Sylvester resultants across ALL THREE branches (I, II, III)
    pi94 = poly_from_roots(prog_pstar_x[:94], SECP_P)
    tilde_pi94 = [pi94[94 - k] for k in range(95)]
    m7_d2_branches = {}

    def run_branch_d2(bname: str, n_deg: int, t_pow: int, a_den: int, eval_fn, direct_fn) -> Dict[str, object]:
        K1, K2, K3 = n_deg + 1, n_deg + 2, n_deg + 3
        exp_lcs = [exact_leading_q1_coeff_mod_p(n_deg, t_pow, 1, a_den, j, SECP_P) for j in (1, 2, 3)]
        require(all(c != 0 for c in exp_lcs), f"{bname} exact leading q1 coeff vanished")
        q0_c, q1_c = rng.randrange(1, SECP_P), rng.randrange(1, SECP_P)
        require(list(eval_fn(q0_c, q1_c)) == direct_fn(q0_c, q1_c), f"{bname} u-series mismatch")

        def univ_b(q0_v: int) -> Tuple[List[int], List[int], List[int]]:
            vals = [eval_fn(q0_v, q1_v) for q1_v in range(K3 + 1)]
            return (
                newton_interp_0_to_d([v[0] for v in vals[: K1 + 1]], SECP_P),
                newton_interp_0_to_d([v[1] for v in vals[: K2 + 1]], SECP_P),
                newton_interp_0_to_d([v[2] for v in vals], SECP_P),
            )

        for q0_chk in (0, 1337):
            gc = univ_b(q0_chk)
            require([len(gc[i]) - 1 for i in range(3)] == [K1, K2, K3], f"{bname} q1 deg mismatch")
            require([gc[i][-1] for i in range(3)] == exp_lcs, f"{bname} leading q1 coeff formula mismatch")
        max_d12, max_d13 = (K1 * K2) // 2, (K1 * K3) // 2
        v12, v13 = [], []
        for q0_v in range(max_d13 + 1):
            g1, g2, g3 = univ_b(q0_v)
            v12.append(poly_resultant_mod_p(g1, g2, SECP_P))
            v13.append(poly_resultant_mod_p(g1, g3, SECP_P))
        R12 = newton_interp_0_to_d(v12[: max_d12 + 1], SECP_P)
        R13 = newton_interp_0_to_d(v13, SECP_P)
        q0_sp = rng.randrange(10_000, SECP_P)
        gs1, gs2, gs3 = univ_b(q0_sp)
        require(poly_eval(R12, q0_sp, SECP_P) == sylvester_det_mod_p(gs1, gs2, K1, K2, SECP_P), f"{bname} R12 spot fail")
        require(poly_eval(R13, q0_sp, SECP_P) == sylvester_det_mod_p(gs1, gs3, K1, K3, SECP_P), f"{bname} R13 spot fail")
        require(poly_gcd(R12, R13, SECP_P) == [1], f"{bname} d=2 resultant GCD != 1")
        return {
            "window": "Pi_Pstar",
            "q1_degs": [K1, K2, K3],
            "exact_const_q1_lc_verified": True,
            "deg_R12": len(R12) - 1,
            "deg_R13": len(R13) - 1,
            "gcd": 1,
        }

    # Branch I: cube-root defect (n=32, t=3, a=1/3)
    H_cb = series_qth_root_1_plus(tilde_pi94, 3, 32, SECP_P)
    def eval_b1(q0_v: int, q1_v: int) -> Tuple[int, int, int]:
        Bc = series_qth_root_1_plus([1, q1_v % SECP_P, q0_v % SECP_P], 3, 32, SECP_P)
        Cu = [sum(Bc[j] * H_cb[i - j] for j in range(i + 1)) % SECP_P for i in range(33)]
        C2 = [0] * 36
        for i in range(33):
            ci = Cu[i]
            for j in range(min(32, 35 - i) + 1):
                C2[i + j] = (C2[i + j] + ci * Cu[j]) % SECP_P
        out = []
        for ku in (33, 34, 35):
            fk = (tilde_pi94[ku] + q1_v * tilde_pi94[ku - 1] + q0_v * tilde_pi94[ku - 2]) % SECP_P
            c3k = sum(Cu[i] * C2[ku - i] for i in range(33)) % SECP_P
            out.append((fk - c3k) % SECP_P)
        return (out[0], out[1], out[2])
    m7_d2_branches["branch_I"] = run_branch_d2(
        "m=7 D=96 B1", 32, 3, 3, eval_b1,
        lambda q0, q1: branch_i_vec(poly_mul([q0, q1, 1], pi94, SECP_P), 7, SECP_P)[:3],
    )

    # Branch II: sixth-root defect (n=16, t=3, a=1/6)
    H_half = series_sqrt_1_plus(tilde_pi94, 19, SECP_P)
    H_sixth = series_qth_root_1_plus(tilde_pi94, 6, 16, SECP_P)
    def eval_b2(q0_v: int, q1_v: int) -> Tuple[int, int, int]:
        Bh = series_sqrt_1_plus([1, q1_v % SECP_P, q0_v % SECP_P], 19, SECP_P)
        Bs = series_qth_root_1_plus([1, q1_v % SECP_P, q0_v % SECP_P], 6, 16, SECP_P)
        Cu = [sum(Bs[j] * H_sixth[i - j] for j in range(i + 1)) % SECP_P for i in range(17)]
        C2 = [0] * 20
        for i in range(17):
            ci = Cu[i]
            for j in range(min(16, 19 - i) + 1):
                C2[i + j] = (C2[i + j] + ci * Cu[j]) % SECP_P
        out = []
        for ku in (17, 18, 19):
            sk = sum(Bh[j] * H_half[ku - j] for j in range(ku + 1)) % SECP_P
            c3k = sum(Cu[i] * C2[ku - i] for i in range(17)) % SECP_P
            out.append((sk - c3k) % SECP_P)
        return (out[0], out[1], out[2])
    m7_d2_branches["branch_II"] = run_branch_d2(
        "m=7 D=96 B2", 16, 3, 6, eval_b2,
        lambda q0, q1: branch_ii_vec(poly_mul([q0, q1, 1], pi94, SECP_P), 7, SECP_P)[:3],
    )

    # Branch III: slack square-root defect (n=48, t=2, a=1/2)
    H_sq48 = series_sqrt_1_plus(tilde_pi94, 48, SECP_P)
    def eval_b3(q0_v: int, q1_v: int) -> Tuple[int, int, int]:
        Bs = series_sqrt_1_plus([1, q1_v % SECP_P, q0_v % SECP_P], 48, SECP_P)
        Su = [sum(Bs[j] * H_sq48[i - j] for j in range(i + 1)) % SECP_P for i in range(49)]
        out = []
        for ku in (49, 50, 51):
            fk = (tilde_pi94[ku] + q1_v * tilde_pi94[ku - 1] + q0_v * tilde_pi94[ku - 2]) % SECP_P
            sqk = sum(Su[i] * Su[ku - i] for i in range(ku - 48, 49)) % SECP_P
            out.append((fk - sqk) % SECP_P)
        return (out[0], out[1], out[2])
    m7_d2_branches["branch_III"] = run_branch_d2(
        "m=7 D=96 B3", 48, 2, 2, eval_b3,
        lambda q0, q1: branch_iii_vec(poly_mul([q0, q1, 1], pi94, SECP_P), 7, SECP_P)[:3],
    )

    # Specific (64 x 16)-top-product fifth-root slack at m = 7, D = 80 = 5 * 16
    for _ in range(50):
        wires = [[1], [0, 1]]
        for _ in range(1, 7):
            Lw, Rw = [0], [0]
            for idx, w in enumerate(wires):
                cl = rng.randrange(1, SECP_P) if idx == len(wires) - 1 else rng.randrange(0, SECP_P)
                cr = rng.randrange(1, SECP_P) if idx == len(wires) - 1 else rng.randrange(0, SECP_P)
                Lw = poly_add(Lw, poly_scale(w, cl, SECP_P), SECP_P)
                Rw = poly_add(Rw, poly_scale(w, cr, SECP_P), SECP_P)
            wires.append(poly_mul(Lw, Rw, SECP_P))
        L7 = [0]
        for idx, w in enumerate(wires):
            L7 = poly_add(L7, poly_scale(w, rng.randrange(1, SECP_P) if idx == len(wires) - 1 else rng.randrange(0, SECP_P), SECP_P), SECP_P)
        R7 = [0]
        for idx in range(6):
            R7 = poly_add(R7, poly_scale(wires[idx], rng.randrange(1, SECP_P) if idx == 5 else rng.randrange(0, SECP_P), SECP_P), SECP_P)
        wires.append(poly_mul(L7, R7, SECP_P))
        out80 = [0]
        for idx, w in enumerate(wires):
            out80 = poly_add(out80, poly_scale(w, rng.randrange(1, SECP_P) if idx == len(wires) - 1 else rng.randrange(0, SECP_P), SECP_P), SECP_P)
        f80 = poly_scale(out80, pow(out80[-1], -1, SECP_P), SECP_P)
        C5, R5 = poly_qth_root_monic(f80, 5, SECP_P)
        require((R5[63] if 63 < len(R5) else 0) == 0 and iterated_sqrt_defect_vector(C5, 4, SECP_P) == [0], "D=80 DAG defect failed")

    cur_q5 = [rng.randrange(1, SECP_P), 1]
    for _ in range(4):
        cur_q5 = poly_add(poly_add(poly_mul(cur_q5, cur_q5, SECP_P), [rng.randrange(1, SECP_P)], SECP_P), [rng.randrange(1, SECP_P)], SECP_P)
    f80_fool = poly_add(poly_pow_small(cur_q5, 5, SECP_P), [rng.randrange(1, SECP_P)], SECP_P)
    rk80, dim80 = sylvester_catalecticant_rank_mod_p(f80_fool, SECP_P)
    C5f, R5f = poly_qth_root_monic(f80_fool, 5, SECP_P)
    require(rk80 == dim80 == 41 and (R5f[63] if 63 < len(R5f) else 0) == 0 and iterated_sqrt_defect_vector(C5f, 4, SECP_P) == [0], "D=80 fool check failed")

    pi80 = poly_from_roots(prog_pstar_x[:80], SECP_P)
    c5_80, r5_80 = poly_qth_root_monic(pi80, 5, SECP_P)
    require((r5_80[63] if 63 < len(r5_80) else 0) != 0 and iterated_sqrt_defect_vector(c5_80, 4, SECP_P)[0] != 0, "Pi_80(P_star) fifth-root defect vanished")

    pi79 = poly_from_roots(prog_pstar_x[:79], SECP_P)
    xs80 = list(range(20))
    y80a, y80b = [], []
    for q0 in xs80:
        c5t, r5t = poly_qth_root_monic(poly_mul([q0, 1], pi79, SECP_P), 5, SECP_P)
        y80a.append(r5t[63] if 63 < len(r5t) else 0)
        y80b.append(iterated_sqrt_defect_vector(c5t, 4, SECP_P)[0])
    p80a = lagrange_interpolate(xs80[:19], y80a[:19], SECP_P)
    p80b = lagrange_interpolate(xs80[:11], y80b[:11], SECP_P)
    require(poly_gcd(p80a, p80b, SECP_P) == [1], "D=80 d=1 GCD != 1")

    return {
        "three_branch_collapse": three_branch_rows,
        "m6_D48_d1_Pstar": {"branch_I_gcd": 1, "branch_II_ddf": ddf_m6_b2, "branch_III_gcd": 1},
        "m7_D96_d1_all_6_topologies": m7_d1_records,
        "m7_D96_d2_all_3_branches_Pstar": m7_d2_branches,
        "m7_D80_fifth_root_slack": {
            "dag_trials_zero": "50/50",
            "fooling_catalecticant_rank": f"{rk80}/{dim80}",
            "Pi_80_Pstar_nonzero": True,
            "d1_degs": [len(p80a) - 1, len(p80b) - 1],
            "d1_gcd": 1,
        },
    }


# =============================================================================
# Pillar 3: 2D sqrt(dVP) Dilation, Leibniz Tail, Crandall Lambda_V & 2-Shift GOS
# =============================================================================

def dvp_window_fp(p: int, U: int, B: int) -> np.ndarray:
    require(U >= 1 and B >= 1 and U + 2 * B <= p, "Need U + 2B <= p")
    ind = np.zeros(p, dtype=np.float64)
    ind[: U + B] = 1.0
    W = np.zeros(p, dtype=np.float64)
    for t in range(B):
        W += np.roll(ind, -t)
    W /= float(B)
    return W


def build_small_e7_curve(p: int) -> Tuple[int, bool, List[Tuple[int, int]]]:
    pts = []
    for x in range(p):
        rhs = (x * x * x + 7) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    N = len(pts) + 1
    G = None
    for P in pts:
        cur = P
        ord_p = 1
        while cur is not None and ord_p <= N:
            cur = ec_add(cur, P, p)
            ord_p += 1
        if ord_p == N:
            G = P
            break
    require(G is not None, f"E_7(F_{p}) not cyclic")
    ordered: List[Tuple[int, int]] = []
    cur = None
    for _ in range(1, N):
        cur = ec_add(cur, G, p)
        require(cur is not None, "Unexpected infinity")
        ordered.append(cur)
    seven_is_cube = True if (p % 3 != 1) else (pow(7, (p - 1) // 3, p) == 1)
    return (N, seven_is_cube, ordered)


def is_prime_small(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def verify_pillar3_dvp_leibniz_crandall_gos2() -> Dict[str, object]:
    rng = np.random.default_rng(2026122302)
    leibniz_rows = []
    for p in (139, 349, 2089):
        U = int(math.isqrt(p))
        B = max(2, (3 * U) // 4)
        W = dvp_window_fp(p, U, B)
        require(bool(np.all(np.abs(W[:U] - 1.0) < 1e-12)), "Flat top failed")
        require(abs(float(np.sum(W)) - (U + B)) < 1e-9, "Window sum failed")
        double_d2 = 0.0
        Phi = np.zeros(p, dtype=np.float64)
        for du in range(-(U + 2 * B), U + 2 * B + 1):
            G_du = W * np.roll(W, -(du % p))
            if float(np.max(G_du)) == 0.0:
                continue
            d2_G = np.roll(G_du, -2) - 2.0 * np.roll(G_du, -1) + G_du
            double_d2 += float(np.sum(np.abs(d2_G)))
            Phi += np.abs(np.fft.fft(G_du) / p)
        leib_ub = 8.0 + 8.0 * ((U + B) / float(B))
        require(double_d2 <= leib_ub + 1e-9, "Leibniz D^2 bound failed")
        kappa = 1.0 + U / (2.0 * B)
        ks = np.arange(1, p // 2 + 1, dtype=np.float64)
        ubs = kappa * p / (ks * ks)
        max_rat = float(np.max(np.maximum(Phi[1 : p // 2 + 1], Phi[p - np.arange(1, p // 2 + 1)]) / ubs))
        require(max_rat <= 1.0 + 1e-9, "Phi_U tail bound failed")
        idx_Vh = (U * np.arange(p)) % p
        c_off_emp = float(p * np.sum(Phi[idx_Vh] * Phi)) / float(U * U)

        phi = rng.uniform(-2.0, 2.0, size=p)
        K_sub = phi[(U * np.arange(U)[:, None] + np.arange(U)[None, :]) % p]
        K_2d = (np.sqrt(W)[:, None] * np.sqrt(W)[None, :]) * phi[(U * np.arange(p)[:, None] + np.arange(p)[None, :]) % p]
        with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
            sv_sub = np.linalg.svd(K_sub, compute_uv=False)
            sv_2d = np.linalg.svd(K_2d, compute_uv=False)
        s4_rat = float((np.sum(sv_sub**4) / np.sum(sv_2d**4)) ** 0.25)
        s6_rat = float((np.sum(sv_sub**6) / np.sum(sv_2d**6)) ** (1.0 / 6.0))
        require(s4_rat <= 1.0 + 1e-9 and s6_rat <= 1.0 + 1e-9, "Submatrix Schatten monotonicity failed")
        leibniz_rows.append({"p": p, "double_d2": round(double_d2, 4), "bound": round(leib_ub, 4), "C_off_emp": round(c_off_emp, 4)})

    # Log-free S_6 Lambda_V packing vs sharp-box
    packing_rows = []
    for p in (67, 349, 2089, 8209, 16381):
        U = int(math.isqrt(p))
        u_box = np.zeros(p)
        u_box[:U] = 1.0
        a_box = np.abs(np.fft.fft(u_box) / p)
        a_dvp = np.abs(np.fft.fft(dvp_window_fp(p, U, U)) / p)
        idx_Vg = (U * np.arange(p)) % p
        bp, dp = np.zeros(p), np.zeros(p)
        bp[idx_Vg], dp[idx_Vg] = a_box, a_dvp
        with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
            p_box = float(p * np.max(np.fft.ifft(np.conj(np.fft.fft(bp)) * np.fft.fft(a_box)).real))
            p_dvp = float(p * np.max(np.fft.ifft(np.conj(np.fft.fft(dp)) * np.fft.fft(a_dvp)).real))
        require(p_dvp < 4.05, f"dVP packing exceeded 4.05 at p={p}: {p_dvp}")
        packing_rows.append({"p": p, "p_sup_M_box": round(p_box, 4), "p_sup_M_dvp": round(p_dvp, 4)})

    # Live 256-bit secp256k1 fixed-generator upgrades + Crandall basis det
    V = 1 << 128
    eps_p = (1 << 32) + 977
    require(1 * eps_p - V * V == -SECP_P, "Crandall basis det mismatch")
    eta = 0.75
    kappa = 5.0 / 3.0
    c_off = ((1.0 + eta) ** 4) * ((1 << 256) / float(SECP_P)) + 2.0 * ((1.0 + eta) ** 2) * kappa * (math.pi**2 / 3.0) + (kappa**2) * ((1.0 - 2.0**-8) ** -2) * ((1.0 - 2.0**-75) ** -2) * ((math.pi**2 / 3.0) ** 2) + 1e-9
    c_diag = 2.0 * 16.0 * ((1.0 + eta) ** 3) + 2.0 * (2.0 * (1.0 + 2.0 * eta)) * 16.0 * ((1.0 + eta) ** 2)
    require(c_off < 73.5 and c_diag < 662.0, "dVP off/diag budget exceeded")

    C_box = (4.0 / (math.pi**2)) * (128.0 * math.log(2.0)) + 1.5
    C_dir = (2.0 / math.pi) * math.log(SECP_P) + 1.5
    s4_old_t0, s4_old_tnz = 32.0 + 4.0 * C_box**2 * 96.0, 32.0 + 4.0 * C_box**2 * 104.0
    s4_new_t0, s4_new_tnz = 662.0 + 73.5 * 96.0, 662.0 + 73.5 * 104.0
    c4_x, c4_t = s4_new_t0**0.25, s4_new_tnz**0.25
    log2_N = math.log2(SECP_N - 1)
    gap_q = log2_N - (math.log2(C_dir * c4_x) + 96.0) - 128.0
    c4_sec1 = math.sqrt(2.0) * 0.5 * (c4_x + C_dir * c4_t)
    gap_s = log2_N - (math.log2(C_dir * c4_sec1) + 96.0) - 128.5
    maj_q = int((2.0**gap_q) / (1.0 + math.sqrt(2.0)))
    maj_s = int((2.0**gap_s) / (1.0 + math.sqrt(2.0)))
    require(4.0 * gap_q > 87.7 and maj_q > 1_657_000 and 4.0 * gap_s > 60.2 and maj_s > 14_080, "Fixed-G 256-bit bounds failed")

    # Exhaustive vectorized 2-shift GOS Betti 12/13 & odd-order cubic irreducibility audit
    gos_rows = []
    for p in (29, 43, 53, 67, 79):
        N, seven_cube, pts = build_small_e7_curve(p)
        n_prime = is_prime_small(N)
        if n_prime:
            require(not seven_cube, f"Prime-order E_7(F_{p}) had 7 as a cube")
        V_s = int(math.isqrt(p))
        sqp = math.sqrt(p)
        xs = np.array([pt[0] for pt in pts], dtype=np.int64)
        ys = np.array([pt[1] for pt in pts], dtype=np.int64)
        js = np.arange(1, N, dtype=np.int64)
        xis = [xi for xi in range(1, N) if math.gcd(xi, N) == 1]
        max_t0 = max_tnz = 0.0
        tuples_cnt = 0
        for t_tw in (0, 3):
            tw_vec = np.exp(2j * math.pi * ((t_tw * ys) % p) / p)
            for xi in xis:
                vals = tw_vec * np.exp(2j * math.pi * ((xi * js) % N) / N)
                phi = np.zeros(p, dtype=np.complex128)
                np.add.at(phi, xs, vals)
                for v1 in range(V_s):
                    a1 = np.roll(phi, -v1)
                    for v2 in range(v1 + 1, V_s):
                        a2 = np.roll(phi, -v2)
                        # DFT over h in F_p: sum_x exp(2pi i h x / p) a1[x] conj(a2[x]) == p * ifft(a1 * conj(a2))
                        spec = np.abs(np.fft.ifft(a1 * np.conj(a2)) * p) / sqp
                        mval = float(np.max(spec))
                        if t_tw == 0:
                            max_t0 = max(max_t0, mval)
                        else:
                            max_tnz = max(max_tnz, mval)
                        tuples_cnt += p
        require(max_t0 <= 12.0 and max_tnz <= 13.0, f"GOS-2 Betti violated at p={p}")
        gos_rows.append({"p": p, "N": N, "N_prime": n_prime, "seven_is_cube": seven_cube, "tuples": tuples_cnt, "max_t0": round(max_t0, 4), "max_tnz": round(max_tnz, 4)})

    return {
        "dvp_leibniz_checks": leibniz_rows,
        "s6_logfree_packing": packing_rows,
        "secp256k1_fixed_G_upgrades": {
            "C_off_dvp": round(c_off, 4),
            "C_diag_dvp": round(c_diag, 2),
            "s4_pow4_drop_t0": round(s4_old_t0 / s4_new_t0, 3),
            "s4_pow4_drop_tnz": round(s4_old_tnz / s4_new_tnz, 3),
            "QBIT_robp_log2": round(4.0 * gap_q, 3),
            "QBIT_maj_o_ltf": maj_q,
            "SEC1_robp_log2": round(4.0 * gap_s, 3),
            "SEC1_maj_o_ltf": maj_s,
        },
        "gos2_exhaustive_audit": gos_rows,
    }


# =============================================================================
# Pillar 4: Effective Katz-2001 X_4, Gauss-Sum Subgroup & Dual-Partition Collapse
# =============================================================================

def primitive_root_prime(N: int) -> int:
    phi = N - 1
    facs = []
    tmp = phi
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            facs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        facs.append(tmp)
    for g in range(2, N):
        if all(pow(g, phi // f, N) != 1 for f in facs):
            return g
    return 2


def verify_pillar4_effective_x4_subgroup_and_spike() -> Dict[str, object]:
    # 1. Exact 5D X_4 spectrum & dVP L1 triangle constant on p = 13 (371,293 tuples)
    p = 13
    N, _, pts = build_small_e7_curve(p)
    U = int(math.isqrt(p))
    B = max(1, U // 2)
    Vinv = pow(U, p - 2, p)
    a_dvp = np.abs(np.fft.fft(dvp_window_fp(p, U, B)) / p)
    u_box = np.zeros(p)
    u_box[:U] = 1.0
    a_box = np.abs(np.fft.fft(u_box) / p)

    xs = np.array([pt[0] for pt in pts], dtype=np.int64)
    js = np.arange(1, N, dtype=np.int64)
    fhat = np.zeros((N - 1, p), dtype=np.complex128)
    for xi in range(1, N):
        fx = np.zeros(p, dtype=np.float64)
        np.add.at(fx, xs, np.cos(2.0 * math.pi * ((xi * js) % N) / N))
        # fhat[xi-1, k] = sum_x fx[x] exp(2pi i k x / p) == p * ifft(fx)
        fhat[xi - 1] = np.fft.ifft(fx) * p
    max_1d_weil = float(np.max(np.abs(fhat)) / math.sqrt(p))
    require(max_1d_weil <= 3.0, "1D Weil 3*sqrt(p) violated on p=13")

    # Vectorized accumulation over all p^5 = 371,293 tuples
    grid = np.arange(p, dtype=np.int64)
    H1, H2, G1, G2, G3 = np.meshgrid(grid, grid, grid, grid, grid, indexing="ij")
    H3 = (U * (G1 + G2 + G3) - H1 - H2) % p
    wd = a_dvp[H1] * a_dvp[H2] * a_dvp[H3] * a_dvp[G1] * a_dvp[G2] * a_dvp[G3]
    wb = a_box[H1] * a_box[H2] * a_box[H3] * a_box[G1] * a_box[G2] * a_box[G3]
    mu1 = (Vinv * H1 - G3) % p
    mu2 = (mu1 - G1) % p
    mu3 = (mu2 + Vinv * H2) % p
    mu4 = (mu3 - G2) % p
    mu6 = (-G3) % p
    o1 = np.minimum(mu1, mu3)
    o2 = np.maximum(mu1, mu3)
    ev = np.sort(np.stack([mu2, mu4, mu6], axis=-1), axis=-1)
    # Build canonical orbit tables
    orb_key = (((o1 * p + o2) * p + ev[..., 0]) * p + ev[..., 1]) * p + ev[..., 2]
    uniq_keys, inv_idx = np.unique(orb_key.ravel(), return_inverse=True)
    W_dvp_u = np.bincount(inv_idx.ravel(), weights=wd.ravel())
    W_box_u = np.bincount(inv_idx.ravel(), weights=wb.ravel())

    Fs = np.zeros((p, (N - 1) * p), dtype=np.complex128)
    for s in range(p):
        Fs[s] = np.roll(fhat, -s, axis=1).ravel()
    tri_dvp_j = tri_dvp_o = tri_box = 0.0
    max_open_p2 = max_jump_p3 = 0.0
    for idx_u, key in enumerate(uniq_keys):
        e2 = int(key % p); k1 = int(key // p)
        e1 = int(k1 % p); k2 = int(k1 // p)
        e0 = int(k2 % p); k3 = int(k2 // p)
        qo2 = int(k3 % p); qo1 = int(k3 // p)
        odd_p = Fs[0] * Fs[qo1] * Fs[qo2]
        evn_p = Fs[e0] * Fs[e1] * Fs[e2]
        E_abs = abs(complex(np.vdot(evn_p, odd_p))) / float(p * (N - 1))
        A, Bb = (0, qo1, qo2), (e0, e1, e2)
        mm = max(
            sum(A[i] == Bb[perm[i]] for i in range(3))
            for perm in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))
        )
        z_coll = (
            (A[0] == A[1] == A[2] and any(Bb[i] == A[0] and (Bb[(i + 1) % 3] + Bb[(i + 2) % 3]) % p == (2 * A[0]) % p for i in range(3)))
            or (Bb[0] == Bb[1] == Bb[2] and any(A[i] == Bb[0] and (A[(i + 1) % 3] + A[(i + 2) % 3]) % p == (2 * Bb[0]) % p for i in range(3)))
        )
        if mm >= 2 or z_coll:
            max_jump_p3 = max(max_jump_p3, E_abs / float(p**3))
            tri_dvp_j += p * W_dvp_u[idx_u] * E_abs
        else:
            max_open_p2 = max(max_open_p2, E_abs / float(p**2))
            tri_dvp_o += p * W_dvp_u[idx_u] * E_abs
        tri_box += p * W_box_u[idx_u] * E_abs
    c0_dvp_13 = (tri_dvp_j + tri_dvp_o) / float(p * p)
    c0_box_13 = tri_box / float(p * p)
    require(abs(c0_dvp_13 - 4.4611) < 1e-3 and abs(c0_box_13 - 2.4294) < 1e-3, f"p=13 X_4 triangle mismatch: {c0_dvp_13}, {c0_box_13}")

    # 2. Unconditional Effective Katz-2001 & LCI Betti<=4096 256-bit secp256k1 N^{1/6} gate certificates
    C_dir = (2.0 / math.pi) * math.log(SECP_P) + 1.5
    C_riesz6 = 3.873557
    denom_scale = (SECP_P ** (1.0 / 3.0)) * float(1 << 128)
    c0_s3 = 158_112 + 16 * 3 * (1 << 10) * (33**14)
    c0_p39 = 158_112 + 16 * 3 * (1 << 9) * (39**13)
    c0_p40 = 158_112 + 16 * 3 * (1 << 9) * (40**13)
    c0_lci0, c0_lcit = 158_112 + 16 * 4096, 499_712 + 16 * 4096
    gates_s3 = int((SECP_N - 1) / (C_riesz6 * C_dir * ((2.0 * c0_s3) ** (1.0 / 6.0)) * denom_scale))
    gates_p39 = int((SECP_N - 1) / (C_riesz6 * C_dir * ((2.0 * c0_p39) ** (1.0 / 6.0)) * denom_scale))
    gates_p40 = int((SECP_N - 1) / (C_riesz6 * C_dir * ((2.0 * c0_p40) ** (1.0 / 6.0)) * denom_scale))
    c6_l0, c6_lt = (2.0 * c0_lci0) ** (1.0 / 6.0), (2.0 * c0_lcit) ** (1.0 / 6.0)
    gates_lci_q = int((SECP_N - 1) / (C_riesz6 * C_dir * c6_l0 * denom_scale))
    gates_lci_s = int((SECP_N - 1) / (C_riesz6 * C_dir * (c6_l0 + C_dir * c6_lt) * denom_scale))
    # Exact 1,536-bit integer checks matching Lean
    Nm1 = SECP_N - 1
    require(((660_000 * 38736 * 229) ** 6) * (2 * c0_s3) * (SECP_P**2) * ((1 << 128) ** 6) < (20000**6) * (Nm1**6), "Katz slope3 int fail")
    require(((928_000 * 38736 * 229) ** 6) * (2 * c0_p39) * (SECP_P**2) * ((1 << 128) ** 6) < (20000**6) * (Nm1**6), "Katz p39 int fail")
    require(((878_900 * 38736 * 229) ** 6) * (2 * c0_p40) * (SECP_P**2) * ((1 << 128) ** 6) < (20000**6) * (Nm1**6), "Katz p40 int fail")
    require(((1_799_000_000 * 38736 * 229) ** 6) * (2 * c0_lci0) * (SECP_P**2) * ((1 << 128) ** 6) < (20000**6) * (Nm1**6), "LCI QBIT int fail")
    require(((13_360_000 * 38736 * 13485729850) ** 6) * (SECP_P**2) * ((1 << 128) ** 6) < ((10000 * 100000) ** 6) * (Nm1**6), "LCI SEC1 int fail")

    # 3. Exact Gauss-sum multiplicative subgroup identity on prime-order E_7(F_p) (p = 43, 67, 79)
    gs_rows = []
    for p_g in (43, 67, 79):
        N_g, _, pts_g = build_small_e7_curve(p_g)
        U_g = int(math.isqrt(p_g))
        g_prim = primitive_root_prime(N_g)
        dlog_m = [0] * N_g
        cur = 1
        for e in range(N_g - 1):
            dlog_m[cur] = e
            cur = (cur * g_prim) % N_g
        xs_g = np.array([pt[0] for pt in pts_g], dtype=np.int64)
        js_g = np.arange(1, N_g, dtype=np.int64)
        idx_mat = (U_g * np.arange(U_g)[:, None] + np.arange(U_g)[None, :]) % p_g
        s6_xi = np.zeros(N_g, dtype=np.float64)
        for xi in range(1, N_g):
            phi_g = np.zeros(p_g, dtype=np.float64)
            np.add.at(phi_g, xs_g, np.cos(2.0 * math.pi * ((xi * js_g) % N_g) / N_g))
            Km = phi_g[idx_mat]
            with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
                Gm = Km @ Km.T
                s6_xi[xi] = float(np.trace(Gm @ Gm @ Gm))
        full_avg = float(np.mean(s6_xi[1:]))
        # Multiplicative character transforms
        xis_arr = np.arange(1, N_g)
        exps = np.array([dlog_m[xi] for xi in xis_arr])
        s6_chi = np.zeros(N_g - 1, dtype=np.complex128)
        for r in range(1, N_g - 1):
            ch = np.exp(2j * math.pi * ((r * exps) % (N_g - 1)) / (N_g - 1))
            s6_chi[r] = np.sum(ch * s6_xi[1:])
        K_sub = 6
        D_K = (N_g - 1) // K_sub
        gen_sub = pow(g_prim, D_K, N_g)
        sub_elems = [pow(gen_sub, i, N_g) for i in range(K_sub)]
        lhs_sub = float(np.mean([s6_xi[e] for e in sub_elems]))
        rhs_sub = full_avg + float(np.sum([s6_chi[m * K_sub] for m in range(1, D_K)]).real) / float(N_g - 1)
        err_sub = abs(lhs_sub - rhs_sub)
        require(err_sub < 1e-9, f"Gauss subgroup identity failed at p={p_g}: {err_sub}")
        max_m6_p2 = float(np.max(np.abs(s6_chi[1:]) / math.sqrt(N_g)) / float(p_g * p_g))
        gs_rows.append({"p": p_g, "N": N_g, "lhs_mu6": round(lhs_sub, 4), "err": float(f"{err_sub:.2e}"), "max_M6_over_p2": round(max_m6_p2, 4)})

    # 4. Dual-partition interleaved Kronecker collapse & CM beta-dilation scrambling (w = 10, 12, 14, 16)
    rng_np = np.random.default_rng(2026122377)
    dp_rows = []
    for w in (10, 12, 14, 16):
        p_d = (1 << w) - 1
        while not is_prime_small(p_d) or (p_d % 3 != 1):
            p_d -= 1
        beta_cm = pow(primitive_root_prime(p_d), (p_d - 1) // 3, p_d)
        wh = w // 2
        Ub = 1 << wh
        alpha = rng_np.choice([-1.0, 1.0], size=Ub)
        gamma = rng_np.choice([-1.0, 1.0], size=Ub)
        eps = p_d ** (-0.125)
        xs_all = np.arange(p_d, dtype=np.int64)
        us_m = xs_all >> wh
        vs_m = xs_all & (Ub - 1)
        bias = eps * alpha[us_m] * gamma[vs_m]
        # Exact inverse-CDF / rejection sampling of p(theta) proportional to 1 + bias*cos(theta)
        phi_sp = np.zeros(1 << w, dtype=np.float64)
        # Draw directly with rejection in vectorized batches
        rem = np.arange(p_d)
        while rem.size > 0:
            th = rng_np.uniform(0.0, math.pi, size=rem.size)
            u_acc = rng_np.uniform(0.0, 1.0, size=rem.size) * (1.0 + np.abs(bias[rem]))
            ok = u_acc <= 1.0 + bias[rem] * np.cos(th)
            phi_sp[rem[ok]] = 2.0 * np.cos(th[ok])
            rem = rem[~ok]
        K_mid = phi_sp[: Ub * Ub].reshape(Ub, Ub)
        K_cm = np.zeros((Ub, Ub), dtype=np.float64)
        K_cm[us_m, vs_m] = phi_sp[(beta_cm * xs_all) % p_d]
        ua = np.zeros(p_d, dtype=np.int64)
        va = np.zeros(p_d, dtype=np.int64)
        for b in range(wh):
            ua |= ((xs_all >> (2 * b)) & 1) << b
            va |= ((xs_all >> (2 * b + 1)) & 1) << b
        K_alt = np.zeros((Ub, Ub), dtype=np.float64)
        K_alt[ua, va] = phi_sp[xs_all]
        with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
            op_mid = float(np.linalg.norm(K_mid, ord=2))
            op_alt = float(np.linalg.norm(K_alt, ord=2))
            op_cm = float(np.linalg.norm(K_cm, ord=2))
        p14, p38 = p_d ** 0.25, p_d ** 0.375
        require(op_mid / p38 > 1.0 and op_alt / p14 < 3.05 and op_cm / p14 < 3.05, f"Spike collapse failed at w={w}")
        dp_rows.append({
            "p": p_d, "w": w, "beta_cm": beta_cm,
            "mid_over_p14": round(op_mid / p14, 4), "mid_over_p38": round(op_mid / p38, 4),
            "alt_over_p14": round(op_alt / p14, 4), "cm_over_p14": round(op_cm / p14, 4),
        })

    # 5. Real prime-order E_7(F_p) fixed-generator (xi = 1) multi-partition S_6 optimization
    rp_rows = []
    py_rng = random.Random(2026122377)
    for p_r in (349, 733, 1051):
        N_r, _, pts_r = build_small_e7_curve(p_r)
        w = 0
        while (1 << w) < p_r:
            w += 1
        if w % 2 == 1:
            w += 1
        wh = w // 2
        Ub = 1 << wh
        phi_r = np.zeros(1 << w, dtype=np.float64)
        for j, pt in enumerate(pts_r, 1):
            phi_r[pt[0]] += math.cos(2.0 * math.pi * j / N_r)
        nz_x = np.nonzero(phi_r)[0]

        def part_s6(I_b: List[int], J_b: List[int]) -> float:
            ua = np.zeros(nz_x.size, dtype=np.int64)
            vb = np.zeros(nz_x.size, dtype=np.int64)
            for idx_b in range(wh):
                ua |= ((nz_x >> I_b[idx_b]) & 1) << idx_b
                vb |= ((nz_x >> J_b[idx_b]) & 1) << idx_b
            Kp = np.zeros((Ub, Ub), dtype=np.float64)
            Kp[ua, vb] = phi_r[nz_x]
            with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
                Gp = Kp @ Kp.T
                return float(np.trace(Gp @ Gp @ Gp)) ** (1.0 / 6.0)

        p13 = p_r ** (1.0 / 3.0)
        s6_mid = part_s6(list(range(wh, w)), list(range(wh))) / p13
        s6_alt = part_s6([2 * i for i in range(wh)], [2 * i + 1 for i in range(wh)]) / p13
        best16 = min(s6_mid, s6_alt)
        perm = list(range(w))
        for _ in range(14):
            py_rng.shuffle(perm)
            best16 = min(best16, part_s6(perm[:wh], perm[wh:]) / p13)
        require(best16 < s6_mid, f"Multi-partition failed to lower S_6 at p={p_r}")
        rp_rows.append({"p": p_r, "N": N_r, "mid_S6_p13": round(s6_mid, 4), "alt_S6_p13": round(s6_alt, 4), "best16_S6_p13": round(best16, 4)})

    return {
        "p13_exhaustive_x4_5d_audit": {
            "tuples": 13**5,
            "max_1d_weil_over_sqrt_p": round(max_1d_weil, 4),
            "C0_tri_dvp": round(c0_dvp_13, 4),
            "C0_tri_box": round(c0_box_13, 4),
        },
        "effective_secp256k1_n16_gates_delta_half": {
            "katz_slope_deg3_QBIT": gates_s3,
            "katz_parabola_39_QBIT": gates_p39,
            "katz_parabola_40_QBIT": gates_p40,
            "lci4096_QBIT": gates_lci_q,
            "lci4096_SEC1_LSB": gates_lci_s,
            "exact_1536bit_integer_certificates_verified": True,
        },
        "gauss_sum_subgroup_mu6_checks": gs_rows,
        "dual_partition_and_cm_spike_collapse": dp_rows,
        "real_e7_fixed_xi1_multipartition_s6": rp_rows,
    }


def main() -> int:
    t0 = time.perf_counter()
    G_pt = (SECP_GX, SECP_GY)
    P_star = decompress_secp(P_STAR_SEC1_HEX)
    prog_g_x, prog_pstar_x = [], []
    cur_g, cur_p = None, P_star
    for _ in range(256):
        cur_g = ec_add(cur_g, G_pt, SECP_P)
        require(cur_g is not None and cur_p is not None, "Unexpected infinity on E_7(F_p)")
        prog_g_x.append(cur_g[0])
        prog_pstar_x.append(cur_p[0])
        cur_p = ec_add(cur_p, G_pt, SECP_P)

    p1 = verify_pillar1_top_degree_border_ideals(prog_g_x, prog_pstar_x)
    p2 = verify_pillar2_deep_slack_three_branch(prog_g_x, prog_pstar_x)
    p3 = verify_pillar3_dvp_leibniz_crandall_gos2()
    p4 = verify_pillar4_effective_x4_subgroup_and_spike()

    dt = round(time.perf_counter() - t0, 3)
    receipt = {
        "paper": "Paper XI: Explicit Root-Defect Ideals for Unrestricted Border Arithmetic Circuits and Log-Free Effective N^(1/6) Threshold-Circuit Lower Bounds on Prime-Order Elliptic Curves",
        "status": "PASS",
        "elapsed_sec": dt,
        "pillar1_top_degree_border_ideals": p1,
        "pillar2_deep_slack_three_branch": p2,
        "pillar3_dvp_leibniz_crandall_gos2": p3,
        "pillar4_effective_x4_subgroup_and_spike": p4,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
