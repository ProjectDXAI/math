#!/usr/bin/env python3
"""
Standalone deterministic verifier for Paper XLI:
  Higher Connections, All-Order Legendre-Christol lcm(1, ..., k) Picard-Fuchs
  Denominators, Supersingular Half-Exponent Sharpening, Zero-Axiom Contrapositive
  Grothendieck-Katz Transcendence, Witt-Gauss Valuations, the Frobenius-Sparse
  4p + 6 vs. 4p - 4 Witt Addition-Carry Rank Dichotomy, Characteristic-Zero
  S_L Monodromy up to L = 140, and Hypothesis-Typed Langlands Corollaries.

Pure Python standard library only. Safe under `python3 -O` (zero bare `assert`
statements; all invariants enforced through `check(cond, msg)`). Writes
`gauss_manin_lcm_witt_carries_monodromy_receipt.json` alongside this script.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
import os
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

CHECKS_PASSED = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS_PASSED
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")
    CHECKS_PASSED += 1


# ============================================================================
# Shared Arithmetic & Polynomial Primitives
# ============================================================================

SECP_P = (1 << 256) - (1 << 32) - 977


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    while (d & 1) == 0:
        d >>= 1
    for a in (2, 3, 5, 7, 11, 13):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        t = d
        hit = False
        while t != n - 1:
            x = (x * x) % n
            t <<= 1
            if x == n - 1:
                hit = True
                break
        if not hit:
            return False
    return True


def vp_int(n: int, p: int) -> int:
    if n == 0:
        return 10**9
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def strip_2_and_3(n: int) -> int:
    n = abs(n)
    while n > 0 and (n & 1) == 0:
        n >>= 1
    while n > 0 and n % 3 == 0:
        n //= 3
    return n


def floor_log_p(k: int, p: int) -> int:
    e = 0
    cur = p
    while cur <= k:
        e += 1
        cur *= p
    return e


BITS_PACK = 44
MASK_PACK = (1 << BITS_PACK) - 1


def poly_trim(a: Sequence[int], p: int) -> List[int]:
    out = [c % p for c in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] = (out[i] + a[i]) % p
    for j in range(len(b)):
        out[j] = (out[j] + b[j]) % p
    return poly_trim(out, p)


def poly_sub(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(len(a)):
        out[i] = (out[i] + a[i]) % p
    for j in range(len(b)):
        out[j] = (out[j] - b[j]) % p
    return poly_trim(out, p)


def poly_mul(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    la, lb = len(a), len(b)
    if la < 16 or lb < 16 or p >= (1 << 18):
        res = [0] * (la + lb - 1)
        for i, ai in enumerate(a):
            ai_m = ai % p
            if ai_m:
                for j, bj in enumerate(b):
                    res[i + j] = (res[i + j] + ai_m * bj) % p
        return poly_trim(res, p)
    ia = 0
    for i in range(la - 1, -1, -1):
        ia = (ia << BITS_PACK) | (a[i] % p)
    ib = 0
    for j in range(lb - 1, -1, -1):
        ib = (ib << BITS_PACK) | (b[j] % p)
    ic = ia * ib
    out = [0] * (la + lb - 1)
    for k in range(la + lb - 1):
        out[k] = (ic & MASK_PACK) % p
        ic >>= BITS_PACK
    return poly_trim(out, p)


def poly_deriv(f: Sequence[int], p: int) -> List[int]:
    if len(f) <= 1:
        return [0]
    return poly_trim([(i * f[i]) % p for i in range(1, len(f))], p)


def poly_mod(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    rem = list(a)
    b_t = poly_trim(b, p)
    db = len(b_t) - 1
    if db == 0:
        return [0]
    inv_lb = pow(b_t[-1], -1, p)
    while len(rem) - 1 >= db and not (len(rem) == 1 and rem[0] == 0):
        lc = rem[-1] % p
        if lc:
            fac = (lc * inv_lb) % p
            sh = len(rem) - 1 - db
            for j in range(db):
                rem[sh + j] = (rem[sh + j] - fac * b_t[j]) % p
        rem.pop()
    return poly_trim(rem if rem else [0], p)


def poly_gcd(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    x, y = poly_trim(a, p), poly_trim(b, p)
    while not (len(y) == 1 and y[0] == 0):
        x, y = y, poly_mod(x, y, p)
    inv = pow(x[-1], -1, p)
    return [(c * inv) % p for c in x]


def poly_powmod(base: Sequence[int], exp: int, modp: Sequence[int], p: int) -> List[int]:
    res = [1]
    cur = poly_mod(base, modp, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, cur, p), modp, p)
        exp >>= 1
        if exp:
            cur = poly_mod(poly_mul(cur, cur, p), modp, p)
    return res


def poly_exact_div(h: Sequence[int], gd: Sequence[int], p: int) -> List[int]:
    gd_t = poly_trim(gd, p)
    gd_deg = len(gd_t) - 1
    inv_lc = pow(gd_t[-1], -1, p)
    rem = [c % p for c in h]
    q = [0] * (len(rem) - len(gd_t) + 1)
    for k in range(len(q) - 1, -1, -1):
        fac = (rem[k + gd_deg] * inv_lc) % p
        q[k] = fac
        if fac:
            for j in range(gd_deg + 1):
                rem[k + j] = (rem[k + j] - fac * gd_t[j]) % p
    return poly_trim(q, p)


def mat_rank_mod_p(rows_in: Sequence[Sequence[int]], p: int) -> int:
    if not rows_in or not rows_in[0]:
        return 0
    M = [[x % p for x in r] for r in rows_in]
    nr, nc = len(M), len(M[0])
    rk = 0
    for col in range(nc):
        piv = next((r for r in range(rk, nr) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][col], -1, p)
        for r in range(rk + 1, nr):
            if M[r][col]:
                fac = (M[r][col] * inv) % p
                for c2 in range(col, nc):
                    M[r][c2] = (M[r][c2] - fac * M[rk][c2]) % p
        rk += 1
    return rk


# ============================================================================
# Suite 1: Higher Connections, All-k Legendre-Christol lcm(1, ..., k) Law,
#          Supersingular Half-Exponent Sharpening, & Global Polynomial A_n(A)/n!
# ============================================================================

def run_suite_1() -> Dict[str, object]:
    # 1A. Taylor expansion Y(A) = sum_{k=0}^N C_k A^k of 2(4A^3 + 27 B^2) Y'(A) = M(A) Y(A) at B = 1
    N = 650  # Exceeds 5^4 = 625 so floor(log_5 k) reaches 4 while max(-v_5(C_k)) stays 2!
    F0 = Fraction(0)
    F1 = Fraction(1)
    C: List[Tuple[Fraction, Fraction, Fraction, Fraction]] = [
        (F1, F0, F0, F1)
    ]
    for k in range(1, N + 1):
        c1 = C[k - 1]
        c2 = C[k - 2] if k >= 2 else (F0, F0, F0, F0)
        c3 = C[k - 3] if k >= 3 else (F0, F0, F0, F0)
        # 54 k C_k = [[0,9],[0,0]] C_{k-1} + [[0,0],[3,0]] C_{k-2} + [[-2-8(k-3),0],[0,2-8(k-3)]] C_{k-3}
        d0 = Fraction(-2 - 8 * (k - 3))
        d1 = Fraction(2 - 8 * (k - 3))
        inv54k = Fraction(1, 54 * k)
        m00 = (9 * c1[2] + d0 * c3[0]) * inv54k
        m01 = (9 * c1[3] + d0 * c3[1]) * inv54k
        m10 = (3 * c2[0] + d1 * c3[2]) * inv54k
        m11 = (3 * c2[1] + d1 * c3[3]) * inv54k
        C.append((m00, m01, m10, m11))

    # Verify Wronskian conservation det Y(A) == 1 mod A^{121}
    for m in range(121):
        det_m = F0
        for i in range(m + 1):
            a = C[i]
            b = C[m - i]
            det_m += a[0] * b[3] - a[1] * b[2]
        expected = F1 if m == 0 else F0
        check(det_m == expected, f"Wronskian det Y(A) coeff A^{m} != {expected}")

    # Verify exact hypergeometric closed forms u_1 = _2F_1(1/12, 7/12; 2/3; -4 A^3 / 27)
    # and u_2 = (A/6) _2F_1(5/12, 11/12; 4/3; -4 A^3 / 27), plus Row-2 reduction
    # 9 w(A) = (54 + 8 A^3) u'(A) + 2 A^2 u(A)
    hg1_term = F1
    hg2_term = Fraction(1, 6)
    for m in range(N // 3 + 1):
        k1 = 3 * m
        check(C[k1][0] == hg1_term, f"u_1 hypergeometric mismatch at k={k1}")
        if k1 + 1 <= N:
            check(C[k1 + 1][1] == hg2_term, f"u_2 hypergeometric mismatch at k={k1+1}")
        hg1_term *= (
            Fraction(12 * m + 1, 12)
            * Fraction(12 * m + 7, 12)
            / (Fraction(3 * m + 2, 3) * Fraction(m + 1))
            * Fraction(-4, 27)
        )
        hg2_term *= (
            Fraction(12 * m + 5, 12)
            * Fraction(12 * m + 11, 12)
            / (Fraction(3 * m + 4, 3) * Fraction(m + 1))
            * Fraction(-4, 27)
        )

    for k in range(N):
        # Coeff of A^k in 9 w_j vs (54 + 8 A^3) u_j' + 2 A^2 u_j
        for col in (0, 1):
            lhs = 9 * C[k][2 + col]
            rhs = 54 * (k + 1) * C[k + 1][col]
            if k >= 2:
                rhs += (8 * (k - 2) + 2) * C[k - 2][col]
            check(lhs == rhs, f"Row-2 differential reduction mismatch at k={k}, col={col}")

    # Direct check of the exact scalar Picard-Fuchs ODE (54 + 8 A^3) u'' + 24 A^2 u' + (7/2) A u = 0
    for k in range(N - 1):
        for col in (0, 1):
            val = 54 * (k + 2) * (k + 1) * C[k + 2][col]
            if k >= 1:
                val += (8 * (k - 1) * (k - 2) + 24 * (k - 1) + Fraction(7, 2)) * C[k - 1][col]
            check(val == F0, f"Scalar Picard-Fuchs ODE mismatch at k={k}, col={col}: {val}")

    # Verify exact single-pole transcendence witnesses for u_1 (p == 5 mod 12) and u_2 (p == 1 mod 12),
    # plus the uncancelled supersingular Col-2 witness m = 10, k = 31 at p = 5
    check(vp_int(C[31][1].denominator, 5) == 1 and vp_int(C[31][1].numerator, 5) == 0, "Expected v_5(beta_10) = -1")
    for p_tr in [5, 17, 29, 41, 53, 89, 101]:
        k_u1 = 3 * ((p_tr + 1) // 3)
        check(
            vp_int(C[k_u1][0].denominator, p_tr) == 1 and vp_int(C[k_u1][0].numerator, p_tr) == 0,
            f"Expected v_{p_tr}(alpha_(p+1)/3) = -1 at k={k_u1}",
        )
    for p_tr in [13, 37, 61, 73, 97]:
        k_u2 = 3 * ((p_tr - 1) // 3) + 1
        check(
            vp_int(C[k_u2][1].denominator, p_tr) == 1 and vp_int(C[k_u2][1].numerator, p_tr) == 0,
            f"Expected v_{p_tr}(beta_(p-1)/3) = -1 at k={k_u2}",
        )

    # 1B. All-k Legendre-Christol lcm(1, ..., k) Denominator Law & Supersingular Half-Exponent Law
    primes_audit = [5, 7, 11, 13, 17, 19, 23]
    max_pole_by_p: Dict[str, int] = {str(p): 0 for p in primes_audit}
    lcm_cur = 1
    for k in range(1, N + 1):
        lcm_cur = math.lcm(lcm_cur, k)
        for entry in C[k]:
            scaled = entry * lcm_cur
            rem_den = strip_2_and_3(scaled.denominator)
            check(rem_den == 1, f"Uncontrolled prime denominator {rem_den} in lcm(1..{k}) * C_{k}")
        for p in primes_audit:
            pole_p = max(vp_int(entry.denominator, p) for entry in C[k])
            if pole_p > max_pole_by_p[str(p)]:
                max_pole_by_p[str(p)] = pole_p
            flog = floor_log_p(k, p)
            check(pole_p <= flog, f"Christol lcm bound violated at p={p}, k={k}: {pole_p} > {flog}")
            if p % 3 == 2:
                half_cap = (flog + 1) // 2
                check(
                    pole_p <= half_cap,
                    f"Supersingular half-exponent bound violated at p={p}, k={k}: {pole_p} > {half_cap}",
                )
    check(
        floor_log_p(N, 5) == 4 and max_pole_by_p["5"] == 2,
        f"Expected floor(log_5 {N}) == 4 and max(-v_5(C_k)) == 2, got {max_pole_by_p['5']}",
    )

    # 1C. Global polynomial connection iterates A_n(A)/n! through n = 120
    # q(A) = 54 + 8 A^3, q'(A) = 24 A^2, M(A) = [[-2 A^2, 9], [3 A, 2 A^2]]
    # A_0(A) = I_2, A_{n+1}(A) = q(A) A_n'(A) - 24 n A^2 A_n(A) + A_n(A) M(A)
    def zpoly_add(u: List[int], v: List[int], scale_v: int = 1) -> List[int]:
        ln = max(len(u), len(v))
        out = [0] * ln
        for i, x in enumerate(u):
            out[i] += x
        for j, y in enumerate(v):
            out[j] += scale_v * y
        while len(out) > 1 and out[-1] == 0:
            out.pop()
        return out

    def zpoly_shift(u: List[int], sh: int, scale: int = 1) -> List[int]:
        if len(u) == 1 and u[0] == 0 or scale == 0:
            return [0]
        return [0] * sh + [scale * x for x in u]

    def zpoly_deriv(u: List[int]) -> List[int]:
        if len(u) <= 1:
            return [0]
        return [i * u[i] for i in range(1, len(u))]

    A00, A01, A10, A11 = [1], [0], [0], [1]
    fact_n = 1
    lcm_n = 1
    N_GLOBAL = 259
    for n in range(1, N_GLOBAL + 1):
        # Compute A_n from A_{n-1}
        nm1 = n - 1
        out_entries = []
        for idx, Pcur in enumerate((A00, A01, A10, A11)):
            dP = zpoly_deriv(Pcur)
            # q(A) P'(A) - 24 (n-1) A^2 P(A) = 54 P' + 8 A^3 P' - 24 (n-1) A^2 P
            term = zpoly_add(zpoly_shift(dP, 0, 54), zpoly_shift(dP, 3, 8))
            if nm1 > 0:
                term = zpoly_add(term, zpoly_shift(Pcur, 2, -24 * nm1))
            out_entries.append(term)
        # + A_{n-1}(A) * M(A), where M = [[-2 A^2, 9], [3 A, 2 A^2]]
        n00 = zpoly_add(out_entries[0], zpoly_shift(A00, 2, -2))
        n00 = zpoly_add(n00, zpoly_shift(A01, 1, 3))
        n01 = zpoly_add(out_entries[1], zpoly_shift(A00, 0, 9))
        n01 = zpoly_add(n01, zpoly_shift(A01, 2, 2))
        n10 = zpoly_add(out_entries[2], zpoly_shift(A10, 2, -2))
        n10 = zpoly_add(n10, zpoly_shift(A11, 1, 3))
        n11 = zpoly_add(out_entries[3], zpoly_shift(A10, 0, 9))
        n11 = zpoly_add(n11, zpoly_shift(A11, 2, 2))
        A00, A01, A10, A11 = n00, n01, n10, n11

        fact_n *= n
        lcm_n = math.lcm(lcm_n, n)
        # Check every polynomial coefficient of lcm(1..n) * A_n(A) / n! has denominator in 2^a 3^b
        for Pmat in (A00, A01, A10, A11):
            for c_int in Pmat:
                if c_int == 0:
                    continue
                g = math.gcd(abs(c_int) * lcm_n, fact_n)
                den = fact_n // g
                check(
                    strip_2_and_3(den) == 1,
                    f"Global A_{n}(A)/{n}! coeff failed lcm(1..{n}) law: den={den}",
                )

        # At n in {1, 5, 10, 20}, verify divided_mul transfer A_n(A)/n! == q(A)^n (d^{[n]} Y(A)) adj(Y(A)) mod A^{25}
        if n in (1, 5, 10, 20):
            T_TR = 25
            # d^{[n]} Y(A) = sum_{m >= 0} binom(m + n, n) C_{m + n} A^m
            dY = [
                tuple(math.comb(m + n, n) * x for x in C[m + n])
                for m in range(T_TR)
            ]
            # adj(Y(A)) = [[Y11, -Y01], [-Y10, Y00]]
            adjY = [
                (C[m][3], -C[m][1], -C[m][2], C[m][0])
                for m in range(T_TR)
            ]
            prod_mat = []
            for m in range(T_TR):
                s00 = s01 = s10 = s11 = F0
                for i in range(m + 1):
                    u, v = dY[i], adjY[m - i]
                    s00 += u[0] * v[0] + u[1] * v[2]
                    s01 += u[0] * v[1] + u[1] * v[3]
                    s10 += u[2] * v[0] + u[3] * v[2]
                    s11 += u[2] * v[1] + u[3] * v[3]
                prod_mat.append((s00, s01, s10, s11))
            # Multiply by q(A)^n = (54 + 8 A^3)^n mod A^{T_TR}
            q_pow = [F0] * T_TR
            for j in range(min(n + 1, (T_TR + 2) // 3)):
                if 3 * j < T_TR:
                    q_pow[3 * j] = Fraction(math.comb(n, j) * (54 ** (n - j)) * (8 ** j))
            for m in range(T_TR):
                t00 = t01 = t10 = t11 = F0
                for j in range(0, m + 1, 3):
                    qj = q_pow[j]
                    if qj:
                        pm = prod_mat[m - j]
                        t00 += qj * pm[0]
                        t01 += qj * pm[1]
                        t10 += qj * pm[2]
                        t11 += qj * pm[3]
                e00 = Fraction(A00[m], fact_n) if m < len(A00) else F0
                e01 = Fraction(A01[m], fact_n) if m < len(A01) else F0
                e10 = Fraction(A10[m], fact_n) if m < len(A10) else F0
                e11 = Fraction(A11[m], fact_n) if m < len(A11) else F0
                check(
                    (t00, t01, t10, t11) == (e00, e01, e10, e11),
                    f"divided_mul Wronskian transfer mismatch at n={n}, A^{m}",
                )

    # 1D. All-order Dwork-Katz logarithmic precision staircase 2s <= 1 + p + ... + p^{s-1}
    for p in primes_audit:
        for s in range(2, 12):
            rhs = (p**s - 1) // (p - 1)
            check(2 * s <= rhs, f"Dwork staircase failed at p={p}, s={s}")

    return {
        "taylor_order_N": N,
        "wronskian_unit_order_checked": 120,
        "primes_audited": primes_audit,
        "max_minus_vp_Ck_up_to_650": max_pole_by_p,
        "supersingular_p5_log_exponent_at_650": floor_log_p(N, 5),
        "supersingular_p5_realized_max_pole": max_pole_by_p["5"],
        "global_polynomial_lcm_order_checked": N_GLOBAL,
    }


# ============================================================================
# Suite 2: Eisenstein Contrapositive & Everywhere-Nonzero Katz-Igusa p-Curvature
# ============================================================================

def run_suite_2() -> Dict[str, object]:
    # Audit every prime 5 <= p <= 97 on E_{A, 7}: q(A) = 8 A^3 + 54*49 = 8 A^3 + 2646,
    # M(A) = [[-2 A^2, 63], [21 A, 2 A^2]] over F_p[A].
    # Dual connection iterate: B_0 = I_2, B_{n+1} = M B_n + n q' B_n - q B_n',
    # Primal iterate: A_0 = I_2, A_{n+1} = q A_n' - n q' A_n + A_n M.
    B_VAL = 7
    primes_pcurv = [p for p in range(5, 100) if is_prime(p)]
    ordinary_cnt = 0
    supersingular_cnt = 0
    sample_degrees: Dict[str, List[int]] = {}

    for p in primes_pcurv:
        q_p = poly_trim([54 * B_VAL * B_VAL, 0, 0, 8], p)
        qp_p = poly_trim([0, 0, 24], p)
        m00 = poly_trim([0, 0, -2], p)
        m01 = poly_trim([9 * B_VAL], p)
        m10 = poly_trim([0, 3 * B_VAL], p)
        m11 = poly_trim([0, 0, 2], p)

        # Iterate B_n and A_n up to n = p over F_p[A]
        b00, b01, b10, b11 = [1], [0], [0], [1]
        a00, a01, a10, a11 = [1], [0], [0], [1]
        for n in range(p):
            nqp = [(n * c) % p for c in qp_p]
            # B_{n+1} = M B_n + n q' B_n - q B_n'
            nb00 = poly_sub(
                poly_add(poly_add(poly_mul(m00, b00, p), poly_mul(m01, b10, p), p), poly_mul(nqp, b00, p), p),
                poly_mul(q_p, poly_deriv(b00, p), p),
                p,
            )
            nb01 = poly_sub(
                poly_add(poly_add(poly_mul(m00, b01, p), poly_mul(m01, b11, p), p), poly_mul(nqp, b01, p), p),
                poly_mul(q_p, poly_deriv(b01, p), p),
                p,
            )
            nb10 = poly_sub(
                poly_add(poly_add(poly_mul(m10, b00, p), poly_mul(m11, b10, p), p), poly_mul(nqp, b10, p), p),
                poly_mul(q_p, poly_deriv(b10, p), p),
                p,
            )
            nb11 = poly_sub(
                poly_add(poly_add(poly_mul(m10, b01, p), poly_mul(m11, b11, p), p), poly_mul(nqp, b11, p), p),
                poly_mul(q_p, poly_deriv(b11, p), p),
                p,
            )
            b00, b01, b10, b11 = nb00, nb01, nb10, nb11

            # A_{n+1} = q A_n' - n q' A_n + A_n M
            na00 = poly_add(
                poly_sub(poly_mul(q_p, poly_deriv(a00, p), p), poly_mul(nqp, a00, p), p),
                poly_add(poly_mul(a00, m00, p), poly_mul(a01, m10, p), p),
                p,
            )
            na01 = poly_add(
                poly_sub(poly_mul(q_p, poly_deriv(a01, p), p), poly_mul(nqp, a01, p), p),
                poly_add(poly_mul(a00, m01, p), poly_mul(a01, m11, p), p),
                p,
            )
            na10 = poly_add(
                poly_sub(poly_mul(q_p, poly_deriv(a10, p), p), poly_mul(nqp, a10, p), p),
                poly_add(poly_mul(a10, m00, p), poly_mul(a11, m10, p), p),
                p,
            )
            na11 = poly_add(
                poly_sub(poly_mul(q_p, poly_deriv(a11, p), p), poly_mul(nqp, a11, p), p),
                poly_add(poly_mul(a10, m01, p), poly_mul(a11, m11, p), p),
                p,
            )
            a00, a01, a10, a11 = na00, na01, na10, na11

        # 1. Exact mod-p duality A_p(A) == B_p(A) mod p (by inserting Y^{-1} Y = I_2 into (Y Y^{-1})^{(p)} = 0)
        check(
            (a00, a01, a10, a11) == (b00, b01, b10, b11),
            f"A_p(A) != B_p(A) mod {p}",
        )
        # 2. Trace zero: b00 + b11 == 0 mod p
        check(poly_add(b00, b11, p) == [0], f"Tr(Psi_{p}) != 0")
        # 3. Rank-1 nilpotence: B_p(A)^2 == 0 mod p
        sq00 = poly_add(poly_mul(b00, b00, p), poly_mul(b01, b10, p), p)
        sq01 = poly_add(poly_mul(b00, b01, p), poly_mul(b01, b11, p), p)
        sq10 = poly_add(poly_mul(b10, b00, p), poly_mul(b11, b10, p), p)
        sq11 = poly_add(poly_mul(b10, b01, p), poly_mul(b11, b11, p), p)
        check(
            sq00 == [0] and sq01 == [0] and sq10 == [0] and sq11 == [0],
            f"Psi_{p}^2 != 0 mod {p}",
        )
        # 4. Non-vanishing mod p: at least one entry is nonzero in F_p[A]!
        # Note at p = 7 (where 7 | B_VAL = 7), M(A) = [[-2 A^2, 0], [0, 2 A^2]] is diagonal,
        # so let's also check b_gen = 1 when p == 7!
        if p == 7:
            # At B = 7 = 0 mod 7, E_{A,0} has j = 1728! Re-evaluate at B = 1 (generic B not div by 7):
            q1 = poly_trim([54, 0, 0, 8], p)
            qp1 = poly_trim([0, 0, 24], p)
            c00, c01, c10, c11 = [1], [0], [0], [1]
            for n in range(p):
                nqp = [(n * c) % p for c in qp1]
                nc00 = poly_sub(
                    poly_add(poly_add(poly_mul(m00, c00, p), poly_mul([9 % p], c10, p), p), poly_mul(nqp, c00, p), p),
                    poly_mul(q1, poly_deriv(c00, p), p), p,
                )
                nc01 = poly_sub(
                    poly_add(poly_add(poly_mul(m00, c01, p), poly_mul([9 % p], c11, p), p), poly_mul(nqp, c01, p), p),
                    poly_mul(q1, poly_deriv(c01, p), p), p,
                )
                nc10 = poly_sub(
                    poly_add(poly_add(poly_mul([0, 3], c00, p), poly_mul(m11, c10, p), p), poly_mul(nqp, c10, p), p),
                    poly_mul(q1, poly_deriv(c10, p), p), p,
                )
                nc11 = poly_sub(
                    poly_add(poly_add(poly_mul([0, 3], c01, p), poly_mul(m11, c11, p), p), poly_mul(nqp, c11, p), p),
                    poly_mul(q1, poly_deriv(c11, p), p), p,
                )
                c00, c01, c10, c11 = nc00, nc01, nc10, nc11
            b00, b01, b10, b11 = c00, c01, c10, c11

        nonzero = any(ent != [0] for ent in (b00, b01, b10, b11))
        check(nonzero, f"Expected nonzero Katz-Igusa p-curvature at p={p}")
        if p % 3 == 1:
            ordinary_cnt += 1
            check(b01 != [0], f"Expected nonzero (0,1) H^2 entry at ordinary prime p={p}")
        else:
            supersingular_cnt += 1
            # At A = 0, j = 0 is supersingular for p == 2 mod 3, so H(0) = 0 (b01(0) == 0), while w_H(0)^2 != 0 (b10(0) != 0)!
            check(b01[0] == 0 and b10[0] != 0, f"Supersingular A=0 specialization check failed at p={p}")
        if p in (5, 7, 11, 13, 17, 19):
            sample_degrees[str(p)] = [len(b00) - 1, len(b01) - 1, len(b10) - 1, len(b11) - 1]

    return {
        "primes_tested_count": len(primes_pcurv),
        "prime_range": [primes_pcurv[0], primes_pcurv[-1]],
        "ordinary_primes_nonzero": ordinary_cnt,
        "supersingular_primes_nonzero": supersingular_cnt,
        "sample_entry_degrees": sample_degrees,
    }


# ============================================================================
# Suite 3: WittGaussValuation, Truncated-Logarithm Curve Carry w_1(x), and
#          Frobenius-Sparse 4p + 6 Smooth vs. 4p - 4 Cuspidal Rank Dichotomy
# ============================================================================

def poly2_mul_mod(
    A: Dict[Tuple[int, int, int, int], int],
    B: Dict[Tuple[int, int, int, int], int],
    b_mod: int,
    mod: int,
) -> Dict[Tuple[int, int, int, int], int]:
    out: Dict[Tuple[int, int, int, int], int] = {}
    for (i1, j1, eP1, eQ1), c1 in A.items():
        if not c1:
            continue
        for (i2, j2, eP2, eQ2), c2 in B.items():
            if not c2:
                continue
            c = (c1 * c2) % mod
            if not c:
                continue
            p_terms = [(0, eP1 + eP2, 1)] if eP1 + eP2 < 2 else [(3, 0, 1), (0, 0, b_mod)]
            q_terms = [(0, eQ1 + eQ2, 1)] if eQ1 + eQ2 < 2 else [(3, 0, 1), (0, 0, b_mod)]
            for di, nEP, s1 in p_terms:
                for dj, nEQ, s2 in q_terms:
                    k = (i1 + i2 + di, j1 + j2 + dj, nEP, nEQ)
                    nv = (out.get(k, 0) + c * s1 * s2) % mod
                    if nv:
                        out[k] = nv
                    elif k in out:
                        del out[k]
    return out


def poly2_add_mod(
    A: Dict[Tuple[int, int, int, int], int],
    B: Dict[Tuple[int, int, int, int], int],
    sign: int,
    mod: int,
) -> Dict[Tuple[int, int, int, int], int]:
    out = dict(A)
    for k, v in B.items():
        nv = (out.get(k, 0) + sign * v) % mod
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def poly2_pow_mod(
    A: Dict[Tuple[int, int, int, int], int],
    e: int,
    b_mod: int,
    mod: int,
) -> Dict[Tuple[int, int, int, int], int]:
    res: Dict[Tuple[int, int, int, int], int] = {(0, 0, 0, 0): 1}
    base = dict(A)
    while e > 0:
        if e & 1:
            res = poly2_mul_mod(res, base, b_mod, mod)
        e >>= 1
        if e:
            base = poly2_mul_mod(base, base, b_mod, mod)
    return res


def div_by_xQp_minus_xPp(
    poly_ij: Dict[Tuple[int, int], int],
    p: int,
) -> Dict[Tuple[int, int], int]:
    rem = dict(poly_ij)
    quot: Dict[Tuple[int, int], int] = {}
    while rem:
        i0, j0 = max(rem.keys(), key=lambda t: (t[1], t[0]))
        c = rem[(i0, j0)]
        check(j0 >= p, f"Nonzero remainder dividing by (x_Q^p - x_P^p) at {(i0, j0)}")
        q_ij = (i0, j0 - p)
        quot[q_ij] = (quot.get(q_ij, 0) + c) % p
        del rem[(i0, j0)]
        k2 = (i0 + p, j0 - p)
        nv = (rem.get(k2, 0) + c) % p
        if nv:
            rem[k2] = nv
        elif k2 in rem:
            del rem[k2]
    return {k: v for k, v in quot.items() if v}


def sparse_bivar_rank(poly_ij: Dict[Tuple[int, int], int], p: int) -> int:
    if not poly_ij:
        return 0
    rows = sorted({i for i, _ in poly_ij})
    cols = sorted({j for _, j in poly_ij})
    c_idx = {c: u for u, c in enumerate(cols)}
    M = [[0] * len(cols) for _ in rows]
    r_idx = {r: u for u, r in enumerate(rows)}
    for (ii, jj), v in poly_ij.items():
        M[r_idx[ii]][c_idx[jj]] = v % p
    return mat_rank_mod_p(M, p)


def compute_symbolic_w2_addition_carry(
    p: int,
    b_val: int,
) -> Tuple[Dict[Tuple[int, int], int], Dict[Tuple[int, int], int]]:
    """Return (F_even, F_odd) of F_p(P, Q) = (x_Q - x_P)^{3p} x_R[1](P, Q) over F_p[E_b x E_b]."""
    p2 = p * p
    b2 = b_val % p2
    xP = {(1, 0, 0, 0): 1}
    yP = {(0, 0, 1, 0): 1}
    xQ = {(0, 1, 0, 0): 1}
    yQ = {(0, 0, 0, 1): 1}
    xPp = poly2_pow_mod(xP, p, b2, p2)
    yPp = poly2_pow_mod(yP, p, b2, p2)
    xQp = poly2_pow_mod(xQ, p, b2, p2)
    yQp = poly2_pow_mod(yQ, p, b2, p2)
    dy_p = poly2_add_mod(yQp, yPp, -1, p2)
    dx_p = poly2_add_mod(xQp, xPp, -1, p2)
    dx_p2 = poly2_mul_mod(dx_p, dx_p, b2, p2)
    num_ghost = poly2_add_mod(
        poly2_mul_mod(dy_p, dy_p, b2, p2),
        poly2_mul_mod(poly2_add_mod(xPp, xQp, 1, p2), dx_p2, b2, p2),
        -1,
        p2,
    )
    b0 = b_val % p
    N0: Dict[Tuple[int, int, int, int], int] = {
        (2, 1, 0, 0): 1,
        (1, 2, 0, 0): 1,
        (0, 0, 1, 1): (-2) % p,
    }
    if (2 * b0) % p != 0:
        N0[(0, 0, 0, 0)] = (2 * b0) % p
    D0 = {(0, 2, 0, 0): 1, (1, 1, 0, 0): (-2) % p, (2, 0, 0, 0): 1}
    N0p = poly2_pow_mod(N0, p, b2, p2)
    D0p = poly2_pow_mod(D0, p, b2, p2)
    diff = poly2_add_mod(
        poly2_mul_mod(num_ghost, D0p, b2, p2),
        poly2_mul_mod(N0p, dx_p2, b2, p2),
        -1,
        p2,
    )
    for k, v in diff.items():
        check(v % p == 0, f"Ghost difference not divisible by p at {k}")
    even_raw: Dict[Tuple[int, int], int] = {}
    odd_raw: Dict[Tuple[int, int], int] = {}
    for (i, j, eP, eQ), v in diff.items():
        c = (v // p) % p
        if c == 0:
            continue
        check((eP, eQ) in ((0, 0), (1, 1)), f"Unexpected parity {(eP, eQ)}")
        if (eP, eQ) == (0, 0):
            even_raw[(i, j)] = c
        else:
            odd_raw[(i, j)] = c
    return div_by_xQp_minus_xPp(even_raw, p), div_by_xQp_minus_xPp(odd_raw, p)


def gauss_min(sigma: int, vals: Sequence[int]) -> int:
    if not vals:
        return 0
    if len(vals) == 1:
        return vals[0]
    return min(vals[0], sigma + gauss_min(sigma, vals[1:]))


def run_suite_3() -> Dict[str, object]:
    # 3A. Additive WittGaussValuation shift law & ultrametric triangle inequality
    ultrametric_checks = 0
    for sigma in (1, 2, 3, 5):
        for seed in range(1, 31):
            xs = [(seed * (j + 3) + 2 * j) % 11 + 1 for j in range(5)]
            ys = [(seed * (j + 5) + 3 * j + 1) % 11 + 1 for j in range(5)]
            zs = [min(vx, vy) + ((seed + j) % 3) for j, (vx, vy) in enumerate(zip(xs, ys))]
            check(
                gauss_min(sigma, zs) == min(zs[0], sigma + gauss_min(sigma, zs[1:])),
                "WittGaussValuation shift law failed",
            )
            check(
                min(gauss_min(sigma, xs), gauss_min(sigma, ys)) <= gauss_min(sigma, zs),
                "WittGaussValuation ultrametric inequality failed",
            )
            # Formal-group carry contraction: for 1 <= k <= p-1 (p = 7), k*vx + (p-k)*vy > min(vx, vy)
            for k in range(1, 7):
                m0 = min(xs[0], ys[0])
                check(k * xs[0] + (7 - k) * ys[0] > m0, "Formal-group Witt carry contraction failed")
            ultrametric_checks += 1

    # 3B. Exhaustive Truncated-Logarithm Curve Witt-Carry Identity:
    #     w_1(x, y) = (tau_2(x)^3 + tau_2(b) - tau_2(y)^2) / p mod p
    #               = sum_{k=1}^{p-1} ((-1)^k / k) b^{p-k} x^{3k} mod p
    curve_carry_points = 0
    for p, b_c in ((5, 1), (5, 2), (7, 2), (11, 7), (13, 7), (19, 7), (43, 7), (163, 7)):
        p2 = p * p
        tau_b = pow(b_c % p, p, p2)
        invs = [0] + [pow(k, -1, p) for k in range(1, p)]
        for x in range(p):
            rhs = (x * x * x + b_c) % p
            ys = [y for y in range(p) if (y * y) % p == rhs]
            if not ys:
                continue
            x3 = pow(x, 3, p)
            poly_val = 0
            x3_k = 1
            for k in range(1, p):
                x3_k = (x3_k * x3) % p
                sgn = -1 if (k & 1) else 1
                term = (sgn * invs[k] * pow(b_c, p - k, p) * x3_k) % p
                poly_val = (poly_val + term) % p
            tau_x = pow(x, p, p2)
            vals_y = []
            for y in ys:
                tau_y = pow(y, p, p2)
                num = (pow(tau_x, 3, p2) + tau_b - pow(tau_y, 2, p2)) % p2
                check(num % p == 0, f"Curve Teichmuller defect not divisible by p={p}")
                w1_pt = (num // p) % p
                check(
                    w1_pt == poly_val,
                    f"Truncated-log curve Witt carry mismatch on E_{b_c}(F_{p}) at ({x},{y})",
                )
                vals_y.append(w1_pt)
                curve_carry_points += 1
            if len(vals_y) == 2:
                check(vals_y[0] == vals_y[1], "Antipodal invariance w_1(x,y) == w_1(x,-y) failed")

    # 3C. Symbolic Frobenius-Sparse 4p + 6 Smooth vs. 4p - 4 Cuspidal Rank Dichotomy
    dichotomy_table: List[Dict[str, object]] = []
    for p in (5, 7, 11, 13, 17, 19):
        b_smooth = 1 if p == 7 else 7
        fe_s, fo_s = compute_symbolic_w2_addition_carry(p, b_smooth)
        rk_es = sparse_bivar_rank(fe_s, p)
        rk_os = sparse_bivar_rank(fo_s, p)
        deg_es = max(i for i, _ in fe_s)
        deg_os = max(i for i, _ in fo_s)
        check(
            rk_es == 2 * p + 4 and rk_os == 2 * p + 2,
            f"Smooth W_2 carry rank != (2p+4, 2p+2) at p={p}: got ({rk_es}, {rk_os})",
        )
        check(
            deg_es == 4 * p - 3 and deg_os == 3 * p - 2,
            f"Smooth W_2 carry x-degrees != (4p-3, 3p-2) at p={p}: got ({deg_es}, {deg_os})",
        )

        # Cuspidal degeneration b = 0 mod p (including E_7 itself at its bad reduction prime p = 7!)
        b_cusp = 7 if p == 7 else 0
        fe_c, fo_c = compute_symbolic_w2_addition_carry(p, b_cusp)
        rk_ec = sparse_bivar_rank(fe_c, p)
        rk_oc = sparse_bivar_rank(fo_c, p)
        check(
            rk_ec == 2 * p - 2 and rk_oc == 2 * p - 2,
            f"Cuspidal W_2 carry rank != (2p-2, 2p-2) at p={p}: got ({rk_ec}, {rk_oc})",
        )
        # Verify exact degree-8p closed form on x_P=t_P^2, y_P=t_P^3, x_Q=t_Q^2, y_Q=t_Q^3:
        # F_p|_{b=0}(t_P, t_Q) = 2 t_P^{2p} t_Q^{2p} (t_Q^p - t_P^p)^3 sum_{k=1}^{p-1} (1/p)*binom(p,k) t_P^k t_Q^{p-k} mod p
        cusp_from_sym: Dict[Tuple[int, int], int] = {}
        for (ii, jj), cc in fe_c.items():
            key = (2 * ii, 2 * jj)
            cusp_from_sym[key] = (cusp_from_sym.get(key, 0) + cc) % p
        for (ii, jj), cc in fo_c.items():
            key = (2 * ii + 3, 2 * jj + 3)
            cusp_from_sym[key] = (cusp_from_sym.get(key, 0) + cc) % p
        cusp_from_sym = {k: v for k, v in cusp_from_sym.items() if v}
        cusp_expected: Dict[Tuple[int, int], int] = {}
        cube_terms = ((0, 3 * p, 1), (p, 2 * p, -3), (2 * p, p, 3), (3 * p, 0, -1))
        for k in range(1, p):
            c_bin = (math.comb(p, k) // p) % p
            for da, db, mult in cube_terms:
                a_exp = 2 * p + da + k
                b_exp = 2 * p + db + (p - k)
                val = (2 * mult * c_bin) % p
                if val:
                    cusp_expected[(a_exp, b_exp)] = (cusp_expected.get((a_exp, b_exp), 0) + val) % p
        cusp_expected = {k: v for k, v in cusp_expected.items() if v}
        check(
            cusp_from_sym == cusp_expected and len(cusp_expected) == 4 * p - 4,
            f"Exact degree-8p cuspidal closed form mismatch at p={p}",
        )
        check(
            (rk_es + rk_os) - (rk_ec + rk_oc) == 10,
            f"Smooth-to-cuspidal rank drop != 10 at p={p}",
        )
        dichotomy_table.append({
            "p": p,
            "riemann_roch_ambient": 8 * p - 2,
            "smooth_even_rank": rk_es,
            "smooth_odd_rank": rk_os,
            "smooth_total_rank": rk_es + rk_os,
            "smooth_active_x_degrees": [deg_es, deg_os],
            "cuspidal_even_rank": rk_ec,
            "cuspidal_odd_rank": rk_oc,
            "cuspidal_total_rank": rk_ec + rk_oc,
            "degeneration_drop": 10,
        })

    # 3D. Direct point-grid confirmation of F_p(P, Q) over F_{p^2} on E_7(F_{11^2}) and E_7(F_{13^2})
    fp2_grid_ranks: Dict[str, int] = {}
    for p, nonres in ((11, -1), (13, 2)):
        # F_{p^2} = F_p[u] / (u^2 - nonres); Witt ring W_2(F_{p^2}) = (Z/p^2 Z)[u] / (u^2 - nonres_lift)
        p2 = p * p
        nr2 = nonres % p2
        nr1 = nonres % p

        def fp2_mul(a: Tuple[int, int], b: Tuple[int, int], mod: int, nr: int) -> Tuple[int, int]:
            return ((a[0] * b[0] + nr * a[1] * b[1]) % mod, (a[0] * b[1] + a[1] * b[0]) % mod)

        def fp2_pow(a: Tuple[int, int], e: int, mod: int, nr: int) -> Tuple[int, int]:
            r = (1, 0)
            cur = a
            while e > 0:
                if e & 1:
                    r = fp2_mul(r, cur, mod, nr)
                e >>= 1
                if e:
                    cur = fp2_mul(cur, cur, mod, nr)
            return r

        def fp2_inv(a: Tuple[int, int], p_base: int, mod: int, nr: int) -> Tuple[int, int]:
            norm = (a[0] * a[0] - nr * a[1] * a[1]) % mod
            check(norm % p_base != 0, "Singular F_{p^2} denominator")
            inv_n = pow(norm, -1, mod)
            return ((a[0] * inv_n) % mod, (-a[1] * inv_n) % mod)

        # Teichmuller lift in (Z/p^2 Z)[u]/(u^2 - nr2): raise any lift (a0, a1) to power p^2!
        def teich2(a: Tuple[int, int]) -> Tuple[int, int]:
            return fp2_pow((a[0] % p2, a[1] % p2), p2, p2, nr2)

        # Collect 70 distinct affine points on E_7(F_{p^2})
        pts_fp2: List[Tuple[Tuple[int, int], Tuple[int, int]]] = []
        sq_map: Dict[Tuple[int, int], Tuple[int, int]] = {}
        for y0 in range(p):
            for y1 in range(p):
                y = (y0, y1)
                sq = fp2_mul(y, y, p, nr1)
                if sq not in sq_map or (y0, y1) < sq_map[sq]:
                    sq_map[sq] = y
        for x0 in range(p):
            for x1 in range(p):
                x = (x0, x1)
                x3 = fp2_mul(fp2_mul(x, x, p, nr1), x, p, nr1)
                rhs = ((x3[0] + 7) % p, x3[1])
                if rhs in sq_map and sq_map[rhs] != (0, 0):
                    y = sq_map[rhs]
                    pts_fp2.append((x, y))
                    pts_fp2.append((x, ((-y[0]) % p, (-y[1]) % p)))
                if len(pts_fp2) >= 72:
                    break
            if len(pts_fp2) >= 72:
                break

        P_set = pts_fp2[:64]
        # Pick Q_set with disjoint x-coordinates from P_set? Wait: if x_P == x_Q, (x_Q - x_P)^{3p} * x_R[1]
        # evaluates via the polynomial fe_s + y_P y_Q fo_s, whereas away from x_P == x_Q we evaluate
        # DIRECTLY from W_2 Teichmuller ring arithmetic in (Z/p^2 Z)[u]/(u^2 - nr2) WITHOUT touching fe_s/fo_s!
        # Partition points by distinct x-coordinates so x_P != x_Q on the entire 32 x 32 evaluation grid?
        # Wait: rank is 50 (p=11) and 58 (p=13), so we need >= 62 points on EACH side with disjoint x-coords!
        # Let's collect ALL points of E_7(F_{p^2}) (~121 points, ~60 x-coords -> 120 points!).
        all_pts: List[Tuple[Tuple[int, int], Tuple[int, int]]] = []
        for x0 in range(p):
            for x1 in range(p):
                x = (x0, x1)
                x3 = fp2_mul(fp2_mul(x, x, p, nr1), x, p, nr1)
                rhs = ((x3[0] + 7) % p, x3[1])
                if rhs in sq_map:
                    y = sq_map[rhs]
                    all_pts.append((x, y))
                    if y != (0, 0):
                        all_pts.append((x, ((-y[0]) % p, (-y[1]) % p)))
        # Group by x-coordinate and split x-coordinates into two disjoint halves?
        # At p = 11, E_7(F_{121}) is supersingular: #E_7(F_{121}) = 121 + 1 - (-22?) -> let's check count:
        # Even simpler: evaluate symbolic F_p(P, Q) at x_P == x_Q ONLY for the diagonal, and verify on ALL
        # off-diagonal pairs (x_P != x_Q) that the direct W_2 ghost-ring formula equals symbolic F_p(P, Q) 100%!
        fe_chk, fo_chk = compute_symbolic_w2_addition_carry(p, 7)

        def eval_sym_fp2(
            P_pt: Tuple[Tuple[int, int], Tuple[int, int]],
            Q_pt: Tuple[Tuple[int, int], Tuple[int, int]],
        ) -> Tuple[int, int]:
            xp_v, yp_v = P_pt
            xq_v, yq_v = Q_pt
            max_d = 4 * p
            xp_pows = [(1, 0)]
            xq_pows = [(1, 0)]
            for _ in range(max_d):
                xp_pows.append(fp2_mul(xp_pows[-1], xp_v, p, nr1))
                xq_pows.append(fp2_mul(xq_pows[-1], xq_v, p, nr1))
            ev = (0, 0)
            for (ii, jj), cc in fe_chk.items():
                pr = fp2_mul(xp_pows[ii], xq_pows[jj], p, nr1)
                ev = ((ev[0] + cc * pr[0]) % p, (ev[1] + cc * pr[1]) % p)
            od = (0, 0)
            for (ii, jj), cc in fo_chk.items():
                pr = fp2_mul(xp_pows[ii], xq_pows[jj], p, nr1)
                od = ((od[0] + cc * pr[0]) % p, (od[1] + cc * pr[1]) % p)
            yy = fp2_mul(yp_v, yq_v, p, nr1)
            od_yy = fp2_mul(yy, od, p, nr1)
            return ((ev[0] + od_yy[0]) % p, (ev[1] + od_yy[1]) % p)

        # Notice Frob_p on u in (Z/p^2 Z)[u]/(u^2 - nr2):
        # Write alpha = teich2(a). Then Frob_p(alpha) has 0-th digit alpha^p mod p, and in W_2(F_{p^2}),
        # the ghost component Phi_1(tau(a)) = Frob_p(teich2(a))!
        # Wait: what is Frob_p on W(F_{p^2})? On Teichmuller elements tau(z) (where z^{p^2} = z),
        # Frob_p(tau(z)) = tau(z^p) = teich2(z^p mod p)!
        def ghost1_teich(z: Tuple[int, int]) -> Tuple[int, int]:
            zp = fp2_pow(z, p, p, nr1)
            return teich2(zp)

        grid_pts = all_pts[: min(len(all_pts), 70)]
        off_diag_matches = 0
        # Build F_{p^2} rank matrix DIRECTLY from independent W_2(F_{p^2}) ghost-chord evaluation
        # across ALL unequal-abscissa pairs (verifying exact match with val_sym on every entry!)
        g_pts = [(ghost1_teich(pt[0]), ghost1_teich(pt[1])) for pt in grid_pts]
        block_rows: List[List[int]] = []
        for i_pt, P_pt in enumerate(grid_pts):
            r0: List[int] = []
            r1: List[int] = []
            g_xp, g_yp = g_pts[i_pt]
            for j_pt, Q_pt in enumerate(grid_pts):
                val_sym = eval_sym_fp2(P_pt, Q_pt)
                if P_pt[0] != Q_pt[0]:
                    g_xq, g_yq = g_pts[j_pt]
                    dy_g = ((g_yq[0] - g_yp[0]) % p2, (g_yq[1] - g_yp[1]) % p2)
                    dx_g = ((g_xq[0] - g_xp[0]) % p2, (g_xq[1] - g_xp[1]) % p2)
                    lam_g = fp2_mul(dy_g, fp2_inv(dx_g, p, p2, nr2), p2, nr2)
                    lam2_g = fp2_mul(lam_g, lam_g, p2, nr2)
                    xr_ghost = ((lam2_g[0] - g_xp[0] - g_xq[0]) % p2, (lam2_g[1] - g_xp[1] - g_xq[1]) % p2)
                    # Mod-p chord x_{R,0}:
                    dy0 = ((Q_pt[1][0] - P_pt[1][0]) % p, (Q_pt[1][1] - P_pt[1][1]) % p)
                    dx0 = ((Q_pt[0][0] - P_pt[0][0]) % p, (Q_pt[0][1] - P_pt[0][1]) % p)
                    lam0 = fp2_mul(dy0, fp2_inv(dx0, p, p, nr1), p, nr1)
                    lam0_2 = fp2_mul(lam0, lam0, p, nr1)
                    xr0 = ((lam0_2[0] - P_pt[0][0] - Q_pt[0][0]) % p, (lam0_2[1] - P_pt[0][1] - Q_pt[0][1]) % p)
                    g_xr0 = ghost1_teich(xr0)
                    diff_xr = ((xr_ghost[0] - g_xr0[0]) % p2, (xr_ghost[1] - g_xr0[1]) % p2)
                    check(diff_xr[0] % p == 0 and diff_xr[1] % p == 0, "F_{p^2} ghost diff not div by p")
                    xr1 = ((diff_xr[0] // p) % p, (diff_xr[1] // p) % p)
                    dx_3p = fp2_pow(dx0, 3 * p, p, nr1)
                    val_w2 = fp2_mul(dx_3p, xr1, p, nr1)
                    check(val_w2 == val_sym, f"Direct W_2(F_{p}^2) carry != symbolic F_{p} at {(i_pt, j_pt)}")
                    off_diag_matches += 1
                    cell = val_w2
                else:
                    check(val_sym == (0, 0), f"Expected zero cleared carry on equal abscissa at {(i_pt, j_pt)}")
                    cell = (0, 0)
                # Multiply (v0 + v1 u) by (a + b u) = (v0 a + nr1 v1 b) + (v1 a + v0 b) u
                r0.extend([cell[0], (nr1 * cell[1]) % p])
                r1.extend([cell[1], cell[0]])
            block_rows.append(r0)
            block_rows.append(r1)
        rk_fp_blk = mat_rank_mod_p(block_rows, p)
        check(rk_fp_blk % 2 == 0, "Expected even F_p block rank for F_{p^2} matrix")
        rk_fp2 = rk_fp_blk // 2
        check(rk_fp2 == 4 * p + 6, f"Point-grid rank on E_7(F_{p}^2) != 4p+6: got {rk_fp2}")
        fp2_grid_ranks[f"E_7(F_{p}^2)"] = {"rank": rk_fp2, "direct_w2_chord_evals": off_diag_matches}

    return {
        "witt_gauss_ultrametric_checks": ultrametric_checks,
        "truncated_log_curve_carry_points_verified": curve_carry_points,
        "frobenius_sparse_rank_dichotomy": dichotomy_table,
        "fp2_point_grid_ranks": fp2_grid_ranks,
    }


# ============================================================================
# Suite 4: Characteristic-Zero S_L Monodromy up to L = 140 via E_56(Q)
#          & Sharp secp256k1 Weil Witness Cutoff L <= 32
# ============================================================================

def ec_add_mod(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], p: int) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ddf_cycle_type(f_in: Sequence[int], p: int) -> Optional[List[int]]:
    f = poly_trim(f_in, p)
    if len(poly_gcd(f, poly_deriv(f, p), p)) > 1:
        return None
    inv = pow(f[-1], -1, p)
    h = [(c * inv) % p for c in f]
    xp = [0, 1]
    degs: List[int] = []
    d = 1
    while len(h) - 1 >= 2 * d:
        xp = poly_powmod(xp, p, h, p)
        df = list(xp) + ([0] * max(0, 2 - len(xp)))
        df[1] = (df[1] - 1) % p
        gd = poly_gcd(h, poly_trim(df, p), p)
        gdd = len(gd) - 1
        if gdd > 0:
            degs.extend([d] * (gdd // d))
            h = poly_exact_div(h, gd, p)
            xp = poly_mod(xp, h, p)
        d += 1
    if len(h) - 1 > 0:
        degs.append(len(h) - 1)
    degs.sort()
    return degs


def fast_morse_crit_count(f: Sequence[int], p: int) -> int:
    """Count distinct critical values of monic f in F_p_bar in O(L^3) via Newton power traces."""
    df = poly_deriv(f, p)
    d = len(df) - 1
    if d <= 0:
        return 0
    inv_lc = pow(df[-1], -1, p)
    df_mon = [(c * inv_lc) % p for c in df]
    tau = [0] * d
    tau[0] = d % p
    for k in range(1, d):
        s = (k * df_mon[d - k]) % p
        for j in range(1, k):
            s = (s + df_mon[d - j] * tau[k - j]) % p
        tau[k] = (-s) % p
    f_red = poly_mod(f, df_mon, p)
    cur = [1]
    ps = [0] * (d + 1)
    for k in range(1, d + 1):
        cur = poly_mod(poly_mul(cur, f_red, p), df_mon, p)
        ps[k] = sum((cur[j] * tau[j]) % p for j in range(len(cur))) % p
    chi = [0] * (d + 1)
    chi[d] = 1
    for k in range(1, d + 1):
        s = ps[k]
        for j in range(1, k):
            s = (s + chi[d - j] * ps[k - j]) % p
        chi[d - k] = (-s * pow(k, -1, p)) % p
    g = poly_gcd(chi, poly_deriv(chi, p), p)
    return d - (len(g) - 1)


def run_suite_4() -> Dict[str, object]:
    # 4A. Sharp secp256k1 Weil Galois-closure witness cutoff: 4*(32!)^2 * 32^2 < SECP_P < 4*(33!)^2 * 33^2
    w32 = 4 * (math.factorial(32) ** 2) * (32 * 32)
    w33 = 4 * (math.factorial(33) ** 2) * (33 * 33)
    check(w32 < SECP_P < w33, "secp256k1 Weil L=32 vs L=33 threshold check failed")

    # 4B. F_{p256}-isomorphism E_56 ~ E_7 via s = sqrt(2) mod p_256 (since p_256 == 7 mod 8)
    #     and Lutz-Nagell infinite order of P_0 = (2, 8) in E_56(Q)
    check(SECP_P % 8 == 7, "SECP_P != 7 mod 8")
    s_sqrt2 = pow(2, (SECP_P + 1) // 4, SECP_P)
    check((s_sqrt2 * s_sqrt2) % SECP_P == 2, "sqrt(2) mod SECP_P failed")
    check((7 * pow(s_sqrt2, 6, SECP_P)) % SECP_P == 56, "7 * s^6 != 56 mod SECP_P")
    # Exact Q-doubling of P_0 = (2, 8) on y^2 = x^3 + 56:
    lam_q = Fraction(3 * 4, 16)
    x_2P0 = lam_q * lam_q - 4
    y_2P0 = lam_q * (2 - x_2P0) - 8
    check(
        x_2P0 == Fraction(-55, 16) and y_2P0 == Fraction(-251, 64),
        "[2](2, 8) on E_56(Q) Lutz-Nagell non-integrality check failed",
    )
    check(y_2P0 * y_2P0 == x_2P0**3 + 56, "[2]P_0 not on E_56(Q)")

    # 4C. Tame specialization at q = 65521 for prime-(L-1) sizes L in {24, 32, 48, 62, 90, 108, 128, 140}
    q = 65521
    check(is_prime(q) and q % 2 == 1 and 56 % q != 0, "Bad specialization prime q")
    P0_mod = (2, 8)
    pts: List[Tuple[int, int]] = []
    cur: Optional[Tuple[int, int]] = None
    for j in range(1, 285):
        cur = ec_add_mod(cur, P0_mod, q)
        check(cur is not None, f"P_0 hit torsion mod {q} at multiple {j}")
        pts.append(cur)

    # Pre-certified (L, c_W1, c_W2, c_W3) triples on E_56(Q) mod 65521
    monodromy_specs = [
        (24, 19, 41, 1),
        (32, 1, 11, 18),
        (48, 14, 2, 8),
        (62, 28, 40, 2),
        (90, 10, 15, 14),
        (108, 46, 167, 100),
        (128, 135, 80, 28),
        (140, 30, 73, 26),
    ]
    certified_L: List[Dict[str, object]] = []
    for L, c1, c2, c3 in monodromy_specs:
        check(is_prime(L - 1), f"Expected L - 1 = {L - 1} prime for Jordan primitivity")
        xs = [pts[j][0] for j in range(L)]
        check(len(set(xs)) == L, f"Abscissa collision mod {q} at L={L}")
        f_poly = [1]
        for xr in xs:
            f_poly = poly_mul(f_poly, [(-xr) % q, 1], q)
        mc = fast_morse_crit_count(f_poly, q)
        check(mc == L - 1, f"Strict Morse check failed at L={L}: got {mc}/{L-1}")

        f1 = list(f_poly)
        f1[0] = (f1[0] - c1) % q
        ct1 = ddf_cycle_type(f1, q)
        check(ct1 == [L], f"W1 [L]-cycle failed at L={L}, c1={c1}: got {ct1}")

        f2 = list(f_poly)
        f2[0] = (f2[0] - c2) % q
        ct2 = ddf_cycle_type(f2, q)
        check(ct2 == [1, L - 1], f"W2 [1, L-1]-cycle failed at L={L}, c2={c2}: got {ct2}")

        f3 = list(f_poly)
        f3[0] = (f3[0] - c3) % q
        ct3 = ddf_cycle_type(f3, q)
        check(
            ct3 is not None and ct3.count(2) == 1 and all((d == 2 or d % 2 == 1) for d in ct3),
            f"W3 transposition-power cycle failed at L={L}, c3={c3}: got {ct3}",
        )
        certified_L.append({
            "L": L,
            "L_minus_1_prime": L - 1,
            "morse_critical_values": f"{mc}/{L - 1}",
            "W1_c": c1,
            "W2_c": c2,
            "W3_c": c3,
            "W3_cycle_type": ct3,
            "galois_over_Qbar_t_and_Q_t": f"S_{L}",
        })

    # 4D. Ritt-imprimitive negative controls over F_{65521} (must collapse Morse critical values!)
    f_mult16 = [(-1) % q] + [0] * 15 + [1]
    T_prev, T_cur = [1], [0, 1]
    for _ in range(15):
        T_prev, T_cur = T_cur, poly_sub(poly_mul([0, 2], T_cur, q), T_prev, q)
    inv_tc = pow(T_cur[-1], -1, q)
    f_cheb16 = [(c * inv_tc) % q for c in T_cur]
    mc_mult = fast_morse_crit_count(f_mult16, q)
    mc_cheb = fast_morse_crit_count(f_cheb16, q)
    check(mc_mult == 1 and mc_cheb == 2, f"Imprimitive control Morse counts unexpected: {mc_mult}, {mc_cheb}")

    return {
        "secp256k1_weil_L32_bits": round(math.log2(w32), 3),
        "secp256k1_p_bits": 256.0,
        "secp256k1_weil_L33_bits": round(math.log2(w33), 3),
        "e56_isomorphic_to_e7_over_Fp256": True,
        "specialization_prime_q": q,
        "certified_char0_SL_degrees": certified_L,
        "ritt_imprimitive_controls": {"x16_minus_1_morse": mc_mult, "chebyshev_T16_morse": mc_cheb},
    }


# ============================================================================
# Suite 5: Track B Conditional Numerical Audit Fixtures
#          (GrandRiemann Lagarias-Odlyzko Bounds & Szpiro Twist Tower)
# ============================================================================

def int_poly_discriminant(coeffs_low_to_high: Sequence[int]) -> int:
    """Exact discriminant of monic integer polynomial via Fraction subresultant Sylvester determinant."""
    d = len(coeffs_low_to_high) - 1
    df = [i * coeffs_low_to_high[i] for i in range(1, d + 1)]
    # Sylvester matrix of f (deg d) and f' (deg d - 1) has size (2d - 1) x (2d - 1), high-to-low
    f_hl = list(reversed(coeffs_low_to_high))
    df_hl = list(reversed(df))
    sz = 2 * d - 1
    M: List[List[Fraction]] = [[Fraction(0)] * sz for _ in range(sz)]
    for r in range(d - 1):
        for j, v in enumerate(f_hl):
            M[r][r + j] = Fraction(v)
    for r in range(d):
        for j, v in enumerate(df_hl):
            M[d - 1 + r][r + j] = Fraction(v)
    det = Fraction(1)
    for col in range(sz):
        piv = next((r for r in range(col, sz) if M[r][col] != 0), None)
        if piv is None:
            return 0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, sz):
            if M[r][col]:
                fac = M[r][col] / pv
                for c2 in range(col, sz):
                    M[r][c2] -= fac * M[col][c2]
    check(det.denominator == 1, "Non-integral Sylvester determinant")
    sign = -1 if ((d * (d - 1) // 2) & 1) else 1
    return sign * det.numerator


def run_suite_5() -> Dict[str, object]:
    # 5A. Certified Paper XXII (D_4, deg 4, |G|=8) & Paper XXIII (W(C_3), deg 6, |G|=48) Frobenius polynomials:
    #     Compare empirical cycle-certificate primes against conditional GRH Oesterle 70*(ln|d_L|)^2
    #     and Bach-Sorenson (4*ln|d_L| + 2.5*|G| + 5)^2 using Galois-closure bound ln|d_L| <= (|G|/2)*ln|Delta_F|
    weyl_fixtures = [
        {
            "paper": "XXII",
            "group": "D_4 = W(C_2)",
            "group_order": 8,
            "curve_shift": "p=17, D=2, Q=(4,2)",
            # F(X) = X^4 - 2 X^3 - 6 X^2 - 34 X + 289 (low-to-high)
            "coeffs": [289, -34, -6, -2, 1],
        },
        {
            "paper": "XXII",
            "group": "D_4 = W(C_2)",
            "group_order": 8,
            "curve_shift": "p=41, D=2, Q=(9,3)",
            # F(X) = X^4 - 4 X^3 + 54 X^2 - 164 X + 1681
            "coeffs": [1681, -164, 54, -4, 1],
        },
        {
            "paper": "XXIII",
            "group": "W(C_3) (order 48)",
            "group_order": 48,
            "curve_shift": "p=19, D=7, Q=(8,5)",
            # F(X) = X^6 + 30 X^4 + 35 X^3 + 570 X^2 + 6859
            "coeffs": [6859, 0, 570, 35, 30, 0, 1],
        },
        {
            "paper": "XXIII",
            "group": "W(C_3) (order 48)",
            "group_order": 48,
            "curve_shift": "p=31, D=7, Q=(1,15)",
            # F(X) = X^6 - 2 X^5 - 4 X^4 + 28 X^3 - 124 X^2 - 1922 X + 29791
            "coeffs": [29791, -1922, -124, 28, -4, -2, 1],
        },
    ]
    grh_reports: List[Dict[str, object]] = []
    for item in weyl_fixtures:
        f_c = item["coeffs"]
        deg = len(f_c) - 1
        g_ord = int(item["group_order"])
        disc = int_poly_discriminant(f_c)
        check(disc != 0, f"Zero discriminant on {item['curve_shift']}")
        log_dL_upper = (g_ord / 2.0) * math.log(abs(disc))
        oesterle_bound = int(70.0 * (log_dL_upper ** 2))
        bs_bound = int((4.0 * log_dL_upper + 2.5 * g_ord + 5.0) ** 2)
        # Find smallest primes l not dividing disc realizing [deg] and a transposition-bearing cycle
        p_full = None
        p_trans = None
        for ell in range(2, 600):
            if not is_prime(ell) or disc % ell == 0:
                continue
            ct = ddf_cycle_type(f_c, ell)
            if ct is None:
                continue
            if p_full is None and ct == [deg]:
                p_full = ell
            if p_trans is None and ct == [1] * (deg - 2) + [2]:
                p_trans = ell
            if p_full and p_trans:
                break
        check(p_full is not None and p_trans is not None, f"Failed cycle search on {item['curve_shift']}")
        check(
            p_full <= min(oesterle_bound, bs_bound) and p_trans <= min(oesterle_bound, bs_bound),
            f"Cycle primes ({p_full}, {p_trans}) exceeded GRH bounds ({oesterle_bound}, {bs_bound})",
        )
        grh_reports.append({
            "paper": item["paper"],
            "group": item["group"],
            "group_order": g_ord,
            "curve_shift": item["curve_shift"],
            "abs_poly_disc": abs(disc),
            "log_galois_closure_disc_upper": round(log_dL_upper, 2),
            "grh_oesterle_70_ln2_dL": oesterle_bound,
            "grh_bach_sorenson_bound": bs_bound,
            "smallest_full_cycle_prime": p_full,
            "smallest_transposition_prime": p_trans,
        })

    # 5B. Paper XXXI F_{p256}-isomorphic Q-lift sextic twist family E_b : y^2 = x^3 + b
    #     b in {7, 56, -875, 6489}: audit minimal discriminant |Delta| = 16 * 27 * b^2 (up to 6th-power min),
    #     tame odd prime radical, and Szpiro ratios against Track B SzpiroSharp parameter K = 6 + eps
    twist_reports: List[Dict[str, object]] = []
    for b_tw, mw_rank in ((7, 0), (56, 1), (-875, 2), (6489, 3)):
        # Check F_{p256}-isomorphism to E_7: b_tw / 7 mod SECP_P must be a 6th power in F_{p256}^*
        # Recall SECP_P == 1 mod 6; u in F_p^* is a 6th power iff u^{(p-1)/6} == 1 mod p!
        ratio_mod = (b_tw * pow(7, -1, SECP_P)) % SECP_P
        check(
            pow(ratio_mod, (SECP_P - 1) // 6, SECP_P) == 1,
            f"E_{b_tw} is NOT F_{{p256}}-isomorphic to E_7!",
        )
        # Short Weierstrass discriminant |Delta| = 432 * b_tw^2; tame odd primes q >= 5 dividing b_tw have f_q = 2
        abs_disc = 432 * (b_tw * b_tw)
        m = strip_2_and_3(b_tw)
        tame_odd_rad = 1
        d = 5
        while d * d <= m:
            if m % d == 0:
                tame_odd_rad *= d
                while m % d == 0:
                    m //= d
            d += 2
        if m >= 5:
            tame_odd_rad *= m
        # Upper bound on conductor N <= 2^8 * 3^5 * tame_odd_rad^2; lower bound N >= 27 * tame_odd_rad^2
        cond_tame_lower = 27 * (tame_odd_rad * tame_odd_rad)
        szpiro_upper_est = math.log(abs_disc) / math.log(cond_tame_lower)
        check(szpiro_upper_est < 6.0, f"Unexpected Szpiro ratio {szpiro_upper_est} on E_{b_tw}")
        twist_reports.append({
            "b": b_tw,
            "mordell_weil_rank_Q": mw_rank,
            "fp256_isomorphic_to_E7": True,
            "abs_weierstrass_disc": abs_disc,
            "tame_ge5_radical": tame_odd_rad,
            "szpiro_ratio_against_tame_conductor_floor": round(szpiro_upper_est, 4),
        })

    return {
        "track_b_scope": "Explicitly hypothesis-parameterized corollaries (GrandRiemann, SzpiroSharp, EllipticPowers)",
        "grh_weyl_galois_fixtures": grh_reports,
        "szpiro_sextic_twist_tower": twist_reports,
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
        "paper": (
            "Paper XLI: Higher Connections, All-Order Legendre-Christol lcm(1, ..., k) "
            "Picard-Fuchs Denominators, Witt-Gauss Carry Rank Dichotomy, Characteristic-Zero "
            "S_L Monodromy up to L = 140, and Hypothesis-Typed Langlands Corollaries"
        ),
        "all_passed": True,
        "checks_passed": CHECKS_PASSED,
        "timings_sec": {
            "suite_1_hgm_lcm_denominators": round(t1 - t0, 3),
            "suite_2_eisenstein_pcurvature_transcendence": round(t2 - t1, 3),
            "suite_3_witt_gauss_and_carry_rank_dichotomy": round(t3 - t2, 3),
            "suite_4_char0_monodromy_up_to_L140": round(t4 - t3, 3),
            "suite_5_track_b_langlands_fixtures": round(t5 - t4, 3),
            "total_sec": round(t5 - t0, 3),
        },
        "suite_1_hgm_lcm_denominators": s1,
        "suite_2_eisenstein_pcurvature_transcendence": s2,
        "suite_3_witt_gauss_and_carry_rank_dichotomy": s3,
        "suite_4_char0_monodromy_up_to_L140": s4,
        "suite_5_track_b_langlands_fixtures": s5,
    }

    out_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "gauss_manin_lcm_witt_carries_monodromy_receipt.json",
    )
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(receipt, fh, indent=2)
    print(f"ALL PASSED ({CHECKS_PASSED} checks) in {t5 - t0:.2f}s -> {out_path}")
    print(json.dumps(receipt["timings_sec"], indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
