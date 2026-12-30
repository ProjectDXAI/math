#!/usr/bin/env python3
"""Pure-stdlib 90-digit outward-rounded verifier for Paper L:
Dual-Fourier SL_3-Monodromy Closure of Level-2 Cancellation and
Unconditional-Reduction 42.38-Quadrillion Threshold Gates on secp256k1.

Suites:
  - Suite A (Theorem 1): Live-prime SL_3 Sato-Tate moments (M2=1, M4->2, M6->6),
    non-self-duality, order-2 determinant det(K)=L_{chi_2(t)} (|sum hat^3|/p^2=O(1)
    vs NC-1 |sum hat^6|/p^3.5 ~ sqrt(p)), and 1D shifted multi-product GOS verification.
  - Suite B (Theorem 2): Dual-Series-Pair Duality + Edmonds size-4 parallel-class
    ceiling across canonical walk fixtures (K22, K24, NC-2 parallelogram Wedge2C4
    caught as c_even=1 with explicit collapse hyperplane, CycleA2 with free=[],
    CycleC) + 200 random rank-(k+1) matrices (100 generic c_even>=2, 100 c_even=1),
    plus exact live-prime untwisted (phi_0) and arbitrarily twisted (R_xi) sums.
  - Suite C (Theorems 3 & 5): Exact constant consolidation (r+2)*3^(r+2)*(p^-3/2 + 4*p^-2)
    vs 9/p on secp256k1 across r=4..37, and generalized q-variable exponent check.
  - Suite D (Theorem 4): 90-digit outward-rounded secp256k1 gates across all 12
    Classical and Elementary branches r=13..18 on SHA-256-locked Paper XLVI K[s]
    (reaching 36.2941Q on byte-aligned r=16, 38.5208Q at r=17, 42.3791Q / G_xi=31.3612Q
    at r=18; gap <= 0.00001b; +1e-6 pad invariance; 1:1 Lean integer bracket certification;
    negative controls NC-3a/b/c).
  - Suite E: Higher-rung r=19..37 Catalan ceilings (65.7075Q at r=32, 67.4429Q at r=37)
    and Level-2/3 frontier diagnostics.

Runs cleanly under `python3 -O` (zero `assert` statements, pure stdlib, zero float in
any certified 90-digit bound).
"""
from __future__ import annotations

import cmath
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
import hashlib
import json
import math
from pathlib import Path
import random
import time

HERE = Path(__file__).resolve().parent
CERT_JSON_PATH = HERE / "secp256k1_k_certificates_p46.json"
RECEIPT_PATH = HERE / "dual_fourier_sl3_level2_receipt.json"
EXPECTED_CERT_SHA256 = "79e66e3e5044ac87a16a54afd10988d685652e535c441a74d32822d6e96657d9"

SECP_P = (1 << 256) - (1 << 32) - 977
IV_PREC = 90


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ==============================================================================
# Pure-Stdlib 90-Digit Directed-Rounding Interval Arithmetic (+, -, *, /, sqrt)
# ==============================================================================

class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal | int | str, hi: Decimal | int | str) -> None:
        self.lo = lo if isinstance(lo, Decimal) else Decimal(lo)
        self.hi = hi if isinstance(hi, Decimal) else Decimal(hi)
        if self.lo > self.hi:
            raise RuntimeError(f"Invalid IV: lo={self.lo} > hi={self.hi}")

    def __add__(self, other: "IV") -> "IV":
        with localcontext() as ctx:
            ctx.prec = IV_PREC
            ctx.rounding = ROUND_FLOOR
            lo = self.lo + other.lo
            ctx.rounding = ROUND_CEILING
            hi = self.hi + other.hi
        return IV(lo, hi)

    def __sub__(self, other: "IV") -> "IV":
        with localcontext() as ctx:
            ctx.prec = IV_PREC
            ctx.rounding = ROUND_FLOOR
            lo = self.lo - other.hi
            ctx.rounding = ROUND_CEILING
            hi = self.hi - other.lo
        return IV(lo, hi)

    def __neg__(self) -> "IV":
        return IV(self.hi.copy_negate(), self.lo.copy_negate())

    def __mul__(self, other: "IV") -> "IV":
        pairs = (
            (self.lo, other.lo),
            (self.lo, other.hi),
            (self.hi, other.lo),
            (self.hi, other.hi),
        )
        with localcontext() as ctx:
            ctx.prec = IV_PREC
            ctx.rounding = ROUND_FLOOR
            lo = min(a * b for a, b in pairs)
            ctx.rounding = ROUND_CEILING
            hi = max(a * b for a, b in pairs)
        return IV(lo, hi)

    def __truediv__(self, other: "IV") -> "IV":
        check(other.lo > 0 or other.hi < 0, f"IV division straddles zero: [{other.lo}, {other.hi}]")
        pairs = (
            (self.lo, other.lo),
            (self.lo, other.hi),
            (self.hi, other.lo),
            (self.hi, other.hi),
        )
        with localcontext() as ctx:
            ctx.prec = IV_PREC
            ctx.rounding = ROUND_FLOOR
            lo = min(a / b for a, b in pairs)
            ctx.rounding = ROUND_CEILING
            hi = max(a / b for a, b in pairs)
        return IV(lo, hi)

    def sqrt(self) -> "IV":
        check(self.lo >= 0, f"IV sqrt on negative interval [{self.lo}, {self.hi}]")
        if self.lo == 0 and self.hi == 0:
            return IV(Decimal(0), Decimal(0))
        # Python Decimal.sqrt() ignores ROUND_FLOOR/ROUND_CEILING (always ROUND_HALF_EVEN).
        # Step outward in IV_PREC and verify exact (2*IV_PREC+10)-digit rational enclosure
        # lo^2 <= self.lo and hi^2 >= self.hi!
        ctx_step = Context(prec=IV_PREC)
        lo = ctx_step.sqrt(self.lo)
        hi = ctx_step.sqrt(self.hi)
        with localcontext() as ctx:
            ctx.prec = 2 * IV_PREC + 10
            while lo > 0 and (lo * lo) > self.lo:
                lo = ctx_step.next_minus(lo)
            while (hi * hi) < self.hi:
                hi = ctx_step.next_plus(hi)
            check(lo >= 0 and (lo * lo) <= self.lo, "IV.sqrt lower enclosure failed")
            check((hi * hi) >= self.hi, "IV.sqrt upper enclosure failed")
            check(lo <= hi, "IV.sqrt inverted interval")
        return IV(lo, hi)


def iv_const(n: int) -> IV:
    with localcontext() as ctx:
        ctx.prec = IV_PREC
        ctx.rounding = ROUND_FLOOR
        lo = Decimal(n) + Decimal(0)
        ctx.rounding = ROUND_CEILING
        hi = Decimal(n) + Decimal(0)
    return IV(lo, hi)


def _iv_atan_inv(m: int) -> IV:
    s = IV(0, 0)
    inv_m = iv_const(1) / iv_const(m)
    inv_m2 = inv_m * inv_m
    p = inv_m
    k = 0
    eps = Decimal(10) ** (-(IV_PREC - 4))
    while True:
        term = p / iv_const(2 * k + 1)
        s = (s + term) if (k % 2 == 0) else (s - term)
        p = p * inv_m2
        k += 1
        if p.hi < eps:
            rem = p / iv_const(2 * k + 1)
            return s + IV(rem.hi.copy_negate(), rem.hi)


def _iv_ln_small_rat(num: int, den: int) -> IV:
    t = iv_const(num) / iv_const(den)
    t2 = t * t
    s = IV(0, 0)
    p = t
    k = 0
    eps = Decimal(10) ** (-(IV_PREC - 4))
    while True:
        s = s + p / iv_const(2 * k + 1)
        p = p * t2
        k += 1
        if p.hi < eps:
            rem = (iv_const(2) * p) / (iv_const(2 * k + 1) * (iv_const(1) - t2))
            return iv_const(2) * s + IV(Decimal(0), rem.hi)


PI_IV = iv_const(16) * _iv_atan_inv(5) - iv_const(4) * _iv_atan_inv(239)
LN2_IV = _iv_ln_small_rat(1, 3)


def iv_ln_pos_scalar(x: Decimal) -> IV:
    check(x > 0, f"iv_ln_pos_scalar non-positive: {x}")
    m = x
    e = 0
    with localcontext() as ctx:
        ctx.prec = IV_PREC + 20
        two = Decimal(2)
        hi_lim = Decimal("1.42")
        lo_lim = Decimal("0.70")
        while m > hi_lim:
            m /= two
            e += 1
        while m < lo_lim:
            m *= two
            e -= 1
    m_iv = (IV(x, x) / iv_const(1 << e)) if e >= 0 else (IV(x, x) * iv_const(1 << (-e)))
    t_iv = (m_iv - iv_const(1)) / (m_iv + iv_const(1))
    t2_iv = t_iv * t_iv
    s = IV(0, 0)
    tpow = t_iv
    k = 0
    eps = Decimal(10) ** (-(IV_PREC - 4))
    while True:
        s = s + tpow / iv_const(2 * k + 1)
        tpow = tpow * t2_iv
        k += 1
        max_abs = max(tpow.lo.copy_abs(), tpow.hi.copy_abs())
        if max_abs < eps:
            denom_lo = (iv_const(1) - t2_iv).lo
            check(denom_lo > 0, "iv_ln denom_lo <= 0")
            with localcontext() as ctx:
                ctx.prec = IV_PREC
                ctx.rounding = ROUND_FLOOR
                denom_prod = Decimal(2 * k + 1) * denom_lo
                check(denom_prod > 0, "iv_ln denom_prod <= 0")
                ctx.rounding = ROUND_CEILING
                rem = (Decimal(2) * max_abs) / denom_prod
            ln_m = iv_const(2) * s + IV(rem.copy_negate(), rem)
            return iv_const(e) * LN2_IV + ln_m


def iv_ln(x: IV) -> IV:
    check(x.lo > 0, f"iv_ln non-positive: [{x.lo}, {x.hi}]")
    if x.lo == x.hi:
        return iv_ln_pos_scalar(x.lo)
    return IV(iv_ln_pos_scalar(x.lo).lo, iv_ln_pos_scalar(x.hi).hi)


def iv_log2(x: IV) -> IV:
    return iv_ln(x) / LN2_IV


def iv_exp_scalar(x: Decimal) -> IV:
    ax = x.copy_abs()
    s_pow = 0
    scale = 1
    with localcontext() as ctx:
        ctx.prec = IV_PREC
        ax64 = ax * Decimal(64)
        while ax64 > Decimal(scale):
            s_pow += 1
            scale <<= 1
    y_iv = IV(x, x) / iv_const(scale)
    total = iv_const(1)
    term = iv_const(1)
    j = 1
    eps = Decimal(10) ** (-(IV_PREC - 4))
    y_max = max(y_iv.lo.copy_abs(), y_iv.hi.copy_abs())
    while True:
        term = term * y_iv / iv_const(j)
        total = total + term
        j += 1
        max_abs = max(term.lo.copy_abs(), term.hi.copy_abs())
        if max_abs < eps:
            with localcontext() as ctx:
                ctx.prec = IV_PREC
                ctx.rounding = ROUND_CEILING
                rem = (Decimal(2) * max_abs * y_max) / Decimal(j)
            res = total + IV(rem.copy_negate(), rem)
            break
    check(res.lo > 0, "iv_exp non-positive")
    for _ in range(s_pow):
        res = res * res
    return res


def iv_exp(x: IV) -> IV:
    if x.lo == x.hi:
        return iv_exp_scalar(x.lo)
    return IV(iv_exp_scalar(x.lo).lo, iv_exp_scalar(x.hi).hi)


def iv_pow(base: IV, exp: IV) -> IV:
    check(base.lo > 0, f"iv_pow non-positive base: [{base.lo}, {base.hi}]")
    return iv_exp(exp * iv_ln(base))


def iv_log2_sum(vals: list[IV]) -> IV:
    m = max(v.hi for v in vals)
    m_iv = IV(m, m)
    s = IV(0, 0)
    for v in vals:
        s = s + iv_exp((v - m_iv) * LN2_IV)
    return m_iv + iv_log2(s)


def iv_min(a: IV, b: IV) -> IV:
    return IV(min(a.lo, b.lo), min(a.hi, b.hi))


# ==============================================================================
# Finite-Field Linear Algebra & Cubic Elliptic Fourier Helpers
# ==============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


def is_x3_plus_7_irred(p: int) -> bool:
    return p >= 13 and p % 3 == 1 and pow((-7) % p, (p - 1) // 3, p) != 1


def get_omega(p: int) -> int:
    for g in range(2, p):
        if (g * g + g + 1) % p == 0:
            return g
    raise RuntimeError(f"No cube root of unity mod {p}")


def phi0_table(p: int) -> list[int]:
    return [1 if pow((x * x * x + 7) % p, (p - 1) // 2, p) == 1 else -1 for x in range(p)]


def phi0_fft(p: int) -> list[complex]:
    phi = phi0_table(p)
    w_base = -2j * math.pi / p
    return [sum(phi[x] * cmath.exp(w_base * ((h * x) % p)) for x in range(p)) for h in range(p)]


def rref_mod_p(mat: list[list[int]], p: int) -> tuple[list[list[int]], list[int]]:
    A = [[x % p for x in row] for row in mat]
    m, n = len(A), len(A[0])
    pivs: list[int] = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(n)]
        pivs.append(c)
        r += 1
    return A, pivs


def nullspace_basis_mod_p(mat: list[list[int]], p: int) -> list[list[int]]:
    A, pivs = rref_mod_p(mat, p)
    n = len(mat[0])
    piv_set = set(pivs)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis: list[list[int]] = []
    for fc in free_cols:
        v = [0] * n
        v[fc] = 1
        for row_idx, pc in enumerate(pivs):
            v[pc] = (-A[row_idx][fc]) % p
        basis.append(v)
    return basis


# ==============================================================================
# Suite A: Theorem 1 — SL_3 Monodromy, Moments, Non-Self-Duality, Det, 1D GOS
# ==============================================================================

def audit_suite_a_sl3_monodromy() -> dict:
    # Verify secp256k1 satisfies all Theorem 1 arithmetic hypotheses
    check(SECP_P >= 13 and SECP_P % 3 == 1 and SECP_P % 7 != 0, "secp256k1 mod conditions failed")
    check(pow((-7) % SECP_P, (SECP_P - 1) // 3, SECP_P) != 1, "x^3 + 7 must be irreducible mod p_secp")

    primes = [p for p in range(13, 310) if is_prime(p) and is_x3_plus_7_irred(p)]
    check(len(primes) >= 20, f"Expected >= 20 admissible primes <= 307, got {len(primes)}")

    moment_rows = []
    max_s2_norm = 0.0
    max_s3_norm = 0.0
    s6_norms: list[tuple[int, float]] = []
    max_gos_ratio = 0.0

    for p in primes:
        hat = phi0_fft(p)
        sqp = math.sqrt(p)
        # Verify exact mu_3 invariance hat(omega * h) == hat(h) and conjugation hat(-h) == conj(hat(h))
        w = get_omega(p)
        for h in range(1, min(p, 15)):
            check(abs(hat[(w * h) % p] - hat[h]) < 1e-8, f"mu_3 invariance failed mod {p}")
            check(abs(hat[(-h) % p] - hat[h].conjugate()) < 1e-8, f"conjugation symmetry failed mod {p}")
        # Verify exact Deligne pointwise bound |hat(h)| <= 3*sqrt(p) for h != 0
        max_hat = max(abs(hat[h]) for h in range(1, p))
        check(max_hat <= 3.0 * sqp + 1e-7, f"Deligne rank-3 bound exceeded mod {p}: {max_hat / sqp}")

        vals = [abs(hat[h]) / sqp for h in range(1, p)]
        m2 = sum(v * v for v in vals) / (p - 1)
        m4 = sum(v ** 4 for v in vals) / (p - 1)
        m6 = sum(v ** 6 for v in vals) / (p - 1)

        s2 = abs(sum(hat[h] ** 2 for h in range(1, p))) / (p ** 1.5)
        s3 = abs(sum(hat[h] ** 3 for h in range(1, p))) / (p ** 2.0)
        s6 = abs(sum(hat[h] ** 6 for h in range(1, p))) / (p ** 3.5)
        max_s2_norm = max(max_s2_norm, s2)
        max_s3_norm = max(max_s3_norm, s3)
        s6_norms.append((p, s6))

        if p in (31, 61, 109, 193, 307):
            moment_rows.append({
                "p": p,
                "max_hat_over_sqrtp": round(max_hat / sqp, 4),
                "M2": round(m2, 4),
                "M4": round(m4, 4),
                "M6": round(m6, 4),
                "abs_sum_hat2_over_p15": round(s2, 4),
                "abs_sum_hat3_over_p2": round(s3, 4),
                "abs_sum_hat6_over_p35_NC1": round(s6, 4),
            })

        # 1D shifted multi-product cancellation against exact GOS bound m*3^m * p^{(m+1)/2}
        if p in (31, 61, 109, 193):
            # Test (a) 4-factor distinct/partially-repeated triples, (b) (3, 0) + (1, 0) at distinct shifts,
            # (c) single (3, 0) cubic sum sum_{t!=0} hat(t)^3 (already tested via s3 <= 3*3^3=81)
            for shifts in ((0, 1, 2, 3), (0, 0, 1, 2), (0, 1, 2, (-3) % p), (0, 0, 0, 1), (0, 0, 0, 0)):
                tot = sum(
                    hat[(t + shifts[0]) % p]
                    * hat[(t + shifts[1]) % p]
                    * hat[(t + shifts[2]) % p]
                    * hat[(t + shifts[3]) % p]
                    for t in range(p)
                )
                ratio = abs(tot) / (p ** 2.5)
                check(ratio <= 4.0 * 81.0 + 1e-6, f"1D GOS bound violated mod {p} shifts={shifts}: {ratio}")
                max_gos_ratio = max(max_gos_ratio, ratio)

    # Verify pooled Sato-Tate convergence across primes >= 100 (M2 near 1, M4 near 2, M6 near 6;
    # individual primes have O(1/sqrt(p)) fluctuation on the high-variance 6th moment M6)
    pooled_m2 = sum(
        (sum((abs(h) / math.sqrt(p)) ** 2 for h in phi0_fft(p)[1:]) / (p - 1))
        for p in primes if p >= 100
    ) / sum(1 for p in primes if p >= 100)
    pooled_m4 = sum(
        (sum((abs(h) / math.sqrt(p)) ** 4 for h in phi0_fft(p)[1:]) / (p - 1))
        for p in primes if p >= 100
    ) / sum(1 for p in primes if p >= 100)
    pooled_m6 = sum(
        (sum((abs(h) / math.sqrt(p)) ** 6 for h in phi0_fft(p)[1:]) / (p - 1))
        for p in primes if p >= 100
    ) / sum(1 for p in primes if p >= 100)
    check(abs(pooled_m2 - 1.0) < 0.03, f"Pooled M2 drifted: {pooled_m2}")
    check(1.75 < pooled_m4 < 2.25, f"Pooled M4 outside SL_3 band: {pooled_m4}")
    check(4.5 < pooled_m6 < 7.5, f"Pooled M6 outside SL_3 band: {pooled_m6}")
    # Non-self-duality (SO_3 would have |sum hat^2| ~ p^2 => ratio ~ sqrt(p))
    check(max_s2_norm < 5.0, f"Non-self-duality violated: max |sum hat^2|/p^1.5 = {max_s2_norm}")
    # Order-2 determinant (trivial det would have |sum hat^3| ~ p^2.5 => ratio ~ sqrt(p))
    check(max_s3_norm < 5.0, f"Order-2 det violated: max |sum hat^3|/p^2 = {max_s3_norm}")
    # NC-1: det^2 = 1 forces |sum hat^6|/p^3.5 to grow like sqrt(p) (exceeding 10 at p=307)
    s6_307 = dict(s6_norms)[307]
    check(s6_307 > 10.0, f"NC-1 failed: |sum hat^6|/p^3.5 at p=307 was {s6_307} (expected > 10)")

    return {
        "admissible_primes_checked": len(primes),
        "secp256k1_x3_plus_7_irred": True,
        "pooled_M2_p_ge_100": round(pooled_m2, 4),
        "pooled_M4_p_ge_100": round(pooled_m4, 4),
        "pooled_M6_p_ge_100": round(pooled_m6, 4),
        "max_abs_sum_hat2_over_p15": round(max_s2_norm, 4),
        "max_abs_sum_hat3_over_p2": round(max_s3_norm, 4),
        "nc1_abs_sum_hat6_over_p35_p307": round(s6_307, 4),
        "max_1d_4prod_over_p25": round(max_gos_ratio, 4),
        "gos_theoretical_cap_m4": 324,
        "sample_primes": moment_rows,
    }


# ==============================================================================
# Suite B: Theorem 2 — Dual-Series-Pair Duality & Live-Prime Untwisted/Twisted
# ==============================================================================

def analyze_dual_series_pairs(E_rows: list[list[int]], p: int, name: str = "") -> dict:
    m = len(E_rows)
    d_cols = len(E_rows[0])
    w = get_omega(p)
    ET = [[E_rows[i][j] % p for i in range(m)] for j in range(d_cols)]
    K_basis = nullspace_basis_mod_p(ET, p)
    kprime = len(K_basis)
    rk = m - kprime
    h_vecs = [tuple(K_basis[r][j] for r in range(kprime)) for j in range(m)]
    loops = [j for j, hv in enumerate(h_vecs) if all(x == 0 for x in hv)]

    classes: dict[tuple[int, ...], list[tuple[int, int]]] = {}
    for j, hv in enumerate(h_vecs):
        if all(x == 0 for x in hv):
            continue
        nz = next(x for x in hv if x != 0)
        inv = pow(nz, p - 2, p)
        canon = tuple((x * inv) % p for x in hv)
        classes.setdefault(canon, []).append((j, nz))

    unpaired_classes = []
    pairs: list[tuple[int, int]] = []
    for canon, items in classes.items():
        buckets: dict[int, list[int]] = {}
        for j, c in items:
            c3 = pow(c, 3, p)
            buckets.setdefault(c3, []).append(j)
        class_ok = True
        visited: set[int] = set()
        for c3, js in buckets.items():
            if c3 in visited:
                continue
            neg_c3 = (-c3) % p
            visited.add(c3)
            visited.add(neg_c3)
            js_neg = buckets.get(neg_c3, [])
            if len(js) != len(js_neg):
                class_ok = False
            else:
                for a, b in zip(js, js_neg):
                    pairs.append((a, b))
        if not class_ok:
            unpaired_classes.append((canon, items))

    max_class_sz = max((len(it) for it in classes.values()), default=0)
    constructed_hp = False
    if not unpaired_classes and not loops and 2 * (rk - 1) == m:
        v_list = []
        for a, b in pairs:
            nu_found = None
            for nu in range(3):
                wnu = pow(w, nu, p)
                if all((h_vecs[a][r] + wnu * h_vecs[b][r]) % p == 0 for r in range(kprime)):
                    nu_found = nu
                    break
            check(nu_found is not None, f"Failed to recover mu_3 phase on pair ({a}, {b})")
            aug = [list(E_rows[i]) + [1 if i == a else (pow(w, nu_found, p) if i == b else 0)] for i in range(m)]
            R, pivs = rref_mod_p(aug, p)
            check(d_cols not in pivs, f"u_t not in col(E) for pair ({a}, {b})")
            v = [0] * d_cols
            for row_idx, pc in enumerate(pivs):
                v[pc] = R[row_idx][d_cols]
            v_list.append((v, a, b, nu_found))
        # Verify exact codimension-1 collapse on H = span(v_list)
        v_mat = [v for v, _, _, _ in v_list]
        _, hpivs = rref_mod_p(v_mat, p)
        check(len(hpivs) == rk - 1, f"Constructed collapse hyperplane has wrong dim {len(hpivs)} != {rk - 1}")
        for v_s, _, _, _ in v_list:
            for _, a, b, nu_t in v_list:
                la = sum(E_rows[a][j] * v_s[j] for j in range(d_cols)) % p
                lb = sum(E_rows[b][j] * v_s[j] for j in range(d_cols)) % p
                check(lb == (pow(w, nu_t, p) * la) % p, "Collapse identity failed on H!")
        constructed_hp = True

    return {
        "name": name,
        "m": m,
        "rk": rk,
        "kprime": kprime,
        "loops": len(loops),
        "max_parallel_class": max_class_sz,
        "unpaired_classes": len(unpaired_classes),
        "constructed_codim1_hyperplane": constructed_hp,
    }


def walk_E(U_pts: list[tuple[int, ...]], W_pts: list[tuple[int, ...]], seq_idx: list[tuple[int, int]]) -> list[list[int]]:
    r = len(seq_idx)
    edges = []
    for i in range(r):
        u1, w1 = seq_idx[i]
        u2, _ = seq_idx[(i + 1) % r]
        edges.append((U_pts[u1], W_pts[w1]))
        edges.append((U_pts[u2], W_pts[w1]))
    cnt: dict[tuple, int] = {}
    for e in edges:
        cnt[e] = cnt.get(e, 0) + 1
    odd = [e for e, c in cnt.items() if c % 2 == 1]
    return [[1] + list(u) + list(w) for u, w in odd]


def audit_suite_b_duality_and_live_sums() -> dict:
    p_alg = 31
    E_K22 = walk_E([(0, 0), (1, 0)], [(0, 0), (0, 1)], [(0, 0), (1, 1)])
    E_K24 = walk_E([(0, 0, 0, 0), (1, 0, 0, 0)],
                   [(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)],
                   [(0, 0), (1, 1), (0, 2), (1, 3)])
    # Parallelogram-W Wedge2C4: c_even = 1 (NC-2!), caught by Dual-Series Duality
    E_W2C4 = walk_E([(0, 0), (1, 0), (0, 1)], [(0, 0), (1, 0), (0, 1), (1, 1)],
                    [(0, 0), (1, 1), (0, 2), (2, 3)])
    # CycleA2: free = [] (zero free edges!), c_even = 2
    E_CycA2 = walk_E([(0, 0), (1, 0), (1, 1), (0, 1)], [(0, 0), (1, 0), (1, 1), (0, 1)],
                     [(0, 0), (1, 1), (2, 2), (3, 3)])
    # CycleC: generic 8-cycle, c_even = 2
    E_CycC = walk_E([(0, 0), (1, 0), (0, 1), (2, 3)], [(0, 0), (1, 0), (0, 1), (5, 7)],
                    [(0, 0), (1, 1), (2, 2), (3, 3)])

    fixtures = {}
    for name, E in [("K22", E_K22), ("K24", E_K24), ("Wedge2C4_NC2", E_W2C4),
                    ("CycleA2_free0", E_CycA2), ("CycleC", E_CycC)]:
        res = analyze_dual_series_pairs(E, p_alg, name)
        fixtures[name] = res
        check(res["max_parallel_class"] <= 4, f"Parallel class > 4 on {name}: {res}")

    check(fixtures["K22"]["constructed_codim1_hyperplane"], "K22 must construct codim-1 collapse hyperplane")
    check(fixtures["K24"]["constructed_codim1_hyperplane"], "K24 must construct codim-1 collapse hyperplane")
    check(fixtures["Wedge2C4_NC2"]["constructed_codim1_hyperplane"], "Parallelogram Wedge2C4 (NC-2) must construct codim-1 hyperplane")
    check(fixtures["CycleA2_free0"]["unpaired_classes"] == 4, "CycleA2 must have 4 unpaired classes")
    check(fixtures["CycleC"]["unpaired_classes"] == 8, "CycleC must have 8 unpaired classes")

    # 200 randomized rank-(k+1) matrices over F_31 (100 generic c_even>=2 + 100 structured c_even=1)
    rng = random.Random(20261230)
    n_gen = 0
    n_c1 = 0
    max_par_seen = 0
    while n_gen < 100:
        k = rng.choice([3, 4, 5, 6])
        E = [[1] + [rng.randrange(p_alg) for _ in range(k)] for _ in range(2 * k)]
        _, pivs = rref_mod_p(E, p_alg)
        if len(pivs) != k + 1:
            continue
        res = analyze_dual_series_pairs(E, p_alg)
        if res["loops"] > 0:
            continue
        check(res["max_parallel_class"] <= 4, f"Generic matrix exceeded size-4 ceiling: {res}")
        check(res["unpaired_classes"] >= 1, f"Generic matrix unexpectedly paired: {res}")
        max_par_seen = max(max_par_seen, res["max_parallel_class"])
        n_gen += 1

    while n_c1 < 100:
        k = rng.choice([3, 4, 5, 6])
        # Build explicit c_even = 1 with rank k + 1: k independent base rows + paired shifts along a single collapse direction
        base = [[1] + [rng.randrange(p_alg) for _ in range(k)] for _ in range(k)]
        # Make col 1 zero on base rows (so H = {x_1 = 0} is a codim-1 collapse hyperplane)
        for row in base:
            row[1] = 0
        E = []
        for row in base:
            E.append(list(row))
            r2 = list(row)
            r2[1] = rng.randrange(1, p_alg)
            E.append(r2)
        _, pivs = rref_mod_p(E, p_alg)
        if len(pivs) != k + 1:
            continue
        res = analyze_dual_series_pairs(E, p_alg)
        if res["loops"] > 0:
            continue
        check(res["constructed_codim1_hyperplane"], f"Structured c_even=1 failed to construct collapse hyperplane: {res}")
        check(res["max_parallel_class"] <= 4, f"Structured c_even=1 exceeded size-4 ceiling: {res}")
        n_c1 += 1

    # Exact complex-valued primal vs. dual-Fourier sign check (Theorem 4.1 eq. (9): E_odd^T h = -Lambda)
    # on CycleA2_free0 at p = 13 with Lambda = (3, 2, 0, 0, 0) (3x_0 + 2V_1)
    p13 = 13
    hat13 = phi0_fft(p13)
    phi13 = []
    for x in range(p13):
        val = (x * x * x + 7) % p13
        check(val != 0, f"x^3 + 7 had root mod {p13}")
        phi13.append(1 if pow(val, (p13 - 1) // 2, p13) == 1 else -1)
    w13 = [complex(math.cos(2.0 * math.pi * k / p13), math.sin(2.0 * math.pi * k / p13)) for k in range(p13)]
    rows13 = [[E_CycA2[i][j] % p13 for j in range(5)] for i in range(8)]
    lam13 = [3, 2, 0, 0, 0]
    primal_acc = 0j
    for x0 in range(p13):
        for v1 in range(p13):
            tw = w13[(lam13[0] * x0 + lam13[1] * v1) % p13]
            for v2 in range(p13):
                for w1 in range(p13):
                    base_lin = [(rows13[i][0] * x0 + rows13[i][1] * v1 + rows13[i][2] * v2 + rows13[i][3] * w1) % p13 for i in range(8)]
                    c4 = [rows13[i][4] for i in range(8)]
                    acc_w2 = 0
                    for w2 in range(p13):
                        prod_val = 1
                        for i in range(8):
                            prod_val *= phi13[(base_lin[i] + c4[i] * w2) % p13]
                        acc_w2 += prod_val
                    primal_acc += tw * acc_w2
    S_primal_p13 = primal_acc / (p13 ** 5)
    # Solve E_CycA2^T h0 = -Lambda mod 13 via augmented RREF
    ET13 = [[rows13[i][j] for i in range(8)] for j in range(5)]
    Kb13 = nullspace_basis_mod_p(ET13, p13)
    check(len(Kb13) == 3, "Expected dim ker(E_CycA2^T) = 3 mod 13")
    neg_lam13 = [(-x) % p13 for x in lam13]
    aug = [ET13[r][:] + [neg_lam13[r]] for r in range(5)]
    piv_cols = []
    rr = 0
    for cc in range(8):
        piv = None
        for r2 in range(rr, 5):
            if aug[r2][cc] % p13 != 0:
                piv = r2
                break
        if piv is None:
            continue
        aug[rr], aug[piv] = aug[piv], aug[rr]
        inv_p = pow(aug[rr][cc], p13 - 2, p13)
        aug[rr] = [(x * inv_p) % p13 for x in aug[rr]]
        for r2 in range(5):
            if r2 != rr and aug[r2][cc] != 0:
                f = aug[r2][cc]
                aug[r2] = [(aug[r2][k] - f * aug[rr][k]) % p13 for k in range(9)]
        piv_cols.append(cc)
        rr += 1
    check(len(piv_cols) == 5, "Expected full rank 5 for CycleA2 mod 13")
    h0_neg = [0] * 8
    for idx_r, pc in enumerate(piv_cols):
        h0_neg[pc] = aug[idx_r][8]
    for r2 in range(5):
        check(sum(ET13[r2][j] * h0_neg[j] for j in range(8)) % p13 == neg_lam13[r2],
              "Particular solution failed E^T h0 = -Lambda mod 13")
    h0_pos = [(-x) % p13 for x in h0_neg]
    k0_13, k1_13, k2_13 = Kb13[0], Kb13[1], Kb13[2]
    dual_neg_acc = 0j
    dual_pos_acc = 0j
    for a in range(p13):
        for b in range(p13):
            for c in range(p13):
                pn = 1.0 + 0j
                pp = 1.0 + 0j
                for j in range(8):
                    yj = (a * k0_13[j] + b * k1_13[j] + c * k2_13[j]) % p13
                    pn *= hat13[(h0_neg[j] + yj) % p13]
                    pp *= hat13[(h0_pos[j] + yj) % p13]
                dual_neg_acc += pn
                dual_pos_acc += pp
    S_dual_neg_p13 = dual_neg_acc / (p13 ** 8)
    S_dual_pos_p13 = dual_pos_acc / (p13 ** 8)
    check(abs(S_primal_p13 - S_dual_neg_p13) < 1e-12,
          f"Complex sign mismatch: primal={S_primal_p13}, dual(-Lambda)={S_dual_neg_p13}")
    check(abs(S_primal_p13.imag) > 1e-4 and abs(S_primal_p13 - S_dual_pos_p13) > 1e-4,
          f"Expected nonzero imaginary part distinguishing -Lambda vs +Lambda: {S_primal_p13}")
    check(abs(S_dual_pos_p13 - S_primal_p13.conjugate()) < 1e-12,
          f"Expected +Lambda coset to equal complex conjugate: {S_dual_pos_p13} vs {S_primal_p13.conjugate()}")

    # Live-prime exact untwisted, single general additive twist (E^T h0 = -Lambda), AND full 2^8-averaged R_{xi=1}
    # cosine-product expectations on Wedge2C4 (NC-2), CycleA2 (free=[]), and CycleC
    live_sums = []
    max_ceven_ge2_raw_sp15 = 0.0
    for p in (31, 37, 43, 61):
        hat = phi0_fft(p)
        for name, E in [("Wedge2C4_NC2", E_W2C4), ("CycleA2_free0", E_CycA2), ("CycleC", E_CycC)]:
            ET = [[E[i][j] % p for i in range(8)] for j in range(5)]
            Kb = nullspace_basis_mod_p(ET, p)
            check(len(Kb) == 3, f"Expected dim ker(E^T) = 3 for {name} mod {p}")
            k0, k1, k2 = Kb[0], Kb[1], Kb[2]
            # Precompute kernel coordinate offsets for fast coset evaluation
            ker_pts = [
                tuple((a * k0[j] + b * k1[j] + c * k2[j]) % p for j in range(8))
                for a in range(p) for b in range(p) for c in range(p)
            ]

            def eval_coset(h0_vec: list[int]) -> complex:
                h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7 = h0_vec
                tot_c = 0j
                for y0, y1, y2, y3, y4, y5, y6, y7 in ker_pts:
                    tot_c += (
                        hat[(h0_0 + y0) % p] * hat[(h0_1 + y1) % p]
                        * hat[(h0_2 + y2) % p] * hat[(h0_3 + y3) % p]
                        * hat[(h0_4 + y4) % p] * hat[(h0_5 + y5) % p]
                        * hat[(h0_6 + y6) % p] * hat[(h0_7 + y7) % p]
                    )
                return tot_c / (p ** 8)

            # 1) Untwisted (h0 = 0) and 2) Single general additive twist (particular sol h0 = (1,2,0,...,0) to E^T h0 = -Lambda)
            for mode, h0 in [("untwisted", [0] * 8), ("additive_twist", [1, 2, 0, 0, 0, 0, 0, 0])]:
                S = eval_coset(h0)
                sp15 = abs(S) * (p ** 1.5)
                sp10 = abs(S) * p
                if name != "Wedge2C4_NC2":
                    thm3_cap = 6 * (3 ** 6) * (1.0 + 4.0 / math.sqrt(p))
                    check(sp15 <= thm3_cap, f"Theorem 4.1 cap exceeded on {name} {mode} mod {p}: {sp15}")
                    check(sp15 < 5.0, f"Unexpectedly large |S|*p^1.5 on {name} {mode} mod {p}: {sp15}")
                    if sp15 > max_ceven_ge2_raw_sp15:
                        max_ceven_ge2_raw_sp15 = sp15
                live_sums.append({
                    "p": p,
                    "walk": name,
                    "mode": mode,
                    "abs_S_times_p": round(sp10, 4),
                    "abs_S_times_p15": round(sp15, 4),
                })

            # 3) Exact full 2^8-averaged R_{xi=1} cosine product E[prod phi_0(l_j) cos(2pi l_j / p)]
            # Expanding cos(2pi l_j/p) = (e_p(l_j) + e_p(-l_j))/2 yields additive twists Lambda = E^T eps,
            # so E^T h0 = -Lambda is solved by h0 = -eps mod p.
            if p in (31, 37, 43):
                # Group all 256 sign vectors eps in {+1, -1}^8 by -Lambda = -E^T eps mod p; use +/- symmetry!
                coset_weights: dict[tuple[int, ...], tuple[int, list[int]]] = {}
                for mask in range(256):
                    eps = [1 if ((mask >> j) & 1) else (p - 1) for j in range(8)]
                    neg_eps = [(-x) % p for x in eps]
                    neg_lam = tuple(sum(ET[row][j] * neg_eps[j] for j in range(8)) % p for row in range(5))
                    pos_lam = tuple((-x) % p for x in neg_lam)
                    canon = neg_lam if neg_lam <= pos_lam else pos_lam
                    if canon in coset_weights:
                        cnt, rep = coset_weights[canon]
                        coset_weights[canon] = (cnt + 1, rep)
                    else:
                        rep = neg_eps if neg_lam == canon else eps
                        coset_weights[canon] = (1, rep)
                r1_sum = 0.0
                for cnt, rep in coset_weights.values():
                    # Since canon and -canon are conjugate, real part sums identically over +/- pairs
                    r1_sum += cnt * eval_coset(rep).real
                S_r1 = r1_sum / 256.0
                sp15_r1 = abs(S_r1) * (p ** 1.5)
                sp10_r1 = abs(S_r1) * p
                if name != "Wedge2C4_NC2":
                    thm3_cap = 6 * (3 ** 6) * (1.0 + 4.0 / math.sqrt(p))
                    check(sp15_r1 <= thm3_cap, f"Theorem 4.1 cap exceeded on {name} R_xi_1 mod {p}: {sp15_r1}")
                    check(sp15_r1 < 5.0, f"Unexpectedly large |S|*p^1.5 on {name} R_xi_1 mod {p}: {sp15_r1}")
                    if sp15_r1 > max_ceven_ge2_raw_sp15:
                        max_ceven_ge2_raw_sp15 = sp15_r1
                if p == 31 and name == "CycleA2_free0":
                    # Cross-check exact primal value 0.1591486 / 31^1.5 => |S|*p^1.5 == 0.1591486
                    check(abs(sp15_r1 - 0.1591486) < 1e-5, f"CycleA2 R_1 mod 31 mismatch: {sp15_r1}")
                live_sums.append({
                    "p": p,
                    "walk": name,
                    "mode": "exact_R_xi_1",
                    "distinct_cosets": len(coset_weights),
                    "abs_S_times_p": round(sp10_r1, 4),
                    "abs_S_times_p15": round(sp15_r1, 4),
                })

    # Outward-ceiled maximum before rounding (CycleA2 untwisted mod 31 is 315007 / 31^{7/2} = 1.899128... < 1.8992)
    check(max_ceven_ge2_raw_sp15 < 1.8992, f"Raw max |S|*p^1.5 exceeded 1.8992: {max_ceven_ge2_raw_sp15}")
    check((10000 * 315007) ** 2 < (18992 ** 2) * (31 ** 7), "Integer upper enclosure for 315007/31^{7/2} < 1.8992 failed")
    max_ceven_ge2_ceil4 = math.ceil(max_ceven_ge2_raw_sp15 * 10000.0) / 10000.0

    # NC-2 check: untwisted Wedge2C4 (c_even=1) stays Omega(1/p) (|S|*p >= 0.85 at p=61)
    w_nc2_p61 = next(x for x in live_sums if x["p"] == 61 and x["walk"] == "Wedge2C4_NC2" and x["mode"] == "untwisted")
    check(w_nc2_p61["abs_S_times_p"] >= 0.85, f"NC-2 failed: Wedge2C4 untwisted |S|*p at p=61 = {w_nc2_p61['abs_S_times_p']}")

    return {
        "fixtures": fixtures,
        "complex_sign_check_p13_CycleA2": {
            "p": p13,
            "Lambda": lam13,
            "primal_re": round(S_primal_p13.real, 9),
            "primal_im": round(S_primal_p13.imag, 9),
            "dual_neg_lambda_re": round(S_dual_neg_p13.real, 9),
            "dual_neg_lambda_im": round(S_dual_neg_p13.imag, 9),
            "abs_diff_neg_lambda": f"{abs(S_primal_p13 - S_dual_neg_p13):.3e}",
            "dual_pos_lambda_im_conjugate": round(S_dual_pos_p13.imag, 9),
        },
        "random_generic_ceven_ge2_verified": n_gen,
        "random_structured_ceven_1_verified": n_c1,
        "max_parallel_class_seen": max_par_seen,
        "live_prime_sums_count": len(live_sums),
        "nc2_wedge2c4_p61_abs_S_times_p": w_nc2_p61["abs_S_times_p"],
        "max_ceven_ge2_abs_S_times_p15_raw": round(max_ceven_ge2_raw_sp15, 6),
        "max_ceven_ge2_abs_S_times_p15_ceil4": max_ceven_ge2_ceil4,
        "sample_live_sums": [x for x in live_sums if x["p"] in (31, 43, 61)],
    }


# ==============================================================================
# Suite C: Theorems 3 & 5 — Exact Constants & Generalized q-Variable Master Law
# ==============================================================================

def audit_suite_c_constants_and_q_law() -> dict:
    P_iv = iv_const(SECP_P)
    inv_p = iv_const(1) / P_iv
    inv_p15 = inv_p / P_iv.sqrt()
    inv_p2 = inv_p * inv_p
    nine_over_p_log2 = iv_log2(iv_const(9) * inv_p)

    gains = {}
    for r in (4, 8, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 32, 37):
        c_sl3 = iv_const((r + 2) * (3 ** (r + 2)))
        b_sl3 = c_sl3 * inv_p15 + iv_const(4) * c_sl3 * inv_p2
        gain_bits = (nine_over_p_log2 - iv_log2(b_sl3)).lo
        gains[r] = str(gain_bits.quantize(Decimal("0.01"), rounding=ROUND_FLOOR))
        if r == 18:
            check(gain_bits > Decimal("95.0"), f"r=18 gain vs 9/p < 95b: {gain_bits}")
        if r == 37:
            check(gain_bits > Decimal("63.0"), f"r=37 gain vs 9/p < 63b: {gain_bits}")

    # Verify generalized q-variable good-fiber AND codimension-c bad-locus exponent identities
    q_checks = 0
    bad_c_checks = 0
    for r in range(2, 20):
        m = 2 * r
        for d_odd in range(r + 1, m):
            kprime = m - d_odd
            for q in range(0, kprime + 1):
                lhs = 3 * (kprime - q) + q + (m - (kprime - q)) + (2 * d_odd - m + q)
                check(lhs == 2 * m, f"q-variable good-fiber exponent mismatch at ({m},{d_odd},{q})")
                q_checks += 1
                for c in range(1, kprime - q + 1):
                    lhs_b = 3 * (kprime - q - c) + c + (m - (kprime - q)) + 2 * q + (2 * d_odd - m + 2 * c)
                    check(lhs_b == 2 * m, f"q-variable codim-c bad-locus mismatch at ({m},{d_odd},{q},{c})")
                    bad_c_checks += 1

    # NC-4 (q = 3 codimension-1 sharpness witness): 4 concatenated 4-cycles (m=16, d_odd=11, k'=5)
    # where F(s) = sum_t H(s-t) H(t)^2 H(-t) obeys O(p^{5/2}) for s != 0 yet S_0 = p^{-16} sum_s |F(s)|^4 >= p^{-4}
    # (exceeding p^{-9/2} = p^{-(2*11 - 16 + 3)/2}, confirming codim-1 trivial bounds stall at q = 2!)
    nc4_witness = []
    for p_nc4 in (31, 61):
        hat = phi0_fft(p_nc4)
        F_vals = [
            sum(hat[(s - t) % p_nc4] * (hat[t] ** 2) * hat[(-t) % p_nc4] for t in range(p_nc4))
            for s in range(p_nc4)
        ]
        S0_nc4 = sum(abs(v) ** 4 for v in F_vals) / (p_nc4 ** 16)
        check(S0_nc4 * (p_nc4 ** 4) >= 1.0 - 1e-9, f"NC-4 Parseval floor violated mod {p_nc4}: {S0_nc4 * p_nc4**4}")
        max_nonzero_F = max(abs(F_vals[s]) / (p_nc4 ** 2.5) for s in range(1, p_nc4))
        nc4_witness.append({
            "p": p_nc4,
            "S0_times_p4": round(S0_nc4 * (p_nc4 ** 4), 4),
            "S0_times_p45": round(S0_nc4 * (p_nc4 ** 4.5), 4),
            "max_nonzero_F_over_p25": round(max_nonzero_F, 4),
        })

    return {
        "sl3_gain_over_9_over_p_bits": gains,
        "q_variable_good_identities_checked": q_checks,
        "q_variable_bad_codim_identities_checked": bad_c_checks,
        "nc4_q3_codim1_sharpness_witness": nc4_witness,
    }


# ==============================================================================
# Suite D: Theorem 4 — 90-Digit secp256k1 Gates (r = 13..18) & Lean Brackets
# ==============================================================================

_CEVEN1_CACHE: dict[tuple[int, int], tuple[IV, dict]] = {}


_ZP_IV_CACHE: dict[int, IV] = {}


def _zeta_iv(r: int) -> IV:
    if r in _ZP_IV_CACHE:
        return _ZP_IV_CACHE[r]
    p_iv = iv_const(2 * r) / iv_const(2 * r - 1)
    neg_p_iv = -p_iv
    one_m_p_iv = iv_const(1) - p_iv
    p_m_1_iv = p_iv - iv_const(1)
    N_z = 256
    s_iv = IV(0, 0)
    for k in range(1, N_z):
        s_iv = s_iv + iv_pow(iv_const(k), neg_p_iv)
    n_iv = iv_const(N_z)
    n_mp = iv_pow(n_iv, neg_p_iv)
    integ = iv_pow(n_iv, one_m_p_iv) / p_m_1_iv
    t1 = n_mp / iv_const(2)
    t2 = (p_iv * n_mp) / (iv_const(12) * n_iv)
    t3 = (p_iv * (p_iv + iv_const(1)) * (p_iv + iv_const(2)) * n_mp) / (iv_const(720) * iv_const(N_z ** 3))
    upper_tail = integ + t1 + t2
    lower_tail = upper_tail - t3
    res = s_iv + IV(lower_tail.lo, upper_tail.hi)
    _ZP_IV_CACHE[r] = res
    return res


def catalan_excess_iv(r: int, M: int) -> IV:
    C_r = math.comb(2 * r, r) // (r + 1)
    nar_sum = 0
    exc = IV(0, 0)
    for a in range(1, r + 1):
        b = r + 1 - a
        nar = math.comb(r, a) * math.comb(r, a - 1) // r
        nar_sum += nar
        nar_iv = iv_const(nar)
        for sU in range(a):
            dU = (a - 1) - sU
            facU = iv_const(math.comb(a - 1, sU)) / iv_const(M ** ((r - sU) * dU))
            for sW in range(b):
                dW = (b - 1) - sW
                delta = dU + dW
                if delta == 0:
                    continue
                facW = iv_const(math.comb(b - 1, sW)) / iv_const(M ** ((r - sW) * dW))
                exc = exc + nar_iv * facU * facW / iv_const(1 << (r - delta))
    check(nar_sum == C_r, f"Narayana sum mismatch at r={r}")
    main_iv = iv_const(C_r) / iv_const(1 << r)
    return exc / main_iv


def ceven1_d_rplus1_ub_iv(r: int, M: int) -> tuple[IV, dict]:
    key = (r, M)
    if key in _CEVEN1_CACHE:
        return _CEVEN1_CACHE[key]
    check(3 * M * M < SECP_P, f"3*M^2 >= p_secp at r={r}, M={M}")
    check(((r - 1) * (M - 1) ** 2) ** (r - 1) < SECP_P ** 2, f"Hadamard rank-lock failed at r={r}, M={M}")
    L_int = M ** r
    log2_L_iv = iv_log2(iv_const(L_int))
    log2_P_iv = iv_log2(iv_const(SECP_P))
    log2_9_iv = iv_log2(iv_const(9))
    C_r = math.comb(2 * r, r) // (r + 1)
    log2_cat_iv = iv_log2(iv_const(C_r))

    S2 = [[0] * (r + 1) for _ in range(r + 1)]
    S2[0][0] = 1
    for n in range(1, r + 1):
        for k in range(1, n + 1):
            S2[n][k] = k * S2[n - 1][k] + S2[n - 1][k - 1]

    F1_iv: dict[int, IV] = {}
    for a in range(1, r + 1):
        tot = sum(r * ((2 * h + 1) ** (r - 1)) * (((M - 1) // h + 1) ** (r - a)) for h in range(1, M))
        F1_iv[a] = iv_log2(iv_const(tot)) - log2_L_iv

    terms: list[IV] = []
    for a in range(1, r + 1):
        b = r + 1 - a
        nar = math.comb(r, a) * math.comb(r, a - 1) // r
        log2_nar = iv_log2(iv_const(nar))
        for fa in (F1_iv[a], F1_iv[b]):
            terms.append(log2_nar + fa + iv_const(r + 2) * log2_L_iv + log2_9_iv - log2_P_iv)
    for k in range(2, r + 1):
        for a in range(1, k):
            b = k - a
            if S2[r][a] and S2[r][b]:
                log2_s = iv_log2(iv_const(S2[r][a])) + iv_log2(iv_const(S2[r][b]))
                for fa in (F1_iv[a], F1_iv[b]):
                    terms.append(log2_s + fa + iv_const(k + 1) * log2_L_iv + log2_9_iv - log2_P_iv)
                terms.append(log2_s + F1_iv[a] + F1_iv[b] + iv_const(k + 2) * log2_L_iv + log2_9_iv - log2_P_iv)

    tot_iv = iv_log2_sum(terms)
    main_phi_iv = log2_cat_iv + iv_const(r + 1) * log2_L_iv
    main_xi_iv = main_phi_iv - iv_const(r)
    res = (tot_iv, {
        "r": r,
        "M": M,
        "ceven1_vs_phi0_bits_ceil2": str((tot_iv - main_phi_iv).hi.quantize(Decimal("0.01"), rounding=ROUND_CEILING)),
        "ceven1_vs_xi_bits_ceil2": str((tot_iv - main_xi_iv).hi.quantize(Decimal("0.01"), rounding=ROUND_CEILING)),
    })
    _CEVEN1_CACHE[key] = res
    return res


def compute_secp_gates_iv(r: int, M: int, K_by_s: dict[int, Decimal], mode: str, K_pad_ub: Decimal = Decimal(0)) -> dict:
    check((M ** r) <= (1 << 128) < ((M + 1) ** r), f"Packing budget failed at r={r}, M={M}")
    L_int = M ** r
    L_iv = iv_const(L_int)
    P_iv = iv_const(SECP_P)
    log2_M_iv = iv_log2(iv_const(M))
    log2_L_iv = iv_log2(L_iv)
    log2_P_iv = iv_log2(P_iv)
    log2_3_iv = iv_log2(iv_const(3))

    Ks_iv = [IV(0, 0)] * r
    for s in range(1, r - 1):
        k_in = IV(K_by_s[s], K_by_s[s]) + IV(K_pad_ub, K_pad_ub)
        bpiv = iv_log2(iv_const(math.comb(r - 1, s))) + iv_const(s * (r - 1 - s)) * log2_M_iv
        Ks_iv[s] = iv_min(k_in, bpiv)

    p_iv = iv_const(2 * r) / iv_const(2 * r - 1)
    zp_iv = _zeta_iv(r)
    two_pi_iv = iv_const(2) / PI_IV
    one_m_2mp_iv = iv_const(1) - iv_pow(iv_const(2), -p_iv)
    main_t = iv_const(2) * iv_pow(two_pi_iv, p_iv) * one_m_2mp_iv * zp_iv
    rem_t = (iv_const(1) - iv_pow(two_pi_iv, p_iv)) * iv_pow(L_iv, iv_const(1) - p_iv)
    cp_iv = iv_pow(main_t + rem_t, iv_const(1) / p_iv)
    log2_cp_iv = iv_log2(cp_iv)

    catalan_r = math.comb(2 * r, r) // (r + 1)
    log2_even_main_iv = iv_log2(iv_const(catalan_r)) + iv_const(r + 1) * log2_L_iv

    S2 = [[0] * (r + 1) for _ in range(r + 1)]
    S2[0][0] = 1
    for n in range(1, r + 1):
        for k in range(1, n + 1):
            S2[n][k] = k * S2[n - 1][k] + S2[n - 1][k - 1]
    subs = []
    for k in range(2, r + 1):
        ck = sum(S2[r][a] * S2[r][k - a] for a in range(1, k))
        if ck > 0:
            subs.append(iv_log2(iv_const(ck)) + iv_const(k) * log2_L_iv)
    log2_even_sub_iv = iv_log2_sum(subs)

    inv_p = iv_const(1) / P_iv
    inv_sqrtP_iv = iv_const(1) / P_iv.sqrt()
    inv_p15 = inv_p * inv_sqrtP_iv
    inv_p2 = inv_p * inv_p

    weil_phi0_iv = iv_log2(iv_const(6 * r - 2) * inv_sqrtP_iv + iv_const(2 * r * r - r + 1) * inv_p)
    weil_xi_iv = iv_log2(iv_const(6 * r) * inv_sqrtP_iv + iv_const(2 * r * r) * inv_p)

    C2_r = (54 * r - 7) * r * (2 * r - 1)
    C2_tw_r = C2_r + 6 * r * (6 * r - 1)
    log2_L1_phi = iv_log2(iv_const(C2_r)) - log2_P_iv
    log2_L1_xi = iv_log2(iv_const(C2_tw_r)) - log2_P_iv

    # EXACT proved Paper L Theorem 3 constant: (r+2)*3^(r+2)*p^(-3/2) + 4*(r+2)*3^(r+2)*p^(-2)
    c_sl3_iv = iv_const((r + 2) * (3 ** (r + 2)))
    log2_L2_sl3 = iv_log2(c_sl3_iv * inv_p15 + iv_const(4) * c_sl3_iv * inv_p2)

    rel_cat_iv = catalan_excess_iv(r, M)
    log2_xi_main_iv = log2_even_main_iv - iv_const(r) + (iv_log2(iv_const(1) + rel_cat_iv) if mode != "CUR" else IV(0, 0))

    t_phi0 = [log2_even_main_iv, log2_even_sub_iv]
    t_xi = [log2_xi_main_iv, log2_even_sub_iv]
    if mode == "L2_SL3":
        ce1_iv, _ = ceven1_d_rplus1_ub_iv(r, M)
        t_phi0.append(ce1_iv)
        t_xi.append(ce1_iv)

    inv_2r_iv = iv_const(1) / iv_const(2 * r)
    G_ideal_iv = log2_L_iv - log2_cp_iv - log2_even_main_iv * inv_2r_iv

    dom_d = dom_sU = dom_sW = 0
    dom_excess = Decimal("-1e9")
    d_rplus1_max_pair_excess = Decimal("-1e9")
    d_rplus1_ceven_ge2_terms: list[IV] = []
    for sU in range(r):
        for sW in range(r):
            d = sU + sW + 1
            if d < 2:
                continue
            log2_cnt = Ks_iv[sU] + Ks_iv[sW] + iv_const(d + 1) * log2_L_iv
            ep_iv = (iv_const(2 * (d - r)) * log2_3_iv + iv_const(r - d) * log2_P_iv) if d >= r else IV(Decimal("1e9"), Decimal("1e9"))
            if mode == "CUR":
                exp3_base = (d - 2) if (2 <= d <= 2 * r - 2) else (d - 1)
                exp3 = min(2 * (d - r), exp3_base) if (d >= r) else exp3_base
                pw_cur = iv_const(exp3) * log2_3_iv + iv_const(r - d) * log2_P_iv
                c_phi = iv_min(weil_phi0_iv, pw_cur)
                c_xi = IV(0, 0) if d <= r - 1 else iv_min(weil_xi_iv, pw_cur)
            elif mode == "L1":
                c_phi = iv_min(log2_L1_phi, ep_iv)
                c_xi = iv_min(log2_L1_xi, ep_iv)
            else:
                c_phi = iv_min(log2_L1_phi, ep_iv) if d <= r else (iv_min(log2_L2_sl3, ep_iv) if d == r + 1 else ep_iv)
                c_xi = iv_min(log2_L1_xi, ep_iv) if d <= r else (iv_min(log2_L2_sl3, ep_iv) if d == r + 1 else ep_iv)
            tot_phi = log2_cnt + c_phi
            t_phi0.append(tot_phi)
            t_xi.append(log2_cnt + c_xi)
            ex = (tot_phi - log2_even_main_iv).hi
            if d == r + 1:
                d_rplus1_ceven_ge2_terms.append(tot_phi)
                if ex > d_rplus1_max_pair_excess:
                    d_rplus1_max_pair_excess = ex
            if ex > dom_excess:
                dom_excess = ex
                dom_d, dom_sU, dom_sW = d, sU, sW

    d_rplus1_ceven_ge2_sum_ex = (iv_log2_sum(d_rplus1_ceven_ge2_terms) - log2_even_main_iv).hi
    if mode == "L2_SL3":
        d_rplus1_total_ex = (iv_log2_sum(d_rplus1_ceven_ge2_terms + [ce1_iv]) - log2_even_main_iv).hi
    else:
        d_rplus1_total_ex = d_rplus1_ceven_ge2_sum_ex

    log2_E_phi0_iv = iv_log2_sum(t_phi0)
    log2_E_xi_iv = iv_log2_sum(t_xi)
    G_exist_iv = log2_L_iv - log2_cp_iv - log2_E_phi0_iv * inv_2r_iv
    G_99_iv = G_exist_iv - iv_log2(iv_const(100)) * inv_2r_iv
    G_xi_iv = (iv_log2(IV("0.55", "0.55")) + log2_L_iv) - log2_cp_iv - (log2_E_xi_iv + iv_log2(iv_const(6))) * inv_2r_iv
    gap_iv = (log2_E_phi0_iv - log2_even_main_iv) * inv_2r_iv

    Q_scale = iv_const(10 ** 15)
    G_exist_Q_iv = iv_pow(iv_const(2), G_exist_iv) / Q_scale
    G_99_Q_iv = iv_pow(iv_const(2), G_99_iv) / Q_scale
    G_xi_Q_iv = iv_pow(iv_const(2), G_xi_iv) / Q_scale
    G_ideal_Q_iv = iv_pow(iv_const(2), G_ideal_iv) / Q_scale

    E_phi_norm_iv = iv_pow(iv_const(2), log2_E_phi0_iv - iv_const(r + 1) * log2_L_iv)
    E_xi_norm_iv = iv_pow(iv_const(2), log2_E_xi_iv - iv_const(r + 1) * log2_L_iv)
    cp_1e6_floor = int((cp_iv * iv_const(10 ** 6)).lo.to_integral_value(rounding=ROUND_FLOOR))
    cp_1e6_ceil = int((cp_iv * iv_const(10 ** 6)).hi.to_integral_value(rounding=ROUND_CEILING))
    E_phi_norm_ceil = int(E_phi_norm_iv.hi.to_integral_value(rounding=ROUND_CEILING))
    S_e = 1000 if r == 15 else 100
    E_xi_Se_ceil = int((E_xi_norm_iv * iv_const(S_e)).hi.to_integral_value(rounding=ROUND_CEILING))

    G_ex_str = str(G_exist_Q_iv.lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR))
    G_xi_str = str(G_xi_Q_iv.lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR))
    G_ex_int = int(Decimal(G_ex_str) * Decimal(10 ** 15))
    G_xi_int = int(Decimal(G_xi_str) * Decimal(10 ** 15))

    if mode == "L2_SL3":
        check(
            (G_ex_int ** (2 * r)) * (cp_1e6_ceil ** (2 * r)) * E_phi_norm_ceil
            < (L_int ** (r - 1)) * ((10 ** 6) ** (2 * r)),
            f"Lean G_exist bracket failed at r={r}",
        )
        check(
            ((20 * G_xi_int) ** (2 * r)) * (cp_1e6_ceil ** (2 * r)) * (6 * E_xi_Se_ceil)
            < (11 ** (2 * r)) * (L_int ** (r - 1)) * ((10 ** 6) ** (2 * r)) * S_e,
            f"Lean G_xi (S_e={S_e}) bracket failed at r={r}",
        )
        # Rigorous upper-ceiling check using lower enclosure cp_1e6_floor and exact Catalan C_r
        if r in (16, 18):
            G_ceil_int = (362942 if r == 16 else 423792) * (10 ** 11)
            check(
                (L_int ** (r - 1)) * ((10 ** 6) ** (2 * r))
                < (G_ceil_int ** (2 * r)) * (cp_1e6_floor ** (2 * r)) * catalan_r,
                f"Lean reversed Catalan upper-ceiling bracket failed at r={r}",
            )

    return {
        "G_exist_bits_lo": G_exist_iv.lo,
        "G_exist_Q_hi": G_exist_Q_iv.hi,
        "G_exist_bits_floor5": str(G_exist_iv.lo.quantize(Decimal("0.00001"), rounding=ROUND_FLOOR)),
        "G_exist_Q_floor4": G_ex_str,
        "G_99_Q_floor4": str(G_99_Q_iv.lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
        "G_xi_Q_floor4": G_xi_str,
        "G_ideal_Q_floor4": str(G_ideal_Q_iv.lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
        "gap_bits_ceil5": str(gap_iv.hi.quantize(Decimal("0.00001"), rounding=ROUND_CEILING)),
        "dom_d": dom_d,
        "dom_sU": dom_sU,
        "dom_sW": dom_sW,
        "dom_excess_bits_ceil2": str(dom_excess.quantize(Decimal("0.01"), rounding=ROUND_CEILING)),
        "d_rplus1_max_pair_bits_ceil2": str(d_rplus1_max_pair_excess.quantize(Decimal("0.01"), rounding=ROUND_CEILING)),
        "d_rplus1_ceven_ge2_sum_bits_ceil2": str(d_rplus1_ceven_ge2_sum_ex.quantize(Decimal("0.01"), rounding=ROUND_CEILING)),
        "d_rplus1_total_bits_ceil2": str(d_rplus1_total_ex.quantize(Decimal("0.01"), rounding=ROUND_CEILING)),
        "cp_1e6_floor": cp_1e6_floor,
        "cp_1e6_ceil": cp_1e6_ceil,
        "E_phi_norm_ceil": E_phi_norm_ceil,
        "E_xi_Se_ceil": E_xi_Se_ceil,
        "E_xi_scale_S_e": S_e,
    }


def audit_suite_d_secp256k1_gates() -> dict:
    # Self-test 90-digit interval arithmetic (including exact IV.sqrt enclosure on SECP_P!)
    sq_p = iv_const(SECP_P).sqrt()
    with localcontext() as ctx:
        ctx.prec = 2 * IV_PREC + 10
        check(sq_p.lo < sq_p.hi, "IV.sqrt(SECP_P) collapsed to a single point (rounding defect!)")
        check((sq_p.lo * sq_p.lo) <= Decimal(SECP_P) <= (sq_p.hi * sq_p.hi),
              "IV.sqrt(SECP_P) failed exact square enclosure!")
    for n_test in (15, 364, 792):
        lg = iv_log2(iv_const(n_test))
        check(iv_pow(iv_const(2), IV(lg.lo, lg.lo)).lo <= Decimal(n_test) <= iv_pow(iv_const(2), IV(lg.hi, lg.hi)).hi,
              f"Interval log2 enclosure failed at {n_test}")
        check(lg.hi - lg.lo < Decimal("1e-80"), f"Interval log2 width too large at {n_test}")

    check(CERT_JSON_PATH.exists(), f"Missing certificate JSON: {CERT_JSON_PATH}")
    raw = CERT_JSON_PATH.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    check(sha == EXPECTED_CERT_SHA256, f"K[s] JSON SHA-256 mismatch: {sha}")
    rec = json.loads(raw.decode("utf-8"))

    # NC-3a: 139^18 > 2^128
    check((139 ** 18) > (1 << 128), "NC-3a 139^18 overflow check failed")

    # Exact Lean-certified integers (must match Secp256k1Unconditional42QBrackets.lean 1:1!)
    expected_lean_ints = {
        13: (14762918, 742901, 9069, 100),
        14: (15989538, 2674441, 16324, 100),
        15: (17219819, 9694846, 295864, 1000),
        16: (18453271, 35357671, 53952, 100),
        17: (19689580, 129644791, 98912, 100),
        18: (20928291, 477638704, 182538, 100),
    }

    rows = []
    ceven1_margins = []
    total_certs = 0
    max_pad_shift = Decimal(0)
    for rg in rec["rungs"]:
        r, M = rg["r"], rg["M"]
        _, cm = ceven1_d_rplus1_ub_iv(r, M)
        ceven1_margins.append(cm)
        for bname in ("classical", "elementary"):
            certs = rg["branches"][bname]["certs"]
            total_certs += len(certs)
            K_map = {c["s"]: Decimal(str(c["K_bits"])) for c in certs}
            cur = compute_secp_gates_iv(r, M, K_map, "CUR")
            l1 = compute_secp_gates_iv(r, M, K_map, "L1")
            l2 = compute_secp_gates_iv(r, M, K_map, "L2_SL3")
            l2_pad = compute_secp_gates_iv(r, M, K_map, "L2_SL3", K_pad_ub=Decimal("1e-6"))

            for col in ("G_exist_Q_floor4", "G_exist_bits_floor5", "G_99_Q_floor4", "G_xi_Q_floor4", "gap_bits_ceil5"):
                check(l2[col] == l2_pad[col], f"+1e-6 pad shifted L2_SL3 {col} at r={r} {bname}: {l2[col]} vs {l2_pad[col]}")
            pad_shift = abs(l2["G_exist_bits_lo"] - l2_pad["G_exist_bits_lo"])
            if pad_shift > max_pad_shift:
                max_pad_shift = pad_shift

            # Check saturation: gap <= 0.00001b on ALL 12 branches!
            check(Decimal(l2["gap_bits_ceil5"]) <= Decimal("0.00001"),
                  f"Not saturated at r={r} {bname}: gap={l2['gap_bits_ceil5']}")
            # Check strict 1:1 Lean bracket match!
            got_tuple = (l2["cp_1e6_ceil"], l2["E_phi_norm_ceil"], l2["E_xi_Se_ceil"], l2["E_xi_scale_S_e"])
            check(got_tuple == expected_lean_ints[r],
                  f"Lean bracket mismatch at r={r} {bname}: got {got_tuple} != {expected_lean_ints[r]}")

            # NC-3b/c: rigorous upper-endpoint (.hi) ceiling checks at r=16 (<36.2942Q) and r=18 (<42.3792Q)
            if r == 16:
                check(Decimal(l2["G_exist_Q_floor4"]) == Decimal("36.2941"), f"Unexpected r=16 gate: {l2['G_exist_Q_floor4']}")
                check(l2["G_exist_Q_hi"] < Decimal("36.2942"), f"NC-3b upper enclosure exceeded r=16 ceiling: {l2['G_exist_Q_hi']}")
                check(l2["cp_1e6_floor"] == 18453270, f"Unexpected r=16 cp_1e6_floor: {l2['cp_1e6_floor']}")
            if r == 18:
                check(Decimal(l2["G_exist_Q_floor4"]) == Decimal("42.3791"), f"Unexpected r=18 gate: {l2['G_exist_Q_floor4']}")
                check(l2["G_exist_Q_hi"] < Decimal("42.3792"), f"NC-3c upper enclosure exceeded r=18 ceiling: {l2['G_exist_Q_hi']}")
                check(l2["cp_1e6_floor"] == 20928290, f"Unexpected r=18 cp_1e6_floor: {l2['cp_1e6_floor']}")

            rows.append({
                "r": r,
                "M": M,
                "branch": bname,
                "ideal_Q_floor4": l2["G_ideal_Q_floor4"],
                "p46_cur_Q_floor4": cur["G_exist_Q_floor4"],
                "p49_l1_Q_floor4": l1["G_exist_Q_floor4"],
                "p50_l2_Q_floor4": l2["G_exist_Q_floor4"],
                "p50_l2_bits_floor5": l2["G_exist_bits_floor5"],
                "p50_l2_G99_Q_floor4": l2["G_99_Q_floor4"],
                "p50_l2_Gxi_Q_floor4": l2["G_xi_Q_floor4"],
                "p50_l2_gap_ceil5": l2["gap_bits_ceil5"],
                "d_rplus1_max_pair_bits_ceil2": l2["d_rplus1_max_pair_bits_ceil2"],
                "d_rplus1_ceven_ge2_sum_bits_ceil2": l2["d_rplus1_ceven_ge2_sum_bits_ceil2"],
                "d_rplus1_total_bits_ceil2": l2["d_rplus1_total_bits_ceil2"],
                "dom": f"d={l2['dom_d']} ({l2['dom_sU']},{l2['dom_sW']})",
                "dom_excess_bits_ceil2": l2["dom_excess_bits_ceil2"],
                "lean_bracket_ints": {
                    "cp_1e6_ceil": l2["cp_1e6_ceil"],
                    "E_phi_norm_ceil": l2["E_phi_norm_ceil"],
                    "E_xi_Se_ceil": l2["E_xi_Se_ceil"],
                    "E_xi_scale_S_e": l2["E_xi_scale_S_e"],
                },
            })

    check(total_certs == 162, f"Expected 162 K[s] inputs, got {total_certs}")
    return {
        "cert_json_sha256": sha,
        "total_K_s_inputs": total_certs,
        "max_1e6_pad_shift_bits": f"{max_pad_shift:.3e}",
        "all_12_branches_saturated_le_0_00001b": True,
        "all_12_lean_brackets_matched_1to1": True,
        "ceven1_r13_to_r18_margins": ceven1_margins,
        "rows": rows,
    }


# ==============================================================================
# Suite E: Higher-Rung r = 19..37 Ideal Catalan Ceilings & Frontier Anatomy
# ==============================================================================

def audit_suite_e_higher_rungs() -> dict:
    ceilings = []
    for r in (16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 32, 37):
        M = int(2 ** (128.0 / r))
        while (M + 1) ** r <= (1 << 128):
            M += 1
        while M ** r > (1 << 128):
            M -= 1
        L_int = M ** r
        L_iv = iv_const(L_int)
        log2_L_iv = iv_log2(L_iv)
        p_iv = iv_const(2 * r) / iv_const(2 * r - 1)
        zp_iv = _zeta_iv(r)
        two_pi_iv = iv_const(2) / PI_IV
        one_m_2mp_iv = iv_const(1) - iv_pow(iv_const(2), -p_iv)
        main_t = iv_const(2) * iv_pow(two_pi_iv, p_iv) * one_m_2mp_iv * zp_iv
        rem_t = (iv_const(1) - iv_pow(two_pi_iv, p_iv)) * iv_pow(L_iv, iv_const(1) - p_iv)
        cp_iv = iv_pow(main_t + rem_t, iv_const(1) / p_iv)
        catalan_r = math.comb(2 * r, r) // (r + 1)
        log2_even_main = iv_log2(iv_const(catalan_r)) + iv_const(r + 1) * log2_L_iv
        G_id = log2_L_iv - iv_log2(cp_iv) - log2_even_main / iv_const(2 * r)
        G_id_Q = iv_pow(iv_const(2), G_id) / iv_const(10 ** 15)

        # K[s]-independent higher-rung obstructions: (i) Stirling even-pairing subleading E_sub / (C_r L^{r+1})
        S2 = [[0] * (r + 1) for _ in range(r + 1)]
        S2[0][0] = 1
        for n in range(1, r + 1):
            for k in range(1, n + 1):
                S2[n][k] = k * S2[n - 1][k] + S2[n - 1][k - 1]
        subs = []
        for k in range(2, r + 1):
            ck = sum(S2[r][a] * S2[r][k - a] for a in range(1, k))
            if ck > 0:
                subs.append(iv_log2(iv_const(ck)) + iv_const(k) * log2_L_iv)
        log2_sub = iv_log2_sum(subs)
        sub_ratio = iv_pow(iv_const(2), log2_sub - log2_even_main)
        G_stirling = log2_L_iv - iv_log2(cp_iv) - iv_log2_sum([log2_even_main, log2_sub]) / iv_const(2 * r)
        G_stirling_Q = iv_pow(iv_const(2), G_stirling) / iv_const(10 ** 15)

        # (ii) Paper XLIX Theorem 6.3 c_even=1 bound vs Catalan main term AND combined K[s]-independent cap
        ce1_iv, cm_hi = ceven1_d_rplus1_ub_iv(r, M)
        ce1_ratio_iv = iv_pow(iv_const(2), ce1_iv - log2_even_main)
        G_comb = log2_L_iv - iv_log2(cp_iv) - iv_log2_sum([log2_even_main, log2_sub, ce1_iv]) / iv_const(2 * r)
        G_comb_Q = iv_pow(iv_const(2), G_comb) / iv_const(10 ** 15)

        entry = {
            "r": r,
            "M": M,
            "ideal_Q_floor4": str(G_id_Q.lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
            "ideal_bits_floor5": str(G_id.lo.quantize(Decimal("0.00001"), rounding=ROUND_FLOOR)),
            "stirling_sub_over_main_ceil4": str(sub_ratio.hi.quantize(Decimal("0.0001"), rounding=ROUND_CEILING)),
            "stirling_only_cap_Q_floor4": str(G_stirling_Q.lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
            "p49_ceven1_vs_main_bits_ceil2": cm_hi["ceven1_vs_phi0_bits_ceil2"],
            "combined_k_indep_cap_Q_floor4": str(G_comb_Q.lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
            "combined_k_indep_cap_Q_ceil6": str(G_comb_Q.hi.quantize(Decimal("0.000001"), rounding=ROUND_CEILING)),
        }
        if r == 20:
            # Certify that Paper XLIX Theorem 6.3 c_even=1 caps r=20 strictly below 46.3214Q
            # under the current reduction (even with all other errors set to zero)
            G_ce1_only = log2_L_iv - iv_log2(cp_iv) - iv_log2_sum([log2_even_main, ce1_iv]) / iv_const(2 * r)
            G_ce1_only_Q = iv_pow(iv_const(2), G_ce1_only) / iv_const(10 ** 15)
            check(G_ce1_only_Q.hi < Decimal("46.3214"), f"Expected r=20 c_even=1 cap < 46.3214Q, got {G_ce1_only_Q.hi}")
            check(G_comb_Q.hi < Decimal("46.3214"), f"Expected r=20 combined cap < 46.3214Q, got {G_comb_Q.hi}")
            max_err_46_3214 = iv_pow(G_id_Q / iv_const(Decimal("46.3214")), iv_const(2 * r)) - iv_const(1)
            req_red_pct = (iv_const(1) - max_err_46_3214 / ce1_ratio_iv) * iv_const(100)
            check(req_red_pct.lo > Decimal("35.99"), f"Expected r=20 reduction > 35.99%, got {req_red_pct.lo}")
            entry["r20_ceven1_only_cap_Q_ceil6"] = str(G_ce1_only_Q.hi.quantize(Decimal("0.000001"), rounding=ROUND_CEILING))
            entry["r20_ceven1_required_reduction_pct_floor2"] = str(req_red_pct.lo.quantize(Decimal("0.01"), rounding=ROUND_FLOOR))
        if r == 21:
            check(Decimal(cm_hi["ceven1_vs_phi0_bits_ceil2"]) < Decimal("0"),
                  f"Expected r=21 c_even=1 margin < 0, got {cm_hi['ceven1_vs_phi0_bits_ceil2']}")
        if r == 22:
            check(Decimal(cm_hi["ceven1_vs_phi0_bits_ceil2"]) > Decimal("0"),
                  f"Expected r=22 c_even=1 crossover margin > 0, got {cm_hi['ceven1_vs_phi0_bits_ceil2']}")
            check(ce1_ratio_iv.lo > Decimal("1.69"),
                  f"Expected r=22 c_even=1 ratio > 1.69, got {ce1_ratio_iv.lo}")
        ceilings.append(entry)
    return {"higher_rung_catalan_ceilings": ceilings}


def main() -> None:
    t0 = time.time()
    print("=== Paper L Pure-Stdlib 90-Digit Verifier (Dual-Fourier SL_3 Level-2 Closure) ===")
    sa = audit_suite_a_sl3_monodromy()
    print(f"[Suite A] PASS: {sa['admissible_primes_checked']} primes, max|S2|/p^1.5={sa['max_abs_sum_hat2_over_p15']}, "
          f"max|S3|/p^2={sa['max_abs_sum_hat3_over_p2']}, NC-1 |S6|/p^3.5(p=307)={sa['nc1_abs_sum_hat6_over_p35_p307']}, "
          f"max 1D 4-prod/p^2.5={sa['max_1d_4prod_over_p25']} <= 324")

    sb = audit_suite_b_duality_and_live_sums()
    print(f"[Suite B] PASS: 5 fixtures + {sb['random_generic_ceven_ge2_verified']} generic + {sb['random_structured_ceven_1_verified']} c_even=1, "
          f"max_par_class={sb['max_parallel_class_seen']} <= 4, max c_even>=2 |S|*p^1.5={sb['max_ceven_ge2_abs_S_times_p15_raw']} < {sb['max_ceven_ge2_abs_S_times_p15_ceil4']}, "
          f"NC-2 Wedge2C4(p=61) |S|*p={sb['nc2_wedge2c4_p61_abs_S_times_p']}")

    sc = audit_suite_c_constants_and_q_law()
    print(f"[Suite C] PASS: SL_3 beats 9/p by +{sc['sl3_gain_over_9_over_p_bits'][18]}b (r=18) / "
          f"+{sc['sl3_gain_over_9_over_p_bits'][37]}b (r=37), {sc['q_variable_good_identities_checked']} good + "
          f"{sc['q_variable_bad_codim_identities_checked']} bad-codim identities, NC-4 q=3 S0*p^4(p=61)={sc['nc4_q3_codim1_sharpness_witness'][1]['S0_times_p4']}")

    sd = audit_suite_d_secp256k1_gates()
    for row in sd["rows"]:
        print(f"  r={row['r']} {row['branch']:10s}: P46={row['p46_cur_Q_floor4']}Q -> P49={row['p49_l1_Q_floor4']}Q "
              f"-> P50={row['p50_l2_Q_floor4']}Q (2^{row['p50_l2_bits_floor5']}, G99={row['p50_l2_G99_Q_floor4']}Q, "
              f"Gxi={row['p50_l2_Gxi_Q_floor4']}Q, gap={row['p50_l2_gap_ceil5']}b, L2sum<={row['d_rplus1_ceven_ge2_sum_bits_ceil2']}b, tot<={row['d_rplus1_total_bits_ceil2']}b)")
    print(f"[Suite D] PASS: all 12 branches saturated (gap <= 0.00001b), +1e-6 pad shift={sd['max_1e6_pad_shift_bits']}, "
          f"12/12 Lean brackets matched 1:1")

    se = audit_suite_e_higher_rungs()
    print("[Suite E] PASS: higher-rung Catalan ceilings & obstructions:",
          ", ".join(f"r={x['r']}:{x['ideal_Q_floor4']}Q(stirl={x['stirling_only_cap_Q_floor4']}Q,c1={x['p49_ceven1_vs_main_bits_ceil2']}b,comb={x['combined_k_indep_cap_Q_floor4']}Q)" for x in se["higher_rung_catalan_ceilings"]))

    elapsed = round(time.time() - t0, 3)
    receipt = {
        "milestone": "dual_fourier_sl3_level2_closure_42q",
        "status": "PASS",
        "elapsed_sec": elapsed,
        "suite_a_sl3_monodromy": sa,
        "suite_b_duality_and_live_sums": sb,
        "suite_c_constants_and_q_law": sc,
        "suite_d_secp256k1_gates": sd,
        "suite_e_higher_rungs": se,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"=== PAPER L VERIFIER COMPLETE: ALL SUITES PASS ({elapsed}s) -> {RECEIPT_PATH.name} ===")


if __name__ == "__main__":
    main()
