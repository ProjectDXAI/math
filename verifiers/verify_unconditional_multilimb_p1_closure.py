#!/usr/bin/env python3
"""
Deterministic Pure-Python Verifier for Paper XLIX:
  Principal-Partition Edmonds-Parseval, Characteristic-p Big-and-Nef
  Rational-Surface Ramanujam Vanishing, Narayana Catalan Tree Closure,
  Unconditional-Reduction 36.18Q secp256k1 Threshold Gates, and the
  Collapse-Codimension Ladder.

Uses stdlib only (zero numpy/scipy/mpmath), zero `assert` statements (100% safe
under `python3 -O`), and rigorous 90-digit directed interval arithmetic (`IV`)
built strictly on directed `+`, `-`, `*`, `/`, and exact-double-precision-checked
`sqrt` (`ROUND_FLOOR` / `ROUND_CEILING`, zero reliance on `Decimal.ln()` or
`Decimal.exp()`). Writes `unconditional_multilimb_p1_closure_receipt.json`.
"""
from __future__ import annotations

import cmath
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
import hashlib
from itertools import combinations
import json
import math
from pathlib import Path
import random
import time

HERE = Path(__file__).resolve().parent
CERT_JSON_PATH = HERE / "secp256k1_k_certificates_p46.json"
RECEIPT_PATH = HERE / "unconditional_multilimb_p1_closure_receipt.json"
EXPECTED_CERT_SHA256 = "79e66e3e5044ac87a16a54afd10988d685652e535c441a74d32822d6e96657d9"

SECP_P = (1 << 256) - (1 << 32) - 977
IV_PREC = 90


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ==============================================================================
# Rigorous 90-Digit Directed Interval Arithmetic (pure + - * / exact-checked sqrt)
# ==============================================================================

class IV:
    """Closed interval [lo, hi] of Decimals with strictly directed outward rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal | int | str, hi: Decimal | int | str | None = None):
        dlo = lo if isinstance(lo, Decimal) else Decimal(lo)
        dhi = dlo if hi is None else (hi if isinstance(hi, Decimal) else Decimal(hi))
        if len(dlo.as_tuple().digits) > IV_PREC or len(dhi.as_tuple().digits) > IV_PREC:
            with localcontext() as ctx:
                ctx.prec = IV_PREC
                ctx.rounding = ROUND_FLOOR
                dlo = +dlo
                ctx.rounding = ROUND_CEILING
                dhi = +dhi
        check(dlo <= dhi, f"Invalid interval [{dlo}, {dhi}]")
        self.lo = dlo
        self.hi = dhi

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
        with localcontext() as ctx:
            ctx.prec = IV_PREC
            ctx.rounding = ROUND_FLOOR
            lo = min(self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
            ctx.rounding = ROUND_CEILING
            hi = max(self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return IV(lo, hi)

    def __truediv__(self, other: "IV") -> "IV":
        check(other.lo > 0 or other.hi < 0, f"Interval division straddles zero: [{other.lo}, {other.hi}]")
        with localcontext() as ctx:
            ctx.prec = IV_PREC
            ctx.rounding = ROUND_FLOOR
            lo = min(self.lo / other.lo, self.lo / other.hi, self.hi / other.lo, self.hi / other.hi)
            ctx.rounding = ROUND_CEILING
            hi = max(self.lo / other.lo, self.lo / other.hi, self.hi / other.lo, self.hi / other.hi)
        return IV(lo, hi)

    def sqrt(self) -> "IV":
        check(self.lo >= 0, f"Interval sqrt on negative value: {self.lo}")
        exact_prec = max(
            2 * IV_PREC + 16,
            len(self.lo.as_tuple().digits) + 16,
            len(self.hi.as_tuple().digits) + 16,
        )
        with localcontext() as ctx_chk:
            ctx_chk.prec = exact_prec
            if self.lo == 0:
                lo = Decimal(0)
            else:
                with localcontext() as ctx_s:
                    ctx_s.prec = IV_PREC + 10
                    s_lo = self.lo.sqrt()
                with localcontext() as ctx_iv:
                    ctx_iv.prec = IV_PREC
                    ctx_iv.rounding = ROUND_FLOOR
                    lo = +s_lo
                    while ctx_chk.multiply(lo, lo) > self.lo:
                        lo = ctx_iv.next_minus(lo)
                    if lo < 0:
                        lo = Decimal(0)
            if self.hi == 0:
                hi = Decimal(0)
            else:
                with localcontext() as ctx_s:
                    ctx_s.prec = IV_PREC + 10
                    s_hi = self.hi.sqrt()
                with localcontext() as ctx_iv:
                    ctx_iv.prec = IV_PREC
                    ctx_iv.rounding = ROUND_CEILING
                    hi = +s_hi
                    while ctx_chk.multiply(hi, hi) < self.hi:
                        hi = ctx_iv.next_plus(hi)
            check(ctx_chk.multiply(lo, lo) <= self.lo, f"IV.sqrt lo^2 > self.lo at {self.lo}")
            check(ctx_chk.multiply(hi, hi) >= self.hi, f"IV.sqrt hi^2 < self.hi at {self.hi}")
        return IV(lo, hi)


def iv_const(n: int | Decimal | str) -> IV:
    return IV(n, n)


def iv_atan_inv_int(m: int) -> IV:
    m_iv = iv_const(m)
    m2_iv = iv_const(m * m)
    s = IV(0, 0)
    term = iv_const(1) / m_iv
    k = 0
    eps = Decimal(10) ** (-(IV_PREC - 4))
    while True:
        contrib = term / iv_const(2 * k + 1)
        s = (s + contrib) if (k % 2 == 0) else (s - contrib)
        term = term / m2_iv
        k += 1
        if term.hi / Decimal(2 * k + 1) < eps:
            rem = term / iv_const(2 * k + 1)
            return IV(s.lo, (s + rem).hi) if (k % 2 == 0) else IV((s - rem).lo, s.hi)


def _init_constants() -> tuple[IV, IV]:
    pi_iv = iv_const(4) * (iv_const(4) * iv_atan_inv_int(5) - iv_atan_inv_int(239))
    s = IV(0, 0)
    t_pow = iv_const(1) / iv_const(3)
    inv9 = iv_const(1) / iv_const(9)
    k = 0
    eps = Decimal(10) ** (-(IV_PREC - 4))
    while True:
        s = s + t_pow / iv_const(2 * k + 1)
        t_pow = t_pow * inv9
        k += 1
        if t_pow.hi < eps:
            rem_hi = (iv_const(9) / iv_const(4) * t_pow / iv_const(2 * k + 1)).hi
            ln2_iv = iv_const(2) * (s + IV(0, rem_hi))
            break
    return pi_iv, ln2_iv


PI_IV, LN2_IV = _init_constants()


def iv_ln_pos_scalar(x: Decimal) -> IV:
    check(x > 0, f"iv_ln on non-positive {x}")
    with localcontext() as ctx:
        ctx.prec = IV_PREC + 6
        e = 0
        m = x
        two = Decimal(2)
        hi_lim = Decimal("1.414213562373095")
        lo_lim = Decimal("0.707106781186547")
        approx_e = int(math.floor(x.adjusted() * 3.321928094887362))
        if approx_e != 0:
            m = (m / (two ** approx_e)) if approx_e > 0 else (m * (two ** (-approx_e)))
            e = approx_e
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
    check(x.lo > 0, f"iv_ln on non-positive interval [{x.lo}, {x.hi}]")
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
    check(res.lo > 0, "iv_exp scaled result non-positive")
    for _ in range(s_pow):
        res = res * res
    return res


def iv_exp(x: IV) -> IV:
    if x.lo == x.hi:
        return iv_exp_scalar(x.lo)
    return IV(iv_exp_scalar(x.lo).lo, iv_exp_scalar(x.hi).hi)


def iv_pow(base: IV, exp: IV) -> IV:
    check(base.lo > 0, f"iv_pow on non-positive base [{base.lo}, {base.hi}]")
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
# Linear Algebra & Finite-Field Helpers
# ==============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


def is_x3_plus_7_irred(p: int) -> bool:
    return p % 3 == 1 and pow((-7) % p, (p - 1) // 3, p) != 1


def phi0_table(p: int) -> list[int]:
    return [1 if pow((x * x * x + 7) % p, (p - 1) // 2, p) == 1 else -1 for x in range(p)]


def mat_rank_mod(rows: list[list[int]], p: int) -> int:
    if not rows:
        return 0
    M = [[x % p for x in r] for r in rows]
    R, C = len(M), len(M[0])
    rk = 0
    for c in range(C):
        piv = None
        for r in range(rk, R):
            if M[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        M[rk] = [(x * inv) % p for x in M[rk]]
        for r in range(R):
            if r != rk and M[r][c] != 0:
                fac = M[r][c]
                M[r] = [(M[r][j] - fac * M[rk][j]) % p for j in range(C)]
        rk += 1
    return rk


# ==============================================================================
# Suite A: Theorem A (Principal-Partition Edmonds-Parseval & Hadamard Mod-p Lock)
# ==============================================================================

def audit_suite_a_theorem_a() -> dict:
    p_test = 101
    rng = random.Random(20261230)
    checked = 0
    nc1_uncontracted_failures = 0
    for _ in range(140):
        two_r = 8
        cols = 6
        pool = [[1] + [rng.randrange(p_test) for _ in range(cols - 1)]
                for _ in range(rng.randint(3, 6))]
        rows = [rng.choice(pool) for _ in range(two_r)]
        d = mat_rank_mod(rows, p_test)
        if d < two_r // 2:
            continue

        # Check whether uncontracted M* fails Edmonds' 2-disjoint-bases condition (NC-1)
        k_raw = two_r - d
        raw_cands = []
        for I in combinations(range(two_r), k_raw):
            rem = [i for i in range(two_r) if i not in I]
            if mat_rank_mod([rows[i] for i in rem], p_test) == d:
                raw_cands.append(set(I))
        if not any(I1.isdisjoint(I2) for idx, I1 in enumerate(raw_cands) for I2 in raw_cands[idx:]):
            nc1_uncontracted_failures += 1

        # Principal contraction maximizing Delta(B) = |B| - 2 rk_M(B)
        best_delta = -10**9
        best_B: list[int] = []
        for mask in range(1 << two_r):
            B = [i for i in range(two_r) if (mask >> i) & 1]
            rkB = mat_rank_mod([rows[i] for i in B], p_test)
            delta = len(B) - 2 * rkB
            if delta > best_delta or (delta == best_delta and len(B) > len(best_B)):
                best_delta = delta
                best_B = B
        check(best_delta >= 0, "Delta(empty) = 0 forces best_delta >= 0")
        B_set = set(best_B)
        E_prime = [i for i in range(two_r) if i not in B_set]
        rkB = mat_rank_mod([rows[i] for i in best_B], p_test)
        d_prime = d - rkB
        k_prime = len(E_prime) - d_prime
        for cmask in range(1, 1 << len(E_prime)):
            C = [E_prime[j] for j in range(len(E_prime)) if (cmask >> j) & 1]
            rkC = mat_rank_mod([rows[i] for i in C + best_B], p_test) - rkB
            check(len(C) <= 2 * rkC, "Edmonds condition violated after principal contraction")
        cands = []
        for I in combinations(E_prime, k_prime):
            rem = [i for i in E_prime if i not in I] + best_B
            if mat_rank_mod([rows[i] for i in rem], p_test) == d:
                cands.append(set(I))
        found = any(I1.isdisjoint(I2) for idx, I1 in enumerate(cands) for I2 in cands[idx:])
        check(found, "Two disjoint dual bases of (M/B)* must exist")
        checked += 1

    check(checked >= 70, f"Too few trials checked: {checked}")
    check(nc1_uncontracted_failures >= 10, f"NC-1 failed to trigger uncontracted Edmonds violations: {nc1_uncontracted_failures}")

    # Contracted-kernel witness (rk_M(E') = 3 > rk_{M/B}(E') = 2):
    # l1=l2=l3 = x0+V3, l4 = x0+V1, l5 = x0+V2, l6 = x0+V1+V2-V3
    # Here B = {0,1,2} (rk=1, Delta=1), E' = {3,4,5}, ker(E_E'^T) = {0} (dim 0)
    # whereas ker((E_E'|_{K_B})^T) = F_p*(1,1,-1) (dim 1 = k').
    witness_rows = [
        [1, 0, 0, 1], [1, 0, 0, 1], [1, 0, 0, 1],
        [1, 1, 0, 0], [1, 0, 1, 0], [1, 1, 1, -1],
    ]
    for pw in (13, 31):
        check(mat_rank_mod(witness_rows[3:], pw) == 3, f"Witness restriction rank != 3 mod {pw}")
        # On K_B = {x0 + V3 = 0}, V3 = -x0 -> E' rows become (1,1,0), (1,0,1), (2,1,1) of rank 2
        contracted = [[1, 1, 0], [1, 0, 1], [2, 1, 1]]
        check(mat_rank_mod(contracted, pw) == 2, f"Witness contracted rank != 2 mod {pw}")
        phi = phi0_table(pw)
        tot_w = 0
        for x0 in range(pw):
            for v1 in range(pw):
                for v2 in range(pw):
                    for v3 in range(pw):
                        l3 = (x0 + v3) % pw
                        l4 = (x0 + v1) % pw
                        l5 = (x0 + v2) % pw
                        l6 = (x0 + v1 + v2 - v3) % pw
                        tot_w += phi[l3] * phi[l4] * phi[l5] * phi[l6]
        exp_abs = abs(tot_w) / (pw ** 4)
        # Theorem A gives (3/sqrt(p))^Delta(B) * 3^{2(d-r)} p^{r-d} = 3/sqrt(p) (and <= 1)
        check(exp_abs <= 3.0 / math.sqrt(pw) + 1e-12, f"Contracted witness exceeded Theorem A at p={pw}: {exp_abs}")

    # Verify exact Weil bound |phi0_hat(h)| <= 3*sqrt(p) (and <= 2*sqrt(p) at h=0)
    max_h0_ratio = 0.0
    max_hnz_ratio = 0.0
    primes_checked = 0
    for p in range(13, 260):
        if not is_prime(p) or not is_x3_plus_7_irred(p):
            continue
        phi = phi0_table(p)
        primes_checked += 1
        r0 = abs(sum(phi)) / math.sqrt(p)
        check(r0 <= 2.0 + 1e-12, f"|phi0_hat(0)| > 2*sqrt(p) at p={p}: {r0}")
        max_h0_ratio = max(max_h0_ratio, r0)
        for h in range(1, p):
            s = sum(phi[x] * cmath.exp(2j * math.pi * h * x / p) for x in range(p))
            rh = abs(s) / math.sqrt(p)
            check(rh <= 3.0 + 1e-12, f"|phi0_hat({h})| > 3*sqrt(p) at p={p}: {rh}")
            max_hnz_ratio = max(max_hnz_ratio, rh)

    # Exact integer Hadamard no-mod-p-rank-collapse across r = 13..48 on secp256k1
    for r in range(13, 49):
        M = int(2 ** (128.0 / r))
        while (M + 1) ** r <= (1 << 128):
            M += 1
        while M ** r > (1 << 128):
            M -= 1
        lhs = ((r - 1) * (M - 1) * (M - 1)) ** (r - 1)
        check(lhs < SECP_P * SECP_P, f"Hadamard overflow at r={r}, M={M}")

    return {
        "pass": True,
        "adversarial_matrices_verified": checked,
        "nc1_uncontracted_edmonds_failures_repaired": nc1_uncontracted_failures,
        "weil_primes_checked": primes_checked,
        "max_phi0_hat_0_over_sqrtp": round(max_h0_ratio, 6),
        "max_phi0_hat_nz_over_sqrtp": round(max_hnz_ratio, 6),
        "hadamard_secp256k1_r_range": "13..48",
    }


# ==============================================================================
# Suite B: Theorem B (Char-p Big-and-Nef Rational-Surface Ramanujam + Tame GOS)
# ==============================================================================

def audit_suite_b_theorem_b() -> dict:
    # 1. Exact DP verification of L_eff . L_{j, nu} >= 1 for all k = 1..50, 1 <= a_s <= 2k - 1
    dp_pairs = 0
    for k in range(1, 51):
        m = 2 * k
        for a_s in range(1, m):
            inf_sub = (3 * a_s) // 2 if a_s >= 2 else 0
            rem = m - a_s
            dp = [0] * (rem + 1)
            for t in range(3, rem + 1):
                best = dp[t - 1]
                for n in range(4, t + 2):
                    val = dp[t - (n - 1)] + (n // 2)
                    if val > best:
                        best = val
                dp[t] = best
            inter = 3 * k - inf_sub - dp[rem]
            check(inter >= 1, f"L_eff . L_{{j,nu}} = {inter} < 1 at k={k}, a_s={a_s}")
            dp_pairs += 1

    # NC-2: Arithmetic sharpness of the Step 3 uncoupled additive budget (without Step 2 isolation)
    check(not ((3 * 1) // 2 + (2 * (2 * 2 - 1)) // 3 + (2 * 2 - 1) < 3 * 2), "NC-2a k=2 uncoupled budget sharpness")
    check(not ((3 * 2) // 2 + (2 * (2 * 4 - 2)) // 3 + (2 * 4 - 2) <= 3 * 4), "NC-2b k=4 uncoupled budget sharpness")

    # 2. Closed-form GOS constants C_2(r) = (54r - 7)*r*(2r - 1) and C_{2,tw}(r)
    for r in range(1, 51):
        c2_max = max(
            (3 * b - 1) * (3 * (2 * r - b) + 9 * b * (b - 1) // 2) + b * (b - 1) // 2
            for b in range(1, 2 * r + 1)
        ) + r * (2 * r - 1)
        c2_closed = (54 * r - 7) * r * (2 * r - 1)
        check(c2_max == c2_closed, f"C_2 closed-form mismatch at r={r}: {c2_max} vs {c2_closed}")
        c2_tw = (6 * r - 1) * (6 * r + 9 * r * (2 * r - 1)) + 2 * r * (2 * r - 1)
        check(c2_tw == c2_closed + 6 * r * (6 * r - 1), f"C_2_tw identity failed at r={r}")
    check((54 * 16 - 7) * 16 * 31 == 425072, "C_2(16) != 425072")
    check((54 * 16 - 7) * 16 * 31 + 96 * 95 == 434192, "C_{2,tw}(16) != 434192")

    # 3. Direct F_10007 linear-algebra verification of h^1(P^2, I_Z(3k-3)) = 0 across 10 extreme families
    p_lin = 10007
    shifts = [17, 53, 191]

    def check_fat(name: str, k: int, fat_pts: list[tuple[tuple[int, int, int], int]]) -> None:
        d = 3 * k - 3
        monoms = [(a, b, d - a - b) for a in range(d + 1) for b in range(d + 1 - a)]
        rows: list[list[int]] = []
        tot = 0
        for (x, y, z), mult in fat_pts:
            if mult <= 0:
                continue
            tot += mult * (mult + 1) // 2
            if z % p_lin != 0:
                invz = pow(z % p_lin, p_lin - 2, p_lin)
                u0, v0 = (x * invz) % p_lin, (y * invz) % p_lin
                for i in range(mult):
                    for j in range(mult - i):
                        row = []
                        for a, b, c in monoms:
                            if a < i or b < j:
                                row.append(0)
                            else:
                                cf = 1
                                for t in range(i):
                                    cf = (cf * (a - t)) % p_lin
                                for t in range(j):
                                    cf = (cf * (b - t)) % p_lin
                                row.append((cf * pow(u0, a - i, p_lin) * pow(v0, b - j, p_lin)) % p_lin)
                        rows.append(row)
            elif x % p_lin != 0:
                invx = pow(x % p_lin, p_lin - 2, p_lin)
                u0, v0 = (y * invx) % p_lin, (z * invx) % p_lin
                for i in range(mult):
                    for j in range(mult - i):
                        row = []
                        for a, b, c in monoms:
                            if b < i or c < j:
                                row.append(0)
                            else:
                                cf = 1
                                for t in range(i):
                                    cf = (cf * (b - t)) % p_lin
                                for t in range(j):
                                    cf = (cf * (c - t)) % p_lin
                                row.append((cf * pow(u0, b - i, p_lin) * pow(v0, c - j, p_lin)) % p_lin)
                        rows.append(row)
            else:
                invy = pow(y % p_lin, p_lin - 2, p_lin)
                u0, v0 = (x * invy) % p_lin, (z * invy) % p_lin
                for i in range(mult):
                    for j in range(mult - i):
                        row = []
                        for a, b, c in monoms:
                            if a < i or c < j:
                                row.append(0)
                            else:
                                cf = 1
                                for t in range(i):
                                    cf = (cf * (a - t)) % p_lin
                                for t in range(j):
                                    cf = (cf * (c - t)) % p_lin
                                row.append((cf * pow(u0, a - i, p_lin) * pow(v0, c - j, p_lin)) % p_lin)
                        rows.append(row)
        rk = mat_rank_mod(rows, p_lin)
        check(rk == tot, f"h^1 != 0 on {name}: tot={tot}, rk={rk}")

    for k in (2, 3, 4, 5):
        check_fat(f"pencil-{2*k}", k, [((s, s, 1), k - 1) for s in shifts])
    for k in (2, 3, 4):
        r_inf = (3 * k) // 2 - 1
        check_fat(f"grid-{k}x{k}", k, [((1, 0, 0), r_inf), ((0, 1, 0), r_inf)])
    check_fat("7+1-near-parallel", 4, [((1, 0, 0), 9)])
    pts_4g = [((1, 0, 0), 2), ((0, 1, 0), 2), ((1, -1, 0), 2), ((1, 2, 0), 2)]
    for ox, oy in ((0, 0), (1, 0), (0, 1), (1, 1)):
        for s in shifts:
            pts_4g.append(((ox + s, oy + s, 1), 1))
    check_fat("4-dir-grid", 4, pts_4g)
    pts_hesse = [((ox + s, oy + s, 1), 1) for ox in range(3) for oy in range(3) for s in shifts]
    check_fat("hesse-3x3", 6, pts_hesse)

    # 4. Live small-prime verification of untwisted & twisted 2D sums (4-AP & mu_3-Cevian)
    def find_omega(p: int) -> int:
        for g in range(2, p):
            w = pow(g, (p - 1) // 3, p)
            if w != 1:
                return w
        raise RuntimeError(f"No cube root of unity mod {p}")

    max_scaled_untw = 0.0
    max_scaled_tw = 0.0
    test_primes = [13, 31, 37, 43, 61, 67, 79, 97, 103, 109]
    C2_m4 = 8 * 29 + 3  # 235
    for p in test_primes:
        check(is_x3_plus_7_irred(p), f"Bad prime {p}")
        w = find_omega(p)
        w2 = (w * w) % p
        phi = phi0_table(p)
        fams = [
            [(1, 0, 0), (0, 1, 0), (-1 % p, 2 % p, 0), (2 % p, -1 % p, 0)],
            [(1, 0, 0), (0, 1, 0), (-w % p, -w2 % p, 0), (-w2 % p, -w % p, 0)],
            # mu_3-Cevian perfect-square fiber witness: Q(0, u2) = (u2^3 + 7)^2 at u1 = 0
            [(1, 0, 0), (1, 0, 1), (0, 1, 0), ((1 - w) % p, w % p, 0)],
        ]
        for forms in fams:
            tot = 0
            tw_re = 0.0
            tw_im = 0.0
            for u1 in range(p):
                for u2 in range(p):
                    val = 1
                    for a, b, c in forms:
                        val *= phi[(a * u1 + b * u2 + c) % p]
                    tot += val
                    ang = 2.0 * math.pi * ((u1 + 2 * u2) % p) / p
                    tw_re += val * math.cos(ang)
                    tw_im += val * math.sin(ang)
            s_untw = abs(tot) / p
            s_tw = math.hypot(tw_re, tw_im) / p
            check(s_untw <= C2_m4, f"Untwisted exceeded GOS bound at p={p}: {s_untw}")
            check(s_tw <= 11 * 48, f"Twisted exceeded GOS bound at p={p}: {s_tw}")
            max_scaled_untw = max(max_scaled_untw, s_untw)
            max_scaled_tw = max(max_scaled_tw, s_tw)

    return {
        "pass": True,
        "dp_pairs_verified": dp_pairs,
        "nc2_uncoupled_budget_sharpness_verified": True,
        "fat_point_families_h1_zero": 10,
        "C2_r16_exact": 425072,
        "C2_tw_r16_exact": 434192,
        "live_primes_checked": len(test_primes),
        "max_untwisted_S_times_p": round(max_scaled_untw, 4),
        "max_twisted_S_times_p": round(max_scaled_tw, 4),
    }


# ==============================================================================
# Suite C: Theorem C (Narayana Rank-Deficient Doubled Catalan Tree Closure)
# ==============================================================================

def catalan_excess_iv(r: int, M: int) -> tuple[IV, IV]:
    """Rigorous 90-digit IV enclosure of (exc_cat / (2^{-r} C_r), G_xi bit shift)."""
    C_r = math.comb(2 * r, r) // (r + 1)
    nar_sum = 0
    exc = IV(0, 0)
    M_iv = iv_const(M)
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
    rel_iv = exc / main_iv
    shift_iv = iv_log2(iv_const(1) + rel_iv) / iv_const(2 * r)
    return rel_iv, shift_iv


def audit_suite_c_theorem_c() -> dict:
    rungs = [(13, 920), (14, 565), (15, 370), (16, 256), (17, 184), (18, 138), (24, 40), (32, 16), (37, 11)]
    max_rel = Decimal(0)
    max_shift = Decimal(0)
    details = []
    for r, M in rungs:
        rel_iv, shift_iv = catalan_excess_iv(r, M)
        check(rel_iv.hi < Decimal("1e-10"), f"Relative excess >= 1e-10 at r={r}: {rel_iv.hi}")
        check(shift_iv.hi < Decimal("5e-12"), f"G_xi bit shift >= 5e-12 at r={r}: {shift_iv.hi}")
        if rel_iv.hi > max_rel:
            max_rel = rel_iv.hi
        if shift_iv.hi > max_shift:
            max_shift = shift_iv.hi
        details.append({
            "r": r,
            "M": M,
            "rel_excess_hi": f"{rel_iv.hi:.4e}",
            "g_xi_bit_shift_hi": f"{shift_iv.hi:.4e}",
        })
    return {
        "pass": True,
        "rungs_checked": len(rungs),
        "max_rel_excess_hi": f"{max_rel:.4e}",
        "max_g_xi_bit_shift_hi": f"{max_shift:.4e}",
        "details": details,
    }


# ==============================================================================
# Suite D: 90-Digit Directed-Interval secp256k1 Gates on Public Paper XLVI K[s]
# ==============================================================================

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


_CEVEN1_CACHE: dict[tuple[int, int], tuple[IV, dict]] = {}


def ceven1_d_rplus1_ub_iv(r: int, M: int) -> tuple[IV, dict]:
    """Exact 90-digit IV upper bound on total Theorem 6.3 contribution of ALL
    c_even = 1 walks at d = r + 1 (Cases 1, 2, and Case 3 leaf-peeling),
    weighted by Theorem A's 9/p bound (zero dependence on K[s])."""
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

    # F1_int[a] = sum_{h=1}^{M-1} r * (2*h + 1)^(r - 1) * (floor((M - 1)/h) + 1)^(r - a)
    # Then log2(F1[a]) = log2(F1_int[a]) - log2(L)
    F1_iv: dict[int, IV] = {}
    for a in range(1, r + 1):
        tot = sum(r * ((2 * h + 1) ** (r - 1)) * (((M - 1) // h + 1) ** (r - a)) for h in range(1, M))
        F1_iv[a] = iv_log2(iv_const(tot)) - log2_L_iv

    terms: list[IV] = []
    c1_tree_terms: list[IV] = []
    c3_terms: list[IV] = []
    # Cases 1 & 2 (one-sided collapse: u_W = 0 or u_U = 0), quotient trees a + b = r + 1:
    for a in range(1, r + 1):
        b = r + 1 - a
        nar = math.comb(r, a) * math.comb(r, a - 1) // r
        log2_nar = iv_log2(iv_const(nar))
        for fa in (F1_iv[a], F1_iv[b]):
            t = log2_nar + fa + iv_const(r + 2) * log2_L_iv + log2_9_iv - log2_P_iv
            terms.append(t)
            c1_tree_terms.append(t)
    # Cases 1 & 2 sub-trees (a + b <= r) AND Case 3 (two-sided collapse: leaf-peeling forces a + b <= r):
    for k in range(2, r + 1):
        for a in range(1, k):
            b = k - a
            if S2[r][a] and S2[r][b]:
                log2_s = iv_log2(iv_const(S2[r][a])) + iv_log2(iv_const(S2[r][b]))
                for fa in (F1_iv[a], F1_iv[b]):
                    terms.append(log2_s + fa + iv_const(k + 1) * log2_L_iv + log2_9_iv - log2_P_iv)
                t3 = log2_s + F1_iv[a] + F1_iv[b] + iv_const(k + 2) * log2_L_iv + log2_9_iv - log2_P_iv
                terms.append(t3)
                c3_terms.append(t3)

    tot_iv = iv_log2_sum(terms)
    main_phi_iv = log2_cat_iv + iv_const(r + 1) * log2_L_iv
    main_xi_iv = main_phi_iv - iv_const(r)
    margin_phi = (tot_iv - main_phi_iv).hi
    margin_xi = (tot_iv - main_xi_iv).hi
    c1_margin = (iv_log2_sum(c1_tree_terms) - main_phi_iv).hi
    c3_margin = (iv_log2_sum(c3_terms) - main_phi_iv).hi
    check(margin_phi < Decimal(-25), f"Theorem 6.3 c_even=1 margin vs phi0 main too weak at r={r}: {margin_phi}")
    check(margin_xi < Decimal(-8), f"Theorem 6.3 c_even=1 margin vs xi main too weak at r={r}: {margin_xi}")
    res = (tot_iv, {
        "r": r,
        "M": M,
        "case12_tree_vs_main_bits_hi": str(c1_margin.quantize(Decimal("0.01"), rounding=ROUND_CEILING)),
        "case3_twosided_vs_main_bits_hi": str(c3_margin.quantize(Decimal("0.01"), rounding=ROUND_CEILING)),
        "total_ceven1_vs_phi0_main_bits_hi": str(margin_phi.quantize(Decimal("0.01"), rounding=ROUND_CEILING)),
        "total_ceven1_vs_xi_main_bits_hi": str(margin_xi.quantize(Decimal("0.01"), rounding=ROUND_CEILING)),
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

    inv_sqrtP_iv = iv_const(1) / P_iv.sqrt()
    inv_P_iv = iv_const(1) / P_iv
    weil_phi0_iv = iv_log2(iv_const(6 * r - 2) * inv_sqrtP_iv + iv_const(2 * r * r - r + 1) * inv_P_iv)
    weil_xi_iv = iv_log2(iv_const(6 * r) * inv_sqrtP_iv + iv_const(2 * r * r) * inv_P_iv)

    C2_r = (54 * r - 7) * r * (2 * r - 1)
    C2_tw_r = C2_r + 6 * r * (6 * r - 1)
    log2_L1_phi = iv_log2(iv_const(C2_r)) - log2_P_iv
    log2_L1_xi = iv_log2(iv_const(C2_tw_r)) - log2_P_iv
    # Conditional Level-2 hypothesis applied STRICTLY to c_even >= 2 walks at d = r + 1,
    # while ALL c_even = 1 walks at d = r + 1 are charged unconditionally via Theorem 6.3!
    log2_L2_ref = iv_log2(iv_const(6 * (6 * r + 2) ** 4)) - (iv_const(3) / iv_const(2)) * log2_P_iv

    # Theorem C exact Catalan main term for G_xi
    rel_cat_iv, _ = catalan_excess_iv(r, M)
    log2_xi_main_iv = log2_even_main_iv - iv_const(r) + (iv_log2(iv_const(1) + rel_cat_iv) if mode != "CUR" else IV(0, 0))

    t_phi0 = [log2_even_main_iv, log2_even_sub_iv]
    t_xi = [log2_xi_main_iv, log2_even_sub_iv]
    if mode == "L2":
        ce1_iv, _ = ceven1_d_rplus1_ub_iv(r, M)
        t_phi0.append(ce1_iv)
        t_xi.append(ce1_iv)

    inv_2r_iv = iv_const(1) / iv_const(2 * r)
    G_ideal_iv = log2_L_iv - log2_cp_iv - log2_even_main_iv * inv_2r_iv

    dom_d = dom_sU = dom_sW = 0
    dom_excess = Decimal("-1e9")
    for sU in range(r):
        for sW in range(r):
            d = sU + sW + 1
            if d < 2:
                continue
            log2_cnt = Ks_iv[sU] + Ks_iv[sW] + iv_const(d + 1) * log2_L_iv
            # Theorem A exact bound 3^{2(d-r)} p^{r-d} for d >= r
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
                # At d <= r: unconditional Level 1. At d = r + 1: c_even = 1 already added above via Theorem 6.3,
                # remaining c_even >= 2 walks bounded by conditional Level-2 hypothesis. At d >= r + 2: Theorem A.
                c_phi = iv_min(log2_L1_phi, ep_iv) if d <= r else (iv_min(log2_L2_ref, ep_iv) if d == r + 1 else ep_iv)
                c_xi = iv_min(log2_L1_xi, ep_iv) if d <= r else (iv_min(log2_L2_ref, ep_iv) if d == r + 1 else ep_iv)
            tot_phi = log2_cnt + c_phi
            t_phi0.append(tot_phi)
            t_xi.append(log2_cnt + c_xi)
            ex = (tot_phi - log2_even_main_iv).hi
            if ex > dom_excess:
                dom_excess = ex
                dom_d, dom_sU, dom_sW = d, sU, sW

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

    # Exact integer ceiling of E_phi0 / L^{r+1}, 100 * E_xi / L^{r+1} (S_e = 100 for exact
    # 4-decimal G_xi transfer across all r = 13..18), and 10^6 * C_p(L) for Lean transfer
    E_phi_norm_iv = iv_pow(iv_const(2), log2_E_phi0_iv - iv_const(r + 1) * log2_L_iv)
    E_xi_norm_iv = iv_pow(iv_const(2), log2_E_xi_iv - iv_const(r + 1) * log2_L_iv)
    cp_1e6_ceil = int((cp_iv * iv_const(10 ** 6)).hi.to_integral_value(rounding=ROUND_CEILING))
    E_phi_norm_ceil = int(E_phi_norm_iv.hi.to_integral_value(rounding=ROUND_CEILING))
    E_xi_100_ceil = int((E_xi_norm_iv * iv_const(100)).hi.to_integral_value(rounding=ROUND_CEILING))

    G_ex_str = str(G_exist_Q_iv.lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR))
    G_xi_str = str(G_xi_Q_iv.lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR))
    # Verify integer Lean transfer brackets strictly certify all 4 published digits!
    G_ex_int = int(Decimal(G_ex_str) * Decimal(10 ** 15))
    G_xi_int = int(Decimal(G_xi_str) * Decimal(10 ** 15))
    if mode == "L1":
        check(
            (G_ex_int ** (2 * r)) * (cp_1e6_ceil ** (2 * r)) * E_phi_norm_ceil
            < (L_int ** (r - 1)) * ((10 ** 6) ** (2 * r)),
            f"Lean G_exist bracket failed at r={r}",
        )
        check(
            ((20 * G_xi_int) ** (2 * r)) * (cp_1e6_ceil ** (2 * r)) * (6 * E_xi_100_ceil)
            < (11 ** (2 * r)) * (L_int ** (r - 1)) * ((10 ** 6) ** (2 * r)) * 100,
            f"Lean G_xi (S_e=100) bracket failed at r={r}",
        )

    return {
        "G_exist_bits_lo": G_exist_iv.lo,
        "G_exist_bits_floor5": str(G_exist_iv.lo.quantize(Decimal("0.00001"), rounding=ROUND_FLOOR)),
        "G_exist_Q_floor4": G_ex_str,
        "G_99_Q_floor4": str(G_99_Q_iv.lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
        "G_xi_Q_floor4": G_xi_str,
        "G_ideal_Q_floor4": str(G_ideal_Q_iv.lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
        "gap_bits_ceil5": str(gap_iv.hi.quantize(Decimal("0.00001"), rounding=ROUND_CEILING)),
        "dom_d": dom_d,
        "dom_sU": dom_sU,
        "dom_sW": dom_sW,
        "cp_1e6_ceil": cp_1e6_ceil,
        "E_phi_norm_ceil": E_phi_norm_ceil,
        "E_xi_100_ceil": E_xi_100_ceil,
    }


def audit_suite_d_secp256k1_gates() -> dict:
    # Self-test directed interval arithmetic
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

    # NC-3: 139^18 > 2^128 and r=16 cannot beat Catalan ceiling 36.2940Q
    check((139 ** 18) > (1 << 128), "NC-3a 139^18 overflow check failed")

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
            l1_pad = compute_secp_gates_iv(r, M, K_map, "L1", K_pad_ub=Decimal("1e-6"))
            l2 = compute_secp_gates_iv(r, M, K_map, "L2")
            for col in ("G_exist_Q_floor4", "G_exist_bits_floor5", "G_99_Q_floor4", "G_xi_Q_floor4", "gap_bits_ceil5"):
                check(l1[col] == l1_pad[col], f"+1e-6 pad shifted L1 {col} at r={r} {bname}: {l1[col]} vs {l1_pad[col]}")
            pad_shift = abs(l1["G_exist_bits_lo"] - l1_pad["G_exist_bits_lo"])
            if pad_shift > max_pad_shift:
                max_pad_shift = pad_shift
            check(Decimal(l1["G_exist_Q_floor4"]) >= Decimal(cur["G_exist_Q_floor4"]),
                  f"L1 < CUR at r={r} {bname}")
            if r >= 16:
                check(Decimal(l1["G_exist_Q_floor4"]) > Decimal(cur["G_exist_Q_floor4"]),
                      f"Expected strict L1 > CUR gain at r={r} {bname}")
            if r == 16:
                check(Decimal(l1["G_exist_Q_floor4"]) < Decimal("36.2940"), "NC-3b exceeded Catalan ceiling")
            rows.append({
                "r": r,
                "M": M,
                "branch": bname,
                "ideal_Q_floor4": l1["G_ideal_Q_floor4"],
                "cur_Q_floor4": cur["G_exist_Q_floor4"],
                "l1_Q_floor4": l1["G_exist_Q_floor4"],
                "l1_bits_floor5": l1["G_exist_bits_floor5"],
                "l1_G99_Q_floor4": l1["G_99_Q_floor4"],
                "l1_Gxi_Q_floor4": l1["G_xi_Q_floor4"],
                "l1_gap_ceil5": l1["gap_bits_ceil5"],
                "l1_dom": f"d={l1['dom_d']} ({l1['dom_sU']},{l1['dom_sW']})",
                "l2_target_Q_floor4": l2["G_exist_Q_floor4"],
                "l2_target_Gxi_Q_floor4": l2["G_xi_Q_floor4"],
                "lean_bracket_ints": {
                    "cp_1e6_ceil": l1["cp_1e6_ceil"],
                    "E_phi_norm_ceil": l1["E_phi_norm_ceil"],
                    "E_xi_100_ceil": l1["E_xi_100_ceil"],
                    "E_xi_scale_S_e": 100,
                },
            })
    check(total_certs == 162, f"Expected 162 K[s] inputs, got {total_certs}")

    # Exact 90-digit ideal Catalan ceilings for future higher rungs r = 15..37
    ceilings = []
    for r in (15, 16, 17, 18, 20, 24, 32, 37):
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
        cp_iv = iv_pow(
            iv_const(2) * iv_pow(two_pi_iv, p_iv) * one_m_2mp_iv * zp_iv
            + (iv_const(1) - iv_pow(two_pi_iv, p_iv)) * iv_pow(L_iv, iv_const(1) - p_iv),
            iv_const(1) / p_iv,
        )
        cat_r = math.comb(2 * r, r) // (r + 1)
        main_iv = iv_log2(iv_const(cat_r)) + iv_const(r + 1) * log2_L_iv
        inv_2r = iv_const(1) / iv_const(2 * r)
        G_id = log2_L_iv - iv_log2(cp_iv) - main_iv * inv_2r
        G_xi_id = iv_log2(IV("0.55", "0.55")) + log2_L_iv - iv_log2(cp_iv) - (iv_log2(iv_const(6)) + main_iv - iv_const(r)) * inv_2r
        Q_scale = iv_const(10 ** 15)
        ceilings.append({
            "r": r,
            "M": M,
            "ideal_exist_Q_floor4": str((iv_pow(iv_const(2), G_id) / Q_scale).lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
            "ideal_exist_bits_floor5": str(G_id.lo.quantize(Decimal("0.00001"), rounding=ROUND_FLOOR)),
            "ideal_xi_Q_floor4": str((iv_pow(iv_const(2), G_xi_id) / Q_scale).lo.quantize(Decimal("0.0001"), rounding=ROUND_FLOOR)),
        })

    return {
        "pass": True,
        "rigorous_directed_interval_digits": IV_PREC,
        "k_certificates_sha256": sha,
        "total_certs_audited": total_certs,
        "max_shift_bits_from_plus_1e6_K_pad": f"{max_pad_shift:.3e}",
        "nc3_packing_and_ceiling_controls_passed": True,
        "theorem_6_3_ceven1_d_rplus1_margins": ceven1_margins,
        "rungs_summary": rows,
        "ideal_catalan_staircase": ceilings,
    }


# ==============================================================================
# Suite E: Collapse-Codimension Ladder on Admissible Closed Bipartite Walks
# ==============================================================================

def build_admissible_closed_walk(V_seq: list[tuple[int, ...]], W_seq: list[tuple[int, ...]]) -> list[list[int]]:
    """Build evaluation matrix of an admissible closed alternating 2r-walk
    (V_seq[i], W_seq[i]), (V_seq[(i+1)%r], W_seq[i]) and verify even vertex degrees
    and exact zero alternating row sum."""
    r = len(V_seq)
    check(len(W_seq) == r and r >= 2, "Invalid walk sequence lengths")
    rows: list[list[int]] = []
    deg_U: dict[tuple[int, ...], int] = {}
    deg_W: dict[tuple[int, ...], int] = {}
    for i in range(r):
        u1, u2, w = V_seq[i], V_seq[(i + 1) % r], W_seq[i]
        rows.append([1, *u1, *w])
        rows.append([1, *u2, *w])
        deg_U[u1] = deg_U.get(u1, 0) + 1
        deg_U[u2] = deg_U.get(u2, 0) + 1
        deg_W[w] = deg_W.get(w, 0) + 2
    check(all(v % 2 == 0 for v in deg_U.values()), f"Odd left degree in walk: {deg_U}")
    check(all(v % 2 == 0 for v in deg_W.values()), f"Odd right degree in walk: {deg_W}")
    # Verify exact zero alternating row sum over Z
    D = len(rows[0])
    alt_sum = [sum(rows[2 * i][c] - rows[2 * i + 1][c] for i in range(r)) for c in range(D)]
    check(all(x == 0 for x in alt_sum), f"Nonzero alternating row sum: {alt_sum}")
    return rows


def eval_3d_sum(forms: list[tuple[int, int, int, int]], p: int) -> float:
    phi = phi0_table(p)
    total = 0
    cs = [c % p for (_, _, c, _) in forms]
    klen = len(forms)
    for u in range(p):
        for v in range(p):
            base = [(a * u + b * v + d) % p for (a, b, _, d) in forms]
            s_w = 0
            for w in range(p):
                prod = 1
                for idx in range(klen):
                    prod *= phi[(base[idx] + cs[idx] * w) % p]
                s_w += prod
            total += s_w
    return total / (p ** 3)


def project_to_3d_slice(rows_full: list[list[int]], p: int, seed: int) -> list[tuple[int, int, int, int]]:
    rng = random.Random(seed)
    D = len(rows_full[0])
    X0 = [0] + [rng.randrange(p) for _ in range(D - 1)]
    A = [1] + [rng.randrange(p) for _ in range(D - 1)]
    B = [0] + [rng.randrange(p) for _ in range(D - 1)]
    C = [0] + [rng.randrange(p) for _ in range(D - 1)]
    forms = []
    for r in rows_full:
        a = sum(r[i] * A[i] for i in range(D)) % p
        b = sum(r[i] * B[i] for i in range(D)) % p
        c = sum(r[i] * C[i] for i in range(D)) % p
        d = sum(r[i] * X0[i] for i in range(D)) % p
        forms.append((a, b, c, d))
    return forms


def count_3d_collapse_hyperplanes_mod(forms: list[tuple[int, int, int, int]], p: int) -> int:
    """Count affine hyperplanes H = {na*u + nb*v + nc*w = rhs} on which forms pair up mod mu_3."""
    w3 = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
    normals = [(a, b, 1) for a in range(p) for b in range(p)] + [(a, 1, 0) for a in range(p)] + [(1, 0, 0)]
    hits = 0
    for na, nb, nc in normals:
        # Express each form as slope (s1, s2) + offset_t * rhs + const_c on hyperplane
        if nc != 0:
            # w = rhs - na*u - nb*v (since nc = 1)
            red = [((f[0] - f[2] * na) % p, (f[1] - f[2] * nb) % p, f[2] % p, f[3] % p) for f in forms]
        elif nb != 0:
            # v = rhs - na*u
            red = [((f[0] - f[1] * na) % p, f[2] % p, f[1] % p, f[3] % p) for f in forms]
        else:
            # u = rhs
            red = [(f[1] % p, f[2] % p, f[0] % p, f[3] % p) for f in forms]
        # Only check rhs values where at least two forms match in constant term after slope match
        # For small p = 31 we can check all rhs in range(p) quickly by first filtering on slope pairing!
        slope_counts: dict[tuple[int, int], int] = {}
        for s1, s2, _, _ in red:
            canon_s = min(((s1 * pow(w3, e, p)) % p, (s2 * pow(w3, e, p)) % p) for e in range(3))
            slope_counts[canon_s] = slope_counts.get(canon_s, 0) + 1
        if not all(v % 2 == 0 for v in slope_counts.values()):
            continue
        for rhs in range(p):
            full_counts: dict[tuple[int, int, int], int] = {}
            for s1, s2, c_rhs, d0 in red:
                cst = (c_rhs * rhs + d0) % p
                canon = min(((s1 * pow(w3, e, p)) % p, (s2 * pow(w3, e, p)) % p, (cst * pow(w3, e, p)) % p) for e in range(3))
                full_counts[canon] = full_counts.get(canon, 0) + 1
            if all(v % 2 == 0 for v in full_counts.values()):
                hits += 1
    return hits


def audit_suite_e_level2_anatomy() -> dict:
    # 1. Verify mu_3-collapse impossibility condition 3 * M^2 < p_secp for all r = 13..48
    for r in range(13, 49):
        M = int(2 ** (128.0 / r))
        while (M + 1) ** r <= (1 << 128):
            M += 1
        while M ** r > (1 << 128):
            M -= 1
        check(3 * M * M < SECP_P, f"3*M^2 >= p_secp at r={r}, M={M}")
    check(((r - 1) * (M - 1) ** 2) ** (r - 1) < SECP_P ** 2, f"Hadamard rank-lock failed at r={r}, M={M}")

    # 2. Construct 100% ADMISSIBLE closed alternating bipartite walks (verified even degrees & zero alt sum):
    # c_even = 1 walks:
    # (a) 4-cycle K_{2,2} (r = 2, d = 3, sU = 1, sW = 1):
    walk_k22 = build_admissible_closed_walk([(0,), (1,)], [(0,), (1,)])
    # (b) Alternating K_{2,4} (r = 4, d = 5, sU = 1, sW = 3; 2 left vertices of degree 4, 4 right vertices of degree 2):
    walk_k24 = build_admissible_closed_walk(
        [(0,), (1,), (0,), (1,)],
        [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)],
    )
    # c_even >= 2 walks (d >= 5 by Proposition 6.2):
    # (c) Wedge of two 4-cycles (r = 4, d = 6, sU = 2, sW = 3): u0-w0-u1-w1-u0-w2-u2-w3-u0
    walk_wedge2c4 = build_admissible_closed_walk(
        [(0, 0), (1, 0), (0, 0), (0, 1)],
        [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)],
    )
    # (d) Ordered parallelogram 8-cycle CycleA2 (r = 4, d = 5, sU = 2, sW = 2):
    Vsq = [(0, 0), (1, 0), (1, 1), (0, 1)]
    walk_cycA2 = build_admissible_closed_walk(Vsq, Vsq)
    # (e) Generic non-parallelogram 8-cycle CycleC (r = 4, d = 5, sU = 2, sW = 2):
    Vgen = [(0, 0), (1, 0), (0, 1), (2, 3)]
    Wgen = [(0, 0), (1, 0), (0, 1), (3, 5)]
    walk_cycC = build_admissible_closed_walk(Vgen, Wgen)

    # Confirm exact collapse hyperplane counts on generic 3D slices at p = 31:
    k22_hits_31 = count_3d_collapse_hyperplanes_mod(project_to_3d_slice(walk_k22, 31, seed=132), 31)
    k24_hits_31 = count_3d_collapse_hyperplanes_mod(project_to_3d_slice(walk_k24, 31, seed=132), 31)
    wedge_hits_31 = count_3d_collapse_hyperplanes_mod(project_to_3d_slice(walk_wedge2c4, 31, seed=132), 31)
    cyca2_hits_31 = count_3d_collapse_hyperplanes_mod(project_to_3d_slice(walk_cycA2, 31, seed=132), 31)
    cycc_hits_31 = count_3d_collapse_hyperplanes_mod(project_to_3d_slice(walk_cycC, 31, seed=132), 31)
    check(k22_hits_31 >= 1 and k24_hits_31 >= 1, f"Expected >=1 collapse hyperplane on K22/K24: {k22_hits_31}, {k24_hits_31}")
    check(wedge_hits_31 == 0 and cyca2_hits_31 == 0 and cycc_hits_31 == 0,
          f"Expected 0 collapse hyperplanes on c_even>=2 walks: {wedge_hits_31}, {cyca2_hits_31}, {cycc_hits_31}")

    # Phase transition on admissible closed bipartite walks across p = 31, 37, 43, 61:
    min_c1_p = 1e9
    max_c2_p15 = 0.0
    for p in (31, 37, 43, 61):
        for w_c1 in (walk_k22, walk_k24):
            val_p = abs(eval_3d_sum(project_to_3d_slice(w_c1, p, seed=101 + p), p)) * p
            min_c1_p = min(min_c1_p, val_p)
        for w_c2 in (walk_wedge2c4, walk_cycA2, walk_cycC):
            val_p15 = abs(eval_3d_sum(project_to_3d_slice(w_c2, p, seed=101 + p), p)) * (p ** 1.5)
            check(val_p15 < 5.0, f"Admissible c_even>=2 walk exceeded 5*p^-3/2 at p={p}: {val_p15}")
            max_c2_p15 = max(max_c2_p15, val_p15)
    check(min_c1_p > 0.70, f"Admissible c_even=1 walk scaling dropped unexpectedly: {min_c1_p}")

    return {
        "pass": True,
        "mu3_collapse_impossible_r_range": "13..48",
        "all_fixtures_verified_admissible_closed_bipartite_walks": True,
        "collapse_hyperplanes_mod31": {
            "K22": k22_hits_31,
            "K24": k24_hits_31,
            "Wedge2C4": wedge_hits_31,
            "CycleA2": cyca2_hits_31,
            "CycleC": cycc_hits_31,
        },
        "admissible_c_even1_min_S_times_p_31_to_61": round(min_c1_p, 4),
        "admissible_c_even_ge2_max_S_times_p15_31_to_61": round(max_c2_p15, 4),
    }


def main() -> None:
    t0 = time.time()
    print("=== Paper XLIX Deterministic Pure-Python Verifier (90-Digit Rigorous Interval Arithmetic) ===")
    sa = audit_suite_a_theorem_a()
    print(f"  [PASS] Suite A (Theorem A Edmonds-Parseval + Weil 3*sqrt(p) + Hadamard): mats={sa['adversarial_matrices_verified']}, NC-1={sa['nc1_uncontracted_edmonds_failures_repaired']}, max_hat={sa['max_phi0_hat_nz_over_sqrtp']}")
    sb = audit_suite_b_theorem_b()
    print(f"  [PASS] Suite B (Theorem B Char-p Ramanujam + Tame GOS): dp={sb['dp_pairs_verified']}, h1=0 fams={sb['fat_point_families_h1_zero']}, C2(16)={sb['C2_r16_exact']}, C2_tw(16)={sb['C2_tw_r16_exact']}, NC-2 caught")
    sc = audit_suite_c_theorem_c()
    print(f"  [PASS] Suite C (Theorem C Narayana Catalan Trees): rungs={sc['rungs_checked']}, max_rel={sc['max_rel_excess_hi']}, max_shift={sc['max_g_xi_bit_shift_hi']}b")
    sd = audit_suite_d_secp256k1_gates()
    print(f"  [PASS] Suite D (90-Digit Directed-Interval secp256k1 Gates + Thm 6.3 c_even=1 Separation): certs={sd['total_certs_audited']}, pad_shift={sd['max_shift_bits_from_plus_1e6_K_pad']}b, NC-3 caught")
    for row in sd["rungs_summary"]:
        if row["r"] >= 15:
            print(f"    r={row['r']} M={row['M']:3d} {row['branch']:10s}: CUR={row['cur_Q_floor4']:>7s}Q -> L1={row['l1_Q_floor4']:>7s}Q (2^{row['l1_bits_floor5']}, G99={row['l1_G99_Q_floor4']}Q, Gxi={row['l1_Gxi_Q_floor4']}Q, gap<={row['l1_gap_ceil5']}b, dom={row['l1_dom']})")
    se = audit_suite_e_level2_anatomy()
    print(f"  [PASS] Suite E (Admissible Closed-Walk Collapse-Codimension Phase Transition): c1_min*p={se['admissible_c_even1_min_S_times_p_31_to_61']}, c2_max*p^1.5={se['admissible_c_even_ge2_max_S_times_p15_31_to_61']}, mod31_hits={se['collapse_hyperplanes_mod31']}")

    elapsed = round(time.time() - t0, 3)
    receipt = {
        "paper": "Paper XLIX: Principal-Partition Edmonds-Parseval, Characteristic-p Big-and-Nef Rational-Surface Ramanujam Vanishing, Narayana Catalan Closure, and Unconditional-Reduction 36.18Q Depth-2 Threshold Lower Bounds on secp256k1",
        "status": "PASS",
        "failures": 0,
        "elapsed_sec": elapsed,
        "suite_a_theorem_a": sa,
        "suite_b_theorem_b": sb,
        "suite_c_theorem_c": sc,
        "suite_d_secp256k1_gates": sd,
        "suite_e_level2_anatomy": se,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"=== PAPER XLIX VERIFIER PASS ({elapsed}s) -> {RECEIPT_PATH.name} ===")


if __name__ == "__main__":
    main()
