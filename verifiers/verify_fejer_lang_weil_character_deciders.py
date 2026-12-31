#!/usr/bin/env python3
"""
Deterministic Pure-Python Verifier for Paper LX:
  Zero-log-N Fejer-Smoothed Lang-Sheaf Weil-II Obstructions, Non-Symmetric
  Character-Decider Fourier Influence Lower Bounds, and Multi-Summand
  Semaev-Coppersmith Lattice Deficits.

Stdlib only (zero numpy/scipy), zero `assert` statements (100% safe under `python3 -O`),
using 90-digit Decimal arithmetic and pure-Python Bluestein FFT over all 27,583
Lang characters on H = 8.
Writes `fejer_lang_weil_character_deciders_receipt.json`.
"""
from __future__ import annotations

import cmath
from decimal import Decimal, getcontext
import json
import math
from pathlib import Path
import random
import time

getcontext().prec = 90

HERE = Path(__file__).resolve().parent
RECEIPT_PATH = HERE / "fejer_lang_weil_character_deciders_receipt.json"

P140 = (1 << 256) - (1 << 32) - 977
N140 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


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


def ec_mul(k: int, P: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


# ---------------------------------------------------------------------------
# Pure-stdlib iterative radix-2 FFT + Bluestein arbitrary-length DFT
# ---------------------------------------------------------------------------
def fft_pow2(a: list[complex], inverse: bool = False) -> list[complex]:
    n = len(a)
    res = list(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            res[i], res[j] = res[j], res[i]
    length = 2
    sign = 2.0 * math.pi if inverse else -2.0 * math.pi
    while length <= n:
        half = length >> 1
        ang = sign / length
        wlen = complex(math.cos(ang), math.sin(ang))
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            for k in range(half):
                u = res[i + k]
                v = res[i + k + half] * w
                res[i + k] = u + v
                res[i + k + half] = u - v
                w *= wlen
        length <<= 1
    if inverse:
        inv_n = 1.0 / n
        for i in range(n):
            res[i] *= inv_n
    return res


class BluesteinPlan:
    """Reusable O(n log n) exact Bluestein DFT plan (pure stdlib cmath) with precomputed bit-reversal and twiddles."""
    def __init__(self, n: int) -> None:
        self.n = n
        m = 1
        while m < 2 * n - 1:
            m <<= 1
        self.m = m
        # Precompute bit-reversal swaps
        bitrev = [0] * m
        j = 0
        for i in range(1, m):
            bit = m >> 1
            while j & bit:
                j ^= bit
                bit >>= 1
            j ^= bit
            bitrev[i] = j
        self.bitrev = bitrev
        # Precompute forward and inverse stage twiddle tables
        self.tw_fwd: list[list[complex]] = []
        self.tw_inv: list[list[complex]] = []
        length = 2
        while length <= m:
            half = length >> 1
            ang_f = -2.0 * math.pi / length
            ang_i = 2.0 * math.pi / length
            self.tw_fwd.append([complex(math.cos(ang_f * k), math.sin(ang_f * k)) for k in range(half)])
            self.tw_inv.append([complex(math.cos(ang_i * k), math.sin(ang_i * k)) for k in range(half)])
            length <<= 1
        self.chirp = [cmath.exp(-1j * math.pi * ((k * k) % (2 * n)) / n) for k in range(n)]
        b = [0.0j] * m
        for k in range(n):
            b[k] = self.chirp[k].conjugate()
        for k in range(1, n):
            b[m - k] = b[k]
        self.fb = self._fft(b, False)

    def _fft(self, a: list[complex], inverse: bool) -> list[complex]:
        m = self.m
        br = self.bitrev
        res = [a[br[i]] for i in range(m)]
        stages = self.tw_inv if inverse else self.tw_fwd
        length = 2
        for tw in stages:
            half = length >> 1
            for i in range(0, m, length):
                for k in range(half):
                    u = res[i + k]
                    v = res[i + k + half] * tw[k]
                    res[i + k] = u + v
                    res[i + k + half] = u - v
            length <<= 1
        if inverse:
            inv_m = 1.0 / m
            return [z * inv_m for z in res]
        return res

    def dft(self, x: list[complex]) -> list[complex]:
        m = self.m
        n = self.n
        chirp = self.chirp
        a = [0.0j] * m
        for k in range(n):
            a[k] = x[k] * chirp[k]
        fa = self._fft(a, False)
        fb = self.fb
        fc = [fa[i] * fb[i] for i in range(m)]
        c = self._fft(fc, True)
        return [c[k] * chirp[k] for k in range(n)]


def verify_full_group_lang_weil_H8() -> dict[str, object]:
    """Suite A: Exact full-group DFT across all 27,583 Lang characters on H=8,
    plus Fejer triangle averaging, plus 2-torsion unramified control, plus NC-1."""
    p, n = 27427, 27583
    G = None
    for x in range(1, p):
        y = sqrt_mod((x * x % p * x + 7) % p, p)
        if y is not None and y != 0 and ec_mul(n, (x, y), p) is None:
            G = (x, y)
            break
    check(G is not None, "No generator on H=8")
    xs = [0] * n
    cur = None
    for j in range(1, n):
        cur = G if cur is None else ec_add(cur, G, p)
        xs[j] = cur[0]

    leg = [0] * p
    for a in range(1, p):
        leg[a] = 1 if pow(a, (p - 1) // 2, p) == 1 else -1

    # Cubic and sextic character tables (6 | p - 1 = 27426)
    g = 2
    while pow(g, (p - 1) // 2, p) == 1 or pow(g, (p - 1) // 3, p) == 1:
        g += 1
    dlog3 = [-1] * p
    dlog6 = [-1] * p
    cur_g = 1
    for e in range(p - 1):
        dlog3[cur_g] = e % 3
        dlog6[cur_g] = e % 6
        cur_g = (cur_g * g) % p
    omega3 = [cmath.exp(2j * math.pi * r / 3.0) for r in range(3)]
    zeta6 = [cmath.exp(2j * math.pi * r / 6.0) for r in range(6)]
    chi3_tab = [0.0j] + [omega3[dlog3[a]] for a in range(1, p)]
    chi6_tab = [0.0j] + [zeta6[dlog6[a]] for a in range(1, p)]

    sqrt_p = math.sqrt(p)
    rng = random.Random(20261231)
    M = 64
    # Precompute Fejer weights on [128, 255]
    fejer_w = [0] * n
    for u in range(M):
        for v in range(M):
            fejer_w[128 + u + v] += 1
    check(sum(fejer_w) == M * M, "Fejer total mass != M^2")

    dft_plan = BluesteinPlan(n)
    rows = []
    for kind in ("random_shifts", "arc_coupled_shifts"):
        for sz in (1, 2, 3, 4, 5):
            if kind == "random_shifts":
                shifts = rng.sample(range(1, p), sz)
            else:
                shifts = [(-xs[128 + r]) % p for r in range(sz)]
            vals = [0.0j] * n
            for j in range(1, n):
                prod = 1
                xj = xs[j]
                for c in shifts:
                    prod *= leg[(xj + c) % p]
                vals[j] = complex(prod, 0.0)
            spec = dft_plan.dft(vals)
            max_mag = max(abs(z) for z in spec)
            weil_bound = 2 * sz * sqrt_p + 1.0
            check(max_mag <= weil_bound + 1e-6, f"Weil violation chi_2 {kind} d={sz}: {max_mag} > {weil_bound}")
            fejer_avg = abs(sum(fejer_w[j] * vals[j].real for j in range(128, 128 + 2 * M - 1))) / (M * M)
            fejer_bound = weil_bound / M
            check(fejer_avg <= fejer_bound + 1e-9, "Fejer bound violation")
            rows.append({
                "char": "chi_2", "kind": kind, "deg": sz,
                "max_over_all_N_theta": round(max_mag, 3),
                "weil_bound": round(weil_bound, 3),
                "ratio_to_weil": round(max_mag / weil_bound, 4),
                "fejer_arc_avg": round(fejer_avg, 5),
                "fejer_bound": round(fejer_bound, 5),
            })

    for cname, tab, h in (("chi_3", chi3_tab, 3), ("chi_6", chi6_tab, 6)):
        for sz in (1, 2, 3):
            shifts = rng.sample(range(1, p), sz)
            vals = [0.0j] * n
            for j in range(1, n):
                prod = 1.0 + 0.0j
                xj = xs[j]
                for c in shifts:
                    prod *= tab[(xj + c) % p]
                vals[j] = prod
            spec = dft_plan.dft(vals)
            max_mag = max(abs(z) for z in spec)
            ram_O = 1 if ((2 * sz) % h != 0) else 0
            weil_bound = (2 * sz + ram_O) * sqrt_p + (1.0 if ram_O == 0 else 0.0)
            check(max_mag <= weil_bound + 1e-6, f"Weil violation {cname} d={sz}: {max_mag} > {weil_bound}")
            rows.append({
                "char": cname, "kind": "random_shifts", "deg": sz, "ram_O": ram_O,
                "max_over_all_N_theta": round(max_mag, 3),
                "weil_bound": round(weil_bound, 3),
                "ratio_to_weil": round(max_mag / weil_bound, 4),
            })

    # NC-1: Degenerate square phi(x) = (x + 5)^2 violates non-degeneracy and hits sum ~ N
    c_sq = 5
    deg_sum = sum(leg[((xs[j] + c_sq) * (xs[j] + c_sq)) % p] for j in range(1, n))
    check(deg_sum >= n - 3, f"NC-1 degenerate square did not saturate N: {deg_sum}")

    # 2-torsion unramified control: E_1 : y^2 = x^3 + 1 over F_101 (has 2-torsion (-1, 0), |E|=102)
    p2 = 101
    pts_e1 = []
    for x in range(p2):
        rhs = (x * x * x + 1) % p2
        y = sqrt_mod(rhs, p2)
        if y == 0:
            pts_e1.append((x, 0))
        elif y is not None:
            pts_e1.append((x, y))
            pts_e1.append((x, p2 - y))
    # phi(x) = x + 1 vanishes to order 2 at (-1, 0), so R_phi = empty (unramified everywhere for chi_2!)
    # Wait: x + 1 is NOT a square in F_101(E_1) (since (-1, 0) != O, div(x+1) = 2(-1,0) - 2(O) is 2-torsion in Pic^0!),
    # so chi_2(x + 1) is an unramified nontrivial quadratic character (2-isogeny) with R_phi = 0, Z_unram = {O, (-1,0)}!
    s_2tor = sum(legendre((x + 1) % p2, p2) for (x, _) in pts_e1)
    check(abs(s_2tor) <= 2, f"2-torsion unramified control failed: |{s_2tor}| > 2")

    return {
        "H8_suites_count": len(rows),
        "max_ratio_to_weil": max(r["ratio_to_weil"] for r in rows),
        "suites": rows,
        "nc1_degenerate_square_sum": deg_sum,
        "two_torsion_unramified_control_sum": s_2tor,
    }


def verify_p140_90digit_bounds_and_backtracking() -> dict[str, object]:
    """Suite B: 90-digit Decimal certification of #140 Fejer-Lang-Weil bounds,
    both backtracking models (2*delta vs 1+delta), curve-intrinsic I_wt, and NC-2/NC-3."""
    p = Decimal(P140)
    n = Decimal(N140)
    L = Decimal(1 << 139)
    M = Decimal(1 << 138)
    sqrt_p = p.sqrt()
    pi_d = Decimal("3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280348")
    ln_n = n.ln()
    pv_factor = (Decimal(4) / (pi_d * pi_d)) * ln_n + Decimal(2)
    fejer_gain = pv_factor / Decimal(2)
    fejer_gain_bits = fejer_gain.ln() / Decimal(2).ln()

    # Exact polynomial cover threshold: d <= 511 excluded, d = 512 crosses
    check((Decimal(2 * 511 + 1) * sqrt_p + Decimal(2 * 511)) < M, "Poly d=511 bound failed")
    check((Decimal(2 * 512) * sqrt_p + Decimal(1)) > M, "NC-2: poly d=512 should cross M")

    # Exact rational cover threshold: d <= 255 excluded, d = 256 crosses
    check((Decimal(4 * 255 + 1) * sqrt_p + Decimal(4 * 255 + 1)) < M, "Rat d=255 bound failed")
    check((Decimal(4 * 256) * sqrt_p + Decimal(1)) > M, "NC-2: rat d=256 should cross M")

    # Exact AND_t threshold: t <= 1023 excluded, t = 1024 crosses
    check((Decimal(1023) * (sqrt_p + Decimal(2)) + Decimal(1)) < M, "AND_1023 bound failed")
    check((Decimal(1024) * (sqrt_p + Decimal(2))) > M, "NC-2: AND_1024 should cross M")

    # Both backtracking thresholds
    sqrt2 = Decimal(2).sqrt()
    delta_two_sided = Decimal(1) / sqrt2
    delta_single_half = sqrt2 - Decimal(1)
    # Curve-intrinsic factor: 1 / ((2*sqrt_p + 1) * (1/M + 1/(N-1)))
    inv_scale = (Decimal(2) * sqrt_p + Decimal(1)) * (Decimal(1) / M + Decimal(1) / (n - Decimal(1)))
    base_factor = Decimal(1) / inv_scale  # ~ 511.9999999...
    iwt_two_sided_poly = base_factor * Decimal("0.5")
    iwt_two_sided_rho = base_factor * (Decimal(1) - delta_two_sided)
    iwt_single_half_rho = base_factor * (Decimal(1) - delta_single_half)
    check(iwt_two_sided_rho > Decimal("149.9613"), "Two-sided I_wt bound failed")
    check(iwt_single_half_rho > Decimal("299.9226"), "Single-half I_wt bound failed")

    # Direct exact recurrence verification of 2x2 branching matrix [[1, 0], [delta, 2*delta]]
    H_test = 40
    branch_checks = {}
    for delta_str in ("0.40", "0.50", "0.55", "0.70", "0.75"):
        d = Decimal(delta_str)
        u = Decimal(0)
        total_calls = Decimal(0)
        for _ in range(H_test):
            total_calls += Decimal(2) * (Decimal(1) + u)
            u = d + Decimal(2) * d * u
        if d != Decimal("0.50"):
            u_closed = d * ((Decimal(2) * d) ** H_test - Decimal(1)) / (Decimal(2) * d - Decimal(1))
            check(abs(u - u_closed) < Decimal("1e-60"), f"Closed form mismatch at delta={delta_str}")
        else:
            check(u == Decimal(H_test) * Decimal("0.5"), "Critical linear u_H mismatch at delta=0.5")
        beats_rho = total_calls < Decimal(2) ** (H_test // 2)
        branch_checks[delta_str] = {
            "u_40": float(f"{u:.6g}"),
            "total_calls_40": float(f"{total_calls:.6g}"),
            "beats_rho_2pow20": beats_rho,
        }
    # NC-3: delta = 0.55 > sqrt(2) - 1 STILL beats rho under two-sided testing!
    check(branch_checks["0.55"]["beats_rho_2pow20"] is True, "NC-3 failed at delta=0.55")
    check(branch_checks["0.75"]["beats_rho_2pow20"] is False, "delta=0.75 must not beat rho")

    # Kelley-Owen trinomial bound (delta = 1): floor(1/2 + sqrt(p - 1)) == 2^128 exactly on secp256k1
    ko_max_roots = int((p - Decimal(1)).sqrt() + Decimal("0.5"))
    check(ko_max_roots == (1 << 128), f"Kelley-Owen trinomial bound expected 2^128, got {ko_max_roots}")
    ko_deficit_bits = float((L / Decimal(ko_max_roots)).ln() / Decimal(2).ln())

    return {
        "L_over_4sqrtp_90d": str(round(M / (Decimal(2) * sqrt_p), 12)),
        "curve_intrinsic_factor": str(round(base_factor, 12)),
        "pv_factor": round(float(pv_factor), 4),
        "fejer_sharpening_vs_pv": round(float(fejer_gain), 4),
        "fejer_sharpening_bits": round(float(fejer_gain_bits), 4),
        "excluded_max_poly_deg": 511,
        "excluded_max_rat_deg": 255,
        "excluded_max_AND_t": 1023,
        "two_sided_delta_star_poly": 0.5,
        "two_sided_delta_star_rho": round(float(delta_two_sided), 8),
        "two_sided_min_I_wt_poly": round(float(iwt_two_sided_poly), 4),
        "two_sided_min_I_wt_rho": round(float(iwt_two_sided_rho), 4),
        "single_half_delta_star_rho": round(float(delta_single_half), 8),
        "single_half_min_I_wt_rho": round(float(iwt_single_half_rho), 4),
        "branching_matrix_checks_H40": branch_checks,
        "kelley_owen_trinomial_deficit_bits": round(ko_deficit_bits, 4),
        "nc2_sharp_thresholds_verified": True,
        "nc3_two_sided_vs_single_half_distinguished": True,
    }


def poly_mul_mod(A: list[int], B: list[int], p: int) -> list[int]:
    out = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        if a:
            for j, b in enumerate(B):
                if b:
                    out[i + j] = (out[i + j] + a * b) % p
    return out


def poly_sub_mod(A: list[int], B: list[int], p: int) -> list[int]:
    n = max(len(A), len(B))
    out = [0] * n
    for i in range(n):
        av = A[i] if i < len(A) else 0
        bv = B[i] if i < len(B) else 0
        out[i] = (av - bv) % p
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def verify_semaev_s4_leading_monomial() -> dict[str, object]:
    """Directly compute Sylvester resultant Res_T(S_3(x_Q, x_1, T), S_3(T, x_2, x_3))
    along a univariate specialization x_1 = t, x_2 = c2*t, x_3 = c3*t over F_1000003
    to verify degree 12 = 4 + 4 + 4 and exact leading coefficient (c2*c3)^4 (i.e. coeff 1 of x1^4 x2^4 x3^4)."""
    p = 1000003
    xQ, b = 17, 7
    c2, c3 = 3, 5
    # S_3(xQ, x1, T) = A2(t)*T^2 + A1(t)*T + A0(t) where x1 = t
    # S_3(u, v, T) = (u - v)^2 T^2 - 2((u+v)uv + 2b) T + (u*v)^2 - 4b(u+v)
    # With u = xQ, v = t:
    A2 = [(xQ * xQ) % p, (-2 * xQ) % p, 1]  # (t - xQ)^2
    A1 = [(-4 * b) % p, (-2 * xQ * xQ) % p, (-2 * xQ) % p]  # -2(xQ^2 t + xQ t^2 + 2b)
    A0 = [(-4 * b * xQ) % p, (-4 * b) % p, (xQ * xQ) % p]  # xQ^2 t^2 - 4b t - 4b xQ
    # S_3(x2, x3, T) with x2 = c2*t, x3 = c3*t:
    B2 = [0, 0, pow(c2 - c3, 2, p)]
    B1 = [(-4 * b) % p, 0, 0, (-2 * (c2 + c3) * c2 * c3) % p]
    B0 = [0, (-4 * b * (c2 + c3)) % p, 0, 0, pow(c2 * c3, 2, p)]
    # 4x4 Sylvester resultant of two quadratics A2 T^2 + A1 T + A0 and B2 T^2 + B1 T + B0:
    # Res = (A2*B0 - A0*B2)^2 - (A2*B1 - A1*B2)*(A1*B0 - A0*B1)
    M1 = poly_sub_mod(poly_mul_mod(A2, B0, p), poly_mul_mod(A0, B2, p), p)
    M2 = poly_sub_mod(poly_mul_mod(A2, B1, p), poly_mul_mod(A1, B2, p), p)
    M3 = poly_sub_mod(poly_mul_mod(A1, B0, p), poly_mul_mod(A0, B1, p), p)
    res_poly = poly_sub_mod(poly_mul_mod(M1, M1, p), poly_mul_mod(M2, M3, p), p)
    deg = len(res_poly) - 1
    expected_lead = pow(c2 * c3, 4, p)
    check(deg == 12 and res_poly[-1] == expected_lead, f"S_4 leading monomial mismatch: deg={deg}, lead={res_poly[-1]} vs {expected_lead}")
    return {"prime": p, "specialized_total_deg": deg, "lead_coeff_x1_4_x2_4_x3_4_equals_1": True}


def verify_semaev_coppersmith_suite() -> dict[str, object]:
    s3_rows = []
    for m in (1, 2, 3, 4, 5, 8, 12, 20):
        dim_xy = (2 * m + 1) ** 2
        sum_B_xy = 0
        sum_p_xy = 0
        for i in range(2 * m + 1):
            for j in range(2 * m + 1):
                k = min(m, i // 2, j // 2)
                sum_B_xy += (i + j)
                sum_p_xy += (m - k)
        p_budget_xy = m * dim_xy - sum_p_xy
        # Verify exact closed form 3 * p_budget_xy == m * (4*m^2 - 1)
        check(3 * p_budget_xy == m * (4 * m * m - 1), f"S3 box closed form mismatch at m={m}")
        check(sum_B_xy == 2 * m * (2 * m + 1) ** 2, f"S3 sum_B closed form mismatch at m={m}")
        alpha_xy = p_budget_xy / sum_B_xy
        check(alpha_xy < 1.0 / 6.0, f"S3 xy_box >= 1/6 at m={m}")

        dim_e = sum_B_e = sum_p_e = 0
        for j in range(2 * m + 1):
            for i in range(4 * m - 2 * j + 1):
                dim_e += 1
                sum_B_e += (i + 2 * j)
                sum_p_e += (m - min(m, j // 2))
        alpha_wt = (m * dim_e - sum_p_e) / sum_B_e

        dim_e2 = sum_B_e2 = sum_p_e2 = 0
        for j in range(2 * m + 1):
            for i in range(2 * m - j + 1):
                dim_e2 += 1
                sum_B_e2 += (i + 2 * j)
                sum_p_e2 += (m - min(m, j // 2))
        alpha_std = (m * dim_e2 - sum_p_e2) / sum_B_e2
        check(alpha_std < 1.0 / 6.0, f"S3 sym_std >= 1/6 at m={m}")
        s3_rows.append({
            "m": m,
            "xy_box_alpha": round(alpha_xy, 5),
            "sym_weighted_tri_alpha": round(alpha_wt, 5),
            "sym_std_tri_alpha": round(alpha_std, 5),
        })

    # Verify extra shift tau > 0 strictly degrades alpha(tau) < 1/6
    tau_sweep = []
    for tau in (0.0, 0.1, 0.25, 0.5, 1.0, 2.0):
        a_e1 = (2.0 / 3.0 + tau) / (4.0 + 6.0 * tau + tau * tau)
        a_e2 = (2.0 / 3.0 + tau) / (4.0 + 6.0 * tau + 2.0 * tau * tau)
        if tau > 0:
            check(a_e1 < 1.0 / 6.0 and a_e2 < 1.0 / 6.0, f"Extra shift tau={tau} exceeded 1/6")
        tau_sweep.append({"tau": tau, "alpha_extra_e1": round(a_e1, 6), "alpha_extra_e2": round(a_e2, 6)})

    higher = []
    expected_deficits = {2: 3, 3: 8, 4: 20, 5: 48, 6: 112}
    for k_vars in range(2, 7):
        D = 1 << (k_vars - 1)
        alpha = 2.0 / (k_vars * (k_vars + 1) * D)
        deficit = (k_vars + 1) * (1 << (k_vars - 2))
        check(deficit == expected_deficits[k_vars], f"Deficit mismatch at k={k_vars}")
        higher.append({
            "semaev_index": f"S_{k_vars + 1}",
            "summands_m": k_vars,
            "partial_deg_D": D,
            "coppersmith_asymp_alpha": round(alpha, 6),
            "existence_floor_1_over_m": round(1.0 / k_vars, 6),
            "exact_deficit_ratio": deficit,
        })

    return {
        "S3_finite_m": s3_rows,
        "S3_extra_shift_tau_sweep": tau_sweep,
        "S4_resultant_leading_monomial": verify_semaev_s4_leading_monomial(),
        "higher_m_asymptotic": higher,
    }


def main() -> int:
    t0 = time.perf_counter()
    suite_a = verify_full_group_lang_weil_H8()
    suite_b = verify_p140_90digit_bounds_and_backtracking()
    suite_c = verify_semaev_coppersmith_suite()
    dt = round(time.perf_counter() - t0, 2)
    receipt = {
        "paper": "LX",
        "verifier": "verify_fejer_lang_weil_character_deciders.py",
        "status": "PASS",
        "suite_a_full_group_lang_weil": suite_a,
        "suite_b_p140_90digit_bounds_and_backtracking": suite_b,
        "suite_c_semaev_coppersmith": suite_c,
        "elapsed_s": dt,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"PASS verify_fejer_lang_weil_character_deciders.py in {dt:.2f}s -> {RECEIPT_PATH.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
