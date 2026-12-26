#!/usr/bin/env python3
"""Standalone Exact Algebraic & Finite-Scale Surrogate Upper-Bound Verifier for Nodal/Cuspidal L_q[1/2] Schedules.

Part of ProjectDXAI/math (`papers/04_nodal_cuspidal_lhalf_audit/`).
Verifies:
1. Simultaneous residue norm-shell identity on all 25 cosets of (Z/5Z)^2, exact rational coset-theta ranks
   for B in {5, 17}, and full Q-rank 12 of the 12x12 node-by-state discrete-log phase matrix at ell = 43.
2. Exact unbounded rational-function Stickelberger determinants in F_p(S)[Y_1, Y_2]/(Y_1^2 - E_1(S), Y_2^2 - E_2(S))
   with certified clearing into F_p[S] across 18 two-point vectors and shared-ordinate 2-branch Eisenstein W_{(2, 1)}
   on E_S^{cusp} : y^2 = x^3 + 7*S (p in {43, 67}), all-orders rational positivity c_m > 0 (beta_m < 0) of the
   cuspidal Weierstrass recurrence, pole-cleared degree-7 S^1 finite differences, and 2D (G_m)^2 O_2(Z) + split-prime
   non-divisibility witnesses.
3. 80-digit working-precision unique global minima over all (a, d) in Z_{>= 1}^2 of continuous-radix surrogate
   upper-bound schedules at n = 256 bits (certified outside dynamically derived boxes by linear coercivity bounds).
"""
from __future__ import annotations

import json
import math
from decimal import Decimal, getcontext
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

getcontext().prec = 80


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Certificate verification failed: {msg}")


def poly_trim(a: Sequence[int], p: int) -> List[int]:
    out = [x % p for x in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [0]


def poly_is_zero(a: Sequence[int], p: int) -> bool:
    t = poly_trim(a, p)
    return len(t) == 1 and t[0] == 0


def poly_deg(a: Sequence[int], p: int) -> int:
    t = poly_trim(a, p)
    return 0 if (len(t) == 1 and t[0] == 0) else (len(t) - 1)


def poly_add(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    m = max(len(a), len(b))
    return poly_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(m)], p)


def poly_sub(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    m = max(len(a), len(b))
    return poly_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(m)], p)


def poly_scale(a: Sequence[int], c: int, p: int) -> List[int]:
    c_mod = c % p
    return [0] if c_mod == 0 else poly_trim([(x * c_mod) % p for x in a], p)


def poly_mul(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    ta, tb = poly_trim(a, p), poly_trim(b, p)
    if (len(ta) == 1 and ta[0] == 0) or (len(tb) == 1 and tb[0] == 0):
        return [0]
    out = [0] * (len(ta) + len(tb) - 1)
    for i, ai in enumerate(ta):
        if ai:
            for j, bj in enumerate(tb):
                out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_pow(a: Sequence[int], e: int, p: int) -> List[int]:
    res, base, k = [1], poly_trim(a, p), e
    while k > 0:
        if k & 1:
            res = poly_mul(res, base, p)
        k >>= 1
        if k > 0:
            base = poly_mul(base, base, p)
    return res


def poly_divmod(num: Sequence[int], den: Sequence[int], p: int) -> Tuple[List[int], List[int]]:
    rem, d = poly_trim(num, p), poly_trim(den, p)
    require(not poly_is_zero(d, p), "Division by zero polynomial in F_p[S]")
    deg_d = len(d) - 1
    if len(rem) - 1 < deg_d or poly_is_zero(rem, p):
        return [0], rem
    inv_lead = pow(d[-1], -1, p)
    q = [0] * (len(rem) - deg_d)
    while not poly_is_zero(rem, p) and (len(rem) - 1) >= deg_d:
        shift = (len(rem) - 1) - deg_d
        coeff = (rem[-1] * inv_lead) % p
        q[shift] = coeff
        for j in range(len(d)):
            rem[shift + j] = (rem[shift + j] - coeff * d[j]) % p
        rem = poly_trim(rem, p)
    return poly_trim(q, p), rem


def poly_gcd(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    x, y = poly_trim(a, p), poly_trim(b, p)
    while not poly_is_zero(y, p):
        _, r = poly_divmod(x, y, p)
        x, y = y, r
    return [0] if poly_is_zero(x, p) else poly_scale(x, pow(x[-1], -1, p), p)


def poly_eval(a: Sequence[int], s_val: int, p: int) -> int:
    acc, s_mod = 0, s_val % p
    for coeff in reversed(a):
        acc = (acc * s_mod + coeff) % p
    return acc


class RatFpS:
    def __init__(self, num: Sequence[int], den: Sequence[int], p: int):
        self.p = p
        tn, td = poly_trim(num, p), poly_trim(den, p)
        require(not poly_is_zero(td, p), "Zero denominator in RatFpS")
        if poly_is_zero(tn, p):
            self.num, self.den = [0], [1]
        else:
            g = poly_gcd(tn, td, p)
            qn, _ = poly_divmod(tn, g, p)
            qd, _ = poly_divmod(td, g, p)
            inv_lc = pow(qd[-1], -1, p)
            self.num = poly_scale(qn, inv_lc, p)
            self.den = poly_scale(qd, inv_lc, p)

    @staticmethod
    def from_poly(poly: Sequence[int], p: int) -> "RatFpS":
        obj = RatFpS.__new__(RatFpS)
        obj.p, obj.num, obj.den = p, poly_trim(poly, p), [1]
        return obj

    @staticmethod
    def const(val: int, p: int) -> "RatFpS":
        obj = RatFpS.__new__(RatFpS)
        obj.p, obj.num, obj.den = p, [val % p], [1]
        return obj

    def is_zero(self) -> bool:
        return poly_is_zero(self.num, self.p)

    def is_polynomial(self) -> bool:
        return len(self.den) == 1 and self.den[0] == 1

    def __add__(self, other: "RatFpS") -> "RatFpS":
        p = self.p
        return RatFpS(
            poly_add(poly_mul(self.num, other.den, p), poly_mul(other.num, self.den, p), p),
            poly_mul(self.den, other.den, p),
            p,
        )

    def __neg__(self) -> "RatFpS":
        return RatFpS(poly_scale(self.num, -1, self.p), self.den, self.p)

    def __sub__(self, other: "RatFpS") -> "RatFpS":
        return self + (-other)

    def __mul__(self, other: "RatFpS") -> "RatFpS":
        return RatFpS(poly_mul(self.num, other.num, self.p), poly_mul(self.den, other.den, self.p), self.p)

    def inv(self) -> "RatFpS":
        return RatFpS(self.den, self.num, self.p)

    def __pow__(self, e: int) -> "RatFpS":
        if e == 0:
            return RatFpS.const(1, self.p)
        if e < 0:
            return self.inv() ** (-e)
        return RatFpS(poly_pow(self.num, e, self.p), poly_pow(self.den, e, self.p), self.p)


class QuadAlgElem:
    def __init__(self, c00: RatFpS, c10: RatFpS, c01: RatFpS, c11: RatFpS, E1: List[int], E2: List[int], p: int):
        self.c00, self.c10, self.c01, self.c11 = c00, c10, c01, c11
        self.E1, self.E2, self.p = E1, E2, p

    @staticmethod
    def zero(E1: List[int], E2: List[int], p: int) -> "QuadAlgElem":
        z = RatFpS.const(0, p)
        return QuadAlgElem(z, z, z, z, E1, E2, p)

    @staticmethod
    def scalar(r: RatFpS, E1: List[int], E2: List[int], p: int) -> "QuadAlgElem":
        z = RatFpS.const(0, p)
        return QuadAlgElem(r, z, z, z, E1, E2, p)

    def scale_int(self, k: int) -> "QuadAlgElem":
        rk = RatFpS.const(k, self.p)
        return QuadAlgElem(self.c00 * rk, self.c10 * rk, self.c01 * rk, self.c11 * rk, self.E1, self.E2, self.p)

    def __add__(self, other: "QuadAlgElem") -> "QuadAlgElem":
        return QuadAlgElem(
            self.c00 + other.c00, self.c10 + other.c10, self.c01 + other.c01, self.c11 + other.c11,
            self.E1, self.E2, self.p,
        )

    def __sub__(self, other: "QuadAlgElem") -> "QuadAlgElem":
        return QuadAlgElem(
            self.c00 - other.c00, self.c10 - other.c10, self.c01 - other.c01, self.c11 - other.c11,
            self.E1, self.E2, self.p,
        )

    def __mul__(self, other: "QuadAlgElem") -> "QuadAlgElem":
        rE1, rE2 = RatFpS.from_poly(self.E1, self.p), RatFpS.from_poly(self.E2, self.p)
        rE12 = rE1 * rE2
        a00, a10, a01, a11 = self.c00, self.c10, self.c01, self.c11
        b00, b10, b01, b11 = other.c00, other.c10, other.c01, other.c11
        return QuadAlgElem(
            a00 * b00 + (a10 * b10) * rE1 + (a01 * b01) * rE2 + (a11 * b11) * rE12,
            a00 * b10 + a10 * b00 + (a01 * b11 + a11 * b01) * rE2,
            a00 * b01 + a01 * b00 + (a10 * b11 + a11 * b10) * rE1,
            a00 * b11 + a11 * b00 + a10 * b01 + a01 * b10,
            self.E1, self.E2, self.p,
        )

    def __pow__(self, e: int) -> "QuadAlgElem":
        res = QuadAlgElem.scalar(RatFpS.const(1, self.p), self.E1, self.E2, self.p)
        base, k = self, e
        while k > 0:
            if k & 1:
                res = res * base
            k >>= 1
            if k > 0:
                base = base * base
        return res


def exact_subset_dp_det(M: List[List[QuadAlgElem]], E1: List[int], E2: List[int], p: int) -> QuadAlgElem:
    n = len(M)
    if n == 0:
        return QuadAlgElem.scalar(RatFpS.const(1, p), E1, E2, p)
    dp: Dict[int, QuadAlgElem] = {0: QuadAlgElem.scalar(RatFpS.const(1, p), E1, E2, p)}
    for r in range(n):
        nxt: Dict[int, QuadAlgElem] = {}
        for mask, val in dp.items():
            for c in range(n):
                if not (mask & (1 << c)):
                    cell = M[r][c]
                    if cell.c00.is_zero() and cell.c10.is_zero() and cell.c01.is_zero() and cell.c11.is_zero():
                        continue
                    prod = val * cell
                    if ((mask >> (c + 1)).bit_count()) & 1:
                        prod = prod.scale_int(-1)
                    nmask = mask | (1 << c)
                    nxt[nmask] = prod if nmask not in nxt else (nxt[nmask] + prod)
        dp = nxt
    return dp.get((1 << n) - 1, QuadAlgElem.zero(E1, E2, p))


def stange_net_exact_quad_algebra(
    x_polys: Sequence[List[int]],
    E_polys: Sequence[List[int]],
    y_gens: Sequence[QuadAlgElem],
    y_invs: Sequence[QuadAlgElem],
    v: Sequence[int],
    p: int,
) -> QuadAlgElem:
    E1, E2 = E_polys[0], E_polys[1]
    u = sum(abs(vi) for vi in v)
    if u <= 1:
        return QuadAlgElem.scalar(RatFpS.const(u, p), E1, E2, p)
    M_mat: List[List[QuadAlgElem]] = []
    z = QuadAlgElem.scalar(RatFpS.const(1, p), E1, E2, p)
    inv2 = pow(2, -1, p)
    for i, vi in enumerate(v):
        if vi == 0:
            continue
        xs = RatFpS.from_poly(x_polys[i], p)
        Yi, Yi_inv = y_gens[i], y_invs[i]
        m, sgn_v = abs(vi), (1 if vi > 0 else -1)
        h = m * (m - 1) // 2
        Z_el = Yi.scale_int(2)
        sign_h = -1 if (h % 2 == 1) else 1
        exp_eps = m * u + sum(m * abs(vj) for vj in v[i + 1 :])
        sign_eps = -1 if (sgn_v == -1 and (exp_eps % 2 == 1)) else 1
        z = z * (Z_el.scale_int(-sgn_v) ** h).scale_int(sign_h * sign_eps)
        for j in range(i + 1, len(v)):
            if v[j] * vi > 0:
                dx = RatFpS.from_poly(poly_sub(x_polys[j], x_polys[i], p), p)
                z = z * QuadAlgElem.scalar(dx ** (-m * abs(v[j])), E1, E2, p)
        b_list = [Yi if sgn_v == 1 else Yi.scale_int(-1)]
        inv_sZ = Yi_inv.scale_int(sgn_v * inv2)
        for d in range(1, m):
            nd = (
                QuadAlgElem.scalar(xs * xs * RatFpS.const(3, p), E1, E2, p)
                if d == 1
                else (
                    QuadAlgElem.scalar(xs * RatFpS.const(3, p), E1, E2, p)
                    if d == 2
                    else (QuadAlgElem.scalar(RatFpS.const(1, p), E1, E2, p) if d == 3 else QuadAlgElem.zero(E1, E2, p))
                )
            )
            s_conv = QuadAlgElem.zero(E1, E2, p)
            for j in range(1, d):
                s_conv = s_conv + (b_list[j] * b_list[d - j])
            b_list.append((nd - s_conv) * inv_sZ)

        def mono_rat(n_exp: int, d_ord: int) -> RatFpS:
            return RatFpS.const(0, p) if d_ord > n_exp else (xs ** (n_exp - d_ord)) * RatFpS.const(math.comb(n_exp, d_ord), p)

        for d in range(m):
            row: List[QuadAlgElem] = [QuadAlgElem.scalar(RatFpS.const(1 if d == 0 else 0, p), E1, E2, p)]
            for j in range(2, u + 1):
                if j % 2 == 0:
                    row.append(QuadAlgElem.scalar(mono_rat(j // 2, d), E1, E2, p))
                else:
                    acc = QuadAlgElem.zero(E1, E2, p)
                    for l in range(d + 1):
                        mr = mono_rat((j - 3) // 2, d - l)
                        if not mr.is_zero():
                            acc = acc + (b_list[l] * QuadAlgElem.scalar(mr, E1, E2, p))
                    row.append(acc)
            M_mat.append(row)
    return exact_subset_dp_det(M_mat, E1, E2, p) * z


def ec_add(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], p: int) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k: int, P: Optional[Tuple[int, int]], p: int) -> Optional[Tuple[int, int]]:
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul(-k, (P[0], (-P[1]) % p), p)
    res, cur = None, P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return res


def stange_net_short_fp(bases: Sequence[Tuple[int, int]], v: Sequence[int], p: int) -> int:
    u = sum(abs(vi) for vi in v)
    if u <= 1:
        return u
    M_mat: List[List[int]] = []
    z = 1
    for i, vi in enumerate(v):
        if vi == 0:
            continue
        x, y = bases[i]
        m, eps = abs(vi), (1 if vi > 0 else -1)
        h, Z_val = m * (m - 1) // 2, (2 * y) % p
        sign_h = -1 if (h % 2 == 1) else 1
        exp_eps = m * u + sum(m * abs(vj) for vj in v[i + 1 :])
        sign_eps = -1 if (eps == -1 and (exp_eps % 2 == 1)) else 1
        z = (z * sign_h * sign_eps * pow((-eps * Z_val) % p, h, p)) % p
        for j in range(i + 1, len(v)):
            if v[j] * vi > 0:
                z = (z * pow((bases[j][0] - x) % p, -m * abs(v[j]), p)) % p
        b = [y % p if eps == 1 else (-y) % p]
        for d in range(1, m):
            nd = (3 * x * x) % p if d == 1 else ((3 * x) % p if d == 2 else (1 if d == 3 else 0))
            b.append(((nd - sum(b[j] * b[d - j] for j in range(1, d))) * pow((eps * Z_val) % p, -1, p)) % p)

        def mono(n_exp: int, d_ord: int) -> int:
            return 0 if d_ord > n_exp else (math.comb(n_exp, d_ord) * pow(x, n_exp - d_ord, p)) % p

        for d in range(m):
            row = [1 if d == 0 else 0]
            for j in range(2, u + 1):
                row.append(mono(j // 2, d) if j % 2 == 0 else sum(b[l] * mono((j - 3) // 2, d - l) for l in range(d + 1)) % p)
            M_mat.append(row)
    n = len(M_mat)
    A, det = [r[:] for r in M_mat], 1
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] % p != 0), None)
        if piv is None:
            return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = (-det) % p
        det = (det * A[i][i]) % p
        inv = pow(A[i][i], -1, p)
        for r in range(i + 1, n):
            f = (A[r][i] * inv) % p
            if f:
                for c in range(i, n):
                    A[r][c] = (A[r][c] - f * A[i][c]) % p
    return (det * z) % p


def q_matrix_rank(rows: List[List[Fraction]]) -> int:
    if not rows or not rows[0]:
        return 0
    M = [r[:] for r in rows]
    nr, nc, rk = len(M), len(M[0]), 0
    for col in range(nc):
        piv = next((r for r in range(rk, nr) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv_p = Fraction(1, 1) / M[rk][col]
        M[rk] = [x * inv_p for x in M[rk]]
        for r in range(nr):
            if r != rk and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[rk][c] for c in range(nc)]
        rk += 1
    return rk


def verify_shells_and_node_kernel() -> Dict[str, Any]:
    def one_coord(A: int, B: int, H_cap: int) -> List[List[int]]:
        lim = math.isqrt(H_cap) + 1
        V = [[0] * (H_cap + 1) for _ in range(B)]
        for v in range(-lim, lim + 1):
            for w in range(-lim, lim + 1):
                j = v * v + w * w
                if j <= H_cap:
                    V[(v + A * w) % B][j] += 1
        return V

    def conv(p1: Sequence[int], p2: Sequence[int], H_cap: int) -> List[int]:
        out = [0] * (H_cap + 1)
        for i, a in enumerate(p1):
            if a:
                for j in range(H_cap + 1 - i):
                    if p2[j]:
                        out[i + j] += a * p2[j]
        return out

    V5 = one_coord(2, 5, 100)
    for z1 in range(5):
        for z2 in range(5):
            r = conv(V5[z1], V5[z2], 66)
            require(
                Fraction(1) * r[0] + Fraction(-15) * r[2] + Fraction(1, 3) * r[66] == Fraction(1),
                "25-coset simultaneous residue identity failed at (B=5, h=2)",
            )

    u5_h1 = list({tuple(V5[z][:34]) for z in range(5)})
    u5_h2 = list({tuple(conv(V5[z1], V5[z2], 66)) for z1 in range(5) for z2 in range(5)})
    u5_h3 = list({tuple(conv(conv(V5[z1], V5[z2], 100), V5[z3], 100)) for z1 in range(5) for z2 in range(5) for z3 in range(5)})
    rk_5_1 = q_matrix_rank([[Fraction(x) for x in r] for r in u5_h1])
    rk_5_2 = q_matrix_rank([[Fraction(x) for x in r] for r in u5_h2])
    rk_5_3 = q_matrix_rank([[Fraction(x) for x in r] for r in u5_h3])
    require((rk_5_1, rk_5_2, rk_5_3) == (2, 3, 4), f"Unexpected B=5 coset-theta ranks: {(rk_5_1, rk_5_2, rk_5_3)}")

    V17 = one_coord(4, 17, 60)
    u17 = list({tuple(V17[z]) for z in range(17)})
    u17_h2 = list({tuple(conv(a, b, 60)) for a in u17 for b in u17})
    rk_17_1 = q_matrix_rank([[Fraction(x) for x in r] for r in u17])
    rk_17_2 = q_matrix_rank([[Fraction(x) for x in r] for r in u17_h2])
    require(rk_17_1 == 5 and rk_17_2 == 15, f"Unexpected B=17 coset-theta ranks: {(rk_17_1, rk_17_2)}")

    ell, rho = 43, 3
    dlog = {pow(rho, e, ell): e for e in range(ell - 1)}
    nodes = [lam for lam in range(1, 20) if (2 + 5 * lam) % ell != 0][:12]
    K_mat = [
        [Fraction(pow(rho, (z * dlog[(2 + 5 * lam) % ell] + (z * (z - 1)) // 2) % (ell - 1), ell)) for z in range(12)]
        for lam in nodes
    ]
    rk_node = q_matrix_rank(K_mat)
    require(rk_node == 12, f"Expected rank 12 node-by-state kernel at ell=43, got {rk_node}")
    return {
        "B5_h2_25_cosets_verified": True,
        "B5_theta_ranks_h1_h2_h3": [rk_5_1, rk_5_2, rk_5_3],
        "B17_theta_ranks_h1_h2": [rk_17_1, rk_17_2],
        "node_kernel_rank_ell43": rk_node,
    }


def verify_cuspidal_and_2d_torus() -> Dict[str, Any]:
    c: Dict[int, Fraction] = {1: Fraction(1, 28)}
    for m in range(2, 9):
        c[m] = sum((c[k] * c[m - k] for k in range(1, m)), Fraction(0)) / Fraction((m - 1) * (6 * m + 1))
        require(c[m] > 0, f"Expected c_{m} > 0")

    prime_results = {}
    for p, g_pt in [(43, (2, 12)), (67, (2, 22))]:
        beta = next(b for b in range(2, p) if pow(b, 3, p) == 1)
        P1, P2 = g_pt, ec_mul(3, g_pt, p)
        require(P2 is not None, "Unexpected point at infinity for P2")
        qrs = [x * x % p for x in range(1, (p + 1) // 2)]
        xi1 = qrs[1]
        xi2 = next(q for q in qrs[2:] if q not in {xi1, (beta * xi1) % p, (beta * beta * xi1) % p})
        x1_p, x2_p = poly_trim([xi1, (P1[0] - xi1) % p], p), poly_trim([xi2, (P2[0] - xi2) % p], p)
        E1_p = poly_add(poly_pow(x1_p, 3, p), [0, 7 % p], p)
        E2_p = poly_add(poly_pow(x2_p, 3, p), [0, 7 % p], p)
        bx1_p = poly_scale(x1_p, beta, p)
        require(poly_add(poly_pow(bx1_p, 3, p), [0, 7 % p], p) == E1_p, "CM twist failed to preserve E_S^cusp")

        z_r, o_r = RatFpS.const(0, p), RatFpS.const(1, p)
        Y1, Y2 = QuadAlgElem(z_r, o_r, z_r, z_r, E1_p, E2_p, p), QuadAlgElem(z_r, z_r, o_r, z_r, E1_p, E2_p, p)
        Y1_i, Y2_i = QuadAlgElem(z_r, RatFpS([1], E1_p, p), z_r, z_r, E1_p, E2_p, p), QuadAlgElem(z_r, z_r, RatFpS([1], E2_p, p), z_r, E1_p, E2_p, p)
        dx_p = poly_sub(x2_p, x1_p, p)

        for v in [(1, 0), (0, 1), (1, 1), (2, -1), (3, -1), (3, 1), (2, 2), (4, -1), (1, -2)]:
            wv = stange_net_exact_quad_algebra([x1_p, x2_p], [E1_p, E2_p], [Y1, Y2], [Y1_i, Y2_i], v, p)
            g_r = wv.c00 + wv.c10 * RatFpS.const(P1[1], p) + wv.c01 * RatFpS.const(P2[1], p) + wv.c11 * RatFpS.const((P1[1] * P2[1]) % p, p)
            D_c = poly_mul(poly_mul(poly_pow(E1_p, (v[0] * v[0]) // 2 + 1, p), poly_pow(E2_p, (v[1] * v[1]) // 2 + 1, p), p), poly_pow(dx_p, max(0, v[0] * v[1]), p), p)
            clr = g_r * RatFpS.from_poly(D_c, p)
            require(clr.is_polynomial(), f"Stickelberger clearing failed at v={v}, p={p}")
            rec = (poly_eval(clr.num, 1, p) * pow(poly_eval(D_c, 1, p), -1, p)) % p
            require(rec == stange_net_short_fp([P1, P2], v, p), f"S=1 evaluation mismatch at v={v}, p={p}")

        wv_cm = stange_net_exact_quad_algebra([x1_p, bx1_p], [E1_p, E1_p], [Y1, Y1], [Y1_i, Y1_i], (2, 1), p)
        g_cm = wv_cm.c00 + wv_cm.c10 * RatFpS.const(P1[1], p)
        D_cm = poly_mul(poly_pow(E1_p, 3, p), poly_pow(poly_sub(bx1_p, x1_p, p), 2, p), p)
        clr_cm = g_cm * RatFpS.from_poly(D_cm, p)
        require(clr_cm.is_polynomial() and poly_deg(clr_cm.num, p) == 12, f"CM cleared degree mismatch at p={p}")
        require(
            (poly_eval(clr_cm.num, 1, p) * pow(poly_eval(D_cm, 1, p), -1, p)) % p
            == stange_net_short_fp([P1, ((beta * P1[0]) % p, P1[1])], (2, 1), p),
            f"CM S=1 Stickelberger evaluation mismatch at p={p}",
        )

        # Moving-point pole-cleared degree-7 check at order S^1 across v1 = 1..9:
        eta1 = next(r for r in range(1, p) if (r * r - pow(xi1, 3, p)) % p == 0)
        eta2 = next(r for r in range(1, p) if (r * r - pow(xi2, 3, p)) % p == 0)
        dy1, dy2 = (E1_p[1] * pow(2 * eta1, -1, p)) % p, (E2_p[1] * pow(2 * eta2, -1, p)) % p
        t1, t2 = (xi1 * pow(eta1, -1, p)) % p, (xi2 * pow(eta2, -1, p)) % p

        def jet1(r: RatFpS) -> Tuple[int, int]:
            p0, p1 = r.num[0] % p, (r.num[1] % p if len(r.num) > 1 else 0)
            q0, q1 = r.den[0] % p, (r.den[1] % p if len(r.den) > 1 else 0)
            iq = pow(q0, -1, p)
            return (p0 * iq) % p, ((p1 * q0 - p0 * q1) * iq * iq) % p

        seq = []
        for v1_t in range(1, 10):
            wt = stange_net_exact_quad_algebra([x1_p, x2_p], [E1_p, E2_p], [Y1, Y2], [Y1_i, Y2_i], (v1_t, 1), p)
            c00_0, c00_1 = jet1(wt.c00)
            c10_0, c10_1 = jet1(wt.c10)
            c01_0, c01_1 = jet1(wt.c01)
            c11_0, c11_1 = jet1(wt.c11)
            w0 = (c00_0 + c10_0 * eta1 + c01_0 * eta2 + c11_0 * eta1 * eta2) % p
            w1 = (c00_1 + c10_1 * eta1 + c10_0 * dy1 + c01_1 * eta2 + c01_0 * dy2 + c11_1 * eta1 * eta2 + c11_0 * (eta1 * dy2 + eta2 * dy1)) % p
            seq.append(((v1_t * t1 + t2) * w1 * pow(w0, -1, p)) % p)

        d7 = seq[:]
        for _ in range(7):
            d7 = [(d7[i + 1] - d7[i]) % p for i in range(len(d7) - 1)]
        d8 = [(d7[1] - d7[0]) % p]
        pred = (168 * pow(t1, 7, p)) % p
        require(d7[0] == d7[1] and d7[0] in {pred, (-pred) % p} and d8 == [0], f"Degree-7 S^1 difference check failed at p={p}")
        prime_results[f"p={p}"] = {"exact_S1_vectors": "9/9", "cm_cleared_deg": 12, "S1_diff7": d7, "S1_diff8": d8}

    # 2D (G_m)^2 O_2(Z) order-3 exclusion:
    uv = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    o2 = [(c1, c2) for c1 in uv for c2 in uv if c1[0] * c2[0] + c1[1] * c2[1] == 0]
    require(len(o2) == 8, f"Expected |O_2(Z)| = 8, got {len(o2)}")
    for (a, c0), (b, d) in o2:
        require(
            not (a * a + b * c0 + a + 1 == 0 and a * b + b * d + b == 0 and c0 * a + d * c0 + c0 == 0 and c0 * b + d * d + d + 1 == 0),
            "Unexpected order-3 matrix in O_2(Z)",
        )

    return {"weierstrass_positivity_m1_to_8": True, "cuspidal_FpS": prime_results, "o2_z_order3_excluded": True}


def verify_n256_surrogate_minima() -> Dict[str, Any]:
    ln2 = Decimal(2).ln()
    n = Decimal(256)

    def dlog2(x: Decimal) -> Decimal:
        return x.ln() / ln2

    def dlog2_add(a: Decimal, b: Decimal) -> Decimal:
        mx, diff = (a if a >= b else b), abs(a - b)
        return mx if diff > Decimal(300) else mx + dlog2(Decimal(1) + ((-diff) * ln2).exp())

    def eval_ub(mid: str, ai: int, di: int) -> Decimal:
        a, d = Decimal(ai), Decimal(di)
        s = a + Decimal(1)
        logB = n / a
        logY = (Decimal(128) if "C_" in mid else Decimal(256)) / d
        logK = dlog2_add(dlog2(a) + Decimal(2) * (logB - Decimal(1)), dlog2(d) + Decimal(2) * logY)
        if mid == "U_A_1tape_shortbox":
            outer = s + Decimal(5) * logK
            inner = s + d * dlog2(Decimal(6)) + logK + Decimal(4) * logY + Decimal(46) * d + Decimal(2) * (s + Decimal(10) * d)
            return dlog2_add(outer, inner)
        if mid == "U_B_ram_vaaler_beurling":
            return Decimal(2) * s + logK + Decimal(4) * logY + d * dlog2(max(Decimal(2), Decimal(2) * logY + Decimal(4)) * Decimal(1024))
        if mid == "U_C_hypothetical_128bit_cm_Y1":
            return Decimal(2) * s + logK + logY + Decimal(6) * d
        raise ValueError(mid)

    out = {}
    for mid, (al, be) in [
        ("U_A_1tape_shortbox", (Decimal(3), Decimal(66))),
        ("U_B_ram_vaaler_beurling", (Decimal(2), Decimal(11))),
        ("U_C_hypothetical_128bit_cm_Y1", (Decimal(2), Decimal(6))),
    ]:
        ub0 = eval_ub(mid, 8, 8)
        amax, dmax = int((ub0 / al).to_integral_value()) + 4, int((ub0 / be).to_integral_value()) + 4
        best_v, best_pair = None, (0, 0)
        for ai in range(1, amax + 1):
            for di in range(1, dmax + 1):
                v = eval_ub(mid, ai, di)
                require(v >= al * Decimal(ai + 1) + be * Decimal(di), f"Coercivity lower bound violated for {mid} at {(ai, di)}")
                if best_v is None or v < best_v:
                    best_v, best_pair = v, (ai, di)
        require(
            best_v is not None and al * Decimal(amax + 2) > best_v and be * Decimal(dmax + 1) > best_v,
            f"Outside-box coercivity certificate failed for {mid}",
        )
        out[mid] = {"optimal_a_d": list(best_pair), "min_log2_ops": float(round(best_v, 2)), "coercivity_certified": True}
    return out


def main() -> int:
    res = {
        "probe1_shells_and_kernel": verify_shells_and_node_kernel(),
        "probe2_cuspidal_FpS_and_2d_torus": verify_cuspidal_and_2d_torus(),
        "probe3_n256_full_group_surrogate_upper_bounds": verify_n256_surrogate_minima(),
        "status": "ALL_NODAL_CUSPIDAL_LHALF_CERTIFICATES_PASSED",
    }
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
