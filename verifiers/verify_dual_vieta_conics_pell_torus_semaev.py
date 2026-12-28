#!/usr/bin/env python3
"""Independent stdlib-only verifier for:
Surpassing the 1/2 Single-Conic Small-Root Ceiling on Rationalized Elliptic Transitions:
Dual-Vieta Cubics (11/16), GLV-Invariant Pell-Torus Bijections, Chasles-Steiner Tangent
Pencils, and Semaev 7/60 Phase Transitions.

All checks execute directly on live 256-bit secp256k1 (y^2 = x^3 + 7 mod p) with
python3 -O (zero assert statements, explicit RuntimeError checks) and zero external packages.
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

P = (1 << 256) - (1 << 32) - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
# GLV order-3 endomorphism beta^3 == 1 mod P, lam^3 == 1 mod N, phi(x, y) = (beta*x, y) = [lam](x, y)
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
M127 = (1 << 127) - 1
P_ALT = (1 << 255) - 19
SMOOTH_TORUS = 117154192
GLV_V1 = (0x3086D221A7D46BCDE86C90E49284EB15, -0xE4437ED6010E88286F547FA90ABFE4C3)
GLV_V2 = (0x114CA50F7A8E2F3F657C1108D9D44CFD8, 0x3086D221A7D46BCDE86C90E49284EB15)


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def inv(a: int, m: int = P) -> int:
    a %= m
    if a == 0:
        raise RuntimeError("Unexpected modular inversion of zero")
    return pow(a, -1, m)


def cmod(a: int, m: int = P) -> int:
    a %= m
    return a - m if a > (m >> 1) else a


def ec_add(pt1: Optional[Tuple[int, int]], pt2: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * inv(2 * y1)) % P
    else:
        lam = ((y2 - y1) * inv(x2 - x1)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(pt: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_mul(k: int, pt: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
    k %= N
    res: Optional[Tuple[int, int]] = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def ec_phi(pt: Tuple[int, int]) -> Tuple[int, int]:
    return ((BETA * pt[0]) % P, pt[1])


def on_curve(pt: Tuple[int, int]) -> bool:
    return (pt[1] * pt[1] - (pow(pt[0], 3, P) + 7)) % P == 0


def sqrt_mod_p(a: int) -> Optional[int]:
    a %= P
    if a == 0:
        return 0
    r = pow(a, (P + 1) >> 2, P)
    return r if (r * r - a) % P == 0 else None


def find_point_from_x(x_start: int) -> Tuple[int, int]:
    x = x_start % P
    while True:
        rhs = (pow(x, 3, P) + 7) % P
        y = sqrt_mod_p(rhs)
        if y is not None and y != 0:
            return (x, y)
        x = (x + 1) % P


def lg2d(v: int, mod: int = P) -> Tuple[int, int]:
    """Exact 2D Lagrange-Gauss shortest vector in {(r, s) : r == v*s mod mod}."""
    u0, u1 = mod, 0
    w0, w1 = v % mod, 1
    if u0 * u0 + u1 * u1 < w0 * w0 + w1 * w1:
        u0, u1, w0, w1 = w0, w1, u0, u1
    while True:
        wn2 = w0 * w0 + w1 * w1
        if wn2 == 0:
            break
        dot = u0 * w0 + u1 * w1
        q = (2 * dot + wn2) // (2 * wn2) if dot >= 0 else -((2 * (-dot) + wn2) // (2 * wn2))
        r0, r1 = u0 - q * w0, u1 - q * w1
        if r0 * r0 + r1 * r1 >= wn2:
            return (w0, w1)
        u0, u1 = w0, w1
        w0, w1 = r0, r1
    return (w0, w1)


def exact_lll(basis_in: Sequence[Sequence[int]], delta_num: int = 99, delta_den: int = 100) -> List[List[int]]:
    """Fast pure-stdlib high-precision lazy-MGS LLL with exact integer multi-pass size reduction.
    Uses 256-bit fixed-point scaled integers for Gram-Schmidt orthogonalization (immune to IEEE-754
    overflow on 1000+-bit entries and avoiding O(exp(n)) Fraction denominator blowup)."""
    B = [list(row) for row in basis_in]
    n = len(B)
    m = len(B[0])
    # Dynamic fixed-point precision S = 2^PBITS (scaled integer arithmetic for GS)
    PBITS = 256
    SCALE = 1 << PBITS

    def dot_int(u: List[int], v: List[int]) -> int:
        return sum(a * b for a, b in zip(u, v))

    def round_div(num: int, den: int) -> int:
        if den == 0:
            return 0
        if (num >= 0) == (den > 0):
            return (2 * abs(num) + abs(den)) // (2 * abs(den))
        return -((2 * abs(num) + abs(den)) // (2 * abs(den)))

    # Store Bstar[i][t] = Bstar_real * SCALE and Bnorm[i] = sum(Bstar[i][t]^2) (scaled by SCALE^2).
    # Then mu_scaled = round_div(dot(v, Bstar[j]) << PBITS, Bnorm[j]) = mu_real * SCALE.
    Bstar: List[List[int]] = [[0] * m for _ in range(n)]
    Bnorm: List[int] = [0] * n
    mu: List[List[int]] = [[0] * n for _ in range(n)]  # scaled by SCALE

    def compute_gs_row(i: int) -> None:
        v = [x << PBITS for x in B[i]]
        for j in range(i):
            bn = Bnorm[j]
            if bn == 0:
                mu[i][j] = 0
                continue
            # Use v (already scaled by SCALE) for Modified Gram-Schmidt!
            # dot(v, Bstar[j]) is scaled by SCALE^2; dividing by bn (= ||Bstar[j]||^2 * SCALE^2) gives mu_real!
            # So mu_scaled = round_div(dot(v, Bstar[j]) << PBITS, bn)
            c = round_div(dot_int(v, Bstar[j]) << PBITS, bn)
            mu[i][j] = c
            if c != 0:
                bsj = Bstar[j]
                for t in range(m):
                    v[t] -= (c * bsj[t]) >> PBITS
        # Second MGS re-orthogonalization pass to kill cancellation drift
        for j in range(i):
            bn = Bnorm[j]
            if bn == 0:
                continue
            dc = round_div(dot_int(v, Bstar[j]) << PBITS, bn)
            if dc != 0:
                mu[i][j] += dc
                bsj = Bstar[j]
                for t in range(m):
                    v[t] -= (dc * bsj[t]) >> PBITS
        Bstar[i] = v
        Bnorm[i] = dot_int(v, v)

    compute_gs_row(0)
    max_gs = 0
    k = 1
    while k < n:
        if k > max_gs:
            compute_gs_row(k)
            max_gs = k
        # Multi-pass exact integer size reduction of B[k]
        for _pass in range(6):
            changed = False
            for j in range(k - 1, -1, -1):
                c = mu[k][j]
                if abs(c) > (SCALE >> 1):
                    q = round_div(c, SCALE)
                    if q != 0:
                        changed = True
                        bk = B[k]
                        bj = B[j]
                        for t in range(m):
                            bk[t] -= q * bj[t]
                        for l in range(j):
                            mu[k][l] -= q * mu[j][l]
                        mu[k][j] -= q << PBITS
            if not changed:
                break
            compute_gs_row(k)
        # Lovasz check: Bnorm[k] < (delta - mu[k][k-1]^2) * Bnorm[k-1]
        # Scaled by delta_den * SCALE^2:
        # delta_den * SCALE^2 * Bnorm[k] < (delta_num * SCALE^2 - delta_den * mu[k][k-1]^2) * Bnorm[k-1]
        m_prev = mu[k][k - 1]
        lhs = (delta_den * Bnorm[k]) << (2 * PBITS)
        rhs = (delta_num * (SCALE * SCALE) - delta_den * m_prev * m_prev) * Bnorm[k - 1]
        if lhs < rhs:
            B[k], B[k - 1] = B[k - 1], B[k]
            compute_gs_row(k - 1)
            compute_gs_row(k)
            max_gs = k
            k = max(k - 1, 1)
        else:
            k += 1
    B.sort(key=lambda r: dot_int(r, r))
    return B


def mat_rank_mod(rows: List[List[int]], mod: int) -> int:
    if not rows:
        return 0
    A = [[x % mod for x in r] for r in rows]
    nr = len(A)
    nc = len(A[0])
    rk = 0
    for c in range(nc):
        piv = -1
        for r in range(rk, nr):
            if A[r][c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv_p = inv(A[rk][c], mod)
        row_rk = A[rk]
        for j in range(c, nc):
            row_rk[j] = (row_rk[j] * inv_p) % mod
        for r in range(rk + 1, nr):
            f = A[r][c]
            if f != 0:
                row_r = A[r]
                for j in range(c, nc):
                    row_r[j] = (row_r[j] - f * row_rk[j]) % mod
        rk += 1
    return rk


def right_nullspace_mod(rows: List[List[int]], mod: int) -> List[List[int]]:
    A = [[x % mod for x in r] for r in rows]
    nr = len(A)
    nc = len(A[0])
    piv_cols: List[int] = []
    rk = 0
    for c in range(nc):
        piv = -1
        for r in range(rk, nr):
            if A[r][c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv_p = inv(A[rk][c], mod)
        for j in range(c, nc):
            A[rk][j] = (A[rk][j] * inv_p) % mod
        for r in range(nr):
            if r != rk and A[r][c] != 0:
                f = A[r][c]
                for j in range(c, nc):
                    A[r][j] = (A[r][j] - f * A[rk][j]) % mod
        piv_cols.append(c)
        rk += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(nc) if c not in piv_set]
    basis: List[List[int]] = []
    for fc in free_cols:
        vec = [0] * nc
        vec[fc] = 1
        for idx, pc in enumerate(piv_cols):
            vec[pc] = (-A[idx][fc]) % mod
        basis.append(vec)
    return basis


def f_sym_val(S: int, Pp: int, vS: int, mod: int = P) -> int:
    return (-28 * vS * Pp * Pp - 28 * vS * vS * S * Pp + S * S - 4 * Pp - 2 * vS * S + vS * vS) % mod


def f_hom_val(A: int, B: int, W: int, vS: int, mod: int = P) -> int:
    return (A * A - 28 * vS * vS * A * B - 28 * vS * B * B - 2 * vS * A * W - 4 * B * W + vS * vS * W * W) % mod


def h_vieta_val(v0: int, Sig: int, vS: int, mod: int = P) -> int:
    return (-28 * vS * v0 * v0 * Sig - 28 * vS * vS * v0 * Sig - 28 * vS * vS * v0 * v0 + Sig - 2 * v0 - 2 * vS) % mod


def h_prod_val(v0: int, Pi: int, vS: int, mod: int = P) -> int:
    return (-28 * vS * v0 * v0 * Pi - 28 * vS * vS * v0 * Pi - v0 * v0 + Pi + 2 * vS * v0 - vS * vS) % mod


def f_dbl_val(u: int, w: int, mod: int = P) -> int:
    return (w - 4 * u - 56 * pow(u, 3, mod) * w - 28 * pow(u, 4, mod)) % mod


def suite_a_symmetric_conic_and_pell_torus() -> Dict[str, object]:
    """Suite A: Curve/CM/Torus invariants, F_sym, F_hom rational-pair splitting,
    GLV-invariant Pell-torus bijection, and live 256-bit 15D F_sym LLL recovery."""
    # 1. Exact curve, Crandall, Eisenstein-CM, and smooth-torus invariants
    check(P % 4 == 3 and P % 3 == 1 and P % 7 == 1, "Crandall residue classes")
    check((P + 1) % 16 == 0 and (P + 1) % 32 == 16, "v_2(P+1) = 4")
    check(SMOOTH_TORUS == 16 * 7322137 and (P + 1) % SMOOTH_TORUS == 0, "Smooth torus order 16*7322137")
    check(on_curve(G) and ec_mul(N, G) is None, "G on curve of order N")
    check(pow(BETA, 3, P) == 1 and BETA != 1, "BETA cube root mod P")
    check(pow(LAM, 3, N) == 1 and LAM != 1, "LAM cube root mod N")
    check(ec_phi(G) == ec_mul(LAM, G), "phi(G) = [lam]G")

    a = GLV_V1[0]
    b = abs(GLV_V1[1])
    t_frob = P + 1 - N
    check(a * a + a * b + b * b == N, "N = a^2 + a*b + b^2")
    check((a + 1) * (a + 1) + (a + 1) * b + b * b == P, "P = (a+1)^2 + (a+1)*b + b^2")
    check(2 * (a + 1) + b == t_frob, "trace = 2*(a+1) + b")
    check(4 * P == t_frob * t_frob + 3 * b * b, "Cornacchia 4P = t^2 + 3b^2")
    check(math.gcd(N, P + 1) == 1 and math.gcd(N, SMOOTH_TORUS) == 1, "gcd(N, P+1) = 1")

    # 2. F_sym and GLV-invariant Pell-torus bijection across 50 live 256-bit triples
    gamma7 = sqrt_mod_p(-7)
    check(gamma7 is not None and (gamma7 * gamma7 + 7) % P == 0, "sqrt(-7) exists mod P")
    if gamma7 is None:
        raise RuntimeError("sqrt(-7) missing")
    glv_invariant_ok = 0
    for idx in range(1, 51):
        R0 = ec_mul(10007 * idx + 19, G)
        RS = ec_mul(31337 * idx + 41, G)
        check(R0 is not None and RS is not None, "valid points")
        if R0 is None or RS is None:
            raise RuntimeError("point at infinity")
        R1 = ec_add(R0, RS) if (idx % 2 == 0) else ec_add(R0, ec_neg(RS))
        check(R1 is not None, "valid sum/diff")
        if R1 is None:
            raise RuntimeError("sum/diff at infinity")
        v0, v1, vS = inv(R0[0]), inv(R1[0]), inv(RS[0])
        S = (v0 + v1) % P
        Pp = (v0 * v1) % P
        check(f_sym_val(S, Pp, vS) == 0, f"F_sym vanishes at idx={idx}")
        # Completion of square
        lhs_sq = pow((S - vS - 14 * vS * vS * Pp) % P, 2, P)
        rhs_sq = (4 * (7 * pow(vS, 3, P) + 1) * Pp * (7 * vS * Pp + 1)) % P
        check(lhs_sq == rhs_sq, f"Completion of square at idx={idx}")
        # Pell-torus bijection
        uC = (14 * vS * Pp + 1) % P
        wC = (gamma7 * (S - vS - 14 * vS * vS * Pp) * inv(RS[1] * vS)) % P
        check((uC * uC + wC * wC) % P == 1, f"Pell torus circle at idx={idx}")
        # Round-trip recovery of (S, P) from (uC, wC)
        Pp_rec = ((uC - 1) * inv(14 * vS)) % P
        S_rec = (vS + 14 * vS * vS * Pp_rec + wC * RS[1] * vS * inv(gamma7)) % P
        check(Pp_rec == Pp and S_rec == S, f"Pell torus round-trip at idx={idx}")
        # Strict GLV phi-orbit invariance
        pR0, pR1, pRS = ec_phi(R0), ec_phi(R1), ec_phi(RS)
        pv0, pv1, pvS = inv(pR0[0]), inv(pR1[0]), inv(pRS[0])
        pS, pP = (pv0 + pv1) % P, (pv0 * pv1) % P
        puC = (14 * pvS * pP + 1) % P
        pwC = (gamma7 * (pS - pvS - 14 * pvS * pvS * pP) * inv(pRS[1] * pvS)) % P
        check(puC == uC and pwC == wC, f"GLV invariance failed at idx={idx}")
        glv_invariant_ok += 1

    # 3. Rational-pair F_hom square-discriminant splitting
    # Pick genuine 256-bit point R0 with small rational inverse abscissa v0 = r0/s0 mod P, and similarly R1
    r0, s0 = 137, 29
    r1, s1 = 419, 53
    # Find points with small rational inverse abscissas by searching small numerators
    def find_rational_inv_point(r_start: int, s_val: int) -> Tuple[int, int, Tuple[int, int]]:
        r = r_start
        while True:
            if math.gcd(r, s_val) == 1:
                x = (s_val * inv(r)) % P
                y = sqrt_mod_p((pow(x, 3, P) + 7) % P)
                if y is not None and y != 0:
                    return (r, s_val, (x, y))
            r += 1

    r0, s0, RP0 = find_rational_inv_point(137, 29)
    r1, s1, RP1 = find_rational_inv_point(419, 53)
    RPS = ec_add(RP1, ec_neg(RP0))
    check(RPS is not None, "rational pair diff point")
    if RPS is None:
        raise RuntimeError("RPS at infinity")
    vS_rat = inv(RPS[0])
    A_hom = r0 * s1 + r1 * s0
    B_hom = r0 * r1
    W_hom = s0 * s1
    check(f_hom_val(A_hom, B_hom, W_hom, vS_rat) == 0, "F_hom vanishes on rational pair")
    disc = A_hom * A_hom - 4 * B_hom * W_hom
    delta_disc = math.isqrt(disc)
    check(delta_disc * delta_disc == disc, "Exact integer square discriminant")
    # Reconstruct unordered fractions {r0/s0, r1/s1}
    f_plus = Fraction(A_hom + delta_disc, 2 * W_hom)
    f_minus = Fraction(A_hom - delta_disc, 2 * W_hom)
    check({f_plus, f_minus} == {Fraction(r0, s0), Fraction(r1, s1)}, "Rational pair exact split")

    # 4. Live 256-bit 15D (m=2) F_sym exact-integer LLL recovery + negative control
    # Plant small-offset point triple: R0, RS, R1 = R0 + RS; shift S = S_hi + dS, P = P_hi + dP with |dS|, |dP| < 2^40 (80 bits < 7/20 * 256 = 89.6b)
    R0_l = ec_mul(0x123456789ABCDEF, G)
    RS_l = ec_mul(0xFEDCBA987654321, G)
    check(R0_l is not None and RS_l is not None, "15D live points")
    if R0_l is None or RS_l is None:
        raise RuntimeError("15D point at infinity")
    R1_l = ec_add(R0_l, RS_l)
    check(R1_l is not None, "15D sum point")
    if R1_l is None:
        raise RuntimeError("15D sum at infinity")
    v0_l, v1_l, vS_l = inv(R0_l[0]), inv(R1_l[0]), inv(RS_l[0])
    S_true = (v0_l + v1_l) % P
    P_true = (v0_l * v1_l) % P
    bits_each = 40
    Xb = 1 << bits_each
    dS_true = (S_true & (Xb - 1)) - (Xb >> 1)
    dP_true = (P_true & (Xb - 1)) - (Xb >> 1)
    S_hi = (S_true - dS_true) % P
    P_hi = (P_true - dP_true) % P

    def run_15d_fsym(vS_use: int) -> Tuple[int, bool]:
        # Shifted conic F(S_hi + x, P_hi + y; vS_use) monic in x^2 (coeff of x^2 is 1!)
        c00 = f_sym_val(S_hi, P_hi, vS_use)
        c10 = (2 * S_hi - 2 * vS_use - 28 * vS_use * vS_use * P_hi) % P
        c01 = (-4 - 28 * vS_use * vS_use * S_hi - 56 * vS_use * P_hi) % P
        c20 = 1
        c11 = (-28 * vS_use * vS_use) % P
        c02 = (-28 * vS_use) % P
        f_p = {(0, 0): c00, (1, 0): c10, (0, 1): c01, (2, 0): c20, (1, 1): c11, (0, 2): c02}

        def mul_p(A_p: Dict[Tuple[int, int], int], B_p: Dict[Tuple[int, int], int]) -> Dict[Tuple[int, int], int]:
            R: Dict[Tuple[int, int], int] = {}
            for (i1, j1), v1 in A_p.items():
                for (i2, j2), v2 in B_p.items():
                    R[(i1 + i2, j1 + j2)] = R.get((i1 + i2, j1 + j2), 0) + v1 * v2
            return R

        f2_p = mul_p(f_p, f_p)
        monoms = [(i, j) for d in range(5) for i in range(d + 1) for j in [d - i]]
        polys: List[Dict[Tuple[int, int], int]] = []
        for i, j in monoms:
            k_pow = min(2, i // 2)
            if k_pow == 0:
                polys.append({(i, j): P * P})
            elif k_pow == 1:
                polys.append({(i - 2 + a, j + b): P * c for (a, b), c in f_p.items()})
            else:
                polys.append({(i - 4 + a, j + b): c for (a, b), c in f2_p.items()})
        scales = [Xb ** (i + j) for (i, j) in monoms]
        basis = [[rp.get(mk, 0) * scales[col] for col, mk in enumerate(monoms)] for rp in polys]
        red = exact_lll(basis)
        # Truly blind extraction: use ONLY the 14 shortest norm-sorted LLL vectors (never reading the secret root!)
        blind_polys = [[row[col] // scales[col] for col in range(15)] for row in red[:14]]
        blind = False
        ns = right_nullspace_mod(blind_polys, M127)
        if len(ns) == 1 and ns[0][0] % M127 != 0:
            v = ns[0]
            inv0 = inv(v[0], M127)
            # monoms[1]=(0,1)=y, monoms[2]=(1,0)=x
            rec_y = cmod((v[1] * inv0) % M127, M127)
            rec_x = cmod((v[2] * inv0) % M127, M127)
            blind = (rec_x == dS_true and rec_y == dP_true)
        # Separate post-hoc audit counting exact Z-vanishing rows at the planted root
        zeros = 0
        for row in red:
            unsc = [row[col] // scales[col] for col in range(15)]
            val = sum(unsc[col] * (dS_true ** i) * (dP_true ** j) for col, (i, j) in enumerate(monoms))
            if val == 0 and any(u != 0 for u in unsc):
                zeros += 1
        return (zeros, blind)

    pos_z15, pos_blind15 = run_15d_fsym(vS_l)
    neg_z15, neg_blind15 = run_15d_fsym((vS_l + 1) % P)
    check(pos_z15 == 14 and pos_blind15, f"15D F_sym live LLL failed: zeros={pos_z15}, blind={pos_blind15}")
    check(neg_z15 == 0 and not neg_blind15, f"15D F_sym negative control failed: zeros={neg_z15}")

    return {
        "glv_pell_torus_invariance_trials": glv_invariant_ok,
        "rational_pair_fhom_split_exact": True,
        "f_sym_15d_live_bits": 2 * bits_each,
        "f_sym_15d_exact_z_zeros": pos_z15,
        "f_sym_15d_blind_recovered": pos_blind15,
        "f_sym_15d_neg_control_zeros": neg_z15,
    }


def suite_b_twisted_cubic_dual_vieta_and_staircase() -> Dict[str, object]:
    """Suite B: Twisted Cubic RNC_3 (9/14), Joint Dual-Vieta H_vieta + H_prod (11/16),
    and Non-Rectangular Staircase Young Diagrams breaking the 1/2 ceiling on live 256-bit secp256k1."""
    # 1. Verify H_vieta, H_prod, Twisted Cubic det(M(v_S)) CM invariance, and {g_0, g_1, g_2}
    cm_det_ok = 0
    for idx in range(1, 31):
        R0 = ec_mul(9973 * idx + 11, G)
        RS = ec_mul(20011 * idx + 29, G)
        if R0 is None or RS is None:
            raise RuntimeError("point at infinity")
        Rm = ec_add(R0, ec_neg(RS))
        Rp = ec_add(R0, RS)
        if Rm is None or Rp is None:
            raise RuntimeError("sum/diff at infinity")
        v0, vm, vp, vS = inv(R0[0]), inv(Rm[0]), inv(Rp[0]), inv(RS[0])
        Sig = (vm + vp) % P
        Pi = (vm * vp) % P
        check(h_vieta_val(v0, Sig, vS) == 0, f"H_vieta failed at idx={idx}")
        check(h_prod_val(v0, Pi, vS) == 0, f"H_prod failed at idx={idx}")
        # Twisted Cubic 3x3 matrix M(v_S) mapping (1, v0, v0^2) -> (D, N_S, N_P)
        # D(v0) = 1 - 28 vS^2 v0 - 28 vS v0^2
        # N_S(v0) = 2 vS + 2 v0 + 28 vS^2 v0^2   (since D*Sig = N_S)
        # N_P(v0) = vS^2 - 2 vS v0 + v0^2        (since D*Pi = N_P)
        D_v = (1 - 28 * vS * vS * v0 - 28 * vS * v0 * v0) % P
        NS_v = (2 * vS + 2 * v0 + 28 * vS * vS * v0 * v0) % P
        NP_v = (vS * vS - 2 * vS * v0 + v0 * v0) % P
        check((D_v * Sig - NS_v) % P == 0 and (D_v * Pi - NP_v) % P == 0, "Vieta rational check")
        det_M = (-2 * (392 * pow(vS, 6, P) - 140 * pow(vS, 3, P) - 1)) % P
        pvS = inv(ec_phi(RS)[0])
        det_M_phi = (-2 * (392 * pow(pvS, 6, P) - 140 * pow(pvS, 3, P) - 1)) % P
        check(det_M == det_M_phi, "det(M(v_S)) CM invariant")
        # Invert M(v_S) explicitly to verify Twisted Cubic Groebner basis {g0, g1, g2}
        # Rows of M: [1, -28 vS^2, -28 vS], [2 vS, 2, 28 vS^2], [vS^2, -2 vS, 1]
        M = [
            [1, (-28 * vS * vS) % P, (-28 * vS) % P],
            [(2 * vS) % P, 2, (28 * vS * vS) % P],
            [(vS * vS) % P, (-2 * vS) % P, 1],
        ]
        # Exact 3x3 determinant check
        det_direct = (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        ) % P
        check(det_direct == det_M, "det(M) formula match")
        # Invert M mod P via adjugate
        inv_det = inv(det_direct)
        Minv = [[0] * 3 for _ in range(3)]
        for r in range(3):
            for c in range(3):
                rs = [i for i in range(3) if i != c]
                cs = [j for j in range(3) if j != r]
                cof = (M[rs[0]][cs[0]] * M[rs[1]][cs[1]] - M[rs[0]][cs[1]] * M[rs[1]][cs[0]]) % P
                if (r + c) % 2 == 1:
                    cof = (-cof) % P
                Minv[r][c] = (cof * inv_det) % P
        # Projective Twisted Cubic ratios (L0 : L1 : L2) = (1 : v0 : v0^2) where L = Minv * [1, Sig, Pi]^T
        u_vec = [1, Sig, Pi]
        L0 = sum(Minv[0][j] * u_vec[j] for j in range(3)) % P
        L1 = sum(Minv[1][j] * u_vec[j] for j in range(3)) % P
        L2 = sum(Minv[2][j] * u_vec[j] for j in range(3)) % P
        check((v0 * L0 - L1) % P == 0 and (v0 * L1 - L2) % P == 0, "Twisted cubic ratio equations")
        # Also g1 = F_sym(Sig, Pi; v_{2S}) == 0 mod P
        R2S = ec_add(RS, RS)
        if R2S is None:
            raise RuntimeError("2S at infinity")
        check(f_sym_val(Sig, Pi, inv(R2S[0])) == 0, "g1 = F_sym(Sig, Pi; v_{2S}) vanishes")
        cm_det_ok += 1

    # 2. Live 256-bit 18D Bi-Degree Twisted Cubic M_bi(2,2,2) LLL blind recovery (240 bits = 80+80+80!)
    # Note: 3 * 80 = 240 bits; codim-2 normalized = 240 / 512 = 0.46875 (at 18D, exact theory is 21/42 = 1/2 = 256b)
    R0 = ec_mul(0x3141592653589793, G)
    RS = G
    if R0 is None:
        raise RuntimeError("R0 at infinity")
    Rm, Rp = ec_add(R0, ec_neg(RS)), ec_add(R0, RS)
    if Rm is None or Rp is None:
        raise RuntimeError("Rm/Rp at infinity")
    v0, vm, vp, vS = inv(R0[0]), inv(Rm[0]), inv(Rp[0]), inv(RS[0])
    Sig, Pi = (vm + vp) % P, (vm * vp) % P
    R2S = ec_add(RS, RS)
    if R2S is None:
        raise RuntimeError("R2S at infinity")
    v2S = inv(R2S[0])

    # Build exact monic {g0 (LM v0*Sig), g2 (LM v0*Pi), g1 (LM Sig^2)} from (v0*L0 - L1) and (v0*L1 - L2)
    M = [
        [1, (-28 * vS * vS) % P, (-28 * vS) % P],
        [(2 * vS) % P, 2, (28 * vS * vS) % P],
        [(vS * vS) % P, (-2 * vS) % P, 1],
    ]
    det_direct = (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    ) % P
    inv_det = inv(det_direct)
    Minv = [[0] * 3 for _ in range(3)]
    for r in range(3):
        for c in range(3):
            rs = [i for i in range(3) if i != c]
            cs = [j for j in range(3) if j != r]
            cof = (M[rs[0]][cs[0]] * M[rs[1]][cs[1]] - M[rs[0]][cs[1]] * M[rs[1]][cs[0]]) % P
            if (r + c) % 2 == 1:
                cof = (-cof) % P
            Minv[r][c] = (cof * inv_det) % P
    # Two linear-in-v0 equations:
    # eqA: (Minv[0][1]*Sig + Minv[0][2]*Pi + Minv[0][0])*v0 - (Minv[1][0] + Minv[1][1]*Sig + Minv[1][2]*Pi) = 0
    # eqB: (Minv[1][1]*Sig + Minv[1][2]*Pi + Minv[1][0])*v0 - (Minv[2][0] + Minv[2][1]*Sig + Minv[2][2]*Pi) = 0
    # Eliminate v0*Pi from eqA, eqB to get g0 (LM v0*Sig) and eliminate v0*Sig to get g2 (LM v0*Pi)!
    A1, A2 = Minv[0][1], Minv[0][2]
    B1, B2 = Minv[1][1], Minv[1][2]
    det2 = (A1 * B2 - A2 * B1) % P
    inv_d2 = inv(det2)
    # g0 = (B2*eqA - A2*eqB)/det2 = v0*Sig + c_v*v0 + c_S*Sig + c_P*Pi + c_0
    # g2 = (-B1*eqA + A1*eqB)/det2 = v0*Pi + d_v*v0 + d_S*Sig + d_P*Pi + d_0
    def lin_comb_eq(al: int, be: int) -> Dict[Tuple[int, int, int], int]:
        # monomial key (c, a, b) = v0^c * Sig^a * Pi^b
        return {
            (1, 1, 0): (al * Minv[0][1] + be * Minv[1][1]) % P,
            (1, 0, 1): (al * Minv[0][2] + be * Minv[1][2]) % P,
            (1, 0, 0): (al * Minv[0][0] + be * Minv[1][0]) % P,
            (0, 1, 0): (-(al * Minv[1][1] + be * Minv[2][1])) % P,
            (0, 0, 1): (-(al * Minv[1][2] + be * Minv[2][2])) % P,
            (0, 0, 0): (-(al * Minv[1][0] + be * Minv[2][0])) % P,
        }

    g0 = lin_comb_eq((B2 * inv_d2) % P, (-A2 * inv_d2) % P)
    g2 = lin_comb_eq((-B1 * inv_d2) % P, (A1 * inv_d2) % P)
    check(g0[(1, 1, 0)] == 1 and g0[(1, 0, 1)] == 0, "g0 LM v0*Sig")
    check(g2[(1, 0, 1)] == 1 and g2[(1, 1, 0)] == 0, "g2 LM v0*Pi")
    g1 = {
        (0, 2, 0): 1,
        (0, 1, 1): (-28 * v2S * v2S) % P,
        (0, 0, 2): (-28 * v2S) % P,
        (0, 1, 0): (-2 * v2S) % P,
        (0, 0, 1): (-4) % P,
        (0, 0, 0): (v2S * v2S) % P,
    }

    def eval3(poly: Dict[Tuple[int, int, int], int], x: int, y: int, z: int, mod: Optional[int] = None) -> int:
        s = 0
        for (c, a, b), coef in poly.items():
            if coef:
                term = coef * (x ** c) * (y ** a) * (z ** b)
                s = (s + term) % mod if mod else (s + term)
        return s

    check(eval3(g0, v0, Sig, Pi, P) == 0 and eval3(g1, v0, Sig, Pi, P) == 0 and eval3(g2, v0, Sig, Pi, P) == 0,
          "Twisted cubic GB vanishes on live 256-bit triple")

    def shift3(poly: Dict[Tuple[int, int, int], int], x0: int, y0: int, z0: int) -> Dict[Tuple[int, int, int], int]:
        # Expand poly(x0 + x, y0 + y, z0 + z) mod P for total degree <= 2
        res: Dict[Tuple[int, int, int], int] = {}
        for (c, a, b), coef in poly.items():
            if not coef:
                continue
            # Multiply (x0+x)^c * (y0+y)^a * (z0+z)^b
            cur: Dict[Tuple[int, int, int], int] = {(0, 0, 0): coef}
            for _ in range(c):
                nxt: Dict[Tuple[int, int, int], int] = {}
                for (ec, ea, eb), cv in cur.items():
                    nxt[(ec, ea, eb)] = (nxt.get((ec, ea, eb), 0) + cv * x0) % P
                    nxt[(ec + 1, ea, eb)] = (nxt.get((ec + 1, ea, eb), 0) + cv) % P
                cur = nxt
            for _ in range(a):
                nxt = {}
                for (ec, ea, eb), cv in cur.items():
                    nxt[(ec, ea, eb)] = (nxt.get((ec, ea, eb), 0) + cv * y0) % P
                    nxt[(ec, ea + 1, eb)] = (nxt.get((ec, ea + 1, eb), 0) + cv) % P
                cur = nxt
            for _ in range(b):
                nxt = {}
                for (ec, ea, eb), cv in cur.items():
                    nxt[(ec, ea, eb)] = (nxt.get((ec, ea, eb), 0) + cv * z0) % P
                    nxt[(ec, ea, eb + 1)] = (nxt.get((ec, ea, eb + 1), 0) + cv) % P
                cur = nxt
            for k3, cv in cur.items():
                res[k3] = (res.get(k3, 0) + cv) % P
        return res

    def mul3(A_p: Dict[Tuple[int, int, int], int], B_p: Dict[Tuple[int, int, int], int]) -> Dict[Tuple[int, int, int], int]:
        R: Dict[Tuple[int, int, int], int] = {}
        for (c1, a1, b1), v1 in A_p.items():
            for (c2, a2, b2), v2 in B_p.items():
                k3 = (c1 + c2, a1 + a2, b1 + b2)
                R[k3] = R.get(k3, 0) + v1 * v2
        return R

    def run_18d_twisted_cubic(v0_t: int, Sig_t: int, Pi_t: int, bits_tc: int = 80) -> Tuple[int, bool]:
        Xt = 1 << bits_tc
        dx = (v0_t & (Xt - 1)) - (Xt >> 1)
        dy = (Sig_t & (Xt - 1)) - (Xt >> 1)
        dz = (Pi_t & (Xt - 1)) - (Xt >> 1)
        x0, y0, z0 = (v0_t - dx) % P, (Sig_t - dy) % P, (Pi_t - dz) % P
        sg0, sg1, sg2 = shift3(g0, x0, y0, z0), shift3(g1, x0, y0, z0), shift3(g2, x0, y0, z0)
        # M_bi(2, 2, 2): 0 <= c <= 2, 0 <= a + b <= 2 -> 3 * 6 = 18 monomials!
        monoms = sorted([(c, a, b) for c in range(3) for a in range(3) for b in range(3 - a)],
                        key=lambda t: (t[1] + t[2], t[0], t[1]))
        check(len(monoms) == 18, "18D M_bi(2,2,2)")
        polys = []
        for (c, a, b) in monoms:
            # Greedily pack sg2 (LM 1,0,1) before sg0 (LM 1,1,0) to preserve a-degree for sg1 (LM 0,2,0),
            # matching the exact (9m + 3)/(14(m + 1)) capacity identity for all m >= 1!
            rc, ra, rb = c, a, b
            prod: Dict[Tuple[int, int, int], int] = {(0, 0, 0): 1}
            k_used = 0
            while k_used < 2 and rc >= 1 and rb >= 1:
                prod = mul3(prod, sg2)
                rc -= 1; rb -= 1; k_used += 1
            while k_used < 2 and rc >= 1 and ra >= 1:
                prod = mul3(prod, sg0)
                rc -= 1; ra -= 1; k_used += 1
            while k_used < 2 and ra >= 2:
                prod = mul3(prod, sg1)
                ra -= 2; k_used += 1
            p_pow = P ** (2 - k_used)
            polys.append({(rc + ec, ra + ea, rb + eb): p_pow * cv for (ec, ea, eb), cv in prod.items()})
        scales = [Xt ** (c + a + b) for (c, a, b) in monoms]
        basis = [[rp.get(mk, 0) * scales[col] for col, mk in enumerate(monoms)] for rp in polys]
        red = exact_lll(basis)
        # Truly blind extraction from the 17 shortest norm-sorted LLL vectors (zero secret-root peeking)
        blind_polys = [[row[col] // scales[col] for col in range(18)] for row in red[:17]]
        blind = False
        ns = right_nullspace_mod(blind_polys, M127)
        if len(ns) == 1 and ns[0][monoms.index((0, 0, 0))] % M127 != 0:
            v = ns[0]
            inv0 = inv(v[monoms.index((0, 0, 0))], M127)
            rx = cmod((v[monoms.index((1, 0, 0))] * inv0) % M127, M127)
            ry = cmod((v[monoms.index((0, 1, 0))] * inv0) % M127, M127)
            rz = cmod((v[monoms.index((0, 0, 1))] * inv0) % M127, M127)
            blind = (rx == dx and ry == dy and rz == dz)
        zeros = 0
        for row in red:
            unsc = [row[col] // scales[col] for col in range(18)]
            val = sum(unsc[col] * (dx ** c) * (dy ** a) * (dz ** b) for col, (c, a, b) in enumerate(monoms))
            if val == 0 and any(u != 0 for u in unsc):
                zeros += 1
        return (zeros, blind)

    tc_pos_z, tc_pos_blind = run_18d_twisted_cubic(v0, Sig, Pi, 80)
    tc_neg_z, tc_neg_blind = run_18d_twisted_cubic((v0 + 1) % P, Sig, Pi, 80)
    check(tc_pos_z == 17 and tc_pos_blind, f"18D Twisted Cubic failed: z={tc_pos_z}, blind={tc_pos_blind}")
    check(tc_neg_z == 0 and not tc_neg_blind, f"18D Twisted Cubic neg control failed: z={tc_neg_z}")

    # 3. Live 256-bit 28D Non-Rectangular Staircase H_vieta (3^8, 2, 2) vs Rectangular 7x4 (breaking 1/2!)
    # Monic shifted H_vieta(x0+x, y0+y) with leading monomial x^2*y (divide by -28*vS mod P).
    inv_lead = inv((-28 * vS) % P)

    def run_28d_hvieta(profile: Sequence[int], bx: int, by: int, m_pow: int = 2) -> Tuple[int, bool]:
        Xx, Xy = 1 << bx, 1 << by
        dx = (v0 & (Xx - 1)) - (Xx >> 1)
        dy = (Sig & (Xy - 1)) - (Xy >> 1)
        x0, y0 = (v0 - dx) % P, (Sig - dy) % P
        # Normalized H_vieta: (v0^2*Sig + vS*v0*Sig + vS*v0^2 + (-1/(28 vS))*Sig + (2/(28 vS))*v0 + (2/28))
        raw_h = {
            (2, 1): (-28 * vS) % P,
            (1, 1): (-28 * vS * vS) % P,
            (2, 0): (-28 * vS * vS) % P,
            (0, 1): 1,
            (1, 0): (-2) % P,
            (0, 0): (-2 * vS) % P,
        }
        monic_h = {k2: (cv * inv_lead) % P for k2, cv in raw_h.items()}
        # Shift (x0+x, y0+y)
        sh: Dict[Tuple[int, int], int] = {}
        for (a, b), cv in monic_h.items():
            cur: Dict[Tuple[int, int], int] = {(0, 0): cv}
            for _ in range(a):
                nxt: Dict[Tuple[int, int], int] = {}
                for (ea, eb), v in cur.items():
                    nxt[(ea, eb)] = (nxt.get((ea, eb), 0) + v * x0) % P
                    nxt[(ea + 1, eb)] = (nxt.get((ea + 1, eb), 0) + v) % P
                cur = nxt
            for _ in range(b):
                nxt = {}
                for (ea, eb), v in cur.items():
                    nxt[(ea, eb)] = (nxt.get((ea, eb), 0) + v * y0) % P
                    nxt[(ea, eb + 1)] = (nxt.get((ea, eb + 1), 0) + v) % P
                cur = nxt
            for k2, v in cur.items():
                sh[k2] = (sh.get(k2, 0) + v) % P
        check(sh[(2, 1)] == 1, "shifted H_vieta monic in x^2*y")

        def mul2(A_p: Dict[Tuple[int, int], int], B_p: Dict[Tuple[int, int], int]) -> Dict[Tuple[int, int], int]:
            R: Dict[Tuple[int, int], int] = {}
            for (a1, b1), v1 in A_p.items():
                for (a2, b2), v2 in B_p.items():
                    R[(a1 + a2, b1 + b2)] = R.get((a1 + a2, b1 + b2), 0) + v1 * v2
            return R

        sh_pows: List[Dict[Tuple[int, int], int]] = [{(0, 0): 1}, sh]
        for _ in range(2, m_pow + 1):
            sh_pows.append(mul2(sh_pows[-1], sh))

        monoms = [(i, j) for i, h in enumerate(profile) for j in range(h)]
        dim = len(monoms)
        polys = []
        for (i, j) in monoms:
            k_p = min(m_pow, i // 2, j)
            p_pow = P ** (m_pow - k_p)
            ri, rj = i - 2 * k_p, j - k_p
            polys.append({(ri + ea, rj + eb): p_pow * cv for (ea, eb), cv in sh_pows[k_p].items()})
        scales = [(Xx ** i) * (Xy ** j) for (i, j) in monoms]
        basis = [[rp.get(mk, 0) * scales[col] for col, mk in enumerate(monoms)] for rp in polys]
        red = exact_lll(basis)
        # Truly blind extraction from the dim - 1 shortest norm-sorted LLL vectors
        blind_polys = [[row[col] // scales[col] for col in range(dim)] for row in red[: dim - 1]]
        blind = False
        ns = right_nullspace_mod(blind_polys, P_ALT)
        if len(ns) == 1 and ns[0][monoms.index((0, 0))] % P_ALT != 0:
            v = ns[0]
            inv0 = inv(v[monoms.index((0, 0))], P_ALT)
            rx = cmod((v[monoms.index((1, 0))] * inv0) % P_ALT, P_ALT)
            ry = cmod((v[monoms.index((0, 1))] * inv0) % P_ALT, P_ALT)
            blind = (rx == dx and ry == dy)
        zeros = 0
        for row in red:
            unsc = [row[col] // scales[col] for col in range(dim)]
            val = sum(unsc[col] * (dx ** i) * (dy ** j) for col, (i, j) in enumerate(monoms))
            if val == 0 and any(u != 0 for u in unsc):
                zeros += 1
        return (zeros, blind)

    stair_z, stair_blind = run_28d_hvieta([3, 3, 3, 3, 3, 3, 3, 3, 2, 2], 6, 139, m_pow=2)
    rect_z, rect_blind = run_28d_hvieta([4, 4, 4, 4, 4, 4, 4], 6, 139, m_pow=2)
    check(stair_z == 27 and stair_blind, f"28D Staircase H_vieta (145b > 128b) failed: z={stair_z}, blind={stair_blind}")
    check(not rect_blind, f"28D Rectangular 7x4 ablation unexpectedly succeeded: z={rect_z}")

    # 4. Live 256-bit 28D Joint Dual-Vieta 7x2x2 (m=2, 34+34+34 = 102b balanced) + causal Pi_0 ablation
    def run_28d_dual_vieta(v0_t: int, Sig_t: int, Pi_t: int, bits_each: int = 34) -> Tuple[int, bool]:
        X = 1 << bits_each
        dx = (v0_t & (X - 1)) - (X >> 1)
        dy = (Sig_t & (X - 1)) - (X >> 1)
        dz = (Pi_t & (X - 1)) - (X >> 1)
        x0, y0, z0 = (v0_t - dx) % P, (Sig_t - dy) % P, (Pi_t - dz) % P
        h1_raw = {
            (2, 1, 0): (-28 * vS) % P, (1, 1, 0): (-28 * vS * vS) % P,
            (2, 0, 0): (-28 * vS * vS) % P, (0, 1, 0): 1, (1, 0, 0): (-2) % P, (0, 0, 0): (-2 * vS) % P,
        }
        h2_raw = {
            (2, 0, 1): (-28 * vS) % P, (1, 0, 1): (-28 * vS * vS) % P,
            (2, 0, 0): (-1) % P, (0, 0, 1): 1, (1, 0, 0): (2 * vS) % P, (0, 0, 0): (-vS * vS) % P,
        }
        sh1 = shift3({k: (v * inv_lead) % P for k, v in h1_raw.items()}, x0, y0, z0)
        sh2 = shift3({k: (v * inv_lead) % P for k, v in h2_raw.items()}, x0, y0, z0)
        check(sh1[(2, 1, 0)] == 1 and sh2[(2, 0, 1)] == 1, "Dual-Vieta shared unit leading coeff")
        monoms = [(i, j, l) for i in range(7) for j in range(2) for l in range(2)]
        polys = []
        for (i, j, l) in monoms:
            k_tot = min(2, i // 2, j + l)
            k1 = min(k_tot, j)
            k2 = k_tot - k1
            prod: Dict[Tuple[int, int, int], int] = {(0, 0, 0): 1}
            for _ in range(k1):
                prod = mul3(prod, sh1)
            for _ in range(k2):
                prod = mul3(prod, sh2)
            p_pow = P ** (2 - k_tot)
            ri, rj, rl = i - 2 * k_tot, j - k1, l - k2
            polys.append({(ri + ec, rj + ea, rl + eb): p_pow * cv for (ec, ea, eb), cv in prod.items()})
        scales = [X ** (i + j + l) for (i, j, l) in monoms]
        basis = [[rp.get(mk, 0) * scales[col] for col, mk in enumerate(monoms)] for rp in polys]
        red = exact_lll(basis)
        # Truly blind extraction from the 27 shortest norm-sorted LLL vectors
        blind_polys = [[row[col] // scales[col] for col in range(28)] for row in red[:27]]
        blind = False
        ns = right_nullspace_mod(blind_polys, M127)
        if len(ns) == 1 and ns[0][monoms.index((0, 0, 0))] % M127 != 0:
            v = ns[0]
            inv0 = inv(v[monoms.index((0, 0, 0))], M127)
            rx = cmod((v[monoms.index((1, 0, 0))] * inv0) % M127, M127)
            ry = cmod((v[monoms.index((0, 1, 0))] * inv0) % M127, M127)
            rz = cmod((v[monoms.index((0, 0, 1))] * inv0) % M127, M127)
            blind = (rx == dx and ry == dy and rz == dz)
        zeros = 0
        for row in red:
            unsc = [row[col] // scales[col] for col in range(28)]
            val = sum(unsc[col] * (dx ** i) * (dy ** j) * (dz ** l) for col, (i, j, l) in enumerate(monoms))
            if val == 0 and any(u != 0 for u in unsc):
                zeros += 1
        return (zeros, blind)

    dv_pos_z, dv_pos_blind = run_28d_dual_vieta(v0, Sig, Pi, 34)
    dv_neg_z, dv_neg_blind = run_28d_dual_vieta(v0, Sig, (Pi + 1) % P, 34)
    check(dv_pos_z == 27 and dv_pos_blind, f"28D Dual-Vieta failed: z={dv_pos_z}, blind={dv_pos_blind}")
    check(dv_neg_z < 27 and not dv_neg_blind, f"28D Dual-Vieta causal Pi ablation failed: z={dv_neg_z}")

    return {
        "twisted_cubic_cm_det_and_gb_trials": cm_det_ok,
        "twisted_cubic_18d_bits": 240,
        "twisted_cubic_18d_zeros": tc_pos_z,
        "twisted_cubic_18d_blind": tc_pos_blind,
        "twisted_cubic_18d_neg_zeros": tc_neg_z,
        "staircase_28d_bits": 145,
        "staircase_28d_zeros": stair_z,
        "staircase_28d_blind": stair_blind,
        "rect_7x4_ablation_zeros": rect_z,
        "rect_7x4_ablation_blind": rect_blind,
        "dual_vieta_28d_balanced_bits": 102,
        "dual_vieta_28d_zeros": dv_pos_z,
        "dual_vieta_28d_blind": dv_pos_blind,
        "dual_vieta_28d_pi_ablation_zeros": dv_neg_z,
    }


def mobius_quartet_coords(Q: Tuple[int, int]) -> Tuple[int, int, int, int]:
    """Compute GLV-invariant 4-coordinate Mobius Quartet (z0, q0, t0, u0) on secp256k1."""
    xQ, yQ = Q
    z0 = inv(pow(xQ, 3, P))
    q0 = (pow(xQ, 3, P) * inv(yQ * yQ)) % P
    Q2 = ec_add(Q, Q)
    if Q2 is None:
        raise RuntimeError("Q2 at infinity")
    t0 = (xQ * inv(Q2[0])) % P
    Q_psi = ec_add(Q, ec_neg(ec_phi(Q)))
    if Q_psi is None:
        raise RuntimeError("Q_psi at infinity")
    u0 = (-xQ * inv(3 * BETA * Q_psi[0])) % P
    return (z0, q0, t0, u0)


def suite_c_mobius_quartet_and_chasles_steiner() -> Dict[str, object]:
    """Suite C: GLV Mobius Quartet, coprime Mat_2(Z) triple factorization, index-4 hyperbola Z-vanishing,
    9D H_dbl (>1/2!), 3D Mobius Cube quartic identity, and Chasles-Steiner rationalization + 16D LLL + V_72/V_76."""
    # 1. Verify all 6 hyperbolas + GLV orbit invariance + G_step across 30 live 256-bit points
    for idx in range(1, 31):
        Q = ec_mul(54321 * idx + 7, G)
        if Q is None:
            raise RuntimeError("Q at infinity")
        z0, q0, t0, u0 = mobius_quartet_coords(Q)
        check(mobius_quartet_coords(ec_phi(Q)) == (z0, q0, t0, u0), f"Quartet GLV invariance idx={idx}")
        check((9 * q0 * t0 - 8 * t0 - 4) % P == 0, "H_qt")
        check((3 * q0 * u0 + q0 - 4 * u0) % P == 0, "H_qu index-4")
        check((3 * t0 * u0 - 2 * t0 - 3 * u0 - 1) % P == 0, "H_tu index-9")
        check((7 * z0 * q0 + q0 - 1) % P == 0, "H_zq index-7")
        check((28 * z0 * u0 + u0 - 1) % P == 0, "H_zu index-28")
        check((56 * z0 * t0 + 28 * z0 - t0 + 4) % P == 0, "H_zt index-252")
        Q2 = ec_add(Q, Q)
        if Q2 is None:
            raise RuntimeError("Q2 at infinity")
        _, _, t1, _ = mobius_quartet_coords(Q2)
        g_step = ((2 * pow(t0, 4, P) - 8 * pow(t0, 3, P) - 2 * t0 - 1) * t1
                  + (pow(t0, 4, P) - 4 * pow(t0, 3, P) + 8 * t0 + 4)) % P
        check(g_step == 0, "G_step(t0, t1) = 0")

    # 2. Index-4 hyperbola exact Z-vanishing rate on 200 live 256-bit points + G hits exact 0
    g_z0, g_q0, g_t0, g_u0 = mobius_quartet_coords(G)
    rz, sz = lg2d(g_z0)
    rq, sq = lg2d(g_q0)
    rt, st = lg2d(g_t0)
    ru, su = lg2d(g_u0)
    check((3 * rq * ru + rq * su - 4 * sq * ru) == 0, "G hits k_qu = 0")
    check((56 * rz * rt + 28 * rz * st - sz * rt + 4 * sz * st) == 0, "G hits k_dbl = 0")

    k_qu_zeros = 0
    max_abs_k_qu = 0
    for idx in range(1, 201):
        Q = ec_mul(104729 * idx + 13, G)
        if Q is None:
            raise RuntimeError("Q at infinity")
        _, q0, _, u0 = mobius_quartet_coords(Q)
        rq, sq = lg2d(q0)
        ru, su = lg2d(u0)
        val = 3 * rq * ru + rq * su - 4 * sq * ru
        check(val % P == 0, "LG2D H_qu mod P")
        kq = val // P
        if kq == 0:
            k_qu_zeros += 1
        max_abs_k_qu = max(max_abs_k_qu, abs(kq))
    check(k_qu_zeros >= 50 and max_abs_k_qu <= 8, f"Unexpected index-4 k_qu stats: zeros={k_qu_zeros}, max={max_abs_k_qu}")

    # 3. Live 256-bit 9D (m=2) H_dbl breaking 1/2 (67 + 67 = 134 > 128 bits!)
    Q_t = ec_mul((1 << 139) + 0xABCDEF123456789, G)
    if Q_t is None:
        raise RuntimeError("Q_t at infinity")
    z_t, q_t, t_t, u_t = mobius_quartet_coords(Q_t)
    X9 = 1 << 67
    dz = (z_t & (X9 - 1)) - (X9 >> 1)
    dt = (t_t & (X9 - 1)) - (X9 >> 1)
    z_hi, t_hi = (z_t - dz) % P, (t_t - dt) % P
    inv56 = inv(56)
    # Shifted monic H_dbl: (z_hi+x)(t_hi+y) + (28/56)(z_hi+x) - (1/56)(t_hi+y) + (4/56)
    sh_dbl = {
        (1, 1): 1,
        (1, 0): (t_hi + 28 * inv56) % P,
        (0, 1): (z_hi - inv56) % P,
        (0, 0): (z_hi * t_hi + 28 * inv56 * z_hi - inv56 * t_hi + 4 * inv56) % P,
    }
    def mul2(A_p: Dict[Tuple[int, int], int], B_p: Dict[Tuple[int, int], int]) -> Dict[Tuple[int, int], int]:
        R: Dict[Tuple[int, int], int] = {}
        for (a1, b1), v1 in A_p.items():
            for (a2, b2), v2 in B_p.items():
                R[(a1 + a2, b1 + b2)] = R.get((a1 + a2, b1 + b2), 0) + v1 * v2
        return R
    sh_dbl2 = mul2(sh_dbl, sh_dbl)
    mon9 = [(i, j) for i in range(3) for j in range(3)]
    pol9 = []
    for (i, j) in mon9:
        kp = min(i, j)
        pp = P ** (2 - kp)
        src = {(0, 0): 1} if kp == 0 else (sh_dbl if kp == 1 else sh_dbl2)
        pol9.append({(i - kp + a, j - kp + b): pp * cv for (a, b), cv in src.items()})
    sc9 = [X9 ** (i + j) for (i, j) in mon9]
    red9 = exact_lll([[rp.get(mk, 0) * sc9[col] for col, mk in enumerate(mon9)] for rp in pol9])
    # Truly blind extraction from the 8 shortest norm-sorted LLL vectors
    blind_p9 = [[row[col] // sc9[col] for col in range(9)] for row in red9[:8]]
    ns9 = right_nullspace_mod(blind_p9, P_ALT)
    z9 = 0
    for row in red9:
        unsc = [row[col] // sc9[col] for col in range(9)]
        if sum(unsc[col] * (dz ** i) * (dt ** j) for col, (i, j) in enumerate(mon9)) == 0 and any(unsc):
            z9 += 1
    check(z9 == 8 and len(ns9) == 1 and ns9[0][mon9.index((0, 0))] % P_ALT != 0,
          f"9D H_dbl >1/2 failed: z9={z9}, nul={len(ns9)}")
    v9 = ns9[0]
    inv9_0 = inv(v9[mon9.index((0, 0))], P_ALT)
    check(cmod((v9[mon9.index((1, 0))] * inv9_0) % P_ALT, P_ALT) == dz and
          cmod((v9[mon9.index((0, 1))] * inv9_0) % P_ALT, P_ALT) == dt, "9D H_dbl blind root match")

    # 3b. Verify exact 3D Mobius Cube triple sum S_k^cube(m) vs quartic identity for m = 1..16
    cube_checked = 0
    for m_c in range(1, 17):
        sk_direct = 0
        for e0 in range(m_c + 1):
            for e1 in range(m_c + 1):
                for e2 in range(m_c + 1):
                    s_e = e0 + e1 + e2
                    sk_direct += min(s_e // 2, s_e - max(e0, e1, e2))
        lhs16 = 16 * sk_direct + (m_c % 2)
        rhs16 = 11 * (m_c ** 4) + 28 * (m_c ** 3) + 22 * (m_c ** 2) + 4 * m_c
        check(lhs16 == rhs16, f"3D Mobius Cube quartic mismatch at m={m_c}: {lhs16} != {rhs16}")
        if m_c == 15:
            check(3 * sk_direct > 2 * m_c * ((m_c + 1) ** 3), "3D Mobius Cube must beat 2/3 at m=15")
        cube_checked += 1

    # 4. Chasles-Steiner target-coupled F_norm rationalization + 16D (1,1,1,1) target-coupled Steiner LLL
    # Verify exact identity across 30 live splits R0 + R1 = Q_t
    zQ = inv(pow(Q_t[0], 3, P))
    vQ = inv(Q_t[0])
    xQ, yQ = Q_t
    for idx in range(1, 31):
        R0 = ec_mul(7777 * idx + 3, G)
        if R0 is None:
            raise RuntimeError("R0 at infinity")
        R1 = ec_add(Q_t, ec_neg(R0))
        if R1 is None:
            raise RuntimeError("R1 at infinity")
        v0, v1 = inv(R0[0]), inv(R1[0])
        S_t = ((v0 + v1) * xQ) % P
        P_t = (v0 * v1 * xQ * xQ) % P
        fn = (pow(S_t - 1, 2, P) - 4 * P_t - 28 * zQ * P_t * (S_t + P_t)) % P
        check(fn == 0, f"F_norm failed at idx={idx}")
        tau_t = ((S_t - 1) * inv(P_t)) % P
        P_rat = ((4 + 28 * zQ) * inv((tau_t * tau_t - 28 * zQ * tau_t - 28 * zQ) % P)) % P
        S_rat = (1 + tau_t * P_rat) % P
        check(P_rat == P_t and S_rat == S_t, f"Chasles-Steiner rationalization failed at idx={idx}")
        lam_ch = ((R1[1] - R0[1]) * inv(R1[0] - R0[0])) % P
        tau_aff = (-2 - (2 * yQ * inv(xQ * xQ)) * lam_ch) % P
        check(tau_aff == tau_t, f"Affine chord-slope identity failed at idx={idx}")

    # 16D (1,1,1,1) 4D Target-Coupled Chasles-Steiner Mobius Pencil LLL on live Q_t + wrong-target negative control!
    # Coordinates in P^1_lam:
    #   c0 = lam
    #   c1 = x_int = xQ + yQ / lam  =>  lam * c1 - xQ * lam - yQ = 0  (Mobius hyperbola!)
    #   c2 = u_T = 1 / (lam - lam_T) => lam * c2 - lam_T * c2 - 1 = 0
    #   c3 = u_BH = 1 / (lam - lam_BH) => lam * c3 - lam_BH * c3 - 1 = 0
    R0_s = ec_mul(0x5555555512345, G)
    if R0_s is None:
        raise RuntimeError("R0_s at infinity")
    R1_s = ec_add(Q_t, ec_neg(R0_s))
    if R1_s is None:
        raise RuntimeError("R1_s at infinity")
    lam_s = ((R1_s[1] - R0_s[1]) * inv(R1_s[0] - R0_s[0])) % P
    lam_T = (3 * xQ * xQ * inv((-2 * yQ) % P)) % P  # tangent at -Q_t
    B_H = ec_mul(1 << 139, G)
    if B_H is None:
        raise RuntimeError("B_H at infinity")
    lam_BH = ((B_H[1] + yQ) * inv(B_H[0] - xQ)) % P

    def steiner4_coords(Q_ref: Tuple[int, int], lam_val: int) -> Tuple[int, int, int, int]:
        xr, yr = Q_ref
        lT = (3 * xr * xr * inv((-2 * yr) % P)) % P
        lBH = ((B_H[1] + yr) * inv(B_H[0] - xr)) % P
        return (lam_val, (xr + yr * inv(lam_val)) % P, inv(lam_val - lT), inv(lam_val - lBH))

    def run_16d_steiner(Q_ref: Tuple[int, int], target_coords: Tuple[int, int, int, int], bits_s: int = 86) -> Tuple[int, bool]:
        xr, yr = Q_ref
        lT = (3 * xr * xr * inv((-2 * yr) % P)) % P
        lBH = ((B_H[1] + yr) * inv(B_H[0] - xr)) % P
        Xs = 1 << bits_s
        ds = [(cv & (Xs - 1)) - (Xs >> 1) for cv in target_coords]
        h0 = [(cv - dv) % P for cv, dv in zip(target_coords, ds)]
        # Build all 6 exact pairwise monic bilinear Mobius hyperbolas in shifted variables (d0, d1, d2, d3):
        # (0,1): c0*c1 - xr*c0 - yr = 0
        # (0,2): c0*c2 - lT*c2 - 1 = 0
        # (0,3): c0*c3 - lBH*c3 - 1 = 0
        # (1,2): lT*c1*c2 - (lT*xr + yr)*c2 + c1 - xr = 0  (eliminating c0 = lT + 1/c2)
        # (1,3): lBH*c1*c3 - (lBH*xr + yr)*c3 + c1 - xr = 0
        # (2,3): (lT - lBH)*c2*c3 + c3 - c2 = 0
        pair_raw = {
            (0, 1): (1, (-xr) % P, 0, (-yr) % P),
            (0, 2): (1, 0, (-lT) % P, (-1) % P),
            (0, 3): (1, 0, (-lBH) % P, (-1) % P),
            (1, 2): (lT, 1, (-(lT * xr + yr)) % P, (-xr) % P),
            (1, 3): (lBH, 1, (-(lBH * xr + yr)) % P, (-xr) % P),
            (2, 3): ((lT - lBH) % P, (-1) % P, 1, 0),
        }
        # Normalize each pair to monic a*xi*xj + b*xi + c*xj + d -> xi*xj + b'*xi + c'*xj + d', then shift!
        pair_sh: Dict[Tuple[int, int], Dict[Tuple[int, int, int, int], int]] = {}
        for (i, j), (aa, bb, cc, dd) in pair_raw.items():
            ia = inv(aa)
            b1, c1, d1 = (bb * ia) % P, (cc * ia) % P, (dd * ia) % P
            # (hi + di)(hj + dj) + b1(hi + di) + c1(hj + dj) + d1
            hi, hj = h0[i], h0[j]
            k_ij = [0, 0, 0, 0]; k_ij[i] = 1; k_ij[j] = 1
            k_i = [0, 0, 0, 0]; k_i[i] = 1
            k_j = [0, 0, 0, 0]; k_j[j] = 1
            pair_sh[(i, j)] = {
                tuple(k_ij): 1,
                tuple(k_i): (hj + b1) % P,
                tuple(k_j): (hi + c1) % P,
                (0, 0, 0, 0): (hi * hj + b1 * hi + c1 * hj + d1) % P,
            }

        def mul4(A_p: Dict[Tuple[int, int, int, int], int], B_p: Dict[Tuple[int, int, int, int], int]) -> Dict[Tuple[int, int, int, int], int]:
            R: Dict[Tuple[int, int, int, int], int] = {}
            for k1, v1 in A_p.items():
                for k2, v2 in B_p.items():
                    k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3])
                    R[k] = R.get(k, 0) + v1 * v2
            return R

        mon16 = [(e0, e1, e2, e3) for e0 in range(2) for e1 in range(2) for e2 in range(2) for e3 in range(2)]
        mon16.sort(key=lambda t: (sum(t), t))
        pol16 = []
        for e in mon16:
            ones = [idx for idx, bit in enumerate(e) if bit == 1]
            if len(ones) <= 1:
                pol16.append({e: P * P})
            elif len(ones) == 2:
                pol16.append({k: P * cv for k, cv in pair_sh[(ones[0], ones[1])].items()})
            elif len(ones) == 3:
                # x_{ones[2]} * pair(ones[0], ones[1]) * P
                sh_p = pair_sh[(ones[0], ones[1])]
                out_p: Dict[Tuple[int, int, int, int], int] = {}
                for k, cv in sh_p.items():
                    kl = list(k); kl[ones[2]] += 1
                    out_p[tuple(kl)] = P * cv
                pol16.append(out_p)
            else:
                pol16.append(mul4(pair_sh[(0, 1)], pair_sh[(2, 3)]))
        sc16 = [Xs ** sum(e) for e in mon16]
        red16 = exact_lll([[rp.get(mk, 0) * sc16[col] for col, mk in enumerate(mon16)] for rp in pol16])
        # Truly blind extraction from the 15 shortest norm-sorted LLL vectors (zero secret-root peeking)
        blind_p16 = [[row[col] // sc16[col] for col in range(16)] for row in red16[:15]]
        blind = False
        ns = right_nullspace_mod(blind_p16, P_ALT)
        if len(ns) == 1 and ns[0][mon16.index((0, 0, 0, 0))] % P_ALT != 0:
            v = ns[0]
            inv0 = inv(v[mon16.index((0, 0, 0, 0))], P_ALT)
            rec = [
                cmod((v[mon16.index((1, 0, 0, 0))] * inv0) % P_ALT, P_ALT),
                cmod((v[mon16.index((0, 1, 0, 0))] * inv0) % P_ALT, P_ALT),
                cmod((v[mon16.index((0, 0, 1, 0))] * inv0) % P_ALT, P_ALT),
                cmod((v[mon16.index((0, 0, 0, 1))] * inv0) % P_ALT, P_ALT),
            ]
            if rec == ds:
                # Blindly reconstruct {R0_s, R1_s} from recovered chord slope lam_rec via Vieta's quadratic:
                # x0 + x1 = lam^2 - xQ, x0*x1 = 2*lam*(lam*xQ + yQ) - xQ*(lam^2 - xQ).
                lam_rec = (h0[0] + rec[0]) % P
                sx = (lam_rec * lam_rec - xr) % P
                px = (2 * lam_rec * (lam_rec * xr + yr) - xr * sx) % P
                sq = sqrt_mod_p((sx * sx - 4 * px) % P)
                if sq is not None:
                    inv2 = inv(2)
                    x_a = ((sx + sq) * inv2) % P
                    x_b = ((sx - sq) * inv2) % P
                    blind = ({x_a, x_b} == {R0_s[0], R1_s[0]})
        zeros = 0
        for row in red16:
            unsc = [row[col] // sc16[col] for col in range(16)]
            val = sum(unsc[col] * (ds[0] ** e[0]) * (ds[1] ** e[1]) * (ds[2] ** e[2]) * (ds[3] ** e[3])
                      for col, e in enumerate(mon16))
            if val == 0 and any(unsc):
                zeros += 1
        return (zeros, blind)

    c_pos = steiner4_coords(Q_t, lam_s)
    st_pos_z, st_pos_blind = run_16d_steiner(Q_t, c_pos, 86)
    # Wrong-target negative control: evaluate Q_other's chord on Q_t's Steiner pencil
    Q_other = ec_mul((1 << 144) + 0x111111111111, G)
    if Q_other is None:
        raise RuntimeError("Q_other at infinity")
    R1_other = ec_add(Q_other, ec_neg(R0_s))
    if R1_other is None:
        raise RuntimeError("R1_other at infinity")
    lam_other = ((R1_other[1] - R0_s[1]) * inv(R1_other[0] - R0_s[0])) % P
    c_wrong = steiner4_coords(Q_other, lam_other)
    st_neg_z, st_neg_blind = run_16d_steiner(Q_t, c_wrong, 86)
    check(st_pos_z == 15 and st_pos_blind, f"16D Chasles-Steiner failed: z={st_pos_z}, blind={st_pos_blind}")
    check(st_neg_z == 0 and not st_neg_blind, f"16D wrong-target control failed: z={st_neg_z}")

    # 5. Exact F_p verification of ordinary & symbolic ideal-power dimensions I^k cap V = I^(k) cap V
    # on V_72 = [0,8] x {0,1}^3 ([60, 30, 6], sum = 96) and V_76 ([63, 30, 6], sum = 99) using live Q_t poles!
    def check_steiner_box_powers(monoms_box: List[Tuple[int, int, int, int]]) -> Tuple[List[int], List[int]]:
        dim_b = len(monoms_box)
        mset_b = set(monoms_box)
        idx_b = {e: i for i, e in enumerate(monoms_box)}
        p1, p2, p3 = 0, lam_T, lam_BH
        h01 = {(1, 1, 0, 0): 1, (0, 1, 0, 0): (-p1) % P, (0, 0, 0, 0): (-1) % P}
        h02 = {(1, 0, 1, 0): 1, (0, 0, 1, 0): (-p2) % P, (0, 0, 0, 0): (-1) % P}
        h03 = {(1, 0, 0, 1): 1, (0, 0, 0, 1): (-p3) % P, (0, 0, 0, 0): (-1) % P}
        h12 = {(0, 1, 1, 0): (p1 - p2) % P, (0, 1, 0, 0): (-1) % P, (0, 0, 1, 0): 1}
        h13 = {(0, 1, 0, 1): (p1 - p3) % P, (0, 1, 0, 0): (-1) % P, (0, 0, 0, 1): 1}
        h23 = {(0, 0, 1, 1): (p2 - p3) % P, (0, 0, 1, 0): (-1) % P, (0, 0, 0, 1): 1}
        g1 = [h01, h02, h03, h12, h13, h23]

        def mp4(A_p: Dict[Tuple[int, int, int, int], int], B_p: Dict[Tuple[int, int, int, int], int]) -> Dict[Tuple[int, int, int, int], int]:
            R: Dict[Tuple[int, int, int, int], int] = {}
            for k1, v1 in A_p.items():
                for k2, v2 in B_p.items():
                    k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3])
                    R[k] = (R.get(k, 0) + v1 * v2) % P
            return {k: v for k, v in R.items() if v != 0}

        def span_in(base_polys: List[Dict[Tuple[int, int, int, int], int]]) -> int:
            rows: List[List[int]] = []
            for bp in base_polys:
                me = [max(k[i] for k in bp) for i in range(4)]
                for a0 in range(10 - me[0]):
                    for a1 in range(2 - me[1]):
                        for a2 in range(2 - me[2]):
                            for a3 in range(2 - me[3]):
                                shifted = {(k[0] + a0, k[1] + a1, k[2] + a2, k[3] + a3): v for k, v in bp.items()}
                                if all(k in mset_b for k in shifted):
                                    row = [0] * dim_b
                                    for k, v in shifted.items():
                                        row[idx_b[k]] = v
                                    rows.append(row)
            return mat_rank_mod(rows, P)

        # Ordinary powers I^1, I^2, I^3 inside box
        p2_gens = [mp4(g1[i], g1[j]) for i in range(6) for j in range(i, 6)]
        p3_gens = [mp4(mp4(h01, h02), h03)]
        ord_d = [span_in(g1), span_in(p2_gens), span_in(p3_gens)]

        # Symbolic powers I^(k) cap box via all partial derivatives of order < k at 22 live t-values
        ts = [1001 + i for i in range(22)]
        sym_d: List[int] = []
        for k_ord in (1, 2, 3):
            d_ords = [(a, b, c, d) for s in range(k_ord) for a in range(s + 1)
                      for b in range(s - a + 1) for c in range(s - a - b + 1) for d in [s - a - b - c]]
            rows_s: List[List[int]] = []
            for tv in ts:
                coords = [tv, inv(tv - p1), inv(tv - p2), inv(tv - p3)]
                for do in d_ords:
                    row_s: List[int] = []
                    for e in monoms_box:
                        val = 1
                        zero_flag = False
                        for ci in range(4):
                            if do[ci] > e[ci]:
                                zero_flag = True
                                break
                            ff = 1
                            for q_i in range(do[ci]):
                                ff *= (e[ci] - q_i)
                            val = (val * ff * pow(coords[ci], e[ci] - do[ci], P)) % P
                        row_s.append(0 if zero_flag else val)
                    rows_s.append(row_s)
            sym_d.append(dim_b - mat_rank_mod(rows_s, P))
        return (ord_d, sym_d)

    v72_mon = [(e0, e1, e2, e3) for e0 in range(9) for e1 in range(2) for e2 in range(2) for e3 in range(2)]
    v76_mon = [(e0, e1, e2, e3) for e0 in range(10) for e1 in range(2) for e2 in range(2) for e3 in range(2)
               if not (e0 == 9 and e1 + e2 + e3 >= 2)]
    v72_ord, v72_sym = check_steiner_box_powers(v72_mon)
    v76_ord, v76_sym = check_steiner_box_powers(v76_mon)
    check(v72_ord == [60, 30, 6] and v72_sym == [60, 30, 6], f"V_72 I^k/I^(k) mismatch: {v72_ord} vs {v72_sym}")
    check(v76_ord == [63, 30, 6] and v76_sym == [63, 30, 6], f"V_76 I^k/I^(k) mismatch: {v76_ord} vs {v76_sym}")

    return {
        "mobius_quartet_6hyperbolas_trials": 30,
        "index4_hqu_z_zeros_out_of_200": k_qu_zeros,
        "index4_hqu_max_abs_k": max_abs_k_qu,
        "h_dbl_9d_bits_gt_half": 134,
        "h_dbl_9d_zeros": z9,
        "mobius3_cube_quartic_verified_m1_to_m16": cube_checked,
        "chasles_steiner_16d_bits": 4 * 86,
        "chasles_steiner_16d_zeros": st_pos_z,
        "chasles_steiner_16d_blind_split_recovered": st_pos_blind,
        "chasles_steiner_wrong_target_zeros": st_neg_z,
        "steiner_v72_ideal_power_dims": v72_ord,
        "steiner_v76_ideal_power_dims": v76_ord,
    }


def suite_d_koszul_and_pencil_syzygy_ranks() -> Dict[str, object]:
    """Suite D: Exact F_p Gaussian-elimination verification of bivariate dyadic C(D-2,2),
    trivariate 2-step Koszul 2*C(D-1,3) - C(D-5,3) (including exact -1 overlap at D=8 -> 69!),
    4D Mobius Quartet I_mob4 (53 at d=4), and 6D Chasles-Steiner I_steiner6 (65 at d=3)."""
    # 1. Generate live 256-bit dyadic chain [2^j] Q_0 and independent scrambled chain
    Q0 = ec_mul((1 << 139) + 0x9876543210FEDCBA, G)
    if Q0 is None:
        raise RuntimeError("Q0 at infinity")
    dyad_v: List[int] = []
    cur = Q0
    for _ in range(180):
        dyad_v.append(inv(cur[0]))
        cur = ec_add(cur, cur)
        if cur is None:
            raise RuntimeError("cur at infinity")
    for j in range(175):
        check(f_dbl_val(dyad_v[j], dyad_v[j + 1]) == 0, f"F_dbl failed at step {j}")

    # Independent scrambled points with increasing steps
    scr_pts: List[Tuple[int, int]] = []
    p_cur = ec_mul(0x13579BDF2468ACE0, G)
    step = ec_mul(0x2468ACE13579BDF, G)
    if p_cur is None or step is None:
        raise RuntimeError("scrambled init at infinity")
    for _ in range(540):
        scr_pts.append(p_cur)
        step = ec_add(step, G)
        p_cur = ec_add(p_cur, step)
        if p_cur is None or step is None:
            raise RuntimeError("scrambled step at infinity")
    scr_v = [inv(pt[0]) for pt in scr_pts]

    # Bivariate T_D for D = 4..11
    bivar_drops: Dict[str, int] = {}
    for D in range(4, 12):
        mon = [(i, j) for d in range(D + 1) for i in range(d + 1) for j in [d - i]]
        dim = len(mon)
        rows_d = [[(pow(dyad_v[t], i, P) * pow(dyad_v[t + 1], j, P)) % P for (i, j) in mon] for t in range(dim + 4)]
        rows_s = [[(pow(scr_v[2 * t], i, P) * pow(scr_v[2 * t + 1], j, P)) % P for (i, j) in mon] for t in range(dim + 4)]
        rk_d = mat_rank_mod(rows_d, P)
        rk_s = mat_rank_mod(rows_s, P)
        expected_drop = math.comb(D - 2, 2)
        check(rk_s == dim and dim - rk_d == expected_drop,
              f"Bivariate D={D}: rk_s={rk_s}/{dim}, drop={dim - rk_d} != {expected_drop}")
        bivar_drops[f"D{D}"] = dim - rk_d

    # Trivariate 2-step dyadic chain (v_t, v_{t+1}, v_{t+2}) for D = 4..8 (35D..165D!)
    trivar_drops: Dict[str, int] = {}
    for D in range(4, 9):
        mon = [(i, j, k) for d in range(D + 1) for i in range(d + 1) for j in range(d - i + 1) for k in [d - i - j]]
        dim = len(mon)
        rows_d = []
        rows_s = []
        for t in range(dim + 2):
            u, v, w = dyad_v[t], dyad_v[t + 1], dyad_v[t + 2]
            pu = [1] * (D + 1); pv = [1] * (D + 1); pw = [1] * (D + 1)
            for e in range(1, D + 1):
                pu[e] = (pu[e - 1] * u) % P
                pv[e] = (pv[e - 1] * v) % P
                pw[e] = (pw[e - 1] * w) % P
            rows_d.append([(pu[i] * pv[j] % P) * pw[k] % P for (i, j, k) in mon])

            su, sv, sw = scr_v[3 * t], scr_v[3 * t + 1], scr_v[3 * t + 2]
            psu = [1] * (D + 1); psv = [1] * (D + 1); psw = [1] * (D + 1)
            for e in range(1, D + 1):
                psu[e] = (psu[e - 1] * su) % P
                psv[e] = (psv[e - 1] * sv) % P
                psw[e] = (psw[e - 1] * sw) % P
            rows_s.append([(psu[i] * psv[j] % P) * psw[k] % P for (i, j, k) in mon])
        rk_d = mat_rank_mod(rows_d, P)
        rk_s = mat_rank_mod(rows_s, P)
        expected = 2 * math.comb(D - 1, 3) - (math.comb(D - 5, 3) if D >= 8 else 0)
        check(rk_s == dim and dim - rk_d == expected,
              f"Trivariate Koszul D={D}: rk_s={rk_s}/{dim}, drop={dim - rk_d} != {expected}")
        trivar_drops[f"D{D}"] = dim - rk_d

    # 4D Mobius Quartet I_mob4 at d = 2, 3, 4 -> drops [6, 22, 53]
    q_chain = []
    cur = Q0
    for _ in range(75):
        q_chain.append(mobius_quartet_coords(cur))
        cur = ec_add(cur, cur)
        if cur is None:
            raise RuntimeError("mob4 cur at infinity")
    mob4_drops: Dict[str, int] = {}
    for d_deg, exp_drop in [(2, 6), (3, 22), (4, 53)]:
        mon = [(a, b, c, e) for s in range(d_deg + 1)
               for a in range(s + 1) for b in range(s - a + 1)
               for c in range(s - a - b + 1) for e in [s - a - b - c]]
        dim = len(mon)
        rows_m = [
            [(pow(z, a, P) * pow(q, b, P) % P) * (pow(t, c, P) * pow(u, e, P) % P) % P for (a, b, c, e) in mon]
            for (z, q, t, u) in q_chain[: dim + 2]
        ]
        rk_m = mat_rank_mod(rows_m, P)
        check(dim - rk_m == exp_drop, f"I_mob4 d={d_deg}: drop={dim - rk_m} != {exp_drop}")
        mob4_drops[f"d{d_deg}"] = dim - rk_m

    # 6D Target-Coupled Chasles-Steiner I_steiner6 at d = 2, 3 -> drops [15, 65] (out of 28, 84)
    xr, yr = Q0
    poles = [
        (3 * xr * xr * inv((-2 * yr) % P)) % P,
        ((ec_mul(1 << 139, G)[1] + yr) * inv(ec_mul(1 << 139, G)[0] - xr)) % P,  # type: ignore[index]
        ((ec_phi(Q0)[1] + yr) * inv(ec_phi(Q0)[0] - xr)) % P,
        ((ec_mul((1 << 144) + 17, G)[1] + yr) * inv(ec_mul((1 << 144) + 17, G)[0] - xr)) % P,  # type: ignore[index]
    ]
    st6_pts = []
    cur_r = G
    for _ in range(90):
        if cur_r is None:
            raise RuntimeError("cur_r at infinity")
        R1 = ec_add(Q0, ec_neg(cur_r))
        if R1 is None:
            raise RuntimeError("st6 R1 at infinity")
        lm = ((R1[1] - cur_r[1]) * inv(R1[0] - cur_r[0])) % P
        st6_pts.append((lm, (xr + yr * inv(lm)) % P, inv(lm - poles[0]), inv(lm - poles[1]),
                        inv(lm - poles[2]), inv(lm - poles[3])))
        cur_r = ec_add(cur_r, cur_r)
    st6_drops: Dict[str, int] = {}
    for d_deg, exp_drop in [(2, 15), (3, 65)]:
        mon6: List[Tuple[int, ...]] = []
        def gen6(rem: int, idx: int, cur_t: List[int]) -> None:
            if idx == 5:
                mon6.append(tuple(cur_t + [rem]))
                return
            for v in range(rem + 1):
                cur_t.append(v)
                gen6(rem - v, idx + 1, cur_t)
                cur_t.pop()
        for s in range(d_deg + 1):
            gen6(s, 0, [])
        dim = len(mon6)
        rows6 = []
        for pt6 in st6_pts[: dim + 2]:
            row = []
            for e in mon6:
                val = 1
                for k_i in range(6):
                    if e[k_i]:
                        val = (val * pow(pt6[k_i], e[k_i], P)) % P
                row.append(val)
            rows6.append(row)
        rk6 = mat_rank_mod(rows6, P)
        check(dim - rk6 == exp_drop, f"I_steiner6 d={d_deg}: drop={dim - rk6} != {exp_drop}")
        st6_drops[f"d{d_deg}"] = dim - rk6

    return {
        "bivariate_dyadic_drops_D4_to_D11": bivar_drops,
        "trivariate_koszul_drops_D4_to_D8": trivar_drops,
        "mobius_quartet_4d_drops": mob4_drops,
        "chasles_steiner_6d_drops": st6_drops,
    }


def suite_e_semaev_7_over_60_and_step0_phase() -> Dict[str, object]:
    """Suite E: Exact-integer LLL phase transitions on live 256-bit secp256k1:
    4D Step-0 transition (1/4), 15D Semaev S_3 (7/60), Crandall 8-limb det = p,
    and exact-scope 0-sheet LG2D projective bit-length gap."""
    # 1. 4D Step-0 exact-integer LLL phase transition around 1/4 = 0.25
    C0 = ec_mul(3 * (1 << 138), G)
    S0 = ec_add(G, G)
    if C0 is None or S0 is None:
        raise RuntimeError("C0/S0 at infinity")
    xp, yp = C0
    sx, sy = S0
    lam0 = ((yp - sy) * inv(xp - sx)) % P

    step0_results: Dict[str, bool] = {}
    for beta_u in (0.15, 0.22, 0.30, 1.00):
        ubits = int(round(beta_u * 256))
        U = 1 << ubits
        dx = xp & (U - 1)
        dl = lam0 & (U - 1)
        x_hi = xp - dx
        l_hi = lam0 - dl
        c0 = ((x_hi - sx) * l_hi - (yp - sy)) % P
        c1 = l_hi % P
        c2 = (x_hi - sx) % P
        check((c0 + c1 * dx + c2 * dl + dx * dl) % P == 0, "Step-0 congruence")
        W = U * U
        basis = [[W, 0, 0, (-c0) % P], [0, U, 0, (-c1) % P], [0, 0, U, (-c2) % P], [0, 0, 0, P]]
        red = exact_lll(basis)
        t_vec = [W, dx * U, dl * U, dx * dl]
        rec = any(r == t_vec or r == [-x for x in t_vec] for r in red)
        step0_results[f"beta_{beta_u:.2f}"] = rec
    check(step0_results["beta_0.15"] and step0_results["beta_0.22"], "Step-0 below 1/4 must recover")
    check((not step0_results["beta_0.30"]) and (not step0_results["beta_1.00"]), "Step-0 above 1/4 must fail")

    # 2. 15D (m=2) Symmetric Semaev S_3(e1, e2; x_Q) exact-integer LLL phase transition at 7/60 = 0.1167
    semaev_results: Dict[str, Dict[str, object]] = {}
    mon15 = [(i, j) for d in range(5) for i in range(d + 1) for j in [d - i]]
    sum_b_exp = sum(a + 2 * b for (a, b) in mon15)
    check(sum_b_exp == 60, f"Expected sum_b_exp=60, got {sum_b_exp}")

    def mul2(A_p: Dict[Tuple[int, int], int], B_p: Dict[Tuple[int, int], int]) -> Dict[Tuple[int, int], int]:
        R: Dict[Tuple[int, int], int] = {}
        for (i1, j1), c1 in A_p.items():
            for (i2, j2), c2 in B_p.items():
                R[(i1 + i2, j1 + j2)] = R.get((i1 + i2, j1 + j2), 0) + c1 * c2
        return R

    for beta in (0.08, 0.11, 0.14, 0.50):
        bits = int(round(beta * 256))
        B = 1 << bits
        P1 = find_point_from_x((3 * B) // 4 + 17)
        P2 = find_point_from_x((5 * B) // 8 + 91)
        Q = ec_add(P1, P2)
        if Q is None:
            raise RuntimeError("Semaev Q at infinity")
        xQ = Q[0]
        e1_t, e2_t = P1[0] + P2[0], P1[0] * P2[0]
        f_p = {
            (0, 0): (-28 * xQ) % P, (1, 0): (-28) % P, (0, 1): (-4 * xQ * xQ) % P,
            (2, 0): (xQ * xQ) % P, (1, 1): (-2 * xQ) % P, (0, 2): 1,
        }
        f2_p = mul2(f_p, f_p)
        raw_polys: List[Dict[Tuple[int, int], int]] = []
        for i, j in mon15:
            if j < 2:
                raw_polys.append({(i, j): P * P})
        for d in range(3):
            for i in range(d + 1):
                j = d - i
                if j < 2:
                    raw_polys.append({(i + a, j + b): P * c for (a, b), c in f_p.items()})
        raw_polys.append(f2_p)
        check(len(raw_polys) == 15, "15D Semaev basis")
        E1, E2 = 2 * B, B * B
        scales = [(E1 ** a) * (E2 ** b) for (a, b) in mon15]
        basis = [[rp.get(mk, 0) * scales[col] for col, mk in enumerate(mon15)] for rp in raw_polys]
        red = exact_lll(basis)
        z_top3 = 0
        norm_top3 = []
        for r_idx in range(3):
            vec = red[r_idx]
            norm2 = sum(v * v for v in vec)
            norm_top3.append(round(0.5 * math.log2(max(1, norm2)), 2))
            unsc = [vec[col] // scales[col] for col in range(15)]
            val = sum(unsc[col] * (e1_t ** a) * (e2_t ** b) for col, (a, b) in enumerate(mon15))
            check(val % (P * P) == 0, "Semaev mod p^2 congruence")
            if val == 0 and any(unsc):
                z_top3 += 1
        semaev_results[f"beta_{beta:.2f}"] = {
            "root_bits": bits,
            "zero_over_z_top3": z_top3,
            "top3_norm_bits": norm_top3,
        }
    check(semaev_results["beta_0.08"]["zero_over_z_top3"] == 3 and semaev_results["beta_0.11"]["zero_over_z_top3"] == 3,
          "Semaev S_3 below 7/60 must yield 3/3 exact Z-zeros")
    check(semaev_results["beta_0.14"]["zero_over_z_top3"] == 0 and semaev_results["beta_0.50"]["zero_over_z_top3"] == 0,
          "Semaev S_3 above 7/60 must drop to 0/3")

    # 3. Crandall 8-limb radix-2^32 folding lattice determinant = P + 0-sheet LG2D projective bit gap
    # Carry rows: (-2^32, 1, 0...), plus final wrap row (-977, -1, 0..0, 2^32) -> exact |det| = 2^256 - 2^32 - 977 = P!
    B32 = 1 << 32
    crandall_mat = [[0] * 8 for _ in range(8)]
    for i in range(7):
        crandall_mat[i][i] = -B32
        crandall_mat[i][i + 1] = 1
    crandall_mat[7][0] = -977
    crandall_mat[7][1] = -1
    crandall_mat[7][7] = B32
    # Exact determinant via Bareiss integer elimination
    def exact_det(M_in: List[List[int]]) -> int:
        M = [list(r) for r in M_in]
        n = len(M)
        sign = 1
        prev = 1
        for k in range(n - 1):
            if M[k][k] == 0:
                for r in range(k + 1, n):
                    if M[r][k] != 0:
                        M[k], M[r] = M[r], M[k]
                        sign = -sign
                        break
            piv = M[k][k]
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) // prev
            prev = piv
        return sign * M[n - 1][n - 1]

    det_crandall = exact_det(crandall_mat)
    check(det_crandall == -P, f"Crandall 8-limb det mismatch: {det_crandall} != -P")

    # 0-sheet LG2D projective bit-length check on 5 live curve steps (confirming >= 740b volume vs 112b capacity)
    proj_bits_list: List[int] = []
    for exp_b in (139, 144, 149, 154, 159):
        QB = ec_mul((1 << exp_b) + 0x123456789ABCDEF, G)
        if QB is None:
            raise RuntimeError("QB at infinity")
        QB1 = ec_add(QB, G)
        if QB1 is None:
            raise RuntimeError("QB1 at infinity")
        r0, s0 = lg2d(inv(QB[0]))
        r1, s1 = lg2d(inv(QB1[0]))
        U = abs(r0 * s1 + r1 * s0)
        V = abs(r0 * r1)
        W = abs(s0 * s1)
        proj_bits_list.append(U.bit_length() + V.bit_length() + W.bit_length())
    check(min(proj_bits_list) >= 740, f"Unexpectedly small 0-sheet projective volume: {proj_bits_list}")

    return {
        "step0_4d_lll_phase": step0_results,
        "semaev_15d_s3_phase": semaev_results,
        "crandall_8limb_det_equals_neg_p": (det_crandall == -P),
        "zero_sheet_lg2d_projective_bits_5rungs": proj_bits_list,
    }


def main() -> None:
    t0 = time.perf_counter()
    res_a = suite_a_symmetric_conic_and_pell_torus()
    res_b = suite_b_twisted_cubic_dual_vieta_and_staircase()
    res_c = suite_c_mobius_quartet_and_chasles_steiner()
    res_d = suite_d_koszul_and_pencil_syzygy_ranks()
    res_e = suite_e_semaev_7_over_60_and_step0_phase()
    elapsed = round(time.perf_counter() - t0, 3)

    receipt = {
        "status": "PASS",
        "elapsed_seconds": elapsed,
        "suite_a_symmetric_conic_and_pell_torus": res_a,
        "suite_b_twisted_cubic_dual_vieta_and_staircase": res_b,
        "suite_c_mobius_quartet_and_chasles_steiner": res_c,
        "suite_d_koszul_and_pencil_syzygy_ranks": res_d,
        "suite_e_semaev_7_over_60_and_step0_phase": res_e,
    }
    out_path = Path(__file__).resolve().parent / "dual_vieta_conics_pell_torus_semaev_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"PASS: all 5 suites verified on live 256-bit secp256k1 in {elapsed}s")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
