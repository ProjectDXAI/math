#!/usr/bin/env python3
"""Exact-cyclotomic computational verification suite for Paper XXIII (quartic_octic_j1728).

Certifies the symbolic polynomial identities, finite-field character-sum censuses,
Howe-Zhu (2002) Theorem 6 simplicity witnesses, half-normalized Clebsch transvectant
invariants, and sequential O(p) Cartier-Manin recurrence checks accompanying:
  "Quartic and Octic Character Autocorrelations on Elliptic Curves with j = 1728"

Verification discipline:
  - ZERO floating-point roots of unity (exact arithmetic in Z, Z[i] ~= Z^2, and
    Z[zeta_8] = Z[z]/(z^4 + 1) ~= Z^4).
  - Exhaustive checks across both square D (including D = 1, 2 at p == 1 mod 8,
    where (2/p) = +1) and genuinely nonsquare D (including least nonresidue D_nr(p)).
  - Explicit verification of the Theorem 3.1 repeated-root exception at
    p = 5, D = 1, Q = (2, 0) (and all b = 0 nonsquare-abscissa shifts).
  - Rigorous Howe-Zhu (2002) Theorem 6 absolute-simplicity census, including
    L(H_{Q, r}, T) == L(H_{Q, -r}, T), Clebsch transvectant non-isomorphism at
    p = 41, D = 2, Q = (9, 3), and splitting certificates for p = 41, D = 2, Q = (21, 18)
    (d = 2) and p = 41, D = 3, Q = (18, 8) (d = 4).
  - Sequential O(p) zero-pole-crossing 4-term Cartier-Manin recurrence checks for both
    (a/p) = +1 and (a/p) = -1 (with parity-halved Weil lifting for p > 64 and naive
    lifting for p > 256).
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import time

VERIFIER_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = VERIFIER_DIR / "quartic_octic_j1728_receipt.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ============================================================================
# 1. Exact Sparse Multivariate Polynomial Ring over Z (Zero External Deps)
# ============================================================================

class ZPoly:
    """Exact multivariate polynomial over Z represented as {monomial_tuple: coeff}."""

    __slots__ = ("nvars", "terms")

    def __init__(self, nvars: int, terms: dict[tuple[int, ...], int] | None = None) -> None:
        self.nvars = nvars
        self.terms: dict[tuple[int, ...], int] = {}
        if terms:
            for k, v in terms.items():
                if v != 0:
                    self.terms[k] = v

    @staticmethod
    def const(nvars: int, c: int) -> ZPoly:
        return ZPoly(nvars, {(0,) * nvars: c} if c != 0 else {})

    @staticmethod
    def var(nvars: int, idx: int) -> ZPoly:
        exps = [0] * nvars
        exps[idx] = 1
        return ZPoly(nvars, {tuple(exps): 1})

    def __eq__(self, other: object) -> bool:
        if isinstance(other, int):
            return self == ZPoly.const(self.nvars, other)
        if not isinstance(other, ZPoly):
            return False
        return self.nvars == other.nvars and self.terms == other.terms

    def __neg__(self) -> ZPoly:
        return ZPoly(self.nvars, {k: -v for k, v in self.terms.items()})

    def __add__(self, other: ZPoly | int) -> ZPoly:
        if isinstance(other, int):
            other = ZPoly.const(self.nvars, other)
        out = dict(self.terms)
        for k, v in other.terms.items():
            nv = out.get(k, 0) + v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return ZPoly(self.nvars, out)

    def __radd__(self, other: int) -> ZPoly:
        return self + other

    def __sub__(self, other: ZPoly | int) -> ZPoly:
        if isinstance(other, int):
            other = ZPoly.const(self.nvars, other)
        return self + (-other)

    def __rsub__(self, other: int) -> ZPoly:
        return ZPoly.const(self.nvars, other) - self

    def __mul__(self, other: ZPoly | int) -> ZPoly:
        if isinstance(other, int):
            if other == 0:
                return ZPoly(self.nvars)
            return ZPoly(self.nvars, {k: v * other for k, v in self.terms.items()})
        out: dict[tuple[int, ...], int] = {}
        for k1, v1 in self.terms.items():
            for k2, v2 in other.terms.items():
                km = tuple(a + b for a, b in zip(k1, k2))
                nv = out.get(km, 0) + v1 * v2
                if nv == 0:
                    out.pop(km, None)
                else:
                    out[km] = nv
        return ZPoly(self.nvars, out)

    def __rmul__(self, other: int) -> ZPoly:
        return self * other

    def __pow__(self, e: int) -> ZPoly:
        require(e >= 0, "Negative exponent in ZPoly")
        res = ZPoly.const(self.nvars, 1)
        base = self
        n = e
        while n > 0:
            if n & 1:
                res = res * base
            base = base * base
            n >>= 1
        return res

    def reduce_var_sq(self, var_idx: int, replacement: ZPoly) -> ZPoly:
        """Reduce variable `var_idx` modulo `var^2 = replacement`."""
        changed = True
        cur = self
        while changed:
            changed = False
            acc = ZPoly(self.nvars)
            for mon, coeff in cur.terms.items():
                e = mon[var_idx]
                if e >= 2:
                    changed = True
                    q, rem = divmod(e, 2)
                    new_mon = list(mon)
                    new_mon[var_idx] = rem
                    acc = acc + ZPoly(self.nvars, {tuple(new_mon): coeff}) * (replacement ** q)
                else:
                    acc = acc + ZPoly(self.nvars, {mon: coeff})
            cur = acc
        return cur

    def coeffs_in_var(self, var_idx: int, deg: int) -> list[ZPoly]:
        """Extract [c_0, c_1, ..., c_deg] as ZPolys with var_idx set to exponent 0."""
        out = [ZPoly(self.nvars) for _ in range(deg + 1)]
        for mon, coeff in self.terms.items():
            e = mon[var_idx]
            require(e <= deg, f"Degree {e} exceeds expected {deg}")
            base_mon = list(mon)
            base_mon[var_idx] = 0
            out[e] = out[e] + ZPoly(self.nvars, {tuple(base_mon): coeff})
        return out


def poly_det_bareiss(mat: list[list[ZPoly]], nvars: int) -> ZPoly:
    """Exact fraction-free determinant over Z[x_1, ..., x_k] via Bareiss/Laplace for small n."""
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    memo: dict[tuple[int, int], ZPoly] = {}

    def rec(row: int, mask: int) -> ZPoly:
        if row == n:
            return ZPoly.const(nvars, 1)
        key = (row, mask)
        if key in memo:
            return memo[key]
        total = ZPoly(nvars)
        sign = 1
        for col in range(n):
            if not (mask & (1 << col)):
                entry = mat[row][col]
                if entry.terms:
                    sub = rec(row + 1, mask | (1 << col))
                    total = total + (entry * sub if sign == 1 else -(entry * sub))
                sign = -sign
        memo[key] = total
        return total

    return rec(0, 0)


def sylvester_discriminant(coeffs_asc: list[ZPoly], nvars: int) -> ZPoly:
    """Compute Sylvester resultant Res(f, f') for f(s) = sum_{i=0}^d c_i s^i."""
    d = len(coeffs_asc) - 1
    f_desc = list(reversed(coeffs_asc))  # [c_d, ..., c_0]
    fp_desc = [coeffs_asc[i] * i for i in range(d, 0, -1)]  # [d*c_d, ..., c_1]
    size = 2 * d - 1
    zero = ZPoly(nvars)
    mat = [[zero for _ in range(size)] for _ in range(size)]
    for r in range(d - 1):
        for j, c in enumerate(f_desc):
            mat[r][r + j] = c
    for r in range(d):
        for j, c in enumerate(fp_desc):
            mat[d - 1 + r][r + j] = c
    return poly_det_bareiss(mat, nvars)


# ============================================================================
# 2. Exact Cyclotomic Rings Z[i] and Z[zeta_8] (ZERO FLOATS)
# ============================================================================

Zi = tuple[int, int]
Z8 = tuple[int, int, int, int]

ZI_POW: tuple[Zi, ...] = ((1, 0), (0, 1), (-1, 0), (0, -1))
Z8_POW: tuple[Z8, ...] = (
    (1, 0, 0, 0),
    (0, 1, 0, 0),
    (0, 0, 1, 0),
    (0, 0, 0, 1),
    (-1, 0, 0, 0),
    (0, -1, 0, 0),
    (0, 0, -1, 0),
    (0, 0, 0, -1),
)
Z8_SQRT2: Z8 = (0, 1, 0, -1)  # zeta_8 - zeta_8^3 = sqrt(2)


def zi_add(u: Zi, v: Zi) -> Zi:
    return (u[0] + v[0], u[1] + v[1])


def zi_conj(u: Zi) -> Zi:
    return (u[0], -u[1])


def zi_mul(u: Zi, v: Zi) -> Zi:
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def z8_add(u: Z8, v: Z8) -> Z8:
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2], u[3] + v[3])


def z8_conj(u: Z8) -> Z8:
    return (u[0], -u[3], -u[2], -u[1])


def z8_scale(s: int, u: Z8) -> Z8:
    return (s * u[0], s * u[1], s * u[2], s * u[3])


def z8_mul(u: Z8, v: Z8) -> Z8:
    return (
        u[0] * v[0] - u[1] * v[3] - u[2] * v[2] - u[3] * v[1],
        u[0] * v[1] + u[1] * v[0] - u[2] * v[3] - u[3] * v[2],
        u[0] * v[2] + u[1] * v[1] + u[2] * v[0] - u[3] * v[3],
        u[0] * v[3] + u[1] * v[2] + u[2] * v[1] + u[3] * v[0],
    )


def z8_norm_sq_twice(u: Z8) -> tuple[int, int]:
    """Return (c0, c1) such that u * conj(u) = c0 + c1 * (zeta_8 - zeta_8^3) = c0 + c1 * sqrt(2)."""
    prod = z8_mul(u, z8_conj(u))
    require(prod[2] == 0 and prod[3] == -prod[1], f"Non-real norm {prod}")
    return (prod[0], prod[1])


# ============================================================================
# 3. Finite-Field & Elliptic-Curve Primitives over F_p
# ============================================================================

def is_prime(n: int) -> bool:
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


def is_perfect_square(n: int) -> bool:
    if n < 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def primitive_root(p: int) -> int:
    phi = p - 1
    factors: list[int] = []
    m = phi
    d = 2
    while d * d <= m:
        if m % d == 0:
            factors.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        factors.append(m)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    raise RuntimeError(f"No primitive root mod {p}")


def build_field_tables(p: int) -> tuple[int, list[int], list[int], list[int], int]:
    g = primitive_root(p)
    dlog = [-1] * p
    cur = 1
    for e in range(p - 1):
        dlog[cur] = e
        cur = (cur * g) % p
    leg = [0] * p
    for x in range(1, p):
        leg[x] = 1 if (dlog[x] % 2 == 0) else -1
    inv = [0] * p
    for x in range(1, p):
        inv[x] = pow(x, p - 2, p)
    d_nr = next(x for x in range(2, p) if leg[x] == -1)
    return g, dlog, leg, inv, d_nr


def ec_add(P: tuple[int, int] | None, Q: tuple[int, int] | None, D: int, p: int, inv: list[int]) -> tuple[int, int] | None:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + D) % p) * inv[(2 * y1) % p] % p
    else:
        lam = ((y2 - y1) % p) * inv[(x2 - x1) % p] % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def enumerate_curve_points(D: int, p: int, leg: list[int]) -> list[tuple[int, int]]:
    sqrt_map: dict[int, int] = {0: 0}
    for y in range(1, (p + 1) // 2):
        sqrt_map[(y * y) % p] = y
    pts: list[tuple[int, int]] = []
    for x in range(p):
        rhs = (x * x * x + D * x) % p
        if rhs == 0:
            pts.append((x, 0))
        elif leg[rhs] == 1:
            y = sqrt_map[rhs]
            pts.append((x, y))
            pts.append((x, p - y))
    return pts


def trace_weierstrass_u(u_mod: int, D: int, p: int, leg: list[int]) -> int:
    """Compute a_p(E) = -sum_{Z in F_p} ((Z^3 + u Z^2 + D Z)/p) for W^2 = Z^3 + u Z^2 + D Z."""
    s = 0
    for z in range(1, p):
        rhs = (z * (z * z + u_mod * z + D)) % p
        s += leg[rhs]
    return -s


def trace_hyperelliptic_odd(coeffs_asc: list[int], p: int, leg: list[int]) -> int:
    """For odd-degree separable Y^2 = f(t) over F_p, a_p(C) = p + 1 - #C(F_p) = -sum_{t in F_p} (f(t)/p)."""
    s = 0
    for t in range(p):
        val = 0
        for c in reversed(coeffs_asc):
            val = (val * t + c) % p
        s += leg[val]
    return -s


# ============================================================================
# 4. Gate 1: Exact Symbolic Ring & Discriminant Identities over Z
# ============================================================================

def run_gate1_symbolic_identities() -> dict[str, object]:
    t0 = time.perf_counter()
    checks_passed = 0

    def check_eq(cond: bool, msg: str) -> None:
        nonlocal checks_passed
        require(cond, msg)
        checks_passed += 1

    # Variables: 0:x, 1:y, 2:a, 3:b, 4:D, 5:s
    nv = 6
    x, y, a, b, D, s = [ZPoly.var(nv, i) for i in range(nv)]
    y2_rep = x ** 3 + D * x
    b2_rep = a ** 3 + D * a

    def mod_curve(poly: ZPoly) -> ZPoly:
        return poly.reduce_var_sq(1, y2_rep).reduce_var_sq(3, b2_rep)

    # 1. Dual-chart identity and rational-square chord & tangent-doubling identities
    check_eq(mod_curve((a * y + b * x) * (a * y - b * x) - a * x * (x - a) * (a * x - D)) == 0,
             "Dual-chart identity failed")
    check_eq(mod_curve(((y - b) ** 2 - (x + a) * (x - a) ** 2) * (a * y + b * x) ** 2
                       - a * x * (x - a) ** 2 * (a * x - D) ** 2) == 0,
             "Cleared rational-square chord identity failed")
    check_eq(mod_curve((3 * a ** 2 + D) ** 2 - 8 * a * b ** 2 - (a ** 2 - D) ** 2) == 0,
             "Tangent-doubling x(2Q) numerator identity failed")
    check_eq(a * (4 * a * b ** 2) * (a ** 2 - D) ** 2 == (a ** 2 - D) ** 2 * (2 * a * b) ** 2,
             "Tangent-doubling g_Q(Q)^2/a match failed")

    # 2. Fiber (a*x - D) elimination and F_4 discriminant:
    #    F_4(s) = a^2 s^4 - 4 a b s^3 + 6 a^3 s^2 - 4 a^2 b s + a^4 = a^2 G_4(s)
    #    where monic G_4(s) has Disc_s(G_4) = -16384 * D^3, so Disc_s(F_4) = -16384 * a^12 * D^3
    #    and Res_s(F_4, F_4') = (-1)^(4*3/2) * (a^2) * Disc_s(F_4) = -16384 * a^14 * D^3.
    m_s = a * s ** 2 - 2 * b * s + a ** 2
    check_eq(mod_curve(a ** 2 * (x ** 3 + D * x) - ((a * s - b) * x - D * s) ** 2
                       - (a * x - D) * (a * x ** 2 - m_s * x + D * s ** 2)) == 0,
             "Fiber (a*x - D) elimination failed")

    F4 = m_s ** 2 - 4 * a * D * s ** 2
    F4_coeffs = F4.coeffs_in_var(5, 4)
    res_F4 = mod_curve(sylvester_discriminant(F4_coeffs, nv))
    expected_res_F4 = (a ** 2) * (-16384 * (a ** 12) * (D ** 3))
    check_eq(res_F4 == expected_res_F4, f"Disc(F_4) mismatch: got {res_F4.terms}")

    # Weighted palindrome s^4 F_4(a/s) = a^2 F_4(s)
    F4_pal = (a ** 3 - 2 * a * b * s + a ** 2 * s ** 2) ** 2 - 4 * a ** 3 * D * s ** 2
    check_eq(F4_pal == (a ** 2) * F4, "F_4 weighted palindrome failed")

    # 3. Quartic Jacobi & dual 2-isogeny identities + Octic Klein-four & g_5 discriminant
    # Variables: 0:r, 1:beta, 2:t, 3:u
    r, beta, t, uv = [ZPoly.var(4, i) for i in range(4)]
    av = r ** 2
    Dv = beta ** 2 - av ** 2
    bv_rep = r * beta  # b = r * beta => b^2 = a*(a^2 + D)
    up = 2 * (av + beta)
    um = 2 * (av - beta)
    check_eq(up ** 2 - 4 * av * up - 4 * Dv == 0, "u_+ quadratic parameter equation failed")
    check_eq(um ** 2 - 4 * av * um - 4 * Dv == 0, "u_- quadratic parameter equation failed")
    check_eq(up * um == -4 * Dv, "u_+ * u_- = -4D Vieta relation failed")
    check_eq(up + um == 4 * av, "u_+ + u_- = 4a Vieta relation failed")

    # g_5(t) = t * ((a*r*(t^2 - 4*t + 2) - 2*b)^2 - 4*a*D) discriminant via h_4 discriminant:
    h4 = (av * r * (t ** 2 - 4 * t + 2) - 2 * bv_rep) ** 2 - 4 * av * Dv
    h4_coeffs = h4.coeffs_in_var(2, 4)
    res_h4 = sylvester_discriminant(h4_coeffs, 4)
    check_eq(res_h4 == (r ** 6) * (32768 * (r ** 26) * (beta + av) * (Dv ** 2)),
             "Octic quartic factor h_4 discriminant mismatch")
    check_eq(h4_coeffs[0] == 8 * av * r * (av * r - bv_rep), "h_4(0) factorization mismatch")
    check_eq((av * r - bv_rep) * (av * r + bv_rep) == -av * Dv, "h_4(0) nonvanishing norm mismatch")

    # Generic non-isomorphism Clebsch transvectant identity R(u) = I_2^2 / I_4 (u = beta / a):
    # Setting beta = a*u => b = r^3*u, D = r^4*(u^2 - 1), Clebsch half-normalized invariants satisfy:
    #   I_2 = (-2/5) r^12 (u + 1)(u + 7),
    #   I_4 = (64/5625) r^24 (u + 1)(3 u^3 + 95 u^2 + 169 u + 117),
    #   R(u) - R(-u) = -1125 u (5 u^4 + 342 u^2 - 91) / (4 D_+(u) D_-(u)).
    h4_u = ((t ** 2 - 4 * t + 2) - 2 * uv) ** 2 - 4 * (uv ** 2 - 1)  # factored out r^6
    h4_u_c = h4_u.coeffs_in_var(2, 4)
    # Scaled binomial coefficients 60*A_i (clearing 6, 15, 20): a_0=0, a_1..a_6 = h4_u_c[4..0], 0
    # Wait: g_5(t) = t * h_4(t) has g5[5..0] = h4[4..0], 0 => a_1..a_5 = h4[4..0], a_6 = 0!
    A60 = [
        ZPoly(4),
        10 * h4_u_c[4],
        4 * h4_u_c[3],
        3 * h4_u_c[2],
        4 * h4_u_c[1],
        10 * h4_u_c[0],
        ZPoly(4),
    ]
    I2_3600 = A60[0] * A60[6] - 6 * A60[1] * A60[5] + 15 * A60[2] * A60[4] - 10 * (A60[3] ** 2)
    check_eq(I2_3600 == -1440 * (uv + 1) * (uv + 7), "Symbolic Clebsch I_2(u) identity failed")
    # Also compute exact 3600 * (F, F)_4 -> 720000^2 * I_4(u) over Z[u] to certify I_4(u) symbolically:
    def qmul_z(p1: tuple[ZPoly, ZPoly, ZPoly], p2: tuple[ZPoly, ZPoly, ZPoly]) -> list[ZPoly]:
        return [
            p1[0] * p2[0],
            p1[0] * p2[1] + p1[1] * p2[0],
            p1[0] * p2[2] + p1[1] * p2[1] + p1[2] * p2[0],
            p1[1] * p2[2] + p1[2] * p2[1],
            p1[2] * p2[2],
        ]
    qf0 = (A60[0], 2 * A60[1], A60[2])
    qf1 = (A60[1], 2 * A60[2], A60[3])
    qf2 = (A60[2], 2 * A60[3], A60[4])
    qf3 = (A60[3], 2 * A60[4], A60[5])
    qf4 = (A60[4], 2 * A60[5], A60[6])
    psi3600 = [2 * qmul_z(qf0, qf4)[k] - 8 * qmul_z(qf1, qf3)[k] + 6 * qmul_z(qf2, qf2)[k] for k in range(5)]
    # Clear denominators 4, 6 with factor 12: P_12_3600 = [12*psi0, 3*psi1, 2*psi2, 3*psi3, 12*psi4]
    P_sc = [12 * psi3600[0], 3 * psi3600[1], 2 * psi3600[2], 3 * psi3600[3], 12 * psi3600[4]]
    I4_sc = P_sc[0] * P_sc[4] - 4 * P_sc[1] * P_sc[3] + 3 * (P_sc[2] ** 2)
    # 12^2 * 60^4 * (64 / 5625) = 144 * 12960000 * 64 / 5625 = 21233664
    check_eq(I4_sc == 21233664 * (uv + 1) * (3 * uv ** 3 + 95 * uv ** 2 + 169 * uv + 117),
             "Symbolic Clebsch I_4(u) identity failed")
    # Exact numerator identity for R(u) - R(-u):
    N_pos = 225 * (uv + 1) * ((uv + 7) ** 2)
    D_pos = 16 * (3 * uv ** 3 + 95 * uv ** 2 + 169 * uv + 117)
    N_neg = 225 * (-uv + 1) * ((-uv + 7) ** 2)
    D_neg = 16 * (-3 * uv ** 3 + 95 * uv ** 2 - 169 * uv + 117)
    check_eq(N_pos * D_neg - N_neg * D_pos == 72000 * uv * (5 * uv ** 4 + 342 * uv ** 2 - 91),
             "Generic Clebsch R(u) - R(-u) numerator identity failed")

    # 4. Howe-Zhu Frobenius polynomial splittings for d = 2 and d = 4
    a1, a2, q, T = [ZPoly.var(4, i) for i in range(4)]

    def frob(c1: ZPoly, c2: ZPoly, qq: ZPoly, varT: ZPoly) -> ZPoly:
        return varT ** 4 - c1 * varT ** 3 + c2 * varT ** 2 - qq * c1 * varT + qq ** 2

    s1 = a1 ** 2 - 2 * a2
    s2 = a2 ** 2 - 2 * q * a1 ** 2 + 2 * q ** 2
    check_eq(frob(a1, a2, q, T) * frob(a1, a2, q, -T) == frob(s1, s2, q ** 2, T ** 2),
             "Quadratic Frobenius product P(T)P(-T) = P_2(T^2) failed")
    z0 = ZPoly.const(4, 0)
    check_eq(frob(-2 * a2, a2 ** 2 + 2 * q ** 2, q ** 2, T) == (T ** 2 + a2 * T + q ** 2) ** 2,
             "Howe-Zhu d=2 splitting identity failed")
    c2_d4 = a2 ** 2 - 4 * q * a2 + 2 * q ** 2
    check_eq(frob(z0 - 2 * c2_d4, c2_d4 ** 2 + 2 * q ** 4, q ** 4, T) == (T ** 2 + c2_d4 * T + q ** 4) ** 2,
             "Howe-Zhu d=4 splitting identity failed")

    return {
        "status": "PASS",
        "disc_F4_formula": "-16384 * a^12 * D^3 (monic G_4 = F_4/a^2 has Disc = -16384 * D^3)",
        "disc_h4_formula": "32768 * r^26 * (beta + r^2) * D^2 (divides 32768 * r^26 * D^3)",
        "generic_clebsch_ratio_formula": "225*(u+1)*(u+7)^2 / (16*(3*u^3 + 95*u^2 + 169*u + 117))",
        "identities_verified": checks_passed,
        "wall_sec": round(time.perf_counter() - t0, 4),
    }


# ============================================================================
# 5. Gate 2: Exhaustive Quartic & Quadratic Audit + p=5 Counterexample
# ============================================================================

def eval_quartic_direct(
    Q: tuple[int, int], D: int, p: int, pts: list[tuple[int, int]],
    dlog: list[int], inv: list[int], chi4_gen_idx: int,
) -> Zi:
    """Direct exact sum A_4^{(D)}(Q) in Z[i] using chi_4(g) = i^{chi4_gen_idx}."""
    acc: Zi = (0, 0)
    negQ = (Q[0], (-Q[1]) % p)
    for P in pts:
        xP = P[0]
        if xP == 0 or P == negQ:
            continue
        PQ = ec_add(P, Q, D, p, inv)
        require(PQ is not None, "Unexpected infinity for P != -Q")
        xPQ = PQ[0]
        if xPQ == 0:
            continue
        eP = (chi4_gen_idx * (dlog[xP] & 3)) & 3
        ePQ = (-chi4_gen_idx * (dlog[xPQ] & 3)) & 3
        acc = zi_add(acc, zi_mul(ZI_POW[eP], ZI_POW[ePQ]))
    return acc


def eval_quadratic_direct(
    Q: tuple[int, int], D: int, p: int, pts: list[tuple[int, int]],
    leg: list[int], inv: list[int],
) -> int:
    acc = 0
    negQ = (Q[0], (-Q[1]) % p)
    for P in pts:
        if P[0] == 0 or P == negQ:
            continue
        PQ = ec_add(P, Q, D, p, inv)
        require(PQ is not None, "Unexpected infinity")
        acc += leg[P[0]] * leg[PQ[0]]
    return acc


def run_gate2_quartic_and_counterexample() -> dict[str, object]:
    t0 = time.perf_counter()
    primes_1mod4 = [p for p in range(5, 128) if is_prime(p) and p % 4 == 1]
    total_shifts = 0
    t2_shifts = 0
    square_a_shifts = 0
    nonsquare_a_shifts = 0
    repeated_root_nonsquare_exceptions = 0
    order2_square_a = 0
    twoQ_eq_T2_shifts = 0
    threeQ_eq_T2_ramified_pole_shifts = 0

    counterexample_record: dict[str, object] = {}

    for p in primes_1mod4:
        _, dlog, leg, inv, d_nr = build_field_tables(p)
        if p <= 41:
            d_list = list(range(1, p))
        else:
            d_set = {1 % p, 2 % p, 3 % p, 5 % p, 7 % p, d_nr}
            d_list = sorted(d for d in d_set if d != 0)
        # Ensure BOTH square and nonsquare D are tested at every prime!
        require(any(leg[d] == 1 for d in d_list) and any(leg[d] == -1 for d in d_list),
                f"Missing square or nonsquare D at p={p}")

        sqrt_all: dict[int, list[int]] = {}
        for r in range(1, p):
            sqrt_all.setdefault((r * r) % p, []).append(r)

        for D in d_list:
            pts = enumerate_curve_points(D, p, leg)
            for Q in pts:
                a, b = Q
                total_shifts += 1
                # Quadratic check:
                # For Q = T_2 = (0,0), x(P + T_2) = D / x(P), so chi_2(x(P)) chi_2(x(P+T_2)) = chi_2(D)
                # across all (#E_D - 2) points P not in {O, T_2}, and
                # A_4(T_2) = conj(chi_4(D)) * sum_{P not in {O, T_2}} chi_2(x(P)) = conj(chi_4(D)) * (-1 - chi_2(D)).
                # For Q = (a,b) with a != 0, x(P)/x(P+Q) = (1/a)*square, and the four excluded points
                # {O, T_2, -Q, T_2 - Q} are always pairwise distinct (even when Q has order 4, where Q = T_2 - Q != -Q),
                # so A_2(Q) = chi_2(a) * (#E_D - 4) unconditionally.
                a2_val = eval_quadratic_direct(Q, D, p, pts, leg, inv)
                n_curve = len(pts) + 1  # affine points + O
                if a == 0:
                    t2_shifts += 1
                    require(b == 0, "Expected T_2 = (0, 0)")
                    require(a2_val == leg[D] * (n_curve - 2), f"A_2(T_2) mismatch at p={p}, D={D}: got {a2_val}")
                    for chi4_idx in (1, 3):
                        a4_t2 = eval_quartic_direct(Q, D, p, pts, dlog, inv, chi4_idx)
                        e_D = (-chi4_idx * (dlog[D] & 3)) & 3
                        s_chi2 = -1 - leg[D]
                        expected_t2 = (ZI_POW[e_D][0] * s_chi2, ZI_POW[e_D][1] * s_chi2)
                        require(a4_t2 == expected_t2, f"A_4(T_2) boundary formula failed at p={p}, D={D}: got {a4_t2}, exp {expected_t2}")
                    continue

                is_twoQ_T2 = (a * a) % p == D % p
                exp_a2 = leg[a] * (n_curve - 4)
                require(a2_val == exp_a2, f"A_2(Q) mismatch at p={p}, D={D}, Q={Q}: got {a2_val}, exp {exp_a2}")
                if is_twoQ_T2:
                    twoQ_eq_T2_shifts += 1
                if b != 0 and (a * a - D) % p != 0:
                    # Check 3Q == T_2 <=> F_4(s_*) == 0 for s_* = (a^2 - D)/(2b)
                    s_star = ((a * a - D) % p) * inv[(2 * b) % p] % p
                    m_star = (a * s_star * s_star - 2 * b * s_star + a * a) % p
                    f4_star = (m_star * m_star - 4 * a * D * s_star * s_star) % p
                    if f4_star == 0:
                        threeQ_eq_T2_ramified_pole_shifts += 1

                # Test BOTH primitive quartic characters (chi_4(g) = i and chi_4(g) = -i)
                a4_plus = eval_quartic_direct(Q, D, p, pts, dlog, inv, 1)
                a4_minus = eval_quartic_direct(Q, D, p, pts, dlog, inv, 3)
                require(a4_plus == a4_minus and a4_plus[1] == 0,
                        f"A_4 not real/independent of chi_4 choice at p={p}, D={D}, Q={Q}")

                if leg[a] == -1:
                    nonsquare_a_shifts += 1
                    require(a4_plus == (0, 0),
                            f"Theorem A nonsquare branch failed at p={p}, D={D}, Q={Q}: got {a4_plus}")
                    if b == 0:
                        repeated_root_nonsquare_exceptions += 1
                        u_rep = (2 * a) % p
                        require((u_rep * u_rep - 4 * a * u_rep - 4 * D) % p == 0,
                                "u = 2a should be repeated F_p-root of u^2 - 4au - 4D = 0 when b = 0")
                        ap_unguarded = trace_weierstrass_u(u_rep, D, p, leg)
                        if p == 5 and D == 1 and Q == (2, 0):
                            counterexample_record = {
                                "p": 5,
                                "D": 1,
                                "Q": [2, 0],
                                "legendre_a_over_p": leg[a],
                                "quadratic_u_repeated_root_mod_p": u_rep,
                                "ap_E_u": ap_unguarded,
                                "unguarded_formula_value": -2 * ap_unguarded,
                                "true_A4": a4_plus[0],
                            }
                else:
                    square_a_shifts += 1
                    if b == 0:
                        order2_square_a += 1
                    roots_r = sqrt_all[a]
                    require(len(roots_r) == 2, "Expected two square roots of a")
                    for r in roots_r:
                        up = (2 * (a + b * inv[r])) % p
                        um = (2 * (a - b * inv[r])) % p
                        require((up * up - 4 * a * up - 4 * D) % p == 0, "u_+ root check failed")
                        require((um * um - 4 * a * um - 4 * D) % p == 0, "u_- root check failed")
                        rhs_thm_a = -trace_weierstrass_u(up, D, p, leg) - trace_weierstrass_u(um, D, p, leg)
                        require(a4_plus == (rhs_thm_a, 0),
                                f"Theorem A square branch failed at p={p}, D={D}, Q={Q}, r={r}")

    require(counterexample_record.get("true_A4") == 0 and counterexample_record.get("unguarded_formula_value") == 4,
            f"Unexpected p=5, D=1, Q=(2,0) counterexample values: {counterexample_record}")

    return {
        "status": "PASS",
        "primes_tested": primes_1mod4,
        "total_nonidentity_shifts": total_shifts,
        "t2_boundary_shifts": t2_shifts,
        "square_abscissa_shifts": square_a_shifts,
        "nonsquare_abscissa_shifts": nonsquare_a_shifts,
        "repeated_root_nonsquare_exceptions_verified_zero": repeated_root_nonsquare_exceptions,
        "order2_square_abscissa_shifts": order2_square_a,
        "twoQ_eq_T2_shifts": twoQ_eq_T2_shifts,
        "threeQ_eq_T2_ramified_pole_shifts": threeQ_eq_T2_ramified_pole_shifts,
        "counterexample_p5_D1_Q20": counterexample_record,
        "wall_sec": round(time.perf_counter() - t0, 4),
    }


# ============================================================================
# 6. Gate 3: Exhaustive Exact-Cyclotomic Octic Autocorrelation Audit (Theorem B)
# ============================================================================

def eval_octic_direct(
    Q: tuple[int, int], D: int, p: int, pts: list[tuple[int, int]],
    dlog: list[int], inv: list[int], chi8_gen_idx: int,
) -> Z8:
    """Direct exact sum A_8^{(D)}(Q) in Z[zeta_8] using chi_8(g) = zeta_8^{chi8_gen_idx}."""
    acc: Z8 = (0, 0, 0, 0)
    negQ = (Q[0], (-Q[1]) % p)
    for P in pts:
        xP = P[0]
        if xP == 0 or P == negQ:
            continue
        PQ = ec_add(P, Q, D, p, inv)
        require(PQ is not None, "Unexpected infinity for P != -Q")
        xPQ = PQ[0]
        if xPQ == 0:
            continue
        eP = (chi8_gen_idx * (dlog[xP] & 7)) & 7
        ePQ = (-chi8_gen_idx * (dlog[xPQ] & 7)) & 7
        acc = z8_add(acc, z8_mul(Z8_POW[eP], Z8_POW[ePQ]))
    return acc


def h4_poly_coeffs(a: int, b: int, D: int, r: int, p: int) -> list[int]:
    """Coefficients [c0, c1, c2, c3, c4] of h_{4, r}(t) = (a r(t^2 - 4t + 2) - 2b)^2 - 4aD mod p."""
    ar = (a * r) % p
    k0 = (2 * ar - 2 * b) % p
    # (ar * t^2 - 4*ar * t + k0)^2 - 4*a*D
    c0 = (k0 * k0 - 4 * a * D) % p
    c1 = (-8 * ar * k0) % p
    c2 = (16 * ar * ar + 2 * ar * k0) % p
    c3 = (-8 * ar * ar) % p
    c4 = (ar * ar) % p
    return [c0, c1, c2, c3, c4]


def trace_genus4_nonsquare(a: int, b: int, D: int, p: int, leg: list[int]) -> int:
    """a_p(calH_Q) = -sum_{w in F_p} ((w * F_4(w^2))/p) for Y^2 = w((a w^4 - 2b w^2 + a^2)^2 - 4aD w^4)."""
    s = 0
    a2 = (a * a) % p
    four_aD = (4 * a * D) % p
    for w in range(1, p):
        w2 = (w * w) % p
        w4 = (w2 * w2) % p
        m = (a * w4 - 2 * b * w2 + a2) % p
        f4 = (m * m - four_aD * w4) % p
        s += leg[(w * f4) % p]
    return -s


def run_gate3_octic_exact_cyclotomic() -> dict[str, object]:
    t0 = time.perf_counter()
    primes_1mod8 = [p for p in range(17, 128) if is_prime(p) and p % 8 == 1]
    square_shifts = 0
    nonsquare_shifts = 0
    t2_shifts = 0
    both_pm_r_checks = 0
    all_four_chi8_checks = 0

    for p in primes_1mod8:
        _, dlog, leg, inv, d_nr = build_field_tables(p)
        # Verify quadratic reciprocity: 2 is always a square mod p when p == 1 (mod 8)
        require(leg[2] == 1, f"Quadratic reciprocity violated at p={p}: expected (2/p) = +1")
        require(leg[d_nr] == -1, f"Expected nonsquare d_nr at p={p}")

        if p <= 41:
            d_list = list(range(1, p))
            chi8_choices = (1, 3, 5, 7)
        else:
            d_set = {1, 2, 3, 5, 7, d_nr}
            d_list = sorted(d_set)
            chi8_choices = (1, 3)

        require(any(leg[d] == 1 for d in d_list) and any(leg[d] == -1 for d in d_list),
                f"Both square and nonsquare D must be tested at p={p}")

        sqrt_all: dict[int, list[int]] = {}
        for r in range(1, p):
            sqrt_all.setdefault((r * r) % p, []).append(r)

        for D in d_list:
            pts = enumerate_curve_points(D, p, leg)
            for Q in pts:
                a, b = Q
                if a == 0:
                    t2_shifts += 1
                    a8_t2 = eval_octic_direct(Q, D, p, pts, dlog, inv, 1)
                    # Since x(P + T_2) = D / x(P), chi_8(x(P)) conj(chi_8(D / x(P))) = conj(chi_8(D)) * chi_4(x(P)).
                    e_D = (-dlog[D]) & 7
                    s_chi4: Z8 = (0, 0, 0, 0)
                    for P0 in pts:
                        if P0[0] != 0:
                            s_chi4 = z8_add(s_chi4, Z8_POW[(2 * dlog[P0[0]]) & 7])
                    expected_a8_t2 = z8_mul(Z8_POW[e_D], s_chi4)
                    require(a8_t2 == expected_a8_t2, f"A_8(T_2) mismatch at p={p}, D={D}: got {a8_t2}, exp {expected_a8_t2}")
                    continue

                if leg[a] == 1:
                    square_shifts += 1
                    roots_r = sqrt_all[a]
                    ap_values: list[int] = []
                    for r in roots_r:
                        h4 = h4_poly_coeffs(a, b, D, r, p)
                        g5 = [0] + h4  # t * h_4(t)
                        ap_hq = trace_hyperelliptic_odd(g5, p, leg)
                        ap_values.append(ap_hq)
                        both_pm_r_checks += 1
                    require(ap_values[0] == ap_values[1],
                            f"a_p(H_{{Q, r}}) != a_p(H_{{Q, -r}}) at p={p}, D={D}, Q={Q}: {ap_values}")
                    for c_idx in chi8_choices:
                        a8_val = eval_octic_direct(Q, D, p, pts, dlog, inv, c_idx)
                        all_four_chi8_checks += 1
                        require(a8_val == (-ap_values[0], 0, 0, 0),
                                f"Theorem B square branch failed at p={p}, D={D}, Q={Q}, chi8={c_idx}: "
                                f"got {a8_val}, expected {(-ap_values[0], 0, 0, 0)}")
                else:
                    nonsquare_shifts += 1
                    ap_calh = trace_genus4_nonsquare(a, b, D, p, leg)
                    require(ap_calh % 2 == 0, f"Expected even a_p(calH_Q) at p={p}, D={D}, Q={Q}: got {ap_calh}")
                    for c_idx in chi8_choices:
                        a8_val = eval_octic_direct(Q, D, p, pts, dlog, inv, c_idx)
                        all_four_chi8_checks += 1
                        # Exact algebraic sign s(a) = sgn(Re(chi_8(a)^{-1})) in {+1, -1}:
                        # chi_8(a)^{-1} + chi_8(a) = s(a) * (zeta_8 - zeta_8^3) = (0, s(a), 0, -s(a)).
                        inv_idx = (-c_idx * (dlog[a] & 7)) & 7
                        require(inv_idx in (1, 3, 5, 7), "Expected odd dlog for nonsquare a")
                        twice_re = z8_add(Z8_POW[inv_idx], z8_conj(Z8_POW[inv_idx]))
                        sgn_re = 1 if inv_idx in (1, 7) else -1
                        require(twice_re == z8_scale(sgn_re, Z8_SQRT2), "Exact cyclotomic sign check failed")
                        expected_z8 = z8_scale((-sgn_re * ap_calh) // 2, Z8_SQRT2)
                        require(a8_val == expected_z8,
                                f"Theorem B nonsquare branch failed at p={p}, D={D}, Q={Q}, chi8={c_idx}: "
                                f"got {a8_val}, expected {expected_z8}")

    return {
        "status": "PASS",
        "primes_tested": primes_1mod8,
        "quadratic_reciprocity_2_is_square_verified": True,
        "square_abscissa_shifts": square_shifts,
        "both_plus_minus_r_evaluations": both_pm_r_checks,
        "nonsquare_abscissa_shifts": nonsquare_shifts,
        "t2_boundary_shifts": t2_shifts,
        "non_t2_octic_shifts": square_shifts + nonsquare_shifts,
        "total_octic_shifts_including_t2": square_shifts + nonsquare_shifts + t2_shifts,
        "non_t2_exact_z8_character_evaluations": all_four_chi8_checks,
        "total_exact_z8_character_evaluations_including_t2": all_four_chi8_checks + t2_shifts,
        "wall_sec": round(time.perf_counter() - t0, 4),
    }


# ============================================================================
# 7. Gate 4: Genus-2 Frobenius Polynomials, Clebsch-Igusa, and Howe-Zhu Audit
# ============================================================================

def genus2_frobenius_poly(a: int, b: int, D: int, r: int, p: int, leg: list[int], d_nr: int) -> tuple[int, int]:
    """Compute exact (a_1, a_2) of L(H_{Q, r}, T) = 1 - a_1 T + a_2 T^2 - p a_1 T^3 + p^2 T^4.

    Uses exact F_p and F_{p^2} = F_p[u]/(u^2 - d_nr) point counts of Y^2 = t * h_{4, r}(t).
    Over F_{p^2}, alpha = x + y*u != 0 satisfies alpha^{(p^2-1)/2} = N(alpha)^{(p-1)/2} = (N(alpha)/p)
    where N(alpha) = x^2 - d_nr * y^2 in F_p^x, yielding exact O(p^2) integer arithmetic.
    """
    h4 = h4_poly_coeffs(a, b, D, r, p)
    g5 = [0] + h4  # degree 5: c0 + c1*t + ... + c5*t^5 with c0 = 0

    # F_p count (including 1 point at infinity): #H(F_p) = 1 + sum_{t in F_p} (1 + (g5(t)/p))
    s1 = 0
    for t in range(p):
        val = 0
        for c in reversed(g5):
            val = (val * t + c) % p
        s1 += leg[val]
    a1 = -s1  # since #H(F_p) = p + 1 + s1 => a_1 = p + 1 - #H(F_p) = -s1

    # F_{p^2} count: #H(F_{p^2}) = p^2 + 1 + sum_{t in F_{p^2}} chi_{2, F_{p^2}}(g5(t))
    # Split into t in F_p (y = 0: N(val) = val^2, so nonzero val in F_p^x ALWAYS has chi_{2, F_{p^2}}(val) = +1!)
    # and t = x + y*u with y != 0 (conjugate pair x +- y*u gives identical norm!).
    s2 = 0
    for x in range(p):
        val = 0
        for c in reversed(g5):
            val = (val * x + c) % p
        if val != 0:
            s2 += 1
    for x in range(p):
        for y in range(1, (p + 1) // 2):
            # Evaluate g5(x + y*u) in F_p[u]/(u^2 - d_nr)
            re_v = 0
            im_v = 0
            for c in reversed(g5):
                # (re_v + im_v*u) * (x + y*u) + c
                n_re = (re_v * x + im_v * y * d_nr + c) % p
                n_im = (re_v * y + im_v * x) % p
                re_v, im_v = n_re, n_im
            if re_v == 0 and im_v == 0:
                continue
            norm_v = (re_v * re_v - d_nr * im_v * im_v) % p
            s2 += 2 * leg[norm_v]

    # #H(F_{p^2}) = p^2 + 1 + s2 = p^2 + 1 - (a_1^2 - 2*a_2) => 2*a_2 = a_1^2 + s2
    require((a1 * a1 + s2) % 2 == 0, "Expected even a_1^2 + s2")
    a2 = (a1 * a1 + s2) // 2
    return a1, a2


def is_monic_quartic_irreducible_over_Q(a1: int, a2: int, p: int, deg_q: int = 1) -> bool:
    """Exact irreducibility test over Q for P(T) = T^4 - a_1 T^3 + a_2 T^2 - q a_1 T + q^2 where q = p^{deg_q} (p prime).

    By Gauss's lemma, P(T) is reducible over Q iff it has a linear factor (T - r) with r | q^2
    or a quadratic factor (T^2 + c T + d)(T^2 + e T + f) in Z[T] with d*f = q^2.
    Since q = p^{deg_q} with p prime, all integer divisors of q^2 = p^{2*deg_q} are +-p^k (0 <= k <= 2*deg_q).
    """
    q = p ** deg_q
    q2 = q * q
    divs: list[int] = []
    pk = 1
    for _ in range(2 * deg_q + 1):
        divs.append(pk)
        divs.append(-pk)
        pk *= p
    for r in divs:
        if r ** 4 - a1 * (r ** 3) + a2 * (r ** 2) - q * a1 * r + q2 == 0:
            return False
    # Check quadratic factors (T^2 + c T + d)(T^2 + e T + f) = T^4 + (c+e)T^3 + (d+f+ce)T^2 + (cf+de)T + df
    for d in divs:
        f = q2 // d
        # c + e = -a1 => e = -a1 - c, and c*e = a2 - d - f => c^2 + a1*c + (a2 - d - f) = 0
        disc_c = a1 * a1 - 4 * (a2 - d - f)
        if disc_c < 0 or not is_perfect_square(disc_c):
            continue
        sc = math.isqrt(disc_c)
        for sign in (-1, 1):
            num = -a1 + sign * sc
            if num % 2 == 0:
                c = num // 2
                e = -a1 - c
                if c * f + d * e == -q * a1:
                    return False
    return True


def frobenius_power_coeffs(a1: int, a2: int, p: int, d: int) -> tuple[int, int, int]:
    """Compute exact (A_{1, d}, A_{2, d}, p^d) of P_d(T) = prod (T - alpha_i^d) via Newton sums."""
    # P(T) = T^4 - e1 T^3 + e2 T^2 - e3 T + e4
    e1, e2, e3, e4 = a1, a2, p * a1, p * p
    p_sums = [4]
    for k in range(1, 2 * d + 1):
        val = 0
        if k - 1 >= 0:
            val += e1 * (p_sums[k - 1] if k - 1 > 0 else 0)
        if k == 1:
            p_sums.append(e1)
            continue
        if k == 2:
            p_sums.append(e1 * p_sums[1] - 2 * e2)
            continue
        if k == 3:
            p_sums.append(e1 * p_sums[2] - e2 * p_sums[1] + 3 * e3)
            continue
        p_sums.append(e1 * p_sums[k - 1] - e2 * p_sums[k - 2] + e3 * p_sums[k - 3] - e4 * p_sums[k - 4])
    sd1 = p_sums[d]
    sd2 = p_sums[2 * d]
    a1_d = sd1
    a2_d = (sd1 * sd1 - sd2) // 2
    return a1_d, a2_d, p ** d


def classify_howe_zhu_and_galois(a1: int, a2: int, p: int) -> dict[str, object]:
    """Complete classification of L(T) = 1 - a_1 T + a_2 T^2 - p a_1 T^3 + p^2 T^4."""
    ordinary = math.gcd(abs(a2), p) == 1
    fp_simple = is_monic_quartic_irreducible_over_Q(a1, a2, p, 1)

    hz_fail_reasons: list[str] = []
    if a1 == 0:
        hz_fail_reasons.append("d=2 (a1 == 0)")
    if a1 * a1 == p + a2:
        hz_fail_reasons.append("d=3 (a1^2 == p + a2)")
    if a1 * a1 == 2 * a2:
        hz_fail_reasons.append("d=4 (a1^2 == 2*a2)")
    if a1 * a1 == 3 * a2 - 3 * p:
        hz_fail_reasons.append("d=6 (a1^2 == 3*a2 - 3*p)")

    hz_abs_simple = fp_simple and ordinary and (len(hz_fail_reasons) == 0)

    # Independent direct verification of P_d(T) irreducibility over Q for all d in {1, 2, 3, 4, 6, 8, 12}
    ext_irreducible: dict[int, bool] = {}
    for d in (1, 2, 3, 4, 6, 8, 12):
        a1_d, a2_d, _ = frobenius_power_coeffs(a1, a2, p, d)
        ext_irreducible[d] = is_monic_quartic_irreducible_over_Q(a1_d, a2_d, p, d)

    if fp_simple and ordinary:
        require(hz_abs_simple == all(ext_irreducible.values()),
                f"Howe-Zhu Theorem 6 disagreed with direct F_{{p^d}} irreducibility at p={p}, a1={a1}, a2={a2}: "
                f"hz={hz_abs_simple}, ext={ext_irreducible}")

    # Exact Q-Galois group order for irreducible reciprocal quartic
    galois_group = "reducible"
    galois_order = 0
    delta_real = a1 * a1 - 4 * a2 + 8 * p
    norm_rad = (a2 + 2 * p) ** 2 - 4 * p * (a1 * a1)
    if fp_simple:
        require(delta_real > 0 and not is_perfect_square(delta_real), "Irreducible Weil poly must have nonsquare delta_real")
        if is_perfect_square(norm_rad):
            galois_group = "V4"
            galois_order = 4
        elif is_perfect_square(norm_rad * delta_real):
            galois_group = "C4"
            galois_order = 4
        else:
            galois_group = "D4 (W(C2))"
            galois_order = 8

    return {
        "a1": a1,
        "a2": a2,
        "ordinary": ordinary,
        "fp_simple": fp_simple,
        "howe_zhu_abs_simple": hz_abs_simple,
        "howe_zhu_failures": hz_fail_reasons,
        "ext_irreducible": {str(k): v for k, v in ext_irreducible.items()},
        "delta_real": delta_real,
        "norm_rad": norm_rad,
        "galois_group": galois_group,
        "galois_order": galois_order,
    }


def clebsch_igusa_j1_ratio_deg5(g5: list[int], p: int) -> tuple[int, int, int]:
    """Compute half-normalized Clebsch transvectant invariants (I_2, I_4, I_2^2 / I_4 mod p) for Y^2 = sum g_i t^i.

    For binary sextic F(X, Z) = sum_{i=0}^6 C(6, i) A_i X^{6-i} Z^i (with a_0 = 0, a_{6-i} = g5[i]),
    computes I_2 = (1/2)(F, F)_6 = A_0 A_6 - 6 A_1 A_5 + 15 A_2 A_4 - 10 A_3^2 and
    I_4 = (1/2)((F, F)_4, (F, F)_4)_4 = P_0 P_4 - 4 P_1 P_3 + 3 P_2^2 where
    (F, F)_4 = sum_{k=0}^4 C(4, k) P_k X^{4-k} Z^k is the factorial-normalized 4th transvectant.
    """
    a0 = 0
    a1, a2, a3, a4, a5, a6 = g5[5], g5[4], g5[3], g5[2], g5[1], g5[0]
    inv4, inv6, inv15, inv20 = [pow(k, p - 2, p) for k in (4, 6, 15, 20)]
    A = [
        a0 % p,
        (a1 * inv6) % p,
        (a2 * inv15) % p,
        (a3 * inv20) % p,
        (a4 * inv15) % p,
        (a5 * inv6) % p,
        a6 % p,
    ]
    I2 = (A[0] * A[6] - 6 * A[1] * A[5] + 15 * A[2] * A[4] - 10 * A[3] * A[3]) % p

    def qmul(u: tuple[int, int, int], v: tuple[int, int, int]) -> list[int]:
        return [
            (u[0] * v[0]) % p,
            (u[0] * v[1] + u[1] * v[0]) % p,
            (u[0] * v[2] + u[1] * v[1] + u[2] * v[0]) % p,
            (u[1] * v[2] + u[2] * v[1]) % p,
            (u[2] * v[2]) % p,
        ]

    f0 = (A[0], (2 * A[1]) % p, A[2])
    f1 = (A[1], (2 * A[2]) % p, A[3])
    f2 = (A[2], (2 * A[3]) % p, A[4])
    f3 = (A[3], (2 * A[4]) % p, A[5])
    f4 = (A[4], (2 * A[5]) % p, A[6])
    q_terms = [(2, qmul(f0, f4)), (-8, qmul(f1, f3)), (6, qmul(f2, f2))]
    psi = [0] * 5
    for w, qt in q_terms:
        for idx in range(5):
            psi[idx] = (psi[idx] + w * qt[idx]) % p
    P0 = psi[0] % p
    P1 = (psi[1] * inv4) % p
    P2 = (psi[2] * inv6) % p
    P3 = (psi[3] * inv4) % p
    P4 = psi[4] % p
    I4 = (P0 * P4 - 4 * P1 * P3 + 3 * P2 * P2) % p
    require(I4 != 0, "Expected nonzero I_4")
    ratio = (I2 * I2 * pow(I4, p - 2, p)) % p
    return I2, I4, ratio


def run_gate4_howe_zhu_and_sign_isogeny() -> dict[str, object]:
    t0 = time.perf_counter()
    audit_primes = [17, 41, 73]
    sign_lpoly_matches = 0
    surviving_witnesses: list[dict[str, object]] = []
    defective_witnesses: dict[str, object] = {}
    prime_summaries: list[dict[str, object]] = []

    # First verify Clebsch-Igusa absolute invariant I_2^2 / I_4 non-isomorphism at p=41, D=2, Q=(9,3)
    p41 = 41
    _, _, leg41, _, d_nr41 = build_field_tables(p41)
    l41_r3 = genus2_frobenius_poly(9, 3, 2, 3, p41, leg41, d_nr41)
    l41_r38 = genus2_frobenius_poly(9, 3, 2, 38, p41, leg41, d_nr41)
    require(l41_r3 == l41_r38, f"Expected identical L-polynomial at p=41, D=2, Q=(9,3): {l41_r3} vs {l41_r38}")
    shared_lpoly_p41 = [1, -l41_r3[0], l41_r3[1], -p41 * l41_r3[0], p41 * p41]
    g5_r3 = [0] + h4_poly_coeffs(9, 3, 2, 3, p41)
    g5_r38 = [0] + h4_poly_coeffs(9, 3, 2, 38, p41)
    i2_3, i4_3, ratio_3 = clebsch_igusa_j1_ratio_deg5(g5_r3, p41)
    i2_38, i4_38, ratio_38 = clebsch_igusa_j1_ratio_deg5(g5_r38, p41)
    require(ratio_3 != ratio_38, "Expected distinct GL_2 absolute invariant I_2^2/I_4 for r=3 vs r=38")

    # Sanity-check GL_2 invariance of I_2^2/I_4 under random Mobius transform t -> alpha*t (which preserves deg <= 5 & root at 0):
    scale = 7
    g5_scaled = [(g5_r3[k] * pow(scale, k, p41)) % p41 for k in range(6)]
    _, _, ratio_scaled = clebsch_igusa_j1_ratio_deg5(g5_scaled, p41)
    require(ratio_scaled == ratio_3, "GL_2 scaling invariance check failed on I_2^2 / I_4")
    # Also check t -> 1/t (reversing binary sextic coefficients [a0..a6] -> [a6..a0]):
    # Under t -> t + c (general affine shift in F_41):
    def shift_sextic_invariant(g5_in: list[int], c_shift: int) -> int:
        # Evaluate g5_in(t + c_shift) — note if degree stays 5, a0 = 0 is preserved!
        out = [0] * 6
        for deg_k, coeff in enumerate(g5_in):
            # coeff * (t + c)^deg_k
            binom = 1
            for j in range(deg_k + 1):
                if j > 0:
                    binom = binom * (deg_k - j + 1) // j
                out[j] = (out[j] + coeff * binom * pow(c_shift, deg_k - j, p41)) % p41
        return clebsch_igusa_j1_ratio_deg5(out, p41)[2]

    require(shift_sextic_invariant(g5_r3, 11) == ratio_3, "Affine translation invariance of I_2^2/I_4 failed")

    for p in audit_primes:
        _, _, leg, _, d_nr = build_field_tables(p)
        d_choices = [1, 2, d_nr]
        sqrt_all: dict[int, list[int]] = {}
        for r in range(1, p):
            sqrt_all.setdefault((r * r) % p, []).append(r)

        for D in d_choices:
            pts = enumerate_curve_points(D, p, leg)
            seen_x: set[int] = set()
            total_sq_x = 0
            abs_simple_d4_count = 0
            fp_simple_not_abs_count = 0

            for a, b in sorted(pts):
                if a == 0 or leg[a] != 1:
                    continue
                # Verify L(H_{Q, r}, T) == L(H_{Q, -r}, T) on ALL shifts (both +-b)
                r_pos, r_neg = sqrt_all[a]
                l_pos = genus2_frobenius_poly(a, b, D, r_pos, p, leg, d_nr)
                l_neg = genus2_frobenius_poly(a, b, D, r_neg, p, leg, d_nr)
                require(l_pos == l_neg,
                        f"L-polynomial depended on +-r at p={p}, D={D}, Q=({a},{b}): {l_pos} vs {l_neg}")
                sign_lpoly_matches += 1

                # Canonicalize +-Q by 0 <= b <= p//2 so each {Q, -Q} pair is counted once
                if b > p // 2 or a in seen_x:
                    continue
                seen_x.add(a)
                total_sq_x += 1

                info = classify_howe_zhu_and_galois(l_pos[0], l_pos[1], p)
                rec = {
                    "p": p,
                    "D": D,
                    "D_legendre": leg[D],
                    "Q": [a, b],
                    "r": r_pos,
                    **info,
                }
                if info["howe_zhu_abs_simple"] and info["galois_order"] == 8:
                    abs_simple_d4_count += 1
                    surviving_witnesses.append(rec)
                elif info["fp_simple"] and not info["howe_zhu_abs_simple"]:
                    fp_simple_not_abs_count += 1

                if p == 41 and D == 2 and (a, b) == (21, 18):
                    a1_2, a2_2, q_2 = frobenius_power_coeffs(l_pos[0], l_pos[1], p, 2)
                    defective_witnesses["p41_D2_Q21_18"] = {
                        **rec,
                        "F_41_sq_frobenius": [1, -a1_2, a2_2, -q_2 * a1_2, q_2 * q_2],
                        "F_41_sq_factor_squared": [1, l_pos[1], p * p],
                    }
                    require(not info["howe_zhu_abs_simple"] and info["a1"] == 0 and info["a2"] == -34,
                            "Expected p=41, D=2, Q=(21,18) to fail Howe-Zhu d=2 criterion")
                if p == 41 and D == 3 and (a, b) == (18, 8):
                    a1_4, a2_4, q_4 = frobenius_power_coeffs(l_pos[0], l_pos[1], p, 4)
                    c_mid = l_pos[1] ** 2 - 4 * p * l_pos[1] + 2 * p * p
                    defective_witnesses["p41_D3_Q18_8"] = {
                        **rec,
                        "F_41_4_frobenius_a1_a2": [a1_4, a2_4],
                        "F_41_4_factor_squared": [1, c_mid, p ** 4],
                    }
                    require(not info["howe_zhu_abs_simple"] and info["a1"] == 6 and info["a2"] == 18,
                            "Expected p=41, D=3, Q=(18,8) to fail Howe-Zhu d=4 criterion")

            if p == 17 and D == 1:
                # All 4 square-abscissa points on E_1(F_17) have order 2 ((4,0),(13,0)) or order 4 ((1,6),(16,7))
                require(abs_simple_d4_count == 0, f"Expected 0 D4 witnesses on torsion-saturated E_1(F_17)")
            else:
                require(abs_simple_d4_count > 0, f"Expected surviving absolutely simple D4 witnesses at p={p}, D={D}")
            prime_summaries.append({
                "p": p,
                "D": D,
                "D_is_square": leg[D] == 1,
                "canonical_square_abscissa_pairs": total_sq_x,
                "howe_zhu_abs_simple_D4_pairs": abs_simple_d4_count,
                "fp_simple_but_geom_split_pairs": fp_simple_not_abs_count,
            })

    require("p41_D2_Q21_18" in defective_witnesses and "p41_D3_Q18_8" in defective_witnesses,
            "Both defective witnesses at p=41 must be audited and excluded")

    distinct_triples = sorted({(w["p"], w["a1"], w["a2"]) for w in surviving_witnesses})
    return {
        "status": "PASS",
        "sign_choice_L_polynomial_matches": sign_lpoly_matches,
        "clebsch_igusa_non_isomorphism_p41_D2_Q9_3": {
            "p": 41,
            "D": 2,
            "Q": [9, 3],
            "normalization": "half-normalized Clebsch transvectants I_2 = (1/2)(F, F)_6, I_4 = (1/2)((F, F)_4, (F, F)_4)_4",
            "r_pos": {"r": 3, "I2": i2_3, "I4": i4_3, "I2_sq_div_I4_mod_41": ratio_3},
            "r_neg": {"r": 38, "I2": i2_38, "I4": i4_38, "I2_sq_div_I4_mod_41": ratio_38},
            "geometrically_isomorphic": False,
            "fp_isogenous_shared_L_poly": shared_lpoly_p41,
        },
        "excluded_defective_witnesses": defective_witnesses,
        "prime_D_summaries": prime_summaries,
        "certified_howe_zhu_witness_count": len(surviving_witnesses),
        "distinct_p_a1_a2_triples": len(distinct_triples),
        "certified_howe_zhu_witnesses": surviving_witnesses,
        "wall_sec": round(time.perf_counter() - t0, 4),
    }


# ============================================================================
# 8. Gate 5: Zero-Pole-Crossing 4x4 BGS Recurrences & Moment Diagnostics
# ============================================================================

def bgs_quartic_power_coeff(q_asc: list[int], exp_m: int, target_idx: int, p: int) -> int:
    """Compute [x^{target_idx}] (q_0 + q_1 x + q_2 x^2 + q_3 x^3 + q_4 x^4)^{exp_m} mod p
    via the 4-term differential recurrence j * c_j * q_0 = sum_{i=1}^4 (i*(exp_m + 1) - j) q_i c_{j - i},
    requiring target_idx < p so j^{-1} mod p never crosses a pole!
    """
    require(target_idx < p, f"Pole crossing: target_idx={target_idx} >= p={p}")
    q0, q1, q2, q3, q4 = [c % p for c in q_asc]
    require(q0 != 0, "Expected q_0 != 0 in BGS recurrence")
    inv_q0 = pow(q0, p - 2, p)
    # Precompute modular inverses 1..target_idx in O(target_idx) linear time:
    invs = [0] * (target_idx + 1)
    if target_idx >= 1:
        invs[1] = 1
    for j in range(2, target_idx + 1):
        invs[j] = (p - (p // j) * invs[p % j] % p) % p

    mp1 = exp_m + 1
    cm1 = pow(q0, exp_m, p)  # c_0
    if target_idx == 0:
        return cm1
    cm2 = 0
    cm3 = 0
    cm4 = 0
    for j in range(1, target_idx + 1):
        acc = (mp1 - j) * q1 * cm1
        if j >= 2:
            acc += (2 * mp1 - j) * q2 * cm2
            if j >= 3:
                acc += (3 * mp1 - j) * q3 * cm3
                if j >= 4:
                    acc += (4 * mp1 - j) * q4 * cm4
        cj = (acc % p) * inv_q0 % p * invs[j] % p
        cm4, cm3, cm2, cm1 = cm3, cm2, cm1, cj
    return cm1


def bgs_quartic_power_two_coeffs(q_asc: list[int], exp_m: int, idx1: int, idx2: int, p: int) -> tuple[int, int]:
    """Single-pass 4-term recurrence returning ([x^{idx1}] q^{exp_m}, [x^{idx2}] q^{exp_m}) mod p (0 < idx1 <= idx2 < p)."""
    require(0 < idx1 <= idx2 < p, f"Invalid indices {idx1}, {idx2} for p={p}")
    q0, q1, q2, q3, q4 = [c % p for c in q_asc]
    require(q0 != 0, "Expected q_0 != 0 in BGS recurrence")
    inv_q0 = pow(q0, p - 2, p)
    invs = [0] * (idx2 + 1)
    invs[1] = 1
    for j in range(2, idx2 + 1):
        invs[j] = (p - (p // j) * invs[p % j] % p) % p

    mp1 = exp_m + 1
    cm1 = pow(q0, exp_m, p)
    cm2 = 0
    cm3 = 0
    cm4 = 0
    out1 = 0
    for j in range(1, idx2 + 1):
        acc = (mp1 - j) * q1 * cm1
        if j >= 2:
            acc += (2 * mp1 - j) * q2 * cm2
            if j >= 3:
                acc += (3 * mp1 - j) * q3 * cm3
                if j >= 4:
                    acc += (4 * mp1 - j) * q4 * cm4
        cj = (acc % p) * inv_q0 % p * invs[j] % p
        cm4, cm3, cm2, cm1 = cm3, cm2, cm1, cj
        if j == idx1:
            out1 = cj
    return out1, cm1


def f4_poly_coeffs(a: int, b: int, D: int, p: int) -> list[int]:
    """Coefficients [d0, d1, d2, d3, d4] of F_4(s) = (a s^2 - 2b s + a^2)^2 - 4aD s^2 mod p."""
    a2 = (a * a) % p
    return [
        (a2 * a2) % p,
        (-4 * a2 * b) % p,
        (2 * a * a2 + 4 * b * b - 4 * a * D) % p,
        (-4 * a * b) % p,
        a2,
    ]


def centered_mod(val: int, p: int) -> int:
    v = val % p
    return v - p if 2 * v > p else v


def run_gate5_bgs_and_moments() -> dict[str, object]:
    t0 = time.perf_counter()
    small_primes = [17, 41, 73, 89, 97, 113]
    bgs_square_checks = 0
    bgs_nonsquare_single_pass_checks = 0
    weil_unique_lifts = 0

    moment_table: list[dict[str, object]] = []

    for p in small_primes:
        _, _, leg, _, d_nr = build_field_tables(p)
        k = (p - 1) // 8
        sqrt_all: dict[int, list[int]] = {}
        for r in range(1, p):
            sqrt_all.setdefault((r * r) % p, []).append(r)

        for D in (1, 2, d_nr):
            pts = enumerate_curve_points(D, p, leg)
            sq_m4_num = Fraction(0, 1)
            sq_cnt = 0
            nsq_m4_num = Fraction(0, 1)
            nsq_cnt = 0

            for a, b in pts:
                if a == 0:
                    continue
                if leg[a] == 1:
                    r = sqrt_all[a][0]
                    h4 = h4_poly_coeffs(a, b, D, r, p)
                    ap_direct = trace_hyperelliptic_odd([0] + h4, p, leg)
                    c_4k = bgs_quartic_power_coeff(h4, 4 * k, 4 * k, p)
                    c_rev_4k = bgs_quartic_power_coeff(list(reversed(h4)), 4 * k, 4 * k, p)
                    ap_mod_p = (c_4k + c_rev_4k) % p
                    require(ap_mod_p == ap_direct % p,
                            f"Theorem C square BGS mismatch at p={p}, D={D}, Q=({a},{b})")
                    bgs_square_checks += 1
                    if p >= 73:
                        require(centered_mod(ap_mod_p, p) == ap_direct, "Weil mod-p lift mismatch (genus 2)")
                        weil_unique_lifts += 1
                    sq_m4_num += Fraction(ap_direct ** 4, p * p)
                    sq_cnt += 1
                else:
                    ap_calh = trace_genus4_nonsquare(a, b, D, p, leg)
                    f4 = f4_poly_coeffs(a, b, D, p)
                    d_2k, d_6k = bgs_quartic_power_two_coeffs(f4, 4 * k, 2 * k, 6 * k, p)
                    a_2k = pow(a, 2 * k, p)  # a^{(p-1)/4} == +- i (mod p)
                    require((a_2k * a_2k + 1) % p == 0, "Expected a^{2k} to be primitive 4th root of unity")
                    ap_single = ((1 + a_2k) * d_2k + (1 - a_2k) * d_6k) % p
                    # Also cross-check two-pass reversed formula -(d_{2k} + d_{6k} + d~_{2k} + d~_{6k}) mod p?
                    # Note sum_{w != 0} w^{4k} F_4(w^2)^{4k} = -([s^{6k}] + [s^{2k}] + [s^{14k}] + [s^{10k}]), so
                    # a_p(calH_Q) = -sum_w = +([s^{2k}] + [s^{6k}] + [s^{2k}]_rev + [s^{6k}]_rev) mod p!
                    d_rev_2k, d_rev_6k = bgs_quartic_power_two_coeffs(list(reversed(f4)), 4 * k, 2 * k, 6 * k, p)
                    ap_twopass = (d_2k + d_6k + d_rev_2k + d_rev_6k) % p
                    require(ap_single == ap_twopass == (ap_calh % p),
                            f"Theorem C nonsquare BGS mismatch at p={p}, D={D}, Q=({a},{b}): "
                            f"single={ap_single}, twopass={ap_twopass}, direct={ap_calh % p}")
                    bgs_nonsquare_single_pass_checks += 1
                    if p >= 73:
                        inv2_p = (p + 1) // 2
                        ap_parity_lift = 2 * centered_mod((ap_single * inv2_p) % p, p)
                        require(ap_parity_lift == ap_calh, "Parity-halved Weil mod-p lift mismatch (genus 4)")
                        if p > 256:
                            require(centered_mod(ap_single, p) == ap_calh, "Naive Weil mod-p lift mismatch (genus 4)")
                        weil_unique_lifts += 1
                    # |A_8(Q)| = |a_p(calH_Q)| / sqrt(2) => |A_8(Q)/sqrt(p)|^4 = a_p(calH_Q)^4 / (4 p^2)
                    nsq_m4_num += Fraction(ap_calh ** 4, 4 * p * p)
                    nsq_cnt += 1

            if p in (73, 97, 113):
                sq_m4_exact = sq_m4_num / sq_cnt if sq_cnt else Fraction(0, 1)
                nsq_m4_exact = nsq_m4_num / nsq_cnt if nsq_cnt else Fraction(0, 1)
                moment_table.append({
                    "p": p,
                    "D": D,
                    "D_is_square": leg[D] == 1,
                    "square_abscissa_count": sq_cnt,
                    "square_M4_exact_num_den": [sq_m4_exact.numerator, sq_m4_exact.denominator],
                    "square_M4_approx": round(float(sq_m4_exact), 4),
                    "nonsquare_abscissa_count": nsq_cnt,
                    "nonsquare_M4_exact_num_den": [nsq_m4_exact.numerator, nsq_m4_exact.denominator],
                    "nonsquare_M4_approx": round(float(nsq_m4_exact), 4),
                })

    # Larger-prime O(p) BGS vs O(p) direct trace cross-check (p = 1033 and p = 4001, both == 1 mod 8)
    large_prime_records: list[dict[str, object]] = []
    for p_lg in (1033, 4001):
        require(is_prime(p_lg) and p_lg % 8 == 1, f"{p_lg} must be prime == 1 mod 8")
        _, _, leg_lg, _, d_nr_lg = build_field_tables(p_lg)
        k_lg = (p_lg - 1) // 8
        for D_lg in (2, d_nr_lg):
            # Pick first square-a and first nonsquare-a point on E_{D_lg}(F_{p_lg})
            sq_pt = None
            nsq_pt = None
            for a_cand in range(1, p_lg):
                rhs = (a_cand ** 3 + D_lg * a_cand) % p_lg
                if leg_lg[rhs] == 1:
                    b_cand = next(y for y in range(1, p_lg) if (y * y) % p_lg == rhs)
                    if leg_lg[a_cand] == 1 and sq_pt is None:
                        r_cand = next(r for r in range(1, p_lg) if (r * r) % p_lg == a_cand)
                        sq_pt = (a_cand, b_cand, r_cand)
                    elif leg_lg[a_cand] == -1 and nsq_pt is None:
                        nsq_pt = (a_cand, b_cand)
                if sq_pt and nsq_pt:
                    break
            require(sq_pt is not None and nsq_pt is not None, f"Failed to find test shifts at p={p_lg}")
            a_s, b_s, r_s = sq_pt
            h4_lg = h4_poly_coeffs(a_s, b_s, D_lg, r_s, p_lg)
            ap_sq_bgs = centered_mod(
                (bgs_quartic_power_coeff(h4_lg, 4 * k_lg, 4 * k_lg, p_lg)
                 + bgs_quartic_power_coeff(list(reversed(h4_lg)), 4 * k_lg, 4 * k_lg, p_lg)),
                p_lg,
            )
            ap_sq_dir = trace_hyperelliptic_odd([0] + h4_lg, p_lg, leg_lg)
            require(ap_sq_bgs == ap_sq_dir and abs(ap_sq_bgs) <= int(4 * math.isqrt(p_lg) + 4),
                    f"Large-prime square BGS mismatch at p={p_lg}")

            a_n, b_n = nsq_pt
            f4_lg = f4_poly_coeffs(a_n, b_n, D_lg, p_lg)
            d2, d6 = bgs_quartic_power_two_coeffs(f4_lg, 4 * k_lg, 2 * k_lg, 6 * k_lg, p_lg)
            a2k = pow(a_n, 2 * k_lg, p_lg)
            ap_nsq_bgs = centered_mod(((1 + a2k) * d2 + (1 - a2k) * d6) % p_lg, p_lg)
            ap_nsq_dir = trace_genus4_nonsquare(a_n, b_n, D_lg, p_lg, leg_lg)
            require(ap_nsq_bgs == ap_nsq_dir, f"Large-prime nonsquare single-pass BGS mismatch at p={p_lg}")

            large_prime_records.append({
                "p": p_lg,
                "D": D_lg,
                "D_is_square": leg_lg[D_lg] == 1,
                "square_Q": [a_s, b_s],
                "ap_H_Q": ap_sq_bgs,
                "nonsquare_Q": [a_n, b_n],
                "ap_calH_Q": ap_nsq_bgs,
            })

    return {
        "status": "PASS",
        "bgs_square_two_pass_checks": bgs_square_checks,
        "bgs_nonsquare_single_pass_checks": bgs_nonsquare_single_pass_checks,
        "weil_unique_signed_lifts_p_ge_73": weil_unique_lifts,
        "large_prime_spot_checks": large_prime_records,
        "empirical_fourth_moments": moment_table,
        "wall_sec": round(time.perf_counter() - t0, 4),
    }


def main() -> int:
    t_all = time.perf_counter()
    print("=== Paper XXII Exact-Cyclotomic Verification Suite ===")
    g1 = run_gate1_symbolic_identities()
    print(f"  [Gate 1] PASS symbolic identities & discriminants ({g1['identities_verified']} checks, {g1['wall_sec']:.2f}s)")
    g2 = run_gate2_quartic_and_counterexample()
    print(
        f"  [Gate 2] PASS quartic & quadratic decomposition ({g2['total_nonidentity_shifts']} shifts, "
        f"{g2['repeated_root_nonsquare_exceptions_verified_zero']} repeated-root nonsquare exceptions = 0, "
        f"p=5 counterexample verified, {g2['wall_sec']:.2f}s)"
    )
    g3 = run_gate3_octic_exact_cyclotomic()
    print(
        f"  [Gate 3] PASS exact Z[zeta_8] octic decomposition ({g3['square_abscissa_shifts']} square shifts "
        f"[{g3['both_plus_minus_r_evaluations']} +-r checks], {g3['nonsquare_abscissa_shifts']} nonsquare shifts, "
        f"{g3['wall_sec']:.2f}s)"
    )
    g4 = run_gate4_howe_zhu_and_sign_isogeny()
    print(
        f"  [Gate 4] PASS Howe-Zhu absolute-simplicity & Clebsch transvectant audit "
        f"({g4['sign_choice_L_polynomial_matches']} L-poly +-r matches, "
        f"2 defective p=41 witnesses excluded, {g4['certified_howe_zhu_witness_count']} certified D4 pairs "
        f"[{g4['distinct_p_a1_a2_triples']} distinct (p,a1,a2) triples], {g4['wall_sec']:.2f}s)"
    )
    g5 = run_gate5_bgs_and_moments()
    print(
        f"  [Gate 5] PASS zero-pole 4x4 BGS recurrences ({g5['bgs_square_two_pass_checks']} square + "
        f"{g5['bgs_nonsquare_single_pass_checks']} single-pass nonsquare + p=1033,4001 checks, {g5['wall_sec']:.2f}s)"
    )

    total_sec = round(time.perf_counter() - t_all, 3)

    receipt = {
        "paper": "22_quartic_and_octic_character_autocorrelations_j1728",
        "status": "PASS",
        "floating_point_roots_of_unity_used": False,
        "total_wall_sec": total_sec,
        "gate1_symbolic_identities": g1,
        "gate2_quartic_and_counterexample": g2,
        "gate3_octic_exact_cyclotomic": g3,
        "gate4_howe_zhu_and_sign_isogeny": g4,
        "gate5_bgs_and_moments": g5,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"ALL 5 GATES PASSED in {total_sec:.2f}s. Receipt written to {RECEIPT_PATH.name}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
