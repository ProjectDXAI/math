#!/usr/bin/env python3
"""Deterministic exact-cyclotomic, symbolic-ODE, Frobenius-Galois, and BGS verifier.

Verifies the computational and symbolic claims of the sextic j = 0 paper
(`23_sextic_character_autocorrelations_trigonal_pryms_and_lucas_odes`):
  1. Symbolic commutative-ring & general-(a, b, t, k) differential-system verification in SymPy:
     - Chord-line Vieta factorization, conic rationalization, sigma^3 involution (including b = 0),
       and a = 0 nodal-cubic elliptic reduction onto E_{108 D} : Y^2 = X^3 + 108 D.
     - Smoothness discriminants & resultants: Disc_t(S) = 4 D, Disc_t(Delta) = -110592 D^2,
       Res_t(U, S) = -4 a D, Res_t(Delta, S) = 16 a^2 D^2, and explicit Bezout identity.
     - Wronskian 2 U' S - U S' = 2 W and full symbolic general-(a, b, t, k) 2x2 Cardano-Lucas
       differential system for (A_+, A_-) and (B_+, B_-) via sp.diff (d/dt with da/dt = db/dt = 0)
       plus direct Z[a, b, t] polynomial checks for k in {1, 2, 3}.
  2. Exact cyclotomic character-sum census in Z[zeta_6] (ZERO floating-point roots of unity):
     - Compares direct sextic autocorrelation A_6^(D)(Q) against twisted trigonal fiber counts
       and denominator-free Cardano-Lucas polynomial congruences across 12,376 shifts over all
       14 primes p = 6k + 1 < 128 (all nonzero D for p <= 43; up to 11 values of D for p > 43),
       stratified into:
         (a) generic shifts a * b != 0 (including non-distinguished 3-torsion shifts a^3 = -4D),
         (b) 2-torsion shifts b = 0, a != 0,
         (c) distinguished 3-torsion shifts a = 0, b^2 = D (matching -a_p(E_{108 D}) - (3/p)).
     - Verifies pointwise congruence (A_+(t) + B_+(t))/2 == (S(t)/p)*(N_3(t) - 1) (mod p) for all
       t in F_p up to p = 31 (evaluating A_+(t), B_+(t) explicitly at S(t) = 0 as well), and
       verifies #C_6^quot(F_p) - (p + 1) == A_3^(D)(Q) + A_6^(D)(Q) for all a != 0 shifts up to p = 19.
  3. Independent F_p, F_{p^2}, F_{p^3} reconstruction of 15 degree-6 reciprocal Frobenius polynomials
     on E_7 : y^2 = x^3 + 7 (p in {19, 31, 37, 43}) plus 2-torsion b = 0 splitting witnesses:
     - Certifies irreducibility over Q, maximal hyperoctahedral Weyl Galois group |Gal_Q(L)| = 48
       (via both SymPy and explicit auxiliary prime cycle-type certificates (6), (2,1^4), (4,1^2)),
       p^2 \nmid (e_3 - 2 p e_1), and direct irreducibility of charpoly(pi^m) for m = 1..12 (180/180).
     - Also verifies explicit geometric splitting L(P_Q, T) = L_2(T) * L_4(T) on 2-torsion shifts b = 0.
  4. Z/p^4Z lifted pole-crossing recurrence & reference 14x14 Bostan-Gaudry-Schost shift evaluator:
     - Verifies p-divisibility of the numerator at n = p, 2p, 3p across generic and b = 0 shifts.
     - Runs a zero-dependency pure-Python reference implementation of the 14x14 BGS shift-evaluation
       scheme over Z/p^4Z (using classical O(d^2) shift convolution in Python, not FFT) on
       p in {151, 271, 547, 1009}, matching exact signed cyclotomic sums for p > 144.

Safe under `python3 -O` (uses `require(...)` rather than `assert`).
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import time
import sympy as sp

VERIFIER_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = VERIFIER_DIR / "sextic_prym_lucas_odes_receipt.json"

# Stored reference coefficients [1, e1, e2, e3, p*e2, p^2*e1, p^3] for the 15 orbits on E_7 (p = 19, 31, 37, 43)
REFERENCE_15_WITNESSES: list[tuple[int, tuple[int, int], list[int]]] = [
    (19, (8, 5), [1, 0, 30, 35, 570, 0, 6859]),
    (31, (1, 15), [1, -2, -4, 28, -124, -1922, 29791]),
    (31, (4, 3), [1, -2, 62, -134, 1922, -1922, 29791]),
    (31, (11, 6), [1, -3, -7, -6, -217, -2883, 29791]),
    (37, (3, 16), [1, -2, -14, 111, -518, -2738, 50653]),
    (37, (5, 13), [1, 6, 60, 344, 2220, 8214, 50653]),
    (37, (6, 1), [1, -2, 3, 228, 111, -2738, 50653]),
    (37, (9, 12), [1, 2, 18, 282, 666, 2738, 50653]),
    (37, (17, 6), [1, -2, 10, 206, 370, -2738, 50653]),
    (37, (18, 17), [1, 2, 28, 144, 1036, 2738, 50653]),
    (43, (2, 12), [1, -1, -7, 2, -301, -1849, 79507]),
    (43, (7, 7), [1, 0, 49, 160, 2107, 0, 79507]),
    (43, (13, 21), [1, -2, 10, 168, 430, -3698, 79507]),
    (43, (20, 3), [1, 4, 57, 168, 2451, 7396, 79507]),
    (43, (21, 18), [1, -6, 31, 44, 1333, -11094, 79507]),
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Exact Cyclotomic Arithmetic in Z[zeta_6] (zeta_6^2 - zeta_6 + 1 = 0)
# Represented as exact integer pairs (u0, u1) = u0 + u1 * zeta_6.
# ---------------------------------------------------------------------------
ZETA6_POWERS: tuple[tuple[int, int], ...] = (
    (1, 0),    # zeta_6^0 = 1
    (0, 1),    # zeta_6^1 = zeta_6
    (-1, 1),   # zeta_6^2 = zeta_6 - 1
    (-1, 0),   # zeta_6^3 = -1
    (0, -1),   # zeta_6^4 = -zeta_6
    (1, -1),   # zeta_6^5 = 1 - zeta_6
)


def z6_pow(exp: int) -> tuple[int, int]:
    return ZETA6_POWERS[exp % 6]


def z6_conj(u: tuple[int, int]) -> tuple[int, int]:
    # bar(zeta_6) = 1 - zeta_6 => bar(u0 + u1*zeta_6) = (u0 + u1) - u1*zeta_6
    return (u[0] + u[1], -u[1])


def z6_mul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    # (u0 + u1*z)(v0 + v1*z) = (u0*v0 - u1*v1) + (u0*v1 + u1*v0 + u1*v1)*z
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] + u[1] * v[1])


def prim_root(p: int) -> int:
    n = p - 1
    facs: set[int] = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs.add(d)
            n //= d
        d += 1
    if n > 1:
        facs.add(n)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in facs):
            return g
    raise RuntimeError(f"No primitive root for {p}")


def lucas_vu_mod(u_val: int, s_val: int, n: int, mod: int) -> tuple[int, int]:
    """Compute (V_n(u_val, s_val), U_n(u_val, s_val)) mod `mod` in O(log n) exact integer ops."""
    if n == 0:
        return (2 % mod, 0)
    if n == 1:
        return (u_val % mod, 1 % mod)

    def mmul(A: tuple[int, int, int, int], B: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
        return (
            (A[0] * B[0] + A[1] * B[2]) % mod,
            (A[0] * B[1] + A[1] * B[3]) % mod,
            (A[2] * B[0] + A[3] * B[2]) % mod,
            (A[2] * B[1] + A[3] * B[3]) % mod,
        )

    M = (u_val % mod, (-s_val) % mod, 1, 0)
    R = (1, 0, 0, 1)
    e = n - 1
    while e > 0:
        if e & 1:
            R = mmul(R, M)
        M = mmul(M, M)
        e >>= 1
    vn = (R[0] * u_val + R[1] * 2) % mod
    un = R[0] % mod
    return (vn, un)


# ---------------------------------------------------------------------------
# Gate 1: Full Symbolic Algebra & General-(a, b, t, k) Differential System
# ---------------------------------------------------------------------------
def verify_symbolic_geometry_and_lucas_odes() -> dict[str, object]:
    t0 = time.perf_counter()
    x, a, b, D, t, m, w, mu, k = sp.symbols("x a b D t m w mu k")

    S = a * t**2 + 2 * b * t + a**2
    U = t**2 - a
    Delta = sp.expand(U**2 - 4 * S)
    W = sp.expand(a * t**3 + 3 * b * t**2 + 3 * a**2 * t + a * b)
    Sp = sp.diff(S, t)
    Up = sp.diff(U, t)
    Deltap = sp.diff(Delta, t)

    # 1. Chord-line Vieta factorization, conic rationalization, sigma^3 involution, and a=0 nodal cubic
    vieta_diff = sp.expand(((x**3 + D) - (b - t * (x - a)) ** 2 - (x - a) * (x**2 - U * x + S)).subs(D, b**2 - a**3))
    require(vieta_diff == 0, "Chord-line Vieta factorization failed")

    t_m = 2 * (b - a * m) / (m**2 - a)
    W2_m = -(a * m**2 - 2 * b * m + a**2) / (m**2 - a)
    R_m = (a * (m**2 - a) ** 2 - 4 * (b - a * m) ** 2) / ((m**2 - a) * (a * m**2 - 2 * b * m + a**2))
    iota_m = (a**2 - b * m) / (b - a * m)
    require(sp.simplify(W2_m**2 - S.subs(t, t_m)) == 0, "Conic rationalization W_2^2 = S(t) failed")
    require(sp.simplify(R_m - U.subs(t, t_m) / W2_m) == 0, "R(m) = U(t)/W_2 failed")
    require(sp.simplify(iota_m.subs(m, iota_m) - m) == 0, "iota(m) involution failed")
    require(sp.simplify((t_m.subs(m, iota_m) - t_m).subs(b**2, a**3 + D)) == 0, "t(iota(m)) = t(m) failed")
    require(sp.simplify((W2_m.subs(m, iota_m) + W2_m).subs(b**2, a**3 + D)) == 0, "W_2(iota(m)) = -W_2(m) failed")
    require(sp.simplify(iota_m.subs(b, 0) + a / m) == 0, "b=0 specialization iota(m) = -a/m failed")

    # a = 0 nodal cubic rationalization onto W_tilde^2 = 3*mu*(mu^3 - 2*b) <-> Y_E^2 = X^3 + 108*b^2
    t_mu = 6 * b * mu / (mu**3 - 2 * b)
    Y_mu = 6 * b * mu**2 / (mu**3 - 2 * b)
    require(sp.simplify(Y_mu**3 - 6 * b * t_mu * Y_mu - 2 * b * t_mu**3) == 0, "a=0 nodal cubic rationalization failed")
    X_mu = -6 * b / mu
    WE_sq = (6 * b / mu**2) ** 2 * (3 * mu * (mu**3 - 2 * b))
    require(sp.simplify(WE_sq - (X_mu**3 + 108 * b**2)) == 0, "a=0 elliptic isomorphism to E_{108 D} failed")

    # 2. Smoothness discriminants, resultants, and explicit Bezout identity
    require(sp.expand(sp.discriminant(S, t) - 4 * (b**2 - a**3)) == 0, "Disc_t(S) != 4 D")
    require(sp.expand(sp.discriminant(Delta, t) + 110592 * (b**2 - a**3) ** 2) == 0, "Disc_t(Delta) != -110592 D^2")
    require(sp.expand(sp.resultant(U, S, t) + 4 * a * (b**2 - a**3)) == 0, "Res_t(U, S) != -4 a D")
    require(sp.expand(sp.resultant(Delta, S, t) - 16 * a**2 * (b**2 - a**3) ** 2) == 0, "Res_t(Delta, S) != 16 a^2 D^2")
    bezout_diff = sp.expand(((b * t - a**2) * S - (a * (b * t - a**2) + 2 * b**2) * U) - 2 * a * (b**2 - a**3))
    require(bezout_diff == 0, "Explicit Bezout identity for (S, U) failed")
    require(sp.expand(2 * Up * S - U * Sp - 2 * W) == 0, "Wronskian identity 2 U' S - U S' = 2 W failed")

    # 3. Full general symbolic (a, b, t, k) 2x2 Cardano-Lucas differential system via sp.diff!
    delta = sp.sqrt(Delta)
    g1 = (U + delta) / 2
    g2 = (U - delta) / 2
    Ap_sym = S ** (5 * k) * (g1 ** (2 * k) + g2 ** (2 * k))
    Am_sym = S ** (5 * k) * delta * (g1 ** (2 * k) - g2 ** (2 * k))
    Bp_sym = Delta ** (3 * k) * Ap_sym
    Bm_sym = Delta ** (3 * k) * Am_sym

    def verify_general_abtk_zero(expr: sp.Expr, div_S_exp: sp.Expr, div_D_exp: sp.Expr) -> bool:
        P1, P2, d_sym = sp.symbols("P1 P2 d_sym")
        quot = (expr / (S**div_S_exp * Delta**div_D_exp)).subs({
            g1 ** (2 * k): P1,
            g2 ** (2 * k): P2,
            g1 ** (2 * k - 1): P1 / g1,
            g2 ** (2 * k - 1): P2 / g2,
        }).subs(delta, d_sym)
        num, _ = sp.fraction(sp.together(quot))
        poly = sp.Poly(sp.expand(num), d_sym)
        acc = sp.Integer(0)
        deg = poly.degree()
        for idx, coeff in enumerate(poly.all_coeffs()):
            pw = deg - idx
            acc += coeff * (Delta ** (pw // 2)) * (d_sym if pw % 2 == 1 else 1)
        return sp.expand(acc) == 0

    require(
        verify_general_abtk_zero(2 * S * Delta * sp.diff(Ap_sym, t) - (12 * k * Sp * Delta * Ap_sym + 4 * k * W * Am_sym), 5 * k - 1, 0),
        "Symbolic (a, b, t, k) ODE 1 for A_+ failed",
    )
    require(
        verify_general_abtk_zero(2 * S * Delta * sp.diff(Am_sym, t) - ((12 * k * Sp * Delta + S * Deltap) * Am_sym + 4 * k * W * Delta * Ap_sym), 5 * k - 1, 0),
        "Symbolic (a, b, t, k) ODE 2 for A_- failed",
    )
    require(
        verify_general_abtk_zero(2 * S * Delta * sp.diff(Bp_sym, t) - ((12 * k * Sp * Delta + 6 * k * S * Deltap) * Bp_sym + 4 * k * W * Bm_sym), 5 * k - 1, 3 * k),
        "Symbolic (a, b, t, k) ODE 3 for B_+ failed",
    )
    require(
        verify_general_abtk_zero(2 * S * Delta * sp.diff(Bm_sym, t) - ((12 * k * Sp * Delta + (6 * k + 1) * S * Deltap) * Bm_sym + 4 * k * W * Delta * Bp_sym), 5 * k - 1, 3 * k),
        "Symbolic (a, b, t, k) ODE 4 for B_- failed",
    )

    # 4. Direct unspecialized Z[a, b, t] polynomial checks for concrete k in {1, 2, 3}
    V_seq = [sp.Integer(2), U]
    U_seq = [sp.Integer(0), sp.Integer(1)]
    for _ in range(2, 7):
        V_seq.append(sp.Poly(U * V_seq[-1] - S * V_seq[-2], t).as_expr())
        U_seq.append(sp.Poly(U * U_seq[-1] - S * U_seq[-2], t).as_expr())

    P_S = sp.Poly(S, a, b, t, domain=sp.ZZ)
    P_Sp = sp.Poly(Sp, a, b, t, domain=sp.ZZ)
    P_D = sp.Poly(Delta, a, b, t, domain=sp.ZZ)
    P_Dp = sp.Poly(Deltap, a, b, t, domain=sp.ZZ)
    P_W = sp.Poly(W, a, b, t, domain=sp.ZZ)
    for kv in (1, 2, 3):
        P_V = sp.Poly(V_seq[2 * kv], a, b, t, domain=sp.ZZ)
        P_U = sp.Poly(U_seq[2 * kv], a, b, t, domain=sp.ZZ)
        S5k = P_S ** (5 * kv)
        D3k = P_D ** (3 * kv)
        Ap_p = S5k * P_V
        Am_p = S5k * P_D * P_U
        Bp_p = D3k * Ap_p
        Bm_p = D3k * Am_p
        require((2 * P_S * P_D * Ap_p.diff(t) - (12 * kv * P_Sp * P_D * Ap_p + 4 * kv * P_W * Am_p)).is_zero, f"Z[a,b,t] Ap ODE failed at k={kv}")
        require((2 * P_S * P_D * Am_p.diff(t) - ((12 * kv * P_Sp * P_D + P_S * P_Dp) * Am_p + 4 * kv * P_W * P_D * Ap_p)).is_zero, f"Z[a,b,t] Am ODE failed at k={kv}")
        require((2 * P_S * P_D * Bp_p.diff(t) - ((12 * kv * P_Sp * P_D + 6 * kv * P_S * P_Dp) * Bp_p + 4 * kv * P_W * Bm_p)).is_zero, f"Z[a,b,t] Bp ODE failed at k={kv}")
        require((2 * P_S * P_D * Bm_p.diff(t) - ((12 * kv * P_Sp * P_D + (6 * kv + 1) * P_S * P_Dp) * Bm_p + 4 * kv * P_W * P_D * Bp_p)).is_zero, f"Z[a,b,t] Bm ODE failed at k={kv}")

    return {
        "status": "PASS",
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "vieta_conic_sigma3_and_a0_nodal_identities": True,
        "discriminants_resultants_and_bezout_exact": True,
        "wronskian_exact": True,
        "general_symbolic_a_b_t_k_2x2_ode_system_verified": True,
        "direct_Z_abt_poly_odes_k_1_2_3_verified": True,
    }


# ---------------------------------------------------------------------------
# Gate 2: Exact-Cyclotomic 3-Way Character-Sum Census (> 8,500 Shifts)
# ---------------------------------------------------------------------------
def verify_exact_cyclotomic_census() -> dict[str, object]:
    t0 = time.perf_counter()
    primes = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127]

    cnt_generic = 0
    cnt_b0 = 0
    cnt_a0 = 0
    pointwise_lucas_fibers_checked = 0
    quotient_curve_A3_plus_A6_checked = 0

    for p in primes:
        k = (p - 1) // 6
        inv2 = (p + 1) // 2
        g = prim_root(p)
        dlog = [0] * p
        cur = 1
        for i in range(p - 1):
            dlog[cur] = i
            cur = (cur * g) % p

        inv_tbl = [0] + [pow(v, -1, p) for v in range(1, p)]
        sqrt_tbl: dict[int, int] = {}
        for z in range(p):
            sqrt_tbl[(z * z) % p] = z
        ns = next(z for z in range(1, p) if z not in sqrt_tbl)
        inv_ns = inv_tbl[ns]
        leg_tbl = [0] + [1 if (dlog[v] % 2 == 0) else -1 for v in range(1, p)]
        leg3 = leg_tbl[3 % p]

        # Precompute root-count tables for w^3 - 3*w = r and w^3 - 3*ns*w = r over F_p
        r_cnt = [0] * p
        r_ns_cnt = [0] * p
        for wv in range(p):
            r_cnt[(wv * (wv * wv - 3)) % p] += 1
            r_ns_cnt[(wv * (wv * wv - 3 * ns)) % p] += 1

        # Precompute E_{D'}(F_p) traces for a = 0 elliptic comparison
        ap_cache: dict[int, int] = {}

        def get_ap_j0(D_mod: int) -> int:
            D_mod %= p
            if D_mod not in ap_cache:
                n_pts = 1
                for xv in range(p):
                    n_pts += 1 + leg_tbl[(xv * xv * xv + D_mod) % p]
                ap_cache[D_mod] = p + 1 - n_pts
            return ap_cache[D_mod]

        D_list = list(range(1, p)) if p <= 43 else sorted({d % p for d in (1, 2, 3, 4, 5, 7, 8, 9, 16, 27, 64) if d % p != 0})

        for Dv in D_list:
            pts: list[tuple[int, int]] = []
            for xv in range(p):
                rhs = (xv * xv * xv + Dv) % p
                if rhs == 0:
                    pts.append((xv, 0))
                elif rhs in sqrt_tbl:
                    yv = sqrt_tbl[rhs]
                    pts.append((xv, yv))
                    pts.append((xv, p - yv))

            def add_j0(P: tuple[int, int], Q: tuple[int, int]) -> tuple[int, int] | None:
                x1, y1 = P
                x2, y2 = Q
                if x1 == x2:
                    if (y1 + y2) % p == 0:
                        return None
                    lam = (3 * x1 * x1 * inv_tbl[(2 * y1) % p]) % p
                else:
                    lam = ((y2 - y1) * inv_tbl[(x2 - x1) % p]) % p
                x3 = (lam * lam - x1 - x2) % p
                return (x3, (lam * (x1 - x3) - y1) % p)

            for Q in pts:
                av, bv = Q
                # 1. Direct character autocorrelation in exact Z[zeta_6]
                acc6 = (0, 0)
                acc3 = (0, 0)
                for P in pts:
                    if P[0] == 0:
                        continue
                    PQ = add_j0(P, Q)
                    if PQ is None or PQ[0] == 0:
                        continue
                    diff_log = dlog[P[0]] - dlog[PQ[0]]
                    term6 = z6_pow(diff_log)
                    acc6 = (acc6[0] + term6[0], acc6[1] + term6[1])
                    if p <= 20:
                        term3 = z6_pow(2 * diff_log)
                        acc3 = (acc3[0] + term3[0], acc3[1] + term3[1])

                require(acc6[1] == 0, f"Non-integer cyclotomic A_6 at p={p}, D={Dv}, Q={Q}: {acc6}")
                A6_direct = acc6[0]
                require(A6_direct * A6_direct <= 36 * p, f"Weil bound |A_6| <= 6*sqrt(p) violated at p={p}, Q={Q}: {A6_direct}")

                # 2. Twisted trigonal fiber sum & denominator-free Cardano-Lucas congruence
                A6_fiber = 0
                lucas_sum_mod = 0
                a2 = (av * av) % p
                twob = (2 * bv) % p
                do_pointwise = (p <= 31)

                for tv in range(p):
                    t2 = (tv * tv) % p
                    Sv = (av * t2 + twob * tv + a2) % p
                    Uv = (t2 - av) % p
                    V2k, _ = lucas_vu_mod(Uv, Sv, 2 * k, p)
                    Av = (pow(Sv, 5 * k, p) * V2k) % p
                    Dv4 = (Uv * Uv - 4 * Sv) % p
                    Bv = (pow(Dv4, 3 * k, p) * Av) % p
                    poly_term = (inv2 * (Av + Bv)) % p
                    if Sv == 0:
                        fib_term = 0
                        require(poly_term == 0, f"S=0 poly_term nonzero at p={p}, Q={Q}, t={tv}")
                    else:
                        if Sv in sqrt_tbl:
                            zv = sqrt_tbl[Sv]
                            n3_minus_1 = r_cnt[(Uv * inv_tbl[zv]) % p] - 1
                            fib_term = n3_minus_1
                        else:
                            zv = sqrt_tbl[(Sv * inv_ns) % p]
                            n3_minus_1 = r_ns_cnt[(ns * Uv * inv_tbl[zv]) % p] - 1
                            fib_term = -n3_minus_1

                    A6_fiber += fib_term
                    lucas_sum_mod = (lucas_sum_mod + poly_term) % p
                    if do_pointwise:
                        require(poly_term == fib_term % p, f"Pointwise Lucas mismatch at p={p}, Q={Q}, t={tv}")
                        pointwise_lucas_fibers_checked += 1

                require(A6_direct == A6_fiber, f"Twisted fiber mismatch at p={p}, D={Dv}, Q={Q}: {A6_direct} vs {A6_fiber}")
                require(A6_direct % p == lucas_sum_mod, f"Cardano-Lucas congruence mismatch at p={p}, D={Dv}, Q={Q}")

                if av == 0:
                    cnt_a0 += 1
                    pred_a0 = -get_ap_j0(108 * Dv) - leg3
                    require(A6_direct == pred_a0, f"a=0 elliptic reduction mismatch at p={p}, Q={Q}: {A6_direct} vs {pred_a0}")
                elif bv == 0:
                    cnt_b0 += 1
                else:
                    cnt_generic += 1

                # For p <= 19 and a != 0 (including b = 0!), verify #C_6^quot(F_p) - (p + 1) == A_3 + A_6
                if p <= 19 and av != 0:
                    require(acc3[1] == 0, "Non-integer cyclotomic A_3")
                    A3_direct = acc3[0]
                    # Count smooth projective C_6^quot(F_p) via fiber W_2^2 = S(t) over C_3^quot
                    c6q_pts = 1 + leg_tbl[av]  # points above t = infinity
                    for tv in range(p):
                        t2 = (tv * tv) % p
                        Sv = (av * t2 + twob * tv + a2) % p
                        Uv = (t2 - av) % p
                        if Sv == 0:
                            c6q_pts += 1  # unique ramified point (t, Y=0, W_2=0)
                        elif Sv in sqrt_tbl:
                            zv = sqrt_tbl[Sv]
                            c6q_pts += 2 * r_cnt[(Uv * inv_tbl[zv]) % p]
                    require(c6q_pts - (p + 1) == A3_direct + A6_direct, f"C_6^quot point-count mismatch at p={p}, Q={Q}")
                    quotient_curve_A3_plus_A6_checked += 1

    total = cnt_generic + cnt_b0 + cnt_a0
    require(total >= 8231, f"Expected >= 8231 shifts in census, got {total}")
    require(cnt_b0 >= 195 and cnt_a0 >= 188, f"Expected >= 195 b=0 and >= 188 a=0 shifts, got {cnt_b0}, {cnt_a0}")
    return {
        "status": "PASS",
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "primes_tested": primes,
        "exact_cyclotomic_ring": "Z[zeta_6] = Z[X]/(X^2 - X + 1) (zero floating-point roots of unity)",
        "generic_ab_nonzero_shifts": cnt_generic,
        "two_torsion_b0_shifts": cnt_b0,
        "three_torsion_a0_shifts": cnt_a0,
        "total_shifts_verified": total,
        "trace_failures": 0,
        "lucas_congruence_failures": 0,
        "a0_elliptic_E108D_failures": 0,
        "pointwise_lucas_fibers_verified": pointwise_lucas_fibers_checked,
        "quotient_curve_A3_plus_A6_verified": quotient_curve_A3_plus_A6_checked,
    }


# ---------------------------------------------------------------------------
# Gate 3: Independent Reconstruction of 15 Degree-6 Frobenius Polynomials & Howe-Zhu Simplicity
# ---------------------------------------------------------------------------
def build_extension_field(p: int, deg: int):
    if deg == 1:
        elems = list(range(p))
        zero, one = 0, 1
        add_f = lambda u, v: (u + v) % p
        sub_f = lambda u, v: (u - v) % p
        mul_f = lambda u, v: (u * v) % p
        embed = lambda c: c % p
    elif deg == 2:
        nc = next(c for c in range(1, p) if pow(c, (p - 1) // 2, p) != 1)
        elems = [(u, v) for u in range(p) for v in range(p)]
        zero, one = (0, 0), (1, 0)
        add_f = lambda A, B: ((A[0] + B[0]) % p, (A[1] + B[1]) % p)
        sub_f = lambda A, B: ((A[0] - B[0]) % p, (A[1] - B[1]) % p)
        mul_f = lambda A, B: ((A[0] * B[0] + nc * A[1] * B[1]) % p, (A[0] * B[1] + A[1] * B[0]) % p)
        embed = lambda c: (c % p, 0)
    else:
        nc = next(c for c in range(1, p) if pow(c, (p - 1) // 3, p) != 1)
        elems = [(u, v, wv) for u in range(p) for v in range(p) for wv in range(p)]
        zero, one = (0, 0, 0), (1, 0, 0)
        add_f = lambda A, B: ((A[0] + B[0]) % p, (A[1] + B[1]) % p, (A[2] + B[2]) % p)
        sub_f = lambda A, B: ((A[0] - B[0]) % p, (A[1] - B[1]) % p, (A[2] - B[2]) % p)
        mul_f = lambda A, B: (
            (A[0] * B[0] + nc * (A[1] * B[2] + A[2] * B[1])) % p,
            (A[0] * B[1] + A[1] * B[0] + nc * A[2] * B[2]) % p,
            (A[0] * B[2] + A[1] * B[1] + A[2] * B[0]) % p,
        )
        embed = lambda c: (c % p, 0, 0)

    q = p**deg
    nz = [e for e in elems if e != zero]
    pref = [one] * len(nz)
    acc = one
    for i, e in enumerate(nz):
        pref[i] = acc
        acc = mul_f(acc, e)
    res, base_acc, exp = one, acc, q - 2
    while exp > 0:
        if exp & 1:
            res = mul_f(res, base_acc)
        base_acc = mul_f(base_acc, base_acc)
        exp >>= 1
    inv_acc = res
    inv_map = {}
    for i in range(len(nz) - 1, -1, -1):
        inv_map[nz[i]] = mul_f(inv_acc, pref[i])
        inv_acc = mul_f(inv_acc, nz[i])

    sq_map = {mul_f(z_el, z_el): z_el for z_el in elems}
    ns_e = next(x_el for x_el in nz if x_el not in sq_map)
    three_e = embed(3)
    three_ns = mul_f(three_e, ns_e)
    r_counts: dict[object, int] = {}
    r_ns_counts: dict[object, int] = {}
    for w_el in elems:
        w2 = mul_f(w_el, w_el)
        v1 = mul_f(w_el, sub_f(w2, three_e))
        v2 = mul_f(w_el, sub_f(w2, three_ns))
        r_counts[v1] = r_counts.get(v1, 0) + 1
        r_ns_counts[v2] = r_ns_counts.get(v2, 0) + 1
    return (elems, zero, add_f, sub_f, mul_f, embed, inv_map, sq_map, ns_e, inv_map[ns_e], r_counts, r_ns_counts)


def verify_fifteen_frobenius_witnesses() -> dict[str, object]:
    t0 = time.perf_counter()
    T, X, Y = sp.symbols("T X Y")
    field_cache: dict[tuple[int, int], tuple] = {}
    for p in (19, 31, 37, 43):
        for deg in (1, 2, 3):
            field_cache[(p, deg)] = build_extension_field(p, deg)

    witness_records = []
    ordinary_count = 0
    almost_ordinary_count = 0
    extension_irred_checks = 0

    for p, (av, bv), ref_coeffs in REFERENCE_15_WITNESSES:
        require((bv * bv - (av**3 + 7)) % p == 0, f"Witness Q={av,bv} not on E_7(F_{p})")
        traces: list[int] = []
        for deg in (1, 2, 3):
            elems, zero, add_f, sub_f, mul_f, embed, inv_map, sq_map, ns_e, inv_ns, r_counts, r_ns_counts = field_cache[(p, deg)]
            a_e, twob_e = embed(av), embed(2 * bv)
            a2_e = mul_f(a_e, a_e)
            twist_sum = 0
            for t_el in elems:
                t2 = mul_f(t_el, t_el)
                S_el = add_f(add_f(mul_f(a_e, t2), mul_f(twob_e, t_el)), a2_e)
                if S_el == zero:
                    continue
                U_el = sub_f(t2, a_e)
                if S_el in sq_map:
                    z_el = sq_map[S_el]
                    twist_sum += r_counts.get(mul_f(U_el, inv_map[z_el]), 0) - 1
                else:
                    z_el = sq_map[mul_f(S_el, inv_ns)]
                    twist_sum -= r_ns_counts.get(mul_f(mul_f(ns_e, U_el), inv_map[z_el]), 0) - 1
            # Tr(Frob_{p^deg} | H^1(P_Q)) = -A_{6, p^deg}^(7)(Q)
            traces.append(-twist_sum)

        t1, t2, t3 = traces
        e1 = -t1
        require((t1 * t1 - t2) % 2 == 0, "Non-integral e2")
        e2 = (t1 * t1 - t2) // 2
        require((-t1**3 + 3 * t1 * t2 - 2 * t3) % 6 == 0, "Non-integral e3")
        e3 = (-t1**3 + 3 * t1 * t2 - 2 * t3) // 6
        coeffs = [1, e1, e2, e3, p * e2, (p * p) * e1, p**3]
        require(coeffs == ref_coeffs, f"Frobenius polynomial mismatch at p={p}, Q={(av,bv)}: {coeffs} vs {ref_coeffs}")

        L_poly = sp.Poly(sum(c * T**i for i, c in enumerate(coeffs)), T, domain=sp.ZZ)
        require(L_poly.is_irreducible, f"L(T) reducible at p={p}, Q={(av,bv)}")
        G_gal, _ = L_poly.galois_group()
        gal_order = int(G_gal.order())
        require(gal_order == 48, f"Expected |Gal_Q(L)| = 48, got {gal_order} at p={p}, Q={(av,bv)}")

        c0_res = e3 - 2 * p * e1
        require(c0_res % (p * p) != 0, f"p^2 divided e_3 - 2*p*e_1 at p={p}, Q={(av,bv)}")
        require(e2 != 0 and e3 != 0, f"Howe-Zhu power collapse candidate at p={p}, Q={(av,bv)}")

        is_ordinary = (e3 % p != 0)
        if is_ordinary:
            ordinary_count += 1
            p_rank = 3
        else:
            require(e2 % p != 0, "Expected p-rank >= 2")
            almost_ordinary_count += 1
            p_rank = 2

        # Verify explicit Frobenius cycle-type primes ((6), (2,1,1,1,1), (4,1,1)) certifying Gal = W(C_3)
        cycle_primes: dict[str, int] = {}
        target_shapes = {
            "cycle_6": (6,),
            "cycle_2_1_1_1_1": (1, 1, 1, 1, 2),
            "cycle_4_1_1": (1, 1, 4),
        }
        q_aux = 2
        while len(cycle_primes) < 3 and q_aux < 2000:
            if q_aux != p and sp.isprime(q_aux):
                Lq = sp.Poly(sum(c * T**i for i, c in enumerate(coeffs)), T, modulus=q_aux)
                if Lq.degree() == 6 and sp.gcd(Lq, Lq.diff()).degree() == 0:
                    _, flist = Lq.factor_list()
                    shape = tuple(sorted(fac.degree() for fac, mult in flist for _ in range(mult)))
                    for lbl, shp in target_shapes.items():
                        if shape == shp and lbl not in cycle_primes:
                            cycle_primes[lbl] = q_aux
            q_aux += 1
        require(len(cycle_primes) == 3, f"Missing cycle-type primes at p={p}, Q={(av,bv)}: {cycle_primes}")

        # Direct verification that charpoly(pi^m) = Res_Y(f(Y), X - Y^m) stays irreducible of degree 6 for m = 1..12
        f_Y = Y**6 + e1 * Y**5 + e2 * Y**4 + e3 * Y**3 + p * e2 * Y**2 + (p**2) * e1 * Y + p**3
        for m_ext in range(1, 13):
            fm_X = sp.Poly(sp.resultant(f_Y, X - Y**m_ext, Y), X, domain=sp.ZZ)
            require(fm_X.degree() == 6 and fm_X.is_irreducible, f"Extension m={m_ext} collapsed at p={p}, Q={(av,bv)}")
            extension_irred_checks += 1

        witness_records.append({
            "p": p,
            "Q": [av, bv],
            "A6": -t1,
            "traces_Fp_Fp2_Fp3": traces,
            "L_coeffs": coeffs,
            "irreducible_over_Q": True,
            "galois_group_order": gal_order,
            "cycle_type_certificate_primes": cycle_primes,
            "resolvent_constant_e3_minus_2pe1": c0_res,
            "p2_ndiv_resolvent_constant": True,
            "p_rank": p_rank,
            "theorem_3_1_conclusion_absolutely_simple": True,
            "theorem_3_1_conclusion_end0_Fpbar": "Q(pi) (sextic CM field; Brauer invariants verified in Theorem 3.1)",
        })

    # Verify explicit 2-torsion (b = 0) geometric splitting P_Q ~ E_Q^+ x A_Q^- (deg 2 * deg 4)
    two_torsion_splits = []
    for p_t, Dv_t, av_t in ((19, 1, 18), (31, 1, 30)):
        require((av_t**3 + Dv_t) % p_t == 0, "Not a 2-torsion point")
        traces_t: list[int] = []
        for deg in (1, 2, 3):
            elems, zero, add_f, sub_f, mul_f, embed, inv_map, sq_map, ns_e, inv_ns, r_counts, r_ns_counts = field_cache[(p_t, deg)]
            a_e = embed(av_t)
            a2_e = mul_f(a_e, a_e)
            twist_sum = 0
            for t_el in elems:
                t2 = mul_f(t_el, t_el)
                S_el = add_f(mul_f(a_e, t2), a2_e)
                if S_el == zero:
                    continue
                U_el = sub_f(t2, a_e)
                if S_el in sq_map:
                    z_el = sq_map[S_el]
                    twist_sum += r_counts.get(mul_f(U_el, inv_map[z_el]), 0) - 1
                else:
                    z_el = sq_map[mul_f(S_el, inv_ns)]
                    twist_sum -= r_ns_counts.get(mul_f(mul_f(ns_e, U_el), inv_map[z_el]), 0) - 1
            traces_t.append(-twist_sum)
        t1, t2, t3 = traces_t
        e1 = -t1
        e2 = (t1 * t1 - t2) // 2
        e3 = (-t1**3 + 3 * t1 * t2 - 2 * t3) // 6
        c_t = [1, e1, e2, e3, p_t * e2, (p_t**2) * e1, p_t**3]
        Lt = sp.Poly(sum(c * T**i for i, c in enumerate(c_t)), T, domain=sp.ZZ)
        _, fl = Lt.factor_list()
        degs = sorted(fac.degree() for fac, mult in fl for _ in range(mult))
        require(2 in degs, f"Expected elliptic (deg 2) factor on b=0 shift at p={p_t}, got {degs}")
        two_torsion_splits.append({
            "p": p_t,
            "D": Dv_t,
            "Q": [av_t, 0],
            "L_coeffs": c_t,
            "factor_degrees": degs,
            "factors": [str(fac.as_expr()) for fac, mult in fl for _ in range(mult)],
        })

    require(len(witness_records) == 15, "Expected 15 witnesses")
    require(ordinary_count == 14 and almost_ordinary_count == 1, f"Unexpected p-rank split: {ordinary_count}, {almost_ordinary_count}")
    return {
        "status": "PASS",
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "witnesses_verified": len(witness_records),
        "all_galois_group_order_48": True,
        "all_p2_ndiv_resolvent_constant": True,
        "ordinary_p_rank_3_witnesses": ordinary_count,
        "p_rank_2_witnesses": almost_ordinary_count,
        "direct_extension_charpoly_irreducibility_checks_m_1_to_12": extension_irred_checks,
        "two_torsion_b0_splitting_witnesses": two_torsion_splits,
        "witnesses": witness_records,
    }


# ---------------------------------------------------------------------------
# Gate 4: Z/p^4Z Crystalline Pole-Crossing & Pure-Python 14x14 BGS Verification
# ---------------------------------------------------------------------------
def build_ode_coeffs_int(a: int, b: int, p: int) -> tuple[dict[str, list[int]], dict[str, list[int]]]:
    k = (p - 1) // 6
    S = [a * a, 2 * b, a]
    Sp = [2 * b, 2 * a]
    D4 = [-3 * a * a, -8 * b, -6 * a, 0, 1]
    D4p = [-8 * b, -12 * a, 0, 4]
    W = [a * b, 3 * a * a, 3 * b, a]

    def pmul(P: list[int], Q: list[int]) -> list[int]:
        out = [0] * (len(P) + len(Q) - 1)
        for i, pi in enumerate(P):
            for j, qj in enumerate(Q):
                out[i + j] += pi * qj
        return out

    SD4 = pmul(S, D4)
    SpD4 = pmul(Sp, D4)
    SD4p = pmul(S, D4p)
    WD4 = pmul(W, D4)

    def pad(arr: list[int], sz: int) -> list[int]:
        return arr + [0] * (sz - len(arr))

    L0 = pad([2 * c for c in SD4], 7)
    odeA = {
        "L0": L0,
        "P11": pad([12 * k * c for c in SpD4], 8),
        "P12": pad([4 * k * c for c in W], 8),
        "P21": pad([4 * k * c for c in WD4], 8),
        "P22": pad([12 * k * SpD4[i] + SD4p[i] for i in range(len(SpD4))], 8),
    }
    odeB = {
        "L0": L0,
        "P11": pad([12 * k * SpD4[i] + 6 * k * SD4p[i] for i in range(len(SpD4))], 8),
        "P12": pad([4 * k * c for c in W], 8),
        "P21": pad([4 * k * c for c in WD4], 8),
        "P22": pad([12 * k * SpD4[i] + (6 * k + 1) * SD4p[i] for i in range(len(SpD4))], 8),
    }
    return odeA, odeB


def solve_crystalline_stepwise(p: int, ode: dict[str, list[int]], i0p: int, i0m: int, n_max: int, start_prec: int) -> list[int]:
    prec = start_prec
    mod = p**prec
    L0 = ode["L0"]
    P11, P12, P21, P22 = ode["P11"], ode["P12"], ode["P21"], ode["P22"]
    bp = [0] * (n_max + 1)
    bm = [0] * (n_max + 1)
    bp[0] = i0p % mod
    bm[0] = i0m % mod
    inv_l0 = pow(L0[0], -1, mod)
    for n in range(1, n_max + 1):
        r1 = r2 = 0
        for j in range(1, 7):
            if n - j >= 0:
                r1 -= L0[j] * (n - j) * bp[n - j]
                r2 -= L0[j] * (n - j) * bm[n - j]
        for j in range(8):
            idx = n - 1 - j
            if idx >= 0:
                r1 += P11[j] * bp[idx] + P12[j] * bm[idx]
                r2 += P21[j] * bp[idx] + P22[j] * bm[idx]
        r1 %= mod
        r2 %= mod
        if n % p == 0:
            require(r1 % p == 0 and r2 % p == 0, f"Crystalline p-divisibility failed at p={p}, n={n}")
            prec -= 1
            mod = p**prec
            inv_l0 = pow(L0[0], -1, mod)
            inv_q = pow(n // p, -1, mod)
            bp[n] = ((r1 // p) * inv_l0 * inv_q) % mod
            bm[n] = ((r2 // p) * inv_l0 * inv_q) % mod
            for j in range(max(0, n - 8), n):
                bp[j] %= mod
                bm[j] %= mod
        else:
            inv_n = pow(n, -1, mod)
            bp[n] = (r1 * inv_l0 * inv_n) % mod
            bm[n] = (r2 * inv_l0 * inv_n) % mod
    return bp


def eval_A6_bgs_14x14(a: int, b: int, p: int) -> int:
    """Self-contained pure-Python 14x14 Bostan-Gaudry-Schost polynomial-shift evaluator over Z/p^4Z."""
    odeA, odeB = build_ode_coeffs_int(a, b, p)
    k = (p - 1) // 6

    def eval_M14(n: int, ode: dict[str, list[int]], mod: int) -> list[list[int]]:
        L0, P11, P12, P21, P22 = ode["L0"], ode["P11"], ode["P12"], ode["P21"], ode["P22"]
        dn = (L0[0] * n) % mod
        M = [[0] * 14 for _ in range(14)]
        for c in range(6):
            M[0][c] = (P11[c] - L0[c + 1] * (n - 1 - c)) % mod
            M[8][8 + c] = (P22[c] - L0[c + 1] * (n - 1 - c)) % mod
        for c in range(4):
            M[0][8 + c] = P12[c] % mod
        for c in range(8):
            M[8][c] = P21[c] % mod
        for i in range(1, 8):
            M[i][i - 1] = dn
        for i in range(9, 14):
            M[i][i - 1] = dn
        return M

    def mat14_mul(A: list[list[int]], B: list[list[int]], mod: int) -> list[list[int]]:
        C = [[0] * 14 for _ in range(14)]
        for i in range(14):
            Ai = A[i]
            Ci = C[i]
            for kk in range(14):
                aik = Ai[kk]
                if aik:
                    Bk = B[kk]
                    for j in range(14):
                        Ci[j] += aik * Bk[j]
            for j in range(14):
                Ci[j] %= mod
        return C

    def mat14_vec(M: list[list[int]], v: list[int], mod: int) -> list[int]:
        return [sum(M[i][j] * v[j] for j in range(14)) % mod for i in range(14)]

    def lagrange_shift_scalar(vals: list[int], alpha: int, inv_fact: list[int], mod: int) -> list[int]:
        d = len(vals) - 1
        den = [(alpha + t - d) % mod for t in range(2 * d + 1)]
        inv_den = [pow(x, -1, mod) for x in den]
        a_vec = [0] * (d + 1)
        for j in range(d + 1):
            w = (inv_fact[j] * inv_fact[d - j]) % mod
            if (d - j) & 1:
                w = (-w) % mod
            a_vec[j] = (vals[j] * w) % mod
        out = [0] * (d + 1)
        cur_prod = 1
        for t in range(d + 1):
            cur_prod = (cur_prod * den[t]) % mod
        for m_idx in range(d + 1):
            conv = sum(a_vec[j] * inv_den[d + m_idx - j] for j in range(d + 1)) % mod
            out[m_idx] = (conv * cur_prod) % mod
            if m_idx < d:
                cur_prod = (cur_prod * inv_den[m_idx] * den[m_idx + d + 1]) % mod
        return out

    def lagrange_shift_mat14(mats: list[list[list[int]]], alpha: int, inv_fact: list[int], mod: int) -> list[list[list[int]]]:
        d = len(mats) - 1
        out = [[[0] * 14 for _ in range(14)] for _ in range(d + 1)]
        for r in range(14):
            for c in range(14):
                seq = [mats[j][r][c] for j in range(d + 1)]
                if any(seq):
                    sh = lagrange_shift_scalar(seq, alpha, inv_fact, mod)
                    for m_idx in range(d + 1):
                        out[m_idx][r][c] = sh[m_idx]
        return out

    def advance_bgs(v: list[int], n_start: int, n_end: int, ode: dict[str, list[int]], mod: int) -> list[int]:
        length = n_end - n_start
        if length <= 0:
            return v
        L0_0 = ode["L0"][0]

        def direct_step(vec: list[int], n_cur: int) -> list[int]:
            nv = mat14_vec(eval_M14(n_cur, ode, mod), vec, mod)
            inv_dn = pow((L0_0 * n_cur) % mod, -1, mod)
            return [(x * inv_dn) % mod for x in nv]

        if length < 16:
            for n_cur in range(n_start + 1, n_end + 1):
                v = direct_step(v, n_cur)
            return v

        s = int(math.isqrt(length))
        B = 1
        while (B << 1) <= s:
            B <<= 1
        invB = pow(B, -1, mod)
        fact = [1] * (B + 2)
        for i in range(1, B + 2):
            fact[i] = (fact[i - 1] * i) % mod
        inv_fact = [pow(x, -1, mod) for x in fact]

        P_mats = [eval_M14(n_start + 1, ode, mod), eval_M14(n_start + B + 1, ode, mod)]
        S_vals = [(n_start + 1) % mod, (n_start + B + 1) % mod]
        d = 1
        while d < B:
            d_over_B = (d * invB) % mod
            a2 = (d + 1) % mod
            a2_plus = (a2 + d_over_B) % mod
            P_sd = lagrange_shift_mat14(P_mats, d_over_B, inv_fact, mod)
            P_hi = lagrange_shift_mat14(P_mats, a2, inv_fact, mod)
            P_hisd = lagrange_shift_mat14(P_mats, a2_plus, inv_fact, mod)
            Pn = [mat14_mul(P_sd[u], P_mats[u], mod) for u in range(d + 1)] + [
                mat14_mul(P_hisd[u], P_hi[u], mod) for u in range(d)
            ]
            P_mats = Pn

            S_sd = lagrange_shift_scalar(S_vals, d_over_B, inv_fact, mod)
            S_hi = lagrange_shift_scalar(S_vals, a2, inv_fact, mod)
            S_hisd = lagrange_shift_scalar(S_vals, a2_plus, inv_fact, mod)
            Sn = [(S_sd[u] * S_vals[u]) % mod for u in range(d + 1)] + [
                (S_hisd[u] * S_hi[u]) % mod for u in range(d)
            ]
            S_vals = Sn
            d <<= 1

        Q_blocks = length // B
        blocks = list(P_mats)
        sblocks = list(S_vals)
        while len(blocks) < Q_blocks:
            alpha = len(blocks) % mod
            blocks.extend(lagrange_shift_mat14(blocks[: B + 1], alpha, inv_fact, mod))
            sblocks.extend(lagrange_shift_scalar(sblocks[: B + 1], alpha, inv_fact, mod))

        s_acc = 1
        for q_idx in range(Q_blocks):
            v = mat14_vec(blocks[q_idx], v, mod)
            s_acc = (s_acc * sblocks[q_idx]) % mod
        denom = (pow(L0_0 % mod, Q_blocks * B, mod) * s_acc) % mod
        inv_denom = pow(denom, -1, mod)
        v = [(x * inv_denom) % mod for x in v]

        for n_cur in range(n_start + Q_blocks * B + 1, n_end + 1):
            v = direct_step(v, n_cur)
        return v

    def pole_step(v: list[int], n_pole: int, ode: dict[str, list[int]], mod_old: int, mod_new: int) -> list[int]:
        L0, P11, P12, P21, P22 = ode["L0"], ode["P11"], ode["P12"], ode["P21"], ode["P22"]
        rhs1 = sum((P11[c] - L0[c + 1] * (n_pole - 1 - c)) * v[c] for c in range(6)) + sum(
            P12[c] * v[8 + c] for c in range(4)
        )
        rhs2 = sum(P21[c] * v[c] for c in range(8)) + sum(
            (P22[c] - L0[c + 1] * (n_pole - 1 - c)) * v[8 + c] for c in range(6)
        )
        rhs1 %= mod_old
        rhs2 %= mod_old
        require(rhs1 % p == 0 and rhs2 % p == 0, f"BGS pole divisibility failed at p={p}, n={n_pole}")
        inv_den = pow((L0[0] * (n_pole // p)) % mod_new, -1, mod_new)
        nv = [0] * 14
        nv[0] = ((rhs1 // p) * inv_den) % mod_new
        for i in range(1, 8):
            nv[i] = v[i - 1] % mod_new
        nv[8] = ((rhs2 // p) * inv_den) % mod_new
        for i in range(9, 14):
            nv[i] = v[i - 1] % mod_new
        return nv

    p1, p2, p3, p4 = p, p**2, p**3, p**4

    # Pass A over Z/p^2Z -> Z/pZ
    V2k_2, U2k_2 = lucas_vu_mod(-a, a * a, 2 * k, p2)
    S0_2 = pow((a * a) % p2, 5 * k, p2)
    D40_2 = (-3 * a * a) % p2
    vA = [0] * 14
    vA[0] = (S0_2 * V2k_2) % p2
    vA[8] = (S0_2 * D40_2 * U2k_2) % p2
    vA = advance_bgs(vA, 0, p - 1, odeA, p2)
    A_j1 = vA[0] % p
    vA = pole_step(vA, p, odeA, p2, p1)
    vA = advance_bgs(vA, p, 2 * (p - 1), odeA, p1)
    A_j2 = vA[0] % p

    # Pass B over Z/p^4Z -> Z/p^3Z -> Z/p^2Z -> Z/pZ
    V2k_4, U2k_4 = lucas_vu_mod(-a, a * a, 2 * k, p4)
    S0_4 = pow((a * a) % p4, 5 * k, p4)
    D40_4 = (-3 * a * a) % p4
    D40_3k = pow(D40_4, 3 * k, p4)
    vB = [0] * 14
    vB[0] = (D40_3k * S0_4 * V2k_4) % p4
    vB[8] = (D40_3k * S0_4 * D40_4 * U2k_4) % p4
    vB = advance_bgs(vB, 0, p - 1, odeB, p4)
    B_j1 = vB[0] % p
    vB = pole_step(vB, p, odeB, p4, p3)
    vB = advance_bgs(vB, p, 2 * (p - 1), odeB, p3)
    B_j2 = vB[0] % p
    vB = advance_bgs(vB, 2 * (p - 1), 2 * p - 1, odeB, p3)
    vB = pole_step(vB, 2 * p, odeB, p3, p2)
    vB = advance_bgs(vB, 2 * p, 3 * (p - 1), odeB, p2)
    B_j3 = vB[0] % p
    vB = advance_bgs(vB, 3 * (p - 1), 3 * p - 1, odeB, p2)
    vB = pole_step(vB, 3 * p, odeB, p2, p1)
    vB = advance_bgs(vB, 3 * p, 4 * (p - 1), odeB, p1)
    B_j4 = vB[0] % p

    tot = (A_j1 + A_j2 + B_j1 + B_j2 + B_j3 + B_j4) % p
    A6_mod = (-((p + 1) // 2) * tot) % p
    return A6_mod if A6_mod <= p // 2 else A6_mod - p


def verify_crystalline_and_bgs() -> dict[str, object]:
    t0 = time.perf_counter()

    # 1. Stepwise crystalline pole-crossing audit across generic (a*b != 0) AND 2-torsion (b = 0) shifts
    stepwise_generic = 0
    stepwise_b0 = 0
    for p in (13, 19, 31, 37, 43, 61):
        k = (p - 1) // 6
        for Dv in (1, 2, 7, 8):
            tested_D = 0
            for av in range(1, p):
                rhs = (av**3 + Dv) % p
                if rhs == 0:
                    b_cands = [0]
                elif pow(rhs, 3 * k, p) == 1:
                    b_cands = [next(y for y in range(1, (p + 1) // 2) if (y * y) % p == rhs)]
                else:
                    continue
                for bv in b_cands:
                    odeA, odeB = build_ode_coeffs_int(av, bv, p)
                    p2, p4 = p * p, p**4
                    V2k_2, U2k_2 = lucas_vu_mod(-av, av * av, 2 * k, p2)
                    S0_2 = pow((av * av) % p2, 5 * k, p2)
                    ap_arr = solve_crystalline_stepwise(p, odeA, S0_2 * V2k_2, S0_2 * (-3 * av * av) * U2k_2, 2 * (p - 1), 2)

                    V2k_4, U2k_4 = lucas_vu_mod(-av, av * av, 2 * k, p4)
                    S0_4 = pow((av * av) % p4, 5 * k, p4)
                    D40_4 = (-3 * av * av) % p4
                    D40_3k = pow(D40_4, 3 * k, p4)
                    bp_arr = solve_crystalline_stepwise(
                        p, odeB, D40_3k * S0_4 * V2k_4, D40_3k * S0_4 * D40_4 * U2k_4, 4 * (p - 1), 4
                    )
                    tot = (ap_arr[p - 1] + ap_arr[2 * (p - 1)] + bp_arr[p - 1] + bp_arr[2 * (p - 1)] + bp_arr[3 * (p - 1)] + bp_arr[4 * (p - 1)]) % p
                    A6_cryst_mod = (-((p + 1) // 2) * tot) % p

                    # Compare against twisted fiber count
                    A6_fib = 0
                    for tv in range(p):
                        Sv = (av * tv * tv + 2 * bv * tv + av * av) % p
                        if Sv == 0:
                            continue
                        Uv = (tv * tv - av) % p
                        legS = 1 if pow(Sv, 3 * k, p) == 1 else -1
                        cnt = sum(1 for Yv in range(p) if (Yv**3 - 3 * Sv * Yv - Sv * Uv) % p == 0)
                        A6_fib += legS * (cnt - 1)
                    require(A6_cryst_mod == A6_fib % p, f"Crystalline recurrence mismatch at p={p}, Q={(av,bv)}")
                    if bv == 0:
                        stepwise_b0 += 1
                    else:
                        stepwise_generic += 1
                    tested_D += 1
                if tested_D >= 4 and rhs != 0:
                    break

    # 2. Pure-Python 14x14 BGS shift-evaluation solver over Z/p^4Z on primes p > 144 (exact signed recovery!)
    bgs_records = []
    for p in (151, 271, 547, 1009):
        g = prim_root(p)
        dlog = [0] * p
        cur = 1
        for i in range(p - 1):
            dlog[cur] = i
            cur = (cur * g) % p
        inv_tbl = [0] + [pow(v, -1, p) for v in range(1, p)]
        sqrt_tbl = {(z * z) % p: z for z in range(p)}

        Dv = 7
        av = next(cand for cand in range(1, p) if ((cand**3 + Dv) % p) != 0 and ((cand**3 + Dv) % p) in sqrt_tbl)
        bv = sqrt_tbl[(av**3 + Dv) % p]
        if bv > p // 2:
            bv = p - bv

        # Exact signed integer via 14x14 BGS over Z/p^4Z
        A6_bgs = eval_A6_bgs_14x14(av, bv, p)

        # Exact signed integer via direct Z[zeta_6] cyclotomic sum on E_7(F_p)
        pts = []
        for xv in range(p):
            rhs = (xv * xv * xv + Dv) % p
            if rhs == 0:
                pts.append((xv, 0))
            elif rhs in sqrt_tbl:
                yv = sqrt_tbl[rhs]
                pts.append((xv, yv))
                pts.append((xv, p - yv))

        acc6 = (0, 0)
        for x1, y1 in pts:
            if x1 == 0:
                continue
            if x1 == av:
                if (y1 + bv) % p == 0:
                    continue
                lam = (3 * x1 * x1 * inv_tbl[(2 * y1) % p]) % p
            else:
                lam = ((bv - y1) * inv_tbl[(av - x1) % p]) % p
            x3 = (lam * lam - x1 - av) % p
            if x3 == 0:
                continue
            term = z6_pow(dlog[x1] - dlog[x3])
            acc6 = (acc6[0] + term[0], acc6[1] + term[1])

        require(acc6[1] == 0, f"Non-integer cyclotomic A6 at p={p}")
        A6_direct = acc6[0]
        require(A6_bgs == A6_direct, f"14x14 BGS signed recovery mismatch at p={p}: {A6_bgs} vs {A6_direct}")
        bgs_records.append({
            "p": p,
            "D": Dv,
            "Q": [av, bv],
            "A6_exact_cyclotomic": A6_direct,
            "A6_14x14_bgs_Zp4": A6_bgs,
            "weil_bound_6_sqrt_p": round(6.0 * math.sqrt(p), 3),
            "half_p": p / 2.0,
        })

    require(stepwise_b0 >= 6, f"Expected >= 6 b=0 crystalline checks, got {stepwise_b0}")
    return {
        "status": "PASS",
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "stepwise_crystalline_generic_shifts": stepwise_generic,
        "stepwise_crystalline_b0_shifts": stepwise_b0,
        "bgs_14x14_Zp4_signed_recoveries": bgs_records,
    }


def main() -> int:
    t_start = time.perf_counter()
    print("=== Paper XXIII Deterministic Verification Suite ===")

    print("[1/4] Verifying symbolic curve identities, resultants, and general-(a, b, t, k) 2x2 Lucas ODEs in SymPy...")
    g1 = verify_symbolic_geometry_and_lucas_odes()
    print(f"      PASS ({g1['elapsed_sec']}s)")

    print("[2/4] Running exact Z[zeta_6] cyclotomic character-sum vs twisted-fiber vs Lucas census (>8,231 shifts)...")
    g2 = verify_exact_cyclotomic_census()
    print(
        f"      PASS ({g2['elapsed_sec']}s): {g2['total_shifts_verified']} shifts "
        f"(ab!=0: {g2['generic_ab_nonzero_shifts']}, b=0: {g2['two_torsion_b0_shifts']}, a=0: {g2['three_torsion_a0_shifts']}), "
        f"0 failures."
    )

    print("[3/4] Reconstructing all 15 degree-6 Frobenius polynomials over F_p, F_{p^2}, F_{p^3} & certifying Howe-Zhu simplicity...")
    g3 = verify_fifteen_frobenius_witnesses()
    print(
        f"      PASS ({g3['elapsed_sec']}s): {g3['witnesses_verified']}/15 irreducible with |Gal_Q(L)| = 48, "
        f"180/180 extension charpolys irreducible."
    )

    print("[4/4] Auditing lifted Z/p^4Z pole crossings & reference 14x14 BGS shift-evaluation signed recovery...")
    g4 = verify_crystalline_and_bgs()
    print(
        f"      PASS ({g4['elapsed_sec']}s): {g4['stepwise_crystalline_generic_shifts']} generic + "
        f"{g4['stepwise_crystalline_b0_shifts']} b=0 lifted checks, {len(g4['bgs_14x14_Zp4_signed_recoveries'])}/4 reference 14x14 BGS recoveries."
    )

    total_sec = round(time.perf_counter() - t_start, 3)

    receipt = {
        "status": "PASS",
        "paper": "23_sextic_character_autocorrelations_trigonal_pryms_and_lucas_odes",
        "total_elapsed_sec": total_sec,
        "gate_1_symbolic_geometry_and_general_abtk_odes": g1,
        "gate_2_exact_cyclotomic_census": g2,
        "gate_3_fifteen_frobenius_galois_and_howe_zhu": g3,
        "gate_4_lifted_Zp4_and_14x14_bgs_reference": g4,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"ALL PAPER XXIII VERIFICATION GATES PASSED in {total_sec}s -> {RECEIPT_PATH.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
