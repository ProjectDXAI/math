#!/usr/bin/env python3
"""Deterministic multi-curve, multi-ring verifier for Paper VI:
  Exact G_18 Cubic Character-Sum Reductions, Universal Halphen-Gauss-Manin
  p-Curvature and Double-Pole Crystalline Stabilization, and Affine Kirillov
  Factorization of Elliptic Chord-Product Kernels.

Uses explicit RuntimeError checks (never bare assert) so `python3 -O` enforces
100% of verification gates. Writes `verifiers/g18_hgm_kirillov_receipt.json`.
"""
from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path

import numpy as np
import sympy as sp

VERIFIER_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = VERIFIER_DIR / "g18_hgm_kirillov_receipt.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def legendre(a: int, p: int) -> int:
    v = a % p
    if v == 0:
        return 0
    return 1 if pow(v, (p - 1) // 2, p) == 1 else -1


def modinv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


# ---------------------------------------------------------------------------
# 1. Exact Symbolic Z-Ring Verification (General A, B, D)
# ---------------------------------------------------------------------------
def verify_symbolic_identities() -> dict:
    x, y, a, b, s, D, A, B, z, u, al, t, L = sp.symbols(
        "x y a b s D A B z u al t L"
    )
    Z0, Z1, U_s, V_s, x1, y1, x2, c1, c2, r1, r2 = sp.symbols(
        "Z0 Z1 U_s V_s x1 y1 x2 c1 c2 r1 r2"
    )

    def reduce_on_E(expr):
        P = sp.Poly(sp.expand(expr), y)
        deg = P.degree()
        ep, op = sp.Integer(0), sp.Integer(0)
        for idx, c in enumerate(P.all_coeffs()):
            k = deg - idx
            if k % 2 == 0:
                ep += c * (x**3 + s**2) ** (k // 2)
            else:
                op += c * (x**3 + s**2) ** (k // 2)

        def red_b(e):
            Pb = sp.Poly(sp.expand(e), b)
            db = Pb.degree()
            e0, e1 = sp.Integer(0), sp.Integer(0)
            for idx, c in enumerate(Pb.all_coeffs()):
                k = db - idx
                if k % 2 == 0:
                    e0 += c * (a**3 + s**2) ** (k // 2)
                else:
                    e1 += c * (a**3 + s**2) ** (k // 2)
            return sp.expand(e0), sp.expand(e1)

        return red_b(ep) + red_b(op)

    # 1a. 3-torsion chord cube identity on E_D: y^2 = x^3 + s^2
    Nh = a**2 * x - 2 * s * (s - b)
    Dh = a**2 * (y + s) - a * (s - b) * x
    xPQ_num = (y - b) ** 2 - (x + a) * (x - a) ** 2
    yPQ_s_num = (y - b) * (x * (x - a) ** 2 - xPQ_num) + (s - y) * (x - a) ** 3
    require(
        all(r == 0 for r in reduce_on_E(yPQ_s_num * Dh**3 - (b + s) * (y + s) * (x - a) ** 3 * Nh**3)),
        "3-torsion chord cube identity failed",
    )

    # 1b. T_3-orbit norm & linear law
    x1_t = 2 * s * (s - y) / x**2
    x2_t = 2 * s * (s + y) / x**2

    def h_nd(X_e, Yps_e, scale):
        return (
            sp.expand((a**2 * X_e - 2 * s * (s - b)) * scale),
            sp.expand((a**2 * Yps_e - a * (s - b) * X_e) * scale),
        )

    n0, d0 = h_nd(x, y + s, sp.Integer(1))
    n1, d1 = h_nd(x1_t, 2 * s * (y - s) ** 2 / x**3, x**3)
    n2, d2 = h_nd(x2_t, -4 * s**2 * (y + s) / x**3, x**3)
    require(all(r == 0 for r in reduce_on_E((b + s) * n0 * n1 * n2 - d0 * d1 * d2)), "T3 orbit norm failed")
    e1_num = n0 * d1 * d2 + d0 * n1 * d2 + d0 * d1 * n2
    e2_num = d0 * n1 * n2 + n0 * d1 * n2 + n0 * n1 * d2
    require(all(r == 0 for r in reduce_on_E(a * e1_num - (b + s) * e2_num)), "T3 orbit linear law failed")

    # 1b2. Exact Z_0 Z_1 Z_2 = 1 identity: (b+s) * h_0^2 * h_1 * x(P)/x(P+Q) = 1
    #      and dihedral relation h_Q(-P - Q) = h_Q(P - T_3) = h_2
    require(
        all(r == 0 for r in reduce_on_E((b + s) * n0**2 * n1 * x * (x - a) ** 2 - d0**2 * d1 * xPQ_num)),
        "Z_0 Z_1 Z_2 = 1 chord product identity failed",
    )
    yPQ_num = (y - b) * (x * (x - a) ** 2 - xPQ_num) - y * (x - a) ** 3
    n_tau = a**2 * xPQ_num - 2 * s * (s - b) * (x - a) ** 2
    d_tau = a**2 * (-yPQ_num + s * (x - a) ** 3) - a * (s - b) * xPQ_num * (x - a)
    require(
        all(r == 0 for r in reduce_on_E(n_tau * (x - a) * d2 - d_tau * n2)),
        "Dihedral involution relation h_Q(-P-Q) = h_Q(P - T_3) failed",
    )

    # 1c. Newton Kani-Rosen curve E_UV(al) and 3-isogeny to universal X_1(3) curve E(u)
    Z2 = 1 / (Z0 * Z1)
    S1 = Z0 + Z1 + Z2
    S2 = 1 / Z0 + 1 / Z1 + 1 / Z2
    U_e, V_e = S1 + S2, S1 * S2
    require(
        sp.simplify((V_e - 3) - (Z1 / Z0 + Z2 / Z1 + Z0 / Z2 + Z0 / Z1 + Z1 / Z2 + Z2 / Z0)) == 0,
        "Newton pair sum failed",
    )
    require(
        sp.simplify((U_e**3 - 3 * U_e * V_e - 6 * V_e + 9) - (3 + Z0**3 + Z1**3 + Z2**3 + Z0**(-3) + Z1**(-3) + Z2**(-3))) == 0,
        "Newton cube sum failed",
    )
    require(
        sp.expand(
            (V_s - 3) ** 2
            - (al + 2) * (U_s**3 - 3 * U_s * V_s - 6 * V_s + 9)
            - (V_s**2 + 3 * (al + 2) * U_s * V_s + 6 * (al + 1) * V_s - (al + 2) * U_s**3 - 9 * (al + 1))
        ) == 0,
        "E_UV(al) algebraic curve identity failed",
    )
    a1 = 3 * (al + 2)
    a3 = 6 * (al + 1) * (al + 2)
    a6 = 9 * (al + 1) * (al + 2) ** 2
    b2, b4, b6 = a1**2, a1 * a3, a3**2 + 4 * a6
    c4 = b2**2 - 24 * b4
    c6 = -(b2**3) + 36 * b2 * b4 - 216 * b6
    Delta_uv = (c4**3 - c6**2) / 1728
    j_UV = sp.simplify(c4**3 / Delta_uv)
    u_sub = (al - 2) / (al + 1)
    c_sub = 1 / (27 * u_sub)
    j3 = -((216 * c_sub + 1) ** 3) / (c_sub * (27 * c_sub - 1) ** 3)
    require(sp.simplify(j_UV - j3) == 0, "j(E_UV) == j_3(1/(27u)) 3-isogeny failed")

    # 1d. Trigonal Cardano duality & Clebsch invariants
    require(
        sp.expand(4 * u * (u + 1) ** 2 + (L * u**2 - 1 / L) ** 2 - (L**2 * u**4 + 4 * u**3 + 6 * u**2 + 4 * u + 1 / L**2)) == 0,
        "Trigonal Cardano duality failed",
    )
    B_num = -64 * t**3 * (t - 1) ** 2
    C_num = 8192 * t**6 * (t - 1) ** 4
    D_num = -32 * t**4 * (t - 1) ** 2 * (16 * t**2 - 31 * t + 16)
    require(sp.expand(C_num - 2 * B_num**2) == 0, "Clebsch 3C=2B^2 failed")
    require(
        sp.expand(256 * t * (t - 1) ** 2 * D_num**2 + B_num**3 * (16 * t**2 - 31 * t + 16) ** 2) == 0,
        "Clebsch D^2/B^3 failed",
    )

    # 1e. Universal HGM curve tangency & linearization
    hgmFx = 18 * B * (x**2 + y * z) + 12 * A * B + 4 * A**2 * x
    hgmFy = 3 * (2 * A**2 * y + 3 * A * B * z + 9 * B * x**2 * z + 9 * B * x * y)
    hgmFz = -9 * B * (y + x * z) + 2 * A**2 * z
    Delta0 = 4 * A**3 + 27 * B**2
    require(
        sp.expand(
            2 * y * hgmFy
            - (3 * x**2 + A) * hgmFx
            - 2 * Delta0 * x
            - 6 * (2 * A**2 + 9 * B * x) * (y**2 - x**3 - A * x - B)
        ) == 0,
        "HGM tangency failed",
    )
    uu, ww = sp.symbols("uu ww")
    dx_l, dy_l, dz_l = 2 * y * uu, (3 * x**2 + A) * uu, -x * uu + ww
    dFx_l = sp.diff(hgmFx, x) * dx_l + sp.diff(hgmFx, y) * dy_l + sp.diff(hgmFx, z) * dz_l
    dFz_l = sp.diff(hgmFz, x) * dx_l + sp.diff(hgmFz, y) * dy_l + sp.diff(hgmFz, z) * dz_l
    require(sp.expand(dFx_l - 2 * hgmFy * uu - 2 * y * (-2 * A**2 * uu + 9 * B * ww)) == 0, "HGM lin X failed")
    require(
        sp.expand(dFz_l + hgmFx * uu + x * (-2 * A**2 * uu + 9 * B * ww) - (3 * A * B * uu + 2 * A**2 * ww)) == 0,
        "HGM lin Z failed",
    )

    # 1f. General-D 1D affine chord-product collapse, quartic dual curve, & Sylvester catalecticant
    require(
        sp.expand(
            (x1**2 * x2 - 2 * D) ** 2
            - 4 * D * y1**2
            - x1**2 * (x1**2 * x2**2 - 4 * D * (x1 + x2))
            + 4 * D * (y1**2 - x1**3 - D)
        ) == 0,
        "General-D affine chord-product ideal identity failed",
    )
    AA, BB, CC = x1**2, -2 * D, 2 * y1
    require(
        sp.expand(8 * D * AA**3 * BB + (BB**2 - D * CC**2) ** 2 - 16 * D**2 * (y1**2 - x1**3 - D) * (y1**2 + x1**3 - D)) == 0,
        "General-D affine dual curve ideal identity failed",
    )
    h = [c1 * r1**k + c2 * r2**k for k in range(5)]
    det3 = h[0] * (h[2] * h[4] - h[3] ** 2) - h[1] * (h[1] * h[4] - h[2] * h[3]) + h[2] * (h[1] * h[3] - h[2] ** 2)
    require(sp.expand(det3) == 0, "Sylvester Waring rank-2 catalecticant failed")

    return {
        "all_universal_Z_ring_identities_exact": True,
        "general_D_identities_verified": True,
    }


# ---------------------------------------------------------------------------
# 2. Exhaustive General-E_D Cubic Autocorrelation A_3^(D)(Q) & Genus-2 A_2^(D)(Q)
# ---------------------------------------------------------------------------
def count_E_u(p: int, uv: int) -> int:
    cnt = 1
    u2 = (uv * uv) % p
    tu = (3 * uv) % p
    for X in range(p):
        bb = (tu * X + u2) % p
        rhs = (4 * pow(X, 3, p) + bb * bb) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return p + 1 - cnt


def ec_pts_Fp(p: int, A: int, B: int) -> list[tuple[int, int]]:
    sq: dict[int, list[int]] = {}
    for y in range(p):
        sq.setdefault((y * y) % p, []).append(y)
    pts = []
    for x in range(p):
        rhs = (x * x * x + A * x + B) % p
        if rhs in sq:
            for y in sq[rhs]:
                pts.append((x, y))
    return pts


def ec_add_Fp(P, Q, A: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * modinv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * modinv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def verify_g18_cubic_and_genus2_autocorr() -> dict:
    # Cubic A_3^(D)(Q) exhaustive across D in {1, 2, 3, 5, 7} and p in {13, 19, 31, 37, 73}
    # (plus extended prime p = 109 for D = 2, 5)
    total_orbits = 0
    zero_root_orbits = 0
    one_root_orbits = 0
    three_root_orbits = 0

    test_grid = [
        (13, [1, 2, 3, 5, 7]),
        (19, [1, 2, 3, 5, 7]),
        (31, [1, 2, 3, 5, 7]),
        (37, [1, 2, 3, 5, 7]),
        (73, [1, 2, 3, 5, 7]),
        (109, [2, 5]),
    ]
    for p, D_list in test_grid:
        # Find primitive 3rd root of unity in F_p
        g = 2
        while pow(g, (p - 1) // 3, p) == 1:
            g += 1
        w = pow(g, (p - 1) // 3, p)
        e3 = (p - 1) // 3
        chi3_map = {1: 1.0 + 0.0j, w: complex(-0.5, math.sqrt(3) / 2), (w * w) % p: complex(-0.5, -math.sqrt(3) / 2)}
        chi3_tbl = [0.0j] + [chi3_map[pow(x, e3, p)] for x in range(1, p)]

        for D in D_list:
            pts = ec_pts_Fp(p, 0, D)
            legD = legendre(D, p)
            seen_a3 = set()
            for Q in pts:
                a, b = Q
                if a == 0 or b == 0:
                    continue
                a3 = pow(a, 3, p)
                if a3 in seen_a3:
                    continue
                seen_a3.add(a3)
                # Direct O(p) cubic autocorrelation sum
                s_dir = 0.0j
                for P in pts:
                    if P[0] == a and (P[1] + b) % p == 0:
                        continue
                    PQ = ec_add_Fp(P, Q, 0, p)
                    if PQ is not None:
                        s_dir += chi3_tbl[P[0]] * chi3_tbl[PQ[0]].conjugate()
                require(abs(s_dir.imag) < 1e-6, f"Non-real A_3 at p={p}, D={D}")
                A3_dir = int(round(s_dir.real))

                # Formula via X_1(3) roots of alpha^3 - 3*alpha = 2 + 4*D/a^3
                cQ = (2 + 4 * D * modinv(a3, p)) % p
                roots = [al for al in range(p) if (pow(al, 3, p) - 3 * al - cQ) % p == 0]
                A3_pred = -legD * sum(
                    count_E_u(p, ((al - 2) * modinv(al + 1, p)) % p) for al in roots
                )
                require(
                    A3_dir == A3_pred,
                    f"A_3 mismatch at p={p}, D={D}, Q={Q}: dir={A3_dir}, pred={A3_pred}",
                )
                if legD == -1:
                    require(len(roots) == 1, f"Expected 1 root for (D/p)=-1 at p={p}, D={D}")
                    require(abs(A3_dir) <= 2 * math.sqrt(p) + 1e-9, "Rank-2 SU(2) bound violated")
                    require((p + 1 - A3_dir) % 3 == 0, "Rational 3-torsion divisibility violated")
                    one_root_orbits += 1
                else:
                    if len(roots) == 0:
                        require(A3_dir == 0, "0-root orbit must vanish identically")
                        zero_root_orbits += 1
                    else:
                        require(len(roots) == 3, f"Expected 0 or 3 roots for (D/p)=+1, got {len(roots)}")
                        require(abs(A3_dir) <= 6 * math.sqrt(p) + 1e-9, "Rank-3 bound violated")
                        three_root_orbits += 1
                total_orbits += 1

    # Companion quadratic autocorrelation A_2^(D)(Q) vs genus-2 Clebsch curve H_Q^(D)
    # when (D/p) = +1 so s = sqrt(D) in F_p and lambda_Q = (b+s)/(b-s) in F_p^*:
    # H_Q^(D): W^2 = u*(lambda_Q*u^4 + 4*u^3 + 6*u^2 + 4*u + lambda_Q^{-1})
    quad_matches = 0
    for p in [19, 37, 43]:
        for D in [1, 2, 3, 5, 7]:
            if legendre(D, p) != 1:
                continue
            s_val = next(y for y in range(1, p) if (y * y) % p == D % p)
            pts = ec_pts_Fp(p, 0, D)
            tested = 0
            for Q in pts:
                a, b = Q
                if a == 0 or b == 0 or (b - s_val) % p == 0 or (b + s_val) % p == 0:
                    continue
                lam = ((b + s_val) * modinv(b - s_val, p)) % p
                inv_lam = modinv(lam, p)
                # Direct quadratic autocorrelation A_2 = sum_{P != O, -Q} leg(x(P)*x(P+Q))
                A2_dir = 0
                for P in pts:
                    if P[0] == a and (P[1] + b) % p == 0:
                        continue
                    PQ = ec_add_Fp(P, Q, 0, p)
                    if PQ is not None:
                        A2_dir += legendre(P[0] * PQ[0], p)
                # Count points on H_Q^(D) (smooth projective genus-2 curve: 1 point at infinity for deg 5)
                # Wait: sum_{u in F_p} leg(u*(lam*u^4 + 4*u^3 + 6*u^2 + 4*u + inv_lam)) = -a_1(H_Q)
                # Exact relation: A2_dir + 2 (accounting for P=O,-Q omitted vs u=-1,0,inf) — let's check exact identity!
                # Collinear chord P, -P-Q, Q: x(P)*x(P+Q) = (x(P)+x(P+Q))... specifically:
                # By Mobius t = ((b+s)*u + (b-s))/(a*(u+1)), u in P^1 \ {-1, 0, inf} maps 1-to-1 to chord lines
                # with two points {P, -P-Q} per chord (each contributing leg(x(P)*x(P+Q)))!
                # Let's check exact H_Q Legendre sum S_H = sum_{u=0}^{p-1} leg(f(u)):
                S_H = 0
                for uu in range(p):
                    val = (uu * (lam * pow(uu, 4, p) + 4 * pow(uu, 3, p) + 6 * uu * uu + 4 * uu + inv_lam)) % p
                    S_H += legendre(val, p)
                # At u = -1, f(-1) = -(lam - 4 + 6 - 4 + inv_lam) = -(lam + inv_lam - 2) = -4*D/a^3 -> leg(-4D/a^3) = leg(-a).
                # Exact relation: A2_dir = S_H - leg(-a) - leg(x(2Q)*a)? Let's verify:
                # For P = Q (tangent chord): t = 3a^2/(2b) gives u_tan, P = Q and -2Q have x(Q)x(2Q) counted twice on H_Q?
                # Wait: on H_Q, u runs over all F_p; u = 0 gives f(0) = 0 (contribution 0); u = -1 corresponds to vertical chord x=a (P=Q,-Q -> O);
                # Every other u gives a chord meeting E at P and R = -P-Q with leg(x(P)x(R)) = leg(f(u)) when P != R,
                # and each unordered pair {P, -P-Q} gives 2 ordered points (P and -P-Q), whereas on E the chord x=a has P=Q (not -Q) contributing leg(x(Q)x(2Q))!
                # Wait: for EACH chord slope t, there are 2 points P, R = -P-Q; on H_Q, each u with leg(f(u))=+1 gives 2 W-values,
                # so S_H = sum_u leg(f(u)) counts EACH unordered pair ONCE, so 2*S_H? No: t -> u is 1-to-1! Wait: each u gives ONE chord,
                # which contains TWO points P and R = -P-Q unless P = R (2*P = -Q), so sum_{P} leg(x(P)x(P+Q)) = 2 * sum_{chords} leg(x(P)x(R))!
                # Wait: let's check both u = -1 (vertical line through Q, -Q) and 2-torsion!
                # Actually on E_D: x_1 x_2 = t^2*a - 2*b*t + ... wait: for y = t(x-a) - b, (t(x-a)-b)^2 = x^3 + D
                # => x^3 - t^2 x^2 + (2at^2 + 2bt) x - (a^2 t^2 + 2abt + b^2 - D) = 0.
                # Since x = a is a root, dividing by (x - a) gives:
                # x^2 + (a - t^2) x + (a^2 + a t^2 + 2 b t) = 0  (since a^3 + b^2 - D = 2a^3? Wait: b^2 - D = a^3 => const = -(a^2 t^2 + 2abt + a^3)/(-a) = a t^2 + 2bt + a^2!).
                # YES!! Product of the other two roots x(P) * x(-P-Q) = a*t^2 + 2*b*t + a^2!
                # Wait: x(-P-Q) = x(P+Q)!!
                # And discriminant of the quadratic in x is (a - t^2)^2 - 4(a t^2 + 2 b t + a^2) = t^4 - 6 a t^2 - 8 b t - 3 a^2.
                # So a slope t gives 2 points iff leg(disc(t)) = +1, 1 point iff disc(t)=0, 0 points iff leg(disc(t))=-1!
                # Therefore A2_dir = sum_{t in F_p} (1 + leg(disc(t))) * leg(a*t^2 + 2*b*t + a^2) - (boundary at P = Q where t = 3a^2/(2b) and P = O/-Q)!
                # Wait: in (1 + leg(disc(t))) * leg(a*t^2 + 2*b*t + a^2):
                #   1) sum_t leg(a*t^2 + 2*b*t + a^2) = -leg(a) (exact quadratic character sum since disc = 4(b^2 - a^3) = 4D != 0)!
                #   2) sum_t leg(disc(t) * (a*t^2 + 2*b*t + a^2)) IS the exact genus-2 Legendre sum S_H (since Mobius t -> u maps the degree-6 sextic to u*quartic(u))!
                # Let's check A2_dir + leg(a) == S_H! (Wait: check sign of leading coeff of u-substitution!)
                # Let's test directly via the exact degree-6 sextic sum S6 = sum_t leg((t^4 - 6*a*t^2 - 8*b*t - 3*a^2)*(a*t^2 + 2*b*t + a^2))!
                S6 = 0
                for tt in range(p):
                    prod_t = (a * tt * tt - 2 * b * tt + a * a) % p
                    disc_t = ((a - tt * tt) ** 2 - 4 * prod_t) % p
                    S6 += legendre(disc_t * prod_t, p)
                require(
                    A2_dir == S6 - legendre(a, p),
                    f"Exact genus-2 sextic identity failed at p={p}, D={D}, Q={Q}: A2={A2_dir}, S6-leg(a)={S6 - legendre(a, p)}",
                )
                # Under t = ((b+s)*u + (b-s))/(a*(u+1)), disc(t)*prod(t) = -(4*s^2/(a*(u+1)^3))^2 * H_Q(u),
                # so leg(disc(t(u))*prod(t(u))) = leg(-1) * leg(H_Q(u)) for every u != -1 (where t -> inf)
                # and t = (b+s)/a corresponds to u -> inf (where H_Q omits infinity).
                sign_mob = legendre(-1, p)
                val_m1 = (-(lam - 4 + 6 - 4 + inv_lam)) % p
                t_inf_u = ((b + s_val) * modinv(a, p)) % p
                prod_inf = (a * t_inf_u**2 - 2 * b * t_inf_u + a * a) % p
                disc_inf = ((a - t_inf_u**2) ** 2 - 4 * prod_inf) % p
                term_t_inf_u = legendre(disc_inf * prod_inf, p)
                require(
                    sign_mob * (S_H - legendre(val_m1, p)) == S6 - term_t_inf_u,
                    f"Norm-1 torus Mobius H_Q match failed at p={p}, D={D}, Q={Q}",
                )
                quad_matches += 1
                tested += 1
                if tested >= 4:
                    break

    # Verify reciprocal Hasse-Witt second-row identity row2(tau) == (c_{p-2}(tau^-1), c_{p-1}(tau^-1)),
    # exact Cartier-Manin congruences a_1 = Tr(M_HW) mod p, a_2 = det(M_HW) mod p,
    # and the p = 73, tau = 18 vs 30 row-1 collision / row-2 separation example.
    u_hw = sp.Symbol("u")
    def hw_mat_mod_p(p_h: int, tau_h: int) -> list[list[int]]:
        inv_t = modinv(tau_h, p_h)
        fp = sp.Poly(u_hw * (tau_h * u_hw**4 + 4 * u_hw**3 + 6 * u_hw**2 + 4 * u_hw + inv_t), u_hw, modulus=p_h) ** ((p_h - 1) // 2)
        return [
            [int(fp.nth(p_h - 1)) % p_h, int(fp.nth(p_h - 2)) % p_h],
            [int(fp.nth(2 * p_h - 1)) % p_h, int(fp.nth(2 * p_h - 2)) % p_h],
        ]

    hw_recip_checks = 0
    for p_h, taus_h in [(19, [2, 5]), (37, [2, 10]), (73, [18, 30])]:
        for tau_h in taus_h:
            M_t = hw_mat_mod_p(p_h, tau_h)
            M_inv = hw_mat_mod_p(p_h, modinv(tau_h, p_h))
            require(
                M_t[1][0] == M_inv[0][1] and M_t[1][1] == M_inv[0][0],
                f"Hasse-Witt reciprocal row-2 symmetry failed at p={p_h}, tau={tau_h}",
            )
            inv_t = modinv(tau_h, p_h)
            S_h = sum(
                legendre((uu * (tau_h * pow(uu, 4, p_h) + 4 * pow(uu, 3, p_h) + 6 * uu * uu + 4 * uu + inv_t)) % p_h, p_h)
                for uu in range(p_h)
            )
            require((-S_h) % p_h == (M_t[0][0] + M_t[1][1]) % p_h, f"Cartier-Manin trace mismatch at p={p_h}, tau={tau_h}")
            hw_recip_checks += 1
    M_73_18 = hw_mat_mod_p(73, 18)
    M_73_30 = hw_mat_mod_p(73, 30)
    require(
        M_73_18 == [[44, 21], [58, 21]] and M_73_30 == [[44, 21], [17, 25]],
        f"p=73 Hasse-Witt separation mismatch: {M_73_18} vs {M_73_30}",
    )
    # Also verify p=7, D=1, Q=(1,3) (irreducible cubic, F_7-simple charpoly X^6 + 16 X^3 + 343)
    # and p=37, D=25, Q=(1,10) (irreducible cubic t^3 - 3t - 28 over F_37, yet charpoly
    # X^6 - 110 X^3 + 37^3 splits over Q into the Frobenius polynomials of y^2 = x^3 + B, B in {9,3,1}).
    cQ_7 = (2 + 4 * 1 * modinv(1, 7)) % 7
    require([al for al in range(7) if (pow(al, 3, 7) - 3 * al - cQ_7) % 7 == 0] == [], "Expected 0 roots at p=7, D=1, Q=(1,3)")
    cQ_37 = (2 + 4 * 25 * modinv(1, 37)) % 37
    require(cQ_37 == 28 and [al for al in range(37) if (pow(al, 3, 37) - 3 * al - cQ_37) % 37 == 0] == [], "Expected 0 roots at p=37, D=25, Q=(1,10)")
    X_sym = sp.Symbol("X")
    require(sp.Poly(X_sym**6 + 16 * X_sym**3 + 7**3, X_sym).is_irreducible, "p=7 charpoly should be irreducible over Q")
    require(
        sp.expand((X_sym**2 - 11 * X_sym + 37) * (X_sym**2 + X_sym + 37) * (X_sym**2 + 10 * X_sym + 37) - (X_sym**6 - 110 * X_sym**3 + 37**3)) == 0,
        "p=37 charpoly factorization mismatch",
    )
    aps_37 = {}
    for B_ec in (9, 3, 1):
        cnt = 1 + sum(1 if (x**3 + B_ec) % 37 == 0 else (2 if legendre((x**3 + B_ec) % 37, 37) == 1 else 0) for x in range(37))
        aps_37[B_ec] = 38 - cnt
    require(aps_37 == {9: 11, 3: -1, 1: -10}, f"p=37 elliptic trace mismatch: {aps_37}")

    return {
        "cubic_A3_total_orbits_exact": total_orbits,
        "cubic_0_root_orbits": zero_root_orbits,
        "cubic_1_root_SU2_orbits": one_root_orbits,
        "cubic_3_root_orbits": three_root_orbits,
        "quadratic_A2_genus2_HQ_matches": quad_matches,
        "hasse_witt_reciprocal_row2_checks": hw_recip_checks,
        "p73_row1_shared_row2_distinct": {"tau18": M_73_18, "tau30": M_73_30},
        "p37_irreducible_cubic_splits_over_Fp_traces": aps_37,
    }


# ---------------------------------------------------------------------------
# 3. HGM Double-Pole k=p^2 Stabilization, Katz-Igusa Psi_p, & Pure Char-p Anomalous Log
# ---------------------------------------------------------------------------
def rcb_add(P, Q, A: int, B: int, M: int):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * B) % M
    t0 = (X1 * X2) % M
    t1 = (Y1 * Y2) % M
    t2 = (Z1 * Z2) % M
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % M
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % M
    t5 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % M
    Z3 = (A * t4 + b3 * t2) % M
    X3 = (t1 - Z3) % M
    Z3 = (t1 + Z3) % M
    Y3 = (X3 * Z3) % M
    t1 = (3 * t0) % M
    t2 = (A * t2) % M
    t4 = (b3 * t4) % M
    t1 = (t1 + t2) % M
    t2 = (A * (t0 - t2)) % M
    t4 = (t4 + t2) % M
    Y3 = (Y3 + t1 * t4) % M
    X3 = (t3 * X3 - t5 * t4) % M
    Z3 = (t5 * Z3 + t3 * t1) % M
    return (X3, Y3, Z3)


def rcb_mul(k: int, P, A: int, B: int, M: int):
    R = (0, 1, 0)
    Q = P
    while k:
        if k & 1:
            R = rcb_add(R, Q, A, B, M)
        Q = rcb_add(Q, Q, A, B, M)
        k >>= 1
    return R


def canonical_lift_and_zeta(p: int, A: int, B: int, P0: tuple[int, int], ordP: int, m_prec: int):
    M = p**m_prec
    x, y = P0
    for _ in range(m_prec + 2):
        f = (y * y - (x**3 + A * x + B)) % M
        y = (y - f * pow(2 * y, -1, M)) % M
    inv_pm = pow(pow(p, m_prec, ordP), -1, ordP)
    Pl = rcb_mul((p**m_prec) * inv_pm, (x, y, 1), A, B, M)
    iz = pow(Pl[2], -1, M)
    Px, Py = (Pl[0] * iz) % M, (Pl[1] * iz) % M

    def eadd_aff(P1, P2):
        x1, y1 = P1
        x2, y2 = P2
        if x1 % p == x2 % p:
            lam = ((x1 * x1 + x1 * x2 + x2 * x2 + A) * pow(y1 + y2, -1, M)) % M
        else:
            lam = ((y2 - y1) * pow(x2 - x1, -1, M)) % M
        x3 = (lam * lam - x1 - x2) % M
        y3 = (lam * (x1 - x3) - y1) % M
        return (x3, y3), lam

    S = 0
    curr = (Px, Py)
    for _ in range(1, ordP - 1):
        curr, lam = eadd_aff((Px, Py), curr)
        S = (S + lam) % M
    zc = (-pow(ordP, -1, M) * S) % M
    return Px, Py, zc


def run_hgm_ode_mod_pm(p: int, A0: int, B0: int, xc0: int, yc0: int, zc0: int, D: int, m_prec: int):
    M = p**m_prec

    def rmul(a, b):
        out = [0] * D
        for i in range(D):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(D - i):
                out[i + j] = (out[i + j] + ai * b[j]) % M
        return out

    def rinv(a):
        i0 = pow(a[0], -1, M)
        out = [i0] + [0] * (D - 1)
        for k in range(1, D):
            s = sum(a[j] * out[k - j] for j in range(1, k + 1)) % M
            out[k] = (-s * i0) % M
        return out

    A_ser = [A0 % M, 1] + [0] * (D - 2)
    A2_ser = rmul(A_ser, A_ser)
    A3_ser = rmul(A2_ser, A_ser)
    D0_ser = [(4 * A3_ser[i] + (27 * B0 * B0 if i == 0 else 0)) % M for i in range(D)]
    invD0 = rinv(D0_ser)
    inv2 = pow(2, -1, M)
    inv2y0 = pow(2 * yc0, -1, M)
    xs = [xc0 % M] + [0] * (D - 1)
    ys = [yc0 % M] + [0] * (D - 1)
    zs = [zc0 % M] + [0] * (D - 1)
    rhs_x = [0] * D
    rhs_z = [0] * D
    pole_divs = []
    for k in range(D - 1):
        m = k
        x2_m = sum(xs[j] * xs[m - j] for j in range(m + 1)) % M
        yz_m = sum(ys[j] * zs[m - j] for j in range(m + 1)) % M
        a2x_m = sum(A2_ser[j] * xs[m - j] for j in range(m + 1)) % M
        rhs_x[m] = (9 * B0 * (x2_m + yz_m) + 6 * B0 * A_ser[m] + 2 * a2x_m) % M
        xz_m = sum(xs[j] * zs[m - j] for j in range(m + 1)) % M
        a2z_m = sum(A2_ser[j] * zs[m - j] for j in range(m + 1)) % M
        rhs_z[m] = ((-9 * B0 * inv2) * (ys[m] + xz_m) + a2z_m) % M
        dx_k = sum(invD0[j] * rhs_x[k - j] for j in range(k + 1)) % M
        dz_k = sum(invD0[j] * rhs_z[k - j] for j in range(k + 1)) % M
        step = k + 1
        vp, tmp = 0, step
        while tmp % p == 0:
            vp += 1
            tmp //= p
        if vp > 0:
            pk = p**vp
            ok = (dx_k % pk == 0) and (dz_k % pk == 0)
            pole_divs.append((step, vp, ok))
            if not ok:
                return None, None, None, pole_divs
            inv_tmp = pow(tmp, -1, M)
            xs[step] = ((dx_k // pk) * inv_tmp) % M
            zs[step] = ((dz_k // pk) * inv_tmp) % M
        else:
            inv_s = pow(step, -1, M)
            xs[step] = (dx_k * inv_s) % M
            zs[step] = (dz_k * inv_s) % M
        x3_s = 0
        for i in range(step + 1):
            xi = xs[i]
            if xi == 0:
                continue
            for j in range(step + 1 - i):
                x3_s = (x3_s + xi * xs[j] * xs[step - i - j]) % M
        ax_s = sum(A_ser[j] * xs[step - j] for j in range(step + 1)) % M
        y2o = sum(ys[j] * ys[step - j] for j in range(1, step)) % M
        ys[step] = ((x3_s + ax_s - y2o) * inv2y0) % M
    return xs, ys, zs, pole_divs


def verify_Ntorsion_mod_p(p: int, A0: int, B0: int, N: int, xs, ys, D: int) -> bool:
    def rmul_p(a, b):
        out = [0] * D
        for i in range(D):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(D - i):
                out[i + j] = (out[i + j] + ai * b[j]) % p
        return tuple(out)

    def radd_p(a, b):
        return tuple((a[i] + b[i]) % p for i in range(D))

    def rsub_p(a, b):
        return tuple((a[i] - b[i]) % p for i in range(D))

    ZERO = (0,) * D
    ONE = (1,) + (0,) * (D - 1)
    Ap = (A0 % p, 1) + (0,) * (D - 2)
    b3p = ((3 * B0) % p,) + (0,) * (D - 1)

    def eadd_p(P, Q):
        X1, Y1, Z1 = P
        X2, Y2, Z2 = Q
        t0, t1, t2 = rmul_p(X1, X2), rmul_p(Y1, Y2), rmul_p(Z1, Z2)
        t3 = rsub_p(rmul_p(radd_p(X1, Y1), radd_p(X2, Y2)), radd_p(t0, t1))
        t4 = rsub_p(rmul_p(radd_p(X1, Z1), radd_p(X2, Z2)), radd_p(t0, t2))
        t5 = rsub_p(rmul_p(radd_p(Y1, Z1), radd_p(Y2, Z2)), radd_p(t1, t2))
        Z3 = radd_p(rmul_p(b3p, t2), rmul_p(Ap, t4))
        X3 = rsub_p(t1, Z3)
        Z3 = radd_p(t1, Z3)
        Y3 = rmul_p(X3, Z3)
        t1 = radd_p(radd_p(t0, t0), t0)
        t2 = rmul_p(Ap, t2)
        t4 = rmul_p(b3p, t4)
        t1 = radd_p(t1, t2)
        t2 = rmul_p(Ap, rsub_p(t0, t2))
        t4 = radd_p(t4, t2)
        Y3 = radd_p(Y3, rmul_p(t1, t4))
        X3 = rsub_p(rmul_p(t3, X3), rmul_p(t5, t4))
        Z3 = radd_p(rmul_p(t5, Z3), rmul_p(t3, t1))
        return (X3, Y3, Z3)

    R = (ZERO, ONE, ZERO)
    Q = (tuple(v % p for v in xs), tuple(v % p for v in ys), ONE)
    k = N
    while k:
        if k & 1:
            R = eadd_p(R, Q)
        Q = eadd_p(Q, Q)
        k >>= 1
    return all(v == 0 for v in R[0]) and all(v == 0 for v in R[2])


def verify_hgm_doublepole_and_anomalous() -> dict:
    # 3a. Double-pole k = p^2 stabilization at constant precision m = 4 (p = 5, 7, 11)
    dp_rows = []
    for p, A0, B0 in [(5, 1, 1), (7, 2, 1), (11, 1, 6)]:
        pts = ec_pts_Fp(p, A0, B0)
        N = len(pts) + 1
        P0 = next(
            P
            for P in pts
            if P[1] != 0
            and all(rcb_mul(N // q, (P[0], P[1], 1), A0, B0, p)[2] % p != 0 for q in sp.factorint(N))
        )
        D = p * p + 3
        xc_gt, yc_gt, zc_gt = canonical_lift_and_zeta(p, A0, B0, P0, N, 6)
        xs_gt, ys_gt, zs_gt, _ = run_hgm_ode_mod_pm(p, A0, B0, xc_gt, yc_gt, zc_gt, D, 6)
        require(xs_gt is not None, f"Ground-truth HGM failed at p={p}")

        M3 = p**3
        xs3, _, _, _ = run_hgm_ode_mod_pm(p, A0, B0, xc_gt % M3, yc_gt % M3, zc_gt % M3, D, 3)
        first_bad_m3 = next((k for k in range(D) if (xs3[k] - xs_gt[k]) % p != 0), D)
        require(first_bad_m3 == p * p, f"Expected m=3 failure right at k=p^2={p*p}, got {first_bad_m3}")

        M4 = p**4
        xs4, ys4, zs4, poles4 = run_hgm_ode_mod_pm(p, A0, B0, xc_gt % M4, yc_gt % M4, zc_gt % M4, D, 4)
        require(xs4 is not None, f"m=4 HGM failed at p={p}")
        require(
            all((xs4[k] - xs_gt[k]) % p == 0 and (zs4[k] - zs_gt[k]) % p == 0 for k in range(D)),
            f"m=4 mod-p mismatch at p={p}",
        )
        # Verify proved numerator-error valuation >= m - 1 at double pole k = p^2 (p^2 * e_{p^2} == 0 mod p^{m-1})
        require(
            (p * p * (xs4[p * p] - xs_gt[p * p])) % (p**3) == 0
            and (p * p * (zs4[p * p] - zs_gt[p * p])) % (p**3) == 0,
            f"m=4 double-pole numerator-error valuation < m-1 at p={p}",
        )
        require(verify_Ntorsion_mod_p(p, A0, B0, N, xs4, ys4, D), f"m=4 [N]P=O failed at p={p}")
        require(poles4[-1][2], f"Double pole p^2 divisibility failed at p={p}")
        dp_rows.append({"p": p, "N": N, "D": D, "factorial_loss": p + 1, "m3_fail": first_bad_m3, "m4_exact": True, "num_err_val_ge_m_minus_1": True})

    # 3b. Exact 16/16 Katz-Igusa perturbation Jacobian across 4 ordinary curves (incl. j=0 invariance)
    jac_exact = 0
    for p_t, A_t, B_t in [(13, 0, 2), (43, 0, 7), (13, 2, 4), (19, 2, 9)]:
        pts = ec_pts_Fp(p_t, A_t, B_t)
        N_t = len(pts) + 1
        P0 = next(
            P
            for P in pts
            if P[0] != 0
            and P[1] != 0
            and all(rcb_mul(N_t // q, (P[0], P[1], 1), A_t, B_t, p_t)[2] % p_t != 0 for q in sp.factorint(N_t))
        )
        xc0, yc0, zc0 = canonical_lift_and_zeta(p_t, A_t, B_t, P0, N_t, 2)
        p2 = p_t * p_t
        xs0, _, zs0, _ = run_hgm_ode_mod_pm(p_t, A_t, B_t, xc0, yc0, zc0, p_t + 1, 2)
        xs_dz, _, zs_dz, _ = run_hgm_ode_mod_pm(p_t, A_t, B_t, xc0, yc0, (zc0 + p_t) % p2, p_t + 1, 2)
        dy_p = ((3 * P0[0] ** 2 + A_t) * modinv(2 * P0[1], p_t)) % p_t
        xs_dx, _, zs_dx, _ = run_hgm_ode_mod_pm(
            p_t, A_t, B_t, (xc0 + p_t) % p2, (yc0 + p_t * dy_p) % p2, zc0, p_t + 1, 2
        )
        x0, y0 = P0
        inv2y0 = modinv(2 * y0, p_t)
        meas = [
            (xs_dz[p_t] - xs0[p_t]) % p_t,
            (zs_dz[p_t] - zs0[p_t]) % p_t,
            (xs_dx[p_t] - xs0[p_t]) % p_t,
            (zs_dx[p_t] - zs0[p_t]) % p_t,
        ]
        X = sp.Symbol("X")
        fp = sp.Poly(X**3 + A_t * X + B_t, X, modulus=p_t)
        H = int((fp ** ((p_t - 1) // 2)).nth(p_t - 1)) % p_t
        dH = int((((p_t - 1) // 2) * sp.Poly(X, X, modulus=p_t) * (fp ** ((p_t - 3) // 2))).nth(p_t - 1)) % p_t
        D0 = (4 * A_t**3 + 27 * B_t**2) % p_t
        sE = (9 * B_t * modinv(2 * D0, p_t)) % p_t
        wH = (2 * modinv(9 * B_t, p_t) * (D0 * dH + A_t * A_t * H)) % p_t
        pred = [
            (2 * y0 * sE * H * H) % p_t,
            (sE * wH * H - x0 * sE * H * H) % p_t,
            (sE * H * (x0 * H - wH)) % p_t,
            (sE * (wH - x0 * H) * (x0 * H - wH) * inv2y0) % p_t,
        ]
        require(meas == pred, f"Katz-Igusa Jacobian mismatch on p={p_t}, A={A_t}, B={B_t}")
        if A_t == 0:
            require(wH == 0, "Expected w_H = 0 at j = 0")
            dwp_dz = (meas[1] + x0 * meas[0] * inv2y0) % p_t
            dwp_dx = (meas[3] + x0 * meas[2] * inv2y0) % p_t
            require(dwp_dz == 0 and dwp_dx == 0, "j=0 lift-independence failed")
        jac_exact += 4

    # 3c. Pure characteristic-p anomalous discrete-logarithm homomorphism (zero p-adic lifting!)
    anom_checks = 0
    for p_a in [13, 19]:
        found = None
        for A_a in range(1, p_a):
            for B_a in range(1, p_a):
                if (4 * A_a**3 + 27 * B_a**2) % p_a == 0:
                    continue
                pts_a = ec_pts_Fp(p_a, A_a, B_a)
                if len(pts_a) + 1 == p_a:
                    found = (A_a, B_a, pts_a)
                    break
            if found:
                break
        require(found is not None, f"Could not find anomalous curve at p={p_a}")
        A_a, B_a, pts_a = found
        # Compute pure char-p HGM k = p - 1 obstruction (RHS_x / (2*y0*sE*H)) at Z = 0
        D0_a = (4 * A_a**3 + 27 * B_a**2) % p_a
        sE_a = (9 * B_a * modinv(2 * D0_a, p_a)) % p_a
        G_a = next(P for P in pts_a if P[1] != 0)

        def hgm_char_p_log(P0):
            # Integrate mod p (m_prec = 1!) up to k = p - 1 at Z = 0, extract (invD0*rhs_x)_{p-1} / (2*y0*sE)
            x0, y0 = P0
            D_len = p_a
            A_ser = [A_a % p_a, 1] + [0] * (D_len - 2)
            def rmul_p(u, v):
                out = [0] * D_len
                for i in range(D_len):
                    if u[i]:
                        for j in range(D_len - i):
                            out[i + j] = (out[i + j] + u[i] * v[j]) % p_a
                return out
            A2 = rmul_p(A_ser, A_ser)
            A3 = rmul_p(A2, A_ser)
            D0s = [(4 * A3[i] + (27 * B_a * B_a if i == 0 else 0)) % p_a for i in range(D_len)]
            i0 = modinv(D0s[0], p_a)
            invD0 = [i0] + [0] * (D_len - 1)
            for k in range(1, D_len):
                invD0[k] = (-sum(D0s[j] * invD0[k - j] for j in range(1, k + 1)) * i0) % p_a
            inv2 = modinv(2, p_a)
            inv2y0 = modinv(2 * y0, p_a)
            xs = [x0] + [0] * (D_len - 1)
            ys = [y0] + [0] * (D_len - 1)
            zs = [0] + [0] * (D_len - 1)
            rhs_x, rhs_z = [0] * D_len, [0] * D_len
            for k in range(D_len):
                x2_m = sum(xs[j] * xs[k - j] for j in range(k + 1)) % p_a
                yz_m = sum(ys[j] * zs[k - j] for j in range(k + 1)) % p_a
                a2x_m = sum(A2[j] * xs[k - j] for j in range(k + 1)) % p_a
                rhs_x[k] = (9 * B_a * (x2_m + yz_m) + 6 * B_a * A_ser[k] + 2 * a2x_m) % p_a
                xz_m = sum(xs[j] * zs[k - j] for j in range(k + 1)) % p_a
                a2z_m = sum(A2[j] * zs[k - j] for j in range(k + 1)) % p_a
                rhs_z[k] = ((-9 * B_a * inv2) * (ys[k] + xz_m) + a2z_m) % p_a
                dx_k = sum(invD0[j] * rhs_x[k - j] for j in range(k + 1)) % p_a
                dz_k = sum(invD0[j] * rhs_z[k - j] for j in range(k + 1)) % p_a
                if k == p_a - 1:
                    return (dx_k * inv2y0 * modinv(sE_a, p_a)) % p_a
                inv_s = modinv(k + 1, p_a)
                xs[k + 1] = (dx_k * inv_s) % p_a
                zs[k + 1] = (dz_k * inv_s) % p_a
                x3_s = 0
                for i in range(k + 2):
                    if xs[i]:
                        for j in range(k + 2 - i):
                            x3_s = (x3_s + xs[i] * xs[j] * xs[k + 1 - i - j]) % p_a
                ax_s = sum(A_ser[j] * xs[k + 1 - j] for j in range(k + 2)) % p_a
                y2o = sum(ys[j] * ys[k + 1 - j] for j in range(1, k + 1)) % p_a
                ys[k + 1] = ((x3_s + ax_s - y2o) * inv2y0) % p_a
            raise RuntimeError("Unreachable")

        phi_G = hgm_char_p_log(G_a)
        require(phi_G != 0, f"Anomalous pure char-p homomorphism vanished at p={p_a}")
        cur = G_a
        for k_mul in range(1, p_a):
            if cur[1] != 0:
                phi_kG = hgm_char_p_log(cur)
                require(
                    phi_kG == (k_mul * phi_G) % p_a,
                    f"Pure char-p anomalous homomorphism failed at p={p_a}, k={k_mul}",
                )
                anom_checks += 1
            cur = ec_add_Fp(cur, G_a, A_a, p_a)

    # 3d. Supersingular curve k = p - 1 obstruction check on E_{1,4}/F_{13} (H = 0, w_H = 6 != 0):
    # First (x) component vanishes identically while second (z) component equals s_E*w_H*(-Z^p - S_{N-1}(P)) != 0.
    p_ss, A_ss, B_ss = 13, 1, 4
    P_ss = (2, 1)
    x0_ss, y0_ss = P_ss
    Z_sym = sp.Symbol("Z")
    A_ser_ss = [A_ss % p_ss, 1] + [0] * (p_ss - 2)
    def rmul_ss(u_l, v_l):
        out = [0] * p_ss
        for i in range(p_ss):
            for j in range(p_ss - i):
                out[i + j] = (out[i + j] + u_l[i] * v_l[j]) % p_ss
        return out
    A2_ss = rmul_ss(A_ser_ss, A_ser_ss)
    A3_ss = rmul_ss(A2_ss, A_ser_ss)
    D0_ss = [(4 * A3_ss[i] + (27 * B_ss * B_ss if i == 0 else 0)) % p_ss for i in range(p_ss)]
    i0_ss = modinv(D0_ss[0], p_ss)
    invD0_ss = [i0_ss] + [0] * (p_ss - 1)
    for k in range(1, p_ss):
        invD0_ss[k] = (-sum(D0_ss[j] * invD0_ss[k - j] for j in range(1, k + 1)) * i0_ss) % p_ss
    inv2_ss = modinv(2, p_ss)
    inv2y0_ss = modinv(2 * y0_ss, p_ss)
    xs_ss = [sp.Integer(x0_ss)] + [sp.Integer(0)] * (p_ss - 1)
    ys_ss = [sp.Integer(y0_ss)] + [sp.Integer(0)] * (p_ss - 1)
    zs_ss = [Z_sym] + [sp.Integer(0)] * (p_ss - 1)
    rx_ss, rz_ss = [sp.Integer(0)] * p_ss, [sp.Integer(0)] * p_ss
    ss_comp_x, ss_comp_z = None, None
    for k in range(p_ss):
        x2_m = sum(xs_ss[j] * xs_ss[k - j] for j in range(k + 1))
        yz_m = sum(ys_ss[j] * zs_ss[k - j] for j in range(k + 1))
        a2x_m = sum(A2_ss[j] * xs_ss[k - j] for j in range(k + 1))
        rx_ss[k] = sp.Poly(9 * B_ss * (x2_m + yz_m) + 6 * B_ss * A_ser_ss[k] + 2 * a2x_m, Z_sym, modulus=p_ss).as_expr()
        xz_m = sum(xs_ss[j] * zs_ss[k - j] for j in range(k + 1))
        a2z_m = sum(A2_ss[j] * zs_ss[k - j] for j in range(k + 1))
        rz_ss[k] = sp.Poly((-9 * B_ss * inv2_ss) * (ys_ss[k] + xz_m) + a2z_m, Z_sym, modulus=p_ss).as_expr()
        dx_k = sp.Poly(sum(invD0_ss[j] * rx_ss[k - j] for j in range(k + 1)), Z_sym, modulus=p_ss).as_expr()
        dz_k = sp.Poly(sum(invD0_ss[j] * rz_ss[k - j] for j in range(k + 1)), Z_sym, modulus=p_ss).as_expr()
        if k == p_ss - 1:
            ss_comp_x = sp.Poly(dx_k * inv2y0_ss, Z_sym, modulus=p_ss).as_expr()
            ss_comp_z = sp.Poly(dz_k + x0_ss * ss_comp_x, Z_sym, modulus=p_ss).as_expr()
            break
        inv_s = modinv(k + 1, p_ss)
        xs_ss[k + 1] = sp.Poly(dx_k * inv_s, Z_sym, modulus=p_ss).as_expr()
        zs_ss[k + 1] = sp.Poly(dz_k * inv_s, Z_sym, modulus=p_ss).as_expr()
        x3_s = sum(xs_ss[i] * xs_ss[j] * xs_ss[k + 1 - i - j] for i in range(k + 2) for j in range(k + 2 - i))
        ax_s = sum(A_ser_ss[j] * xs_ss[k + 1 - j] for j in range(k + 2))
        y2o = sum(ys_ss[j] * ys_ss[k + 1 - j] for j in range(1, k + 1))
        ys_ss[k + 1] = sp.Poly((x3_s + ax_s - y2o) * inv2y0_ss, Z_sym, modulus=p_ss).as_expr()
    require(ss_comp_x == 0, f"Expected supersingular x-obstruction 0, got {ss_comp_x}")
    require(
        sp.Poly(ss_comp_z - (5 * Z_sym**13 + 5), Z_sym, modulus=p_ss).as_expr() == 0,
        f"Unexpected supersingular z-obstruction: {ss_comp_z}",
    )

    return {
        "double_pole_m4_curves": dp_rows,
        "katz_igusa_jacobian_entries_exact": jac_exact,
        "pure_char_p_anomalous_log_points_exact": anom_checks,
        "supersingular_E14_p13_obstruction": {"comp_x": str(ss_comp_x), "comp_z": str(ss_comp_z)},
    }


# ---------------------------------------------------------------------------
# 4. General-D Affine Kirillov Reduction, Kloosterman-Salie DFT, & Catalecticant
# ---------------------------------------------------------------------------
def gf_rank(rows: list[list[int]], ncols: int, p: int) -> int:
    mat = [r[:] for r in rows]
    rank = 0
    for col in range(ncols):
        piv = next((r for r in range(rank, len(mat)) if mat[r][col] % p != 0), -1)
        if piv == -1:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv = modinv(mat[rank][col], p)
        row_r = mat[rank]
        for c in range(col, ncols):
            row_r[c] = (row_r[c] * inv) % p
        for r in range(rank + 1, len(mat)):
            f = mat[r][col]
            if f:
                row_i = mat[r]
                for c in range(col, ncols):
                    row_i[c] = (row_i[c] - f * row_r[c]) % p
        rank += 1
    return rank


def catalecticant_rank(F: list[int], p: int) -> tuple[int, int]:
    D = len(F) - 1
    m = D // 2 + 1
    fact = [1] * (D + 1)
    for k in range(1, D + 1):
        fact[k] = (fact[k - 1] * k) % p
    inv_fact = [1] * (D + 1)
    inv_fact[D] = modinv(fact[D], p)
    for k in range(D - 1, -1, -1):
        inv_fact[k] = (inv_fact[k + 1] * (k + 1)) % p
    scaled = [(F[k] * ((fact[k] * fact[D - k] % p) * inv_fact[D] % p)) % p for k in range(D + 1)]
    rows = [[scaled[i + j] for j in range(m)] for i in range(m)]
    return gf_rank(rows, m, p), m


def verify_affine_kirillov_and_catalecticant() -> dict:
    # 4a. General-D exact affine collapse & quartic dual curve across D in {2, 3, 5, 7}
    pair_checks = 0
    dual_checks = 0
    for p, D in [(349, 2), (349, 5), (733, 3), (1051, 7)]:
        pts = [P for P in ec_pts_Fp(p, 0, D) if P[0] != 0 and P[1] != 0][:48]
        for P1 in pts:
            x1, y1 = P1
            a1 = (x1 * x1 * modinv(2 * y1, p)) % p
            b1 = ((-D) * modinv(y1, p)) % p
            require(
                (8 * D * pow(a1, 3, p) * b1 + pow(b1 * b1 - D, 2, p)) % p == 0,
                f"Quartic dual curve failed for p={p}, D={D}",
            )
            dual_checks += 1
            for P2 in pts:
                x2 = P2[0]
                lhs = legendre(x1 * x1 * x2 * x2 - 4 * D * (x1 + x2), p)
                z = (a1 * x2 + b1) % p
                rhs = legendre(z * z - D, p)
                require(lhs == rhs, f"1D affine collapse mismatch at p={p}, D={D}")
                pair_checks += 1

    # 4b. Kloosterman-Salie DFT Weil bound (<= 2*sqrt(p)) & 100% active spectrum across general D
    kloos_rows = []
    for p, D in [(349, 2), (733, 3), (1051, 5), (4099, 7)]:
        g_vec = np.array([legendre(z * z - D, p) for z in range(p)], dtype=np.float64)
        G_hat = np.fft.fft(g_vec)
        ac = np.abs(G_hat[1:])
        max_ratio = float(np.max(ac)) / math.sqrt(p)
        require(max_ratio <= 2.0 + 1e-6, f"Weil bound violated: {max_ratio}")
        require(bool(np.all(ac > 1e-6)), f"Expected 100% active Kloosterman-Salie spectrum at p={p}, D={D}")
        kloos_rows.append({"p": p, "D": D, "max_ac_over_sqrt_p": round(max_ratio, 4), "active": p - 1})

    # 4c. Exact Kirillov O(L*p) matvec (p=349, D=2, L=2048 -> 5.87x op reduction) + sharp rank wall
    p_demo, D_demo = 349, 2
    pts_d = [P for P in ec_pts_Fp(p_demo, 0, D_demo) if P[0] != 0 and P[1] != 0]
    rng = random.Random(20261222)
    L_demo = 2048
    row_a = [(pts_d[i % len(pts_d)][0] ** 2 * modinv(2 * pts_d[i % len(pts_d)][1], p_demo)) % p_demo for i in range(L_demo)]
    row_b = [((-D_demo) * modinv(pts_d[i % len(pts_d)][1], p_demo)) % p_demo for i in range(L_demo)]
    col_x = [pts_d[j % len(pts_d)][0] for j in range(L_demo)]
    col_w = np.array([rng.choice([-1.0, 1.0]) for _ in range(L_demo)], dtype=np.float64)
    g_tbl = np.array([legendre(z * z - D_demo, p_demo) for z in range(p_demo)], dtype=np.float64)
    G_hat_d = np.fft.fft(g_tbl)
    hist = np.zeros(p_demo, dtype=np.float64)
    for j in range(L_demo):
        hist[col_x[j]] += col_w[j]
    V_w = np.fft.ifft(hist) * p_demo
    eta = np.arange(p_demo, dtype=np.int64)
    y_kir = np.empty(L_demo, dtype=np.float64)
    for i in range(L_demo):
        inv_a = modinv(row_a[i], p_demo)
        xi = (eta * inv_a) % p_demo
        u_row = G_hat_d[xi] * np.exp(2j * math.pi * ((xi * row_b[i]) % p_demo) / p_demo)
        y_kir[i] = float(np.real(np.dot(u_row, V_w))) / p_demo
    max_err = 0.0
    for i in range(64):
        s_dir = sum(g_tbl[(row_a[i] * col_x[j] + row_b[i]) % p_demo] * col_w[j] for j in range(L_demo))
        max_err = max(max_err, abs(s_dir - y_kir[i]))
    require(max_err < 1e-7, f"Kirillov matvec mismatch: {max_err}")

    # Sharp rank saturation rank(K_D) = min(L, distinct_x): test BOTH p < 2L (x-collision drop)
    # and distinct-x full-rank saturation (128/128) when p >= L!
    rank_checks = []
    for p_r, D_r, L_r, distinct_only in [
        (349, 2, 256, False),
        (733, 3, 128, True),
        (1051, 5, 128, True),
    ]:
        all_pts_r = [P for P in ec_pts_Fp(p_r, 0, D_r) if P[0] != 0 and P[1] != 0]
        if distinct_only:
            seen_x = set()
            pts_r = []
            for P in all_pts_r:
                if P[0] not in seen_x:
                    seen_x.add(P[0])
                    pts_r.append(P)
                if len(pts_r) == L_r:
                    break
        else:
            pts_r = all_pts_r[:L_r]
        xs_r = [P[0] for P in pts_r]
        M_mat = np.array(
            [
                [legendre(pts_r[i][0] ** 2 * xs_r[j] ** 2 - 4 * D_r * (pts_r[i][0] + xs_r[j]), p_r) for j in range(L_r)]
                for i in range(L_r)
            ],
            dtype=np.float64,
        )
        sv = np.linalg.svd(M_mat, compute_uv=False)
        rk = int(np.sum(sv > 1e-6))
        dx = len(set(xs_r))
        require(rk == min(L_r, dx), f"Kirillov rank law mismatch at p={p_r}, D={D_r}, L={L_r}: rk={rk}, min={min(L_r, dx)}")
        rank_checks.append({"p": p_r, "D": D_r, "L": L_r, "distinct_x": dx, "rank": rk, "sv_max_over_2sqrtL": round(float(sv[0] / (2.0 * math.sqrt(L_r))), 4)})

    # 4d. Sylvester Catalecticant rank: Waring controls (2/17, 3/17) vs full elliptic saturation (17/17)
    p_c, deg_c = 1051, 32
    rk_bin, m_c = catalecticant_rank([(-1) % p_c] + [0] * (deg_c - 1) + [1], p_c)
    require(rk_bin == 2 and m_c == 17, f"Expected rank 2/17 for x^32-1, got {rk_bin}/{m_c}")
    F_w3 = [0] * (deg_c + 1)
    for coeff, shift in [(2, 3), (5, 11), (7, 29)]:
        binom = 1
        for k in range(deg_c + 1):
            F_w3[k] = (F_w3[k] + coeff * binom * pow(shift, deg_c - k, p_c)) % p_c
            binom = binom * (deg_c - k) // (k + 1)
    rk_w3, _ = catalecticant_rank(F_w3, p_c)
    require(rk_w3 == 3, f"Expected rank 3/17 for rank-3 Waring sum, got {rk_w3}")

    # Elliptic progression annihilator on E_5(F_1051) using a high-order point (order > 2*deg_c)
    pts_c = ec_pts_Fp(p_c, 0, 5)
    xs_prog = []
    for cand in pts_c:
        if cand[1] == 0:
            continue
        seq = []
        cur = cand
        ok_seq = True
        for _ in range(deg_c):
            if cur is None:
                ok_seq = False
                break
            seq.append(cur[0])
            cur = ec_add_Fp(cur, cand, 0, p_c)
        if ok_seq and len(set(seq)) == deg_c:
            xs_prog = seq
            break
    require(len(xs_prog) == deg_c, "Could not find high-order point on E_5(F_1051)")
    poly_ec = [1]
    for r in xs_prog:
        nxt = [0] * (len(poly_ec) + 1)
        for i, c in enumerate(poly_ec):
            nxt[i] = (nxt[i] - c * r) % p_c
            nxt[i + 1] = (nxt[i + 1] + c) % p_c
        poly_ec = nxt
    rk_ec, _ = catalecticant_rank(poly_ec, p_c)
    require(rk_ec == 17, f"Expected full catalecticant rank 17/17 on elliptic progression, got {rk_ec}")

    return {
        "general_D_pair_checks_exact": pair_checks,
        "general_D_dual_curve_checks_exact": dual_checks,
        "kloosterman_salie_spectrum": kloos_rows,
        "kirillov_matvec_demo": {
            "p": p_demo,
            "D": D_demo,
            "L": L_demo,
            "distinct_x": len(set(col_x)),
            "op_reduction_factor": round(L_demo / p_demo, 4),
            "max_err": max_err,
        },
        "kirillov_rank_checks": rank_checks,
        "catalecticant_ranks": {"binomial_x32_m1": f"{rk_bin}/17", "waring_rank3": f"{rk_w3}/17", "elliptic_E5_p1051": f"{rk_ec}/17"},
    }


def main() -> int:
    t0 = time.perf_counter()
    sym = verify_symbolic_identities()
    g18 = verify_g18_cubic_and_genus2_autocorr()
    hgm = verify_hgm_doublepole_and_anomalous()
    kir = verify_affine_kirillov_and_catalecticant()
    dt = round(time.perf_counter() - t0, 3)

    receipt = {
        "suite": "Paper_VI_G18_Elliptic_Characters_HGM_Crystalline_Kirillov",
        "status": "PASS",
        "elapsed_sec": dt,
        "symbolic_Z_ring": sym,
        "g18_and_genus2": g18,
        "hgm_crystalline_and_anomalous": hgm,
        "affine_kirillov_and_catalecticant": kir,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"PASS verify_g18_hgm_kirillov.py in {dt:.2f}s -> {RECEIPT_PATH.name}")
    print(json.dumps(receipt, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
