#!/usr/bin/env python3
"""
Deterministic Pure-Python Verifier for Paper XXVIII:
  Elliptic Pollard-Strassen Evaluation in L((q + 1) O):
  Riemann-Roch Miller Product-Doubling, Stange Midpoint Folding,
  GCD-Free Taylor-Shift Straight-Line Programs, and Exact Cut-and-Jet Conservation.

Stdlib only (zero numpy/scipy), zero `assert` statements (100% safe under
`python3 -O`), replaying exact 256-bit secp256k1 coordinate-ring algebra
F_p[X, Y]/(Y^2 - X^3 - 7), Taylor-shifted rings, Hensel Hermite jets, formal
group series, and root-free halving isomorphisms across five independent
suites plus three negative controls (NC-1, NC-2, NC-3).
Writes `elliptic_pollard_strassen_taylor_slp_receipt.json`.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import random
import time

HERE = Path(__file__).resolve().parent
RECEIPT_PATH = HERE / "elliptic_pollard_strassen_taylor_slp_receipt.json"

SECP_P = (1 << 256) - (1 << 32) - 977
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_G = (SECP_GX, SECP_GY)
CURVE_B = 7


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ==============================================================================
# Core Exact F_p, F_p[X], E_7, and Coordinate Ring F_p[X, Y]/(Y^2 - X^3 - 7)
# ==============================================================================

def fp_inv(a: int, p: int) -> int:
    a %= p
    check(a != 0, "field inversion of zero")
    return pow(a, -1, p)


def p_trim(a: list[int], p: int) -> list[int]:
    out = [c % p for c in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def p_add(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    return p_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)], p)


def p_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    return p_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)], p)


def p_scale(a: list[int], c: int, p: int) -> list[int]:
    c %= p
    if c == 0 or not a:
        return []
    return p_trim([(x * c) % p for x in a], p)


def p_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return p_trim(res, p)


def p_divmod(a: list[int], b: list[int], p: int) -> tuple[list[int], list[int]]:
    a = p_trim(a, p)
    b = p_trim(b, p)
    check(bool(b), "polynomial division by zero")
    db = len(b) - 1
    inv_lb = fp_inv(b[-1], p)
    rem = list(a)
    if len(rem) - 1 < db:
        return [], rem
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        if rem[i]:
            c = (rem[i] * inv_lb) % p
            q[i - db] = c
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - c * b[j]) % p
    return p_trim(q, p), p_trim(rem, p)


def p_mod(a: list[int], b: list[int], p: int) -> list[int]:
    return p_divmod(a, b, p)[1]


def p_exact_div(a: list[int], b: list[int], p: int) -> list[int]:
    q, rem = p_divmod(a, b, p)
    check(not rem, "non-exact polynomial division")
    return q


def p_eval(a: list[int], x: int, p: int) -> int:
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc


def p_from_roots(roots: list[int], p: int) -> list[int]:
    res = [1]
    for r in roots:
        res = p_mul(res, [(-r) % p, 1], p)
    return res


def p_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = p_trim(a, p)
    b = p_trim(b, p)
    while b:
        a, b = b, p_mod(a, b, p)
    if a:
        a = p_scale(a, fp_inv(a[-1], p), p)
    return a


def p_inv_mod(a: list[int], mod_poly: list[int], p: int) -> list[int]:
    r0, r1 = p_trim(mod_poly, p), p_mod(a, mod_poly, p)
    t0, t1 = [], [1]
    while r1:
        q, rem = p_divmod(r0, r1, p)
        r0, r1 = r1, rem
        t0, t1 = t1, p_sub(t0, p_mul(q, t1, p), p)
    check(len(r0) == 1, "polynomial not invertible mod M")
    return p_scale(t0, fp_inv(r0[0], p), p)


def p_pow_mod(base: list[int], e: int, mod_poly: list[int], p: int) -> list[int]:
    res = [1]
    b = p_mod(base, mod_poly, p)
    while e > 0:
        if e & 1:
            res = p_mod(p_mul(res, b, p), mod_poly, p)
        e >>= 1
        if e:
            b = p_mod(p_mul(b, b, p), mod_poly, p)
    return res


def p_compose_mod(f: list[int], g: list[int], mod_poly: list[int], p: int) -> list[int]:
    """Compute f(g(X)) mod mod_poly(X) via Horner."""
    acc: list[int] = []
    for c in reversed(f):
        acc = p_mod(p_mul(acc, g, p), mod_poly, p) if acc else []
        if c:
            acc = p_add(acc, [c], p)
    return acc


def ec_neg(P: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    return None if P is None else (P[0], (-P[1]) % p)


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
        lam = (3 * x1 * x1 * fp_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * fp_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_sub(P: tuple[int, int] | None, Q: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    return ec_add(P, ec_neg(Q, p), p)


def ec_mul(k: int, P: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p)
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return res


# Coordinate ring R_E = F_p[X, Y] / (Y^2 - X^3 - 7): represented as pair (U(X), V(X))
RHS_E7 = [CURVE_B, 0, 0, 1]


def re_pole_order(elem: tuple[list[int], list[int]]) -> int:
    U, V = elem
    pu = 2 * (len(U) - 1) if U else -1
    pv = 2 * (len(V) - 1) + 3 if V else -1
    return max(pu, pv)


def re_monic(elem: tuple[list[int], list[int]], p: int) -> tuple[list[int], list[int]]:
    U, V = elem
    pu = 2 * (len(U) - 1) if U else -1
    pv = 2 * (len(V) - 1) + 3 if V else -1
    check(max(pu, pv) >= 0, "cannot monicize zero in R_E")
    lead = U[-1] if pu > pv else V[-1]
    inv = fp_inv(lead, p)
    return (p_scale(U, inv, p), p_scale(V, inv, p))


def re_eval(elem: tuple[list[int], list[int]], P: tuple[int, int], p: int) -> int:
    U, V = elem
    return (p_eval(U, P[0], p) + P[1] * p_eval(V, P[0], p)) % p


def re_add(a: tuple[list[int], list[int]], b: tuple[list[int], list[int]], p: int) -> tuple[list[int], list[int]]:
    return (p_add(a[0], b[0], p), p_add(a[1], b[1], p))


def re_sub(a: tuple[list[int], list[int]], b: tuple[list[int], list[int]], p: int) -> tuple[list[int], list[int]]:
    return (p_sub(a[0], b[0], p), p_sub(a[1], b[1], p))


def re_scale(a: tuple[list[int], list[int]], c: int, p: int) -> tuple[list[int], list[int]]:
    return (p_scale(a[0], c, p), p_scale(a[1], c, p))


def re_conj(a: tuple[list[int], list[int]], p: int) -> tuple[list[int], list[int]]:
    return (list(a[0]), p_scale(a[1], p - 1, p))


def re_mul(
    a: tuple[list[int], list[int]], b: tuple[list[int], list[int]], p: int, rhs: list[int] | None = None
) -> tuple[list[int], list[int]]:
    rpoly = RHS_E7 if rhs is None else rhs
    u = p_add(p_mul(a[0], b[0], p), p_mul(p_mul(a[1], b[1], p), rpoly, p), p)
    v = p_add(p_mul(a[0], b[1], p), p_mul(a[1], b[0], p), p)
    return (u, v)


def re_norm(a: tuple[list[int], list[int]], p: int, rhs: list[int] | None = None) -> list[int]:
    rpoly = RHS_E7 if rhs is None else rhs
    return p_sub(p_mul(a[0], a[0], p), p_mul(p_mul(a[1], a[1], p), rpoly, p), p)


def re_exact_div(
    a: tuple[list[int], list[int]], b: tuple[list[int], list[int]], p: int, rhs: list[int] | None = None
) -> tuple[list[int], list[int]]:
    num = re_mul(a, re_conj(b, p), p, rhs=rhs)
    den = re_norm(b, p, rhs=rhs)
    return (p_exact_div(num[0], den, p), p_exact_div(num[1], den, p))


def line_elem(P: tuple[int, int] | None, Q: tuple[int, int] | None, p: int) -> tuple[list[int], list[int]]:
    """Line function l_{P, Q}(X, Y) in R_E (vertical line when P = O, Q = O, or P = -Q)."""
    if P is None and Q is None:
        return ([1], [])
    if P is None:
        return vert_elem(Q, p)
    if Q is None:
        return vert_elem(P, p)
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return ([(-x1) % p, 1], [])
        lam = (3 * x1 * x1 * fp_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * fp_inv(x2 - x1, p)) % p
    # Y - y1 - lam * (X - x1) = (lam * x1 - y1) - lam * X + Y
    return ([(lam * x1 - y1) % p, (-lam) % p], [1])


def vert_elem(P: tuple[int, int], p: int) -> tuple[list[int], list[int]]:
    return ([(-P[0]) % p, 1], [])


def miller_elem(m: int, S: tuple[int, int], p: int) -> tuple[list[int], list[int]]:
    """Monic polynomial Miller function M_{m, S}(X, Y) in R_E with divisor
       m(S) + (-[m]S) - (m + 1)(O) (pole order m + 1 at O, zero finite denominators).
       Constructed in O(log m) steps from M_{1, S} = X - x(S) via
       M_{a+b, S} = monic(M_{a, S} M_{b, S} l_{[a]S, [b]S} / ((X - x([a]S))(X - x([b]S))))."""
    check(m >= 1, "miller_elem requires m >= 1")

    def combine(fA, a: int, PA, fB, b: int, PB):
        # Product fA * fB * l_{PA, PB} divided by (X - x(PA)) * (X - x(PB))
        prod = re_mul(re_mul(fA, fB, p), line_elem(PA, PB, p), p)
        den = p_mul([(-PA[0]) % p, 1], [(-PB[0]) % p, 1], p)
        return re_monic((p_exact_div(prod[0], den, p), p_exact_div(prod[1], den, p)), p)

    # Binary double-and-add!
    bits = bin(m)[2:]
    cur_f = vert_elem(S, p)
    cur_k = 1
    cur_P = S
    for bit in bits[1:]:
        cur_f = combine(cur_f, cur_k, cur_P, cur_f, cur_k, cur_P)
        cur_k *= 2
        cur_P = ec_add(cur_P, cur_P, p)
        if bit == "1":
            cur_f = combine(cur_f, cur_k, cur_P, vert_elem(S, p), 1, S)
            cur_k += 1
            cur_P = ec_add(cur_P, S, p)
    check(re_pole_order(cur_f) == m + 1, f"miller_elem pole mismatch: {re_pole_order(cur_f)} != {m + 1}")
    return cur_f


def shift_in_RE(
    F: tuple[list[int], list[int]], S: tuple[int, int], p: int
) -> tuple[list[int], list[int]]:
    """Exact cleared polynomial translation (X - x(S))^{m_F} * F(P - S) in R_E.
       Setting T = -S = (tx, ty) and D = X - tx gives x(P + T) = N_x / D^2 and
       y(P + T) = N_y / D^3 with N_x = (tx X^2 + tx^2 X + 14) - 2 ty Y and
       N_y = (Y - ty)(tx D^2 - N_x) - ty D^3; clearing by D^{m_F} cancels the m_F-fold
       pole at +S and injects m_F zeros at -S (divisor sum(Z_i + S) + m_F(-S) - 2 m_F(O))."""
    tx, ty = S[0], (-S[1]) % p
    D1 = ([(-tx) % p, 1], [])
    D2 = re_mul(D1, D1, p)
    D3 = re_mul(D2, D1, p)
    Nx = ([14 % p, (tx * tx) % p, tx], [(-2 * ty) % p])
    Y_minus_ty = ([(-ty) % p], [1])
    tx_D2_minus_Nx = re_sub(re_scale(D2, tx, p), Nx, p)
    Ny = re_sub(re_mul(Y_minus_ty, tx_D2_minus_Nx, p), re_scale(D3, ty, p), p)
    U, V = F
    m_F = re_pole_order(F)
    max_k = max(len(U) - 1, len(V) - 1, 0)
    Nx_pows = [([1], [])]
    for _ in range(max_k):
        Nx_pows.append(re_mul(Nx_pows[-1], Nx, p))
    D_pows = [([1], [])]
    for _ in range(m_F):
        D_pows.append(re_mul(D_pows[-1], D1, p))
    acc = ([], [])
    for k, c in enumerate(U):
        if c:
            term = re_mul(Nx_pows[k], D_pows[m_F - 2 * k], p)
            acc = re_add(acc, re_scale(term, c, p), p)
    for k, c in enumerate(V):
        if c:
            term = re_mul(re_mul(Ny, Nx_pows[k], p), D_pows[m_F - 2 * k - 3], p)
            acc = re_add(acc, re_scale(term, c, p), p)
    return acc


# ==============================================================================
# Suite A: Root-Free Riemann-Roch Miller Product-Doubling & Telescoping Strips
# ==============================================================================

def build_phi_q_doubling(A0: tuple[int, int], S: tuple[int, int], log2_q: int, p: int):
    """Build Phi_{2^e}(X, Y; A0, S) in L((q + 1) O) root-free via Miller product-doubling.
       div(Phi_q) = sum_{j=0}^{q-1}(A0 + j S) + (R_q) - (q + 1)(O), R_q = -[q]A0 - [q(q-1)/2] S.
       At step q -> 2q (T = [q]S, m = q + 1), Abel-Jacobi conservation 2 R_q + T = R_{2q} + [m]T
       causes l_{[m]T, R_{2q}} and l_{R_q, R_q + T} to share the third intersection P_3 = -(2 R_q + T),
       so Phi_{2q} = monic((Phi_q * shifted * l_{[m]T, R_{2q}}) / (M_{m, -T} * l_{R_q, R_q + T}))
       divides with exact zero remainder in R_E."""
    # Base q = 1: Phi_1(X, Y) = X - x(A0), div = (A0) + (-A0) - 2(O), R_1 = -A0
    Phi = vert_elem(A0, p)
    q = 1
    Rq = ec_neg(A0, p)
    history = []
    for _ in range(log2_q):
        T = ec_mul(q, S, p)
        m = q + 1
        R2q = ec_sub(ec_neg(ec_mul(2 * q, A0, p), p), ec_mul(q * (2 * q - 1), S, p), p)
        mT = ec_mul(m, T, p)
        Rq_plus_T = ec_add(Rq, T, p)
        # Verify exact Abel-Jacobi identity 2 R_q + T == R_{2q} + [m] T!
        check(ec_add(Rq, Rq_plus_T, p) == ec_add(R2q, mT, p), "Abel-Jacobi doubling identity failed")
        shifted = shift_in_RE(Phi, T, p)
        num_line = line_elem(mT, R2q, p)
        den_line = line_elem(Rq, Rq_plus_T, p)
        M_negT = miller_elem(m, ec_neg(T, p), p)
        num = re_mul(re_mul(Phi, shifted, p), num_line, p)
        den = re_mul(M_negT, den_line, p)
        Phi = re_monic(re_exact_div(num, den, p), p)
        q *= 2
        Rq = R2q
        check(re_pole_order(Phi) == q + 1, f"Phi_{q} pole order {re_pole_order(Phi)} != {q + 1}")
        history.append((q, Phi, Rq))
    return history


def audit_suite_a_riemann_roch_miller() -> dict:
    p = SECP_P
    A0 = ec_mul(17, SECP_G, p)
    S = ec_mul(29, SECP_G, p)
    # Build Phi_2, Phi_4, Phi_8, Phi_16, Phi_32, Phi_64 root-free on live 256-bit secp256k1!
    hist = build_phi_q_doubling(A0, S, 6, p)
    rungs = []
    for q, Phi, Rq in hist:
        U, V = Phi
        deg_U = len(U) - 1
        deg_V = len(V) - 1
        check(deg_U == q // 2 and deg_V == q // 2 - 1, f"Phi_{q} X-degree mismatch: ({deg_U}, {deg_V})")
        # Verify ALL q progression zeros + balancing zero Rq, AND 0 negated-point -P collisions!
        pos_hits = 0
        neg_decoys = 0
        cur = A0
        for _ in range(q):
            check(re_eval(Phi, cur, p) == 0, f"Phi_{q} failed to vanish at progression point")
            pos_hits += 1
            if re_eval(Phi, ec_neg(cur, p), p) == 0:
                neg_decoys += 1
            cur = ec_add(cur, S, p)
        check(re_eval(Phi, Rq, p) == 0, f"Phi_{q} failed to vanish at balancer R_q")
        check(neg_decoys == 0, f"Phi_{q} had {neg_decoys} negated-point -P collisions!")
        rungs.append({
            "q": q, "pole_order": q + 1, "deg_U": deg_U, "deg_V": deg_V,
            "kummer_deg": q, "pos_zeros": pos_hits, "neg_P_decoys": neg_decoys,
        })

    # NC-1: Kummer abscissa product H_q(X) suffers 100% (q/q) false -P collisions!
    q_nc = 16
    H16 = p_from_roots([ec_add(A0, ec_mul(j, S, p), p)[0] for j in range(q_nc)], p)
    kummer_neg_decoys = sum(1 for j in range(q_nc) if p_eval(H16, ec_neg(ec_add(A0, ec_mul(j, S, p), p), p)[0], p) == 0)
    check(kummer_neg_decoys == q_nc, "NC-1 Kummer decoy check failed")

    # Telescoping O(log q) 1-step Miller-chord ratio on Phi_8, Phi_16, Phi_32, Phi_64 across 24 strip steps
    strip_checks = []
    for q_st, Phi_st, Rq_st in hist[2:]:  # q = 8, 16, 32, 64
        # Exact divisor match for Phi_q(P - S) / Phi_q(P):
        # NUM = l_{A0+qS, Rq+S} * l_{P_b, -[q+1]S}, DEN = M_{q+1, S} * l_{A0, Rq} * (X - x(P_a)),
        # where P_b = -(A0 + Rq) and P_a = P_b - [q + 1]S. By Liouville's theorem the ratio differs by a constant kappa.
        P_end = ec_add(A0, ec_mul(q_st, S, p), p)
        Rq_S = ec_add(Rq_st, S, p)
        Pb = ec_neg(ec_add(A0, Rq_st, p), p)
        neg_qp1_S = ec_neg(ec_mul(q_st + 1, S, p), p)
        Pa = ec_add(Pb, neg_qp1_S, p)
        L_num1 = line_elem(P_end, Rq_S, p)
        L_num2 = line_elem(Pb, neg_qp1_S, p)
        M_den = miller_elem(q_st + 1, S, p)
        L_den = line_elem(A0, Rq_st, p)
        V_den = vert_elem(Pa, p)

        def eval_ratio(P_pt):
            num_v = (re_eval(L_num1, P_pt, p) * re_eval(L_num2, P_pt, p)) % p
            den_v = (re_eval(M_den, P_pt, p) * re_eval(L_den, P_pt, p) * re_eval(V_den, P_pt, p)) % p
            return (num_v * fp_inv(den_v, p)) % p

        Q0 = ec_mul(1009, SECP_G, p)
        # Calibrate single normalization constant kappa at Q0, then step 24 consecutive strip points!
        v_cur = re_eval(Phi_st, Q0, p)
        v_next_exact = re_eval(Phi_st, ec_sub(Q0, S, p), p)
        kappa = (v_next_exact * fp_inv((v_cur * eval_ratio(Q0)) % p, p)) % p
        cur_Q = Q0
        val_step = v_cur
        for _ in range(24):
            val_step = (val_step * kappa * eval_ratio(cur_Q)) % p
            cur_Q = ec_sub(cur_Q, S, p)
            check(val_step == re_eval(Phi_st, cur_Q, p), f"telescoping strip mismatch at q={q_st}")
        strip_checks.append({"q": q_st, "steps_verified_bitwise": 24})

    return {"pass": True, "doubling_rungs": rungs, "nc1_kummer_negP_decoys": f"{kummer_neg_decoys}/{q_nc}", "telescoping_strips": strip_checks}


# ==============================================================================
# Suite B: Symbolic Stange Polynomial Net, 1D/2D Midpoint Folding, 4q -> 2q+1
# ==============================================================================

def e7_psi_values(max_m: int, S: tuple[int, int], p: int) -> dict[int, int]:
    """Division polynomial values psi_m(S) on E_7: y^2 = x^3 + 7 (a = 0, b = 7)."""
    x, y = S
    psi = {0: 0, 1: 1, 2: (2 * y) % p,
           3: (3 * pow(x, 4, p) + 84 * x) % p,
           4: (4 * y * (pow(x, 6, p) + 140 * pow(x, 3, p) - 392)) % p}
    for m in range(5, max_m + 1):
        if m % 2 == 1:
            k = m // 2
            psi[m] = (psi[k + 2] * pow(psi[k], 3, p) - psi[k - 1] * pow(psi[k + 1], 3, p)) % p
        else:
            k = m // 2
            inv2y = fp_inv(2 * y, p)
            psi[m] = (psi[k] * (psi[k + 2] * pow(psi[k - 1], 2, p) - psi[k - 2] * pow(psi[k + 1], 2, p)) * inv2y) % p
    return psi


def fp_matrix_rank(rows: list[list[int]], p: int) -> int:
    M = [list(r) for r in rows]
    nrows, ncols = len(M), len(M[0])
    rk = 0
    for c in range(ncols):
        if rk >= nrows:
            break
        piv = next((i for i in range(rk, nrows) if M[i][c] != 0), -1)
        if piv == -1:
            continue
        if piv != rk:
            M[rk], M[piv] = M[piv], M[rk]
        inv = fp_inv(M[rk][c], p)
        rr = M[rk]
        for j in range(c, ncols):
            if rr[j]:
                rr[j] = (rr[j] * inv) % p
        for i in range(rk + 1, nrows):
            if M[i][c]:
                f = M[i][c]
                ri = M[i]
                for j in range(c, ncols):
                    if rr[j]:
                        ri[j] = (ri[j] - f * rr[j]) % p
        rk += 1
    return rk


def audit_suite_b_stange_and_2d_collapse() -> dict:
    p = SECP_P
    S = ec_mul(37, SECP_G, p)

    # 1. Symbolic Stange polynomial net W_k(X, Y) in R_E and exact B(B+3)/2 -> B+1 pole collapse.
    # Normalized Stange net slices W_k(X, Y) = c_k * M_{k, -S}(X, Y) obey the exact Somos-4 recurrence
    # W_{k+2} * W_{k-2} = psi_2^2 * W_{k+1} * W_{k-1} - psi_3 * W_k^2 in R_E with t-invariant scalars c_1, c_2.
    psi = e7_psi_values(20, S, p)
    negS = ec_neg(S, p)

    def target_vk(k_val: int, t_val: int) -> int:
        return (psi[t_val - k_val] * pow(psi[t_val + 1], k_val, p) * fp_inv(pow(psi[t_val], k_val + 1, p), p)) % p

    M1 = vert_elem(S, p)
    M2 = miller_elem(2, negS, p)
    # Check constant ratio for v(1)/M1 and v(2)/M2 across t = 7, 8, 9!
    c1 = (target_vk(1, 9) * fp_inv(re_eval(M1, ec_mul(9, S, p), p), p)) % p
    c2 = (target_vk(2, 9) * fp_inv(re_eval(M2, ec_mul(9, S, p), p), p)) % p
    for t_chk in (7, 8, 10):
        Pt = ec_mul(t_chk, S, p)
        check((c1 * re_eval(M1, Pt, p)) % p == target_vk(1, t_chk), "W_1 scaling not t-invariant")
        check((c2 * re_eval(M2, Pt, p)) % p == target_vk(2, t_chk), "W_2 scaling not t-invariant")

    # Now step Somos-4 SYMBOLICALLY in R_E for k = 3 .. 24 with ZERO Miller calls (pure Somos-4 exact division)!
    W_sym: dict[int, tuple[list[int], list[int]]] = {
        -1: ([1], []),
        0: ([1], []),
        1: re_scale(M1, c1, p),
        2: re_scale(M2, c2, p),
    }
    psi2_sq = (psi[2] * psi[2]) % p
    psi3 = psi[3]
    for k in range(1, 23):  # computes W_{k+2} up to W_24
        rhs_s4 = re_sub(
            re_scale(re_mul(W_sym[k + 1], W_sym[k - 1], p), psi2_sq, p),
            re_scale(re_mul(W_sym[k], W_sym[k], p), psi3, p),
            p,
        )
        W_sym[k + 2] = re_exact_div(rhs_s4, W_sym[k - 2], p)
        check(re_pole_order(W_sym[k + 2]) == k + 3, f"W_{k+2} pole order mismatch")

    # Multiply B slices and divide by Miller's f_{B(B+1)/2, -S} for B in (4, 8, 12, 16, 24)!
    phi_hist = {q_h: P_h for q_h, P_h, _ in build_phi_q_doubling(S, S, 4, p)}
    stange_rungs = []
    prod_W = ([1], [])
    for k in range(1, 25):
        prod_W = re_mul(prod_W, W_sym[k], p)
        if k in (4, 8, 12, 16, 24):
            B = k
            raw_pole = re_pole_order(prod_W)
            check(raw_pole == B * (B + 3) // 2, f"raw Stange pole mismatch at B={B}")
            m_ord = B * (B + 1) // 2
            m_S = ec_mul(m_ord, S, p)
            num_st = re_mul(prod_W, vert_elem(m_S, p), p)
            M_neg = miller_elem(m_ord, negS, p)
            red = re_monic(re_exact_div(num_st, M_neg, p), p)
            check(re_pole_order(red) == B + 1, f"reduced Stange pole mismatch at B={B}")
            # Verify all B progression zeros + balancer R_B = -[m_ord] S directly on every rung!
            for j_z in range(1, B + 1):
                check(re_eval(red, ec_mul(j_z, S, p), p) == 0, f"Stange reduced zero missed at B={B}, j={j_z}")
            check(re_eval(red, ec_neg(m_S, p), p) == 0, f"Stange reduced balancer missed at B={B}")
            if B in phi_hist:
                check(red == phi_hist[B], f"reduced Stange product != monic Phi_{B}(S, S)!")
            stange_rungs.append({
                "B": B, "raw_pole": raw_pole, "miller_order": m_ord,
                "reduced_pole": re_pole_order(red), "all_zeros_and_balancer_verified": True,
                "matches_pow2_phi_B": (red == phi_hist[B]) if B in phi_hist else None,
            })

    # 2. 1D Stange odd-midpoint folding checks on live 256-bit secp256k1 (36 pairs)
    Q_1d = ec_mul(503, SECP_G, p)
    # Build scalar W_k(Q_1d) for k = -1..40 via Somos-4
    W_sc = {
        -1: 1, 0: 1,
        1: re_eval(W_sym[1], Q_1d, p),
        2: re_eval(W_sym[2], Q_1d, p),
    }
    for k in range(1, 38):
        W_sc[k + 2] = ((psi2_sq * W_sc[k + 1] * W_sc[k - 1] - psi3 * W_sc[k] * W_sc[k]) * fp_inv(W_sc[k - 2], p)) % p
    mid_checks = 0
    for c_mid in (10, 15, 20, 25):
        Q_shift = ec_sub(Q_1d, ec_mul(c_mid, S, p), p)
        for r_off in range(1, 10):
            lhs = (W_sc[c_mid - r_off] * W_sc[c_mid + r_off] * fp_inv((W_sc[c_mid] * W_sc[c_mid] * psi[r_off] * psi[r_off]) % p, p)) % p
            rhs = (ec_mul(r_off, S, p)[0] - Q_shift[0]) % p
            check(lhs == rhs, f"1D Stange odd-midpoint folding failed at c={c_mid}, r={r_off}")
            mid_checks += 1

    # 3. 2D kernel Miller pole halving 4q -> 2q + 1 AND exact 4q/4q inner-matrix rank on live secp256k1!
    SH = ec_mul(41, SECP_G, p)
    SL = ec_mul(67, SECP_G, p)
    Bv = ec_mul(131, SECP_G, p)
    collapse_2d_rungs = []
    for q2 in (2, 4, 8, 12):
        # Build H_{q2}^{2D}(X) of degree q2 from 2D box points [r]SH + [s]SL
        box_xs = [ec_add(ec_mul(1 + i // 2, SH, p), ec_mul(1 + i % 2, SL, p), p)[0] for i in range(q2)]
        H_2d = p_from_roots(box_xs, p)
        # Clear K_q(A, Bv) = (X - x(Bv))^{2 q2} * H_2d(x(A - Bv)) in R_E!
        K_q = shift_in_RE((H_2d, []), Bv, p)
        check(re_pole_order(K_q) == 4 * q2, f"K_{q2} raw pole {re_pole_order(K_q)} != {4 * q2}")
        # div(K_q) = sum_{i=1}^{q2} ((Z_i + Bv) + (-Z_i + Bv)) + 2 q2(-Bv) - 4 q2(O);
        # dividing K_q * (X - x([2 q2] Bv)) by M_{2 q2, -Bv} drops pole order from 4 q2 to 2 q2 + 1.
        m2q = 2 * q2
        num2 = re_mul(K_q, vert_elem(ec_mul(m2q, Bv, p), p), p)
        M_negB = miller_elem(m2q, ec_neg(Bv, p), p)
        Theta = re_monic(re_exact_div(num2, M_negB, p), p)
        check(re_pole_order(Theta) == 2 * q2 + 1, f"Theta_{q2} pole {re_pole_order(Theta)} != {2 * q2 + 1}")
        # Verify full 4q/4q F_p-rank of the bilinear kernel matrix K_q(A_i, B_j) across 4q points!
        dim4q = 4 * q2
        As = [ec_mul(200 + i, SH, p) for i in range(dim4q)]
        Bs = [ec_mul(300 + j, SL, p) for j in range(dim4q)]
        Kmat = []
        for A_pt in As:
            row = []
            for B_pt in Bs:
                diff_pt = ec_sub(A_pt, B_pt, p)
                val = (pow((A_pt[0] - B_pt[0]) % p, 2 * q2, p) * p_eval(H_2d, diff_pt[0], p)) % p
                row.append(val)
            Kmat.append(row)
        rk4q = fp_matrix_rank(Kmat, p)
        check(rk4q == dim4q, f"2D kernel rank {rk4q} != {dim4q}")
        collapse_2d_rungs.append({
            "q": q2, "raw_pole_4q": 4 * q2, "reduced_pole_2q_plus_1": re_pole_order(Theta),
            "bilinear_rank": rk4q, "full_rank_4q": True,
        })

    return {
        "pass": True, "stange_pole_rungs": stange_rungs,
        "midpoint_1d_checks": mid_checks, "collapse_2d_rungs": collapse_2d_rungs,
    }


# ==============================================================================
# Suite C: GCD-Free, Newton-Free `>> m` Taylor Right-Shift & Ruffini Doubling
# ==============================================================================

def p_taylor_shift(poly: list[int], c: int, p: int) -> list[int]:
    """Compute poly(t + c) in F_p[t] via exact binomial/Horner expansion."""
    if not poly:
        return []
    res = [poly[-1]]
    lin = [c % p, 1]
    for coef in reversed(poly[:-1]):
        res = p_add(p_mul(res, lin, p), [coef], p)
    return res


def re_taylor_shift(elem: tuple[list[int], list[int]], sx: int, p: int) -> tuple[list[int], list[int]]:
    return (p_taylor_shift(elem[0], sx, p), p_taylor_shift(elem[1], sx, p))


def taylor_right_shift_translate(
    F: tuple[list[int], list[int]], S: tuple[int, int], p: int
) -> tuple[tuple[list[int], list[int]], int, int]:
    """GCD-free, Newton-free `>> m` Taylor right-shift curve-ring translation of F(B + S)
       for F in L(m O) (m = 2M + 1).
       In t = X - sx (Y^2 = rhs_t(t) = sy^2 + 3 sx^2 t + 3 sx t^2 + t^3):
       t^m * F(B + S) has divisor sum(Z_i - S) + m(+S) - 2m(O), and the conjugate
       bar(M_{m, +S}) has divisor m(-S) + ([m]S) - (m + 1)(O). Multiplying them creates
       m(+S) + m(-S) = div(t^m) + 2m(O), annihilating all m lower Taylor coefficients of
       both U(t) and V(t) so array slicing `>> m` yields divisor sum(Z_i - S) + ([m]S) - (m+1)(O)."""
    sx, sy = S
    m = re_pole_order(F)
    rhs_t = [(sy * sy) % p, (3 * sx * sx) % p, (3 * sx) % p, 1]
    # In t = X - sx, x(B + S) = Nx_t / t^2 with Nx_t = (2 sy^2 + 3 sx^2 t + sx t^2) - 2 sy Y
    # (t^3 cancels identically; B = +S is removable and B = -S carries the pole).
    Nx_t = ([(2 * sy * sy) % p, (3 * sx * sx) % p, sx % p], [(-2 * sy) % p])
    # y(B + S) = ((Y - sy)/t) * (sx - Nx_t / t^2) - sy = ((Y - sy)(sx t^2 - Nx_t) - sy t^3) / t^3
    sx_t2_minus_Nx = re_sub(([0, 0, sx % p], []), Nx_t, p)
    Ny_t = re_sub(re_mul(([(-sy) % p], [1]), sx_t2_minus_Nx, p, rhs=rhs_t), ([0, 0, 0, sy % p], []), p)

    U, V = F
    max_k = max(len(U) - 1, len(V) - 1, 0)
    Nx_pows = [([1], [])]
    for _ in range(max_k):
        Nx_pows.append(re_mul(Nx_pows[-1], Nx_t, p, rhs=rhs_t))

    def lshift_t(el: tuple[list[int], list[int]], sh: int) -> tuple[list[int], list[int]]:
        if sh == 0:
            return el
        return (([0] * sh + el[0]) if el[0] else [], ([0] * sh + el[1]) if el[1] else [])

    cleared_t = ([], [])
    for k, c in enumerate(U):
        if c:
            cleared_t = re_add(cleared_t, re_scale(lshift_t(Nx_pows[k], m - 2 * k), c, p), p)
    for k, c in enumerate(V):
        if c:
            cleared_t = re_add(cleared_t, re_scale(lshift_t(re_mul(Ny_t, Nx_pows[k], p, rhs=rhs_t), m - 2 * k - 3), c, p), p)

    # 2) Precomputed Miller conjugate bar(M_{m, +S}) shifted into t = X - sx!
    M_plusS = miller_elem(m, S, p)
    conj_t = re_taylor_shift(re_conj(M_plusS, p), sx, p)
    prod_t = re_mul(cleared_t, conj_t, p, rhs=rhs_t)

    # 3) Verify ALL m lower Taylor coefficients [t^0 .. t^{m-1}] of BOTH U and V vanish identically!
    u_zero_pref = sum(1 for i in range(m) if (prod_t[0][i] if i < len(prod_t[0]) else 0) == 0)
    v_zero_pref = sum(1 for i in range(m) if (prod_t[1][i] if i < len(prod_t[1]) else 0) == 0)
    check(u_zero_pref == m and v_zero_pref == m, f"Taylor zero prefix failed: ({u_zero_pref}, {v_zero_pref}) != ({m}, {m})")

    # 4) PURE O(1) ARRAY SLICE `>> m` (zero GCDs, zero Newton inversions!) + unshift t = X - sx!
    sliced_t = (prod_t[0][m:], prod_t[1][m:])
    out_X = re_monic(re_taylor_shift(sliced_t, (-sx) % p, p), p)
    check(re_pole_order(out_X) == m + 1, f"Taylor right-shift output pole {re_pole_order(out_X)} != {m + 1}")
    return out_X, u_zero_pref, v_zero_pref


def audit_suite_c_taylor_right_shift_and_ruffini() -> dict:
    p = SECP_P
    A0 = ec_mul(53, SECP_G, p)
    S_prog = ec_mul(71, SECP_G, p)
    S_trans = ec_mul(113, SECP_G, p)
    # Test Taylor right-shift on Phi_q of degrees M = 4, 8, 16, 32 (pole m = 9, 17, 33, 65) on live 256-bit secp256k1!
    hist = build_phi_q_doubling(A0, S_prog, 6, p)
    taylor_rungs = []
    for q, Phi, Rq in hist[2:]:  # q = 8, 16, 32, 64 -> M = 4, 8, 16, 32, m = 9, 17, 33, 65
        M_deg = q // 2
        m_pole = q + 1
        F_tr, uz, vz = taylor_right_shift_translate(Phi, S_trans, p)
        # Verify zeros at (A0 + j S_prog - S_trans), (Rq - S_trans), and ([m] S_trans)!
        for j in range(q):
            Z_sh = ec_sub(ec_add(A0, ec_mul(j, S_prog, p), p), S_trans, p)
            check(re_eval(F_tr, Z_sh, p) == 0, f"Taylor shifted zero mismatch at q={q}, j={j}")
        check(re_eval(F_tr, ec_sub(Rq, S_trans, p), p) == 0, f"Taylor shifted Rq zero mismatch at q={q}")
        check(re_eval(F_tr, ec_mul(m_pole, S_trans, p), p) == 0, f"Taylor shifted balancer [m]S zero mismatch at q={q}")
        taylor_rungs.append({"M": M_deg, "m_in": m_pole, "m_out": re_pole_order(F_tr), "zero_prefix": [uz, vz]})

    # Verify Ruffini doubling SLP schedule z_k = q * 2^k * (2^k - 1) and W = 4 doubling vs direct!
    ruffini_checks = []
    z_cur = 0
    q_r = 4
    for k in range(5):
        check(z_cur == q_r * (1 << k) * ((1 << k) - 1), f"Ruffini z_{k} formula mismatch")
        ruffini_checks.append({"k": k, "z_k": z_cur})
        z_cur = 2 * z_cur + 2 * q_r * (1 << k) * (1 << k)

    # Verify W = 4 log-depth doubling (2 Taylor shifts) matches direct 4-leaf zero set on live 256-bit secp256k1!
    Phi_base = hist[1][1]  # Phi_4 (m = 5)
    TH = ec_mul(197, SECP_G, p)
    # Unrebalanced 2-step doubling product F_2(B) = F_1(B) * Translate(F_1, 2 TH)(B) vanishes at all
    # 4 * 4 = 16 shifted progression zeros A0 + j S_prog - w TH (0 <= j < 4, 0 <= w < 4) with zero chord divisions.
    T1, _, _ = taylor_right_shift_translate(Phi_base, TH, p)
    F1 = re_monic(re_mul(Phi_base, T1, p), p)
    T2, _, _ = taylor_right_shift_translate(F1, ec_mul(2, TH, p), p)
    F2 = re_monic(re_mul(F1, T2, p), p)
    for w in range(4):
        for j in range(4):
            pt = ec_sub(ec_add(A0, ec_mul(j, S_prog, p), p), ec_mul(w, TH, p), p)
            check(re_eval(F2, pt, p) == 0, f"Doubling SLP zero missed at w={w}, j={j}")

    return {"pass": True, "taylor_right_shift_rungs": taylor_rungs, "ruffini_schedule_q4": ruffini_checks, "doubling_slp_W4_16zeros_exact": True}


# ==============================================================================
# Suite D: 2^k Bitmask Schedule Conservation & Hensel Hermite Jet-Aliasing
# ==============================================================================

def hensel_sqrt_mod_poly(rhs_poly: list[int], G_poly: list[int], J: int, y0_poly: list[int], p: int) -> list[int]:
    """Hensel-lift Y_J(X) such that Y_J(X)^2 == rhs_poly(X) mod G_poly(X)^J starting from Y_1 = y0_poly."""
    Y = p_mod(y0_poly, G_poly, p)
    cur_pow = 1
    cur_mod = G_poly
    while cur_pow < J:
        nxt_pow = min(J, 2 * cur_pow)
        nxt_mod = [1]
        for _ in range(nxt_pow):
            nxt_mod = p_mul(nxt_mod, G_poly, p)
        # Y_new = Y - (Y^2 - rhs) * (2 Y)^{-1} mod G^{nxt_pow}
        err = p_mod(p_sub(p_mul(Y, Y, p), rhs_poly, p), nxt_mod, p)
        inv2Y = p_inv_mod(p_scale(Y, 2, p), nxt_mod, p)
        Y = p_mod(p_sub(Y, p_mul(err, inv2Y, p), p), nxt_mod, p)
        cur_pow = nxt_pow
        cur_mod = nxt_mod
    check(p_mod(p_sub(p_mul(Y, Y, p), rhs_poly, p), cur_mod, p) == [], "Hensel lift verification failed")
    return Y


def audit_suite_d_schedule_and_hermite_jet() -> dict:
    p = SECP_P
    # 1. Exhaustively check ALL 2^6 = 64 interleaved bitmask schedules for (b, g1, g2) = (6, 6, 6), d = 9!
    d, b, g1, g2 = 9, 6, 6, 6
    sched_checked = 0
    for mask in range(1 << g1):
        dp_exp, np_exp = b, g2
        k1 = 0
        for bit in range(g1):
            if (mask >> bit) & 1:
                dp_exp += 1
                k1 += 1
            else:
                np_exp += 1
        check(dp_exp + np_exp == 2 * d, "area exponent not conserved")
        check(max(dp_exp, np_exp) == d + abs(k1 - (d - b)), "L_infty cut formula mismatch")
        sched_checked += 1

    # 2. Live 256-bit secp256k1 Hensel Hermite Jet-Aliasing Threshold (mod G_{U_L}(X)^J)!
    # Take U_L = 4 base points B_0..B_3 on E_7(F_p) and a function F in L(17 O) (2*W*q + 1 = 17 for W=4, q=2).
    # Build G_4(X) = prod_{v=0}^3 (X - x(B_v)) (deg 4) and interpolate Y_1(X) with Y_1(x(B_v)) = y(B_v).
    # Hensel-lift Y_J(X)^2 == X^3 + 7 mod G_4(X)^J for J = 4 (J*U_L = 16 < 17) vs J = 5 (J*U_L = 20 >= 17)!
    Bs = [ec_mul(300 + 13 * v, SECP_G, p) for v in range(4)]
    xs_B = [P[0] for P in Bs]
    ys_B = [P[1] for P in Bs]
    G4 = p_from_roots(xs_B, p)
    # Lagrange interpolate Y_1(X)
    Y1: list[int] = []
    for i in range(4):
        qi = p_exact_div(G4, [(-xs_B[i]) % p, 1], p)
        den = 1
        for j in range(4):
            if j != i:
                den = (den * (xs_B[i] - xs_B[j])) % p
        Y1 = p_add(Y1, p_scale(qi, (ys_B[i] * fp_inv(den, p)) % p, p), p)

    # For J = 4 (J * U_L = 16 < 17 = pole order of L(17 O)):
    # Build the 17-dimensional basis {1, X, ..., X^8, Y, Y X, ..., Y X^7} of L(17 O)
    # and reduce each basis function modulo G4^J using Y -> Y_J(X)!
    # By Riemann-Roch, dim ker(L(17 O) -> F_p[X]/(G4^J)) MUST be >= 17 - 16 = 1 at J = 4 (NC-2 aliasing witness!),
    # and MUST be 0 (exact full rank 17/17 -> zero aliasing!) at J = 5 (J * U_L = 20 >= 17)!
    def jet_map_rank(J_val: int) -> tuple[int, int]:
        GJ = [1]
        for _ in range(J_val):
            GJ = p_mul(GJ, G4, p)
        YJ = hensel_sqrt_mod_poly(RHS_E7, G4, J_val, Y1, p)
        deg_mod = 4 * J_val
        # 17 basis elements: X^0..X^8 (9) and Y_J * X^0..X^7 (8)
        cols = []
        for k in range(9):
            v = p_mod([0] * k + [1], GJ, p)
            cols.append([(v[i] if i < len(v) else 0) for i in range(deg_mod)])
        for k in range(8):
            v = p_mod(p_mul(YJ, [0] * k + [1], p), GJ, p)
            cols.append([(v[i] if i < len(v) else 0) for i in range(deg_mod)])
        mat = [[cols[c][r] for c in range(17)] for r in range(deg_mod)]
        return fp_matrix_rank(mat, p), deg_mod

    rk_J4, dim_J4 = jet_map_rank(4)
    rk_J5, dim_J5 = jet_map_rank(5)
    check(rk_J4 == 16 and 17 - rk_J4 == 1, f"NC-2 J=4 aliasing witness failed: rk={rk_J4}")
    check(rk_J5 == 17 and 17 - rk_J5 == 0, f"J=5 anti-aliasing exactness failed: rk={rk_J5}")

    return {
        "pass": True, "schedules_verified_k6": sched_checked,
        "jet_L17_J4_mod16": {"rk": rk_J4, "ker_dim": 17 - rk_J4, "nc2_aliasing_detected": True},
        "jet_L17_J5_mod20": {"rk": rk_J5, "ker_dim": 17 - rk_J5, "zero_aliasing": True},
    }


# ==============================================================================
# Suite E: Formal-Group CM6, Residue Syzygy, Root-Free Halving, & Dilation
# ==============================================================================

def ser_mul(a: list[int], b: list[int], N: int, p: int) -> list[int]:
    res = [0] * N
    for i in range(min(len(a), N)):
        ai = a[i]
        if ai:
            for j in range(min(len(b), N - i)):
                if b[j]:
                    res[i + j] = (res[i + j] + ai * b[j]) % p
    return res


def ser_inv(a: list[int], N: int, p: int) -> list[int]:
    check(a[0] % p != 0, "series inversion of non-unit")
    inv0 = fp_inv(a[0], p)
    res = [0] * N
    res[0] = inv0
    for k in range(1, N):
        acc = 0
        for j in range(1, min(k + 1, len(a))):
            if a[j]:
                acc = (acc + a[j] * res[k - j]) % p
        res[k] = (-acc * inv0) % p
    return res


def formal_group_omega_and_log(a4: int, b6: int, N: int, p: int) -> tuple[list[int], list[int], list[int]]:
    """Compute w(t) = -1/Y = t^3 + ... solving w = t^3 + a4 * t * w^2 + b6 * w^3 in F_p[[t]]/(t^N),
       plus invariant differential omega(t)/dt and formal log_E(t) mod t^N."""
    # From Y^2 = X^3 + a4 X + b6 with t = -X/Y, w = -1/Y: X = t/w, Y = -1/w => w = t^3 + a4 t w^2 + b6 w^3!
    N_w = N + 4
    w = [0] * N_w
    w[3] = 1
    # Fixed-point iteration converges in t-adic valuation
    for _ in range(N_w // 2 + 2):
        w2 = ser_mul(w, w, N_w, p)
        w3 = ser_mul(w2, w, N_w, p)
        nxt = [0] * N_w
        nxt[3] = 1
        for i in range(N_w):
            val = nxt[i]
            if a4 and i >= 1:
                val = (val + a4 * w2[i - 1]) % p
            if b6:
                val = (val + b6 * w3[i]) % p
            nxt[i] = val
        if nxt == w:
            break
        w = nxt
    u = w[3 : 3 + N]
    du = [((i + 1) * u[i + 1]) % p for i in range(N - 1)] + [((N) * w[3 + N]) % p]
    t_du = [0] + du[:-1]
    # omega_dt = 1 + (t u') / (2 u)
    inv_2u = ser_inv([(2 * c) % p for c in u], N, p)
    omega_dt = ser_mul(t_du, inv_2u, N, p)
    omega_dt[0] = (omega_dt[0] + 1) % p
    # Formal log_E(t) = integral omega_dt dt
    log_E = [0] * N
    for i in range(N - 1):
        if omega_dt[i]:
            log_E[i + 1] = (omega_dt[i] * fp_inv(i + 1, p)) % p
    return w[:N], omega_dt, log_E


def audit_suite_e_formal_group_halving_dilation() -> dict:
    p = SECP_P
    # 1. Exact CM6 formal group sparsity & Lagrange-Burmann binom(3k, k) * 7^k on live secp256k1 (N = 128)!
    N_ser = 128
    w7, om7, log7 = formal_group_omega_and_log(0, CURVE_B, N_ser, p)
    for idx in range(N_ser):
        if idx % 6 == 0:
            k = idx // 6
            exp_c = (math.comb(3 * k, k) * pow(CURVE_B, k, p)) % p
            check(om7[idx] == exp_c, f"Lagrange-Burmann mismatch at k={k}")
        else:
            check(om7[idx] == 0, f"CM6 sparsity violated at idx={idx}")
    nnz_cm6 = sum(1 for c in log7 if c != 0)
    # NC-3: j != 0 control curve Y^2 = X^3 + X + 7 destroys 6k+1 sparsity!
    _, _, log_jneq0 = formal_group_omega_and_log(1, CURVE_B, N_ser, p)
    nnz_jneq0 = sum(1 for c in log_jneq0 if c != 0)
    check(nnz_cm6 == 22 and nnz_jneq0 > 50, f"NC-3 CM6 sparsity control failed: {nnz_cm6} vs {nnz_jneq0}")

    # 2. Exact simple-pole residue syzygy a_{-1} + sum_{k >= 1} binom(3k, k) 7^k a_{-1 - 6k} == 0 mod p
    #    for Phi_q(X, Y) (q = 8, 16) on live 256-bit secp256k1!
    #    Because Phi_q(X, Y) in R_E is regular everywhere except O, Res_O(Phi_q * omega) = 0 identically!
    #    Expand X(t) = t/w = t^{-2} u(t)^{-1}, Y(t) = -1/w = -t^{-3} u(t)^{-1} as Laurent series in t!
    A0 = ec_mul(17, SECP_G, p)
    S = ec_mul(29, SECP_G, p)
    hist = build_phi_q_doubling(A0, S, 4, p)  # up to q = 16
    u7 = w7[3:] + [0, 0, 0]
    inv_u7 = ser_inv(u7, 64, p)  # u(t)^{-1} mod t^64
    res_checks = []
    for q_r, Phi_r, _ in hist[2:]:  # q = 8, 16
        U, V = Phi_r
        m_p = q_r + 1  # max pole order in t is m_p
        # Represent Laurent series sum_{j = -m_p}^{20} a_j t^j shifted by +m_p (index m_p + j)
        L_len = m_p + 10
        laur = [0] * L_len
        # Powers of inv_u7
        iu_pows = [[1] + [0] * (L_len - 1)]
        for _ in range(max(len(U), len(V)) + 1):
            iu_pows.append(ser_mul(iu_pows[-1], inv_u7, L_len, p))
        # U_k X^k = U_k t^{-2k} u^{-k}
        for k, c in enumerate(U):
            if c:
                sh = m_p - 2 * k
                for i in range(L_len - sh):
                    if iu_pows[k][i]:
                        laur[sh + i] = (laur[sh + i] + c * iu_pows[k][i]) % p
        # V_k Y X^k = -V_k t^{-2k - 3} u^{-(k+1)}
        for k, c in enumerate(V):
            if c:
                sh = m_p - (2 * k + 3)
                for i in range(L_len - sh):
                    if iu_pows[k + 1][i]:
                        laur[sh + i] = (laur[sh + i] - c * iu_pows[k + 1][i]) % p
        # Compute Res_O(Phi_q * omega) = sum_{k >= 0, 1 + 6k <= m_p} binom(3k, k) 7^k * a_{-1 - 6k} mod p!
        res_sum = 0
        k_lb = 0
        while 1 + 6 * k_lb <= m_p:
            a_coeff = laur[m_p - (1 + 6 * k_lb)]
            om_coeff = (math.comb(3 * k_lb, k_lb) * pow(CURVE_B, k_lb, p)) % p
            res_sum = (res_sum + om_coeff * a_coeff) % p
            k_lb += 1
        check(res_sum == 0, f"Lagrange-Burmann residue syzygy failed for Phi_{q_r}: {res_sum}")
        res_checks.append({"q": q_r, "pole": m_p, "syzygy_terms": k_lb, "residue_mod_p": res_sum})

    # 3. Root-free 2-torsion-free halving isomorphism H_half(W) in F_p[W]/(Omega_e^{(+1)}(W))
    #    on live 256-bit secp256k1 for e = 2, 3, 4, 5 (D = 2, 4, 8, 16).
    #    Odd shell Omega_e(Z) = prod_{odd j in [1..2^e]} (Z - x([j] S)),
    #    doubled shell Omega_e^{(+1)}(W) = prod_{odd j in [1..2^e]} (W - x([2j] S)).
    #    Over R_W = F_p[W]/(Omega_e^{(+1)}), compute Euclidean fiber GCD of Omega_e(Z) and
    #    F_dbl(Z; W) = Z^4 - 4 W Z^3 - 56 Z - 28 W in R_W[Z] -> exact degree 1 factor Z - H_half(W)!
    def rw_add(a, b, modW): return p_mod(p_add(a, b, p), modW, p)
    def rw_sub(a, b, modW): return p_mod(p_sub(a, b, p), modW, p)
    def rw_mul(a, b, modW): return p_mod(p_mul(a, b, p), modW, p)

    def poly_rw_trim(P_z):
        out = list(P_z)
        while out and not out[-1]:
            out.pop()
        return out

    def poly_rw_mod(A_z, B_z, modW):
        A_z = poly_rw_trim(A_z)
        B_z = poly_rw_trim(B_z)
        db = len(B_z) - 1
        inv_lb = p_inv_mod(B_z[-1], modW, p)
        rem = [list(c) for c in A_z]
        for i in range(len(rem) - 1, db - 1, -1):
            if rem[i]:
                fac = rw_mul(rem[i], inv_lb, modW)
                for j in range(db + 1):
                    if B_z[j]:
                        rem[i - db + j] = rw_sub(rem[i - db + j], rw_mul(fac, B_z[j], modW), modW)
        return poly_rw_trim(rem)

    halving_rungs = []
    for e_h in (2, 3, 4, 5):
        odds = list(range(1, 1 << e_h, 2))
        Om_Z = p_from_roots([ec_mul(j, S, p)[0] for j in odds], p)
        Om_W = p_from_roots([ec_mul(2 * j, S, p)[0] for j in odds], p)
        # Represent Omega_e(Z) and Z^4 - 4 W Z^3 - 56 Z - 28 W in R_W[Z]
        Az = [[c] if c else [] for c in Om_Z]
        Bz = [[0, (-28) % p], [(-56) % p], [], [0, (-4) % p], [1]]
        while Bz:
            Az, Bz = Bz, poly_rw_mod(Az, Bz, Om_W)
        check(len(Az) == 2, f"Halving fiber GCD deg_Z != 1 at e={e_h}: {len(Az) - 1}")
        inv_lc = p_inv_mod(Az[1], Om_W, p)
        H_half = p_mod(p_scale(rw_mul(Az[0], inv_lc, Om_W), p - 1, p), Om_W, p)
        # Verify f_dbl(H_half(W)) == W mod Om_W!
        num_dbl = p_mod(p_sub(p_pow_mod(H_half, 4, Om_W, p), p_scale(H_half, 56, p), p), Om_W, p)
        den_dbl = p_mod(p_add(p_scale(p_pow_mod(H_half, 3, Om_W, p), 4, p), [28 % p], p), Om_W, p)
        check(p_mod(p_sub(num_dbl, p_mul([0, 1], den_dbl, p), p), Om_W, p) == [], f"f_dbl(H_half(W)) != W at e={e_h}")
        # Verify H_half(f_dbl(Z)) == Z mod Om_Z!
        Z_num = p_mod(p_sub([0, 0, 0, 0, 1], [0, 56 % p], p), Om_Z, p)
        Z_den = p_mod([28 % p, 0, 0, 4 % p], Om_Z, p)
        f_dbl_Z = p_mod(p_mul(Z_num, p_inv_mod(Z_den, Om_Z, p), p), Om_Z, p)
        check(p_compose_mod(H_half, f_dbl_Z, Om_Z, p) == [0, 1], f"H_half(f_dbl(Z)) != Z at e={e_h}")
        halving_rungs.append({"e": e_h, "D": len(odds), "fiber_gcd_deg_Z": 1, "two_sided_inverse_exact": True})

    # 4. Exact Weierstrass dilation homogeneity W_e = (e + 1) * 2^e under (x, y) -> (u^2 x, u^3 y) across e = 0..4!
    u_dil = 0x123456789ABCDEF
    u2 = pow(u_dil, 2, p)
    u3 = pow(u_dil, 3, p)
    u6 = pow(u_dil, 6, p)
    bd = (u6 * CURVE_B) % p
    # Check 1-step doubling equivariance on E_b -> E_{b u^6}
    x0 = S[0]
    xd = (u2 * x0) % p
    x2_orig = ((pow(x0, 4, p) - 8 * CURVE_B * x0) * fp_inv(4 * pow(x0, 3, p) + 4 * CURVE_B, p)) % p
    x2_dil = ((pow(xd, 4, p) - 8 * bd * xd) * fp_inv(4 * pow(xd, 3, p) + 4 * bd, p)) % p
    check(x2_dil == (u2 * x2_orig) % p, "Weierstrass dilation 1-step equivariance failed")

    # Verify exact u^2-homogeneity weight W_e = (e + 1) * 2^e across e = 0..4 on the unmonicized
    # Kummer translation-doubling norm sequence P_{e+1}(X) = Norm_Y((X - s_{x,e})^{2 deg} P_e(x(P + S_e))) / (X - s_{x,e})^{2 deg}
    def kummer_step_unmonic(P_poly: list[int], S_pt: tuple[int, int], b_val: int) -> list[int]:
        sx, sy = S_pt
        deg = len(P_poly) - 1
        rhs_b = [b_val % p, 0, 0, 1]
        D1 = [(-sx) % p, 1]
        D2 = p_mul(D1, D1, p)
        Nx = ([(2 * b_val) % p, (sx * sx) % p, sx % p], [(-2 * sy) % p])
        Nx_pows = [([1], [])]
        for _ in range(deg):
            Nx_pows.append(re_mul(Nx_pows[-1], Nx, p, rhs=rhs_b))
        D2_pows = [[1]]
        for _ in range(deg):
            D2_pows.append(p_mul(D2_pows[-1], D2, p))
        T_re = ([], [])
        for j, cj in enumerate(P_poly):
            if cj:
                term = re_mul(Nx_pows[j], (D2_pows[deg - j], []), p, rhs=rhs_b)
                T_re = re_add(T_re, re_scale(term, cj, p), p)
        norm_p = p_sub(p_mul(T_re[0], T_re[0], p), p_mul(rhs_b, p_mul(T_re[1], T_re[1], p), p), p)
        return p_exact_div(norm_p, D2_pows[deg], p)

    w0_pt = ec_mul(19, SECP_G, p)
    P_orig = [(-w0_pt[0]) % p, 1]
    P_dil = [(-(u2 * w0_pt[0])) % p, 1]
    x_probe = ec_mul(211, SECP_G, p)[0]
    xd_probe = (u2 * x_probe) % p
    dilation_weights_verified = []
    for e_d in range(5):
        W_exp = (e_d + 1) * (1 << e_d)
        check(len(P_orig) - 1 == (1 << e_d) and len(P_dil) - 1 == (1 << e_d), f"Kummer deg mismatch at e={e_d}")
        v_orig = p_eval(P_orig, x_probe, p)
        v_dil = p_eval(P_dil, xd_probe, p)
        check(v_dil == (pow(u2, W_exp, p) * v_orig) % p, f"Weierstrass dilation W_{e_d}={W_exp} failed")
        dilation_weights_verified.append({"e": e_d, "deg": 1 << e_d, "W_e": W_exp, "exact_u2_scaling": True})
        if e_d < 4:
            Se = ec_mul(31 + 17 * e_d, SECP_G, p)
            Se_dil = ((u2 * Se[0]) % p, (u3 * Se[1]) % p)
            P_orig = kummer_step_unmonic(P_orig, Se, CURVE_B)
            P_dil = kummer_step_unmonic(P_dil, Se_dil, bd)

    return {
        "pass": True,
        "cm6_sparsity_t128": {"nnz_j0": nnz_cm6, "nc3_nnz_jneq0": nnz_jneq0},
        "lagrange_burmann_residue_syzygies": res_checks,
        "root_free_halving_rungs": halving_rungs,
        "weierstrass_dilation_weights_e0_to_e4": dilation_weights_verified,
    }


def main() -> None:
    t0 = time.time()
    print("=== Paper XXVIII Deterministic Pure-Python Verifier (Live 256-Bit secp256k1) ===")
    sa = audit_suite_a_riemann_roch_miller()
    print(f"  [PASS] Suite A (Riemann-Roch Miller Doubling q=2..64 & Telescoping Strips): {len(sa['doubling_rungs'])} rungs, 0 -P decoys (NC-1: {sa['nc1_kummer_negP_decoys']})")
    sb = audit_suite_b_stange_and_2d_collapse()
    print(f"  [PASS] Suite B (Symbolic Stange B=4..24 Pole Collapse, 1D Midpoint {sb['midpoint_1d_checks']}/36, 2D 4q->2q+1 up to q=12 & Rank 4q): 100% exact")
    sc = audit_suite_c_taylor_right_shift_and_ruffini()
    print(f"  [PASS] Suite C (GCD-Free >> m Taylor Right-Shift up to m=65, Ruffini z_k, & W=4 Doubling SLP): 100% exact")
    sd = audit_suite_d_schedule_and_hermite_jet()
    print(f"  [PASS] Suite D (64/64 Bitmask Schedules & Hensel Hermite Jet-Aliasing NC-2 J=4 vs J=5): 100% exact")
    se = audit_suite_e_formal_group_halving_dilation()
    print(f"  [PASS] Suite E (CM6 Sparsity NC-3, Residue Syzygy, Root-Free Halving e=2..5, Dilation): 100% exact")
    elapsed = round(time.time() - t0, 3)
    receipt = {
        "paper": "Paper XXVIII: Elliptic Pollard-Strassen Evaluation in L((q + 1) O): Riemann-Roch Miller Product-Doubling, Stange Midpoint Folding, GCD-Free Taylor-Shift Straight-Line Programs, and Exact Cut-and-Jet Conservation",
        "status": "PASS",
        "failures": 0,
        "elapsed_sec": elapsed,
        "suite_a_riemann_roch_miller": sa,
        "suite_b_stange_and_2d_collapse": sb,
        "suite_c_taylor_right_shift_and_ruffini": sc,
        "suite_d_schedule_and_hermite_jet": sd,
        "suite_e_formal_group_halving_dilation": se,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"=== PAPER XXVIII VERIFIER PASS ({elapsed}s) -> {RECEIPT_PATH.name} ===")


if __name__ == "__main__":
    main()
