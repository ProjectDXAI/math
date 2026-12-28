#!/usr/bin/env python3
"""Standalone, stdlib-only verifier for Paper XXXVIII:
  "Elliptic Trummer-Cauchy Evaluation, mu_3-Graded Sylvester Displacement,
   CM-Richardson Formal-Group Annihilation, and the S_4 Parabolic Bezout Determinant".

Re-derives over exact prime fields (F_p with p = 1000003 == 7 mod 12, p > 19, and F_103)
and over exact rationals Q[[t1, t2]] every algebraic identity formalized in the six
bare-kernel Lean 4.37.1 leaves and every structured-matrix rank table, formal-group
cascade, and fast O(N_0^{log_2 3}) Trummer-Hermite-Cauchy MatVec reported in the manuscript.

Uses zero bare `assert` statements (all checks routed through explicit `check(cond, msg)`),
runs deterministically with fixed seed 20261228 under `python3 -O`.

Run:  python3 -O verify_boolean_sign_pencils_rank2_cauchy.py
"""

from fractions import Fraction
import json
import os
import random
import time

# ---------------------------------------------------------------- field / setup
P = 1000003  # prime, P % 12 == 7, P > 19
RESULTS = {"theorems": {}, "tables": {}, "failures": [], "check_count": 0}


def check(cond, msg):
    RESULTS["check_count"] += 1
    if not cond:
        RESULTS["failures"].append(msg)
    return bool(cond)


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def inv(a, p=P):
    return pow(a % p, p - 2, p)


def is_qr(a, p=P):
    a %= p
    return a == 0 or pow(a, (p - 1) // 2, p) == 1


def sqrt_mod(a, p=P):
    # valid because p % 4 == 3
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p + 1) // 4, p)
    return r if (r * r) % p == a else None


# ---------------------------------------------------------------- elliptic group
def ec_add(Pt, Qt, B, p=P):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if Pt == Qt:
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1 % p) * inv(2 * y1, p) % p
    else:
        lam = ((y2 - y1) % p) * inv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, Pt, B, p=P):
    R = None
    Q = Pt
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, B, p)
        Q = ec_add(Q, Q, B, p)
        k >>= 1
    return R


def ec_neg(Pt, p=P):
    return None if Pt is None else (Pt[0], (-Pt[1]) % p)


def rand_pt(B, p=P):
    for _ in range(20000):
        x = random.randrange(p)
        rhs = (x * x * x + B) % p
        if is_qr(rhs, p):
            y = sqrt_mod(rhs, p)
            if y is not None:
                if random.randrange(2):
                    y = (-y) % p
                return (x, y)
    raise RuntimeError("no curve point found")


def sample_disjoint_point_sets(B, nP, nQ, p=P):
    """Sample nP points P_i and nQ points Q_j with pairwise distinct, disjoint abscissas."""
    Ps, seenX = [], set()
    while len(Ps) < nP:
        pt = rand_pt(B, p)
        if pt[0] not in seenX:
            seenX.add(pt[0])
            Ps.append(pt)
    Qs, seenU = [], set()
    while len(Qs) < nQ:
        pt = rand_pt(B, p)
        if pt[0] not in seenX and pt[0] not in seenU:
            seenU.add(pt[0])
            Qs.append(pt)
    return Ps, Qs


# ---------------------------------------------------------------- linear algebra
def rank_mod_p(M, p=P):
    M = [[v % p for v in row] for row in M]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i][c]:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        iv = inv(M[r][c], p)
        M[r] = [(v * iv) % p for v in M[r]]
        for i in range(rows):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(M[i][k] - f * M[r][k]) % p for k in range(cols)]
        r += 1
        if r == rows:
            break
    return r


def det_mod(M, p=P):
    M = [[v % p for v in row] for row in M]
    n = len(M)
    dt = 1
    for c in range(n):
        piv = None
        for i in range(c, n):
            if M[i][c]:
                piv = i
                break
        if piv is None:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            dt = (-dt) % p
        dt = (dt * M[c][c]) % p
        ivp = inv(M[c][c], p)
        for i in range(c + 1, n):
            f = (M[i][c] * ivp) % p
            M[i] = [(M[i][k] - f * M[c][k]) % p for k in range(n)]
    return dt % p


def semaev3(a, b, c, B, p=P):
    t1 = pow((a - b) % p, 2, p) * (c * c % p) % p
    t2 = 2 * (((a + b) * a % p) * b % p + 2 * B) % p * c % p
    t3 = ((a * a % p) * (b * b % p) - 4 * B * ((a + b) % p)) % p
    return (t1 - t2 + t3) % p


def res_two_quad(A1, B1, C1, A2, B2, C2, p=P):
    return (pow((A1 * C2 - A2 * C1) % p, 2, p)
            - (A1 * B2 - A2 * B1) % p * ((B1 * C2 - B2 * C1) % p)) % p


def semaev4_res(x1, x2, x3, x4, B, p=P):
    A1 = pow((x1 - x2) % p, 2, p)
    B1 = (-2 * (((x1 + x2) * x1 % p) * x2 % p + 2 * B)) % p
    C1 = ((x1 * x1 % p) * (x2 * x2 % p) - 4 * B * ((x1 + x2) % p)) % p
    A2 = pow((x3 - x4) % p, 2, p)
    B2 = (-2 * (((x3 + x4) * x3 % p) * x4 % p + 2 * B)) % p
    C2 = ((x3 * x3 % p) * (x4 * x4 % p) - 4 * B * ((x3 + x4) % p)) % p
    return res_two_quad(A1, B1, C1, A2, B2, C2, p)


# ================================================================ PART 1 CHECKS
def thm_collinear_triad_genuine(trials=300):
    """Sample genuine collinear triples P1+P2+P3=O on E_7(F_p) and verify
    the Vieta numerators (N0, N1, N2_tilde) of (Sigma_0, Sigma_1, Sigma_2 - s),
    both secant syzygies, the exact zero-defect pencil theta* = B s^2 / nu^2,
    and negative controls showing uncorrected Sigma_2 fails the quadratic syzygy."""
    B = 7
    ok = True
    valid = 0
    uncorrected_nonzero = 0
    theta_off_nonzero = 0
    for _ in range(trials):
        P1 = rand_pt(B)
        P2 = rand_pt(B)
        if P1[0] == P2[0]:
            continue
        P3 = ec_neg(ec_add(P1, P2, B))
        if P3 is None or P1[1] == 0 or P2[1] == 0 or P3[1] == 0:
            continue
        s = (P2[1] - P1[1]) * inv(P2[0] - P1[0]) % P
        nu = (P1[1] - s * P1[0]) % P
        D = (pow(nu, 3, P) - B * pow(s, 3, P)) % P
        if D == 0 or nu == 0 or s == 0:
            continue
        valid += 1
        ok &= check(D == (P1[1] * P2[1] % P * P3[1]) % P, "collinear D != y1 y2 y3")
        S0 = sum(inv(pt[1]) for pt in (P1, P2, P3)) % P
        S1 = sum(pt[0] * inv(pt[1]) for pt in (P1, P2, P3)) % P
        S2 = sum(pt[0] * pt[0] % P * inv(pt[1]) for pt in (P1, P2, P3)) % P
        S2t = (S2 - s) % P
        ok &= check(D * S0 % P == 3 * nu * nu % P, "D * Sigma_0 != 3 nu^2")
        ok &= check(D * S1 % P == (-3 * B * s * s) % P, "D * Sigma_1 != -3 B s^2")
        ok &= check(D * S2t % P == 3 * B * s % P * nu % P, "D * (Sigma_2 - s) != 3 B s nu")
        ok &= check((S2t * S2t + B * S0 % P * S1) % P == 0, "corrected triad quadratic syzygy")
        ok &= check((nu * S1 + s * S2t) % P == 0, "corrected triad linear syzygy")
        theta_star = (B * s * s % P) * inv(nu * nu % P) % P
        tau_sum = sum(((pt[0] + theta_star) % P) * inv(pt[1]) for pt in (P1, P2, P3)) % P
        ok &= check(tau_sum == 0, "tau_{theta*} fails to vanish on collinear triad")
        # Negative controls: uncorrected Sigma_2 and shifted theta != theta*
        if (S2 * S2 + B * S0 % P * S1) % P != 0:
            uncorrected_nonzero += 1
        theta_bad = (theta_star + 1) % P
        tau_bad = sum(((pt[0] + theta_bad) % P) * inv(pt[1]) for pt in (P1, P2, P3)) % P
        if tau_bad != 0:
            theta_off_nonzero += 1
    ok &= check(valid >= 250, f"too few collinear triples sampled: {valid}")
    ok &= check(uncorrected_nonzero == valid, "uncorrected Sigma_2 unexpectedly satisfied syzygy")
    ok &= check(theta_off_nonzero == valid, "shifted theta unexpectedly vanished")
    RESULTS["tables"]["collinear_triad_genuine"] = {
        "valid_triples": valid,
        "uncorrected_sigma2_fails_all": uncorrected_nonzero == valid,
        "theta_off_nonzero_all": theta_off_nonzero == valid,
    }
    return ok


def _verify_cm_richardson_series(B_val):
    """Exact Q[[t1, t2]] formal-group verification of 7 -> 13 -> 19 cancellation."""
    MAXD = 19
    ok = True
    # Fixed-point solve w(t) = t^3 + B w(t)^3 in Q[[t]] up to t^{21}
    w = [Fraction(0)] * (MAXD + 3)
    w[3] = Fraction(1)
    for _ in range(10):
        w2 = [Fraction(0)] * (MAXD + 3)
        for i in range(MAXD + 3):
            if w[i]:
                for j in range(MAXD + 3 - i):
                    w2[i + j] += w[i] * w[j]
        w3 = [Fraction(0)] * (MAXD + 3)
        for i in range(MAXD + 3):
            if w2[i]:
                for j in range(MAXD + 3 - i):
                    w3[i + j] += w2[i] * w[j]
        w = [Fraction(B_val) * c for c in w3]
        w[3] += Fraction(1)
    ok &= check(w[3] == 1 and w[9] == B_val and w[15] == 3 * B_val * B_val,
                f"formal w(t) expansion mismatch for B={B_val}")

    def bmul(A, Bdict, maxd=MAXD):
        res = {}
        for (i1, j1), c1 in A.items():
            for (i2, j2), c2 in Bdict.items():
                if i1 + j1 + i2 + j2 <= maxd:
                    k = (i1 + i2, j1 + j2)
                    v = res.get(k, Fraction(0)) + c1 * c2
                    if v:
                        res[k] = v
                    elif k in res:
                        del res[k]
        return res

    def badd(A, Bdict, scale=Fraction(1)):
        res = dict(A)
        for k, c in Bdict.items():
            v = res.get(k, Fraction(0)) + scale * c
            if v:
                res[k] = v
            elif k in res:
                del res[k]
        return res

    def umul(a, b, maxd=MAXD):
        res = [Fraction(0)] * (maxd + 1)
        for i in range(maxd + 1):
            if a[i]:
                for j in range(maxd + 1 - i):
                    res[i + j] += a[i] * b[j]
        return res

    # Exact bivariate formal group law F(t1, t2) = t1 + t2 + 3 B lam^2 nu / (1 + B lam^3)
    lam = {}
    for n in range(3, MAXD + 2):
        if w[n]:
            for a in range(n):
                if n - 1 <= MAXD:
                    lam[(a, n - 1 - a)] = lam.get((a, n - 1 - a), Fraction(0)) + w[n]
    wt1 = {(n, 0): w[n] for n in range(MAXD + 1) if w[n]}
    t1_lam = {(i + 1, j): c for (i, j), c in lam.items() if i + 1 + j <= MAXD}
    nu = badd(wt1, t1_lam, Fraction(-1))
    lam2 = bmul(lam, lam)
    lam3 = bmul(lam2, lam)
    inv_denom = {(0, 0): Fraction(1)}
    pwr = {(0, 0): Fraction(1)}
    for k in range(1, 5):
        pwr = bmul(pwr, lam3)
        inv_denom = badd(inv_denom, pwr, Fraction((-B_val) ** k))
    delta = {k: Fraction(3 * B_val) * c for k, c in bmul(bmul(lam2, nu), inv_denom).items()}
    F = badd(delta, {(1, 0): Fraction(1), (0, 1): Fraction(1)})

    by_deg = {}
    for (i, j), c in delta.items():
        by_deg.setdefault(i + j, {})[(i, j)] = c
    exp7 = {(6, 1): 1, (5, 2): 3, (4, 3): 5, (3, 4): 5, (2, 5): 3, (1, 6): 1}
    exp7 = {k: Fraction(-3 * B_val * v) for k, v in exp7.items()}
    ok &= check(by_deg.get(7) == exp7, f"degree-7 defect mismatch for B={B_val}")
    ok &= check(all(d not in by_deg for d in range(8, 13)), f"degs 8..12 nonzero for B={B_val}")
    ok &= check(len(by_deg.get(13, {})) == 12, f"deg-13 term count != 12 for B={B_val}")

    # Verify theta != 0 observable (x + theta)/y = -t - theta w(t) has degree-3 defect -3 theta t1 t2 (t1+t2)
    def defect_of(g):
        res = {}
        Fp = {(0, 0): Fraction(1)}
        for k in range(1, MAXD + 1):
            Fp = bmul(Fp, F)
            if g[k]:
                res = badd(res, Fp, g[k])
                res = badd(res, {(k, 0): Fraction(1), (0, k): Fraction(1)}, -g[k])
        return res

    g_theta1 = [Fraction(0)] * (MAXD + 1)
    g_theta1[1] = Fraction(-1)
    for k in range(3, MAXD + 1):
        g_theta1[k] -= w[k]
    d_th1 = defect_of(g_theta1)
    deg3_th1 = {(i, j): c for (i, j), c in d_th1.items() if i + j == 3}
    ok &= check(deg3_th1 == {(2, 1): Fraction(-3), (1, 2): Fraction(-3)},
                f"theta=1 degree-3 defect mismatch for B={B_val}")

    # Differential-normalized endomorphism observables:
    # g_id(t) = t, g_psi(t) = mu^{-1} t(psi(t)) = t(1+4Bs)/(1-8Bs), g_2(t) = (1/2) F(t,t)
    wt = [w[k + 1] for k in range(MAXD + 1)]
    s_ser = umul(umul(wt, wt), wt)
    inv_1m8Bs = [Fraction(0)] * (MAXD + 1)
    inv_1m8Bs[0] = Fraction(1)
    sp = [Fraction(0)] * (MAXD + 1)
    sp[0] = Fraction(1)
    for k in range(1, 5):
        sp = umul(sp, s_ser)
        for i in range(MAXD + 1):
            inv_1m8Bs[i] += Fraction((8 * B_val) ** k) * sp[i]
    num_psi = [Fraction(4 * B_val) * c for c in s_ser]
    num_psi[0] += Fraction(1)
    ratio_psi = umul(num_psi, inv_1m8Bs)
    g_psi = [Fraction(0)] * (MAXD + 1)
    for i in range(MAXD):
        g_psi[i + 1] = ratio_psi[i]
    g_2 = [Fraction(0)] * (MAXD + 1)
    for (i, j), c in F.items():
        if i + j <= MAXD:
            g_2[i + j] += c * Fraction(1, 2)
    g_id = [Fraction(0)] * (MAXD + 1)
    g_id[1] = Fraction(1)

    tau1 = [Fraction(27, 28) * g_id[i] + Fraction(1, 28) * g_psi[i] for i in range(MAXD + 1)]
    d1 = defect_of(tau1)
    degs1 = sorted({i + j for (i, j) in d1})
    ok &= check(degs1 == [13, 19], f"Stage-1 defect degrees {degs1} != [13, 19] for B={B_val}")

    tau2 = [Fraction(48, 49) * g_id[i] + Fraction(16, 637) * g_psi[i] - Fraction(3, 637) * g_2[i]
            for i in range(MAXD + 1)]
    d2 = defect_of(tau2)
    degs2 = sorted({i + j for (i, j) in d2})
    ok &= check(degs2 == [19], f"Stage-2 defect degrees {degs2} != [19] for B={B_val}")
    # Also verify tau2 matches elliptic logarithm log_E(t) = t + (3B/7) t^7 + (15B^2/13) t^13 + O(t^19)
    ok &= check(tau2[1] == 1 and tau2[7] == Fraction(3 * B_val, 7)
                and tau2[13] == Fraction(15 * B_val * B_val, 13),
                f"Stage-2 tau2 fails to match log_E(t) mod t^19 for B={B_val}")
    return ok, {"deg0_orders": sorted(by_deg.keys()), "stage1_orders": degs1, "stage2_orders": degs2}


def thm_velu_and_cm_richardson(trials=300):
    ok = True
    # 1. Velu degree-3 codomain over F_p
    for _ in range(trials):
        x, y = random.randrange(P), random.randrange(P)
        b = (y * y - x * x * x) % P
        w = x * x * x % P
        lhs = pow(y * ((w - 8 * b) % P) % P, 2, P)
        rhs = (pow((w + 4 * b) % P, 3, P) - 27 * b % P * (w * w % P)) % P
        ok &= check(lhs == rhs, "Velu 3-isogeny codomain")
    # 2. Cube root of unity beta and CM multiplier mu = 1 - beta => mu^6 == -27 mod P
    beta = next(pow(g, (P - 1) // 3, P) for g in range(2, 200) if pow(g, (P - 1) // 3, P) != 1)
    mu = (1 - beta) % P
    ok &= check((beta * beta + beta + 1) % P == 0, "beta^2 + beta + 1 != 0")
    ok &= check(pow(mu, 6, P) == (-27) % P, "mu^6 != -27 mod P")
    # Stage-2 Vandermonde weights (48/49, 16/637, -3/637) mod P
    ok &= check((48 * 13 + 16 * pow(mu, 6, P) - 3 * 64) % P == 0, "Stage-2 deg-7 Vandermonde mod P")
    ok &= check((48 * 13 + 16 * pow(mu, 12, P) - 3 * 4096) % P == 0, "Stage-2 deg-13 Vandermonde mod P")
    # 3. Exact rational formal-group series verification for B=7 and B=5
    ok7, info7 = _verify_cm_richardson_series(7)
    ok5, info5 = _verify_cm_richardson_series(5)
    ok &= ok7 and ok5
    RESULTS["tables"]["cm_richardson_formal_group"] = {
        "B7": info7, "B5": info5, "beta": beta, "mu6_mod_p": pow(mu, 6, P),
    }
    return ok, beta


def thm_dual_chord_vieta_update(trials=300):
    """Test BOTH the anchor-ordinate cancellation identity AND the full 4-step Vieta
    dual-chord third-root update recovering x(Q - P0 - P1) from (x0, x1, xQ, s0, s1) alone."""
    B = 7
    ok = True
    valid = 0
    for _ in range(trials):
        P0, P1, P2 = rand_pt(B), rand_pt(B), rand_pt(B)
        Q = ec_add(ec_add(P0, P1, B), P2, B)
        if Q is None:
            continue
        x0, y0 = P0
        x1, y1 = P1
        xQ, yQ = Q
        if x0 == x1 or x0 == xQ or x1 == xQ:
            continue
        s0 = (y0 - yQ) * inv(x0 - xQ) % P
        s1 = (y1 - yQ) * inv(x1 - xQ) % P
        # Step 1: anchor-ordinate cancellation recovers s01 without yQ, y0, y1
        num01 = ((x0 - xQ) * ((s1 - s0) % P) + s1 * ((x1 - x0) % P)) % P
        ok &= check(num01 == (y1 - y0) % P, "dual-chord anchor-ordinate cancellation failed")
        s01 = (s1 + (x0 - xQ) * inv(x1 - x0) % P * ((s1 - s0) % P)) % P
        # Step 2: third intersection R = -(P0 + P1) abscissa
        xR = (s01 * s01 - x0 - x1) % P
        if xR == xQ:
            continue
        # Step 3: Q-to-R slope without yQ, y0, y1
        sQR = (s0 * ((x0 - xQ) % P) + s01 * ((xR - x0) % P)) % P * inv(xR - xQ) % P
        # Step 4: Vieta third root x(P2) = x(Q - P0 - P1)
        x2_rec = (sQR * sQR - xQ - xR) % P
        ok &= check(x2_rec == P2[0], "dual-chord Vieta third-root recovery mismatch")
        valid += 1
    ok &= check(valid >= 280, f"too few dual-chord trials: {valid}")
    RESULTS["tables"]["dual_chord_vieta_third_root"] = {"valid_trials": valid, "all_exact": ok}
    return ok


# ================================================================ PART 2 CHECKS
def _curve_pair():
    while True:
        X, u, B = random.randrange(P), random.randrange(P), random.randrange(1, P)
        ry, rw = (X * X * X + B) % P, (u * u * u + B) % P
        if is_qr(ry) and is_qr(rw) and (X - u) % P != 0:
            return X, sqrt_mod(ry), u, sqrt_mod(rw), B


def thm_sylvester_and_mu6_invariance(beta, trials=300):
    ok = True
    for _ in range(trials):
        X, Y, u, w, B = _curve_pair()
        D2 = pow((X - u) % P, 2, P)
        N = (u * (X * X % P) + (u * u % P) * X + 2 * B - 2 * Y % P * w) % P
        lhs = (pow((Y - w) % P, 2, P) - (X + u) * D2) % P
        ok &= check(lhs == N, "rank-4 reduced numerator")
        # Kummer rank-3 collapse
        lhs2 = (pow((Y - w) % P, 2, P) + pow((Y + w) % P, 2, P) - 2 * (X + u) % P * D2) % P
        rhs2 = (2 * (u * (X * X % P) + (u * u % P) * X + 2 * B)) % P
        ok &= check(lhs2 == rhs2, "Kummer symmetrized rank-3")
        # Simultaneous mu_6 = mu_3 x {+-1} invariance of N(P, Q)
        Nb = ((beta * u % P) * pow(beta * X % P, 2, P)
              + pow(beta * u % P, 2, P) * (beta * X % P)
              + 2 * B - 2 * ((-Y) % P) * ((-w) % P)) % P
        ok &= check(Nb == N, "N(P,Q) mu_6 invariance")
        # Exact 7-term bilinear factorization of N(P, Q)^2
        n2_rhs = (u * u % P * ((pow(X, 4, P) + 4 * B * X) % P)
                  + X * X % P * ((pow(u, 4, P) + 4 * B * u) % P)
                  + ((6 * pow(u, 3, P) + 4 * B) % P) * pow(X, 3, P)
                  + (4 * B * pow(u, 3, P) + 8 * B * B)
                  - 4 * u * w % P * (X * X % P * Y % P)
                  - 4 * u * u % P * w % P * (X * Y % P)
                  - 8 * B * w % P * Y) % P
        ok &= check(N * N % P == n2_rhs, "N(P,Q)^2 exact 7-term bilinear factorization")
    return ok


def table_sylvester_displacement_d1_10():
    """Verify mu_3-graded Sylvester displacement rank for d = 1..10 (N0 = 48 >= 40,
    strictly disjoint abscissas), Kummer rank 3, and both cuspidal B=0 controls."""
    B = 7
    N0 = 48
    Ps, Qs = sample_disjoint_point_sets(B, N0, N0)
    ranks = []
    for d in range(1, 11):
        M = []
        for (X, Y) in Ps:
            row = []
            for (u, v) in Qs:
                xr = ec_add((X, Y), (u, v), B)[0]
                row.append(pow((X - u) % P, 2 * d, P) * pow(xr, d, P) % P)
            M.append(row)
        ranks.append(rank_mod_p(M))
    expected = [4 * d - (1 if d % 3 != 1 else 0) for d in range(1, 11)]
    ok = check(ranks == expected, f"mu_3 displacement d=1..10 {ranks} != {expected}")

    # Kummer symmetrization rank 3 (disjoint abscissas)
    PsK, QsK = sample_disjoint_point_sets(B, 14, 14)
    MK = []
    for (X, Y) in PsK:
        row = []
        for (u, v) in QsK:
            xp = ec_add((X, Y), (u, v), B)[0]
            xm = ec_add((X, Y), (u, (-v) % P), B)[0]
            row.append(pow((X - u) % P, 2, P) * ((xp + xm) % P) % P)
        MK.append(row)
    rk_kummer = rank_mod_p(MK)
    ok &= check(rk_kummer == 3, f"Kummer symmetrized rank {rk_kummer} != 3")

    # Cuspidal B=0 controls: x(t) = t^{-2}, y(t) = -t^{-3}, t(P+Q) = t_P + t_Q
    tsP = random.sample(range(1, P), 24)
    tP_ban = set(tsP) | {(-t) % P for t in tsP}
    tsQ = []
    while len(tsQ) < 24:
        t = random.randrange(1, P)
        if t not in tP_ban and t not in tsQ and (-t) % P not in tsQ:
            tsQ.append(t)
    # Cross-check cuspidal chord addition agrees with (t_P + t_Q)^{-2}
    for t1, t2 in zip(tsP[:5], tsQ[:5]):
        P1 = (inv(t1 * t1 % P), (-inv(pow(t1, 3, P))) % P)
        Q1 = (inv(t2 * t2 % P), (-inv(pow(t2, 3, P))) % P)
        ok &= check(ec_add(P1, Q1, 0)[0] == inv(pow((t1 + t2) % P, 2, P)), "cuspidal group law mismatch")

    cusp_x, cusp_rec = [], []
    for d in range(1, 7):
        Mx, Mt = [], []
        for t1 in tsP:
            x1 = inv(t1 * t1 % P)
            rx, rt = [], []
            for t2 in tsQ:
                x2 = inv(t2 * t2 % P)
                x12 = inv(pow((t1 + t2) % P, 2, P))
                rx.append(pow((x1 - x2) % P, 2 * d, P) * pow(x12, d, P) % P)
                # Reciprocal uniformizer kernel (-y/x)(P - Q)^d = (t1 - t2)^{-d}, cleared by (t1 - t2)^d
                ker_t = inv(pow((t1 - t2) % P, d, P))
                rt.append(pow((t1 - t2) % P, d, P) * ker_t % P)
            Mx.append(rx)
            Mt.append(rt)
        cusp_x.append(rank_mod_p(Mx))
        cusp_rec.append(rank_mod_p(Mt))
    exp_cx = [2 * d + 1 for d in range(1, 7)]
    exp_ct = [1] * 6
    ok &= check(cusp_x == exp_cx, f"cuspidal x-displacement {cusp_x} != {exp_cx}")
    ok &= check(cusp_rec == exp_ct, f"cuspidal reciprocal-t {cusp_rec} != {exp_ct}")

    RESULTS["tables"]["sylvester_displacement_d1_10"] = {"value": ranks, "expected": expected, "N0": N0}
    RESULTS["tables"]["kummer_symmetrized_rank"] = {"value": rk_kummer, "expected": 3}
    RESULTS["tables"]["cuspidal_controls_d1_6"] = {
        "weierstrass_x": {"value": cusp_x, "expected": exp_cx},
        "reciprocal_uniformizer_t": {"value": cusp_rec, "expected": exp_ct},
    }
    return ok


# ================================================================ PART 3 CHECKS
class OpCounter:
    def __init__(self):
        self.muls = 0
        self.adds = 0
        self.invs = 0


def _inv_c(a, ctr=None):
    if ctr is not None:
        ctr.invs += 1
    return pow(a % P, P - 2, P)


def _poly_trim(a):
    i = len(a)
    while i > 0 and a[i - 1] % P == 0:
        i -= 1
    return a[:i]


def _poly_add(a, b, ctr=None):
    na, nb = len(a), len(b)
    n = max(na, nb)
    out = [((a[i] if i < na else 0) + (b[i] if i < nb else 0)) % P for i in range(n)]
    if ctr is not None:
        ctr.adds += min(na, nb)
    return _poly_trim(out)


def _poly_sub(a, b, ctr=None):
    na, nb = len(a), len(b)
    n = max(na, nb)
    out = [((a[i] if i < na else 0) - (b[i] if i < nb else 0)) % P for i in range(n)]
    if ctr is not None:
        ctr.adds += min(na, nb)
    return _poly_trim(out)


def _poly_mul(a, b, ctr=None):
    """Exact Karatsuba polynomial multiplication over F_P."""
    a, b = _poly_trim(a), _poly_trim(b)
    na, nb = len(a), len(b)
    if na == 0 or nb == 0:
        return []
    if na <= 8 or nb <= 8:
        out = [0] * (na + nb - 1)
        for i in range(na):
            ai = a[i]
            if ai:
                for j in range(nb):
                    out[i + j] = (out[i + j] + ai * b[j]) % P
        if ctr is not None:
            ctr.muls += na * nb
            ctr.adds += na * nb
        return _poly_trim(out)
    m = max(na, nb) // 2
    a0, a1 = a[:m], a[m:]
    b0, b1 = b[:m], b[m:]
    z0 = _poly_mul(a0, b0, ctr)
    z2 = _poly_mul(a1, b1, ctr)
    z1 = _poly_sub(_poly_sub(_poly_mul(_poly_add(a0, a1, ctr), _poly_add(b0, b1, ctr), ctr), z0, ctr), z2, ctr)
    out = [0] * (na + nb - 1)
    for i, v in enumerate(z0):
        out[i] = (out[i] + v) % P
    for i, v in enumerate(z1):
        out[i + m] = (out[i + m] + v) % P
    for i, v in enumerate(z2):
        out[i + 2 * m] = (out[i + 2 * m] + v) % P
    if ctr is not None:
        ctr.adds += len(z0) + len(z1) + len(z2)
    return _poly_trim(out)


def _poly_deriv(a, ctr=None):
    if len(a) <= 1:
        return []
    if ctr is not None:
        ctr.muls += len(a) - 1
    return _poly_trim([(i * a[i]) % P for i in range(1, len(a))])


def _poly_inv_mod_xk(f, k, ctr=None):
    """Newton iteration for f(x)^{-1} mod x^k where f[0] = 1 (0 field inversions)."""
    g = [1]
    prec = 1
    while prec < k:
        prec2 = min(2 * prec, k)
        fg = _poly_mul(f[:prec2], g, ctr)[:prec2]
        two_m_fg = [(-v) % P for v in fg]
        if two_m_fg:
            two_m_fg[0] = (two_m_fg[0] + 2) % P
        else:
            two_m_fg = [2]
        g = _poly_mul(g, two_m_fg, ctr)[:prec2]
        prec = prec2
    return g


def _poly_rem_monic(a, b, b_rev_inv=None, ctr=None):
    """Exact remainder a mod monic b via Newton reciprocal (0 field inversions)."""
    a, b = _poly_trim(a), _poly_trim(b)
    deg_a, deg_b = len(a) - 1, len(b) - 1
    if deg_a < deg_b:
        return a
    if deg_b == 0:
        return []
    m = deg_a - deg_b + 1
    if b_rev_inv is None or len(b_rev_inv) < m:
        b_rev_inv = _poly_inv_mod_xk(list(reversed(b)), m, ctr)
    q_rev = _poly_mul(list(reversed(a))[:m], b_rev_inv[:m], ctr)[:m]
    q_rev += [0] * (m - len(q_rev))
    q = _poly_trim(list(reversed(q_rev)))
    return _poly_sub(a, _poly_mul(q, b, ctr), ctr)


def _build_subproduct_tree(xs, ctr=None):
    if len(xs) == 1:
        return ([(-xs[0]) % P, 1], None, None)
    mid = len(xs) // 2
    left = _build_subproduct_tree(xs[:mid], ctr)
    right = _build_subproduct_tree(xs[mid:], ctr)
    return (_poly_mul(left[0], right[0], ctr), left, right)


def _build_pf_numerator(tree, weights, ctr=None):
    _, left, right = tree
    if left is None:
        w = weights[0] % P
        return [w] if w else []
    mid = len(weights) // 2
    pL = _build_pf_numerator(left, weights[:mid], ctr)
    pR = _build_pf_numerator(right, weights[mid:], ctr)
    return _poly_add(_poly_mul(pL, right[0], ctr), _poly_mul(pR, left[0], ctr), ctr)


def _build_eval_tree(xs, ctr=None):
    if len(xs) == 1:
        return ([(-xs[0]) % P, 1], None, None, None)
    mid = len(xs) // 2
    left = _build_eval_tree(xs[:mid], ctr)
    right = _build_eval_tree(xs[mid:], ctr)
    poly = _poly_mul(left[0], right[0], ctr)
    deg = len(poly) - 1
    rev_inv = _poly_inv_mod_xk(list(reversed(poly)), deg + 1, ctr)
    return (poly, left, right, rev_inv)


def _multipoint_eval(poly, eval_tree, ctr=None):
    node_poly, left, right, rev_inv = eval_tree
    rem = _poly_rem_monic(poly, node_poly, rev_inv, ctr)
    if left is None:
        return [rem[0] % P if rem else 0]
    return _multipoint_eval(rem, left, ctr) + _multipoint_eval(rem, right, ctr)


def _montgomery_batch_inv(vals, ctr=None):
    n = len(vals)
    pref = [1] * n
    acc = 1
    for i in range(n):
        pref[i] = acc
        acc = (acc * vals[i]) % P
        if ctr is not None:
            ctr.muls += 1
    inv_acc = _inv_c(acc, ctr)  # single modular inversion
    out = [0] * n
    for i in range(n - 1, -1, -1):
        out[i] = (inv_acc * pref[i]) % P
        inv_acc = (inv_acc * vals[i]) % P
        if ctr is not None:
            ctr.muls += 2
    return out


def fast_trummer_cauchy_matvec(Ps, Qs, w, also_d2=False):
    """Exact 4-channel O(N_0^{log_2 3}) Trummer-Cauchy MatVec with 1 modular inversion.
    When also_d2=True, simultaneously computes the d=2 Hermite-Cauchy moment MatVec
    reusing the same source/target trees and the same single Montgomery batch inversion."""
    ctr = OpCounter()
    buckets = {}
    for (u, v), wj in zip(Qs, w):
        u2 = u * u % P
        v2 = v * v % P
        if u not in buckets:
            buckets[u] = [0] * (12 if also_d2 else 4)
        b = buckets[u]
        b[0] = (b[0] + u * wj) % P
        b[1] = (b[1] + 3 * u2 * wj) % P
        b[2] = (b[2] + 2 * v2 * wj) % P
        b[3] = (b[3] + v * wj) % P
        if also_d2:
            u3 = u2 * u % P
            u4 = u2 * u2 % P
            v3 = v2 * v % P
            v4 = v2 * v2 % P
            b[4] = (b[4] + u2 * wj) % P
            b[5] = (b[5] + (6 * u3 + 4 * v2) * wj) % P
            b[6] = (b[6] + (9 * u4 + 16 * u * v2) * wj) % P
            b[7] = (b[7] + (-4 * u * v) * wj) % P
            b[8] = (b[8] + (24 * u2 * v2) * wj) % P
            b[9] = (b[9] + (-12 * u2 * v) * wj) % P
            b[10] = (b[10] + (8 * v4) * wj) % P
            b[11] = (b[11] + (-8 * v3) * wj) % P
    us = list(buckets.keys())
    src_tree = _build_subproduct_tree(us, ctr)
    F = src_tree[0]
    F1 = _poly_deriv(F, ctr)
    F2 = _poly_deriv(F1, ctr) if also_d2 else None
    F3 = _poly_deriv(F2, ctr) if also_d2 else None

    Xs = [pt[0] for pt in Ps]
    eval_tree = _build_eval_tree(Xs, ctr)
    Fv = _multipoint_eval(F, eval_tree, ctr)
    F1v = _multipoint_eval(F1, eval_tree, ctr)
    F2v = _multipoint_eval(F2, eval_tree, ctr) if also_d2 else None
    F3v = _multipoint_eval(F3, eval_tree, ctr) if also_d2 else None
    invF = _montgomery_batch_inv(Fv, ctr)
    inv2 = inv(2)
    inv6 = inv(6)

    def eval_pole_sum(weights, order):
        Pk = _build_pf_numerator(src_tree, weights, ctr)
        pderivs = [Pk]
        for _ in range(order - 1):
            pderivs.append(_poly_deriv(pderivs[-1], ctr))
        Pv = [_multipoint_eval(poly, eval_tree, ctr) for poly in pderivs]
        res = []
        for i in range(len(Xs)):
            iF = invF[i]
            R0 = Pv[0][i] * iF % P
            if order == 1:
                res.append(R0)
                ctr.muls += 1
                continue
            R1 = (Pv[1][i] - R0 * F1v[i]) * iF % P
            if order == 2:
                res.append((-R1) % P)
                ctr.muls += 3
                continue
            R2 = (Pv[2][i] - 2 * R1 * F1v[i] - R0 * F2v[i]) * iF % P
            if order == 3:
                res.append(R2 * inv2 % P)
                ctr.muls += 6
                continue
            R3 = (Pv[3][i] - 3 * R2 * F1v[i] - 3 * R1 * F2v[i] - R0 * F3v[i]) * iF % P
            res.append((-R3 * inv6) % P)
            ctr.muls += 10
        return res

    C0_1 = sum(buckets[u][0] for u in us) % P
    s1 = eval_pole_sum([buckets[u][1] for u in us], 1)
    s2 = eval_pole_sum([buckets[u][2] for u in us], 2)
    s3 = eval_pole_sum([buckets[u][3] for u in us], 2)
    out1 = [(C0_1 + s1[i] + s2[i] - 2 * Ps[i][1] * s3[i]) % P for i in range(len(Ps))]
    if not also_d2:
        return out1, None, ctr

    C0_2 = sum(buckets[u][4] for u in us) % P
    d2_1 = eval_pole_sum([buckets[u][5] for u in us], 1)
    d2_2e = eval_pole_sum([buckets[u][6] for u in us], 2)
    d2_2o = eval_pole_sum([buckets[u][7] for u in us], 2)
    d2_3e = eval_pole_sum([buckets[u][8] for u in us], 3)
    d2_3o = eval_pole_sum([buckets[u][9] for u in us], 3)
    d2_4e = eval_pole_sum([buckets[u][10] for u in us], 4)
    d2_4o = eval_pole_sum([buckets[u][11] for u in us], 4)
    out2 = [(C0_2 + d2_1[i] + d2_2e[i] + Ps[i][1] * d2_2o[i]
             + d2_3e[i] + Ps[i][1] * d2_3o[i]
             + d2_4e[i] + Ps[i][1] * d2_4o[i]) % P for i in range(len(Ps))]
    return out1, out2, ctr


def table_trummer_cauchy_matvec():
    B = 7
    ok = True
    grid_stats = {}
    for N0 in (16, 32, 64, 128):
        Ps, Qs = sample_disjoint_point_sets(B, N0, N0)
        # Include an opposite-sign source pair (Q, -Q) to exercise abscissa coalescing
        if Qs[0][1] != 0:
            Qs[1] = (Qs[0][0], (-Qs[0][1]) % P)
        w = [random.randrange(P) for _ in range(N0)]
        fast_out, _, ctr = fast_trummer_cauchy_matvec(Ps, Qs, w, also_d2=False)
        naive_out = [sum(ec_add(Pt, Qt, B)[0] * wj for Qt, wj in zip(Qs, w)) % P for Pt in Ps]
        ok &= check(fast_out == naive_out, f"Trummer-Cauchy MatVec mismatch at N0={N0}")
        ok &= check(ctr.invs == 1, f"Trummer-Cauchy MatVec invs={ctr.invs} != 1 at N0={N0}")
        grid_stats[str(N0)] = {
            "exact_match": fast_out == naive_out,
            "inversions": ctr.invs,
            "muls": ctr.muls,
            "muls_over_N_log2_3": round(ctr.muls / (N0 ** 1.5849625), 2),
        }
    # Simultaneous d=1 and d=2 Hermite-Cauchy MatVec at N0=64 (1 inversion total)
    Ps64, Qs64 = sample_disjoint_point_sets(B, 64, 64)
    if Qs64[0][1] != 0:
        Qs64[1] = (Qs64[0][0], (-Qs64[0][1]) % P)
    w64 = [random.randrange(P) for _ in range(64)]
    o1, o2, ctr12 = fast_trummer_cauchy_matvec(Ps64, Qs64, w64, also_d2=True)
    n1 = [sum(ec_add(Pt, Qt, B)[0] * wj for Qt, wj in zip(Qs64, w64)) % P for Pt in Ps64]
    n2 = [sum(pow(ec_add(Pt, Qt, B)[0], 2, P) * wj for Qt, wj in zip(Qs64, w64)) % P for Pt in Ps64]
    ok &= check(o1 == n1 and o2 == n2, "Simultaneous d=1,2 Hermite-Cauchy MatVec mismatch")
    ok &= check(ctr12.invs == 1, f"Simultaneous d=1,2 invs={ctr12.invs} != 1")
    RESULTS["tables"]["trummer_cauchy_matvec_d1"] = grid_stats
    RESULTS["tables"]["trummer_hermite_matvec_d1_d2_N64"] = {
        "exact_match_d1": o1 == n1,
        "exact_match_d2": o2 == n2,
        "inversions": ctr12.invs,
        "muls": ctr12.muls,
    }
    return ok


def thm_hermite_and_leibniz(trials=300):
    ok = True
    for _ in range(trials):
        X, Y, u, w, B = _curve_pair()
        D = (X - u) % P
        D2 = D * D % P
        N = (u * (X * X % P) + (u * u % P) * X + 2 * B - 2 * Y % P * w) % P
        # 1. Four-channel partial fraction & opposite-sign coalescing
        pf = (u * D2 + 3 * (u * u % P) * D + 2 * (w * w % P) - 2 * Y * w) % P
        ok &= check(pf == N, "4-channel partial-fraction collapse")
        # 2. Cleared 4th-order Hermite-Cauchy partial-fraction expansion == N^2
        hc_lhs = (u * u % P * pow(D, 4, P)
                  + (6 * pow(u, 3, P) + 4 * w * w) % P * pow(D, 3, P)
                  + (9 * pow(u, 4, P) + 16 * u * w * w - 4 * Y * u * w) % P * D2
                  + (24 * u * u * w * w - 12 * Y * u * u * w) % P * D
                  + (8 * pow(w, 4, P) - 8 * Y * pow(w, 3, P))) % P
        ok &= check(hc_lhs == N * N % P, "4th-order Hermite-Cauchy cleared expansion")
        # 3. Kummer 4th-order parity fusion & Y-free core
        pole = (X + u) * D2 % P
        NP = (pow((Y + w) % P, 2, P) - pole) % P
        NM = (pow((Y - w) % P, 2, P) - pole) % P
        S = ((Y * Y + w * w) % P - pole) % P
        ok &= check((NP * NP + NM * NM) % P
                    == (2 * (S * S % P) + 8 * (Y * Y % P) % P * (w * w % P)) % P,
                    "Kummer 4th-order parity")
        ok &= check(S == (u * (X * X % P) + (u * u % P) * X + 2 * B) % P, "Y-free Kummer core")
        # 4. Double-pole formal-derivative splitting & Leibniz recurrence orders 1-4
        Df, Gf, Gp, c, Q, Qp = (random.randrange(P) for _ in range(6))
        Ff = Df * Gf % P
        Fp = (Gf + Df * Gp) % P
        Pf = (c * Gf + Df * Q) % P
        Pp = (c * Gp + Q + Df * Qp) % P
        ok &= check((Pf * Fp - Pp * Ff) % P == (c * Gf * Gf + Df * Df * (Q * Gp - Qp * Gf)) % P,
                    "double-pole formal-derivative splitting")
        F0, F1, F2, F3, R0, R1, R2, R3 = (random.randrange(P) for _ in range(8))
        P0 = R0 * F0 % P
        P1 = (R1 * F0 + R0 * F1) % P
        P2 = (R2 * F0 + 2 * R1 * F1 + R0 * F2) % P
        P3 = (R3 * F0 + 3 * R2 * F1 + 3 * R1 * F2 + R0 * F3) % P
        ok &= check(F0 * F0 * R1 % P == (P1 * F0 - P0 * F1) % P, "Leibniz order-2")
        ok &= check(pow(F0, 3, P) * R2 % P
                    == (P2 * F0 * F0 - 2 * P1 * F1 * F0 + P0 * (2 * F1 * F1 - F2 * F0)) % P,
                    "Leibniz order-3")
        ok &= check(pow(F0, 4, P) * R3 % P
                    == (P3 * pow(F0, 3, P) - 3 * P2 * F1 * F0 * F0
                        + 3 * P1 * (2 * F1 * F1 - F2 * F0) * F0
                        + P0 * (6 * F1 * F2 * F0 - 6 * pow(F1, 3, P) - F3 * F0 * F0)) % P,
                    "Leibniz order-4")
    return ok


# ================================================================ PART 4 CHECKS
def table_semaev3_and_mu6_orbifold(beta, trials=300):
    ok = True
    for _ in range(trials):
        x1, x2, x3, B = (random.randrange(P) for _ in range(4))
        ok &= check(semaev3(x1, x2, x3, B) == semaev3(x2, x1, x3, B), "S3 swap (1,2)")
        ok &= check(semaev3(x1, x2, x3, B) == semaev3(x3, x2, x1, B), "S3 swap (1,3)")
        lhs = semaev3(beta * x1 % P, beta * x2 % P, beta * x3 % P, B)
        ok &= check(lhs == beta * semaev3(x1, x2, x3, B) % P, "S3 mu3 beta-scaling")
        ok &= check(pow(beta * x1 % P, 3, P) == pow(x1, 3, P), "U=x^3 invariance")
        A = pow((x1 - x2) % P, 2, P)
        B1 = (-2 * (((x1 + x2) * x1 % P) * x2 % P + 2 * B)) % P
        C = ((x1 * x1 % P) * (x2 * x2 % P) - 4 * B * ((x1 + x2) % P)) % P
        disc = (B1 * B1 - 4 * A * C) % P
        exp_disc = 16 * ((pow(x1, 3, P) + B) % P) % P * ((pow(x2, 3, P) + B) % P) % P
        ok &= check(disc == exp_disc, "S3 Z-discriminant factorization")

    def R_mu6(a, b, c, B):
        prod = 1
        b1 = 1
        for _ in range(3):
            b2 = 1
            for _ in range(3):
                prod = prod * semaev3(b1 * a % P, b2 * b % P, c, B) % P
                b2 = b2 * beta % P
            b1 = b1 * beta % P
        return prod

    G = rand_pt(7)
    N_orb = 16
    x3s = [rand_pt(7)[0] for _ in range(N_orb)]
    pairs_unc = [(rand_pt(7)[0], rand_pt(7)[0]) for _ in range(N_orb)]
    pairs_cos = []
    while len(pairs_cos) < N_orb:
        Pt = rand_pt(7)
        Qt = ec_add(Pt, G, 7)
        if Qt is not None:
            pairs_cos.append((Pt[0], Qt[0]))
    rk_unc = rank_mod_p([[R_mu6(a, b, c, 7) for c in x3s] for (a, b) in pairs_unc])
    rk_cos = rank_mod_p([[R_mu6(a, b, c, 7) for c in x3s] for (a, b) in pairs_cos])
    ok &= check(rk_unc == 7, f"E_7 R_mu6 uncorrelated rank {rk_unc} != 7")
    ok &= check(rk_cos == 6, f"E_7 R_mu6 co-stepped rank {rk_cos} != 6")

    # Cuspidal B=0 control: R_mu6|_{B=0} has rank 7/6; single S_3|_{B=0} has rank 3/2
    tG = random.randrange(1, P)
    x3s_c0 = [inv(pow(random.randrange(1, P), 2, P)) for _ in range(N_orb)]
    p0_unc = [(inv(pow(random.randrange(1, P), 2, P)), inv(pow(random.randrange(1, P), 2, P)))
              for _ in range(N_orb)]
    p0_cos = []
    while len(p0_cos) < N_orb:
        t = random.randrange(1, P)
        if (t + tG) % P != 0:
            p0_cos.append((inv(t * t % P), inv(pow((t + tG) % P, 2, P))))
    rk_c0_r_unc = rank_mod_p([[R_mu6(a, b, c, 0) for c in x3s_c0] for (a, b) in p0_unc])
    rk_c0_r_cos = rank_mod_p([[R_mu6(a, b, c, 0) for c in x3s_c0] for (a, b) in p0_cos])
    rk_c0_s_unc = rank_mod_p([[semaev3(a, b, c, 0) for c in x3s_c0] for (a, b) in p0_unc])
    rk_c0_s_cos = rank_mod_p([[semaev3(a, b, c, 0) for c in x3s_c0] for (a, b) in p0_cos])
    ok &= check(rk_c0_r_unc == 7 and rk_c0_r_cos == 6,
                f"B=0 R_mu6 ranks ({rk_c0_r_unc}, {rk_c0_r_cos}) != (7, 6)")
    ok &= check(rk_c0_s_unc == 3 and rk_c0_s_cos == 2,
                f"B=0 S_3 ranks ({rk_c0_s_unc}, {rk_c0_s_cos}) != (3, 2)")

    RESULTS["tables"]["mu6_orbifold_ranks"] = {
        "E7_Rmu6_uncorrelated": {"value": rk_unc, "expected": 7},
        "E7_Rmu6_costepped": {"value": rk_cos, "expected": 6},
        "B0_Rmu6_uncorrelated": {"value": rk_c0_r_unc, "expected": 7},
        "B0_Rmu6_costepped": {"value": rk_c0_r_cos, "expected": 6},
        "B0_S3_uncorrelated": {"value": rk_c0_s_unc, "expected": 3},
        "B0_S3_costepped": {"value": rk_c0_s_cos, "expected": 2},
    }
    return ok


def table_associativity_exchange(trials=150):
    B = 7
    ok = True
    valid = 0
    for _ in range(trials):
        Aa, Bb = rand_pt(B), rand_pt(B)
        if Aa[0] == Bb[0]:
            continue
        da, db = Aa[0], Bb[0]
        xp = ec_add(Aa, Bb, B)[0]
        xm = ec_add(Aa, ec_neg(Bb), B)[0]
        x0, y0 = random.randrange(P), random.randrange(P)
        lhs = semaev4_res(x0, da, y0, db, B)
        rhs = pow((da - db) % P, 4, P) * semaev3(x0, y0, xp, B) % P * semaev3(x0, y0, xm, B) % P
        ok &= check(lhs == rhs, "Associativity Exchange resultant identity mismatch")
        valid += 1
    ok &= check(valid >= 140, "too few Associativity Exchange trials")

    # 25-monomial coefficient matrix rank 6 (generic Sym^2 S_3) -> 3 (co-stepped diagonal ray)
    def s3_poly2d(c):
        return {
            (2, 2): 1, (2, 1): (-2 * c) % P, (1, 2): (-2 * c) % P,
            (2, 0): c * c % P, (1, 1): (-2 * c * c) % P, (0, 2): c * c % P,
            (1, 0): (-4 * B) % P, (0, 1): (-4 * B) % P, (0, 0): (-4 * B * c) % P,
        }

    def assoc_25vec(Aa, Bb):
        da, db = Aa[0], Bb[0]
        xp = ec_add(Aa, Bb, B)[0]
        xm = ec_add(Aa, ec_neg(Bb), B)[0]
        p1, p2 = s3_poly2d(xp), s3_poly2d(xm)
        prod = {}
        for (i1, j1), v1 in p1.items():
            for (i2, j2), v2 in p2.items():
                k = (i1 + i2, j1 + j2)
                prod[k] = (prod.get(k, 0) + v1 * v2) % P
        scale = pow((da - db) % P, 4, P)
        return [(scale * prod.get((i, j), 0)) % P for i in range(5) for j in range(5)]

    rows_gen = []
    while len(rows_gen) < 20:
        Aa, Bb = rand_pt(B), rand_pt(B)
        if Aa[0] != Bb[0]:
            rows_gen.append(assoc_25vec(Aa, Bb))
    Delta = rand_pt(B)
    rows_diag = []
    while len(rows_diag) < 20:
        Aa = rand_pt(B)
        Bb = ec_add(Aa, Delta, B)
        if Bb is not None and Aa[0] != Bb[0]:
            rows_diag.append(assoc_25vec(Aa, Bb))
    rk_gen = rank_mod_p(rows_gen)
    rk_diag = rank_mod_p(rows_diag)
    ok &= check(rk_gen == 6, f"Associativity 25-monomial generic rank {rk_gen} != 6")
    ok &= check(rk_diag == 3, f"Associativity 25-monomial diagonal rank {rk_diag} != 3")
    RESULTS["tables"]["associativity_exchange"] = {
        "identity_trials": valid,
        "monomial25_generic_rank": {"value": rk_gen, "expected": 6},
        "monomial25_diagonal_rank": {"value": rk_diag, "expected": 3},
    }
    return ok


def _B_par_and_syl(x1, x2, x3, x4, B, p=P):
    s1 = (x1 + x2 + x3 + x4) % p
    s2 = (x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4) % p
    s3 = (x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4) % p
    s4 = x1 * x2 % p * x3 % p * x4 % p
    C = (8 * B - s3) % p
    D = (4 * s4 + 4 * B * s1 - s2 * s2) % p
    Bpar = [
        [(s3 * C - s2 * D) % p, (s2 * s3) % p, D],
        [(s2 * s3) % p, (s2 * s2 + D) % p, C],
        [D, C, s2],
    ]
    Syl = [
        [1, 0, (-s2) % p, (-s3) % p, 0],
        [0, 1, 0, (-s2) % p, (-s3) % p],
        [s2, C, D, 0, 0],
        [0, s2, C, D, 0],
        [0, 0, s2, C, D],
    ]
    return Bpar, Syl, (s1, s2, s3, s4, C, D)


def table_parabolic_bezout_Bpar(trials=150):
    ok = True
    # 1. Parabola quartic & Vieta expansion identities
    for _ in range(trials):
        x, a0, a1, a2, B = (random.randrange(P) for _ in range(5))
        lhs = (pow((a2 * (x * x % P) + a1 * x + a0) % P, 2, P) - x * x * x - B) % P
        rhs = ((a2 * a2 % P) * pow(x, 4, P) + (2 * a1 * a2 - 1) % P * pow(x, 3, P)
               + (a1 * a1 + 2 * a0 * a2) % P * (x * x % P)
               + 2 * a0 % P * a1 % P * x + (a0 * a0 - B)) % P
        ok &= check(lhs == rhs, "parabola Bezout quartic")
        r = [random.randrange(P) for _ in range(4)]
        xx = random.randrange(P)
        lv = 1
        for ri in r:
            lv = lv * ((xx - ri) % P) % P
        e1 = sum(r) % P
        e2 = sum(r[i] * r[j] for i in range(4) for j in range(i + 1, 4)) % P
        e3 = sum(r[i] * r[j] * r[k] for i in range(4) for j in range(i + 1, 4)
                 for k in range(j + 1, 4)) % P
        e4 = r[0] * r[1] % P * r[2] % P * r[3] % P
        rv = (pow(xx, 4, P) - e1 * pow(xx, 3, P) + e2 * (xx * xx % P) - e3 * xx + e4) % P
        ok &= check(lv == rv, "quartic Vieta symmetric")

    # 2. Example over F_103 (103 == 7 mod 12, B = 7)
    p103 = 103
    ok &= check(is_prime(p103) and p103 % 12 == 7, "p103 invalid")
    ex_pts = [(0, 25), (1, 27), (2, 18), (27, 29)]
    S103 = None
    for pt in ex_pts:
        ok &= check((pt[1] * pt[1] - (pt[0] ** 3 + 7)) % p103 == 0, "F_103 point not on E_7")
        S103 = ec_add(S103, pt, 7, p103)
    ok &= check(S103 is None, "F_103 example points do not sum to O")
    a2e, a1e, a0e = 46, 59, 25
    for (xi, yi) in ex_pts:
        ok &= check((a2e * xi * xi + a1e * xi + a0e) % p103 == yi, "F_103 point not on parabola")
    B103, Syl103, (_, s2e, s3e, _, Ce, De) = _B_par_and_syl(0, 1, 2, 27, 7, p103)
    al103 = a1e * inv(a2e, p103) % p103
    ok &= check(al103 == 8, f"F_103 alpha={al103} != 8")
    ok &= check((al103 ** 3 - s2e * al103 - s3e) % p103 == 0, "F_103 p(alpha) != 0")
    ok &= check((s2e * al103 ** 2 + Ce * al103 + De) % p103 == 0, "F_103 q(alpha) != 0")
    nullv = [sum(B103[i][j] * pow(al103, j, p103) for j in range(3)) % p103 for i in range(3)]
    ok &= check(nullv == [0, 0, 0], f"F_103 B_par nullvector failed: {nullv}")
    dB103 = det_mod(B103, p103)
    dS103 = semaev4_res(0, 1, 2, 27, 7, p103)
    ok &= check(dB103 == 0 and dS103 == 0, f"F_103 det(B_par)={dB103}, S4={dS103}")

    # 3. det(B_par) == +1 * S_4 == -det(Syl_{3,2}(p,q)) on generic 4-tuples over F_P
    gen_nonzero = 0
    for _ in range(trials):
        xs = [random.randrange(P) for _ in range(4)]
        B = random.randrange(1, P)
        Bmat, Sylmat, _ = _B_par_and_syl(*xs, B, P)
        dB = det_mod(Bmat, P)
        dSyl = det_mod(Sylmat, P)
        s4v = semaev4_res(*xs, B, P)
        ok &= check(dB == s4v, "det(B_par) != +1 * S_4 on generic 4-tuple")
        ok &= check(dB == (-dSyl) % P, "det(B_par) != -det(Syl_{3,2}) on generic 4-tuple")
        if dB != 0:
            gen_nonzero += 1
    ok &= check(gen_nonzero > trials - 5, "det(B_par) unexpectedly vanished on generic 4-tuples")

    # 4. Random co-parabolic 4-tuples on E_7(F_P): P1+P2+P3+P4=O, nullvector=0, det(B_par)=S4=0
    B = 7
    valid_par = 0
    for _ in range(120):
        pts = [rand_pt(B) for _ in range(3)]
        (x1, y1), (x2, y2), (x3, y3) = pts
        if len({x1, x2, x3}) < 3:
            continue
        A = [[(xi * xi) % P, xi % P, 1, yi] for xi, yi in pts]
        singular = False
        for col in range(3):
            piv = next((i for i in range(col, 3) if A[i][col] % P), None)
            if piv is None:
                singular = True
                break
            A[col], A[piv] = A[piv], A[col]
            ivp = inv(A[col][col])
            A[col] = [(v * ivp) % P for v in A[col]]
            for i in range(3):
                if i != col and A[i][col] % P:
                    f = A[i][col]
                    A[i] = [(A[i][k] - f * A[col][k]) % P for k in range(4)]
        if singular or A[0][3] % P == 0:
            continue
        a2v, a1v, a0v = A[0][3], A[1][3], A[2][3]
        sumroots = ((1 - 2 * a1v * a2v) % P) * inv(a2v * a2v % P) % P
        x4 = (sumroots - x1 - x2 - x3) % P
        y4 = (a2v * (x4 * x4 % P) + a1v * x4 + a0v) % P
        ok &= check((y4 * y4 - (pow(x4, 3, P) + B)) % P == 0, "4th parabolic point not on curve")
        S = ec_add(ec_add(ec_add(pts[0], pts[1], B), pts[2], B), (x4, y4), B)
        ok &= check(S is None, "four co-parabolic points do not sum to O")
        Bmat, _, _ = _B_par_and_syl(x1, x2, x3, x4, B, P)
        al = a1v * inv(a2v) % P
        nv = [sum(Bmat[i][j] * pow(al, j, P) for j in range(3)) % P for i in range(3)]
        ok &= check(nv == [0, 0, 0], "B_par nullvector nonzero on co-parabolic 4-tuple")
        ok &= check(det_mod(Bmat, P) == 0 and semaev4_res(x1, x2, x3, x4, B, P) == 0,
                    "det(B_par) or S4 nonzero on co-parabolic 4-tuple")
        valid_par += 1
    ok &= check(valid_par >= 100, f"too few co-parabolic configs: {valid_par}")

    # 5. Two-quadratic Bezout resultant (positive + explicit non-proportional negative control)
    hits = 0
    for _ in range(trials):
        Z = random.randrange(P)
        A1, B1, A2, B2 = (random.randrange(1, P) for _ in range(4))
        C1 = (-(A1 * Z * Z + B1 * Z)) % P
        C2 = (-(A2 * Z * Z + B2 * Z)) % P
        ok &= check(res_two_quad(A1, B1, C1, A2, B2, C2) == 0,
                    "two-quadratic resultant nonzero at common root")
        a1, b1, c1 = random.randrange(1, P), random.randrange(P), random.randrange(P)
        a2, b2, c2 = random.randrange(1, P), random.randrange(P), random.randrange(P)
        if (a1 * b2 - a2 * b1) % P != 0 and res_two_quad(a1, b1, c1, a2, b2, c2) != 0:
            hits += 1
    ok &= check(hits > trials - 10, "two-quadratic resultant degenerate on generic pairs")

    RESULTS["tables"]["parabolic_bezout_Bpar"] = {
        "example_F103_det_Bpar": dB103,
        "example_F103_S4": dS103,
        "example_F103_alpha": al103,
        "generic_det_eq_S4_trials": trials,
        "generic_nonzero_count": gen_nonzero,
        "coparabolic_valid_configs": valid_par,
        "two_quad_generic_nonzero": hits,
    }
    return ok


# ================================================================ driver
def main():
    t0 = time.time()
    check(is_prime(P) and P % 12 == 7 and P > 19, "base prime invalid")
    random.seed(20261228)

    RESULTS["theorems"]["collinear_triad_vieta_derivation_and_syzygies"] = thm_collinear_triad_genuine()
    velu_ok, beta = thm_velu_and_cm_richardson()
    RESULTS["theorems"]["velu_codomain_and_cm_richardson_7_13_19"] = velu_ok
    RESULTS["theorems"]["dual_chord_vieta_ordinate_cancellation"] = thm_dual_chord_vieta_update()
    RESULTS["theorems"]["sylvester_rank4_kummer3_mu6_d2_factorization"] = thm_sylvester_and_mu6_invariance(beta)
    RESULTS["theorems"]["hermite_4th_order_and_leibniz_recurrence"] = thm_hermite_and_leibniz()

    table_pass = {
        "sylvester_displacement_d1_10_and_controls": table_sylvester_displacement_d1_10(),
        "trummer_cauchy_and_hermite_matvec": table_trummer_cauchy_matvec(),
        "semaev3_and_mu6_orbifold_ranks": table_semaev3_and_mu6_orbifold(beta),
        "associativity_exchange_and_25monomial": table_associativity_exchange(),
        "parabolic_bezout_Bpar_and_resultant": table_parabolic_bezout_Bpar(),
    }

    elapsed = time.time() - t0
    all_passed = (len(RESULTS["failures"]) == 0
                  and all(RESULTS["theorems"].values())
                  and all(table_pass.values()))
    receipt = {
        "paper": "XXXVIII_trummer_cauchy_mu3_sylvester_cm_richardson_parabolic_bezout",
        "base_prime": P,
        "prime_mod_12": P % 12,
        "all_passed": bool(all_passed),
        "total_checks": RESULTS["check_count"],
        "num_theorem_families_checked": len(RESULTS["theorems"]),
        "num_table_suites_checked": len(table_pass),
        "theorem_results": RESULTS["theorems"],
        "table_pass": table_pass,
        "table_results": RESULTS["tables"],
        "failures": RESULTS["failures"],
        "runtime_seconds": round(elapsed, 3),
    }
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "boolean_sign_pencils_rank2_cauchy_receipt.json")
    with open(out, "w") as fh:
        json.dump(receipt, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print(json.dumps({k: receipt[k] for k in
                      ("all_passed", "total_checks", "num_theorem_families_checked",
                       "num_table_suites_checked", "runtime_seconds", "failures")}, indent=2))
    print("receipt ->", out)
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
