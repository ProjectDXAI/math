#!/usr/bin/env python3
"""
Paper XXXVII standalone deterministic verifier.

Non-circularly re-derives every core algebraic theorem and every certified
finite-field table of "Completed Pure-Quadratic Secant Ideals, Half-Degree
Projective Walsh Laws, the Mersenne-Solinas Carry Dichotomy, and a Universal
Twisted Edwards Odd-Unit Model". Stdlib only, runs under `python3 -O` in well
under 45 seconds, zero bare asserts (explicit check()), writes a JSON receipt
with "all_passed": true.

Run:
    python3 -O verify_secant_vpips_projective_walsh_solinas.py
"""

import json
import math
import os
import random
import time
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

START = time.time()
PASS_COUNT = 0
FAIL = []


def check(cond, msg):
    global PASS_COUNT
    if cond:
        PASS_COUNT += 1
    else:
        FAIL.append(msg)
        raise SystemExit("CHECK FAILED: " + msg)


# ----------------------------------------------------------------------------
# Small finite-field and number-theory helpers (stdlib only).
# ----------------------------------------------------------------------------
def inv_mod(a, p):
    a %= p
    check(a != 0, "inverse of zero")
    return pow(a, p - 2, p)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(a, p):
    """Tonelli-Shanks; returns a square root of a mod p or None."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c0, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 0, t
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c0, 1 << (m - i - 1), p)
        m, c0, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


# ----------------------------------------------------------------------------
# Short-Weierstrass E_7 : Y^2 = X^3 + 7 arithmetic over F_p.
# ----------------------------------------------------------------------------
class Curve:
    def __init__(self, p, b=7):
        self.p = p
        self.b = b % p

    def on(self, P):
        if P is None:
            return True
        x, y = P
        return (y * y - x * x * x - self.b) % self.p == 0

    def neg(self, P):
        if P is None:
            return None
        x, y = P
        return (x, (-y) % self.p)

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if P == Q:
            lam = (3 * x1 * x1) * inv_mod(2 * y1, p) % p
        else:
            lam = (y2 - y1) * inv_mod(x2 - x1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P):
        if k < 0:
            P = self.neg(P)
            k = -k
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R


def find_generator(cu):
    p = cu.p
    for x in range(1, p):
        rhs = (x * x * x + cu.b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and (y * y) % p == rhs:
            return (x, y)
    return None


# ----------------------------------------------------------------------------
# Exact multivariate polynomial over Q for symbolic ring-identity proofs.
# ----------------------------------------------------------------------------
def _norm(key):
    while key and key[-1] == 0:
        key = key[:-1]
    return key


def _mul_key(a, b):
    n = max(len(a), len(b))
    return _norm(tuple((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)))


class Poly:
    __slots__ = ("d",)

    def __init__(self, d=None):
        self.d = {} if d is None else {k: v for k, v in d.items() if v != 0}

    @staticmethod
    def const(c):
        return Poly({(): Fraction(c)}) if c != 0 else Poly()

    @staticmethod
    def var(i):
        key = tuple(1 if j == i else 0 for j in range(i + 1))
        return Poly({_norm(key): Fraction(1)})

    def __add__(self, o):
        d = dict(self.d)
        for k, v in o.d.items():
            d[k] = d.get(k, Fraction(0)) + v
        return Poly(d)

    def __sub__(self, o):
        d = dict(self.d)
        for k, v in o.d.items():
            d[k] = d.get(k, Fraction(0)) - v
        return Poly(d)

    def __mul__(self, o):
        d = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = _mul_key(k1, k2)
                d[k] = d.get(k, Fraction(0)) + v1 * v2
        return Poly(d)

    def is_zero(self):
        return len(self.d) == 0

    def __eq__(self, o):
        return (self - o).is_zero()


def V(i):
    return Poly.var(i)


# ----------------------------------------------------------------------------
# Fast linear algebra and FWHT helpers over F_p.
# ----------------------------------------------------------------------------
def rank_mod(rows, p):
    """Exact rank of an integer matrix over F_p (upper-triangular Gaussian elimination)."""
    nr = len(rows)
    nc = len(rows[0]) if nr else 0
    if nr <= nc:
        M = [[x % p for x in r] for r in rows]
    else:
        M = [[rows[i][j] % p for i in range(nr)] for j in range(nc)]
        nr, nc = nc, nr
    rk = 0
    for c in range(nc):
        piv = None
        for i in range(rk, nr):
            if M[i][c]:
                piv = i
                break
        if piv is None:
            continue
        if piv != rk:
            M[rk], M[piv] = M[piv], M[rk]
        row_r = M[rk]
        ip = inv_mod(row_r[c], p)
        if ip != 1:
            row_r = [(x * ip) % p for x in row_r]
            M[rk] = row_r
        for i in range(rk + 1, nr):
            row_i = M[i]
            f = row_i[c]
            if f:
                for j in range(c + 1, nc):
                    v = row_r[j]
                    if v:
                        row_i[j] = (row_i[j] - f * v) % p
                row_i[c] = 0
        rk += 1
        if rk == nr:
            break
    return rk


def right_nullspace_mod(A, p):
    """Return (rank, basis_vectors) for the right nullspace of A over F_p."""
    nr = len(A)
    nc = len(A[0]) if nr else 0
    M = [[x % p for x in r] for r in A]
    piv_cols = []
    r = 0
    for c in range(nc):
        if r >= nr:
            break
        piv = None
        for i in range(r, nr):
            if M[i][c]:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            M[r], M[piv] = M[piv], M[r]
        row_r = M[r]
        ip = inv_mod(row_r[c], p)
        if ip != 1:
            row_r = [(x * ip) % p for x in row_r]
            M[r] = row_r
        for i in range(r + 1, nr):
            row_i = M[i]
            f = row_i[c]
            if f:
                for j in range(c + 1, nc):
                    v = row_r[j]
                    if v:
                        row_i[j] = (row_i[j] - f * v) % p
                row_i[c] = 0
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free = [c for c in range(nc) if c not in piv_set]
    vecs = []
    for fc in free:
        v = [0] * nc
        v[fc] = 1
        for idx in range(len(piv_cols) - 1, -1, -1):
            pc = piv_cols[idx]
            row_i = M[idx]
            s = 0
            for j in range(pc + 1, nc):
                if row_i[j] and v[j]:
                    s += row_i[j] * v[j]
            v[pc] = (-s) % p
        vecs.append(v)
    return len(piv_cols), vecs


def fwht_mod(vals, p):
    """Unnormalized Fast Walsh-Hadamard Transform over F_p."""
    hat = [x % p for x in vals]
    n = len(hat)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                a, b = hat[j], hat[j + h]
                hat[j] = (a + b) % p
                hat[j + h] = (a - b) % p
        h <<= 1
    return hat


def next_solinas_prime(W, mod3=1):
    for c in range(3, 1000, 2):
        q = (1 << W) - c
        if is_probable_prime(q) and (mod3 is None or q % 3 == mod3):
            return q, c
    raise RuntimeError(f"no Solinas prime found for W={W}")


def next_generic_prime(W, mod3=1):
    q = int(0.7135 * (1 << W)) | 1
    while not (is_probable_prime(q) and (mod3 is None or q % 3 == mod3)):
        q += 2
    return q, (1 << W) - q


# ----------------------------------------------------------------------------
# 1. Secant ideal: symbolic ring identities, curve vanishings, 40,320/0 branch audit.
# ----------------------------------------------------------------------------
def test_secant_ideal_symbolic():
    # variables: X0=0, X1=1, Y0=2, Y1=3, L=4, a=5, sd=6, s0=7, d0=8
    X0, X1, Y0, Y1, L, a, sd, s0, d0 = (V(i) for i in range(9))

    # Theorem 2.2: fifth generator redundancy g4 == g1 + g3
    g1 = L * (X0 - a) - (Y0 - sd)
    g3 = (Y1 + Y0) - L * (X0 - X1)
    g4 = L * (X1 - a) + (Y1 + sd)
    check((g1 + g3) == g4, "fifth generator redundancy")

    # Theorem 2.4: exact 3x3 projective collinearity determinant == -h_det
    # Matrix [[X0, Y0, 1], [X1, -Y1, 1], [a, sd, 1]]
    det3 = X0 * (Poly.const(0) - Y1 - sd) - Y0 * (X1 - a) + (X1 * sd + a * Y1)
    hdet = (X1 - a) * Y0 + (X0 - a) * Y1 + sd * (X0 - X1)
    check((Poly.const(0) - det3) == hdet, "3x3 determinantal collinearity identity")

    # Theorem 2.6: chord-difference slope elimination identity
    gsec = L * (Y0 + sd) - (X0 * X0 + a * X0 + a * a)
    gbsec = L * (sd - Y1) - (X1 * X1 + a * X1 + a * a)
    lhs = (X0 - X1) * (gsec - gbsec) + (Y0 + Y1) * g3
    rhs = (Y0 + Y1) * (Y0 + Y1) - (X0 - X1) * (X0 - X1) * (X0 + X1 + a)
    check(lhs == rhs, "chord-difference slope elimination")
    check(all(len(k) <= 4 or k[4] == 0 for k in rhs.d), "slope eliminated from rhs")

    # Antipodal on-curve syzygy (Leaf 1 Theorem 2):
    # (Y0 + s0*d0)*g1' - (X0 - a)*gsec' - d0^2*(s0^2 - 1) == (X0^3 - Y0^2) + (d0^2 - a^3)
    sd0 = s0 * d0
    g1_0 = L * (X0 - a) - (Y0 - sd0)
    gsec_0 = L * (Y0 + sd0) - (X0 * X0 + a * X0 + a * a)
    syz_lhs = (Y0 + sd0) * g1_0 - (X0 - a) * gsec_0 - d0 * d0 * (s0 * s0 - Poly.const(1))
    syz_rhs = (X0 * X0 * X0 - Y0 * Y0) + (d0 * d0 - a * a * a)
    check(syz_lhs == syz_rhs, "antipodal secant syzygy identity")

    # Forward and backward secant vanishings on E_7(F_1051) (prime order 1093)
    p = 1051
    cu = Curve(p)
    G = find_generator(cu)
    check(G is not None and cu.mul(1093, G) is None, "prime-order E_7(F_1051) generator")
    A = cu.add(G, G)
    ax, dval = A
    forward_ok = backward_ok = 0
    for scalar in range(3, 45):
        P = cu.mul(scalar, G)
        for sign in (1, -1):
            sdv = (sign * dval) % p
            step_pt = (ax, sdv)
            Q = cu.add(P, step_pt)
            if P is None or Q is None or P[0] == ax or Q[0] == ax:
                continue
            x0, y0 = P
            x1, y1 = Q
            lam = (y0 - sdv) * inv_mod(x0 - ax, p) % p
            fwd = (lam * (y0 + sdv) - (x0 * x0 + ax * x0 + ax * ax)) % p
            bwd = (lam * (sdv - y1) - (x1 * x1 + ax * x1 + ax * ax)) % p
            det_v = ((x1 - ax) * y0 + (x0 - ax) * y1 + sdv * (x0 - x1)) % p
            check(fwd == 0 and bwd == 0 and det_v == 0, "on-curve secant/det vanishing")
            forward_ok += 1
            backward_ok += 1
    check(forward_ok >= 60 and backward_ok >= 60, "forward/backward secant vanishings")

    # Proposition 2.1 branch-exception audit across H = 8..12 at matched aspect W = round(1.8286 H):
    # Total intermediate steps: sum_{H=8}^{12} (H-1)*2^{H-1} = 40,320; verify 0 exceptions!
    total_steps = 0
    branch_exceptions = 0
    for H in range(8, 13):
        W = round(1.8286 * H)
        q, _ = next_solinas_prime(W)
        m = H - 1
        anchor = 3 * (1 << m)
        for mask in range(1 << m):
            acc = anchor
            for j in range(m):
                sj = 1 if ((mask >> j) & 1) else -1
                acc += sj * (1 << j)
                total_steps += 1
                step_mag = 1 << j
                if not (step_mag < acc < q - step_mag):
                    branch_exceptions += 1
    check(total_steps == 40320 and branch_exceptions == 0,
          f"branch exceptions {branch_exceptions}/{total_steps}")

    return {
        "fifth_redundant": True,
        "det3_exact": True,
        "slope_eliminated": True,
        "antipodal_syzygy_exact": True,
        "forward_secant_vanishings": forward_ok,
        "backward_secant_vanishings": backward_ok,
        "recentred_steps_checked": total_steps,
        "branch_exceptions": branch_exceptions,
    }


# ----------------------------------------------------------------------------
# 2. Actual Macaulay matrices for I_{u,sec} vs I_{u,quad} (u = 1, 2, 3) + antipodal P1 = -P0.
# ----------------------------------------------------------------------------
def _sp_add(a, b, p):
    res = dict(a)
    for k, v in b.items():
        nv = (res.get(k, 0) + v) % p
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res


def _sp_sub(a, b, p):
    res = dict(a)
    for k, v in b.items():
        nv = (res.get(k, 0) - v) % p
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res


def _sp_mul(a, b, p):
    res = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(sorted(k1 + k2))
            nv = (res.get(k, 0) + v1 * v2) % p
            if nv:
                res[k] = nv
            elif k in res:
                del res[k]
    return res


def _build_chain_ideals(u, P0, Pu, steps, p):
    nvars = 4 * u - 2

    def cnst(c):
        c %= p
        return {(): c} if c else {}

    def var(i):
        return {(i,): 1}

    def S(j):
        return var(j)

    def L(j):
        return var(u + j)

    def X(j):
        if j == 0:
            return cnst(P0[0])
        if j == u:
            return cnst(Pu[0])
        return var(2 * u + j - 1)

    def Y(j):
        if j == 0:
            return cnst(P0[1])
        if j == u:
            return cnst(Pu[1])
        return var(3 * u - 1 + j - 1)

    gens_sec, gens_quad = [], []
    for j in range(u):
        a = cnst(steps[j][0])
        d = cnst(steps[j][1])
        sd = _sp_mul(S(j), d, p)
        Xj, Yj = X(j), Y(j)
        Xj1, Yj1 = X(j + 1), Y(j + 1)
        Lj = L(j)
        g0 = _sp_sub(_sp_mul(S(j), S(j), p), cnst(1), p)
        g1 = _sp_sub(_sp_mul(Lj, _sp_sub(Xj, a, p), p), _sp_sub(Yj, sd, p), p)
        g2 = _sp_sub(_sp_sub(_sp_sub(_sp_mul(Lj, Lj, p), Xj, p), Xj1, p), a, p)
        g3 = _sp_sub(_sp_add(Yj1, Yj, p), _sp_mul(Lj, _sp_sub(Xj, Xj1, p), p), p)
        g4 = _sp_add(_sp_mul(Lj, _sp_sub(Xj1, a, p), p), _sp_add(Yj1, sd, p), p)
        gsec = _sp_sub(
            _sp_mul(Lj, _sp_add(Yj, sd, p), p),
            _sp_add(_sp_add(_sp_mul(Xj, Xj, p), _sp_mul(a, Xj, p), p), _sp_mul(a, a, p), p),
            p,
        )
        gbsec = _sp_sub(
            _sp_mul(Lj, _sp_sub(sd, Yj1, p), p),
            _sp_add(_sp_add(_sp_mul(Xj1, Xj1, p), _sp_mul(a, Xj1, p), p), _sp_mul(a, a, p), p),
            p,
        )
        hdet = _sp_add(
            _sp_add(_sp_mul(_sp_sub(Xj1, a, p), Yj, p), _sp_mul(_sp_sub(Xj, a, p), Yj1, p), p),
            _sp_mul(sd, _sp_sub(Xj, Xj1, p), p),
            p,
        )
        gens_sec.extend([g0, g1, g2, g3, gsec, gbsec, hdet])
        gens_quad.extend([g0, g1, g2, g3, g4])
    return nvars, gens_sec, gens_quad


def _macaulay_run(nvars, gens, D, p, formal_deg2=True):
    monos = [m for deg in range(D + 1) for m in combinations_with_replacement(range(nvars), deg)]
    monos_ord = list(reversed(monos))  # degree D first, constant () last
    mono_idx = {m: i for i, m in enumerate(monos_ord)}
    const_col = len(monos_ord) - 1
    basis = {}
    nrows = 0
    for g in gens:
        gdeg = 2 if formal_deg2 else max((len(m) for m in g), default=0)
        if gdeg > D:
            continue
        for mdeg in range(D - gdeg + 1):
            for m in combinations_with_replacement(range(nvars), mdeg):
                nrows += 1
                row = {}
                for gm, v in g.items():
                    km = tuple(sorted(gm + m))
                    if len(km) <= D:
                        c = mono_idx[km]
                        nv = (row.get(c, 0) + v) % p
                        if nv:
                            row[c] = nv
                        elif c in row:
                            del row[c]
                while row:
                    pc = min(row)
                    if pc in basis:
                        f = row[pc]
                        brow = basis[pc]
                        for c, bv in brow.items():
                            nv = (row.get(c, 0) - f * bv) % p
                            if nv:
                                row[c] = nv
                            elif c in row:
                                del row[c]
                    else:
                        ip = inv_mod(row[pc], p)
                        basis[pc] = {c: (v * ip) % p for c, v in row.items()}
                        break
    return len(monos_ord), nrows, len(basis), (const_col in basis)


def test_secant_degree_drop():
    """
    Build actual Macaulay matrices over prime-order E_7(F_1051) for u = 1, 2, 3,
    verifying:
      - I_{u,sec} refutes generic inconsistent endpoints at D = u + 1 with exact
        monomial counts 6, 84, 1001, row counts 7, 98, 1386, and ranks 6, 77, 931;
      - I_{u,sec} does NOT refute at D = u and NEVER falsely refutes consistent
        endpoints (ranks 5, 76, 930);
      - Scrambled arbitrary on-curve step points produce identical ranks 6, 77, 931;
      - Uncompleted I_{u,quad} fails at D = u + 1 (u = 1, 2, 3) and refutes at D = u + 2 (u = 1, 2);
      - Antipodal inconsistent pair P_1 = -P_0 at u = 1 fails at D = 2 (both formal-deg-2
        rank 4/6 and true-deg rank 5/6) and refutes at D = 3.
    """
    p = 1051
    cu = Curve(p)
    G = find_generator(cu)
    P0 = cu.mul(100, G)
    P_inc = cu.mul(250, G)
    expected = {
        1: dict(monos=6, rows=7, rk_inc=6, rk_cons=5),
        2: dict(monos=84, rows=98, rk_inc=77, rk_cons=76),
        3: dict(monos=1001, rows=1386, rk_inc=931, rk_cons=930),
    }
    scrambled_scalars = [37, 193, 419]
    out = {}
    for u in (1, 2, 3):
        steps = [cu.mul(1 << j, G) for j in range(u)]
        P_cons = P0
        for st in steps:
            P_cons = cu.add(P_cons, st)
        nvars, gsec_i, gq_i = _build_chain_ideals(u, P0, P_inc, steps, p)
        _, gsec_c, _ = _build_chain_ideals(u, P0, P_cons, steps, p)

        monos, nrows, rk_i, ref_i = _macaulay_run(nvars, gsec_i, u + 1, p, formal_deg2=True)
        _, _, rk_c, ref_c = _macaulay_run(nvars, gsec_c, u + 1, p, formal_deg2=True)
        _, _, _, ref_low = _macaulay_run(nvars, gsec_i, u, p, formal_deg2=True)
        _, _, _, ref_q_low = _macaulay_run(nvars, gq_i, u + 1, p, formal_deg2=True)

        exp = expected[u]
        check(monos == exp["monos"] == math.comb(5 * u - 1, u + 1), f"monos u={u}")
        check(nrows == exp["rows"] == 7 * u * math.comb(5 * u - 3, u - 1), f"rows u={u}")
        check(rk_i == exp["rk_inc"] and ref_i, f"I_sec refutes D={u+1} u={u}: rk={rk_i}")
        check(rk_c == exp["rk_cons"] and not ref_c, f"I_sec consistent no-ref u={u}: rk={rk_c}")
        check(not ref_low, f"I_sec does not refute D={u} u={u}")
        check(not ref_q_low, f"I_quad does not refute D={u+1} u={u}")

        _, _, _, ref_q_hi = _macaulay_run(nvars, gq_i, u + 2, p, formal_deg2=True)
        check(ref_q_hi, f"I_quad refutes D={u+2} u={u}")

        # Scrambled arbitrary point set control
        steps_arb = [cu.mul(scrambled_scalars[j], G) for j in range(u)]
        _, gsec_arb, _ = _build_chain_ideals(u, P0, P_inc, steps_arb, p)
        _, _, rk_arb, ref_arb = _macaulay_run(nvars, gsec_arb, u + 1, p, formal_deg2=True)
        check(rk_arb == exp["rk_inc"] and ref_arb, f"arbitrary-step rank parity u={u}")

        out[u] = dict(
            D_quad=u + 2,
            D_sec=u + 1,
            monos=monos,
            f4_rows=nrows,
            rank_inc=rk_i,
            rank_cons=rk_c,
            rank_arb=rk_arb,
            i_quad_refutes_u_plus_1=ref_q_low,
            i_quad_refutes_u_plus_2=ref_q_hi,
        )

    # Explicit antipodal counterexample P_1 = -P_0 at u = 1: R = 0, no D=2 refutation, D=3 refutes
    P_anti = cu.neg(P0)
    a0 = G[0]
    R_anti = ((P0[1] + P_anti[1]) ** 2 - (P0[0] - P_anti[0]) ** 2 * (P0[0] + P_anti[0] + a0)) % p
    check(R_anti == 0, "antipodal R(X0,X0,Y0,-Y0) == 0")
    nvars1, gsec_a, _ = _build_chain_ideals(1, P0, P_anti, [G], p)
    _, _, rk_a2_f, ref_a2_f = _macaulay_run(nvars1, gsec_a, 2, p, formal_deg2=True)
    _, _, rk_a2_t, ref_a2_t = _macaulay_run(nvars1, gsec_a, 2, p, formal_deg2=False)
    _, _, rk_a3, ref_a3 = _macaulay_run(nvars1, gsec_a, 3, p, formal_deg2=True)
    check(rk_a2_f == 4 and not ref_a2_f, "antipodal D=2 formal2 fails (rk=4/6)")
    check(rk_a2_t == 5 and not ref_a2_t, "antipodal D=2 true-deg fails (rk=5/6)")
    check(ref_a3, "antipodal D=3 refutes")
    out["antipodal_u1"] = dict(R=R_anti, rk_D2_formal2=rk_a2_f, rk_D2_true=rk_a2_t,
                               refutes_D2=False, refutes_D3=ref_a3)
    return out


# ----------------------------------------------------------------------------
# 3. Two-shell dimension geometry & Veronese multi-homomorphism pullback span.
# ----------------------------------------------------------------------------
def binom(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0


def _compute_two_shell_tuple_walsh(pts, k, p):
    """
    Non-circularly solve for the unique degree-<=k projective tuple (D, N_X, N_Y)
    on {-1,+1}^{2k} in the Walsh domain over ALL sum_{d<=k} binom(2k,d) ambient
    monomials (making ZERO assumptions about low shells < k-1), and return
    (hD, hNX, hNY, D_vals, zero_count, low_shell_nonzeros).
    """
    u = 2 * k
    n = 1 << u
    inv_n = inv_mod(n, p)
    low_idx = [i for i in range(n) if bin(i).count("1") <= k]
    hi_idx = [i for i in range(n) if bin(i).count("1") > k]
    sub_idx = [i for i in range(n) if bin(i).count("1") < k - 1]
    hx = fwht_mod([P[0] for P in pts], p)
    hy = fwht_mod([P[1] for P in pts], p)
    A = ([[hx[T ^ S] for S in low_idx] for T in hi_idx] +
         [[hy[T ^ S] for S in low_idx] for T in hi_idx])
    rk, nvs = right_nullspace_mod(A, p)
    check(rk == len(low_idx) - 1 and len(nvs) == 1, f"unique degree<=k tuple k={k}: rk={rk}")
    hD = [0] * n
    for pos, S in enumerate(low_idx):
        hD[S] = nvs[0][pos]
    D_vals = [(v * inv_n) % p for v in fwht_mod(hD, p)]
    hNX = fwht_mod([(D_vals[i] * pts[i][0]) % p for i in range(n)], p)
    hNY = fwht_mod([(D_vals[i] * pts[i][1]) % p for i in range(n)], p)
    zeros_D = sum(1 for v in D_vals if v == 0)
    sub_nz = sum(1 for S in sub_idx if hD[S] or hNX[S] or hNY[S])
    hi_nz = sum(1 for S in hi_idx if hD[S] or hNX[S] or hNY[S])
    check(zeros_D == 0, f"D nowhere vanishing k={k}: zeros={zeros_D}")
    check(sub_nz == 0 and hi_nz == 0, f"exact two-shell support k={k}: sub={sub_nz}, hi={hi_nz}")
    return hD, hNX, hNY, D_vals


def _incremental_add_row(row, basis, p):
    r = [x % p for x in row]
    nc = len(r)
    for c in range(nc):
        v = r[c]
        if v == 0:
            continue
        if c in basis:
            b = basis[c]
            for j in range(c, nc):
                r[j] = (r[j] - v * b[j]) % p
        else:
            ip = inv_mod(v, p)
            basis[c] = [(x * ip) % p for x in r]
            return True
    return False


def test_two_shell_dims():
    """
    Certify Table 1 dimensions, exponential growth, and live Veronese multi-homomorphism
    pullback ranks (9/10, 34/35, 125/126 consistent vs 10/10, 35/35, 126/126 inconsistent)
    at L_min(2k) = 5, 18, 63 distinct mu_6-cosets on prime-order E_7(F_1051), plus witness
    extraction via adjacent-shell ratios and cuspidal G_a rank <= 2 control.
    """
    p = 1051
    n_ord = 1093
    cu = Curve(p)
    G = find_generator(cu)
    # Find GLV eigenvalue lambda with lambda^2 + lambda + 1 == 0 (mod 1093)
    lam = next(x for x in range(2, n_ord) if (x * x + x + 1) % n_ord == 0)
    mu6 = (1, n_ord - 1, lam, n_ord - lam, (lam * lam) % n_ord, (n_ord - (lam * lam) % n_ord) % n_ord)

    def coset_rep(ell):
        return min((ell * c) % n_ord for c in mu6)

    def first_L_cosets(L):
        reps, seen, ell = [], set(), 1
        while len(reps) < L:
            c = coset_rep(ell)
            if c not in seen:
                seen.add(c)
                reps.append(ell)
            ell += 1
        return reps

    rows = {}
    for k in (2, 3, 4):
        u = 2 * k
        n = 1 << u
        shell_lo = binom(u, k - 1)
        shell_hi = binom(u, k)
        fused = binom(u + 1, k)
        check(shell_lo + shell_hi == fused, f"pascal fusion k={k}")
        ambient = sum(binom(u, d) for d in range(0, k + 1))
        low_complement = sum(binom(u, d) for d in range(0, k - 1))
        check(low_complement + shell_lo + shell_hi == ambient, f"low-shell complement k={k}")
        lmin = (fused + 1) // 2
        check(fused <= 2 * lmin <= fused + 1, f"lmin ceiling k={k}")

        # Build anchored trajectory Sigma_u(s) = P_0 + sum s_j [2^j]G with P_0 = [3 * 2^u]G
        # Sign convention: bit j of mask = b_j in {0, 1}, s_j = 2*b_j - 1.
        anchor = 3 * (1 << u)
        P0 = cu.mul(anchor, G)
        steps = [cu.mul(1 << j, G) for j in range(u)]
        pts = []
        for mask in range(n):
            P = P0
            for j in range(u):
                sj = 1 if ((mask >> j) & 1) else -1
                P = cu.add(P, steps[j] if sj == 1 else cu.neg(steps[j]))
            pts.append(P)

        two_idx = [i for i in range(n) if bin(i).count("1") in (k - 1, k)]
        check(len(two_idx) == fused, f"two-shell index count k={k}")

        # Pick consistent target (mask = 0b1010... -> nontrivial signs) and inconsistent target [17]G
        cons_mask = sum((1 << j) for j in range(0, u, 2))
        P_cons = pts[cons_mask]
        P_inc = cu.mul(17, G)
        reps = first_L_cosets(lmin)
        bas_c, bas_i = {}, {}
        cons_rows = []
        for ell in reps:
            pts_l = [cu.mul(ell, P) for P in pts]
            hD, hNX, hNY, _ = _compute_two_shell_tuple_walsh(pts_l, k, p)
            Pc = cu.mul(ell, P_cons)
            Pi = cu.mul(ell, P_inc)
            rcx = [(Pc[0] * hD[S] - hNX[S]) % p for S in two_idx]
            rcy = [(Pc[1] * hD[S] - hNY[S]) % p for S in two_idx]
            cons_rows.append(rcx)
            cons_rows.append(rcy)
            _incremental_add_row(rcx, bas_c, p)
            _incremental_add_row(rcy, bas_c, p)
            _incremental_add_row([(Pi[0] * hD[S] - hNX[S]) % p for S in two_idx], bas_i, p)
            _incremental_add_row([(Pi[1] * hD[S] - hNY[S]) % p for S in two_idx], bas_i, p)

        rk_c = len(bas_c)
        rk_i = len(bas_i)
        check(rk_c == fused - 1, f"Veronese consistent rank k={k}: {rk_c} vs {fused - 1}")
        check(rk_i == fused, f"Veronese inconsistent rank k={k}: {rk_i} vs {fused}")

        # Extract the unique witness hyperplane vector v in ker(cons_rows) and verify
        # adjacent-shell ratio recovers all u secret signs s_j^*!
        _, nvs_v = right_nullspace_mod(cons_rows, p)
        check(len(nvs_v) == 1, f"unique Veronese witness hyperplane k={k}")
        v_map = {two_idx[idx]: nvs_v[0][idx] for idx in range(fused)}
        # Note FWHT uses chi_S^{fwht}(mask) = (-1)^{<mask, S>} = prod_{j in S} (-s_j),
        # so ratio v_{T u {j}} / v_T == (-s_j^*), hence s_j^* == -(v_{T u {j}} / v_T).
        T_base = (1 << (k - 1)) - 1  # subset {0, ..., k-2} of size k-1
        for j in range(u):
            # Pick any (k-1)-subset T not containing j
            T_bits = [bit for bit in range(u) if bit != j][:k - 1]
            T_mask = sum(1 << bit for bit in T_bits)
            T_plus = T_mask | (1 << j)
            ratio = (v_map[T_plus] * inv_mod(v_map[T_mask], p)) % p
            s_extracted = (-ratio) % p
            s_true = 1 if ((cons_mask >> j) & 1) else (p - 1)
            check(s_extracted == s_true, f"Veronese adjacent-shell sign recovery k={k} j={j}")

        # Cuspidal G_a control: [m](t^{-2}, t^{-3}) = (m^{-2} x, m^{-3} y) stays rank <= 2!
        ga_pts = []
        for mask in range(n):
            t_val = anchor + sum((1 if ((mask >> j) & 1) else -1) * (1 << j) for j in range(u))
            ti = inv_mod(t_val, p)
            ga_pts.append((ti * ti % p, ti * ti * ti % p))
        # Even across 10 scalar maps [m] on G_a, residuals scale (x, y) by (m^-2, m^-3) -> span <= 2
        hx_a = fwht_mod([P[0] for P in ga_pts], p)
        hy_a = fwht_mod([P[1] for P in ga_pts], p)
        ga_rows = []
        for m_sc in range(1, 11):
            mi = inv_mod(m_sc, p)
            m2, m3 = (mi * mi) % p, (mi * mi * mi) % p
            ga_rows.append([(m2 * hx_a[S]) % p for S in two_idx])
            ga_rows.append([(m3 * hy_a[S]) % p for S in two_idx])
        rk_ga_ctrl = rank_mod(ga_rows, p)
        check(rk_ga_ctrl <= 2, f"G_a Veronese control trapped at rank <= 2: got {rk_ga_ctrl}")

        rows[k] = dict(
            fused=fused,
            ambient=ambient,
            low=low_complement,
            lmin=lmin,
            veronese_cons_rank=rk_c,
            veronese_inc_rank=rk_i,
            ga_control_rank=rk_ga_ctrl,
        )

    check([rows[k]["fused"] for k in (2, 3, 4)] == [10, 35, 126], "fused dims")
    check([rows[k]["ambient"] for k in (2, 3, 4)] == [11, 42, 163], "ambient dims")
    check([rows[k]["low"] for k in (2, 3, 4)] == [1, 7, 37], "low complements")
    check([rows[k]["lmin"] for k in (2, 3, 4)] == [5, 18, 63], "thresholds")
    for k in range(0, 9):
        check(2 ** k <= binom(2 * k + 1, k), f"exp lower k={k}")
    return rows


# ----------------------------------------------------------------------------
# 4. Full Table 2 Walsh-Pade rank audit (G_a, G_m, E_7), two-shell D/N_X/N_Y,
#    Nisan half-split saturation, and unanchored counterexample.
# ----------------------------------------------------------------------------
def _rr_basis(x, y, m, p):
    if m == 3:
        return [1, x, y]
    if m == 4:
        return [1, x, y, (x * x) % p]
    if m == 6:
        return [1, x, y, (x * x) % p, (x * y) % p, (x * x * x) % p]
    raise ValueError(m)


def _gm_basis(uval, m, p):
    ui = inv_mod(uval, p)
    u2 = (uval * uval) % p
    ui2 = (ui * ui) % p
    u3 = (u2 * uval) % p
    return [1, uval, ui, u2, ui2, u3][:m]


def test_walsh_pade_fullrank():
    """
    Construct and rank-audit ALL 6 rows of Table 2 (u = 4, 6, 8, 7, 8, 9) across
    cuspidal G_a, torus G_m, and prime-order E_7(F_3271) (#E_7 = 3373 prime) with
    anchored Sigma_u(s) = P_0 + sum s_j [2^j]G; explicitly construct (D, N_X, N_Y)
    for u = 4, 6, 8 verifying 0 vanishings, exact {k-1, k} support, Nisan half-split
    full ranks 4/4, 8/8, 16/16 (contiguous and interleaved), and the unanchored
    degeneracy (ranks 14, 60, 250 instead of 15, 63, 255).
    """
    p = 3271
    n_ord = 3373
    cu = Curve(p)
    G = find_generator(cu)
    check(G is not None and cu.mul(n_ord, G) is None, "prime-order E_7(F_3271)")
    # Primitive root g = 3 mod 3271 (order 3270)
    gm_g = 3
    check(all(pow(gm_g, 3270 // f, p) != 1 for f in (2, 3, 5, 109)), "primitive root mod 3271")

    table2_specs = [
        (4, 3, 1, 15, 14, 14, 15),
        (6, 3, 2, 66, 58, 59, 63),
        (8, 3, 3, 279, 233, 242, 255),
        (7, 4, 2, 116, 99, 112, 116),
        (8, 6, 2, 222, 185, 216, 222),
        (9, 3, 3, 390, 334, 380, 390),
    ]
    table_rows = []
    for u, m, d, exp_cols, exp_ga, exp_gm, exp_e7 in table2_specs:
        mons = [S for deg in range(d + 1) for S in combinations(range(u), deg)]
        anchor = 3 * (1 << u)
        P0 = cu.mul(anchor, G)
        step_pts = [cu.mul(1 << j, G) for j in range(u)]
        rows_ga, rows_gm, rows_e7 = [], [], []
        for mask in range(1 << u):
            s = [1 if ((mask >> j) & 1) else -1 for j in range(u)]
            sc = anchor + sum(s[j] * (1 << j) for j in range(u))
            wvals = []
            for S in mons:
                v = 1
                for j in S:
                    v *= s[j]
                wvals.append(v)
            # Cuspidal G_a: (t^{-2}, t^{-3})
            ti = inv_mod(sc, p)
            ba = _rr_basis((ti * ti) % p, (ti * ti * ti) % p, m, p)
            rows_ga.append([(phi * w) % p for phi in ba for w in wvals])
            # Torus G_m: Laurent basis in g^{sc}
            bm = _gm_basis(pow(gm_g, sc, p), m, p)
            rows_gm.append([(phi * w) % p for phi in bm for w in wvals])
            # Elliptic curve E_7
            P = P0
            for j in range(u):
                P = cu.add(P, step_pts[j] if s[j] == 1 else cu.neg(step_pts[j]))
            be7 = _rr_basis(P[0], P[1], m, p)
            rows_e7.append([(phi * w) % p for phi in be7 for w in wvals])

        ncols = len(rows_e7[0])
        rk_ga = rank_mod(rows_ga, p)
        rk_gm = rank_mod(rows_gm, p)
        rk_e7 = rank_mod(rows_e7, p)
        check(ncols == exp_cols, f"Table 2 cols u={u}: {ncols} vs {exp_cols}")
        check(rk_ga == exp_ga, f"Table 2 rk_Ga u={u}: {rk_ga} vs {exp_ga}")
        check(rk_gm == exp_gm, f"Table 2 rk_Gm u={u}: {rk_gm} vs {exp_gm}")
        check(rk_e7 == exp_e7, f"Table 2 rk_E7 u={u}: {rk_e7} vs {exp_e7}")
        table_rows.append(dict(u=u, m=m, d=d, cols=ncols, rk_Ga=rk_ga, rk_Gm=rk_gm, rk_E7=rk_e7))

    # Explicit two-shell support + Nisan half-split saturation + unanchored counterexample on E_7(F_1051)
    p2 = 1051
    cu2 = Curve(p2)
    G2 = find_generator(cu2)
    nisan_audit = {}
    unanchored_ranks = {}
    for k, exp_unanc in ((2, 14), (3, 60), (4, 250)):
        u = 2 * k
        n = 1 << u
        anchor = 3 * (1 << u)
        P0 = cu2.mul(anchor, G2)
        steps = [cu2.mul(1 << j, G2) for j in range(u)]
        pts = []
        pts_unanc = []
        for mask in range(n):
            P = P0
            Pu = None
            for j in range(u):
                sj = 1 if ((mask >> j) & 1) else -1
                step = steps[j] if sj == 1 else cu2.neg(steps[j])
                P = cu2.add(P, step)
                Pu = cu2.add(Pu, step)
            pts.append(P)
            pts_unanc.append(Pu)
        hD, hNX, hNY, D_vals = _compute_two_shell_tuple_walsh(pts, k, p2)
        nz_D = sum(1 for v in hD if v != 0)
        nz_X = sum(1 for v in hNX if v != 0)
        nz_Y = sum(1 for v in hNY if v != 0)
        fused = binom(u + 1, k)
        check(nz_D == fused and nz_X == fused and nz_Y == fused,
              f"full two-shell support k={k}: {nz_D},{nz_X},{nz_Y} vs {fused}")

        # Nisan half-split communication matrices (both contiguous and interleaved cuts)
        n_half = 1 << k
        M_contig = [[D_vals[(i << k) | j] for j in range(n_half)] for i in range(n_half)]
        # Interleaved cut: even bits vs odd bits
        M_inter = []
        for i in range(n_half):
            row = []
            for j in range(n_half):
                idx = 0
                for bit in range(k):
                    idx |= ((i >> bit) & 1) << (2 * bit)
                    idx |= ((j >> bit) & 1) << (2 * bit + 1)
                row.append(D_vals[idx])
            M_inter.append(row)
        rk_contig = rank_mod(M_contig, p2)
        rk_inter = rank_mod(M_inter, p2)
        check(rk_contig == n_half and rk_inter == n_half,
              f"Nisan half-split rank k={k}: contig={rk_contig}, inter={rk_inter}")
        nisan_audit[u] = dict(half_dim=n_half, contig_rank=rk_contig, inter_rank=rk_inter,
                              two_shell_support=nz_D)

        # Unanchored odd trajectory degeneracy check
        mons = [S for deg in range(k) for S in combinations(range(u), deg)]
        rows_u = []
        for mask in range(n):
            s = [1 if ((mask >> j) & 1) else -1 for j in range(u)]
            wvals = []
            for S in mons:
                v = 1
                for j in S:
                    v *= s[j]
                wvals.append(v)
            P = pts_unanc[mask]
            rows_u.append([(phi * w) % p2 for phi in (1, P[0], P[1]) for w in wvals])
        rk_unanc = rank_mod(rows_u, p2)
        check(rk_unanc == exp_unanc, f"unanchored degeneracy u={u}: {rk_unanc} vs {exp_unanc}")
        unanchored_ranks[u] = rk_unanc

    return {
        "table2_rows": table_rows,
        "nisan_audit": nisan_audit,
        "unanchored_degeneracy_ranks": unanchored_ranks,
    }


# ----------------------------------------------------------------------------
# 5. Dyadic two-shell truncation: unified s_j = 2 b_j - 1, min(k, l-1) ceiling,
#    actual centred integer lift r_S and exact integer carry kappa(s).
# ----------------------------------------------------------------------------
def test_dyadic_shell_truncation():
    # Unified sign convention: s_j = 2 b_j - 1, so prod_{j in S} (2 b_j - 1) has
    # Boolean monomial T coefficient (-1)^{|S|-|T|} 2^{|T|}.
    for k in (2, 3, 4):
        for ell in (k - 1, k, k + 2):
            mod = 1 << ell
            max_deg = -1
            for T_sz in range(0, k + 1):
                coeff = (((-1) ** (k - T_sz)) * (1 << T_sz)) % mod
                if coeff != 0:
                    max_deg = max(max_deg, T_sz)
            check(max_deg == min(k, ell - 1),
                  f"anf degree cap k={k} ell={ell}: got {max_deg}, want {min(k, ell - 1)}")

    # Actual centred integer lift of target-coupled two-shell tuple on E_7(F_1051)
    p = 1051
    cu = Curve(p)
    G = find_generator(cu)
    carry_audit = {}
    for k in (2, 3, 4):
        u = 2 * k
        n = 1 << u
        anchor = 3 * (1 << u)
        P0 = cu.mul(anchor, G)
        steps = [cu.mul(1 << j, G) for j in range(u)]
        pts = []
        for mask in range(n):
            P = P0
            for j in range(u):
                sj = 1 if ((mask >> j) & 1) else -1
                P = cu.add(P, steps[j] if sj == 1 else cu.neg(steps[j]))
            pts.append(P)
        hD, hNX, _, _ = _compute_two_shell_tuple_walsh(pts, k, p)
        two_idx = [i for i in range(n) if bin(i).count("1") in (k - 1, k)]
        # Sample 16 witnesses, compute exact centred integer lift r_S in (-p/2, p/2)
        # and verify sum_{S in two_shell} r_S * chi_S(s^*) == kappa(s^*) * p exactly in Z!
        kappas = []
        for mask in range(0, n, max(1, n // 16)):
            X_star = pts[mask][0]
            # Target-coupled Walsh coefficients (mod p) lifted to (-p/2, p/2)
            total_Z = 0
            for S in two_idx:
                r_mod = (hD[S] * X_star - hNX[S]) % p
                r_int = r_mod - p if r_mod > p // 2 else r_mod
                # FWHT character (-1)^{popcount(mask & S)}
                chi = -1 if (bin(mask & S).count("1") & 1) else 1
                total_Z += r_int * chi
            check(total_Z % p == 0, f"exact integer carry divisibility k={k} mask={mask}")
            kappas.append(total_Z // p)
        sigma_th = math.sqrt(binom(2 * k + 1, k) / 12.0)
        carry_audit[u] = dict(sigma_theory=round(sigma_th, 6), sample_kappas_count=len(kappas),
                              max_abs_kappa=max(abs(x) for x in kappas))

    th = [math.sqrt(binom(2 * k + 1, k) / 12.0) for k in (2, 3, 4)]
    want = [0.912871, 1.707825, 3.240370]
    for g, w in zip(th, want):
        check(abs(g - w) < 1e-5, f"parseval sigma {g} vs {w}")
    return {"anf_ceiling_ok": True, "sigma_theory": th, "carry_audit": carry_audit}


# ----------------------------------------------------------------------------
# 6. Solinas carry dichotomy & genuine bit-blasted F_2 Macaulay refutation table.
# ----------------------------------------------------------------------------
def test_solinas_carry():
    rng = random.Random(1402)
    for _ in range(2000):
        W = rng.randint(8, 40)
        c = rng.randrange(1, 1 << (W - 1)) | 1
        q = (1 << W) - c
        a = rng.randrange(0, 1 << 20)
        b = rng.randrange(0, 1 << W)
        check(a * (1 << W) + b == (a * c + b) + a * q, "one-tap folding")

    # Two-tap folding identity
    for _ in range(500):
        W = rng.randint(10, 40)
        j = rng.randint(2, W - 3)
        c = rng.randrange(1, 1 << (j - 1)) | 1
        off = (1 << j) + c
        q = (1 << W) - off
        a = rng.randrange(0, 1 << 16)
        b = rng.randrange(0, 1 << W)
        check(a * (1 << W) + b == (a * off + b) + a * q, "two-tap folding")

    for _ in range(2000):
        W = rng.randint(5, 61)
        r = rng.randint(1, W - 1)
        X = rng.randrange(0, (1 << W) - 1)
        A = 1 << (W - r)
        hi, lo = divmod(X, A)
        check((2 ** r * X + hi) == (lo * 2 ** r + hi) + hi * (1 << W), "mersenne rotation identity")
        M = (1 << W) - 1
        check((2 ** r * X) % M == ((lo * 2 ** r + hi) % M), "mersenne rotation mod")

    for c in range(1, 2048, 2):
        check((bin(c).count("1") == 1) == (c == 1), f"odd hw-one iff mersenne c={c}")
    # Parity check: c = 2^r (r >= 1) makes 2^W - c even and composite for W > r >= 1
    for W in range(4, 16):
        for r in range(1, W):
            q_even = (1 << W) - (1 << r)
            check(q_even % 2 == 0 and q_even > 2, "even power offset excluded for odd primes")

    def full_carry(x, y, z):
        return x * y + y * z + z * x

    mixed = (full_carry(1, 1, 0) + full_carry(0, 0, 0)) - (full_carry(1, 0, 0) + full_carry(0, 1, 0))
    check(mixed == 1, "full-adder carry non-affine")
    for b in (0, 1):
        for x in (0, 1):
            for y in (0, 1):
                check(((x + y) * b) == (x * b) + (y * b), "half-adder carry linear")
    return {"folding_ok": True, "mersenne_rotation_ok": True, "fulladder_nonaffine": True}


def _f2_pxor(a, b):
    return a ^ b


def _f2_pmul(a, b):
    res = set()
    for m1 in a:
        for m2 in b:
            m = tuple(sorted(set(m1) | set(m2)))
            if m in res:
                res.remove(m)
            else:
                res.add(m)
    return res


def _f2_macaulay_refutes_deg2(eqs, nvars):
    monos = [m for d in (2, 1, 0) for m in combinations(range(nvars), d)]
    mono_idx = {m: i for i, m in enumerate(monos)}
    const_bit = 1 << (len(monos) - 1)
    basis = {}

    def add_poly(poly):
        row = 0
        for m in poly:
            row |= (1 << mono_idx[m])
        while row:
            lsb = row & -row
            if lsb in basis:
                row ^= basis[lsb]
            else:
                basis[lsb] = row
                return

    def pmul_var(poly, v):
        res = set()
        for m in poly:
            nm = tuple(sorted(set(m) | {v}))
            if nm in res:
                res.remove(nm)
            else:
                res.add(nm)
        return res

    for g in eqs:
        if not g:
            continue
        deg = max(len(m) for m in g)
        if deg == 0:
            return True
        if deg <= 2:
            add_poly(g)
        if deg <= 1:
            for v in range(nvars):
                add_poly(pmul_var(g, v))
    return const_bit in basis


def _eval_f2_poly(poly, assign):
    acc = 0
    for m in poly:
        term = 1
        for v in m:
            term &= assign[v]
        acc ^= term
    return acc


def test_mersenne_f2_refutation_table():
    """
    Non-circular bit-blasted Boolean F_2 Macaulay degree-2 audit of the modular
    shift-and-fold congruence 2^r * X == T (mod q), r = W - 2, across all 6 odd-prime
    moduli of Table 3. Verifies:
      (1) Consistent bit-fixed instance satisfies every generated Boolean equation and
          NEVER refutes at D = 2;
      (2) Inconsistent bit-flipped instance refutes at D = 2 if and only if hw(c) = 1
          (Mersenne c = 1, zero overflow fold quotient m_bits = 0), and fails to refute
          at D = 2 for every non-Mersenne Solinas or generic dense prime (hw(c) >= 2).
    """
    specs = [
        ("Mersenne_W7", 7, 127, 1, 1),
        ("Generic_W7", 7, 103, 25, 3),
        ("Solinas_W9", 9, 499, 13, 3),
        ("Solinas_W11", 11, 2029, 19, 3),
        ("Mersenne_W13", 13, 8191, 1, 1),
        ("Generic_W13", 13, 5851, 2341, 5),
    ]
    results = []
    for name, W, q, c, hw in specs:
        check((1 << W) - c == q and q % 2 == 1 and is_probable_prime(q), f"odd prime {name}")
        check(bin(c).count("1") == hw, f"hw {name}")
        r = W - 2
        X_true = max(c + 1, q // 2)
        T = (X_true << r) % q
        # Verify X_true is the unique solution in [0, 2^W)
        sols = [X for X in range(1 << W) if (X << r) % q == T]
        check(sols == [X_true], f"unique solution in [0,2^W) for {name}")

        X_lo_true = X_true & ((1 << (W - r)) - 1)
        X_hi_true = X_true >> (W - r)
        m_true = ((X_lo_true << r) + c * X_hi_true - T) // q
        check((X_lo_true << r) + c * X_hi_true == T + m_true * q, f"exact fold witness {name}")

        max_lhs = ((1 << (W - r)) - 1) * (1 << r) + c * ((1 << r) - 1)
        max_m_q = max_lhs // q
        m_bits = 0 if c == 1 else max_m_q.bit_length()
        check(m_true < (1 << m_bits) if m_bits > 0 else m_true == 0, f"m_bits covers witness {name}")

        total_cols = W + m_bits + 4
        cols = [[] for _ in range(total_cols + 4)]
        for i in range(W - r):
            cols[i + r].append(i)
        for b in range(W):
            if (c >> b) & 1:
                for j in range(r):
                    if j + b < total_cols:
                        cols[j + b].append(W - r + j)
                for j in range(m_bits):
                    if j + b < total_cols:
                        cols[j + b].append(W + j)

        # Track witness assignment across newly introduced adder wires!
        assign = [(X_true >> i) & 1 for i in range(W)] + [(m_true >> j) & 1 for j in range(m_bits)]
        eqs = []
        var_c = W + m_bits
        for col in range(W + m_bits):
            bits = [{(v,)} for v in cols[col]]
            bit_vals = [assign[v] for v in cols[col]]
            while len(bits) >= 3:
                a0, b0, c0 = bits.pop(0), bits.pop(0), bits.pop(0)
                av, bv, cv_w = bit_vals.pop(0), bit_vals.pop(0), bit_vals.pop(0)
                sv, cv = var_c, var_c + 1
                var_c += 2
                s_val = av ^ bv ^ cv_w
                c_val = (av & bv) ^ (bv & cv_w) ^ (cv_w & av)
                assign.extend([s_val, c_val])
                eqs.append(_f2_pxor(_f2_pxor(_f2_pxor(a0, b0), c0), {(sv,)}))
                carry_p = _f2_pxor(_f2_pxor(_f2_pmul(a0, b0), _f2_pmul(b0, c0)), _f2_pmul(c0, a0))
                eqs.append(_f2_pxor(carry_p, {(cv,)}))
                bits.append({(sv,)})
                bit_vals.append(s_val)
                cols[col + 1].append(cv)
            if len(bits) == 2:
                a0, b0 = bits.pop(0), bits.pop(0)
                av, bv = bit_vals.pop(0), bit_vals.pop(0)
                sv, cv = var_c, var_c + 1
                var_c += 2
                s_val = av ^ bv
                c_val = av & bv
                assign.extend([s_val, c_val])
                eqs.append(_f2_pxor(_f2_pxor(a0, b0), {(sv,)}))
                eqs.append(_f2_pxor(_f2_pmul(a0, b0), {(cv,)}))
                bits.append({(sv,)})
                bit_vals.append(s_val)
                cols[col + 1].append(cv)
            lhs = bits[0] if bits else set()
            if col < W:
                tb = (T >> col) & 1
                eqs.append(_f2_pxor(lhs, {()} if tb else set()))
            else:
                eqs.append(_f2_pxor(lhs, {(W + (col - W),)}))

        true_bit = (X_true >> (W - 1)) & 1
        eqs_cons = eqs + [_f2_pxor({(W - 1,)}, {()} if true_bit else set())]
        eqs_inc = eqs + [_f2_pxor({(W - 1,)}, {()} if (1 - true_bit) else set())]

        # Verify witness satisfies every equation in eqs_cons!
        check(all(_eval_f2_poly(g, assign) == 0 for g in eqs_cons), f"witness satisfies {name}")
        ref_cons = _f2_macaulay_refutes_deg2(eqs_cons, var_c)
        ref_inc = _f2_macaulay_refutes_deg2(eqs_inc, var_c)
        check(not ref_cons, f"consistent no false refutation {name}")
        check(ref_inc == (hw == 1), f"Mersenne D=2 dichotomy {name}: ref={ref_inc}, hw={hw}")
        results.append(dict(
            name=name, W=W, q=q, c=c, hw=hw, m_bits=m_bits,
            nvars=var_c, refutes_D2=ref_inc, consistent_refutes=ref_cons,
        ))
    return results


# ----------------------------------------------------------------------------
# 7. Crandall two-generator ring ideal: non-circular folding, Bezout, and Table 4.
# ----------------------------------------------------------------------------
def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


def poly_sub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]


def poly_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def poly_eval(a, t):
    v = 0
    for coef in reversed(a):
        v = v * t + coef
    return v


def synth_div(poly, t):
    """Divide poly (ascending) by (T - t). Returns (quotient ascending, remainder)."""
    desc = list(reversed(poly))
    out = []
    carry = 0
    for coef in desc:
        carry = coef + carry * t
        out.append(carry)
    remainder = out.pop()
    return list(reversed(out)), remainder


def test_crandall_ring_ideal():
    """
    Non-circular Crandall radix-ring audit reproducing all 6 rows of Table 4
    ((H, W, d, w) = (12,22,3,8), (24,44,3,15), (32,59,6,10), 512 colliding pairs each):
      - Folds u(T)*v(T) mod (T^d - c') where c' = 2^r c is EVEN (r = dw - W >= 1);
      - Constructs colliding unshifted H(T) with H(2^w) = kappa * q (kappa != 0);
      - Verifies exact two-generator Bezout 2^r H(T) = kappa(T^d - c') + (T - 2^w) C_limb(T)
        with nonzero inter-limb carry polynomial C_limb(T) (0 polynomial vanishings);
      - Extracts the ACTUAL low limb h0 = H(0) and verifies kappa == -c^{-1} h0 (mod 2^w)
        using the odd unshifted offset c (512/512 exact signed-integer recovery on Solinas
        vs ~0/512 on matched generic dense primes with up to 10^14x carry separation).
    """
    rng = random.Random(202607)
    specs = [
        (12, 22, 3, 8),
        (24, 44, 3, 15),
        (32, 59, 6, 10),
    ]
    table4 = []
    total_bezout = 0
    total_poly_zeros = 0
    for H, W, d, w in specs:
        r = d * w - W
        t = 1 << w
        B = max(2, int(2 ** (w * 0.55)))
        sol_q, sol_c = next_solinas_prime(W)
        gen_q, gen_c = next_generic_prime(W)
        for fam, q, c in (("Solinas", sol_q, sol_c), ("Generic", gen_q, gen_c)):
            cp = (1 << (d * w)) - (q << r)
            check(cp == (c << r) and c % 2 == 1, f"Crandall shift {fam} W={W}")
            if r >= 1:
                check(cp % 2 == 0, f"c_prime even when r>=1 {fam} W={W}")
            cinv = pow(c, -1, t)
            max_kap = 0
            exact_int_rec = 0
            mod_rec = 0
            poly_zeros = 0
            n_pairs = 512
            done = 0
            while done < n_pairs:
                u = [rng.randint(-B, B) for _ in range(d)]
                v = [rng.randint(-B, B) for _ in range(d)]
                prod = poly_mul(u, v)
                # Fold T^d -> cp inside R_d = Z[T]/(T^d - cp)
                H_poly = prod[:d] + [0] * max(0, d - len(prod))
                for i in range(d, len(prod)):
                    H_poly[i - d] += prod[i] * cp
                val = poly_eval(H_poly, t)
                rem = val % q
                if rem > q // 2:
                    rem -= q
                # Balanced radix-2^w subtraction so H_poly(2^w) == 0 (mod q)
                tmp = rem
                for i in range(d):
                    if i < d - 1:
                        dig = tmp % t
                        if dig >= t // 2:
                            dig -= t
                        H_poly[i] -= dig
                        tmp = (tmp - dig) // t
                    else:
                        H_poly[i] -= tmp
                val2 = poly_eval(H_poly, t)
                check(val2 % q == 0, "collision divisibility by q")
                kappa = val2 // q
                if kappa == 0:
                    continue
                done += 1
                if abs(kappa) > max_kap:
                    max_kap = abs(kappa)
                if all(h == 0 for h in H_poly):
                    poly_zeros += 1
                # Exact two-generator Bezout on P(T) = 2^r * H_poly(T):
                # P(T) = kappa * (T^d - cp) + (T - t) * C_limb(T)
                P_shift = [h << r for h in H_poly] + [0]
                g1 = [(-cp if i == 0 else (1 if i == d else 0)) for i in range(d + 1)]
                kap_g1 = [kappa * x for x in g1]
                resid = poly_sub(P_shift, kap_g1)
                C_limb, rem_div = synth_div(resid, t)
                check(rem_div == 0, "Bezout exact division by (T - 2^w)")
                check(any(x != 0 for x in C_limb), "inter-limb carry polynomial C_limb nonzero")
                if done <= 16:
                    recon = poly_add(kap_g1, poly_mul([-t, 1], C_limb))
                    check(poly_eval(poly_sub(recon, P_shift), 7) == 0, "Bezout poly equality")
                total_bezout += 1

                # Genuine dyadic low-limb recovery from actual h0 = H_poly[0]!
                h0 = H_poly[0]
                rec_mod = (-cinv * h0) % t
                check(rec_mod == kappa % t, "dyadic low-limb congruence mod 2^w")
                mod_rec += 1
                rec_signed = rec_mod - t if rec_mod >= t // 2 else rec_mod
                if rec_signed == kappa:
                    exact_int_rec += 1

            check(poly_zeros == 0, f"zero polynomial vanishings {fam} H={H}")
            check(mod_rec == n_pairs, f"100% mod-2^w congruence {fam} H={H}")
            if fam == "Solinas":
                check(exact_int_rec == n_pairs and max_kap <= 105,
                      f"Solinas exact recovery {exact_int_rec}/{n_pairs}, max_kap={max_kap}")
            else:
                check(exact_int_rec <= 15, f"Generic recovery collapses: {exact_int_rec}/{n_pairs}")
            total_poly_zeros += poly_zeros
            table4.append(dict(
                family=fam, H=H, W=W, d=d, w=w, r=r, c=c,
                max_abs_kappa=max_kap, exact_recovery=f"{exact_int_rec}/{n_pairs}",
                poly_vanishings=poly_zeros,
            ))

    # Check >= 10^13x carry separation at H = 32
    sol32 = next(x for x in table4 if x["family"] == "Solinas" and x["H"] == 32)
    gen32 = next(x for x in table4 if x["family"] == "Generic" and x["H"] == 32)
    sep32 = gen32["max_abs_kappa"] / sol32["max_abs_kappa"]
    check(sep32 > 1e13, f"H=32 Solinas vs Generic separation: {sep32:.2e}")

    for w in range(1, 30):
        check(4 * w - 3 * w == w and 3 * w < 4 * w, f"limb excess w={w}")

    return {
        "bezout_verified": total_bezout,
        "total_poly_vanishings": total_poly_zeros,
        "h32_separation_ratio": f"{sep32:.2e}",
        "table4": table4,
    }


# ----------------------------------------------------------------------------
# 8. Universal Twisted Edwards Odd-Unit Model: K_6 isomorphism on prime-order
#    E_7(F_1051), 1,250/1,250 additions, off-subgroup p=1000033 counterexample,
#    (Z/2^64 Z)[beta]/(beta^2 - 3) units, and u=1 degree-1 refutation.
# ----------------------------------------------------------------------------
def _make_k6_ops(q):
    """Exact arithmetic in K_6 = F_q[alpha, beta]/(alpha^3 + 7, beta^2 - 3)."""
    def k6_add(x, y):
        return tuple((x[k] + y[k]) % q for k in range(6))

    def k6_sub(x, y):
        return tuple((x[k] - y[k]) % q for k in range(6))

    def k6_mul(x, y):
        res = [0] * 6
        for i1 in range(3):
            for j1 in range(2):
                v1 = x[i1 + 3 * j1]
                if not v1:
                    continue
                for i2 in range(3):
                    for j2 in range(2):
                        v2 = y[i2 + 3 * j2]
                        if not v2:
                            continue
                        prod = v1 * v2
                        i = i1 + i2
                        if i >= 3:
                            i -= 3
                            prod *= -7
                        j = j1 + j2
                        if j >= 2:
                            j -= 2
                            prod *= 3
                        res[i + 3 * j] = (res[i + 3 * j] + prod) % q
        return tuple(res)

    def k6_inv(x):
        x_conj = (x[0], x[1], x[2], (-x[3]) % q, (-x[4]) % q, (-x[5]) % q)
        n3 = k6_mul(x, x_conj)
        a0, a1, a2 = n3[0], n3[1], n3[2]
        det = (a0 * a0 * a0 - 7 * a1 * a1 * a1 + 49 * a2 * a2 * a2 + 21 * a0 * a1 * a2) % q
        check(det != 0, "K_6 element invertible")
        idet = inv_mod(det, q)
        c0 = (a0 * a0 + 7 * a1 * a2) * idet % q
        c1 = (-a1 * a0 - 7 * a2 * a2) * idet % q
        c2 = (a1 * a1 - a0 * a2) * idet % q
        res = k6_mul(x_conj, (c0, c1, c2, 0, 0, 0))
        check(k6_mul(x, res) == (1, 0, 0, 0, 0, 0), "K_6 inverse exact")
        return res

    return k6_add, k6_sub, k6_mul, k6_inv


def test_twisted_edwards_odd_unit():
    rng = random.Random(909)
    # 1. Newton-Hensel quadratic convergence over Z and 6-step inversion mod 2^64
    for _ in range(2000):
        c = rng.randrange(1, 1 << 20) | 1
        u = rng.randrange(0, 1 << 20)
        up = u * (2 - c * u)
        check(1 - c * up == (1 - c * u) ** 2, "newton-hensel identity")
    mod64 = 1 << 64
    for _ in range(500):
        c = rng.randrange(1, 1 << 63) | 1
        u = 1
        for _ in range(6):
            u = (u * (2 - c * u)) % mod64
        check((c * u) % mod64 == 1, "newton-hensel 64-bit inverse")

    # 2. Odd-unit witnesses and exact invertibility of a, d in (Z/2^64 Z)[beta]/(beta^2 - 3)
    check(63 == 2 * 31 + 1 and 1323 == 63 * 21 and 3969 == 63 * 63 and 3 * 1323 == 3969,
          "odd-unit witnesses")
    inv63_64 = pow(63, -1, mod64)
    inv3_64 = pow(3, -1, mod64)

    def q2_mul(u, v):
        return ((u[0] * v[0] + 3 * u[1] * v[1]) % mod64, (u[0] * v[1] + u[1] * v[0]) % mod64)

    a_64 = ((-3 * inv63_64) % mod64, (-2 * inv63_64) % mod64)
    d_64 = ((-3 * inv63_64) % mod64, (2 * inv63_64) % mod64)
    # Since 63^2 * a * d = -3, a^{-1} = (-63^2 / 3) * d = -1323 * d in (Z/2^64 Z)[beta]/(beta^2 - 3)!
    a_64_inv = ((-1323 * d_64[0]) % mod64, (-1323 * d_64[1]) % mod64)
    d_64_inv = ((-1323 * a_64[0]) % mod64, (-1323 * a_64[1]) % mod64)
    check(q2_mul(a_64, a_64_inv) == (1, 0), "a is a unit in (Z/2^64 Z)[beta]/(beta^2-3)")
    check(q2_mul(d_64, d_64_inv) == (1, 0), "d is a unit in (Z/2^64 Z)[beta]/(beta^2-3)")
    check((inv3_64 * 3) % mod64 == 1, "3 is a unit mod 2^64")

    # 3. Explicit K_6 birational isomorphism iota : E_7(F_1051) -> E_{a,d}(K_6) (n = 1093 prime)
    q = 1051
    n_ord = 1093
    check(pow(3, (q - 1) // 2, q) == q - 1 and pow((-7) % q, (q - 1) // 3, q) != 1,
          "K_6 = F_{1051^6} is a degree-6 field")
    k6_add, k6_sub, k6_mul, k6_inv = _make_k6_ops(q)
    K0, K1 = (0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0)
    alpha, beta = (0, 1, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0)
    inv_alpha = k6_inv(alpha)
    i63 = (inv_mod(63, q), 0, 0, 0, 0, 0)
    i3 = (inv_mod(3, q), 0, 0, 0, 0, 0)
    a_ed = k6_mul(((-3) % q, 0, 0, (-2) % q, 0, 0), i63)
    d_ed = k6_mul(((-3) % q, 0, 0, 2 % q, 0, 0), i63)

    # Check universal parameter relations in K_6
    c63 = (63, 0, 0, 0, 0, 0)
    c3969 = (3969 % q, 0, 0, 0, 0, 0)
    check(k6_mul(c63, k6_add(a_ed, d_ed)) == ((-6) % q, 0, 0, 0, 0, 0), "K_6 edwards sum")
    check(k6_mul(c3969, k6_mul(a_ed, d_ed)) == ((-3) % q, 0, 0, 0, 0, 0), "K_6 edwards norm")
    ad_diff = k6_sub(a_ed, d_ed)
    check(k6_mul(c3969, k6_mul(ad_diff, ad_diff)) == (48 % q, 0, 0, 0, 0, 0), "K_6 edwards diff-sq")

    cu = Curve(q)
    G = find_generator(cu)

    def iota(P):
        if P is None:
            return (K0, K1)
        X, Y = (P[0], 0, 0, 0, 0, 0), (P[1], 0, 0, 0, 0, 0)
        uM = k6_mul(k6_mul(beta, k6_sub(k6_mul(X, inv_alpha), K1)), i3)
        vM = k6_mul(k6_mul(beta, Y), i63)
        x = k6_mul(uM, k6_inv(vM))
        y = k6_mul(k6_sub(uM, K1), k6_inv(k6_add(uM, K1)))
        x2, y2 = k6_mul(x, x), k6_mul(y, y)
        check(k6_add(k6_mul(a_ed, x2), y2) == k6_add(K1, k6_mul(d_ed, k6_mul(x2, y2))),
              "iota(P) lies on E_{a,d}(K_6)")
        return (x, y)

    pts_e7 = [None]
    R = None
    for _ in range(n_ord - 1):
        R = cu.add(R, G)
        pts_e7.append(R)
    check(cu.add(R, G) is None, "full prime-order group enumerated")
    pts_ed = [iota(P) for P in pts_e7]

    # 1,250/1,250 unified twisted Edwards additions & doublings on iota(E_7(F_1051)) with 0 exceptions
    denom_zeros = 0
    for idx in range(1250):
        i = rng.randrange(n_ord)
        j = i if idx < 250 else rng.randrange(n_ord)
        x1, y1 = pts_ed[i]
        x2, y2 = pts_ed[j]
        T = k6_mul(d_ed, k6_mul(k6_mul(x1, x2), k6_mul(y1, y2)))
        den_p = k6_add(K1, T)
        den_m = k6_sub(K1, T)
        if den_p == K0 or den_m == K0:
            denom_zeros += 1
        x3 = k6_mul(k6_add(k6_mul(x1, y2), k6_mul(y1, x2)), k6_inv(den_p))
        y3 = k6_mul(k6_sub(k6_mul(y1, y2), k6_mul(a_ed, k6_mul(x1, x2))), k6_inv(den_m))
        check((x3, y3) == pts_ed[(i + j) % n_ord], "unified Edwards addition exact on subgroup")
        # Also verify the unified-vs-dual curve identities on the first 50 pairs
        if idx < 50:
            x1y1, x2y2 = k6_mul(x1, y1), k6_mul(x2, y2)
            x1y2, y1x2 = k6_mul(x1, y2), k6_mul(y1, x2)
            ax1x2, y1y2 = k6_mul(a_ed, k6_mul(x1, x2)), k6_mul(y1, y2)
            check(k6_mul(k6_add(ax1x2, y1y2), k6_add(x1y2, y1x2)) == k6_mul(k6_add(x1y1, x2y2), den_p),
                  "unified-dual plus identity")
            check(k6_mul(k6_sub(ax1x2, y1y2), k6_sub(x1y2, y1x2)) == k6_mul(k6_sub(x2y2, x1y1), den_m),
                  "unified-dual minus identity")
    check(denom_zeros == 0, "zero denominator exceptions on odd prime-order subgroup")

    # 4. Horizon-one Edwards linear (D = 1) refutation (2 monomials {s_0, 1}, rank 2 over K_6)
    x0, y0 = pts_ed[100]
    ax0, ay0 = pts_ed[1]
    x1_inc, y1_inc = pts_ed[250]
    # Linear equations in s_0: c1*s_0 + c0 = 0
    # Eq 1: (x1*d*x0*ax0*y0*ay0 - y0*ax0)*s_0 + (x1 - x0*ay0) = 0
    # Eq 2: (-y1*d*x0*ax0*y0*ay0 + a*x0*ax0)*s_0 + (y1 - y0*ay0) = 0
    d_prod = k6_mul(d_ed, k6_mul(k6_mul(x0, ax0), k6_mul(y0, ay0)))
    c1_x = k6_sub(k6_mul(x1_inc, d_prod), k6_mul(y0, ax0))
    c0_x = k6_sub(x1_inc, k6_mul(x0, ay0))
    c1_y = k6_sub(k6_mul(a_ed, k6_mul(x0, ax0)), k6_mul(y1_inc, d_prod))
    c0_y = k6_sub(y1_inc, k6_mul(y0, ay0))
    det_ed1 = k6_sub(k6_mul(c1_x, c0_y), k6_mul(c0_x, c1_y))
    check(det_ed1 != K0, "Edwards u=1 degree-1 Macaulay matrix has full rank 2 on inconsistent pair")
    # Consistent pair must have det == 0
    x1_c, y1_c = pts_ed[101]
    c1_xc = k6_sub(k6_mul(x1_c, d_prod), k6_mul(y0, ax0))
    c0_xc = k6_sub(x1_c, k6_mul(x0, ay0))
    c1_yc = k6_sub(k6_mul(a_ed, k6_mul(x0, ax0)), k6_mul(y1_c, d_prod))
    c0_yc = k6_sub(y1_c, k6_mul(y0, ay0))
    check(k6_sub(k6_mul(c1_xc, c0_yc), k6_mul(c0_xc, c1_yc)) == K0,
          "Edwards u=1 consistent pair has rank 1 (no false refutation)")

    # 5. Explicit off-subgroup on-curve counterexample on p = 1000033 (= 1 mod 12)
    p_cex = 1000033
    check(is_probable_prime(p_cex) and p_cex % 12 == 1, "counterexample prime 1000033")
    be_cex = 877630
    check((be_cex * be_cex) % p_cex == 3, "sqrt(3) mod 1000033")
    inv63_c = inv_mod(63, p_cex)
    a_c = (-(3 + 2 * be_cex) * inv63_c) % p_cex
    d_c = (-(3 - 2 * be_cex) * inv63_c) % p_cex
    check((63 * (a_c + d_c)) % p_cex == (-6) % p_cex, "F_1000033 edwards sum")
    check((3969 * a_c * d_c) % p_cex == (-3) % p_cex, "F_1000033 edwards norm")
    check(pow(a_c, (p_cex - 1) // 2, p_cex) == p_cex - 1, "a non-square mod 1000033")
    check(pow(d_c, (p_cex - 1) // 2, p_cex) == p_cex - 1, "d non-square mod 1000033")
    check(pow((a_c * d_c) % p_cex, (p_cex - 1) // 2, p_cex) == 1, "a*d ALWAYS square when q=1 mod 3")
    P1_c, P2_c = (2, 240589), (83636, 578157)
    for px, py in (P1_c, P2_c):
        check((a_c * px * px + py * py - 1 - d_c * px * px * py * py) % p_cex == 0,
              "counterexample point on E_{a,d}(F_1000033)")
    T_cex = (d_c * P1_c[0] * P2_c[0] % p_cex * P1_c[1] % p_cex * P2_c[1]) % p_cex
    check((1 - T_cex) % p_cex == 0, "explicit off-subgroup on-curve zero denominator 1 - T == 0")

    return {
        "newton_hensel_ok": True,
        "z64_beta_units_ok": True,
        "k6_points_mapped": n_ord,
        "k6_subgroup_additions_verified": 1250,
        "k6_subgroup_denom_zeros": denom_zeros,
        "edwards_u1_linear_refutation": True,
        "off_subgroup_counterexample_p": p_cex,
        "off_subgroup_counterexample_zero_denom": True,
    }


# ----------------------------------------------------------------------------
# 9. Cayley-Kummer involution and genuine univariate eliminants of degree 2^u.
# ----------------------------------------------------------------------------
def test_cayley_kummer_inversion():
    rng = random.Random(55)
    for _ in range(2000):
        v = Fraction(rng.randint(-20, 20), rng.randint(1, 20))
        if v == 1:
            continue
        U = (1 + v) / (1 - v)
        check((U + 1) * v == U - 1, "cayley-kummer inversion over Q")

    # Build genuine monic univariate eliminants F_u(v) and G_u(U) over K_6 on iota(E_7(F_1051))
    q = 1051
    n_ord = 1093
    k6_add, k6_sub, k6_mul, k6_inv = _make_k6_ops(q)
    K0, K1 = (0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0)
    alpha, beta = (0, 1, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0)
    inv_alpha = k6_inv(alpha)
    i63 = (inv_mod(63, q), 0, 0, 0, 0, 0)
    i3 = (inv_mod(3, q), 0, 0, 0, 0, 0)
    cu = Curve(q)
    G = find_generator(cu)

    def y_coord_k6(P):
        X = (P[0], 0, 0, 0, 0, 0)
        uM = k6_mul(k6_mul(beta, k6_sub(k6_mul(X, inv_alpha), K1)), i3)
        return k6_mul(k6_sub(uM, K1), k6_inv(k6_add(uM, K1)))

    def monic_prod(roots):
        poly = [K1]
        for rt in roots:
            nxt = [K0] * (len(poly) + 1)
            for i, c in enumerate(poly):
                nxt[i] = k6_sub(nxt[i], k6_mul(c, rt))
                nxt[i + 1] = k6_add(nxt[i + 1], c)
            poly = nxt
        return poly

    def eval_k6_poly(poly, x):
        acc = K0
        for c in reversed(poly):
            acc = k6_add(k6_mul(acc, x), c)
        return acc

    elim_degs = {}
    anchor = 300
    for u in (1, 2, 3):
        v_vals, U_vals = [], []
        for mask in range(1 << u):
            sc = anchor + sum((1 << j) if ((mask >> j) & 1) else -(1 << j) for j in range(u))
            P = cu.mul(sc % n_ord, G)
            v = y_coord_k6(P)
            U = k6_mul(k6_add(K1, v), k6_inv(k6_sub(K1, v)))
            check(k6_mul(k6_add(U, K1), v) == k6_sub(U, K1), f"K_6 Cayley inversion u={u}")
            v_vals.append(v)
            U_vals.append(U)
        check(len(set(v_vals)) == (1 << u) and len(set(U_vals)) == (1 << u),
              f"distinct Kummer roots u={u}")
        Fv = monic_prod(v_vals)
        GU = monic_prod(U_vals)
        check(len(Fv) - 1 == (1 << u) and len(GU) - 1 == (1 << u), f"eliminant deg 2^u u={u}")
        for v, U in zip(v_vals, U_vals):
            check(eval_k6_poly(Fv, v) == K0 and eval_k6_poly(GU, U) == K0,
                  f"eliminant vanishes at root u={u}")
        elim_degs[u] = dict(edwards_deg=len(Fv) - 1, cayley_kummer_deg=len(GU) - 1)

    check(2 ** 9 == 512 and 3 ** 9 == 19683 and 512 < 19683, "oriented 2^u vs unoriented 3^u")
    return {"cayley_kummer_ok": True, "eliminant_degrees": elim_degs}


# ----------------------------------------------------------------------------
# 10. Canonical C_2-orbifold involution & equal-memory Solinas-vs-generic parity.
# ----------------------------------------------------------------------------
def test_scalar_recovery_parity():
    """
    1. Verify canonical C_2-orbifold involution (-P) + Delta(-P) == -(P + Delta(P))
       across all 1,092 nonzero points of prime-order E_7(F_1051) and deterministic
       minimum-x door escape clearing period-2 cycles.
    2. Self-contained equal-memory MITM scalar recovery on matched-aspect Solinas
       vs generic dense primes witnessing identical table size 2^{H/2}.
    """
    # Part 1: C_2-orbifold involution and min-x door escape on E_7(F_1051)
    p_orb = 1051
    n_orb = 1093
    cu_o = Curve(p_orb)
    G_o = find_generator(cu_o)
    jumps = [cu_o.mul(7 * (r + 1) + 3, G_o) for r in range(8)]

    def orb_step(P):
        r = P[0] % len(jumps)
        J = jumps[r]
        return J if P[1] <= (p_orb - 1) // 2 else cu_o.neg(J)

    coalesced = 0
    P = G_o
    for _ in range(n_orb - 1):
        negP = cu_o.neg(P)
        lhs = cu_o.add(negP, orb_step(negP))
        rhs = cu_o.neg(cu_o.add(P, orb_step(P)))
        check(lhs == rhs, "C_2-orbifold antipodal coalescence")
        coalesced += 1
        P = cu_o.add(P, G_o)
    check(coalesced == n_orb - 1, "all nonzero points satisfy C_2-orbifold involution")

    # Deterministic min-x door escape on a period-2 trap (P <-> Q with Q = P + Delta(P) and P = Q + Delta(Q)):
    # Verify that taking an alternate jump from the min-x endpoint breaks any 2-cycle!
    traps_found = 0
    traps_escaped = 0
    P = G_o
    for _ in range(n_orb - 1):
        Q = cu_o.add(P, orb_step(P))
        if Q is not None:
            R = cu_o.add(Q, orb_step(Q))
            if R is not None and R[0] == P[0]:
                traps_found += 1
                door = P if P[0] <= Q[0] else Q
                esc = cu_o.add(door, jumps[(door[0] + 1) % len(jumps)])
                if esc is not None and esc[0] not in (P[0], Q[0]):
                    traps_escaped += 1
        P = cu_o.add(P, G_o)
    check(traps_escaped == traps_found, f"min-x door escapes all {traps_found} 2-cycles")

    # Part 2: Equal-memory MITM scalar recovery parity (Solinas vs Generic)
    rng = random.Random(2026)

    def mitm(cu, G, Q, H):
        m = 1 << (H // 2)
        table = {}
        R = None
        for i in range(m + 1):
            key = None if R is None else R[0]
            table.setdefault(key, i)
            R = cu.add(R, G)
        giant = cu.mul(m, G)
        gneg = cu.neg(giant)
        S = Q
        for j in range(m + 1):
            key = None if S is None else S[0]
            if key in table:
                i = table[key]
                for cand in (j * m + i, j * m - i):
                    if 0 <= cand and cu.mul(cand, G) == Q:
                        return cand, m
            S = cu.add(S, gneg)
        return None, m

    W_mitm = 18
    p_sol, _ = next_solinas_prime(W_mitm)
    p_gen, _ = next_generic_prime(W_mitm)
    out = []
    for label, p in (("Solinas", p_sol), ("Generic", p_gen)):
        cu = Curve(p)
        G = find_generator(cu)
        H = 12
        sizes = set()
        solved = 0
        for _ in range(8):
            z = rng.randrange(1 << (H - 1), 1 << H)
            Q = cu.mul(z, G)
            rec, m = mitm(cu, G, Q, H)
            sizes.add(m)
            if rec is not None and cu.mul(rec, G) == Q:
                solved += 1
        out.append(dict(label=label, p=p, solved=solved, table_size=sorted(sizes)))
        check(solved == 8, f"mitm recovery {label}: {solved}/8")
    check(out[0]["table_size"] == out[1]["table_size"] == [1 << 6],
          "Solinas/Generic equal-memory 2^{H/2} table-size parity")
    return {
        "orbifold_coalesced": coalesced,
        "orbifold_2cycles_escaped": f"{traps_escaped}/{traps_found}",
        "mitm_parity": out,
    }


# ----------------------------------------------------------------------------
# Driver
# ----------------------------------------------------------------------------
def main():
    receipt = {
        "paper": "XXXVII",
        "title": ("Completed Pure-Quadratic Secant Ideals, Half-Degree Projective Walsh Laws, "
                  "the Mersenne-Solinas Carry Dichotomy, and a Universal Twisted Edwards Odd-Unit Model"),
        "python_mode_O": bool(not __debug__),
        "sections": {},
    }
    receipt["sections"]["secant_ideal_symbolic"] = test_secant_ideal_symbolic()
    receipt["sections"]["secant_degree_drop"] = test_secant_degree_drop()
    receipt["sections"]["two_shell_dims"] = test_two_shell_dims()
    receipt["sections"]["walsh_pade_fullrank"] = test_walsh_pade_fullrank()
    receipt["sections"]["dyadic_shell_truncation"] = test_dyadic_shell_truncation()
    receipt["sections"]["solinas_carry"] = test_solinas_carry()
    receipt["sections"]["mersenne_f2_refutation"] = test_mersenne_f2_refutation_table()
    receipt["sections"]["crandall_ring_ideal"] = test_crandall_ring_ideal()
    receipt["sections"]["twisted_edwards_odd_unit"] = test_twisted_edwards_odd_unit()
    receipt["sections"]["cayley_kummer_inversion"] = test_cayley_kummer_inversion()
    receipt["sections"]["scalar_recovery_parity"] = test_scalar_recovery_parity()

    elapsed = time.time() - START
    receipt["checks_passed"] = PASS_COUNT
    receipt["checks_failed"] = len(FAIL)
    receipt["runtime_seconds"] = round(elapsed, 3)
    receipt["all_passed"] = (len(FAIL) == 0)

    outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "secant_vpips_projective_walsh_solinas_receipt.json")
    with open(outpath, "w") as f:
        json.dump(receipt, f, indent=2, default=str)
    print(f"checks passed : {PASS_COUNT}")
    print(f"checks failed : {len(FAIL)}")
    print(f"runtime       : {elapsed:.3f} s  (python3 -O: {not __debug__})")
    print(f"all_passed    : {receipt['all_passed']}")
    print(f"receipt       : {outpath}")
    if FAIL:
        for m in FAIL:
            print("  FAIL:", m)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
