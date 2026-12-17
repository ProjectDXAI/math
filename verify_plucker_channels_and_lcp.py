#!/usr/bin/env python3
"""
Deterministic Certificate Verifier for Standalone Paper II:
Compound Plucker Contraction for Division-Free Resultants, Bipartite Separation Rank
of Dynamical Channels, and Rank-2 Cauchy-Loewner Linear Complementarity.

Compatible with `python3 -O` (uses explicit RuntimeError checks rather than assert).
"""

import json
import random
import sympy as sp


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Certificate verification failed: {msg}")


class MulCounterRing:
    """Wrapper counting exact non-scalar ring multiplications."""

    def __init__(self, val, counter: list, mod: int | None = None):
        self.v = val % mod if (mod is not None and isinstance(val, int)) else val
        self.c = counter
        self.mod = mod

    def _wrap(self, val):
        return MulCounterRing(val, self.c, self.mod)

    def __add__(self, other):
        ov = other.v if isinstance(other, MulCounterRing) else other
        return self._wrap(self.v + ov)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        ov = other.v if isinstance(other, MulCounterRing) else other
        return self._wrap(self.v - ov)

    def __rsub__(self, other):
        return self._wrap(other - self.v)

    def __neg__(self):
        return self._wrap(-self.v)

    def __mul__(self, other):
        if isinstance(other, MulCounterRing):
            self.c[0] += 1
            return self._wrap(self.v * other.v)
        return self._wrap(self.v * other)


def pivot_wedge(a, b):
    p, q, d = {}, {}, {}
    for i in range(1, len(a)):
        p[i] = a[i] * (b[0] + b[i])
        q[i] = (a[0] + a[i]) * b[i]
        d[i, 0] = p[i] - q[i]
    for i in range(2, len(a)):
        for j in range(1, i):
            d[i, j] = (a[i] - a[j]) * (b[0] + b[i] + b[j]) - p[i] + p[j]
    return d


def expose_shared(x, y, p, q):
    z = x[0] - x[1]
    w = y[0] - y[1]
    d = {(1, 0): p - q}
    t = {1: p}
    for i in (2, 3):
        t[i] = x[i] * (w + y[i])
        d[i, 0] = t[i] - (z + x[i]) * y[i]
        for j in range(1, i):
            d[i, j] = (x[i] - x[j]) * (w + y[i] + y[j]) - t[i] + t[j]
        d[i, 0] = d[i, 0] + d[i, 1]
    return d


def res44_26muls(a, b):
    """26-multiplication division-free monic quartic resultant over any commutative ring."""
    d0 = pivot_wedge(a, b)
    p, q, r, s, t, u = (d0[i, j] for i, j in ((1, 0), (2, 0), (3, 0), (2, 1), (3, 1), (3, 2)))
    x, y, z, w = (b[i] - a[i] for i in range(4))
    e, f, h = r + s, t + x, u + y
    m = x * f
    n = q * z
    d = expose_shared((q, x, p, r), (f, z, r, h), m, n)
    B = d[2, 0]
    H = -d[3, 2]
    E = d[2, 1]
    L = -d[3, 0]
    S = n - m
    G = d[3, 1]
    k = x - z
    a1 = e * (k + y)
    b1 = y * (k + w)
    I = (e - f) * (x + y) - a1 + m
    J = (y - f) * (x + w) - b1 + m
    K = (y - e) * (k + w + y) - b1 + a1
    return (B - E) * (J + G) - (H - S) * (K + S) + (G - E) * (I - L)


def res54_30muls(a, b):
    """30-multiplication division-free monic quintic-quartic resultant over any commutative ring."""
    t = a[4] - b[3]
    h = [a[i] - (b[i - 1] if i else 0) - t * b[i] for i in range(4)]
    return res44_26muls(b, [c + d for c, d in zip(b, h)])


def verify_resultants() -> dict:
    # 1. Exact gate counts and symbolic polynomial identity over Z[a_0..a_3, b_0..b_3]
    X = sp.Symbol("X")
    a_sym = sp.symbols("a0 a1 a2 a3")
    b_sym = sp.symbols("b0 b1 b2 b3")
    cnt44 = [0]
    a_wrapped = [MulCounterRing(s, cnt44) for s in a_sym]
    b_wrapped = [MulCounterRing(s, cnt44) for s in b_sym]
    c26_expr = sp.expand(res44_26muls(a_wrapped, b_wrapped).v)
    require(cnt44[0] == 26, f"Expected 26 multiplications for Res_4,4, got {cnt44[0]}")

    P4 = X**4 + sum(a_sym[i] * X**i for i in range(4))
    Q4 = X**4 + sum(b_sym[i] * X**i for i in range(4))
    sylv44 = sp.expand(sp.resultant(P4, Q4, X))
    require(sp.expand(c26_expr - sylv44) == 0, "Symbolic Z polynomial mismatch on Res_4,4")
    n_terms_44 = len(sp.Poly(c26_expr, *a_sym, *b_sym).terms())
    require(n_terms_44 == 219, f"Expected 219 integer terms in monic Res_4,4, got {n_terms_44}")

    # 2. Explicit 10-indeterminate degree-4 compound Plucker ideal syzygy:
    # det(M_Bez_signed_02) - C_26 == (G + J) * I012 + (I - L) * I023
    ps, qs, rs, ss, ts, us, xs, ys, zs, ws = sp.symbols("p q r s t u x y z w")
    es, fs, hs = rs + ss, ts + xs, us + ys
    M_bez = sp.Matrix([
        [ps, qs, rs, xs],
        [qs, es, fs, ys],
        [rs, fs, hs, zs],
        [xs, ys, zs, ws],
    ])
    # Laplace expansion taking rows (0, 2) against (1, 3): det(M_Bez) - C_26 == (G + J)*I012 + (I - L)*I023
    bez_det = sp.expand(M_bez.det())
    B = ps * fs - qs * rs
    H = ps * hs - rs * rs
    E = ps * zs - xs * rs
    L = qs * hs - rs * fs
    S = qs * zs - xs * fs
    G = rs * zs - xs * hs
    I = es * zs - fs * ys
    K = -(es * ws - ys * ys)
    J = -(fs * ws - ys * zs)
    c3_expr = sp.expand((B - E) * (J + G) - (H - S) * (K + S) + (G - E) * (I - L))
    I012 = zs * ps - ys * qs + xs * ss
    I023 = ws * qs - zs * rs + xs * us
    ideal_diff = sp.expand(bez_det - c3_expr - ((G + J) * I012 + (I - L) * I023))
    require(ideal_diff == 0, "10-variable degree-4 compound Plucker ideal syzygy failed")

    # 3. Exhaustive F_2 polynomial-GCD verification on all 256 monic (4,4) pairs and all 512 monic (5,4) pairs
    def f2_poly_gcd_nontrivial(pa_bits: list[int], pb_bits: list[int]) -> bool:
        a = sum(b << i for i, b in enumerate(pa_bits)) | (1 << len(pa_bits))
        b = sum(b << i for i, b in enumerate(pb_bits)) | (1 << len(pb_bits))
        while b:
            da, db = a.bit_length() - 1, b.bit_length() - 1
            if da >= db:
                a ^= b << (da - db)
            else:
                a, b = b, a
        return a > 1

    f2_44_zeros = 0
    for mask in range(256):
        af = [(mask >> i) & 1 for i in range(4)]
        bf = [(mask >> (4 + i)) & 1 for i in range(4)]
        val = res44_26muls(af, bf) & 1
        has_common = f2_poly_gcd_nontrivial(af, bf)
        require((val == 0) == has_common, f"F_2 Res_4,4 mismatch at mask={mask}")
        if val == 0:
            f2_44_zeros += 1

    f2_54_zeros = 0
    for mask in range(512):
        af5 = [(mask >> i) & 1 for i in range(5)]
        bf4 = [(mask >> (5 + i)) & 1 for i in range(4)]
        val54 = res54_30muls(af5, bf4) & 1
        has_common54 = f2_poly_gcd_nontrivial(af5, bf4)
        require((val54 == 0) == has_common54, f"F_2 Res_5,4 mismatch at mask={mask}")
        if val54 == 0:
            f2_54_zeros += 1

    a5_sym = sp.symbols("p0 p1 p2 p3 p4")
    cnt54 = [0]
    res54_test = res54_30muls(
        [MulCounterRing(i + 2, cnt54) for i in range(5)],
        [MulCounterRing(2 * i + 1, cnt54) for i in range(4)],
    )
    require(cnt54[0] == 30, f"Expected 30 multiplications for Res_5,4, got {cnt54[0]}")

    rng = random.Random(20261217)
    mod64 = 1 << 64
    p_gold = (1 << 64) - (1 << 32) + 1
    for _ in range(64):
        av = [rng.randint(-50, 50) for _ in range(5)]
        bv = [rng.randint(-50, 50) for _ in range(4)]
        P5 = X**5 + sum(av[i] * X**i for i in range(5))
        Q4n = X**4 + sum(bv[i] * X**i for i in range(4))
        exact = int(sp.resultant(P5, Q4n, X))
        got_z = res54_30muls(av, bv)
        require(got_z == exact, "Res_5,4 integer mismatch")
        got_u64 = res54_30muls([x % mod64 for x in av], [x % mod64 for x in bv]) % mod64
        require(got_u64 == (exact % mod64), "Res_5,4 Z/2^64Z mismatch")
        got_gold = res54_30muls([x % p_gold for x in av], [x % p_gold for x in bv]) % p_gold
        require(got_gold == (exact % p_gold), "Res_5,4 Goldilocks-64 mismatch")

    return {
        "res44_nonscalar_muls": 26,
        "res44_symbolic_Z_terms": n_terms_44,
        "compound_plucker_10var_syzygy_verified": True,
        "res44_F2_exhaustive_pairs": 256,
        "res44_F2_common_factor_pairs": f2_44_zeros,
        "res54_F2_exhaustive_pairs": 512,
        "res54_F2_common_factor_pairs": f2_54_zeros,
        "res54_nonscalar_muls": 30,
        "res54_Z_Z2_64_Goldilocks_checked": 64,
    }


def mod_rank(rows: list[list[int]], p: int) -> int:
    if not rows or not rows[0]:
        return 0
    m = len(rows)
    n = len(rows[0])
    mat = [[x % p for x in r] for r in rows]
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][col], p - 2, p)
        row_r = mat[r]
        for j in range(col, n):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(m):
            if i != r and mat[i][col] != 0:
                factor = mat[i][col]
                row_i = mat[i]
                for j in range(col, n):
                    row_i[j] = (row_i[j] - factor * row_r[j]) % p
        r += 1
        if r == m:
            break
    return r


def poly_mul_mod(a: list[int], b: list[int], p: int) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % p
    return out


def verify_dynamical_channels() -> dict:
    p_bb = 2013265921  # BabyBear-31: 15 * 2^27 + 1 (2-adic order 2^27)

    # 1. Root-of-unity geometric cycle collapse on K(u, v) = 1 + u^2 v^2:
    # At width w = 2^s + 1 (e.g., w = 65 and w = 257), geometric step r of order 2(w - 1)
    # gives exact 2-slot separated rank 6 and 4-slot separated rank 10 (vs w + 1 = 258 for step 5).
    g_prim = 31  # primitive root mod BabyBear-31
    for w in (65, 257):
        order = 2 * (w - 1)
        r_cyc = pow(g_prim, (p_bb - 1) // order, p_bb)
        require(pow(r_cyc, order, p_bb) == 1 and pow(r_cyc, order // 2, p_bb) == p_bb - 1, "Bad root order")

        # Evaluate separated rank across left x-samples and right slot samples
        xs = [pow(7, i + 1, p_bb) for i in range(24)]
        rng = random.Random(100 + w)
        ys2 = [(rng.randrange(1, p_bb), rng.randrange(1, p_bb)) for _ in range(24)]
        ys4 = [tuple(rng.randrange(1, p_bb) for _ in range(4)) for _ in range(24)]

        mat2_cyc = []
        mat2_step5 = []
        for x in xs:
            row_c, row_5 = [], []
            for y0, y1 in ys2:
                pc, p5 = 1, 1
                rt, s5t = 1, 1
                for t in range(w):
                    yt = y0 if (t & 1) == 0 else y1
                    uc = (rt * x) % p_bb
                    u5 = (s5t * x) % p_bb
                    pc = (pc * (1 + uc * uc % p_bb * yt % p_bb * yt % p_bb)) % p_bb
                    p5 = (p5 * (1 + u5 * u5 % p_bb * yt % p_bb * yt % p_bb)) % p_bb
                    rt = (rt * r_cyc) % p_bb
                    s5t = (s5t * 5) % p_bb
                row_c.append(pc)
                row_5.append(p5)
            mat2_cyc.append(row_c)
            mat2_step5.append(row_5)

        mat4_cyc = []
        for x in xs:
            row4 = []
            for yvec in ys4:
                pc, rt = 1, 1
                for t in range(w):
                    yt = yvec[t & 3]
                    uc = (rt * x) % p_bb
                    pc = (pc * (1 + uc * uc % p_bb * yt % p_bb * yt % p_bb)) % p_bb
                    rt = (rt * r_cyc) % p_bb
                row4.append(pc)
            mat4_cyc.append(row4)

        rk2 = mod_rank(mat2_cyc, p_bb)
        rk4 = mod_rank(mat4_cyc, p_bb)
        rk_ctrl = mod_rank(mat2_step5, p_bb)
        require(rk2 == 6, f"Expected 2-slot cycle rank 6 at w={w}, got {rk2}")
        require(rk4 == 10, f"Expected 4-slot cycle rank 10 at w={w}, got {rk4}")
        require(rk_ctrl == 24, f"Expected full 24x24 sample rank on step-5 control, got {rk_ctrl}")

    # 2. Ritt integrability separation: all 6 quadratic maps u_{t+1} = u_t^2 + c
    # (integrable c in {0, -2} and generic c in {1, -1, 3, 5}) saturate full 2-slot right capacity
    # (floor(w/2)*delta + 1)*(ceil(w/2)*delta + 1) at width w = 5, delta = 2 (capacity (4+1)*(6+1) = 35).
    w_q, delta_q = 5, 2
    right_cap = ((w_q // 2) * delta_q + 1) * (((w_q + 1) // 2) * delta_q + 1)
    require(right_cap == 35, "Bad right capacity")
    quad_ranks = {}
    rng = random.Random(777)
    xs_q = [rng.randrange(2, p_bb - 2) for _ in range(50)]
    ys_q = [(rng.randrange(1, p_bb), rng.randrange(1, p_bb)) for _ in range(50)]
    for c_val in (0, -2, 1, -1, 3, 5):
        mat_q = []
        for x in xs_q:
            u_seq = [x]
            for _ in range(w_q - 1):
                u_seq.append((u_seq[-1] * u_seq[-1] + c_val) % p_bb)
            row = []
            for y0, y1 in ys_q:
                prod = 1
                for t in range(w_q):
                    yt = y0 if (t & 1) == 0 else y1
                    term = (1 + u_seq[t] * yt) % p_bb
                    prod = (prod * pow(term, delta_q, p_bb)) % p_bb
                row.append(prod)
            mat_q.append(row)
        rk = mod_rank(mat_q, p_bb)
        require(rk == right_cap, f"Quadratic map c={c_val} failed full 2-slot capacity 35: got {rk}")
        quad_ranks[str(c_val)] = rk

    # 3. Four-slot Dickson channel partial-cycle loss formula at odd widths w in {3, 5, 7, 9, 11, 13, 15, 17}
    def euler_phi(n: int) -> int:
        res, m = n, n
        d = 2
        while d * d <= m:
            if m % d == 0:
                while m % d == 0:
                    m //= d
                res -= res // d
            d += 1
        if m > 1:
            res -= res // m
        return res

    def divisor_tau(n: int) -> int:
        return sum(1 for d in range(1, n + 1) if n % d == 0)

    def dickson_loss4_formula(w: int, d: int) -> int:
        s = w % 4
        m = (w - s) // 4
        bw = m if s == 1 else (w + 1) // 2 + 1 - divisor_tau(w + 1)
        ts = s * (s + 1) // 2
        extra = 0
        if m > 0:
            for n in range(3, 4 * m + 1):
                if (4 * m) % n == 0:
                    extra += max(0, euler_phi(n) // 2 - 1 - d * ts)
        return bw + extra

    # Verify exact width-17 non-constant loss (6, 5, 4) across powers d = 1, 2, 3!
    loss_w17 = [dickson_loss4_formula(17, d) for d in (1, 2, 3)]
    require(loss_w17 == [6, 5, 4], f"Expected width-17 4-slot losses [6, 5, 4], got {loss_w17}")

    # Direct exact rank verification on Dickson polynomials D_i(x) for w in {3, 5, 7, 9, 11, 13, 15, 17}, d = 1
    for w in (3, 5, 7, 9, 11, 13, 15, 17):
        n_deg = w * (w + 1) // 2
        expected_rank = n_deg + 1 - dickson_loss4_formula(w, 1)
        # Sample (n_deg + 12) distinct x values and 4-slot y tuples mod BabyBear-31
        m_samp = n_deg + 12
        xs_d = [(i + 3) % p_bb for i in range(m_samp)]
        ys_d = [tuple(rng.randrange(1, p_bb) for _ in range(4)) for _ in range(m_samp)]
        mat_d = []
        for x in xs_d:
            # D_0 = 2, D_1 = x, D_i = x * D_{i-1} - D_{i-2}
            D = [2, x]
            for i in range(2, w + 1):
                D.append((x * D[-1] - D[-2]) % p_bb)
            row = []
            for yvec in ys_d:
                prod = 1
                for i in range(1, w + 1):
                    prod = (prod * (1 + yvec[(i - 1) & 3] * D[i])) % p_bb
                row.append(prod)
            mat_d.append(row)
        rk_d = mod_rank(mat_d, p_bb)
        require(rk_d == expected_rank, f"Dickson 4-slot rank mismatch at w={w}, d=1: got {rk_d} vs {expected_rank}")

    return {
        "cycle_rank_collapse_w65_w257": {"two_slot": 6, "four_slot": 10},
        "ritt_quadratic_w5_d2_ranks": quad_ranks,
        "dickson_4slot_w17_losses_d1_d2_d3": loss_w17,
        "dickson_4slot_exact_minor_widths_verified": [3, 5, 7, 9, 11, 13, 15, 17],
    }


def dense_ppt(M: list[list[int]], p_idx: int, mod: int) -> list[list[int]]:
    n = len(M)
    mpp_inv = pow(M[p_idx][p_idx], mod - 2, mod)
    out = [[0] * n for _ in range(n)]
    out[p_idx][p_idx] = mpp_inv
    for j in range(n):
        if j != p_idx:
            out[p_idx][j] = (-mpp_inv * M[p_idx][j]) % mod
    for i in range(n):
        if i != p_idx:
            out[i][p_idx] = (M[i][p_idx] * mpp_inv) % mod
    for i in range(n):
        if i != p_idx:
            for j in range(n):
                if j != p_idx:
                    out[i][j] = (M[i][j] - M[i][p_idx] * mpp_inv % mod * M[p_idx][j]) % mod
    return out


def verify_cauchy_loewner_hlcp() -> dict:
    p_mod = 2013265921
    n = 16
    alpha = [100 + 3 * i for i in range(n)]
    beta = [500 + 5 * j for j in range(n)]
    # Rank-2 regularized Cauchy-Loewner matrix: M_{ij} = (g_{i,0} h_{j,0} + g_{i,1} h_{j,1}) / (alpha_i - beta_j)
    # Specifically C_{ij} + 1 = 1/(alpha_i - beta_j) + 1 = ((1 + alpha_i)*1 + 1*(-beta_j)) / (alpha_i - beta_j)
    G = [[(1 + alpha[i]) % p_mod, 1] for i in range(n)]
    H = [[1, (-beta[j]) % p_mod] for j in range(n)]

    def materialize(a_vec, b_vec, G_mat, H_mat):
        M = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                num = (G_mat[i][0] * H_mat[j][0] + G_mat[i][1] * H_mat[j][1]) % p_mod
                den = (a_vec[i] - b_vec[j]) % p_mod
                M[i][j] = (num * pow(den, p_mod - 2, p_mod)) % p_mod
        return M

    M_dense = materialize(alpha, beta, G, H)
    pivots = [0, 3, 7, 11, 2, 9, 14, 5, 7, 0]
    for p_idx in pivots:
        M_dense = dense_ppt(M_dense, p_idx, p_mod)
        # O(n) Rank-2 Generator PPT update matching CauchyLoewnerHLCP.lean Blocks 1..4!
        k_pp = ((G[p_idx][0] * H[p_idx][0] + G[p_idx][1] * H[p_idx][1])
                * pow((alpha[p_idx] - beta[p_idx]) % p_mod, p_mod - 2, p_mod)) % p_mod
        k_pp_inv = pow(k_pp, p_mod - 2, p_mod)
        k_ip = [0] * n
        k_pj = [0] * n
        for i in range(n):
            if i != p_idx:
                num = (G[i][0] * H[p_idx][0] + G[i][1] * H[p_idx][1]) % p_mod
                k_ip[i] = (num * pow((alpha[i] - beta[p_idx]) % p_mod, p_mod - 2, p_mod)) % p_mod
        for j in range(n):
            if j != p_idx:
                num = (G[p_idx][0] * H[j][0] + G[p_idx][1] * H[j][1]) % p_mod
                k_pj[j] = (num * pow((alpha[p_idx] - beta[j]) % p_mod, p_mod - 2, p_mod)) % p_mod

        gp0, gp1 = G[p_idx]
        hp0, hp1 = H[p_idx]
        for i in range(n):
            if i != p_idx:
                G[i] = [
                    (G[i][0] - k_ip[i] * k_pp_inv % p_mod * gp0) % p_mod,
                    (G[i][1] - k_ip[i] * k_pp_inv % p_mod * gp1) % p_mod,
                ]
        for j in range(n):
            if j != p_idx:
                H[j] = [
                    (H[j][0] - k_pj[j] * k_pp_inv % p_mod * hp0) % p_mod,
                    (H[j][1] - k_pj[j] * k_pp_inv % p_mod * hp1) % p_mod,
                ]
        G[p_idx] = [(-gp0 * k_pp_inv) % p_mod, (-gp1 * k_pp_inv) % p_mod]
        H[p_idx] = [hp0 * k_pp_inv % p_mod, hp1 * k_pp_inv % p_mod]
        alpha[p_idx], beta[p_idx] = beta[p_idx], alpha[p_idx]

        M_from_gen = materialize(alpha, beta, G, H)
        require(M_from_gen == M_dense, f"Rank-2 PPT generator mismatch after pivot {p_idx}")

    return {
        "n": n,
        "chained_ppt_pivots_verified": len(pivots),
        "exact_rank2_displacement_preserved": True,
    }


def main() -> None:
    out = {
        "resultants_26_and_30_muls": verify_resultants(),
        "dynamical_channel_ranks": verify_dynamical_channels(),
        "cauchy_loewner_rank2_ppt": verify_cauchy_loewner_hlcp(),
        "status": "ALL_PLUCKER_CHANNELS_AND_LCP_CERTIFICATES_PASSED",
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
