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

    # 1b. Verify exact expanded Z-term counts for all 6 monic degree pairs in Table 2
    expected_terms = {(2, 2): 7, (3, 2): 13, (3, 3): 34, (4, 3): 76, (4, 4): 219, (5, 4): 549}
    verified_table2_terms = {}
    for (dm, dn), exp_t in expected_terms.items():
        as_t = sp.symbols(f"ta0:{dm}")
        bs_t = sp.symbols(f"tb0:{dn}")
        Pm = X**dm + sum(as_t[i] * X**i for i in range(dm))
        Qn = X**dn + sum(bs_t[i] * X**i for i in range(dn))
        nt = len(sp.Poly(sp.expand(sp.resultant(Pm, Qn, X)), *as_t, *bs_t).terms())
        require(nt == exp_t, f"Table 2 term count mismatch for ({dm},{dn}): got {nt} vs {exp_t}")
        verified_table2_terms[f"({dm},{dn})"] = nt

    # 1c. Exact F_2[a, b] formal-polynomial rank (43/45) & coset polar ranks (8, 8, 8, 6) on the 9-wire interface
    vars8 = a_sym + b_sym
    D_s = {(i, j): sp.expand(a_sym[i] * b_sym[j] - a_sym[j] * b_sym[i]) for i in range(4) for j in range(i)}
    p_w, q_w, r_w, s_w, t_w, u_w = D_s[1, 0], D_s[2, 0], D_s[3, 0], D_s[2, 1], D_s[3, 1], D_s[3, 2]
    x_w, y_w, z_w, w_w = [b_sym[i] - a_sym[i] for i in range(4)]
    e_w, f_w, h_w = r_w + s_w, t_w + x_w, u_w + y_w
    wires9 = [
        sp.expand(p_w * f_w - q_w * r_w),
        sp.expand(p_w * h_w - r_w * r_w),
        sp.expand(p_w * z_w - x_w * r_w),
        sp.expand(q_w * h_w - r_w * f_w),
        sp.expand(q_w * z_w - x_w * f_w),
        sp.expand(r_w * z_w - x_w * h_w),
        sp.expand(e_w * z_w - f_w * y_w),
        sp.expand(-(f_w * w_w - y_w * z_w)),
        sp.expand(-(e_w * w_w - y_w * y_w)),
    ]
    pairs9 = [(i, j) for i in range(9) for j in range(i, 9)]
    mon_sets = [
        frozenset(mon for mon, c in sp.Poly(wires9[i] * wires9[j], *vars8, modulus=2).terms() if c % 2 == 1)
        for i, j in pairs9
    ]
    all_mons = sorted(set().union(*mon_sets))
    mon_idx = {m: idx for idx, m in enumerate(all_mons)}
    f2_basis: dict[int, tuple[int, int]] = {}
    f2_null: list[int] = []
    for idx, ms in enumerate(mon_sets):
        cur = 0
        for m in ms:
            cur |= 1 << mon_idx[m]
        comb = 1 << idx
        while cur:
            lb = cur.bit_length() - 1
            if lb in f2_basis:
                bv, bc = f2_basis[lb]
                cur ^= bv
                comb ^= bc
            else:
                f2_basis[lb] = (cur, comb)
                break
        else:
            f2_null.append(comb)
    require(len(f2_basis) == 43 and len(f2_null) == 2, f"Expected F_2 9-wire rank 43/45, got {len(f2_basis)}/45")
    pair9_idx = {pr: idx for idx, pr in enumerate(pairs9)}
    c26_qmask = 0
    # Wires ordered (B, H, E, L, S, G, I, J, K) -> indices 0..8
    for wi, wj in [(0, 7), (0, 5), (2, 7), (2, 5), (1, 8), (1, 4), (4, 8), (4, 4), (5, 6), (5, 3), (2, 6), (2, 3)]:
        pi, pj = (wi, wj) if wi <= wj else (wj, wi)
        c26_qmask ^= 1 << pair9_idx[(pi, pj)]
    polar_ranks = []
    for b0 in (0, 1):
        for b1 in (0, 1):
            qm = c26_qmask ^ (f2_null[0] if b0 else 0) ^ (f2_null[1] if b1 else 0)
            pmat = [0] * 9
            for idx, (wi, wj) in enumerate(pairs9):
                if ((qm >> idx) & 1) and wi != wj:
                    pmat[wi] |= 1 << wj
                    pmat[wj] |= 1 << wi
            pb: dict[int, int] = {}
            for row in pmat:
                cur = row
                while cur:
                    lb = cur.bit_length() - 1
                    if lb in pb:
                        cur ^= pb[lb]
                    else:
                        pb[lb] = cur
                        break
            polar_ranks.append(len(pb))
    polar_ranks.sort(reverse=True)
    require(polar_ranks == [8, 8, 8, 6], f"Expected F_2 coset polar ranks [8, 8, 8, 6], got {polar_ranks}")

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
        "table2_monic_Z_terms_verified": verified_table2_terms,
        "f2_9wire_formal_poly_rank": f"{len(f2_basis)}/45",
        "f2_9wire_coset_polar_ranks": polar_ranks,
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

    # 2. Ritt integrability separation: verify exact small-width exceptions at w in {3, 4}
    #    ((3,3)=22/28, (4,2)=24/25, (4,3)=40/49) and full 2-slot capacity at w in {5, 6}, delta in {1, 2, 3}
    #    across all six quadratic parameters c in {0, -2, 1, -1, 3, 5}.
    quad_ranks = {}
    rng = random.Random(777)
    expected_quad = {
        (3, 1): 6, (3, 2): 15, (3, 3): 22,
        (4, 1): 9, (4, 2): 24, (4, 3): 40,
        (5, 1): 12, (5, 2): 35, (5, 3): 70,
        (6, 1): 16, (6, 2): 49, (6, 3): 100,
    }
    for (w_q, delta_q), exp_rk in expected_quad.items():
        m_samp = exp_rk + 12
        xs_q = [rng.randrange(2, p_bb - 2) for _ in range(m_samp)]
        ys_q = [(rng.randrange(1, p_bb), rng.randrange(1, p_bb)) for _ in range(m_samp)]
        c_map = {}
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
            require(rk == exp_rk, f"Quadratic map c={c_val} at w={w_q}, d={delta_q}: got {rk}, expected {exp_rk}")
            c_map[str(c_val)] = rk
        quad_ranks[f"w={w_q},d={delta_q}"] = c_map

    # 3. Four-slot Dickson channel partial-cycle loss formula across ALL 24 BabyBear cases
    #    (odd widths w in {3, 5, 7, 9, 11, 13, 15, 17}, powers d in {1, 2, 3}) + Eq. (11) 18-term Laurent relation!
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

    loss_w17 = [dickson_loss4_formula(17, d) for d in (1, 2, 3)]
    require(loss_w17 == [6, 5, 4], f"Expected width-17 4-slot losses [6, 5, 4], got {loss_w17}")

    # Direct exact rank verification on Dickson polynomials D_i(x) across all 24 pairs (w <= 17, d in {1, 2, 3})
    dickson_24_verified = 0
    for w in (3, 5, 7, 9, 11, 13, 15, 17):
        for d_pow in (1, 2, 3):
            n_deg = d_pow * w * (w + 1) // 2
            expected_rank = n_deg + 1 - dickson_loss4_formula(w, d_pow)
            m_samp = n_deg + 4
            xs_d = [(i + 3) % p_bb for i in range(m_samp)]
            ys_d = [tuple(rng.randrange(1, p_bb) for _ in range(4)) for _ in range(m_samp)]
            mat_d = []
            for x in xs_d:
                D = [2, x]
                for i in range(2, w + 1):
                    D.append((x * D[-1] - D[-2]) % p_bb)
                row = []
                for yvec in ys_d:
                    prod = 1
                    for i in range(1, w + 1):
                        prod = (prod * pow(1 + yvec[(i - 1) & 3] * D[i], d_pow, p_bb)) % p_bb
                    row.append(prod)
                mat_d.append(row)
            rk_d = mod_rank(mat_d, p_bb)
            require(rk_d == expected_rank, f"Dickson 4-slot rank mismatch at w={w}, d={d_pow}: got {rk_d} vs {expected_rank}")
            dickson_24_verified += 1

    # Verify Eq. (11) 18-term Laurent obstruction at infinity over Z[y0, y1][q]/(q^36) for delta = 2, all odd w >= 35
    y0_s, y1_s = sp.symbols("y0_l y1_l")
    q_coeffs = [sp.Integer(1)] + [sp.Integer(0)] * 35
    for i in range(1, 36):
        yi_s = y0_s if (i - 1) % 2 == 0 else y1_s
        for _ in range(2):
            nxt_q = [sp.Integer(0)] * 36
            for deg_k in range(36):
                if q_coeffs[deg_k] == 0:
                    continue
                nxt_q[deg_k] = sp.expand(nxt_q[deg_k] + q_coeffs[deg_k])
                if deg_k + i < 36:
                    nxt_q[deg_k + i] = sp.expand(nxt_q[deg_k + i] + q_coeffs[deg_k] * yi_s)
                if deg_k + 2 * i < 36:
                    nxt_q[deg_k + 2 * i] = sp.expand(nxt_q[deg_k + 2 * i] + q_coeffs[deg_k])
            q_coeffs = nxt_q
    c_laurent = [-828, -632, 516, 384, -328, -252, 218, 128, -120, -51, 52, 32, -32, -14, 18, 0, -4, 1]
    laurent_sum = sp.expand(sum(c_laurent[j] * q_coeffs[2 * j + 1] for j in range(18)))
    require(laurent_sum == 0, "Eq. (11) 18-term Laurent obstruction failed over Z[y0, y1]")

    return {
        "cycle_rank_collapse_w65_w257": {"two_slot": 6, "four_slot": 10},
        "ritt_quadratic_w3_to_w6_d1_to_d3_ranks": quad_ranks,
        "dickson_4slot_w17_losses_d1_d2_d3": loss_w17,
        "dickson_4slot_24_cases_w3_to_w17_d1_to_d3_verified": dickson_24_verified,
        "dickson_eq11_18term_laurent_Z_verified": True,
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

    pivots = [0, 3, 7, 11, 2, 9, 14, 5, 7, 0]

    def run_chained_ppt(a_init, b_init, G_init, H_init, label):
        a_v, b_v = list(a_init), list(b_init)
        G_m, H_m = [r[:] for r in G_init], [r[:] for r in H_init]
        M_d = materialize(a_v, b_v, G_m, H_m)
        for p_idx in pivots:
            M_d = dense_ppt(M_d, p_idx, p_mod)
            k_pp = ((G_m[p_idx][0] * H_m[p_idx][0] + G_m[p_idx][1] * H_m[p_idx][1])
                    * pow((a_v[p_idx] - b_v[p_idx]) % p_mod, p_mod - 2, p_mod)) % p_mod
            k_pp_inv = pow(k_pp, p_mod - 2, p_mod)
            k_ip = [0] * n
            k_pj = [0] * n
            for i in range(n):
                if i != p_idx:
                    num = (G_m[i][0] * H_m[p_idx][0] + G_m[i][1] * H_m[p_idx][1]) % p_mod
                    k_ip[i] = (num * pow((a_v[i] - b_v[p_idx]) % p_mod, p_mod - 2, p_mod)) % p_mod
            for j in range(n):
                if j != p_idx:
                    num = (G_m[p_idx][0] * H_m[j][0] + G_m[p_idx][1] * H_m[j][1]) % p_mod
                    k_pj[j] = (num * pow((a_v[p_idx] - b_v[j]) % p_mod, p_mod - 2, p_mod)) % p_mod
            gp0, gp1 = G_m[p_idx]
            hp0, hp1 = H_m[p_idx]
            for i in range(n):
                if i != p_idx:
                    G_m[i] = [
                        (G_m[i][0] - k_ip[i] * k_pp_inv % p_mod * gp0) % p_mod,
                        (G_m[i][1] - k_ip[i] * k_pp_inv % p_mod * gp1) % p_mod,
                    ]
            for j in range(n):
                if j != p_idx:
                    H_m[j] = [
                        (H_m[j][0] - k_pj[j] * k_pp_inv % p_mod * hp0) % p_mod,
                        (H_m[j][1] - k_pj[j] * k_pp_inv % p_mod * hp1) % p_mod,
                    ]
            G_m[p_idx] = [(-gp0 * k_pp_inv) % p_mod, (-gp1 * k_pp_inv) % p_mod]
            H_m[p_idx] = [hp0 * k_pp_inv % p_mod, hp1 * k_pp_inv % p_mod]
            a_v[p_idx], b_v[p_idx] = b_v[p_idx], a_v[p_idx]
            M_g = materialize(a_v, b_v, G_m, H_m)
            require(M_g == M_d, f"Rank-<=2 PPT generator mismatch ({label}) after pivot {p_idx}")

    # 1. Ordinary regularized Cauchy: C_{ij} + 1 = ((1 + alpha_i)*1 + 1*(-beta_j)) / (alpha_i - beta_j)
    run_chained_ppt(alpha, beta, G, H, "ordinary_cauchy")

    # 2. Generalized Loewner + 1: (w_i - z_j)/(alpha_i - beta_j) + 1 = ((w_i + alpha_i)*1 + 1*(-z_j - beta_j)) / (alpha_i - beta_j)
    w_vec = [17 + 7 * i for i in range(n)]
    z_vec = [29 + 11 * j for j in range(n)]
    G_loew = [[(w_vec[i] + alpha[i]) % p_mod, 1] for i in range(n)]
    H_loew = [[1, (-z_vec[j] - beta[j]) % p_mod] for j in range(n)]
    M_loew_init = materialize(alpha, beta, G_loew, H_loew)
    for i in range(n):
        for j in range(n):
            exp_ij = (((w_vec[i] - z_vec[j]) * pow((alpha[i] - beta[j]) % p_mod, p_mod - 2, p_mod)) + 1) % p_mod
            require(M_loew_init[i][j] == exp_ij, "Generalized Loewner + 1 generator check failed")
    run_chained_ppt(alpha, beta, G_loew, H_loew, "generalized_loewner")

    return {
        "n": n,
        "chained_ppt_pivots_verified_ordinary_and_loewner": len(pivots),
        "exact_rank_le_2_displacement_preserved": True,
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
