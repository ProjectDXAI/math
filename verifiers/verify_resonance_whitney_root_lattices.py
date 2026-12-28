#!/usr/bin/env python3
r"""Deterministic exact mathematical verifier for Paper XXV:
Arithmetic Whitney Numbers of the Resonance Arrangement and Sharp Root-Lattice Bounds.

Executes cleanly under `python3 -O` in < 60 seconds with zero external dependencies
beyond the Python standard library. Performs:
  1. Two independent counting algorithms for all rank-2, rank-3, and rank-4 primitive
     Plucker-height Stirling coefficients a^(m)_{h, j} (sharing basic exact-integer
     determinant and support primitives):
       - Engine A: Direct spanning-support enumeration over {0,1}^m \ {0} (zero orbit
         shortcuts) with exact rational polytope P(S) basis counting b(S).
       - Engine B: Compressed-flat coordinate-isomorphism classification and pure-integer
         automorphism orbit counting k! / |Aut_{Sym_k}(F)| (zero division by b(S)).
  2. Engine D (reproducible rank-5 initial Sym_5-orbit enumeration): Exhaustive BFS
     over Sym_5 orbits of E_5 = {0,1}^5 \ {0} of sizes k = 5, 6, 7, confirming exact
     candidate orbit counts (2,160 / 8,035 / 26,195), exact spanning orbit counts
     (1,153 / 6,532 / 24,417), and recomputing all 15 initial rank-5 Stirling
     coefficients a^(5)_{h,6}, a^(5)_{h,7}, a^(5)_{h,8} from scratch in exact rational
     arithmetic (yielding W_5(6) = 28,875 and W_5(7) = 4,735,983).
  3. Engine C: Direct ambient-dimension primitive Plucker subspace enumeration for 12
     small (n, m) pairs (including n = 6, m = 5 -> 28,875 flats) and Stirling evaluation
     checks across all 21 Table-2 dimension-rank pairs (20 saved benchmark histograms
     plus W_5(6), through W_4(8) = 34,837,761 and W_5(7) = 4,735,983).
  4. Structural extremal-support verification: consecutive-ones interval supports S_int^(m)
     for m = 2..6 (unimodular Heller cutoff C(m+1, 2) + 1) and K_5-star duality of the
     5 Hadamard-3 bases in E_4 (30 minimum P_3 u K_2 edge covers -> a^(4)_{2,13} = 598,752,000).
  5. Exact Cauchy-Binet + matroid basis-exchange verification of det(Lambda)^2 >= c + 1
     across 3,500 generated trials (3,476 full-rank rank-c sublattices of A_{r-1}) plus
     20 coordinate A_c sharpness witnesses and coordinate-A_c equality rigidity.
  6. Exhaustive exact integer verification of the sharp 4-block discrete cubic inequality
     N_M(S) <= (3/4) M^2 (M - delta) across all 249,999 pairs (M, S) for 2 <= M <= 500
     (unique optimum 3/4 at (M, S) = (2, 2)), polynomial convolution checks, and 1,000
     crossing 4-block integer-shift quotient-fiber LP-dual and integrality-gap checks.
  7. Exact deep-hole & coordinate-A*_d identities (r = 2..30, d = 1..29) paired with
     numerical floating-point randomized-rounding witness checks of rho(P_W Z^r)^2 <=
     min(r/12, d/6) across 180 rational subspaces W subset 1^perp (5,400 target points).
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import json
import math
import operator
from pathlib import Path
import random
import time

VERIFIER_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = VERIFIER_DIR / "resonance_whitney_root_lattices_receipt.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def stirling2(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0:
        return 1 if n == 0 else 0
    total = 0
    for i in range(k + 1):
        term = math.comb(k, i) * (i ** n)
        if (k - i) & 1:
            total -= term
        else:
            total += term
    return total // math.factorial(k)


# Reference tables for cross-checking both independent engines
EXPECTED_RANK2 = {1: {3: 1, 4: 3}}
EXPECTED_RANK3 = {
    1: {4: 1, 5: 19, 6: 135, 7: 360, 8: 0},
    2: {4: 0, 5: 16, 6: 120, 7: 480, 8: 840},
}
EXPECTED_RANK4 = {
    1: {
        5: 1, 6: 80, 7: 2505, 8: 41265, 9: 378000, 10: 1708560,
        11: 1814400, 12: 0, 13: 0, 14: 0, 15: 0, 16: 0,
    },
    2: {
        5: 0, 6: 255, 7: 11820, 8: 248850, 9: 3165960, 10: 26709480,
        11: 144244800, 12: 439084800, 13: 598752000, 14: 0, 15: 0, 16: 0,
    },
    3: {
        5: 0, 6: 275, 7: 8250, 8: 171150, 9: 2637600, 10: 30844800,
        11: 273067200, 12: 1796256000, 13: 8482320000, 14: 27243216000,
        15: 54486432000, 16: 54486432000,
    },
}

EXPECTED_RANK5_INITIAL = {
    1: {6: 1, 7: 286, 8: 28945},
    2: {6: 0, 7: 2411, 8: 420840},
    3: {6: 0, 7: 7761, 8: 1098510},
    4: {6: 0, 7: 9036, 8: 1568070},
    5: {6: 0, 7: 9360, 8: 811440},
}

# All 20 benchmark (n, m) histograms (ambient dimension n of E_n = {0,1}^n \ {0})
BENCHMARK_20_HISTOGRAMS: list[tuple[int, int, dict[int, int]]] = [
    (3, 2, {1: 9}),
    (4, 2, {1: 55}),
    (5, 2, {1: 285}),
    (6, 2, {1: 1351}),
    (7, 2, {1: 6069}),
    (8, 2, {1: 26335}),
    (9, 2, {1: 111645}),
    (10, 2, {1: 465751}),
    (11, 2, {1: 1921029}),
    (4, 3, {1: 29, 2: 16}),
    (5, 3, {1: 485, 2: 360}),
    (6, 3, {1: 6205, 2: 5240}),
    (7, 3, {1: 67641, 2: 63000}),
    (8, 3, {1: 663369, 2: 680736}),
    (9, 3, {1: 6040525, 2: 6872040}),
    (5, 4, {1: 95, 2: 255, 3: 275}),
    (6, 4, {1: 4325, 2: 17175, 3: 14025}),
    (7, 4, {1: 133735, 2: 647640, 3: 475300}),
    (8, 4, {1: 3239481, 2: 18260130, 3: 13338150}),
    (7, 5, {1: 37219, 2: 488348, 3: 1315818, 4: 1821078, 5: 1073520}),
]


def det_int_small(mat: list[list[int]]) -> int:
    """Exact integer determinant for m x m matrices (m <= 6) via Bareiss elimination."""
    m = len(mat)
    if m == 1:
        return mat[0][0]
    if m == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    if m == 3:
        a, b, c = mat[0], mat[1], mat[2]
        return (
            a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0])
        )
    if m == 4:
        a, b, c, d = mat[0], mat[1], mat[2], mat[3]
        m01 = c[0] * d[1] - c[1] * d[0]
        m02 = c[0] * d[2] - c[2] * d[0]
        m03 = c[0] * d[3] - c[3] * d[0]
        m12 = c[1] * d[2] - c[2] * d[1]
        m13 = c[1] * d[3] - c[3] * d[1]
        m23 = c[2] * d[3] - c[3] * d[2]
        return (
            (a[0] * b[1] - a[1] * b[0]) * m23
            - (a[0] * b[2] - a[2] * b[0]) * m13
            + (a[0] * b[3] - a[3] * b[0]) * m12
            + (a[1] * b[2] - a[2] * b[1]) * m03
            - (a[1] * b[3] - a[3] * b[1]) * m02
            + (a[2] * b[3] - a[3] * b[2]) * m01
        )
    a = [row[:] for row in mat]
    sign = 1
    prev = 1
    for k in range(m - 1):
        if a[k][k] == 0:
            swap_r = -1
            for r in range(k + 1, m):
                if a[r][k] != 0:
                    swap_r = r
                    break
            if swap_r == -1:
                return 0
            a[k], a[swap_r] = a[swap_r], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                a[i][j] = (a[i][j] * piv - a[i][k] * a[k][j]) // prev
            a[i][k] = 0
        prev = piv
    return sign * a[m - 1][m - 1]


def adjugate_int(mat: list[list[int]]) -> tuple[int, list[list[int]]]:
    """Return (det(M), adj(M)) such that M^{-1} = adj(M) / det(M)."""
    m = len(mat)
    d = det_int_small(mat)
    if d == 0:
        return 0, []
    adj = [[0] * m for _ in range(m)]
    for r in range(m):
        for c in range(m):
            sub = [[mat[rr][cc] for cc in range(m) if cc != c] for rr in range(m) if rr != r]
            cof = det_int_small(sub) if m > 1 else 1
            if (r + c) & 1:
                cof = -cof
            adj[c][r] = cof
    return d, adj


def engine_a_raw_support_enumeration(m: int) -> dict[int, dict[int, int]]:
    """Engine A: Direct raw subset scan over ALL 2^(2^m - 1) - 1 nonempty subsets of E_m
    (zero Sym_m orbit grouping), computing H(S) and rational polytope basis count b(S)."""
    num_vecs = (1 << m) - 1
    vecs = list(range(1, 1 << m))

    # Precompute all C(2^m - 1, m) nonsingular m-tuples and global rational dual universe
    basis_masks: list[int] = []
    basis_dets: list[int] = []
    cand_set: set[tuple[int, tuple[int, ...]]] = set()

    for idxs in itertools.combinations(range(num_vecs), m):
        mat = [[(vecs[idx] >> r) & 1 for idx in idxs] for r in range(m)]
        d, adj = adjugate_int(mat)
        if d == 0:
            continue
        bmask = 0
        for idx in idxs:
            bmask |= 1 << idx
        basis_masks.append(bmask)
        basis_dets.append(abs(d))
        for umask in range(1, 1 << m):
            u = [(umask >> j) & 1 for j in range(m)]
            num = [sum(u[j] * adj[j][i] for j in range(m)) for i in range(m)]
            g = math.gcd(abs(d), *[abs(x) for x in num])
            dd = d // g
            nn = [x // g for x in num]
            if dd < 0:
                dd = -dd
                nn = [-x for x in nn]
            cand_set.add((dd, tuple(nn)))

    cands = sorted(cand_set)
    lcm_den = 1
    for dd, _ in cands:
        lcm_den = math.lcm(lcm_den, dd)

    cand_valid_mask: list[int] = []
    cand_scaled_vec: list[list[int]] = []
    for dd, nn in cands:
        vm = 0
        for idx, s in enumerate(vecs):
            dot = sum(nn[r] * ((s >> r) & 1) for r in range(m))
            if dot == 0 or dot == dd:
                vm |= 1 << idx
        cand_valid_mask.append(vm)
        scale = lcm_den // dd
        cand_scaled_vec.append([x * scale for x in nn])

    max_h = {2: 1, 3: 2, 4: 3}[m]
    acc: dict[int, dict[int, Fraction]] = {
        h: {j: Fraction(0) for j in range(m + 1, (1 << m) + 1)} for h in range(1, max_h + 1)
    }
    m_fact = math.factorial(m)
    factorials = [math.factorial(k) for k in range(num_vecs + 1)]

    # Raw exhaustive scan over all 2^(2^m - 1) subsets (no orbit shortcut!)
    for smask in range(1, 1 << num_vecs):
        k = smask.bit_count()
        if k < m:
            continue
        g = 0
        mx = 0
        for bm, bd in zip(basis_masks, basis_dets):
            if (smask & bm) == bm:
                if bd > mx:
                    mx = bd
                g = bd if g == 0 else math.gcd(g, bd)
                if g == 1 and mx == max_h:
                    break
        if mx == 0:
            continue
        h = mx // g
        ps = [cand_scaled_vec[ci] for ci, vm in enumerate(cand_valid_mask) if (vm & smask) == smask]
        if len(ps) == m:
            ub = 1
        else:
            ub = 0
            for comb in itertools.combinations(ps, m):
                if det_int_small(list(comb)) != 0:
                    ub += 1
        b_s = m_fact * ub
        acc[h][k + 1] += Fraction(factorials[k], b_s)

    out: dict[int, dict[int, int]] = {}
    for h, row in acc.items():
        out[h] = {}
        for j, val in row.items():
            require(val.denominator == 1, f"Non-integral Stirling coefficient at m={m}, h={h}, j={j}: {val}")
            out[h][j] = int(val.numerator)
    return out


def engine_b_compressed_flat_isomorphism(m: int) -> tuple[dict[int, dict[int, int]], dict[str, int]]:
    """Engine B: Completely independent pure-integer compressed-flat classification.
    Groups spanning column supports S subset E_m into full compressed-flat orbits
    {S(B) : B ordered binary basis of F(S)} without dividing by b(S), directly computes
    the coordinate-permutation automorphism group size |Aut_{Sym_k}(F)| as the number
    of ordered binary bases of F whose column set equals S, and sums the exact integers
    k! // |Aut_{Sym_k}(F)| over Sym_k-isomorphism classes of compressed flats!"""
    num_vecs = (1 << m) - 1
    vecs = list(range(1, 1 << m))
    max_h = {2: 1, 3: 2, 4: 3}[m]

    # Collect all spanning supports by size k
    spanning_by_k: dict[int, set[int]] = {k: set() for k in range(m, num_vecs + 1)}
    height_of: dict[int, int] = {}
    first_basis_of: dict[int, tuple[int, ...]] = {}

    basis_list: list[tuple[int, int, tuple[int, ...]]] = []
    for idxs in itertools.combinations(range(num_vecs), m):
        mat = [[(vecs[idx] >> r) & 1 for idx in idxs] for r in range(m)]
        d = abs(det_int_small(mat))
        if d > 0:
            bm = 0
            for idx in idxs:
                bm |= 1 << idx
            basis_list.append((bm, d, tuple(vecs[idx] for idx in idxs)))

    for smask in range(1, 1 << num_vecs):
        k = smask.bit_count()
        if k < m:
            continue
        g = 0
        mx = 0
        fb: tuple[int, ...] | None = None
        for bm, bd, bcols in basis_list:
            if (smask & bm) == bm:
                if fb is None:
                    fb = bcols
                if bd > mx:
                    mx = bd
                g = bd if g == 0 else math.gcd(g, bd)
        if mx > 0 and fb is not None:
            h = mx // g
            spanning_by_k[k].add(smask)
            height_of[smask] = h
            first_basis_of[smask] = fb

    coeffs: dict[int, dict[int, int]] = {
        h: {j: 0 for j in range(m + 1, (1 << m) + 1)} for h in range(1, max_h + 1)
    }
    iso_classes_by_kh: dict[str, int] = {}
    perms_m = list(itertools.permutations(range(m)))

    for k in range(m, num_vecs + 1):
        k_fact = math.factorial(k)
        unvisited = set(spanning_by_k[k])
        while unvisited:
            seed = min(unvisited)
            h = height_of[seed]
            cols = [vecs[idx] for idx in range(num_vecs) if (seed >> idx) & 1]
            # Construct the explicit compressed flat F subset {0, 1}^k \ {0}
            fb = first_basis_of[seed]
            bmat = [[(c >> r) & 1 for c in fb] for r in range(m)]
            bd, badj = adjugate_int(bmat)
            flat_rows: list[tuple[int, ...]] = []
            for umask in range(1, 1 << m):
                u = [(umask >> j) & 1 for j in range(m)]
                num = [sum(u[j] * badj[j][i] for j in range(m)) for i in range(m)]
                row: list[int] = []
                ok = True
                for c in cols:
                    dot = sum(num[r] * ((c >> r) & 1) for r in range(m))
                    if dot == 0:
                        row.append(0)
                    elif dot == bd:
                        row.append(1)
                    else:
                        ok = False
                        break
                if ok:
                    flat_rows.append(tuple(row))

            # Enumerate all ordered binary bases B = (r_{i_1}, ..., r_{i_m}) of flat_rows
            support_orbit: set[int] = set()
            aut_count = 0
            for r_comb in itertools.combinations(flat_rows, m):
                # Check rank m on first nonsingular k-column minor by testing column-set size == k and rank == m
                # Because flat_rows has rank m and k distinct nonzero columns, r_comb spans flat_rows
                # iff its k columns in {0, 1}^m are pairwise distinct, nonzero, and span Q^m!
                for perm in perms_m:
                    ord_rows = [r_comb[p] for p in perm]
                    cmask = 0
                    valid_cols = True
                    for c_idx in range(k):
                        v = 0
                        for r_i in range(m):
                            if ord_rows[r_i][c_idx]:
                                v |= 1 << r_i
                        if v == 0 or ((cmask >> (v - 1)) & 1):
                            valid_cols = False
                            break
                        cmask |= 1 << (v - 1)
                    if not valid_cols or cmask not in height_of:
                        continue
                    require(height_of[cmask] == h, f"Height mismatch inside compressed flat orbit: {height_of[cmask]} vs {h}")
                    support_orbit.add(cmask)
                    if cmask == seed:
                        aut_count += 1

            require(seed in support_orbit, "Seed support missing from its own compressed flat orbit")
            require(aut_count >= 1 and k_fact % aut_count == 0, f"Invalid automorphism count {aut_count} for k={k}")
            require(support_orbit.issubset(unvisited), "Compressed flat orbits failed to partition spanning supports")
            unvisited -= support_orbit

            coeffs[h][k + 1] += k_fact // aut_count
            key = f"k={k},h={h}"
            iso_classes_by_kh[key] = iso_classes_by_kh.get(key, 0) + 1

    return coeffs, iso_classes_by_kh


def direct_plucker_histogram(n: int, m: int) -> dict[int, int]:
    """Engine C: Direct ambient-dimension enumeration of rank-m flats of M(R_n) via
    canonical primitive Plucker vectors in Z^(C(n, m)) (zero Stirling formulas)."""
    vecs = [[(mask >> b) & 1 for b in range(n)] for mask in range(1, 1 << n)]
    col_subsets = list(itertools.combinations(range(n), m))

    # Special fast hyperplane normal path when m == n - 1 (C(n, n-1) == n!)
    seen: set[tuple[int, ...]] = set()
    hist: dict[int, int] = {}

    if m == n - 1:
        # Build from (n-2)-subspaces or direct combinations; for n=6, m=5, C(63, 5) = 7,028,847
        # Faster two-stage incremental wedge: deduplicate rank-(m-1) flats first, then wedge with 1 vector!
        prev_subs = list(itertools.combinations(range(n), n - 2))
        planes_m1: set[tuple[int, ...]] = set()
        # First get rank-3 in n=6: C(63, 3) = 39,711
        if n == 6 and m == 5:
            c3_subs = list(itertools.combinations(range(6), 3))
            p3_set: set[tuple[int, ...]] = set()
            for i0, i1, i2 in itertools.combinations(range(len(vecs)), 3):
                v0, v1, v2 = vecs[i0], vecs[i1], vecs[i2]
                pl3 = []
                g = 0
                for a, b, c in c3_subs:
                    d = (
                        v0[a] * (v1[b] * v2[c] - v1[c] * v2[b])
                        - v0[b] * (v1[a] * v2[c] - v1[c] * v2[a])
                        + v0[c] * (v1[a] * v2[b] - v1[b] * v2[a])
                    )
                    pl3.append(d)
                    if d:
                        g = abs(d) if g == 0 else math.gcd(g, abs(d))
                if g == 0:
                    continue
                sgn = 0
                norm3 = []
                for val in pl3:
                    q = val // g
                    if sgn == 0 and q != 0:
                        sgn = 1 if q > 0 else -1
                    norm3.append(q * sgn)
                p3_set.add(tuple(norm3))
            c3_idx = {sub: idx for idx, sub in enumerate(c3_subs)}
            c4_subs = list(itertools.combinations(range(6), 4))
            c4_exp = [
                (a, b, c, e, c3_idx[(b, c, e)], c3_idx[(a, c, e)], c3_idx[(a, b, e)], c3_idx[(a, b, c)])
                for (a, b, c, e) in c4_subs
            ]
            for m3 in p3_set:
                for v3 in vecs:
                    pl4 = []
                    g = 0
                    for a, b, c, e, i0, i1, i2, i3 in c4_exp:
                        val = -v3[a] * m3[i0] + v3[b] * m3[i1] - v3[c] * m3[i2] + v3[e] * m3[i3]
                        pl4.append(val)
                        if val:
                            g = abs(val) if g == 0 else math.gcd(g, abs(val))
                    if g == 0:
                        continue
                    sgn = 0
                    norm4 = []
                    for val in pl4:
                        q = val // g
                        if sgn == 0 and q != 0:
                            sgn = 1 if q > 0 else -1
                        norm4.append(q * sgn)
                    planes_m1.add(tuple(norm4))
            c4_idx = {sub: idx for idx, sub in enumerate(c4_subs)}
            c5_exp = [
                (
                    a, b, c, e, f,
                    c4_idx[(b, c, e, f)], c4_idx[(a, c, e, f)], c4_idx[(a, b, e, f)],
                    c4_idx[(a, b, c, f)], c4_idx[(a, b, c, e)],
                )
                for (a, b, c, e, f) in col_subsets
            ]
            for m4 in planes_m1:
                for v4 in vecs:
                    pl5 = []
                    g = 0
                    for a, b, c, e, f, i0, i1, i2, i3, i4 in c5_exp:
                        val = v4[a] * m4[i0] - v4[b] * m4[i1] + v4[c] * m4[i2] - v4[e] * m4[i3] + v4[f] * m4[i4]
                        pl5.append(val)
                        if val:
                            g = abs(val) if g == 0 else math.gcd(g, abs(val))
                    if g == 0:
                        continue
                    sgn = 0
                    dm = 0
                    norm5 = []
                    for val in pl5:
                        q = val // g
                        if sgn == 0 and q != 0:
                            sgn = 1 if q > 0 else -1
                        q *= sgn
                        norm5.append(q)
                        if abs(q) > dm:
                            dm = abs(q)
                    t5 = tuple(norm5)
                    if t5 not in seen:
                        seen.add(t5)
                        hist[dm] = hist.get(dm, 0) + 1
            return dict(sorted(hist.items()))

    for r_idxs in itertools.combinations(range(len(vecs)), m):
        rows = [vecs[i] for i in r_idxs]
        pl = []
        g = 0
        for c_sub in col_subsets:
            sub_mat = [[rows[ri][ci] for ci in c_sub] for ri in range(m)]
            val = det_int_small(sub_mat)
            pl.append(val)
            if val != 0:
                g = abs(val) if g == 0 else math.gcd(g, abs(val))
        if g == 0:
            continue
        sgn = 0
        dm = 0
        norm = []
        for val in pl:
            q = val // g
            if sgn == 0 and q != 0:
                sgn = 1 if q > 0 else -1
            q *= sgn
            norm.append(q)
            if abs(q) > dm:
                dm = abs(q)
        tup = tuple(norm)
        if tup not in seen:
            seen.add(tup)
            hist[dm] = hist.get(dm, 0) + 1
    return dict(sorted(hist.items()))


def verify_extremal_support_theorems() -> dict[str, object]:
    """Verify the all-rank consecutive-ones unimodular realization S_int^(m) for m = 2..6
    and the K_5-star duality of the 5 Hadamard-3 bases in E_4."""
    rng = random.Random(20262501)
    interval_records = []
    for m in range(2, 7):
        # Build consecutive-ones interval support S_int^(m) = {u_{a,b} : 0 <= a <= b < m}
        cols: list[list[int]] = []
        for a in range(m):
            for b in range(a, m):
                cols.append([1 if a <= i <= b else 0 for i in range(m)])
        require(len(cols) == m * (m + 1) // 2, f"Unexpected interval support size at m={m}")
        # Check identity submatrix u_{i,i} gives det = 1, and sample/exhaustive minors lie in {-1, 0, +1}
        if m <= 4:
            minor_it = itertools.combinations(range(len(cols)), m)
        else:
            minor_it = [tuple(sorted(rng.sample(range(len(cols)), m))) for _ in range(400)]
            # Always include standard basis indices
            diag_idxs = []
            idx = 0
            for a in range(m):
                diag_idxs.append(idx)
                idx += m - a
            minor_it.append(tuple(diag_idxs))
        mx = 0
        g = 0
        for sub in minor_it:
            mat = [[cols[c][r] for c in sub] for r in range(m)]
            d = abs(det_int_small(mat))
            require(d in (0, 1), f"Interval support minor outside {{-1,0,1}} at m={m}: {d}")
            if d > 0:
                mx = max(mx, d)
                g = d if g == 0 else math.gcd(g, d)
        require(mx == 1 and g == 1, f"Interval support failed H=1 at m={m}")
        # Verify P(S_int^(m)) \ {0} = {e_1, ..., e_m} (so b(S_int^(m)) = m!)
        valid_a = []
        for umask in range(1, 1 << m):
            a_vec = [(umask >> i) & 1 for i in range(m)]
            if all(sum(a_vec[i] * col[i] for i in range(m)) in (0, 1) for col in cols):
                valid_a.append(a_vec)
        require(len(valid_a) == m and all(sum(v) == 1 for v in valid_a),
                f"P(S_int^({m})) \\ {{0}} != standard basis")
        interval_records.append({
            "rank_m": m,
            "nonzero_support_size": len(cols),
            "stirling_top_index": len(cols) + 1,
            "ordered_bases_bS": math.factorial(m),
            "leading_stirling_coeff": math.factorial(len(cols)) // 2,
        })

    # Verify K_5-star duality of |det| = 3 quadruples in E_4
    vecs4 = list(range(1, 16))
    det3_quads: list[frozenset[int]] = []
    for q in itertools.combinations(vecs4, 4):
        mat = [[(c >> r) & 1 for c in q] for r in range(4)]
        if abs(det_int_small(mat)) == 3:
            det3_quads.append(frozenset(q))
    require(len(det3_quads) == 5, f"Expected 5 Hadamard-3 quadruples in E_4, found {len(det3_quads)}")

    # Verify every vector of weight 2 or 3 belongs to exactly 2 of the 5 quadruples (bijection with E(K_5)!)
    edge_map: dict[frozenset[int], int] = {}
    for v in vecs4:
        inc = frozenset(idx for idx, q in enumerate(det3_quads) if v in q)
        wt = v.bit_count()
        if wt in (1, 4):
            require(len(inc) == 0, f"Weight-{wt} vector {v} unexpectedly in Hadamard-3 quadruple")
        else:
            require(len(inc) == 2, f"Weight-{wt} vector {v} in {len(inc)} != 2 quadruples")
            edge_map[inc] = v
    require(len(edge_map) == 10, f"Expected 10 distinct K_5 edges, got {len(edge_map)}")

    # Enumerate all 3-subsets of E_4 whose removal destroys all 5 Hadamard-3 quadruples
    hitting_triples = []
    for trip in itertools.combinations(vecs4, 3):
        tset = set(trip)
        if all(bool(q & tset) for q in det3_quads):
            hitting_triples.append(trip)
    require(len(hitting_triples) == 30, f"Expected 30 minimal 3-vector hitting sets (P_3 u K_2), got {len(hitting_triples)}")

    return {
        "unimodular_interval_supports_m2_to_m6": interval_records,
        "rank4_hadamard3_quadruples": len(det3_quads),
        "rank4_k5_dual_edges_verified": len(edge_map),
        "rank4_minimal_3edge_covers_P3_union_K2": len(hitting_triples),
    }


def verify_theorem2_root_sublattice_det_floor() -> dict[str, object]:
    """Verify det(Lambda)^2 >= c + 1, constructive basis exchange (>= c + 1 nonzero minors),
    equality rigidity (det^2 == c + 1 => unimodular with c + 1 unit minors), and A_c sharpness."""
    rng = random.Random(20262502)
    lattices_checked = 0
    sharpness_witnesses = 0
    equality_rigidity_hits = 0

    # 1. Coordinate copies of A_c inside A_{c} (r = c + 1) for c = 1..20
    for c in range(1, 21):
        r = c + 1
        w_mat = [[1 if j == i else (-1 if j == i + 1 else 0) for j in range(r)] for i in range(c)]
        gram = [[sum(w_mat[a][t] * w_mat[b][t] for t in range(r)) for b in range(c)] for a in range(c)]
        det_sq = det_int_small(gram) if c <= 6 else round(abs(
            # exact Bareiss for arbitrary c
            (lambda m_in: (
                det_int_small(m_in)
            ))(gram)
        ))
        require(det_sq == c + 1, f"A_{c} Gram determinant {det_sq} != {c + 1}")
        sharpness_witnesses += 1

    # 2. 3,600 random and structured rank-c sublattices of A_{r-1} across r = 3..9, c = 1..r-1
    for r in range(3, 10):
        for c in range(1, r):
            trials = 100
            for t_idx in range(trials):
                w_mat = []
                for row_i in range(c):
                    if t_idx < 10 and row_i < c:
                        # Planted sparse root differences to hit equality det^2 == c + 1 frequently
                        v = [0] * r
                        v[row_i] = 1
                        v[row_i + 1] = -1
                    else:
                        v = [rng.randint(-3, 3) for _ in range(r - 1)]
                        v.append(-sum(v))
                    require(sum(v) == 0, "Row failed A_{r-1} zero-sum condition")
                    w_mat.append(v)

                # Compute all C(r, c) maximal minors exactly
                col_subs = list(itertools.combinations(range(r), c))
                minors: dict[tuple[int, ...], int] = {}
                first_nz: tuple[int, ...] | None = None
                for sub in col_subs:
                    sub_m = [[w_mat[ri][ci] for ci in sub] for ri in range(c)]
                    d = det_int_small(sub_m)
                    minors[sub] = d
                    if d != 0 and first_nz is None:
                        first_nz = sub
                if first_nz is None:
                    continue  # rank < c

                lattices_checked += 1
                sum_sq = sum(d * d for d in minors.values())
                gram = [[sum(w_mat[a][k] * w_mat[b][k] for k in range(r)) for b in range(c)] for a in range(c)]
                det_gram = det_int_small(gram)
                require(det_gram == sum_sq, f"Cauchy-Binet mismatch: {det_gram} != {sum_sq}")
                require(det_gram >= c + 1, f"Determinant floor violated: det^2={det_gram} < {c + 1}")

                # Verify constructive basis exchange from first_nz produces c distinct outside swaps!
                i0_set = set(first_nz)
                outside = [col for col in range(r) if col not in i0_set]
                exchanged_sets: set[tuple[int, ...]] = {first_nz}
                for pos_in_basis in range(c):
                    rem = [first_nz[idx] for idx in range(c) if idx != pos_in_basis]
                    found_swap = False
                    for l_col in outside:
                        cand_sub = tuple(sorted(rem + [l_col]))
                        if minors[cand_sub] != 0:
                            exchanged_sets.add(cand_sub)
                            found_swap = True
                            break
                    require(found_swap, f"Basis exchange failed at r={r}, c={c}, pos={pos_in_basis}")
                require(len(exchanged_sets) == c + 1, "Swapped c-subsets failed pairwise distinctness")

                nz_abs = [abs(d) for d in minors.values() if d != 0]
                require(len(nz_abs) >= c + 1, f"Fewer than c+1 nonzero minors: {len(nz_abs)} < {c + 1}")
                if det_gram == c + 1:
                    require(len(nz_abs) == c + 1 and all(v == 1 for v in nz_abs),
                            f"Equality rigidity violated: nz_abs={nz_abs}")
                    equality_rigidity_hits += 1

    return {
        "sublattices_verified": lattices_checked,
        "coordinate_Ac_sharpness_witnesses": sharpness_witnesses,
        "equality_rigidity_instances_verified": equality_rigidity_hits,
    }


def verify_theorem3_four_block_cubic_and_crossing_fibers() -> dict[str, object]:
    """Exhaustively verify N_M(S) <= (3/4) M^2 (M - delta) across all 249,999 pairs (M, S)
    for 2 <= M <= 500, verify polynomial convolution identity, and audit 1,000 crossing fibers."""
    # 1. Exact polynomial convolution check for 2 <= M <= 40
    conv_checks = 0
    for m_val in range(2, 41):
        poly = [1] * m_val
        p2 = [0] * (2 * m_val - 1)
        for i in range(m_val):
            for j in range(m_val):
                p2[i + j] += poly[i] * poly[j]
        p4 = [0] * (4 * m_val - 3)
        for i, vi in enumerate(p2):
            for j, vj in enumerate(p2):
                p4[i + j] += vi * vj
        for s_val in range(0, 2 * m_val - 1):
            closed = math.comb(s_val + 3, 3) - (4 * math.comb(s_val - m_val + 3, 3) if s_val >= m_val else 0)
            require(p4[s_val] == closed, f"Convolution mismatch at M={m_val}, S={s_val}: {p4[s_val]} != {closed}")
            conv_checks += 1

    # 2. Exhaustive exact rational/integer check for 2 <= M <= 500, 0 <= S <= 2M - 2 (249,999 pairs)
    pairs_checked = 0
    equality_pairs: list[tuple[int, int]] = []
    max_ratio = Fraction(0, 1)
    for m_val in range(2, 501):
        m2 = m_val * m_val
        for s_val in range(0, 2 * m_val - 1):
            n_ms = math.comb(s_val + 3, 3) - (4 * math.comb(s_val - m_val + 3, 3) if s_val >= m_val else 0)
            # M - delta = M - (M - 1 - S/2) = 1 + S/2 = (S + 2) / 2
            # Bound: (3/4) * M^2 * (S + 2) / 2 = 3 * M^2 * (S + 2) / 8
            lhs_8 = 8 * n_ms
            rhs_8 = 3 * m2 * (s_val + 2)
            require(lhs_8 <= rhs_8, f"4-block cubic bound violated at M={m_val}, S={s_val}")
            if lhs_8 == rhs_8:
                equality_pairs.append((m_val, s_val))
            rat = Fraction(2 * n_ms, m2 * (s_val + 2))
            if rat > max_ratio:
                max_ratio = rat
            pairs_checked += 1

    require(max_ratio == Fraction(3, 4), f"Expected max ratio 3/4, got {max_ratio}")
    require(equality_pairs == [(2, 2)], f"Expected unique equality at [(2, 2)], got {equality_pairs}")

    # 3. 1,000 crossing 4-block quotient fibers: LP dual, integrality gap <= 1/2, and M^2(M - sigma_R)_+
    rng = random.Random(20262503)
    fibers_checked = 0
    max_gap = Fraction(0, 1)
    max_fiber_ratio = Fraction(0, 1)
    for r, m_val in [(4, 9), (5, 8), (6, 7), (7, 6)]:
        ind_vecs = [v for v in itertools.product((0, 1), repeat=r) if 0 < sum(v) < r and v[0] == 0]
        trials = 0
        while trials < 250:
            v1, v2 = rng.sample(ind_vecs, 2)
            blocks: dict[tuple[int, int], list[int]] = {(0, 0): [], (1, 0): [], (0, 1): [], (1, 1): []}
            x = [rng.randint(0, m_val - 1) for _ in range(r)]
            for idx in range(r):
                blocks[(v1[idx], v2[idx])].append(x[idx])
            if any(len(vals) == 0 for vals in blocks.values()):
                continue  # focus strictly on 4-block crossing fibers
            trials += 1
            fibers_checked += 1

            s_blk = max(max(vals) - min(vals) for vals in blocks.values())
            a00, b00 = min(blocks[(0, 0)]), max(blocks[(0, 0)])
            a10, b10 = min(blocks[(1, 0)]), max(blocks[(1, 0)])
            a01, b01 = min(blocks[(0, 1)]), max(blocks[(0, 1)])
            a11, b11 = min(blocks[(1, 1)]), max(blocks[(1, 1)])
            d_plus = (b00 + b11) - (a10 + a01)
            d_minus = (b10 + b01) - (a00 + a11)

            sig_r = max(Fraction(s_blk, 1), Fraction(d_plus, 2), Fraction(d_minus, 2))
            sig_z = max(s_blk, (d_plus + 1) // 2, (d_minus + 1) // 2)

            # Brute-force check over half-integer (a, b) in (1/2) Z^2 and integer Z^2
            bf_r = Fraction(10**9, 1)
            bf_z = 10**9
            for a2 in range(-2 * m_val, 2 * m_val + 1):
                for b2 in range(-2 * m_val, 2 * m_val + 1):
                    shifted2 = [2 * x[i] - a2 * v1[i] - b2 * v2[i] for i in range(r)]
                    sp = Fraction(max(shifted2) - min(shifted2), 2)
                    if sp < bf_r:
                        bf_r = sp
                    if (a2 & 1) == 0 and (b2 & 1) == 0:
                        sp_i = (max(shifted2) - min(shifted2)) // 2
                        if sp_i < bf_z:
                            bf_z = sp_i
            require(sig_r == bf_r and sig_z == bf_z, f"LP dual mismatch: ({sig_r}, {sig_z}) vs ({bf_r}, {bf_z})")
            gap = Fraction(sig_z, 1) - sig_r
            require(gap in (Fraction(0, 1), Fraction(1, 2)), f"Unexpected integrality gap {gap}")
            if gap > max_gap:
                max_gap = gap

            # Exact fiber count #((x + span_Z(1, v1, v2)) cap [0, M-1]^r)
            cnt = 0
            lo11, hi11 = -a11, m_val - 1 - b11
            for c00 in range(-a00, m_val - b00):
                for c10 in range(-a10, m_val - b10):
                    for c01 in range(-a01, m_val - b01):
                        c11 = c10 + c01 - c00
                        if lo11 <= c11 <= hi11:
                            cnt += 1
            env = Fraction(m_val * m_val, 1) * max(Fraction(0, 1), Fraction(m_val, 1) - sig_r)
            require(Fraction(cnt, 1) <= env, f"Crossing fiber count {cnt} exceeded envelope {env}")
            if env > 0:
                fr = Fraction(cnt, 1) / env
                if fr > max_fiber_ratio:
                    max_fiber_ratio = fr

    return {
        "convolution_identities_checked": conv_checks,
        "cubic_pairs_exhaustively_verified": pairs_checked,
        "max_cubic_ratio": str(max_ratio),
        "unique_equality_pair": equality_pairs[0],
        "crossing_fibers_verified": fibers_checked,
        "max_integrality_gap": str(max_gap),
        "max_crossing_fiber_to_envelope_ratio": str(max_fiber_ratio),
    }


def gram_schmidt_float(rows: list[list[float]]) -> list[list[float]]:
    basis: list[list[float]] = []
    for r in rows:
        v = r[:]
        for q in basis:
            dot = sum(vi * qi for vi, qi in zip(v, q))
            v = [vi - dot * qi for vi, qi in zip(v, q)]
        nrm = math.sqrt(sum(vi * vi for vi in v))
        if nrm > 1e-10:
            basis.append([vi / nrm for vi in v])
    return basis


def verify_theorem4_projected_covering_radius() -> dict[str, object]:
    """Verify rho(P_W Z^r)^2 <= min(r/12, d/6) across 180 rational subspaces W subset 1^perp
    (5,400 target points) and compare against rho(A*_{r-1})^2 = (r^2 - 1)/(12 r) and A*_d."""
    rng = random.Random(20262504)

    # 1. Exact Conway-Sloane deep-hole formula check for r = 2..30 and coordinate A*_d witness
    for r in range(2, 31):
        num_sq = sum((2 * k - (r - 1)) ** 2 for k in range(r))
        require(3 * num_sq == r * (r * r - 1), f"Deep-hole sum identity failed at r={r}")
    for d in range(1, 30):
        rho_ad_sq = Fraction(d * (d + 2), 12 * (d + 1))
        require(Fraction(d, 12) < rho_ad_sq <= Fraction(d, 6), f"A*_{d} order-optimality sandwich failed")

    # 2. Subspace and target-point covering audit
    subspaces_tested = 0
    targets_tested = 0
    max_obs_over_bound = 0.0
    for r, d in [(4, 1), (4, 2), (5, 1), (5, 2), (6, 1), (6, 2), (6, 4), (8, 2), (8, 3), (10, 2), (10, 4), (12, 3)]:
        for _ in range(15):
            # Generate d linearly independent rational vectors in A_{r-1} subset 1^perp
            raw_rows: list[list[float]] = []
            for _j in range(d):
                v = [rng.randint(-3, 3) for _ in range(r - 1)]
                v.append(-sum(v))
                raw_rows.append([float(x) for x in v])
            u_basis = gram_schmidt_float(raw_rows)
            if len(u_basis) < d:
                continue
            subspaces_tested += 1
            # Projection matrix P_W = sum_{q in u_basis} q q^T; verify Tr(P_W) == d and P_W 1 == 0
            tr_pw = sum(sum(q[i] * q[i] for q in u_basis) for i in range(r))
            require(abs(tr_pw - d) < 1e-10, f"Tr(P_W) = {tr_pw} != {d}")
            for q in u_basis:
                require(abs(sum(q)) < 1e-10, "Basis vector failed orthogonality to 1")

            sq_bound = min(r / 12.0, d / 6.0)
            for _t in range(30):
                coeffs = [rng.uniform(-4.0, 4.0) for _ in range(d)]
                y = [sum(coeffs[j] * u_basis[j][i] for j in range(d)) for i in range(r)]
                best_sq = 1e18
                # Deterministic uniform 1-shift grid + randomized unbiased rounding samples
                for ti in range(48):
                    t_shift = (ti + 0.5) / 48.0
                    yt = [yi + t_shift for yi in y]
                    # Branch 1: nearest integer
                    err1 = [yti - round(yti) for yti in yt]
                    proj1_sq = sum(sum(q[i] * err1[i] for i in range(r)) ** 2 for q in u_basis)
                    if proj1_sq < best_sq:
                        best_sq = proj1_sq
                    # Branch 2: conditionally independent unbiased rounding
                    fl = [math.floor(yti) for yti in yt]
                    frac = [yti - fli for yti, fli in zip(yt, fl)]
                    for _s in range(6):
                        err2 = [fr - (1.0 if rng.random() < fr else 0.0) for fr in frac]
                        proj2_sq = sum(sum(q[i] * err2[i] for i in range(r)) ** 2 for q in u_basis)
                        if proj2_sq < best_sq:
                            best_sq = proj2_sq
                targets_tested += 1
                require(best_sq <= sq_bound + 1e-9, f"Covering bound violated at r={r}, d={d}: {best_sq} > {sq_bound}")
                ratio = best_sq / sq_bound
                if ratio > max_obs_over_bound:
                    max_obs_over_bound = ratio

    return {
        "rational_subspaces_tested": subspaces_tested,
        "target_points_verified": targets_tested,
        "max_observed_sq_dist_over_bound": round(max_obs_over_bound, 6),
        "dual_Ar1_deep_hole_identities_checked": 29,
        "coordinate_Ad_dual_witnesses_checked": 29,
    }


def det5_bin_cols(cols: tuple[int, int, int, int, int]) -> int:
    """Fast exact 5x5 determinant of five 5-bit binary column vectors via row-0 Laplace."""
    c0, c1, c2, c3, c4 = cols
    # Extract rows r = 0..4 as 5-element tuples of 0/1
    r0 = (c0 & 1, c1 & 1, c2 & 1, c3 & 1, c4 & 1)
    if not (r0[0] | r0[1] | r0[2] | r0[3] | r0[4]):
        return 0
    a = ((c0 >> 1) & 1, (c1 >> 1) & 1, (c2 >> 1) & 1, (c3 >> 1) & 1, (c4 >> 1) & 1)
    b = ((c0 >> 2) & 1, (c1 >> 2) & 1, (c2 >> 2) & 1, (c3 >> 2) & 1, (c4 >> 2) & 1)
    c = ((c0 >> 3) & 1, (c1 >> 3) & 1, (c2 >> 3) & 1, (c3 >> 3) & 1, (c4 >> 3) & 1)
    d = ((c0 >> 4) & 1, (c1 >> 4) & 1, (c2 >> 4) & 1, (c3 >> 4) & 1, (c4 >> 4) & 1)
    # Precompute all 10 2x2 minors of bottom two rows (c, d)
    m01 = c[0] * d[1] - c[1] * d[0]
    m02 = c[0] * d[2] - c[2] * d[0]
    m03 = c[0] * d[3] - c[3] * d[0]
    m04 = c[0] * d[4] - c[4] * d[0]
    m12 = c[1] * d[2] - c[2] * d[1]
    m13 = c[1] * d[3] - c[3] * d[1]
    m14 = c[1] * d[4] - c[4] * d[1]
    m23 = c[2] * d[3] - c[3] * d[2]
    m24 = c[2] * d[4] - c[4] * d[2]
    m34 = c[3] * d[4] - c[4] * d[3]
    total = 0
    if r0[0]:
        total += (
            (a[1] * b[2] - a[2] * b[1]) * m34
            - (a[1] * b[3] - a[3] * b[1]) * m24
            + (a[1] * b[4] - a[4] * b[1]) * m23
            + (a[2] * b[3] - a[3] * b[2]) * m14
            - (a[2] * b[4] - a[4] * b[2]) * m13
            + (a[3] * b[4] - a[4] * b[3]) * m12
        )
    if r0[1]:
        total -= (
            (a[0] * b[2] - a[2] * b[0]) * m34
            - (a[0] * b[3] - a[3] * b[0]) * m24
            + (a[0] * b[4] - a[4] * b[0]) * m23
            + (a[2] * b[3] - a[3] * b[2]) * m04
            - (a[2] * b[4] - a[4] * b[2]) * m03
            + (a[3] * b[4] - a[4] * b[3]) * m02
        )
    if r0[2]:
        total += (
            (a[0] * b[1] - a[1] * b[0]) * m34
            - (a[0] * b[3] - a[3] * b[0]) * m14
            + (a[0] * b[4] - a[4] * b[0]) * m13
            + (a[1] * b[3] - a[3] * b[1]) * m04
            - (a[1] * b[4] - a[4] * b[1]) * m03
            + (a[3] * b[4] - a[4] * b[3]) * m01
        )
    if r0[3]:
        total -= (
            (a[0] * b[1] - a[1] * b[0]) * m24
            - (a[0] * b[2] - a[2] * b[0]) * m14
            + (a[0] * b[4] - a[4] * b[0]) * m12
            + (a[1] * b[2] - a[2] * b[1]) * m04
            - (a[1] * b[4] - a[4] * b[1]) * m02
            + (a[2] * b[4] - a[4] * b[2]) * m01
        )
    if r0[4]:
        total += (
            (a[0] * b[1] - a[1] * b[0]) * m23
            - (a[0] * b[2] - a[2] * b[0]) * m13
            + (a[0] * b[3] - a[3] * b[0]) * m12
            + (a[1] * b[2] - a[2] * b[1]) * m03
            - (a[1] * b[3] - a[3] * b[1]) * m02
            + (a[2] * b[3] - a[3] * b[2]) * m01
        )
    return total


def engine_d_rank5_initial_orbits() -> tuple[dict[int, dict[int, int]], dict[str, dict[str, int]]]:
    r"""Engine D: Reproducible Sym_5-orbit enumeration of E_5 = {0,1}^5 \ {0} for support sizes
    k = 5, 6, 7. Distinguishes all candidate Sym_5-orbits (2,160 / 8,035 / 26,195) from full-rank
    spanning orbits (1,153 / 6,532 / 24,417) and computes all 15 initial rank-5 Stirling coefficients
    a^(5)_{h,6}, a^(5)_{h,7}, a^(5)_{h,8} from scratch in exact rational arithmetic."""
    perms = list(itertools.permutations(range(5)))
    # perm_bit_by_v[v] is a 120-tuple of bitmasks (1 << (sigma(v) - 1)) across all sigma in Sym_5
    perm_bit_by_v: list[tuple[int, ...]] = [()] * 32
    for v in range(1, 32):
        bits = []
        for p in perms:
            pv = 0
            for i in range(5):
                if (v >> i) & 1:
                    pv |= 1 << p[i]
            bits.append(1 << (pv - 1))
        perm_bit_by_v[v] = tuple(bits)

    or_op = operator.or_
    # Layer-by-layer BFS of Sym_5 orbits from k = 0 up to k = 7 using C-speed map(or_, ...)
    orbits_by_k: dict[int, dict[int, int]] = {0: {0: 1}}
    zeros_120 = (0,) * 120
    for k in range(1, 8):
        prev_orbits = orbits_by_k[k - 1]
        cur_orbits: dict[int, int] = {}
        for pmask in prev_orbits:
            p_masks = zeros_120
            for v in range(1, 32):
                if (pmask >> (v - 1)) & 1:
                    p_masks = tuple(map(or_op, p_masks, perm_bit_by_v[v]))
            for v_new in range(1, 32):
                if (pmask >> (v_new - 1)) & 1:
                    continue
                nmask = pmask | (1 << (v_new - 1))
                new_masks = tuple(map(or_op, p_masks, perm_bit_by_v[v_new]))
                best = min(new_masks)
                if best not in cur_orbits:
                    cur_orbits[best] = 120 // new_masks.count(nmask)
        orbits_by_k[k] = cur_orbits

    orbit_stats: dict[str, dict[str, int]] = {}
    acc: dict[int, dict[int, Fraction]] = {h: {6: Fraction(0), 7: Fraction(0), 8: Fraction(0)} for h in range(1, 6)}
    fact = {5: 120, 6: 720, 7: 5040}
    det_cache: dict[tuple[int, int, int, int, int], int] = {}
    adj_cache: dict[tuple[int, int, int, int, int], tuple[int, list[tuple[int, int, int, int, int]]]] = {}

    def get_det5(t5: tuple[int, int, int, int, int]) -> int:
        res = det_cache.get(t5)
        if res is None:
            res = abs(det5_bin_cols(t5))
            det_cache[t5] = res
        return res

    # Precompute 31 nonzero 5-bit binary target patterns u in {0,1}^5 \ {0}
    u_patterns = [tuple((u >> j) & 1 for j in range(5)) for u in range(1, 32)]
    # For k = 5, every spanning 5-subset has extra == [], so P(S) \ {0} is linearly isomorphic to all 31
    # nonzero vectors of {0,1}^5; ub_full = #{unordered Q-bases in {0,1}^5 \ {0}} is a single universal constant.
    ub_full_k5 = sum(1 for comb_u in itertools.combinations(range(1, 32), 5) if get_det5(comb_u) > 0)

    def get_ps_base(pb: tuple[int, int, int, int, int]) -> tuple[int, list[tuple[int, int, int, int, int, int]]]:
        cached = adj_cache.get(pb)
        if cached is not None:
            return cached
        m0 = [[(v >> r) & 1 for v in pb] for r in range(5)]
        d0, adj0 = adjugate_int(m0)
        if d0 < 0:
            d0_pos = -d0
            adj_rows = [[-adj0[j][i] for i in range(5)] for j in range(5)]
        else:
            d0_pos = d0
            adj_rows = adj0
        cands = [
            (
                u_idx,
                u[0]*adj_rows[0][0] + u[1]*adj_rows[1][0] + u[2]*adj_rows[2][0] + u[3]*adj_rows[3][0] + u[4]*adj_rows[4][0],
                u[0]*adj_rows[0][1] + u[1]*adj_rows[1][1] + u[2]*adj_rows[2][1] + u[3]*adj_rows[3][1] + u[4]*adj_rows[4][1],
                u[0]*adj_rows[0][2] + u[1]*adj_rows[1][2] + u[2]*adj_rows[2][2] + u[3]*adj_rows[3][2] + u[4]*adj_rows[4][2],
                u[0]*adj_rows[0][3] + u[1]*adj_rows[1][3] + u[2]*adj_rows[2][3] + u[3]*adj_rows[3][3] + u[4]*adj_rows[4][3],
                u[0]*adj_rows[0][4] + u[1]*adj_rows[1][4] + u[2]*adj_rows[2][4] + u[3]*adj_rows[3][4] + u[4]*adj_rows[4][4],
            )
            for u_idx, u in enumerate(u_patterns, start=1)
        ]
        res = (d0_pos, cands)
        adj_cache[pb] = res
        return res

    for k in (5, 6, 7):
        cand_count = len(orbits_by_k[k])
        span_count = 0
        nonspan_count = 0
        total_supports_k = 0
        k_fact = fact[k]
        for cmask, orb_sz in orbits_by_k[k].items():
            total_supports_k += orb_sz
            vecs = tuple(v for v in range(1, 32) if (cmask >> (v - 1)) & 1)
            mx = 0
            g = 0
            pivot_basis: tuple[int, int, int, int, int] | None = None
            for comb in itertools.combinations(vecs, 5):
                d = get_det5(comb)
                if d > 0:
                    if pivot_basis is None:
                        pivot_basis = comb
                    if d > mx:
                        mx = d
                    g = d if g == 0 else math.gcd(g, d)
            if mx == 0 or pivot_basis is None:
                nonspan_count += 1
                continue
            span_count += 1
            h = mx // g
            if k == 5:
                ub = ub_full_k5
            else:
                d0_pos, cands = get_ps_base(pivot_basis)
                extra = [v for v in vecs if v not in pivot_basis]
                u_good: list[int] = []
                for u_idx, num0, num1, num2, num3, num4 in cands:
                    ok = True
                    for ev in extra:
                        dot = (
                            (num0 if (ev & 1) else 0)
                            + (num1 if (ev & 2) else 0)
                            + (num2 if (ev & 4) else 0)
                            + (num3 if (ev & 8) else 0)
                            + (num4 if (ev & 16) else 0)
                        )
                        if dot != 0 and dot != d0_pos:
                            ok = False
                            break
                    if ok:
                        u_good.append(u_idx)
                if len(u_good) == 5:
                    ub = 1
                else:
                    # Since [a_1..a_5] = [u_1..u_5] M0^{-1} and det(M0) != 0, linear independence of
                    # a_1..a_5 over Q is exact equivalence to det([u_1..u_5]) != 0 in {0,1}^5.
                    ub = 0
                    for comb_u in itertools.combinations(u_good, 5):
                        if get_det5(comb_u) > 0:
                            ub += 1
            b_s = 120 * ub
            acc[h][k + 1] += Fraction(orb_sz * k_fact, b_s)

        require(total_supports_k == math.comb(31, k), f"Orbit size sum mismatch at k={k}")
        orbit_stats[f"k={k}"] = {
            "all_candidate_orbits": cand_count,
            "spanning_orbits": span_count,
            "rank_deficient_orbits": nonspan_count,
        }

    out: dict[int, dict[int, int]] = {}
    for h, row in acc.items():
        out[h] = {}
        for j, val in row.items():
            require(val.denominator == 1, f"Non-integral rank-5 coeff at h={h}, j={j}: {val}")
            out[h][j] = int(val.numerator)
    return out, orbit_stats


def main() -> int:
    t_start = time.perf_counter()
    print("=== Paper XXIV Deterministic Verifier ===")

    # 1. Two independent exact engines for ranks 2, 3, 4
    t0 = time.perf_counter()
    eng_a_r2 = engine_a_raw_support_enumeration(2)
    eng_a_r3 = engine_a_raw_support_enumeration(3)
    eng_a_r4 = engine_a_raw_support_enumeration(4)
    dt_a = time.perf_counter() - t0
    require(eng_a_r2 == EXPECTED_RANK2, f"Engine A rank-2 mismatch: {eng_a_r2}")
    require(eng_a_r3 == EXPECTED_RANK3, f"Engine A rank-3 mismatch: {eng_a_r3}")
    require(eng_a_r4 == EXPECTED_RANK4, f"Engine A rank-4 mismatch: {eng_a_r4}")
    print(f"  [1A] PASS Engine A (raw spanning-support + rational P(S) enumeration, m=2,3,4) in {dt_a:.2f}s")

    t0 = time.perf_counter()
    eng_b_r2, iso2 = engine_b_compressed_flat_isomorphism(2)
    eng_b_r3, iso3 = engine_b_compressed_flat_isomorphism(3)
    eng_b_r4, iso4 = engine_b_compressed_flat_isomorphism(4)
    dt_b = time.perf_counter() - t0
    require(eng_b_r2 == eng_a_r2, "Engine B vs Engine A mismatch at rank 2")
    require(eng_b_r3 == eng_a_r3, "Engine B vs Engine A mismatch at rank 3")
    require(eng_b_r4 == eng_a_r4, "Engine B vs Engine A mismatch at rank 4")
    print(f"  [1B] PASS Engine B (compressed-flat isomorphism + integer k!/|Aut| counting, m=2,3,4) in {dt_b:.2f}s")

    # 1D-rank5. Reproducible rank-5 initial Sym_5-orbit enumeration (k = 5, 6, 7)
    t0 = time.perf_counter()
    eng_d_r5, r5_orbit_stats = engine_d_rank5_initial_orbits()
    dt_d = time.perf_counter() - t0
    require(eng_d_r5 == EXPECTED_RANK5_INITIAL, f"Engine D rank-5 initial mismatch: {eng_d_r5}")
    require(r5_orbit_stats["k=5"] == {"all_candidate_orbits": 2160, "spanning_orbits": 1153, "rank_deficient_orbits": 1007},
            f"Rank-5 k=5 orbit stats mismatch: {r5_orbit_stats['k=5']}")
    require(r5_orbit_stats["k=6"] == {"all_candidate_orbits": 8035, "spanning_orbits": 6532, "rank_deficient_orbits": 1503},
            f"Rank-5 k=6 orbit stats mismatch: {r5_orbit_stats['k=6']}")
    require(r5_orbit_stats["k=7"] == {"all_candidate_orbits": 26195, "spanning_orbits": 24417, "rank_deficient_orbits": 1778},
            f"Rank-5 k=7 orbit stats mismatch: {r5_orbit_stats['k=7']}")
    print(
        f"  [1D] PASS Engine D (reproducible rank-5 Sym_5-orbit enumeration k=5,6,7: "
        f"spanning=1153/6532/24417 of 2160/8035/26195 candidate orbits) in {dt_d:.2f}s"
    )

    # 2. Direct ambient Plucker subspace enumeration & all 20 benchmark histograms
    t0 = time.perf_counter()
    direct_pairs = [(2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (3, 3), (4, 3), (5, 3), (4, 4), (5, 4), (5, 5), (6, 5)]
    direct_results: dict[str, dict[int, int]] = {}
    coeffs_by_m = {2: eng_a_r2, 3: eng_a_r3, 4: eng_a_r4, 5: eng_d_r5}
    for n_val, m_val in direct_pairs:
        dh = direct_plucker_histogram(n_val, m_val)
        direct_results[f"n={n_val},m={m_val}"] = dh
        # Compare against Stirling expansion!
        cm = coeffs_by_m[m_val]
        stirling_hist = {}
        for h, j_map in cm.items():
            val = sum(c_hj * stirling2(n_val + 1, j) for j, c_hj in j_map.items())
            if val > 0:
                stirling_hist[h] = val
        require(dh == stirling_hist, f"Direct Plucker mismatch at (n={n_val}, m={m_val}): {dh} != {stirling_hist}")

    # Verify all 20 benchmark histograms (including W_4(8) = 34,837,761 and W_5(7) = 4,735,983)
    for n_val, m_val, exp_hist in BENCHMARK_20_HISTOGRAMS:
        cm = coeffs_by_m[m_val]
        calc_hist = {
            h: sum(c_hj * stirling2(n_val + 1, j) for j, c_hj in j_map.items())
            for h, j_map in cm.items()
        }
        calc_hist = {h: v for h, v in calc_hist.items() if v > 0}
        require(calc_hist == exp_hist, f"Benchmark mismatch at (n={n_val}, m={m_val}): {calc_hist} != {exp_hist}")
    dt_c = time.perf_counter() - t0
    print(f"  [1C] PASS Engine C (12 direct Plucker enumerations incl. W_5(6)=28,875 + all 20 benchmarks) in {dt_c:.2f}s")

    # 3. Extremal support theorems
    t0 = time.perf_counter()
    ext_res = verify_extremal_support_theorems()
    print(f"  [1D] PASS Extremal support cutoffs (Heller interval supports m=2..6 + K_5 duality) in {time.perf_counter()-t0:.2f}s")

    # 4. Core Theorem 2: Root-sublattice determinant floor in A_{r-1}
    t0 = time.perf_counter()
    det_res = verify_theorem2_root_sublattice_det_floor()
    print(f"  [02] PASS Core Theorem 2 (A_{{r-1}} det^2 >= c+1 across {det_res['sublattices_verified']} sublattices) in {time.perf_counter()-t0:.2f}s")

    # 5. Core Theorem 3: Sharp 4-block discrete cubic inequality & crossing fibers
    t0 = time.perf_counter()
    cub_res = verify_theorem3_four_block_cubic_and_crossing_fibers()
    print(f"  [03] PASS Core Theorem 3 ({cub_res['cubic_pairs_exhaustively_verified']} (M,S) pairs + 1,000 crossing fibers) in {time.perf_counter()-t0:.2f}s")

    # 6. Core Theorem 4: Projected integer-lattice covering radius
    t0 = time.perf_counter()
    cov_res = verify_theorem4_projected_covering_radius()
    print(f"  [04] PASS Core Theorem 4 ({cov_res['target_points_verified']} targets across {cov_res['rational_subspaces_tested']} rational subspaces) in {time.perf_counter()-t0:.2f}s")

    total_sec = round(time.perf_counter() - t_start, 3)

    receipt = {
        "paper": "24_arithmetic_whitney_numbers_resonance_arrangement_and_root_lattice_bounds",
        "status": "PASS",
        "python_optimize_safe": True,
        "elapsed_sec": total_sec,
        "stirling_coefficients": {
            "rank_2": eng_a_r2,
            "rank_3": eng_a_r3,
            "rank_4": eng_a_r4,
            "rank_5_initial_j6_to_j8": eng_d_r5,
            "rank_5_orbit_counts_k5_to_k7": r5_orbit_stats,
            "engine_a_vs_engine_b_exact_match": True,
            "compressed_flat_isomorphism_classes": {
                "rank_2": iso2,
                "rank_3": iso3,
                "rank_4": iso4,
            },
        },
        "direct_plucker_enumerations_verified": len(direct_pairs),
        "benchmark_20_histograms_verified": len(BENCHMARK_20_HISTOGRAMS),
        "headline_counts": {
            "W_2_11": sum(BENCHMARK_20_HISTOGRAMS[8][2].values()),
            "W_3_9": sum(BENCHMARK_20_HISTOGRAMS[14][2].values()),
            "W_4_8": sum(BENCHMARK_20_HISTOGRAMS[18][2].values()),
            "W_4_8_hist": BENCHMARK_20_HISTOGRAMS[18][2],
            "W_5_6": sum(direct_results["n=6,m=5"].values()),
            "W_5_6_hist": direct_results["n=6,m=5"],
            "W_5_7": sum(BENCHMARK_20_HISTOGRAMS[19][2].values()),
            "W_5_7_hist": BENCHMARK_20_HISTOGRAMS[19][2],
        },
        "extremal_support_audit": ext_res,
        "theorem2_root_sublattice_det_floor": det_res,
        "theorem3_four_block_cubic_envelope": cub_res,
        "theorem4_projected_lattice_covering": cov_res,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"ALL PAPER XXIV VERIFICATION GATES PASSED in {total_sec:.3f}s -> {RECEIPT_PATH.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
