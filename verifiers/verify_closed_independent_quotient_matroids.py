#!/usr/bin/env python3
"""Standalone pure-Python verifier for Paper XXV:
Closed-Independent Duality, Quotient-Matroid Circuit Filtrations, and Edmonds
Intersection Bounds for Representable Matroids.

Safe under `python3 -O` (zero reliance on `assert`; every invariant is enforced via
`require(...)`), standard library only, deterministic, no wall-clock thresholds.

Independently verifies:
  1. Closed-independent vs. zero-free-basis duality (`d_cl <= d_zfb <= d_cl + 1`) with
     sharp witnesses (`PG(1..3, 2)`, `AG(3, 2)`, punctured `AG(3, 2)`), simple-contraction
     monotonicity (`d_cl(si(M / X)) <= d_cl(M)`, separating non-empty contractions from
     rank-0 cases), Nelson-Norin and elementary exponential bounds, non-vacuous all-rank
     ordering-drop and inductive cost bounds on dense F_2/F_3 matroids, hitting-complement
     inequality, and the static-basis vs. dynamic-prefix sparse-paving dichotomy at
     `r = 2, 3, 4, 5` (exhaustive enumeration of all basis-first orderings, preserving
     exact block lists and maximizing permutations).
  2. Characteristic-free Jacobi adjugate identity `d/dt det A(t) = tr(adj(A) A')` over
     `F_p[t]` (`p in {2, 3, 5, 17}`), bipartite `B_U^T`-kernel cancellation across 5 fixed
     graphs x 24 coordinate/field trials, exact pivot-corrected fiber-Jacobian tensors on
     both the 4-leaf star (demonstrating pivot correction & single rank-deficit tail) and
     `C_10` (`dim T = Abel = 2 >= Phi_U = 1`), the `K_{2,2}` refutation of naive
     `s_{U|V} <= s_E - s_v`, the 9-point `F_11` example separating true linear-algebra
     `b_2^* = 3` from closure-generation count `4`, and exact `F_{16}^4` circuit-relation
     elimination on `S = PG(3, 2) U {x}` (`b_k^* = (16, 5, 5, 4, 4)`).
  3. Exact linear-algebra quotient matroids `M_k = K^m / W_{<=k}(S)` (`rk(M_k) = b_k^*(S)`,
     local rank preservation for `|A| <= k + 1`, `d_cl(M_k) <= s`, `2 b_k^* <= m + s`, and
     Nelson-Norin spanning bounds `b_k^* <= s + floor(m/3)` and `b_k^*(b_k^*+s) <= 2ms`
     for all `k >= s + 1`), `AG(4, 2)` support isolation, and end-to-end Edmonds
     matroid-intersection peeling including nontrivial `b_j^* > R` witnesses.
  4. 2-core FVS bounds (`2z + e_f <= e`, `3z <= e`), genuine Jordan tree-centroid deletion
     `C_K` (`(K+1)|C_K| <= N_+`, tested on `K_{1,5}` and random forests) with component-aligned
     greedy k-bin packing and real matroid submodular rank telescoping, basis-complement
     collapse `R_W + q <= s`, `PG(3, 2)` refutation of naive `R(m - R - s_eff)` alongside
     the valid edgeless-subset bound, and separate 500-tuple verifications of BOTH the
     nested and independent-union 3-shell conservation identities.
  5. Exact refutations (`-r^2/12`, `-r^2/6`, `-54`, `U_{2,6}` baseline offset), repaired
     Python-Lean anti-clique interface tuple `(r=4, s1=3, h=1, phi=5)`, unrestricted
     `V`-side reduction (`169,135` tuples), exhaustive balanced `m = 3r, R = r` check
     (`r = 1..55`, `272,237` tuples), and exact reduced exhaustive check of the symmetric
     four-bound off-diagonal arithmetic envelope across ALL admissible parameters `r <= 30`.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import random
import time

VERIFIER_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = VERIFIER_DIR / "closed_independent_quotient_matroids_receipt.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def rref_and_nullspace(mat: list[list[int]], p: int) -> tuple[int, list[list[int]]]:
    if not mat:
        return 0, []
    m, n = len(mat), len(mat[0])
    a = [[x % p for x in row] for row in mat]
    pivs: list[int] = []
    r = 0
    for col in range(n):
        piv = next((i for i in range(r, m) if a[i][col] != 0), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv = pow(a[r][col], p - 2, p)
        a[r] = [(v * inv) % p for v in a[r]]
        for i in range(m):
            if i != r and a[i][col] != 0:
                f = a[i][col]
                a[i] = [(a[i][j] - f * a[r][j]) % p for j in range(n)]
        pivs.append(col)
        r += 1
    pset = set(pivs)
    null_basis: list[list[int]] = []
    for fc in (c for c in range(n) if c not in pset):
        v = [0] * n
        v[fc] = 1
        for idx, pc in enumerate(pivs):
            v[pc] = (-a[idx][fc]) % p
        null_basis.append(v)
    return r, null_basis


def fast_ranks(vecs: list[list[int]], dim: int, p: int) -> list[int]:
    n = len(vecs)
    ranks = [0] * (1 << n)
    bases: list[list[tuple[int, list[int]]] | None] = [None] * (1 << n)
    bases[0] = []
    for mask in range(1, 1 << n):
        lsb = mask & -mask
        idx = lsb.bit_length() - 1
        prev = bases[mask ^ lsb]
        require(prev is not None, "missing subset basis")
        v = [x % p for x in vecs[idx]]
        for pcol, brow in prev:
            f = v[pcol]
            if f:
                v = [(v[c] - f * brow[c]) % p for c in range(dim)]
        pcol = next((c for c in range(dim) if v[c] != 0), -1)
        if pcol == -1:
            bases[mask] = prev
            ranks[mask] = len(prev)
        else:
            inv = pow(v[pcol], p - 2, p)
            bases[mask] = prev + [(pcol, [(x * inv) % p for x in v])]
            ranks[mask] = len(prev) + 1
    return ranks


def gf16_mul(a: int, b: int) -> int:
    res = 0
    for _ in range(4):
        if b & 1:
            res ^= a
        hi = a & 8
        a = (a << 1) & 15
        if hi:
            a ^= 3  # x^4 + x + 1 = 0
        b >>= 1
    return res


GF16_INV = [0] * 16
for _x in range(1, 16):
    for _y in range(1, 16):
        if gf16_mul(_x, _y) == 1:
            GF16_INV[_x] = _y


def fast_ranks_gf16(vecs: list[list[int]], dim: int) -> list[int]:
    n = len(vecs)
    ranks = [0] * (1 << n)
    bases: list[list[tuple[int, list[int]]] | None] = [None] * (1 << n)
    bases[0] = []
    for mask in range(1, 1 << n):
        lsb = mask & -mask
        idx = lsb.bit_length() - 1
        prev = bases[mask ^ lsb]
        require(prev is not None, "missing GF(16) subset basis")
        v = list(vecs[idx])
        for pcol, brow in prev:
            f = v[pcol]
            if f:
                v = [v[c] ^ gf16_mul(f, brow[c]) for c in range(dim)]
        pcol = next((c for c in range(dim) if v[c] != 0), -1)
        if pcol == -1:
            bases[mask] = prev
            ranks[mask] = len(prev)
        else:
            inv = GF16_INV[v[pcol]]
            bases[mask] = prev + [(pcol, [gf16_mul(x, inv) for x in v])]
            ranks[mask] = len(prev) + 1
    return ranks


def exact_quotient_matroids(
    vecs: list[list[int]], rks: list[int], d: int, p: int
) -> dict[int, tuple[int, list[list[int]]]]:
    """Exact quotient matroids M_k = F_p^m / W_{<=k}(S) via linear-algebra circuit spans."""
    m = len(vecs)
    rmax = rks[(1 << m) - 1]
    circ_by_rk: dict[int, list[list[int]]] = {k: [] for k in range(1, rmax + 1)}
    for mk in range(1, 1 << m):
        sz = mk.bit_count()
        rk = rks[mk]
        if sz != rk + 1 or rk < 1 or rk > rmax:
            continue
        is_c = True
        t = mk
        while t:
            bit = t & -t
            if rks[mk ^ bit] != rk:
                is_c = False
                break
            t ^= bit
        if not is_c:
            continue
        idxs = [i for i in range(m) if mk & (1 << i)]
        cols = len(idxs) - 1
        mat = [[vecs[idxs[c]][row] % p for c in range(cols)] + [(-vecs[idxs[cols]][row]) % p] for row in range(d)]
        r0 = 0
        for col in range(cols):
            piv = next((row for row in range(r0, d) if mat[row][col] % p != 0), -1)
            if piv == -1:
                continue
            mat[r0], mat[piv] = mat[piv], mat[r0]
            inv = pow(mat[r0][col], p - 2, p)
            mat[r0] = [(x * inv) % p for x in mat[r0]]
            for row in range(d):
                if row != r0 and mat[row][col]:
                    f = mat[row][col]
                    mat[row] = [(mat[row][c] - f * mat[r0][c]) % p for c in range(cols + 1)]
            r0 += 1
        dep = [0] * m
        for c in range(cols):
            dep[idxs[c]] = mat[c][cols] % p
        dep[idxs[cols]] = 1
        circ_by_rk[rk].append(dep)

    out: dict[int, tuple[int, list[list[int]]]] = {}
    basis: list[tuple[int, list[int]]] = []
    for k in range(1, rmax + 1):
        for v in circ_by_rk[k]:
            w = v[:]
            for pc, brow in basis:
                f = w[pc] % p
                if f:
                    w = [(w[j] - f * brow[j]) % p for j in range(m)]
            pc = next((j for j in range(m) if w[j] % p != 0), -1)
            if pc != -1:
                inv = pow(w[pc], p - 2, p)
                w = [(x * inv) % p for x in w]
                for idx_b in range(len(basis)):
                    pc_b, brow_b = basis[idx_b]
                    fb = brow_b[pc] % p
                    if fb:
                        basis[idx_b] = (pc_b, [(brow_b[j] - fb * w[j]) % p for j in range(m)])
                basis.append((pc, w))
        piv_cols = {pc for pc, _ in basis}
        free_cols = [j for j in range(m) if j not in piv_cols]
        bk = len(free_cols)
        free_pos = {c: idx for idx, c in enumerate(free_cols)}
        piv_map = {pc: row for pc, row in basis}
        qvecs: list[list[int]] = []
        for i in range(m):
            qv = [0] * bk
            if i in free_pos:
                qv[free_pos[i]] = 1
            else:
                row = piv_map[i]
                for c, pos in free_pos.items():
                    qv[pos] = (-row[c]) % p
            qvecs.append(qv)
        out[k] = (bk, qvecs)
    return out


def exact_quotient_ranks_gf16(vecs: list[list[int]], rks: list[int], d: int) -> tuple[dict[int, int], dict[int, int], dict[int, int]]:
    """Exact GF(16) circuit counts, cumulative dim W_{<=k}(S), and b_k^*(S)."""
    m = len(vecs)
    rmax = rks[(1 << m) - 1]
    circ_by_rk: dict[int, list[list[int]]] = {k: [] for k in range(1, rmax + 1)}
    for mk in range(1, 1 << m):
        sz = mk.bit_count()
        rk = rks[mk]
        if sz != rk + 1 or rk < 1 or rk > rmax:
            continue
        is_c = True
        t = mk
        while t:
            bit = t & -t
            if rks[mk ^ bit] != rk:
                is_c = False
                break
            t ^= bit
        if not is_c:
            continue
        idxs = [i for i in range(m) if mk & (1 << i)]
        cols = len(idxs) - 1
        mat = [[vecs[idxs[c]][row] for c in range(cols)] + [vecs[idxs[cols]][row]] for row in range(d)]
        r0 = 0
        for col in range(cols):
            piv = next((row for row in range(r0, d) if mat[row][col] != 0), -1)
            if piv == -1:
                continue
            mat[r0], mat[piv] = mat[piv], mat[r0]
            inv = GF16_INV[mat[r0][col]]
            mat[r0] = [gf16_mul(x, inv) for x in mat[r0]]
            for row in range(d):
                if row != r0 and mat[row][col]:
                    f = mat[row][col]
                    mat[row] = [mat[row][c] ^ gf16_mul(f, mat[r0][c]) for c in range(cols + 1)]
            r0 += 1
        dep = [0] * m
        for c in range(cols):
            dep[idxs[c]] = mat[c][cols]
        dep[idxs[cols]] = 1
        circ_by_rk[rk].append(dep)

    circ_counts = {k: len(circ_by_rk[k]) for k in range(1, rmax + 1)}
    span_dims: dict[int, int] = {}
    bk_map: dict[int, int] = {}
    basis: list[tuple[int, list[int]]] = []
    for k in range(1, rmax + 1):
        for v in circ_by_rk[k]:
            w = v[:]
            for pc, brow in basis:
                f = w[pc]
                if f:
                    w = [w[j] ^ gf16_mul(f, brow[j]) for j in range(m)]
            pc = next((j for j in range(m) if w[j] != 0), -1)
            if pc != -1:
                inv = GF16_INV[w[pc]]
                w = [gf16_mul(x, inv) for x in w]
                basis.append((pc, w))
        span_dims[k] = len(basis)
        bk_map[k] = m - len(basis)
    return circ_counts, span_dims, bk_map


def closure_generation_count_naive(ranks: list[int], m: int, k_lim: int) -> int:
    """Naive combinatorial closure-generation count (does NOT equal b_k^*(S) in general!)."""
    can_drop = [0] * (1 << m)
    for mask in range(1, 1 << m):
        mm = mask
        cd = 0
        while mm:
            lsb = mm & -mm
            cd |= can_drop[mask ^ lsb]
            mm ^= lsb
        rm = ranks[mask]
        if rm <= k_lim:
            for i in range(m):
                if not (mask & (1 << i)) and ranks[mask | (1 << i)] == rm:
                    cd |= 1 << i
        can_drop[mask] = cd & (~mask)
    inf = m + 1
    dp = [inf] * (1 << m)
    dp[0] = 0
    for mask in range(1 << m):
        c = dp[mask]
        if c == inf:
            continue
        cd = can_drop[mask]
        for i in range(m):
            if not (mask & (1 << i)):
                nc = c if (cd & (1 << i)) else c + 1
                nm = mask | (1 << i)
                if nc < dp[nm]:
                    dp[nm] = nc
    return dp[(1 << m) - 1]


def matroid_invariants_from_ranks(ranks: list[int], n: int, ambient_r: int) -> tuple[int, int, int, int, int, int, list[bool]]:
    """Returns (R, d_cl, d_zfb, Delta_max^{(r)}, C_min_unrestricted, C_min_max_claw_first, is_closed)."""
    is_closed = [True] * (1 << n)
    for mask in range(1 << n):
        rm = ranks[mask]
        for j in range(n):
            if not (mask & (1 << j)) and ranks[mask | (1 << j)] == rm:
                is_closed[mask] = False
                break
    rmax = ranks[(1 << n) - 1]
    dcl = 0
    dzfb = 0
    for mask in range(1, 1 << n):
        sz = mask.bit_count()
        if ranks[mask] != sz:
            continue
        if sz > dcl and is_closed[mask]:
            dcl = sz
        if sz > dzfb:
            ok = True
            t = mask
            while t:
                bit = t & -t
                if not is_closed[mask ^ bit]:
                    ok = False
                    break
                t ^= bit
            if ok:
                dzfb = sz
    inf_r = ambient_r + 1
    min_cl = [[inf_r] * n for _ in range(1 << n)]
    for mask in range(1, 1 << n):
        rm = ranks[mask]
        m = mask
        row_cur = min_cl[mask]
        while m:
            lsb = m & -m
            row_prev = min_cl[mask ^ lsb]
            for i in range(n):
                if not (mask & (1 << i)) and row_prev[i] < row_cur[i]:
                    row_cur[i] = row_prev[i]
            m ^= lsb
        for i in range(n):
            if not (mask & (1 << i)) and ranks[mask | (1 << i)] == rm and rm < row_cur[i]:
                row_cur[i] = rm
    dp = [0] * (1 << n)
    dp_cost = [10**9] * (1 << n)
    dp_cost[0] = 0
    # Enforce Lemma 2.4's exact initial condition: ordering must begin with a maximum closed independent set
    dp_claw = [10**9] * (1 << n)
    if dcl == 0:
        dp_claw[0] = 0
    else:
        for mask in range(1, 1 << n):
            if mask.bit_count() == dcl and ranks[mask] == dcl and is_closed[mask]:
                dp_claw[mask] = 0
    for mask in range(1 << n):
        cur = dp[mask]
        cur_c = dp_cost[mask]
        cur_cl = dp_claw[mask]
        row = min_cl[mask]
        rm = ranks[mask]
        for i in range(n):
            if not (mask & (1 << i)):
                nv = cur + (inf_r - row[i])
                nm = mask | (1 << i)
                if nv > dp[nm]:
                    dp[nm] = nv
                add_c = 0 if ranks[nm] > rm else row[i]
                if cur_c + add_c < dp_cost[nm]:
                    dp_cost[nm] = cur_c + add_c
                if cur_cl < 10**9 and cur_cl + add_c < dp_claw[nm]:
                    dp_claw[nm] = cur_cl + add_c
    return rmax, dcl, dzfb, dp[(1 << n) - 1], dp_cost[(1 << n) - 1], dp_claw[(1 << n) - 1], is_closed


def simplify_contraction(ranks: list[int], n: int, x_mask: int) -> tuple[list[list[int]], list[int], list[int]]:
    rx = ranks[x_mask]
    rem = [i for i in range(n) if not (x_mask & (1 << i))]
    non_loops = [i for i in rem if ranks[x_mask | (1 << i)] > rx]
    classes: list[list[int]] = []
    for i in non_loops:
        placed = False
        for cl in classes:
            if ranks[x_mask | (1 << cl[0]) | (1 << i)] == rx + 1:
                cl.append(i)
                placed = True
                break
        if not placed:
            classes.append([i])
    reps = [cl[0] for cl in classes]
    mc = len(reps)
    r_si = [0] * (1 << mc)
    for mk in range(1 << mc):
        emk = x_mask
        for b in range(mc):
            if mk & (1 << b):
                emk |= 1 << reps[b]
        r_si[mk] = ranks[emk] - rx
    return classes, reps, r_si


def nelson_norin_min_size(R: int, s: int) -> int:
    q, a = divmod(R, s)
    return (s - a) * ((1 << q) - 1) + a * ((1 << (q + 1)) - 1)


def exhaustive_sparse_paving_audit(n_val: int, r_val: int, blocks: list[int]) -> dict[str, object]:
    """Exhaustively enumerates ALL |B| * (n - R)! basis-first orderings and DP max drop."""
    R = r_val + 1
    h_set = set(blocks)
    subs = [sum(1 << x for x in comb) for comb in itertools.combinations(range(n_val), R)]
    bases = [b for b in subs if b not in h_set]
    nb = len(bases)
    # Precompute for each element i the list of (R-1)-facets of hyperplanes containing i
    prereq: list[list[int]] = [[] for _ in range(n_val)]
    for hm in blocks:
        for i in range(n_val):
            if hm & (1 << i):
                prereq[i].append(hm ^ (1 << i))
    # Precompute bitmask of elements closed by mask
    closed_by = [0] * (1 << n_val)
    for mask in range(1 << n_val):
        cb = 0
        for i in range(n_val):
            if not (mask & (1 << i)) and any((pr & mask) == pr for pr in prereq[i]):
                cb |= 1 << i
        closed_by[mask] = cb

    # Exact static frozen-basis average
    static_sum = 0
    for b in bases:
        static_sum += closed_by[b].bit_count()
    static_avg = Fraction(static_sum, nb)
    formula_avg = Fraction(len(blocks) * R * (n_val - R), nb)
    require(static_avg == formula_avg, f"Static frozen-basis mismatch: {static_avg} != {formula_avg}")

    # Exhaustive dynamic basis-first average (over all bases x all (n - R)! tail permutations)
    tail_len = n_val - R
    tail_fact = math.factorial(tail_len)
    dyn_total = 0
    min_tail_total = 0
    dist: dict[int, int] = {}
    for b in bases:
        rem = [i for i in range(n_val) if not (b & (1 << i))]
        min_for_b = tail_len + 1
        for perm in itertools.permutations(rem):
            mk = b
            score = 0
            for e in perm:
                if closed_by[mk] & (1 << e):
                    score += 1
                mk |= 1 << e
            dyn_total += score
            if score < min_for_b:
                min_for_b = score
            dist[score] = dist.get(score, 0) + 1
        min_tail_total += min_for_b
    dyn_uniform_avg = Fraction(dyn_total, nb * tail_fact)
    dyn_min_tail_avg = Fraction(min_tail_total, nb)

    # Exact DP for global dynamic maximum Delta_max^{(r)} and an explicit maximizing permutation
    dp = [-1] * (1 << n_val)
    parent: list[tuple[int, int] | None] = [None] * (1 << n_val)
    dp[0] = 0
    for mask in range(1 << n_val):
        cur = dp[mask]
        if cur < 0:
            continue
        cb = closed_by[mask]
        for i in range(n_val):
            if not (mask & (1 << i)):
                gain = 1 if (cb & (1 << i)) else 0
                nm = mask | (1 << i)
                if cur + gain > dp[nm]:
                    dp[nm] = cur + gain
                    parent[nm] = (mask, i)
    dmax = dp[(1 << n_val) - 1]
    opt_perm: list[int] = []
    cur_mk = (1 << n_val) - 1
    while cur_mk:
        pinfo = parent[cur_mk]
        require(pinfo is not None, "missing DP parent")
        prev_mk, el = pinfo
        opt_perm.append(el)
        cur_mk = prev_mk
    opt_perm.reverse()
    # Independently replay opt_perm
    replay_mk = 0
    replay_score = 0
    for el in opt_perm:
        if closed_by[replay_mk] & (1 << el):
            replay_score += 1
        replay_mk |= 1 << el
    require(replay_score == dmax, "DP optimal permutation replay mismatch")

    return {
        "R": R,
        "n": n_val,
        "circuit_hyperplanes": len(blocks),
        "blocks": [[i for i in range(n_val) if bm & (1 << i)] for bm in blocks],
        "bases": nb,
        "basis_tail_orderings_enumerated": nb * tail_fact,
        "static_frozen_basis_avg_exact": f"{static_avg.numerator}/{static_avg.denominator}",
        "static_frozen_basis_avg_float": round(float(static_avg), 6),
        "dynamic_uniform_tail_avg_exact": f"{dyn_uniform_avg.numerator}/{dyn_uniform_avg.denominator}",
        "dynamic_uniform_tail_avg_float": round(float(dyn_uniform_avg), 6),
        "dynamic_min_tail_avg_exact": f"{dyn_min_tail_avg.numerator}/{dyn_min_tail_avg.denominator}",
        "dynamic_min_tail_avg_float": round(float(dyn_min_tail_avg), 6),
        "dynamic_score_distribution": {str(k): dist[k] for k in sorted(dist)},
        "r_over_2": r_val / 2.0,
        "greedy_Delta_max": dmax,
        "maximizing_ordering": opt_perm,
    }


def suite1_duality_exponential_and_sparse_paving() -> dict[str, object]:
    rng = random.Random(20262101)
    duality_checks = 0
    nonempty_contraction_checks = 0
    trivial_rank0_contractions = 0
    free_basis_checks = 0
    exp_size_checks = 0
    nonvacuous_ordering_checks_2r1 = 0
    nonvacuous_ordering_checks_general_applicable = 0
    nonvacuous_ordering_checks_general_positive_rhs = 0
    nonvacuous_ordering_checks_general_zero_rhs = 0
    inductive_cost_checks = 0
    claw_first_strictly_higher_count = 0

    # 1A. Sharp witnesses: PG(1..3, 2), AG(3, 2), and punctured AG(3, 2) = F_2^3 \ {0} in F_2^4
    pg_attained: list[dict[str, int]] = []
    for rk in (2, 3, 4):
        pts = [list(v) for v in itertools.product((0, 1), repeat=rk) if any(v)]
        rks = fast_ranks(pts, rk, 2)
        rmax, dcl, dzfb, _, cmin, cmin_cf, _ = matroid_invariants_from_ranks(rks, len(pts), rk - 1)
        require(rmax == rk and dcl == 1 and dzfb == 2, f"PG({rk-1}, 2) invariant mismatch: {(rmax, dcl, dzfb)}")
        require(len(pts) == nelson_norin_min_size(rk, dcl) == (1 << ((rk - 1) // dcl + 1)) - 1, "PG sharp equality failed")
        require(cmin <= cmin_cf <= (2 * dcl + 1) * (len(pts) - rmax), "Inductive ordering cost lemma failed on PG")
        inductive_cost_checks += 1
        if cmin_cf > cmin:
            claw_first_strictly_higher_count += 1
        pg_attained.append({"R": rk, "n": len(pts), "d_cl": dcl, "d_zfb": dzfb})

    ag32 = [[1, a, b, c] for a, b, c in itertools.product((0, 1), repeat=3)]
    rks_ag32 = fast_ranks(ag32, 4, 2)
    rmax_ag, dcl_ag, dzfb_ag, _, cmin_ag, cmin_ag_cf, _ = matroid_invariants_from_ranks(rks_ag32, 8, 3)
    require((rmax_ag, dcl_ag, dzfb_ag) == (4, 2, 3), f"AG(3,2) invariant mismatch: {(rmax_ag, dcl_ag, dzfb_ag)}")
    require(cmin_ag <= cmin_ag_cf <= (2 * dcl_ag + 1) * (8 - rmax_ag), "Inductive cost failed on AG(3,2)")
    inductive_cost_checks += 1
    if cmin_ag_cf > cmin_ag:
        claw_first_strictly_higher_count += 1

    punc_ag32 = [[1, a, b, c] for a, b, c in itertools.product((0, 1), repeat=3) if (a, b, c) != (0, 0, 0)]
    rks_pag = fast_ranks(punc_ag32, 4, 2)
    rmax_pag, dcl_pag, dzfb_pag, _, cmin_pag, cmin_pag_cf, _ = matroid_invariants_from_ranks(rks_pag, 7, 3)
    require((rmax_pag, dcl_pag, dzfb_pag) == (4, 3, 3), f"Punctured AG(3,2) mismatch: {(rmax_pag, dcl_pag, dzfb_pag)}")
    require(cmin_pag <= cmin_pag_cf <= (2 * dcl_pag + 1) * (7 - rmax_pag), "Inductive cost failed on punctured AG(3,2)")
    inductive_cost_checks += 1
    if cmin_pag_cf > cmin_pag:
        claw_first_strictly_higher_count += 1

    # 1B. Explicit structured & line-rich F_2/F_3 fixtures guaranteeing genuinely non-vacuous d_cl <= r - 1
    #     verification of BOTH n = 2r + 1 (Eq. refined_drop) and general n in [r+1, 2r+1] (Eq. all_rank_drop)
    structured_cases: list[tuple[str, int, int, int, list[list[int]]]] = []
    # (i) r = 2, n = 5, R = 2, s = 1: 5-point projective line U_{2,5} over F_5
    structured_cases.append(("U25_line_r2", 5, 2, 2, [[1, x] for x in range(5)]))
    # (ii) r = 3, n = 7, R = 3 (delta=1), s = 1: Fano PG(2,2)
    f7_pts = [list(v) for v in itertools.product((0, 1), repeat=3) if any(v)]
    structured_cases.append(("Fano_r3_delta1", 2, 3, 3, f7_pts))
    # (iii) r = 3, n = 6, 7, R = 4 (delta=0), s = 2: U_{2,3} (+) U_{2,3} and all 9 single-point extensions in F_2^4
    u23_2 = [[1, 0, 0, 0], [0, 1, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 1]]
    structured_cases.append(("U23_x2_r3_n6", 2, 4, 3, u23_2))
    pg32_all = [list(v) for v in itertools.product((0, 1), repeat=4) if any(v)]
    for ext in pg32_all:
        if ext not in u23_2:
            structured_cases.append((f"U23_x2_ext_{ext}_r3_n7", 2, 4, 3, u23_2 + [ext]))
    # (iv) r = 3, n = 7, R = 3 (delta=1): 6-point 3-line ternary matroid + extensions AND true ternary M(K_4) (4 lines) + extensions
    ternary_6pt_3lines = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [0, 1, 1], [1, 0, 1]]
    for ext3 in ([1, 1, 1], [1, 2, 0], [1, 2, 1], [1, 1, 2], [2, 1, 1]):
        structured_cases.append((f"Ternary6pt3Lines_ext_{ext3}_r3_n7", 3, 3, 3, ternary_6pt_3lines + [ext3]))
    true_mk4_f3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 2, 0], [0, 1, 2], [1, 0, 2]]
    rks_true_mk4 = fast_ranks(true_mk4_f3, 3, 3)
    dep_triples_mk4 = sum(1 for comb in itertools.combinations(range(6), 3) if rks_true_mk4[sum(1 << i for i in comb)] == 2)
    require(dep_triples_mk4 == 4, f"Expected 4 triangles in ternary M(K_4), got {dep_triples_mk4}")
    for ext3 in ([1, 1, 0], [1, 1, 1], [1, 1, 2]):
        structured_cases.append((f"TrueMK4_F3_ext_{ext3}_r3_n7", 3, 3, 3, true_mk4_f3 + [ext3]))
    # (v) r = 4, n = 8, 9, R = 4 (delta=1), s = 2: AG(3,2) + single-point extensions in F_2^4
    structured_cases.append(("AG32_r4_n8", 2, 4, 4, ag32))
    for ext in pg32_all:
        if ext not in ag32:
            structured_cases.append((f"AG32_ext_{ext}_r4_n9", 2, 4, 4, ag32 + [ext]))
    # (vi) r = 4, n = 7, 8, 9, R = 5 (delta=0), s = 3: U_{2,3} (+) U_{2,3} (+) U_{1,1} + extensions in F_2^5
    u23_2_1 = [v + [0] for v in u23_2] + [[0, 0, 0, 0, 1]]
    structured_cases.append(("U23_x2_e5_r4_n7", 2, 5, 4, u23_2_1))
    extra_f25 = [
        [1, 0, 0, 0, 1], [0, 1, 0, 0, 1], [0, 0, 1, 0, 1], [0, 0, 0, 1, 1],
        [1, 0, 1, 0, 1], [0, 1, 0, 1, 1], [1, 1, 0, 0, 1], [0, 0, 1, 1, 1],
    ]
    for e1 in extra_f25:
        structured_cases.append((f"U23_x2_e5_1ext_r4_n8", 2, 5, 4, u23_2_1 + [e1]))
    for idx_a in range(len(extra_f25)):
        for idx_b in range(idx_a + 1, len(extra_f25)):
            structured_cases.append((f"U23_x2_e5_2ext_{idx_a}_{idx_b}_r4_n9", 2, 5, 4, u23_2_1 + [extra_f25[idx_a], extra_f25[idx_b]]))
    # (vii) r = 5, n = 9, 10, 11, R = 6 (delta=0), s = 3: U_{2,3}^3 + extensions in F_2^6
    u23_3_f2 = []
    for blk in range(3):
        for pair in ([1, 0], [0, 1], [1, 1]):
            row = [0] * 6
            row[2 * blk], row[2 * blk + 1] = pair[0], pair[1]
            u23_3_f2.append(row)
    structured_cases.append(("U23_x3_r5_n9", 2, 6, 5, u23_3_f2))
    ext_f26 = [[1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 1], [1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 0, 1]]
    for e1 in ext_f26:
        structured_cases.append(("U23_x3_1ext_r5_n10", 2, 6, 5, u23_3_f2 + [e1]))
    for idx_a in range(len(ext_f26)):
        for idx_b in range(idx_a + 1, len(ext_f26)):
            structured_cases.append((f"U23_x3_2ext_{idx_a}_{idx_b}_r5_n11", 2, 6, 5, u23_3_f2 + [ext_f26[idx_a], ext_f26[idx_b]]))

    for name_c, p, dim, r, vecs in structured_cases:
        n_sz = len(vecs)
        rks = fast_ranks(vecs, dim, p)
        rmax, dcl, dzfb, dmax, cmin, cmin_cf, _ = matroid_invariants_from_ranks(rks, n_sz, r)
        require(dcl <= dzfb <= dcl + 1, f"Duality failed on {name_c}")
        require(2 * rmax <= n_sz + dcl, f"Free-basis floor failed on {name_c}")
        require(n_sz >= nelson_norin_min_size(rmax, dcl) >= (1 << ((rmax - 1) // dcl + 1)) - 1, f"Nelson-Norin failed on {name_c}")
        require(cmin <= cmin_cf <= (2 * dcl + 1) * (n_sz - rmax), f"Max-claw-first inductive cost lemma failed on {name_c}")
        inductive_cost_checks += 1
        if cmin_cf > cmin:
            claw_first_strictly_higher_count += 1
        if dcl <= r - 1:
            gen_rhs = (n_sz - r - 1) * (r - dcl - 1)
            require(dmax >= gen_rhs, f"General-n ordering drop failed on {name_c}")
            nonvacuous_ordering_checks_general_applicable += 1
            if gen_rhs > 0:
                nonvacuous_ordering_checks_general_positive_rhs += 1
            else:
                nonvacuous_ordering_checks_general_zero_rhs += 1
            if n_sz == 2 * r + 1:
                ref_rhs = r * (r - dcl - 1) + (r - dcl)
                require(ref_rhs > 0 and dmax >= ref_rhs, f"Full n=2r+1 ordering drop failed on {name_c}")
                nonvacuous_ordering_checks_2r1 += 1
        duality_checks += 1
        free_basis_checks += 1
        exp_size_checks += 1

    require(nonvacuous_ordering_checks_2r1 >= 20, f"Too few non-vacuous n=2r+1 checks: {nonvacuous_ordering_checks_2r1}")
    require(nonvacuous_ordering_checks_general_positive_rhs >= 10, f"Too few positive-RHS general-n checks: {nonvacuous_ordering_checks_general_positive_rhs}")

    # 1C. Sampled affine matroids across F_2, F_3, F_5 + explicit non-empty contraction tracking
    for p in (2, 3, 5):
        for r in (2, 3, 4):
            if p ** r < 2 * r + 1:
                continue
            pool = [list(x) for x in itertools.product(range(p), repeat=r)]
            for _ in range(30):
                pts = rng.sample(pool, 2 * r + 1)
                aff = [[1] + pt for pt in pts]
                rks = fast_ranks(aff, r + 1, p)
                n = len(aff)
                rmax, dcl, dzfb, dmax, cmin, cmin_cf, _ = matroid_invariants_from_ranks(rks, n, r)
                require(dcl <= dzfb <= dcl + 1, f"Duality failed: d_cl={dcl}, d_zfb={dzfb}")
                require(2 * rmax <= n + dcl, f"Free-basis floor failed: R={rmax}, n={n}, d_cl={dcl}")
                require(n >= nelson_norin_min_size(rmax, dcl), "Nelson-Norin bound failed")
                require(cmin <= cmin_cf <= (2 * dcl + 1) * (n - rmax), "Max-claw-first inductive cost lemma failed")
                inductive_cost_checks += 1
                if cmin_cf > cmin:
                    claw_first_strictly_higher_count += 1
                if dcl <= r - 1:
                    gen_rhs = (n - r - 1) * (r - dcl - 1)
                    ref_rhs = r * (r - dcl - 1) + (r - dcl)
                    require(ref_rhs > 0 and dmax >= ref_rhs and dmax >= gen_rhs, "All-rank ordering drop failed")
                    nonvacuous_ordering_checks_2r1 += 1
                    nonvacuous_ordering_checks_general_applicable += 1
                    if gen_rhs > 0:
                        nonvacuous_ordering_checks_general_positive_rhs += 1
                    else:
                        nonvacuous_ordering_checks_general_zero_rhs += 1
                duality_checks += 1
                free_basis_checks += 1
                exp_size_checks += 1
                for _ in range(3):
                    sz = rng.randint(1, 3)
                    xmk = 0
                    for idx in rng.sample(range(n), sz):
                        xmk |= 1 << idx
                    _, reps, r_si = simplify_contraction(rks, n, xmk)
                    if reps:
                        _, dcl_si, _, _, _, _, _ = matroid_invariants_from_ranks(r_si, len(reps), r)
                        require(dcl_si <= dcl, f"Simple-contraction monotonicity failed: {dcl_si} > {dcl}")
                        nonempty_contraction_checks += 1
                    else:
                        trivial_rank0_contractions += 1

    # 1D. Universal hitting-complement inequality on 360 nonempty set families
    hitting_checks = 0
    for s in range(2, 8):
        for _ in range(60):
            fam = [rng.randint(1, (1 << s) - 1) for _ in range(rng.randint(2, 10))]
            tau = s + 1
            for sz in range(1, s + 1):
                found = any(
                    all((f & sum(1 << x for x in comb)) != 0 for f in fam)
                    for comb in itertools.combinations(range(s), sz)
                )
                if found:
                    tau = sz
                    break
            comp_sum = sum(s - f.bit_count() for f in fam)
            require(comp_sum >= (tau - 1) * s, "Universal hitting-complement inequality failed")
            hitting_checks += 1

    # 1E. Sparse-paving static-basis vs. dynamic-prefix dichotomy at r = 2, 3, 4, 5
    spm_witnesses: dict[str, object] = {}
    # Explicit maximal r = 2 ({012, 034}) and r = 3 (5 blocks on 7 elements)
    r2_blocks = [(1 << 0) | (1 << 1) | (1 << 2), (1 << 0) | (1 << 3) | (1 << 4)]
    spm_witnesses["r=2"] = exhaustive_sparse_paving_audit(5, 2, r2_blocks)
    require(spm_witnesses["r=2"]["static_frozen_basis_avg_exact"] == "3/2", "r=2 static avg mismatch")
    require(spm_witnesses["r=2"]["dynamic_uniform_tail_avg_exact"] == "7/4", "r=2 dynamic avg mismatch")

    subs3 = [sum(1 << x for x in comb) for comb in itertools.combinations(range(7), 4)]
    rng3 = random.Random(303)
    r3_blocks: list[int] = []
    avail3 = subs3[:]
    rng3.shuffle(avail3)
    for cand in avail3:
        if all((cand & h).bit_count() <= 2 for h in r3_blocks):
            r3_blocks.append(cand)
    require(len(r3_blocks) == 5, f"Expected 5 blocks at r=3, got {len(r3_blocks)}")
    spm_witnesses["r=3"] = exhaustive_sparse_paving_audit(7, 3, r3_blocks)
    require(spm_witnesses["r=3"]["static_frozen_basis_avg_exact"] == "2/1", "r=3 static avg mismatch")

    for r_val, seed_val, trials, cap_h in ((4, 104, 25, 11), (5, 555, 15, None)):
        n_val = 2 * r_val + 1
        subs = [sum(1 << x for x in comb) for comb in itertools.combinations(range(n_val), r_val + 1)]
        rng_spm = random.Random(seed_val)
        best_H: list[int] = []
        for _ in range(trials):
            avail = subs[:]
            rng_spm.shuffle(avail)
            cand_H: list[int] = []
            for cand in avail:
                if all((cand & h).bit_count() <= r_val - 1 for h in cand_H):
                    cand_H.append(cand)
            if cap_h is not None and len(cand_H) >= cap_h:
                cand_H = cand_H[:cap_h]
            if not best_H or len(cand_H) < len(best_H):
                best_H = cand_H
        for i_h in range(len(best_H)):
            for j_h in range(i_h + 1, len(best_H)):
                require((best_H[i_h] & best_H[j_h]).bit_count() <= r_val - 1, "Invalid sparse paving intersection")
        if cap_h is None:
            require(
                all(any((cand & h).bit_count() >= r_val for h in best_H) for cand in subs),
                "Expected inclusion-maximal sparse paving family at r=5",
            )
        rec = exhaustive_sparse_paving_audit(n_val, r_val, best_H)
        spm_witnesses[f"r={r_val}"] = rec
        # Verify BOTH static < r/2 AND dynamic uniform-tail & min-tail > r/2!
        require(Fraction(rec["static_frozen_basis_avg_exact"]) < Fraction(r_val, 2), f"Static avg not < r/2 at r={r_val}")
        require(Fraction(rec["dynamic_uniform_tail_avg_exact"]) > Fraction(r_val, 2), f"Dynamic avg not > r/2 at r={r_val}")
        require(Fraction(rec["dynamic_min_tail_avg_exact"]) > Fraction(r_val, 2), f"Dynamic min-tail avg not > r/2 at r={r_val}")
        require(rec["greedy_Delta_max"] >= (r_val + 2) // 2, f"Greedy drop failed at r={r_val}")

    require(spm_witnesses["r=4"]["static_frozen_basis_avg_exact"] == "44/23", "r=4 static avg != 44/23")
    require(spm_witnesses["r=4"]["dynamic_uniform_tail_avg_exact"] == "2339/690", "r=4 dynamic avg != 2339/690")
    require(spm_witnesses["r=4"]["dynamic_min_tail_avg_exact"] == "327/115", "r=4 min-tail avg != 327/115")
    require(spm_witnesses["r=5"]["static_frozen_basis_avg_exact"] == "150/61", "r=5 static avg != 150/61")
    require(spm_witnesses["r=5"]["dynamic_uniform_tail_avg_exact"] == "9497/2135", "r=5 dynamic avg != 9497/2135")
    require(spm_witnesses["r=5"]["dynamic_min_tail_avg_exact"] == "1713/427", "r=5 min-tail avg != 1713/427")

    return {
        "pg_sharp_attained": pg_attained,
        "ag32_sparse_paving_sharp": {"R": rmax_ag, "d_cl": dcl_ag, "d_zfb": dzfb_ag},
        "punctured_ag32_sharp": {"R": rmax_pag, "n": 7, "d_cl": dcl_pag, "d_zfb": dzfb_pag},
        "duality_checks": duality_checks,
        "nonempty_contraction_checks": nonempty_contraction_checks,
        "trivial_rank0_contractions": trivial_rank0_contractions,
        "free_basis_checks": free_basis_checks,
        "exponential_and_nelson_norin_checks": exp_size_checks,
        "inductive_ordering_cost_max_claw_first_checks": inductive_cost_checks,
        "claw_first_strictly_higher_than_unrestricted": claw_first_strictly_higher_count,
        "nonvacuous_ordering_drop_checks_2r1_all_positive_rhs": nonvacuous_ordering_checks_2r1,
        "nonvacuous_ordering_drop_checks_general_n_applicable": nonvacuous_ordering_checks_general_applicable,
        "nonvacuous_ordering_drop_checks_general_n_positive_rhs": nonvacuous_ordering_checks_general_positive_rhs,
        "nonvacuous_ordering_drop_checks_general_n_zero_rhs": nonvacuous_ordering_checks_general_zero_rhs,
        "hitting_complement_checks": hitting_checks,
        "sparse_paving_static_vs_dynamic": spm_witnesses,
    }


def poly_add(a: list[int], b: list[int], p: int) -> list[int]:
    ln = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(ln)]


def poly_sub(a: list[int], b: list[int], p: int) -> list[int]:
    ln = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(ln)]


def poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % p
    return out


def poly_deriv(a: list[int], p: int) -> list[int]:
    if len(a) <= 1:
        return [0]
    return [(i * a[i]) % p for i in range(1, len(a))]


def poly_det(mat: list[list[list[int]]], p: int) -> list[int]:
    n = len(mat)
    if n == 1:
        return mat[0][0][:]
    res = [0]
    for c in range(n):
        minor = [[mat[r][j] for j in range(n) if j != c] for r in range(1, n)]
        term = poly_mul(mat[0][c], poly_det(minor, p), p)
        res = poly_add(res, term, p) if (c % 2 == 0) else poly_sub(res, term, p)
    return res


def pivoted_fiber_jacobian_analysis(
    u_pts: list[list[int]], v_pts: list[list[int]], edges: list[tuple[int, int]], p: int, pivot_edges: list[int]
) -> dict[str, object]:
    """Exact pivot-corrected projection elimination S = U^T (B_{U,E'} - B_{U,B} A) and
    fiber-Jacobian tensor span T_fib_U over F_p."""
    nu = len(u_pts)
    r = len(u_pts[0])
    e_cnt = len(edges)
    rv = len(pivot_edges)
    rem_edges = [e for e in range(e_cnt) if e not in pivot_edges]
    m = len(rem_edges)
    # Solve P_B * A = P_{E'} where columns of P_B are (1, v_{j(e)}) for e in pivot_edges
    pb_cols = [[1] + v_pts[edges[e][1]] for e in pivot_edges]
    pe_cols = [[1] + v_pts[edges[e][1]] for e in rem_edges]
    dim_v = r + 1
    # Augmented matrix [P_B | P_{E'}] of size dim_v x (rv + m)
    aug = [[pb_cols[c][row] % p for c in range(rv)] + [pe_cols[c][row] % p for c in range(m)] for row in range(dim_v)]
    r0 = 0
    for col in range(rv):
        piv = next((row for row in range(r0, dim_v) if aug[row][col] % p != 0), -1)
        require(piv != -1, "Chosen pivot_edges do not have independent (1, v_j) projections")
        aug[r0], aug[piv] = aug[piv], aug[r0]
        inv = pow(aug[r0][col], p - 2, p)
        aug[r0] = [(x * inv) % p for x in aug[r0]]
        for row in range(dim_v):
            if row != r0 and aug[row][col]:
                f = aug[row][col]
                aug[row] = [(aug[row][c] - f * aug[r0][c]) % p for c in range(rv + m)]
        r0 += 1
    for row in range(rv, dim_v):
        require(all(aug[row][rv + c] == 0 for c in range(m)), "Remaining edge outside V-projection span")
    a_mat = [[aug[row][rv + c] % p for c in range(m)] for row in range(rv)]

    # Build exact pivot-corrected U-incidence matrix P_U = B_{U,E'} - B_{U,B} A (size nu x m)
    p_u = [[0] * m for _ in range(nu)]
    for col, e in enumerate(rem_edges):
        p_u[edges[e][0]][col] = (p_u[edges[e][0]][col] + 1) % p
        for i_b, eb in enumerate(pivot_edges):
            p_u[edges[eb][0]][col] = (p_u[edges[eb][0]][col] - a_mat[i_b][col]) % p

    # Contracted difference vectors S_alpha = U^T (P_U)_{:, alpha} in F_p^r
    s_vecs: list[list[int]] = []
    for col in range(m):
        vec = [0] * r
        for i_u in range(nu):
            coeff = p_u[i_u][col]
            if coeff:
                for coord in range(r):
                    vec[coord] = (vec[coord] + coeff * u_pts[i_u][coord]) % p
        s_vecs.append(vec)

    rks_s = fast_ranks(s_vecs, r, p)
    R_s = rks_s[(1 << m) - 1]
    qmap = exact_quotient_matroids(s_vecs, rks_s, r, p)

    # Enumerate ALL contracted circuits of S (including rank-1 parallel pairs!)
    t_fib_u: list[list[int]] = []
    w_by_k: dict[int, list[list[int]]] = {k: [] for k in range(1, r)}
    for mk in range(1, 1 << m):
        sz = mk.bit_count()
        rk = rks_s[mk]
        if sz != rk + 1 or rk < 1 or rk >= r:
            continue
        is_c = True
        tm = mk
        while tm:
            bit = tm & -tm
            if rks_s[mk ^ bit] != rk:
                is_c = False
                break
            tm ^= bit
        if not is_c:
            continue
        idxs = [i for i in range(m) if mk & (1 << i)]
        # Circuit vector c^{(C)} in ker(S_C)
        sub_s = [s_vecs[i] for i in idxs]  # size sz x r
        sub_st = [[sub_s[i][coord] for i in range(sz)] for coord in range(r)]  # r x sz
        _, ker_c = rref_and_nullspace(sub_st, p)
        require(len(ker_c) == 1, "Circuit nullspace not 1-dimensional")
        c_loc = ker_c[0]
        # Pivot-corrected incidence vector P_U c^{(C)} in F_p^{nu}
        pu_c = [0] * nu
        for loc_idx, col_idx in enumerate(idxs):
            if c_loc[loc_idx]:
                for i_u in range(nu):
                    pu_c[i_u] = (pu_c[i_u] + p_u[i_u][col_idx] * c_loc[loc_idx]) % p
        for k_lvl in range(rk, r):
            w_by_k[k_lvl].append(pu_c)
        # Right nullspace ker(S_C^T) in F_p^r (vectors w with w^T s_alpha = 0 for all alpha in C)
        _, ker_w = rref_and_nullspace(sub_s, p)
        require(len(ker_w) == r - rk, "Right nullspace dimension mismatch")
        for w in ker_w:
            t_fib_u.append([(ai * wc) % p for ai in pu_c for wc in w])

    dim_fu, _ = rref_and_nullspace(t_fib_u, p)
    d_k = {k: rref_and_nullspace(w_by_k[k], p)[0] for k in range(1, r)}
    abel_sum = sum(d_k[k] for k in range(1, r))
    bk_map = {k: (qmap[k][0] if k in qmap else R_s) for k in range(1, r)}
    return {
        "m": m,
        "R": R_s,
        "s_vecs": s_vecs,
        "bk_by_k": bk_map,
        "d_k": d_k,
        "abel_sum": abel_sum,
        "dim_T_fib_U": dim_fu,
        "tensors": t_fib_u,
    }


def suite2_jacobi_adjugate_and_pg32_witness() -> dict[str, object]:
    rng = random.Random(20262102)
    jacobi_checks = 0
    forced_singular_at_t0_checks = 0
    total_singular_at_t0_checks = 0
    identically_singular_poly_checks = 0

    # 2A. Characteristic-free Jacobi adjugate identity d/dt det A(t) = tr(adj(A(t)) A'(t)) over F_p[t]
    for p in (2, 3, 5, 17):
        for n_dim in (3, 4):
            for trial in range(12):
                mat = [[[rng.randrange(p) for _ in range(3)] for _ in range(n_dim)] for _ in range(n_dim)]
                if trial % 2 == 0:
                    for c in range(n_dim):
                        mat[n_dim - 1][c][0] = mat[0][c][0]
                    forced_singular_at_t0_checks += 1
                det_poly = poly_det(mat, p)
                if det_poly[0] == 0:
                    total_singular_at_t0_checks += 1
                if all(c == 0 for c in det_poly):
                    identically_singular_poly_checks += 1
                lhs = poly_deriv(det_poly, p)
                rhs = [0]
                for i in range(n_dim):
                    for j in range(n_dim):
                        minor = [[mat[r][c] for c in range(n_dim) if c != j] for r in range(n_dim) if r != i]
                        cof = poly_det(minor, p)
                        if (i + j) % 2 == 1:
                            cof = [(-x) % p for x in cof]
                        ap_ij = poly_deriv(mat[i][j], p)
                        rhs = poly_add(rhs, poly_mul(cof, ap_ij, p), p)
                ln = max(len(lhs), len(rhs))
                require(lhs + [0] * (ln - len(lhs)) == rhs + [0] * (ln - len(rhs)), f"Jacobi mismatch over F_{p}")
                jacobi_checks += 1

    # 2B. Universal B_U^T-kernel cancellation on 5 fixed bipartite graphs x 24 coordinate/field trials
    circ_graphs = [
        (2, 2, 1, [(0, 0), (0, 1), (1, 0), (1, 1)]),
        (3, 3, 1, [(i, j) for i in range(3) for j in range(3)]),
        (4, 3, 1, [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0), (3, 0), (3, 1), (3, 2)]),
        (4, 4, 2, [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 2), (3, 3)]),
        (5, 5, 1, [(i, i) for i in range(5)] + [((i + 1) % 5, i) for i in range(5)]),
    ]
    kernel_checks = 0
    for nu, nv, c_comp, edges in circ_graphs:
        e_cnt = len(edges)
        for r in (2, 3):
            for p in (3, 5, 17):
                for tr in range(4):
                    u_pts = [[rng.randrange(p) for _ in range(r)] for _ in range(nu)]
                    v_pts = [[rng.randrange(p) for _ in range(r)] for _ in range(nv)]
                    if tr == 0:
                        for j in range(nv):
                            v_pts[j][0] = 0
                    e_mat = [[1] + u_pts[a] + v_pts[b] for a, b in edges]
                    rv, _ = rref_and_nullspace([[1] + v for v in v_pts], p)
                    et = [[e_mat[i][j] for i in range(e_cnt)] for j in range(2 * r + 1)]
                    bu_t = [[1 if edges[e][0] == i else 0 for e in range(e_cnt)] for i in range(nu)]
                    _, ker_both = rref_and_nullspace(et + bu_t, p)
                    t_dim = len(ker_both)
                    n_m = e_cnt - rv
                    require(t_dim <= e_cnt - nu - rv + c_comp, "B_U^T kernel upper bound failed")
                    require(n_m - t_dim >= nu - c_comp, "Universal B_U^T kernel cancellation failed")
                    kernel_checks += 1

    # 2C. Exact pivot-corrected fiber-Jacobian witnesses:
    #     (i) 4-leaf star (r = 3, R = 2, u_0 = 3): pivot correction annihilates simultaneous e_3 translation,
    #         and dim T = 1 = Phi_U + (r - R)(u_0 - R)_+ (single tail, not double-counted).
    star_u = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 0]]
    star_v = [[0, 0, 0]]
    star_edges = [(0, 0), (1, 0), (2, 0), (3, 0)]
    star_res = pivoted_fiber_jacobian_analysis(star_u, star_v, star_edges, 5, [0])
    require(star_res["dim_T_fib_U"] == 1 and star_res["abel_sum"] == 1, f"Star witness mismatch: {star_res}")
    # Verify simultaneous translation by e_3 = (0,0,1) on all 4 U-vertices is annihilated by corrected tensor
    trans_e3 = [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1]
    for tvec in star_res["tensors"]:
        dot = sum(a * b for a, b in zip(tvec, trans_e3)) % 5
        require(dot == 0, "Pivot-corrected star tensor failed to annihilate simultaneous e_3 translation")
    star_phi_u = sum(max(0, 3 - star_res["bk_by_k"][k]) for k in range(1, star_res["R"]))  # k = 1 only -> 0
    star_single_tail = (3 - star_res["R"]) * max(0, 3 - star_res["R"])  # 1 * 1 = 1
    require(star_phi_u == 0 and star_single_tail == 1 and star_res["dim_T_fib_U"] == star_phi_u + star_single_tail,
            "Star single-tail equality failed")

    #     (ii) C_10 over F_3 (r = 2, u_0 = 4, pivot edges [0, 2, 4] of full V-rank 3)
    u_ex = [[1, 0], [0, 2], [0, 1], [1, 2], [2, 0]]
    v_ex = [[2, 0], [1, 1], [1, 0], [2, 1], [2, 2]]
    edges_c10 = [(i, i) for i in range(5)] + [((i + 1) % 5, i) for i in range(5)]
    c10_res = pivoted_fiber_jacobian_analysis(u_ex, v_ex, edges_c10, 3, [0, 2, 4])
    phi_u_c10 = max(0, 4 - c10_res["bk_by_k"][1])
    require((c10_res["dim_T_fib_U"], c10_res["abel_sum"], phi_u_c10) == (2, 2, 1),
            f"Pivot-corrected C_10 witness mismatch: {(c10_res['dim_T_fib_U'], c10_res['abel_sum'], phi_u_c10)}")

    #     (iii) Explicit K_{2,2} refutation of naive s_{U|V} <= s_E - s_v: s_E = 2, s_v = 2, s_{U|V} = 1 > 0
    k22_u = [[0, 0], [1, 0]]
    k22_v = [[0, 0], [0, 1]]
    k22_edges = [(0, 0), (0, 1), (1, 0), (1, 1)]
    e_k22 = [[1] + k22_u[a] + k22_v[b] for a, b in k22_edges]
    rks_e_k22 = fast_ranks(e_k22, 5, 5)
    rks_v_k22 = fast_ranks([[1] + v for v in k22_v], 3, 5)
    _, s_e_k22, _, _, _, _, _ = matroid_invariants_from_ranks(rks_e_k22, 4, 4)
    _, s_v_k22, _, _, _, _, _ = matroid_invariants_from_ranks(rks_v_k22, 2, 2)
    _, reps_k22, r_si_k22 = simplify_contraction(rks_e_k22, 4, (1 << 0) | (1 << 1))
    _, s_uv_k22, _, _, _, _, _ = matroid_invariants_from_ranks(r_si_k22, len(reps_k22), 2)
    require((s_e_k22, s_v_k22, s_uv_k22) == (2, 2, 1) and s_uv_k22 > s_e_k22 - s_v_k22,
            f"K_2,2 counterexample mismatch: {(s_e_k22, s_v_k22, s_uv_k22)}")

    # 2D. 9-point F_11 example separating true linear-algebra b_2^* = 3 from naive closure count 4
    f11_pts = [[1, x, y] for x, y in ((9, 9), (8, 8), (4, 4), (8, 4), (3, 8), (9, 1), (3, 1), (7, 8), (5, 10))]
    rks_f11 = fast_ranks(f11_pts, 3, 11)
    qmap_f11 = exact_quotient_matroids(f11_pts, rks_f11, 3, 11)
    b2_true_f11 = qmap_f11[2][0]
    b2_naive_f11 = closure_generation_count_naive(rks_f11, 9, 2)
    require(b2_true_f11 == 3 and b2_naive_f11 == 4, f"F_11 separation failed: true={b2_true_f11}, naive={b2_naive_f11}")

    # 2E. Sharp F_{16}^4 counterexample S = PG(3, 2) U {x} via exact GF(16) circuit-relation elimination
    pg32 = [list(v) for v in itertools.product((0, 1), repeat=4) if any(v)]
    s_gf16 = pg32 + [[1, 2, 4, 8]]
    rks_px = fast_ranks_gf16(s_gf16, 4)
    r_px, s_px, dz_px, _, _, _, _ = matroid_invariants_from_ranks(rks_px, 16, 3)
    circ_cnt_px, span_dim_px, bk_px = exact_quotient_ranks_gf16(s_gf16, rks_px, 4)
    require((r_px, s_px, dz_px) == (4, 2, 2), f"PG(3,2) U {{x}} rank/dcl mismatch: {(r_px, s_px, dz_px)}")
    require(circ_cnt_px == {1: 0, 2: 35, 3: 105, 4: 1008}, f"Circuit counts mismatch: {circ_cnt_px}")
    require(span_dim_px == {1: 0, 2: 11, 3: 11, 4: 12}, f"Span dims mismatch: {span_dim_px}")
    require(bk_px == {1: 16, 2: 5, 3: 5, 4: 4}, f"Exact GF(16) b_k^* mismatch: {bk_px}")
    # Also check Nelson-Norin sharp spanning bound at k = s + 1 = 3: b_3^* = 5 <= 2 + floor(16/3) = 7
    require(bk_px[3] == r_px + 1 and bk_px[3] <= s_px + 16 // 3 and 2 * bk_px[3] <= 16 + s_px,
            "PG(3,2) U {x} spanning checks failed")

    return {
        "jacobi_adjugate_checks": jacobi_checks,
        "forced_singular_at_t0_checks": forced_singular_at_t0_checks,
        "total_singular_at_t0_checks": total_singular_at_t0_checks,
        "identically_singular_poly_checks": identically_singular_poly_checks,
        "bipartite_kernel_cancellation_trials": kernel_checks,
        "bipartite_fixed_graphs_count": len(circ_graphs),
        "star_pivot_correction_witness": {
            "dim_T_fib_U": star_res["dim_T_fib_U"],
            "abel_sum": star_res["abel_sum"],
            "phi_U": star_phi_u,
            "single_tail": star_single_tail,
            "simultaneous_e3_translation_annihilated": True,
        },
        "c10_pivot_corrected_witness": {
            "pivot_edges": [0, 2, 4],
            "m": c10_res["m"],
            "R": c10_res["R"],
            "dim_T_fib_U": c10_res["dim_T_fib_U"],
            "abel_sum": c10_res["abel_sum"],
            "phi_U": phi_u_c10,
        },
        "k22_contraction_refutation": {"s_E": s_e_k22, "s_v": s_v_k22, "s_U_given_V": s_uv_k22},
        "f11_9pt_quotient_vs_closure_witness": {"b2_true_linear_algebra": b2_true_f11, "b2_naive_closure_count": b2_naive_f11},
        "pg32_plus_x_gf16_witness": {
            "m": 16,
            "R": r_px,
            "d_cl": s_px,
            "d_zfb": dz_px,
            "circuit_counts_by_rank": {str(k): v for k, v in circ_cnt_px.items()},
            "cumulative_W_dims": {str(k): v for k, v in span_dim_px.items()},
            "exact_bk_star": {str(k): v for k, v in bk_px.items()},
        },
    }


def peel_mask(rks: list[int], cur_mk: int, max_rk: int) -> int:
    mk = cur_mk
    while mk.bit_count() > 2:
        found = -1
        best_sz = max_rk + 2
        sub = mk
        while sub > 0:
            sz = sub.bit_count()
            if 3 <= sz <= max_rk + 1 and sz < best_sz and rks[sub] < sz:
                best_sz = sz
                found = sub.bit_length() - 1
                if best_sz == 3:
                    break
            sub = (sub - 1) & mk
        if found == -1:
            break
        mk ^= 1 << found
    return mk


def edmonds_matroid_partition_intersection(
    rks: list[int], t_elems: list[int], blocks: list[list[int]]
) -> tuple[list[int], int]:
    ew: list[int] = []
    blk_of: dict[int, int] = {}
    for b_idx, blk in enumerate(blocks):
        for el in blk:
            ew.append(t_elems[el])
            blk_of[t_elems[el]] = b_idx
    indep_mk = 0
    used_blk: dict[int, int] = {}
    while True:
        x1 = {e for e in ew if not (indep_mk & (1 << e)) and rks[indep_mk | (1 << e)] > rks[indep_mk]}
        x2 = {e for e in ew if not (indep_mk & (1 << e)) and blk_of[e] not in used_blk}
        direct = x1 & x2
        if direct:
            pick = min(direct)
            indep_mk |= 1 << pick
            used_blk[blk_of[pick]] = pick
            continue
        adj_ex: dict[int, list[int]] = {e: [] for e in ew}
        in_i = [e for e in ew if indep_mk & (1 << e)]
        out_i = [e for e in ew if not (indep_mk & (1 << e))]
        cur_rk = rks[indep_mk]
        for y in in_i:
            base = indep_mk ^ (1 << y)
            for x in out_i:
                if x not in x1 and rks[base | (1 << x)] == cur_rk:
                    adj_ex[y].append(x)
        for x in out_i:
            b = blk_of[x]
            if b in used_blk:
                y = used_blk[b]
                if y != x:
                    adj_ex[x].append(y)
        parent: dict[int, int | None] = {x: None for x in sorted(x1)}
        queue = list(sorted(x1))
        target = None
        while queue and target is None:
            u = queue.pop(0)
            if u in x2:
                target = u
                break
            for w in adj_ex[u]:
                if w not in parent:
                    parent[w] = u
                    queue.append(w)
        if target is not None:
            cur: int | None = target
            while cur is not None:
                indep_mk ^= 1 << cur
                cur = parent[cur]
            used_blk = {blk_of[e]: e for e in ew if indep_mk & (1 << e)}
        else:
            reach = set(parent.keys())
            a_set = [e for e in ew if e not in reach]
            a_mk = sum(1 << e for e in a_set)
            rk_p_comp = len({blk_of[e] for e in reach})
            require(rks[a_mk] + rk_p_comp == indep_mk.bit_count(), "Edmonds minimax failed")
            return [e for e in ew if indep_mk & (1 << e)], a_mk


def run_edmonds_peeling_on_matroid(
    rks: list[int], bk_map: dict[int, int], m: int, rmax: int, l_cut: int
) -> tuple[bool, bool, dict[str, int]]:
    t2l = peel_mask(rks, (1 << m) - 1, 2 * l_cut)
    d2l = m - t2l.bit_count()
    t_el = [i for i in range(m) if t2l & (1 << i)]
    pos = {el: idx for idx, el in enumerate(t_el)}
    n_t = len(t_el)
    adj = [0] * n_t
    for y in range(m):
        if t2l & (1 << y):
            continue
        lows = []
        sub = t2l
        while sub > 0:
            if 2 <= sub.bit_count() <= l_cut and rks[sub | (1 << y)] == rks[sub]:
                minimal = True
                ts = sub
                while ts:
                    bit = ts & -ts
                    if rks[(sub ^ bit) | (1 << y)] == rks[sub ^ bit]:
                        minimal = False
                        break
                    ts ^= bit
                if minimal:
                    lows.append(sub)
            sub = (sub - 1) & t2l
        require(len(lows) <= 1, "Non-unique low support")
        if len(lows) == 1:
            mk_c = lows[0]
            b1 = mk_c & -mk_c
            b2 = (mk_c ^ b1) & -(mk_c ^ b1)
            u, v = pos[b1.bit_length() - 1], pos[b2.bit_length() - 1]
            adj[u] |= 1 << v
            adj[v] |= 1 << u

    max_rk_u = 0
    for umk in range(1 << n_t):
        if all(not ((umk & (1 << i)) and (adj[i] & umk)) for i in range(n_t)):
            orig_mk = sum(1 << t_el[i] for i in range(n_t) if umk & (1 << i))
            if rks[orig_mk] > max_rk_u:
                max_rk_u = rks[orig_mk]

    alive = (1 << n_t) - 1
    z_cnt = 0
    while True:
        bv, bd = -1, 1
        for i in range(n_t):
            if alive & (1 << i):
                dg = (adj[i] & alive).bit_count()
                if dg > bd:
                    bd, bv = dg, i
        if bv == -1:
            break
        alive ^= 1 << bv
        z_cnt += 1
    blocks: list[list[int]] = []
    p_edges = 0
    rem = alive
    for i in range(n_t):
        if not (rem & (1 << i)):
            continue
        nb = adj[i] & rem
        if nb == 0:
            blocks.append([i])
            rem ^= 1 << i
        else:
            j = nb.bit_length() - 1
            blocks.append([i, j])
            p_edges += 1
            rem ^= (1 << i) | (1 << j)
    require(2 * z_cnt + p_edges <= d2l, "Degree-<=1 edge budget 2z + p <= d_{2L} failed")
    indep_set, a_mk = edmonds_matroid_partition_intersection(rks, t_el, blocks)
    require(len(indep_set) <= max_rk_u, "Edmonds common independent set exceeded max_rk_U")
    u0, u2, w_mk = 0, 0, 0
    for blk in blocks:
        orig_blk = [t_el[idx] for idx in blk]
        if all(bool(a_mk & (1 << el)) for el in orig_blk):
            for el in orig_blk:
                w_mk |= 1 << el
        else:
            if len(blk) == 1:
                u0 += 1
            else:
                u2 += 1
    rw = rks[w_mk]
    require(rw + u0 + u2 <= len(indep_set) <= max_rk_u, "Edmonds witness rank bound failed")
    k_eval = max(2 * l_cut, rw)
    if k_eval <= rmax:
        bk_true = bk_map[k_eval]
        require(bk_true <= z_cnt + u0 + 2 * u2 + rw, "Edmonds peeling quotient-rank bound failed")
        require(2 * bk_true + rw <= d2l + 3 * max_rk_u, "Eliminated 2*b + R_W <= d_{2L} + 3*s_eff failed")
        return True, (bk_true > rmax), {"j": k_eval, "b_j": bk_true, "R": rmax, "R_W": rw, "d_2L": d2l, "s_eff": max_rk_u}
    return False, False, {}


def suite3_quotient_matroids_and_edmonds_intersection() -> dict[str, object]:
    rng = random.Random(20262103)
    quot_matroids = 0
    subset_agreements = 0
    quot_duality_checks = 0
    nelson_norin_spanning_checks = 0
    edmonds_peeling_checks = 0
    edmonds_bj_gt_R_checks = 0
    nontrivial_edmonds_witnesses: list[dict[str, object]] = []

    f7 = [list(v) for v in itertools.product((0, 1), repeat=3) if any(v)]
    ternary_6pt_3lines = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [0, 1, 1], [1, 0, 1]]
    true_mk4_f3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 2, 0], [0, 1, 2], [1, 0, 2]]
    ag32 = [[1, a, b, c] for a, b, c in itertools.product((0, 1), repeat=3)]
    u23_3 = []
    for b in range(3):
        for vec in ([1, 0], [0, 1], [1, 1]):
            row = [0] * 6
            row[2 * b], row[2 * b + 1] = vec[0], vec[1]
            u23_3.append(row)
    # 10-element rank-5 F_2 matroid = Fano F_7 (+) {e4, e5, e1+e4+e5} -> has b_2^* = 6 > R = 5!
    f7_ext = [v + [0, 0] for v in f7] + [[0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 1, 1]]

    fixtures: list[tuple[str, int, int, list[list[int]]]] = [
        ("Fano_F7", 2, 3, f7),
        ("Ternary_6pt_3Lines", 3, 3, ternary_6pt_3lines),
        ("True_M_K4_F3", 3, 3, true_mk4_f3),
        ("AG_3_2", 2, 4, ag32),
        ("Three_U23", 3, 6, u23_3),
        ("F7_plus_rank5_tail", 2, 5, f7_ext),
    ]
    for p, d, count in ((2, 4, 14), (3, 4, 14), (5, 4, 12)):
        pts = [list(v) for v in itertools.product(range(p), repeat=d) if any(v) and next(x for x in v if x != 0) == 1]
        for tr in range(count):
            fixtures.append((f"rand_F{p}_{tr}", p, d, rng.sample(pts, rng.choice((8, 9, 10)))))

    for name, p, d, vecs in fixtures:
        m = len(vecs)
        rks = fast_ranks(vecs, d, p)
        rmax, s, _, _, _, _, _ = matroid_invariants_from_ranks(rks, m, d - 1)
        qmap = exact_quotient_matroids(vecs, rks, d, p)
        bk_only = {k: qmap[k][0] for k in qmap}
        quot_matroids += 1
        for k in range(1, rmax + 1):
            bk, qvecs = qmap[k]
            qrks = fast_ranks(qvecs, bk, p) if bk > 0 else [0] * (1 << m)
            require(qrks[(1 << m) - 1] == bk, f"Quotient matroid full rank mismatch on {name}")
            for mk in range(1, 1 << m):
                if mk.bit_count() <= k + 1:
                    require(qrks[mk] == rks[mk], f"Subset rank mismatch on {name} k={k}")
                    subset_agreements += 1
            if k >= s + 1:
                _, s_mk, _, _, _, _, _ = matroid_invariants_from_ranks(qrks, m, max(0, bk - 1))
                require(s_mk <= s, f"d_cl(M_k)={s_mk} > s={s} on {name}")
                require(2 * bk <= m + s, f"Quotient-matroid duality failed on {name}")
                # Nelson-Norin strengthened spanning bounds for ALL k >= s + 1:
                require(bk <= s + m // 3, f"Nelson-Norin b_k^* <= s + floor(m/3) failed on {name} k={k}")
                require(bk * bk + s * bk <= 2 * m * s, f"Nelson-Norin b_k^*(b_k^*+s) <= 2ms failed on {name} k={k}")
                quot_duality_checks += 1
                nelson_norin_spanning_checks += 1

        for l_cut in (1, 2):
            checked, is_gt, info = run_edmonds_peeling_on_matroid(rks, bk_only, m, rmax, l_cut)
            if checked:
                edmonds_peeling_checks += 1
                if is_gt:
                    edmonds_bj_gt_R_checks += 1
                    if len(nontrivial_edmonds_witnesses) < 5:
                        nontrivial_edmonds_witnesses.append({"fixture": name, "L": l_cut, **info})

    # Explicit nontrivial Edmonds witnesses with b_j^* > R at L = 2 (2L = 4):
    #   (a) m = 10, R = 7 in F_2^7: U_{2,3}^{\oplus 2} (+) {e4, e5, e6} U {e0+e2+e4+e5+e6}
    #       -> b_4^* = 8 > R = 7, d_4 = 2, G_low has 2 matching edges, R_W = 4, j = 4 < 7!
    #   (b) m = 12, R = 8 in F_2^8: U_{2,3}^{\oplus 3} (+) {e6, e7} U {e0+e2+e4+e6+e7}
    #       -> b_4^* = 9 > R = 8, d_4 = 3, G_low has 3 matching edges, R_W = 3, j = 4 < 8!
    nontrivial_specs = [
        (
            "U23_x2_rank7_plus_rk5circ",
            7,
            [
                [1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0],
                [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0],
                [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1],
                [1, 0, 1, 0, 1, 1, 1],
            ],
        ),
        (
            "U23_x3_rank8_plus_rk5circ",
            8,
            [
                [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0],
                [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0],
                [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0],
                [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1],
                [1, 0, 1, 0, 1, 0, 1, 1],
            ],
        ),
    ]
    for fname, dim_f, vecs_f in nontrivial_specs:
        mf = len(vecs_f)
        rks_f = fast_ranks(vecs_f, dim_f, 2)
        qmap_f = exact_quotient_matroids(vecs_f, rks_f, dim_f, 2)
        bk_f = {k: qmap_f[k][0] for k in qmap_f}
        require(bk_f[4] == dim_f + 1, f"{fname} expected b_4^* = {dim_f + 1}, got {bk_f}")
        ch_f, gt_f, info_f = run_edmonds_peeling_on_matroid(rks_f, bk_f, mf, dim_f, 2)
        require(ch_f and gt_f, f"Expected nontrivial b_j^* > R Edmonds witness on {fname}: {(ch_f, gt_f, info_f)}")
        edmonds_peeling_checks += 1
        edmonds_bj_gt_R_checks += 1
        nontrivial_edmonds_witnesses.append({"fixture": fname, "L": 2, **info_f})

    # Also run Edmonds peeling at L = 1 on PG(3, 2) U {x} in F_{16}^4
    pg32 = [list(v) for v in itertools.product((0, 1), repeat=4) if any(v)]
    s_gf16 = pg32 + [[1, 2, 4, 8]]
    rks_px = fast_ranks_gf16(s_gf16, 4)
    _, _, bk_px = exact_quotient_ranks_gf16(s_gf16, rks_px, 4)
    ch_px, gt_px, info_px = run_edmonds_peeling_on_matroid(rks_px, bk_px, 16, 4, 1)
    require(ch_px, f"Edmonds peeling failed on PG(3,2) U {{x}}: {info_px}")
    edmonds_peeling_checks += 1
    if gt_px:
        edmonds_bj_gt_R_checks += 1
        nontrivial_edmonds_witnesses.append({"fixture": "PG32_plus_x_GF16", "L": 1, **info_px})
    require(edmonds_bj_gt_R_checks >= 1, "No nontrivial Edmonds witness with b_j^* > R")

    # Explicit AG(4, 2) fundamental-circuit support witness (m = 16, R = 5, s = 2, L = 2)
    ag42 = [[1, a, b, c, d_] for a, b, c, d_ in itertools.product((0, 1), repeat=4)]
    rks_ag42 = fast_ranks(ag42, 5, 2)
    r_ag42, s_ag42, dz_ag42, _, _, _, _ = matroid_invariants_from_ranks(rks_ag42, 16, 4)
    require((r_ag42, s_ag42, dz_ag42) == (5, 2, 3), "AG(4,2) invariant mismatch")
    b_idxs = [0, 8, 4, 2, 1]
    b_mk = sum(1 << i for i in b_idxs)
    for y in range(16):
        if not (b_mk & (1 << y)):
            supp_sz = sum(1 for i in b_idxs if rks_ag42[(b_mk ^ (1 << i)) | (1 << y)] == 5)
            require(supp_sz >= 3, "AG(4,2) support size < L + 1 = 3")
    require(math.comb(5, 3) <= 11 * math.comb(2, 0) and (5 ** 3 <= 16 * (3 ** 3)), "AG(4,2) union bound failed")

    return {
        "quotient_matroids_audited": quot_matroids,
        "subset_rank_agreements": subset_agreements,
        "quotient_duality_checks": quot_duality_checks,
        "nelson_norin_all_k_ge_s1_checks": nelson_norin_spanning_checks,
        "edmonds_peeling_end_to_end_checks": edmonds_peeling_checks,
        "edmonds_checks_with_bj_strictly_gt_R": edmonds_bj_gt_R_checks,
        "nontrivial_edmonds_witnesses": nontrivial_edmonds_witnesses,
        "ag42_basis_union_witness": {"m": 16, "R": 5, "d_cl": 2, "d_zfb": 3, "L": 2},
    }


def jordan_centroid_split(n: int, adj: list[int], alive: int, K: int) -> tuple[list[int], list[list[int]]]:
    """Deletes centroid set C_K from forest `alive` so every remaining component has <= K vertices
    and (K + 1) * |C_K| <= |alive|."""
    cur = alive
    centroids: list[int] = []
    finished: list[list[int]] = []

    def get_components(mask: int) -> list[list[int]]:
        seen = 0
        comps: list[list[int]] = []
        for u in range(n):
            if (mask & (1 << u)) and not (seen & (1 << u)):
                comp = []
                stack = [u]
                seen |= 1 << u
                while stack:
                    x = stack.pop()
                    comp.append(x)
                    nb = adj[x] & mask & ~seen
                    while nb:
                        bit = nb & -nb
                        y = bit.bit_length() - 1
                        seen |= bit
                        stack.append(y)
                        nb ^= bit
                comps.append(comp)
        return comps

    while cur:
        comps = get_components(cur)
        progressed = False
        for comp in comps:
            if len(comp) <= K:
                finished.append(comp)
                for u in comp:
                    cur ^= 1 << u
                progressed = True
                continue
            # Root tree at comp[0], compute postorder subtree sizes, pick deepest v with size >= K + 1
            root = comp[0]
            parent: dict[int, int] = {root: -1}
            order = [root]
            idx = 0
            while idx < len(order):
                u = order[idx]
                idx += 1
                nb = adj[u] & cur
                while nb:
                    bit = nb & -nb
                    v = bit.bit_length() - 1
                    nb ^= bit
                    if v not in parent:
                        parent[v] = u
                        order.append(v)
            sub_sz: dict[int, int] = {u: 1 for u in order}
            sub_verts: dict[int, list[int]] = {u: [u] for u in order}
            cut_v = -1
            for u in reversed(order):
                if sub_sz[u] >= K + 1:
                    cut_v = u
                    break
                p_u = parent[u]
                if p_u != -1:
                    sub_sz[p_u] += sub_sz[u]
                    sub_verts[p_u].extend(sub_verts[u])
            require(cut_v != -1, "Failed to find Jordan centroid")
            centroids.append(cut_v)
            # Remove entire subtree T_{cut_v} from active pool; components of T_{cut_v} \ {cut_v} have <= K vertices!
            sub_mask = sum(1 << x for x in sub_verts[cut_v])
            cur ^= sub_mask
            rem_sub = sub_mask ^ (1 << cut_v)
            for small_c in get_components(rem_sub):
                require(len(small_c) <= K, f"Centroid child component exceeded K={K}")
                finished.append(small_c)
            progressed = True
        require(progressed, "Centroid loop stalled")
    require((K + 1) * len(centroids) <= alive.bit_count(), "Jordan centroid budget (K+1)|C_K| <= N_+ failed")
    return centroids, finished


def suite4_fvs_telescoping_and_basis_complement() -> dict[str, object]:
    rng = random.Random(20262104)
    fvs_checks = 0
    centroid_checks = 0
    telescope_checks = 0
    collapse_checks = 0
    nested_conservation_checks = 0
    iu_conservation_checks = 0

    # 4A. Explicit Jordan centroid test on K_{1,5} at K = 1 (resolving B6.1)
    k15_adj = [0] * 6
    for leaf in range(1, 6):
        k15_adj[0] |= 1 << leaf
        k15_adj[leaf] |= 1 << 0
    c_k15, comps_k15 = jordan_centroid_split(6, k15_adj, (1 << 6) - 1, 1)
    require(c_k15 == [0] and len(comps_k15) == 5 and all(len(c) <= 1 for c in comps_k15),
            f"K_{{1,5}} centroid split failed: {c_k15}, {comps_k15}")
    centroid_checks += 1

    # 4B. 2-Core FVS + Jordan centroid splitting on 300 random graphs
    for _ in range(300):
        n = rng.randint(6, 22)
        p_edge = rng.uniform(0.12, 0.45)
        adj = [0] * n
        e_cnt = 0
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p_edge:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
                    e_cnt += 1
        alive = (1 << n) - 1
        z3, z2 = 0, 0
        while True:
            core = alive
            changed = True
            while changed:
                changed = False
                for i in range(n):
                    if (core & (1 << i)) and (adj[i] & core).bit_count() < 2:
                        core ^= 1 << i
                        changed = True
            if core == 0:
                break
            bv, bd = -1, -1
            for i in range(n):
                if core & (1 << i):
                    dg = (adj[i] & core).bit_count()
                    if dg > bd:
                        bd, bv = dg, i
            alive ^= 1 << bv
            if bd >= 3:
                z3 += 1
            else:
                z2 += 1
        ef = sum((adj[i] & alive).bit_count() for i in range(n) if alive & (1 << i)) // 2
        z_tot = z3 + z2
        require(z2 <= ef and 3 * z3 + 2 * z2 + ef <= e_cnt, "2-core FVS decomposition budget failed")
        require(2 * z_tot + ef <= e_cnt and 3 * z_tot <= e_cnt, "2-core FVS bounds failed")
        fvs_checks += 1
        # Test Jordan centroid splitting on the induced forest `alive`
        K_val = rng.randint(1, 3)
        cents, comps = jordan_centroid_split(n, adj, alive, K_val)
        require(all(len(c) <= K_val for c in comps), "Surviving component > K")
        centroid_checks += 1

    # 4C. Genuine graph-aligned centroid-split k-bucket submodular telescoping + basis-complement collapse
    #     Follows Theorem 5.1(2) verbatim: V_0 = isolated vertices of F BEFORE centroid deletions,
    #     F_+ = F \ V_0, and post-deletion singletons of F'_+ remain size-1 components packed into A'_1..A'_k.
    #     Also includes dense conflict graphs where max_indep_rk < R strictly caps the matroid rank.
    strict_rank_cap_telescopes = 0
    for p, d in ((2, 4), (3, 4), (5, 4)):
        pts = [list(v) for v in itertools.product(range(p), repeat=d) if any(v) and next(x for x in v if x != 0) == 1]
        for trial_idx in range(22):
            m = rng.choice((9, 10, 11))
            vecs = rng.sample(pts, m)
            rks = fast_ranks(vecs, d, p)
            R_mat = rks[(1 << m) - 1]
            p_edge_g = 0.22 if trial_idx < 18 else 0.72
            adj = [0] * m
            for i in range(m):
                for j in range(i + 1, m):
                    if rng.random() < p_edge_g:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
            max_indep_rk = 0
            indep_masks: list[int] = []
            for mk in range(1, 1 << m):
                if all(not ((mk & (1 << i)) and (adj[i] & mk)) for i in range(m)):
                    indep_masks.append(mk)
                    if rks[mk] > max_indep_rk:
                        max_indep_rk = rks[mk]

            for i_mk in rng.sample(indep_masks, min(12, len(indep_masks))):
                ri = rks[i_mk]
                cand_x = [j for j in range(m) if not (i_mk & (1 << j))]
                rng.shuffle(cand_x)
                x_mk = 0
                q = 0
                for j in cand_x:
                    if not (adj[j] & x_mk) and rks[i_mk | x_mk | (1 << j)] == ri + q + 1:
                        x_mk |= 1 << j
                        q += 1
                if q > 0:
                    nbr_x = 0
                    for j in range(m):
                        if x_mk & (1 << j):
                            nbr_x |= adj[j]
                    w_mk = i_mk & ~nbr_x
                    require(((w_mk | x_mk) & nbr_x) == 0, "W U X' not independent in G_low")
                    require(rks[w_mk] + q <= max_indep_rk, "Basis-complement collapse R_W + q <= s_eff failed")
                    collapse_checks += 1

            # Extract 2-core FVS -> forest F -> split V_0 (isolated in F) BEFORE Jordan centroid split on F_+!
            alive = (1 << m) - 1
            while True:
                core = alive
                ch = True
                while ch:
                    ch = False
                    for i in range(m):
                        if (core & (1 << i)) and (adj[i] & core).bit_count() < 2:
                            core ^= 1 << i
                            ch = True
                if core == 0:
                    break
                bv = max((i for i in range(m) if core & (1 << i)), key=lambda i: (adj[i] & core).bit_count())
                alive ^= 1 << bv
            v0_mask = 0
            for i in range(m):
                if (alive & (1 << i)) and (adj[i] & alive) == 0:
                    v0_mask |= 1 << i
            f_plus_mask = alive ^ v0_mask
            K_split = 2
            _, comps = jordan_centroid_split(m, adj, f_plus_mask, K_split)
            # 2-color each component of F'_+ (including size-1 post-deletion singletons as ([u], []))
            comp_ab: list[tuple[list[int], list[int]]] = []
            for comp in comps:
                if len(comp) == 1:
                    comp_ab.append((comp[:], []))
                    continue
                col_map: dict[int, int] = {comp[0]: 0}
                q_bfs = [comp[0]]
                c_mask = sum(1 << u for u in comp)
                while q_bfs:
                    u = q_bfs.pop(0)
                    nb = adj[u] & c_mask
                    while nb:
                        bit = nb & -nb
                        v = bit.bit_length() - 1
                        nb ^= bit
                        if v not in col_map:
                            col_map[v] = 1 - col_map[u]
                            q_bfs.append(v)
                side0 = [u for u in comp if col_map[u] == 0]
                side1 = [u for u in comp if col_map[u] == 1]
                if len(side0) >= len(side1):
                    comp_ab.append((side0, side1))
                else:
                    comp_ab.append((side1, side0))
            for k in (2, 3):
                buckets_a: list[list[int]] = [[] for _ in range(k)]
                buckets_b: list[list[int]] = [[] for _ in range(k)]
                for a_c, b_c in comp_ab:
                    tgt = min(range(k), key=lambda idx: len(buckets_a[idx]))
                    buckets_a[tgt].extend(a_c)
                    buckets_b[tgt].extend(b_c)
                a_all = [x for bkt in buckets_a for x in bkt]
                b_all = [x for bkt in buckets_b for x in bkt]
                m_max = max(len(bkt) for bkt in buckets_a)
                m_min = min(len(bkt) for bkt in buckets_a)
                require(m_max <= m_min + K_split and k * m_max <= len(a_all) + k * K_split, "Bin packing bound failed")
                a_all_mk = sum(1 << x for x in a_all)
                f_prev = v0_mask | a_all_mk
                lhs_sum = 0
                rhs_sum = rks[f_prev]
                for idx in range(k):
                    b_mk_l = sum(1 << x for x in buckets_b[idx])
                    a_mk_l = sum(1 << x for x in buckets_a[idx])
                    a_comp_l = v0_mask | (a_all_mk ^ a_mk_l)
                    u_l = a_comp_l | b_mk_l
                    for x in range(m):
                        if u_l & (1 << x):
                            require((adj[x] & u_l) == 0, "Bucket set U_l not independent in G_low!")
                    require(rks[u_l] <= max_indep_rk, "rk(U_l) > s_eff")
                    f_next = f_prev | b_mk_l
                    require(rks[f_next] + rks[a_comp_l] <= rks[f_prev] + rks[u_l], "Submodular step failed")
                    lhs_sum += rks[a_comp_l]
                    rhs_sum += rks[u_l]
                    f_prev = f_next
                require(rks[f_prev] + lhs_sum <= rhs_sum <= rks[v0_mask | a_all_mk] + k * max_indep_rk,
                        "Graph-aligned k-bucket telescope failed")
                telescope_checks += 1
                if max_indep_rk < R_mat:
                    strict_rank_cap_telescopes += 1

    require(strict_rank_cap_telescopes >= 10, f"Expected >= 10 strict rank-cap telescopes, got {strict_rank_cap_telescopes}")

    # 4D. PG(3, 2) refutation of naive R(m - R - s_eff) AND direct verification of repaired Theorem 5.2(2)
    #     across ALL subsets T_0 subseteq E (explicitly including T_0 = empty set on U_{2,2} and larger matroids!)
    pg32 = [list(v) for v in itertools.product((0, 1), repeat=4) if any(v)]
    rks_pg32 = fast_ranks(pg32, 4, 2)
    qmap_pg32 = exact_quotient_matroids(pg32, rks_pg32, 4, 2)
    phi_pg32 = sum(max(0, 11 - qmap_pg32[k][0]) for k in range(1, 4))
    require(phi_pg32 == 14 and phi_pg32 < 4 * (15 - 4 - 4), "PG(3,2) single-shell refutation mismatch")

    edgeless_subset_checks = 0
    # Explicit empty-set boundary check on U_{2,2} at u_0 = 3 (T_0 = empty -> R_0^* = 0, Phi_U = 1 = (2 - max(1, 0))*(3 - 2))
    u22_vecs = [[1, 0], [0, 1]]
    rks_u22 = fast_ranks(u22_vecs, 2, 3)
    qmap_u22 = exact_quotient_matroids(u22_vecs, rks_u22, 2, 3)
    phi_u22_3 = sum(max(0, 3 - qmap_u22[k][0]) for k in range(1, 2))
    require(phi_u22_3 == 1 and phi_u22_3 == max(0, 2 - max(1, 0)) * max(0, 3 - 2 - 0), "U_{2,2} empty-subset boundary failed")
    edgeless_subset_checks += 1

    edgeless_mats = [
        ("U22", 3, 2, u22_vecs),
        ("Fano_F7", 2, 3, [list(v) for v in itertools.product((0, 1), repeat=3) if any(v)]),
        ("AG32", 2, 4, [[1, a, b, c] for a, b, c in itertools.product((0, 1), repeat=3)]),
    ]
    pts_f3_4 = [list(v) for v in itertools.product(range(3), repeat=4) if any(v) and next(x for x in v if x != 0) == 1]
    for idx_e in range(6):
        edgeless_mats.append((f"rand_F3_{idx_e}", 3, 4, rng.sample(pts_f3_4, 7)))
    for ename, ep, ed, evecs in edgeless_mats:
        em = len(evecs)
        erks = fast_ranks(evecs, ed, ep)
        eR = erks[(1 << em) - 1]
        eqmap = exact_quotient_matroids(evecs, erks, ed, ep)
        for u0_val in (eR, eR + 1, em, em + 1):
            phi_u0 = sum(max(0, u0_val - eqmap[k][0]) for k in range(1, eR))
            for t0_mk in range(1 << em):
                d0 = em - t0_mk.bit_count()
                r0_star = erks[t0_mk]
                lb = max(0, eR - max(1, r0_star)) * max(0, u0_val - d0 - r0_star)
                require(phi_u0 >= lb, f"Repaired edgeless bound failed on {ename} u0={u0_val} t0={t0_mk}")
                edgeless_subset_checks += 1

    # 4E. Separate 500-tuple verifications of BOTH 3-shell Nested AND 3-shell Independent-Union conservation
    for _ in range(500):
        s, du, hf = rng.randint(0, 12), rng.randint(0, 8), rng.randint(0, 8)
        h2, h3, h4 = rng.randint(0, 6), rng.randint(0, 6), rng.randint(0, 6)
        d2, d3, d4, wg = rng.randint(0, 6), rng.randint(0, 6), rng.randint(0, 6), rng.randint(0, 6)
        hz = h2 + h3 + h4
        r = s + du + hf + hz + wg
        rall = s + hf
        r2 = rall + h2
        r3 = r2 + h3
        rg = r3 + h4
        b0 = r * r + r * s + du * (r + du)
        s24 = (h2 + d2) + (h3 + d3) + (h4 + d4)
        s34 = (h3 + d3) + (h4 + d4)
        lhs_nested = b0 + 2 * r * (hz + wg) + (h2 * (d2 + d3 + d4) + h3 * (d3 + d4) + h4 * d4) + r * hf
        rhs_nested = (
            2 * r * r
            + du * (du + hz + wg)
            + wg * (hz + wg)
            + h2 * (s24 + rall)
            + h3 * (s34 + r2)
            + h4 * (h4 + d4 + r3)
            + wg * rg
        )
        require(lhs_nested == rhs_nested, "3-shell Nested conservation identity failed")
        nested_conservation_checks += 1

    for _ in range(500):
        s, du, hf = rng.randint(0, 12), rng.randint(0, 8), rng.randint(0, 8)
        x2, x3, x4 = rng.randint(0, 6), rng.randint(0, 6), rng.randint(0, 6)
        b3 = rng.randint(0, x2)
        b4 = rng.randint(0, 2 * x2 + x3)
        d2, d3, d4, wg = rng.randint(0, 6), rng.randint(0, 6), rng.randint(0, 6), rng.randint(0, 6)
        bcum = b3 + b4
        gam = rng.randint(0, bcum)
        db = bcum - gam
        xz = x2 + x3 + x4
        hz = xz + gam
        r = s + du + hf + hz + wg
        rall = s + hf
        r2s = rall + x2
        r3s = r2s + x3
        r4s = r3s + x4
        rg = r4s + gam
        b0 = r * r + r * s + du * (r + du)
        def_iu = x2 * (d2 + d3 + d4) + x3 * (d3 + d4) + x4 * d4 + hz * db
        lhs_neg = (
            x2 * ((x2 + d2) + (x3 + b3 + d3) + (x4 + b4 + d4) + rall)
            + x3 * ((x3 + b3 + d3) + (x4 + b4 + d4) + r2s)
            + x4 * ((x4 + b4 + d4) + b3 + r3s)
            + gam * (b3 + b4 + r4s)
            + wg * rg
        )
        require(
            b0 + 2 * r * (hz + wg) + def_iu + r * hf
            == (2 * r * r + du * (du + hz + wg) + wg * (hz + wg)) + lhs_neg,
            "3-shell Independent-Union conservation identity failed",
        )
        iu_conservation_checks += 1

    return {
        "k15_jordan_centroid_witness": {"K": 1, "deleted_centroids": c_k15, "surviving_components": len(comps_k15)},
        "two_core_fvs_graph_checks": fvs_checks,
        "jordan_centroid_forest_checks": centroid_checks,
        "graph_aligned_kbucket_telescope_checks": telescope_checks,
        "strict_rank_cap_telescope_checks": strict_rank_cap_telescopes,
        "basis_complement_collapse_checks": collapse_checks,
        "pg32_naive_single_shell_refutation": {"Phi_U_PG32_at_11": phi_pg32, "naive_rhs": 28},
        "repaired_edgeless_subset_checks_incl_empty": edgeless_subset_checks,
        "nested_3shell_conservation_checks": nested_conservation_checks,
        "independent_union_3shell_conservation_checks": iu_conservation_checks,
    }


def nominal_linear_trunc(u0: int, ru: int, s1: int, r: int) -> int:
    if s1 <= 0:
        return r * u0
    tail = max(0, r - ru) * max(0, u0 - ru)
    if u0 <= ru or ru <= 0:
        return tail
    ag = max(0, ru - s1)
    hmax = min(ag, s1)
    b0 = max(0, u0 - 2 * s1)
    v0 = ag * (u0 - s1)
    v1 = v0 + hmax * (2 * b0 - u0 - ru + 2 * s1)
    return tail + max(0, min(v0, v1))


def closed_form_phi_envelope(r: int, u0: int, m: int, ru: int, s1: int, hv: int, r0: int, t: int) -> Fraction:
    tail = Fraction(max(0, r - ru) * max(0, u0 - ru), 1)
    if s1 <= 0:
        return Fraction(r * u0, 1)
    if u0 <= ru or ru <= 0:
        return tail
    ag = max(0, ru - s1)
    b_r0 = max(0, u0 - 2 * s1 + r0)
    b_nom = Fraction(max(0, ag * (u0 - s1) + hv * (2 * b_r0 - u0 - ru + 2 * s1)), 1)
    best = b_nom
    if 2 * hv <= s1:
        den_ac = ru + max(0, 4 * hv - s1)
        num_ac = ru * (ag * (u0 - s1) + hv * (4 * u0 - 2 * m - s1 - t - ru))
        best = max(best, Fraction(num_ac, den_ac))
        q2 = min(2 * hv, b_r0)
        num_clo = Fraction(q2 * (2 * b_r0 - q2), 4) + Fraction(hv * (3 * u0 - m - 2 * s1 - t), 2) + Fraction((ag - hv) * (u0 - s1 - hv), 1)
        best = max(best, num_clo)
        den_ed = 2 * ru + max(0, 3 * t + hv - 2 * s1)
        num_ed = ru * ((t + hv) * (3 * u0 - m - 2 * s1 - t) + 2 * (ag - hv) * (u0 - s1 - hv))
        best = max(best, Fraction(num_ed, den_ed))
    return tail + best


def phi_min_r0_zero_exact(
    r: int, u0: int, m: int, ru: int, s1: int, cache: dict[tuple[int, int, int, int, int], tuple[int, int]]
) -> tuple[int, int]:
    """Exact minimum over all h in [0, min(ru-s1, s1)], t in [0, s1] at R_0 = 0
    (monotone worst case in R_0), returning exact reduced rational (num, den) using pure int math."""
    key = (r, u0, m, ru, s1)
    cached = cache.get(key)
    if cached is not None:
        return cached
    tail = (r - ru) * (u0 - ru) if (r > ru and u0 > ru) else 0
    if s1 <= 0:
        res = (r * u0, 1)
        cache[key] = res
        return res
    if u0 <= ru or ru <= 0:
        res = (tail, 1)
        cache[key] = res
        return res
    ag = ru - s1
    hmax = ag if ag < s1 else s1
    b0 = u0 - 2 * s1 if u0 > 2 * s1 else 0
    base_nom = ag * (u0 - s1)
    slope_nom = 2 * b0 - u0 - ru + 2 * s1
    best_num, best_den = base_nom, 1  # h = 0
    for hv in range(1, hmax + 1):
        val_nom = base_nom + hv * slope_nom
        if val_nom < 0:
            val_nom = 0
        if 2 * hv > s1:
            if val_nom * best_den < best_num:
                best_num, best_den = val_nom, 1
            continue
        if val_nom * best_den >= best_num:
            continue
        den_ac = ru + (4 * hv - s1 if 4 * hv > s1 else 0)
        q2 = 2 * hv if 2 * hv < b0 else b0
        clo_c = q2 * (2 * b0 - q2) + 4 * (ag - hv) * (u0 - s1 - hv) + 2 * hv * (3 * u0 - m - 2 * s1)
        ac_c = ru * (base_nom + hv * (4 * u0 - 2 * m - s1 - ru))
        ed_base = 2 * (ag - hv) * (u0 - s1 - hv)
        ed_c = 3 * u0 - m - 2 * s1
        ru_hv = ru * hv
        two_hv = 2 * hv
        for t in range(0, s1 + 1):
            ac_num = ac_c - ru_hv * t
            if ac_num * best_den >= best_num * den_ac:
                continue
            clo_num = clo_c - two_hv * t
            if clo_num * best_den >= best_num * 4:
                continue
            den_ed = 2 * ru + (3 * t + hv - 2 * s1 if 3 * t + hv > 2 * s1 else 0)
            ed_num = ru * ((t + hv) * (ed_c - t) + ed_base)
            if ed_num * best_den >= best_num * den_ed:
                continue
            # All 4 bounds are strictly below best_num / best_den; take the exact max of the 4!
            c_num, c_den = val_nom, 1
            if ac_num * c_den > c_num * den_ac:
                c_num, c_den = ac_num, den_ac
            if clo_num * c_den > c_num * 4:
                c_num, c_den = clo_num, 4
            if ed_num * c_den > c_num * den_ed:
                c_num, c_den = ed_num, den_ed
            g = math.gcd(c_num, c_den)
            best_num, best_den = c_num // g, c_den // g
    res = (tail * best_den + best_num, best_den)
    cache[key] = res
    return res


def reduced_exhaustive_offdiag_r_le_30() -> dict[str, object]:
    """Exact reduced exhaustive check of the symmetric four-bound off-diagonal arithmetic
    envelope across ALL admissible parameter tuples for 2 <= r <= 30 (using exact monotonicity
    in R_0 -> 0, exact monotonicity in e -> 2*v_0, and exact affine minimization in s_v)."""
    cache: dict[tuple[int, int, int, int, int], tuple[int, int]] = {}
    reduced_checks_u = 0
    full_two_side_checks = 0
    min_num, min_den = 10**9, 1
    zero_margin_witnesses: list[dict[str, object]] = []

    def full_three_term_margin(
        r_: int, u0_: int, v0_: int, e_: int, rU_: int, rV_: int, su_: int, sv_: int, sE_: int
    ) -> Fraction:
        dU_ = (u0_ - rU_) * (r_ - su_)
        dV_ = (v0_ - rV_) * (r_ - sv_)
        s1_ = min(rU_, max(0, sE_ - sv_))
        s2_ = min(rV_, max(0, sE_ - su_))
        pu_n, pu_d = phi_min_r0_zero_exact(r_, u0_, e_ - rV_, rU_, s1_, cache)
        pv_n, pv_d = phi_min_r0_zero_exact(r_, v0_, e_ - rU_, rV_, s2_, cache)
        best = max(Fraction(dU_ + dV_), Fraction(dV_) + Fraction(pu_n, pu_d), Fraction(dU_) + Fraction(pv_n, pv_d))
        return best + r_ * sE_ + 2 * r_ * r_ - r_ * (2 * u0_ + 2 * v0_ - e_)

    # Explicitly verify the all-r zero-margin equality family (u0=v0=2r, e=4r, rU=rV=su=sv=r, sE=2r) for 2 <= r <= 30
    equality_family_verified = 0
    for r_eq in range(2, 31):
        fm = full_three_term_margin(r_eq, 2 * r_eq, 2 * r_eq, 4 * r_eq, r_eq, r_eq, r_eq, r_eq, 2 * r_eq)
        require(fm == 0, f"All-r equality family failed at r={r_eq}: margin={fm}")
        equality_family_verified += 1
    zero_margin_witnesses.append(
        {
            "r": 2, "u0": 4, "v0": 4, "e": 8, "rU": 2, "rV": 2, "su": 2, "sv": 2, "sE": 4,
            "full_margin": "0", "kind": "all_r_zero_term_equality_family",
        }
    )

    for r in range(2, 31):
        for u0 in range(r + 1, 2 * r + 1):
            base_need = 2 * r * (u0 - r)  # exact excess above 2*r^2 at e = 2*v0
            max_se = min(u0, 2 * (u0 - r) - 1)
            for v0 in range(u0, 2 * r + 1):
                for rV in range(1, r + 1):
                    sv_lo_base = max(0, 2 * rV - v0)
                    if sv_lo_base > min(rV, max_se):
                        continue
                    m_u = 2 * v0 - rV
                    sv_slope = r + rV - v0  # coefficient of sv in dV + r*(sv + d1)
                    const_v = (v0 - rV) * r
                    for d1 in range(0, max_se - sv_lo_base + 1):
                        sv_hi_d1 = min(rV, max_se - d1)
                        if sv_lo_base > sv_hi_d1:
                            continue
                        sv_star = sv_lo_base if sv_slope >= 0 else sv_hi_d1
                        min_dv_rse = const_v + r * d1 + sv_slope * sv_star
                        if min_dv_rse >= base_need:
                            continue
                        for rU in range(1, r + 1):
                            sv_hi = min(sv_hi_d1, rU + rV - d1)
                            su_lo = max(0, 2 * rU - u0)
                            sv_lo = max(sv_lo_base, su_lo - d1)
                            if sv_lo > sv_hi:
                                continue
                            sv_opt = sv_lo if sv_slope >= 0 else sv_hi
                            min_dv_rse_ru = const_v + r * d1 + sv_slope * sv_opt
                            if min_dv_rse_ru >= base_need:
                                continue
                            s1 = rU if rU < d1 else d1
                            pu_num, pu_den = phi_min_r0_zero_exact(r, u0, m_u, rU, s1, cache)
                            reduced_checks_u += 1
                            rem_opt = base_need - min_dv_rse_ru
                            m_num = pu_num - rem_opt * pu_den
                            if m_num >= 0:
                                if m_num * min_den < min_num * pu_den:
                                    g = math.gcd(m_num, pu_den)
                                    min_num, min_den = m_num // g, pu_den // g
                                if m_num == 0 and len(zero_margin_witnesses) < 8:
                                    sv_cands = range(sv_lo, sv_hi + 1) if sv_slope == 0 else (sv_opt,)
                                    found_zero = False
                                    for sv_w in sv_cands:
                                        sE_w = sv_w + d1
                                        for su_w in range(su_lo, min(rU, sE_w) + 1):
                                            fm = full_three_term_margin(r, u0, v0, 2 * v0, rU, rV, su_w, sv_w, sE_w)
                                            require(fm >= 0, "Negative full margin on U-side witness")
                                            if fm == 0:
                                                zero_margin_witnesses.append(
                                                    {
                                                        "r": r, "u0": u0, "v0": v0, "e": 2 * v0,
                                                        "rU": rU, "rV": rV, "su": su_w, "sv": sv_w, "sE": sE_w,
                                                        "full_margin": "0", "kind": "nontrivial_full_max_zero",
                                                    }
                                                )
                                                found_zero = True
                                                break
                                        if found_zero:
                                            break
                                continue
                            m_v = 2 * v0 - rU
                            for sv in range(sv_lo, sv_hi + 1):
                                sE = sv + d1
                                dv_rse = const_v + r * d1 + sv_slope * sv
                                if dv_rse >= base_need:
                                    continue
                                rem_here = base_need - dv_rse
                                if pu_num >= rem_here * pu_den:
                                    continue
                                su_hi = rU if rU < sE else sE
                                dV = (v0 - rV) * (r - sv)
                                need_here = base_need - r * sE
                                for su in range(su_lo, su_hi + 1):
                                    dU = (u0 - rU) * (r - su)
                                    if dU + dV >= need_here:
                                        continue
                                    s2 = rV if rV < (sE - su) else (sE - su)
                                    pv_num, pv_den = phi_min_r0_zero_exact(r, v0, m_v, rV, s2, cache)
                                    full_two_side_checks += 1
                                    mv_num = (dU - need_here) * pv_den + pv_num
                                    require(
                                        mv_num >= 0,
                                        f"Off-diagonal r<=30 FAILED at r={r}, u0={u0}, v0={v0}, rU={rU}, rV={rV}, su={su}, sv={sv}, sE={sE}",
                                    )
                                    if mv_num * min_den < min_num * pv_den:
                                        g = math.gcd(mv_num, pv_den)
                                        min_num, min_den = mv_num // g, pv_den // g
                                    if mv_num == 0 and len(zero_margin_witnesses) < 8:
                                        fm = full_three_term_margin(r, u0, v0, 2 * v0, rU, rV, su, sv, sE)
                                        require(fm >= 0, "Negative full margin on fallback witness")
                                        if fm == 0:
                                            zero_margin_witnesses.append(
                                                {
                                                    "r": r, "u0": u0, "v0": v0, "e": 2 * v0,
                                                    "rU": rU, "rV": rV, "su": su, "sv": sv, "sE": sE,
                                                    "full_margin": "0", "kind": "nontrivial_full_max_zero",
                                                }
                                            )

    require(len(zero_margin_witnesses) >= 2, "Expected at least 2 verified full-margin=0 witnesses")
    min_str = f"{min_num}" if min_den == 1 else f"{min_num}/{min_den}"
    return {
        "r_range": "2..30",
        "exact_reductions": ["R0 = 0 (monotone)", "e = 2*v0 (monotone)", "affine endpoint minimization in s_v"],
        "all_r_equality_family_verified_r2_to_30": equality_family_verified,
        "distinct_phi_min_states_cached": len(cache),
        "reduced_u_side_envelope_checks": reduced_checks_u,
        "two_side_fallback_checks": full_two_side_checks,
        "exact_min_margin": min_str,
        "verified_full_zero_margin_witnesses": zero_margin_witnesses,
    }


def suite5_balanced_all_r_filtration_and_deficits() -> dict[str, object]:
    # 5A. Exact refutation witnesses for naive linear-in-h nominal truncation (-r^2/12) & pure Turan (-r^2/6)
    refutation_margins: dict[str, int] = {}
    for r, c, nu, nv, e, se in ((4, 0, 8, 8, 16, 7), (25, 1, 51, 51, 102, 46), (30, 1, 61, 61, 122, 55), (60, 1, 121, 121, 242, 110)):
        u0, v0 = nu - c, nv - c
        s1 = se - r
        lu = nominal_linear_trunc(u0, r, s1, r)
        margin = (lu + r * se + 2 * r * r) - r * (2 * u0 + 2 * v0 - e)
        require(margin < 0, f"Expected negative margin on nominal linear truncation at r={r}, c={c}")
        refutation_margins[f"r={r},c={c}"] = margin

    for k in range(1, 31):
        r = 6 * k
        lu = nominal_linear_trunc(12 * k, r, 5 * k, r)
        require(12 * (lu + r * (11 * k) + 2 * r * r) + r * r == 12 * (r * (24 * k)), "Exact -r^2/12 identity failed")
        r3 = 3 * k
        u3, m3, s3, ag3 = 6 * k, 9 * k, 2 * k, k
        q1 = 6 * min(r3, 2 * ag3) * max(0, 2 * u3 - m3 - s3)
        q2 = 2 * min(2 * r3, 3 * ag3) * max(0, 3 * u3 - m3 - 3 * s3)
        q3 = min(3 * r3, 4 * ag3) * max(0, 4 * u3 - m3 - 6 * s3)
        require(max(q1, q2, q3) + 2 * r3 * r3 == 12 * r3 * ag3, "Exact -r^2/6 pure-Turan deficit identity failed")

    # 5B. U_{2,6} refutation of naive Phi_U >= r_U * e_0 (B7.1) & repaired B7.2 interface tuple
    #     On U_{2,6} (r = R = 2, u0 = 4, L = 1, m = 6, b_1^* = 6): Phi_U = max(0, 4 - 6) = 0 < r_U * e_0 = 4,
    #     while valid (R - 2L)_+ * e_0 = 0 <= Phi_U.
    u26_vecs = [[1, x] for x in range(6)]
    rks_u26 = fast_ranks(u26_vecs, 2, 7)
    qmap_u26 = exact_quotient_matroids(u26_vecs, rks_u26, 2, 7)
    phi_u26 = max(0, 4 - qmap_u26[1][0])
    require(qmap_u26[1][0] == 6 and phi_u26 == 0, "U_{2,6} quotient witness mismatch")

    #     Pointwise Python-to-Lean interface regression tuples (repaired B_ac & B_nom):
    #     (i)  r = 4, s1 = 3, h = 1, da = 0, t = 0, R0 = 0 -> Python env = 24/5 <= 5
    #     (ii) r = 5, s1 = 3, h = 1, da = 1, t = 1, R0 = 0 -> Python env = max(13, 25/2, 13, 14) = 14
    def lean_balanced_hyp_holds(r_: int, s1_: int, h_: int, da_: int, t_: int, phi_: int, is_branch_a: bool) -> bool:
        ag_ = h_ + da_
        if is_branch_a:
            if 2 * h_ <= s1_:
                return ag_ * (r_ + ag_) + h_ * r_ <= phi_ + 4 * h_ * h_
            return ag_ * (r_ + ag_) + h_ * r_ <= phi_ + 2 * h_ * s1_
        if 2 * h_ > s1_:
            return False
        if s1_ <= 2 * ag_ and not (ag_ * (r_ + ag_) + h_ * ag_ <= phi_ + h_ * s1_):
            return False
        if 4 * h_ <= s1_ and not (ag_ * (r_ + ag_) + h_ * ag_ <= phi_ + h_ * t_):
            return False
        if s1_ <= 4 * h_ and not (r_ * (ag_ * (r_ + ag_) + h_ * ag_) <= (r_ + (4 * h_ - s1_)) * phi_ + r_ * (h_ * t_)):
            return False
        if not (2 * ag_ * (r_ + ag_) + 2 * h_ * ag_ <= 2 * phi_ + h_ * (r_ + t_)):
            return False
        if 3 * t_ + h_ <= 2 * s1_ and not ((t_ + h_) * (r_ + 2 * ag_) + 2 * da_ * (r_ + da_) <= 2 * phi_ + (t_ + h_) * t_):
            return False
        if 2 * s1_ <= 3 * t_ + h_ and not (
            r_ * ((t_ + h_) * (r_ + 2 * ag_) + 2 * da_ * (r_ + da_))
            <= (2 * r_ + (3 * t_ + h_ - 2 * s1_)) * phi_ + r_ * (t_ + h_) * t_
        ):
            return False
        return True

    b72_env = closed_form_phi_envelope(4, 8, 12, 4, 3, 1, 0, 0)
    require(b72_env == Fraction(24, 5) and lean_balanced_hyp_holds(4, 3, 1, 0, 0, 5, False),
            "Repaired anti-clique interface tuple failed")
    b5_env = closed_form_phi_envelope(5, 10, 15, 5, 3, 1, 0, 1)
    require(b5_env == Fraction(14, 1) and lean_balanced_hyp_holds(5, 3, 1, 1, 1, 14, False),
            "Repaired nominal interface tuple (5,3,1,1,1,14) failed")

    # 5C. Restricted V-bracket exact identity (r=25 -> -54, r=3 -> +2) & unrestricted V-side repair
    old_v_neg = (48 - 15) * (25 - 13) + 25 * 13 + 25 * 15 + 2 * 625 - 2 * 25 * 48
    old_v_pos = (5 - 1) * (3 - 1) + 3 * 1 + 3 * 1 + 2 * 9 - 2 * 3 * 5
    require(old_v_neg == -54 and old_v_pos == 2, f"V-bracket witness mismatch: {(old_v_neg, old_v_pos)}")
    vside_checks = 0
    for r in range(1, 31):
        for rv in range(0, r + 1):
            for sv in range(0, rv + 1):
                for v0 in range(rv, 2 * r + 1):
                    dv = (v0 - rv) * (r - sv)
                    require(dv + r * sv + r * r == r * v0 + (r - rv) * (r - sv) + (2 * r - v0) * sv, "V-side identity failed")
                    require(dv + r * sv + r * r >= r * v0, "Unrestricted V-side inequality failed")
                    vside_checks += 1

    # 5D. Exhaustive balanced m = 3r, R = r (u0 = 2r, m = 3r, rU = r) verification across r = 1..55
    #     Checks 15,833 nominal Branch A implications at R0 = (s1 - 2h)_+ and EXACT two-sided pointwise
    #     equivalence between Python's full 4-bound envelope at R0 = 0 and the Lean Branch B hypotheses!
    balanced_branchA = 0
    balanced_branchB = 0
    branchB_strict_below_rejected = 0
    for r in range(1, 56):
        for s1 in range(0, r + 1):
            ag = r - s1
            hmax = min(ag, s1)
            for hv in range(0, hmax + 1):
                da = ag - hv
                r0_cut = max(0, s1 - 2 * hv)
                b_hi = max(0, 2 * r - 2 * s1 + r0_cut)
                val_a = ag * (2 * r - s1) + hv * (2 * b_hi - 3 * r + 2 * s1)
                require(val_a >= r * ag, f"Balanced Branch A failed at r={r}, s1={s1}, h={hv}")
                require(lean_balanced_hyp_holds(r, s1, hv, da, 0, max(0, val_a), True),
                        f"Branch A nominal Lean implication failed at {(r, s1, hv)}")
                balanced_branchA += 1
                if 2 * hv <= s1:
                    for t in range(0, s1 + 1):
                        balanced_branchB += 1
                        env_b = closed_form_phi_envelope(r, 2 * r, 3 * r, r, s1, hv, 0, t)
                        phi_ceil = (env_b.numerator + env_b.denominator - 1) // env_b.denominator
                        require(env_b >= r * ag and phi_ceil >= r * ag, f"Balanced env < r*ag at {(r, s1, hv, t)}")
                        require(lean_balanced_hyp_holds(r, s1, hv, da, t, phi_ceil, False),
                                f"Branch B Lean interface mismatch at {(r, s1, hv, t)} phi={phi_ceil}")
                        if phi_ceil >= 1:
                            require(not lean_balanced_hyp_holds(r, s1, hv, da, t, phi_ceil - 1, False),
                                    f"Branch B Lean interface falsely accepted phi-1 at {(r, s1, hv, t)} phi={phi_ceil}")
                            branchB_strict_below_rejected += 1

    # 5E. Exact reduced exhaustive check of off-diagonal arithmetic envelope through r <= 30
    offdiag_exhaustive = reduced_exhaustive_offdiag_r_le_30()

    return {
        "nominal_linear_refutation_margins": refutation_margins,
        "u26_baseline_offset_refutation": {"Phi_U": phi_u26, "naive_rU_e0": 4, "valid_R_minus_2L_e0": 0},
        "repaired_python_lean_interface_regressions": {
            "anticlique_tuple": {"tuple": "(r=4,s1=3,h=1,da=0,t=0)", "python_envelope": str(b72_env), "phi_ceil": 5, "python_matches_repaired_lean_formula": True},
            "nominal_tuple": {"tuple": "(r=5,s1=3,h=1,da=1,t=1)", "python_envelope": str(b5_env), "phi_ceil": 14, "python_matches_repaired_lean_formula": True},
            "branchA_nominal_implication_checks_r1_to_55": balanced_branchA,
            "branchB_full_envelope_exact_equivalence_checks_r1_to_55": balanced_branchB,
            "branchB_phi_minus_1_strict_rejections": branchB_strict_below_rejected,
        },
        "restricted_vside_witnesses": {"r25_margin": old_v_neg, "r3_margin": old_v_pos},
        "unrestricted_vside_checks": vside_checks,
        "exhaustive_balanced_r1_to_55": {
            "branchA_checks": balanced_branchA,
            "branchB_checks": balanced_branchB,
            "total_checks": balanced_branchA + balanced_branchB,
        },
        "reduced_exhaustive_offdiag_r_le_30": offdiag_exhaustive,
    }


def main() -> int:
    t0 = time.perf_counter()
    print("=== Paper XXV Verifier: Closed-Independent Duality, Quotient Matroids & Edmonds Intersection ===")
    s1 = suite1_duality_exponential_and_sparse_paving()
    print(
        f"  [1/5] PASS Duality, Nelson-Norin & sparse-paving static/dynamic separation "
        f"({s1['duality_checks']} matroids, {s1['nonvacuous_ordering_drop_checks_2r1_all_positive_rhs']} positive 2r+1, "
        f"{s1['nonvacuous_ordering_drop_checks_general_n_positive_rhs']} positive general-n)"
    )
    s2 = suite2_jacobi_adjugate_and_pg32_witness()
    print(
        f"  [2/5] PASS Jacobi adjugate, pivot-corrected star/C_10, F_11 separation & GF(16) PG(3,2) U {{x}}"
    )
    s3 = suite3_quotient_matroids_and_edmonds_intersection()
    print(
        f"  [3/5] PASS Quotient matroids M_k & Edmonds peeling "
        f"({s3['subset_rank_agreements']} subset checks, {s3['edmonds_checks_with_bj_strictly_gt_R']} with b_j^* > R)"
    )
    s4 = suite4_fvs_telescoping_and_basis_complement()
    print(
        f"  [4/5] PASS 2-core FVS, Jordan centroid k-buckets ({s4['graph_aligned_kbucket_telescope_checks']}), "
        f"collapse & dual conservation"
    )
    s5 = suite5_balanced_all_r_filtration_and_deficits()
    od = s5["reduced_exhaustive_offdiag_r_le_30"]
    print(
        f"  [5/5] PASS Balanced r=1..55 ({s5['exhaustive_balanced_r1_to_55']['total_checks']}) & "
        f"reduced exhaustive off-diagonal r<=30 (min_margin={od['exact_min_margin']})"
    )

    elapsed = round(time.perf_counter() - t0, 3)
    receipt = {
        "paper": "25_closed_independent_duality_quotient_matroids_and_edmonds_intersection",
        "status": "PASS",
        "python_optimize_safe": True,
        "elapsed_sec": elapsed,
        "suite1_duality_and_sparse_paving": s1,
        "suite2_jacobi_and_pg32_gf16": s2,
        "suite3_quotient_matroids_and_edmonds": s3,
        "suite4_fvs_telescoping_and_collapse": s4,
        "suite5_balanced_filtration_and_deficits": s5,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"ALL 5 VERIFICATION SUITES PASSED in {elapsed:.3f}s -> {RECEIPT_PATH.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
