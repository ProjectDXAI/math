#!/usr/bin/env python3
"""
Deterministic Certificate Verifier for Standalone Paper III:
Non-Homomorphic Entropic Fibring, Harmonic Coalescence Duality, Zero-Collision
Modulo-2j Frontier Rings, and Higher-Moment Matrix Tomography.

Compatible with `python3 -O` (uses explicit RuntimeError checks rather than assert).
"""

import heapq
import itertools
import json
import math
from collections import Counter


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Certificate verification failed: {msg}")


def shannon_entropy(counts: Counter) -> float:
    tot = sum(counts.values())
    h = 0.0
    for c in counts.values():
        if c > 0:
            p = c / tot
            h -= p * math.log2(p)
    return h


def verify_non_homomorphic_pfr_fibring() -> dict:
    # 1. Non-abelian group G = S_4 (|G| = 24), independent non-uniform X, Y on S_4,
    # and nonlinear non-homomorphic map Phi : S_4 -> (Z / 7Z) x (Z / 5Z)
    elems = list(itertools.permutations(range(4)))
    idx_of = {g: i for i, g in enumerate(elems)}

    def inv_perm(g):
        inv = [0] * 4
        for i, gi in enumerate(g):
            inv[gi] = i
        return tuple(inv)

    def mul_perm(a, b):
        return tuple(a[b[i]] for i in range(4))

    def phi_s4(g):
        # Highly non-homomorphic coordinate/inversion map into abelian H = Z/7Z x Z/5Z
        invs = sum(1 for i in range(4) for j in range(i + 1, 4) if g[i] > g[j])
        disp = sum((i + 1) * (g[i] ** 2) for i in range(4))
        return ((invs * invs + disp) % 7, (g[0] + 3 * g[2] + invs) % 5)

    def sub_H(u, v):
        return ((u[0] - v[0]) % 7, (u[1] - v[1]) % 5)

    wx = {g: (idx_of[g] % 5) + 1 for g in elems[:15]}
    wy = {g: ((idx_of[g] * 3) % 7) + 1 for g in elems[4:22]}

    c_X, c_Y, c_Z = Counter(), Counter(), Counter()
    c_pX, c_pY, c_W, c_dH, c_C = Counter(), Counter(), Counter(), Counter(), Counter()
    c_WC, c_dHC = Counter(), Counter()
    c_ZW, c_XpX, c_YpY = Counter(), Counter(), Counter()

    for x, px in wx.items():
        c_X[x] += px
        c_pX[phi_s4(x)] += px
        c_XpX[(x, phi_s4(x))] += px
    for y, py in wy.items():
        c_Y[y] += py
        c_pY[phi_s4(y)] += py
        c_YpY[(y, phi_s4(y))] += py

    for x, px in wx.items():
        fx = phi_s4(x)
        for y, py in wy.items():
            w = px * py
            z = mul_perm(x, inv_perm(y))
            fz = phi_s4(z)
            fy = phi_s4(y)
            dh = sub_H(fx, fy)
            coc = sub_H(fz, dh)
            c_Z[z] += w
            c_W[fz] += w
            c_dH[dh] += w
            c_C[coc] += w
            c_WC[(fz, coc)] += w
            c_dHC[(dh, coc)] += w
            c_ZW[(z, fz)] += w

    H_X, H_Y, H_Z = shannon_entropy(c_X), shannon_entropy(c_Y), shannon_entropy(c_Z)
    H_pX, H_pY = shannon_entropy(c_pX), shannon_entropy(c_pY)
    H_W, H_dH, H_C = shannon_entropy(c_W), shannon_entropy(c_dH), shannon_entropy(c_C)

    d_G = H_Z - 0.5 * H_X - 0.5 * H_Y
    d_H = H_dH - 0.5 * H_pX - 0.5 * H_pY

    I_C_W = H_C + H_W - shannon_entropy(c_WC)
    I_C_dH = H_C + H_dH - shannon_entropy(c_dHC)
    H_Z_given_W = shannon_entropy(c_ZW) - H_W
    H_X_given_pX = shannon_entropy(c_XpX) - H_pX
    H_Y_given_pY = shannon_entropy(c_YpY) - H_pY
    delta_fiber = H_Z_given_W - 0.5 * H_X_given_pX - 0.5 * H_Y_given_pY

    lhs = d_G - d_H
    rhs = (I_C_W - I_C_dH) + delta_fiber
    residual_s4 = abs(lhs - rhs)
    require(H_C > 4.0, f"Expected large non-zero cocycle entropy on S_4, got {H_C}")
    require(residual_s4 < 1e-13, f"Non-homomorphic PFR seesaw residual too large: {residual_s4}")

    # 2. Full matrix rank p vs constant Forster sign-rank <= 3 on cyclic modular window M_{a,b} = 1[(a+b) mod p < T]
    p_win, T_win = 37, 11
    # Exact determinant over Z of the 37x37 reverse-circulant window matrix M_{a,b} = 1[(a+b) mod 37 < 11]:
    # eigenvalues are T_win and (zeta^{k T_win} - 1)/(zeta^k - 1), whose product has |det(M)| = T_win = 11 != 0!
    M_win = [[1 if ((a + b) % p_win) < T_win else 0 for b in range(p_win)] for a in range(p_win)]
    # Exact integer Gaussian elimination (Bareiss algorithm) for exact det(M_win) over Z:
    B_mat = [row[:] for row in M_win]
    prev_piv = 1
    det_sign = 1
    for k_idx in range(p_win):
        piv = next((r for r in range(k_idx, p_win) if B_mat[r][k_idx] != 0), None)
        require(piv is not None, "Cyclic modular window matrix unexpectedly singular over Q")
        if piv != k_idx:
            B_mat[k_idx], B_mat[piv] = B_mat[piv], B_mat[k_idx]
            det_sign = -det_sign
        pk = B_mat[k_idx][k_idx]
        for r in range(k_idx + 1, p_win):
            for c in range(k_idx + 1, p_win):
                B_mat[r][c] = (B_mat[r][c] * pk - B_mat[r][k_idx] * B_mat[k_idx][c]) // prev_piv
            B_mat[r][k_idx] = 0
        prev_piv = pk
    det_win = det_sign * B_mat[p_win - 1][p_win - 1]
    require(abs(det_win) == T_win, f"Expected |det(M_win)| = {T_win}, got {det_win}")

    # Check exact rank-3 trigonometric halfspace representation in R^3 with strictly nonzero margin:
    c_center = 0.5 * (T_win - 1)
    thresh = 0.5 * (math.cos(2.0 * math.pi * c_center / p_win) + math.cos(2.0 * math.pi * (c_center + 1) / p_win))
    min_abs_margin = float("inf")
    for a in range(p_win):
        theta_a = 2.0 * math.pi * (a - c_center) / p_win
        ua = (math.cos(theta_a), -math.sin(theta_a), -thresh)
        for b in range(p_win):
            theta_b = 2.0 * math.pi * b / p_win
            vb = (math.cos(theta_b), math.sin(theta_b), 1.0)
            dot = ua[0] * vb[0] + ua[1] * vb[1] + ua[2] * vb[2]
            min_abs_margin = min(min_abs_margin, abs(dot))
            truth = 1 if ((a + b) % p_win) < T_win else -1
            require(dot * truth > 1e-6, f"Sign-rank-3 factorization mismatch or zero margin at ({a}, {b}): dot={dot}")

    return {
        "non_abelian_S4_cocycle_entropy_bits": round(H_C, 6),
        "non_abelian_S4_seesaw_residual": residual_s4,
        "cyclic_window_p37_exact_abs_det": abs(det_win),
        "cyclic_window_p37_full_rank_37_and_sign_rank_le_3_min_margin": round(min_abs_margin, 6),
    }


def verify_frontier_ring_and_coalescence() -> dict:
    # 1. Verify Zero-Collision Modulo-2j Circular Frontier Ring vs Dense O(L) Trajectory Union
    # Jump rule: x -> x + j + ((a * x + b) mod j) has step in [j, 2j - 1], so active min-heap
    # frontier positions from entry [0, 2j - 2] always lie in [x_min, x_min + 2j - 2] (span <= 2j - 2 < 2j).
    total_collisions = 0
    single_branch_fastpaths = 0
    universal_merges = {}
    for j in (7, 19, 64, 127):
        L = j * j + 5 * j
        step_fn = lambda x, jj=j: x + jj + ((104729 * x + 7919) % jj)

        # Dense ground-truth union of all entry trajectories from s in [0, 2j - 2],
        # plus independent check of whether all 2j - 1 entry paths share a common site inside [0, L).
        dense_seen = set()
        common_sites = None
        for s in range(min(L, 2 * j - 1)):
            path = set()
            cur = s
            while cur < L:
                path.add(cur)
                cur = step_fn(cur)
            dense_seen |= path
            common_sites = path if common_sites is None else (common_sites & path)
        universal_merges[f"j={j}"] = min(common_sites) if common_sites else None

        # Modulo-2j circular ring of size 2j with min-heap + single-remaining-branch fast path
        ring_slot = [-1] * (2 * j)
        heap = []
        ring_seen = set()
        for s in range(min(L, 2 * j - 1)):
            slot = s % (2 * j)
            require(ring_slot[slot] == -1, "Initial entry collision")
            ring_slot[slot] = s
            heapq.heappush(heap, s)

        fastpath_x = None
        while heap:
            x = heapq.heappop(heap)
            slot = x % (2 * j)
            require(ring_slot[slot] == x, "Corrupted modulo-2j ring slot")
            ring_slot[slot] = -1
            ring_seen.add(x)
            if not heap and x >= 2 * j - 2:
                # At most one active trajectory remains inside [0, L): step directly with zero heap ops.
                fastpath_x = x
                single_branch_fastpaths += 1
                break
            nx = step_fn(x)
            if nx < L:
                nslot = nx % (2 * j)
                if ring_slot[nslot] == -1:
                    ring_slot[nslot] = nx
                    heapq.heappush(heap, nx)
                elif ring_slot[nslot] != nx:
                    total_collisions += 1

        if fastpath_x is not None:
            curr = step_fn(fastpath_x)
            while curr < L:
                ring_seen.add(curr)
                curr = step_fn(curr)

        require(total_collisions == 0, f"Modulo-2j collision occurred at j={j}")
        require(ring_seen == dense_seen, f"Modulo-2j frontier ring diverged from dense set at j={j}")

    require(universal_merges == {"j=7": None, "j=19": None, "j=64": 761, "j=127": None}, f"Unexpected merge table: {universal_merges}")

    # 2. Verify sharp 1D difference-cover ceiling 4*w <= (q + b)^2 on w = q*b for all 0 <= q, b <= 40
    for q in range(41):
        for b in range(41):
            w = q * b
            require(4 * w <= (q + b) ** 2, "Difference-cover ceiling violated")
            if 4 * w == (q + b) ** 2:
                require(q == b, "Equality held off diagonal")

    return {
        "tested_jumps_j": [7, 19, 64, 127],
        "mod_2j_ring_collisions": total_collisions,
        "single_remaining_branch_fastpaths": single_branch_fastpaths,
        "universal_merge_first_common_site_in_L": universal_merges,
        "difference_cover_4qb_le_q_plus_b_sq_0_to_40_verified": True,
    }


def verify_prouhet_thue_morse_tomography() -> dict:
    # Prouhet-Thue-Morse binary tomography matrices A, B in {0, 1}^{2^k x 2^k}:
    # A_{i, j} = 1[popcount(i) + popcount(j) is even], B_{i, j} = 1 - A_{i, j}.
    # Disjoint complements (A + B = J) with identical row and column moments of orders 0, 1, ..., k - 1,
    # separated strictly at degree k! Matches MarginTomography.lean at k = 3 (8x8, moments (4, 14, 70)).
    verified_orders = {}
    for k in (3, 4, 5, 6):
        N = 1 << k
        tau = [bin(x).count("1") & 1 for x in range(N)]
        A = [[1 if tau[i] == tau[j] else 0 for j in range(N)] for i in range(N)]
        B = [[1 - A[i][j] for j in range(N)] for i in range(N)]

        for i in range(N):
            for j in range(N):
                require(A[i][j] != B[i][j], "Matrices not pointwise complementary")
            for d in range(k):
                ma_row = sum((j**d) * A[i][j] for j in range(N))
                mb_row = sum((j**d) * B[i][j] for j in range(N))
                ma_col = sum((r**d) * A[r][i] for r in range(N))
                mb_col = sum((r**d) * B[r][i] for r in range(N))
                require(ma_row == mb_row and ma_col == mb_col, f"Moment d={d} mismatch at k={k}")
            if k == 3:
                m012 = tuple(sum((j**d) * A[i][j] for j in range(N)) for d in (0, 1, 2))
                require(m012 == (4, 14, 70), f"Expected Lean (4, 14, 70) triple at k=3, got {m012}")
            ma_k_row = sum((j**k) * A[i][j] for j in range(N))
            mb_k_row = sum((j**k) * B[i][j] for j in range(N))
            ma_k_col = sum((r**k) * A[r][i] for r in range(N))
            mb_k_col = sum((r**k) * B[r][i] for r in range(N))
            expected_gap = (1 << (k * (k - 1) // 2)) * math.factorial(k)
            require(
                abs(ma_k_row - mb_k_row) == expected_gap and abs(ma_k_col - mb_k_col) == expected_gap,
                f"Degree-k Prouhet separation gap mismatch at k={k}",
            )
        verified_orders[f"{N}x{N}"] = {
            "matched_row_col_moments_up_to_degree": k - 1,
            "separating_degree_k": k,
            "exact_degree_k_row_and_col_gap": (1 << (k * (k - 1) // 2)) * math.factorial(k),
        }

    return verified_orders


def main() -> None:
    out = {
        "non_homomorphic_pfr_fibring": verify_non_homomorphic_pfr_fibring(),
        "frontier_ring_and_coalescence": verify_frontier_ring_and_coalescence(),
        "higher_moment_matrix_tomography": verify_prouhet_thue_morse_tomography(),
        "status": "ALL_COALESCENCE_FIBRING_AND_TOMOGRAPHY_CERTIFICATES_PASSED",
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
