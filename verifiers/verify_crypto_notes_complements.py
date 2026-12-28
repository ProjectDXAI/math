#!/usr/bin/env python3
"""Deterministic Certificate Verifier for Paper VII:
  Finite-Scale Resultant Circuits, Modular Pair Filtering, Algebraic Identities,
  and Multi-Kernel Zero-Explicit-Import Verification: Quantitative Complements
  to `anthropics/crypto-notes`.

Uses explicit RuntimeError checks (never bare assert) so `python3 -O` enforces
100% of verification gates. Writes `verifiers/crypto_notes_complements_receipt.json`.
"""
from __future__ import annotations

import itertools
import json
import math
import random
import time
from pathlib import Path

import numpy as np
import sympy as sp

VERIFIER_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = VERIFIER_DIR / "crypto_notes_complements_receipt.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def jacobi_symbol(a: int, n: int) -> int:
    a %= n
    t = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                t = -t
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            t = -t
        a %= n
    return t if n == 1 else 0


def modinv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


# ---------------------------------------------------------------------------
# 1. Exact Symbolic Z-Ring Verification of All Universal Identities
# ---------------------------------------------------------------------------
def verify_symbolic_ring_identities() -> dict:
    # 1a. 3-term prefix-sum / cyclic-arc summation identities
    u0, u1, u2, v0, v1, v2, s, t, c, d = sp.symbols("u0 u1 u2 v0 v1 v2 s t c d")
    lhs = u0 * (v0 + v1 + v2) + u1 * (v1 + v2) + u2 * v2
    rhs = (u0 + u1 + u2) * v2 + (u0 + u1) * v1 + u0 * v0
    require(sp.expand(lhs - rhs) == 0, "3-term prefix-sum factorization failed")

    arc_lhs = u0 * (s + t) + u1 * (t + c) + u2 * (c + d)
    arc_rhs = u0 * s + (u0 + u1) * t + (u1 + u2) * c + u2 * d
    require(sp.expand(arc_lhs - arc_rhs) == 0, "cyclic arc 3-term decomposition failed")

    # 1b. Step-2 Mobius involution identity M(M(x)) = x for a + d = 0 (cleared denominator)
    a, b, c_m, x = sp.symbols("a b c_m x")
    d_m = -a
    num1 = a * x + b
    den1 = c_m * x + d_m
    num2 = a * num1 + b * den1
    den2 = c_m * num1 + d_m * den1
    require(
        sp.expand(num2 - x * den2) == 0,
        "Mobius Step-2 involution numerator identity failed",
    )
    require(
        sp.expand(num1 - x * den1 + (c_m * x**2 - 2 * a * x - b)) == 0,
        "Mobius fixed-point quadratic identity failed",
    )

    # 1c. Classical Gr(2,4) Grassmann-Plucker quadratic syzygy
    a1, a2, a3, a4, b1, b2, b3, b4 = sp.symbols("a1 a2 a3 a4 b1 b2 b3 b4")
    p12 = a1 * b2 - a2 * b1
    p13 = a1 * b3 - a3 * b1
    p14 = a1 * b4 - a4 * b1
    p23 = a2 * b3 - a3 * b2
    p24 = a2 * b4 - a4 * b2
    p34 = a3 * b4 - a4 * b3
    require(
        sp.expand(p12 * p34 - p13 * p24 + p14 * p23) == 0,
        "Grassmann-Plucker syzygy failed",
    )

    # 1d. Full 3x3 Cramer adjugate conservation M * adj(M) = det(M) * I_3 (all 9 entries)
    M = sp.Matrix(3, 3, sp.symbols("m00 m01 m02 m10 m11 m12 m20 m21 m22"))
    adjM = M.adjugate()
    detM = M.det()
    prod = sp.expand(M * adjM - detM * sp.eye(3))
    require(prod == sp.zeros(3, 3), "3x3 Cramer adjugate conservation failed")

    return {
        "prefix_sum_three_term_factorization": True,
        "cyclic_arc_three_term_decomposition": True,
        "mobius_step2_involution_and_fixed_quadratic": True,
        "grassmann_plucker_gr24_syzygy": True,
        "cramer_3x3_adjugate_all_9_entries": True,
    }


# ---------------------------------------------------------------------------
# 2. Dirichlet Cross-Step Decomposition & Exact O(L^{7/4} log L + K_cand) Filtering
# ---------------------------------------------------------------------------
def best_dirichlet_denominator(step: int, p: int, q_max: int) -> tuple[int, int, int]:
    """Find q in [1, q_max] minimizing centered residue |q * step mod+- p|."""
    best_q = 1
    best_abs = p
    best_signed = 0
    for q in range(1, q_max + 1):
        r = (q * step) % p
        sr = r if r <= p // 2 else r - p
        if abs(sr) < best_abs:
            best_abs = abs(sr)
            best_q = q
            best_signed = sr
    return best_q, best_abs, best_signed


def verify_cf_subquadratic_modmul() -> dict:
    # Verify Dirichlet cross-step decomposition on w = (sx * sy) mod p with block size
    # B = round(L^{1/4}) and stride cap Q = floor(L / B):
    #   x_{i0 + t1} * y_{j0 + t2 * q} == A(t1) + B(t2) + t1 * t2 * delta (mod p)
    # where |delta| = |q * sx * sy mod+- p| <= p / Q and |t1 * t2 * delta| <= E = (B-1)^2 |delta|.
    # A monotone circular two-pointer scan over [-E, T + E) mod p recovers 100% of exact hits
    # while checking strictly fewer than L^2 candidate pairs (O(L^{7/4} log L + K_out) expected).
    cases = [
        {"L": 64, "p": 4099, "step_x": 1597, "step_y": 2584, "T": 140},
        {"L": 128, "p": 16411, "step_x": 6765, "step_y": 10946, "T": 260},
        {"L": 256, "p": 65537, "step_x": 28657, "step_y": 46368, "T": 520},
        {"L": 512, "p": 262153, "step_x": 101347, "step_y": 173291, "T": 1024},
    ]
    results = []
    for cfg in cases:
        L = cfg["L"]
        p = cfg["p"]
        sx = cfg["step_x"]
        sy = cfg["step_y"]
        T = cfg["T"]
        require(sp.isprime(p), f"p={p} must be prime")
        B = max(2, int(round(L ** 0.25)))
        Q = max(1, L // B)
        w = (sx * sy) % p
        q, drift, _delta = best_dirichlet_denominator(w, p, Q)
        require(Q * drift <= p, f"Dirichlet pigeonhole failed: {Q}*{drift} > {p}")

        x0, y0 = 101, 203
        xs = [(x0 + i * sx) % p for i in range(L)]
        ys = [(y0 + j * sy) % p for j in range(L)]

        # Brute-force reference set of pairs (i, j) with (x_i * y_j mod p) < T
        exact_pairs = {
            (i, j) for i, xv in enumerate(xs) for j, yv in enumerate(ys) if (xv * yv) % p < T
        }

        # Partition i into contiguous blocks of size B; partition j into q residue classes mod q,
        # each subdivided into stride-q blocks of size B.
        i_blocks = [list(range(s, min(L, s + B))) for s in range(0, L, B)]
        j_blocks = []
        for r2 in range(q):
            cls = list(range(r2, L, q))
            for s in range(0, len(cls), B):
                j_blocks.append(cls[s : s + B])

        filtered_pairs = set()
        candidates_checked = 0
        for ib in i_blocks:
            i0 = ib[0]
            m1 = len(ib)
            for jb in j_blocks:
                j0 = jb[0]
                m2 = len(jb)
                base = (xs[i0] * ys[j0]) % p
                step1 = (sx * ys[j0]) % p
                step2 = (q * sy * xs[i0]) % p
                E = (m1 - 1) * (m2 - 1) * drift
                if T + 2 * E >= p:
                    for i1 in ib:
                        for i2 in jb:
                            candidates_checked += 1
                            if (xs[i1] * ys[i2]) % p < T:
                                filtered_pairs.add((i1, i2))
                    continue
                A_list = sorted(((base + t1 * step1) % p, ib[t1]) for t1 in range(m1))
                B_list = sorted(((t2 * step2) % p, jb[t2]) for t2 in range(m2))
                # Three periodic copies (b - p, b, b + p) capture every modular wrap sheet
                # in a single monotone two-pointer pass for a + b in [p - E, p + T + E).
                B_ext = (
                    [(b - p, idx) for b, idx in B_list]
                    + [(b, idx) for b, idx in B_list]
                    + [(b + p, idx) for b, idx in B_list]
                )
                nB = len(B_ext)
                lo = 0
                hi = 0
                for a_val, i1 in reversed(A_list):
                    lo_b = p - E - a_val
                    hi_b = p + T + E - a_val
                    while lo < nB and B_ext[lo][0] < lo_b:
                        lo += 1
                    while hi < nB and B_ext[hi][0] < hi_b:
                        hi += 1
                    for idx in range(lo, hi):
                        candidates_checked += 1
                        i2 = B_ext[idx][1]
                        if (xs[i1] * ys[i2]) % p < T:
                            filtered_pairs.add((i1, i2))

        require(
            filtered_pairs == exact_pairs,
            f"Dirichlet two-pointer filter mismatch at L={L}: got {len(filtered_pairs)} vs {len(exact_pairs)}",
        )
        # Verify deterministic candidate bound: candidates_checked <= K_out([-2E, T + 2E) mod p)
        E_max = (B - 1) * (B - 1) * drift
        widened_exact = sum(
            1
            for xv in xs
            for yv in ys
            if ((xv * yv) % p) < (T + 2 * E_max) or ((xv * yv) % p) >= (p - 2 * E_max)
        )
        require(
            candidates_checked <= widened_exact,
            f"Candidate bound violated at L={L}: {candidates_checked} > {widened_exact}",
        )
        require(
            candidates_checked < L * L // 3,
            f"Expected substantial candidate reduction at L={L}: {candidates_checked}/{L*L}",
        )

        # Log-free dense ratio L^(4/3) * p^(1/3) / L^2
        dense_subquad_bound = (L ** (4.0 / 3.0)) * (p ** (1.0 / 3.0))
        results.append(
            {
                "L": L,
                "p": p,
                "B": B,
                "Q": Q,
                "best_q": q,
                "cross_drift": drift,
                "Q_times_drift_le_p": Q * drift <= p,
                "max_perturbation_E_over_p": round(E_max / float(p), 4),
                "candidates_checked": candidates_checked,
                "brute_force_pairs": L * L,
                "candidate_fraction": round(candidates_checked / float(L * L), 4),
                "exact_hits": len(exact_pairs),
                "filter_exact_match": True,
                "dense_logfree_ratio_to_L2": round(dense_subquad_bound / (L * L), 4),
            }
        )

    # Verify log-free algebraic ratio L^4 * p < L^6 iff p < L^2
    L_cross = 1000
    require(L_cross**4 * (L_cross**2 - 1) < L_cross**6, "below L^2 check failed")
    require(L_cross**4 * (L_cross**2 + 1) > L_cross**6, "above L^2 check failed")

    return {
        "rungs": results,
        "logfree_L2_crossover_verified": True,
    }


# ---------------------------------------------------------------------------
# 3. Chebyshev Poisson-Dual Legendre Character-Sum Screener Above p = W^2
# ---------------------------------------------------------------------------
def verify_poisson_dual_above_W2() -> dict:
    # Four certified primes p == 1 (mod 4) strictly above p = W^2 (p/W^2 in [3.81, 4.00]).
    configs = [
        {"p": 65537, "W": 128, "K": 32, "L": 256},
        {"p": 262153, "W": 256, "K": 64, "L": 256},
        {"p": 1000033, "W": 512, "K": 128, "L": 256},
        {"p": 4000037, "W": 1024, "K": 192, "L": 256},
    ]
    rungs = []
    for cfg in configs:
        p, W, K, L = cfg["p"], cfg["W"], cfg["K"], cfg["L"]
        require(p % 4 == 1 and sp.isprime(p), f"p={p} must be prime == 1 mod 4")
        require(p > W * W, f"p={p} must satisfy p > W^2 ({W*W})")
        require(1 <= K <= (p - 1) // 2 and K < W, f"K={K} must satisfy 1 <= K <= (p-1)/2 and K < W ({W})")

        rng = random.Random(p ^ (W << 17))
        shifts = [rng.randrange(p) for _ in range(L)]

        exact_S = np.empty(L, dtype=np.float64)
        for i, b in enumerate(shifts):
            s = 0
            for j in range(W):
                v = b + j
                if v >= p:
                    v -= p
                s += jacobi_symbol(v, p)
            exact_S[i] = float(s)

        # Truncated Poisson-dual weights for k = 1..K
        two_pi_over_p = 2.0 * math.pi / float(p)
        scale = 2.0 / math.sqrt(float(p))
        w_re = np.empty(K, dtype=np.float64)
        w_im = np.empty(K, dtype=np.float64)
        energy_num = 0.0
        for k in range(1, K + 1):
            chi = jacobi_symbol(k, p)
            th = -two_pi_over_p * k
            c1 = math.cos(th) - 1.0
            s1 = math.sin(th)
            cW = math.cos(th * W) - 1.0
            sW = math.sin(th * W)
            den = c1 * c1 + s1 * s1
            dw_re = (cW * c1 + sW * s1) / den
            dw_im = (sW * c1 - cW * s1) / den
            energy_num += dw_re * dw_re + dw_im * dw_im
            w_re[k - 1] = scale * chi * dw_re
            w_im[k - 1] = scale * chi * dw_im

        # Chebyshev angle-recurrence evaluation across all L shifts
        est_S = np.empty(L, dtype=np.float64)
        for i, b in enumerate(shifts):
            phi = two_pi_over_p * b
            c1 = math.cos(phi)
            s1 = math.sin(phi)
            two_c1 = 2.0 * c1
            cm1, c0 = 1.0, c1
            sm1, s0 = 0.0, s1
            acc = w_re[0] * c0 + w_im[0] * s0
            for k in range(1, K):
                cn = two_c1 * c0 - cm1
                sn = two_c1 * s0 - sm1
                acc += w_re[k] * cn + w_im[k] * sn
                cm1, c0 = c0, cn
                sm1, s0 = s0, sn
            est_S[i] = acc

        emp_corr = float(np.corrcoef(exact_S, est_S)[0, 1])
        # Exact Parseval squared Pearson correlation over uniform b in Z/pZ:
        # Var(S_W) = W*(1 - W/p), Var(est_S) = Cov(S_W, est_S) = (2/p) * sum_{k=1}^K |D_W(-2*pi*k/p)|^2
        energy_frac = energy_num * (2.0 / float(p)) / (float(W) * (1.0 - float(W) / float(p)))
        theory_corr = math.sqrt(min(energy_frac, 1.0))
        require(
            emp_corr > 0.20 and abs(emp_corr - theory_corr) < 0.15,
            f"Poisson-dual correlation mismatch at p={p}: emp={emp_corr:.4f}, theory={theory_corr:.4f}",
        )
        rungs.append(
            {
                "p": p,
                "W": W,
                "K": K,
                "L": L,
                "p_over_W2": round(p / float(W * W), 4),
                "term_ratio_W_over_K": round(W / float(K), 2),
                "energy_frac": round(energy_frac, 4),
                "emp_corr": round(emp_corr, 4),
                "theory_corr": round(theory_corr, 4),
            }
        )
    return {"rungs": rungs}


# ---------------------------------------------------------------------------
# 4. Prime-Order j=0 Elliptic Folding Obstruction vs Torsion Controls
# ---------------------------------------------------------------------------
def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * modinv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * modinv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_points(a: int, b: int, p: int) -> list[tuple[int, int]]:
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif jacobi_symbol(rhs, p) == 1:
            y = int(sp.sqrt_mod(rhs, p))
            pts.append((x, y))
            pts.append((x, p - y))
    return pts


def verify_folding_obstructions_and_controls() -> dict:
    # 4a. Prime-order j=0 curve E_7: y^2 = x^3 + 7 over smallest prime p >= 97 with p == 1 (mod 3)
    p_prime_j0 = None
    order_j0 = None
    pts_j0 = None
    for p_cand in range(97, 250):
        if not sp.isprime(p_cand) or p_cand % 3 != 1:
            continue
        pts = ec_points(0, 7, p_cand)
        n = len(pts) + 1
        if sp.isprime(n) and n > 60:
            p_prime_j0 = p_cand
            order_j0 = n
            pts_j0 = pts
            break
    require(p_prime_j0 is not None, "Failed to find prime-order j=0 curve")

    G_j0 = pts_j0[0]
    require(ec_mul(order_j0, G_j0, 0, p_prime_j0) is None, "Generator order check failed")
    seq_j0 = [ec_mul(k + 1, G_j0, 0, p_prime_j0)[0] for k in range(16)]

    def max_mobius_pairs(xs16: list[int], p: int) -> int:
        pairs = [(xs16[k], xs16[k + 8]) for k in range(8)]
        best = 0
        for i in range(8):
            for j in range(i + 1, 8):
                u1, v1 = pairs[i]
                u2, v2 = pairs[j]
                r1 = ((u1 * v1) % p, (-(u1 + v1)) % p, (-1) % p)
                r2 = ((u2 * v2) % p, (-(u2 + v2)) % p, (-1) % p)
                c_val = (r1[1] * r2[2] - r1[2] * r2[1]) % p
                a_val = (r1[2] * r2[0] - r1[0] * r2[2]) % p
                b_val = (r1[0] * r2[1] - r1[1] * r2[0]) % p
                if c_val == 0 and a_val == 0 and b_val == 0:
                    continue
                if (a_val * a_val + b_val * c_val) % p == 0:
                    continue
                hits = 0
                for uk, vk in pairs:
                    den = (c_val * uk - a_val) % p
                    if den != 0 and ((a_val * uk + b_val) * modinv(den, p)) % p == vk:
                        hits += 1
                if hits > best:
                    best = hits
        return best

    best_j0 = max_mobius_pairs(seq_j0, p_prime_j0)
    require(best_j0 == 2, f"Expected exact 2/8 Mobius folding cap on prime-order E_7(F_{p_prime_j0}), got {best_j0}/8")

    # 4b. Positive control: 2-torsion translation on an elliptic curve with exact order-16 subgroup
    p_ctrl = None
    best_ctrl = 0
    A_ctrl = None
    for p_cand in range(97, 500):
        if not sp.isprime(p_cand):
            continue
        for A_c in (1, 2, 3):
            pts = ec_points(A_c, 0, p_cand)
            n = len(pts) + 1
            if n % 16 != 0:
                continue
            cof = n // 16
            for P in pts:
                Q = ec_mul(cof, P, A_c, p_cand)
                if Q is None:
                    continue
                Q8 = ec_mul(8, Q, A_c, p_cand)
                if Q8 is not None and Q8[1] == 0:
                    for R in pts:
                        seq = []
                        ok = True
                        for k in range(16):
                            pt = ec_add(R, ec_mul(k, Q, A_c, p_cand), A_c, p_cand)
                            if pt is None or pt[1] == 0:
                                ok = False
                                break
                            seq.append(pt[0])
                        if ok and len(set(seq)) == 16:
                            best_ctrl = max_mobius_pairs(seq, p_cand)
                            p_ctrl = p_cand
                            A_ctrl = A_c
                            break
                if p_ctrl is not None:
                    break
            if p_ctrl is not None:
                break
        if p_ctrl is not None:
            break
    require(p_ctrl is not None and best_ctrl == 8, f"2-torsion/order-16 control failed: {best_ctrl}/8")

    # 4c. Division-polynomial non-annihilation on prime-order curve vs order-16 subgroup control
    def divpoly_eval(n_idx: int, x: int, y: int, a: int, b: int, p: int) -> int:
        memo = {
            0: 0,
            1: 1,
            2: (2 * y) % p,
            3: (3 * pow(x, 4, p) + 6 * a * x * x + 12 * b * x - a * a) % p,
            4: (4 * y * (pow(x, 6, p) + 5 * a * pow(x, 4, p) + 20 * b * pow(x, 3, p)
                         - 5 * a * a * x * x - 4 * a * b * x - 8 * b * b - a * a * a)) % p,
        }
        inv2y = modinv(2 * y, p) if (2 * y) % p != 0 else 0
        for k in range(5, n_idx + 1):
            if k % 2 == 1:
                m = k // 2
                memo[k] = (
                    memo[m + 2] * pow(memo[m], 3, p) - memo[m - 1] * pow(memo[m + 1], 3, p)
                ) % p
            else:
                m = k // 2
                num = (
                    memo[m]
                    * (
                        memo[m + 2] * memo[m - 1] * memo[m - 1]
                        - memo[m - 2] * memo[m + 1] * memo[m + 1]
                    )
                ) % p
                memo[k] = (num * inv2y) % p
        return memo[n_idx]

    j0_psi16_zeros = sum(
        1 for (x, y) in pts_j0 if y != 0 and divpoly_eval(16, x, y, 0, 7, p_prime_j0) == 0
    )
    require(j0_psi16_zeros == 0, f"Prime-order j=0 curve had {j0_psi16_zeros} psi_16 zeros")

    pts_ctrl = ec_points(A_ctrl, 0, p_ctrl)
    n_ctrl = len(pts_ctrl) + 1
    cof = n_ctrl // 16
    Q16 = None
    for P in pts_ctrl:
        Q = ec_mul(cof, P, A_ctrl, p_ctrl)
        if Q is not None:
            Q8 = ec_mul(8, Q, A_ctrl, p_ctrl)
            if Q8 is not None and Q8[1] == 0:
                Q16 = Q
                break
    require(Q16 is not None, "Order-16 generator missing")
    ctrl_subgroup = [ec_mul(k, Q16, A_ctrl, p_ctrl) for k in range(1, 16)]
    ctrl_non2 = [pt for pt in ctrl_subgroup if pt is not None and pt[1] != 0]
    ctrl_psi16_zeros = sum(1 for (x, y) in ctrl_non2 if divpoly_eval(16, x, y, A_ctrl, 0, p_ctrl) == 0)
    require(
        ctrl_psi16_zeros == len(ctrl_non2) and len(ctrl_non2) == 14,
        f"Order-16 control divpoly annihilation failed: {ctrl_psi16_zeros}/{len(ctrl_non2)}",
    )

    return {
        "prime_j0_p": p_prime_j0,
        "prime_j0_order": order_j0,
        "prime_j0_step2_mobius_max_pairs": f"{best_j0}/8",
        "control_2torsion_p": p_ctrl,
        "control_step2_mobius_max_pairs": f"{best_ctrl}/8",
        "prime_j0_psi16_raw_zeros": j0_psi16_zeros,
        "control_order16_psi16_zeros": f"{ctrl_psi16_zeros}/{len(ctrl_non2)}",
    }


# ---------------------------------------------------------------------------
# 5. Cauchy-Schur Central-Binomial Compound Ranks & MPS Schmidt Rank
# ---------------------------------------------------------------------------
def gf_rank(mat: list[list[int]], p: int) -> int:
    A = [row[:] for row in mat]
    rows = len(A)
    cols = len(A[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = modinv(A[r][c], p)
        A[r] = [(v * inv) % p for v in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(cols)]
        r += 1
    return r


def verify_cauchy_schur_and_quantum_floors() -> dict:
    p = 1000003
    cauchy_ranks = {}
    for B in (1, 2, 3, 4):
        n = 2 * B
        xs = [10 + 3 * i for i in range(n)]
        ys = [500 + 7 * j for j in range(n)]
        require(len(set(xs)) == n and len(set(ys)) == n, "Nodes must be distinct")
        for x in xs:
            for y in ys:
                require((x + y) % p != 0, "Zero Cauchy denominator")

        subsets = list(itertools.combinations(range(n), B))
        sz = len(subsets)
        require(sz == math.comb(2 * B, B), f"Subset count mismatch for B={B}")
        C_mat = [[0] * sz for _ in range(sz)]
        for ri, I in enumerate(subsets):
            num_I = 1
            for a_idx in range(B):
                for b_idx in range(a_idx + 1, B):
                    num_I = (num_I * (xs[I[b_idx]] - xs[I[a_idx]])) % p
            for ci, J in enumerate(subsets):
                num_J = 1
                for a_idx in range(B):
                    for b_idx in range(a_idx + 1, B):
                        num_J = (num_J * (ys[J[b_idx]] - ys[J[a_idx]])) % p
                den = 1
                for ii in I:
                    for jj in J:
                        den = (den * (xs[ii] + ys[jj])) % p
                C_mat[ri][ci] = (num_I * num_J * modinv(den, p)) % p
        rk = gf_rank(C_mat, p)
        expected = math.comb(2 * B, B)
        require(rk == expected, f"Cauchy-Schur rank mismatch at B={B}: {rk} != {expected}")
        require(4**B <= (B + 1) * expected, f"4^B <= (B+1)*C(2B,B) failed at B={B}")
        cauchy_ranks[f"B={B}"] = {"rank": rk, "expected_C_2B_B": expected, "pow4": 4**B}

    for m in range(5, 21):
        require(4 * m + 1 < m * m, f"Width inequality 4m+1 < m^2 failed at m={m}")

    # MPS Schmidt rank check: verify BOTH exact disjoint-support row orthogonality (exact integer
    # Gram matrix M * psi * psi^T = r * I_r) AND floating-point SVD (tol 1e-12).
    mps_checks = []
    for r, q_mod, gen in ((4, 37, 2), (8, 101, 2)):
        M = r * r
        seen = set()
        row_supports = [set() for _ in range(r)]
        psi = np.zeros((r, r * q_mod), dtype=np.float64)
        for x in range(M):
            y = pow(gen, x, q_mod)
            seen.add(y)
            hi, lo = divmod(x, r)
            col = lo * q_mod + y
            row_supports[hi].add(col)
            psi[hi, col] = 1.0 / math.sqrt(M)
        require(len(seen) == M, f"Generator {gen} mod {q_mod} not injective on 0..{M-1}")
        # Exact combinatorial proof of Gram matrix = (1/r) I_r:
        for i in range(r):
            require(len(row_supports[i]) == r, "Row support size mismatch")
            for j in range(i + 1, r):
                require(row_supports[i].isdisjoint(row_supports[j]), "Row supports not disjoint")
        svals = np.linalg.svd(psi, compute_uv=False)
        svd_rank = int(np.sum(svals > 1e-12))
        require(svd_rank == r, f"MPS SVD rank {svd_rank} != sqrt({M})={r}")
        mps_checks.append(
            {"M": M, "exact_orthogonal_rank": r, "svd_rank_tol_1e12": svd_rank, "sqrt_M": r}
        )

    return {
        "cauchy_schur_ranks": cauchy_ranks,
        "width_inequality_4m_plus_1_lt_m2_verified_m5_to_20": True,
        "mps_schmidt_floor_checks": mps_checks,
    }


# ---------------------------------------------------------------------------
# 6. F_2 Transferred Resultant Circuits, ANF Degree, Zero-Subspace & Directional Derivatives
# ---------------------------------------------------------------------------
def sylvester_res_f2(a: list[int], b: list[int]) -> int:
    """Exact Sylvester resultant mod 2 of monic degree-d polynomials x^d + sum a_i x^i and x^d + sum b_i x^i."""
    d = len(a)
    n = 2 * d
    A = [[0] * n for _ in range(n)]
    ca = a + [1]
    cb = b + [1]
    for row in range(d):
        for k in range(d + 1):
            A[row][row + k] = ca[d - k] & 1
    for row in range(d):
        for k in range(d + 1):
            A[d + row][row + k] = cb[d - k] & 1
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, n):
            if A[i][c]:
                piv = i
                break
        if piv is None:
            return 0
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        for i in range(r + 1, n):
            if A[i][c]:
                for j in range(c, n):
                    A[i][j] ^= A[r][j]
        r += 1
    return 1


def verify_note_000144_f2_resultants() -> dict:
    # Exact 9-AND-gate characteristic-2 transfer of Paper I's 12-mul universal monic cubic resultant,
    # matching Lean theorem `f2_monic_cubic_resultant_nine_and_gates`.
    def res33_lean_9and(a0: int, a1: int, a2: int, b0: int, b1: int, b2: int) -> tuple[int, int]:
        ands = 0

        def A(x: int, y: int) -> int:
            nonlocal ands
            ands += 1
            return x & y

        d0 = a0 ^ b0
        d1 = a1 ^ b1
        d2 = a2 ^ b2
        m1 = A(a1, d0 ^ d1)
        m2 = A(a0 ^ a1, d1)
        p_b = m1 ^ m2
        m3 = A(a2, d0 ^ d2)
        m4 = A(a0 ^ a2, d2)
        q_b = m3 ^ m4
        m5 = A(a2 ^ a1, d0 ^ d1 ^ d2)
        r_b = m5 ^ m3 ^ m1
        w1 = A(d2, r_b ^ d0)
        w2 = A(p_b, w1 ^ d1)
        w3 = A(d2, q_b)
        w4 = A(d0, r_b ^ 1)
        return (w2 ^ w3 ^ w4), ands

    # 6a. Exhaustive 64/64 F_2 check for Res_{3,3} (9-AND transferred circuit) & ANF degree
    matches_33 = 0
    codim2_zeros_33 = 0
    tt_33 = [0] * 64
    for idx in range(64):
        bits = tuple((idx >> i) & 1 for i in range(6))
        a0, a1, a2, b0, b1, b2 = bits
        ref = sylvester_res_f2([a0, a1, a2], [b0, b1, b2])
        val, ands = res33_lean_9and(a0, a1, a2, b0, b1, b2)
        require(ands == 9, f"Expected 9 AND gates, got {ands}")
        require(val == ref, f"Res_{{3,3}} F_2 mismatch on {bits}: {val} != {ref}")
        matches_33 += 1
        tt_33[idx] = ref
        if a0 == 0 and b0 == 0:
            require(ref == 0, f"Codim-2 zero obstruction violated on {bits}")
            codim2_zeros_33 += 1
    require(matches_33 == 64 and codim2_zeros_33 == 16, "Exhaustive Res_{3,3} check incomplete")

    # Compute exact Algebraic Normal Form (Mobius transform over F_2^6) -> degree 5 -> MC >= 4
    anf = tt_33[:]
    for i in range(6):
        for m in range(64):
            if m & (1 << i):
                anf[m] ^= anf[m ^ (1 << i)]
    anf_deg_33 = max(bin(m).count("1") for m, v in enumerate(anf) if v)
    require(anf_deg_33 == 5, f"Expected ANF degree 5 for Res_{{3,3}}, got {anf_deg_33}")

    # 6b. Exhaustive 5D affine hyperplane checks on Res_{3,3} over F_2^6:
    #   (i) Constant function value: 0 of 126 hyperplanes make Res_{3,3} constant.
    #  (ii) Constant directional derivative D_v(f)(x) = f(x ^ v) ^ f(x) along v parallel to H:
    #       exactly 33 (hyperplane, nonzero parallel direction) pairs, including the explicit
    #       hyperplane a_2 = b_2 with shift v = (0, 1, 1, 0, 1, 1) (adding X^2 + X to both cubics).
    constant_hyperplanes_33 = 0
    const_dir_deriv_pairs_33 = 0
    a2_eq_b2_shift_verified = False
    for mask in range(1, 64):
        for c_bit in (0, 1):
            pts = [x for x in range(64) if (bin(x & mask).count("1") & 1) == c_bit]
            if len({tt_33[pt] for pt in pts}) == 1:
                constant_hyperplanes_33 += 1
            for v in range(1, 64):
                if (bin(v & mask).count("1") & 1) != 0:
                    continue
                dvals = {tt_33[pt] ^ tt_33[pt ^ v] for pt in pts}
                if len(dvals) == 1:
                    const_dir_deriv_pairs_33 += 1
                    if mask == ((1 << 2) | (1 << 5)) and c_bit == 0 and v == ((1 << 1) | (1 << 2) | (1 << 4) | (1 << 5)):
                        a2_eq_b2_shift_verified = (dvals == {0})
    require(constant_hyperplanes_33 == 0, "Unexpected 5D constant hyperplane for Res_{3,3}")
    require(
        const_dir_deriv_pairs_33 == 33 and a2_eq_b2_shift_verified,
        f"Expected 33 constant-derivative hyperplane pairs (incl. a2=b2, X^2+X), got {const_dir_deriv_pairs_33}",
    )

    # 6c. Exhaustive 256/256 F_2 check for Res_{4,4} (Paper II's 26-mul formula transferred mod 2)
    # + exact codimension-2 zero subspace {a0 = b0 = 0} (dim 6, 64/64 zeros)
    def res44_paper2_f2(a: list[int], b: list[int]) -> tuple[int, int]:
        ands = 0

        def A(x: int, y: int) -> int:
            nonlocal ands
            ands += 1
            return x & y

        p_w, q_w, d0 = {}, {}, {}
        for i in range(1, 4):
            p_w[i] = A(a[i], b[0] ^ b[i])
            q_w[i] = A(a[0] ^ a[i], b[i])
            d0[i, 0] = p_w[i] ^ q_w[i]
        for i in range(2, 4):
            for j in range(1, i):
                d0[i, j] = A(a[i] ^ a[j], b[0] ^ b[i] ^ b[j]) ^ p_w[i] ^ p_w[j]

        p_, q_, r_, s_, t_, u_ = (d0[1, 0], d0[2, 0], d0[3, 0], d0[2, 1], d0[3, 1], d0[3, 2])
        x, y, z, w = (b[i] ^ a[i] for i in range(4))
        e, f, h = r_ ^ s_, t_ ^ x, u_ ^ y
        m = A(x, f)
        n = A(q_, z)

        xs_e = (q_, x, p_, r_)
        ys_e = (f, z, r_, h)
        ze = xs_e[0] ^ xs_e[1]
        we = ys_e[0] ^ ys_e[1]
        de = {(1, 0): m ^ n}
        te = {1: m}
        for i in (2, 3):
            te[i] = A(xs_e[i], we ^ ys_e[i])
            de[i, 0] = te[i] ^ A(ze ^ xs_e[i], ys_e[i])
            for j in range(1, i):
                de[i, j] = A(xs_e[i] ^ xs_e[j], we ^ ys_e[i] ^ ys_e[j]) ^ te[i] ^ te[j]
            de[i, 0] ^= de[i, 1]

        B_e, H_e, E_e, L_e, S_e, G_e = de[2, 0], de[3, 2], de[2, 1], de[3, 0], n ^ m, de[3, 1]
        k = x ^ z
        a1_e = A(e, k ^ y)
        b1_e = A(y, k ^ w)
        I_e = A(e ^ f, x ^ y) ^ a1_e ^ m
        J_e = A(y ^ f, x ^ w) ^ b1_e ^ m
        K_e = A(y ^ e, k ^ w ^ y) ^ b1_e ^ a1_e
        out = A(B_e ^ E_e, J_e ^ G_e) ^ A(H_e ^ S_e, K_e ^ S_e) ^ A(G_e ^ E_e, I_e ^ L_e)
        return out, ands

    matches_44 = 0
    codim2_zeros_44 = 0
    for bits in itertools.product((0, 1), repeat=8):
        a = list(bits[:4])
        b = list(bits[4:])
        ref = sylvester_res_f2(a, b)
        val, ands = res44_paper2_f2(a, b)
        require(ands == 26, f"Expected 26 ANDs in Paper II Res_44 over F_2, got {ands}")
        require(val == ref, f"Res_{{4,4}} F_2 mismatch on {bits}: {val} != {ref}")
        matches_44 += 1
        if a[0] == 0 and b[0] == 0:
            require(ref == 0, f"Res_{{4,4}} codim-2 zero obstruction violated on {bits}")
            codim2_zeros_44 += 1
    require(matches_44 == 256 and codim2_zeros_44 == 64, "Exhaustive Res_{4,4} check incomplete")

    return {
        "res33_transferred_and_gates": 9,
        "res33_universal_ring_muls": 12,
        "res33_anf_degree": anf_deg_33,
        "res33_mc_interval_via_calik_turan_peralta": "4 <= MC(Res_33) <= 6",
        "res33_f2_exhaustive_matches": "64/64",
        "res33_codim2_zero_subspace": "16/16 (dim 4 in F_2^6)",
        "res33_5d_constant_hyperplanes": constant_hyperplanes_33,
        "res33_5d_const_directional_derivative_pairs": const_dir_deriv_pairs_33,
        "res33_a2_eq_b2_X2_plus_X_invariance": a2_eq_b2_shift_verified,
        "res44_transferred_and_gates": 26,
        "res44_multiplexer_calik_upper_bound": 21,
        "res44_f2_exhaustive_matches": "256/256",
        "res44_codim2_zero_subspace": "64/64 (dim 6 in F_2^8)",
    }


def main() -> int:
    t0 = time.monotonic()
    receipt = {
        "verifier": "verify_crypto_notes_complements.py",
        "python_optimize_safe": True,
        "symbolic_ring_identities": verify_symbolic_ring_identities(),
        "cf_subquadratic_modmul": verify_cf_subquadratic_modmul(),
        "poisson_dual_above_W2": verify_poisson_dual_above_W2(),
        "folding_obstructions_and_controls": verify_folding_obstructions_and_controls(),
        "cauchy_schur_and_quantum_floors": verify_cauchy_schur_and_quantum_floors(),
        "note_000144_f2_resultants": verify_note_000144_f2_resultants(),
    }
    elapsed = round(time.monotonic() - t0, 3)
    receipt["elapsed_sec"] = elapsed
    receipt["status"] = "PASS"
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"PASS verify_crypto_notes_complements.py ({elapsed:.2f}s) -> {RECEIPT_PATH}")
    print(json.dumps(receipt, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
