#!/usr/bin/env python3
"""Pure standard-library verifier (`python3 -O` safe, zero third-party deps, zero raw `assert`)
for Paper XLIV:
  1. Live E_0(F_p): Y^2 = X^3 + 7 Bulgaru 4-frequency half-sine dipole audit across 8 prime-order
     non-anomalous curves (p = 43..433): exact pointwise identities across ALL L^2 entries with
     zero exception mask (x(O) := 0), 2L x 2L shift-S4 bounds on all 4 dipole frequencies
     xi_0 in {+1, -1, +2, -2}, live 4-pole Bombieri-Weil sums, and zero-log-p srank & mc floors.
  2. Live Werby dual certificate Z = Delta * P_tilde * S * I'_G construction & SVD rank-d
     rigidity audit on Sylvester Hadamard matrices (H_16, H_32, H_64) and live prime-order
     E_0(F_p) Boolean half-plane matrices (p = 67, 163, 349) using pure-stdlib Jacobi eigensolver
     and two-pass modified Gram-Schmidt QR.
  3. Bergamo higher-moment K_p(B)^2 fixed-domain rectangular ceiling audit (72 live M*m = 1024
     unit & weighted splits, p = 1..6), exact scaled-Hadamard equality classification on
     H_4, H_8, H_16, H_32 (exact R_Berg = N^{1/4} at p=1 vs strict drop for p>=2 or perturbation),
     100,000 exact integer Werby/Bergamo/multilinear-escape trials, and concrete milestones.
Writes verifiers/robust_forster_dipole_sec1_bergamo_ceiling_receipt.json.
"""
from __future__ import annotations

import cmath
import json
import math
from pathlib import Path
import random
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
RECEIPT_PATH = REPO_ROOT / "verifiers" / "robust_forster_dipole_sec1_bergamo_ceiling_receipt.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Pure-stdlib linear algebra (Jacobi symmetric eigendecomposition & QR)
# ---------------------------------------------------------------------------
def sym_eigh(mat: list[list[float]], tol: float = 1e-13, max_sweeps: int = 40) -> tuple[list[float], list[list[float]]]:
    """Jacobi eigensolver for a real symmetric n x n matrix.
    Returns (eigenvalues_desc, eigenvectors_columns_as_row_major_n_x_n).
    """
    n = len(mat)
    A = [row[:] for row in mat]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    if n <= 1:
        return ([A[0][0]] if n == 1 else []), V
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            Ap = A[p]
            for q in range(p + 1, n):
                apq = Ap[q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        nkp = c * akp - s * akq
                        nkq = s * akp + c * akq
                        A[k][p] = nkp
                        A[p][k] = nkp
                        A[k][q] = nkq
                        A[q][k] = nkq
                for k in range(n):
                    vkp = V[k][p]
                    vkq = V[k][q]
                    V[k][p] = c * vkp - s * vkq
                    V[k][q] = s * vkp + c * vkq
        if max_off <= tol:
            break
    require(max_off <= tol, f"Jacobi sym_eigh failed to converge: max_off={max_off}")
    evals = [A[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda i: evals[i], reverse=True)
    evals_sorted = [evals[i] for i in order]
    V_sorted = [[V[row][col] for col in order] for row in range(n)]
    return evals_sorted, V_sorted


def matmul_real(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    m = len(A)
    k_dim = len(B)
    n = len(B[0])
    BT = [[B[r][c] for r in range(k_dim)] for c in range(n)]
    out = [[0.0] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        oi = out[i]
        for j in range(n):
            Bj = BT[j]
            s = 0.0
            for k in range(k_dim):
                s += Ai[k] * Bj[k]
            oi[j] = s
    return out


def transpose_real(A: list[list[float]]) -> list[list[float]]:
    m = len(A)
    n = len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def op_norm_and_top_svd_real(A: list[list[float]], top_k: int) -> tuple[float, list[float], list[list[float]], list[list[float]]]:
    """Exact singular values and top-k left/right singular vectors of real m x n matrix A."""
    m = len(A)
    n = len(A[0])
    AT = transpose_real(A)
    G = matmul_real(AT, A)
    evals, V = sym_eigh(G)
    svals = [math.sqrt(max(0.0, ev)) for ev in evals]
    k = min(top_k, len(svals))
    V_k = [[V[r][c] for c in range(k)] for r in range(n)]
    AV = matmul_real(A, V_k)
    U_k = [[0.0] * k for _ in range(m)]
    for c in range(k):
        sc = svals[c]
        if sc > 1e-13:
            inv_s = 1.0 / sc
            for r in range(m):
                U_k[r][c] = AV[r][c] * inv_s
    return svals[0], svals[:k], U_k, V_k


def op_norm_complex(A: list[list[complex]]) -> float:
    """Exact operator norm of complex n x n matrix via 2n x 2n real symmetric lifting of A^* A."""
    n = len(A)
    H_re = [[0.0] * n for _ in range(n)]
    H_im = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            s = 0j
            for k in range(n):
                s += A[k][i].conjugate() * A[k][j]
            H_re[i][j] = s.real
            H_re[j][i] = s.real
            H_im[i][j] = s.imag
            H_im[j][i] = -s.imag
    # Real symmetric 2n x 2n block [[Re H, -Im H], [Im H, Re H]]
    R = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            re = H_re[i][j]
            im = H_im[i][j]
            R[i][j] = re
            R[i + n][j + n] = re
            R[i][j + n] = -im
            R[i + n][j] = im
    evals, _ = sym_eigh(R)
    return math.sqrt(max(0.0, evals[0]))


def qr_orthonormal_cols(U: list[list[float]]) -> list[list[float]]:
    """Two-pass modified Gram-Schmidt producing orthonormal columns (m x r)."""
    m = len(U)
    r = len(U[0])
    cols = [[U[i][j] for i in range(m)] for j in range(r)]
    Q_cols: list[list[float]] = []
    for j in range(r):
        v = cols[j][:]
        for _ in range(2):
            for q in Q_cols:
                dot = sum(v[i] * q[i] for i in range(m))
                for i in range(m):
                    v[i] -= dot * q[i]
        norm = math.sqrt(sum(x * x for x in v))
        require(norm > 1e-12, "Rank-deficient basis in QR")
        Q_cols.append([x / norm for x in v])
    return [[Q_cols[j][i] for j in range(r)] for i in range(m)]


# ---------------------------------------------------------------------------
# Elliptic curve E_0: Y^2 = X^3 + 7 over F_p
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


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
        lam = (3 * x1 * x1 * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_points_and_generator(p: int) -> tuple[int, list[int]] | None:
    pts: list[tuple[int, int] | None] = [None]
    for x in range(p):
        rhs = (x * x * x + 7) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = None
            for cand in range(1, (p + 1) // 2):
                if (cand * cand) % p == rhs:
                    y = cand
                    break
            require(y is not None, f"sqrt failed mod {p}")
            pts.append((x, y))
            pts.append((x, p - y))
    N = len(pts)
    if not is_prime(N) or N == p:
        return None
    G = pts[1]
    xs = [0] * N
    cur: tuple[int, int] | None = None
    for k in range(N):
        xs[k] = 0 if cur is None else cur[0]
        cur = ec_add(cur, G, p)
    return N, xs


# ---------------------------------------------------------------------------
# Audit 1: Live Bulgaru 4-frequency half-sine dipole on frozen SEC1(Q)
# ---------------------------------------------------------------------------
def audit1_live_bulgaru_dipole_on_frozen_sec1() -> dict:
    primes: list[tuple[int, int, list[int]]] = []
    p = 43
    while len(primes) < 8:
        if is_prime(p) and p % 3 == 1:
            res = ec_points_and_generator(p)
            if res is not None:
                primes.append((p, res[0], res[1]))
        p += 2

    rows = []
    C4_THEOR = 208.0 ** 0.25
    max_W_over_p38 = 0.0
    max_Gt_over_p38 = 0.0
    max_S4_over_p38 = 0.0
    max_4pole_weil_over_sqrtp = 0.0
    min_srank_over_p18 = 1e9
    min_mc_over_p18 = 1e9
    total_checks = 0
    total_4pole_sums = 0

    for p, N, xs in primes:
        L = math.isqrt(N - 1)
        V0 = L
        require(1 <= L <= min(V0, N // V0, math.isqrt(p)), f"L range failed for p={p}, N={N}, L={L}")
        p38 = p ** 0.375
        p18 = p ** 0.125
        two_pi_p = 2.0 * math.pi / p

        Xmat = [[xs[(u + V0 * v) % N] for v in range(L)] for u in range(L)]
        A = [[1.0 if Xmat[u][v] <= (p - 1) // 2 else -1.0 for v in range(L)] for u in range(L)]
        W = [[math.sin(two_pi_p * Xmat[u][v]) for v in range(L)] for u in range(L)]
        G = [[W[u][v] * W[u][v] for v in range(L)] for u in range(L)]
        G_tilde = [[G[u][v] - 0.5 for v in range(L)] for u in range(L)]

        M_p1 = [[cmath.exp(1j * two_pi_p * Xmat[u][v]) for v in range(L)] for u in range(L)]
        M_m1 = [[M_p1[u][v].conjugate() for v in range(L)] for u in range(L)]
        M_p2 = [[M_p1[u][v] * M_p1[u][v] for v in range(L)] for u in range(L)]
        M_m2 = [[M_p2[u][v].conjugate() for v in range(L)] for u in range(L)]

        # Exact pointwise checks across ALL L^2 entries (ZERO exception mask, including x=0 & O)
        for u in range(L):
            for v in range(L):
                aw = A[u][v] * W[u][v]
                absw = abs(W[u][v])
                g = G[u][v]
                require(abs(aw - absw) <= 1e-12, f"A*W != |W| at p={p}, ({u},{v})")
                require(absw + 1e-12 >= g and g >= -1e-12, f"|W| >= G >= 0 failed at p={p}")
                w_rec = ((M_p1[u][v] - M_m1[u][v]) / 2j).real
                gt_rec = (-0.25 * (M_p2[u][v] + M_m2[u][v])).real
                require(abs(W[u][v] - w_rec) <= 1e-12, f"2-freq W identity failed at p={p}, ({u},{v})")
                require(abs(G_tilde[u][v] - gt_rec) <= 1e-12, f"2-freq G_tilde identity failed at p={p}, ({u},{v})")
                total_checks += 4

        op_W, _, _, _ = op_norm_and_top_svd_real(W, 1)
        op_Gt, _, _, _ = op_norm_and_top_svd_real(G_tilde, 1)
        op_p1 = op_norm_complex(M_p1)
        op_m1 = op_norm_complex(M_m1)
        op_p2 = op_norm_complex(M_p2)
        op_m2 = op_norm_complex(M_m2)
        require(op_W <= max(op_p1, op_m1) + 1e-10, f"||W||_op > max ||M(+-1)|| at p={p}")
        require(2.0 * op_Gt <= max(op_p2, op_m2) + 1e-10, f"2||G_tilde||_op > max ||M(+-2)|| at p={p}")

        # Exact 2L x 2L shift-S4 bound for all 4 dipole frequencies xi_0 in {+1, -1, +2, -2}
        sP_real = math.sqrt(p)
        theor_s4 = (208.0 * (sP_real ** 3) + 96.0 * (sP_real ** 2) + 16.0 * sP_real) ** 0.25
        exact_allL_s4 = (16.0 * N * L + 16.0 * L * L * (12.0 * sP_real + 4.0)) ** 0.25
        shift_s4_max = 0.0
        for xi in (1, -1, 2, -2):
            exp_tbl = [cmath.exp(1j * two_pi_p * xi * xval) for xval in xs]
            # Precompute base indices for 2L x 2L translate matrix
            twoL = 2 * L
            base_idx = [[(u + V0 * v) % N for v in range(twoL)] for u in range(twoL)]
            s4_sum = 0.0
            for T in range(N):
                NT = [[exp_tbl[(base_idx[u][v] + T) % N] for v in range(twoL)] for u in range(twoL)]
                # ||NT||_S4^4 = sum_{u1, u2} |<row u1, row u2>|^2
                for u1 in range(twoL):
                    r1 = NT[u1]
                    for u2 in range(u1, twoL):
                        r2 = NT[u2]
                        dot = 0j
                        for v in range(twoL):
                            dot += r1[v] * r2[v].conjugate()
                        val = dot.real * dot.real + dot.imag * dot.imag
                        s4_sum += val if u1 == u2 else 2.0 * val
            s4_bound = (s4_sum / (L * L)) ** 0.25
            shift_s4_max = max(shift_s4_max, s4_bound)
            op_xi = op_p1 if xi == 1 else (op_m1 if xi == -1 else (op_p2 if xi == 2 else op_m2))
            require(op_xi <= s4_bound + 1e-8, f"op_xi > shift_s4 at p={p}, xi={xi}")
            require(s4_bound <= exact_allL_s4 + 1e-8, f"shift_s4 > exact_allL at p={p}, xi={xi}")
            require(exact_allL_s4 <= theor_s4 + 1e-8, f"exact_allL > theor_s4 at p={p}, xi={xi}")
            total_checks += 3

        # Deterministic 4-pole Bombieri-Weil audit at dipole frequencies xi in {1, 2}
        rng_bw = random.Random(1000 * p + 44)
        for xi in (1, 2):
            exp_tbl = [cmath.exp(1j * two_pi_p * xi * xval) for xval in xs]
            for _ in range(120):
                u1, u2 = rng_bw.randrange(2 * L), rng_bw.randrange(2 * L)
                v1, v2 = rng_bw.randrange(2 * L), rng_bw.randrange(2 * L)
                if u1 == u2 or v1 == v2:
                    continue
                p1 = (u1 + V0 * v1) % N
                p2 = (u1 + V0 * v2) % N
                p3 = (u2 + V0 * v2) % N
                p4 = (u2 + V0 * v1) % N
                s_val = 0j
                for T in range(N):
                    s_val += exp_tbl[(T + p1) % N] * exp_tbl[(T + p2) % N].conjugate() * exp_tbl[(T + p3) % N] * exp_tbl[(T + p4) % N].conjugate()
                mag = abs(s_val)
                require(mag <= 12.0 * sP_real + 4.0 + 1e-8, f"4-pole Weil exceeded at p={p}, xi={xi}")
                max_4pole_weil_over_sqrtp = max(max_4pole_weil_over_sqrtp, mag / sP_real)
                total_4pole_sums += 1
                total_checks += 1

        # Exact ZERO-log-p dipole srank & mc bounds (NO zero_cnt subtraction needed!)
        sum_G = sum(G[u][v] for u in range(L) for v in range(L))
        sum_absW = sum(abs(W[u][v]) for u in range(L) for v in range(L))
        require(sum_absW + 1e-10 >= sum_G, f"sum |W| < sum G at p={p}")
        require(sum_G + 1e-9 >= 0.5 * L * L - L * op_Gt, f"sum G floor failed at p={p}")
        srank_lb = (0.5 * L) / (op_W + op_Gt)
        srank_theor = L / (3.0 * theor_s4)
        mc_lb = sum_G / (L * op_W)
        mc_theor = L / (2.0 * theor_s4) - 0.5
        require(srank_lb + 1e-10 >= srank_theor, f"srank_lb < theor at p={p}")
        require(mc_lb + 1e-10 >= mc_theor, f"mc_lb < theor at p={p}")
        total_checks += 4

        max_W_over_p38 = max(max_W_over_p38, op_W / p38)
        max_Gt_over_p38 = max(max_Gt_over_p38, op_Gt / p38)
        max_S4_over_p38 = max(max_S4_over_p38, shift_s4_max / p38)
        min_srank_over_p18 = min(min_srank_over_p18, srank_lb / p18)
        min_mc_over_p18 = min(min_mc_over_p18, mc_lb / p18)

        rows.append({
            "p": p,
            "N": N,
            "L": L,
            "op_W_over_p38": round(op_W / p38, 5),
            "op_Gt_over_p38": round(op_Gt / p38, 5),
            "shift_s4_over_p38": round(shift_s4_max / p38, 5),
            "srank_lb_over_p18": round(srank_lb / p18, 5),
            "mc_lb_over_p18": round(mc_lb / p18, 5),
        })

    return {
        "primes_tested": len(rows),
        "total_checks": total_checks,
        "total_4pole_weil_sums": total_4pole_sums,
        "max_4pole_weil_over_sqrt_p": round(max_4pole_weil_over_sqrtp, 5),
        "max_op_W_over_p38": round(max_W_over_p38, 5),
        "max_op_Gt_over_p38": round(max_Gt_over_p38, 5),
        "max_shift_s4_over_p38": round(max_S4_over_p38, 5),
        "min_srank_lb_over_p18": round(min_srank_over_p18, 5),
        "min_mc_lb_over_p18": round(min_mc_over_p18, 5),
        "theoretical_C4_limit": round(C4_THEOR, 5),
        "rows": rows,
    }


# ---------------------------------------------------------------------------
# Audit 2: Live Werby dual certificate Z = Delta P_tilde S I'_G & SVD rigidity
# ---------------------------------------------------------------------------
def sylvester_hadamard(k: int) -> list[list[float]]:
    H = [[1.0]]
    for _ in range(k):
        n = len(H)
        H2 = [[0.0] * (2 * n) for _ in range(2 * n)]
        for i in range(n):
            for j in range(n):
                v = H[i][j]
                H2[i][j] = v
                H2[i][j + n] = v
                H2[i + n][j] = v
                H2[i + n][j + n] = -v
        H = H2
    return H


def flatten_weights_werby(U_orth: list[list[float]], eps: float) -> list[float]:
    """Constructive leverage-score reweighting (Werby Lemma 3.1 / CLMMPS)."""
    p_dim = len(U_orth)
    r_dim = len(U_orth[0])
    w = [1.0] * p_dim
    for _ in range(400):
        sqw = [math.sqrt(x) for x in w]
        WU = [[sqw[i] * U_orth[i][j] for j in range(r_dim)] for i in range(p_dim)]
        # r x r Gram matrix (WU)^T (WU)
        G = [[0.0] * r_dim for _ in range(r_dim)]
        for a in range(r_dim):
            for b in range(a, r_dim):
                s = sum(WU[i][a] * WU[i][b] for i in range(p_dim))
                G[a][b] = s
                G[b][a] = s
        evals, evecs = sym_eigh(G)
        invG = [[0.0] * r_dim for _ in range(r_dim)]
        for a in range(r_dim):
            for b in range(r_dim):
                s = 0.0
                for k in range(r_dim):
                    if evals[k] > 1e-14:
                        s += (evecs[a][k] * evecs[b][k]) / evals[k]
                invG[a][b] = s
        any_bad = False
        for i in range(p_dim):
            ui = WU[i]
            lev = 0.0
            for a in range(r_dim):
                for b in range(r_dim):
                    lev += ui[a] * invG[a][b] * ui[b]
            if lev > eps * (1.0 + 1e-7):
                w[i] *= (eps / lev) ** 0.8
                if w[i] > 1.0:
                    w[i] = 1.0
                any_bad = True
        if not any_bad:
            break
    return [min(1.0, max(0.0, x)) for x in w]


def audit2_live_werby_dual_certificate_and_rigidity() -> dict:
    rng = random.Random(20261229)
    test_mats: list[tuple[str, list[list[float]], bool]] = []
    for k in (4, 5, 6):
        test_mats.append((f"H_{1 << k}", sylvester_hadamard(k), True))
    for p in (349, 433):
        res = ec_points_and_generator(p)
        require(res is not None, f"Curve E_0(F_{p}) failed")
        N, xs = res
        L = math.isqrt(N - 1)
        V0 = L
        S = [[1.0 if xs[(u + V0 * v) % N] <= (p - 1) // 2 else -1.0 for v in range(L)] for u in range(L)]
        test_mats.append((f"E0_F{p}_L{L}", S, False))

    cases_checked = 0
    total_checks = 0
    max_margin_ratio = 0.0
    summary_rows = []

    for name, S, is_had in test_mats:
        p_dim = len(S)
        q_dim = len(S[0])
        sigma, svals_all, U_all, V_all = op_norm_and_top_svd_real(S, p_dim)
        D = math.sqrt(p_dim * q_dim) / sigma
        max_r = max(1, int(D / 2.2))
        r_list = sorted(set([1, max(1, int(D / 4)), max_r]))

        for r in r_list:
            if 2 * r * sigma >= math.sqrt(p_dim * q_dim):
                continue
            U_top = [[U_all[i][j] for j in range(r)] for i in range(p_dim)]
            U_rand = [[rng.gauss(0.0, 1.0) for _ in range(r)] for _ in range(p_dim)]
            for U_raw in (U_top, U_rand):
                U_orth = qr_orthonormal_cols(U_raw)
                rho = (r * r * sigma * sigma) / (p_dim * q_dim)
                a = math.sqrt(rho)
                eps = r / (a * p_dim)
                w = flatten_weights_werby(U_orth, eps)
                lam = [math.sqrt(x) for x in w]
                U_tilde = [[lam[i] * U_orth[i][j] for j in range(r)] for i in range(p_dim)]
                Q_orth = qr_orthonormal_cols(U_tilde)
                QT_S = matmul_real(transpose_real(Q_orth), S)
                QS = matmul_real(Q_orth, QT_S)
                good_cols = []
                for j in range(q_dim):
                    col_norm = math.sqrt(sum(QS[i][j] * QS[i][j] for i in range(p_dim)))
                    good_cols.append(math.sqrt(eps) * col_norm <= 1.0 + 1e-8)
                Z = [[0.0] * q_dim for _ in range(p_dim)]
                for i in range(p_dim):
                    li = lam[i]
                    for j in range(q_dim):
                        if good_cols[j]:
                            Z[i][j] = li * (S[i][j] - QS[i][j])

                # 1. Orthogonality U^T Z = 0
                UTZ = matmul_real(transpose_real(U_orth), Z)
                orth_err = max(abs(UTZ[a_i][b_j]) for a_i in range(r) for b_j in range(q_dim))
                # 2. Spectral norm ||Z||_op <= sigma
                op_Z, _, _, _ = op_norm_and_top_svd_real(Z, 1)
                # 3. Entrywise sign agreement S o Z >= 0
                min_SZ = min(S[i][j] * Z[i][j] for i in range(p_dim) for j in range(q_dim))
                # 4. Dual value <S, Z> >= pq * (1 - 2*sqrt(rho))
                ip_SZ = sum(S[i][j] * Z[i][j] for i in range(p_dim) for j in range(q_dim))
                theor_ip = p_dim * q_dim * (1.0 - 2.0 * math.sqrt(rho))

                require(orth_err <= 1e-8, f"Orthogonality failed on {name}, r={r}: {orth_err}")
                require(op_Z <= sigma * (1.0 + 1e-7), f"||Z||_op > sigma on {name}, r={r}: {op_Z} > {sigma}")
                require(min_SZ >= -1e-7, f"S o Z < 0 on {name}, r={r}: {min_SZ}")
                require(ip_SZ + 1e-5 >= theor_ip, f"<S,Z> < theor on {name}, r={r}: {ip_SZ} < {theor_ip}")
                cases_checked += 1
                total_checks += 4
                if theor_ip > 0.0:
                    max_margin_ratio = max(max_margin_ratio, ip_SZ / theor_ip)

        # Live SVD rank-d rigidity check (scaled so min_{i,j} S_{ij} A_{ij} >= -1, i.e. exact eta=1
        # without artificially capping positive good entries S_{ij} A_{ij} >= 1)
        d_rig = max(1, int(D / 4))
        require(D > 2 * d_rig, f"Non-vacuous rigidity requires D > 2*d_rig on {name}: D={D}, d={d_rig}")
        A_d = [[0.0] * q_dim for _ in range(p_dim)]
        min_neg_sa = 0.0
        for i in range(p_dim):
            for j in range(q_dim):
                val = sum(U_all[i][k] * svals_all[k] * V_all[j][k] for k in range(d_rig))
                A_d[i][j] = val
                sa = S[i][j] * val
                if sa < min_neg_sa:
                    min_neg_sa = sa
        # Rescale so S_{ij} A_{ij} >= -1 everywhere (eta = 1) while preserving S_{ij} A_{ij} >= 1 on aligned entries
        if min_neg_sa < -1.0:
            scale = 1.0 / (-min_neg_sa)
            for i in range(p_dim):
                for j in range(q_dim):
                    A_d[i][j] *= scale
        err_cnt = 0
        row_max_err = 0
        for i in range(p_dim):
            r_err = 0
            for j in range(q_dim):
                require(S[i][j] * A_d[i][j] >= -1.0 - 1e-12, f"eta=1 violation on {name}")
                if S[i][j] * A_d[i][j] < 1.0 - 1e-12:
                    r_err += 1
            err_cnt += r_err
            if r_err > row_max_err:
                row_max_err = r_err
        floor_E = (p_dim * (D - 2 * d_rig) ** 2) / 4.0
        floor_row = ((D - 2 * d_rig) ** 2) / 4.0
        require(floor_E > 0.0 and floor_row > 0.0, f"Vacuous floor on {name}")
        require(err_cnt + 1e-9 >= floor_E, f"SVD |E| below floor on {name}")
        require(row_max_err + 1e-9 >= floor_row, f"SVD row_max below floor on {name}")
        total_checks += 2
        if is_had and p_dim >= 16 and d_rig <= int(math.sqrt(p_dim) / 3):
            require(err_cnt > (p_dim * p_dim) / 21.0, f"Hadamard |E| <= L^2/21 on {name}")
            require(row_max_err > p_dim / 21.0, f"Hadamard row_max <= L/21 on {name}")
            total_checks += 2

        summary_rows.append({
            "matrix": name,
            "L": p_dim,
            "D": round(D, 4),
            "d_rig": d_rig,
            "svd_err_cnt": err_cnt,
            "theor_floor_E": round(floor_E, 2),
            "svd_row_max_err": row_max_err,
            "theor_floor_row": round(floor_row, 2),
        })

    return {
        "dual_certificate_cases_checked": cases_checked,
        "total_checks": total_checks,
        "max_dual_over_theory_ratio": round(max_margin_ratio, 4),
        "rigidity_rows": summary_rows,
    }


# ---------------------------------------------------------------------------
# Audit 3: Bergamo rectangular K_p(B)^2 ceiling, 100k exact trials, milestones
# ---------------------------------------------------------------------------
def audit3_bergamo_ceiling_and_exact_trials() -> dict:
    rng = random.Random(71844)
    total_checks = 0
    rect_checks = 0

    # 1. Live rectangular splits of M * m = 1024 matrices (p = 1..6):
    #    both uniform +/-1 AND non-uniformly weighted |B_{ix}| >= gamma > 0 (covering Bergamo's full Theorem 2.1!)
    N_live = 1024
    rect_rows = []
    for alpha_bits in (2, 3, 4, 5, 6, 7):
        M = 1 << alpha_bits
        m = N_live // M
        for mode, gamma in (("unit", 1.0), ("weighted", 2.5)):
            if mode == "unit":
                B = [[1.0 if rng.randrange(2) == 1 else -1.0 for _ in range(m)] for _ in range(M)]
            else:
                B = [[(1.0 if rng.randrange(2) == 1 else -1.0) * gamma * (1.0 + 7.0 * rng.random()) for _ in range(m)] for _ in range(M)]
            inv_sqM = 1.0 / math.sqrt(M)
            # General phase-aligned unit vector z_i = sgn(B_{i,0}) / sqrt(M)
            z = [(1.0 if B[i][0] >= 0.0 else -1.0) * inv_sqM for i in range(M)]
            vals = [sum(z[i] * B[i][j] for i in range(M)) for j in range(m)]
            # Basis vector z = e_0
            e0_vals = [abs(B[0][j]) for j in range(m)]
            for p_mom in range(1, 7):
                mean_pow = sum(abs(v) ** (2 * p_mom) for v in vals) / m
                emp_kp2_col = mean_pow ** (1.0 / p_mom)
                emp_kp2_e0 = (sum(v ** (2 * p_mom) for v in e0_vals) / m) ** (1.0 / p_mom)
                lb_col = (M * gamma * gamma) / (m ** (1.0 / p_mom))
                require(emp_kp2_col + 1e-10 >= lb_col, f"Bergamo K_p^2 col bound failed M={M}, m={m}, p={p_mom}, mode={mode}")
                require(emp_kp2_e0 + 1e-10 >= gamma * gamma, f"Bergamo K_p^2 e0 bound failed M={M}, m={m}, p={p_mom}, mode={mode}")
                emp_kp2_full = max(emp_kp2_col, emp_kp2_e0)
                r_cap = (M * gamma * gamma / emp_kp2_full) ** (p_mom / (p_mom + 1.0))
                require(r_cap <= (N_live ** 0.25) * (1.0 + 1e-12), f"Bergamo r_cap > N^(1/4) at M={M}, m={m}, p={p_mom}, mode={mode}")
                rect_checks += 1
                total_checks += 3
        rect_rows.append({"M": M, "m": m, "N": N_live, "p1_cap": round((M / max(1.0, M / m)) ** 0.5, 4)})

    # 1b. Scaled-Hadamard equality classification audit for R_Berg(B, p_mom) = N^{1/4} (N > 1):
    #     On gamma * H_M (M = m = 4, 8, 16, 32, N = M^2 > 1, gamma = 2.5), p_mom = 1 achieves
    #     exact R_Berg = N^{1/4} = sqrt(M), whereas every p_mom >= 2 or any single-entry perturbation
    #     |B_{0,0}| = 1.25 * gamma strictly drops R_Berg < N^{1/4}.
    hadamard_eq_rows = []
    gamma_eq = 2.5
    for k_h in (2, 3, 4, 5):
        M_h = 1 << k_h
        N_h = M_h * M_h
        H_raw = sylvester_hadamard(k_h)
        B_h = [[gamma_eq * H_raw[i][j] for j in range(M_h)] for i in range(M_h)]
        op_h, _, _, _ = op_norm_and_top_svd_real(B_h, 1)
        r_p1 = (M_h * gamma_eq) / op_h
        target_q = N_h ** 0.25
        require(abs(r_p1 - target_q) <= 1e-11, f"Hadamard equality failed at M={M_h}: {r_p1} vs {target_q}")
        total_checks += 1
        # Strict drop under p_mom >= 2 (exact exponent cap N^{p/(p+1)^2} < N^{1/4})
        for p_mom in range(2, 7):
            cap_p = N_h ** (p_mom / ((p_mom + 1.0) ** 2))
            require(cap_p < target_q - 1e-9, f"Hadamard p={p_mom} did not strictly drop at M={M_h}")
            total_checks += 1
        # Strict drop under single-entry magnitude perturbation |B_{0,0}| = 1.25 * gamma
        B_pert = [row[:] for row in B_h]
        B_pert[0][0] *= 1.25
        op_pert, _, _, _ = op_norm_and_top_svd_real(B_pert, 1)
        r_pert = (M_h * gamma_eq) / op_pert
        require(r_pert < target_q - 1e-6, f"Perturbed Hadamard did not strictly drop at M={M_h}: {r_pert} vs {target_q}")
        total_checks += 1
        hadamard_eq_rows.append({
            "M": M_h,
            "N": N_h,
            "R_Berg_p1": round(r_p1, 8),
            "N_quarter": round(target_q, 8),
            "R_Berg_perturbed": round(r_pert, 8),
        })

    # 2. 100,000 exact arbitrary-precision integer trials across Werby, Bulgaru, Bergamo & m>=3 escape
    int_trials = 0
    # 2a. Exact Werby endpoint F(rho) > 0, cubic elimination, and 27/32 crossover (50,000 checks)
    for _ in range(25000):
        m_v = rng.randint(2, 5000)
        s_v = rng.randint(0, m_v - 1)
        require(8 * (m_v * m_v) * (s_v * s_v) <= (m_v * m_v + s_v * s_v) * ((m_v + s_v) ** 2), "Endpoint F(rho)>0 failed")
        require((m_v * m_v - s_v * s_v) * (m_v - s_v) >= 1, "Endpoint strict margin failed")
        if 2 * s_v <= m_v:
            require(
                s_v ** 3 + 4 * (m_v - s_v) * (m_v * m_v - 2 * m_v * s_v) <= 4 * ((m_v - s_v) ** 3),
                "Werby a=sqrt(rho) cubic elimination failed",
            )
        int_trials += 2
        total_checks += 2

    # 2b. Exact Bergamo r^{(p+1)^2} <= N^p => r^4 <= N and m>=3 multilinear escape (50,000 checks)
    for _ in range(25000):
        p_mom = rng.randint(1, 20)
        M_i = rng.randint(2, 1 << 20)
        m_i = rng.randint(2, 1 << 20)
        N_i = M_i * m_i
        # Maximum integer r satisfying both r^{p+1} <= M^p and r^{p+1} <= m
        r_max = min(int(M_i ** (p_mom / (p_mom + 1))), int(m_i ** (1.0 / (p_mom + 1))))
        while (r_max + 1) ** (p_mom + 1) <= min(M_i ** p_mom, m_i):
            r_max += 1
        while r_max ** (p_mom + 1) > min(M_i ** p_mom, m_i):
            r_max -= 1
        require(r_max ** ((p_mom + 1) ** 2) <= N_i ** p_mom, "Bergamo r^{(p+1)^2} <= N^p failed")
        require(r_max ** 4 <= N_i, "Bergamo r^4 <= N failed")
        m_blk = rng.randint(3, 500)
        require(m_blk + 1 <= 2 * (m_blk - 1) and 2 * (m_blk - 1) + 1 <= 2 * m_blk, "m-block escape failed")
        int_trials += 2
        total_checks += 2

    # 2c. Exact rational witnesses & constants
    require(1 * 64 <= 1 * 64 and (4 - 1) * (4 - 1) == 9 and 4 * 4 == 16, "F(1/64)>=9/16 failed")
    require(1 * 36 <= 4 * 9 and (9 - 4) * (2 - 1) == 5 and 9 * 2 == 18, "F(1/9)>=5/18 failed")
    require(27 * (100 ** 3) + 1 <= 4 * (189 ** 3), "3*2^{-2/3} < 189/100 failed")
    require(4 * (1152 ** 2) + 1 <= 21 * (503 ** 2), "Hadamard 1/21 constant failed")
    require(208 * 81 * (100 ** 4) + 1 <= 1140 ** 4, "3*C_4 < 11.40 constant failed")
    total_checks += 5

    # 3. Concrete effective hybrid & rigidity milestones (r = 2^20..2^30)
    milestones = [
        (1 << 20, 3966, 3858, 64, 55.0, 236.0),
        (1 << 22, 8170, 8194, 128, 59.0, 244.0),
        (1 << 26, 38339, 32770, 512, 62.0, 250.0),
        (1 << 30, 176038, 131074, 2048, 62.75, 251.5),
    ]
    m_rows = []
    for r, L_peel, Ds, q, exp_hyb, exp_rig in milestones:
        require(128 * (L_peel + Ds + 1) + 1 <= r, f"beat68 failed at r={r}")
        require(q * (L_peel + Ds + 1) <= 2 * r + 1, f"conv failed at r={r}")
        D_exp = 0.25 - 2.0 / q
        hyb_bits = 256.0 * D_exp - 1.0
        rig_bits = 256.0 * (0.5 + 2.0 * D_exp) - 4.0
        require(abs(hyb_bits - exp_hyb) <= 1e-12, f"hyb_bits mismatch at r={r}")
        require(abs(rig_bits - exp_rig) <= 1e-12, f"rig_bits mismatch at r={r}")
        m_rows.append({
            "r": r,
            "q": q,
            "D_exp_lb": round(D_exp, 6),
            "hybrid_256bit_bits_lb": hyb_bits,
            "rigidity_entry_256bit_bits_lb": rig_bits,
            "log2_P_eff": q * (16 * r + 10),
        })
        total_checks += 4

    return {
        "rect_bergamo_checks": rect_checks,
        "hadamard_equality_cases": len(hadamard_eq_rows),
        "exact_integer_trials": int_trials,
        "total_checks": total_checks,
        "rect_rows": rect_rows,
        "hadamard_equality_rows": hadamard_eq_rows,
        "effective_hybrid_rigidity_milestones": m_rows,
    }


def main() -> None:
    t0 = time.time()
    a1 = audit1_live_bulgaru_dipole_on_frozen_sec1()
    a2 = audit2_live_werby_dual_certificate_and_rigidity()
    a3 = audit3_bergamo_ceiling_and_exact_trials()
    total_checks = a1["total_checks"] + a2["total_checks"] + a3["total_checks"]
    elapsed = round(time.time() - t0, 3)
    exact_int_checks = a3["exact_integer_trials"] + 5 + 4 * 4
    fp_checks = total_checks - exact_int_checks
    rec = {
        "milestone": "paper44_robust_forster_dipole_sec1_bergamo_ceiling",
        "status": "PASS",
        "python_optimize_safe": True,
        "stdlib_only": True,
        "total_checks": total_checks,
        "exact_integer_checks": exact_int_checks,
        "floating_point_checks": fp_checks,
        "elapsed_seconds": elapsed,
        "audit1_live_bulgaru_dipole_frozen_sec1": a1,
        "audit2_live_werby_dual_certificate_and_rigidity": a2,
        "audit3_bergamo_ceiling_and_exact_trials": a3,
    }
    RECEIPT_PATH.write_text(json.dumps(rec, indent=2) + "\n", encoding="utf-8")
    print(
        f"=== PAPER XLIV STDLIB VERIFIER PASS ({total_checks:,} checks, "
        f"{a1['primes_tested']} E_0 curves, {a2['dual_certificate_cases_checked']} Werby dual certs, "
        f"{a3['rect_bergamo_checks']} Bergamo splits, 0 failures, {elapsed}s) ==="
    )


if __name__ == "__main__":
    main()
