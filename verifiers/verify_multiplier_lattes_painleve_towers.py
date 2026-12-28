#!/usr/bin/env python3
"""
Deterministic Pure-Python Verifier for Paper XXVII:
  Zero-Root Logarithmic-Bell and Bilinear-Macaulay Linearization of
  Multiplier-Augmented Lattes Pullbacks, Characteristic-q Cofactor-Painleve
  Phase Transitions, and Endomorphism-Tower Bases.

Stdlib only (zero numpy/scipy), zero `assert` statements (100% safe under
`python3 -O`), replaying exact 256-bit secp256k1 and exact F_q[E_7] symbolic
algebra across five independent verification suites plus negative controls.
Writes `multiplier_lattes_painleve_towers_receipt.json`.
"""
from __future__ import annotations

import itertools
import json
from pathlib import Path
import random
import time

HERE = Path(__file__).resolve().parent
RECEIPT_PATH = HERE / "multiplier_lattes_painleve_towers_receipt.json"

SECP_P = (1 << 256) - (1 << 32) - 977
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ==============================================================================
# Core Exact Finite-Field, Polynomial, Series, Matrix, and E_7 Primitives
# ==============================================================================

def p_inv(a: int, p: int) -> int:
    return pow(a % p, -1, p)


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


def p_pow(a: list[int], e: int, p: int) -> list[int]:
    res = [1]
    base = p_trim(a, p)
    while e > 0:
        if e & 1:
            res = p_mul(res, base, p)
        e >>= 1
        if e:
            base = p_mul(base, base, p)
    return res


def p_divmod(a: list[int], b: list[int], p: int) -> tuple[list[int], list[int]]:
    a = p_trim(a, p)
    b = p_trim(b, p)
    check(bool(b), "polynomial division by zero")
    db = len(b) - 1
    inv_lb = p_inv(b[-1], p)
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


def p_deriv(a: list[int], p: int) -> list[int]:
    if len(a) <= 1:
        return []
    return p_trim([(i * a[i]) % p for i in range(1, len(a))], p)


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
        a = p_scale(a, p_inv(a[-1], p), p)
    return a


def p_inv_mod(a: list[int], mod_poly: list[int], p: int) -> list[int]:
    r0, r1 = p_trim(mod_poly, p), p_mod(a, mod_poly, p)
    t0, t1 = [], [1]
    while r1:
        q, rem = p_divmod(r0, r1, p)
        r0, r1 = r1, rem
        t0, t1 = t1, p_sub(t0, p_mul(q, t1, p), p)
    check(len(r0) == 1, "polynomial not invertible modulo mod_poly")
    return p_scale(t0, p_inv(r0[0], p), p)


def p_rev(a: list[int], deg: int, p: int) -> list[int]:
    return p_trim([(a[deg - i] if (deg - i) < len(a) else 0) for i in range(deg + 1)], p)


def p_is_irreducible(f: list[int], p: int) -> bool:
    f = p_trim(f, p)
    d = len(f) - 1
    if d <= 0:
        return False
    if d == 1:
        return True
    if len(p_gcd(f, p_deriv(f, p), p)) > 1:
        return False

    def pow_poly_mod(base: list[int], exp: int) -> list[int]:
        res = [1]
        b = p_mod(base, f, p)
        e = exp
        while e > 0:
            if e & 1:
                res = p_mod(p_mul(res, b, p), f, p)
            e >>= 1
            if e:
                b = p_mod(p_mul(b, b, p), f, p)
        return res

    cur = pow_poly_mod([0, 1], p)
    for k in range(1, d // 2 + 1):
        if len(p_gcd(p_sub(cur, [0, 1], p), f, p)) > 1:
            return False
        if k < d // 2:
            cur = pow_poly_mod(cur, p)
    return True


def ser_mul(a: list[int], b: list[int], N: int, p: int) -> list[int]:
    res = [0] * N
    la, lb = min(len(a), N), min(len(b), N)
    for i in range(la):
        ai = a[i]
        if ai:
            for j in range(min(lb, N - i)):
                if b[j]:
                    res[i + j] = (res[i + j] + ai * b[j]) % p
    return res


def ser_pow_const1(f: list[int], exp_fp: int, N: int, p: int) -> list[int]:
    f = (f + [0] * N)[:N]
    g = [0] * N
    g[0] = 1
    invs = [0] + [p_inv(i, p) for i in range(1, N)]
    for k in range(1, N):
        acc = 0
        for j in range(1, k + 1):
            fj = f[j]
            if fj:
                coef = (exp_fp * j - (k - j)) % p
                acc = (acc + coef * fj * g[k - j]) % p
        g[k] = (acc * invs[k]) % p
    return g


def rref_nullspace(rows: list[list[int]], ncols: int, p: int) -> tuple[int, list[list[int]]]:
    M = [list(r) for r in rows]
    nrows = len(M)
    piv_cols: list[int] = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = -1
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            M[r], M[piv] = M[piv], M[r]
        inv_pv = p_inv(M[r][c], p)
        row_r = M[r]
        nz_cols = []
        for j in range(c, ncols):
            if row_r[j]:
                row_r[j] = (row_r[j] * inv_pv) % p
                nz_cols.append(j)
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                row_i = M[i]
                for j in nz_cols:
                    row_i[j] = (row_i[j] - fac * row_r[j]) % p
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: list[list[int]] = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for idx, pc in enumerate(piv_cols):
            vec[pc] = (-M[idx][fc]) % p
        basis.append(vec)
    return len(piv_cols), basis


def fp_matrix_rank(rows: list[list[int]], p: int) -> int:
    if not rows:
        return 0
    return rref_nullspace(rows, len(rows[0]), p)[0]


def fp_invert_square(mat: list[list[int]], p: int) -> list[list[int]]:
    n = len(mat)
    aug = [list(mat[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((i for i in range(c, n) if aug[i][c] != 0), -1)
        check(piv != -1, "matrix not invertible")
        if piv != c:
            aug[c], aug[piv] = aug[piv], aug[c]
        inv_pv = p_inv(aug[c][c], p)
        row_c = aug[c]
        for j in range(c, 2 * n):
            if row_c[j]:
                row_c[j] = (row_c[j] * inv_pv) % p
        for i in range(n):
            if i != c and aug[i][c]:
                fac = aug[i][c]
                row_i = aug[i]
                for j in range(c, 2 * n):
                    if row_c[j]:
                        row_i[j] = (row_i[j] - fac * row_c[j]) % p
    return [row[n:] for row in aug]


def det_mod_p(A: list[list[int]], p: int) -> int:
    n = len(A)
    M = [list(row) for row in A]
    det = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), -1)
        if piv == -1:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = (p - det) % p
        pv = M[c][c]
        det = (det * pv) % p
        inv_pv = p_inv(pv, p)
        row_c = M[c]
        for r in range(c + 1, n):
            fac = M[r][c]
            if fac:
                mul = (fac * inv_pv) % p
                row_r = M[r]
                for j in range(c + 1, n):
                    if row_c[j]:
                        row_r[j] = (row_r[j] - mul * row_c[j]) % p
    return det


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
        lam = (3 * x1 * x1 * p_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * p_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return res


def e7_lattes_v_and_M(m: int, p: int) -> tuple[list[int], list[int], list[int]]:
    """Return monic (psi_m_or_hm, v_m, M_m) for odd or even Lattes [m] on E_7: y^2 = x^3 + 7."""
    g = [28 % p, 0, 0, 4 % p]
    g2 = p_mul(g, g, p)
    h: dict[int, list[int]] = {
        0: [],
        1: [1],
        2: [1],
        3: [0, 84 % p, 0, 0, 3 % p],
        4: [(-784) % p, 0, 0, 280 % p, 0, 0, 2 % p],
    }
    for n in range(5, m + 1):
        if n % 2 == 1:
            k = n // 2
            t1 = p_mul(h[k + 2], p_pow(h[k], 3, p), p)
            t2 = p_mul(h[k - 1], p_pow(h[k + 1], 3, p), p)
            h[n] = p_sub(p_mul(g2, t1, p), t2, p) if (k % 2 == 0) else p_sub(t1, p_mul(g2, t2, p), p)
        else:
            k = n // 2
            t1 = p_mul(h[k + 2], p_pow(h[k - 1], 2, p), p)
            t2 = p_mul(h[k - 2], p_pow(h[k + 1], 2, p), p)
            h[n] = p_mul(h[k], p_sub(t1, t2, p), p)
    hm = p_scale(h[m], p_inv(h[m][-1], p), p)
    v_m = p_pow(hm, 2, p) if (m % 2 == 1) else p_mul(g, p_pow(hm, 2, p), p)
    check(len(v_m) - 1 == m * m - 1, f"v_{m} degree mismatch")
    v_m = p_scale(v_m, p_inv(v_m[-1], p), p)
    dv_m = p_deriv(v_m, p)
    M_m = p_mul(v_m, p_gcd(v_m, p_scale(dv_m, 2, p), p), p)
    M_m = p_scale(M_m, p_inv(M_m[-1], p), p)
    return hm, v_m, M_m


def wronskian_recover_W(F: list[int], v: list[int], s: int, r: int, p: int) -> list[int] | None:
    rv = len(v) - 1
    delta = r - rv
    dv = p_deriv(v, p)
    M_v = p_mul(v, p_gcd(v, p_scale(dv, 2, p), p), p)
    M_v = p_scale(M_v, p_inv(M_v[-1], p), p)
    dM = len(M_v) - 1
    F_mod = p_mod(F, M_v, p)
    Fp_mod = p_mod(p_deriv(F, p), M_v, p)
    ncols = r + 1
    rows = [[0] * ncols for _ in range(dM)]
    for k in range(ncols):
        xk = [0] * k + [1]
        t1 = p_mod(p_mul(Fp_mod, xk, p), M_v, p)
        if k > 0:
            dxk = [0] * (k - 1) + [k % p]
            t2 = p_mod(p_mul(p_scale(F_mod, s, p), dxk, p), M_v, p)
            val = p_sub(t1, t2, p)
        else:
            val = t1
        for i, c in enumerate(val):
            rows[i][k] = c
    if delta >= 1:
        for deg_idx in range((s + 1) * r - 2 * delta, (s + 1) * r - 1):
            row = [0] * ncols
            for k in range(ncols):
                idxF = deg_idx - k + 1
                if 0 <= idxF < len(F):
                    row[k] = ((deg_idx + 1 - (s + 1) * k) * F[idxF]) % p
            rows.append(row)
    _, bas = rref_nullspace(rows, ncols, p)
    if len(bas) != 1:
        return None
    W = p_trim(bas[0], p)
    return p_scale(W, p_inv(W[-1], p), p)


# ==============================================================================
# Suite A: Zero-Root Logarithmic-Bell Dual-Place Operator (256-Bit secp256k1)
# ==============================================================================

def build_log_bell_matrix(
    Pi_L: list[int], psi: list[int], val_exp: int, r: int, R: int, s: int, mu: int, B: int, p: int
) -> tuple[int, list[list[int]], int, int]:
    L = len(Pi_L) - 1
    d_psi = len(psi) - 1
    check(L + R == s * r, "degree mismatch in log-Bell builder")
    inv_s = p_inv(s, p)
    alpha = (L * inv_s) % p
    step_deg = d_psi - 1
    col_off = []
    deg_Aj = []
    ncols = 0
    for j in range(mu + 1):
        dj = B - j * step_deg
        check(dj >= 0, "negative A_j degree")
        deg_Aj.append(dj)
        col_off.append(ncols)
        ncols += dj + 1

    rows = []
    M_fin = p_pow(psi, val_exp, p)
    dM = len(M_fin) - 1
    Pi_mod = p_mod(Pi_L, M_fin, p)
    dPi_mod = p_mod(p_deriv(Pi_L, p), M_fin, p)
    Phi_1 = p_mod(p_scale(p_mul(dPi_mod, p_inv_mod(Pi_mod, M_fin, p), p), inv_s, p), M_fin, p)
    psi_Phi1 = p_mod(p_mul(psi, Phi_1, p), M_fin, p)
    Psi_list = [[1]]
    for _ in range(mu):
        prev = Psi_list[-1]
        t1 = p_mul(psi, p_deriv(prev, p), p)
        t2 = p_mul(psi_Phi1, prev, p)
        Psi_list.append(p_mod(p_add(t1, t2, p), M_fin, p))

    mat_fin = [[0] * ncols for _ in range(dM)]
    for j in range(mu + 1):
        cur = Psi_list[j]
        for k in range(deg_Aj[j] + 1):
            col = col_off[j] + k
            for ri, c in enumerate(cur):
                mat_fin[ri][col] = c
            if k < deg_Aj[j]:
                cur = p_mod([0] + cur, M_fin, p)
    rows.extend(mat_fin)

    delta = r - 2 * d_psi
    if delta > 0 and val_exp == 4:
        Nt = 2 * delta
        Pi_rev = p_rev(Pi_L, L, p)
        check(Pi_rev[0] == 1, "Pi_L not monic")
        y_inf = ser_pow_const1(Pi_rev[:Nt], inv_s, Nt, p)
        tilde_psi = (p_rev(psi, d_psi, p) + [0] * Nt)[:Nt]
        Theta_list = [y_inf]
        for j in range(mu):
            prev = Theta_list[-1]
            beta_j = (alpha + j * step_deg) % p
            euler_prev = [(((beta_j - k) % p) * prev[k]) % p for k in range(Nt)]
            Theta_list.append(ser_mul(tilde_psi, euler_prev, Nt, p))
        mat_inf = [[0] * ncols for _ in range(Nt)]
        for j in range(mu + 1):
            Tj = Theta_list[j]
            dj = deg_Aj[j]
            for k in range(dj + 1):
                col = col_off[j] + k
                sh = dj - k
                if sh < Nt:
                    for ri in range(sh, Nt):
                        mat_inf[ri][col] = Tj[ri - sh]
        rows.extend(mat_inf)

    rk, basis = rref_nullspace(rows, ncols, p)
    return rk, basis, len(rows), ncols


def extract_QR_bell(basis: list[list[int]], mu: int, B: int, d_psi: int, p: int) -> list[int]:
    step = d_psi - 1
    off_mu = sum((B - j * step + 1) for j in range(mu))
    d_mu = B - mu * step
    g: list[int] = []
    for vec in basis:
        Amu = p_trim(vec[off_mu : off_mu + d_mu + 1], p)
        if Amu:
            g = Amu if not g else p_gcd(g, Amu, p)
    return g


def verify_lattes_divpoly_torsion_gate() -> dict:
    """Independently certify that e7_lattes_v_and_M(m, q) matches the exact m-torsion locus
    of E_7: y^2 = x^3 + 7 (m = 3, 4, 5) so division-polynomial coefficient typos cannot slip in."""
    checked = {}
    for m, q in ((3, 31), (4, 19), (4, 59), (5, 29), (5, 59)):
        _, v_m, _ = e7_lattes_v_and_M(m, q)
        # Enumerate affine points on E_7(F_q) and verify v_m(x(P)) == 0 iff [m]P == O!
        tors_hits = 0
        for x in range(q):
            rhs = (pow(x, 3, q) + 7) % q
            if rhs == 0:
                P = (x, 0)
                is_m_tors = (ec_mul(m, P, q) is None)
                check((p_eval(v_m, x, q) == 0) == is_m_tors, f"v_{m} mismatch at 2-torsion x={x} mod {q}")
                if is_m_tors:
                    tors_hits += 1
            elif pow(rhs, (q - 1) // 2, q) == 1:
                y = next(yy for yy in range(1, q) if (yy * yy) % q == rhs)
                P = (x, y)
                is_m_tors = (ec_mul(m, P, q) is None)
                check((p_eval(v_m, x, q) == 0) == is_m_tors, f"v_{m} mismatch at x={x} mod {q}")
                if is_m_tors:
                    tors_hits += 1
        check(tors_hits >= 1, f"expected >=1 rational {m}-torsion abscissa on E_7(F_{q})")
        checked[f"m{m}_q{q}"] = tors_hits
    return checked


def audit_suite_a_log_bell() -> dict:
    divpoly_gate = verify_lattes_divpoly_torsion_gate()
    p = SECP_P
    rng = random.Random(280101)
    cases_out = []

    # Case 1: Irreducible quartic psi (d_psi=4), r=42, R=3, even s=6, mu=2, B=29 (84x81)
    while True:
        psi4 = [rng.randrange(1, p) for _ in range(4)] + [1]
        if p_is_irreducible(psi4, p):
            break
    v4 = p_pow(psi4, 2, p)
    u4 = [rng.randrange(p) for _ in range(42)] + [1]
    z_roots = [rng.randrange(1, p) for _ in range(3)]
    y_roots = [(p_eval(u4, zr, p) * p_inv(p_eval(v4, zr, p), p)) % p for zr in z_roots]
    y_roots += [rng.randrange(1, p) for _ in range(3)]
    Q_true = p_from_roots(z_roots, p)
    P_out = p_from_roots(y_roots, p)
    up, vp = [[1]], [[1]]
    for _ in range(6):
        up.append(p_mul(up[-1], u4, p))
        vp.append(p_mul(vp[-1], v4, p))
    F = []
    for j in range(7):
        F = p_add(F, p_scale(p_mul(up[j], vp[6 - j], p), P_out[j], p), p)
    Pi_L, rem = p_divmod(F, Q_true, p)
    check(not rem, "division remainder nonzero in Suite A case 1")
    rk, bas, nr, nc = build_log_bell_matrix(Pi_L, psi4, 4, 42, 3, 6, 2, 29, p)
    Q_rec = extract_QR_bell(bas, 2, 29, 4, p)
    check(Q_rec == Q_true, "irred quartic Q_R blind recovery failed")
    c_shift = (P_out[5] * p_inv(6, p)) % p
    W4_true = p_add(u4, p_scale(v4, c_shift, p), p)
    check(p_gcd(Q_true, W4_true, p) == [1], "Suite A case 1 coprimality gcd(Q_R, W) = 1 failed")
    W4_rec = wronskian_recover_W(p_mul(Q_rec, Pi_L, p), v4, 6, 42, p)
    check(W4_rec == W4_true, "irred quartic W blind recovery failed")
    Pi_rand = [rng.randrange(p) for _ in range(len(Pi_L) - 1)] + [1]
    rk_c, _, _, _ = build_log_bell_matrix(Pi_rand, psi4, 4, 42, 3, 6, 2, 29, p)
    check(rk_c == nc, "irred quartic random control not full rank")
    cases_out.append({"case": "irred_d4_r42_R3_s6", "matrix": f"{nr}x{nc}", "pos_rk": rk, "pos_nul": len(bas), "ctrl_rk": rk_c, "recovered": True})

    # Cases 2 & 3: Live 256-bit secp256k1 Lattes v_5 = psi_5^2 (d_psi=12, r=25) at R=3, s=6 & R=4, s=8 (72x69)
    psi5, v5, _ = e7_lattes_v_and_M(5, p)
    for R_lat, s_lat in ((3, 6), (4, 8)):
        # Cubic-gap tier: F = W^s + psi_5^6 * G divisible by Q_R
        # Plant via W = u + shift*v_5 and P(Y) = Y^s + c_{s-3} Y^{s-3} + ...
        W_true = [rng.randrange(p) for _ in range(25)] + [1]
        z_r = [rng.randrange(1, p) for _ in range(R_lat)]
        Q_lat = p_from_roots(z_r, p)
        check(p_gcd(Q_lat, W_true, p) == [1], f"Lattes m=5 R={R_lat} coprimality gcd(Q_R, W) = 1 failed")
        # Choose random G_rem of degree <= s*25 - 6*12, adjust low coeffs so psi5^6 * G == -W^s mod Q_lat
        Ws = p_pow(W_true, s_lat, p)
        psi5_6 = p_pow(psi5, 6, p)
        neg_Ws_modQ = p_scale(p_mod(Ws, Q_lat, p), p - 1, p)
        G0 = p_mod(p_mul(neg_Ws_modQ, p_inv_mod(psi5_6, Q_lat, p), p), Q_lat, p)
        G_hi = [rng.randrange(p) for _ in range(max(1, s_lat * 25 - 75 - R_lat))]
        G_poly = p_add(G0, p_mul(Q_lat, G_hi, p), p)
        F_lat = p_add(Ws, p_mul(psi5_6, G_poly, p), p)
        Pi_lat, rem2 = p_divmod(F_lat, Q_lat, p)
        check(not rem2 and len(Pi_lat) - 1 == s_lat * 25 - R_lat, "Lattes cubic-gap plant failed")
        rk_l, bas_l, nr_l, nc_l = build_log_bell_matrix(Pi_lat, psi5, 6, 25, R_lat, s_lat, 2, 33, p)
        Q_rec_l = extract_QR_bell(bas_l, 2, 33, 12, p)
        check(Q_rec_l == Q_lat, f"Lattes m=5 R={R_lat} Q_R recovery failed")
        W_rec_l = wronskian_recover_W(p_mul(Q_rec_l, Pi_lat, p), v5, s_lat, 25, p)
        check(W_rec_l == W_true, f"Lattes m=5 R={R_lat} W recovery failed")
        Pi_rand_l = [rng.randrange(p) for _ in range(len(Pi_lat) - 1)] + [1]
        rk_cl, _, _, _ = build_log_bell_matrix(Pi_rand_l, psi5, 6, 25, R_lat, s_lat, 2, 33, p)
        check(rk_cl == nc_l, f"Lattes m=5 R={R_lat} random control not full rank")
        cases_out.append({
            "case": f"secp_lattes_m5_R{R_lat}_s{s_lat}",
            "matrix": f"{nr_l}x{nc_l}", "pos_rk": rk_l, "pos_nul": len(bas_l), "ctrl_rk": rk_cl, "recovered": True,
        })

    # Regression check NC-0 (F_13 non-coprime counterexample to Thm 2.2(iii) without gcd(Q_R, W) = 1):
    p13 = 13
    psi13 = [0, 2, 0, 0, 1]
    v13 = p_pow(psi13, 2, p13)
    t13 = [(-7) % p13, 1]
    h13 = [3, 0, 0, 0, 0, 0, 0, 1]
    W13 = p_mul(p_pow(t13, 2, p13), h13, p13)
    H13 = p_add(p_pow(W13, 6, p13), p_pow(v13, 6, p13), p13)
    Q13 = p_mul(p_mul(t13, h13, p13), H13, p13)
    A2_13 = p_mul(h13, H13, p13)
    check(p_mul(Q13, t13, p13) == p_add(p_pow(W13, 7, p13), p_mul(W13, p_pow(v13, 6, p13), p13), p13), "NC-0 identity failed")
    check(p_gcd(Q13, p_deriv(Q13, p13), p13) == [1], "NC-0 Q not squarefree")
    check(p_gcd(p_mul(p_mul(Q13, W13, p13), t13, p13), psi13, p13) == [1], "NC-0 psi coprimality failed")
    check(len(p_gcd(Q13, W13, p13)) > 1 and p_eval(Q13, 7, p13) == 0 and p_eval(A2_13, 7, p13) == 9, "NC-0 non-divisibility failed")
    inv7_13 = p_inv(7, p13)
    P1_13 = p_mul(psi13, p_sub(p_mul(p_deriv(W13, p13), Q13, p13), p_scale(p_mul(W13, p_deriv(Q13, p13), p13), inv7_13, p13), p13), p13)
    P2_13 = p_mul(psi13, p_sub(p_mul(p_deriv(P1_13, p13), Q13, p13), p_scale(p_mul(P1_13, p_deriv(Q13, p13), p13), (1 + inv7_13) % p13, p13), p13), p13)
    R1_13, r1_13 = p_divmod(P1_13, p_mul(p_pow(t13, 3, p13), h13, p13), p13)
    R2_13, r2_13 = p_divmod(P2_13, p_mul(p_pow(t13, 4, p13), h13, p13), p13)
    check(r1_13 == [] and r2_13 == [], "NC-0 t^3 h | P1 and t^4 h | P2 failed")
    # Extended gcd in F_13[X]: solve R1_13 * A1_13 + A2_13 * A0_13 == -R2_13 with deg A_j <= 67 - 3j
    def _p_egcd(a: list[int], b: list[int], modp: int) -> tuple[list[int], list[int], list[int]]:
        if not b:
            inv_lc = p_inv(a[-1], modp)
            return p_scale(a, inv_lc, modp), [inv_lc], []
        qq, rr = p_divmod(a, b, modp)
        gg, xx, yy = _p_egcd(b, rr, modp)
        return gg, yy, p_sub(xx, p_mul(qq, yy, modp), modp)
    g13, x13, _ = _p_egcd(R1_13, A2_13, p13)
    check(g13 == [1], "NC-0 gcd(R1, hH) != 1")
    _, A1_13 = p_divmod(p_scale(p_mul(x13, R2_13, p13), p13 - 1, p13), A2_13, p13)
    A0_13, r0_13 = p_divmod(p_scale(p_add(p_mul(R1_13, A1_13, p13), R2_13, p13), p13 - 1, p13), A2_13, p13)
    check(r0_13 == [], "NC-0 A0 exact division failed")
    cleared_13 = p_add(
        p_add(p_mul(p_mul(p_pow(Q13, 2, p13), A0_13, p13), W13, p13), p_mul(p_mul(Q13, A1_13, p13), P1_13, p13), p13),
        p_mul(A2_13, P2_13, p13),
        p13,
    )
    check(cleared_13 == [] and len(A0_13) - 1 == 67 and len(A1_13) - 1 <= 64 and len(A2_13) - 1 == 61, "NC-0 exact cleared annihilator failed")

    return {"pass": True, "divpoly_torsion_gate": divpoly_gate, "nc0_f13_noncoprime_example": True, "cases": cases_out}


# ==============================================================================
# Suite B: Zero-Root Block-Toeplitz & Bilinear-Macaulay Pencil (Generic Lattes)
# ==============================================================================

def build_wronskian_Xa_Pi(
    Pi_L: list[int], a: int, R: int, M_v: list[int], s: int, r: int, p: int, include_inf: bool = True
) -> list[list[int]]:
    L = len(Pi_L) - 1
    check(L + R == s * r, "degree mismatch in Wronskian pencil")
    dM = len(M_v) - 1
    ncols = r + 1
    Pi_mod = p_mod(Pi_L, M_v, p)
    dPi_mod = p_mod(p_deriv(Pi_L, p), M_v, p)
    xa = [0] * a + [1]
    xa_Pi = p_mod(p_mul(xa, Pi_mod, p), M_v, p)
    if a == 0:
        d_xa_Pi = dPi_mod
    else:
        xam1 = [0] * (a - 1) + [a % p]
        d_xa_Pi = p_mod(p_add(p_mul(xam1, Pi_mod, p), p_mul(xa, dPi_mod, p), p), M_v, p)
    rows = [[0] * ncols for _ in range(dM + (1 if include_inf else 0))]
    cur_d = d_xa_Pi
    cur_p = xa_Pi
    for k in range(ncols):
        val = cur_d if k == 0 else p_sub(cur_d, p_scale(cur_p, (s * k) % p, p), p)
        for i, c in enumerate(val):
            rows[i][k] = c
        if k + 1 < ncols:
            cur_d = p_mod([0] + cur_d, M_v, p)
            if k >= 1:
                cur_p = p_mod([0] + cur_p, M_v, p)
    if include_inf:
        deg_idx = (s + 1) * r - 2
        for k in range(ncols):
            idx_Pi = deg_idx - k + 1 - a
            if 0 <= idx_Pi < len(Pi_L):
                rows[dM][k] = ((deg_idx + 1 - (s + 1) * k) * Pi_L[idx_Pi]) % p
    return rows


def enum_monomials(num_vars: int, max_deg: int) -> list[tuple[int, ...]]:
    res: list[tuple[int, ...]] = []
    def rec(idx: int, rem: int, cur: list[int]) -> None:
        if idx == num_vars:
            res.append(tuple(cur))
            return
        for e in range(rem + 1):
            cur.append(e)
            rec(idx + 1, rem - e, cur)
            cur.pop()
    rec(0, max_deg, [])
    return res


def solve_macaulay_pencil(
    Pi_L: list[int], R: int, d: int, M_v: list[int], s: int, r: int, p: int, include_inf: bool = True
) -> tuple[int, int, int, int, int, list[int] | None]:
    """Build and solve the Bilinear-Macaulay pencil T_d over F_p.
    Returns (rk, nul, tot_rows, tot_cols, top_band_rk, Q_rec).
    For R = 1, Q_rec is extracted from the 1D right kernel directly.
    For R = 2, the universal differential syzygy M_2(u) - 2 M_1(X u) + M_0(X^2 u) == 0
    generates a (r - 2d - 1)-dimensional kernel supported strictly below degree r on
    (w_{(0,0)}, w_{(1,0)}, w_{(0,1)}); projecting ker(T_d) onto the syzygy-free top band
    j in [r - 2d + 3, r] yields rank 0 on random Pi_L (unconditional F_p-bar exclusion)
    and rank 1 on planted split or irreducible Q_2(X), recovering Q_2(X) blindly."""
    Ms = [build_wronskian_Xa_Pi(Pi_L, a, R, M_v, s, r, p, include_inf=include_inf) for a in range(R + 1)]
    N_rows = len(Ms[0])
    N_cols = r + 1
    row_mons = enum_monomials(R, d)
    col_mons = enum_monomials(R, d + 1)
    col_idx = {m: i for i, m in enumerate(col_mons)}
    tot_rows = len(row_mons) * N_rows
    tot_cols = len(col_mons) * N_cols
    mat = [[0] * tot_cols for _ in range(tot_rows)]
    for b_idx, beta in enumerate(row_mons):
        r_base = b_idx * N_rows
        c_base_R = col_idx[beta] * N_cols
        MR = Ms[R]
        for i in range(N_rows):
            dst = mat[r_base + i]
            src = MR[i]
            for k in range(N_cols):
                if src[k]:
                    dst[c_base_R + k] = src[k]
        for a in range(R):
            alpha = list(beta)
            alpha[a] += 1
            c_base_a = col_idx[tuple(alpha)] * N_cols
            Ma = Ms[a]
            for i in range(N_rows):
                dst = mat[r_base + i]
                src = Ma[i]
                for k in range(N_cols):
                    if src[k]:
                        dst[c_base_a + k] = (dst[c_base_a + k] + src[k]) % p
    rk, bas = rref_nullspace(mat, tot_cols, p)
    Q_rec = None
    top_band_rk = len(bas)
    if R == 1:
        if len(bas) == 1:
            vec = bas[0]
            off0 = col_idx[(0,)] * N_cols
            w_vec = vec[off0 : off0 + N_cols]
            piv_j = next((j for j in range(N_cols - 1, -1, -1) if w_vec[j] != 0), -1)
            if piv_j != -1:
                inv_wj = p_inv(w_vec[piv_j], p)
                off1 = col_idx[(1,)] * N_cols
                q0_w = vec[off1 : off1 + N_cols]
                q0 = (q0_w[piv_j] * inv_wj) % p
                if all((q0 * w_vec[j]) % p == q0_w[j] for j in range(N_cols)):
                    Q_rec = [q0, 1]
    elif R == 2:
        # Syzygy-free top degree band for (w_{(0,0)}, w_{(1,0)}, w_{(0,1)}): j in [j_lo, r]
        j_lo = max(0, r - 2 * d + 3)
        top_blocks = ((0, 0), (1, 0), (0, 1))
        top_cols = [col_idx[e] * N_cols + j for e in top_blocks for j in range(j_lo, N_cols)]
        sub = [[vec[c] for c in top_cols] for vec in bas]
        top_band_rk = fp_matrix_rank(sub, p) if sub else 0
        if top_band_rk == 1:
            off0 = col_idx[(0, 0)] * N_cols
            off_q0 = col_idx[(1, 0)] * N_cols
            off_q1 = col_idx[(0, 1)] * N_cols
            cand = next((vec for vec in bas if vec[off0 + r] != 0), None)
            if cand is not None:
                inv_wr = p_inv(cand[off0 + r], p)
                q0 = (cand[off_q0 + r] * inv_wr) % p
                q1 = (cand[off_q1 + r] * inv_wr) % p
                # Verify proportionality across the entire syzygy-free top band!
                ok = True
                for j in range(j_lo, N_cols):
                    wj = cand[off0 + j]
                    if (q0 * wj) % p != cand[off_q0 + j] or (q1 * wj) % p != cand[off_q1 + j]:
                        ok = False
                        break
                if ok:
                    Q_rec = [q0, q1, 1]
    return rk, len(bas), tot_rows, tot_cols, top_band_rk, Q_rec


def plant_generic_lattes(m_lat: int, R: int, s: int, irred_Q: bool, p: int, rng: random.Random):
    r = m_lat * m_lat
    _, v_m, M_m = e7_lattes_v_and_M(m_lat, p)
    while True:
        u = [rng.randrange(p) for _ in range(r)] + [1]
        if p_gcd(u, v_m, p) == [1]:
            break
    if irred_Q:
        check(R == 2, "irred_Q planting expects R=2")
        while True:
            Q_R = [rng.randrange(1, p), rng.randrange(1, p), 1]
            if p_is_irreducible(Q_R, p) and p_gcd(Q_R, v_m, p) == [1]:
                break
        y_bar = (p_mod(p_mul(u, p_inv_mod(v_m, Q_R, p), p), Q_R, p) + [0, 0])[:2]
        check(y_bar[1] != 0, "y_bar constant mod Q_2")
        y2 = (p_mod(p_mul(y_bar, y_bar, p), Q_R, p) + [0, 0])[:2]
        t1 = (y2[1] * p_inv(y_bar[1], p)) % p
        t0 = (y2[0] - t1 * y_bar[0]) % p
        M_y = [(-t0) % p, (-t1) % p, 1]
        P_rem = [rng.randrange(1, p) for _ in range(s - 2)] + [1]
        P_out = p_mul(M_y, P_rem, p)
    else:
        z_r, y_r = [], []
        while len(z_r) < R:
            zr = rng.randrange(1, p)
            if zr in z_r:
                continue
            vz = p_eval(v_m, zr, p)
            if vz == 0:
                continue
            yr = (p_eval(u, zr, p) * p_inv(vz, p)) % p
            if yr in y_r:
                continue
            z_r.append(zr)
            y_r.append(yr)
        while len(y_r) < s:
            y_r.append(rng.randrange(1, p))
        Q_R = p_from_roots(z_r, p)
        P_out = p_from_roots(y_r, p)
    shift = (P_out[s - 1] * p_inv(s, p)) % p
    gamma2 = (P_out[s - 2] - (s * (s - 1) // 2) * shift * shift) % p
    check(gamma2 != 0, "expected generic c_{s-2} != 0")
    up, vp = [[1]], [[1]]
    for _ in range(s):
        up.append(p_mul(up[-1], u, p))
        vp.append(p_mul(vp[-1], v_m, p))
    F = []
    for j in range(s + 1):
        F = p_add(F, p_scale(p_mul(up[j], vp[s - j], p), P_out[j], p), p)
    Pi_L, rem = p_divmod(F, Q_R, p)
    check(not rem and len(Pi_L) - 1 == s * r - R, "generic Lattes plant failed")
    W_true = p_add(u, p_scale(v_m, shift, p), p)
    W_true = p_scale(W_true, p_inv(W_true[-1], p), p)
    return Pi_L, Q_R, W_true, v_m, M_m


def audit_suite_b_macaulay_pencil() -> dict:
    p = SECP_P
    rng = random.Random(280202)
    out = []

    # 1. m=3, R=1, s=6 exact 13x10 determinantal-GCD over 256-bit secp256k1
    Pi3, Q3, W3, v3, M3 = plant_generic_lattes(3, 1, 6, False, p, rng)
    def det_gcd_R1(Pi_in: list[int]) -> tuple[list[int], list[int] | None]:
        M0 = build_wronskian_Xa_Pi(Pi_in, 0, 1, M3, 6, 9, p)
        M1 = build_wronskian_Xa_Pi(Pi_in, 1, 1, M3, 6, 9, p)
        nr, nc = len(M0), 10
        def rand_det() -> list[int]:
            P_mat = [[rng.randrange(1, p) for _ in range(nr)] for _ in range(nc)]
            def prj(M):
                O = [[0] * nc for _ in range(nc)]
                for i in range(nc):
                    for k in range(nr):
                        pik = P_mat[i][k]
                        mk = M[k]
                        for j in range(nc):
                            if mk[j]:
                                O[i][j] = (O[i][j] + pik * mk[j]) % p
                return O
            A0, A1 = prj(M0), prj(M1)
            xs = list(range(nc + 1))
            ys = [det_mod_p([[(A1[i][j] + lam * A0[i][j]) % p for j in range(nc)] for i in range(nc)], p) for lam in xs]
            full = p_from_roots(xs, p)
            poly: list[int] = []
            for i in range(len(xs)):
                if ys[i] == 0:
                    continue
                q_p, _ = p_divmod(full, [(-xs[i]) % p, 1], p)
                den = 1
                for j in range(len(xs)):
                    if j != i:
                        den = (den * (xs[i] - xs[j])) % p
                poly = p_add(poly, p_scale(q_p, (ys[i] * p_inv(den, p)) % p, p), p)
            return poly
        g = p_gcd(rand_det(), rand_det(), p)
        if len(g) == 2:
            return g, [(-g[0] * p_inv(g[1], p)) % p, 1]
        return g, None

    g_pos, Q3_rec = det_gcd_R1(Pi3)
    check(Q3_rec == Q3 and wronskian_recover_W(p_mul(Q3_rec, Pi3, p), v3, 6, 9, p) == W3, "m=3 det-GCD recovery failed")
    g_ctrl, _ = det_gcd_R1([rng.randrange(p) for _ in range(53)] + [1])
    check(g_ctrl == [1], "m=3 det-GCD random control failed")
    out.append({"case": "secp_generic_m3_R1_s6_detgcd", "matrix": "13x10", "recovered": True, "ctrl_gcd_1": True})

    # 2. Block-Toeplitz (m=4, m=5 R=1) + Syzygy-Graded Bilinear-Macaulay (m=5 R=2 SPLIT & IRRED Q_2)
    # Run R=1 AND R=2 (d=4, 555x546) directly on live 256-bit secp256k1, plus exact R=2 d=5 (777x728) on p61
    # confirming dim ker(T_5) == dim S_{25,5} == 14 on RANDOM vs 15 on IRRED Q_2 (zero non-syzygy nullity!).
    p61 = (1 << 61) - 1
    for name, m_lat, R, s, d, irred_Q, p_use in (
        ("secp_generic_m4_R1_s5_d3", 4, 1, 5, 3, False, p),
        ("secp_generic_m5_R1_s6_d2", 5, 1, 6, 2, False, p),
        ("secp_generic_m5_R2_s6_d4_SPLIT", 5, 2, 6, 4, False, p),
        ("secp_generic_m5_R2_s6_d4_IRRED", 5, 2, 6, 4, True, p),
        ("p61_generic_m5_R2_s6_d5_IRRED_EXACT_SYZ", 5, 2, 6, 5, True, p61),
    ):
        r = m_lat * m_lat
        Pi_L, Q_R, W_true, v_m, M_m = plant_generic_lattes(m_lat, R, s, irred_Q, p_use, rng)
        rk, nul, nr, nc, top_rk, Q_rec = solve_macaulay_pencil(Pi_L, R, d, M_m, s, r, p_use)
        check(top_rk == 1 and Q_rec == Q_R, f"{name} Q_R recovery failed (nul={nul}, top_rk={top_rk})")
        W_rec = wronskian_recover_W(p_mul(Q_rec, Pi_L, p_use), v_m, s, r, p_use)
        check(W_rec == W_true, f"{name} W recovery failed")
        Pi_rand = [rng.randrange(p_use) for _ in range(s * r - R)] + [1]
        rk_r, nul_r, _, _, top_rk_r, Q_rand = solve_macaulay_pencil(Pi_rand, R, d, M_m, s, r, p_use)
        check(top_rk_r == 0 and Q_rand is None, f"{name} random control failed (nul_r={nul_r}, top_rk_r={top_rk_r})")
        if R == 1:
            check(rk_r == nc and nul_r == 0, f"{name} R=1 random full-rank check failed")
        if R == 2 and d == 5:
            check(nul_r == r - 2 * d - 1 and nul == nul_r + 1, f"{name} exact syzygy dimension law failed")
        out.append({
            "case": name, "matrix": f"{nr}x{nc}", "irred_Q": irred_Q,
            "pos_rk": rk, "pos_nul": nul, "pos_top_band_rk": top_rk,
            "ctrl_rk": rk_r, "ctrl_nul": nul_r, "ctrl_top_band_rk": top_rk_r,
            "recovered": True,
        })

    # Direct verification of the universal differential syzygy M_2(u) - 2 M_1(X u) + M_0(X^2 u) == 0 on live secp256k1!
    _, _, M5_secp = e7_lattes_v_and_M(5, p)
    Pi_syz = [rng.randrange(p) for _ in range(6 * 25 - 2)] + [1]
    M_syz = [build_wronskian_Xa_Pi(Pi_syz, a, 2, M5_secp, 6, 25, p, include_inf=True) for a in range(3)]
    for k_syz in range(24):
        for row_i in range(len(M_syz[0])):
            val = (M_syz[2][row_i][k_syz] - 2 * M_syz[1][row_i][k_syz + 1] + M_syz[0][row_i][k_syz + 2]) % p
            check(val == 0, f"universal syzygy residual nonzero at k={k_syz}, row={row_i}")

    # NC-1: Dropping infinity row on m=4, R=1, d=3 drops 88x85 -> 84x85 (underdetermined!)
    Pi4, _, _, _, M4 = plant_generic_lattes(4, 1, 5, False, p, rng)
    _, nul_noinf, nr_noinf, nc_noinf, _, _ = solve_macaulay_pencil(Pi4, 1, 3, M4, 5, 16, p, include_inf=False)
    check(nr_noinf == 84 and nc_noinf == 85 and nul_noinf >= 1, "NC-1 dropped infinity row check failed")

    return {
        "pass": True,
        "cases": out,
        "universal_syzygy_verified_secp256k1_k0_to_23": True,
        "nc1_dropped_inf_row_underdetermined": f"{nr_noinf}x{nc_noinf}, nul={nul_noinf}",
    }


# ==============================================================================
# Suite C: Char-q Hasse-Cartier, AMM Forces, Pure-x Hirota-Toda, V-Phase Curve
# ==============================================================================

def enumerate_e7(q: int) -> tuple[int, int, tuple[int, int]]:
    pts = []
    for x in range(q):
        rhs = (pow(x, 3, q) + 7) % q
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (q - 1) // 2, q) == 1:
            # Find sqrt via brute force (q <= 600)
            y = next(yy for yy in range(1, q) if (yy * yy) % q == rhs)
            pts.append((x, y))
            pts.append((x, q - y))
    n = len(pts) + 1
    t_q = q + 1 - n
    # Select a point of maximal order (equals n whenever E_7(F_q) is cyclic)
    gen = pts[0]
    best_ord = 0
    for P in pts:
        cur = P
        ord_p = 1
        while cur is not None and ord_p <= n:
            cur = ec_add(cur, P, q)
            ord_p += 1
        if ord_p > best_ord:
            best_ord = ord_p
            gen = P
        if ord_p == n:
            break
    return n, t_q, gen


def hasse_coeff_e7(q: int) -> int:
    if q % 3 == 2:
        return 0
    m = (q - 1) // 6
    num = den = 1
    for i in range(1, m + 1):
        num = (num * (2 * m + i)) % q
        den = (den * i) % q
    return (num * p_inv(den, q) * pow(7 % q, m, q)) % q


def compute_Dq_of_x(q: int) -> tuple[bool, int]:
    cur = [0, 1]  # x
    is_odd = False
    for _ in range(q):
        if not is_odd:
            cur = p_scale(p_deriv(cur, q), 2, q)
            is_odd = True
        else:
            df1 = p_deriv(cur, q)
            t1 = [0, 0] + [(3 * c) % q for c in cur]
            t2 = [0] * (len(df1) + 3)
            for i, c in enumerate(df1):
                t2[i] = (t2[i] + 14 * c) % q
                t2[i + 3] = (t2[i + 3] + 2 * c) % q
            cur = p_add(t1, t2, q)
            is_odd = False
    check(is_odd, "parity mismatch in D^q(x)")
    const_only = (len(cur) <= 1)
    c0 = cur[0] if cur else 0
    return const_only, (c0 * p_inv(2, q)) % q


def compute_W_and_D2W_plus_6W2(Pi: list[int], q: int) -> tuple[list[int], list[int]]:
    """Return (W_num, E_num) where W = W_num / Pi^2 and D^2 W + 6 W^2 = E_num / Pi^2 (exact 4th-order pole drop!).
    Using D(x) = 2y, D(y) = 3x^2, f(x) = x^3 + 7:
      D(Pi)/Pi = 2y * (Pi'/Pi),
      W := -D^2(log Pi) = -D(2y Pi'/Pi) = -(6x^2 Pi'/Pi + 4(x^3+7)(Pi'' Pi - (Pi')^2)/Pi^2).
    Check: W has leading pole +1/eps^2 or -1/eps^2? At x = a + 2y_a eps + 3a^2 eps^2,
      log(x - a) = log(2y_a eps) + ..., D(log(x-a)) = eps^{-1} + ..., D^2(log(x-a)) = -eps^{-2} + ...
      So W := -D^2(log Pi) = +eps^{-2} + ... => D^2(W) = +6 eps^{-4} => D^2 W - 6 W^2 cancels, OR
      with W := +D^2(log Pi) = -eps^{-2} + ..., D^2 W + 6 W^2 cancels identically!
    Let's verify exact divisibility by Pi^2 for W := +D^2(log Pi) = (6x^2 Pi' Pi + 4(x^3+7)(Pi'' Pi - (Pi')^2)) / Pi^2!"""
    f_poly = [7 % q, 0, 0, 1]
    x2_6 = [0, 0, 6 % q]
    d1 = p_deriv(Pi, q)
    d2 = p_deriv(d1, q)
    Pi2 = p_mul(Pi, Pi, q)
    # W_num = 6 x^2 Pi' Pi + 4(x^3+7)(Pi'' Pi - (Pi')^2)
    W_num = p_add(
        p_mul(x2_6, p_mul(d1, Pi, q), q),
        p_scale(p_mul(f_poly, p_sub(p_mul(d2, Pi, q), p_mul(d1, d1, q), q), q), 4, q),
        q,
    )
    # Compute D^2(W) = D^2(W_num / Pi^2) using D^2(g) = 6 x^2 g' + 4 (x^3+7) g'' for rational g = N / D_p:
    # g' = (N' D_p - N D_p') / D_p^2,  g'' = ((N'' D_p - N D_p'') D_p - 2 (N' D_p - N D_p') D_p') / D_p^3
    N = W_num
    Dp = Pi2
    N1 = p_deriv(N, q)
    N2 = p_deriv(N1, q)
    D1 = p_deriv(Dp, q)
    D2 = p_deriv(D1, q)
    num_g1 = p_sub(p_mul(N1, Dp, q), p_mul(N, D1, q), q)
    num_g2 = p_sub(
        p_mul(p_sub(p_mul(N2, Dp, q), p_mul(N, D2, q), q), Dp, q),
        p_scale(p_mul(num_g1, D1, q), 2, q),
        q,
    )
    # D^2(W) = (6 x^2 * num_g1 * Dp + 4(x^3+7) * num_g2) / Dp^3
    # 6 W^2 = 6 N^2 * Dp / Dp^3 (since W = N / Dp => W^2 = N^2 / Dp^2 = N^2 * Dp / Dp^3!)
    D2W_num = p_add(
        p_mul(x2_6, p_mul(num_g1, Dp, q), q),
        p_scale(p_mul(f_poly, num_g2, q), 4, q),
        q,
    )
    tot_num = p_add(D2W_num, p_scale(p_mul(p_mul(N, N, q), Dp, q), 6, q), q)
    # Exact 4th-order pole cancellation: Dp^2 = Pi^4 MUST divide tot_num!
    Pi4 = p_mul(Pi2, Pi2, q)
    E_num, rem = p_divmod(tot_num, Pi4, q)
    check(not rem, "4th-order Painleve pole cancellation failed (Pi^4 did not divide D^2 W + 6 W^2 numerator)")
    return W_num, E_num


def verify_kdv_novikov_pole_drop(Pi: list[int], q: int) -> bool:
    """Verify exact 6th-order KdV-Novikov pole drop on D^4 W + 30 W D^2 W + 60 W^3:
    cleared numerator over Pi^6 is exactly divisible by Pi^4 (leaving denominator Pi^2)."""
    f_poly = [7 % q, 0, 0, 1]
    x2_6 = [0, 0, 6 % q]

    def apply_D2_rat(N: list[int], Dp: list[int]) -> tuple[list[int], list[int]]:
        N1 = p_deriv(N, q)
        N2 = p_deriv(N1, q)
        D1 = p_deriv(Dp, q)
        D2 = p_deriv(D1, q)
        num_g1 = p_sub(p_mul(N1, Dp, q), p_mul(N, D1, q), q)
        num_g2 = p_sub(
            p_mul(p_sub(p_mul(N2, Dp, q), p_mul(N, D2, q), q), Dp, q),
            p_scale(p_mul(num_g1, D1, q), 2, q),
            q,
        )
        num_out = p_add(
            p_mul(x2_6, p_mul(num_g1, Dp, q), q),
            p_scale(p_mul(f_poly, num_g2, q), 4, q),
            q,
        )
        return num_out, p_mul(Dp, p_mul(Dp, Dp, q), q)

    W_num, E_num = compute_W_and_D2W_plus_6W2(Pi, q)
    Pi2 = p_mul(Pi, Pi, q)
    Pi4 = p_mul(Pi2, Pi2, q)
    # D^2 W = E_num / Pi^2 - 6 W_num^2 / Pi^4 = (E_num * Pi^2 - 6 W_num^2) / Pi^4
    D2W_num = p_sub(p_mul(E_num, Pi2, q), p_scale(p_mul(W_num, W_num, q), 6, q), q)
    # Compute D^4 W = D^2(D^2 W) = D^2(D2W_num / Pi^4) -> denominator Pi^12, then reduce by Pi^6!
    D4W_num_raw, _ = apply_D2_rat(D2W_num, Pi4)
    Pi6 = p_mul(Pi4, Pi2, q)
    D4W_num6, rem6 = p_divmod(D4W_num_raw, Pi6, q)
    check(not rem6, "D^4 W denominator did not reduce to Pi^6")
    # Now over common denominator Pi^6:
    #   D^4 W            = D4W_num6 / Pi^6
    #   30 W D^2 W       = 30 * W_num * D2W_num / Pi^6
    #   60 W^3           = 60 * W_num^3 / Pi^6
    term2 = p_scale(p_mul(W_num, D2W_num, q), 30, q)
    term3 = p_scale(p_mul(W_num, p_mul(W_num, W_num, q), q), 60, q)
    kdv_num = p_add(p_add(D4W_num6, term2, q), term3, q)
    _, rem_kdv = p_divmod(kdv_num, Pi4, q)
    check(not rem_kdv, "6th-order KdV-Novikov pole cancellation failed (Pi^4 did not divide numerator)")
    return True


def eval_NP1_dmin(Pi: list[int], q: int) -> int:
    """Find minimal d >= 0 such that there exist A_3, A_1, A_0 (deg <= d, d+1, d+2) with
    A_3 (D^2 W + 6 W^2) + A_1 W + A_0 == 0, i.e., A_3 E_num + A_1 W_num + A_0 Pi^2 == 0."""
    W_num, E_num = compute_W_and_D2W_plus_6W2(Pi, q)
    Pi2 = p_mul(Pi, Pi, q)
    max_d = len(Pi) + 2
    for d in range(max_d):
        deg_max = max(len(E_num) - 1 + d, len(W_num) - 1 + d + 1, len(Pi2) - 1 + d + 2)
        ncols = (d + 1) + (d + 2) + (d + 3)
        mat = [[0] * ncols for _ in range(deg_max + 1)]
        col = 0
        for poly, deg_c in ((E_num, d), (W_num, d + 1), (Pi2, d + 2)):
            for k in range(deg_c + 1):
                for i, c in enumerate(poly):
                    if c:
                        mat[i + k][col] = c
                col += 1
        rk = fp_matrix_rank(mat, q)
        if rk < ncols:
            return d
    return max_d


def audit_suite_c_cartier_amm_hirota_phase() -> dict:
    # 1. Char-q Hasse-Cartier D^q == H_q D across 8 primes (ordinary, anomalous q=n=547, supersingular)
    cartier_rows = []
    for q in (103, 163, 199, 349, 547, 107, 197, 347):
        n, t_q, _ = enumerate_e7(q)
        const_only, H_q = compute_Dq_of_x(q)
        hb = hasse_coeff_e7(q)
        check(const_only and H_q == (t_q % q) and H_q == hb, f"Hasse-Cartier failed at q={q}: {H_q}, {t_q % q}, {hb}")
        cartier_rows.append({"q": q, "n": n, "t_q": t_q, "H_q": H_q})

    # 2. Exact AMM interior forces on E_7(F_349) (n=313) & torsion equilibrium Psi_7 on E_7(F_31) (n=21)
    n349, t349, G349 = enumerate_e7(349)
    # Build points [k]G349
    pts349 = [ec_mul(k, G349, 349) for k in range(1, 60)]
    # Verify exact 6th-order KdV-Novikov pole drop (Pi^6 -> Pi^2) on E_7(F_349) for L = 4 and L = 8
    for L_kdv in (4, 8):
        Pi_kdv = p_from_roots([pts349[i][0] for i in range(L_kdv)], 349)
        verify_kdv_novikov_pole_drop(Pi_kdv, 349)
    for L_amm in (8, 16):
        # Exact AMM force beta_j at pole a_j = j*G for Pi_L = prod_{m=1}^L (x - x(mG)):
        # By Weierstrass zeta addition, beta_j = sum_{r=L-j+1}^{L+j} 2 y(r G) mod q!
        # Verify directly from the logarithmic derivative / W_F expansion at x(jG):
        # For V_F(u) = (2L+1)wp(u) - W_F(u), residue of (D^2 W + 6 W^2) / (x - x_j)^2?
        # Even more directly: the AMM force at root a_j is sum_{k != j, k in {-L..-1, 1..L}} wp'(a_j - a_k),
        # where wp'(u) = 2 y(u) (since D(x) = 2y)! Because {-L..-1, 1..L} \ {j} shifts by a_j into
        # {j - k : k in [-L, L]\{0, j}} = {j - L .. j + L} \ {0, j}; odd symmetry cancels [- (L-j) .. L-j],
        # leaving EXACTLY sum_{r=L-j+1}^{L+j} 2 y(r G)!! Verify this cancellation directly on E_7(F_349)!
        betas = []
        for j in range(1, L_amm + 1):
            Aj = pts349[j - 1]
            # Direct sum of wp'(a_j - a_k) = 2 y(a_j - a_k) over all 2L other poles {0, +-1..+-L} \ {+j}
            # (k = 0 is the origin pole O of weight 2 in V = (2L+1)wp - W, contributing wp'(a_j - O) = 2 y(j G))
            direct = (2 * Aj[1]) % 349
            for k in range(-L_amm, L_amm + 1):
                if k == 0 or k == j:
                    continue
                Ak = pts349[k - 1] if k > 0 else ec_neg(pts349[-k - 1], 349)
                diff = ec_add(Aj, ec_neg(Ak, 349), 349)
                check(diff is not None, "unexpected pole collision")
                direct = (direct + 2 * diff[1]) % 349
            closed = 0
            for r_idx in range(L_amm - j + 1, L_amm + j + 1):
                closed = (closed + 2 * pts349[r_idx - 1][1]) % 349
            check(direct == closed and direct != 0, f"AMM force mismatch at L={L_amm}, j={j}")
            betas.append(direct)
        for j in range(1, L_amm):
            step_diff = (betas[j] - betas[j - 1]) % 349
            expected_2term = (2 * pts349[L_amm - j - 1][1] + 2 * pts349[L_amm + j][1]) % 349
            check(step_diff == expected_2term, f"AMM 2-term step mismatch at L={L_amm}, j={j}")

    # Torsion equilibrium control: E_7(F_31) has n = 21 = 3 * 7 (ordinary split 7-torsion subgroup!)
    n31, _, G31 = enumerate_e7(31)
    check(n31 == 21, f"E_7(F_31) order mismatch: {n31}")
    T7 = None
    for x in range(31):
        rhs = (pow(x, 3, 31) + 7) % 31
        if rhs != 0 and pow(rhs, 15, 31) == 1:
            y = next(yy for yy in range(1, 31) if (yy * yy) % 31 == rhs)
            P = (x, y)
            if ec_mul(7, P, 31) is None:
                T7 = P
                break
    check(T7 is not None, "7-torsion point not found on E_7(F_31)")
    tors_pts = [ec_mul(k, T7, 31) for k in range(1, 7)]
    for j in range(6):
        # Include origin pole O (contributing 2 * y(a_j)) alongside all 5 other nonzero 7-torsion poles
        direct_t = (2 * tors_pts[j][1]) % 31
        for k in range(6):
            if k == j:
                continue
            diff = ec_add(tors_pts[j], ec_neg(tors_pts[k], 31), 31)
            direct_t = (direct_t + 2 * diff[1]) % 31
        check(direct_t == 0, "Psi_7 torsion equilibrium failed!")

    # 3. Exact pure-x Hirota-Toda bilinear identity & dyadic synthesis Pi_{2^k} (k = 1..5, zero sqrts)
    def shift_prod_poly(Pi_in: list[int], xA: int, q: int) -> list[int]:
        """Cleared polynomial (x - xA)^{2 deg(Pi)} * Pi(P + A) * Pi(P - A) computed purely in x (zero y)."""
        S_num = [28 % q, (2 * xA * xA) % q, (2 * xA) % q]
        P_num = [(-28 * xA) % q, (-28) % q, (xA * xA) % q]
        D_sq = [(xA * xA) % q, (-2 * xA) % q, 1]
        deg = len(Pi_in) - 1
        # Evaluate the resultant Norm(Pi(T) mod (T^2 - s0 T + p0)) * D_sq(x0)^deg purely in x (zero square roots)
        xs_eval = []
        ys_eval = []
        x_try = 0
        while len(xs_eval) <= 2 * deg:
            d0 = p_eval(D_sq, x_try, q)
            if d0 != 0:
                inv_d0 = p_inv(d0, q)
                s0 = (p_eval(S_num, x_try, q) * inv_d0) % q
                p0 = (p_eval(P_num, x_try, q) * inv_d0) % q
                u0, u1 = 0, 0
                for c in reversed(Pi_in):
                    u0, u1 = (c - u1 * p0) % q, (u0 + u1 * s0) % q
                norm_val = (u0 * u0 + u0 * u1 * s0 + u1 * u1 * p0) % q
                ys_eval.append((norm_val * pow(d0, deg, q)) % q)
                xs_eval.append(x_try)
            x_try += 1
        full = p_from_roots(xs_eval, q)
        out_p: list[int] = []
        for i in range(len(xs_eval)):
            if ys_eval[i] == 0:
                continue
            qp, _ = p_divmod(full, [(-xs_eval[i]) % q, 1], q)
            den = 1
            for j in range(len(xs_eval)):
                if j != i:
                    den = (den * (xs_eval[i] - xs_eval[j])) % q
            out_p = p_add(out_p, p_scale(qp, (ys_eval[i] * p_inv(den, q)) % q, q), q)
        return out_p

    # Dyadic anchor synthesis Pi_{2^k} for k = 1..5 purely from {G, 2G, 4G, 8G, 16G} (zero square roots)
    Pi_cur = [(-pts349[0][0]) % 349, 1]  # Pi_1 = x - x(G)
    for k_dy in range(5):
        M_dy = 1 << k_dy
        x_MG = pts349[M_dy - 1][0]
        sp = shift_prod_poly(Pi_cur, x_MG, 349)
        Pi_m1, rem_m1 = p_divmod(Pi_cur, [(-x_MG) % 349, 1], 349)
        check(not rem_m1, "x_MG not a root of Pi_M")
        upper_half, rem_u = p_divmod(sp, Pi_m1, 349)
        check(not rem_u, f"pure-x dyadic division failed at M={M_dy}")
        if len(upper_half) - 1 == M_dy + 1:
            upper_half, rem_x = p_divmod(upper_half, [(-x_MG) % 349, 1], 349)
            check(not rem_x, "extra x_MG factor check failed")
        upper_half = p_scale(upper_half, p_inv(upper_half[-1], 349), 349)
        Pi_next = p_mul(Pi_cur, upper_half, 349)
        Pi_exact = p_from_roots([pts349[i][0] for i in range(2 * M_dy)], 349)
        check(Pi_next == Pi_exact, f"dyadic anchor synthesis mismatch at L={2 * M_dy}")
        Pi_cur = Pi_next

    # 4. Exact global Frobenius ker(Fr - 1) law & V-shaped phase curve on E_7(F_163) (n=139, L_full=69)
    n163, t163, G163 = enumerate_e7(163)
    check(n163 == 139 and t163 == 25, "E_7(F_163) invariants mismatch")
    pts163 = [ec_mul(k, G163, 163) for k in range(1, 70)]
    # Check global d=0 law on full group L_full = 69: D^2 W + 6 W^2 - 12(1 - t) x W + 6 t(t - 1) x^2 == 0!
    Pi_full163 = p_from_roots([P[0] for P in pts163], 163)
    W_f, E_f = compute_W_and_D2W_plus_6W2(Pi_full163, 163)
    Pi_f2 = p_mul(Pi_full163, Pi_full163, 163)
    c1 = (-12 * (1 - t163)) % 163
    c0 = (6 * t163 * (t163 - 1)) % 163
    glob_check = p_add(p_add(E_f, p_scale([0] + W_f, c1, 163), 163), p_scale([0, 0] + Pi_f2, c0, 163), 163)
    check(not glob_check, "global Frobenius NP1(d=0) law failed on E_7(F_163)!")

    # Verify V-shaped phase curve d_min(L) == min(L - 1, 2 * (69 - L)) on key points!
    v_curve_checks = []
    for L_v in (4, 8, 16, 46, 47, 60, 66, 68, 69):
        Pi_v = p_from_roots([pts163[i][0] for i in range(L_v)], 163)
        d_act = eval_NP1_dmin(Pi_v, 163)
        d_pred = min(L_v - 1, 2 * (69 - L_v))
        check(d_act == d_pred, f"V-curve mismatch at L={L_v}: got {d_act}, expected {d_pred}")
        v_curve_checks.append({"L": L_v, "d_min": d_act})

    return {
        "pass": True,
        "hasse_cartier_primes_verified": len(cartier_rows),
        "kdv_novikov_6th_order_pole_drop_verified": [4, 8],
        "amm_force_short_intervals_verified": [8, 16],
        "amm_torsion_psi7_equilibrium": True,
        "dyadic_anchor_synthesis_max_L": 32,
        "global_frob_np1_d0_exact_q163": True,
        "v_phase_curve_q163_checks": v_curve_checks,
    }


# ==============================================================================
# Suite D: Calogero-Moser Centrosymmetry & Non-Abelian SL_2 Visibility Dichotomy
# ==============================================================================

def berlekamp_massey(seq: list[int], q: int) -> int:
    C, B = [1], [1]
    L, m, b = 0, 1, 1
    for n, sn in enumerate(seq):
        d = sn
        for i in range(1, L + 1):
            d = (d + C[i] * seq[n - i]) % q
        if d == 0:
            m += 1
        else:
            T = list(C)
            coef = (d * p_inv(b, q)) % q
            if len(C) < len(B) + m:
                C.extend([0] * (len(B) + m - len(C)))
            for i, bi in enumerate(B):
                C[i + m] = (C[i + m] - coef * bi) % q
            if 2 * L <= n:
                L = n + 1 - L
                B = T
                b = d
                m = 1
            else:
                m += 1
    return L


def audit_suite_d_cm_and_sl2() -> dict:
    q = 349
    _, _, G = enumerate_e7(q)
    L = 16
    S_dyn = [ec_mul(k, G, q) for k in range(1, L + 1)]
    rng = random.Random(280404)
    all_pts = [ec_mul(k, G, q) for k in range(1, 312)]
    S_arb = rng.sample(all_pts, L)

    def cm_stats(S: list[tuple[int, int]]) -> dict:
        n = len(S)
        M = [[0] * n for _ in range(n)]
        T = [[0] * n for _ in range(n)]
        for i in range(n):
            diag = 0
            for j in range(n):
                if i == j:
                    continue
                diff = ec_add(S[i], ec_neg(S[j], q), q)
                M[i][j] = T[i][j] = diff[0]
                diag = (diag - diff[0]) % q
            M[i][i] = diag
        centro = all(M[n - 1 - i][n - 1 - j] == M[i][j] for i in range(n) for j in range(n))
        # Displacement rank of T - Z T Z^T and M - Z M Z^T where Z is downward shift
        def disp_rk(A):
            D = [[(A[i][j] - (A[i - 1][j - 1] if (i > 0 and j > 0) else 0)) % q for j in range(n)] for i in range(n)]
            return fp_matrix_rank(D, q)
        # Even / odd Krylov minimal polynomial degrees under J v = +-v
        u_proj = [rng.randrange(1, q) for _ in range(n)]
        v_half = [rng.randrange(1, q) for _ in range(n // 2)]
        v_ev = v_half + list(reversed(v_half))
        v_od = v_half + [(-x) % q for x in reversed(v_half)]
        def krylov_deg(v0):
            v = list(v0)
            seq = []
            for _ in range(2 * n):
                seq.append(sum(u_proj[i] * v[i] for i in range(n)) % q)
                v = [sum(M[i][j] * v[j] for j in range(n)) % q for i in range(n)]
            return berlekamp_massey(seq, q)
        return {
            "core_disp": disp_rk(T), "full_disp": disp_rk(M),
            "centrosymmetric": centro,
            "even_minpoly": krylov_deg(v_ev), "odd_minpoly": krylov_deg(v_od),
        }

    st_dyn = cm_stats(S_dyn)
    st_arb = cm_stats(S_arb)
    check(st_dyn["core_disp"] == 2 and st_dyn["full_disp"] == L and st_dyn["centrosymmetric"], "CM I_dyn stats failed")
    check(st_dyn["even_minpoly"] <= L // 2 and st_dyn["odd_minpoly"] <= L // 2, "CM centrosymmetric half-split failed")
    check(st_arb["core_disp"] == L and not st_arb["centrosymmetric"], "CM I_arb stats failed")

    # Non-abelian SL_2 monodromy visibility-degree dichotomy:
    # M(P) = [[lam / (x(P) - x_G) + eps, -1], [1, 0]] on E_7(F_349), T_L(P) = prod_{k=0}^{L-1} M(P + k G)
    # Verify deg_x(Tr T_L) == 3 at eps = 0 vs 2L - 2 at eps in {1, 7} for L in {3, 4, 6, 8, 12}!
    # Evaluate Tr(T_L(P)) at N_pts curve points P (avoiding poles x(P + k G) = x_G) and fit rational P(x)/Q(x)
    # where Q(x) = prod_{k=0}^{L-1} (x(P+kG) - x_G) cleared by denominator!
    # Simpler & exact: since Tr(T_L(P)) is an EVEN function of P (or check on x-values directly via cleared denominator
    # D_L(x) = prod_{k=1}^{L-1} (x - x(kG))^2 * (x - x(G))? Notice x(P + kG) - x_G vanishes at P = (1-k)G and (-1-k)G!):
    # Check exact rational degree by Berlekamp-Massey / Pade rational reconstruction in x on pairs (x(P), Tr(T_L(P)) + Tr(T_L(-P)))!
    # Actually at eps=0, x(P + kG) - x_G has poles at P = (1-k)G, (-1-k)G; let's compute the exact rational degree in x of
    # S_L(x) = Tr(T_L(P)) + Tr(T_L(-P)) (which is a pure rational function of x alone on E_7!) via exact Cauchy matrix rank!
    lam_sl2 = 5
    sl2_rows = []
    # Collect curve points P with distinct x(P) not colliding with [-15..15]G
    forb_x = {ec_mul(k, G, q)[0] for k in range(1, 30)}
    sample_pts = []
    seen_x = set()
    for k in range(30, 280):
        P = ec_mul(k, G, q)
        if P is not None and P[0] not in forb_x and P[0] not in seen_x:
            seen_x.add(P[0])
            sample_pts.append(P)
            if len(sample_pts) == 70:
                break

    def eval_tr_TL(P: tuple[int, int], L_len: int, eps_val: int) -> int:
        # 2x2 matrix product [[a, b], [c, d]]
        a, b, c, d = 1, 0, 0, 1
        cur = P
        xG = G[0]
        for _ in range(L_len):
            u = (lam_sl2 * p_inv((cur[0] - xG) % q, q) + eps_val) % q
            # Multiply [[a, b], [c, d]] * [[u, -1], [1, 0]] = [[a*u + b, -a], [c*u + d, -c]]
            a, b, c, d = (a * u + b) % q, (-a) % q, (c * u + d) % q, (-c) % q
            cur = ec_add(cur, G, q)
        return (a + d) % q

    def rational_deg_x(xs: list[int], ys: list[int]) -> int:
        """Minimal degree d such that there exist A(x), B(x) (deg <= d, B != 0) with A(x_i) - y_i B(x_i) = 0."""
        for d in range(1, 30):
            n_use = min(len(xs), 2 * d + 6)
            ncols = 2 * d + 2
            mat = []
            for i in range(n_use):
                x, y = xs[i], ys[i]
                xp = 1
                row = [0] * ncols
                for k in range(d + 1):
                    row[k] = xp
                    row[d + 1 + k] = (-y * xp) % q
                    xp = (xp * x) % q
                mat.append(row)
            if fp_matrix_rank(mat, q) < ncols:
                return d
        return 30

    xs_s = [P[0] for P in sample_pts]
    for L_sl2 in (3, 4, 6, 8, 12):
        # Compute symmetrized trace Tr(T_L(P)) + Tr(T_L(-P)) as a pure rational function of x
        ys_0 = [(eval_tr_TL(P, L_sl2, 0) + eval_tr_TL(ec_neg(P, q), L_sl2, 0)) % q for P in sample_pts]
        ys_1 = [(eval_tr_TL(P, L_sl2, 1) + eval_tr_TL(ec_neg(P, q), L_sl2, 1)) % q for P in sample_pts]
        ys_7 = [(eval_tr_TL(P, L_sl2, 7) + eval_tr_TL(ec_neg(P, q), L_sl2, 7)) % q for P in sample_pts]
        d0 = rational_deg_x(xs_s, ys_0)
        d1 = rational_deg_x(xs_s, ys_1)
        d7 = rational_deg_x(xs_s, ys_7)
        check(d0 == 3 and d1 == 2 * L_sl2 - 2 and d7 == 2 * L_sl2 - 2,
              f"SL2 dichotomy mismatch at L={L_sl2}: d0={d0}, d1={d1}, d7={d7}")
        sl2_rows.append({"L": L_sl2, "deg_eps0": d0, "deg_eps1": d1, "deg_eps7": d7})

    # Exhaustive L = 3 scan over F_349^* at G = (2, 109), lambda = 5: 346 values give deg 4, isolated {281, 338} drop to deg 3
    check(G == (2, 109), f"expected G=(2,109) on E_7(F_349), got {G}")
    exc_L3 = []
    for eps_scan in range(1, q):
        ys_sc = [(eval_tr_TL(P, 3, eps_scan) + eval_tr_TL(ec_neg(P, q), 3, eps_scan)) % q for P in sample_pts[:14]]
        deg_sc = rational_deg_x(xs_s[:14], ys_sc)
        if deg_sc != 4:
            exc_L3.append((eps_scan, deg_sc))
    check(exc_L3 == [(281, 3), (338, 3)], f"unexpected L=3 exceptional deformations: {exc_L3}")
    ys_281 = [(eval_tr_TL(P, 3, 281) + eval_tr_TL(ec_neg(P, q), 3, 281)) % q for P in sample_pts]
    d281 = rational_deg_x(xs_s, ys_281)
    check(d281 == 3, f"expected accidental degree drop d(3, 281)=3, got {d281}")

    return {"pass": True, "cm_I_dyn": st_dyn, "cm_I_arb": st_arb, "sl2_dichotomy": sl2_rows, "sl2_L3_exceptional_eps": exc_L3}


# ==============================================================================
# Suite E: Endomorphism-Tower ABP Bases & Rational Division-DAG Zariski Dim
# ==============================================================================

def audit_suite_e_towers_and_dag() -> dict:
    # 1. Rational [1-omega] (deg 3) and [2] (deg 4) maps on live 256-bit secp256k1 (32/32 points)
    p = SECP_P
    G_s = (SECP_GX, SECP_GY)
    c_beta = (-SECP_BETA * SECP_BETA * p_inv(3, p)) % p
    cur = G_s
    for _ in range(32):
        omP = ((SECP_BETA * cur[0]) % p, cur[1])
        diff = ec_add(cur, ec_neg(omP, p), p)
        x_cm = (c_beta * (pow(cur[0], 3, p) + 28) * p_inv(cur[0] * cur[0], p)) % p
        check(diff is not None and diff[0] == x_cm, "secp256k1 [1-omega] map mismatch")
        P2 = ec_add(cur, cur, p)
        x_2 = ((pow(cur[0], 4, p) - 56 * cur[0]) * p_inv(4 * pow(cur[0], 3, p) + 28, p)) % p
        check(P2 is not None and P2[0] == x_2, "secp256k1 [2]-Lattes map mismatch")
        cur = ec_add(cur, G_s, p)

    # 2. [1-omega] CM tower (d=3, K=2,3,4) & [2]-Lattes tower (d=4, K=2,3) basis rank & tensor-train cuts on E_7(F_349)
    q = 349
    _, _, Gq = enumerate_e7(q)
    # Find nontrivial cube root of unity beta in F_349 (348 divisible by 3)
    beta_q = next(b for b in range(2, q) if pow(b, 3, q) == 1)
    c_beta_q = (-beta_q * beta_q * p_inv(3, q)) % q
    pts_q = [ec_mul(k, Gq, q)[0] for k in range(1, 90)]

    def build_tower_and_check(d_base: int, K: int, mode: str) -> dict:
        Xs, Zs = [[0, 1]], [[1]]
        for _ in range(1, K):
            Xj, Zj = Xs[-1], Zs[-1]
            if mode == "cm":
                X_n = p_scale(p_add(p_pow(Xj, 3, q), p_scale(p_pow(Zj, 3, q), 28, q), q), c_beta_q, q)
                Z_n = p_mul(p_mul(Xj, Xj, q), Zj, q)
            else:
                X_n = p_sub(p_pow(Xj, 4, q), p_scale(p_mul(Xj, p_pow(Zj, 3, q), q), 56, q), q)
                Z_n = p_add(p_scale(p_mul(p_pow(Xj, 3, q), Zj, q), 4, q), p_scale(p_pow(Zj, 4, q), 28, q), q)
            Xs.append(X_n)
            Zs.append(Z_n)
        dim = d_base ** K
        lvl_facs = [[p_mul(p_pow(Xs[j], e, q), p_pow(Zs[j], d_base - 1 - e, q), q) for e in range(d_base)] for j in range(K)]
        M = [[0] * dim for _ in range(dim)]
        for col, et in enumerate(itertools.product(range(d_base), repeat=K)):
            pr = [1]
            for j, ej in enumerate(et):
                pr = p_mul(pr, lvl_facs[j][ej], q)
            for deg_i, coef in enumerate(pr):
                M[deg_i][col] = coef
        check(fp_matrix_rank(M, q) == dim, f"{mode} tower K={K} basis rank < {dim}")
        M_inv = fp_invert_square(M, q)

        def to_ten(poly: list[int]) -> list[int]:
            v = [poly[i] if i < len(poly) else 0 for i in range(dim)]
            return [sum(M_inv[i][j] * v[j] for j in range(dim)) % q for i in range(dim)]

        def mid_rank(ten: list[int]) -> int:
            c = K // 2
            r_dim = d_base ** c
            c_dim = d_base ** (K - c)
            mat = [[ten[i * c_dim + j] for j in range(c_dim)] for i in range(r_dim)]
            return fp_matrix_rank(mat, q)

        # Positive control: pure tower product of homogeneous degree-(d_base - 1) level factors -> rank 1!
        poly_rk1 = [1]
        for j in range(K):
            fac = []
            for e in range(d_base):
                coef_e = pts_q[j * d_base + e]
                fac = p_add(fac, p_scale(lvl_facs[j][e], coef_e, q), q)
            poly_rk1 = p_mul(poly_rk1, fac, q)
        rk_ctrl = mid_rank(to_ten(poly_rk1))
        check(rk_ctrl == 1, f"{mode} K={K} product control rank {rk_ctrl} != 1")

        # Short-interval progression Pi_{dim-1} -> saturates full middle-cut rank d^{floor(K/2)}!
        poly_dyn = p_from_roots(pts_q[: dim - 1], q)
        rk_dyn = mid_rank(to_ten(poly_dyn))
        cap = d_base ** (K // 2)
        check(rk_dyn == cap, f"{mode} K={K} progression rank {rk_dyn} != {cap}")
        return {"mode": mode, "K": K, "dim": dim, "ctrl_rk": rk_ctrl, "dyn_mid_rk": rk_dyn, "cap": cap}

    tower_rows = [
        build_tower_and_check(3, 2, "cm"),
        build_tower_and_check(3, 3, "cm"),
        build_tower_and_check(3, 4, "cm"),
        build_tower_and_check(4, 2, "lattes2"),
        build_tower_and_check(4, 3, "lattes2"),
    ]

    # 3. Exact dual-number Jacobian Zariski dimension of m-gate Poly vs Rational Division DAGs over E_7(F_349)
    rng_d = random.Random(280505)
    cpts = [ec_mul(k, Gq, q) for k in range(1, 85)]
    dag_rows = []
    for m in range(1, 6):
        def jac_dim(use_div: bool) -> int:
            shapes = [(r_i, 3 + r_i, 3 if use_div else 2) for r_i in range(m)]
            tot_p = sum(kr * nl for _, kr, nl in shapes) + (2 + m)
            theta = [rng_d.randrange(1, q - 1) for _ in range(tot_p)]
            jrows = []
            for (px, py) in cpts:
                vals = [1, px, py]
                grads = [[0] * tot_p for _ in range(3)]
                off = 0
                ok = True
                for _, kr, nl in shapes:
                    Lv = [0] * nl
                    Lg = [[0] * tot_p for _ in range(nl)]
                    for ell in range(nl):
                        acc = 0
                        gr = Lg[ell]
                        for j in range(kr):
                            pidx = off + ell * kr + j
                            c = theta[pidx]
                            wj = vals[j]
                            acc = (acc + c * wj) % q
                            gr[pidx] = (gr[pidx] + wj) % q
                            gj = grads[j]
                            if c:
                                for t in range(tot_p):
                                    if gj[t]:
                                        gr[t] = (gr[t] + c * gj[t]) % q
                        Lv[ell] = acc
                    off += nl * kr
                    uv = (Lv[0] * Lv[1]) % q
                    ug = [(Lv[1] * Lg[0][t] + Lv[0] * Lg[1][t]) % q for t in range(tot_p)]
                    if not use_div:
                        vals.append(uv)
                        grads.append(ug)
                    else:
                        if Lv[2] == 0:
                            ok = False
                            break
                        inv_d = p_inv(Lv[2], q)
                        inv_d2 = (inv_d * inv_d) % q
                        vals.append((uv * inv_d) % q)
                        dg = Lg[2]
                        grads.append([(((ug[t] * Lv[2] - uv * dg[t]) % q) * inv_d2) % q for t in range(tot_p)])
                if not ok:
                    continue
                out_g = list(grads[2 + m])
                for j in range(2 + m):
                    pidx = off + j
                    c = theta[pidx]
                    out_g[pidx] = (out_g[pidx] + vals[j]) % q
                    gj = grads[j]
                    if c:
                        for t in range(tot_p):
                            if gj[t]:
                                out_g[t] = (out_g[t] + c * gj[t]) % q
                jrows.append(out_g)
            return fp_matrix_rank(jrows, q)

        dp = jac_dim(False)
        dr = jac_dim(True)
        exp_p = m * m + 2 * m + 3
        exp_r = (3 * m * m + 7 * m + 6) // 2
        check(dp == exp_p and dr == exp_r and (dr - dp) == m * (m + 3) // 2,
              f"DAG Zariski dim mismatch at m={m}: poly={dp} (exp {exp_p}), rat={dr} (exp {exp_r})")
        dag_rows.append({"m": m, "poly_dim_aff": dp, "rat_div_dim_aff": dr, "movable_pole_excess": dr - dp})

    return {"pass": True, "secp256k1_endo_checks": 32, "tower_audits": tower_rows, "dag_zariski_dims": dag_rows}


def main() -> None:
    t0 = time.time()
    print("=== Paper XXVII Deterministic Pure-Python Verifier ===")
    sa = audit_suite_a_log_bell()
    print(f"  [PASS] Suite A (256-bit Log-Bell Dual-Place, 0 s-th roots): {len(sa['cases'])}/3 blind recoveries & full-rank controls")
    sb = audit_suite_b_macaulay_pencil()
    print(f"  [PASS] Suite B (Generic Lattes Bilinear-Macaulay & Det-GCD): {len(sb['cases'])}/{len(sb['cases'])} blind recoveries (incl. live 256-bit IRRED Q_2!), NC-1 caught")
    sc = audit_suite_c_cartier_amm_hirota_phase()
    print(f"  [PASS] Suite C (Hasse-Cartier 8 primes, AMM forces, Dyadic Hirota L=32, V-phase curve q=163): 100% exact")
    sd = audit_suite_d_cm_and_sl2()
    print(f"  [PASS] Suite D (CM Centrosymmetry & SL_2 Visibility Dichotomy 3 vs 2L-2): 100% exact")
    se = audit_suite_e_towers_and_dag()
    print(f"  [PASS] Suite E (CM/Lattes Tower Bases & Rational Division-DAG Zariski Dim m=1..5): 100% exact")
    elapsed = round(time.time() - t0, 3)
    receipt = {
        "paper": "Paper XXVII: Zero-Root Logarithmic-Bell and Bilinear-Macaulay Linearization of Multiplier-Augmented Lattes Pullbacks, Characteristic-q Cofactor-Painleve Phase Transitions, and Endomorphism-Tower Bases",
        "status": "PASS",
        "failures": 0,
        "elapsed_sec": elapsed,
        "suite_a_log_bell": sa,
        "suite_b_macaulay_pencil": sb,
        "suite_c_cartier_amm_hirota_phase": sc,
        "suite_d_cm_and_sl2": sd,
        "suite_e_towers_and_dag": se,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"=== PAPER XXVII VERIFIER PASS ({elapsed}s) -> {RECEIPT_PATH.name} ===")


if __name__ == "__main__":
    main()
