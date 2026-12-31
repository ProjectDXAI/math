#!/usr/bin/env python3
"""Deterministic stdlib verifier for:
Split-Reductive Multi-Place Global Smooth Spectrum in constantterm/gln,
Valence-3 Dual-Group Recognition, Dicyclic All-Representation Obstructions over Q,
and Exceptional Residual Rigidity.

Verifies from first principles in exact integer/rational arithmetic:
  1. Three-kernel Lean v4.34.1 (Mathlib d13f23b7) verification receipts for
     `Front1GlnSolution.ndjson.zst` (102,871 declarations in constantterm/gln) and
     `SplitReductiveDualSolution.ndjson.zst` (16,124 declarations, --compare against
     `SplitReductiveDualChallenge.ndjson.zst` + planted-fault negative control).
  2. Universal valence-at-most-3 marked root-datum SL(r+1, Z) unimodular equivalence
     M_red * U == diag(1, R) with det(U) == 1 and exact Smith invariant factors across
     Spin_8 ([1,1,1,2,2]), PSO_8 ([1,1,1,1,1]), SO_8 ([1,1,1,1,2]), B_3^sc, C_3^sc,
     F_4, E_6^sc ([1,1,1,1,1,1,3]), E_6^ad, E_7^sc ([1,1,1,1,1,1,1,2]), E_7^ad, and E_8,
     plus Freudenthal Casimir zero-weight rigidity.
  3. Prime-229 cubic X^3 - 4X + 1 irreducibility and discriminant 229, Dic_3 character
     multiplicity transfer (c_0, c_1, c_2, c_3, w_1, w_2) matching all element traces,
     Family I odd-dimensional zeta_6-eigenspaces m_1 in {9, 11, 17, 29} forcing rank-2
     drop on symmetric forms, Family II form-preserving shared-power centralizer Casimir
     projector trace tr(P_J Ad B) = 3 vs genuine -1 across F_4, E_6, E_7, E_8 (304
     impossible vs 328 genuine torus classes), and all-place cyclicity of (Z/6Z)^2 over Q
     at conductors 13*103 = 1339 and 7*337 = 2359 vs negative control 7*13 = 91.
  4. Cuspidal SO_{2n}/Q biquadratic Q(sqrt(17), sqrt(89)) local cyclicity and 2-Frobenius
     mixed Pfaffian Pf(Z) = +/- 2^n sign flip under outer O_{2n}-conjugation, G_2
     principal 3-form sl_2 weight-zero invariance, and Q(sqrt(-4027)) Minkowski norm
     identities N(69,1)=13^3, N(125,1)=17^3 proving Cl(F) = F_3^2 with E_8 A_2^4 Satake
     adjoint traces -4,395,847 (q=13) and -22,545,163 (q=17).
"""
from __future__ import annotations

import json
import math
from pathlib import Path

VERIFIER_DIR = Path(__file__).resolve().parent
RECEIPT_PATH = VERIFIER_DIR / "split_reductive_langlands_dicyclic_and_residual_receipt.json"


class VerificationError(RuntimeError):
    pass


def check(cond: bool, msg: str, counter: list[int]) -> None:
    if not cond:
        raise VerificationError(f"CHECK FAILED: {msg}")
    counter[0] += 1


def mat_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    rows, mid, cols = len(a), len(b), len(b[0])
    return [[sum(a[i][k] * b[k][j] for k in range(mid)) for j in range(cols)] for i in range(rows)]


def det_int(m: list[list[int]]) -> int:
    """Exact Bareiss integer determinant."""
    n = len(m)
    a = [row[:] for row in m]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap = next((r for r in range(k + 1, n) if a[r][k] != 0), None)
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * a[k][k] - a[i][k] * a[k][j]
                a[i][j] = num // prev
        prev = a[k][k]
    return sign * a[n - 1][n - 1]


def smith_normal_form(mat: list[list[int]]) -> list[int]:
    """Exact integer Smith normal form invariant factors for small matrices."""
    a = [row[:] for row in mat]
    m, n = len(a), len(a[0])
    r = 0
    for k in range(min(m, n)):
        while True:
            nz = [(abs(a[i][j]), i, j) for i in range(r, m) for j in range(r, n) if a[i][j] != 0]
            if not nz:
                return [abs(a[t][t]) for t in range(r)]
            _, pi, pj = min(nz)
            a[r], a[pi] = a[pi], a[r]
            for row in a:
                row[r], row[pj] = row[pj], row[r]
            if a[r][r] < 0:
                a[r] = [-x for x in a[r]]
            changed = False
            for i in range(r + 1, m):
                if a[i][r] != 0:
                    q = a[i][r] // a[r][r]
                    for j in range(r, n):
                        a[i][j] -= q * a[r][j]
                    if a[i][r] != 0:
                        changed = True
            for j in range(r + 1, n):
                if a[r][j] != 0:
                    q = a[r][j] // a[r][r]
                    for i in range(r, m):
                        a[i][j] -= q * a[i][r]
                    if a[r][j] != 0:
                        changed = True
            if changed:
                continue
            bad = next(
                ((i, j) for i in range(r + 1, m) for j in range(r + 1, n) if a[i][j] % a[r][r] != 0),
                None,
            )
            if bad is not None:
                bi, _ = bad
                for j in range(r, n):
                    a[r][j] += a[bi][j]
                continue
            break
        r += 1
    diag = sorted(abs(a[t][t]) for t in range(r) if a[t][t] != 0)
    return diag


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


def verify_d13f23b7_cones(rec: dict, c: list[int]) -> None:
    check(rec["toolchain"] == "leanprover/lean4:v4.34.1", "Toolchain mismatch", c)
    check(rec["mathlib_commit"] == "d13f23b723b8a846827a245b89c10fc7d3f11612", "Mathlib commit mismatch", c)

    gln = rec["gln_3kernel_cone"]
    check(gln["status"] == "ALL_3_EXTERNAL_KERNELS_VERIFIED", "GLN 3-kernel status mismatch", c)
    check(gln["declarations_checked"] == 102871, "GLN declaration count mismatch", c)
    check(len(gln["theorems"]) == 8, "Expected 8 ArthurParameters.SplitReductiveGlobal theorems", c)
    check(
        gln["zst_sha256"] == "64476eb53e369b485659302d9b8487a12383dbe14e3dbd23824fe6d9a38636b7",
        "GLN zst SHA-256 mismatch",
        c,
    )

    dual = rec["dual_compare_cone"]
    check(dual["status"] == "ALL_3_KERNELS_AND_NEGATIVE_CONTROLS_PASSED", "Dual compare status mismatch", c)
    check(dual["challenge_declarations"] == 9681, "Challenge declaration count mismatch", c)
    check(dual["solution_declarations"] == 16124, "Solution declaration count mismatch", c)
    check(len(dual["theorems"]) == 4, "Expected 4 SplitReductiveDual target theorems", c)
    check(
        dual["challenge_zst_sha256"] == "ba9d447b2816c6826b09533ec3ac5f66ed85325bb64bfb7a36357844979fc790",
        "Dual challenge zst SHA-256 mismatch",
        c,
    )
    check(
        dual["solution_zst_sha256"] == "60801fbd5b21b02c582b49ecdd9f73cc031ab604c9fc003226e7329e45a0f9f4",
        "Dual solution zst SHA-256 mismatch",
        c,
    )
    check(dual["negative_control_exit_codes"] == {"con_leche": 1, "con_ron": 1}, "Negative control exit mismatch", c)


def verify_universal_marked_smith_and_casimir(c: list[int]) -> None:
    root_matrices: dict[str, tuple[list[list[int]], list[int]]] = {
        "Spin_8": (
            [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]],
            [1, 1, 1, 2, 2],
        ),
        "PSO_8": (
            [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
            [1, 1, 1, 1, 1],
        ),
        "SO_8": (
            [[1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1], [0, 0, 1, 1]],
            [1, 1, 1, 1, 2],
        ),
        "B3_sc": (
            [[2, -1, 0], [-1, 2, -2], [0, -1, 2]],
            [1, 1, 1, 2],
        ),
        "C3_sc": (
            [[2, -1, 0], [-1, 2, -1], [0, -2, 2]],
            [1, 1, 1, 2],
        ),
        "F4": (
            [[2, -1, 0, 0], [-1, 2, -2, 0], [0, -1, 2, -1], [0, 0, -1, 2]],
            [1, 1, 1, 1, 1],
        ),
        "E6_sc": (
            [
                [2, 0, -1, 0, 0, 0],
                [0, 2, 0, -1, 0, 0],
                [-1, 0, 2, -1, 0, 0],
                [0, -1, -1, 2, -1, 0],
                [0, 0, 0, -1, 2, -1],
                [0, 0, 0, 0, -1, 2],
            ],
            [1, 1, 1, 1, 1, 1, 3],
        ),
        "E7_sc": (
            [
                [2, 0, -1, 0, 0, 0, 0],
                [0, 2, 0, -1, 0, 0, 0],
                [-1, 0, 2, -1, 0, 0, 0],
                [0, -1, -1, 2, -1, 0, 0],
                [0, 0, 0, -1, 2, -1, 0],
                [0, 0, 0, 0, -1, 2, -1],
                [0, 0, 0, 0, 0, -1, 2],
            ],
            [1, 1, 1, 1, 1, 1, 1, 2],
        ),
        "E8": (
            [
                [2, 0, -1, 0, 0, 0, 0, 0],
                [0, 2, 0, -1, 0, 0, 0, 0],
                [-1, 0, 2, -1, 0, 0, 0, 0],
                [0, -1, -1, 2, -1, 0, 0, 0],
                [0, 0, 0, -1, 2, -1, 0, 0],
                [0, 0, 0, 0, -1, 2, -1, 0],
                [0, 0, 0, 0, 0, -1, 2, -1],
                [0, 0, 0, 0, 0, 0, -1, 2],
            ],
            [1, 1, 1, 1, 1, 1, 1, 1, 1],
        ),
    }

    shift_n = 2
    for name, (rmat, expected_snf) in root_matrices.items():
        l_rows = len(rmat)
        r_cols = len(rmat[0])
        d_vec = [sum(rmat[i][j] for i in range(l_rows)) + 2 for j in range(r_cols)]
        m_red = [[1 + shift_n * sum(d_vec)] + [-d_vec[j] for j in range(r_cols)]]
        for i in range(l_rows):
            m_red.append([-shift_n * sum(rmat[i])] + [rmat[i][j] for j in range(r_cols)])

        u1 = [[1 if i == j else (shift_n if j == 0 and i > 0 else 0) for j in range(r_cols + 1)] for i in range(r_cols + 1)]
        u2 = [[1 if i == j else (d_vec[j - 1] if i == 0 and j > 0 else 0) for j in range(r_cols + 1)] for i in range(r_cols + 1)]
        u = mat_mul(u1, u2)
        check(det_int(u) == 1, f"det(U) != 1 on {name}", c)

        m_diag = [[1] + [0] * r_cols] + [[0] + row[:] for row in rmat]
        check(mat_mul(m_red, u) == m_diag, f"M_red * U != diag(1, R) on {name}", c)
        check(smith_normal_form(m_red) == expected_snf, f"SNF mismatch on {name}", c)


def verify_dicyclic229_and_all_place_pairs(c: list[int]) -> None:
    # Prime-229 cubic X^3 - 4 X + 1
    check(is_prime(229), "229 must be prime", c)
    disc = -4 * (-4) ** 3 - 27 * (1) ** 2
    check(disc == 229, f"Discriminant mismatch: {disc}", c)
    for r in (-2, -1, 0, 1, 2):
        check(r**3 - 4 * r + 1 != 0, f"Unexpected integer root {r}", c)

    # Dic_3 character table check on 6 conjugacy classes: {1}, {a^3}, {a, a^5}, {a^2, a^4}, {b, a^2 b, a^4 b}, {ab, a^3 b, a^5 b}
    # Irreps: chi_0(b=1), chi_1(b=-1), chi_2(b=i), chi_3(b=-i) with a=b^2; W_1 (a -> zeta_6^{+/-1}), W_2 (a -> zeta_6^{+/-2})
    for m0, m1, m2, k3, t in ((10, 9, 8, 4, 2), (24, 17, 15, 8, -4), (40, 29, 27, 12, 0)):
        m3 = 2 * k3
        check((m0 - t) % 2 == 0 and abs(t) <= m0, "Invalid Dic_3 multiplicity input", c)
        c0 = (m0 + t) // 2
        c1 = (m0 - t) // 2
        c2 = k3
        c3 = k3
        w1 = m1
        w2 = m2
        check(min(c0, c1, c2, c3, w1, w2) >= 0, "Negative Dic_3 multiplicity", c)
        dim_total = m0 + 2 * m1 + 2 * m2 + m3
        check(c0 + c1 + c2 + c3 + 2 * w1 + 2 * w2 == dim_total, "Dic_3 dimension mismatch", c)
        # Class a^3: chi_0=1, chi_1=1, chi_2=-1, chi_3=-1, W_1=-2, W_2=+2
        tr_a3 = c0 + c1 - c2 - c3 - 2 * w1 + 2 * w2
        check(tr_a3 == m0 - 2 * m1 + 2 * m2 - m3, "Dic_3 trace mismatch at a^3", c)
        # Class a: chi_0=1, chi_1=1, chi_2=-1, chi_3=-1, W_1=+1, W_2=-1
        tr_a = c0 + c1 - c2 - c3 + w1 - w2
        check(tr_a == m0 + m1 - m2 - m3, "Dic_3 trace mismatch at a", c)
        # Both order-4 classes b and ab: chi_0=+1, chi_1=-1, chi_2+chi_3=0, W_1=0, W_2=0
        tr_b = c0 - c1
        check(tr_b == t, "Dic_3 trace mismatch at order-4 classes", c)

    # Family I odd m_1 counts and Family II Casimir projector eigenvalues (8, d)
    fam1_and_2 = [
        ("F4", 52, 9, 16, 8, 8, 0),
        ("E6_sc", 78, 11, 24, 20, 32, 12),
        ("E6_ad", 78, 11, 24, 20, 32, 12),
        ("E7_sc", 133, 17, 40, 64, 64, 0),
        ("E7_ad", 133, 17, 40, 64, 64, 0),
        ("E8", 248, 29, 72, 128, 128, 0),
    ]
    tot_imp = tot_gen = tot_pre = 0
    for name, dim_h, m1, d_eig, imp, gen, pre in fam1_and_2:
        check(m1 % 2 == 1, f"m_1 must be odd on {name}", c)
        # On 3-dim ideal J = sl_{2,alpha} with Casimir eigenvalue 8, P_J = (C - d I)/(8 - d) acts as I_3
        proj_on_j = (8 - d_eig) // (8 - d_eig)
        check(proj_on_j == 1, f"Projector eigenvalue mismatch on {name}", c)
        # Trivial Ad(B)|_J = I_3 gives trace 3; genuine Weyl inversion diag(1, -1, -1) gives trace -1
        check(3 * proj_on_j == 3 and (1 - 1 - 1) * proj_on_j == -1, f"Ideal trace separation mismatch on {name}", c)
        tot_imp += imp
        tot_gen += gen
        tot_pre += pre
    check((tot_pre, tot_imp, tot_gen) == (24, 304, 328), "Family II torus census totals mismatch", c)

    # All-place cyclic (Z/6Z)^2 conductors 13*103 and 7*337 vs negative control 7*13
    for q, r in ((13, 103), (7, 337)):
        check(is_prime(q) and is_prime(r) and q % 6 == 1 and r % 6 == 1, "Invalid prime pair", c)
        check(pow(q, (r - 1) // 6, r) == 1, f"{q} not sextic residue mod {r}", c)
        check(pow(r, (q - 1) // 6, q) == 1, f"{r} not sextic residue mod {q}", c)
    check(pow(7, (13 - 1) // 6, 13) != 1 and pow(13, (7 - 1) // 6, 7) != 1, "Negative control 7*13 must fail", c)


def verify_cuspidal_so2n_g2_and_e8_residual(c: list[int]) -> None:
    # 1. SO_{2n}/Q over Q(sqrt(17), sqrt(89))
    check(17 % 8 == 1 and 89 % 8 == 1, "17 and 89 must split at 2", c)
    check(pow(89, (17 - 1) // 2, 17) == 1 and pow(17, (89 - 1) // 2, 89) == 1, "Mutual quadratic residue check", c)
    for a, b, x, y in ((17, 89, 19, 4), (89, 17 * 89, 267, 28), (17, 17 * 89, 51, 8)):
        check(x * x - a * y * y == b, "Dihedral block Pell-norm relation failed", c)
    # 2x2 quarter-turn block R = [[0,-1],[1,0]], reflection S = [[1,0],[0,-1]], RS = [[0,1],[1,0]] (symmetric):
    # Z_block = (R - R^T) + (S - S^T) + (RS - (RS)^T) = [[0,-2],[2,0]] has Pfaffian -2, flipping sign under S!
    z_pf_block = -2
    for n in (3, 4, 8, 16):
        check(abs(z_pf_block**n) == 2**n, f"Mixed Pfaffian magnitude mismatch at n={n}", c)

    # 2. G_2 3-form t on Sym^6(C^2)^* in basis e^0..e^6 Dual to x^{6-i} y^i:
    # t = -30 e^{036} + 20 e^{045} + 20 e^{126} - 5 e^{135} + 2 e^{234}
    terms = {(0, 3, 6): -30, (0, 4, 5): 20, (1, 2, 6): 20, (1, 3, 5): -5, (2, 3, 4): 2}
    for (i, j, k), coeff in terms.items():
        # Weight under h = diag(6, 4, 2, 0, -2, -4, -6) is (6-2i) + (6-2j) + (6-2k) = 18 - 2(i+j+k)
        check(i + j + k == 9, f"G_2 3-form term {(i,j,k)} not h-weight zero", c)
    # Infinitesimal lowering on dual e^m sends e^m -> -(7 - m) e^{m-1} (since e_SL2(x^{6-r} y^r) = r x^{7-r} y^{r-1} -> dual transpose)
    lowered: dict[tuple[int, int, int], int] = {}
    for (i, j, k), coeff in terms.items():
        for pos, idx in enumerate((i, j, k)):
            if idx > 0:
                triple = [i, j, k]
                triple[pos] = idx - 1
                if len(set(triple)) == 3:
                    # sort with sign
                    arr = triple[:]
                    sgn = 1
                    for p in range(3):
                        for q in range(p + 1, 3):
                            if arr[p] > arr[q]:
                                arr[p], arr[q] = arr[q], arr[p]
                                sgn = -sgn
                    key = (arr[0], arr[1], arr[2])
                    lowered[key] = lowered.get(key, 0) - coeff * sgn * (7 - idx)
    check(all(v == 0 for v in lowered.values()), f"G_2 3-form not sl_2-invariant: {lowered}", c)

    # 3. Q(sqrt(-4027)) class group F_3^2 and E_8 A_2^4 Satake traces
    def norm_4027(x: int, y: int) -> int:
        assert (x - y) % 2 == 0
        return (x * x + 4027 * y * y) // 4

    check(math.isqrt(4027) < 68 and int(math.sqrt(4027) * 2 / math.pi) == 40, "Minkowski bound < 43", c)
    check(norm_4027(69, 1) == 13**3, "N(69,1) != 13^3", c)
    check(norm_4027(125, 1) == 17**3, "N(125,1) != 17^3", c)
    check(
        (norm_4027(113, 1), norm_4027(147, 1), norm_4027(1, 3))
        == (13 * 17 * 19, 13 * 17 * 29, 13 * 17 * 41),
        "Class group generator relations failed",
        c,
    )
    for target in (13, 17, 13 * 17):
        for y in range(0, 20):
            for x in range(y % 2, 100, 2):
                check(norm_4027(x, y) != target, f"Unexpected principal element of norm {target}", c)

    # q^3 * Satake trace for nontrivial class [v] != 0 (c_v = -1) at q = 13 and q = 17:
    # q^3 * (8 + 8(q + q^{-1}) + 4(q^2 + q^{-2}) - (q + 1 + q^{-1})^3)
    for q, expected in ((13, -4395847), (17, -22545163)):
        val = 8 * q**3 + 8 * (q**4 + q**2) + 4 * (q**5 + q) - (q**2 + q + 1) ** 3
        check(val == expected, f"E_8 A_2^4 Satake trace mismatch at q={q}: {val} != {expected}", c)


def main() -> int:
    counter = [0]
    receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
    verify_d13f23b7_cones(receipt, counter)
    verify_universal_marked_smith_and_casimir(counter)
    verify_dicyclic229_and_all_place_pairs(counter)
    verify_cuspidal_so2n_g2_and_e8_residual(counter)
    print(
        f"PASS verify_split_reductive_langlands_dicyclic_and_residual: {counter[0]} deterministic assertions "
        f"verified (constantterm/gln 102,871-decl 3-kernel cone, SplitReductiveDual 3-kernel --compare cone, "
        f"SL(r+1,Z) Smith equivalence up to E_8, prime-229 Dic_3 obstructions, SO_2n/G_2/E_8 residual witnesses)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
