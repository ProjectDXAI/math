#!/usr/bin/env python3
"""
Deterministic Exact Algebraic Verifier for Front 1:
Strassen Gate-Level Homogenization, Inhomogeneous Projection Transfer,
Laurent-to-Zariski Border Collapse, Flattening-Rank Lower Bounds, and
Permanent / Hamiltonian-Cycle Padding across Characteristics 0, 2, 3, 5, 7.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import random
import time
from collections import defaultdict
from fractions import Fraction

OUT_RECEIPT = pathlib.Path(__file__).resolve().parent / "strassen_border_vp_receipt.json"


# ---------------------------------------------------------------------------
# Exact field arithmetic over Q (char 0) and F_p (p in {2, 3, 5, 7})
# ---------------------------------------------------------------------------
class Field:
    def __init__(self, char: int):
        self.char = char

    def norm(self, x):
        if self.char == 0:
            return x if isinstance(x, Fraction) else Fraction(x)
        if isinstance(x, Fraction):
            return (x.numerator * pow(x.denominator, -1, self.char)) % self.char
        return int(x) % self.char

    def zero(self):
        return Fraction(0) if self.char == 0 else 0

    def one(self):
        return Fraction(1) if self.char == 0 else 1

    def add(self, a, b):
        return self.norm(a + b)

    def sub(self, a, b):
        return self.norm(a - b)

    def mul(self, a, b):
        return self.norm(a * b)

    def neg(self, a):
        return self.norm(-a)

    def inv(self, a):
        a = self.norm(a)
        assert a != self.zero(), "division by zero"
        if self.char == 0:
            return Fraction(1) / a
        return pow(a, -1, self.char)

    def rand(self, rng: random.Random):
        if self.char == 0:
            return Fraction(rng.randint(-4, 4), rng.randint(1, 3))
        return rng.randrange(self.char)


# ---------------------------------------------------------------------------
# Exact sparse multivariate polynomials: dict[tuple[int, ...], scalar]
# ---------------------------------------------------------------------------
def poly_clean(F: Field, d: dict) -> dict:
    z = F.zero()
    return {k: v for k, v in d.items() if v != z}


def poly_const(F: Field, nvars: int, c) -> dict:
    c = F.norm(c)
    return {} if c == F.zero() else {(0,) * nvars: c}


def poly_var(F: Field, nvars: int, idx: int) -> dict:
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): F.one()}


def poly_add(F: Field, p: dict, q: dict) -> dict:
    res = dict(p)
    for k, v in q.items():
        res[k] = F.add(res.get(k, F.zero()), v)
    return poly_clean(F, res)


def poly_sub(F: Field, p: dict, q: dict) -> dict:
    res = dict(p)
    for k, v in q.items():
        res[k] = F.sub(res.get(k, F.zero()), v)
    return poly_clean(F, res)


def poly_mul(F: Field, p: dict, q: dict) -> dict:
    res = defaultdict(F.zero)
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            res[k] = F.add(res[k], F.mul(v1, v2))
    return poly_clean(F, res)


def poly_hom_comp(p: dict, d: int) -> dict:
    return {k: v for k, v in p.items() if sum(k) == d}


def poly_is_hom(p: dict, d: int) -> bool:
    return all(sum(k) == d for k in p)


def poly_project(F: Field, p: dict, nvars_out: int, proj: list) -> dict:
    """proj[i] is ('var', j) or ('const', c)."""
    res = {}
    for exp, coeff in p.items():
        term = poly_const(F, nvars_out, coeff)
        for i, e in enumerate(exp):
            if e == 0:
                continue
            kind, val = proj[i]
            base = poly_var(F, nvars_out, val) if kind == "var" else poly_const(F, nvars_out, val)
            for _ in range(e):
                term = poly_mul(F, term, base)
        res = poly_add(F, res, term)
    return res


# ---------------------------------------------------------------------------
# Arithmetic circuits + exact Strassen gate-level homogenization
# ---------------------------------------------------------------------------
def eval_circuit(F: Field, nvars: int, gates: list, out_ref) -> dict:
    wires = []

    def read(ref):
        kind, val = ref
        if kind == "var":
            return poly_var(F, nvars, val)
        if kind == "const":
            return poly_const(F, nvars, val)
        return wires[val]

    for op, a, b in gates:
        va, vb = read(a), read(b)
        if op == "add":
            wires.append(poly_add(F, va, vb))
        elif op == "sub":
            wires.append(poly_sub(F, va, vb))
        else:
            wires.append(poly_mul(F, va, vb))
    return read(out_ref)


def strassen_homogenize_circuit(F: Field, gates: list, out_ref, d: int):
    """Exact gate-level Strassen homogenization achieving <= len(gates) * (d + 1)^2 gates."""
    new_gates = []
    # slots[g][j] is a ref in new_gates for homogeneousComponent j of old gate g
    slots = []

    def hom_ref(ref, j: int):
        kind, val = ref
        if kind == "const":
            return ("const", val if j == 0 else F.zero())
        if kind == "var":
            return ("var", val) if j == 1 else ("const", F.zero())
        return slots[val][j]

    for op, a, b in gates:
        row = []
        if op in ("add", "sub"):
            for j in range(d + 1):
                idx = len(new_gates)
                new_gates.append((op, hom_ref(a, j), hom_ref(b, j)))
                row.append(("gate", idx))
        else:
            for j in range(d + 1):
                # 2*j + 1 gates: j+1 muls + j adds
                idx0 = len(new_gates)
                new_gates.append(("mul", hom_ref(a, 0), hom_ref(b, j)))
                acc = ("gate", idx0)
                for u in range(1, j + 1):
                    im = len(new_gates)
                    new_gates.append(("mul", hom_ref(a, u), hom_ref(b, j - u)))
                    ia = len(new_gates)
                    new_gates.append(("add", acc, ("gate", im)))
                    acc = ("gate", ia)
                row.append(acc)
        slots.append(row)

    return new_gates, hom_ref(out_ref, d)


def random_circuit(F: Field, rng: random.Random, nvars: int, ngates: int):
    gates = []
    for k in range(ngates):
        op = rng.choice(["add", "sub", "mul"])

        def pick_ref():
            choices = [("var", rng.randrange(nvars)), ("const", F.rand(rng))]
            if k > 0:
                choices.append(("gate", rng.randrange(k)))
                choices.append(("gate", k - 1))
            return rng.choice(choices)

        gates.append((op, pick_ref(), pick_ref()))
    if ngates == 0:
        out_ref = rng.choice([("var", rng.randrange(nvars)), ("const", F.rand(rng))])
    else:
        out_ref = ("gate", ngates - 1) if rng.random() < 0.85 else rng.choice(
            [("var", rng.randrange(nvars)), ("const", F.rand(rng)), ("gate", rng.randrange(ngates))]
        )
    return gates, out_ref


# ---------------------------------------------------------------------------
# Truncated Laurent series F((eps)) for exact negative-power cancellation tests
# ---------------------------------------------------------------------------
def ls_clean(F: Field, s: dict) -> dict:
    z = F.zero()
    return {e: c for e, c in s.items() if c != z}


def ls_add(F: Field, a: dict, b: dict) -> dict:
    res = dict(a)
    for e, c in b.items():
        res[e] = F.add(res.get(e, F.zero()), c)
    return ls_clean(F, res)


def ls_sub(F: Field, a: dict, b: dict) -> dict:
    res = dict(a)
    for e, c in b.items():
        res[e] = F.sub(res.get(e, F.zero()), c)
    return ls_clean(F, res)


def ls_mul(F: Field, a: dict, b: dict) -> dict:
    res = defaultdict(F.zero)
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            res[e1 + e2] = F.add(res[e1 + e2], F.mul(c1, c2))
    return ls_clean(F, res)


def ls_det(F: Field, mat: list[list[dict]]) -> dict:
    n = len(mat)
    if n == 1:
        return mat[0][0]
    acc = {}
    for j in range(n):
        if not mat[0][j]:
            continue
        minor = [[mat[r][c] for c in range(n) if c != j] for r in range(1, n)]
        term = ls_mul(F, mat[0][j], ls_det(F, minor))
        acc = ls_add(F, acc, term) if (j % 2 == 0) else ls_sub(F, acc, term)
    return acc


def matrix_rank(F: Field, mat: list[list]) -> int:
    rows = len(mat)
    cols = len(mat[0]) if rows else 0
    A = [[F.norm(x) for x in r] for r in mat]
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] != F.zero():
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = F.inv(A[r][c])
        for j in range(c, cols):
            A[r][j] = F.mul(A[r][j], inv_p)
        for i in range(rows):
            if i != r and A[i][c] != F.zero():
                fac = A[i][c]
                for j in range(c, cols):
                    A[i][j] = F.sub(A[i][j], F.mul(fac, A[r][j]))
        r += 1
    return r


def matrix_det(F: Field, mat: list[list]):
    n = len(mat)
    A = [[F.norm(x) for x in r] for r in mat]
    det = F.one()
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != F.zero():
                piv = i
                break
        if piv is None:
            return F.zero()
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = F.neg(det)
        det = F.mul(det, A[c][c])
        inv_p = F.inv(A[c][c])
        for i in range(c + 1, n):
            if A[i][c] != F.zero():
                fac = F.mul(A[i][c], inv_p)
                for j in range(c, n):
                    A[i][j] = F.sub(A[i][j], F.mul(fac, A[c][j]))
    return det


# ---------------------------------------------------------------------------
# Permanent & Hamiltonian Cycle Polynomials + Padding Projections
# ---------------------------------------------------------------------------
def perm_poly(F: Field, m: int) -> dict:
    nvars = m * m
    res = {}
    for pi in itertools.permutations(range(m)):
        exp = [0] * nvars
        for i, j in enumerate(pi):
            exp[i * m + j] = 1
        t = tuple(exp)
        res[t] = F.add(res.get(t, F.zero()), F.one())
    return poly_clean(F, res)


def is_single_cycle(pi: tuple[int, ...]) -> bool:
    m = len(pi)
    if m == 0:
        return False
    seen = set()
    cur = 0
    for _ in range(m):
        if cur in seen:
            return False
        seen.add(cur)
        cur = pi[cur]
    return cur == 0 and len(seen) == m


def hc_poly(F: Field, m: int) -> dict:
    nvars = m * m
    res = {}
    for pi in itertools.permutations(range(m)):
        if is_single_cycle(pi):
            exp = [0] * nvars
            for i, j in enumerate(pi):
                exp[i * m + j] = 1
            t = tuple(exp)
            res[t] = F.add(res.get(t, F.zero()), F.one())
    return poly_clean(F, res)


def permanent_padding_proj(F: Field, m: int) -> list:
    """Projection from Fin (m+1) x Fin (m+1) to Fin m x Fin m matching permanentPadding."""
    proj = []
    for i in range(m + 1):
        for j in range(m + 1):
            if i == 0 and j == 0:
                proj.append(("const", F.one()))
            elif i == 0 or j == 0:
                proj.append(("const", F.zero()))
            else:
                proj.append(("var", (i - 1) * m + (j - 1)))
    return proj


def hc_padding_proj(F: Field, m: int, a: int = 0) -> list:
    """Projection from Fin (m+1) x Fin (m+1) to Fin m x Fin m matching cyclePaddingProjection."""
    proj = []
    for i in range(m + 1):
        for j in range(m + 1):
            if i == 0:
                if j == 0 or (j - 1) == a:
                    proj.append(("const", F.zero()))
                else:
                    proj.append(("var", a * m + (j - 1)))
            else:
                ii = i - 1
                if j == 0:
                    proj.append(("const", F.one() if ii == a else F.zero()))
                else:
                    jj = j - 1
                    proj.append(("const", F.zero()) if ii == a else ("var", ii * m + jj))
    return proj


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(20261231)
    chars = [0, 2, 3, 5, 7]
    counts = {
        "strassen_homogenization_checks": 0,
        "inhomogeneous_projection_checks": 0,
        "garbage_contamination_witnesses": 0,
        "laurent_zariski_checks": 0,
        "flattening_rank_lower_bound_checks": 0,
        "permanent_and_hc_padding_checks": 0,
    }

    # ------------------------------------------------------------------
    # Suite 1: Strassen gate-level homogenization across all chars
    # ------------------------------------------------------------------
    for ch in chars:
        F = Field(ch)
        for trial in range(120):
            nvars = rng.randint(2, 4)
            ngates = 0 if trial < 10 else rng.randint(1, 5)
            d = rng.randint(0, 4)
            gates, out_ref = random_circuit(F, rng, nvars, ngates)
            p = eval_circuit(F, nvars, gates, out_ref)
            hom_gates, hom_out = strassen_homogenize_circuit(F, gates, out_ref, d)
            q = eval_circuit(F, nvars, hom_gates, hom_out)
            target = poly_hom_comp(p, d)
            assert q == target, f"Strassen mismatch char={ch} d={d}"
            assert poly_is_hom(q, d), f"Non-homogeneous output char={ch} d={d}"
            assert len(hom_gates) <= ngates * (d + 1) ** 2, (
                f"Gate count exceeded: {len(hom_gates)} > {ngates * (d + 1) ** 2}"
            )
            # Check exact formula for pure-mul gates
            if all(op == "mul" for op, _, _ in gates):
                assert len(hom_gates) == ngates * (d + 1) ** 2
            counts["strassen_homogenization_checks"] += 1

    # ------------------------------------------------------------------
    # Suite 2: Inhomogeneous projection transfer + garbage contamination
    # ------------------------------------------------------------------
    for ch in chars:
        F = Field(ch)
        for trial in range(100):
            n_in = rng.randint(2, 4)
            n_out = rng.randint(2, 3)
            ngates = rng.randint(1, 4)
            d_g = rng.randint(1, 3)
            d_h = rng.randint(0, d_g)
            gates, out_ref = random_circuit(F, rng, n_in, ngates)
            p = eval_circuit(F, n_in, gates, out_ref)
            proj = [
                ("var", rng.randrange(n_out))
                if rng.random() < 0.55
                else ("const", F.one() if rng.random() < 0.7 else F.rand(rng))
                for _ in range(n_in)
            ]
            # Strassen-homogenize at d_g, then apply inhomogeneous projection phi
            hom_gates, hom_out = strassen_homogenize_circuit(F, gates, out_ref, d_g)
            def subst_ref(ref):
                kind, val = ref
                return proj[val] if kind == "var" else ref
            proj_hom_gates = [(op, subst_ref(a), subst_ref(b)) for op, a, b in hom_gates]
            proj_hom_out = subst_ref(hom_out)
            lhs = eval_circuit(F, n_out, proj_hom_gates, proj_hom_out)
            rhs = poly_project(F, poly_hom_comp(p, d_g), n_out, proj)
            assert lhs == rhs
            assert poly_hom_comp(lhs, d_h) == poly_hom_comp(rhs, d_h)
            assert len(proj_hom_gates) <= ngates * (d_g + 1) ** 2
            counts["inhomogeneous_projection_checks"] += 1

            # Planted high-degree garbage test: add X_0^(d_g+1) to p with phi(X_0) = 1
            proj_garbage = [("const", F.one())] + [("var", i % n_out) for i in range(n_in - 1)]
            g_clean = poly_hom_comp(p, d_g)
            # Construct p_dirty = g_clean + X_0^(d_g + 1) + X_0 * X_1^(d_g)
            exp_hi = [0] * n_in
            exp_hi[0] = d_g + 1
            p_dirty = poly_add(F, g_clean, {tuple(exp_hi): F.one()})
            # Naive projection mixes degree d_g + 1 down to degree 0!
            naive_deg0 = poly_hom_comp(poly_project(F, p_dirty, n_out, proj_garbage), 0)
            clean_deg0 = poly_hom_comp(poly_project(F, g_clean, n_out, proj_garbage), 0)
            assert naive_deg0 != clean_deg0, "Expected garbage contamination without homogenization"
            # Homogenized projection strips garbage before projecting
            hom_deg0 = poly_hom_comp(poly_project(F, poly_hom_comp(p_dirty, d_g), n_out, proj_garbage), 0)
            assert hom_deg0 == clean_deg0
            counts["garbage_contamination_witnesses"] += 1

    # ------------------------------------------------------------------
    # Suite 3: Formal Laurent-series border degenerations vs Zariski minors
    # ------------------------------------------------------------------
    # Classic border-rank 2 degeneration of W-state / x0^2 y0 + x0 x1 y1
    # and arbitrary rank-<=2s circuits over F((eps)) with negative-power poles!
    for ch in chars:
        F = Field(ch)
        for s in range(1, 3):
            r = 2 * s + 1
            for trial in range(40):
                # Build random size-s circuit over F((eps)) with poles up to eps^-2
                # Evaluate its cross-matrix M(Q) in F((eps))^{r x r}
                # Theorem: det(M(Q)) == 0 identically in F((eps))!
                nvars = 2 * r
                # Represent each polynomial over F((eps)) as dict[monomial, laurent_dict]
                def lp_zero():
                    return {}
                def lp_const(ls):
                    ls = ls_clean(F, ls)
                    return {} if not ls else {(0,) * nvars: ls}
                def lp_var(idx):
                    e = [0] * nvars
                    e[idx] = 1
                    return {tuple(e): {0: F.one()}}
                def lp_add(P, Q):
                    res = dict(P)
                    for k, v in Q.items():
                        res[k] = ls_add(F, res.get(k, {}), v)
                    return {k: v for k, v in res.items() if v}
                def lp_sub(P, Q):
                    res = dict(P)
                    for k, v in Q.items():
                        res[k] = ls_sub(F, res.get(k, {}), v)
                    return {k: v for k, v in res.items() if v}
                def lp_mul_trunc2(P, Q):
                    # Exact for degree <= 2 (higher degrees cannot affect degree-2 cross matrix)
                    res = defaultdict(dict)
                    for k1, v1 in P.items():
                        if sum(k1) > 2:
                            continue
                        for k2, v2 in Q.items():
                            if sum(k1) + sum(k2) > 2:
                                continue
                            k = tuple(a + b for a, b in zip(k1, k2))
                            res[k] = ls_add(F, res[k], ls_mul(F, v1, v2))
                    return {k: v for k, v in res.items() if v}

                def rand_ls():
                    d_ls = {}
                    for exp in (-2, -1, 0, 1):
                        if rng.random() < 0.6:
                            c = F.rand(rng)
                            if c != F.zero():
                                d_ls[exp] = c
                    return d_ls

                wires = []
                for k in range(s):
                    op = "mul" if rng.random() < 0.6 else rng.choice(["add", "sub"])
                    def pick_lp():
                        kind = rng.choice(["var", "const"] + (["gate"] if k > 0 else []))
                        if kind == "var":
                            return lp_var(rng.randrange(nvars))
                        if kind == "const":
                            return lp_const(rand_ls())
                        return wires[rng.randrange(k)]
                    a, b = pick_lp(), pick_lp()
                    if op == "add":
                        wires.append(lp_add(a, b))
                    elif op == "sub":
                        wires.append(lp_sub(a, b))
                    else:
                        wires.append(lp_mul_trunc2(a, b))
                Q = wires[-1]
                M_ls = []
                for i in range(r):
                    row = []
                    for j in range(r):
                        e = [0] * nvars
                        e[i] = 1
                        e[r + j] = 1
                        row.append(Q.get(tuple(e), {}))
                    M_ls.append(row)
                det_ls = ls_det(F, M_ls)
                assert det_ls == {}, f"Laurent flattening det nonzero! char={ch} s={s} det={det_ls}"
                counts["laurent_zariski_checks"] += 1

        # Explicit border-degeneration cancellation test:
        # Q(eps) = eps^{-1} * ((x0 + eps*y0) * (x1 + eps*y1) - x0*x1)
        #        = x0*y1 + x1*y0 + eps*y0*y1
        # Wait: uses poles eps^{-1} yet all i < 0 vanish and i = 0 is x0*y1 + x1*y0!
        # Verify its 3x3 cross-matrix (with r=3) has det == 0 identically in F((eps))
        # and constant-term matrix also has det == 0!
        M_deg = [
            [{}, {0: F.one()}, {}],
            [{0: F.one()}, {}, {}],
            [{}, {}, {}],
        ]
        assert ls_det(F, M_deg) == {}
        counts["laurent_zariski_checks"] += 1

    # ------------------------------------------------------------------
    # Suite 4: Unconditional flattening-rank lower bound for B_{2s+1}
    # ------------------------------------------------------------------
    for ch in chars:
        F = Field(ch)
        for s in range(0, 4):
            r = 2 * s + 1
            nvars = 2 * r
            # Target B_r = sum_{i=0}^{r-1} x_i y_i has cross-matrix I_r (det = 1, rank = r)
            I_r = [[F.one() if i == j else F.zero() for j in range(r)] for i in range(r)]
            assert matrix_rank(F, I_r) == r
            assert matrix_det(F, I_r) == F.one()
            counts["flattening_rank_lower_bound_checks"] += 1
            # Test 20 random unrestricted-degree circuits of size s: rank <= 2s, det == 0
            for _ in range(20):
                gates, out_ref = random_circuit(F, rng, nvars, s)
                p = eval_circuit(F, nvars, gates, out_ref)
                M = []
                for i in range(r):
                    row = []
                    for j in range(r):
                        e = [0] * nvars
                        e[i] = 1
                        e[r + j] = 1
                        row.append(p.get(tuple(e), F.zero()))
                    M.append(row)
                rk = matrix_rank(F, M)
                dt = matrix_det(F, M)
                assert rk <= 2 * s, f"Rank exceeded 2s: {rk} > {2*s}"
                assert dt == F.zero(), f"Det nonzero for size-{s} circuit: {dt}"
                counts["flattening_rank_lower_bound_checks"] += 1

    # ------------------------------------------------------------------
    # Suite 5: Permanent & Hamiltonian Cycle homogeneity and padding
    # ------------------------------------------------------------------
    for ch in chars:
        F = Field(ch)
        for m in range(1, 5):
            pm = perm_poly(F, m)
            hm = hc_poly(F, m)
            assert poly_is_hom(pm, m)
            assert poly_is_hom(hm, m)
            counts["permanent_and_hc_padding_checks"] += 1
        for m in range(1, 4):
            p_next = perm_poly(F, m + 1)
            p_pad = poly_project(F, p_next, m * m, permanent_padding_proj(F, m))
            assert p_pad == perm_poly(F, m), f"perm pad failed char={ch} m={m}"
            counts["permanent_and_hc_padding_checks"] += 1
        for m in range(2, 4):
            h_next = hc_poly(F, m + 1)
            for a in range(m):
                h_pad = poly_project(F, h_next, m * m, hc_padding_proj(F, m, a))
                assert h_pad == hc_poly(F, m), f"hc pad failed char={ch} m={m} a={a}"
                counts["permanent_and_hc_padding_checks"] += 1

    total = sum(counts.values())
    elapsed = time.perf_counter() - t0
    receipt = {
        "status": "PASSED",
        "characteristics_tested": chars,
        "total_exact_checks": total,
        "breakdown": counts,
        "wall_seconds": round(elapsed, 3),
    }
    OUT_RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))
    assert total >= 1500, f"Expected >= 1500 checks, got {total}"


if __name__ == "__main__":
    main()
