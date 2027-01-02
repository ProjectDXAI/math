# Paper LXIII: Lossless Difference Pyramids, Polynomial-Conditioned Butterflies, and Linear-Time Geodesic Haar Lifting on Non-Abelian Symmetric Spaces

- **Author:** T.J. Barton (DX Research Group, DXRG Inc., ORCID `0009-0002-1182-9992`)
- **HexagonMath Preprint:** [`hexagon:2701.01312`](https://hexagonmath.org/abs/2701.01312)
- **Files:** `main.tex`, `main.pdf`
- **Pure-Stdlib Offline Verifier:** `../../verifiers/verify_nonabelian_symmetric_space_butterflies.py` (`572` checks in `0.13s`, `python3 -O` safe)
- **Verification Receipt:** `../../verifiers/nonabelian_symmetric_space_butterflies_receipt.json`
- **5-Checker Lean 4.37.1 Bundle:** `../../lean_bundle/nonabelian_symmetric_space_butterflies/` (`4` standalone zero-import leaves, `829` active non-comment lines, max leaf `244 <= 250`, `13` exported theorems, `70` total theorems, `775` `con-leche` declarations, literal `[]` empty axiom footprint across `lean 4.37.1`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`)

## Summary of results

1. **Necessary and sufficient left-involutive magma characterization and symmetry dichotomy (Theorems 2.1 and 2.2):** Over any set `M` with a binary operation `op : M x M -> M`, the apex-edge difference pyramid `S_op : M^d -> M^d` satisfies `S_op(S_op(v)) = v` for all `d >= 1` and `v in M^d` if and only if `op a (op a b) = b` for all `a, b in M` (requiring zero commutativity, associativity, or idempotence). Transformations leaving `op` invariant (`op (tau a) (tau b) = op a b`) localize exclusively to apex coordinate `0`, whereas magma homomorphisms (`phi (op a b) = op (phi a) (phi b)`, including left and right translations on `(G, a * b^(-1) * a)`, Riemannian isometries, and `GL(n)`-congruence `P -> Q * P * Q^T` on `SPD(n)`) act equivariantly across all levels.
2. **Universal tangent differential `2 da - db` and the `3^(d - 1)` vs `3^k = d^(log_2 3)` conditioning dichotomy (Theorems 3.1 and 3.2):** Differentiating `p op p = p` and `a op (a op b) = b` with geodesic reversal `D_2 = -I` forces `d(op)_{(p,p)}[da, db] = 2 da - db` of step norm `3`. On `(Z, 2a - b)`, sequential `S_{2a-b}` amplifies unit inputs in `{-1, +1}^d` to exact worst-case magnitude `3^(d - 1)` on alternating `[+1, -1, +1, -1, ...]` (exceeding IEEE-754 `float64` precision by `d = 35` and reaching `3^63 ~ 1.14e30` at `d = 64`). Our stage-reversed Non-Abelian Butterfly `B_op^(k)` achieves exact two-sided bijectivity over every left-involutive magma in `(1/2) d log_2 d` reflections with circuit depth `k = log_2 d` and sharp linearized norm `3^k = d^(log_2 3)`, attained on the Prouhet-Thue-Morse sequence `(-1)^pop(i)`.
3. **Linear-time `O(d)` decimated geodesic Haar lifting with constant depth-1 forward conditioning (Theorem 4.1):** Recursing strictly on un-differenced even subsamples gives a decimated Geodesic Haar transform `H_op^(k)` that is an exact bijection over every left-involutive magma, executes in `2^k - 1 = d - 1` reflections, and bounds the forward nesting depth of every multi-scale output across all `k` scales by `<= 1` (uniform forward linearized norm `3` independent of `d`). In IEEE-754 `float64` benchmarks at `d = 64`, sequential `S_op` suffers total singular overflow on both `SO(3)` and `SPD(3)` (collapsing already at `d = 8` on `SPD(3)`), whereas `B_op^(6)` (`1.03e-14` on `SO(3)`, `2.03e-14` on `SPD(3)`) and `H_op^(6)` (`4.73e-15` on `SO(3)`, `9.02e-15` on `SPD(3)` in `3x` fewer reflections) preserve 14-to-15-digit machine accuracy.

## Reproduction

```bash
python3 -O verifiers/verify_nonabelian_symmetric_space_butterflies.py
python3 -O verifiers/verify_multikernel.py --filter nonabelian_symmetric_space_butterflies
```
