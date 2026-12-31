# Paper LIX: Order-1 Elliptic Miller Shift-Cocycles, Normalized Order-4 Invariant Laurent Jets, Multiplicative Antidifferentiation, and Exact Ward-Stange Wronskian Identities

- **Author:** T.J. Barton (DX Research Group, DXRG Inc., ORCID `0009-0002-1182-9992`)
- **HexagonMath:** [`hexagon:2612.13577`](https://hexagonmath.org/abs/2612.13577)
- **Files:** `main.tex`, `main.pdf`, `references.bib`, `main.bbl`
- **Pure-Stdlib Python Verifier:** `../../verifiers/verify_elliptic_miller_shift_cocycles.py` (receipt: `../../verifiers/elliptic_miller_shift_cocycles_receipt.json`, `16.66s` under `python3 -O`)
- **5-Checker Lean 4.37.1 Bundle:** `../../lean_bundle/elliptic_miller_shift_cocycles/` (3 standalone zero-import leaves, 16 exported theorems, 544 active lines, max leaf 240 lines, literal `[]` axioms across `lean 4.37.1`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`, plus planted-fault rejection via `../../verifiers/verify_multikernel.py --filter elliptic_miller_shift_cocycles`)

## Summary of results

This paper builds on the telescoping Miller-ratio framework of Paper XXVIII (`hexagon:2612.10325`) and proves four standalone results for oriented Riemann-Roch arc annihilators and elliptic divisibility sequences on smooth curves `y^2 = x^3 + b`.

1. **Normalized order-4 invariant Laurent jets (Theorem 2.1):** Along the translation-invariant derivation `D = 2y d/dx`, the Taylor flow `(x(t), y(t))` through `t^4` has integer polynomial coefficients and satisfies `y(t)^2 = x(t)^3 + b (mod t^5)` over every commutative ring. Storing Miller line evaluations as normalized Laurent jets `(e, c0, c1)` cancels every removable `0/0` intermediate collision without branching, including 2-torsion points and 3-torsion flex tangencies. On `E_7(F_41)` at the 3-torsion flex point `(15, 26)`, order-3 truncation drops `a_4 = 4` while order-4 is exact.
2. **Order-1 Miller shift-cocycle and interior L'Hopital law (Theorem 3.1):** Shifting the oriented arc annihilator `H_A` by `G` cancels all `L - 1` interior zeros and gives an explicit rational cocycle `R_A` of degree `L + 3` such that `H_A(P + G) / H_A(P) = c_A R_A(P)` outside the arc, `D(H_A)(P + G) / D(H_A)(P) = c_A R_A(P)` on every simple interior arc zero, and `u(P + G) - u(P) = rho_A(P)` for the logarithmic derivative `u = D(H_A) / H_A`. For `L = 2^h`, evaluating both `R_A(Q)` and `rho_A(Q)` takes `4h + 8` jet multiplications (`36` at `H = 8`, `44` at `H = 10`, and `564` on live 256-bit `secp256k1` at `L = 2^139`).
3. **High-degree distinguisher audit and multiplicative elliptic antidifferentiation (Section 4):** Exhaustive tests over all interior arc points for `H = 8, 10, 12, 14` (up to `8,191` points) and `200` planted-arc versus `200` exterior points on live 256-bit `secp256k1` show null quadratic-character statistics and full degree-2 rank `13/13`. This isolates multiplicative elliptic antidifferentiation of an `O(log L)` Miller cocycle as the core algebraic problem behind sub-square-root arc evaluation, without claiming any speedup for elliptic discrete logarithms.
4. **Ward-Stange EDS quasi-periodicity and the exact `-1` Wronskian identity (Theorems 5.1 and 5.2):** Proves and verifies `W_{qN + m} = a^{q^2} b^{qm} W_m` (`36/36` on `H = 8, 10, 12, 14` and `10/10` generic paths on live `secp256k1`) along with the exact `-1` three-point cubic Wronskian determinant identity (`30/30` per rung and `10/10` on live `secp256k1`, rejecting the erroneous `-1/2` constant).

## Reproducing the verification

```bash
python3 -O verifiers/verify_elliptic_miller_shift_cocycles.py
python3 -O verifiers/verify_multikernel.py --filter elliptic_miller_shift_cocycles
```
