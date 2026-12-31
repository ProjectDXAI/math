# Paper LX: Zero-log N Fejer-Smoothed Lang-Sheaf Weil-II Obstructions, Non-Symmetric Character-Decider Fourier Influence Lower Bounds, and Multi-Summand Semaev-Coppersmith Lattice Deficits

- **Author:** T.J. Barton (DX Research Group, DXRG Inc., ORCID `0009-0002-1182-9992`)
- **HexagonMath:** [`hexagon:2612.13576`](https://hexagonmath.org/abs/2612.13576)
- **Files:** `main.tex`, `main.pdf`, `references.bib`, `main.bbl`
- **Pure-Stdlib 90-Digit Python Verifier:** `../../verifiers/verify_fejer_lang_weil_character_deciders.py` (receipt: `../../verifiers/fejer_lang_weil_character_deciders_receipt.json`, `11.89s` under `python3 -O`)
- **5-Checker Lean 4.37.1 Bundle:** `../../lean_bundle/fejer_lang_weil_character_deciders/` (3 standalone zero-import leaves, 15 exported theorems, 544 active lines, max leaf 221 lines, literal `[]` axioms across `lean 4.37.1`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`, plus planted-fault rejection via `../../verifiers/verify_multikernel.py --filter fejer_lang_weil_character_deciders`)

## Summary of results

This paper proves three unconditional algebraic-geometric and lattice-complexity obstructions for bounded-interval elliptic-curve filters and decompositions, with concrete 90-digit evaluation on `secp256k1` at `L = 2^139`.

1. **Zero-log N Fejer-smoothed Lang-sheaf Weil-II obstruction (Theorems 2.1 and 2.2):** Applies Grothendieck-Ogg-Shafarevich and Deligne's Weil II to Lang-isogeny sheaves twisted by multiplicative characters of order `h` with `gcd(h, N) = 1`, accounting explicitly for unramified zeros and poles including 2-torsion points. Smoothing an arc of length `L` with the nonnegative discrete Fejer triangle kernel `w_M` (`M = floor(L / 2)`) removes the Polya-Vinogradov `log N` loss (`36.958x` or `+5.2078` bits sharper on `secp256k1`), ruling out every polynomial cyclotomic cover of degree `d <= 511` and every rational cover of degree `d <= 255` at `L = 2^139`. Full-group Bluestein FFTs over all `27,583` Lang characters on `H = 8` verify `16/16` suites up to `99.90%` of the exact Weil ceiling.
2. **Non-symmetric character-decider Fourier influence bounds and backtracking thresholds (Theorems 3.1 and 3.2):** Shows that the multilinear extension of any Boolean character decider `B` stays in `[0, 1]` at zero coordinates and proves unconditional lower bounds on its weighted Fourier `L_1`-influence `I_wt(B)` in both uniform-hypercube and curve-intrinsic false-positive models, excluding signed and unsigned `AND_t` for all `t <= 1023` on `secp256k1`. Analyzing the exact `2 x 2` branching matrix separates two-sided child testing (sub-rho iff `delta < 1 / sqrt(2)`, forcing `I_wt(B) > 149.9613`, and polynomial time iff `delta <= 1/2`, forcing `I_wt(B) >= 256.0`) from single-half asymmetric testing (sub-rho iff `delta < sqrt(2) - 1`, forcing `I_wt(B) > 299.9226`).
3. **Sparse trinomial exclusion and exponential Semaev-Coppersmith deficits (Proposition 4.1, Theorems 4.2 and 4.3):** Evaluates the Kelley-Owen trinomial root bound on `secp256k1` to `2^128` exactly (`11.0000` bits below `L = 2^139`). Extending Paper XXIX (`hexagon:2612.10390`), proves strict finite-`m` suboptimality `< 1/6` on the `(x_1, x_2)` box of `S_3`, strict degradation for every positive extra shift `tau > 0` on `S_3(e_1, e_2)`, direct `S_4` Sylvester-resultant verification, and the exact all-`m` hypercube Jochemsz-May deficit ratio `(m + 1) 2^(m - 2)` relative to the `1/m` existence floor (`3x`, `8x`, `20x`, `48x`, and `112x` for `S_3` through `S_7`).

## Reproducing the verification

```bash
python3 -O verifiers/verify_fejer_lang_weil_character_deciders.py
python3 -O verifiers/verify_multikernel.py --filter fejer_lang_weil_character_deciders
```
