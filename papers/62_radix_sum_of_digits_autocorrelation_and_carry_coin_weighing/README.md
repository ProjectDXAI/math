# Paper LXII: Sharp Modular Sum-of-Digits Autocorrelation, Odd-Even Radix Parity Bifurcation, Super-Linear Carry Coin-Weighing Capacity, and Programmable Carry-Runway Tomography

- **Author:** T.J. Barton (DX Research Group, DXRG Inc., ORCID `0009-0002-1182-9992`)
- **HexagonMath Preprint:** [`hexagon:2701.01287`](https://hexagonmath.org/abs/2701.01287)
- **Files:** `main.tex`, `main.pdf`
- **Pure-Stdlib Offline Verifier:** `../../verifiers/verify_radix_popcount_carry_coin_weighing.py` (`7,477` checks in `1.62s`, `python3 -O` safe)
- **Verification Receipt:** `../../verifiers/radix_popcount_carry_coin_weighing_receipt.json`
- **5-Checker Lean 4.37.1 Bundle:** `../../lean_bundle/radix_popcount_carry_coin_weighing/` (`8` standalone zero-import leaves, `1,552` active non-comment lines, max leaf `248 <= 250`, `23` exported theorems, `113` total theorems, `1,739` `con-leche` declarations, literal `[]` empty axiom footprint across `lean 4.37.1`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`)

## Summary of results

1. **Exact modular digit-sum second moments and odd-even radix parity bifurcation (Theorems 2.1 and 2.2):** For every integer radix `b >= 2` and dimension `d >= 1`, peeling the top base-`b` digit cancels the cross term identically on `Z / b^d Z` and reduces `E[(S_b(v) - S_b((v + w) mod b^d))^2]` to an explicit nonnegative prefix walk. Solving the Bellman equation over `w in Z / b^d Z` uncovers a sharp parity split across bases:
   - For every odd radix `b = 2m + 1 >= 3`, the midpoint repunit `w* = (b^d - 1) / 2` attains `((b^2 - 1) / 4) * d` with zero boundary defect and exact minimum autocorrelation `-1/2` for all `d >= 1`.
   - For every even radix `b = 2m >= 2`, straddling `b / 2` forces an alternating ping-pong shift `(m, m - 1, m, m - 1, ...)_b` with exact value `(b * (b^2 + b - 2) / (4 * (b + 1))) * d + (b^2 / (2 * (b + 1)^2)) * (1 - (-1)^d / b^d)` and asymptotic minimum autocorrelation `-1/2 + 3 / (2 * (b + 1)^2)` (`-1/3` at `b = 2`, `-11/25 = -0.44` at `b = 4`).
   - At `b = 2`, a single carry query attains `8/3 = 2.6667x` the maximum variance `d / 4` of any linear `{0, 1}` spring-scale query `v . w` (Corollary 2.3).
2. **Super-linear finite-`Q` carry coin-weighing and non-adaptive lower bound (Theorems 3.1 to 3.3):** We prove universal carry-complement duality `kappa_0(v, w) + kappa_1(~v, ~w) = d` and certify in the bare Lean 4 kernel via radix-trie exhaustion across all `5,005` distinct 4-bit column matrices that `D_linear(4) = 5` (`32` states), whereas `4` non-adaptive carry queries `[89, 99, 20, 78]` separate all `2^7 = 128` 7-bit vectors (`D_carry(4) >= 7`, `4x` state capacity) and `5` non-adaptive carry queries `[436, 127, 80, 154, 359]` separate all `2^9 = 512` 9-bit vectors (`D_carry(5) >= 9 > 8 = D_linear(5)`, `2x` state capacity). Clamping per-query entropy via our `(2/3) d` variance ceiling proves `Q_nonadapt >= (2 - o(1)) d / log_2 d`.
3. **Carry-firewall linearization, programmable complementary runways, and factor-of-2 adaptive separation (Theorems 4.1 to 4.3):** Simultaneous zero bits `(v_f, w_f) = (0, 0)` extinguish incoming carry cascades, converting `M` firewall-isolated blocks into the exact weighted spring-scale sum `sum_m (r_m + 1) * (x_m && sel_m)`. Combining block firewall placement with dense `2^k x (k * 2^(k - 1) + 1)` Lindstrom matrices reconstructs `v in {0, 1}^d` in `(2 + o(1)) d / log_2 d` queries (`0.3837` queries/bit at `d = 16,384`). Programming `w_i = ~v_i` across already-decoded bits turns arbitrary known regions into lossless carry-propagation runways; multiplexing `R = (1 - o(1)) log_2 d` sliding superincreasing heads achieves worst-case deterministic adaptive complexity `(1 + o(1)) d / log_2 d` (`0.2811` queries/bit at `d = 16,384`), proving an asymptotic factor-of-2 adaptive advantage absent from classical `{0, 1}` coin weighing.

## Reproduction

```bash
python3 -O verifiers/verify_radix_popcount_carry_coin_weighing.py
python3 -O verifiers/verify_multikernel.py --filter radix_popcount_carry_coin_weighing
```
