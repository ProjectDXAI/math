# Zero-Import Bare-Kernel Lean 4 Formalizations (`lean_bundle/`)

Every `.lean` file in this directory tree contains zero `import` lines, zero Mathlib dependencies, zero `sorryAx`, zero custom axioms, and zero `native_decide` / `Lean.ofReduceBool`. All `24` modules (`47,847` lines, `4,063` exported theorems) replay independently across **four Lean 4.37.1 kernels** (`lean`, `leanchecker-paranoid`, `con-leche --verified` in `2.99s`, and `nanoda_bin` in `6.83s`) in `142.39s` total via [`../verifiers/verify_multikernel.py`](../verifiers/verify_multikernel.py).

## Directory Layout (4-Kernel Transitive Axiom Audit)

| Location | Paper | Modules | Lines | Exported Theorems | Full Transitive `leanexport` / `nanoda_bin` Axiom Footprint |
| :--- | :--- | :---: | :---: | :---: | :--- |
| `lean_bundle/*.lean` | [Paper I](../papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) (Elliptic syzygies, doubling towers, tensor ranks) | 7 | `17,048` | `1,223` | `2/7` strict `[]` (`DXRG_Flagship_ZeroAxiom_Core`, `ProofSigned`); `5/7` standard prelude axioms only |
| [`companions/`](companions/) | [Paper I](../papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) (12-mul resultants, `< 2^{0.3400 n}` subset-sum, $2B$ moments, Thue-Morse) | 4 | `8,913` | `809` | `3/4` strict `[]`; `MorseWidth.lean` touches `Classical.choice` only |
| [`plucker_channels/`](plucker_channels/) | [Paper II](../papers/02_plucker_channels_and_lcp/main.pdf) (26-mul $\mathrm{Res} _ {4,4}$, dynamical channels, Rank-2 Cauchy-Loewner HLCP) | 3 | `5,978` | `600` | `2/3` strict `[]`; `PluckerQuarticAndDicksonChannels.lean` touches `Classical.choice` in a helper decl |
| [`coalescence_tomography/`](coalescence_tomography/) | [Paper III](../papers/03_coalescence_fibring_and_tomography/main.pdf) (Harmonic coalescence, Shannon-Kingman duality, mod $2j$ rings, tomography) | 4 | `11,133` | `1,130` | **`100%` (`4/4` modules, `1,130/1,130`) literal empty `[]`** |
| [`elliptic_hgm_kirillov/`](elliptic_hgm_kirillov/) | [Paper VI](../papers/06_g18_elliptic_characters_hgm_kirillov/main.pdf) ($G _ {18}$ cubic characters & genus-2, Halphen-Gauss-Manin $p$-curvature, 1D affine Kirillov) | 3 | `3,239` | `165` | **`100%` (`3/3` modules, `165/165`) literal empty `[]`** |
| [`crypto_notes_complements/`](crypto_notes_complements/) | [Paper VII](../papers/07_finite_scale_complements_crypto_notes/main.pdf) (CF mod-mul, above-$W^2$ Poisson dual, Border-VBP / folding, secondary exponents, 9-AND $\mathbb{F} _ 2$ $\mathrm{Res} _ {3,3}$) | 3 | `1,533` | `136` | **`100%` (`3/3` modules, `136/136`) literal empty `[]`** |
| **Total** | | **24** | **`47,847`** | **`4,063`** | **`17/24` strict `[]` (`2,669` thms); `0` custom axioms, `0` `sorryAx` across `24/24`** |

## Replay Commands

From the repository root, run `python3 verifiers/run_all.py --lean-only`, run the full 4-kernel audit `python3 -O verifiers/verify_multikernel.py`, or invoke `lean` directly:

```bash
LEAN_BIN="${LEAN:-$(command -v lean || echo ~/.elan/bin/lean)}"
for f in \
  lean_bundle/*.lean \
  lean_bundle/companions/*.lean \
  lean_bundle/plucker_channels/*.lean \
  lean_bundle/coalescence_tomography/*.lean \
  lean_bundle/elliptic_hgm_kirillov/*.lean \
  lean_bundle/crypto_notes_complements/*.lean; do
  "$LEAN_BIN" "$f"
done
```
