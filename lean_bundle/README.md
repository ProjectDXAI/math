# Zero-Import Bare-Kernel Lean 4 Formalizations (`lean_bundle/`)

Every `.lean` file in this directory tree contains zero `import` lines, zero Mathlib dependencies, zero `sorryAx`, zero custom axioms, and zero `native_decide`. All `21` modules (`46,311` lines, `3,927` theorems) compile directly under bare `lean` (`v4.37.0` / `v4.37.1`) in roughly two minutes on a laptop CPU.

## Directory Layout

| Location | Paper | Modules | Lines | Theorems | Axiom Footprint |
| :--- | :--- | :---: | :---: | :---: | :--- |
| `lean_bundle/*.lean` | [Paper I](../papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) (Elliptic syzygies, doubling towers, tensor ranks) | 7 | `17,048` | `1,223` | `1,206` empty `[]`; `17` standard Lean prelude in `FoldCertificates.lean` |
| [`companions/`](companions/) | [Paper I](../papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) (12-mul resultants, `< 2^{0.3400 n}` subset-sum, $2B$ moments, Thue-Morse) | 4 | `8,913` | `809` | `100%` empty `[]` (`809 / 809`) |
| [`plucker_channels/`](plucker_channels/) | [Paper II](../papers/02_plucker_channels_and_lcp/main.pdf) (26-mul $\mathrm{Res} _ {4,4}$, dynamical channels, Rank-2 Cauchy-Loewner HLCP) | 3 | `5,978` | `600` | `100%` empty `[]` (`600 / 600`) |
| [`coalescence_tomography/`](coalescence_tomography/) | [Paper III](../papers/03_coalescence_fibring_and_tomography/main.pdf) (Harmonic coalescence, Shannon-Kingman duality, mod $2j$ rings, tomography) | 4 | `11,133` | `1,130` | `100%` empty `[]` (`1,130 / 1,130`) |
| [`elliptic_hgm_kirillov/`](elliptic_hgm_kirillov/) | [Paper VI](../papers/06_g18_elliptic_characters_hgm_kirillov/main.pdf) ($G _ {18}$ cubic characters & genus-2, Halphen-Gauss-Manin $p$-curvature, 1D affine Kirillov) | 3 | `3,239` | `165` | `100%` empty `[]` (`165 / 165`) |
| **Total** | | **21** | **`46,311`** | **`3,927`** | **`3,910 / 3,927` (`99.57%`) literal empty `[]`** |

## Replay Command

From the repository root, run `python3 verifiers/run_all.py --lean-only` or invoke `lean` directly:

```bash
LEAN_BIN="${LEAN:-$(command -v lean || echo ~/.elan/bin/lean)}"
for f in \
  lean_bundle/*.lean \
  lean_bundle/companions/*.lean \
  lean_bundle/plucker_channels/*.lean \
  lean_bundle/coalescence_tomography/*.lean \
  lean_bundle/elliptic_hgm_kirillov/*.lean; do
  "$LEAN_BIN" "$f"
done
```
