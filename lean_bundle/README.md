# Zero-Import Bare-Kernel Lean 4 Formalizations (`lean_bundle/`)

Every `.lean` file in this directory tree contains zero `import` lines, zero Mathlib dependencies, zero `sorryAx`, zero custom axioms, and zero `native_decide` / `Lean.ofReduceBool`. All `50` modules (`68,667` lines, `5,702` exported theorems) replay independently across **four Lean 4.37.1 kernels** (`lean`, `leanchecker-paranoid`, `con-leche --verified`, and `nanoda_bin`) via [`../verifiers/verify_multikernel.py`](../verifiers/verify_multikernel.py).

## Directory Layout (4-Kernel Transitive Axiom Audit)

| Location | Paper | Modules | Lines | Exported Theorems | Full Transitive `leanexport` / `nanoda_bin` Axiom Footprint |
| :--- | :--- | :---: | :---: | :---: | :--- |
| `lean_bundle/*.lean` | [Paper I](../papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) (Elliptic syzygies, doubling towers, tensor ranks) | 7 | `17,048` | `1,223` | `2/7` strict `[]` (`DXRG_Flagship_ZeroAxiom_Core`, `ProofSigned`); `5/7` standard prelude axioms only |
| [`companions/`](companions/) | [Paper I](../papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) (12-mul resultants, `< 2^{0.3400 n}` subset-sum, $2B$ moments, Thue-Morse) | 4 | `8,913` | `809` | `3/4` strict `[]`; `MorseWidth.lean` touches `Classical.choice` only |
| [`plucker_channels/`](plucker_channels/) | [Paper II](../papers/02_plucker_channels_and_lcp/main.pdf) (26-mul $\mathrm{Res} _ {4,4}$, dynamical channels, Rank-2 Cauchy-Loewner HLCP) | 3 | `5,978` | `600` | `2/3` strict `[]`; `PluckerQuarticAndDicksonChannels.lean` touches `Classical.choice` in a helper decl |
| [`coalescence_tomography/`](coalescence_tomography/) | [Paper III](../papers/03_coalescence_fibring_and_tomography/main.pdf) (Harmonic coalescence, Shannon-Kingman duality, mod $2j$ rings, tomography) | 4 | `11,133` | `1,130` | **`100%` (`4/4` modules, `1,130/1,130`) literal empty `[]`** |
| [`elliptic_hgm_kirillov/`](elliptic_hgm_kirillov/) | [Paper VI](../papers/06_g18_elliptic_characters_hgm_kirillov/main.pdf) ($G _ {18}$ cubic characters & genus-2, Halphen-Gauss-Manin $p$-curvature, 1D affine Kirillov) | 3 | `3,239` | `165` | **`100%` (`3/3` modules, `165/165`) literal empty `[]`** |
| [`crypto_notes_complements/`](crypto_notes_complements/) | [Paper VII](../papers/07_finite_scale_complements_crypto_notes/main.pdf) (CF mod-mul, above-$W^2$ Poisson dual, Border-VBP / folding, secondary exponents, 9-AND $\mathbb{F} _ 2$ $\mathrm{Res} _ {3,3}$) | 3 | `1,533` | `136` | **`100%` (`3/3` modules, `136/136`) literal empty `[]`** |
| [`sec1_circuit_and_p13/`](sec1_circuit_and_p13/) | [Paper VIII](../papers/08_perverse_x4_p_one_third_and_sec1_circuit_bounds/main.pdf) (Mauduit-Rivat Riesz, `SEC1` $\mathsf{AC}^0$/$\mathsf{TC}^0$/ROBP, half-cosine pruning, perverse $\mathcal{X} _ 4$ $p^{1/3}$ & $S _ 6/S _ {6/5}$ $N^{1/6}$) | 1 | `1,505` | `90` | **`100%` (`1/1` module, `90/90`) literal empty `[]`** |
| [`variational_kangaroo_jump_oracle/`](variational_kangaroo_jump_oracle/) | [Paper IX](../papers/09_variational_rejection_kangaroo_and_jump_oracle/main.pdf) ($m=2$ involution, Karamata $C _ k$, Bellman `Var-SOTA-F`, `EllipticJumpOracle`, $\omega$-folded $X^3$, tropical/Padé/Kani barriers) | 1 | `1,597` | `78` | **`100%` (`1/1` module, `78/78`) literal empty `[]`** |
| [`parseval_pell_gf2/`](parseval_pell_gf2/) | [Paper X](../papers/10_nonhomomorphic_parseval_pell_and_gf2_loci/main.pdf) (Absorbed-target Parseval duality, universal `CRing` $K _ 3$ halving & radix-3 Pell, zero-known-bit $\mathbb{F} _ 2$ subgroup search) | 3 | `1,534` | `130` | **`100%` (`3/3` modules, `130/130`) literal empty `[]`** |
| [`border_ideals_elliptic_tc0/`](border_ideals_elliptic_tc0/) | [Paper XI](../papers/11_border_circuit_ideals_and_logfree_elliptic_tc0/main.pdf) (Non-natural $\overline{\mathcal{V} _ m}$ root-defect ideals, 3-branch deep slack, 2D $\sqrt{\mathrm{dVP}}$ log-removal, effective Katz-2001 $N^{1/6}$ floors, Gauss-sum subgroup & Kronecker spike collapse) | 5 | `1,213` | `132` | **`100%` (`5/5` modules, `132/132`) literal empty `[]`** |
| [`zeta_cocycle_nonabelian_rigidity/`](zeta_cocycle_nonabelian_rigidity/) | [Paper XII](../papers/12_zeta_cocycle_kangaroo_nonabelian_rigidity/main.pdf) (Weierstrass zeta Cauchy/Sylvester, zero-squaring `Zeta-Var-SOTA-F`/`Staged-Zeta`, non-abelian conjugation/$H _ 3$/$\varphi _ 3$, $W _ 2/W _ 3$ Witt carries, $S _ {2k}$ completion barrier) | 1 | `815` | `69` | **`100%` (`1/1` module, `69/69`) literal empty `[]`** |
| [`curve_fiber_cohomology_tower/`](curve_fiber_cohomology_tower/) | [Paper XIII](../papers/13_curve_fiber_cohomology_tower/main.pdf) (1D curve-fiber log-free $p^{5/16}$, all-$k$ $S _ {2k}$ M. Riesz, Subspace-Restricted Two-Step Degeneration, Free-Edge Stratified Vanishing, all-$r$ Minkowski-Schmidt peeling, Universal All-$r$ Compound-Isometry & Exact $e_a$ Cauchy-Binet Gate 1 live through $r=16$ (`2^{62.06}`) + Per-Index LLS HKZ live through $r=17$ (`2^{62.17}`), all-$r$ multi-pinched collision & over-rank vanishing, Partial-Freeing $Y_A/Y_B$ & Block-Freeing $Y_\Pi$, Circuit-Support Fibration, 5-Line Direct Flat-in-Box + Pointwise-$\tau$ Nested 2-Circuit-in-Box inside $H$, 100%-Strict Fixed-$X_H$ `safe2`, Zero-Jump 2-Circuit Paving $r=7$ to $14$, Zykov $K_4$-Free 4-Triangle at $2d=r$, $F_4^{\mathrm{BT}}$ 4-Circuit Paving, Zero-Row-Space-Duality Spanning-Pair Closure, Universal Coupled Kernel Injectivity, Shift-Invariant Corank-$c$ Matrix Rank, & unconditional single-$\xi$ $r=2$ to $14$ up to $p^{15/58}$ / `2^{61.79}`) | 14 | `13,527` | `1,068` | **`100%` (`14/14` modules, `1,068/1,068`) literal empty `[]`** |
| [`volterra_kangaroo_compacted_gpu/`](volterra_kangaroo_compacted_gpu/) | [Paper XIV](../papers/14_volterra_jensen_kangaroo_and_compacted_simt/main.pdf) (Exact $m=2$ conservation & Volterra-Jensen infimum $\sqrt{3\pi/8}$, mass self-consistency, list Cauchy-Schwarz, Archimedes brackets, SIMT warp-divergence vs. 3-pass compaction, diffusion-covering law) | 1 | `629` | `72` | **`100%` (`1/1` module, `72/72`) literal empty `[]`** |
| **Total** | | **50** | **`68,667`** | **`5,702`** | **`43/50` strict `[]` (`4,308` thms); `0` custom axioms, `0` `sorryAx` across `50/50`** |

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
  lean_bundle/crypto_notes_complements/*.lean \
  lean_bundle/sec1_circuit_and_p13/*.lean \
  lean_bundle/variational_kangaroo_jump_oracle/*.lean \
  lean_bundle/parseval_pell_gf2/*.lean \
  lean_bundle/border_ideals_elliptic_tc0/*.lean \
  lean_bundle/zeta_cocycle_nonabelian_rigidity/*.lean \
  lean_bundle/curve_fiber_cohomology_tower/*.lean \
  lean_bundle/volterra_kangaroo_compacted_gpu/*.lean; do
  "$LEAN_BIN" "$f"
done
```
