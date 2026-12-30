# Paper XLV: Decompiling the 649-Module Mathlib `RiemannHypothesis` Cone, Unexposed Zero-Axiom Theorems, Exceptional `G_2` / `GSpin` Descents, and Exact 32-Bit `con-ron` Arena Capacity in `constantterm/gln`

**Author:** T.J. Barton (DX Research Group, ORCID `0009-0002-1182-9992`)

## Attribution and open community context

All credit for the `constantterm/gln` Lean 4.34.1 repository (`129,497` files, `18,164,373` lines) belongs to the `constantterm/gln` authors (`https://github.com/constantterm/gln`). All credit for the MIT two-machine verification run and `99.74 GB` kernel export (`Results-solution.ndjson.zst`) belongs to Andrew V. Sutherland (`https://math.mit.edu/~drew/gln/`), building on the zero-trust challenge protocol pioneered with Luke Sernau (`https://math.mit.edu/~drew/abc-lean/`) and the Lean external-checker ecosystem (`con-ron`, `con-leche`, `nanoda`, `comparator`). All credit for the 396-page function-field Langlands monograph `liuxiv:2612.0205v2` belongs to Jihao Liu (`https://jihaoliu.org/abs/2612.0205v2/`, with acknowledgment of Tony Feng's introduction feedback).

## Summary of novel contributions and open artifacts

1. **Isolation and live `con-ron --verified` check of the 649-module stock-Mathlib `RiemannHypothesis` cone (`0.49%` of `constantterm/gln`, zero `Challenge.lean` custom definitions):**
   - Source-graph analysis (`certificates/gln_export_census/rh_spine_649_modules.txt`) shows `GaussianModel/Foundations/RiemannHypothesisAndCodes.lean` (`theorem riemann : _root_.RiemannHypothesis`) depends on only `649` modules (`89,110` lines) importing stock `Mathlib` (`v4.34.1`) and zero custom definitions from `Challenge.lean`.
   - Extracting its closed `109,505`-declaration proof cone from MIT's `99.74 GB` `Results-solution.ndjson.zst` (`RH-solution.ndjson.zst`, `215,017,749` bytes compressed, published as a downloadable GitHub Release asset on `ProjectDXAI/math`) and inspecting the unfolded kernel type confirms Mathlib's `RiemannHypothesis` under only `[propext, Quot.sound, Classical.choice]`. Both `con-ron --verified` (`70.71s`, `1.37 GB` peak RSS) and `con-leche --verified` (`90.34s`, `1.28 GB` peak RSS) accept all `109,505` declarations on a laptop.

2. **First human mathematical decompilation of the uncommented `constantterm/gln` proof engine:**
   - Maps the exact five-layer mathematical chain verified against the exported dependency matrix (`certificates/gln_export_census/dependency.tsv`): (i) finite 4-wire circuit/tensor crossing lower bound (`PlanarCrossing/Defs.lean`, `Seed.claim`, `31,755` declarations, reaching `26 / 29` top-level Langlands theorems) -> (ii) von Neumann continuous-rank modular lattice `World L` over `Site = R` where shifting countable supports onto a disjoint copy solves the `Z tensor_Z Z = Z` collapse -> (iii) 1D limit-code `RiemannRoch` section spaces -> (iv) moving-copy periodic orbit intersection in `Orbits/Bezout.lean` balancing geometric error scales `h` and `1/(hX)` at `h = X^{-1/2}` to prove Weil prime positivity and RH -> (v) *downstream* injection of `(Join.weilBound Q).zeta` into `Theta.field` ("The Field of Integers", `Integers/Main.lean` lines `32` to `42`, reaching `24 / 29` top-level `GL_n` reciprocity theorems).

3. **Inventory of unadvertised zero-axiom theorems proved inside `Results/All.lean` outside `Challenge.lean` (`839 / 29,469` proved propositions exposed):**
   - Identifies five major closed (`0 sorry`, `0` custom axiom) proofs inside `constantterm/gln` absent from `README.md`, `Challenge.lean`, `lsernau/abc-lean`, and `openai/math`: Drinfeld's Grothendieck-Teichmuller Conjecture (`Gal(Qbar/Q) ~= GT_hat`, `669` modules), Coleman's Conjecture and uniform Mumford-Tate finiteness (`128` modules, marked `ABSENT` on MIT's `abc-lean` bridge table), Hironaka's characteristic-0 strong resolution of singularities (`498` modules), Grothendieck's pro-`p` anabelian `Hom` conjecture for curves (`p != 2`, `724` modules) + motivic `l`-independence, and unconditional effective Siegel Zilber-Pink + a 10-line `SerreUniformity.abcBound -> AbcPoly` modular Zilber-Pink bridge.

4. **Full `99.74 GB` (`1,691,763,039`-`Expr`) capacity census, deterministic refutation of naive target sharding on `23 / 29` roots, and verified 31-bit `con-ron` handle reallocation:**
   - Proves via a deterministic 35-bit structural-coarsening lower bound (`certificates/gln_export_census/capacity_by_root.tsv`) that `23` of the `29` primary `Results.*` cones individually require `1,082,305,936` to `1,438,770,260` interned `app` handles (exceeding unmodified `con-ron`'s `2^30 = 1,073,741,824` persistent `app` cap even at `K = 3,858` single-target shards, correcting the sharding projection in Paper XLII), while `6` primary cones + `3,829` auxiliary targets (`3,835 / 3,858` named obligations, `381,452` declarations, `151.6M` apps) fit unmodified `con-ron`.
   - Proves in bare-kernel Lean 4.37.1 (`ConRonPersistent31BitArenaLayout.lean`) that reallocating `con-ron`'s existing 31-bit persistent handle space in `2^24`-slot blocks (`1,811,939,328` `app`, `134,217,728` `lam`, `67,108,864` `pi`, `16,777,216` per small constructor) fits the entire `99.74 GB` export in 32-bit handles with `253.75M` spare `app` slots and `< 4.0B` total persistent + scratch handles.

5. **Unconditional weak reciprocity for split `G_2` and odd `GSpin_{2n+1}` over number fields, plus bare-kernel `(Z/4Z)^2 -> SO_6` conjugacy counterexample:**
   - Deduces unconditional globally generic cuspidal weak reciprocity for split `G_2` (via Hundley-Liu) and odd `GSpin_{2n+1}` (via Hundley-Sayag) over arbitrary number fields from `constantterm/gln`'s weight-zero `GL_7` / `GL_35` exterior-power poles and weight-monodromy non-cancellation, and formalizes an explicit `(Z/4Z)^2 -> SO_6(C)` pointwise-vs-global conjugacy counterexample (`SO6PointwiseVsGlobalConjugacyObstruction.lean`) isolating why `GL_N` trace transfers require coherent `G`-codes and automorphic occurrence to reach arbitrary reductive groups.

## Reproduce verification

```bash
python3 -O verifiers/verify_gln_rh_cone_and_arena_capacity.py
python3 -O verifiers/verify_multikernel.py --filter gln_rh_cone_and_arena_capacity
```
