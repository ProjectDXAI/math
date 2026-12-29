# Paper XLII: Specification, Non-Vacuity, Definition-Body, and Sharded-Kernel Audit of the 37,779-Line `constantterm/gln` Langlands Challenge with Bare-Kernel Lean 4 Cores

**Author:** T.J. Barton (DX Research Group, ORCID `0009-0002-1182-9992`)  
**Identifier:** [`hexagon:2612.11274`](https://hexagonmath.org/abs/2612.11274)

## Attribution and scope

All credit for the `constantterm/gln` Lean 4.34.1 repository (`129,496` files, `18,164,373` lines) and `Challenge.lean` (`37,779` lines) belongs to the `constantterm/gln` authors (`https://github.com/constantterm/gln`). All credit for the two-machine MIT verification run and artifacts belongs to Andrew V. Sutherland (`https://math.mit.edu/~drew/gln/`). Zero source files from `constantterm/gln` are redistributed here.

This package provides three verified artifacts:

1. **Static, definition-body, and non-vacuity audit of `Challenge.lean` (`37,779` lines) and `comparator.json` (`3,858` obligations):**
   - `certificates/constantterm_gln_challenge_spec_audit.json` (schema `2.0`)
   - `verifiers/verify_constantterm_gln_challenge_spec.py` (`12,441` deterministic assertions including adversarial certificate-corruption negative controls and live `con-ron` sharding tests)
   - Audits the single `import Mathlib` (`v4.34.1`), zero `axiom`/`opaque`/`unsafe`/`@[extern]`/`@[implemented_by]` escapes, exact `3,858 = 29 + (487 + 5) + 3,337` obligation partition across `643` `new_file` barriers (`516 = 29 + 487` literal `sorry` tokens plus `5` derived non-`sorry` obligations), three-block `namespace Results` explicit instance-suppression profile `[0, 2, 0]` across all `916` `attribute [-instance]` lines, lexical root hygiene for `_root_.RiemannHypothesis` and `27` tested finite Cartan matrices (`125` coordinates), all `29` `Results.*` theorems (`24` primary statements with `251` lexical and `211` outer `∧`-conjuncts plus `5` pure `type_of%` rollups across `10` ordered edges onto `8` primaries), `10` non-vacuity chains (`NV1` to `NV10`), and definition-body safeguards across `RiemannHypothesis`, `ZeroModP`, `PointsAreZeros` (`y^2 = x^3 - x`), `Shtukas`, `PeriodRings`, `SL_2` 9-elementary-factor idèle pivoting, and Saito-Kurokawa `Sp_4` sharpness.

2. **Zero-trust `lean4export` NDJSON DAG-cone sharders for `con-ron --verified --compare`:**
   - `verifiers/shard_lean4export_ndjson.py` (standard-library Python reference sharder)
   - `verifiers/con_ron_ndjson_sharder.cpp` (streaming C++20 sharder using `13` bytes per `Expr` node, `< 20 GB` peak RAM on `1.5e9`-expression exports)
   - Partitions `comparator.json` target obligations into dependency-closed `(Challenge_k.ndjson, Solution_k.ndjson)` shard pairs purely on an air-gapped verification server so `con-ron --verified --compare` stays below its `2^30` `Expr` arena ceiling without invoking `--constant`.

3. **Ten standalone zero-explicit-import, empty-axiom (`[]`) Lean 4.37.1 leaves (`1,489` active lines, max `199 <= 250`, `30` exported theorems, certified across 5 checkers):**
   - `Challenge29DAGAndNonVacuityAudit.lean` (`125` active lines, `3` theorems)
   - `SelbergWeylRhoLaplaceAndMaassHolomorphic.lean` (`145` active lines, `2` theorems)
   - `ChevalleySplitIwahoriAndAdelicPivot.lean` (`199` active lines, `5` theorems)
   - `PCurvatureHigherMatrixAndKatzContraction.lean` (`114` active lines, `3` theorems)
   - `FontaineMazurWeightsAndAnabelianDichotomy.lean` (`186` active lines, `3` theorems)
   - `ShtukaModularRankAndCupQuaternionicDuality.lean` (`155` active lines, `3` theorems)
   - `GrothendieckKatzFGSpreadAndMatrixLiePCurvature.lean` (`164` active lines, `2` theorems)
   - `NdjsonDagConeShardingAndArthurTemperedGap.lean` (`166` active lines, `3` theorems)
   - `SatoTateChebyshevAndArthurRankOneGap.lean` (`125` active lines, `3` theorems)
   - `JordanBlockPCurvatureSingleZeroCriterion.lean` (`110` active lines, `3` theorems)

## Reproduce verification

```bash
python3 -O verifiers/verify_constantterm_gln_challenge_spec.py
python3 -O verifiers/verify_multikernel.py --filter constantterm_gln_challenge_spec_audit
```
