# Paper XLII: Specification, Non-Vacuity, and Trust-Boundary Audit of the 37,779-Line `constantterm/gln` Langlands Challenge with Bare-Kernel Lean 4 Cores

**Author:** T.J. Barton (DX Research Group, ORCID `0009-0002-1182-9992`)  
**Identifier:** [`hexagon:2612.11274`](https://hexagonmath.org/abs/2612.11274)

## Attribution and Scope

All credit for the `constantterm/gln` Lean 4.34.1 repository (`129,496` files, `18,164,373` lines) and `Challenge.lean` (`37,779` lines) belongs to Constant Term LLC (`https://github.com/constantterm/gln`), and all credit for the two-machine MIT verification run and artifacts belongs to Andrew V. Sutherland (`https://math.mit.edu/~drew/gln/`). Zero source files from `constantterm/gln` are redistributed here.

This package separates two verified artifacts:

1. **Full-file static, semantic, and non-vacuity audit of `Challenge.lean` (`37,779` lines) and `comparator.json` (`3,858` obligations):**
   - `certificates/constantterm_gln_challenge_spec_audit.json`
   - `verifiers/verify_constantterm_gln_challenge_spec.py` (`14,545` deterministic checks in `0.14s`)
   - Verifies single `import Mathlib` (`v4.34.1`), `0` `axiom`/`opaque`/`unsafe`/`@[extern]`/`@[implemented_by]` escapes, exact `3,858 = 29 + 492 + 3,337` obligation decomposition across `643` `new_file` blocks, strict containment of `916/916` `attribute [-instance]` commands inside closed `section ... end` blocks (`0` active in `Results.*`), unshadowed `_root_.RiemannHypothesis` and `Matrix.IsFiniteCartan`, all `29` `Results.*` theorems (`24` primary / `251` clauses + `5` `type_of%` rollups / `10` conjuncts), `10` embedded non-vacuity witnesses (`NV1` to `NV10`, including the `SigmaFinite` vs `IsProbabilityMeasure` infinite-covolume guard on `GL_n`), and five exact specification scope boundaries.

2. **Five standalone zero-explicit-import, empty-axiom (`[]`) Lean 4.37.1 leaves (`668` active lines, max `186 <= 250`, `15` exported theorems):**
   - `lean_bundle/constantterm_gln_challenge_spec_audit/Challenge29DAGAndNonVacuityAudit.lean` (`107` active lines, `3` theorems)
   - `lean_bundle/constantterm_gln_challenge_spec_audit/SelbergWeylRhoLaplaceAndMaassHolomorphic.lean` (`145` active lines, `2` theorems)
   - `lean_bundle/constantterm_gln_challenge_spec_audit/ChevalleySplitIwahoriAndAdelicPivot.lean` (`116` active lines, `4` theorems)
   - `lean_bundle/constantterm_gln_challenge_spec_audit/PCurvatureHigherMatrixAndKatzContraction.lean` (`114` active lines, `3` theorems)
   - `lean_bundle/constantterm_gln_challenge_spec_audit/FontaineMazurWeightsAndAnabelianDichotomy.lean` (`186` active lines, `3` theorems)

## Reproduce Verification

```bash
python3 -O verifiers/verify_constantterm_gln_challenge_spec.py
python3 -O verifiers/verify_multikernel.py --filter constantterm_gln_challenge_spec_audit
```
