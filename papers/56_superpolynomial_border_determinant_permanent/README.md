# Super-quartic and superpolynomial border determinantal, border ABP, and formula lower bounds for the permanent and exponent-dependent principal permanents in Lean 4

## Overview

This directory contains the manuscript (`main.tex`, `main.pdf`), bibliography (`references.bib`), and verification metadata for our border determinantal permanent complexity study:

1. `BorderPermanentSuperpolyChallenge.lean` and `Front2Solution` (`OAI.PermanentBorder.GridJet`, `Lean v4.34.1`, `Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612` plus `openai/math` `0364b3e06d1c3b91`), verified across `con-leche --verified --compare`, `con-ron --verified --compare`, `nanoda_bin`, and a planted-fault negative control:
   - `BorderPermanentSuperpolyChallenge.ndjson.zst`: `15,546` declarations (`12,069,542` bytes `.zst`, `69,083,769` bytes `.ndjson`), SHA-256 `1428a0efe4e990c582b4df9b424a16b03e7bc21eaca90ebce7cca5c66ebce77e`.
   - `BorderPermanentSuperpolySolution.ndjson.zst`: `294,535` declarations (`3` standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`, zero `sorryAx`; `1,455,433,167` bytes `.zst`, `9,303,186,362` bytes `.ndjson`), SHA-256 `f76d3cd8ac0d1b645e46c4049f76b5e4be3765c7460d7e57736eac6e50a52b9f`.
2. Standalone zero-import Lean 4.37.1 empty-axiom (`[]`) corank-1 implicit Artinian jet height modules (`lean_bundle/superpolynomial_border_permanent_and_jets/`, `16` modules, `98` exported theorems, verified across five checkers) and deterministic Python verifiers (`verifiers/verify_superpolynomial_border_permanent_and_jets.py`).
