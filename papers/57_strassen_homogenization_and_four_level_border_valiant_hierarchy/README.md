# Gate-level Strassen homogenization, inhomogeneous projection transfer, and the four-level degree-component border Valiant hierarchy in Lean 4

## Overview

This directory contains the manuscript (`main.tex`, `main.pdf`), bibliography (`references.bib`), and two companion Lean 4 packages for Paper LVII (`hexagon:2612.13494`):

1. **`palomar_v4371/`** (`Lean v4.37.1`, `Mathlib v4.37.1`, `module` mode; also committed on the immutable `palomar` branch at `9840213e7b2ae56c1034faf1a3b282e47ddc26e2`):
   - `Challenge.lean` (`199` physical lines, `public import Mathlib` only) and `Solution.lean` (`11` `BorderVP/*.lean` modules, max `199` active lines, zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}`).
   - Proves `BorderVP.strassen_gate_homogenization` (`s * (d + 1)^2` in every characteristic), `BorderVP.borderApprox_of_inhomogeneous_projection`, `BorderVP.borderApprox_of_euclidean_border_circuit`, `BorderVP.borderApprox_of_laurent_approximates`, and `BorderVP.unconditional_permanent_and_hc_border_transfer_and_low_level_separation`.
   - Verified with `lake comparator` (`enable_nanoda: true`), `con-leche --verified --compare` (`54,048` declarations), `con-ron --verified --compare`, `nanoda_bin` (`56,183` declarations), and planted-fault negative controls.
   - Compressed export cones (`Front1PalomarChallenge.ndjson.zst`, SHA-256 `2e3c8fdf2623d3968f33f0f3b2f76454322c39588a5628c8a2fa28bec488be1c`; `Front1PalomarSolution.ndjson.zst`, SHA-256 `703d5705dd75c5d05a15d2371b86636de91e5c43d26ae912f4f383ad8fe829d9`) are archived in GitHub Release `border-vp-and-quasisplit-langlands-20261231`.

2. **`d13f23b7_link/`** (`Lean v4.34.1`, linked against the `204` `OAI` modules of `openai/math` on `Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612`):
   - Proves unconditional superpolynomial unrestricted-degree degree-`m`-component Zariski `BorderApprox` lower bounds for `hamiltonianCyclePolynomial` and `permanentPolynomial`, and establishes `Front1D13.four_level_border_hierarchy_of_graph_classification` (`BorderVF F < BorderVBP F < BorderVP F < BorderVNP F` plus non-containment witness pairs without assuming open `BorderVP <= VNP`).
   - Compressed export cones (`Front1D13Challenge.ndjson.zst`, SHA-256 `4e494bec1673dc010076560d157782bb18a32ba7f61eef457d4f7f4430d663aa`; `Front1D13Solution.ndjson.zst`, SHA-256 `a1c66f10d8edd9892d105822043be2f9d93ac7eba4f2e8fd2c9f22d11fe7d950`) pass `con-leche --verified --compare`, `con-ron --verified --compare`, and `nanoda_bin`.

3. **Deterministic Python verifier**: `verifiers/verify_strassen_border_vp_and_hierarchy.py` (`2,485` exact checks across characteristics `0, 2, 3, 5, 7`).
