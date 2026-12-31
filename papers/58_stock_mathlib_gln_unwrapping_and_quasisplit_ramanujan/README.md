# Zero-custom-definition stock-Mathlib semantic bridges for constantterm/gln and base-change Ramanujan transfer for quasi-split outer-twisted reductive groups

## Overview

This directory contains the manuscript (`main.tex`, `main.pdf`), bibliography (`references.bib`), and Lean v4.37.1 formalization (`palomar_v4371/`) for Paper LVIII (`hexagon:2612.13516`):

1. **`palomar_v4371/`** (`Lean v4.37.1`, `Mathlib v4.37.1`, `module` mode; also committed on the immutable `palomar` branch at `9840213e7b2ae56c1034faf1a3b282e47ddc26e2`):
   - `Challenge.lean` (`172` physical lines, `14,663` bytes, `public import Mathlib` only, **zero custom definitions**, SHA-256 `5d385969f58adcf99a0dc6826ec6ce770e59e4315dd8ec4b547bc62f71eb3cde`).
   - `Solution.lean` and `12` leaf modules (`StockUnwrapping/*.lean`, `QuasiSplit/*.lean`, max `233` active lines, zero `sorry`, zero `native_decide`, standard Lean axioms with three of six target theorems depending on `propext` alone).
   - Proves six theorems:
     - `StockLanglands.univariate_ratfunc_grothendieck_katz_of_inCoordinates`
     - `StockLanglands.stock_artin_holomorphy_and_grh_bridge`
     - `StockLanglands.folded_cartan_classification_and_duality`
     - `StockLanglands.twisted_lgroup_semidirect_norm_and_steinberg_orbit`
     - `StockLanglands.quasisplit_outer_twisted_ramanujan_from_split_base_change`
     - `StockLanglands.triality_d4_nonabelian_s3_witness`
   - Verified with `lake comparator` (`enable_nanoda: true`), `con-leche --verified --compare` (`29,795` challenge / `42,191` solution declarations), `con-ron --verified --compare`, `nanoda_bin`, and planted-fault negative controls (`|Aut(D_4)| = 6 -> 7` rejected with `rc=1`).
   - Compressed export cones (`Front2StockLanglandsChallenge.ndjson.zst`, SHA-256 `80231b379bb35b5c159a81aeb2bbaa20ac404d5a07bcd10db82c76c91e58ad73`; `Front2StockLanglandsSolution.ndjson.zst`, SHA-256 `3ea66e82f8414eb012202dc5b30ea3229896c6653ea8ae60cb5a835ee14d4a8e`) are archived in GitHub Release `border-vp-and-quasisplit-langlands-20261231`.

2. **Deterministic alignment and algebraic verifier**: `verifiers/verify_stock_mathlib_gln_unwrapping_and_quasisplit.py` (`50,330` checks) with SHA-256-locked snippet certificate `certificates/constantterm_gln_stock_bridge_snippets.json`.
