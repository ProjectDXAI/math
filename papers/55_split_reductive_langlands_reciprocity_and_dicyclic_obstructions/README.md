# Split-reductive multi-place global smooth spectrum in `constantterm/gln`, valence-3 dual-group recognition, dicyclic all-representation obstructions over Q, and exceptional residual rigidity

## Overview

This directory contains the manuscript (`main.tex`, `main.pdf`), bibliography (`references.bib`), and references to the machine-checked Lean 4 and Python verification artifacts for our split-reductive Langlands reciprocity and dual-group recognition study:

1. `Front1Solution.lean` (`ArthurParameters.SplitReductiveGlobal`, `Lean v4.34.1`, `Mathlib d13f23b7` + `constantterm/gln`, `102,871` declarations in `Front1GlnSolution.ndjson.zst`, SHA-256 `64476eb53e369b485659302d9b8487a12383dbe14e3dbd23824fe6d9a38636b7`), verified by `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`.
2. `SplitReductiveDualChallenge.lean` and `SplitReductiveDualSolution.lean` (`SplitReductiveDual/*.lean`, pure stock `Mathlib d13f23b7`, `16,124` declarations in `SplitReductiveDualSolution.ndjson.zst`, SHA-256 `60801fbd5b21b02c582b49ecdd9f73cc031ab604c9fc003226e7329e45a0f9f4`), verified by `con-leche --verified --compare`, `con-ron --verified --compare`, `nanoda_bin`, and a planted-fault negative control.
3. Standalone zero-import Lean 4.37.1 empty-axiom (`[]`) modules (`lean_bundle/split_reductive_langlands_dicyclic_and_residual/`) and deterministic Python verifiers (`verifiers/verify_split_reductive_langlands_dicyclic_and_residual.py`).
