# Independent audit of liuxiv:2612.0205v3, upstream literature repairs, and a zero-custom-definition stock-Mathlib spine in Lean 4

## Overview

This directory contains the companion manuscript (`main.tex`, `main.pdf`; Hexagon identifier `hexagon:2612.13597`, https://hexagonmath.org/abs/2612.13597), bibliography (`references.bib`), stock-Mathlib `Lean v4.37.1` formalization (`palomar_v4371/`), and standalone `.ndjson.zst` multi-kernel export cones (https://github.com/ProjectDXAI/math/releases/tag/liuxiv-2612-0205v3-spine-20261231) for Paper LXI, auditing Jihao Liu's 531-page Version 3 manuscript *Global Langlands reciprocity and functoriality over function fields* (`liuxiv:2612.0205v3`, posted December 31, 2026; SHA-256 `87cedf3c51e4ff7a4fd5b3f6b5bd4d86bf2c9b7deb8fc5a511b59c87b304570b`).

All mathematical credit for `Theorems 1.2 and 1.3` and the internal repairs audited here belongs to Jihao Liu and the authors of the foundational works cited in `liuxiv:2612.0205v3`.

1. **`palomar_v4371/`** (`Lean v4.37.1`, `Mathlib v4.37.1`, `module` mode):
   - `Challenge.lean` (`158` physical lines, `147` active non-comment lines, `public import Mathlib` only, **zero custom definitions**, SHA-256 `a6d7abdf64df3ab5a3505eca5570bcc279347e3dc80af5e4cdc97733aa9a2f01`).
   - `Solution.lean` and `5` modular leaf files (`V3Spine/*.lean`, max `220` active non-comment lines, zero `sorry`, zero `native_decide`, standard three Lean axioms `{propext, Classical.choice, Quot.sound}` only, with `part1_global_reduction_and_lemma2_8_central_invariants` depending on `propext` alone).
   - Proves five theorems:
     - `LiuV3Spine.part1_global_reduction_and_lemma2_8_central_invariants`
     - `LiuV3Spine.prop9_8_lomeli_free_unitary_and_hilbert90`
     - `LiuV3Spine.prop25_4_p1_poincare_and_highest_root_fourier`
     - `LiuV3Spine.prop14_14_nakayama_and_prop25_2_excursion_kernel`
     - `LiuV3Spine.thm25_7_quasisplit_simply_connected_dispatch`
   - Verified across four independent external checkers (`palomar_v4371/VERIFICATION_RECEIPT.json`):
     - `lake comparator` (`Lean default` + `nanoda`, `enable_nanoda: true`, `judgement: accepted`, `166.156s`)
     - `con-leche --verified --compare` (`11,771` challenge / `31,899` solution declarations accepted, `7.940s`)
     - `con-ron --verified --compare` (`11,771` challenge / `31,899` solution declarations accepted, `7.925s`)
     - Standalone `nanoda_bin` (`53.399s`)
     - Planted-fault negative control (`MutatedChallenge.ndjson` mutating `|Aut(D_4)| = 6 -> 7`, rejected with `rc=1` by `con-leche`, `con-ron`, and `lake comparator`).

2. **Proof-Completion DAG Certificate and Deterministic Python Verifier**:
   - `certificates/liuxiv_2612_0205v3_dag.json` (`212` numbered declarations, `12` deferred proof blocks, `776` proof-completion edges, `0` cycles, `209/209` reachability of all proof-bearing declarations from `Theorems 1.2 and 1.3`).
   - `verifiers/verify_liuxiv_2612_0205_v3_audit_and_spine.py` (`67,959` deterministic assertions, receipt `verifiers/liuxiv_2612_0205_v3_verification_receipt.json`).
