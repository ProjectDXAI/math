# Weight-Graded Groebner Staircase Certificates (`certificates/`)

These five JSON files store the monic weight-graded Groebner bases and staircase dimension tables for the unramified doubling-tower ideals on $E _ 7 : y^2 = x^3 + 7$ through depth $k = 4$ (Section 5 of [Paper I](../papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf)).

| File | Tower Depth | Variables | Monic Rules | Hilbert Polynomial $H _ k(d)$ | Stabilization Weight $d _ k^\star$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| [`graph0.json`](graph0.json) | $k = 0$ | $2$ (`x_0, y_0`) | `1` | $d$ | `1` |
| [`graph1.json`](graph1.json) | $k = 1$ | $4$ (`x_0..y_1`) | `5` | $4d - 6$ | `9` |
| [`graph2.json`](graph2.json) | $k = 2$ | $6$ (`x_0..y_2`) | `17` | $16d - 60$ | `12` |
| [`graph3.json`](graph3.json) | $k = 3$ | $8$ (`x_0..y_3`) | `49` | $64d - 372$ | `16` |
| [`graph4.json`](graph4.json) | $k = 4$ | $10$ (`x_0..y_4`) | `145` | $256d - 2028$ | `19` |

Running [`../verifiers/verify_flagship_certificates.py`](../verifiers/verify_flagship_certificates.py) loads `graph0.json` through `graph4.json`, verifies the staircase counts against direct affine-point Vandermonde evaluations over both $p _ {31} = 2{,}147{,}483{,}587$ and $p _ {\mathrm{secp}} = 2^{256} - 2^{32} - 977$, and evaluates the associated-graded syzygy rank recursion to certify $H _ 5(d) = 1024d - 10260$ with stabilization weight $d _ 5^\star = 23$.

## Exact Rational Infeasibility Certificate for `liuxiv:2611.0006` Proposition 9.21

| File | Scope | Variables | Linear Rows | Steps | Terminal Exact Rational Slack |
| :--- | :--- | :---: | :---: | :---: | :---: |
| [`liuxiv_2611_0006_prop_9_21_certificate.json`](liuxiv_2611_0006_prop_9_21_certificate.json) | Definition 9.15 of `liuxiv:2611.0006` (Section 5.3 of [Paper XXXIX](../papers/39_global_langlands_function_fields_audit_and_simplification/main.pdf)) | `1,396` (`1,368` germs + `28` plurigenera) | `109` (`43` eq + `66` ineq) | `14` | `-1308382833461355527 / 136457202431550 < 0` |

Running [`../verifiers/verify_global_langlands_function_fields_audit.py`](../verifiers/verify_global_langlands_function_fields_audit.py) reconstructs all `1,368` admissible singularity types from Hirzebruch-Jung continued fractions and replays the 14-step integer multiplier certificate in exact `fractions.Fraction` arithmetic.

## Internal Dependency DAG Certificates for `liuxiv:2612.0205v1` and `liuxiv:2612.0205v2`

| File | Scope | Nodes | Directed Edges | Active Reachable Core | Complement Outside Conclusion Cone |
| :--- | :--- | :---: | :---: | :---: | :--- |
| [`liuxiv_2612_0205_theorem_dag.json`](liuxiv_2612_0205_theorem_dag.json) | Complete numbered theorem citation graph across Sections 1 to 45 of `liuxiv:2612.0205v1` (`2,596` pages, Section 2 of [Paper XXXIX](../papers/39_global_langlands_function_fields_audit_and_simplification/main.pdf), zero copyrighted text) | `483` (`1.1`, `2.1`, and `481` in Secs. `3` to `45`) | `3,530` (`0` cycles, `0` forward edges) | `416` (`1.1`, `2.1`, `3.1` to `40.8`, `45.12` to `45.14`) | `67` (`41.1` to `45.11`, `301` pages after two local `45.13` edits) |
| [`liuxiv_2612_0205v2_dag.json`](liuxiv_2612_0205v2_dag.json) | Complete numbered declaration proof-completion DAG across Sections 1 to 25 of `liuxiv:2612.0205v2` (`396` pages, Section 7 of [Paper XXXIX](../papers/39_global_langlands_function_fields_audit_and_simplification/main.pdf), zero copyrighted text) | `204` (`1.1` to `25.6` across all `25` sections) | `669` (`0` cycles, `0` forward proof edges) | `201` (`100%` of all theorems, propositions, lemmas, corollaries, claims, constructions, definitions, and set-ups) | `3` (`Conjecture 1.1`, `Remark 18.3`, `Example 25.4`; `0` orphaned proof blocks) |

Certified both by [`../verifiers/verify_global_langlands_function_fields_audit.py`](../verifiers/verify_global_langlands_function_fields_audit.py) and inside four independent Lean 4.37.1 kernels by [`../lean_bundle/global_langlands_function_fields_audit/Monograph483DAGAndOrphanCut.lean`](../lean_bundle/global_langlands_function_fields_audit/Monograph483DAGAndOrphanCut.lean) and [`../lean_bundle/global_langlands_function_fields_audit/V2MonographDAGAndDispatch2506.lean`](../lean_bundle/global_langlands_function_fields_audit/V2MonographDAGAndDispatch2506.lean) (`[]` axioms).
