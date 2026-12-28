# Paper XXI: Above-Depth-2 Threshold Wires, Rational Division-DAGs, and All-Order ROABP Separations on Elliptic-Curve Windows

**Title:** *Above-Depth-2 Threshold Wires, Rational Division-DAGs, and All-Order ROABP Separations on Elliptic-Curve Windows*

**Author:** T.J. Barton (DX Research Group, DXRG Inc., ORCID `0009-0002-1182-9992`)

## Summary of contributions

This paper establishes unconditional complexity barriers across three computational models above depth-2 threshold circuits for compressed SEC1 elliptic-curve public-key coordinates on prime-field ordinary curves $E_0: Y^2 = X^3 + 7$ over $\mathbb{F}_p$:

1. **Depth-3 threshold circuits ($\mathrm{TC}^0_3$):** Under explicit arity-band, fan-in, and weight constraints, we prove discrete H\"older concentration and inclusion-exclusion survivor bounds ruling out small depth-3 threshold circuits for compressed abscissa bit prediction.
2. **Division-gate algebraic DAGs and division-free SLPs:** We establish matching upper and lower bounds for shared-readout division-gate algebraic DAGs (block-rank terminal optimality, $q$-binomial discounts, $4d$ monomial bounds, and $360$/$503$/$504$ gate counts), together with full-domain endpoint multiplication depth ($254$ and $253$ layers on 256-bit `secp256k1`) and coordinate-flag SLP bounds ($n + 1 \le 2^s$, $255$-gate law).
3. **All-order ROABPs and high-digit grid obstructions:** We construct explicit prime-order curve witnesses ($E_0(\mathbb{F}_{32251})$, $127$ sections, width-$14$ ROABP across $4{,}096$ pairs, and $54$ $23 \times 23$ cubic-pin minors covering $126$ $7$-variable states) and prove dyadic scale-lifting, reflection-symmetric mean-gap factorization, and high-digit grid walk obstructions ($d = 4$ with $85$ sign rectangles and $d = 8$ with $6{,}853$ sign rectangles).

## Files and verification

- Manuscript: [`main.tex`](main.tex), [`references.bib`](references.bib), [`main.bbl`](main.bbl), [`main.pdf`](main.pdf)
- Zero-import empty-axiom `[]` Lean 4.37.1 leaf modules (`8` leaves, `1,434` active non-comment lines, max leaf `249 <= 250` active lines, `52` exported theorems): [`../lean_bundle/above_depth2_tc03_division_dags_roabp/`](../lean_bundle/above_depth2_tc03_division_dags_roabp/)
- Four-pass kernel verification harness (`lean`, `leanchecker-paranoid`, `con-leche --verified`, `nanoda_bin`): [`../verifiers/verify_multikernel_bundle.py`](../verifiers/verify_multikernel_bundle.py) ([`multikernel_verification_receipt.json`](../verifiers/multikernel_verification_receipt.json))
- Deterministic Python verification suites: [`../verifiers/`](../verifiers/)
