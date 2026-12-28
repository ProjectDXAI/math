# Paper XXI: Above-Depth-2 Threshold Wires, Rational Division-DAGs, and All-Order ROABP Separations on Elliptic-Curve Windows

**Title:** *Above-Depth-2 Threshold Wires, Rational Division-DAGs, and All-Order ROABP Separations on Elliptic-Curve Windows*

**Author:** T.J. Barton (DX Research Group, DXRG Inc., ORCID `0009-0002-1182-9992`)
**Hexagon:** [hexagon:2612.09828](https://hexagonmath.org/abs/2612.09828)

## Summary of contributions

This paper resolves two structural complexity questions immediately above depth~$2$ on prime-order $j = 0$ elliptic-curve windows ($E_0: Y^2 = X^3 + 7$ over $\mathbb{F}_p$) and develops combinatorial and Fourier foundations toward depth-$3$ threshold analysis:

1. **Mixed-row mask majorants, discrete $\mathrm{TC}^0_3$ kernels, and curve $k$-wise closeness:** We prove a polynomial local-mask lower bound ($1 + s + \sum_{j=0}^t \binom{R}{j} q^j$ distinct masks vs.\ elementary cap $1 + s 2^R$), a Mask-Free Mixed-Row Majorant Theorem ($Z(x, y) > 1$ simultaneously across all induced masks), Lean-verified discrete dyadic integer H\"older and cost-stopped inclusion-exclusion kernels, Walsh--Fej\'er prefix ($\le b/3 + 1/6$) and interval ($\le 2b/3 + 1/3$) $\ell_1$ bounds (citing Fine and Dick--Pillichshammer), and $(k, 2^{-3k})$-closeness at $k = \Theta_a(w/\log w)$ on both raw $[0, p)^2$ encodings and randomized dyadic lifts (leaving a full unrestricted-weight $\mathrm{TC}^0_3$ wire lower bound open).
2. **Division-gate algebraic DAGs and division-free SLPs:** We establish tight $\Theta(\sqrt{r K})$ nonscalar bounds for shared-readout division-gate algebraic DAGs ($503$/$504$ lower, $1{,}448$ universal upper at $K = 16{,}383, r = 16$), full-domain endpoint multiplication depth ($254$ and $253$ layers on 256-bit `secp256k1`), and coordinate-flag SLP bounds ($n + 1 \le 2^s$, $255$-gate law) for totalized reciprocals across all of $\mathbb{F}_p^n$ (contrasted with Montgomery's $1$-inverse batch inversion on $(\mathbb{F}_p^\times)^n$).
3. **All-order ROABPs and high-digit grid obstructions:** We construct explicit prime-order curve witnesses ($E_0(\mathbb{F}_{32251})$, $127$ sections, width-$14$ ROABP across $4{,}096$ pairs, and $54$ $23 \times 23$ cubic-pin minors covering $126$ $7$-variable states) and prove dyadic scale-lifting, reflection-symmetric mean-gap factorization, and high-digit grid walk obstructions ($d = 4$ with $85$ sign rectangles and $d = 8$ with $6{,}853$ sign rectangles).

## Files and verification

- Manuscript: [`main.tex`](main.tex), [`references.bib`](references.bib), [`main.bbl`](main.bbl), [`main.pdf`](main.pdf)
- Zero-import empty-axiom `[]` Lean 4.37.1 leaf modules (`8` leaves, `1,434` active non-comment lines, max leaf `249 <= 250` active lines, `52` exported theorems): [`../lean_bundle/above_depth2_tc03_division_dags_roabp/`](../lean_bundle/above_depth2_tc03_division_dags_roabp/)
- Four-pass kernel verification harness (`lean`, `leanchecker-paranoid`, `con-leche --verified`, `nanoda_bin`): [`../verifiers/verify_multikernel_bundle.py`](../verifiers/verify_multikernel_bundle.py) ([`multikernel_verification_receipt.json`](../verifiers/multikernel_verification_receipt.json))
- Deterministic Python verification suites: [`../verifiers/`](../verifiers/)
