# Paper XXVIII: Elliptic Pollard-Strassen Evaluation in L((q + 1) O): Riemann-Roch Miller Product-Doubling, Stange Midpoint Folding, GCD-Free Taylor-Shift Straight-Line Programs, and Exact Cut-and-Jet Conservation

**Author:** T.J. Barton (DX Research Group, DXRG Inc.)
**Hexagon:** [hexagon:2612.10325](https://hexagonmath.org/abs/2612.10325)
**Pages:** 13
**Lean 4.37.1 Formalization:** 5 standalone zero-explicit-import leaves (`526` active lines, max `160 <= 250` active lines per leaf, `35` exported theorems, literal `[]` axiom footprint across all 4 checking passes) in [`../../lean_bundle/elliptic_pollard_strassen/`](../../lean_bundle/elliptic_pollard_strassen/)
**Deterministic Verifier:** [`../../verifiers/verify_elliptic_pollard_strassen_taylor_slp.py`](../../verifiers/verify_elliptic_pollard_strassen_taylor_slp.py) (replays offline under `python3 -O` in `~0.6s`, writing [`../../verifiers/elliptic_pollard_strassen_taylor_slp_receipt.json`](../../verifiers/elliptic_pollard_strassen_taylor_slp_receipt.json))

## Core results

1. Root-free Riemann-Roch Miller product-doubling (Section 2): Constructs the sign-exact progression section $\Phi_q(X, Y; A_0, S) = U_q(X) + Y V_q(X) \in \mathcal{L}((q + 1)\mathcal{O})$ with divisor $\sum_{j=0}^{q-1}(A_0 + [j]S) + (R_q) - (q + 1)(\mathcal{O})$. Opposite-parity norm non-cancellation enforces $\deg U_q \le q/2$ and $\deg V_q = q/2 - 1$ for even $q \ge 2$, cutting $X$-degree in half relative to Kummer abscissa products while eliminating negated-point $-P$ collisions. Along consecutive $S$-strips, $\Phi_q(P - S)/\Phi_q(P)$ telescopes to an $O(\log q)$ Miller-chord ratio cancelling all $q - 1$ interior zeros.
2. Stange elliptic-net pole collapse and 2D midpoint folding (Section 3): Steps symbolic Stange slices $W_k(X, Y) \in \mathcal{L}((k + 1)\mathcal{O})$ directly in $R_E$ via Somos-4 coordinate-ring division, proving that dividing $B$ consecutive slices by Miller's pairing function $f_{m, -S}$ ($m = B(B + 1)/2$) collapses pole order from $B(B + 3)/2$ to the unimprovable Abel-Riemann-Roch minimum $B + 1$. Pairs this with 1D odd-midpoint folding, 2D parallelogram bicharacter cancellation, and 2D kernel pole halving $4q \to 2q + 1$ alongside full $4q/4q$ inner-matrix rank.
3. GCD-free, Newton-free Taylor-shift straight-line programs (Section 4): Shifting coordinates to $t = X - s_x$ around $S = (s_x, s_y)$ turns every chord denominator into $t^2$. Multiplying $t^m$-cleared $F(B + S)$ by the precomputed Miller conjugate $\overline{M_{m, S}}(s_x + t, Y)$ annihilates $[t^0, \dots, t^{m-1}]$ identically in both $U(t)$ and $V(t)$, reducing curve-ring Miller translation to an $O(1)$ array slice `>> m`. Iterating $\log_2 W$ doublings yields a log-depth shift SLP whose chord-rebalanced symmetric variant follows the exact schedule $z_k = q \cdot 2^k(2^k - 1)$.
4. Exact simplex cut and Hermite jet conservation (Section 5): Proves that any interior 3-way sub-$D$ simplex split $(b, g_1, g_2)$ with $b + g_1 + g_2 = 2d$ collapses to $(d, d)$ via $k_1 = d - b$, while every interleaved composition/branching schedule obeys $D_{\mathrm{poly}} \cdot N_{\mathrm{pts}} = D^2$ and $\max(\log_2 D_{\mathrm{poly}}, \log_2 N_{\mathrm{pts}}) = d + |k_1 - (d - b)| \ge d$. Over Hermite jet rings $\mathbb{F}_p[X]/(G_{U_L}^J)$ at non-antipodal non-2-torsion points, Riemann-Roch enforces nonzero aliasing for $J U_L < 2 W q + 1$ and unconditional injectivity for $J U_L \ge 2 W q + 2$ (plus the Abel criterion $[J]\sum_v B_v \neq \mathcal{O}$ at $2 W q + 1$).
5. Formal-group CM6 sparsity, root-free halving, and dilation homogeneity (Section 6): Proves CM6 sparsity and the exact Lagrange-Burmann residue syzygy $a_{-1} + \sum_{k \ge 1}\binom{3k}{k} b^k a_{-1 - 6k} = 0$, root-free 2-torsion-free halving isomorphisms reducing pullback depth $4^e \to 4^{\lceil e/2 \rceil}$, and exact $u^2$-homogeneity weight $W_e = (e + 1)2^e$ for unmonicized $e$-step Kummer translation-doubling norm polynomials.

## Reproducibility

```bash
python3 -O verifiers/verify_elliptic_pollard_strassen_taylor_slp.py
python3 -O verifiers/verify_multikernel.py --filter elliptic_pollard_strassen
```
