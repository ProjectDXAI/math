# Paper XXXII: Elliptic Mittag-Leffler Chirp-Z Evaluation, Self-Dual Kummer-Hankel Duality, Coordinate-Ring DAG Varieties, and $p$-Adic Deformation Collapse

**Author:** T.J. Barton (DX Research Group) · December 2026 · 24 pages (`cs.SC, math.NT, math.AG, cs.DS, cs.LO`) · [hexagon:2612.10551](https://hexagonmath.org/abs/2612.10551)

## Summary

This paper develops subproduct-tree-free fast elliptic multipoint evaluation algorithms alongside exact coordinate-ring arithmetic-circuit geometry and $p$-adic deformation theorems on short Weierstrass elliptic curves $E_{a,b} : y^2 = x^3 + a x + b$:

1. **Elliptic Mittag-Leffler Chirp-Z Toeplitz evaluation (Sections 2 and 4):** Proves the cleared-denominator 4-term Frobenius-Stickelberger chord-slope 2-cocycle and zero-tree L'Hopital Miller-ratio residue recurrence, eliminating the giant-step polynomial subproduct tree, Newton reciprocal, and Tellegen descent. Collapses giant-step multipoint evaluation on arithmetic progressions in $E_{a,b}(\mathbb{F}_p)$ to two 1D Toeplitz FFT cross-correlations (and a single overlap-save stream in the single-sign variant), reducing pure-algebraic zero-hash-table interval search complexity from $\Theta(H^2 2^{0.50 H})$ to $\Theta(H^{3/2} 2^{0.50 H})$ (`3.40x` faster at $H = 32$).
2. **Self-dual Kummer-Hankel duality and $O(W)$-EDS sliding-factorial evaluation (Section 3):** Eliminates both the constant term and auxiliary pole via antisymmetric Kummer-Hankel cancellation $\sum \gamma_r = 0$, and computes exact rational-function derivatives via $O(W)$ sliding-factorial products over Somos-4 elliptic divisibility sequences (with $O(W \log W)$ scalar powering and one Montgomery batch inversion, zero FFTs and zero polynomial differentiation).
3. **Coordinate-ring shared-wire DAG varieties and universal degree-5 border hypersurface $P_{V_2}$ (Section 5):** Proves all-$m$ gauge-reduced dimension upper bounds $m^2 + 2m + 3$ (polynomial DAGs) and $(3m^2 + 7m + 6)/2$ (rational division DAGs) matching exact Jacobian ranks through $m = 8$ and $m = 5$, and constructs the closed-form $(a, b)$-universal degree-5 hypersurface $P_{V_2}(f_7, \dots, f_{12}) \subset \mathbb{P}^{11}$ proved absolutely irreducible over $\overline{K}$ for $\mathrm{char}(K) \notin \{2, 7\}$, excluding $\Psi_{11}^+$ over $\overline{\mathbb{F}}_p$ across all 17 matched-aspect $E_7$ curves and `secp256k1`.
4. **Non-canonical $p$-adic deformation rank-3 collapse and canonical lift rigidity (Section 6):** Proves rank-$\le 3$ outer-product collapse under non-canonical $\mathbb{Z}/p^2\mathbb{Z}$ curve deformations, contrasted with exact 2,048-bit $\mathbb{Z}/p^8\mathbb{Z}$ canonical Serre-Tate lift projector-vs-CM-Frobenius equality, exact Stern-Brocot $\Delta_{\min}(n, \lambda, 2^H)$ bounds (`2^{112.40} >> 2^{70}` on `secp256k1` at $H = 140$), and $\pi$-adic Eisenstein collimation $|S_r| = (3^{r+1} - 1)/2$.

## Reproducibility

```bash
python3 -O verifiers/verify_elliptic_mittag_leffler_chirpz.py
python3 -O verifiers/verify_multikernel.py --filter elliptic_mittag_leffler_chirpz
```
