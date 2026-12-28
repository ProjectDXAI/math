# Paper XXXVIII: Elliptic Trummer-Cauchy Evaluation, $\mu_3$-Graded Sylvester Displacement, CM-Richardson Formal-Group Annihilation, and the $S_4$ Parabolic Bezout Determinant

**Author:** T.J. Barton (DX Research Group) · December 2026 · 20 pages (`cs.SC, math.AG, math.NT, cs.DS, cs.LO`) · [hexagon:2612.10623](https://hexagonmath.org/abs/2612.10623)

## Summary

This paper develops the exact structured-matrix and elimination theory of the genus-1 addition kernel $x(P+Q)$ on short Weierstrass curves $E_B : y^2 = x^3 + B$ over prime fields $\mathbb{F}_p$ with $p \equiv 7 \pmod{12}$ and $p > 19$ through four self-contained constructions:

1. **Slope-corrected collinear coboundary triad, CM-Richardson $7 \to 13 \to 19$ formal-group annihilation, and dual-chord Vieta update (Section 3):** Derives $(\Sigma_0, \Sigma_1, \Sigma_2 - \mathrm{s})$ directly from cubic Vieta relations ($(\Sigma_2 - \mathrm{s})^2 + B\Sigma_0\Sigma_1 = 0$, $\nu\Sigma_1 + \mathrm{s}(\Sigma_2 - \mathrm{s}) = 0$, exact zero-defect locus $\theta = B\mathrm{s}^2/\nu^2$); constructs the exact Velu CM-Richardson annihilation cascade $\widetilde{\tau}_2 = \frac{48}{49}\tau + \frac{16}{637}\mu^{-1}(\tau\circ\psi) - \frac{3}{637}\cdot 2^{-1}(\tau\circ[2])$ lifting the uniformizer $t = -x/y$ defect across orders $7 \to 13 \to 19$ (verified symbolically over $\mathbb{Q}$ to $O(t^{19})$); and gives a dual-chord anchor-ordinate cancellation yielding a 4-step Vieta update for $P_0 + P_1 + P_2 = Q$.
2. **All-$d$ $\mu_6$-isotypic Sylvester displacement-rank law (Section 4):** Proves the unconditional all-$d$ upper bound $\operatorname{rank}_{\mathbb{F}_p}\nabla^{2d}(M^{\circ d}) \le 4d - [d \not\equiv 1 \pmod 3]$ via $\mu_6 = \mu_3 \times \{\pm 1\}$ isotypic spaces on $\mathcal{L}(4d\mathcal{O})$ (with a Lean-certified 7-term factorization at $d = 2$ and exact saturation verified over $\mathbb{F}_p$ for $d = 1, \dots, 10$: $4, 7, 11, 16, 19, 23, 28, 31, 35, 40$), alongside rank-3 Kummer symmetrization and cuspidal controls ($2d + 1$ and reciprocal uniformizer rank $1$).
3. **Four-channel $O(N_0^{\log_2 3})$ Trummer-Cauchy MatVec and 4th-order Hermite-Cauchy moments (Section 5):** Decomposes $x(P_i + Q_j)$ into four separable channels with opposite-sign abscissa coalescing and formal differentiation $(P_k F' - P_k' F)/F^2$, implements a single-inversion Karatsuba subproduct/remainder-tree MatVec matching naive $\Theta(N_0^2)$ evaluation bit-for-bit across $N_0 \in \{16, 32, 64, 128\}$ (and simultaneous $d = 1, 2$ at $N_0 = 64$), and proves the cleared 4th-order Hermite-Cauchy expansion in Lean 4.
4. **Full $S_3$ symmetry, $\mu_6$ orbifold ranks, associativity-exchange rank drop, and the homogeneous $3 \times 3$ parabolic Bezout matrix $\mathcal{B}_{\mathrm{par}}$ (Section 6):** Certifies full $S_3$ symmetry, $\mu_3$ $\beta$-equivariance, and $Z$-discriminant $16 y_1^2 y_2^2$ of $S_3$, verifies $R_{\mu_6}$ ranks ($7$ vs $6$) and the 25-monomial associativity-exchange collapse ($6 \to 3$), and constructs the exact homogeneous weight-12 symmetric $3 \times 3$ parabolic Bezout matrix $\mathcal{B}_{\mathrm{par}}$ satisfying $\det\mathcal{B}_{\mathrm{par}} = +1 \cdot S_4$ identically.

## Reproducibility

```bash
python3 -O verifiers/verify_boolean_sign_pencils_rank2_cauchy.py
python3 -O verifiers/verify_multikernel.py --filter elliptic_trummer_cauchy_sylvester_cm_richardson_bezout
```
