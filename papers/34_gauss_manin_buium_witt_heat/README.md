# Paper XXXIV: Equicharacteristic Gauss-Manin Closure, Buium-Witt Towers, Finite-Field Weierstrass Heat Equations, Rank-3 Appell-Lerch BVPs, Atkin-Ruelle Unitarity, and Pole-Laurent Recovery

**Author:** T.J. Barton (DX Research Group) · December 2026 · 22 pages (`math.NT, math.AG, cs.SC, cs.LO`) · [hexagon:2612.10574](https://hexagonmath.org/abs/2612.10574)

## Summary

This paper establishes a structural separation between equicharacteristic and mixed-characteristic jet deformations on ordinary $j = 0$ elliptic curves $E_b : y^2 = x^3 + b$ over prime fields $\mathbb{F}_q$ ($q \equiv 1 \pmod 6$, verified across small, anomalous, Barreto-Naehrig, and 256-bit curves) alongside finite-field heat equations, twisted boundary-value problems, and blind pole-Laurent generator recovery:

1. **Equicharacteristic Gauss-Manin closure versus mixed-characteristic Buium-Witt jets (Sections 2 and 3):** Proves that horizontal Gauss-Manin deformations over $\mathbb{F}_q[\varepsilon]/(\varepsilon^k)$ ($1 \le k \le q$) close algebraically inside $\mathbb{F}_q[x, y, \zeta_{\mathbb{F}_q}]$, whereas mixed-characteristic $q$-adic Buium-Witt jets $(\beta_q, \beta_{q,2}, \zeta_{q,1})$ on the Serre-Tate canonical lift $\mathbb{Z}/q^3\mathbb{Z}$ avoid bounded-degree ($\le 3$) closure and split into orthogonal $\mu_6$-eigenspaces ($\omega$ vs $\omega^2$).
2. **Finite-field Weierstrass-Frobenius-Stickelberger heat equation, Weil $\Theta$-product, and Fay determinant (Section 4):** Proves the exact algebraic heat equation $\mathcal{H}_{m^2}[\Psi_m] = 0$, the Pure-Boundary Heat Residue Defect Theorem ($+12b(2L + 1)\delta_j$), the unconditional parameter-free Weil-reciprocity $\Theta$-product identity ($c_{\mathrm{sign}} = +1$ for all even and odd $L$), and a purely algebraic finite-field Fay trisecant determinant identity over $\overline{\mathbb{F}}_q$.
3. **Rank-3 Appell-Lerch twisted BVPs, affine elliptic Gauss sums, cubic Green kernels, and odd-power $\lambda$-Sobolev towers (Section 5):** Establishes rank-3 Appell-Lerch displacement collapse (strictly improving on Weierstrass rank 4), purely-odd affine elliptic Gauss sum factorization $C_{\mathrm{aff}}(T) = x y\, C_{\mathrm{odd}}(x^3)$, parity-reversing cubic Green equations $\Delta_3 G_{1,\omega,\omega^2} = x$ with anomalous linear-dlog kernel in $V_{\omega^2}^{\mathrm{odd}}$ (`90/91` vs `91/91` on $E_7(\mathbb{F}_{547})$), and the sharp $\lambda$-Sobolev parity boundary governed by the non-vanishing 3-cocycle $\delta(\lambda^2) \neq 0$.
4. **Atkin-Ruelle Lattes transfer periodicity, BN-$E_7$ Tate Fourier diagonalization, and blind pole-Laurent Hankel recovery (Section 6):** Proves finite-order periodicity $\widetilde{\mathcal{M}}_2^{\operatorname{ord}_n(2)} = I$, exact characteristic-$q$ Tate-pairing Fourier diagonalization on prime-order BN-$E_7(\mathbb{F}_{2143})$ ($k = 12$), exact adjacent-2-pole collinear-triangle reconstruction, and unconditional blind recovery of an unknown progression generator $x(G)$ from unordered $\Pi_L(x)$ via odd-moment pole-Laurent Hankel rank-$2j$ extraction for $1 \le L \le (n-1)/4$ and $4h - 2 < q$.

## Reproducibility

```bash
python3 -O verifiers/verify_gauss_manin_buium_witt_heat.py
python3 -O verifiers/verify_multikernel.py --filter gauss_manin_buium_witt_heat
```
