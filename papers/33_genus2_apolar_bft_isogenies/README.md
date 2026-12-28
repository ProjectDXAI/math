# Paper XXXIII: Apolar Genus-2 Covers of $j = 0$ Elliptic Curves: 2-Sylow Halving Towers, $16_6$ Kummer Geometry, 15-Kernel Richelot-Bolza Unification, and Bruin-Flynn-Testa $(3,3)$-Isogenies

**Author:** T.J. Barton (DX Research Group) · December 2026 · 22 pages (`math.AG, math.NT, cs.SC, cs.LO`) · [hexagon:2612.10569](https://hexagonmath.org/abs/2612.10569)

## Summary

This paper studies the explicit algebraic geometry and finite-field arithmetic of the one-parameter genus-2 family $H_{b,P} : Y^2 = (X^3 + b)(x_P^2 X^2 - 4b X - 4b x_P)$ attached to points $P = (x_P, y_P)$ on $j = 0$ elliptic curves $E_b : y^2 = x^3 + b$ over prime fields $\mathbb{F}_p$ ($p \equiv 1 \pmod 6$, showcased across small primes and 256-bit $E_7(\mathbb{F}_{p_{256}})$):

1. **Global birational rationalization, genus-3 splitting, and 2-Sylow halving towers (Sections 2 and 3):** Rationalizes the chord-product incidence surface $\Sigma_b \dashrightarrow \mathbb{A}^2$, splits $\mathrm{Jac}(C_{b,P}) \sim E_b \times \mathrm{Jac}(H_{b,P})$, proves closed-form 4-torsion and 8-torsion doubling laws across $(3,2,1)$ and $(3,1,1,1)$ fibers, builds an $O(\log p)$ $5 \times 4$ linear-algebra halving engine reaching explicit `4,096`-torsion ($v_2 = 12$) on $E_7(\mathbb{F}_{p_{256}})$, and characterizes the $2 \times 2$ Cartier-Manin matrix.
2. **Explicit $16_6$ Cassels-Flynn Kummer quartic and genus-3 plane quartic sections (Section 4):** Derives all 19 terms of $K(H_{b,P}) \subset \mathbb{P}^3$ with complete $\mu_3$ weight-2 covariance, explicit rational bitangents on smooth non-hyperelliptic genus-3 sections $Q_P^{\mathrm{sym}}$ and $Q_P^{\mathrm{bi}}$, and constructive bi-elliptic quotients at $p = 73, w = 17$ ($\#E_\pm(\mathbb{F}_{73}) = 80$).
3. **Universal apolarity $I_2(H_w) = 0$ and complete 15-kernel Richelot-Bolza unification (Section 5):** Proves $I_2(H_w) = 0$ identically over $\mathbb{Z}[w]$, decomposes all 15 $(2,2)$-Richelot determinants into Galois orbits of sizes `3 + 6 + 6` whose product equals $-384{,}433{,}593{,}750\,I_{15}(w)$ in $\mathbb{Q}[w]$, certifies zero bi-elliptic fibers (`0 + 0 + 0 = 0` roots of $I_{15}(w)$ in $\mathbb{F}_{p_{256}}^*$), and certifies degree-40 irreducibility of $R_3(S; w)$ over $\mathbb{Q}(w)$.
4. **Bruin-Flynn-Testa `(3,3)`-isogeny walks, universal $\mathrm{Sp}_4(\mathbb{F}_q)$ Mobius Haar law, and multi-prime pairings (Sections 6 and 7):** Constructs explicit live 256-bit BFT `(3,3)`-isogenies escaping $\{I_2 = 0\}$ into bulk $\mathcal{M}_2$ with 48-element $\mathrm{PGL}_2(\mathbb{F}_3) \times \mathbb{Z}/2\mathbb{Z}$ orbits and depth-2/3 walk regimes, proves the universal $\mathrm{Sp}_4(\mathbb{F}_q)$ 6-stratum Mobius Haar law $\#\{g \in \mathrm{Sp}_4(\mathbb{F}_q) : \det(g - I_4) = 0\} = q^5(q^4 - q - 1)$, and verifies $e_3, e_4, e_5, e_6, e_7, e_8, e_9, e_{16}, e_{32}, \Phi_{18}, e_{27}$ pairings plus a cyclic $\mathbb{Z}/343\mathbb{Z}$ tower.

## Reproducibility

```bash
python3 -O verifiers/verify_genus2_apolar_bft_isogenies.py
python3 -O verifiers/verify_multikernel.py --filter genus2_apolar_bft_isogenies
```
