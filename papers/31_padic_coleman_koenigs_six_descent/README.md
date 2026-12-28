# Paper XXXI: Logarithmic-Time $p$-Adic Coleman Integrals, Hypergeometric Koenigs-Schroder Linearizers, Order-Free $K_6$ Six-Descent, Level-2 Theta and Cubic Borwein $\mathrm{AGM}_3$ Ladders, and Genus-4 Prym Splitting on $j = 0$ Elliptic Curves

**Author:** T.J. Barton (DX Research Group) · December 2026 · 22 pages (`math.NT, math.AG, cs.SC, cs.LO`) · [hexagon:2612.10549](https://hexagonmath.org/abs/2612.10549)

## Summary

This paper develops five explicit arithmetic-geometric frameworks on $j = 0$ elliptic curves $E_b : y^2 = x^3 + b$ over prime fields $\mathbb{F}_p$ ($p \equiv 1 \pmod 3$, demonstrated up to the 256-bit curve $E_7(\mathbb{F}_{p_{256}})$):

1. **Logarithmic-time $p$-adic Coleman integrals and Mazur-Tate $\sigma_p(t)$ (Section 2):** Computes the $p$-adic Coleman integral $Z_p(P_{\mathrm{can}})$ on the canonical Serre-Tate lift in $O(\log p)$ arithmetic operations, matching explicit Kedlaya Monsky-Washnitzer Frobenius cohomology $H^1_{\mathrm{MW}}$ digit by digit modulo $p^4$ (`18/18` points across $p = 13, 19, 31$) and running at `1,024`-bit $\mathbb{Z}/p_{256}^4\mathbb{Z}$ precision alongside Mazur-Tate $\sigma_p(t)$ integrality (`12/12` ordinary primes) and Cornacchia $[\pi_p]$ lifting.
2. **Degree-3 CM Lattes Koenigs-Schroder linearizer and Hasse-residue pole (Section 3):** Derives the hypergeometric linearizer $\Psi(u) = u \cdot ({}_2F_1(\tfrac{1}{6}, \tfrac{5}{6}; 1; -u^3/(4b)))^2$ conjugating $f_3(u)$ and $f_2(u)$, proves the exact Hasse-residue $+a_p$ pole at index $r^* = (p - 1)/6$, and certifies `3,072`-bit $p$-adic disk ratios $\Psi(u([k]P))/\Psi(u(P)) \equiv k^2 \pmod{p_{256}^9}$.
3. **Closed characteristic-$p$ Gauss-Manin ODE, order-free $K_6$ six-descent, and 1-line Cauchy norms (Section 4):** Establishes the horizontal Gauss-Manin ODE $V_{\mathrm{GM}}$ and purely characteristic-$p$ Verschiebung projection $[p]\widetilde{P}$ through $a^6$, $O(1)$ order-free division engines for $[1/2], [1/\sqrt{-3}], [1/3], [1/6]$ in $K_3$ and $K_6$, and three exact 1-line Cauchy norm factorizations ($\xi, \eta, \psi_6$).
4. **Level-2 Mumford-Riemann theta ladders, Gauss-Landen 2-isogeny, and cubic Borwein $\mathrm{AGM}_3$ (Section 5):** Constructs a zero-square-root $\mathbb{F}_{p^6}$ Hadamard scalar ladder, the exact $j(\lambda_2) = 54000$ Gauss-Landen 2-isogeny, and `1,024`-bit cubic $p \to p^3$ $\mathrm{AGM}_3$ contraction with the Gauss-Deuring-Hasse trace identity.
5. **Unconditional genus-4 $C_9$ Prym splitting, zero-axiom Lebesgue (1869), and multi-rank $\mathbb{Q}$-lift rigidity (Section 6):** Proves unconditionally for every $p \equiv 4, 7 \pmod 9$ and every $b \in \mathbb{F}_p^\times$ that the Prym threefold $A_3$ of $C_9 : y^2 = t^9 + b$ has Frobenius polynomial $T^6 - p a_p T^3 + p^3$ and Newton polygon slopes $\{1/3, 2/3\}$ (verified by exact `768`-bit Mumford-Cantor annihilation on $C_9(\mathbb{F}_{p_{256}})$), formalizes a complete elementary zero-axiom proof of Lebesgue's (1869) theorem $y^2 \neq x^3 + 7$ over all of $\mathbb{Z}$, and constructs a Rank $0 \to 3$ $\mathbb{F}_{p_{256}}$-isomorphic sextic-twist $\mathbb{Q}$-lift tower with converged Silverman-Tate regulators, Kodaira-Tate conductors, and $v_p(j) \ge 3$ potentially-good reduction rigidity.

## Reproducibility

```bash
python3 -O verifiers/verify_padic_coleman_koenigs_six_descent.py
python3 -O verifiers/verify_multikernel.py --filter padic_coleman_koenigs_six_descent
```
