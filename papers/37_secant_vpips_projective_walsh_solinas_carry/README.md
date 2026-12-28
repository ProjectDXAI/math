# Paper XXXVII: Completed Pure-Quadratic Secant Ideals, Half-Degree Projective Walsh Laws, the Mersenne-Solinas Carry Dichotomy, and a Universal Twisted Edwards Odd-Unit Model

**Author:** T.J. Barton (DX Research Group) · December 2026 · 22 pages (`cs.SC, math.NT, math.AG, cs.CC, cs.LO`) · [hexagon:2612.10615](https://hexagonmath.org/abs/2612.10615)

## Summary

This paper analyzes the exact algebraic and Boolean structure of signed dyadic scalar-multiplication incidence systems on prime-order $j = 0$ elliptic curves $E_7 : Y^2 = X^3 + 7$ over odd prime fields $\mathbb{F}_q$ with $q = 2^W - c$, alongside additive, multiplicative, and cuspidal controls:

1. **The completed seven-generator pure-quadratic secant ideal $I_{u,\mathrm{sec}}$ (Section 2):** Cancels the nonzero chord factor $X_j - a_j$ to convert the cubic curve relation into two pure-quadratic secant generators and a $3 \times 3$ determinantal collinearity generator, proving horizon-one Nullstellensatz refutation at degree $D = 2$ for every non-antipodal ($X_1 \neq X_0$) inconsistent pair (versus an exact degree-2 syzygy forcing $D = 3$ on antipodal $P_1 = -P_0$) and certifying the exact degree drop $u + 2 \to u + 1$ over prime-order $E_7(\mathbb{F}_{1051})$ at $u \in \{1, 2, 3\}$ (ranks $6, 77, 931$).
2. **The half-degree projective Walsh law and two-shell dyadic Hensel lifting (Section 3):** Proves universal Walsh duality mapping any rank-$2^{2k}-1$ left nullvector of $\mathcal{M}_{3,k-1}(\Sigma_{2k})$ to a unique degree-$\le k$ projective tuple $(N_X, N_Y, D)$ supported strictly on the two middle shells $\{k-1, k\}$ of fused dimension $\binom{2k+1}{k}$ (full Nisan half-split rank $2^k$, zero vanishings of $D$, requiring $L_{\min}(2k) = \lceil \binom{2k+1}{k}/2 \rceil \ge 2^{k-1}$ distinct $\mu_6$-coset homomorphism pullbacks), and bounds the modulo-$2^\ell$ Boolean degree of a centred integer lift by $\min(k, \ell - 1)$ against Parseval carry width $\sqrt{\binom{2k+1}{k}/12}$.
3. **The Mersenne versus non-Mersenne Solinas carry dichotomy and two-generator Crandall ring ideal (Section 4):** Proves that for odd primes $q = 2^W - c > 2$, $\operatorname{hw}(c) = 1$ holds precisely in the Mersenne case $c = 1$ (carry-free cyclic rotation), whereas every non-Mersenne odd offset introduces non-affine three-operand full-adder carries defeating degree-2 bit-blasted $\mathbb{F}_2$ Macaulay refutation; establishes an exact two-generator Bezout decomposition in $\mathcal{R}_d = \mathbb{Z}[T]/(T^d - c')$ and 100% dyadic low-limb carry recovery $\kappa \equiv -c^{-1} h_0 \pmod{2^w}$ ($> 10^{14}\times$ compression on Solinas vs. generic primes) while Minkowski limb-height excess keeps the carry polynomial nonzero.
4. **A universal twisted Edwards odd-unit model and Cayley-Kummer involution (Section 5):** Constructs an explicit birational embedding of $E_7(\mathbb{F}_q)$ over $K_6 = \mathbb{F}_q[\alpha, \beta]/(\alpha^3 + 7, \beta^2 - 3)$ into $E_{a,d} : a x^2 + y^2 = 1 + d x^2 y^2$ with universal odd-denominator parameters $a = -(3 + 2\beta)/63$, $d = -(3 - 2\beta)/63$ (units in $(\mathbb{Z}/2^{64}\mathbb{Z})[\beta]/(\beta^2 - 3)$), proves full-curve Bernstein-Lange completeness is impossible for every prime-order $E_7(\mathbb{F}_q)$ (explicit witness on $\mathbb{F}_{1000033}$) while unified twisted Edwards addition is provably exception-free on the entire prime-order subgroup $\iota(E_7(\mathbb{F}_q))$, drops horizon-one refutation degree from $2$ to $1$, and establishes exact involution and degree-$2^u$ preservation for the Cayley-Kummer transform $U = (1+v)/(1-v)$.

## Reproducibility

```bash
python3 -O verifiers/verify_secant_vpips_projective_walsh_solinas.py
python3 -O verifiers/verify_multikernel.py --filter secant_vpips_projective_walsh_solinas_carry
```
