# Paper XXXV: Linear-Width Weierstrass Sigma RO-ABPs, Universal Grassmannian-Division Folding, Riemann-Roch Plucker Collapse, Buchsbaum-Eisenbud Pfaffian Lax Pairs, and Full Symmetric Monodromy on $j = 0$ Elliptic Curves

**Author:** T.J. Barton (DX Research Group) · December 2026 · 22 pages (`math.AG, math.NT, cs.CC, cs.SC, cs.LO`) · [hexagon:2612.10612](https://hexagonmath.org/abs/2612.10612)

## Summary

This paper develops five algebraic and geometric constructions on the $j = 0$ elliptic curve family $E_b : y^2 = x^3 + b$ over prime fields $\mathbb{F}_p$ ($p \equiv 1 \pmod 3$, illustrated at live 256-bit scale on $E_7(\mathbb{F}_{p_{256}})$):

1. **Linear-width Weierstrass sigma RO-ABPs and rank-2 Frobenius-Cauchy collapse (Section 2):** Proves $u^3 - u^2 + b t^6 = 0$ in the uniformizer $t = -x/y$ ($u = t^2 x$), yields an exact linear-width $H + 1$ commutative Toeplitz RO-ABP across every prefix cut for the $H$-term signed zero-sum functional $\Lambda_H$ (verified at $H = 140$, width $141$, and $\mu_6$ width $55$ on $6^{54}$ strings), and proves universal $3 \times 3$ minor vanishing on $[\,F_i G_j (X_i - Y_j)\,]$ giving $\mathbb{Z}_2$ ($2^k \to 2$) and $\mu_6$ ($216 \to 2$) Frobenius-Cauchy orbit collapse.
2. **Universal Grassmannian-division folding hierarchy and all-degree pole lock (Section 3):** Certifies the $\operatorname{Gr}(2,4)$ Pfaffian $-\psi_3$, all six independent $2 \times 2$ minors and $\det W = -4\Phi_4^2$ of the $\operatorname{Gr}(2,5)$ symmetric Veronese matrix (rank 1 precisely on primitive 4-torsion), and the $\operatorname{Gr}(2,6)$ quintic identity $\widetilde{\psi}_5$, plus the all-degree fixed-point pole lock $m_{\mathrm{lock}}(d) = 2d - 1$ with kernel dimension $\binom{d-1}{2}$ for all $d \ge 2$ when $[2]M \neq \mathcal{O}$ (contrasted against additive $\binom{d}{2}$ and $\mathbb{Z}_3$-orbifold shift-kernel ranks $12 d_{\mathrm{orb}} - 1$ and $6 d_{\mathrm{orb}} + 1$).
3. **Exact Riemann-Roch Plucker collapse and Cayley-Salmon $A_1$ nodes (Section 4):** Proves the exact $2k^2$ Plucker span ceiling on elliptic normal curves $E_b \hookrightarrow \mathbb{P}^{2k-1}$ ($20 \to 18$, $70 \to 32$, $252 \to 50$), maps the $\mathbb{Z}_3$-graded canonical exterior pairing ($70 \to 45 \to 36$ with 9-dimensional radical on $(0,2,2), (1,1,2), (2,0,2)$; $252 \to 66 \to 36$ isotropic self-pairing), chained target-coupled fibers ($70 \to 35 \to 9$, $252 \to 50 \to 11$), and six-point zero-sum contraction to a Cayley-Salmon $A_1$ node with Hessian rank 3.
4. **Buchsbaum-Eisenbud Pfaffian resolutions, Semaev $S_5$ character blocks, and Backlund-Darboux Lax pairs (Section 5):** Constructs the exact $5 \times 5$ skew Pfaffian resolution $M_5(z; b)$ of $E_b \subset \mathbb{P}^4$, caps the Semaev $S_5$ bipartite form at rank 15 via $\operatorname{Sym}^4(\mathbb{F}_p^3)$ with $V_4 = E_b[2]$ catalecticant blocks $(6,3,3,3)$ (dropping to $(5,3,2,3)$ on 8-torsion), proves the odd cubic syzygy on $S_4^{(y)}$ forcing even skew-symmetric rank $\le 18$ (saturated at 18), and verifies the $2 \times 2$ non-commutative Backlund-Darboux Lax pair with Pell norm $U^2 - (z^3 + b)V^2$ and four-term QRT conservation.
5. **Unconditional arithmetic and geometric $S_L$ monodromy and Elliptic-Barnes superfactorials (Section 6):** Certifies $\operatorname{Gal}(F_L(X) - t / \mathbb{F}_p(t)) = \operatorname{Gal}(F_L(X) - t / \overline{\mathbb{F}}_p(t)) = S_L$ for six strictly Morse targets up to $L = 24$ (including live 256-bit windows) against four Ritt-imprimitive controls, and proves the Elliptic-Barnes superfactorial evaluation and discriminant telescoping law.

## Reproducibility

```bash
python3 -O verifiers/verify_sigma_roabp_plucker_grassmannian_monodromy.py
python3 -O verifiers/verify_multikernel.py --filter sigma_roabp_plucker_grassmannian_monodromy
```
