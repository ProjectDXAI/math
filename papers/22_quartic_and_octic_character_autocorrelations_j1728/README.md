# Paper XXII: Quartic and Octic Character Autocorrelations on Elliptic Curves with j = 1728

**Title:** *Quartic and Octic Character Autocorrelations on Elliptic Curves with $j = 1728$*

**Author:** T.J. Barton (DX Research Group, DXRG Inc., ORCID `0009-0002-1182-9992`)
**Hexagon:** [hexagon:2612.09829](https://hexagonmath.org/abs/2612.09829)

## Summary of contributions

We determine the exact algebraic, geometric, and algorithmic structure of quadratic, quartic, and octic abscissa character autocorrelations $A_m^{(D)}(Q) = \sum \chi_m(x(P))\overline{\chi_m(x(P + Q))}$ on prime-field elliptic curves $E_D: Y^2 = X^3 + D X$ ($j(E_D) = 1728$):

1. **Rational-square chord law and separable quartic fiber elimination:** Every nonidentity shift $Q = (a, b)$ with $a \ne 0$ satisfies $x(P)/x(P + Q) = g_Q(P)^2 / a$ for $g_Q(P) = (a y + b x)/(a x - D)$, reducing $A_m^{(D)}(Q)$ to a single character sum along the separable weighted-palindromic quartic $F_4(s) = (a s^2 - 2 b s + a^2)^2 - 4 a D s^2$ ($\operatorname{Disc}_s(F_4) = -16384\, a^{12} D^3$).
2. **Exact quartic split and repeated-root exception:** For $p \equiv 1 \pmod 4$, $A_4^{(D)}(Q) = 0$ identically whenever $(a/p) = -1$ (including $2$-torsion shifts $b = 0$ where $u^2 - 4 a u - 4 D = 0$ has a repeated $\mathbb{F}_p$-root, refuting an unguarded root-sum formula at $p = 5, D = 1, Q = (2, 0)$), and splits onto two Weierstrass elliptic curves $E_{Q,\pm}^{(r)}: W^2 = Z^3 + u_\pm Z^2 + D Z$ ($u_\pm = 2(a \pm b/r)$, each separately $2$-isogenous to $Y^2 = X((X - u_\pm)^2 - 4D)$, though not in general isogenous to each other) whenever $a = r^2$.
3. **Exact octic genus-2 / genus-4 dichotomy and non-isomorphic sign isogeny:** For $p \equiv 1 \pmod 8$, square abscissas $a = r^2$ yield $A_8^{(D)}(Q) = -a_p(H_{Q,r}) \in \mathbb{Z}$ for a smooth genus-2 hyperelliptic curve $H_{Q,r}: Y^2 = t\, h_{4,r}(t)$ whose Jacobians for $\pm r$ are always $\mathbb{F}_p$-isogenous via Kani-Rosen decomposition of an $\mathbb{F}_p$-isomorphism of genus-4 Klein-four covers even though $H_{Q,r}$ and $H_{Q,-r}$ are generically geometrically non-isomorphic (proved via the closed-form half-normalized Clebsch transvectant ratio $R(u) = I_2^2/I_4$, witnessed at $p = 41, D = 2, Q = (9, 3)$). Nonsquare abscissas yield $A_8^{(D)}(Q) = -(s(a)/\sqrt{2})\, a_p(\mathcal{H}_Q) \in \mathbb{Z}\sqrt{2}$ for a smooth genus-4 curve $\mathcal{H}_Q: Y^2 = w\, F_4(w^2)$ with $a_p(\mathcal{H}_Q) \in 2\mathbb{Z}$.
4. **Howe-Zhu absolute simplicity and zero-pole-crossing $4 \times 4$ BGS recurrences:** We certify `58` canonical ordinary absolutely simple $D_4$ pairs (`25` distinct $(p, a_1, a_2)$ triples) across $p \in \{17, 41, 73\}$ (while excluding genuine $d = 2$ and $d = 4$ geometrically splitting counterexamples at $p = 41$ and torsion saturation on $E_1(\mathbb{F}_{17})$), and establish pole-free $4$-term Cartier-Manin recurrences yielding $\widetilde{O}(p^{1/2})$ exact signed recovery via Bostan-Gaudry-Schost (Theorems 14 and 15) unconditionally for $p > 64$ on both branches (using parity halving on $\mathcal{H}_Q$, or $p > 256$ by naive centered lifting).

## Files and verification

- Manuscript: [`main.tex`](main.tex), [`references.bib`](references.bib), [`main.bbl`](main.bbl), [`main.pdf`](main.pdf)
- Zero-import empty-axiom `[]` Lean 4.37.1 leaf modules formalizing selected algebraic, cyclotomic, and natural-number components (`6` leaves, `1,669` total lines, `1,424` active non-comment lines, max leaf `247 <= 250` active lines, `37` exported theorems): [`../lean_bundle/quartic_octic_j1728/`](../lean_bundle/quartic_octic_j1728/)
- Exact-cyclotomic Python verifier (`python3 -O`, `~1.6s`, zero floating-point roots of unity, sequential $O(p)$ Cartier-Manin checks): [`../verifiers/verify_quartic_octic_j1728.py`](../verifiers/verify_quartic_octic_j1728.py) ([`quartic_octic_j1728_receipt.json`](../verifiers/quartic_octic_j1728_receipt.json))
- Four-pass kernel audit harness (`lean`, `leanchecker-paranoid`, `con-leche --verified`, `nanoda_bin`): [`../verifiers/verify_multikernel.py`](../verifiers/verify_multikernel.py) ([`multikernel_verification_receipt.json`](../verifiers/multikernel_verification_receipt.json))
