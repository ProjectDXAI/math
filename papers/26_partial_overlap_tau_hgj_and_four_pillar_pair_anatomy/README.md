# Paper XXVI: Partial-Overlap Representation-Tree Reductions and a Four-Pillar Complexity Anatomy of Non-Homomorphic Elliptic Pair Predicates

**Author:** T.J. Barton (DX Research Group, DXRG Inc.)
**Hexagon:** [hexagon:2612.10247](https://hexagonmath.org/abs/2612.10247)
**Pages:** 18
**Lean 4.37.1 Formalization:** 6 standalone zero-explicit-import leaves (`823` active lines, max `233 <= 250` active lines per leaf, `40` exported theorems, literal `[]` axiom footprint across all 4 checking passes) in [`../../lean_bundle/tau_hgj_four_pillar_anatomy/`](../../lean_bundle/tau_hgj_four_pillar_anatomy/)
**Deterministic Verifier:** [`../../verifiers/verify_tau_hgj_four_pillar_anatomy.py`](../../verifiers/verify_tau_hgj_four_pillar_anatomy.py) (replays offline under `python3 -O` in `~5.4s`, writing [`../../verifiers/tau_hgj_four_pillar_receipt.json`](../../verifiers/tau_hgj_four_pillar_receipt.json))

## Core Results

1. **Non-Heuristic Partial-Overlap $\tau$-HGJ and Pure 1D Progression-Grid Reductions (Theorems 2.3 and 2.4):** Proves via random sign-flip rebalancing, fixed-sign binary-sum injectivity, unconditional linearity of expectation over random translations, and a Paley-Zygmund plus Markov bound under pairwise autocorrelation $\mathcal{E}_\Pi(U) \le C \rho^2$ that any implicit pair filter running in $O(L^\alpha + K_{\mathrm{out}})$ with $\alpha \in [1, 2)$ solves $n$-bit prime-order short-interval discrete logarithms in $\tilde{O}(C^2 n \cdot 2^{E_{\mathrm{HGJ}}(\alpha) n})$ time with $E_{\mathrm{HGJ}}(\alpha) = \alpha / (8(c_r + \alpha c_u)) < 1/2$, while pure 1D progression-grid filters attain exact closed-form optimal overlap $\tau_{\mathrm{grid}}^*(\alpha) = (2 - \alpha)/(4 - \alpha)$. Validated end-to-end on live smooth-order $j = 0$ curves through $n = 36$ ($2^{36} = 68.7\text{B}$ keys).
2. **Pillar 1 (Forster Sign-Rank vs. Linial-Shraibman $\gamma_2^\infty$):** Cleanly separates $\operatorname{rank}_\pm(2 M_\Pi - J) \ge \min(\rho, 1-\rho)L/\|W\|_{\mathrm{op}}$ from $\min(\gamma_2, \operatorname{mc}) \ge \gamma_2^\infty \ge 2\rho(1-\rho)L/\|W\|_{\mathrm{op}}$, contrasted against a boundary-free trigonometric proof that modular addition has sign-rank $\le 3$.
3. **Pillar 2 (Linear Expander Mixing and Zarankiewicz Wire Bounds):** Proves the linear spectral wire floor $W_0(M_\Pi), W_1(M_\Pi) \ge 2\rho(1-\rho)L^2 / \|W\|_{\mathrm{op}}$ and unbalanced $K_{s+1,t+1}$-free (plus sharpened nonempty) Zarankiewicz bounds; live 256-bit `secp256k1` sixteenth-density predicates at $L = 512$ are exhaustively certified $K_{4,4}$-free ($W_1^{\mathrm{Zar}} \in [5{,}422.67, 5{,}531.33] > 5{,}163$ dyadic cover UB on modular addition).
4. **Pillar 3 (Small-Prime $\mathbb{F}_q$-Rank, 2D WHT Flatness, and Bounded-Entry Real Rigidity):** Separates live 256-bit `secp256k1` ($\operatorname{rk}_{\mathbb{F}_q} \ge L - 2$ across $q \in \{2,3,5,7\}$, $\eta_{L/8} > 0.619$) from $\mathrm{IP}_2$ ($\operatorname{rk}_{\mathbb{F}_2} = \log_2 L$) and modular addition.
5. **Pillar 4 (Commutative-Ring Quartic Chord Discriminant and Functorial Torsion Vanishing):** Proves $D(P, R - P) = \lambda^4 - 6 x_R \lambda^2 - 8 y_R \lambda - (3 x_R^2 + 4a)$ over any commutative ring, forcing every nonzero homogeneous or non-homogeneous bivariate test $F(N, D) = 0$ over $\mathbb{F}_p$ to obey $\deg(F) \ge \min(|S_X|, \lceil(|E(\mathbb{F}_p)| - 6)/8\rceil)$ (attaining exact sharp multiplicity $8$ across all $10{,}636$ chord pairs on $E_0(\mathbb{F}_{10477})$), paired with universal $N$-torsion vanishing and exact `secp256k1` Kummer factorization $p - 1 = 564{,}522 \cdot q_{237}$.
6. **Exact 12-Class Taxonomy ($\mathcal{C}^* = \mathcal{C}_1^* \cup \mathcal{C}_2^*$):** Partitions twelve explicit algorithmic models into ten eliminated families and strictly two surviving branches: heavy global Bohr/Fourier modes ($\mathcal{C}_1^*$) and non-monotone direct-sum circuit compression ($\mathcal{C}_2^*$).

## Reproducibility

```bash
python3 -O verifiers/verify_tau_hgj_four_pillar_anatomy.py
python3 -O verifiers/verify_multikernel.py --filter tau_hgj_four_pillar_anatomy
```
