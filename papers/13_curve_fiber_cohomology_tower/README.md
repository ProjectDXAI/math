# Paper XIII: Curve-Fiber Reduction, Tame Arrangement Cohomology Vanishing, and the Unconditional Multi-Limb Tower Beyond $p^{5/16}$ on `secp256k1`

- **PDF:** [main.pdf](main.pdf)
- **LaTeX Source:** [main.tex](main.tex)
- **Lean 4.37.1 Empty-Axiom Bundle (`4` modules, `2,902` lines, `228` exported `[]` theorems):** [`lean_bundle/curve_fiber_cohomology_tower/`](../../lean_bundle/curve_fiber_cohomology_tower/)
  - `S8CurveFiberBreakthrough.lean` (`31` theorems, `[]`)
  - `MultiLimbFiberTower.lean` (`78` theorems, `[]`)
  - `UnconditionalCohomologyTower.lean` (`74` theorems, `[]`)
  - `UniversalAllRPeelingAndR4Core.lean` (`45` theorems, `[]`)
- **Deterministic Certificate Verifier:** [`verifiers/verify_curve_fiber_cohomology_tower.py`](../../verifiers/verify_curve_fiber_cohomology_tower.py)

## Highlights

1. **Log-Free $p^{5/16}$ (`2^{48.00}`) on Binary `SEC1(Q)`:** Fixed-$t=0$ submatrix shift-averaging + universal Markov lattice bound + exact `secp256k1` Crandall $K = 1$ bijection + $1\text{D}$ curve-fiber reduction + $4$-line $S_8/S_{8/7}$ M. Riesz ($C_8^{\mathrm{rect}} < 3.255$).
2. **Universal All-$k$ $S_{2k}$ M. Riesz & Multi-Limb Tower to $p^{1/4}$ (`2^{64}`):** Constructive proof of $(2k+1)^{2k} + (2k-1)^{2k} < 4(2k)^{2k}$ and $C_{\mathrm{Riesz}, 2k}^{\mathrm{rect}} < k + 3/5$ for every $k \ge 1$.
3. **Unconditional Single-Fixed-$\xi$ Breakthroughs at $r = 2, 3, 4$ with $\theta_0 = 0$:** Two-Step Tame Degeneration (Katz 1993 Affine Weak Lefschetz + ${}^p D^{\le 0}$ amplitude + Katz 2001 uniform Betti bounds), $3$-line Free-Edge Inertia Vanishing, Universal All-$d$ Stratified Vanishing, CM-$\omega$ $1 + \omega + \omega^2 = 0$ elimination, and Universal All-$r$ Minkowski-Schmidt Cofactor Peeling ($E_u + E_w \ge r + 1 > r$) unconditionally establish:
   - $r = 2$: $p^{3/10}(\log p)^{1/5}$ and `2^{51.20}` depth-2 $\mathsf{TC}^0$ gates on `secp256k1`;
   - $r = 3$: $p^{2/7}(\log p)^{c_3}$ and `2^{54.86}` gates on `secp256k1`;
   - $r = 4$: $p^{5/18}(\log p)^{c_4}$ and `2^{56.89}` gates on `secp256k1` (only `7.11` bits from the `2^{64}` Marchenko-Pastur limit).
