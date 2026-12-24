# Paper XIII: Curve-Fiber Reduction, Tame Arrangement Cohomology Vanishing, and the Unconditional Multi-Limb Tower Beyond $p^{5/16}$ on `secp256k1`

- **PDF:** [main.pdf](main.pdf)
- **LaTeX Source:** [main.tex](main.tex)
- **Lean 4.37.1 Empty-Axiom Bundle (`6` modules, `4,924` lines, `371` exported `[]` theorems):** [`lean_bundle/curve_fiber_cohomology_tower/`](../../lean_bundle/curve_fiber_cohomology_tower/)
  - `S8CurveFiberBreakthrough.lean` (`31` theorems, `[]`)
  - `MultiLimbFiberTower.lean` (`78` theorems, `[]`)
  - `UnconditionalCohomologyTower.lean` (`74` theorems, `[]`)
  - `UniversalAllRPeelingAndR4Core.lean` (`45` theorems, `[]`)
  - `SubspaceDegenerationAndR5R6Core.lean` (`63` theorems, `[]`)
  - `MinkowskiCovolumeAndAllRMatroidsCore.lean` (`80` theorems, `[]`)
- **Deterministic Certificate Verifier:** [`verifiers/verify_curve_fiber_cohomology_tower.py`](../../verifiers/verify_curve_fiber_cohomology_tower.py)

## Highlights

1. **Log-Free $p^{5/16}$ (`2^{48.00}`) on Binary `SEC1(Q)`:** Fixed-$t=0$ submatrix shift-averaging + universal Markov lattice bound + exact `secp256k1` Crandall $K = 1$ bijection + $1\text{D}$ curve-fiber reduction + $4$-line $S_8/S_{8/7}$ M. Riesz ($C_8^{\mathrm{rect}} < 3.255$).
2. **Universal All-$k$ $S_{2k}$ M. Riesz & Multi-Limb Tower to $p^{1/4}$ (`2^{64}`):** Constructive proof of $(2k+1)^{2k} + (2k-1)^{2k} < 4(2k)^{2k}$ and $C_{\mathrm{Riesz}, 2k}^{\mathrm{rect}} < k + 3/5$ for every $k \ge 1$.
3. **Unconditional Single-Fixed-$\xi$ Breakthroughs at $r = 2, 3, 4, 5, 6$ with $\theta_0 = 0$:** Subspace-Restricted Two-Step Degeneration on codimension-$c$ linear subspaces $Y = H_{\mathrm{alt}} \cap H_{I_1} \cap \dots \cap H_{I_\Delta}$ (general-sheaf Katz 1993 Affine Weak Lefschetz + ${}^p D^{\le 0}$ relative amplitude), $1$-Scalar $\Lambda_{q_0}$ Boundary-Stalk Factorization, $3$-line Free-Edge Inertia Vanishing, Universal All-$d$ Stratified Vanishing, CM-$\omega$ $1 + \omega + \omega^2 = 0$ elimination, Universal All-$r$ Minkowski-Schmidt Cofactor Peeling ($E_u + E_w \ge r + 1 > r$), Universal Under-Rank/Over-Rank/Collision-Graph Laws, and Exact Unshifted-Difference Hadamard (`t^{t/2} M^t` clearing live `secp256k1` through $r = 6$) unconditionally establish:
   - $r = 2$: $p^{3/10}(\log p)^{1/5}$ and `2^{51.20}` depth-2 $\mathsf{TC}^0$ gates on `secp256k1`;
   - $r = 3$: $p^{2/7}(\log p)^{c_3}$ and `2^{54.86}` gates on `secp256k1`;
   - $r = 4$: $p^{5/18}(\log p)^{c_4}$ and `2^{56.89}` gates on `secp256k1`;
   - $r = 5$: $p^{3/11}(\log p)^{c_5}$ and `2^{58.18}` gates on `secp256k1`;
   - $r = 6$: $p^{7/26}(\log p)^{c_6}$ and `2^{59.08}` gates on `secp256k1` (only `4.92` bits from the `2^{64}` Marchenko-Pastur limit).
4. **Shattering the $r \ge 7$ Mod-$p$ Barrier Through $r = 40$ (Explicit HKZ Through $r = 14$) & Universal All-$r$ Multi-Pinched Collision / Over-Rank Vanishing:** Three-tier effective mod-$p$ rank-drop elimination clears live 256-bit `secp256k1` through $r = 46$ (CM $r = 45$, Blockwise $p^{1/2}$ Rank Rigidity), $r = 40$ (Joint $2r$-Dim Covolume-Gap Impossibility of all $s \ge 2$ drops, `2^{63.21}` gates), and $r = 14$ (Primitive-Cofactor Height-Cancellation explicit HKZ constant $< p_{\mathrm{secp}}^{1/2}$, `2^{61.79}` gates). Disproving naive $s_{\mathrm{rel}}(G_{\mathrm{red}}) \le d_{\mathrm{col}}$ on $w_1 = w_3 = w_5$ ($s_{\mathrm{rel}} = 3, 4 > 2$ at $r = 4, 5$), $Y_1 / Y_2$ factorization + $G$-eigenspace directness + parity-component inequality $2(u_{\mathrm{dead}} + w_{\mathrm{dead}}) + u_1 \le \Delta E$ + exact vanishing-cycles $\max$-formula unconditionally seal **every** multi-pinched collision graph and **every** one- and two-sided over-rank stratum for **all $r \ge 2$** (retroactively sealing $r = 4, 5, 6$), alongside exact $Y_2 / Y_{\mathrm{short}}$ duality.
