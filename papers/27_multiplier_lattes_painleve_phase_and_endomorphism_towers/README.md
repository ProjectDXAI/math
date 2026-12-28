# Paper XXVII: Zero-Root Logarithmic-Bell and Syzygy-Graded Bilinear-Macaulay Linearization of Multiplier-Augmented Lattes Pullbacks, Characteristic-q Cofactor-Painleve Phase Transitions, and Endomorphism-Tower Bases

**Author:** T.J. Barton (DX Research Group, DXRG Inc.)
**Hexagon:** [hexagon:2612.10312](https://hexagonmath.org/abs/2612.10312)
**Pages:** 18
**Lean 4.37.1 Formalization:** 5 standalone zero-explicit-import leaves (`543` active lines, max `131 <= 250` active lines per leaf, `36` exported theorems, literal `[]` axiom footprint across all 4 checking passes) in [`../../lean_bundle/multiplier_lattes_painleve/`](../../lean_bundle/multiplier_lattes_painleve/)
**Deterministic Verifier:** [`../../verifiers/verify_multiplier_lattes_painleve_towers.py`](../../verifiers/verify_multiplier_lattes_painleve_towers.py) (replays offline under `python3 -O` in `~28s`, writing [`../../verifiers/multiplier_lattes_painleve_towers_receipt.json`](../../verifiers/multiplier_lattes_painleve_towers_receipt.json))

## Core results

1. Zero-root Logarithmic-Bell dual-place linearization (Section 2): When $Q_R \Pi_L \equiv W^s \pmod{\psi^\nu}$ ($\nu = 4$ for squarefree $v = \psi^2$, $s \ge 2$; $\nu = 6$ for the Lattes cubic-gap tier with $s \ge 3$ and Tschirnhaus invariant $\gamma_2 = 0$), the derivation $\theta_\psi = \psi \frac{d}{dX}$ preserves $\psi$-adic valuation and gives a downward degree staircase $\deg A_j \le B - j(\deg\psi - 1)$. Clearing denominators forces $Q_R \mid A_\mu$ without taking $s$-th roots, giving blind recovery of $(Q_R, W)$ and full-rank exclusion on random inputs up to $R + (d_\psi - 1)/2 < r/6$ (squarefree) and $R < (r - 5)/4$ (cubic gap), verified on live 256-bit `secp256k1` even when $\gcd(s, p - 1) > 1$.
2. Syzygy-graded Bilinear-Macaulay linearization for generic $P(Y)$ (Section 3): For $\gamma_2 \neq 0$ and $p \nmid 42 m s$, the cleared Wronskian modulus $M_m = v_m \gcd(v_m, 2 v_m')$ and infinity row build a Bilinear-Macaulay matrix $T_d$. For $R = 1$, $T_d$ is strictly overdetermined for all $d \ge 2$ when $m \ge 5$ is odd or $m \ge 6$ is even (and for all $d \ge 3$ when $m \in \{3, 4\}$). For $R = 2$, the universal differential syzygy $M_2(u) - 2 M_1(X u) + M_0(X^2 u) \equiv 0$ generates an exact $(r - 2d - 1)$-dimensional kernel below degree $r$. Projecting onto the syzygy-free top degree band isolates rank 1 on planted split or irreducible quadratic multipliers $Q_2 \in \mathbb{F}_p[X]$ and certifies unconditional exclusion over $\overline{\mathbb{F}}_p^2$ on random inputs.
3. Characteristic-$q$ Hasse-Cartier periodicity, Airault-McKean-Moser forces, Hirota-Toda doubling, and the Cofactor-Painleve V-curve (Section 4): For $q > 7$, establishes $D^q(x) = 2 H_q y$ with $H_q \equiv t_q \pmod q$, exact interior force telescoping $\beta_j = \sum_{r = L - j + 1}^{L + j} 2 y(rG)$ versus torsion equilibrium $\beta_j \equiv 0$, fourth-order Painleve and sixth-order KdV-Novikov pole cancellations, pure-$x$ Hirota-Toda dyadic synthesis of $\Pi_{2^k}$ without square roots, and the exact V-shaped phase curve $d_{\min}(L) = \min(L - 1, 2(L_{\mathrm{full}} - L))$ on $E_7(\mathbb{F}_{163})$.
4. Calogero-Moser centrosymmetry and non-abelian $\mathrm{SL}_2$ monodromy visibility (Section 5): Proves centrosymmetric Krylov half-splitting on progression Calogero-Moser matrices and a sharp visibility-degree jump for $\mathrm{Tr}\,T_L(P) + \mathrm{Tr}\,T_L(-P)$ from degree 3 at $\varepsilon = 0$ to $2L - 2$ for $\varepsilon \neq 0$ across $L \in \{3, 4, 6, 8, 12\}$ on $E_7(\mathbb{F}_{349})$.
5. Endomorphism-tower bases and rational division-DAG Zariski dimension (Section 6): Shows middle-cut tensor-train saturation of $\Pi_{d^K - 1}$ in projective $[1 - \omega]$ and $[2]$-Lattes tower bases, and proves gauge upper bounds $\le (3m^2 + 7m + 6)/2$ for $m$-gate rational division DAGs versus $\le m^2 + 2m + 3$ for polynomial DAGs on $\mathbb{F}_p(E_7)$ with exact equality and movable-pole excess $m(m+3)/2$ certified via dual-number Jacobian rank for $m = 1$ to $5$.

## Reproducibility

```bash
python3 -O verifiers/verify_multiplier_lattes_painleve_towers.py
python3 -O verifiers/verify_multikernel.py --filter multiplier_lattes_painleve
```
