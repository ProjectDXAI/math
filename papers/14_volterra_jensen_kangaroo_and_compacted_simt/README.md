# Paper XIV: Exact Volterra-Jensen Kangaroo Infimum, Diffusion-Mixing Jump Scaling, and Zero-Divergence 3-Pass Stream-Compacted SIMT GPU Solver

**Hexagon:** [hexagon:2612.09741](https://hexagonmath.org/abs/2612.09741)

## Summary

- **Exact Global Volterra-Jensen Infimum (Section 2):** Proves `K_avg >= sqrt(3*pi/8) = 1.085401881837...` across all static and pre-collision adaptive `m = 2` parity negation Kangaroo schedules in the continuum Poisson collision-hazard model, with equality at `alpha* = 1/3`, Dirac Tame `rho_T* = (1/3) delta_0` (under full Wild span), and the unique nonnegative `C^1([0,1])` solution `f*` of `f*(x) + (3/2) int_0^{1-x} f*(x+s) f*(|x-s|) ds = 1` (proved via L^1 Markov positivity uniqueness, certified Newton-Kantorovich existence `h_K < 3e-4`, boundary slopes `3/2`, interior negative slope `-0.27137`, and exact corner jump `f''(1/2+) - f''(1/2-) = +18`). A mass-preserving 256-entry inverse-CDF LUT achieves `K_avg = 1.0854024` (`> sqrt(3*pi/8)`) and `K_max = 1.088547`.
- **Diffusion-Mixing Jump Scaling Law (Section 3):** Derives `W^2 <= (B * mu)^2 * L` (`mu_Volterra = c_mu * W / sqrt(L)`), fixing the `2^{-22}` classic small-jump deficit around Dirac Tame on `W = 2^{139}, B = 2^{28}, L = 2^{42}`.
- **Zero-Divergence 3-Pass Stream-Compacted CPU & SIMT GPU Architecture (Sections 4-5):** Eliminates 32-lane SIMT warp divergence (`12.88%` FieldM cost reduction vs. naive branching, `+14.79%` naive overhead), validated on standalone 896-key C CPU and 40-core M4 Max Metal GPU benchmarks.

## Verification Artifacts

- **Lean 4.37.1 Formalization (`../../lean_bundle/volterra_kangaroo_compacted_gpu/VolterraKangarooAndCompactedGPUCore.lean`):** 629 lines, zero explicit imports (implicit `Init` prelude only), 72 exported theorems (19 domain theorems + 53 constructive Nat/List preliminaries), literal `[]` axioms, verified across four verification stages and three distinct kernel implementations.
- **Deterministic Python Verifier (`../../verifiers/verify_volterra_kangaroo_and_compacted_gpu.py`):** Safe under `python3 -O`, verifies `N = 1000 / 2000` Newton-Richardson solution, Kantorovich `h_K`, mass-preserving 256-LUT, all 5 rows / 4 columns of Table 1, integer conservation identities, and SIMT GPU rational bounds (`volterra_kangaroo_and_compacted_gpu_receipt.json`).
