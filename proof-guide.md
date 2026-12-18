# Proof and Audit Guide (`ProjectDXAI/math`)

This guide maps every headline claim across all four works in [`papers/`](papers/) to its standalone zero-import Lean 4.37.0 theorem (`18` modules, `43,072` lines, `3,762` machine-checked theorems in [`lean_bundle/`](lean_bundle/)) or deterministic certificate script in [`verifiers/`](verifiers/), and states the exact boundary between what breaks and what holds.

## 1. One-Command Bare-Kernel Verification

Every Lean 4 file in [`lean_bundle/`](lean_bundle/) has **zero `import` lines** (zero Mathlib, zero Lake build). Anyone with `lean` (`v4.37.0`) and `python3` (`sympy`) can replay the entire repository offline:

```bash
# Run all 18 zero-import Lean 4 modules + all 4 Python verifiers
python3 verifiers/run_all.py
```

Or run the individual steps directly:

```bash
LEAN_BIN="${LEAN:-$(command -v lean || echo ~/.elan/bin/lean)}"
for f in \
  lean_bundle/*.lean \
  lean_bundle/companions/*.lean \
  lean_bundle/plucker_channels/*.lean \
  lean_bundle/coalescence_tomography/*.lean; do
  "$LEAN_BIN" "$f"
done

python3 -O verifiers/verify_flagship_certificates.py
python3 -O verifiers/verify_plucker_channels_and_lcp.py
python3 -O verifiers/verify_coalescence_fibring_and_tomography.py
python3 -O verifiers/verify_nodal_cuspidal_lhalf_audit.py
```

## 2. Exact Claim-to-Kernel Map (Where Formal Proofs End and Finite Certificates Begin)

| Claim | Formal Bare-Kernel Lean 4 Scope (`[]` Empty Axioms) | Paper / Multi-Ring Certificate Scope |
| :--- | :--- | :--- |
| **12-mul $\mathrm{Res} _ {3,3}$, 26-mul $\mathrm{Res} _ {4,4}$, 30-mul $\mathrm{Res} _ {5,4}$ & $3.73\times$ ZK witness cut** | [`companions/Resultant.lean`](lean_bundle/companions/Resultant.lean) (`209` `[]` thms): `cubic_twelve`, `MinorBound.five_products_required`, `cubic_quadratic_six`, `quartic_cubic_fifteen`, `sym_twenty_two`, `quartic_thirty_one`, `zk_top_third_strict_linear_bound`; [`plucker_channels/PluckerQuarticAndDicksonChannels.lean`](lean_bundle/plucker_channels/PluckerQuarticAndDicksonChannels.lean) (`320` `[]` thms): 26-product compound Plucker $\mathrm{Res} _ {4,4}$ & 10-var ideal syzygy | [`verifiers/verify_flagship_certificates.py`](verifiers/verify_flagship_certificates.py) & [`verifiers/verify_plucker_channels_and_lcp.py`](verifiers/verify_plucker_channels_and_lcp.py): symbolic $\mathbb{Z}$ identity (34 & 219 terms), exhaustive $\mathbb{F} _ 2$ pairs (`4,096`, `256`, `512`), $\mathbb{Z}/2^{64}\mathbb{Z}$ & Goldilocks-64; [Paper I](papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) Sec. 2.2 ($817 \to 219$ cols vs. Eagen 2022) & [Paper II](papers/02_plucker_channels_and_lcp/main.pdf) Sec. 2 |
| **Dynamical channel separation rank & Ritt integrability separation** | [`plucker_channels/DynamicalChannels.lean`](lean_bundle/plucker_channels/DynamicalChannels.lean) (`253` `[]` thms) & [`PluckerQuarticAndDicksonChannels.lean`](lean_bundle/plucker_channels/PluckerQuarticAndDicksonChannels.lean) (`320` `[]` thms): triangular translation lower bound, Ritt quadratic commutation vs. full 2-slot prefix saturation, dyadic cycle rank `6`, Dickson product-to-sum & width-31 collisions | [Paper II](papers/02_plucker_channels_and_lcp/main.pdf) Sec. 3 & [`verifiers/verify_plucker_channels_and_lcp.py`](verifiers/verify_plucker_channels_and_lcp.py): cycle rank `6` / `10`, all 6 quadratics $c \in \{0,-2,1,-1,3,5\}$ saturating capacity, Dickson 4-slot Euler-totient deficit (`[6, 5, 4]` at $w = 17$) |
| **Rank-2 Cauchy-Loewner Homogeneous Linear Complementarity (`HLCP`)** | [`plucker_channels/CauchyLoewnerHLCP.lean`](lean_bundle/plucker_channels/CauchyLoewnerHLCP.lean) (`27` `[]` thms): `cauchy_loewner_shifted_rank2_regularization`, `hlcp_to_regularized_lcp_fixed_point`, all 4 PPT blocks (`loewner_ppt_block1..4`), `nonvacuity_f2_ppt_schur_witness` | [Paper II](papers/02_plucker_channels_and_lcp/main.pdf) Sec. 4 & [`verifiers/verify_plucker_channels_and_lcp.py`](verifiers/verify_plucker_channels_and_lcp.py): 10 chained $O(n)$ Rank-2 generator Principal Pivot Transforms matching dense $O(n^3)$ pivots exactly |
| **Non-homomorphic PFR entropic fibring, harmonic coalescence, mod $2j$ frontier rings & tomography** | [`coalescence_tomography/HarmonicCoalescence.lean`](lean_bundle/coalescence_tomography/HarmonicCoalescence.lean) (`272` `[]` thms), [`ShannonKingmanDuality.lean`](lean_bundle/coalescence_tomography/ShannonKingmanDuality.lean) (`445` `[]` thms), [`ToeplitzFrontierRing.lean`](lean_bundle/coalescence_tomography/ToeplitzFrontierRing.lean) (`405` `[]` thms), [`MarginTomography.lean`](lean_bundle/coalescence_tomography/MarginTomography.lean) (`8` `[]` thms) | [Paper III](papers/03_coalescence_fibring_and_tomography/main.pdf) & [`verifiers/verify_coalescence_fibring_and_tomography.py`](verifiers/verify_coalescence_fibring_and_tomography.py): non-abelian $S _ 4$ seesaw residual $< 10^{-15}$, sign-rank $\le 3$ vs. rank $p$, zero-collision mod $2j$ rings, $2^k \times 2^k$ Prouhet-Thue-Morse degree $k$ separation $2^{k(k-1)/2} k!$ |
| **All-density modular subset-sum in $< 2^{0.3400 n}$ time, $< 2^{0.2500 n}$ space** | [`companions/Round71.lean`](lean_bundle/companions/Round71.lean) (`219` `[]` thms): `seven_iff_twenty_eight`, `octant_routing`, `telescope`, `collision_criterion`, `preimage_two_arcs`, Stirling-free `weighted_tilt`, `cubical_profile`, `curve_of_scales` ($5442 / 16008 < 0.3400$) | [Paper I](papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) Sec. 3: unit-multiplier cyclic-arc uniformity across $\rho = n / \log _ 2 p \in (0, \infty)$ |
| **`secp256k1` Semaev summation ($5 \cdot 3^{m-1}$, $f _ 4$ rank $\le 3$, $f _ 6$ rank $68 < 70$) & doubling towers** | [`ProofSigned.lean`](lean_bundle/ProofSigned.lean) (`207` `[]` thms), [`DXRG_Flagship_ZeroAxiom_Core.lean`](lean_bundle/DXRG_Flagship_ZeroAxiom_Core.lean) (`28` `[]` thms), [`Sections70.lean`](lean_bundle/Sections70.lean) (`679` `[]` thms), [`CurveSections.lean`](lean_bundle/CurveSections.lean) (`280` `[]` thms), [`FoldCertificates.lean`](lean_bundle/FoldCertificates.lean) (`18` thms), `Wave12*.lean`, `Wave14*.lean` | [Paper I](papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) Sec. 4 & Sec. 5, [`certificates/graph0..4.json`](certificates/) ($10{,}440$ critical pairs), and two-prime rank checks over $p _ {31}$ and $p _ {\mathrm{secp}}$ ($H _ 5(d) = 1024d - 10260$ at $d _ 5^\star = 23$) |
| **Two-coset $2B$ moment stencils & Thue-Morse progressions** | [`companions/IntegralSLP.lean`](lean_bundle/companions/IntegralSLP.lean) (`295` `[]` thms): `sharp_single_test`, `adelic_l1_minimum`, `adelic_l2_minimum`; [`companions/MorseWidth.lean`](lean_bundle/companions/MorseWidth.lean) (`86` `[]` thms): `exact_endpoint_lower`, `minimum_is_achieved`, `least_step_from_four` | [Paper I](papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) Sec. 6 & Sec. 7.2: local carry-split cumulant limit law $(\ln N _ {h,c}) / (\sqrt{h}\ln h) \Rightarrow \lvert Z \rvert / 4$ |
| **Finite-scale $L _ q[1/2]$ elliptic-net bounds & 1D/2D algebraic-group obstructions** | Rational Weierstrass positivity, Newton-polygon, and $\mathbb{Z}[\omega]$ UFD proofs ([Audit IV](papers/04_nodal_cuspidal_lhalf_audit/main.pdf) Thms. 3.1, 3.2, 4.1) | [`verifiers/verify_nodal_cuspidal_lhalf_audit.py`](verifiers/verify_nodal_cuspidal_lhalf_audit.py): exact $\mathbb{F} _ p(S) \to \mathbb{F} _ p[S]$ Stickelberger clearing (`18/18` vectors), `O_2(Z)` order-3 exclusion, and 80-digit coercivity-certified `256`-bit surrogate minima (`670.77`, `337.11`, `129.17` bits) |

## 3. Explicit Cryptographic Scope Boundary (No Alarmism, No Galactic Claims)

- **256-bit `secp256k1` private keys remain secure at $\Theta(\sqrt{N}) = 2^{128}$ group operations.** [Paper I](papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) Proposition 4.5 proves right-way reductions from worst-case `Modular-Subset-Sum` and `3-SAT` into arbitrary-point elliptic zero-sum ideals $I _ {\mathrm{arb}}$, explaining why generic algebraic and MinRank solvers stall exponentially.
- **Concrete finite wins vs. galactic asymptotics:** Unlike recent asymptotic preprints (`ePrint 2026/3020` requiring $> 2^{16}\lvert G \rvert^4$ terms below $2^{2^{2^{524279}}}$, or $L _ q[1/2, \sqrt{12}]$ schedules evaluating to `337.11` to `670.77` bits at 256-bit scale in [Audit IV](papers/04_nodal_cuspidal_lhalf_audit/main.pdf)), every bound improvement in this repository holds at finite production sizes today.
