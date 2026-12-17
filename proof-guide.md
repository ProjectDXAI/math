# Proof and Audit Guide (`ProjectDXAI/math`)

This guide maps every headline claim in **Division-Free Resultants, All-Density Modular Subset-Sum, and Algebraic Syzygies on Elliptic Curves** (`paper/main.pdf`) and the companion nodal/cuspidal $L_q[1/2]$ finite-scale audit (`notes/nodal_cuspidal_lhalf_audit.md`) to its exact zero-import Lean 4.37.0 theorem or deterministic certificate script, and states the exact boundary between what breaks and what holds.

## 1. One-Command Bare-Kernel Verification (< 70 Seconds Total)

Every Lean 4 file in `lean_bundle/` has **zero `import` lines** (zero Mathlib, zero Lake build). Anyone with `lean` (`v4.37.0`) and `python3` (`sympy`) can replay the entire repository offline:

```bash
LEAN_BIN="${LEAN:-$(command -v lean || echo ~/.elan/bin/lean)}"
for f in lean_bundle/*.lean lean_bundle/companions/*.lean; do "$LEAN_BIN" "$f"; done
python3 -O verify_flagship_certificates.py
python3 -O verify_nodal_cuspidal_lhalf_audit.py
```

## 2. Exact Claim-to-Kernel Map (Where Formal Proofs End and Finite Certificates Begin)

| Claim | Formal Bare-Kernel Lean 4 Scope (`[]` Empty Axioms) | Paper / Two-Prime Certificate Scope |
| :--- | :--- | :--- |
| **12-mul division-free monic $\mathrm{Res}_{3,3}$ & $3.73\times$ ZK witness cut** | `companions/Resultant.lean` (`209` `[]` thms): `cubic_twelve` over arbitrary `CRing R`, `MinorBound.five_products_required` ($\mathbb{F}_2$ nonlinear-decoder lower bound), `cubic_quadratic_six`, `quartic_cubic_fifteen`, `sym_twenty_two`, `quartic_thirty_one`, `zk_top_third_strict_linear_bound` | `verify_flagship_certificates.py`: symbolic $\mathbb{Z}$ check, all $4{,}096$ $\mathbb{F}_2$ pairs, $100$ random $\mathbb{Z}/2^{64}\mathbb{Z}$ tuples; Sec. 2.2 ($817 \to 219$ columns vs. Eagen 2022) |
| **All-density modular subset-sum in $< 2^{0.3400 n}$ time, $< 2^{0.2500 n}$ space** | `companions/Round71.lean` (`219` `[]` thms): `seven_iff_twenty_eight`, `octant_routing`, `telescope`, `collision_criterion`, `preimage_two_arcs`, Stirling-free `weighted_tilt`, `cubical_profile`, `curve_of_scales` ($5442 / 16008 < 0.3400$) | Sec. 3: unit-multiplier cyclic-arc uniformity across $\rho = n/\log_2 p \in (0, \infty)$ |
| **`secp256k1` Semaev summation collapses ($5\cdot 3^{m-1}$, $f_4$ rank $\le 3$, $f_6$ rank $68 < 70$)** | `ProofSigned.lean` (`207` `[]` thms): `alternatingRankFive`; `DXRG_Flagship_ZeroAxiom_Core.lean` (`28` `[]` thms): `aronhold_mu3_twist_invariance_cring` + inhabited `F_7` (`beta = 2`) non-vacuity witness | Sec. 4 & `verify_flagship_certificates.py`: Alder-Strassen $5\cdot 3^{m-1}$, 18-term self-isotropic $Q_4 = 0$, $82 \times 82$ curve-triple lower & upper rank $68$ over $p_{31}$ and $p_{\mathrm{secp}}$ |
| **`secp256k1` $256\text{ GiB} \to 84.26\text{ KiB}$ doubling-orbit evaluation & tower Hilbert laws** | `Wave12*.lean` (`6` `[]` thms): Boolean-free Vieta swap ladder; `Wave14*.lean` (`5` `[]` thms): 3-product Karatsuba section norm; `Sections70.lean` (`679` `[]` thms): graph unit $(x^3+7)^{-1}$; `FoldCertificates.lean` | Sec. 5, `certificates/graph0..4.json` ($10{,}440$ critical pairs), and two-prime syzygy rank check through $H_5(d) = 1024d - 10260$ ($d_5^\star = 23$) |
| **Two-coset $2B$ moment stencils & Thue-Morse progressions** | `companions/IntegralSLP.lean` (`295` `[]` thms): `sharp_single_test`, `adelic_l1_minimum`, `adelic_l2_minimum`; `companions/MorseWidth.lean` (`86` `[]` thms): `exact_endpoint_lower`, `minimum_is_achieved`, `least_step_from_four` | Sec. 6 & Sec. 7.2: local carry-split cumulant limit law $(\ln N_{h,c})/(\sqrt{h}\ln h) \Rightarrow \|Z\|/4$ |

## 3. Explicit Cryptographic Scope Boundary (No Alarmism, No Galactic Claims)

- **256-bit `secp256k1` private keys remain secure at $\Theta(\sqrt{N}) = 2^{128}$ group operations.** Proposition 4.5 proves right-way reductions from worst-case `Modular-Subset-Sum` and `3-SAT` into arbitrary-point elliptic zero-sum ideals $I_{\mathrm{arb}}$, explaining why generic algebraic/MinRank solvers stall exponentially.
- **Concrete finite wins vs. galactic asymptotics:** Unlike recent asymptotic preprints (`ePrint 2026/3020` requiring $> 2^{16}|G|^4$ terms below $2^{2^{2^{524279}}}$, or $L_q[1/2, \sqrt{12}]$ schedules evaluating to `337.11` to `670.77` bits at 256-bit scale in `notes/nodal_cuspidal_lhalf_audit.md`), every bound improvement in this repository holds at finite production sizes today.
