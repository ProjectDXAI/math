<h1 align="center">Math</h1>

<p align="center">
  Mathematical preprints, zero-import Lean 4 formalizations, and reproducible computational certificates<br>
  <strong>DX Research Group (<a href="https://dxrg.ai">dxrg.ai</a> · <a href="https://www.dxap.ai">dxap.ai</a>)</strong><br>
  <a href="papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf">Paper I (Resultants, Subset-Sum &amp; EC Syzygies)</a> ·
  <a href="papers/02_plucker_channels_and_lcp/main.pdf">Paper II (Compound Plucker, Channels &amp; LCP)</a> ·
  <a href="papers/03_coalescence_fibring_and_tomography/main.pdf">Paper III (Entropic Fibring, Coalescence &amp; Tomography)</a> ·
  <a href="papers/04_nodal_cuspidal_lhalf_audit/main.pdf">Audit IV (Nodal &amp; Cuspidal L[1/2] Bounds)</a> ·
  <a href="papers/05_amnesic_orchestration/main.pdf">Paper V (Amnesic Orchestration)</a> ·
  <a href="papers/06_g18_elliptic_characters_hgm_kirillov/main.pdf">Paper VI (G18 Characters, HGM &amp; Kirillov)</a> ·
  <a href="papers/07_finite_scale_complements_crypto_notes/main.pdf">Paper VII (Crypto-Notes Complements &amp; 4-Kernel Audit)</a> ·
  <a href="papers/08_perverse_x4_p_one_third_and_sec1_circuit_bounds/main.pdf">Paper VIII (Perverse X4 p^(1/3) &amp; SEC1 Circuit Bounds)</a> ·
  <a href="papers/09_variational_rejection_kangaroo_and_jump_oracle/main.pdf">Paper IX (Var-SOTA-F Kangaroo &amp; EllipticJumpOracle)</a> ·
  <a href="papers/10_nonhomomorphic_parseval_pell_and_gf2_loci/main.pdf">Paper X (Parseval Duality, K3 Pell &amp; GF(2) Loci)</a> ·
  <a href="papers/11_border_circuit_ideals_and_logfree_elliptic_tc0/main.pdf">Paper XI (Border Circuit Ideals &amp; Log-Free Elliptic TC^0)</a> ·
  <a href="proof-guide.md">Proof Guide</a> ·
  <a href="lean_bundle/">Lean 4 (4,493 Theorems · 4 Kernels)</a>
</p>

---

## Releases

| Work | Formal Bare-Kernel Lean 4 & Computational Certificate Scope |
| :--- | :--- |
| **I. Division-Free Resultants, All-Density Modular Subset-Sum, and Algebraic Syzygies on Elliptic Curves**<br>*T.J. Barton (DX Research Group)* · Dec 2026 · 24 pages (`arXiv:2612.29654` · `cs.AI`)<br>[arXiv](https://arxiv.org/abs/2612.29654) · [HF Paper](https://huggingface.co/papers/2612.29654) · [PDF](papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf) · [Download](papers/01_resultants_subset_sum_and_ec_syzygies/main.pdf?raw=1) · [TeX](papers/01_resultants_subset_sum_and_ec_syzygies/main.tex) · [Proof Guide](proof-guide.md) | **11 standalone zero-import Lean 4.37.0 modules** (`25,961` lines, `2,032` theorems, `2,015` with empty axiom footprint `[]`, `< 58s` bare-kernel replay) + Groebner staircase certificates ([`certificates/`](certificates/)) + multi-ring / two-prime verifier ([`verifiers/verify_flagship_certificates.py`](verifiers/verify_flagship_certificates.py)) |
| **II. Compound Plucker Contraction for Division-Free Resultants, Bipartite Separation Rank of Dynamical Channels, and Rank-2 Cauchy-Loewner Complementarity**<br>*T.J. Barton (DX Research Group)* · Dec 2026 · 12 pages (`cs.AI, cs.SC, cs.CC, cs.DS, cs.GT`)<br>[PDF](papers/02_plucker_channels_and_lcp/main.pdf) · [Download](papers/02_plucker_channels_and_lcp/main.pdf?raw=1) · [TeX](papers/02_plucker_channels_and_lcp/main.tex) · [Verifier](verifiers/verify_plucker_channels_and_lcp.py) | **3 standalone zero-import Lean 4.37.0 modules** (`5,978` lines, `600` theorems, `100%` empty axiom footprint `[]` in [`lean_bundle/plucker_channels/`](lean_bundle/plucker_channels/)): `26`-mul monic $\mathrm{Res} _ {4,4}$ and `30`-mul $\mathrm{Res} _ {5,4}$, Ritt integrability vs. bipartite channel rank, Dickson partial-cycle rank-loss law, and $O(n)$ Rank-2 Cauchy-Loewner Principal Pivot Transforms for Homogeneous Linear Complementarity |
| **III. Non-Homomorphic Entropic Fibring, Harmonic Coalescence Duality, Zero-Collision Frontier Rings, and Higher-Moment Matrix Tomography**<br>*T.J. Barton (DX Research Group)* · Dec 2026 · 11 pages (`cs.AI, cs.DS, cs.IT, cs.CC, cs.DM`)<br>[PDF](papers/03_coalescence_fibring_and_tomography/main.pdf) · [Download](papers/03_coalescence_fibring_and_tomography/main.pdf?raw=1) · [TeX](papers/03_coalescence_fibring_and_tomography/main.tex) · [Verifier](verifiers/verify_coalescence_fibring_and_tomography.py) | **4 standalone zero-import Lean 4.37.0 modules** (`11,133` lines, `1,130` theorems, `100%` empty axiom footprint `[]` in [`lean_bundle/coalescence_tomography/`](lean_bundle/coalescence_tomography/)): non-homomorphic PFR entropic Ruzsa fibring (even on non-abelian groups), $\Theta(j \log j)$ harmonic coalescence & Shannon-Kingman space-time duality, zero-collision modulo $2j$ circular frontier rings, exponent `1.0625` Toeplitz-harmonic filtering, and Prouhet-Thue-Morse moment non-uniqueness |
| **IV. Exact Finite-Scale Bounds and 1D/2D Algebraic-Group Obstructions for Nodal and Cuspidal $L _ q[1/2]$ Elliptic-Net Algorithms**<br>*T.J. Barton (DX Research Group)* · Dec 2026 · 6 pages (`cs.CR, cs.SC, math.NT, math.AG`)<br>[PDF](papers/04_nodal_cuspidal_lhalf_audit/main.pdf) · [Download](papers/04_nodal_cuspidal_lhalf_audit/main.pdf?raw=1) · [TeX](papers/04_nodal_cuspidal_lhalf_audit/main.tex) · [Summary](papers/04_nodal_cuspidal_lhalf_audit/README.md) · [Verifier](verifiers/verify_nodal_cuspidal_lhalf_audit.py) | Exact $\mathbb{F} _ p(S)$ rational-function Stickelberger recovery on $E _ S^{\mathrm{cusp}} : y^2 = x^3 + 7S$, all-orders $\wp'' = 6\wp^2$ cuspidal degree $6m$ positivity, 2D $(\mathbb{G} _ m)^2$ Newton-polygon/UFD single-divisor Laurent non-divisibility, and 80-digit coercivity-certified `256`-bit surrogate upper-bound minima |
| **V. Amnesic Orchestration: Multi-Model Agentic Mathematical Discovery on Small Token Budgets**<br>*T.J. Barton and DX Research Group* · Dec 2026 · 15 pages (`arXiv:2612.29781` · `cs.AI`)<br>[arXiv](https://arxiv.org/abs/2612.29781) · [HF Paper](https://huggingface.co/papers/2612.29781) · [HF Dataset](https://huggingface.co/datasets/DXRG/amnesic-orchestration-and-lean4-math) · [PDF](papers/05_amnesic_orchestration/main.pdf) · [Download](papers/05_amnesic_orchestration/main.pdf?raw=1) · [TeX](papers/05_amnesic_orchestration/main.tex) · [Summary](papers/05_amnesic_orchestration/README.md) · [Figures](papers/05_amnesic_orchestration/figures/) | Multi-model agentic systems study (`LABRAT` + `ChatSnap`) across `809` long-context sessions (`98.11%` exact edit recall past `500k` tokens; `-32.4%` tool drop from **Frame Lock** after `1` stop past `200k` chars), `54.8k` to `1.8k`-token zero-LLM `Carry` **Context Shedding**, `97,067` median output tokens/episode (`1,916` math episodes), and 5-family role division (**Gemini 4 Carbon**, **GPT-6.2/6.3 Astra**, **Claude Fable 5.2 / Opus 5.5**, **Nous Research Hermes 3/4 + Hermes Agent**, and **Qwen4**) |
| **VI. Exact $G _ {18}$ Cubic Character-Sum Reductions, Universal Halphen-Gauss-Manin $p$-Curvature and Double-Pole Crystalline Stabilization, and Affine Kirillov Factorization of Elliptic Chord-Product Kernels**<br>*T.J. Barton (DX Research Group)* · Dec 2026 · 13 pages (`math.NT, math.AG, cs.SC, cs.DS, cs.LO`)<br>[PDF](papers/06_g18_elliptic_characters_hgm_kirillov/main.pdf) · [Download](papers/06_g18_elliptic_characters_hgm_kirillov/main.pdf?raw=1) · [TeX](papers/06_g18_elliptic_characters_hgm_kirillov/main.tex) · [Summary](papers/06_g18_elliptic_characters_hgm_kirillov/README.md) · [Verifier](verifiers/verify_g18_hgm_kirillov.py) | **3 standalone zero-import Lean 4.37.1 modules** (`3,239` lines, `165` theorems, `100%` empty axiom footprint `[]` in [`lean_bundle/elliptic_hgm_kirillov/`](lean_bundle/elliptic_hgm_kirillov/)): $G _ {18}$ Kani-Rosen splitting of cubic abscissa autocorrelations to the universal $X _ 1(3)$ elliptic curve ($O(p^{1/4})$ BSGS / $\tilde{O}(\log^4 p)$ SEA) + norm-1 torus genus-2 Clebsch-Bolza pullback, zero-period Halphen-Gauss-Manin ODE with rank-1 Katz-Igusa $p$-curvature, pure char-$p$ anomalous logarithm, and constant-$m=4$ double-pole $k = p^2$ stabilization, plus 1D $\mathbb{F} _ p$ affine Kirillov $O(L \cdot p)$ kernel reduction on a quartic dual curve |
| **VII. Finite-Scale Sub-Quadratic Modular Pair Filtering, Non-Natural Algebraic Folding and Border-VBP Obstructions, Secondary Complexity Exponents, and Four-Kernel Zero-Import Verification: Quantitative Complements to `anthropics/crypto-notes`**<br>*T.J. Barton (DX Research Group)* · Dec 2026 · 11 pages (`cs.CC, cs.CR, cs.SC, math.NT, cs.LO`)<br>[PDF](papers/07_finite_scale_complements_crypto_notes/main.pdf) · [Download](papers/07_finite_scale_complements_crypto_notes/main.pdf?raw=1) · [TeX](papers/07_finite_scale_complements_crypto_notes/main.tex) · [Summary](papers/07_finite_scale_complements_crypto_notes/README.md) · [Verifier](verifiers/verify_crypto_notes_complements.py) · [4-Kernel Audit](verifiers/verify_multikernel.py) | **3 standalone zero-import Lean 4.37.1 modules** (`1,533` lines, `136` theorems, `100%` empty axiom footprint `[]` in [`lean_bundle/crypto_notes_complements/`](lean_bundle/crypto_notes_complements/)) + **4-kernel independent audit across all `26/26` repository modules** (`lean`, `leanchecker-paranoid`, `con-leche --verified`, `nanoda_bin`, `4,231` exported theorems, `154.08s`): exact `9`-AND $\mathbb{F} _ 2$ collapse of $\mathrm{Res} _ {3,3}$ and codimension-2 cap $d+2$ on Note `000144` lucky-subspace bounds, Dirichlet CF local rank-3 $O(L^{1.60})$ / $O(L^{4/3}p^{1/3}\log L)$ modular pair filtering, above-$W^2$ Chebyshev Poisson-dual Legendre screening (`10.67x` op drop, `861.81x` wall speedup), non-natural Border-VBP Koszul-Plucker syzygies ($4m+1 < m^2$) and Commutative Endomorphism Descent ($|G _ f| \le 6$), sub-half secondary complexity exponents under $W^2 \ge 4N$, Cauchy-Schur central-binomial ranks $\binom{2B}{B}$, and MPS / Clifford+T quantum floors |
| **VIII. Breaking the Additive $p^{3/8}$ Bilinear Reshaping Wall to $p^{1/3}(\log p)^3$ and Unconditional Exponential Circuit Lower Bounds on Compressed Elliptic Curve Public Keys**<br>*T.J. Barton (DX Research Group)* · Dec 2026 · 13 pages (`cs.CC, math.NT, math.AG, cs.CR, cs.LO`)<br>[PDF](papers/08_perverse_x4_p_one_third_and_sec1_circuit_bounds/main.pdf) · [Download](papers/08_perverse_x4_p_one_third_and_sec1_circuit_bounds/main.pdf?raw=1) · [TeX](papers/08_perverse_x4_p_one_third_and_sec1_circuit_bounds/main.tex) · [Summary](papers/08_perverse_x4_p_one_third_and_sec1_circuit_bounds/README.md) · [Verifier](verifiers/verify_sec1_circuit_and_p13.py) | **1 standalone zero-import Lean 4.37.1 module** (`1,505` lines, `90` theorems, `100%` empty axiom footprint `[]` in [`lean_bundle/sec1_circuit_and_p13/`](lean_bundle/sec1_circuit_and_p13/)): Mauduit-Rivat dyadic Riesz contraction ($\gamma _ 2 = 0.44289$, $\gamma _ 4 \le 0.42425$, $\gamma \le 0.40926 < 1/2$) & Dirichlet transfer; exponential lower bounds on `SEC1(Q)` of `secp256k1` for arbitrary-depth decision trees, real-weight Perceptrons (`LTF`), 1-hidden-layer networks, $\mathsf{AC}^0$ ($D \le 4N$ zero-loss $L^2$ transfer + Tal 2017), midpoint ROBP ($\ge 2^{81}$ `QBIT`, $\ge 2^{54}$ `SEC1`), and Any-Order ROBP ($\ge 2^{33}$ across all $256!$ bit orders via bare-kernel `modPow` cubic irreducibility of $X^3 + 7$ & dihedral $\langle\!\langle s\rangle\!\rangle _ {D _ {2N}} = D _ {2N}$); half-cosine lobe minorant (`97x` $L^1$ drop) sealing empty rectangles through `Problem-149`; and semi-small perversity of the 4-fold $\mathcal{X} _ 4 \subset E _ 0^5$ (`31`-branch codim-2 $\operatorname{Sing}(\mathcal{X} _ 4)$) breaking $p^{3/8}$ to **$p^{1/3}(\log p)^3$** across $1-\delta$ of $(\xi, V, G)$ and lifting single-point `MAJ o LTF` from $N^{1/8}$ to **$\Omega(N^{1/6}/(\log N)^3)$** via 5-line $S _ 6/S _ {6/5}$ staircase duality ($C _ 6 < 3.874$) |
| **IX. Bellman-Optimal Rejection Kangaroo Walks, Exact Karamata Barriers, and the `EllipticJumpOracle` Reduction for Bounded-Interval ECDLP**<br>*T.J. Barton (DX Research Group)* · Dec 2026 · 11 pages (`cs.CR, cs.DS, math.NT, cs.SC, cs.LO`)<br>[PDF](papers/09_variational_rejection_kangaroo_and_jump_oracle/main.pdf) · [Download](papers/09_variational_rejection_kangaroo_and_jump_oracle/main.pdf?raw=1) · [TeX](papers/09_variational_rejection_kangaroo_and_jump_oracle/main.tex) · [Summary](papers/09_variational_rejection_kangaroo_and_jump_oracle/README.md) · [Verifier](verifiers/verify_variational_kangaroo_and_jump_oracle.py) | **1 standalone zero-import Lean 4.37.1 module** (`1,597` lines, `78` theorems, `100%` empty axiom footprint `[]` in [`lean_bundle/variational_kangaroo_jump_oracle/`](lean_bundle/variational_kangaroo_jump_oracle/)): $m = 2$ involution coset maximality, variational U-Wild `Var-SOTA` ($K _ {\mathrm{core}} = 1.0879$ continuum / $1.11$ discrete), and exact Karamata ceiling $C _ k \le k^2/(2k-1)$ ($C _ 2 = 4/3$); negation-equivariant full-batch Lazy-$y$ rejection `Var-SOTA-F` breaking $C _ 2 = 4/3$ to $C = 1/\tau$, Bellman optimality of $\tau _ 1^\star = \tau _ 2^\star = 41/50 = 0.82$ (`0.98395x` `FieldM`, `0.90554x` DP RAM at GPU `I/M = 3.00`), small-batch `I/M ~ 3.4` phase transition to `Staged(0.7575, 0.8425)` (`0.9735x`), and 1,024-key Latin-square live 256-bit `secp256k1` benchmarks (`Var-SOTA-F(0.50)` achieving $K _ {\mathrm{core}} = 0.8502 \pm 0.0172$, `-27.1%` DP RAM at `1.0241x` wall-clock, `0.8136` at $W = 2^{38}$, plus `4/4` live puzzles up to `68.08 Mpt/s`); unifying `EllipticJumpOracle` $S \cdot T^2$ equivalence; $\omega$-folded $X^3$ product trees (`16.4x/sum`) & 6-point single-inversion; and exact-scope barriers across 40 waves (tropical $(\min,+)$ rank $\ge \operatorname{cov} _ 1$, shift-difference Padé $d \ge \Omega(\varepsilon W)$, Eisenstein mod-3 Kani, $E _ 2(E _ 0) = 0$, 10-digit BSD, and exact `2,215`-segment 2D GLV wrapping of `Problem-140`) |
| **X. Absorbed-Target Non-Homomorphic Overcomplete Filtering, Parseval Correlation Duality, Universal $K _ 3$ Square-Class and Radix-3 Pell Divisors, and Zero-Known-Bit $\mathbb{F} _ 2$-Affine Subgroup Search**<br>*T.J. Barton (DX Research Group)* · Dec 2026 · 11 pages (`cs.CC, cs.SC, math.NT, math.AG, cs.LO`)<br>[PDF](papers/10_nonhomomorphic_parseval_pell_and_gf2_loci/main.pdf) · [Download](papers/10_nonhomomorphic_parseval_pell_and_gf2_loci/main.pdf?raw=1) · [TeX](papers/10_nonhomomorphic_parseval_pell_and_gf2_loci/main.tex) · [Summary](papers/10_nonhomomorphic_parseval_pell_and_gf2_loci/README.md) · [Verifier](verifiers/verify_parseval_pell_and_gf2_loci.py) | **3 standalone zero-import Lean 4.37.1 modules** (`1,534` lines, `130` theorems, `100%` empty axiom footprint `[]` in [`lean_bundle/parseval_pell_gf2/`](lean_bundle/parseval_pell_gf2/)): disjoint affine coset $2^{H+r}$ penalty vs $(S+CG)^2 \ge 4N$ shared-kernel floor, absorbed-target non-homomorphic overcomplete filtering (`50/50` uniform recoveries without homomorphism), Parseval correlation duality $\sqrt{W _ L W _ R} \ge \sqrt{N}\sqrt{p _ L p _ R / p _ {\mathrm{joint}}}$ & symmetrized Semaev $2\times$ preservation (`0.9717` vs `0.2526` at $K=16$, 52-family genus-1 audit), universal `CRing R` $K _ 3 = R[u]/(u^3+b)$ two-descent halving & $[3]P/P$ trace-1 square-class identities (`69/69` 256-bit blocks), radix-3 Pell folding (`138` to `69` to `46` vars), 7-unit Miller drop, $(w-1)w^2$ Border-VBP Koszul deficit (`1,616` & `3,005`), and zero-known-bit $\mathbb{F} _ 2$-affine carry-free compound-generator search (`blind 56-bit 256-bit curve recovery across a 2^55 span in 32,768 states`) |
| **XI. Explicit Non-Natural Root-Defect Ideals for Unrestricted Border Arithmetic Circuits and Log-Free Effective $N^{1/6}$ Threshold-Circuit Lower Bounds on Prime-Order Elliptic Curves**<br>*T.J. Barton (DX Research Group)* · Dec 2026 · 14 pages (`cs.CC, math.AG, math.NT, cs.SC, cs.LO`)<br>[PDF](papers/11_border_circuit_ideals_and_logfree_elliptic_tc0/main.pdf) · [Download](papers/11_border_circuit_ideals_and_logfree_elliptic_tc0/main.pdf?raw=1) · [TeX](papers/11_border_circuit_ideals_and_logfree_elliptic_tc0/main.tex) · [Summary](papers/11_border_circuit_ideals_and_logfree_elliptic_tc0/README.md) · [Verifier](verifiers/verify_border_ideals_and_elliptic_tc0.py) · [4-Kernel Audit](verifiers/verify_multikernel.py) | **5 standalone zero-import Lean 4.37.1 modules** (`1,213` lines, `132` theorems, `100%` empty axiom footprint `[]` in [`lean_bundle/border_ideals_elliptic_tc0/`](lean_bundle/border_ideals_elliptic_tc0/)) + **4-kernel replay across all `34/34` repository modules** (`4,493` exported theorems, `27/34` strict `[]`): exact border closure $\overline{\mathcal{V} _ 4} = V(P _ {\mathcal{V} _ 4}) \subset \mathbb{P}^{16}$ (`deg 9`, constructive $\mathbb{F} _ p$ circuit synthesis) & all-$m$ Iterated Square-Root Defect Tower ($2^{m-2}-m+1$ eqs, bypassing Note `000159` on `9/9, 17/17, 33/33` full-catalecticant compositions); strict gate-degree monotonicity above $2^{m-1}$, 3-branch multi-topology collapse at $D = 3\cdot 2^{m-2}$ (`[4,1,3], [11,4,7], [26,11,15]`) + weight-2 $D=5\cdot 2^{m-3}$ fifth-root slack & $\overline{\mathbb{F} _ p}$ resultant exclusions across all 6 topologies ($m=7, D=96$); 2D $\sqrt{\mathrm{dVP}}$ dilation, discrete 2nd-difference Leibniz & Crandall $\Lambda _ V$ (`det = -p`) `70x` $S _ 4^4$ drop (`ROBP >= 2^87` & `2^60`, `MAJ o LTF >= 1,657,000` & `14,080`), 2-shift GOS Betti `12/13`; complete $(\log p)^6$ removal on $\mathcal{X} _ 4$, elementary 1D-Weil jumping-strata reduction & unconditional Katz-2001 `1,536`-bit 256-bit `secp256k1` $N^{1/6}$ floors (`>= 660,000`, `>= 928,000`, `>= 1.799B` under LCI Betti $\le 4096$), Gauss-sum subgroup $p^{3/8}$ break ($|H _ K| \gg N^{3/4}$), and dual-partition Kronecker + CM $\beta$-dilation spike collapse |

---

## Repository Structure

```text
ProjectDXAI/math/
├── papers/                                    # Self-contained LaTeX sources and compiled PDFs (141 pages total)
│   ├── 01_resultants_subset_sum_and_ec_syzygies/
│   ├── 02_plucker_channels_and_lcp/
│   ├── 03_coalescence_fibring_and_tomography/
│   ├── 04_nodal_cuspidal_lhalf_audit/
│   ├── 05_amnesic_orchestration/
│   ├── 06_g18_elliptic_characters_hgm_kirillov/
│   ├── 07_finite_scale_complements_crypto_notes/
│   ├── 08_perverse_x4_p_one_third_and_sec1_circuit_bounds/
│   ├── 09_variational_rejection_kangaroo_and_jump_oracle/
│   ├── 10_nonhomomorphic_parseval_pell_and_gf2_loci/
│   └── 11_border_circuit_ideals_and_logfree_elliptic_tc0/
├── lean_bundle/                               # 34 zero-import Lean 4.37.x modules (53,696 lines, 4,493 theorems)
│   ├── *.lean                                 # 7 core elliptic syzygy, doubling-tower, and tensor modules
│   ├── companions/                            # 4 modules: Resultant, Round71, IntegralSLP, MorseWidth
│   ├── plucker_channels/                      # 3 modules: PluckerQuartic, DynamicalChannels, CauchyLoewnerHLCP
│   ├── coalescence_tomography/                # 4 modules: HarmonicCoalescence, ShannonKingman, Toeplitz, Tomography
│   ├── elliptic_hgm_kirillov/                 # 3 modules: G18CubicCharacterAndGenus2, HalphenGaussManin, AffineKirillov
│   ├── crypto_notes_complements/              # 3 modules: SubQuadraticModMul, FoldingDescentVBP, SecondaryExponents
│   ├── sec1_circuit_and_p13/                  # 1 module: Sec1CircuitAndP13Core (Paper VIII, 90 [] theorems)
│   ├── variational_kangaroo_jump_oracle/      # 1 module: VariationalKangarooAndJumpOracleCore (Paper IX, 78 [] theorems)
│   ├── parseval_pell_gf2/                     # 3 modules: K3SquareClass, NonHomomorphicParseval, ZeroKnownBitGF2 (Paper X, 130 [] theorems)
│   └── border_ideals_elliptic_tc0/            # 5 modules: VmDefectTower, DeepSlack3Branch, DvpGos2, ConcreteCerts, EffectiveX4 (Paper XI, 132 [] theorems)
├── verifiers/                                 # Deterministic multi-ring verifiers + 4-kernel Lean replay harness
│   ├── run_all.py                             # Single-command runner for all 34 Lean modules and 10 Python verifiers
│   ├── verify_multikernel.py                  # Independent 4-kernel audit (lean, paranoid, con-leche, nanoda_bin)
│   └── verify_*.py                            # Individual paper certificate verifiers + JSON verification receipts
├── certificates/                              # Monic weight-graded Groebner staircase JSON bases (graph0..4.json)
└── proof-guide.md                             # Complete claim-to-kernel and cryptographic boundary map
```

---

## Summary of Principal Results (What Broke vs. What Held)

| Domain / Target | Classical Baseline or Folklore Assumption | Proved & Machine-Checked Result | Practical or Theoretical Impact |
| :--- | :--- | :--- | :--- |
| **Division-free univariate resultants ($\mathrm{Res} _ {3,3}, \mathrm{Res} _ {4,4}, \mathrm{Res} _ {5,4}$)** | Sylvester (`65, 343, 833` muls); direct Bezoutian (`15, 40` muls); Euclidean PRS fails on zero divisors | **`12` muls for $\mathrm{Res} _ {3,3}$** ($\mathbb{F} _ 2$ wire-reuse optimal), **`26` muls for $\mathrm{Res} _ {4,4}$**, and **`30` muls for $\mathrm{Res} _ {5,4}$** over *any* commutative ring; non-native EC ZK witness columns cut **$3.73\times$ ($817 \to 219$)** | Drop-in multiplication savings in computer algebra, real geometry, and ZK bridges/SNARKs |
| **Dynamical polynomial channels & Ritt integrability** | Commuting integrable dynamics ($f \circ g = g \circ f$) induce low tensor rank; translation lower bounds $\delta w + 1$ look universal | All quadratic orbits $u _ {t+1} = u _ t^2 + c$ (**including Ritt-integrable $c \in \{0, -2\}$**) saturate full 2-slot channel rank ($w \ge 5$); root-of-unity cycles on $1 + u^2 v^2$ collapse width `262,145` rank by **$43{,}691\times$ (`262,146` $\to$ `6`)** | Separates Ritt dynamical integrability from bipartite communication/tensor rank |
| **Cauchy-Loewner Linear Complementarity (`HLCP`)** | Active-set complementarity pivots on $M = C + \mathbf{1}\mathbf{1}^\top$ take $\Theta(n^2)$ per pivot ($\Theta(n^3)$ total) | Rank-1 shift regularization and **all 4 blocks of Principal Pivot Transforms preserve exact displacement rank `2`** in $O(n)$ generator updates (`> 21,358x` op reduction at $n = 24$) | Fast structured equilibrium and quadratic-programming pivots |
| **Non-homomorphic PFR entropic fibring & tensor ranks** | GGMT PFR entropic fibring assumes a homomorphism $\pi : G \to H$; full matrix rank often conflated with hardness | Marginal coboundary entropy $\mathbb{H}(\mathcal{C} _ \Phi)$ **cancels identically to zero** for *any* map $\Phi : G \to H$; cyclic windows have full rank $p$, **Forster sign-rank $\le 3$**, and 3-mode slice-rank $\Omega(\sqrt{N})$ | Extends Ruzsa entropic fibring to nonlinear coordinate/carry maps on arbitrary groups |
| **All-density modular subset-sum & coalescent filtering** | $2^{0.50 n}$ outside unit density $\rho \approx 1$; $O(j^2)$ certification space for $j$-jump coalescence | Depth-3 8-arm cyclic-arc Voronoi solves **all densities $\rho \in (0,\infty)$ in $< 2^{0.3400 n}$ time** ($< 2^{0.2500 n}$ space); modulo $2j$ circular frontier rings have **`0` collisions** ($O(j)$ space) and reach `1.0625` Toeplitz-harmonic filtering exponent | Uniform $< 2^{0.50 n}$ modular subset-sum + $O(j)$-space coalescent streaming |
| **Elliptic cubic character sums, HGM $p$-curvature & chord kernels** | $O(p)$ genus-7 cubic sums ($14\sqrt{p}$ bound); $v _ p((p^2)!) = p + 1$ double-pole precision loss; $O(L^2)$ or $O(p^2 \log p)$ $\mathbb{F} _ {p^2}$ chord kernels | **$G _ {18}$ Kani-Rosen split to $X _ 1(3)$** cuts $A _ 3^{(D)}(Q)$ to **$O(p^{1/4})$ BSGS / $\tilde{O}(\log^4 p)$ SEA** (`9,272x` at 19-bit; `5.67 ms` at 48-bit) with $2\sqrt{p}$ $\mathrm{SU}(2)$ bound; **rank-1 nilpotent $\Psi _ p$** yields a zero-lift char-$p$ anomalous log and **constant $m = 4$** double-pole $k = p^2$ crossing; **1D $\mathbb{F} _ p$ Kirillov collapse** gives $O(L \cdot p)$ evaluation (`5.87x` at $p = 349, L = 2048$) and sharp $p = L$ rank saturation | Fast exact character-sum evaluation, $p$-adic ODE stabilization, and non-abelian finite-group kernel factorization |
| **Finite-scale $\mathbb{F} _ 2$ resultants, sub-quadratic mod-mul, Border-VBP & 4-kernel Lean replay** | $12$-mul $\mathrm{Res} _ {3,3}$; $O(L^2)$ mod-mul; $O(W)$ Legendre windows above $p = W^2$; single-kernel `#print axioms` spot-checks | **Exact `9`-AND $\mathbb{F} _ 2$ $\mathrm{Res} _ {3,3}$** (`64/64`) + codim-2 cap $d+2$ on Note `000144` lucky-subspace bounds; Dirichlet CF local rank-3 **$O(L^{1.60})$** & **$O(L^{4/3}p^{1/3}\log L)$** filtering; above-$W^2$ Poisson-dual screening (**`10.67x` op drop, `861.81x` wall**); Border-VBP Koszul-Plucker syzygies ($4m+1 < m^2$); **4 independent kernels** (`lean`, `paranoid`, `con-leche`, `nanoda_bin`) across all `26/26` modules (`4,231` thms, `154.08s`) | Quantitative finite-scale complements to `anthropics/crypto-notes` + planted-fault-tested multi-kernel verification |
| **Additive bilinear reshaping wall & compressed `SEC1(Q)` circuit lower bounds** | $p^{3/8}$ $S _ 4$ operator-norm wall ($N^{1/8}$ `MAJ o LTF`); $\Theta(\log L)$ triangular truncation loss; $114.5$ Dirichlet $L^1$ pruning penalty | **Perverse 4-fold $\mathcal{X} _ 4$ (`31`-branch codim-2 $\operatorname{Sing}(\mathcal{X} _ 4)$) breaks $p^{3/8}$ to $p^{1/3}(\log p)^3$** ($1-\delta$ of $(\xi,V,G)$); 5-line $S _ 6/S _ {6/5}$ staircase ($C _ 6 < 3.874$) lifts single-point `MAJ o LTF` to **$\Omega(N^{1/6}/(\log N)^3)$**; unconditional exponential lower bounds on `SEC1(Q)` for trees, Perceptrons, $\mathsf{AC}^0$, midpoint ROBP ($\ge 2^{81}$ `QBIT`, $\ge 2^{54}$ `SEC1`), & Any-Order ROBP ($\ge 2^{33}$); half-cosine minorant (`97x` $L^1$ drop) seals empty rectangles through `Problem-149` | First sub-$p^{3/8}$ bilinear reshaping bound on `secp256k1` + unconditional small-depth circuit immunity of compressed public keys |
| **Bounded-interval Kangaroo walks (`[A, A+W)`) & `EllipticJumpOracle`** | Fixed-2 Karamata ceiling $C _ 2 \le 4/3$ (`1.15`--`1.24\sqrt{W}` folded GPU Kangaroo); ad-hoc sub-$\sqrt{W}$ algebraic heuristics | **Full-batch Lazy-$y$ rejection `Var-SOTA-F` breaks $C _ 2 = 4/3$ to $C = 1/\tau$**; Bellman opt. $\tau^\star = 41/50$ (`0.98395x` `FieldM`, `-9.45%` DP RAM) + `I/M ~ 3.4` phase transition; **$K _ {\mathrm{core}} = 0.8502$, `-27.1%` DP RAM** across `1,024` live 256-bit keys (`0.8136` at $W=2^{38}$, `68.08 Mpt/s`); `EllipticJumpOracle` $T _ q(k) = o(\sqrt{k}) \iff o(\sqrt{W})$ + $\omega$-folded $X^3$ product tree (`16.4x/sum`) & `2,215`-segment 2D GLV partition | Strict $\FieldM$ & DP-RAM Pareto win inside $\Theta(\sqrt{W})$ (`Problem-140` remains $\Theta(2^{69.5})$) |
| **Non-homomorphic overcomplete filtering, universal $K _ 3$ Pell descent & zero-known-bit $\mathbb{F} _ 2$ loci** | Overcomplete `HGJ`/`BCJ` filtering assumed to require a group homomorphism; $K _ 3$ descent requires field division/$\zeta _ 3$; `0` fixed bits + $\Theta(2^H)$ span forces $2^{H/2}$ steps | **Absorbed-target `-Q` coupling** achieves `50/50` uniform recoveries with zero homomorphism; Parseval law $\sqrt{p _ L p _ R / p _ {\mathrm{joint}}}$ + symmetrized Semaev $2\times$ preservation (`0.9717` vs `0.2526`); **universal `CRing R` $K _ 3 = R[u]/(u^3+b)$** halving & $[3]P/P$ trace-1 square-class laws; **carry-free $\mathbb{F} _ 2$ compound generators** solve $r$ unknown parity relations in **$O(2^{(H-r)/2})$** (`blind 56-bit 256-bit curve recovery in 32,768 states`) | Separates homomorphism absence from Parseval pair-generation correlation, lifts $K _ 3$ Pell descent to arbitrary rings, and collapses zero-known-bit $\mathbb{F} _ 2$-affine loci |
| **Non-natural border circuit ideals ($\overline{\mathcal{V} _ m}$) & log-free effective $N^{1/6}$ elliptic $\mathsf{TC}^0$ bounds** | Subadditive matrix rank (`Note 000159`) fails on shared-wire circuits; sharp-box $(\log p)^6$ penalties & qualitative Sawin constants on $\mathcal{X} _ 4$; $p^{3/8}$ fixed-$\xi$ midpoint spikes | **Exact $\overline{\mathcal{V} _ 4} = V(P _ {\mathcal{V} _ 4}) \subset \mathbb{P}^{16}$ (`deg 9`)**, all-$m$ Iterated Sqrt-Defect Tower ($2^{m-2}-m+1$), & **3-branch deep-slack collapse** ($D=3\cdot 2^{m-2}$) ruling out $\overline{\mathbb{F} _ p}$ auxiliary multipliers across all 6 topologies ($m=7, D=96$); **2D $\sqrt{\mathrm{dVP}}$ + Crandall $\Lambda _ V$** cuts $S _ 4^4$ **`70x`** (`ROBP >= 2^87`, `MAJ o LTF >= 1,657,000`), removes all $(\log p)^6$ on $\mathcal{X} _ 4$, certifies unconditional Katz-2001 256-bit `secp256k1` $N^{1/6}$ floors (**`>= 928,000`**; **`>= 1.799B`** at LCI Betti $\le 4096$), & collapses $p^{3/8}$ spikes to $2\sqrt{2}\,p^{1/4}$ | Bypasses subadditive matrix-rank barriers on unrestricted border circuits and makes $N^{1/6}$ elliptic threshold-circuit bounds log-free and numerically explicit |
| **Single-target 256-bit `secp256k1` private keys** | $\Theta(\sqrt{N}) = 2^{128}$ group operations | **Holds at $2^{128}$**: arbitrary-point zero-sum ideals $I _ {\mathrm{arb}}$ absorb worst-case `3-SAT` and `Modular-Subset-Sum` (Prop. 4.5), nodal $L _ q[1/2, \sqrt{12}]$ schedules evaluate to `337.11` to `670.77` bits at $n = 256$, and shift-difference Padé / Kani / tropical / $S \cdot T^2$ barriers hold across 40 waves | **Bitcoin & Ethereum 256-bit keys are NOT broken** |

---

## One-Command Bare-Kernel Replay (Zero External Dependencies)

See [`proof-guide.md`](proof-guide.md) for the complete declaration-by-declaration audit across all `34` modules (`53,696` lines, `4,493` machine-checked theorems). Every Lean 4 file in [`lean_bundle/`](lean_bundle/) has **zero `import` statements** and replays cleanly through bare `lean` (`v4.37.1`) as well as three independent external checkers (`leanchecker-paranoid`, `con-leche --verified`, and `nanoda_bin`):

```bash
# Replay all 34 zero-import Lean 4 modules + all 10 Python verifiers in one command
python3 verifiers/run_all.py

# Also replay all 34 modules across 4 independent Lean kernels (planted-fault tested, ~185s)
python3 -O verifiers/verify_multikernel.py

# Or run the deterministic Python certificate suite alone (~50s, requires sympy & numpy)
python3 verifiers/run_all.py --python-only
```

You can also invoke bare `lean` and each standalone verifier individually:

```bash
LEAN_BIN="${LEAN:-$(command -v lean || echo ~/.elan/bin/lean)}"
for f in \
  lean_bundle/*.lean \
  lean_bundle/companions/*.lean \
  lean_bundle/plucker_channels/*.lean \
  lean_bundle/coalescence_tomography/*.lean \
  lean_bundle/elliptic_hgm_kirillov/*.lean \
  lean_bundle/crypto_notes_complements/*.lean \
  lean_bundle/sec1_circuit_and_p13/*.lean \
  lean_bundle/variational_kangaroo_jump_oracle/*.lean \
  lean_bundle/parseval_pell_gf2/*.lean \
  lean_bundle/border_ideals_elliptic_tc0/*.lean; do
  "$LEAN_BIN" "$f"
done

python3 -O verifiers/verify_flagship_certificates.py
python3 -O verifiers/verify_plucker_channels_and_lcp.py
python3 -O verifiers/verify_coalescence_fibring_and_tomography.py
python3 -O verifiers/verify_nodal_cuspidal_lhalf_audit.py
python3 -O verifiers/verify_g18_hgm_kirillov.py
python3 -O verifiers/verify_crypto_notes_complements.py
python3 -O verifiers/verify_sec1_circuit_and_p13.py
python3 -O verifiers/verify_variational_kangaroo_and_jump_oracle.py
python3 -O verifiers/verify_parseval_pell_and_gf2_loci.py
python3 -O verifiers/verify_border_ideals_and_elliptic_tc0.py
```

---

## Highlights Across the Repository

1. **Division-Free Resultant SLPs (`companions/Resultant.lean`, `plucker_channels/PluckerQuarticAndDicksonChannels.lean`, 529 `[]` theorems):** 12-multiplication division-free monic cubic resultant (`cubic_twelve`) over any commutative ring $R$ with wire-reuse $\mathbb{F} _ 2$ optimality (`five_products_required`), $\mathrm{Res} _ {3,2}$ in 6, $\mathrm{Res} _ {4,3}$ in 15, symmetric $4 \times 4$ det in 22, **26-multiplication monic $\mathrm{Res} _ {4,4}$** via double row-pair compound Grassmann-Plucker contraction (`3`-product final stage optimal on the 9-wire $\mathbb{F} _ 2$ interface), **30-multiplication monic $\mathrm{Res} _ {5,4}$**, and $817 \to 219$ non-native elliptic-curve ZK witness columns.
2. **Dynamical Channel Separation Rank & Rank-2 Cauchy-Loewner Complementarity (`plucker_channels/DynamicalChannels.lean`, `plucker_channels/CauchyLoewnerHLCP.lean`, 280 `[]` theorems):** Separation of Ritt polynomial commutativity from two-slot bipartite channel rank across all quadratic orbits $u _ {t+1} = u _ t^2 + c$ ($w \ge 5$), constant separated rank `6` (2-slot) and `10` (4-slot) on distinct geometric cycles of $1 + u^2 v^2$, exact Euler-totient partial-cycle rank-deficit law $B(w) + \sum _ {n \mid 4m, n \ge 3} \max(0, \varphi(n)/2 - 1 - \delta s(s+1)/2)$ for consecutive Dickson polynomials, and all-block Rank-2 Cauchy-Loewner invariance under $O(n)$ Principal Pivot Transforms.
3. **Non-Homomorphic Entropic Fibring, Coalescence Duality & Matrix Tomography (`coalescence_tomography/*.lean`, 1,130 `[]` theorems):** Exact cancellation of marginal coboundary entropy $\mathbb{H}(\mathcal{C} _ \Phi)$ for arbitrary maps $\Phi : G \to H$ from any discrete group $G$ into an abelian group $H$, matching $\Theta(j \log j)$ harmonic coalescence bounds and $4w \le (q+b)^2$ difference-cover optimality, Shannon-Kingman space-time conservation and zero-waste 3-zone splits, zero-collision modulo $2j$ circular frontier rings, and $2^k \times 2^k$ Prouhet-Thue-Morse binary matrices matching all row and column moments of degrees $0, \dots, k - 1$ while separating by $2^{k(k-1)/2} k!$ at degree $k$.
4. **All-Density Modular Subset-Sum (`companions/Round71.lean`, 219 `[]` theorems):** Depth-3 eight-arm shared-core cyclic-arc Voronoi contraction solving modular subset-sum in Stirling-free certified time $< 2^{0.339998 n} < 2^{0.3400 n}$ and space $< 2^{0.2500 n}$ across all densities $\rho = n / \log _ 2 p \in (0, \infty)$.
5. **Elliptic Summation Syzygies & Doubling Towers (`Sections70.lean`, `CurveSections.lean`, `ProofSigned.lean`, `FoldCertificates.lean`, `Wave12*.lean`, `Wave14*.lean`, 1,223 theorems):** Exact torsion-layer Hilbert polynomials through depth 5 ($1024d - 10260$ at $d _ 5^\star = 23$), central trinomial pole spectra $[z^0]\,(z^{-1} + 1 + z)^w$ for $\mathrm{SL} _ 3$ unipotent pullbacks, minimum Cauchy separation rank $2 \cdot 4^m + 4k - 3$, Semaev Kronecker rank $5 \cdot 3^{m-1}$, 18-term self-isotropic quartic $Q _ 4$ dropping $f _ 6(3 \mid 3)$ to exact rank $68 < 70$, right-way `3-SAT` / `Modular-Subset-Sum` reductions into $I _ {\mathrm{arb}}$, and $84.26\text{ KiB}$ evaluation of $256\text{ GiB}$ degree $2^{35}$ doubling-orbit polynomials.
6. **Moment-Annihilating Integer Measures, Thue-Morse Progressions & Binary Partitions (`companions/IntegralSLP.lean`, `companions/MorseWidth.lean`, 381 `[]` theorems):** Division-free Hasse-binomial stencils proving sharp minimum norms $\min \lVert c \rVert _ 1 = \min \lVert c \rVert _ 2^2 = 2 \gcd(M, H^k(2k)!/k!)$ on $H\mathbb{Z} \cup (H\mathbb{Z} + 1)$, exact extremal endpoints $(W - 1)^2$ and $W(W - 1)$ and sharp $k \ge 4$ step bound $c \ge 2^k - 1$ in the Thue-Morse word, and local cumulant $|Z|/4$ limit laws in part-capped binary partitions.
7. **$G _ {18}$ Elliptic Cubic Character Reductions, Halphen-Gauss-Manin $p$-Curvature & Affine Kirillov Kernels (`elliptic_hgm_kirillov/*.lean`, 165 `[]` theorems):** Universal $\mathbb{Z}$-ring $3$-torsion chord identities generating $G _ {18} \subset \operatorname{Aut}(C _ 3)$, Kani-Rosen splitting to the universal $X _ 1(3)$ modular curve $E(u)$ ($O(p^{1/4})$ BSGS / $\tilde{O}(\log^4 p)$ SEA evaluation) and norm-1 torus genus-2 Clebsch-Bolza pullback, zero-period Halphen-Gauss-Manin connection with rank-1 nilpotent Katz-Igusa $p$-curvature, pure char-$p$ anomalous logarithm, and constant-$m = 4$ double-pole $k = p^2$ precision stabilization, plus 1D $\mathbb{F} _ p$ affine Kirillov $O(L \cdot p)$ reduction on the quartic dual curve $8 D a^3 b + (b^2 - D)^2 = 0$ and Sylvester catalecticant rigidity.
8. **Finite-Scale Complements to `anthropics/crypto-notes` & Four-Kernel Independent Verification (`crypto_notes_complements/*.lean`, 136 `[]` theorems; `verify_multikernel.py`, 26/26 modules):** Exact `9`-AND-gate $\mathbb{F} _ 2$ collapse of monic $\mathrm{Res} _ {3,3}$ (`64/64`) and codimension-2 zero-subspace obstruction capping Note `000144` lucky-subspace bounds at $d + 2$, Dirichlet continued-fraction local rank-3 $O(L^{1.60})$ and dense $O(L^{4/3}p^{1/3}\log L)$ modular filtering with sharp $p = L^2$ wall, above-$W^2$ Chebyshev Poisson-dual Legendre screening (`10.67x` op drop, `861.81x` wall speedup), non-natural Border-VBP Koszul-Plucker syzygies ($4m+1 < m^2$) and Commutative Endomorphism Descent ($|G _ f| \le 6$), sub-half secondary complexity exponents under $W^2 \ge 4N$, Cauchy-Schur central-binomial ranks $\binom{2B}{B}$, MPS / Clifford+T quantum floors, and planted-fault-tested 4-kernel replay (`lean`, `leanchecker-paranoid`, `con-leche --verified`, `nanoda_bin`) across all `26` modules (`4,231` exported theorems, `154.08s`).
9. **Perverse $\mathcal{X} _ 4$ $p^{1/3}(\log p)^3$ Bilinear Breakthrough & Unconditional `SEC1(Q)` Circuit Lower Bounds (`sec1_circuit_and_p13/Sec1CircuitAndP13Core.lean`, 90 `[]` theorems):** Mauduit-Rivat dyadic Riesz contraction ($\gamma \le 0.40926 < 1/2$) & Dirichlet transfer; zero-loss `SEC1` hypercube $L^2$ transfer ($D \le 4N$) + Tal's $\mathsf{AC}^0$ tail bound; dimension-free 6-line $S _ 4$ ($1+\sqrt{2}$) and 5-line $S _ 6$ ($C _ 6 < 3.874$) interleaved Hermitian-dilation M. Riesz staircase bounds; midpoint ROBP ($\ge 2^{81}$ `QBIT`, $\ge 2^{54}$ `SEC1`) and Any-Order ROBP ($\ge 2^{33}$ across all $256!$ bit orders via bare-kernel `modPow256` cubic irreducibility of $X^3+7$ and dihedral normal closure); half-cosine minorant (`97x` $L^1$ drop) sealing empty rectangles through `Problem-149`; and semi-small perversity of the 4-fold $\mathcal{X} _ 4 \subset E _ 0^5$ (`31`-branch codim-2 $\operatorname{Sing}(\mathcal{X} _ 4)$) breaking $p^{3/8}$ to $p^{1/3}(\log p)^3$ across $1-\delta$ of $(\xi,V,G)$ and lifting single-point `MAJ o LTF` to $\Omega(N^{1/6}/(\log N)^3)$.
10. **Bellman-Optimal Rejection Kangaroo (`Var-SOTA-F`), Karamata Ceilings & `EllipticJumpOracle` (`variational_kangaroo_jump_oracle/VariationalKangarooAndJumpOracleCore.lean`, 78 `[]` theorems):** Constructive $m = 2$ involution coset maximality, variational U-Wild `Var-SOTA` ($K _ {\mathrm{core}} = 1.0879$ continuum / $1.11$ discrete), and Karamata ceiling $C _ k \le k^2/(2k-1)$ ($C _ 2 = 4/3$); negation-equivariant full-batch Lazy-$y$ rejection `Var-SOTA-F` breaking $C _ 2 = 4/3$ to $C = 1/\tau$, Bellman sharp-threshold optimality at $\tau^\star = 41/50$ (`0.98395x` `FieldM`, `0.90554x` DP RAM) and small-batch `I/M ~ 3.4` phase transition to `Staged(0.7575, 0.8425)` (`0.9735x`), achieving $K _ {\mathrm{core}} = 0.8502 \pm 0.0172$ and `-27.1%` DP RAM across `1,024` live 256-bit `secp256k1` keys (`0.8136` at $W = 2^{38}$, `68.08 Mpt/s` live puzzle throughput); unifying `EllipticJumpOracle` $S \cdot T^2$ reduction; $\omega$-folded $X^3$ product trees (`16.4x/sum`) & 6-point single-inversion; and exact-scope barriers across 40 waves including the exact `2,215`-segment 2D GLV wrapping of `Problem-140`.
11. **Non-Homomorphic Overcomplete Parseval Duality, Universal $K _ 3$ Pell Descent & Zero-Known-Bit $\mathbb{F} _ 2$ Subgroup Search (`parseval_pell_gf2/*.lean`, 130 `[]` theorems):** Disjoint affine coset $2^{H+r}$ penalty vs $(S+CG)^2 \ge 4N$ shared-kernel floor, absorbed-target non-homomorphic overcomplete filtering (`50/50` uniform recoveries without homomorphism), Parseval correlation duality $\sqrt{W _ L W _ R} \ge \sqrt{N}\sqrt{p _ L p _ R / p _ {\mathrm{joint}}}$ with symmetrized Semaev $2\times$ preservation and 4-pole Schatten-4 rank floor $2r \ge L$, universal commutative-ring $K _ 3 = R[u]/(u^3+b)$ two-descent halving and $[3]P/P$ trace-1 square-class laws (`69/69` 256-bit blocks), radix-$w$ Pell folding (`138` to `69` to `46` vars), 7-unit Miller drop, $(w-1)w^2$ Border-VBP Koszul deficit (`1,616` & `3,005`), and carry-free zero-known-bit $\mathbb{F} _ 2$-affine compound-generator search achieving $O(2^{(H-r)/2})$ across full $\Theta(2^H)$ spans.
12. **Explicit Non-Natural Border Circuit Ideals ($\overline{\mathcal{V} _ m}$) & Log-Free Effective $N^{1/6}$ Elliptic $\mathsf{TC}^0$ Lower Bounds (`border_ideals_elliptic_tc0/*.lean`, 132 `[]` theorems):** Exact Zariski border closure $\overline{\mathcal{V} _ 4} = V(P _ {\mathcal{V} _ 4}) \subset \mathbb{P}^{16}$ (`deg 9`) with constructive $\mathbb{F} _ p$ circuit synthesis, all-$m$ Iterated Square-Root Defect Tower ($2^{m-2}-m+1$ eqs, bypassing Note `000159`), strict gate-degree monotonicity above $2^{m-1}$, 3-branch multi-topology collapse at $D = 3\cdot 2^{m-2}$ (`[4,1,3], [11,4,7], [26,11,15]`) + weight-2 $D=5\cdot 2^{m-3}$ fifth-root slack & $\overline{\mathbb{F} _ p}$ resultant exclusions across all 6 topologies ($m=7, D=96$); 2D $\sqrt{\mathrm{dVP}}$ dilation, discrete 2nd-difference Leibniz & Crandall $\Lambda _ V$ (`det = -p`) `70x` $S _ 4^4$ drop (`ROBP >= 2^87` & `2^60`, `MAJ o LTF >= 1,657,000` & `14,080`), 2-shift GOS Betti `12/13`; complete $(\log p)^6$ removal on $\mathcal{X} _ 4$, elementary 1D-Weil jumping-strata reduction & unconditional Katz-2001 `1,536`-bit 256-bit `secp256k1` $N^{1/6}$ floors (`>= 660,000`, `>= 928,000`, `>= 1.799B` under LCI Betti $\le 4096$), Gauss-sum subgroup $p^{3/8}$ break ($|H _ K| \gg N^{3/4}$), and dual-partition Kronecker + CM $\beta$-dilation spike collapse.

---

## Copy-Pasteable Division-Free Cubic (12-Gate) and Quartic (26-Gate) Resultants

Over **any** commutative ring $R$ (ascending monic coefficients $P(T) = T^n + \sum _ {i=0}^{n-1} a _ i T^i$):

```python
def resultant_monic_cubic_12_muls(x, y, z, u, v, w):
    """P(T) = T^3 + z*T^2 + y*T + x, Q(T) = T^3 + w*T^2 + v*T + u (12 muls, 0 divs)."""
    m1, m2 = y * (u + v), z * (u + w)
    m3, m4 = (x + y) * v, (x + z) * w
    m5 = (z - y) * (u + v + w)
    a, b, d = m1 - m3, m2 - m4, m5 - m2 + m1
    c, e, f = u - x, v - y, w - z
    m6, m7 = e * e, f * (d + c + c + c)
    m8, m9 = a * (m6 - m7), b * b
    m10, m11 = f * m9, c * c
    m12 = m11 * (c - d)
    return m8 + m10 + m12


def resultant_monic_quartic_26_muls(a, b):
    """a = [a0, a1, a2, a3], b = [b0, b1, b2, b3] (26 muls, 0 divs)."""
    p1, q1 = a[1] * (b[0] + b[1]), (a[0] + a[1]) * b[1]
    p2, q2 = a[2] * (b[0] + b[2]), (a[0] + a[2]) * b[2]
    p3, q3 = a[3] * (b[0] + b[3]), (a[0] + a[3]) * b[3]
    p, q, r = p1 - q1, p2 - q2, p3 - q3
    s = (a[2] - a[1]) * (b[0] + b[2] + b[1]) - p2 + p1
    t = (a[3] - a[1]) * (b[0] + b[3] + b[1]) - p3 + p1
    u = (a[3] - a[2]) * (b[0] + b[3] + b[2]) - p3 + p2
    x, y, z, w = b[0] - a[0], b[1] - a[1], b[2] - a[2], b[3] - a[3]
    e, f, h = r + s, t + x, u + y
    m, n = x * f, q * z
    zw, ww = q - x, f - z
    t2 = p * (ww + r)
    d21 = (p - x) * (ww + r + z) - t2 + m
    d20 = t2 - (zw + p) * r + d21
    t3 = r * (ww + h)
    d31 = (r - x) * (ww + h + z) - t3 + m
    d32 = (r - p) * (ww + h + r) - t3 + t2
    d30 = t3 - (zw + r) * h + d31
    B, H, E, L, S, G = d20, -d32, d21, -d30, n - m, d31
    k = x - z
    a1, b1 = e * (k + y), y * (k + w)
    I = (e - f) * (x + y) - a1 + m
    J = (y - f) * (x + w) - b1 + m
    K = (y - e) * (k + w + y) - b1 + a1
    return (B - E) * (J + G) - (H - S) * (K + S) + (G - E) * (I - L)
```

---

## About, Multi-Model Autoresearch Stack, and Provenance

### Internal Multi-Model Autoresearch Architecture
These results were generated and verified using DX Research Group's internal autonomous research and formal-verification platform (`dxrg.ai`, `@DXRGai`), documented in **[Paper V: Amnesic Orchestration (`arXiv:2612.29781`)](https://arxiv.org/abs/2612.29781)** and building on the deterministic operating-layer control methodology introduced in `arXiv:2604.26091` and `arXiv:2609.05663`. Instead of running a single model family in one unbroken narrative thread, our internal engine (`LABRAT` + `ChatSnap`) coordinates short multi-branch waves (`97,067` median output tokens per episode from `1.8k`-token deterministic `Carry` seeds), cross-model adversarial refutation, symbolic multi-ring computer-algebra checks, and bare-kernel Lean 4 gating across five complementary model families: **Claude Fable**, **GPT Astra**, **Nous Research Hermes 3/4 + [Hermes Agent](https://github.com/NousResearch/hermes-agent)** ([`@NousResearch`](https://x.com/NousResearch)), **Qwen4**, and **Gemini 4 Carbon**.

This public repository releases self-contained algebraic, combinatorial, information-theoretic, and optimization slices from a much broader internal body of mathematical research at DXRG covering stochastic market microstructure, non-convex and combinatorial optimization, and sequential decision-making under uncertainty, which we actively deploy in our live agentic trading system on **[DXAP.ai](https://www.dxap.ai/)**.

### Author Profile and Human-AI Scope
This research program was led by **T.J. Barton (`poof`, [`@poof_eth`](https://x.com/poof_eth))**, Co-Founder of DX Research Group (`DXRG`), working alongside the multi-model autoresearch system above and several friends in mathematics who reviewed the context and literature relevance of selected results.

T.J. trained in physics and brings enough background in set theory, algebra, and cryptography to be dangerous: formulating targets, enforcing right-way complexity reductions and random-control kill checks, and steering multi-branch search away from dead ends. At the same time, many of the multi-thousand-line algebraic constructions and formal kernel proofs in this repository sit well above his personal manual proof-writing capability beyond high-level steering and verification-harness design. That human boundary is why every headline theorem here is gated on standalone zero-import Lean 4.37.0 kernel verification and deterministic multi-ring Python falsifiers rather than informal prose. Independent review, critiques, and simplifications from the mathematical community are warmly welcomed.

### Citation

```bibtex
@misc{barton2026resultants,
  author        = {Barton, T.J.},
  title         = {Division-Free Resultants, All-Density Modular Subset-Sum, and Algebraic Syzygies on Elliptic Curves},
  year          = {2026},
  eprint        = {2612.29654},
  archivePrefix = {arXiv},
  primaryClass  = {cs.AI},
  url           = {https://arxiv.org/abs/2612.29654}
}

@misc{barton2026amnesic,
  author        = {Barton, T.J. and {DX Research Group}},
  title         = {Amnesic Orchestration: Multi-Model Agentic Mathematical Discovery on Small Token Budgets},
  year          = {2026},
  eprint        = {2612.29781},
  archivePrefix = {arXiv},
  primaryClass  = {cs.AI},
  url           = {https://arxiv.org/abs/2612.29781}
}
```

### License
Code, Python verifiers, and Lean 4 sources are released under the [MIT License](LICENSE). All preprints ([`papers/`](papers/)) and documentation are licensed under CC BY 4.0.
