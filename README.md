# Unrestricted AI Discovery in Cryptographic Algebra (`ProjectDXAI/math`)

**Hidden Collapses on `secp256k1`, All-Density Subset-Sum in $< 2^{0.34 n}$, and 12-Gate Division-Free Resultants**

*T.J. Barton and DX Research Group (`dxrg.ai` | `github.com/ProjectDXAI`)* | December 2026

This repository releases our 23-page monograph ([`paper/main.pdf`](paper/main.pdf)), **25,961 lines of zero-import Lean 4.37.0 proofs** (`2,032` theorems across `11` standalone files, `2,015` with empty axiom footprint `[]`, under `58` seconds total bare-kernel replay), an external auditor roadmap ([`proof-guide.md`](proof-guide.md)), Groebner staircase certificates ([`certificates/`](certificates/)), and a deterministic multi-ring and two-prime Python certificate suite ([`verify_flagship_certificates.py`](verify_flagship_certificates.py)).

---

## What broke vs. what held (exact cryptographic reality boundary)

| Target | Classical Textbook / Production Assumption | What Our Runs Proved & Verified | Practical Impact Today |
| :--- | :--- | :--- | :--- |
| **`secp256k1` Semaev summation ($f_3^{\otimes m}, f_4, f_6$)** | Behaves at generic Bezout rank ($5^m$ Kronecker, rank $70$ for 6-point $f_6$) | **$T_{f_3}^{\otimes m}$ drops to $5\cdot 3^{m-1}$**; fixed-diff $f_4$ factors at rank $\le 3$; 18-term self-isotropic quartic $Q_4$ drops **$f_6(3\|3)$ rank $70 \to 68$** | Reveals deep missed CM/invariant syzygies inside `secp256k1` index-calculus polynomials |
| **`secp256k1` doubling orbits & towers** | Degree-$2^{35}$ orbit polynomial takes $256\text{ GiB}$ dense state; unfiltered $4^k d$ growth | 3-product Karatsuba section merges evaluate **$256\text{ GiB}$ polynomials in $84.26\text{ KiB}$** ($3.18\times 10^6\times$); depth-5 tower loses $10{,}260$ dims ($1024d - 10260$) | Exponential memory collapse exclusively on doubling progressions $[2^j]G$ |
| **Non-native `secp256k1` ZK circuits & $\mathrm{Res}_{3,3}$** | 65 Sylvester / 15 Bezoutian muls for $\mathrm{Res}_{3,3}$; 817 witness cols (Eagen 2022) | **12-mul division-free monic $\mathrm{Res}_{3,3}$** over *any* ring ($\mathbb{F}_2$ optimal); **ZK witness columns cut $3.73\times$ ($817 \to 219$)** | Immediate prover speedup for ZK bridges, SNARKs, and rollups |
| **Modular subset-sum ($\sum w_j x_j \equiv T_0 \bmod p$)** | $2^{0.50 n}$ outside unit density $\rho \approx 1$ (HGJ/BCJ divisibility filters degrade as $\rho \to 0, \infty$) | Depth-3 eight-arm cyclic-arc Voronoi merger solves **all densities $\rho \in (0,\infty)$ in $< 2^{0.3400 n}$ time** and $< 2^{0.2500 n}$ space | Breaks $2^{0.50 n}$ across arbitrary prime moduli with a Stirling-free Lean 4 proof |
| **Single-target 256-bit `secp256k1` private keys** | $\Theta(\sqrt{N}) = 2^{128}$ group operations | **Holds at $2^{128}$**: arbitrary-point zero-sum ideals $I_{\mathrm{arb}}$ absorb worst-case `3-SAT` and `Modular-Subset-Sum` (Prop. 4.5) | **Bitcoin & Ethereum wallets are NOT broken** (and galactic $2^{151}$ / $2^{16}\|G\|^4$ preprints do not beat $2^{128}$) |

---

## One-command bare-kernel replay (< 58 seconds, zero external dependencies)

See [`proof-guide.md`](proof-guide.md) for the declaration-by-declaration specification audit. Every Lean 4 file in [`lean_bundle/`](lean_bundle/) has **zero `import` statements** and compiles directly under bare `lean`:

```bash
# 1. Replay all 11 standalone zero-import Lean 4.37.0 modules (< 58s total)
LEAN_BIN="${LEAN:-$(command -v lean || echo ~/.elan/bin/lean)}"
for f in \
  lean_bundle/DXRG_Flagship_ZeroAxiom_Core.lean \
  lean_bundle/Wave12VietaMontgomeryLadderAndDynamicPebbling20261216.lean \
  lean_bundle/Wave14AdditiveCircuitSynthesisBeforeDivisors20261216.lean \
  lean_bundle/FoldCertificates.lean \
  lean_bundle/ProofSigned.lean \
  lean_bundle/CurveSections.lean \
  lean_bundle/Sections70.lean \
  lean_bundle/companions/MorseWidth.lean \
  lean_bundle/companions/Round71.lean \
  lean_bundle/companions/Resultant.lean \
  lean_bundle/companions/IntegralSLP.lean; do
  "$LEAN_BIN" "$f"
done

# 2. Run the multi-ring (Z, F_2, Z/2^64Z) and two-prime (p_31, p_secp) certificate verifier (~11s)
python3 -O verify_flagship_certificates.py
```

---

## Six result families in the monograph

1. **Family I (Sec. 2, `companions/Resultant.lean`, 209 `[]` theorems):** 12-multiplication division-free monic cubic resultant (`cubic_twelve`) over any commutative ring $R$, nonlinear-decoder $\mathbb{F}_2$ optimality (`five_products_required`), $\mathrm{Res}_{3,2}$ in 6, $\mathrm{Res}_{4,3}$ in 15, symmetric $4\times 4$ det in 22, $\mathrm{Res}_{4,4}$ in 31 (26 polar), and $817 \to 219$ non-native elliptic-curve ZK witness columns.
2. **Family II (Sec. 3, `companions/Round71.lean`, 219 `[]` theorems):** Arbitrary-density modular subset-sum in Stirling-free certified time $< 2^{0.339998 n} < 2^{0.3400 n}$ and space $< 2^{0.2500 n}$ across all $\rho = n/\log_2 p \in (0, \infty)$.
3. **Family III (Sec. 4, `ProofSigned.lean`, `Wave12*.lean`, `Wave14*.lean`):** Semaev summation tensor hierarchy on $E_7 : y^2 = x^3 + 7$ ($5\cdot 3^{m-1}$ Kronecker rank, 4-factor $f_4$ rank $\le 3$, self-isotropic 18-term quartic $Q_4$ dropping $f_6(3|3)$ to exact rank $68 < 70$), right-way `3-SAT` / `Modular-Subset-Sum` reductions into $I_{\mathrm{arb}}$, and $84.26\text{ KiB}$ evaluation of $256\text{ GiB}$ degree-$2^{35}$ doubling-orbit polynomials.
4. **Family IV (Sec. 5, `Sections70.lean`, `FoldCertificates.lean`, `certificates/graph0..4.json`):** Exact torsion-layer Hilbert polynomials through depth 5 ($1024d - 10260$ at $d_5^\star = 23$), central trinomial pole spectra $[z^0](z^{-1}+1+z)^w$ for $\mathrm{SL}_3$ unipotent pullbacks, minimum Cauchy separation rank $2\cdot 4^m + 4k - 3$, pair-Pfaffian linear series $\dim = 2m + 2t - 4$, and character-controlled quotient Lattes factorizations.
5. **Family V (Sec. 6, `companions/IntegralSLP.lean`, 295 `[]` theorems):** Division-free Hasse-binomial finite-difference stencils proving sharp minimum norms $\min \|c\|_1 = \min \|c\|_2^2 = 2\gcd(M, H^k(2k)!/k!)$ on $H\mathbb{Z} \cup (H\mathbb{Z}+1)$.
6. **Family VI (Sec. 7, `companions/MorseWidth.lean`, 86 `[]` theorems):** Exact minimum final terms $(W-1)^2$ and $W(W-1)$ and sharp $k \ge 4$ step bound $c \ge 2^k - 1$ for monochromatic dyadic progressions in the Thue-Morse word, plus the $|Z|/4$ carry-split cumulant limit law in part-capped binary partitions.

---

## Copy-pasteable 12-gate division-free cubic resultant (`Resultant.lean`)

For $P(T) = T^3 + z T^2 + y T + x$ and $Q(T) = T^3 + w T^2 + v T + u$ over **any** commutative ring $R$:

```python
def resultant_monic_cubic_12_muls(x, y, z, u, v, w):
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
```

---

## About, Multi-Model Autoresearch Stack, and Provenance

### Internal Multi-Model Autoresearch Architecture
These results were generated and verified using DX Research Group's internal autonomous research and formal-verification platform (`dxrg.ai`, `@DXRGai`), building on the deterministic operating-layer control methodology introduced in `arXiv:2604.26091` and `arXiv:2609.05663`. Rather than relying on a single model family or open-loop prompting, our internal research engine coordinates competing multi-branch discovery, cross-model adversarial refutation, symbolic computer-algebra checks, and bare-kernel Lean 4 gating across an ensemble of four frontier model families: **Claude Fable**, **GPT Astra**, **Qwen4**, and **Gemini 4 Carbon**.

This public repository releases one self-contained algebraic and algorithmic slice from a much broader internal body of mathematical research at DXRG covering stochastic market microstructure, non-convex and combinatorial optimization, and sequential decision-making under uncertainty, which we actively deploy in our live agentic trading system on **[DXAP.ai](https://www.dxap.ai/)**.

### Author Profile and Human-AI Scope
This research program was led by **T.J. Barton (`poof`, [`@poof_eth`](https://x.com/poof_eth))**, Co-Founder of DX Research Group (`DXRG`), working alongside the multi-model autoresearch system above and several friends in mathematics who reviewed the context and literature relevance of selected results.

T.J. trained in physics and brings enough background in set theory, algebra, and cryptography to be dangerous: formulating targets, enforcing right-way complexity reductions and random-control kill checks, and steering multi-branch search away from dead ends. At the same time, many of the multi-thousand-line algebraic constructions and formal kernel proofs in this repository sit well above his personal manual proof-writing capability beyond high-level steering and verification-harness design. That human boundary is why every headline theorem here is gated on standalone zero-import Lean 4.37.0 kernel verification and deterministic multi-ring Python falsifiers rather than informal prose. Independent review, critiques, and simplifications from the mathematical community are warmly welcomed.

### License
 Code, Python verifiers, and Lean 4 sources are released under the [MIT License](LICENSE). The monograph (`paper/`) and documentation are licensed under CC BY 4.0.
