# Paper VII: Finite-Scale Complements to `anthropics/crypto-notes` and Four-Kernel Zero-Import Verification

**Title:** *Finite-Scale Sub-Quadratic Modular Pair Filtering, Non-Natural Algebraic Folding and Border-VBP Obstructions, Secondary Complexity Exponents, and Four-Kernel Zero-Import Verification: Quantitative Complements to `anthropics/crypto-notes`*

**Author:** T.J. Barton (DX Research Group, DXRG Inc.)
**Hexagon:** [hexagon:2612.08875](https://hexagonmath.org/abs/2612.08875)

## Summary of Contributions

This preprint synthesizes the quantitative complements between `ProjectDXAI/math` (Papers I to VI) and `anthropics/crypto-notes` (223 notes and 5 verification tools) and releases five previously unpublished mathematical and verification results:

1. **Exact 9-AND-gate $\mathbb{F}_2$ collapse of monic $\mathrm{Res}_{3,3}$ and codimension-2 obstruction to Note `000144`:** Collapses Paper I's 12-multiplication universal monic cubic resultant to exact `9` AND gates over $\mathbb{F}_2$ (`64/64` exhaustive pairs) via Frobenius idempotence $t^2 = t$ and mod-2 cancellation, verifies Paper II's square-free `26`-AND $\mathbb{F}_2$ circuit for $\mathrm{Res}_{4,4}$ (`256/256` pairs), and proves that $\{a_0 = b_0 = 0\}$ gives a $(2d - 2)$-dimensional zero subspace capping pure Note `000144` lucky-subspace lower bounds at $d + 2$ (`5` for $d = 3$).
2. **Continued-fraction local rank-3 block collapse and above-$W^2$ Chebyshev Poisson-dual screening:** Formalizes Dirichlet continued-fraction drift $|q \Delta \bmod p| \le p/q$ and rank-3 cyclic-arc block factorization giving $O(L^{1.60})$ progression modular-multiplication filtering, the sharp dense $O(L^{4/3} p^{1/3} \log L)$ crossover at $p = L^2$, and the Chebyshev Poisson-dual Legendre character-sum screener strictly above $p = W^2$ ($p/W^2 \in [3.81, 7.63]$, up to `10.67x` op reduction and `861.81x` wall speedup).
3. **Non-natural Border-VBP Koszul-Plucker syzygies, Commutative Endomorphism Descent, and proof-complexity locks:** Formalizes unconditional Hilbert-series telescoping ($W^2 \ge M$), the pre-zero rank gap $4B < 4^B$, advice-to-SLP conservation $S \cdot T \ge M$, Crandall 3-way conservation $W D M \ge N$, Commutative Endomorphism Descent ($|G_f| \le 6$), Step-2 Mobius involution and prime division-polynomial rigidity (`2/8` pairs and `0` raw $\psi_{16}$ zeros on prime-order $E_7(\mathbb{F}_{97})$ vs `8/8` and `14/14` on 2-torsion order-16 controls), and linear Border-VBP width $4m + 1 < m^2$ ($m \ge 5$) with exact Grassmannian Koszul-Plucker and $3 \times 3$ Cramer adjugate identities.
4. **Sub-half secondary complexity exponents, Cauchy-Schur central-binomial ranks, and quantum floors:** Formalizes the strict secondary exponent hierarchy $\frac{1}{12} < \frac{1}{4} < \frac{1}{3} < \frac{6}{13} < \frac{1}{2}$ under single-target total-work conservation $W^2 \ge 4N$, proves $4^B \le (B+1)\binom{2B}{B}$ with literal empty axioms `[]` (realized at exact modular ranks `2, 6, 20, 70` for $B = 1..4$), and formalizes MPS Schmidt-rank ($\chi \ge \sqrt{M}$) and Clifford+T stabilizer-rank magic floors.
5. **Independent 4-kernel replay across all 24 zero-import Lean 4.37.1 modules:** Adapts `anthropics/crypto-notes/tools/lean/` into [`verifiers/verify_multikernel.py`](../../verifiers/verify_multikernel.py), passing a planted-fault self-test and replaying all `24` modules (`47,847` lines, `4,063` exported theorems, `97.74 MiB` `.ndjson`) through `lean`, `leanchecker-paranoid`, `con-leche --verified` (`2.99s`), and `nanoda_bin` (`6.83s`) in `142.39s` total.

## Files and Verification

- Manuscript: [`main.tex`](main.tex), [`references.bib`](references.bib), [`main.bbl`](main.bbl), [`main.pdf`](main.pdf)
- Zero-import empty-axiom `[]` Lean 4.37.1 modules (`1,533` lines, `136` theorems): [`../../lean_bundle/crypto_notes_complements/`](../../lean_bundle/crypto_notes_complements/)
- Deterministic Python verifier: [`../../verifiers/verify_crypto_notes_complements.py`](../../verifiers/verify_crypto_notes_complements.py) ([`crypto_notes_complements_receipt.json`](../../verifiers/crypto_notes_complements_receipt.json))
- Four-kernel independent audit harness: [`../../verifiers/verify_multikernel.py`](../../verifiers/verify_multikernel.py) ([`multikernel_verification_receipt.json`](../../verifiers/multikernel_verification_receipt.json))
