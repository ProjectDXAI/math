# ProjectDXAI/math Palomar Registry Snapshot (Lean v4.37.1, Module Mode)

This branch hosts self-contained `Lean v4.37.1` (`Mathlib v4.37.1`) `module`-mode formalization projects prepared for the [Palomar Registry](https://palomar-registry.org):

1. **`border_vp/`** (`Paper LVII`, `hexagon:2612.13494`):
   - `Challenge.lean` (`199` physical lines, `public import Mathlib` only) and `Solution.lean` (`BorderVP/*.lean`, 13 modules, max `199` active lines).
   - Proves sharp `s * (d + 1)^2` gate-level Strassen homogenization over every commutative ring, inhomogeneous affine projection transfer for unrestricted-degree degree-component Zariski border circuits (`BorderApprox`), Euclidean-to-Zariski border reduction over `ℂ`, formal `LaurentSeries`-to-Zariski border reduction over every field via universal symbolic circuit wiring over infinite algebraic closures, composed padding `p`-projection border transfer onto `hamiltonianCyclePolynomial` and `permanentPolynomial`, and an unconditional degree-2 flattening-rank border lower bound for rank-`(2s + 1)` bilinear forms.

2. **`stock_langlands/`** (`Paper LVIII`, `hexagon:2612.13516`):
   - `Challenge.lean` (`172` physical lines, `public import Mathlib` only, zero custom definitions) and `Solution.lean` (`StockUnwrapping/*.lean`, `QuasiSplit/*.lean`, 14 modules, max `233` active lines).
   - Proves zero-custom-definition stock-`Mathlib` semantic unwrapping bridges for `constantterm/gln` (univariate `RatFunc k` Grothendieck-Katz `p`-curvature fundamental matrix unwrapping via formal etale Kahler differentials; unconditional `Fld` embedding, critical-line zero localization, unitary Galois augmentation Euler determinant factorization, and entire Aramata-Brauer Dedekind zeta quotients), unified diagram folding of finite Cartan matrices (`A_{2m-1}^{(2)}`, `A_{2m}^{(2)}`, `D_{m+1}^{(2)}`, `E_6^{(2)}`, `D_4^{(3)}`), twisted dual torus L-group semidirect products and multi-orbit Hilbert 90, unconditional base-change local Ramanujan temperedness transfer for quasi-split outer-twisted groups (`U_{n,E/F}`, `^2 D_n`, `^2 E_6`, `^3 D_4`), and an explicit non-abelian `S_3` triality `^3 D_4` witness over `ℚ`.

All 27 Lean source files use Lean's `module` header, contain at most 247 physical lines, depend only on `{propext, Classical.choice, Quot.sound}` (zero `sorry` in solutions, zero `native_decide`), and pass `lake comparator` (`enable_nanoda: true`), `con-leche --verified --compare`, `con-ron --verified --compare`, and `nanoda_bin`.
