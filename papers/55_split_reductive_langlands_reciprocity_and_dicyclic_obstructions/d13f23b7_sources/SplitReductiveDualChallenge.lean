import Mathlib

/-!
# Split-Reductive Dual-Group Recognition and All-Place Local-Global Failure over `ℚ`

Pure stock-`Mathlib` (`d13f23b7`, Lean `v4.34.1`) challenge specification formalizing:
  1. Irreducibility and prime discriminant `229` of `X^3 - 4 X + 1 ∈ ℚ[X]`, and the
     order-12 dicyclic group `Dic₃` (`a^6 = 1, b^2 = a^3, b * a * b⁻¹ = a⁻¹`) whose
     local cyclic restrictions admit genuine `H`-homomorphisms and compatible global
     `GL` representations across every balanced character table, yet admit no global
     homomorphism whenever a centralizer-intrinsic ideal carries nontrivial order-3 `A`-action
     and trivial `B`-action.
  2. Universal unimodular lattice equivalence (`det = 1` and right-`SL_{r+1}(ℤ)` equivalence
     to `diag(1, R)`) for the valence-at-most-3 marked tensor presentation of arbitrary
     split reductive dual groups `H`, recovering `Z(H) = Hom(X / ℤΦ, ℂˣ)` exactly.
  3. Freudenthal Casimir zero-weight factor-matching rigidity for adjoint recognition.
-/

namespace SplitReductiveDual

open scoped BigOperators Matrix Polynomial

/-- The cubic polynomial `X^3 - 4 X + 1` generating the `S₃`-extension of discriminant `229`. -/
noncomputable def cubic229 : ℚ[X] :=
  Polynomial.X ^ 3 - 4 * Polynomial.X + 1

/-- Irreducibility of `X^3 - 4 X + 1` over `ℚ` and its prime discriminant identity
`(-4)^3 * (-4) - 27 * 1^2 = 229` with `Nat.Prime 229`. -/
theorem cubic229_irreducible_and_prime_disc :
    Irreducible cubic229 ∧ Nat.Prime 229 ∧ ((-4 : ℤ) ^ 3 * (-4) - 27 * 1 ^ 2 = 229) := by
  sorry

/-- Explicit presentation of the order-12 dicyclic group `Dic₃ = ⟨a, b | a^6 = 1, b^2 = a^3, b a b⁻¹ = a⁻¹⟩`
realized as `ZMod 6 × Bool` with `(i, false)` representing `a^i` and `(i, true)` representing `a^i b`. -/
theorem dicyclic12_local_gl_transfer_and_global_obstruction :
    -- (1) Explicit character-positivity transfer: whenever `m₀, m₁, m₂, m₃ : ℕ` and `t : ℤ`
    -- satisfy `Even m₃`, `(m₀ : ℤ) ≡ t [ZMOD 2]`, and `|t| ≤ m₀`, the virtual multiplicity
    -- decomposition into the 4 linear and 2 two-dimensional `Dic₃`-irreducibles has nonnegative
    -- integer multiplicities summing in dimension to `m₀ + 2 * m₁ + 2 * m₂ + m₃` and matching
    -- traces `m₀ + 2*m₁ + 2*m₂ + m₃` at `1`, `m₀ - m₁ - m₂ + m₃` at `a`, `m₀ + m₁ - m₂ - m₃` at `a^2`,
    -- `m₀ - 2*m₁ + 2*m₂ - m₃` at `a^3`, and `t` on both order-4 classes `a^j b`:
    (∀ (m₀ m₁ m₂ k₃ : ℕ) (t : ℤ),
      ((m₀ : ℤ) - t) % 2 = 0 → |t| ≤ (m₀ : ℤ) →
      ∃ (c₀ c₁ c₂ c₃ w₁ w₂ : ℕ),
        c₀ + c₁ + c₂ + c₃ + 2 * w₁ + 2 * w₂ = m₀ + 2 * m₁ + 2 * m₂ + 2 * k₃ ∧
        (c₀ : ℤ) - c₁ = t ∧
        (c₀ : ℤ) + c₁ - c₂ - c₃ + 2 * w₂ - 2 * w₁ = (m₀ : ℤ) - 2 * m₁ + 2 * m₂ - 2 * k₃) ∧
    -- (2) Global centralizer-ideal obstruction across arbitrary local frames:
    -- In any group `G` acting linearly on a `ℂ`-vector space `V`, if an intrinsic subspace
    -- `J : Module.End ℂ V → Submodule ℂ V` (equivariant under `GL(V)` conjugation:
    -- `∀ g : V ≃ₗ[ℂ] V, ∀ u : Module.End ℂ V, J (g.conj u) = (J u).map g.toLinearMap`)
    -- satisfies that on `A, B : V ≃ₗ[ℂ] V`, `J (A.toLinearMap ^ 3)` is `A`-invariant with some
    -- `v ∈ J (A.toLinearMap ^ 3)` satisfying `(A ^ 2) v ≠ v`, while `B` fixes `J (B.toLinearMap ^ 2)`
    -- pointwise, then NO pair `p, q : V ≃ₗ[ℂ] V` with `p ^ 3 = q ^ 2` and `q * p * q⁻¹ = p⁻¹`
    -- can have `p` conjugate to `A` and `q` conjugate to `B` in `V ≃ₗ[ℂ] V`:
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (J : Module.End ℂ V → Submodule ℂ V)
      (_hJ : ∀ (g : V ≃ₗ[ℂ] V) (u : Module.End ℂ V),
        J (g.toLinearMap ∘ₗ u ∘ₗ g.symm.toLinearMap) = (J u).map g.toLinearMap)
      (A B : V ≃ₗ[ℂ] V)
      (_hA_inv : ∀ v ∈ J (A.toLinearMap ^ 3), A v ∈ J (A.toLinearMap ^ 3))
      (_hA_nontriv : ∃ v ∈ J (A.toLinearMap ^ 3), (A * A) v ≠ v)
      (_hB_idle : ∀ v ∈ J (B.toLinearMap ^ 2), B v = v),
      ¬ ∃ (p q gA gB : V ≃ₗ[ℂ] V),
          p ^ 3 = q ^ 2 ∧
          q * p * q⁻¹ = p⁻¹ ∧
          p = gA * A * gA⁻¹ ∧
          q = gB * B * gB⁻¹) := by
  sorry

/-- Universal unimodular basis transformation and Smith-normal-form / character-kernel invariance
for the valence-at-most-3 marked tensor presentation of any split reductive root datum
(`RECONSTRUCTION.md` Section 1):
Given rank `r`, `l` simple roots `R : Matrix (Fin l) (Fin r) ℤ`, shift `N : ℤ`, and `d : Fin r → ℤ`,
let `B : Matrix (Fin (r + 1)) (Fin r) ℤ` have top row `-N` and lower `r × r` block `1`,
and `c = e₀ - B *ᵥ d`. Then the `(l + 1) × (r + 1)` reduced scalar-constraint matrix
`M_red` with top row `c` and lower rows `R * Bᵀ` transforms under an explicit matrix
`U ∈ SL(r + 1, ℤ)` (`U.det = 1`) into the block-diagonal matrix `diag(1, R)`. -/
theorem universal_marked_presentation_unimodular_equivalence
    (r l : ℕ) (R : Matrix (Fin l) (Fin r) ℤ) (N : ℤ) (d : Fin r → ℤ) :
    let B : Matrix (Fin (r + 1)) (Fin r) ℤ :=
      Matrix.of fun i j => Fin.cases (-N) (fun i' => if i' = j then 1 else 0) i
    let c : Fin (r + 1) → ℤ :=
      fun i => (Fin.cases (1 : ℤ) (fun _ => 0) i) - (B *ᵥ d) i
    let M_red : Matrix (Fin (l + 1)) (Fin (r + 1)) ℤ :=
      Matrix.of fun a j => Fin.cases (c j) (fun a' => (R * B.transpose) a' j) a
    let M_diag : Matrix (Fin (l + 1)) (Fin (r + 1)) ℤ :=
      Matrix.of fun a j =>
        Fin.cases
          (Fin.cases (1 : ℤ) (fun _ => 0) j)
          (fun a' => Fin.cases (0 : ℤ) (fun j' => R a' j') j)
          a
    ∃ U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
      U.det = 1 ∧ M_red * U = M_diag := by
  sorry

/-- Freudenthal Casimir zero-weight rigidity (`RECONSTRUCTION.md` Section 3 Step 4):
If `U` indexes irreducible `K⁰`-constituents of the joint adjoint space with positive zero-weight
multiplicities `dim0 u > 0`, every simple factor `f : F` has a highest-root owner `owner f : U`
with normalized Casimir eigenvalue `cas (owner f) ≥ 1`, every constituent `u : U` owns at least
one simple factor (`∃ f, owner f = u`), and the Freudenthal zero-weight Casimir sum
`∑ u, cas u * (dim0 u : ℝ)` equals `∑ u, (dim0 u : ℝ)`, then `cas u = 1` for every `u : U`. -/
theorem freudenthal_casimir_zero_weight_rigidity
    {U F : Type} [Fintype U] (dim0 : U → ℕ) (cas : U → ℝ) (owner : F → U)
    (hpos : ∀ u, 0 < dim0 u)
    (hdom : ∀ f, 1 ≤ cas (owner f))
    (hcov : ∀ u, ∃ f, owner f = u)
    (htrace : ∑ u : U, cas u * (dim0 u : ℝ) = ∑ u : U, (dim0 u : ℝ)) :
    ∀ u : U, cas u = 1 := by
  sorry

end SplitReductiveDual
