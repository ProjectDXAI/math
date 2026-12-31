import Mathlib
import SplitReductiveDual.CubicAndDicyclic
import SplitReductiveDual.MarkedLatticeAndCasimir

/-!
# Split-Reductive Dual-Group Recognition and All-Place Local-Global Failure over `ℚ`

Pure stock-`Mathlib` (`d13f23b7`, Lean `v4.34.1`) solution proving `SplitReductiveDual.cubic229`
and all four target theorems of `SplitReductiveDualChallenge.lean` with definitionally identical
types, zero `sorry`, and zero custom axioms.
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
  refine ⟨cubic229_irreducible_aux, ?_, ?_⟩ <;> norm_num

/-- Explicit presentation of the order-12 dicyclic group `Dic₃ = ⟨a, b | a^6 = 1, b^2 = a^3, b a b⁻¹ = a⁻¹⟩`
realized as `ZMod 6 × Bool` with `(i, false)` representing `a^i` and `(i, true)` representing `a^i b`. -/
theorem dicyclic12_local_gl_transfer_and_global_obstruction :
    (∀ (m₀ m₁ m₂ k₃ : ℕ) (t : ℤ),
      ((m₀ : ℤ) - t) % 2 = 0 → |t| ≤ (m₀ : ℤ) →
      ∃ (c₀ c₁ c₂ c₃ w₁ w₂ : ℕ),
        c₀ + c₁ + c₂ + c₃ + 2 * w₁ + 2 * w₂ = m₀ + 2 * m₁ + 2 * m₂ + 2 * k₃ ∧
        (c₀ : ℤ) - c₁ = t ∧
        (c₀ : ℤ) + c₁ - c₂ - c₃ + 2 * w₂ - 2 * w₁ = (m₀ : ℤ) - 2 * m₁ + 2 * m₂ - 2 * k₃) ∧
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
          q = gB * B * gB⁻¹) :=
  ⟨dicyclic12_char_positivity_aux, fun V _ _ J hJ A B hA_inv hA_nontriv hB_idle =>
    dicyclic12_centralizer_obstruction_aux V J hJ A B hA_inv hA_nontriv hB_idle⟩

/-- Universal unimodular basis transformation and Smith-normal-form / character-kernel invariance
for the valence-at-most-3 marked tensor presentation of any split reductive root datum
(`RECONSTRUCTION.md` Section 1). -/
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
      U.det = 1 ∧ M_red * U = M_diag :=
  ⟨unimodularU r N d, det_unimodularU r N d, mul_unimodularU_eq_diag r l R N d⟩

/-- Freudenthal Casimir zero-weight rigidity (`RECONSTRUCTION.md` Section 3 Step 4). -/
theorem freudenthal_casimir_zero_weight_rigidity
    {U F : Type} [Fintype U] (dim0 : U → ℕ) (cas : U → ℝ) (owner : F → U)
    (hpos : ∀ u, 0 < dim0 u)
    (hdom : ∀ f, 1 ≤ cas (owner f))
    (hcov : ∀ u, ∃ f, owner f = u)
    (htrace : ∑ u : U, cas u * (dim0 u : ℝ) = ∑ u : U, (dim0 u : ℝ)) :
    ∀ u : U, cas u = 1 :=
  freudenthal_casimir_zero_weight_rigidity_aux dim0 cas owner hpos hdom hcov htrace

end SplitReductiveDual
