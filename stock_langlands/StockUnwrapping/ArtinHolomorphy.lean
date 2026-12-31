module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import StockUnwrapping.AugmentationRep

public section

open scoped Matrix ComplexConjugate

namespace StockLanglands.ArtinBridge

theorem numberField_equiv_intermediateField_algClosure
    (K : Type) [Field K] [NumberField K] :
    ∃ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField k), Nonempty (k ≃+* K) := by
  obtain ⟨φ₀⟩ : Nonempty (K →+* AlgebraicClosure ℚ) := inferInstance
  let φ : K →ₐ[ℚ] AlgebraicClosure ℚ := φ₀.toRatAlgHom
  let e : K ≃ₐ[ℚ] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  let _ : Module.Finite ℚ φ.fieldRange := Module.Finite.equiv e.toLinearEquiv
  have hk : NumberField φ.fieldRange := NumberField.of_module_finite ℚ φ.fieldRange
  exact ⟨φ.fieldRange, hk, ⟨e.symm.toRingEquiv⟩⟩

theorem fld_transfer_iff
    (P : ∀ (K : Type) [Field K] [NumberField K], Prop)
    (hIso : ∀ (K₁ K₂ : Type) [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂],
      Nonempty (K₁ ≃+* K₂) → P K₁ → P K₂) :
    (∀ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField k], P k) ↔
      ∀ (K : Type) [Field K] [NumberField K], P K := by
  refine ⟨fun h K _ _ => ?_, fun h k _ => h k⟩
  obtain ⟨k, hk, he⟩ := numberField_equiv_intermediateField_algClosure K
  let _ := hk
  exact hIso k K he (h k)

theorem critical_line_of_functional_eq
    (Λ : ℂ → ℂ) (η : ℂ) (hη : ‖η‖ = 1)
    (hfe : ∀ s : ℂ, Λ s = η * starRingEnd ℂ (Λ (1 - starRingEnd ℂ s)))
    (hnz : ∀ s : ℂ, 1 / 2 < s.re → Λ s ≠ 0)
    (s : ℂ) (hs : Λ s = 0) : s.re = 1 / 2 := by
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hw : 1 / 2 < (1 - starRingEnd ℂ s).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
    have hη0 : η ≠ 0 := fun h0 => by simp [h0] at hη
    have hΛw : starRingEnd ℂ (Λ (1 - starRingEnd ℂ s)) ≠ 0 := fun h0 =>
      hnz _ hw (by rw [← Complex.conj_conj (Λ (1 - starRingEnd ℂ s)), h0, map_zero])
    exact mul_ne_zero hη0 hΛw (by rw [← hfe s, hs])
  · exact heq
  · exact absurd hs (hnz s hgt)

theorem stock_artin_holomorphy_and_grh_bridge_proof :
    (∀ (K : Type) [Field K] [NumberField K],
      ∃ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField k), Nonempty (k ≃+* K)) ∧
    (∀ (P : ∀ (K : Type) [Field K] [NumberField K], Prop),
      (∀ (K₁ K₂ : Type) [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂],
        Nonempty (K₁ ≃+* K₂) → P K₁ → P K₂) →
      ((∀ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField k], P k) ↔
        ∀ (K : Type) [Field K] [NumberField K], P K)) ∧
    (∀ (Λ : ℂ → ℂ) (η : ℂ), ‖η‖ = 1 →
      (∀ s : ℂ, Λ s = η * starRingEnd ℂ (Λ (1 - starRingEnd ℂ s))) →
      (∀ s : ℂ, 1 / 2 < s.re → Λ s ≠ 0) → ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2) ∧
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
      ∃ ρ_aug : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin (Module.finrank K L - 1)) ℂ,
        (∀ σ : L ≃ₐ[K] L, (ρ_aug σ).val.conjTranspose * (ρ_aug σ).val = 1) ∧
        Module.finrank ℂ (⨅ σ : L ≃ₐ[K] L, LinearMap.ker ((ρ_aug σ).val - 1).mulVecLin :
          Submodule ℂ (Fin (Module.finrank K L - 1) → ℂ)) = 0 ∧
        (∀ (σ : L ≃ₐ[K] L) (u : ℂ), (1 - u) * (1 - u • (ρ_aug σ).val).det =
          (1 - u ^ orderOf σ) ^ (Fintype.card (L ≃ₐ[K] L) / orderOf σ)) ∧
        ∀ (ι : Type) (L_K L_L L_aug : ι → ℂ → ℂ), (∀ v s, L_L v s = L_K v s * L_aug v s) →
          (∃ f₁ : ℂ → ℂ, Differentiable ℂ f₁ ∧ (∀ s : ℂ, 1 / 2 < s.re → f₁ s ≠ 0) ∧
            ∀ s : ℂ, 1 < s.re → HasProd (fun v => (L_K v s)⁻¹) (f₁ s / (s - 1) ^ 1)) →
          (∃ f_aug : ℂ → ℂ, Differentiable ℂ f_aug ∧ (∀ s : ℂ, 1 / 2 < s.re → f_aug s ≠ 0) ∧
            ∀ s : ℂ, 1 < s.re → HasProd (fun v => (L_aug v s)⁻¹) (f_aug s / (s - 1) ^ Module.finrank ℂ
              (⨅ σ : L ≃ₐ[K] L, LinearMap.ker ((ρ_aug σ).val - 1).mulVecLin :
                Submodule ℂ (Fin (Module.finrank K L - 1) → ℂ)))) →
          ∃ f_quot : ℂ → ℂ, Differentiable ℂ f_quot ∧ (∀ s : ℂ, 1 / 2 < s.re → f_quot s ≠ 0) ∧
            ∀ s : ℂ, 1 < s.re → HasProd (fun v => (L_aug v s)⁻¹) (f_quot s) ∧
              ∃ z_K z_L : ℂ, HasProd (fun v => (L_K v s)⁻¹) z_K ∧
                HasProd (fun v => (L_L v s)⁻¹) z_L ∧ z_K ≠ 0 ∧ z_L / z_K = f_quot s) := by
  refine ⟨numberField_equiv_intermediateField_algClosure, fld_transfer_iff,
    critical_line_of_functional_eq, fun K L _ _ _ _ _ _ => ?_⟩
  classical
  have hcard : Fintype.card (L ≃ₐ[K] L) = Module.finrank K L := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K L
  obtain ⟨ρ_aug, hunit, hinv0, hdet⟩ := finite_group_augmentation_rep (Module.finrank K L) hcard
  refine ⟨ρ_aug, hunit, hinv0, hdet, fun ι L_K L_L L_aug hmult ⟨f₁, _, hf₁_nz, hf₁_prod⟩
    ⟨f_aug, hf_diff, hf_nz, hf_prod⟩ => ⟨f_aug, hf_diff, hf_nz, fun s hs => ?_⟩⟩
  have haug_s : HasProd (fun v => (L_aug v s)⁻¹) (f_aug s) := by
    simpa [hinv0] using hf_prod s hs
  have hK_s : HasProd (fun v => (L_K v s)⁻¹) (f₁ s / (s - 1) ^ 1) := hf₁_prod s hs
  have hL_s : HasProd (fun v => (L_L v s)⁻¹) ((f₁ s / (s - 1) ^ 1) * f_aug s) := by
    convert hK_s.mul haug_s using 1
    ext v
    rw [hmult v s, mul_inv]
  have hs_half : 1 / 2 < s.re := by linarith
  have hs1 : s - 1 ≠ 0 := fun h => by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hzK : f₁ s / (s - 1) ^ 1 ≠ 0 := div_ne_zero (hf₁_nz s hs_half) (pow_ne_zero 1 hs1)
  exact ⟨haug_s, f₁ s / (s - 1) ^ 1, (f₁ s / (s - 1) ^ 1) * f_aug s, hK_s, hL_s, hzK,
    mul_div_cancel_left₀ (f_aug s) hzK⟩

end StockLanglands.ArtinBridge

end
