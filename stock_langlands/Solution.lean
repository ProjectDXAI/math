module

public import Mathlib
public import StockUnwrapping.GrothendieckKatz
public import StockUnwrapping.ArtinHolomorphy
public import QuasiSplit.FoldedCartanFamilies
public import QuasiSplit.RamanujanBaseChange
public import QuasiSplit.TrialityD4Witness

public section

open scoped Matrix

namespace StockLanglands

theorem univariate_ratfunc_grothendieck_katz_of_inCoordinates :
    (∀ (k : Type) [Field k] [CharZero k],
      Algebra.EssFiniteType k (RatFunc k) ∧
      AlgebraicIndependent k (fun _ : Fin 1 => (RatFunc.X : RatFunc k)) ∧
      Algebra.IsAlgebraic
        (Algebra.adjoin k (Set.range (fun _ : Fin 1 => (RatFunc.X : RatFunc k)))) (RatFunc k) ∧
      IsTranscendenceBasis k (fun _ : Fin 1 => (RatFunc.X : RatFunc k))) ∧
    ((∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
        (n d : ℕ) (x : Fin d → L) (D : Fin d → Derivation k L L) (A : Fin d → Matrix (Fin n) (Fin n) L),
        IsTranscendenceBasis k x → (∀ i j, D i (x j) = if i = j then 1 else 0) →
        (∀ i j, (A j).map (D i) + A i * A j = (A i).map (D j) + A j * A i) →
        (∀ i a b, ∃ (R : Subalgebra ℤ L) (p₀ : ℕ), R.FG ∧ ∀ p ≥ p₀, p.Prime →
          ∃ r ∈ R, (fun (v : Fin n → L) c => D i (v c) + (A i *ᵥ v) c)^[p] (Pi.single b 1) a = p * r) →
        ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra L M),
          IsScalarTower k L M ∧ FiniteDimensional L M ∧
          Submodule.span M {v : Fin n → M | ∀ a, KaehlerDifferential.D k M (v a) +
            ∑ l : Fin d, ((A l).map (algebraMap L M) *ᵥ v) a •
              KaehlerDifferential.D k M (algebraMap L M (x l)) = 0} = ⊤) →
      ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (A : Matrix (Fin n) (Fin n) (RatFunc k)),
        ∃ D₀ : Derivation k (RatFunc k) (RatFunc k), D₀ RatFunc.X = 1 ∧
          ((∀ a b : Fin n, ∃ (R : Subalgebra ℤ (RatFunc k)) (p₀ : ℕ), R.FG ∧ ∀ p ≥ p₀, p.Prime →
              ∃ r ∈ R, (fun (v : Fin n → RatFunc k) c => D₀ (v c) + (A *ᵥ v) c)^[p]
                (Pi.single b 1) a = p * r) →
            ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra (RatFunc k) M),
              IsScalarTower k (RatFunc k) M ∧ FiniteDimensional (RatFunc k) M ∧
              ∃ (D_M : Derivation k M M) (g : Matrix.GeneralLinearGroup (Fin n) M),
                (∀ f : RatFunc k, D_M (algebraMap (RatFunc k) M f) = algebraMap (RatFunc k) M (D₀ f)) ∧
                D_M (algebraMap (RatFunc k) M RatFunc.X) = 1 ∧
                g.val.map D_M + A.map (algebraMap (RatFunc k) M) * g.val = 0)) :=
  GrothendieckKatzBridge.univariate_ratfunc_grothendieck_katz_of_inCoordinates_proof

theorem stock_artin_holomorphy_and_grh_bridge :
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
                HasProd (fun v => (L_L v s)⁻¹) z_L ∧ z_K ≠ 0 ∧ z_L / z_K = f_quot s) :=
  ArtinBridge.stock_artin_holomorphy_and_grh_bridge_proof

theorem folded_cartan_classification_and_duality :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (θ : Equiv.Perm ι)
      [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ) ι)],
      M.IsFiniteCartan → (∀ i j, M (θ i) (θ j) = M i j) →
      (∀ O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι),
        0 < (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O), M O.out y) ∧
        (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O), M O.out y) ∣ 2) →
      (Matrix.of fun O₁ O₂ : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) =>
        (2 * ∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₂), M O₁.out y) /
        (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), M O₁.out y)).IsFiniteCartan) ∧
    (∀ m : ℕ, 2 ≤ m →
      (CartanMatrix.B m).IsFiniteCartan ∧ (CartanMatrix.C m).IsFiniteCartan ∧
      (CartanMatrix.B m).det = 2 ∧ (CartanMatrix.C m).det = 2 ∧
      (CartanMatrix.B m)ᵀ = CartanMatrix.C m ∧ (CartanMatrix.C m)ᵀ = CartanMatrix.B m ∧
      (∀ [DecidableRel (MulAction.orbitRel (Subgroup.zpowers (Fin.revPerm : Equiv.Perm (Fin (2 * m - 1)))) (Fin (2 * m - 1)))],
        ∃ e : Quotient (MulAction.orbitRel (Subgroup.zpowers (Fin.revPerm : Equiv.Perm (Fin (2 * m - 1)))) (Fin (2 * m - 1))) ≃ Fin m,
          (Matrix.of fun O₁ O₂ => (2 * ∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₂), CartanMatrix.A (2 * m - 1) O₁.out y) /
            (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), CartanMatrix.A (2 * m - 1) O₁.out y)) = (CartanMatrix.C m).submatrix e e) ∧
      (∀ [DecidableRel (MulAction.orbitRel (Subgroup.zpowers (Fin.revPerm : Equiv.Perm (Fin (2 * m)))) (Fin (2 * m)))],
        ∃ e : Quotient (MulAction.orbitRel (Subgroup.zpowers (Fin.revPerm : Equiv.Perm (Fin (2 * m)))) (Fin (2 * m))) ≃ Fin m,
          (Matrix.of fun O₁ O₂ => (2 * ∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₂), CartanMatrix.A (2 * m) O₁.out y) /
            (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), CartanMatrix.A (2 * m) O₁.out y)) = (CartanMatrix.C m).submatrix e e) ∧
      (∀ [DecidableRel (MulAction.orbitRel (Subgroup.zpowers (Equiv.swap (0 : Fin (m + 1)) 1)) (Fin (m + 1)))],
        ∃ e : Quotient (MulAction.orbitRel (Subgroup.zpowers (Equiv.swap (0 : Fin (m + 1)) 1)) (Fin (m + 1))) ≃ Fin m,
          (Matrix.of fun O₁ O₂ => (2 * ∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₂), CartanMatrix.D (m + 1) O₁.out y) /
            (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), CartanMatrix.D (m + 1) O₁.out y)) = (CartanMatrix.B m).submatrix e e)) ∧
    (CartanMatrix.F₄.IsFiniteCartan ∧ CartanMatrix.F₄.det = 1 ∧ CartanMatrix.F₄ᵀ.IsOfDynkinType CartanMatrix.DynkinType.F₄ ∧
      ∃ θ₆ : Equiv.Perm (Fin 6), orderOf θ₆ = 2 ∧ (∀ i j, CartanMatrix.E 6 (θ₆ i) (θ₆ j) = CartanMatrix.E 6 i j) ∧
        ∀ [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ₆) (Fin 6))],
          ∃ e : Quotient (MulAction.orbitRel (Subgroup.zpowers θ₆) (Fin 6)) ≃ Fin 4,
            (Matrix.of fun O₁ O₂ => (2 * ∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₂), CartanMatrix.E 6 O₁.out y) /
              (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), CartanMatrix.E 6 O₁.out y)) = CartanMatrix.F₄.submatrix e e) ∧
    (CartanMatrix.G₂.IsFiniteCartan ∧ CartanMatrix.G₂.det = 1 ∧ CartanMatrix.G₂ᵀ.IsOfDynkinType CartanMatrix.DynkinType.G₂ ∧
      ∃ θ₄ : Equiv.Perm (Fin 4), orderOf θ₄ = 3 ∧ (∀ i j, CartanMatrix.D 4 (θ₄ i) (θ₄ j) = CartanMatrix.D 4 i j) ∧
        ∀ [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ₄) (Fin 4))],
          ∃ e : Quotient (MulAction.orbitRel (Subgroup.zpowers θ₄) (Fin 4)) ≃ Fin 2,
            (Matrix.of fun O₁ O₂ => (2 * ∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₂), CartanMatrix.D 4 O₁.out y) /
              (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), CartanMatrix.D 4 O₁.out y)) = CartanMatrix.G₂.submatrix e e) :=
  FoldedCartan.folded_cartan_classification_and_duality_proof

theorem twisted_lgroup_semidirect_norm_and_steinberg_orbit :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (θ : Equiv.Perm ι),
      (∃ (φ : Multiplicative ℤ →* MulAut (ι → ℂˣ)),
        (∀ (t t' : ι → ℂˣ) (k l : ℤ),
          (⟨t, Multiplicative.ofAdd k⟩ * ⟨t', Multiplicative.ofAdd l⟩ : SemidirectProduct (ι → ℂˣ) (Multiplicative ℤ) φ) =
            ⟨fun i => t i * t' ((θ ^ k) i), Multiplicative.ofAdd (k + l)⟩) ∧
        (∀ (s t : ι → ℂˣ),
          (⟨s, 1⟩ * ⟨t, Multiplicative.ofAdd 1⟩ * (⟨s, 1⟩ : SemidirectProduct (ι → ℂˣ) (Multiplicative ℤ) φ)⁻¹) =
            ⟨fun i => s i * t i * (s (θ i))⁻¹, Multiplicative.ofAdd 1⟩) ∧
        ∀ (t : ι → ℂˣ) (r : ℕ),
          ((⟨t, Multiplicative.ofAdd 1⟩ : SemidirectProduct (ι → ℂˣ) (Multiplicative ℤ) φ) ^ r) =
            ⟨fun i => ∏ k ∈ Finset.range r, t ((θ^[k]) i), Multiplicative.ofAdd (r : ℤ)⟩) ∧
      (∀ (r : ℕ), θ^[r] = id →
        (∀ (t : ι → ℂˣ) (i : ι), ∏ k ∈ Finset.range r, t ((θ^[k]) (θ i)) = ∏ k ∈ Finset.range r, t ((θ^[k]) i)) ∧
        (∀ (s : ι → ℂˣ) (i : ι), ∏ k ∈ Finset.range r, (s ((θ^[k]) i) * (s (θ ((θ^[k]) i)))⁻¹) = 1)) ∧
      (MulAction.IsPretransitive (Subgroup.zpowers θ) ι → ∀ t : ι → ℂˣ,
        (∀ i : ι, ∏ k ∈ Finset.range (Fintype.card ι), t ((θ^[k]) i) = 1) ↔ ∃ s : ι → ℂˣ, ∀ i : ι, t i = s i * (s (θ i))⁻¹) ∧
      ∀ [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ) ι)],
        Function.Surjective (fun (t : ι → ℂˣ) (O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι)) =>
          ∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), t j) ∧
        ∀ t₁ t₂ : ι → ℂˣ,
          ((fun O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) => ∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), t₁ j) =
            (fun O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) => ∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), t₂ j)) ↔
            ∃ s : ι → ℂˣ, ∀ i : ι, t₁ i = s i * t₂ i * (s (θ i))⁻¹ :=
  TwistedLGroup.twisted_lgroup_semidirect_norm_and_steinberg_orbit_proof

theorem quasisplit_outer_twisted_ramanujan_from_split_base_change :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (_v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
      (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (θ : Equiv.Perm ι)
      (k : ℤ) (d_v : ℕ) [DecidableRel (MulAction.orbitRel (Subgroup.zpowers (θ ^ k)) ι)],
      M.IsFiniteCartan → (∀ i j, M (θ i) (θ j) = M i j) → 0 < d_v → ((θ ^ k)^[d_v]) = id →
      ∀ c_v : ι → ℂˣ, (∀ i : ι, ‖((∏ m ∈ Finset.range d_v, c_v (((θ ^ k)^[m]) i) : ℂˣ) : ℂ)‖ = 1) →
        (∀ (O : Quotient (MulAction.orbitRel (Subgroup.zpowers (θ ^ k)) ι)) (s : ι → ℂˣ),
          (∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), (s j * c_v j * (s ((θ ^ k) j))⁻¹)) =
            (∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), c_v j) ∧
          ‖((∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), c_v j : ℂˣ) : ℂ)‖ = 1) ∧
        ∃ (c'_v s : ι → ℂˣ), (∀ i : ι, c'_v i = s i * c_v i * (s ((θ ^ k) i))⁻¹) ∧
          (∀ i : ι, c'_v ((θ ^ k) i) = c'_v i) ∧ (∀ i : ι, ‖(c'_v i : ℂ)‖ = 1) :=
  TwistedLGroup.quasisplit_outer_twisted_ramanujan_from_split_base_change_proof

theorem triality_d4_nonabelian_s3_witness :
    Irreducible (Polynomial.X ^ 3 - Polynomial.C 2 : Polynomial ℚ) ∧
    NumberField (Polynomial.SplittingField (Polynomial.X ^ 3 - Polynomial.C 2 : Polynomial ℚ)) ∧
    IsGalois ℚ (Polynomial.SplittingField (Polynomial.X ^ 3 - Polynomial.C 2 : Polynomial ℚ)) ∧
    Nonempty (((Polynomial.SplittingField (Polynomial.X ^ 3 - Polynomial.C 2 : Polynomial ℚ)) ≃ₐ[ℚ]
      (Polynomial.SplittingField (Polynomial.X ^ 3 - Polynomial.C 2 : Polynomial ℚ))) ≃* Equiv.Perm (Fin 3)) ∧
    Nat.card {θ : Equiv.Perm (Fin 4) // ∀ i j, CartanMatrix.D 4 (θ i) (θ j) = CartanMatrix.D 4 i j} = 6 ∧
    (Nat.Prime 31 ∧ (Polynomial.X ^ 3 - 2 : Polynomial (ZMod 31)) = (Polynomial.X - 4) * (Polynomial.X - 7) * (Polynomial.X - 20) ∧
      (4 : ZMod 31) ≠ 7 ∧ (4 : ZMod 31) ≠ 20 ∧ (7 : ZMod 31) ≠ 20) ∧
    (Nat.Prime 5 ∧ (Polynomial.X ^ 3 - 2 : Polynomial (ZMod 5)) = (Polynomial.X - 3) * (Polynomial.X ^ 2 + 3 * Polynomial.X + 4) ∧
      Irreducible (Polynomial.X ^ 2 + 3 * Polynomial.X + 4 : Polynomial (ZMod 5))) ∧
    (Nat.Prime 7 ∧ Irreducible (Polynomial.X ^ 3 - 2 : Polynomial (ZMod 7))) ∧
    ∃ (θ₁ θ₂ θ₃ : Equiv.Perm (Fin 4)), orderOf θ₁ = 1 ∧ orderOf θ₂ = 2 ∧ orderOf θ₃ = 3 ∧
      (∀ i j, CartanMatrix.D 4 (θ₁ i) (θ₁ j) = CartanMatrix.D 4 i j) ∧
      (∀ i j, CartanMatrix.D 4 (θ₂ i) (θ₂ j) = CartanMatrix.D 4 i j) ∧
      (∀ i j, CartanMatrix.D 4 (θ₃ i) (θ₃ j) = CartanMatrix.D 4 i j) ∧
      ∀ (p : ℕ), p.Prime → ∀ (s : ℂ),
        (1 - (p : ℂ) ^ (-s) • Matrix.of (fun i j : Fin 4 => if θ₁ j = i then (1 : ℂ) else 0)).det = (1 - (p : ℂ) ^ (-s)) ^ 4 ∧
        (1 - (p : ℂ) ^ (-s) • Matrix.of (fun i j : Fin 4 => if θ₂ j = i then (1 : ℂ) else 0)).det = (1 - (p : ℂ) ^ (-s)) ^ 2 * (1 - (p : ℂ) ^ (-2 * s)) ∧
        (1 - (p : ℂ) ^ (-s) • Matrix.of (fun i j : Fin 4 => if θ₃ j = i then (1 : ℂ) else 0)).det = (1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-3 * s)) :=
  TrialityWitness.triality_d4_nonabelian_s3_witness_proof

end StockLanglands

end
