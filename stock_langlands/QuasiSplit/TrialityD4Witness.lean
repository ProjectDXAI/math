module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

public section

open scoped Matrix Polynomial

namespace StockLanglands.TrialityWitness

theorem irreducible_of_natDegree_two_or_three {F : Type*} [Field F] {p : F[X]}
    (hd : p.natDegree = 2 ∨ p.natDegree = 3) (hroot : ∀ x : F, p.eval x ≠ 0) :
    Irreducible p := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hd
  have hnu : ¬ IsUnit p := fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnu, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h => hp0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hp0 (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = p.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  have hdeg1_false : ∀ q : F[X], q ∣ p → q.natDegree ≠ 1 := by
    intro q hqp hq1
    have hq_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hq1.le
    have hc1 : q.coeff 1 ≠ 0 := by
      rw [← hq1]; exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hq1)
    let x : F := -q.coeff 0 / q.coeff 1
    have hqx : q.eval x = 0 := by conv_lhs => rw [hq_eq]; simp [x, mul_div_cancel₀ _ hc1]
    rcases hqp with ⟨r, hr⟩
    exact hroot x (by rw [hr, Polynomial.eval_mul, hqx, zero_mul])
  have ha1 : a.natDegree ≠ 1 := hdeg1_false a ⟨b, hab⟩
  have hb1 : b.natDegree ≠ 1 := hdeg1_false b ⟨a, by rw [hab, mul_comm]⟩
  rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with ha_zero | hb_zero
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero ha_zero]
    have hc0 : a.coeff 0 ≠ 0 := fun h => ha0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_zero, h, map_zero])
    exact (IsUnit.mk0 _ hc0).map Polynomial.C
  · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hb_zero]
    have hc0 : b.coeff 0 ≠ 0 := fun h => hb0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb_zero, h, map_zero])
    exact (IsUnit.mk0 _ hc0).map Polynomial.C

theorem mod7_X3_sub_2_irreducible :
    Irreducible (Polynomial.X ^ 3 - 2 : Polynomial (ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine irreducible_of_natDegree_two_or_three
    (Or.inr (by compute_degree!)) fun x => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  fin_cases x <;> decide +revert

theorem mod5_quad_irreducible :
    Irreducible (Polynomial.X ^ 2 + 3 * Polynomial.X + 4 : Polynomial (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine irreducible_of_natDegree_two_or_three
    (Or.inl (by compute_degree!)) fun x => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  fin_cases x <;> decide +revert

theorem mod2_quad_irreducible :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine irreducible_of_natDegree_two_or_three
    (Or.inl (by compute_degree!)) fun x => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  fin_cases x <;> decide +revert

theorem rat_X3_sub_2_irreducible :
    Irreducible (Polynomial.X ^ 3 - Polynomial.C 2 : Polynomial ℚ) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let pZ : ℤ[X] := Polynomial.X ^ 3 - Polynomial.C 2
  have hmon : pZ.Monic := Polynomial.monic_X_pow_sub_C 2 (by decide)
  have hmapQ : pZ.map (algebraMap ℤ ℚ) = (Polynomial.X ^ 3 - Polynomial.C 2 : ℚ[X]) := by
    simp [pZ, Polynomial.C_ofNat]
  rw [← hmapQ, ← hmon.irreducible_iff_irreducible_map_fraction_map]
  refine Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) pZ hmon ?_
  have hmap7 : pZ.map (Int.castRingHom (ZMod 7)) = (Polynomial.X ^ 3 - 2 : (ZMod 7)[X]) := by
    simp [pZ]
  rw [hmap7]; exact mod7_X3_sub_2_irreducible

theorem rat_X2_add_X_add_1_irreducible :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let qZ : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hmon : qZ.Monic := by dsimp [qZ]; monicity!
  have hmapQ : qZ.map (algebraMap ℤ ℚ) = (Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X]) := by
    simp [qZ]
  rw [← hmapQ, ← hmon.irreducible_iff_irreducible_map_fraction_map]
  refine Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) qZ hmon ?_
  have hmap2 : qZ.map (Int.castRingHom (ZMod 2)) =
      (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) := by simp [qZ]
  rw [hmap2]; exact mod2_quad_irreducible

theorem gal_X3_sub_2_equiv_s3 :
    let P : ℚ[X] := Polynomial.X ^ 3 - Polynomial.C 2
    NumberField P.SplittingField ∧ IsGalois ℚ P.SplittingField ∧
      Nonempty ((P.SplittingField ≃ₐ[ℚ] P.SplittingField) ≃* Equiv.Perm (Fin 3)) := by
  intro P
  have hirr : Irreducible P := rat_X3_sub_2_irreducible
  have hsep : P.Separable := hirr.separable
  refine ⟨NumberField.of_module_finite ℚ P.SplittingField,
    IsGalois.of_separable_splitting_field hsep, ?_⟩
  classical
  have hdeg : P.natDegree = 3 := by dsimp [P]; compute_degree!
  have hsplits : (P.map (algebraMap ℚ P.SplittingField)).Splits :=
    Polynomial.SplittingField.splits P
  have : Fact ((P.map (algebraMap ℚ P.SplittingField)).Splits) := ⟨hsplits⟩
  have hroots : Fintype.card (P.rootSet P.SplittingField) = 3 := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hsplits, hdeg]
  have hdvd3 : 3 ∣ Fintype.card P.Gal := by
    rw [← Nat.card_eq_fintype_card, ← hdeg]
    exact Polynomial.Gal.prime_degree_dvd_card hirr (by rw [hdeg]; decide)
  let er : Fin 3 ≃ P.rootSet P.SplittingField := (Fintype.equivOfCardEq (by simp [hroots])).symm
  let a0 : P.SplittingField := (er 0).1
  let a1 : P.SplittingField := (er 1).1
  have ha01 : a0 ≠ a1 := fun h => absurd (er.injective (Subtype.ext h)) (by decide)
  have hroot_cub : ∀ r : P.rootSet P.SplittingField, (r.1 : P.SplittingField) ^ 3 = 2 := fun r => by
    have hr := (Polynomial.mem_rootSet.mp r.2).2
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at hr
    exact sub_eq_zero.mp hr
  let ω : P.SplittingField := a0 / a1
  have hω1 : ω - 1 ≠ 0 := sub_ne_zero.mpr (div_ne_one_of_ne ha01)
  have hω3 : ω ^ 3 - 1 = 0 := by
    dsimp [ω]; rw [div_pow, hroot_cub (er 0), hroot_cub (er 1), div_self (by norm_num), sub_self]
  have hω_quad : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left hω1
  let Q2 : ℚ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hQ2_aeval : Polynomial.aeval ω Q2 = 0 := by
    simp only [Q2, map_add, map_pow, Polynomial.aeval_X, map_one]; exact hω_quad
  have hQ2_mon : Q2.Monic := by dsimp [Q2]; monicity!
  have hmin : minpoly ℚ ω = Q2 :=
    (minpoly.eq_of_irreducible_of_monic rat_X2_add_X_add_1_irreducible hQ2_aeval hQ2_mon).symm
  have hdvd2 : 2 ∣ Fintype.card P.Gal := by
    rw [← Nat.card_eq_fintype_card, Polynomial.Gal.card_of_separable hsep]
    let Kω := IntermediateField.adjoin ℚ ({ω} : Set P.SplittingField)
    have htower := Module.finrank_mul_finrank ℚ Kω P.SplittingField
    have hfk : Module.finrank ℚ Kω = 2 := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ω), hmin]
      dsimp [Q2]; compute_degree!
    rw [hfk] at htower
    exact ⟨Module.finrank Kω P.SplittingField, htower.symm⟩
  have hdvd6 : 6 ∣ Fintype.card P.Gal :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) hdvd2 hdvd3
  let permEq : Equiv.Perm (P.rootSet P.SplittingField) ≃* Equiv.Perm (Fin 3) :=
    { toEquiv := er.symm.permCongr, map_mul' := fun _ _ => by ext x; simp }
  let φ : P.Gal →* Equiv.Perm (Fin 3) :=
    permEq.toMonoidHom.comp (Polynomial.Gal.galActionHom P P.SplittingField)
  have hφ_inj : Function.Injective φ :=
    permEq.injective.comp (Polynomial.Gal.galActionHom_injective P P.SplittingField)
  have hle6 : Fintype.card P.Gal ≤ 6 := by
    have : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    rw [← this]; exact Fintype.card_le_of_injective φ hφ_inj
  have hcard6 : Fintype.card P.Gal = 6 :=
    Nat.le_antisymm hle6 (Nat.le_of_dvd Fintype.card_pos hdvd6)
  exact ⟨MulEquiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [hcard6]; decide⟩)⟩

theorem triality_d4_nonabelian_s3_witness_proof :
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
        (1 - (p : ℂ) ^ (-s) • Matrix.of (fun i j : Fin 4 => if θ₃ j = i then (1 : ℂ) else 0)).det = (1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-3 * s)) := by
  obtain ⟨hnf, hgal, hs3⟩ := gal_X3_sub_2_equiv_s3
  refine ⟨rat_X3_sub_2_irreducible, hnf, hgal, hs3, ?_, ?_, ?_,
    ⟨by decide, mod7_X3_sub_2_irreducible⟩, ?_⟩
  · let decD4 : DecidablePred (fun θ : Equiv.Perm (Fin 4) =>
        ∀ i j, CartanMatrix.D 4 (θ i) (θ j) = CartanMatrix.D 4 i j) :=
      fun θ => @Fintype.decidableForallFintype (Fin 4)
        (fun i => ∀ j, CartanMatrix.D 4 (θ i) (θ j) = CartanMatrix.D 4 i j)
        (fun _ => @Fintype.decidableForallFintype (Fin 4) _ (fun _ => inferInstance) _) _
    let finD4 : Fintype {θ : Equiv.Perm (Fin 4) //
        ∀ i j, CartanMatrix.D 4 (θ i) (θ j) = CartanMatrix.D 4 i j} :=
      @Subtype.fintype _ _ decD4 _
    rw [@Nat.card_eq_fintype_card _ finD4]; decide
  · refine ⟨by decide, ?_, by decide, by decide, by decide⟩
    have h31 : ((31 : ℕ) : Polynomial (ZMod 31)) = 0 := by
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
    calc (Polynomial.X ^ 3 - 2 : Polynomial (ZMod 31))
        = (Polynomial.X - 4) * (Polynomial.X - 7) * (Polynomial.X - 20) +
            ((31 : ℕ) : Polynomial (ZMod 31)) * (Polynomial.X ^ 2 - 8 * Polynomial.X + 18) := by
            push_cast; ring
      _ = (Polynomial.X - 4) * (Polynomial.X - 7) * (Polynomial.X - 20) := by
            rw [h31, zero_mul, add_zero]
  · refine ⟨by decide, ?_, mod5_quad_irreducible⟩
    have h5 : ((5 : ℕ) : Polynomial (ZMod 5)) = 0 := by
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
    calc (Polynomial.X ^ 3 - 2 : Polynomial (ZMod 5))
        = (Polynomial.X - 3) * (Polynomial.X ^ 2 + 3 * Polynomial.X + 4) +
            ((5 : ℕ) : Polynomial (ZMod 5)) * (Polynomial.X + 2) := by
            push_cast; ring
      _ = (Polynomial.X - 3) * (Polynomial.X ^ 2 + 3 * Polynomial.X + 4) := by
            rw [h5, zero_mul, add_zero]
  · let θ₁ : Equiv.Perm (Fin 4) := 1
    let θ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let θ₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3
    refine ⟨θ₁, θ₂, θ₃, orderOf_one, orderOf_eq_prime (by decide) (by decide),
      orderOf_eq_prime (by decide) (by decide),
      fun i j => by fin_cases i <;> fin_cases j <;> decide,
      fun i j => by fin_cases i <;> fin_cases j <;> decide,
      fun i j => by fin_cases i <;> fin_cases j <;> decide, fun p hp s => ?_⟩
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    let u : ℂ := (p : ℂ) ^ (-s)
    have hu2 : u ^ 2 = (p : ℂ) ^ (-2 * s) := by
      dsimp [u]; rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0,
        ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    have hu3 : u ^ 3 = (p : ℂ) ^ (-3 * s) := by
      dsimp [u]; rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0,
        ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · change (1 - u • Matrix.of (fun i j : Fin 4 => if θ₁ j = i then (1 : ℂ) else 0)).det = (1 - u) ^ 4
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Matrix.det_fin_three, Fin.succAbove, θ₁]; ring
    · change (1 - u • Matrix.of (fun i j : Fin 4 => if θ₂ j = i then (1 : ℂ) else 0)).det =
        (1 - u) ^ 2 * (1 - (p : ℂ) ^ (-2 * s))
      rw [← hu2, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Matrix.det_fin_three, Fin.succAbove, θ₂, Equiv.swap_apply_def]; ring
    · change (1 - u • Matrix.of (fun i j : Fin 4 => if θ₃ j = i then (1 : ℂ) else 0)).det =
        (1 - u) * (1 - (p : ℂ) ^ (-3 * s))
      rw [← hu3, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Matrix.det_fin_three, Fin.succAbove, θ₃, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      ring

end StockLanglands.TrialityWitness

end
