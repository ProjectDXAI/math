module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import StockUnwrapping.AugmentationDet

public section

open scoped Matrix ComplexConjugate InnerProductSpace

namespace StockLanglands.ArtinBridge

theorem augTrans_inner {G : Type*} [Group G] [Fintype G] (σ : G) (x y : augSubmodule G) :
    ⟪augTrans σ x, augTrans σ y⟫_ℂ = ⟪x, y⟫_ℂ := by
  change (leftTrans σ y.1).ofLp ⬝ᵥ star (leftTrans σ x.1).ofLp = y.1.ofLp ⬝ᵥ star x.1.ofLp
  exact Equiv.sum_comp (Equiv.mulLeft σ⁻¹) (fun g => y.1.ofLp g * star (x.1.ofLp g))

theorem augSub_inner_smul_right {G : Type*} [Fintype G] (x y : augSubmodule G) (c : ℂ) :
    ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
  change (c • y.1).ofLp ⬝ᵥ star x.1.ofLp = c * (y.1.ofLp ⬝ᵥ star x.1.ofLp)
  simp [dotProduct, Finset.mul_sum, mul_assoc]

noncomputable def augMatrix {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (b_aug : OrthonormalBasis (Fin m) ℂ (augSubmodule G)) (σ : G) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => ⟪b_aug i, augTrans σ (b_aug j)⟫_ℂ

theorem augMatrix_eq_toMatrix {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (b_aug : OrthonormalBasis (Fin m) ℂ (augSubmodule G)) (σ : G) :
    augMatrix b_aug σ =
      LinearMap.toMatrix b_aug.toBasis b_aug.toBasis (augTrans σ).toLinearEquiv.toLinearMap := by
  ext i j
  simp [augMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

theorem augMatrix_conjTranspose_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (b_aug : OrthonormalBasis (Fin m) ℂ (augSubmodule G)) (σ : G) :
    (augMatrix b_aug σ).conjTranspose * augMatrix b_aug σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, augMatrix, Matrix.of_apply,
    RCLike.star_def, inner_conj_symm, b_aug.sum_inner_mul_inner,
    augTrans_inner, b_aug.inner_eq_ite, Matrix.one_apply]

theorem augMatrix_one {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (b_aug : OrthonormalBasis (Fin m) ℂ (augSubmodule G)) :
    augMatrix b_aug 1 = 1 := by
  have h1 : ∀ x : augSubmodule G, augTrans (1 : G) x = x := fun x => by
    ext g; simp [augTrans, leftTrans]
  ext i j; simp [augMatrix, h1, b_aug.inner_eq_ite, Matrix.one_apply]

theorem augMatrix_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (b_aug : OrthonormalBasis (Fin m) ℂ (augSubmodule G)) (σ τ : G) :
    augMatrix b_aug (σ * τ) = augMatrix b_aug σ * augMatrix b_aug τ := by
  have hmul : ∀ x : augSubmodule G, augTrans (σ * τ) x = augTrans σ (augTrans τ x) := fun x => by
    ext g; simp [augTrans, leftTrans, mul_assoc]
  ext i j
  simp only [augMatrix, Matrix.mul_apply, Matrix.of_apply, hmul]
  have hadj : ∀ k : Fin m, ⟪b_aug i, augTrans σ (b_aug k)⟫_ℂ =
      ⟪(augTrans σ).symm (b_aug i), b_aug k⟫_ℂ := fun k => by
    conv_lhs => rw [← (augTrans σ).apply_symm_apply (b_aug i)]
    exact augTrans_inner σ _ _
  simp_rw [hadj, b_aug.sum_inner_mul_inner]
  conv_lhs => rw [← (augTrans σ).apply_symm_apply (b_aug i)]
  exact augTrans_inner σ _ _

theorem augMatrix_conjTranspose_eq_inv {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (b_aug : OrthonormalBasis (Fin m) ℂ (augSubmodule G)) (σ : G) :
    (augMatrix b_aug σ).conjTranspose = augMatrix b_aug σ⁻¹ := by
  have hsymm : ∀ x : augSubmodule G, augTrans σ (augTrans σ⁻¹ x) = x := fun x => by
    ext g; simp [augTrans, leftTrans]
  ext i j
  simp only [Matrix.conjTranspose_apply, augMatrix, Matrix.of_apply, RCLike.star_def, inner_conj_symm]
  conv_lhs => rw [← hsymm (b_aug j)]
  exact augTrans_inner σ _ _

theorem augMatrix_mul_conjTranspose {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (b_aug : OrthonormalBasis (Fin m) ℂ (augSubmodule G)) (σ : G) :
    augMatrix b_aug σ * (augMatrix b_aug σ).conjTranspose = 1 := by
  rw [augMatrix_conjTranspose_eq_inv, ← augMatrix_mul, mul_inv_cancel, augMatrix_one]

noncomputable def augRepHom {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (b_aug : OrthonormalBasis (Fin m) ℂ (augSubmodule G)) :
    G →* Matrix.GeneralLinearGroup (Fin m) ℂ where
  toFun σ := ⟨augMatrix b_aug σ, (augMatrix b_aug σ).conjTranspose,
    augMatrix_mul_conjTranspose b_aug σ,
    augMatrix_conjTranspose_mul b_aug σ⟩
  map_one' := Units.ext (augMatrix_one b_aug)
  map_mul' σ τ := Units.ext (augMatrix_mul b_aug σ τ)

theorem augRepHom_invariants_finrank {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (b_aug : OrthonormalBasis (Fin m) ℂ (augSubmodule G)) :
    Module.finrank ℂ (⨅ σ : G, LinearMap.ker (((augRepHom b_aug σ).val - 1).mulVecLin) :
      Submodule ℂ (Fin m → ℂ)) = 0 := by
  have hdC : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr fun w hw => ?_)
  rw [Submodule.mem_iInf] at hw
  let x : augSubmodule G := ∑ j : Fin m, w j • b_aug j
  have hxi_all : ∀ i : Fin m, ⟪b_aug i, x⟫_ℂ = w i := fun i => by
    simp only [x, inner_sum, augSub_inner_smul_right, b_aug.inner_eq_ite, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hx_fix : ∀ σ : G, augTrans σ x = x := fun σ => by
    have hwσ : (augMatrix b_aug σ - 1) *ᵥ w = 0 := hw σ
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hwσ
    apply (OrthonormalBasis.repr b_aug).injective
    ext i
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, hxi_all i]
    have hσx : ⟪b_aug i, augTrans σ x⟫_ℂ = (augMatrix b_aug σ *ᵥ w) i := by
      have hmap : augTrans σ x = ∑ j : Fin m, w j • augTrans σ (b_aug j) := by
        dsimp [x]; rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
      rw [hmap, inner_sum]
      simp only [augSub_inner_smul_right, Matrix.mulVec, dotProduct, augMatrix,
        Matrix.of_apply, mul_comm]
    rw [hσx, hwσ]
  have hconst : ∀ g : G, x.1.ofLp g = x.1.ofLp 1 := fun g => by
    have hg := congrArg (fun y : augSubmodule G => y.1.ofLp g) (hx_fix g)
    simpa [augTrans, leftTrans] using hg.symm
  have hsum0 : sumLM G x.1 = 0 := x.2
  simp only [sumLM, LinearMap.coe_mk, AddHom.coe_mk, hconst, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum0
  have hx1 : x.1.ofLp 1 = 0 := (mul_eq_zero.mp hsum0).resolve_left hdC
  have hx0 : x = 0 := by ext g; simp [hconst g, hx1]
  ext i
  rw [← hxi_all i, hx0, inner_zero_right]; rfl

theorem finite_group_augmentation_rep {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (d : ℕ) (hd : Fintype.card G = d) :
    ∃ ρ_aug : G →* Matrix.GeneralLinearGroup (Fin (d - 1)) ℂ,
      (∀ σ : G, (ρ_aug σ).val.conjTranspose * (ρ_aug σ).val = 1) ∧
      Module.finrank ℂ (⨅ σ : G, LinearMap.ker ((ρ_aug σ).val - 1).mulVecLin :
        Submodule ℂ (Fin (d - 1) → ℂ)) = 0 ∧
      ∀ (σ : G) (u : ℂ), (1 - u) * (1 - u • (ρ_aug σ).val).det =
        (1 - u ^ orderOf σ) ^ (Fintype.card G / orderOf σ) := by
  have hd_pos : 0 < Fintype.card G := Fintype.card_pos
  have hfin : Module.finrank ℂ (augSubmodule G) = d - 1 := by rw [finrank_augSubmodule, hd]
  let b_aug : OrthonormalBasis (Fin (d - 1)) ℂ (augSubmodule G) :=
    (stdOrthonormalBasis ℂ (augSubmodule G)).reindex (Fintype.equivOfCardEq (by simp [hfin]))
  refine ⟨augRepHom b_aug, augMatrix_conjTranspose_mul b_aug,
    augRepHom_invariants_finrank b_aug, fun σ u => ?_⟩
  change (1 - u) * (1 - u • augMatrix b_aug σ).det = _
  rw [augMatrix_eq_toMatrix]
  exact augTrans_det_factorization (d - 1) (by omega) b_aug σ u

end StockLanglands.ArtinBridge

end
