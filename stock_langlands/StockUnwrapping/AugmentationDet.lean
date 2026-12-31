module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import StockUnwrapping.ArtinCycleDet

public section

open scoped Matrix ComplexConjugate InnerProductSpace

namespace StockLanglands.ArtinBridge

@[expose] noncomputable def sumLM (G : Type*) [Fintype G] : EuclideanSpace ℂ G →ₗ[ℂ] ℂ where
  toFun v := ∑ g : G, v.ofLp g
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

@[expose] noncomputable def leftTrans {G : Type*} [Group G] [Fintype G] (σ : G) :
    EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G where
  toFun v := WithLp.toLp 2 (fun g => v.ofLp (σ⁻¹ * g))
  invFun v := WithLp.toLp 2 (fun g => v.ofLp (σ * g))
  left_inv v := by ext g; simp
  right_inv v := by ext g; simp
  map_add' _ _ := by ext g; simp
  map_smul' _ _ := by ext g; simp
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft σ⁻¹) (fun g => ‖v.ofLp g‖ ^ 2)

theorem sumLM_leftTrans {G : Type*} [Group G] [Fintype G] (σ : G) (v : EuclideanSpace ℂ G) :
    sumLM G (leftTrans σ v) = sumLM G v :=
  Equiv.sum_comp (Equiv.mulLeft σ⁻¹) (fun g => v.ofLp g)

@[expose] noncomputable def augSubmodule (G : Type*) [Fintype G] :
    Submodule ℂ (EuclideanSpace ℂ G) :=
  LinearMap.ker (sumLM G)

theorem finrank_augSubmodule {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    Module.finrank ℂ (augSubmodule G) = Fintype.card G - 1 := by
  have hsurj : Function.Surjective (sumLM G) := fun c =>
    ⟨WithLp.toLp 2 (fun g => if g = 1 then c else 0), by simp [sumLM]⟩
  have hrange : LinearMap.range (sumLM G) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker (sumLM G)
  rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace] at hrk
  change Module.finrank ℂ (LinearMap.ker (sumLM G)) = Fintype.card G - 1
  omega

@[expose] noncomputable def augTrans {G : Type*} [Group G] [Fintype G] (σ : G) :
    augSubmodule G ≃ₗᵢ[ℂ] augSubmodule G where
  toFun x := ⟨leftTrans σ x.1, by
    change sumLM G (leftTrans σ x.1) = 0; rw [sumLM_leftTrans]; exact x.2⟩
  invFun x := ⟨leftTrans σ⁻¹ x.1, by
    change sumLM G (leftTrans σ⁻¹ x.1) = 0; rw [sumLM_leftTrans]; exact x.2⟩
  left_inv x := by ext g; simp [leftTrans]
  right_inv x := by ext g; simp [leftTrans]
  map_add' _ _ := by ext g; rfl
  map_smul' _ _ := by ext g; rfl
  norm_map' x := (leftTrans σ).norm_map' x.1

theorem augTrans_det_factorization {G : Type*} [Group G] [Fintype G] [DecidableEq G] (m : ℕ)
    (hm : 1 + m = Fintype.card G)
    (b_aug : OrthonormalBasis (Fin m) ℂ (augSubmodule G)) (σ : G) (u : ℂ) :
    (1 - u) *
      (1 - u • LinearMap.toMatrix b_aug.toBasis b_aug.toBasis
        (augTrans σ).toLinearEquiv.toLinearMap).det =
      (1 - u ^ orderOf σ) ^ (Fintype.card G / orderOf σ) := by
  have hdC : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let M_σ : Matrix (Fin m) (Fin m) ℂ :=
    LinearMap.toMatrix b_aug.toBasis b_aug.toBasis (augTrans σ).toLinearEquiv.toLinearMap
  let U : Matrix G (Unit ⊕ Fin m) ℂ := Matrix.of fun g idx =>
    Sum.elim (fun _ => (1 : ℂ)) (fun j => (b_aug j).1.ofLp g) idx
  let V : Matrix (Unit ⊕ Fin m) G ℂ := Matrix.of fun idx g =>
    Sum.elim (fun _ => 1 / (Fintype.card G : ℂ)) (fun i => star ((b_aug i).1.ofLp g)) idx
  have hVU : V * U = 1 := by
    ext idx₁ idx₂
    rcases idx₁ with ⟨⟩ | i <;> rcases idx₂ with ⟨⟩ | j
    · simp [Matrix.mul_apply, V, U, div_eq_inv_mul, hdC]
    · have hj0 : ∑ g : G, (b_aug j).1.ofLp g = 0 := (b_aug j).2
      simp only [Matrix.mul_apply, V, U, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        ← Finset.mul_sum, hj0, mul_zero, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
    · have hi0 : ∑ g : G, (b_aug i).1.ofLp g = 0 := (b_aug i).2
      have hstar0 : ∑ g : G, star ((b_aug i).1.ofLp g) = 0 := by
        rw [← star_sum, hi0, star_zero]
      simp only [Matrix.mul_apply, V, U, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl,
        mul_one, hstar0, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
    · have hinn : ∑ g : G, star ((b_aug i).1.ofLp g) * (b_aug j).1.ofLp g =
          ⟪b_aug i, b_aug j⟫_ℂ := by
        change _ = (b_aug j).1.ofLp ⬝ᵥ star (b_aug i).1.ofLp
        dsimp [dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun g _ => mul_comm _ _
      simp only [Matrix.mul_apply, V, U, Matrix.of_apply, Sum.elim_inr, hinn,
        b_aug.inner_eq_ite, Matrix.one_apply, Sum.inr.injEq]
  let P_σ : Matrix G G ℂ := Matrix.of fun g h => if σ * h = g then 1 else 0
  let B_op : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ :=
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit => 1 - u) 0 0 (1 - u • M_σ)
  have hPU : (1 - u • P_σ : Matrix G G ℂ) * U = U * B_op := by
    ext g idx
    rcases idx with ⟨⟩ | j
    · have hP1 : ∑ h : G, (if σ * h = g then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single (σ⁻¹ * g)]
        · simp
        · intro h _ hne
          have hfalse : σ * h ≠ g := fun e => hne (by rw [← e, inv_mul_cancel_left])
          simp [hfalse]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, P_σ, U, B_op, Matrix.of_apply, Sum.elim_inl, mul_one,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hP1, Fintype.sum_sum_type, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [Finset.sum_eq_single g] <;> simp (config := { contextual := true }) [eq_comm]
    · have hPj : ∑ h : G, (if σ * h = g then (1 : ℂ) else 0) * (b_aug j).1.ofLp h =
          (b_aug j).1.ofLp (σ⁻¹ * g) := by
        rw [Finset.sum_eq_single (σ⁻¹ * g)]
        · simp
        · intro h _ hne
          have hfalse : σ * h ≠ g := fun e => hne (by rw [← e, inv_mul_cancel_left])
          simp [hfalse]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hexp : augTrans σ (b_aug j) = ∑ k : Fin m, M_σ k j • b_aug k := by
        simpa [M_σ, LinearMap.toMatrix_apply] using
          (b_aug.toBasis.sum_repr (augTrans σ (b_aug j))).symm
      have hexp_g : (b_aug j).1.ofLp (σ⁻¹ * g) = ∑ k : Fin m, (b_aug k).1.ofLp g * M_σ k j := by
        have hg := congrArg (fun y : augSubmodule G => y.1.ofLp g) hexp
        simp only [augTrans, leftTrans, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Submodule.coe_sum,
          Submodule.coe_smul_of_tower, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul] at hg
        exact hg.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
      have hLHS : ((1 - u • P_σ : Matrix G G ℂ) * U) g (Sum.inr j) =
          (b_aug j).1.ofLp g - u * (b_aug j).1.ofLp (σ⁻¹ * g) := by
        simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
          smul_eq_mul, P_σ, U, Matrix.of_apply, Sum.elim_inr, sub_mul, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single g]
          · simp
          · intro h _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← hPj, Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ => mul_assoc _ _ _
      rw [hLHS, hexp_g, Finset.mul_sum]
      simp only [Matrix.mul_apply, U, B_op, Matrix.of_apply, Fintype.sum_sum_type,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        mul_zero, zero_add, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact Finset.sum_congr rfl fun k _ => by ring
  let e : (Unit ⊕ Fin m) ≃ G := Fintype.equivOfCardEq (by simp [hm])
  let U' : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ := U.submatrix e id
  let V' : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ := V.submatrix id e
  let Q' : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ := (1 - u • P_σ).submatrix e e
  have hV'U' : V' * U' = 1 := by
    have hm1 := Matrix.submatrix_mul V U id e id (Equiv.bijective e)
    dsimp [V', U']; rw [← hm1, hVU]; rfl
  have hQ'U' : Q' * U' = U' * B_op := by
    have hm2 := Matrix.submatrix_mul (1 - u • P_σ) U e e id (Equiv.bijective e)
    dsimp [Q', U']; rw [← hm2, hPU]; rfl
  have hsim : V' * Q' * U' = B_op := by
    rw [mul_assoc, hQ'U', ← mul_assoc, hV'U', one_mul]
  have hdet_B : B_op.det = Q'.det := by
    have hd1 := congrArg Matrix.det hsim
    rw [Matrix.det_mul, Matrix.det_mul] at hd1
    have hdVU : V'.det * U'.det = 1 := by rw [← Matrix.det_mul, hV'U', Matrix.det_one]
    rw [← hd1, mul_right_comm, hdVU, one_mul]
  have hdet_Q' : Q'.det = (1 - u • P_σ).det := Matrix.det_reindex_self e.symm (1 - u • P_σ)
  have hdet_block : B_op.det = (1 - u) * (1 - u • M_σ).det := by
    dsimp [B_op]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]
    rfl
  rw [← hdet_block, hdet_B, hdet_Q']
  exact perm_leftMul_det σ u

end StockLanglands.ArtinBridge

end
