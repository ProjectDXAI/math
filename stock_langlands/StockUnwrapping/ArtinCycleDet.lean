module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

public section

open scoped Matrix

namespace StockLanglands.ArtinBridge

theorem cyclic_shift_det (m : ℕ) (hm : 0 < m) (u : ℂ) :
    (1 - u • Matrix.of (fun i j : Fin m =>
      if (j.val + 1) % m = i.val then (1 : ℂ) else 0)).det = 1 - u ^ m := by
  let C : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j => if (j.val + 1) % m = i.val then 1 else 0
  let B : Matrix (Fin m) (Fin m) ℂ := 1 - u • C
  let L : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j => if j.val ≤ i.val then u ^ (i.val - j.val) else 0
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hgt : i.val < j.val := hij
    change (if j.val ≤ i.val then u ^ (i.val - j.val) else 0) = 0
    exact ite_eq_right_iff.mpr fun hle => absurd hle (Nat.not_le_of_gt hgt)
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_eq_one fun i _ => by simp [L]
  have hBL_entry : ∀ i j : Fin m, (B * L) i j =
      if i.val = 0 then
        if j.val = 0 then 1 - u ^ m else -(u ^ (m - j.val))
      else if i = j then 1 else 0 := by
    intro i j
    have hC : (C * L) i j = L ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩ j := by
      simp only [Matrix.mul_apply, C, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩]
      · have hmod : ((i.val + m - 1) % m + 1) % m = i.val := by
          rw [Nat.mod_add_mod]
          have : i.val + m - 1 + 1 = i.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        simp [hmod]
      · intro k _ hk
        refine ite_eq_right_iff.mpr fun heq => absurd ?_ hk
        ext
        dsimp
        have hklt := k.isLt
        have hilt := i.isLt
        by_cases hkm : k.val + 1 < m
        · rw [Nat.mod_eq_of_lt hkm] at heq
          rw [← heq, show k.val + 1 + m - 1 = k.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
        · have hk1 : k.val + 1 = m := by omega
          rw [hk1, Nat.mod_self] at heq
          rw [← heq, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : (B * L) i j = L i j - u * L ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩ j := by
      change ((1 - u • C) * L) i j = _
      rw [sub_mul, one_mul, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, hC, smul_eq_mul]
    rw [hB]
    by_cases hi : i.val = 0
    · have hpred0 : (0 + m - 1) % m = m - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hjle : j.val ≤ m - 1 := by omega
      by_cases hj : j.val = 0
      · simp only [L, Matrix.of_apply, hi, hj, hpred0, le_refl, Nat.zero_le, ↓reduceIte,
          Nat.sub_zero, pow_zero]
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      · have hjpos : ¬ j.val ≤ 0 := by omega
        simp only [L, Matrix.of_apply, hi, hj, hpred0, hjpos, hjle, ↓reduceIte, zero_sub, neg_inj]
        rw [← pow_succ', show m - 1 - j.val + 1 = m - j.val by omega]
    · have hpred : (i.val + m - 1) % m = i.val - 1 := by
        have : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hi, ↓reduceIte, L, Matrix.of_apply, hpred]
      by_cases hij_eq : i = j
      · subst hij_eq
        have hnot : ¬ i.val ≤ i.val - 1 := by omega
        simp [hnot]
      · have hne : i.val ≠ j.val := fun h => hij_eq (Fin.ext h)
        by_cases hle : j.val ≤ i.val
        · have hle2 : j.val ≤ i.val - 1 := by omega
          simp only [hij_eq, ↓reduceIte, hle, hle2]
          rw [← pow_succ', show i.val - 1 - j.val + 1 = i.val - j.val by omega, sub_self]
        · have hle2 : ¬ j.val ≤ i.val - 1 := by omega
          simp [hij_eq, hle, hle2]
  have hBL_tri : (B * L).BlockTriangular id := by
    intro i j hij
    have hi0 : i.val ≠ 0 := by
      have : j.val < i.val := hij
      omega
    have hne : i ≠ j := ne_of_gt hij
    rw [hBL_entry]
    simp [hi0, hne]
  have hBL_det : (B * L).det = 1 - u ^ m := by
    rw [Matrix.det_of_isUpperTriangular hBL_tri]
    rw [Finset.prod_eq_single ⟨0, hm⟩]
    · simp [hBL_entry]
    · intro i _ hi0
      have hval : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      simp [hBL_entry, hval]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc B.det = B.det * L.det := by rw [hL_det, mul_one]
    _ = (B * L).det := (Matrix.det_mul B L).symm
    _ = 1 - u ^ m := hBL_det

theorem perm_leftMul_det {G : Type*} [Group G] [Fintype G] [DecidableEq G] (σ : G) (u : ℂ) :
    (1 - u • Matrix.of (fun g h : G => if σ * h = g then (1 : ℂ) else 0)).det =
      (1 - u ^ orderOf σ) ^ (Fintype.card G / orderOf σ) := by
  classical
  let m := orderOf σ
  have hm : 0 < m := orderOf_pos σ
  let H := Subgroup.zpowers σ
  let Q := Quotient (MulAction.orbitRel H G)
  have hfree : ∀ (O : Q) (k₁ k₂ : Fin m),
      σ ^ k₁.val * O.out = σ ^ k₂.val * O.out → k₁ = k₂ := by
    intro O k₁ k₂ heq
    have hmod := pow_inj_mod.mp (mul_right_cancel heq)
    change k₁.val % m = k₂.val % m at hmod
    rw [Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hmod
    exact Fin.ext hmod
  let φ : Q × Fin m → G := fun ⟨O, k⟩ => σ ^ k.val * O.out
  have hφ_inj : Function.Injective φ := by
    rintro ⟨O₁, k₁⟩ ⟨O₂, k₂⟩ heq
    dsimp [φ] at heq
    have hO : O₁ = O₂ := by
      rw [← Quotient.out_eq O₁, ← Quotient.out_eq O₂]
      apply Quotient.sound
      change O₁.out ∈ MulAction.orbit H O₂.out
      refine ⟨⟨(σ ^ k₁.val)⁻¹ * σ ^ k₂.val,
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) k₁.val))
          (Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) k₂.val)⟩, ?_⟩
      change ((σ ^ k₁.val)⁻¹ * σ ^ k₂.val) * O₂.out = O₁.out
      rw [mul_assoc, ← heq, inv_mul_cancel_left]
    subst hO
    exact Prod.ext rfl (hfree O₁ k₁ k₂ heq)
  have hφ_surj : Function.Surjective φ := by
    intro g
    let O : Q := Quotient.mk _ g
    have hg : g ∈ MulAction.orbit H O.out := Quotient.exact (Quotient.out_eq O).symm
    rcases hg with ⟨⟨h, hh⟩, hgh⟩
    rcases Subgroup.mem_zpowers_iff.mp hh with ⟨z, rfl⟩
    let r : ℕ := (z % (m : ℤ)).toNat
    have hmZ : (0 : ℤ) < m := Nat.cast_pos.mpr hm
    have hr_lt : r < m := by
      have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hmZ.ne'
      have h2 : z % (m : ℤ) < m := Int.emod_lt_of_pos z hmZ
      omega
    refine ⟨(O, ⟨r, hr_lt⟩), ?_⟩
    rw [← hgh]
    change σ ^ r * O.out = σ ^ z * O.out
    congr 1
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hmZ.ne')]
    exact zpow_mod_orderOf σ z
  let e : Q × Fin m ≃ G := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hcard : Fintype.card Q = Fintype.card G / m := by
    have hc := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin] at hc
    rw [← hc, Nat.mul_div_cancel _ hm]
  let P : Matrix G G ℂ := Matrix.of fun g h => if σ * h = g then 1 else 0
  let C : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j => if (j.val + 1) % m = i.val then 1 else 0
  have hstep : ∀ (O : Q) (j : Fin m),
      σ * e (O, j) = e (O, ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩) := by
    intro O j
    change σ * (σ ^ j.val * O.out) = σ ^ ((j.val + 1) % m) * O.out
    rw [← mul_assoc, ← pow_succ', ← pow_mod_orderOf]
  have hre : (1 - u • P).reindex e.symm e.symm =
      (Matrix.blockDiagonal fun _ : Q => (1 - u • C)).reindex
        (Equiv.prodComm (Fin m) Q) (Equiv.prodComm (Fin m) Q) := by
    ext ⟨O₁, i⟩ ⟨O₂, j⟩
    change (1 - u • P) (e (O₁, i)) (e (O₂, j)) =
      (Matrix.blockDiagonal fun _ : Q => (1 - u • C)) (i, O₁) (j, O₂)
    by_cases hO : O₁ = O₂
    · subst hO
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, P, C, Matrix.of_apply,
        smul_eq_mul, Matrix.blockDiagonal_apply, ↓reduceIte, hstep, e.injective.eq_iff,
        Prod.mk.injEq, true_and, Fin.ext_iff]
    · have hne : σ * e (O₂, j) ≠ e (O₁, i) := by
        rw [hstep, ne_eq, e.injective.eq_iff, Prod.mk.injEq]
        exact fun h => hO h.1.symm
      have hene : e (O₁, i) ≠ e (O₂, j) := fun h => hO (congrArg Prod.fst (e.injective h))
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, P, Matrix.of_apply,
        smul_eq_mul, Matrix.blockDiagonal_apply, hne, hene, hO, ↓reduceIte, mul_zero,
        sub_zero]
  calc (1 - u • P).det
      = ((1 - u • P).reindex e.symm e.symm).det := (Matrix.det_reindex_self _ _).symm
    _ = (Matrix.blockDiagonal fun _ : Q => (1 - u • C)).det := by
        rw [hre, Matrix.det_reindex_self]
    _ = ∏ _ : Q, (1 - u • C).det := Matrix.det_blockDiagonal _
    _ = (1 - u ^ m) ^ Fintype.card Q := by
        rw [Finset.prod_const, Finset.card_univ, cyclic_shift_det m hm u]
    _ = (1 - u ^ m) ^ (Fintype.card G / m) := by rw [hcard]

end StockLanglands.ArtinBridge

end
