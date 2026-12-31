module

public import Mathlib.LinearAlgebra.Matrix.Cartan.DynkinType
public import QuasiSplit.FoldedCartanClassical
public import QuasiSplit.FoldedCartanClassifier
public import QuasiSplit.FoldedCartanGeneral

public section

open scoped Matrix

namespace StockLanglands.FoldedCartan

theorem fold_D_swap (m : ℕ) (hm : 2 ≤ m)
    [DecidableRel (MulAction.orbitRel (Subgroup.zpowers (Equiv.swap (0 : Fin (m + 1)) 1)) (Fin (m + 1)))] :
    ∃ e : Quotient (MulAction.orbitRel (Subgroup.zpowers (Equiv.swap (0 : Fin (m + 1)) 1)) (Fin (m + 1))) ≃ Fin m,
      (Matrix.of fun O₁ O₂ =>
        (2 * ∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₂), CartanMatrix.D (m + 1) O₁.out y) /
        (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), CartanMatrix.D (m + 1) O₁.out y)) =
        (CartanMatrix.B m).submatrix e e := by
  have : (m + 1).AtLeastTwo := ⟨by omega⟩
  let z₀ : Fin (m + 1) := ⟨0, by omega⟩
  let z₁ : Fin (m + 1) := ⟨1, by omega⟩
  have hz0_val : (0 : Fin (m + 1)).val = 0 := rfl
  have hz1_val : (1 : Fin (m + 1)).val = 1 :=
    (Fin.val_one' (m + 1)).trans (Nat.mod_eq_of_lt (by omega))
  let rep : Fin m → Fin (m + 1) := fun a =>
    ⟨if a.val = m - 1 then 0 else m - a.val, by have := a.isLt; split_ifs <;> omega⟩
  let cls : Fin (m + 1) → Fin m := fun x =>
    ⟨if x.val < 2 then m - 1 else m - x.val, by have := x.isLt; split_ifs <;> omega⟩
  have hrep_top : ∀ a : Fin m, a.val = m - 1 → rep a = z₀ := fun a ha => by
    ext; dsimp [rep, z₀]; rw [ite_eq_left_iff.mpr fun h => absurd ha h]
  have hrep_bot : ∀ a : Fin m, a.val ≠ m - 1 → rep a = ⟨m - a.val, by have := a.isLt; omega⟩ :=
    fun a ha => by ext; dsimp [rep]; rw [ite_eq_right_iff.mpr fun h => absurd h ha]
  have hsum : ∀ a b : Fin m,
      ∑ y ∈ Finset.univ.filter (cls · = b), CartanMatrix.D (m + 1) (rep a) y =
        if b.val = m - 1 then
          CartanMatrix.D (m + 1) (rep a) z₀ + CartanMatrix.D (m + 1) (rep a) z₁
        else CartanMatrix.D (m + 1) (rep a) ⟨m - b.val, by omega⟩ := by
    intro a b; have := b.isLt
    by_cases hb : b.val = m - 1
    · have hfil : Finset.univ.filter (cls · = b) = {z₀, z₁} := by
        ext x; have := x.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        dsimp [cls, z₀, z₁]; split_ifs <;> omega
      rw [hfil, Finset.sum_pair (fun h => by have := congrArg Fin.val h; dsimp [z₀, z₁] at this; omega),
        ite_eq_left_iff.mpr fun h => absurd hb h]
    · let y₂ : Fin (m + 1) := ⟨m - b.val, by omega⟩
      have hfil : Finset.univ.filter (cls · = b) = {y₂} := by
        ext x; have := x.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        dsimp [cls, y₂]; split_ifs <;> omega
      rw [hfil, Finset.sum_singleton, ite_eq_right_iff.mpr fun h => absurd h hb]
  have hself : ∀ a : Fin m,
      ∑ y ∈ Finset.univ.filter (cls · = a), CartanMatrix.D (m + 1) (rep a) y = 2 := by
    intro a; have := a.isLt; rw [hsum a a]
    by_cases ha : a.val = m - 1
    · rw [ite_eq_left_iff.mpr fun h => absurd ha h, hrep_top a ha, CartanMatrix.D_diag]
      have hd01 : CartanMatrix.D (m + 1) z₀ z₁ = 0 := by
        dsimp [CartanMatrix.D, z₀, z₁]; split_ifs <;> omega
      rw [hd01]; omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h ha, hrep_bot a ha, CartanMatrix.D_diag]
  refine foldedMatrix_eq_of_classifier (CartanMatrix.D (m + 1)) (Equiv.swap (0 : Fin (m + 1)) 1)
    (CartanMatrix.B m) rep cls
    (fun i j => congrFun (congrFun (CartanMatrix.D_submatrix_swap_zero_one (m + 1)) i) j)
    (fun a => by have := a.isLt; ext; dsimp [rep, cls]; split_ifs <;> omega)
    (fun x => by
      have h1mod : 1 % (m + 1) ≤ 1 := Nat.mod_le 1 (m + 1)
      by_cases hx0 : x = 0
      · subst hx0; rw [Equiv.swap_apply_left]; ext; dsimp [cls]; split_ifs <;> omega
      · by_cases hx1 : x = 1
        · subst hx1; rw [Equiv.swap_apply_right]; ext; dsimp [cls]; split_ifs <;> omega
        · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1])
    (fun x => by
      have := x.isLt
      by_cases hx2 : x.val < 2
      · rcases (show x.val = 0 ∨ x.val = 1 by omega) with hx0 | hx1
        · left; ext; dsimp [rep, cls]; split_ifs <;> omega
        · right; left
          have hrc : rep (cls x) = 0 := by
            ext; rw [hz0_val]; dsimp [rep, cls]; split_ifs <;> omega
          rw [hrc, Equiv.swap_apply_left]; exact Fin.ext (hx1.trans hz1_val.symm)
      · left; ext; dsimp [rep, cls]; split_ifs <;> omega)
    (fun a b => ?_)
  have := a.isLt; have := b.isLt
  rw [hself a, Int.mul_ediv_cancel_left _ (by decide), hsum a b]
  by_cases hb : b.val = m - 1
  · rw [ite_eq_left_iff.mpr fun h => absurd hb h]
    by_cases ha : a.val = m - 1
    · have hab : a = b := Fin.ext (ha.trans hb.symm)
      have hd01 : CartanMatrix.D (m + 1) z₀ z₁ = 0 := by
        dsimp [CartanMatrix.D, z₀, z₁]; split_ifs <;> omega
      rw [hrep_top a ha, CartanMatrix.D_diag, hd01, hab, CartanMatrix.B_diag]; omega
    · rw [hrep_bot a ha]
      have hd0 : CartanMatrix.D (m + 1) ⟨m - a.val, by omega⟩ z₀ =
          if a.val + 1 = m - 1 then -1 else 0 := by
        dsimp [CartanMatrix.D, z₀]; simp only [Fin.ext_iff]; split_ifs <;> omega
      have hd1 : CartanMatrix.D (m + 1) ⟨m - a.val, by omega⟩ z₁ =
          if a.val + 1 = m - 1 then -1 else 0 := by
        dsimp [CartanMatrix.D, z₁]; simp only [Fin.ext_iff]; split_ifs <;> omega
      rw [hd0, hd1]; dsimp [CartanMatrix.B]; simp only [Fin.ext_iff]; split_ifs <;> omega
  · rw [ite_eq_right_iff.mpr fun h => absurd h hb]
    by_cases ha : a.val = m - 1
    · rw [hrep_top a ha]; dsimp [CartanMatrix.D, CartanMatrix.B, z₀]
      simp only [Fin.ext_iff]; split_ifs <;> omega
    · rw [hrep_bot a ha]; dsimp [CartanMatrix.D, CartanMatrix.B]
      simp only [Fin.ext_iff]; split_ifs <;> omega

theorem folded_cartan_classification_and_duality_proof :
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
              (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), CartanMatrix.D 4 O₁.out y)) = CartanMatrix.G₂.submatrix e e) := by
  refine ⟨foldedCartan_isFiniteCartan, fun m hm => ?_, ?_, ?_⟩
  · obtain ⟨hB_fin, hB_det⟩ := isFiniteCartan_B_and_det m hm
    have hC_fin : (CartanMatrix.C m).IsFiniteCartan := by
      rw [← CartanMatrix.B_transpose m]; exact hB_fin.transpose
    have hC_det : (CartanMatrix.C m).det = 2 := by
      rw [← CartanMatrix.B_transpose m, Matrix.det_transpose, hB_det]
    exact ⟨hB_fin, hC_fin, hB_det, hC_det, CartanMatrix.B_transpose m, CartanMatrix.C_transpose m,
      fold_A_odd m hm, fold_A_even m hm, fold_D_swap m hm⟩
  · let θ₆ : Equiv.Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 2 4
    refine ⟨isFiniteCartan_F4, CartanMatrix.F₄_det, ⟨Fin.revPerm, by decide⟩, θ₆,
      orderOf_eq_prime (by decide) (by decide),
      fun i j => by fin_cases i <;> fin_cases j <;> decide, ?_⟩
    exact foldedMatrix_eq_of_classifier (CartanMatrix.E 6) θ₆ CartanMatrix.F₄
      ![1, 3, 2, 0] ![3, 0, 2, 1, 2, 3]
      (fun i j => by fin_cases i <;> fin_cases j <;> decide)
      (fun a => by fin_cases a <;> decide)
      (fun x => by fin_cases x <;> decide)
      (fun x => by fin_cases x <;> decide)
      (fun a b => by fin_cases a <;> fin_cases b <;> decide)
  · let θ₄ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3
    refine ⟨isFiniteCartan_G2, CartanMatrix.G₂_det, ⟨Fin.revPerm, by decide⟩, θ₄,
      orderOf_eq_prime (by decide) (by decide),
      fun i j => by fin_cases i <;> fin_cases j <;> decide, ?_⟩
    exact foldedMatrix_eq_of_classifier (CartanMatrix.D 4) θ₄ CartanMatrix.G₂
      ![2, 0] ![1, 1, 0, 1]
      (fun i j => by fin_cases i <;> fin_cases j <;> decide)
      (fun a => by fin_cases a <;> decide)
      (fun x => by fin_cases x <;> decide)
      (fun x => by fin_cases x <;> decide)
      (fun a b => by fin_cases a <;> fin_cases b <;> decide)

end StockLanglands.FoldedCartan

end
