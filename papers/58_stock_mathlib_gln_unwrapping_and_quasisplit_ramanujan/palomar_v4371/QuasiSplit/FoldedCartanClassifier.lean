module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

public section

open scoped Matrix

namespace StockLanglands.FoldedCartan

theorem foldedMatrix_eq_of_classifier
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (θ : Equiv.Perm ι)
    [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ) ι)]
    {k : ℕ} (N : Matrix (Fin k) (Fin k) ℤ) (rep : Fin k → ι) (cls : ι → Fin k)
    (hMθ : ∀ i j, M (θ i) (θ j) = M i j)
    (hcr : ∀ a : Fin k, cls (rep a) = a)
    (hcθ : ∀ x : ι, cls (θ x) = cls x)
    (horb : ∀ x : ι, x = rep (cls x) ∨ x = θ (rep (cls x)) ∨ x = θ (θ (rep (cls x))))
    (hN : ∀ a b : Fin k,
      (2 * ∑ y ∈ Finset.univ.filter (cls · = b), M (rep a) y) /
      (∑ y ∈ Finset.univ.filter (cls · = a), M (rep a) y) = N a b) :
    ∃ e : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) ≃ Fin k,
      (Matrix.of fun O₁ O₂ =>
        (2 * ∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₂), M O₁.out y) /
        (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), M O₁.out y)) = N.submatrix e e := by
  let H := Subgroup.zpowers θ
  have hcz : ∀ (z : ℤ) (x : ι), cls ((θ ^ z) x) = cls x := by
    intro z; induction z using Int.induction_on with
    | zero => intros; rfl
    | succ n ih => intro x; rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hcθ, ih]
    | pred n ih =>
      intro x
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, Equiv.Perm.mul_apply]
      have hinv : cls (θ⁻¹ ((θ ^ (-(n : ℤ))) x)) = cls ((θ ^ (-(n : ℤ))) x) := by
        change cls (θ.symm _) = _; rw [← hcθ (θ.symm _), θ.apply_symm_apply]
      rw [hinv, ih]
  have hrel : ∀ x y : ι, (MulAction.orbitRel H ι).r x y → cls x = cls y := by
    rintro x y ⟨⟨g, hg⟩, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨z, rfl⟩
    exact hcz z y
  have hmk_rep : ∀ x : ι,
      Quotient.mk (MulAction.orbitRel H ι) (rep (cls x)) = Quotient.mk _ x := fun x => by
    symm; apply Quotient.sound
    rcases horb x with h0 | h1 | h2
    · exact ⟨1, by simpa using h0.symm⟩
    · exact ⟨⟨θ, Subgroup.mem_zpowers θ⟩, h1.symm⟩
    · exact ⟨⟨θ ^ 2, Subgroup.pow_mem _ (Subgroup.mem_zpowers θ) 2⟩, by
        change (θ ^ 2) (rep (cls x)) = x; rw [sq, Equiv.Perm.mul_apply]; exact h2.symm⟩
  let e : Quotient (MulAction.orbitRel H ι) ≃ Fin k :=
    { toFun := Quotient.lift cls hrel
      invFun := fun a => Quotient.mk _ (rep a)
      left_inv := fun O => by
        rcases Quotient.exists_rep O with ⟨x, rfl⟩
        exact hmk_rep x
      right_inv := hcr }
  have hsum_θ : ∀ (w : ι) (b : Fin k),
      ∑ y ∈ Finset.univ.filter (cls · = b), M (θ w) y =
        ∑ y ∈ Finset.univ.filter (cls · = b), M w y := fun w b => by
    symm
    refine Finset.sum_bijective (⇑θ) θ.bijective (fun y => ?_) (fun y _ => (hMθ w y).symm)
    simp [hcθ]
  refine ⟨e, ?_⟩
  ext O₁ O₂
  have hfil : ∀ O : Quotient (MulAction.orbitRel H ι),
      Finset.univ.filter (fun y => Quotient.mk (MulAction.orbitRel H ι) y = O) =
        Finset.univ.filter (fun y => cls y = e O) := fun O => by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by rw [← h]; rfl, fun h => e.injective h⟩
  have hout_cls : cls O₁.out = e O₁ := by
    change e (Quotient.mk _ O₁.out) = e O₁; rw [Quotient.out_eq]
  have hrep_sum : ∀ b : Fin k,
      ∑ y ∈ Finset.univ.filter (cls · = b), M O₁.out y =
        ∑ y ∈ Finset.univ.filter (cls · = b), M (rep (e O₁)) y := fun b => by
    rcases horb O₁.out with h0 | h1 | h2
    · rw [h0, hout_cls]
    · rw [h1, hout_cls, hsum_θ]
    · rw [h2, hout_cls, hsum_θ, hsum_θ]
  simp only [Matrix.of_apply, Matrix.submatrix_apply]
  change (2 * ∑ y ∈ Finset.univ.filter (fun y => Quotient.mk (MulAction.orbitRel H ι) y = O₂), M O₁.out y) /
    (∑ y ∈ Finset.univ.filter (fun y => Quotient.mk (MulAction.orbitRel H ι) y = O₁), M O₁.out y) = N (e O₁) (e O₂)
  rw [hfil O₂, hfil O₁, hrep_sum (e O₂), hrep_sum (e O₁)]
  exact hN (e O₁) (e O₂)

theorem fold_A_odd (m : ℕ) (hm : 2 ≤ m)
    [DecidableRel (MulAction.orbitRel (Subgroup.zpowers (Fin.revPerm : Equiv.Perm (Fin (2 * m - 1)))) (Fin (2 * m - 1)))] :
    ∃ e : Quotient (MulAction.orbitRel (Subgroup.zpowers (Fin.revPerm : Equiv.Perm (Fin (2 * m - 1)))) (Fin (2 * m - 1))) ≃ Fin m,
      (Matrix.of fun O₁ O₂ =>
        (2 * ∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₂), CartanMatrix.A (2 * m - 1) O₁.out y) /
        (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), CartanMatrix.A (2 * m - 1) O₁.out y)) =
        (CartanMatrix.C m).submatrix e e := by
  let rep : Fin m → Fin (2 * m - 1) := fun a => ⟨a.val, by omega⟩
  let cls : Fin (2 * m - 1) → Fin m := fun x =>
    if hx : x.val < m then ⟨x.val, hx⟩ else ⟨2 * m - 2 - x.val, by have := x.isLt; omega⟩
  have hsum : ∀ a b : Fin m,
      ∑ y ∈ Finset.univ.filter (cls · = b), CartanMatrix.A (2 * m - 1) (rep a) y =
        if b.val < m - 1 then
          CartanMatrix.A (2 * m - 1) (rep a) ⟨b.val, by omega⟩ +
            CartanMatrix.A (2 * m - 1) (rep a) ⟨2 * m - 2 - b.val, by omega⟩
        else CartanMatrix.A (2 * m - 1) (rep a) ⟨m - 1, by omega⟩ := by
    intro a b; have := b.isLt
    by_cases hb : b.val < m - 1
    · let y₁ : Fin (2 * m - 1) := ⟨b.val, by omega⟩
      let y₂ : Fin (2 * m - 1) := ⟨2 * m - 2 - b.val, by omega⟩
      have hfil : Finset.univ.filter (cls · = b) = {y₁, y₂} := by
        ext x; have := x.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        dsimp [cls, y₁, y₂]; split_ifs <;> simp [Fin.ext_iff] <;> omega
      rw [hfil, Finset.sum_pair (fun h => by have := congrArg Fin.val h; dsimp [y₁, y₂] at this; omega),
        ite_eq_left_iff.mpr fun h => absurd hb h]
    · let y₀ : Fin (2 * m - 1) := ⟨m - 1, by omega⟩
      have hfil : Finset.univ.filter (cls · = b) = {y₀} := by
        ext x; have := x.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        dsimp [cls, y₀]; split_ifs <;> simp [Fin.ext_iff] <;> omega
      rw [hfil, Finset.sum_singleton, ite_eq_right_iff.mpr fun h => absurd h hb]
  refine foldedMatrix_eq_of_classifier (CartanMatrix.A (2 * m - 1)) Fin.revPerm (CartanMatrix.C m)
    rep cls
    (fun i j => congrFun (congrFun (CartanMatrix.A_submatrix_revPerm (2 * m - 1)) i) j)
    (fun a => by
      ext; dsimp [rep, cls]
      split_ifs with h
      · rfl
      · exact absurd a.isLt h)
    (fun x => by
      have := x.isLt
      ext; dsimp [cls]; simp only [Fin.revPerm_apply, Fin.val_rev]
      split_ifs <;> simp <;> omega)
    (fun x => by
      have := x.isLt
      by_cases hx : x.val < m
      · left; ext; dsimp [rep, cls]; simp [hx]
      · right; left; ext; dsimp [rep, cls]; simp [hx, Fin.revPerm_apply, Fin.val_rev]; omega)
    (fun a b => ?_)
  have := a.isLt; have := b.isLt
  rw [hsum a b, hsum a a]
  dsimp [rep, CartanMatrix.A, CartanMatrix.C]
  simp only [Fin.ext_iff]; split_ifs <;> omega

theorem fold_A_even (m : ℕ) (hm : 2 ≤ m)
    [DecidableRel (MulAction.orbitRel (Subgroup.zpowers (Fin.revPerm : Equiv.Perm (Fin (2 * m)))) (Fin (2 * m)))] :
    ∃ e : Quotient (MulAction.orbitRel (Subgroup.zpowers (Fin.revPerm : Equiv.Perm (Fin (2 * m)))) (Fin (2 * m))) ≃ Fin m,
      (Matrix.of fun O₁ O₂ =>
        (2 * ∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₂), CartanMatrix.A (2 * m) O₁.out y) /
        (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), CartanMatrix.A (2 * m) O₁.out y)) =
        (CartanMatrix.C m).submatrix e e := by
  let rep : Fin m → Fin (2 * m) := fun a => ⟨a.val, by omega⟩
  let cls : Fin (2 * m) → Fin m := fun x =>
    if hx : x.val < m then ⟨x.val, hx⟩ else ⟨2 * m - 1 - x.val, by have := x.isLt; omega⟩
  have hsum : ∀ a b : Fin m,
      ∑ y ∈ Finset.univ.filter (cls · = b), CartanMatrix.A (2 * m) (rep a) y =
        CartanMatrix.A (2 * m) (rep a) ⟨b.val, by omega⟩ +
          CartanMatrix.A (2 * m) (rep a) ⟨2 * m - 1 - b.val, by omega⟩ := by
    intro a b; have := b.isLt
    let y₁ : Fin (2 * m) := ⟨b.val, by omega⟩
    let y₂ : Fin (2 * m) := ⟨2 * m - 1 - b.val, by omega⟩
    have hfil : Finset.univ.filter (cls · = b) = {y₁, y₂} := by
      ext x; have := x.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      dsimp [cls, y₁, y₂]; split_ifs <;> simp [Fin.ext_iff] <;> omega
    rw [hfil, Finset.sum_pair (fun h => by have := congrArg Fin.val h; dsimp [y₁, y₂] at this; omega)]
  refine foldedMatrix_eq_of_classifier (CartanMatrix.A (2 * m)) Fin.revPerm (CartanMatrix.C m)
    rep cls
    (fun i j => congrFun (congrFun (CartanMatrix.A_submatrix_revPerm (2 * m)) i) j)
    (fun a => by
      ext; dsimp [rep, cls]
      split_ifs with h
      · rfl
      · exact absurd a.isLt h)
    (fun x => by
      have := x.isLt
      ext; dsimp [cls]; simp only [Fin.revPerm_apply, Fin.val_rev]
      split_ifs <;> simp <;> omega)
    (fun x => by
      have := x.isLt
      by_cases hx : x.val < m
      · left; ext; dsimp [rep, cls]; simp [hx]
      · right; left; ext; dsimp [rep, cls]; simp [hx, Fin.revPerm_apply, Fin.val_rev]; omega)
    (fun a b => ?_)
  have := a.isLt; have := b.isLt
  rw [hsum a b, hsum a a]
  dsimp [rep, CartanMatrix.A, CartanMatrix.C]
  simp only [Fin.ext_iff]; split_ifs <;> omega

end StockLanglands.FoldedCartan

end
