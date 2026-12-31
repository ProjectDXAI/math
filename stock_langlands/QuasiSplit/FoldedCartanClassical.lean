module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

open scoped Matrix

namespace StockLanglands.FoldedCartan

theorem isFiniteCartan_B_and_det (m : ℕ) (hm : 2 ≤ m) :
    (CartanMatrix.B m).IsFiniteCartan ∧ (CartanMatrix.B m).det = 2 := by
  let dB : Fin m → ℤ := fun i => if i.val = m - 1 then 2 else 1
  let R : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a j =>
    if a = j then (if a.val = 0 then 1 else if a.val = m - 1 then -2 else -1)
    else if j.val + 1 = a.val then 1 else 0
  have hdB_pos : ∀ i, 0 < dB i := fun i => by dsimp [dB]; split_ifs <;> decide
  have hfact : Matrix.diagonal dB * CartanMatrix.B m = Rᵀ * R := by
    ext i j; rw [Matrix.diagonal_mul, Matrix.mul_apply]
    have hi_lt : i.val < m := i.isLt
    have hj_lt : j.val < m := j.isLt
    have hm1 : m - 1 + 1 = m := by omega
    by_cases hi : i.val + 1 < m
    · let i' : Fin m := ⟨i.val + 1, hi⟩
      have hsub : ∑ a : Fin m, Rᵀ i a * R a j = R i i * R i j + R i' i * R i' j := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, i'} : Finset (Fin m))),
          Finset.sum_pair (fun h => by have := congrArg Fin.val h; dsimp [i'] at this; omega)]
        · rfl
        · intro a _ ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          have ha2 : ¬ (i.val + 1 = a.val) := fun h => ha.2 (Fin.ext h.symm)
          simp [Matrix.transpose_apply, R, ha.1, ha2]
      rw [hsub]
      dsimp [R, i', dB, CartanMatrix.B]
      simp only [Fin.ext_iff]; split_ifs <;> omega
    · have hsing : ∑ a : Fin m, Rᵀ i a * R a j = R i i * R i j := by
        rw [Finset.sum_eq_single i]
        · rfl
        · intro a _ ha
          have ha2 : ¬ (i.val + 1 = a.val) := by have := a.isLt; omega
          simp [Matrix.transpose_apply, R, ha, ha2]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsing]
      dsimp [R, dB, CartanMatrix.B]
      simp only [Fin.ext_iff]; split_ifs <;> omega
  have hRT_tri : Rᵀ.BlockTriangular id := by
    intro i j hij
    simp only [Matrix.transpose_apply, R, Matrix.of_apply, Fin.ext_iff]
    have : j.val < i.val := hij
    split_ifs <;> omega
  have hRT_sq : Rᵀ.det ^ 2 = 4 := by
    rw [Matrix.det_of_isUpperTriangular hRT_tri, ← Finset.prod_pow]
    rw [Finset.prod_eq_single ⟨m - 1, by omega⟩]
    · simp only [Matrix.transpose_apply, R, Matrix.of_apply, ↓reduceIte]; split_ifs <;> omega
    · intro i _ hi
      have hne : i.val ≠ m - 1 := fun h => hi (Fin.ext h)
      simp only [Matrix.transpose_apply, R, Matrix.of_apply, ↓reduceIte, hne]; split_ifs <;> decide
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdB_det : (Matrix.diagonal dB).det = 2 := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨m - 1, by omega⟩]
    · simp [dB]
    · intro i _ hi
      have hne : i.val ≠ m - 1 := fun h => hi (Fin.ext h)
      simp [dB, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB_det : (CartanMatrix.B m).det = 2 := by
    have hd := congrArg Matrix.det hfact
    rw [Matrix.det_mul, Matrix.det_mul, ← Matrix.det_transpose R, ← sq, hRT_sq, hdB_det] at hd
    omega
  have hR_det_ne : R.det ≠ 0 := by
    rw [← Matrix.det_transpose]; intro h0; rw [h0] at hRT_sq; norm_num at hRT_sq
  have hsymm : ∀ i j, dB i * CartanMatrix.B m i j = dB j * CartanMatrix.B m j i := fun i j => by
    have h1 := congrFun (congrFun hfact i) j
    have h2 := congrFun (congrFun hfact j) i
    simp only [Matrix.diagonal_mul] at h1 h2
    have htr : (Rᵀ * R) i j = (Rᵀ * R) j i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    omega
  refine ⟨{
    diag := CartanMatrix.B_diag m
    offDiag_nonpos := CartanMatrix.B_off_diag_nonpos m
    zero_comm := fun i j =>
      ⟨fun h => (mul_eq_zero.mp (by rw [← hsymm i j, h, mul_zero])).resolve_left (hdB_pos j).ne',
       fun h => (mul_eq_zero.mp (by rw [hsymm i j, h, mul_zero])).resolve_left (hdB_pos i).ne'⟩
    exists_posDef' := ⟨dB, hdB_pos, fun x hx => ?_⟩ }, hB_det⟩
  rw [hfact, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hy_ne : R *ᵥ x ≠ 0 := fun h0 => by
    have hadj : (R.adjugate * R) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact absurd (congrFun hadj i) (mul_ne_zero hR_det_ne hi)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hy_ne
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨a, Finset.mem_univ a, mul_self_pos.mpr ha⟩

theorem isFiniteCartan_F4 : CartanMatrix.F₄.IsFiniteCartan where
  diag := CartanMatrix.F₄_diag
  offDiag_nonpos := CartanMatrix.F₄_off_diag_nonpos
  zero_comm i j := by fin_cases i <;> fin_cases j <;> decide
  exists_posDef' := ⟨![1, 1, 2, 2], fun i => by fin_cases i <;> decide, fun x hx => by
    have hid : 6 * (x ⬝ᵥ ((Matrix.diagonal ![1, 1, 2, 2] * CartanMatrix.F₄) *ᵥ x)) =
        3 * (2 * x 0 - x 1) ^ 2 + (3 * x 1 - 4 * x 2) ^ 2 +
          2 * (2 * x 2 - 3 * x 3) ^ 2 + 6 * (x 3) ^ 2 := by
      simp [CartanMatrix.F₄, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    by_contra! hle
    have h0 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
      have := sq_nonneg (2 * x 0 - x 1); have := sq_nonneg (3 * x 1 - 4 * x 2)
      have := sq_nonneg (2 * x 2 - 3 * x 3); have := sq_nonneg (x 3)
      have hx3 : x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx2 : 2 * x 2 - 3 * x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx1 : 3 * x 1 - 4 * x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx0 : 2 * x 0 - x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
      omega
    exact hx (funext fun i => by fin_cases i <;> simp [h0])⟩

theorem isFiniteCartan_G2 : CartanMatrix.G₂.IsFiniteCartan where
  diag := CartanMatrix.G₂_diag
  offDiag_nonpos := CartanMatrix.G₂_off_diag_nonpos
  zero_comm i j := by fin_cases i <;> fin_cases j <;> decide
  exists_posDef' := ⟨![1, 3], fun i => by fin_cases i <;> decide, fun x hx => by
    have hid : 2 * (x ⬝ᵥ ((Matrix.diagonal ![1, 3] * CartanMatrix.G₂) *ᵥ x)) =
        (2 * x 0 - 3 * x 1) ^ 2 + 3 * (x 1) ^ 2 := by
      simp [CartanMatrix.G₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    by_contra! hle
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by
      have := sq_nonneg (2 * x 0 - 3 * x 1); have := sq_nonneg (x 1); linarith)
    have hx0 : 2 * x 0 - 3 * x 1 = 0 := sq_eq_zero_iff.mp (by
      have := sq_nonneg (2 * x 0 - 3 * x 1); have := sq_nonneg (x 1); linarith)
    exact hx (funext fun i => by fin_cases i <;> dsimp <;> omega)⟩

end StockLanglands.FoldedCartan

end
