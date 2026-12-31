import Mathlib

/-!
# Unimodular Marked-Tensor Lattice Equivalence and Freudenthal Casimir Rigidity

Helper constructions and proofs for:
  1. Explicit `SL(r + 1, ℤ)` unimodular basis transformation `U = U₁ * U₂` taking the reduced
     valence-at-most-3 scalar-constraint matrix `M_red` to `diag(1, R)`.
  2. Freudenthal Casimir zero-weight sum rigidity `cas u = 1`.
-/

namespace SplitReductiveDual

open scoped BigOperators Matrix

/-- Lower-unitriangular `(r + 1) × (r + 1)` integer shear matrix `[[1, 0], [N 𝟏, I_r]]`. -/
def unimodularU1 (r : ℕ) (N : ℤ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases (1 : ℤ) (fun _ => 0) j)
      (fun i' => Fin.cases N (fun j' => if i' = j' then 1 else 0) j)
      i

/-- Upper-unitriangular `(r + 1) × (r + 1)` integer shear matrix `[[1, dᵀ], [0, I_r]]`. -/
def unimodularU2 (r : ℕ) (d : Fin r → ℤ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases (1 : ℤ) (fun j' => d j') j)
      (fun i' => Fin.cases (0 : ℤ) (fun j' => if i' = j' then 1 else 0) j)
      i

/-- Explicit unimodular transformation `U = U₁ * U₂ ∈ SL(r + 1, ℤ)`. -/
def unimodularU (r : ℕ) (N : ℤ) (d : Fin r → ℤ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  unimodularU1 r N * unimodularU2 r d

lemma unimodularU2_blockTriangular (r : ℕ) (d : Fin r → ℤ) :
    (unimodularU2 r d).BlockTriangular id := by
  intro i j
  refine Fin.cases ?_ ?_ i
  · intro hij
    exact absurd (show j < 0 from hij) (Fin.not_lt_zero j)
  · intro i'
    refine Fin.cases ?_ ?_ j
    · intro _; rfl
    · intro j' hij
      have hne : i' ≠ j' := by
        rintro rfl
        exact lt_irrefl _ (show i'.succ < i'.succ from hij)
      simp [unimodularU2, hne]

lemma det_unimodularU2 (r : ℕ) (d : Fin r → ℤ) : (unimodularU2 r d).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (unimodularU2_blockTriangular r d)]
  apply Finset.prod_eq_one
  intro i _
  refine Fin.cases ?_ ?_ i <;> simp [unimodularU2]

lemma transpose_unimodularU1 (r : ℕ) (N : ℤ) :
    (unimodularU1 r N).transpose = unimodularU2 r (fun _ => N) := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · rfl
  · intro j'; rfl
  · intro i'; rfl
  · intro i' j'
    simp [unimodularU1, unimodularU2, eq_comm]

lemma det_unimodularU (r : ℕ) (N : ℤ) (d : Fin r → ℤ) :
    (unimodularU r N d).det = 1 := by
  rw [unimodularU, Matrix.det_mul, ← Matrix.det_transpose (unimodularU1 r N),
    transpose_unimodularU1, det_unimodularU2, det_unimodularU2, one_mul]

/-- Explicit matrix identity `M_red * unimodularU r N d = M_diag`. -/
lemma mul_unimodularU_eq_diag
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
    M_red * unimodularU r N d = M_diag := by
  intro B c M_red M_diag
  let M_mid : Matrix (Fin (l + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of fun a j =>
      Fin.cases
        (Fin.cases (1 : ℤ) (fun j' => -d j') j)
        (fun a' => Fin.cases (0 : ℤ) (fun j' => R a' j') j)
        a
  have hc0 : c 0 = 1 + ∑ k : Fin r, N * d k := by
    simp [c, B, Matrix.mulVec, dotProduct]
  have hcs : ∀ k : Fin r, c k.succ = -d k := by
    intro k
    simp [c, B, Matrix.mulVec, dotProduct]
  have hRB0 : ∀ a' : Fin l, (R * B.transpose) a' 0 = -∑ k : Fin r, R a' k * N := by
    intro a'
    simp [Matrix.mul_apply, B]
  have hRBs : ∀ (a' : Fin l) (k : Fin r), (R * B.transpose) a' k.succ = R a' k := by
    intro a' k
    simp [Matrix.mul_apply, B, eq_comm]
  have hstep1 : M_red * unimodularU1 r N = M_mid := by
    ext a j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ j
    · simp [M_red, M_mid, unimodularU1, hc0, hcs, mul_comm N]
    · intro j'
      simp [M_red, M_mid, unimodularU1, hcs]
    · intro a'
      simp [M_red, M_mid, unimodularU1, hRB0, hRBs]
    · intro a' j'
      simp [M_red, M_mid, unimodularU1, hRBs]
  have hstep2 : M_mid * unimodularU2 r d = M_diag := by
    ext a j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ j
    · simp [M_mid, M_diag, unimodularU2]
    · intro j'
      simp [M_mid, M_diag, unimodularU2]
    · intro a'
      simp [M_mid, M_diag, unimodularU2]
    · intro a' j'
      simp [M_mid, M_diag, unimodularU2]
  rw [unimodularU, ← Matrix.mul_assoc, hstep1, hstep2]

/-- Proof of Freudenthal Casimir zero-weight rigidity. -/
lemma freudenthal_casimir_zero_weight_rigidity_aux
    {U F : Type} [Fintype U] (dim0 : U → ℕ) (cas : U → ℝ) (owner : F → U)
    (hpos : ∀ u, 0 < dim0 u)
    (hdom : ∀ f, 1 ≤ cas (owner f))
    (hcov : ∀ u, ∃ f, owner f = u)
    (htrace : ∑ u : U, cas u * (dim0 u : ℝ) = ∑ u : U, (dim0 u : ℝ)) :
    ∀ u : U, cas u = 1 := by
  have hge : ∀ u : U, 1 ≤ cas u := by
    intro u
    obtain ⟨f, rfl⟩ := hcov u
    exact hdom f
  have hnonneg : ∀ u ∈ (Finset.univ : Finset U), 0 ≤ (cas u - 1) * (dim0 u : ℝ) := by
    intro u _
    exact mul_nonneg (sub_nonneg.mpr (hge u)) (Nat.cast_nonneg (dim0 u))
  have hsum_zero : ∑ u ∈ (Finset.univ : Finset U), (cas u - 1) * (dim0 u : ℝ) = 0 := by
    have hsplit :
        ∑ u : U, (cas u - 1) * (dim0 u : ℝ) =
          (∑ u : U, cas u * (dim0 u : ℝ)) - ∑ u : U, (dim0 u : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [hsplit, htrace, sub_self]
  intro u
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero u (Finset.mem_univ u)
  have hdim_ne : (dim0 u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos u))
  rcases mul_eq_zero.mp hterm with hcas | hdim
  · linarith
  · exact absurd hdim hdim_ne

end SplitReductiveDual
