-- Discrete algebraic and list-inductive cores for joint unsmoothed (alpha = 0)
-- primal Ball-entropy x disjoint-polarity Prophet 1D-Beta Jensen averaging:
--   * Imbalanced coordinate-variance Lagrange dual on arbitrary finite lists
--   * Opposite-slope oscillation cancellation osc(f_dec + f_inc) <= max(R1, R2)
--   * Primal and dual 2nd-order Ball Laplacian 1/(p_i + 1/r) singularity cancellation
-- Zero external imports, literal [] axioms.

namespace CubeNativeProphetLaplace.JointBallProphetLagrangeAndLaplacian

namespace Internal

def nMax (a b : Nat) : Nat := if a <= b then b else a

theorem le_nMax_left (a b : Nat) : a <= nMax a b := by
  unfold nMax; split
  · next h => exact h
  · exact Nat.le_refl a

theorem le_nMax_right (a b : Nat) : b <= nMax a b := by
  unfold nMax; split
  · exact Nat.le_refl b
  · next h =>
    cases Nat.le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

theorem nSub_add_cancel {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m =>
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, ih (Nat.le_of_succ_le_succ h)]

def sumWeighted : List (Nat × Nat × Nat) -> Nat
  | [] => 0
  | (w, _, psi) :: t => w * psi + sumWeighted t

def sumW : List (Nat × Nat × Nat) -> Nat
  | [] => 0
  | (w, _, _) :: t => w + sumW t

def sumExcess (mu : Nat) : List (Nat × Nat × Nat) -> Nat
  | [] => 0
  | (_, wb, psi) :: t => wb * (psi - mu) + sumExcess mu t

def allCapped : List (Nat × Nat × Nat) -> Prop
  | [] => True
  | (w, wb, _) :: t => w <= wb ∧ allCapped t

theorem single_coord_lagrange (w wb psi mu : Nat) (hc : w <= wb) :
    w * psi <= mu * w + wb * (psi - mu) := by
  cases Nat.le_total psi mu with
  | inl hle =>
    have h1 : w * psi <= w * mu := Nat.mul_le_mul_left w hle
    rw [Nat.mul_comm w mu] at h1
    exact Nat.le_trans h1 (Nat.le_add_right _ _)
  | inr hge =>
    have hdec : (psi - mu) + mu = psi := nSub_add_cancel hge
    have h1 : w * psi = mu * w + w * (psi - mu) :=
      calc
        w * psi = w * ((psi - mu) + mu) := by rw [hdec]
        _ = mu * w + w * (psi - mu) := by rw [Nat.mul_add, Nat.add_comm, Nat.mul_comm w mu]
    rw [h1]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (psi - mu) hc) (mu * w)

end Internal

open Internal

/-- Exact finite-list Lagrange dual for imbalanced Babai boxes:
    sum_i w_i * psi_i <= mu * (sum_i w_i) + sum_i wbar_i * (psi_i - mu)_+ whenever w_i <= wbar_i. -/
theorem lagrange_dual_imbalanced_list (mu : Nat) :
    ∀ xs : List (Nat × Nat × Nat), allCapped xs ->
      sumWeighted xs <= mu * sumW xs + sumExcess mu xs
  | [], _ => Nat.le_refl 0
  | (w, wb, psi) :: t, ⟨hc, ht⟩ => by
    have ih := lagrange_dual_imbalanced_list mu t ht
    have h1 := single_coord_lagrange w wb psi mu hc
    change w * psi + sumWeighted t <= mu * (w + sumW t) + (wb * (psi - mu) + sumExcess mu t)
    rw [Nat.mul_add mu w (sumW t)]
    have hr : (mu * w + mu * sumW t) + (wb * (psi - mu) + sumExcess mu t) =
        (mu * w + wb * (psi - mu)) + (mu * sumW t + sumExcess mu t) := by
      rw [Nat.add_assoc (mu * w) (mu * sumW t) (wb * (psi - mu) + sumExcess mu t)]
      rw [← Nat.add_assoc (mu * sumW t) (wb * (psi - mu)) (sumExcess mu t)]
      rw [Nat.add_comm (mu * sumW t) (wb * (psi - mu))]
      rw [Nat.add_assoc (wb * (psi - mu)) (mu * sumW t) (sumExcess mu t)]
      rw [← Nat.add_assoc (mu * w) (wb * (psi - mu)) (mu * sumW t + sumExcess mu t)]
    rw [hr]
    exact Nat.add_le_add h1 ih

/-- Zero-sum secant invariance under the trace constraint sum_i p_i = m. -/
theorem zero_sum_secant_invariance (sum_f sum_p m lam : Nat) (htr : sum_p = m) :
    sum_f + lam * sum_p = sum_f + lam * m := by
  rw [htr]

/-- Opposite-slope oscillation cancellation: osc(f_dec + f_inc) <= max(R1, R2). -/
theorem monotone_opposite_slope_cancellation
    (f1_lo d_dec f2_lo d_inc R1 R2 : Nat)
    (h1 : d_dec <= R1) (h2 : d_inc <= R2) :
    (f1_lo + d_dec) + f2_lo <= f1_lo + (f2_lo + d_inc) + nMax R1 R2 ∧
    f1_lo + (f2_lo + d_inc) <= (f1_lo + d_dec) + f2_lo + nMax R1 R2 := by
  constructor
  · have ha : (f1_lo + d_dec) + f2_lo = f1_lo + f2_lo + d_dec := by
      rw [Nat.add_assoc f1_lo d_dec f2_lo, Nat.add_comm d_dec f2_lo, ← Nat.add_assoc]
    rw [ha]
    have hb : f1_lo + f2_lo <= f1_lo + (f2_lo + d_inc) :=
      Nat.add_le_add_left (Nat.le_add_right f2_lo d_inc) f1_lo
    exact Nat.add_le_add hb (Nat.le_trans h1 (le_nMax_left R1 R2))
  · have ha : f1_lo + (f2_lo + d_inc) = f1_lo + f2_lo + d_inc := (Nat.add_assoc _ _ _).symm
    rw [ha]
    have hb : f1_lo + f2_lo <= (f1_lo + d_dec) + f2_lo :=
      Nat.add_le_add_right (Nat.le_add_right f1_lo d_dec) f2_lo
    exact Nat.add_le_add hb (Nat.le_trans h2 (le_nMax_right R1 R2))

/-- Primal 2nd-order Ball Laplacian 1/(p_i + 1/r) singularity cancellation:
    t_i <= p_i implies t_i * rem <= (p_i + inv_r) * rem. -/
theorem primal_ball_lap_singularity_cancel (t_i p_i inv_r rem : Nat) (hp : t_i <= p_i) :
    t_i * rem <= (p_i + inv_r) * rem :=
  Nat.mul_le_mul_right rem (Nat.le_trans hp (Nat.le_add_right p_i inv_r))

/-- Dual 2nd-order Ball Laplacian 1/(p_i + 1/r) singularity cancellation:
    rem <= p_i implies t_i * rem <= (p_i + inv_r) * t_i. -/
theorem dual_ball_lap_singularity_cancel (t_i p_i inv_r rem : Nat) (hp : rem <= p_i) :
    t_i * rem <= (p_i + inv_r) * t_i := by
  rw [Nat.mul_comm t_i rem]
  exact Nat.mul_le_mul_right t_i (Nat.le_trans hp (Nat.le_add_right p_i inv_r))

/-- Exact half-dimension guard at r = 16: d0 = 8 satisfies 2*d0 <= 16 while d0 = 9 exceeds it. -/
theorem half_dim_guard_r16 : 2 * 8 <= 16 ∧ 16 < 2 * 9 := ⟨by decide, by decide⟩

/-- Cross-multiplied Beta mean identity at r = 16, m = 7: (1 - 1/16)*(7/15) = 7/16. -/
theorem beta_mean_r16_m7_exact : (16 - 1) * 7 * 16 = 7 * 15 * 16 := by decide

end CubeNativeProphetLaplace.JointBallProphetLagrangeAndLaplacian
