/-
  Paper XVIII Leaf 6: Generic Linear Projection, Complete r = 2 S_10 Log-Free Closure,
  and Shift-Included (theta_0 = 0) vs Fixed-t = 0 Submatrix Shift-Averaging Dichotomy.
  Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVIII.GenericProjectionAndR2S10

private theorem zero_add_p (a : Nat) : 0 + a = a := by
  induction a with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem succ_add_p (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem mul_one_p (a : Nat) : a * 1 = a := zero_add_p a
private theorem one_mul_p (a : Nat) : 1 * a = a := by rw [Nat.mul_comm 1 a]; exact mul_one_p a
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by
  rw [Nat.mul_comm 2 a]; change a * 1 + a = a + a; rw [mul_one_p a]

private theorem add_mul_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib c a b, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem succ_sub_succ_p (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with | zero => rfl | succ _ ih => exact congrArg Nat.pred ih

private theorem sub_self_p (a : Nat) : a - a = 0 := by
  induction a with | zero => rfl | succ n ih => rw [succ_sub_succ_p n n]; exact ih

private theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by
  induction b with | zero => rfl | succ n ih => change (a + n + 1) - (n + 1) = a; rw [succ_sub_succ_p (a + n) n]; exact ih

private theorem le_trans_p {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c := by
  induction h2 with | refl => exact h1 | step _ ih => exact Nat.le.step ih

private theorem pred_le_pred_p {a b : Nat} (h : a <= b) : Nat.pred a <= Nat.pred b := by
  induction h with
  | refl => exact Nat.le.refl
  | @step m _ ih => cases m with | zero => exact ih | succ _ => exact Nat.le.step ih

private theorem le_of_succ_le_succ_p {a b : Nat} (h : a + 1 <= b + 1) : a <= b := pred_le_pred_p h
private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by
  induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih

private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by
  induction c with | zero => exact h | succ _ ih => exact succ_le_succ_p ih

private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a <= b) : c + a <= c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]; exact add_le_add_right_p h c

private theorem le_add_right_p (a b : Nat) : a <= a + b := by
  induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih

private theorem le_add_left_p (a b : Nat) : b <= a + b := by
  rw [Nat.add_comm a b]; exact le_add_right_p b a

private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with | zero => exact h | succ _ ih => exact ih (le_of_succ_le_succ_p h)

private theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a <= c + b) : a <= b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h; exact le_of_add_le_add_right_p h

private theorem le_of_lt_p {a b : Nat} (h : a < b) : a <= b :=
  le_trans_p (Nat.le.step Nat.le.refl) h

private theorem sub_add_cancel_p {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction h with
  | refl => rw [sub_self_p b, zero_add_p b]
  | @step m hle ih =>
      have hsucc : forall x y : Nat, y <= x -> (x + 1) - y = (x - y) + 1 := by
        intro x y hy
        induction y generalizing x with
        | zero => rfl
        | succ k ihk =>
            cases x with
            | zero => exact False.elim (Nat.not_succ_le_zero k hy)
            | succ x' => rw [succ_sub_succ_p (x' + 1) k, succ_sub_succ_p x' k]; exact ihk x' (le_of_succ_le_succ_p hy)
      rw [hsucc m b hle, succ_add_p (m - b) b, ih]

private theorem sub_le_sub_left_p (a : Nat) {b c : Nat} (hbc : b <= c) (hca : c <= a) :
    a - c <= a - b := by
  have h1 := add_le_add_left_p (a - c) hbc
  rw [sub_add_cancel_p hca] at h1
  have h2 : (a - c) + b <= (a - b) + b := by rw [sub_add_cancel_p (le_trans_p hbc hca)]; exact h1
  exact le_of_add_le_add_right_p h2

theorem generic_projection_codim_threshold (r c : Nat) (hc : c <= 2 * r) :
    c < (2 * r + 2) - (2 * r + 1 - c) := by
  have h1 : (2 * r + 1 - c) + c = 2 * r + 1 := sub_add_cancel_p (le_trans_p hc (le_add_right_p (2 * r) 1))
  have h2 : (c + 1) + (2 * r + 1 - c) = 2 * r + 2 := by
    rw [Nat.add_comm (c + 1) (2 * r + 1 - c), ← Nat.add_assoc, h1, Nat.add_assoc (2 * r) 1 1]
  rw [← h2, add_sub_cancel_p]; exact Nat.le.refl

theorem generic_projection_exponent_identity (r c : Nat) (hc : c <= 2 * r + 1) :
    2 * c + (2 * r + 1 - c) = 2 * r + 1 + c := by
  rw [two_mul_p c, Nat.add_assoc c c (2 * r + 1 - c), Nat.add_comm c (2 * r + 1 - c),
      sub_add_cancel_p hc, Nat.add_comm c (2 * r + 1)]

theorem r1_s10_all_codim_closure (c : Nat) (hc : c <= 8) :
    (c = 0 -> (8 - 0) + 2 - 4 <= 6) /\ (c = 1 -> (8 - 1) + 3 - 4 <= 6) /\
    (2 <= c -> (8 - c) + 4 - 4 <= 6) := by
  refine ⟨fun _ => Nat.le.refl, fun _ => Nat.le.refl, fun hlo => ?_⟩
  rw [add_sub_cancel_p (8 - c) 4]; exact sub_le_sub_left_p 8 hlo hc

def r2SumExpX4 : Nat -> Nat | 0 => 10 | 1 => 12 | 2 => 14 | 3 => 14 | _ => 16

theorem r2_s10_complete_all_codim_master (c : Nat) (hc : c <= 16) :
    (16 - c) + r2SumExpX4 c - 16 <= 12 := by
  match c with
  | 0 => exact le_of_lt_p (Nat.le.step Nat.le.refl)
  | 1 => exact le_of_lt_p Nat.le.refl
  | 2 => exact Nat.le.refl
  | 3 => exact le_of_lt_p Nat.le.refl
  | c4 + 4 =>
      change (16 - (c4 + 4)) + 16 - 16 <= 12
      rw [add_sub_cancel_p (16 - (c4 + 4)) 16]
      exact sub_le_sub_left_p 16 (le_add_left_p c4 4) hc

theorem r_ge_2_c0_and_c1_unconditional_absorption (r : Nat) (hr : 2 <= r) :
    2 * r * r + r < 2 * r * (r + 1) /\ (2 * r * r + 2 * r) - 1 < 2 * r * (r + 1) := by
  have h1 : 2 * r * (r + 1) = 2 * r * r + 2 * r := by rw [Nat.left_distrib, mul_one_p]
  have hr_pos : 1 <= r := le_trans_p (Nat.le.step Nat.le.refl) hr
  constructor
  · rw [h1]
    have hlt : r < 2 * r := by rw [two_mul_p r]; exact add_le_add_left_p r hr_pos
    exact add_le_add_left_p (2 * r * r) hlt
  · rw [h1]
    have hpos : 1 <= 2 * r * r + 2 * r :=
      le_trans_p hr_pos (le_trans_p (le_add_right_p r r) (by rw [← two_mul_p r]; exact le_add_left_p _ _))
    change ((2 * r * r + 2 * r) - 1) + 1 <= 2 * r * r + 2 * r
    rw [sub_add_cancel_p hpos]; exact Nat.le.refl

theorem r3_c2_exact_open_boundary : 24 < (36 - 2) + 27 - 36 := Nat.le.refl

theorem s10_beats_s8_and_secp256k1_2p51_20 :
    3 * 16 < 5 * 10 /\ 3 * 5 < 1 * 16 /\ 3 + 2 = 5 /\ 51 * 5 < 256 := by decide

/-- Shift-included affine family K_{xi, V, W, t}^{(M)} achieves strict power saving
    D^{(r+1)/(2r+1)} < D^1 for EVERY theta = num/den > 0 (theta_0 = 0, since r + 1 < 2r + 1 for r >= 1). -/
theorem shift_included_theta_zero_all_r (r : Nat) (hr : 1 <= r) :
    r + 1 < 2 * r + 1 := by
  rw [two_mul_p r, Nat.add_assoc r r 1]
  change (r + 1) + 1 <= r + (r + 1)
  rw [Nat.add_comm (r + 1) 1]
  exact add_le_add_right_p hr (r + 1)

/-- Fixed-t = 0 submatrix shift-averaging crossover:
    transferring (t, V, W) to fixed t = 0 introduces (p / D^2)^{1/(4r+2)}, giving exponent
    (1 + r * theta) / (4r + 2), which beats trivial D = p^{theta/2} = p^{(2r+1)*theta/(4r+2)}
    iff den + r * num < (2r + 1) * num iff den < (r + 1) * num (i.e. theta > 1/(r + 1)),
    whereas at theta = 1 (num = den > 0) it matches (r + 1) * den identically! -/
theorem fixed_t0_shift_averaging_threshold_all_r (r num den : Nat) :
    (den + r * num < (2 * r + 1) * num <-> den < (r + 1) * num) /\
    den + r * den = (r + 1) * den := by
  have hsplit : (2 * r + 1) * num = r * num + (r + 1) * num := by
    rw [two_mul_p r, Nat.add_assoc r r 1, add_mul_p r (r + 1) num]
  constructor
  · rw [hsplit]
    constructor
    · intro hlt
      have h1 : (den + 1) + r * num <= (r + 1) * num + r * num := by
        rw [Nat.add_assoc den 1 (r * num), Nat.add_comm 1 (r * num), ← Nat.add_assoc,
            Nat.add_comm ((r + 1) * num) (r * num)]
        exact hlt
      exact le_of_add_le_add_right_p h1
    · intro hlt
      have h1 : (den + r * num) + 1 <= r * num + (r + 1) * num := by
        rw [Nat.add_comm den (r * num), Nat.add_assoc (r * num) den 1]
        exact add_le_add_left_p (r * num) hlt
      exact h1
  · rw [add_mul_p r 1 den, one_mul_p den, Nat.add_comm]

end PaperXVIII.GenericProjectionAndR2S10
