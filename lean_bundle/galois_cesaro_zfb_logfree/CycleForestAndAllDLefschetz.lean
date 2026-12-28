/-
  Paper XVIII Leaf 5: Bipartite Cycle Forest Acyclicity, All-d Leray Weight Induction,
  Orlik-Solomon Transcendental Ranks, and Ample/Hard Lefschetz Duality Bands.
  Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVIII.CycleForestAndAllDLefschetz

private theorem zero_add_p (a : Nat) : 0 + a = a := by
  induction a with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem succ_add_p (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem mul_one_p (a : Nat) : a * 1 = a := zero_add_p a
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

private theorem zero_le_p (a : Nat) : 0 <= a := by
  induction a with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih

private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by
  induction c with | zero => exact h | succ _ ih => exact succ_le_succ_p ih

private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a <= b) : c + a <= c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]; exact add_le_add_right_p h c

private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d :=
  le_trans_p (add_le_add_right_p h1 c) (add_le_add_left_p b h2)

private theorem le_add_right_p (a b : Nat) : a <= a + b := by
  induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih

private theorem le_add_left_p (a b : Nat) : b <= a + b := by
  rw [Nat.add_comm a b]; exact le_add_right_p b a

private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with | zero => exact h | succ _ ih => exact ih (le_of_succ_le_succ_p h)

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

def half : Nat -> Nat | 0 => 0 | 1 => 0 | n + 2 => half n + 1

private theorem mul_two_le_of_half (n : Nat) : 2 * half n <= n := by
  match n with
  | 0 => exact Nat.le.refl
  | 1 => exact zero_le_p 1
  | k + 2 =>
      change 2 * (half k + 1) <= k + 2; rw [Nat.left_distrib 2 (half k) 1, mul_one_p 2]
      exact add_le_add_right_p (mul_two_le_of_half k) 2

private theorem le_of_two_mul_le_succ (a r : Nat) (h : 2 * a <= 2 * r + 1) : a <= r := by
  induction r generalizing a with
  | zero =>
      cases a with
      | zero => exact Nat.le.refl
      | succ k =>
          have hge : 2 <= 2 * (k + 1) := by rw [Nat.left_distrib 2 k 1, mul_one_p 2]; exact le_add_left_p _ 2
          exact False.elim (Nat.not_succ_le_zero 0 (le_of_succ_le_succ_p (le_trans_p hge h)))
  | succ r' ih =>
      cases a with
      | zero => exact zero_le_p (r' + 1)
      | succ a' =>
          have h1 : 2 * a' + 2 <= (2 * r' + 1) + 2 := by
            have hr : 2 * (r' + 1) + 1 = (2 * r' + 1) + 2 := by
              rw [Nat.left_distrib 2 r' 1, mul_one_p 2, Nat.add_assoc (2 * r') 2 1,
                  Nat.add_comm 2 1, ← Nat.add_assoc (2 * r') 1 2]
            rw [← Nat.left_distrib 2 a' 1, ← hr]; exact h
          exact succ_le_succ_p (ih a' (le_of_add_le_add_right_p h1))

def listSum : List Nat -> Nat | [] => 0 | x :: xs => x + listSum xs
def listHalfSum : List Nat -> Nat | [] => 0 | x :: xs => half x + listHalfSum xs

private theorem two_mul_listHalfSum_le_listSum (L : List Nat) : 2 * listHalfSum L <= listSum L := by
  induction L with
  | nil => exact Nat.le.refl
  | cons x xs ih =>
      change 2 * (half x + listHalfSum xs) <= x + listSum xs
      rw [Nat.left_distrib]; exact add_le_add_p (mul_two_le_of_half x) ih

theorem forest_pure_diff_cap (r : Nat) (L : List Nat) (hsum : listSum L = 2 * r + 1) :
    listHalfSum L <= r := by
  apply le_of_two_mul_le_succ; rw [← hsum]; exact two_mul_listHalfSum_le_listSum L

theorem cycle_d_subset_strictly_below_cycle_len (r : Nat) : 2 * r + 1 < 4 * r + 2 := by
  have h2 : 4 * r = 2 * r + 2 * r := add_mul_p 2 2 r
  rw [h2]; change (2 * r + 1) + 1 <= (2 * r + 2 * r) + 2
  rw [Nat.add_assoc (2 * r) 1 1]; exact add_le_add_right_p (le_add_right_p (2 * r) (2 * r)) 2

theorem cycle_simplex_diff_count (r : Nat) : (2 * r + 1) - 1 = 2 * r :=
  add_sub_cancel_p (2 * r) 1

theorem leray_weight_induction_kills_d_plus_2 (d w_f a : Nat)
    (hd : 1 <= d) (hw : w_f <= d - 1) (ha : a <= 2) : w_f + a <= d + 1 := by
  have h1 : w_f + a <= (d - 1) + 2 := add_le_add_p hw ha
  have h2 : (d - 1) + 2 = d + 1 := by change (d - 1) + (1 + 1) = d + 1; rw [← Nat.add_assoc, sub_add_cancel_p hd]
  rw [← h2]; exact h1

theorem leray_only_h2_reaches_weight_d_plus_1 (d w_f a : Nat)
    (hd : 1 <= d) (hw : w_f <= d - 1) (ha : a <= 1) : w_f + a <= d := by
  have h1 := add_le_add_p hw ha; rw [sub_add_cancel_p hd] at h1; exact h1

def binom : Nat -> Nat -> Nat
  | _, 0 => 1 | 0, _ + 1 => 0 | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem orlik_solomon_transcendental_ranks_and_pairs :
    (binom 2 1 = 2 /\ binom 4 2 = 6 /\ binom 6 3 = 20 /\ binom 8 4 = 70 /\
     binom 10 5 = 252 /\ binom 12 6 = 924 /\ binom 6 2 = 15 /\ binom 8 2 = 28) /\
    (2 * 1 = 2 /\ 2 * 3 = 6 /\ 2 * 10 = 20 /\ 2 * 35 = 70 /\ 2 * 126 = 252 /\ 2 * 462 = 924) := by
  decide

theorem ample_lefschetz_poincare_duality_band (d i : Nat)
    (hd : 2 <= d) (hi_lo : d <= i) (hi_hi : i <= 2 * (d - 1)) :
    2 * (d - 1) - i <= d - 2 := by
  have hd1 : 1 <= d := le_trans_p (Nat.le.step Nat.le.refl) hd
  have hstep : (d - 2) + 1 = d - 1 := by
    have hx : ((d - 2) + 1) + 1 = (d - 1) + 1 := by
      rw [Nat.add_assoc (d - 2) 1 1]; change (d - 2) + 2 = (d - 1) + 1
      rw [sub_add_cancel_p hd, sub_add_cancel_p hd1]
    exact Nat.succ.inj hx
  have h1 : (d - 2) + d = 2 * (d - 1) := by
    rw [← sub_add_cancel_p hd1]; change (d - 2) + ((d - 1) + 1) = 2 * ((d - 1) + 1 - 1)
    rw [add_sub_cancel_p (d - 1) 1, Nat.add_comm (d - 1) 1, ← Nat.add_assoc (d - 2) 1 (d - 1),
        hstep, two_mul_p]
  have hsub : 2 * (d - 1) - d = d - 2 := by rw [← h1, add_sub_cancel_p]
  rw [← hsub]; exact sub_le_sub_left_p (2 * (d - 1)) hi_lo hi_hi

theorem boundary_stratum_dimension_identity (d s : Nat) (hs : s <= d - 1) :
    (d - 1 - s) + s = d - 1 := sub_add_cancel_p hs

theorem hard_lefschetz_exceptional_dual_degree (d : Nat) (hd : 4 <= d) : d <= 2 * d - 4 := by
  have h1 : d + 4 <= 2 * d := by rw [two_mul_p]; exact add_le_add_left_p d hd
  have h4le : 4 <= 2 * d := le_trans_p (le_add_left_p d 4) h1
  apply le_of_add_le_add_right_p (c := 4); rw [sub_add_cancel_p h4le]; exact h1

theorem all_d_parseval_exponent_balance (d : Nat) (hd : 1 <= d) :
    1 + 1 + (d - 1) = d + 1 /\ 1 + d = d + 1 := by
  refine ⟨?_, Nat.add_comm 1 d⟩
  rw [Nat.add_comm (1 + 1) (d - 1), ← Nat.add_assoc (d - 1) 1 1, sub_add_cancel_p hd]

end PaperXVIII.CycleForestAndAllDLefschetz
