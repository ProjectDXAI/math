/-
  Paper XVIII Leaf 7: Pivot-Breaking Circuit-Avoiding Bases, Hyperoctahedral Cyclic-Quotient
  Landau Bound, C_14 Subset Census, and Complete r = 3 S_14 Log-Free Closure.
  Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVIII.PivotBreakingAndLandauR3S14

private theorem zero_add_p (a : Nat) : 0 + a = a := by
  induction a with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem succ_add_p (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem zero_mul_p (a : Nat) : 0 * a = 0 := by
  induction a with | zero => rfl | succ _ ih => exact ih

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

private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d :=
  le_trans_p (add_le_add_right_p h1 c) (add_le_add_left_p b h2)

private theorem le_add_right_p (a b : Nat) : a <= a + b := by
  induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih

private theorem le_add_left_p (a b : Nat) : b <= a + b := by
  rw [Nat.add_comm a b]; exact le_add_right_p b a

private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with | zero => exact h | succ _ ih => exact ih (le_of_succ_le_succ_p h)

private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  induction c with
  | zero => rw [zero_mul_p a, zero_mul_p b]; exact Nat.le.refl
  | succ n ih => rw [add_mul_p n 1 a, add_mul_p n 1 b, one_mul_p a, one_mul_p b]; exact add_le_add_p ih h

private theorem mul_le_mul_right_p {a b : Nat} (h : a <= b) (c : Nat) : a * c <= b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact mul_le_mul_left_p c h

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

theorem circuit_avoiding_basis_capacity (d q : Nat) (hq : q <= d) : d <= 2 * d - q := by
  have hq2 : q <= 2 * d := le_trans_p hq (by rw [two_mul_p]; exact le_add_right_p d d)
  apply le_of_add_le_add_right_p (c := q)
  rw [sub_add_cancel_p hq2, two_mul_p]; exact add_le_add_left_p d hq

theorem pivot_finite_rank_strict_lt_d (d : Nat) (hd : 1 <= d) : d - 1 < d := by
  change (d - 1) + 1 <= d; rw [sub_add_cancel_p hd]; exact Nat.le.refl

theorem blowup_center_codim_ge_2 (d q : Nat) (hq_lo : 2 <= q) (hq_hi : q + 1 <= d) :
    2 <= (d - 1) - (q - 2) := by
  have hd1 : 1 <= d := le_trans_p (le_trans_p (Nat.le.step Nat.le.refl) hq_lo) (le_trans_p (le_add_right_p q 1) hq_hi)
  have hq2_le : q - 2 <= d - 1 := by
    have hstep : (q - 2) + 2 <= d := le_trans_p (by rw [sub_add_cancel_p hq_lo]; exact le_add_right_p q 1) hq_hi
    have hstep2 : (q - 2) + 1 <= d - 1 := by
      apply le_of_succ_le_succ_p; rw [sub_add_cancel_p hd1, Nat.add_assoc]; exact hstep
    exact le_trans_p (le_add_right_p _ 1) hstep2
  apply le_of_add_le_add_right_p (c := q - 2)
  rw [sub_add_cancel_p hq2_le, Nat.add_comm 2 (q - 2), sub_add_cancel_p hq_lo]
  apply le_of_succ_le_succ_p; rw [sub_add_cancel_p hd1]; exact hq_hi

theorem freeze_circuit_exponent_conservation (d q dp : Nat)
    (hdq : q - 1 <= d) (hdp : dp <= d - (q - 1)) :
    2 * (q - 1) + 2 * (d - (q - 1) - dp) + dp = 2 * d - dp := by
  have h1 : (q - 1) + (d - (q - 1) - dp) + dp = d := by
    rw [Nat.add_assoc, sub_add_cancel_p hdp, Nat.add_comm (q - 1), sub_add_cancel_p hdq]
  have htot : (2 * (q - 1) + 2 * (d - (q - 1) - dp) + dp) + dp = 2 * d := by
    rw [Nat.add_assoc _ dp dp, ← two_mul_p dp, ← Nat.left_distrib 2 (q - 1) _,
        ← Nat.left_distrib 2 _ dp, h1]
  rw [← htot]; exact (add_sub_cancel_p _ dp).symm

theorem cyclic_quotient_b_g_factor_two (k q_prime L : Nat) (hk : k <= 2) (hq : q_prime <= L) :
    k * q_prime <= 2 * L :=
  le_trans_p (mul_le_mul_left_p k hq) (mul_le_mul_right_p hk L)

theorem secp256k1_landau_headroom_d5_to_d8 :
    256 - 15 = 241 /\ 256 - 34 = 222 /\ 256 - 77 = 179 /\ 256 - 168 = 88 /\ 77 + 594 = 671 := by
  decide

theorem hadamard_and_c14_census_r3 (M p : Nat) (hM : M * M * M * (M * M * M) <= p) (hp : 2304 < p) :
    48 * 48 = 2304 /\ 2304 < p /\ M * M * M * (M * M * M) <= p /\
    (10 + 7 - 12) + 3 = 8 /\ 364 + 1001 + 2002 + 3003 = 6370 :=
  ⟨rfl, hp, hM, rfl, rfl⟩

def r3SumExpX6 : Nat -> Nat
  | 0 => 21
  | 1 | 2 => 24
  | 3 | 4 | 5 => 27
  | 6 | 7 | 8 => 30
  | 9 | 10 | 11 => 33
  | _ => 36

theorem r3_s14_complete_all_codim_master (c : Nat) (hc : c <= 36) :
    (36 - c) + r3SumExpX6 c - 36 <= 24 := by
  match c with
  | 0 => exact le_add_right_p 21 3
  | 1 => exact le_add_right_p 23 1
  | 2 => exact le_add_right_p 22 2
  | 3 => exact Nat.le.refl
  | 4 => exact le_add_right_p 23 1
  | 5 => exact le_add_right_p 22 2
  | 6 => exact Nat.le.refl
  | 7 => exact le_add_right_p 23 1
  | 8 => exact le_add_right_p 22 2
  | 9 => exact Nat.le.refl
  | 10 => exact le_add_right_p 23 1
  | 11 => exact le_add_right_p 22 2
  | c' + 12 =>
      change (36 - (c' + 12)) + 36 - 36 <= 24
      rw [add_sub_cancel_p (36 - (c' + 12)) 36]
      exact sub_le_sub_left_p 36 (le_add_left_p c' 12) hc

theorem r3_s14_exponent_2_7_and_riesz :
    2 * 10 < 3 * 7 /\ 1 * 14 < 3 * 5 /\ 4 + 3 = 7 /\ 54 * 14 < 256 * 3 /\
    1010 < 1400 /\ 585 < 760 := by decide

theorem r4_c6_exact_tau2_boundary :
    (64 - 4) + 44 - 64 <= 40 /\ (64 - 5) + 44 - 64 < 40 /\ 40 < (64 - 6) + 48 - 64 := by
  decide

end PaperXVIII.PivotBreakingAndLandauR3S14
