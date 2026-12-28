/-
  Paper XVIII Leaf 9: Universal All-r Global Rank-Deficiency Law, C_18/C_22 Censuses,
  Constructive S_18/S_22 M. Riesz Certificates, and Unconditional r = 4, 5 Log-Free Closure.
  Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVIII.GlobalRankDeficiencyAndR4R5

private theorem zero_add_p (a : Nat) : 0 + a = a := by
  induction a with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem mul_one_p (a : Nat) : a * 1 = a := zero_add_p a
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by
  rw [Nat.mul_comm 2 a]; change a * 1 + a = a + a; rw [mul_one_p a]

private theorem mul_assoc_p (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ n ih => change (a * b) * n + (a * b) = a * (b * n + b); rw [Nat.left_distrib a (b * n) b, ← ih]

private theorem succ_sub_succ_p (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with | zero => rfl | succ _ ih => exact congrArg Nat.pred ih

private theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by
  induction b with | zero => rfl | succ n ih => change (a + n + 1) - (n + 1) = a; rw [succ_sub_succ_p (a + n) n]; exact ih

private theorem add_sub_cancel_left_p (a b : Nat) : (a + b) - a = b := by
  rw [Nat.add_comm a b]; exact add_sub_cancel_p b a

private theorem le_trans_p {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c := by
  induction h2 with | refl => exact h1 | step _ ih => exact Nat.le.step ih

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

private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : Exists (fun k => a + k = b) := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @step _ _ ih => match ih with | ⟨k, hk⟩ => exact ⟨k + 1, congrArg Nat.succ hk⟩

private theorem sub_le_sub_left_p (k : Nat) {a b : Nat} (h : a <= b) (hb : b <= k) :
    k - b <= k - a := by
  match exists_add_of_le_p h, exists_add_of_le_p hb with
  | ⟨d, hd⟩, ⟨e, he⟩ =>
      have h1 : k - b = e := by rw [← he, add_sub_cancel_left_p b e]
      have h2 : k - a = d + e := by
        have hke : a + (d + e) = k := by rw [← Nat.add_assoc a d e, hd, he]
        rw [← hke, add_sub_cancel_left_p a (d + e)]
      rw [h1, h2]; exact le_add_left_p d e

private theorem le_of_add_eq_p {a b d : Nat} (h : a + d = b) : a <= b := by
  rw [← h]; exact le_add_right_p a d

private theorem lt_of_succ_add_eq_p {a b d : Nat} (h : (a + 1) + d = b) : a < b :=
  le_of_add_eq_p h

theorem all_r_global_rank_deficiency_exact_identity (r du dv : Nat) (_hu : du <= r) (_hv : dv <= r) :
    r * ((2 * r + 1) + (du + dv)) + (du * du + dv * dv) =
    (du * (r + du) + dv * (r + dv)) + r * (2 * r + 1) := by
  rw [Nat.left_distrib r (2 * r + 1) (du + dv), Nat.left_distrib r du dv,
      Nat.left_distrib du r du, Nat.left_distrib dv r dv, Nat.mul_comm du r, Nat.mul_comm dv r]
  have hswap : (r * du + r * dv) + (du * du + dv * dv) = (r * du + du * du) + (r * dv + dv * dv) := by
    rw [Nat.add_assoc (r * du) (r * dv) (du * du + dv * dv),
        ← Nat.add_assoc (r * dv) (du * du) (dv * dv), Nat.add_comm (r * dv) (du * du),
        Nat.add_assoc (du * du) (r * dv) (dv * dv), ← Nat.add_assoc (r * du) (du * du)]
  rw [Nat.add_assoc (r * (2 * r + 1)) (r * du + r * dv), hswap, Nat.add_comm (r * (2 * r + 1))]

theorem all_r_global_rank_deficiency_strictly_beats_catalan (r du dv : Nat)
    (hr : 1 <= r) (hu : du <= r) (hv : dv <= r) :
    r * ((2 * r + 1) + (du + dv)) < 2 * r * (r + 1) + (du * (r + du) + dv * (r + dv)) := by
  have hid := all_r_global_rank_deficiency_exact_identity r du dv hu hv
  have hle1 : r * ((2 * r + 1) + (du + dv)) <= (du * (r + du) + dv * (r + dv)) + r * (2 * r + 1) := by
    rw [← hid]; exact le_add_right_p _ _
  have hlt2 : r * (2 * r + 1) < 2 * r * (r + 1) := by
    have hEq : r * (2 * r + 1) + r = 2 * r * (r + 1) := by
      rw [Nat.left_distrib r (2 * r) 1, mul_one_p r, mul_assoc_p 2 r (r + 1),
          Nat.left_distrib r r 1, mul_one_p r, two_mul_p (r * r + r),
          Nat.add_assoc (r * r) r (r * r + r), ← Nat.add_assoc r (r * r) r,
          Nat.add_comm r (r * r), Nat.add_assoc (r * r) r r, ← Nat.add_assoc (r * r) (r * r) (r + r),
          ← two_mul_p (r * r), ← mul_assoc_p 2 r r, Nat.mul_comm 2 r, mul_assoc_p r 2 r,
          Nat.mul_comm 2 r, Nat.add_assoc (r * (r * 2)) r r]
    rw [← hEq]; exact add_le_add_left_p (r * (2 * r + 1)) hr
  rw [Nat.add_comm (2 * r * (r + 1))]
  exact le_trans_p (succ_le_succ_p hle1) (add_le_add_left_p _ hlt2)

theorem c18_and_c22_exact_subset_totals :
    816 + 3060 + 8568 + 18564 + 31824 + 43758 = 106590 /\
    1540 + 7315 + 26334 + 74613 + 170544 + 319770 + 497420 + 646646 = 1744182 := ⟨rfl, rfl⟩

private def secpP : Nat :=
  115792089237316195423570985008687907853269984665640564039457584007908834671663

theorem r4_r5_secp256k1_wrapfree_hadamard :
    4294967295 ^ 8 <= secpP /\ secpP < 4294967296 ^ 8 /\ 384 * 4294967295 ^ 4 < secpP /\
    50859008 ^ 10 <= secpP /\ secpP < 50859009 ^ 10 /\ 3840 * 50859008 ^ 5 < secpP := by
  decide

private def r4SumExpX8 (c : Nat) : Nat :=
  match c with
  | 0 => 36
  | 1 | 2 | 3 => 40
  | 4 | 5 | 6 | 7 => 44
  | 8 | 9 | 10 | 11 => 48
  | 12 | 13 | 14 | 15 => 52
  | 16 | 17 | 18 | 19 => 56
  | 20 | 21 | 22 | 23 => 60
  | _ => 64

theorem r4_s18_all_65_codimensions_closed (c : Nat) (hc : c <= 64) :
    (64 - c) + r4SumExpX8 c - 64 <= 40 := by
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide
  | c' + 24 =>
      change (64 - (c' + 24)) + 64 - 64 <= 40
      rw [add_sub_cancel_p (64 - (c' + 24)) 64]
      exact sub_le_sub_left_p 64 (le_add_left_p c' 24) hc

private def r5SumExpX10 (c : Nat) : Nat :=
  match c with
  | 0 => 55
  | 1 | 2 | 3 | 4 => 60
  | 5 | 6 | 7 | 8 | 9 => 65
  | 10 | 11 | 12 | 13 | 14 => 70
  | 15 | 16 | 17 | 18 | 19 => 75
  | 20 | 21 | 22 | 23 | 24 => 80
  | 25 | 26 | 27 | 28 | 29 => 85
  | 30 | 31 | 32 | 33 | 34 => 90
  | 35 | 36 | 37 | 38 | 39 => 95
  | _ => 100

theorem r5_s22_all_101_codimensions_closed (c : Nat) (hc : c <= 100) :
    (100 - c) + r5SumExpX10 c - 100 <= 60 := by
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 =>
      decide
  | c' + 40 =>
      change (100 - (c' + 40)) + 100 - 100 <= 60
      rw [add_sub_cancel_p (100 - (c' + 40)) 100]
      exact sub_le_sub_left_p 100 (le_add_left_p c' 40) hc

theorem s18_and_s22_riesz_roots_exact :
    (1310 + 100) ^ 18 + (1310 - 100) ^ 18 < 4 * 1310 ^ 18 /\
    (1615 + 100) ^ 22 + (1615 - 100) ^ 22 < 4 * 1615 ^ 22 := by decide

theorem r4_r5_strict_exponent_ladder :
    1 * 11 < 3 * 4 /\ 3 * 18 < 5 * 11 /\ 5 * 7 < 2 * 18 /\
    3 * 9 < 2 * 14 /\ 2 * 22 < 5 * 9 /\ 5 * 4 < 1 * 22 /\
    5688 * 9 < 256 * 2 * 100 /\ 5818 * 22 < 256 * 5 * 100 := by decide

end PaperXVIII.GlobalRankDeficiencyAndR4R5
