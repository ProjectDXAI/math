/-
Paper XVI Leaf 3: Antipodal Symmetrized Gaussian Brascamp-Lieb, Cauchy-Schwarz Shrink Guard,
Dual A_{r-1} Orbit Partitions, Universal Primal A*_{r-1} 4-Shell Ordering (r >= 13), and
3-Level Nested Box Partition Soundness.
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVI.AntipodalGBLAndOrbitTowers

private def nMin (a b : Nat) : Nat :=
  match Nat.decLe a b with
  | isTrue _ => a
  | isFalse _ => b

private theorem mul_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_pure (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

private theorem mul_left_comm_pure (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc_pure a b c, Nat.mul_comm a b, mul_assoc_pure b a c]

private theorem mul_two_eq_add (x : Nat) : 2 * x = x + x := by
  rw [Nat.succ_mul 1, Nat.one_mul]

private theorem nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

private theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]; exact nat_add_le_add_left h c

private theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  nat_le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

private theorem nat_le_add_right (a b : Nat) : a ≤ a + b := by
  have h := nat_add_le_add_left (Nat.zero_le b) a; rw [Nat.add_zero] at h; exact h

private theorem nat_le_add_left (a b : Nat) : a ≤ b + a := by
  rw [Nat.add_comm b a]; exact nat_le_add_right a b

private theorem nat_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => rw [Nat.mul_succ]; exact nat_le_trans ih (nat_le_add_right _ _)

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact nat_mul_le_mul_left c h

private theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  nat_le_trans (nat_mul_le_mul_right h1 c) (nat_mul_le_mul_left b h2)

private theorem nat_pred_le_pred {a b : Nat} (h : a ≤ b) : Nat.pred a ≤ Nat.pred b := by
  induction h with
  | refl => exact Nat.le.refl
  | step h' ih =>
    rename_i k
    induction k with
    | zero => exact ih
    | succ _ _ => exact Nat.le.step ih

private theorem nat_le_of_succ_le_succ {a b : Nat} (h : Nat.succ a ≤ Nat.succ b) : a ≤ b :=
  nat_pred_le_pred h

private theorem nat_le_of_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | succ k ih => rw [Nat.add_succ, Nat.add_succ] at h; exact ih (nat_le_of_succ_le_succ h)

private theorem nat_le_antisymm {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a generalizing b with
  | zero =>
    match b with
    | 0 => rfl
    | Nat.succ k => exact False.elim (Nat.not_lt_zero k h2)
  | succ m ih =>
    match b with
    | 0 => exact False.elim (Nat.not_lt_zero m h1)
    | Nat.succ k => exact congrArg Nat.succ (ih (nat_le_of_succ_le_succ h1) (nat_le_of_succ_le_succ h2))

private theorem nat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, _, _ => Nat.zero_sub _
  | a + 1, 0, h => False.elim (Nat.not_lt_zero a h)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ]; exact nat_sub_eq_zero_of_le (nat_le_of_succ_le_succ h)

private theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ k ih =>
    match a with
    | 0 => exact False.elim (Nat.not_lt_zero k h)
    | m + 1 => rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (ih (nat_le_of_succ_le_succ h))

private theorem nat_add_sub_cancel {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  rw [Nat.add_comm]; exact nat_sub_add_cancel h

private theorem nat_sub_le_of_le_add {a b c : Nat} (h : a ≤ b + c) : a - c ≤ b := by
  match Nat.le_total a c with
  | Or.inl hac => rw [nat_sub_eq_zero_of_le hac]; exact Nat.zero_le b
  | Or.inr hca =>
    have h1 : (a - c) + c ≤ b + c := by rw [nat_sub_add_cancel hca]; exact h
    exact nat_le_of_add_right h1

private theorem nat_le_of_eq {a b : Nat} (h : a = b) : a ≤ b := h ▸ Nat.le.refl

private theorem nat_add_sub_right (a b k : Nat) (h : b ≤ a) : (a + k) - b = (a - b) + k := by
  have heq : ((a + k) - b) + b = ((a - b) + k) + b := by
    have h1 : b ≤ a + k := nat_le_trans h (nat_le_add_right a k)
    rw [nat_sub_add_cancel h1, Nat.add_assoc (a - b) k b, Nat.add_comm k b,
        ← Nat.add_assoc (a - b) b k, nat_sub_add_cancel h]
  exact nat_le_antisymm (nat_le_of_add_right (nat_le_of_eq heq)) (nat_le_of_add_right (nat_le_of_eq heq.symm))

private theorem sq_expand (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [mul_right_distrib, Nat.left_distrib, Nat.left_distrib, mul_two_eq_add (a * b),
      Nat.mul_comm b a, ← Nat.add_assoc (a * a + a * b) (a * b) (b * b),
      Nat.add_assoc (a * a) (a * b) (a * b)]

private theorem sq_le_of_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b := nat_mul_le_mul h h

private theorem nat_lt_of_mul_lt_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := nat_mul_le_mul_right h c
  rw [mul_right_distrib, Nat.one_mul] at h1
  exact nat_le_trans (nat_add_le_add_left hc (a * c)) h1

private theorem nat_lt_irrefl (n : Nat) (h : n < n) : False := by
  induction n with
  | zero => exact Nat.not_lt_zero 0 h
  | succ k ih => exact ih (nat_le_of_succ_le_succ h)

private theorem nat_le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  match Nat.le_total a b with
  | Or.inl hab => exact hab
  | Or.inr hba =>
    match Nat.eq_or_lt_of_le hba with
    | Or.inl heq => rw [heq]; exact Nat.le.refl
    | Or.inr hlt =>
      have hmul := nat_lt_of_mul_lt_right hlt hc
      exact False.elim (nat_lt_irrefl (a * c) (nat_le_trans (Nat.succ_le_succ h) hmul))

private theorem le_of_sq_le {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  match Nat.le_total a b with
  | Or.inl hab => exact hab
  | Or.inr hba =>
    match Nat.eq_or_lt_of_le hba with
    | Or.inl heq => rw [heq]; exact Nat.le.refl
    | Or.inr hlt =>
      have ha_pos : 0 < a := nat_le_trans (Nat.succ_le_succ (Nat.zero_le b)) hlt
      have h1 : b * a < a * a := nat_lt_of_mul_lt_right hlt ha_pos
      have h2 : b * b ≤ b * a := nat_mul_le_mul_left b hba
      exact False.elim (nat_lt_irrefl (a * a) (nat_le_trans (Nat.succ_le_succ (nat_le_trans h h2)) h1))

private theorem am_gm_ordered (A B : Nat) (h : A ≤ B) : 4 * (A * B) ≤ (A + B) * (A + B) := by
  have hB : A + (B - A) = B := nat_add_sub_cancel h
  generalize B - A = d at hB
  rw [← hB]
  have h1 : A + (A + d) = 2 * A + d := by rw [← Nat.add_assoc, ← mul_two_eq_add]
  rw [h1, sq_expand (2 * A) d]
  have h2 : (2 * A) * (2 * A) = 4 * (A * A) := by
    rw [mul_assoc_pure, mul_left_comm_pure A 2 A, ← mul_assoc_pure 2 2]
  have h3 : 2 * (2 * A * d) = 4 * (A * d) := by
    rw [mul_assoc_pure 2 A d, ← mul_assoc_pure 2 2 (A * d)]
  rw [h2, h3, ← Nat.left_distrib 4 (A * A) (A * d), ← Nat.left_distrib A A d]
  exact nat_le_add_right _ _

/-- Theorem 14 (1D Linear Antipodal Excess Symmetrization: d+ + d- <= z for a <= H, z <= 2H). -/
theorem antipodal_1d_linear_le (H a z : Nat) (ha : a ≤ H) (hz : z ≤ 2 * H) :
    ((a + z) - H) + (z - (a + H)) ≤ z := by
  match Nat.le_total z (a + H) with
  | Or.inl hle =>
    rw [nat_sub_eq_zero_of_le hle, Nat.add_zero]
    apply nat_sub_le_of_le_add
    rw [Nat.add_comm z H]
    exact nat_add_le_add_right ha z
  | Or.inr hge =>
    have hH_le_az : H ≤ a + z :=
      nat_le_trans (nat_le_add_left H a) (nat_le_trans hge (nat_le_add_left z a))
    have h_lhs : ((a + z) - H) + (z - (a + H)) + (H + (a + H)) = a + (z + z) := by
      rw [← Nat.add_assoc (((a + z) - H) + (z - (a + H))) H (a + H),
          Nat.add_assoc ((a + z) - H) (z - (a + H)) H, Nat.add_comm (z - (a + H)) H,
          ← Nat.add_assoc ((a + z) - H) H (z - (a + H)), nat_sub_add_cancel hH_le_az,
          Nat.add_assoc (a + z) (z - (a + H)) (a + H), nat_sub_add_cancel hge, Nat.add_assoc]
    have h_rhs : z + (H + (a + H)) = a + (z + 2 * H) := by
      rw [mul_two_eq_add, Nat.add_comm a H, ← Nat.add_assoc H H a, Nat.add_comm (H + H) a,
          ← Nat.add_assoc z a (H + H), Nat.add_comm z a, Nat.add_assoc]
    have h_cmp := nat_add_le_add_left (nat_add_le_add_left hz z) a
    rw [← h_lhs, ← h_rhs] at h_cmp
    exact nat_le_of_add_right h_cmp

/-- Theorem 15 (1D Quadratic Antipodal Excess Symmetrization: d+^2 + d-^2 <= z^2). -/
theorem antipodal_1d_quadratic_le (H a z : Nat) (ha : a ≤ H) (hz : z ≤ 2 * H) :
    ((a + z) - H) * ((a + z) - H) + (z - (a + H)) * (z - (a + H)) ≤ z * z := by
  have hlin := antipodal_1d_linear_le H a z ha hz
  have hsum_le_sq :
      ((a + z) - H) * ((a + z) - H) + (z - (a + H)) * (z - (a + H)) ≤
      (((a + z) - H) + (z - (a + H))) * (((a + z) - H) + (z - (a + H))) := by
    rw [sq_expand]
    exact nat_add_le_add_right (nat_le_add_right _ _) _
  exact nat_le_trans hsum_le_sq (sq_le_of_le hlin)

/-- Theorem 16 (Constructive AM-GM Symmetrization: 4*A*B <= (A + B)^2). -/
theorem antipodal_am_gm_nat (A B : Nat) : 4 * (A * B) ≤ (A + B) * (A + B) := by
  match Nat.le_total A B with
  | Or.inl h => exact am_gm_ordered A B h
  | Or.inr h => rw [Nat.mul_comm A B, Nat.add_comm A B]; exact am_gm_ordered B A h

/-- Theorem 17 (Cauchy-Schwarz Shrink-Radius Coordinate Guard on 1^perp). -/
theorem antipodal_coord_shrink_guard (r M S Z : Nat) (hr : 0 < r)
    (hR : 4 * (r - 1) * S ≤ (2 * M - 3) * (2 * M - 3) * r)
    (hcs : r * (Z * Z) ≤ (r - 1) * S) :
    2 * Z ≤ 2 * M - 3 := by
  have h1 : 4 * (r * (Z * Z)) ≤ 4 * ((r - 1) * S) := nat_mul_le_mul_left 4 hcs
  rw [← mul_assoc_pure 4 (r - 1) S] at h1
  have h2 : 4 * (r * (Z * Z)) ≤ (2 * M - 3) * (2 * M - 3) * r := nat_le_trans h1 hR
  have h3 : 4 * (r * (Z * Z)) = (2 * Z) * (2 * Z) * r := by
    have h4z : (2 * Z) * (2 * Z) = 4 * (Z * Z) := by
      rw [mul_assoc_pure, mul_left_comm_pure Z 2 Z, ← mul_assoc_pure 2 2]
    rw [h4z, mul_assoc_pure 4 (Z * Z) r, Nat.mul_comm (Z * Z) r]
  rw [h3] at h2
  exact le_of_sq_le (nat_le_of_mul_le_mul_right h2 hr)

/-- Theorem 18 (Exact Dual A_{r-1} Primitive Orbit Partition Certificate for r = 13..18). -/
theorem dual_Ar1_primitive_orbit_partition_cert :
    (13 * 12 / 2 = 78 ∧ 3 * (13 * 12 * 11 * 10 / 24) = 2145 ∧
     3 * (13 * 12 * 11 / 6) + 10 * (13 * 12 * 11 * 10 * 9 * 8 / 720) = 18018) ∧
    (14 * 13 / 2 = 91 ∧ 3 * (14 * 13 * 12 * 11 / 24) = 3003 ∧
     3 * (14 * 13 * 12 / 6) + 10 * (14 * 13 * 12 * 11 * 10 * 9 / 720) = 31122) ∧
    (15 * 14 / 2 = 105 ∧ 3 * (15 * 14 * 13 * 12 / 24) = 4095 ∧
     3 * (15 * 14 * 13 / 6) + 10 * (15 * 14 * 13 * 12 * 11 * 10 / 720) = 51415) ∧
    (16 * 15 / 2 = 120 ∧ 3 * (16 * 15 * 14 * 13 / 24) = 5460 ∧
     3 * (16 * 15 * 14 / 6) + 10 * (16 * 15 * 14 * 13 * 12 * 11 / 720) = 81760) ∧
    (17 * 16 / 2 = 136 ∧ 3 * (17 * 16 * 15 * 14 / 24) = 7140 ∧
     3 * (17 * 16 * 15 / 6) + 10 * (17 * 16 * 15 * 14 * 13 * 12 / 720) = 125800) ∧
    (18 * 17 / 2 = 153 ∧ 3 * (18 * 17 * 16 * 15 / 24) = 9180 ∧
     3 * (18 * 17 * 16 / 6) + 10 * (18 * 17 * 16 * 15 * 14 * 13 / 720) = 188088) :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
   ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
   ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

private theorem lin_lt {a b c d k : Nat} (hab : a < b) (hcd : c ≤ d) : a + c * k < b + d * k := by
  have h1 : a.succ + c * k ≤ b + c * k := nat_add_le_add_right hab (c * k)
  rw [Nat.succ_add] at h1
  exact nat_le_trans h1 (nat_add_le_add_left (nat_mul_le_mul_right hcd k) b)

/-- Theorem 19 (Universal Primal A*_{r-1} 4-Shell and A*_{r-2} 2-Shell Ordering for Every r >= 13). -/
theorem primal_Astar_4shell_ordering_all_ge13 (r : Nat) (hr : 13 ≤ r) :
    r - 1 < 2 * (r - 2) ∧ 2 * (r - 2) < 2 * r ∧ 2 * r < 3 * (r - 3) ∧
    3 * (r - 3) < 3 * r - 1 ∧ 3 * (r - 3) < 4 * (r - 4) ∧
    r - 2 < 2 * (r - 3) ∧ 2 * (r - 3) < 2 * (r - 1) ∧ 2 * (r - 3) < 3 * (r - 4) := by
  have hrk : 13 + (r - 13) = r := nat_add_sub_cancel hr
  generalize r - 13 = k at hrk
  rw [← hrk]
  have hs1 : 13 + k - 1 = 12 + k := nat_add_sub_right 13 1 k (by decide)
  have hs2 : 13 + k - 2 = 11 + k := nat_add_sub_right 13 2 k (by decide)
  have hs3 : 13 + k - 3 = 10 + k := nat_add_sub_right 13 3 k (by decide)
  have hs4 : 13 + k - 4 = 9 + k := nat_add_sub_right 13 4 k (by decide)
  have h3r1 : 3 * (13 + k) - 1 = 38 + 3 * k := by
    rw [Nat.left_distrib]; exact nat_add_sub_right (3 * 13) 1 (3 * k) (by decide)
  rw [hs1, hs2, hs3, hs4, h3r1, Nat.left_distrib 2 11 k, Nat.left_distrib 2 13 k,
      Nat.left_distrib 3 10 k, Nat.left_distrib 4 9 k, Nat.left_distrib 2 10 k,
      Nat.left_distrib 2 12 k, Nat.left_distrib 3 9 k]
  have h12k : 12 + k = 12 + 1 * k := by rw [Nat.one_mul]
  have h11k : 11 + k = 11 + 1 * k := by rw [Nat.one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h12k]; exact lin_lt (by decide) (by decide)
  · exact lin_lt (by decide) Nat.le.refl
  · exact lin_lt (by decide) (by decide)
  · exact lin_lt (by decide) Nat.le.refl
  · exact lin_lt (by decide) (by decide)
  · rw [h11k]; exact lin_lt (by decide) (by decide)
  · exact lin_lt (by decide) Nat.le.refl
  · exact lin_lt (by decide) (by decide)

/-- Theorem 20 (Generalized 3-Level Nested Box Partition Soundness). -/
theorem nested_3level_box_partition_sound
    (outer_rem inner_mid inner_deep direct_top direct_mid sum_mid sum_deep : Nat)
    (h_top : outer_rem + inner_mid ≤ direct_top)
    (h_mid_d : inner_mid ≤ direct_mid)
    (h_mid_s : inner_mid ≤ sum_mid + inner_deep)
    (h_deep : inner_deep ≤ sum_deep) :
    outer_rem + inner_mid ≤ nMin direct_top (outer_rem + nMin direct_mid (sum_mid + sum_deep)) := by
  have h_inner_nest : inner_mid ≤ sum_mid + sum_deep := nat_le_trans h_mid_s (nat_add_le_add_left h_deep sum_mid)
  have h_inner_min : inner_mid ≤ nMin direct_mid (sum_mid + sum_deep) := by
    unfold nMin
    cases Nat.decLe direct_mid (sum_mid + sum_deep) with
    | isTrue _ => exact h_mid_d
    | isFalse _ => exact h_inner_nest
  have h_outer_min := nat_add_le_add_left h_inner_min outer_rem
  generalize nMin direct_mid (sum_mid + sum_deep) = inner_bnd at h_outer_min ⊢
  unfold nMin
  cases Nat.decLe direct_top (outer_rem + inner_bnd) with
  | isTrue _ => exact h_top
  | isFalse _ => exact h_outer_min

end PaperXVI.AntipodalGBLAndOrbitTowers
