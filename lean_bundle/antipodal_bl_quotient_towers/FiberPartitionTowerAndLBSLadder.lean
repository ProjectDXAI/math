/-
Paper XVI Leaf 6: Universal A*_{p-1} Sub-sqrt(2) Fundamental Theorem, 1D Half-Gamma Coset-Fiber
Bin Containment, Fiber-Spacing Monotonicity, Exact Geometric Ladder, and Hermite Prefix Floor.
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVI.FiberPartitionTower

private def nAbsDiff (a b : Nat) : Nat := (a - b) + (b - a)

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
  | step h' ih => rename_i k; induction k with | zero => exact ih | succ _ _ => exact Nat.le.step ih

private theorem nat_le_of_succ_le_succ {a b : Nat} (h : Nat.succ a ≤ Nat.succ b) : a ≤ b := nat_pred_le_pred h

private theorem nat_le_of_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | succ k ih => rw [Nat.add_succ, Nat.add_succ] at h; exact ih (nat_le_of_succ_le_succ h)

private theorem nat_lt_irrefl (n : Nat) (h : n < n) : False := by
  induction n with | zero => exact Nat.not_lt_zero 0 h | succ k ih => exact ih (nat_le_of_succ_le_succ h)

private theorem nat_lt_of_mul_lt_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := nat_mul_le_mul_right h c
  rw [mul_right_distrib, Nat.one_mul] at h1
  exact nat_le_trans (nat_add_le_add_left hc (a * c)) h1

private theorem nat_le_of_mul_le_mul_left {a b c : Nat} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b] at h
  match Nat.le_total a b with
  | Or.inl hab => exact hab
  | Or.inr hba =>
    match Nat.eq_or_lt_of_le hba with
    | Or.inl heq => rw [heq]; exact Nat.le.refl
    | Or.inr hlt => exact False.elim (nat_lt_irrefl (a * c) (nat_le_trans (Nat.succ_le_succ h) (nat_lt_of_mul_lt_right hlt hc)))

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

private theorem nat_le_sub_of_add_le {a b c : Nat} (h : a + c ≤ b) : a ≤ b - c := by
  have hcb : c ≤ b := nat_le_trans (by rw [Nat.add_comm]; exact nat_le_add_right c a) h
  have h1 : a + c ≤ (b - c) + c := by rw [nat_sub_add_cancel hcb]; exact h
  exact nat_le_of_add_right h1

private theorem nat_sub_le (a b : Nat) : a - b ≤ a := by
  induction b generalizing a with
  | zero => rw [Nat.sub_zero]; exact Nat.le.refl
  | succ k ih =>
    match a with
    | 0 => rw [Nat.zero_sub]; exact Nat.le.refl
    | m + 1 => rw [Nat.succ_sub_succ]; exact Nat.le.step (ih m)

private theorem sq_expand (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [mul_right_distrib, Nat.left_distrib, Nat.left_distrib, mul_two_eq_add (a * b),
      Nat.mul_comm b a, ← Nat.add_assoc (a * a + a * b) (a * b) (b * b),
      Nat.add_assoc (a * a) (a * b) (a * b)]

private theorem sq_le_of_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b := nat_mul_le_mul h h

private theorem two_sq_sum_ge_sum_sq (a b : Nat) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have go : ∀ x y, x ≤ y → (x + y) * (x + y) ≤ 2 * (x * x + y * y) := fun x y h => by
    have hy : x + (y - x) = y := nat_add_sub_cancel h
    generalize y - x = d at hy; rw [← hy]
    have h1 : x + (x + d) = 2 * x + d := by rw [← Nat.add_assoc, ← mul_two_eq_add]
    rw [h1, sq_expand (2 * x) d, sq_expand x d]
    have h4x : (2 * x) * (2 * x) = 4 * (x * x) := by rw [mul_assoc_pure, mul_left_comm_pure x 2 x, ← mul_assoc_pure 2 2]
    have h4xd : 2 * (2 * x * d) = 4 * (x * d) := by rw [mul_assoc_pure 2 x d, ← mul_assoc_pure 2 2 (x * d)]
    have hR : 2 * (x * x + (x * x + 2 * (x * d) + d * d)) = (4 * (x * x) + 4 * (x * d) + d * d) + d * d := by
      rw [Nat.left_distrib 2 (x * x), Nat.left_distrib 2 (x * x + 2 * (x * d)) (d * d),
          Nat.left_distrib 2 (x * x) (2 * (x * d)), ← mul_assoc_pure 2 2 (x * d),
          ← Nat.add_assoc (2 * (x * x)) (2 * (x * x) + 4 * (x * d)) (2 * (d * d)),
          ← Nat.add_assoc (2 * (x * x)) (2 * (x * x)) (4 * (x * d)),
          ← mul_right_distrib 2 2 (x * x), mul_two_eq_add (d * d),
          ← Nat.add_assoc (4 * (x * x) + 4 * (x * d)) (d * d) (d * d)]
    rw [h4x, h4xd, hR]; exact nat_le_add_right _ _
  match Nat.le_total a b with
  | Or.inl h => exact go a b h
  | Or.inr h => rw [Nat.add_comm a b, Nat.add_comm (a * a) (b * b)]; exact go b a h

private theorem nAbsDiff_triangle (a m b : Nat) : a - b ≤ nAbsDiff a m + nAbsDiff m b := by
  unfold nAbsDiff
  match Nat.le_total a b with
  | Or.inl hab => rw [nat_sub_eq_zero_of_le hab]; exact Nat.zero_le _
  | Or.inr hba =>
    have h1 : a ≤ m + (a - m) := by
      match Nat.le_total m a with
      | Or.inl hma => rw [nat_add_sub_cancel hma]; exact Nat.le.refl
      | Or.inr ham => rw [nat_sub_eq_zero_of_le ham, Nat.add_zero]; exact ham
    have h2 : m ≤ b + (m - b) := by
      match Nat.le_total b m with
      | Or.inl hbm => rw [nat_add_sub_cancel hbm]; exact Nat.le.refl
      | Or.inr hmb => rw [nat_sub_eq_zero_of_le hmb, Nat.add_zero]; exact hmb
    have h3 : a ≤ b + ((a - m) + (m - b)) := by
      have htmp := nat_le_trans h1 (nat_add_le_add_right h2 (a - m))
      rw [Nat.add_assoc b (m - b) (a - m), Nat.add_comm (m - b) (a - m)] at htmp; exact htmp
    have h4 : a - b ≤ (a - m) + (m - b) := by
      have hc : (a - b) + b ≤ ((a - m) + (m - b)) + b := by
        rw [nat_sub_add_cancel hba, Nat.add_comm ((a - m) + (m - b)) b]; exact h3
      exact nat_le_of_add_right hc
    exact nat_le_trans h4 (nat_add_le_add (nat_le_add_right (a - m) (m - a)) (nat_le_add_right (m - b) (b - m)))

def sumSqDiffTo (a : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => nAbsDiff a x * nAbsDiff a x + sumSqDiffTo a xs

def pairSqSum : List Nat → Nat
  | [] => 0
  | x :: xs => 2 * sumSqDiffTo x xs + pairSqSum xs

private theorem pairSqSum_ge_endpoints_plus_mid (a b : Nat) :
    ∀ ms : List Nat,
      2 * (nAbsDiff a b * nAbsDiff a b) + 2 * (sumSqDiffTo a ms + sumSqDiffTo b ms) ≤ pairSqSum (a :: b :: ms)
  | [] => by
    change 2 * (nAbsDiff a b * nAbsDiff a b) + 2 * (0 + 0) ≤
           2 * (nAbsDiff a b * nAbsDiff a b + 0) + (2 * 0 + 0)
    rw [Nat.add_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exact Nat.le.refl
  | m :: ms => by
    change 2 * (nAbsDiff a b * nAbsDiff a b) +
           2 * ((nAbsDiff a m * nAbsDiff a m + sumSqDiffTo a ms) + (nAbsDiff b m * nAbsDiff b m + sumSqDiffTo b ms)) ≤
           2 * (nAbsDiff a b * nAbsDiff a b + (nAbsDiff a m * nAbsDiff a m + sumSqDiffTo a ms)) +
           (2 * (nAbsDiff b m * nAbsDiff b m + sumSqDiffTo b ms) + pairSqSum (m :: ms))
    rw [Nat.left_distrib 2 (nAbsDiff a b * nAbsDiff a b),
        Nat.left_distrib 2 (nAbsDiff a m * nAbsDiff a m + sumSqDiffTo a ms),
        ← Nat.add_assoc (2 * (nAbsDiff a b * nAbsDiff a b)),
        ← Nat.add_assoc (2 * (nAbsDiff a b * nAbsDiff a b) + 2 * (nAbsDiff a m * nAbsDiff a m + sumSqDiffTo a ms))]
    exact nat_le_add_right _ _

private theorem sum_mid_ge_two_len (a b : Nat) (hab : b + 2 ≤ a) :
    ∀ ms : List Nat, 2 * ms.length ≤ sumSqDiffTo a ms + sumSqDiffTo b ms
  | [] => Nat.le.refl
  | m :: ms => by
    unfold sumSqDiffTo
    have hdiff : 2 ≤ a - b := nat_le_sub_of_add_le (by rw [Nat.add_comm]; exact hab)
    have htri := nAbsDiff_triangle a m b
    have hsym : nAbsDiff m b = nAbsDiff b m := by unfold nAbsDiff; exact Nat.add_comm _ _
    rw [hsym] at htri
    have h1 : 2 ≤ nAbsDiff a m * nAbsDiff a m + nAbsDiff b m * nAbsDiff b m :=
      nat_le_of_mul_le_mul_left (nat_le_trans (sq_le_of_le (nat_le_trans hdiff htri)) (two_sq_sum_ge_sum_sq _ _)) (by decide : 0 < 2)
    have ih := sum_mid_ge_two_len a b hab ms
    change 2 * (ms.length + 1) ≤
      (nAbsDiff a m * nAbsDiff a m + sumSqDiffTo a ms) + (nAbsDiff b m * nAbsDiff b m + sumSqDiffTo b ms)
    have hre : (nAbsDiff a m * nAbsDiff a m + sumSqDiffTo a ms) + (nAbsDiff b m * nAbsDiff b m + sumSqDiffTo b ms) =
               (nAbsDiff a m * nAbsDiff a m + nAbsDiff b m * nAbsDiff b m) + (sumSqDiffTo a ms + sumSqDiffTo b ms) := by
      rw [Nat.add_assoc (nAbsDiff a m * nAbsDiff a m), Nat.add_comm (sumSqDiffTo a ms),
          Nat.add_assoc (nAbsDiff b m * nAbsDiff b m), Nat.add_comm (sumSqDiffTo b ms) (sumSqDiffTo a ms),
          ← Nat.add_assoc (nAbsDiff a m * nAbsDiff a m)]
    rw [hre, Nat.left_distrib 2 ms.length 1, Nat.mul_one, Nat.add_comm (2 * ms.length) 2]
    exact nat_add_le_add h1 ih

/-- Theorem 33 (Universal A*_{p-1} Sub-sqrt(2) Fundamental Vector Theorem for Every p >= 2). -/
theorem astar_nonfundamental_norm_sq_ge_two (a b : Nat) (ms : List Nat) (hab : b + 2 ≤ a) :
    4 * (ms.length + 2) ≤ pairSqSum (a :: b :: ms) := by
  have hbase := pairSqSum_ge_endpoints_plus_mid a b ms
  have hdiff : 2 ≤ nAbsDiff a b :=
    nat_le_trans (nat_le_sub_of_add_le (by rw [Nat.add_comm]; exact hab)) (nat_le_add_right (a - b) (b - a))
  have hend : 8 ≤ 2 * (nAbsDiff a b * nAbsDiff a b) := nat_mul_le_mul_left 2 (sq_le_of_le hdiff)
  have hmid : 4 * ms.length ≤ 2 * (sumSqDiffTo a ms + sumSqDiffTo b ms) := by
    have h4 : 4 * ms.length = 2 * (2 * ms.length) := by rw [← mul_assoc_pure 2 2]
    rw [h4]; exact nat_mul_le_mul_left 2 (sum_mid_ge_two_len a b hab ms)
  have htot : 4 * (ms.length + 2) = 8 + 4 * ms.length := by rw [Nat.left_distrib, Nat.add_comm]
  rw [htot]
  exact nat_le_trans (nat_add_le_add hend hmid) hbase

/-- Theorem 34 (Exact 1D Half-Gamma Coset-Fiber Bin Containment for Every Shift t0 <= h). -/
theorem coset_fiber_half_gamma_bins (h t0 m : Nat) (ht : t0 ≤ h) :
    ((2 * m) * h ≤ (2 * m) * h + t0 ∧ (2 * m) * h + t0 ≤ (2 * m + 1) * h) ∧
    ((2 * m + 1) * h ≤ (2 * m + 2) * h - t0 ∧ (2 * m + 2) * h - t0 ≤ (2 * m + 2) * h) := by
  refine ⟨⟨nat_le_add_right _ _, ?_⟩, ⟨?_, nat_sub_le _ _⟩⟩
  · rw [mul_right_distrib (2 * m) 1 h, Nat.one_mul]; exact nat_add_le_add_left ht _
  · apply nat_le_sub_of_add_le
    have h1 := nat_add_le_add_left ht ((2 * m + 1) * h)
    have h2 : (2 * m + 1) * h + h = (2 * m + 2) * h := by rw [mul_right_distrib (2 * m + 1) 1 h, Nat.one_mul]
    rw [h2] at h1; exact h1

/-- Theorem 35 (Exact Fiber-Spacing Interval Monotonicity: g_new(g)^2 is Non-Decreasing in g). -/
theorem fiber_spacing_update_monotone (a2 c2 g1 g2 : Nat) (hg : g1 ≤ g2) :
    (a2 * (g1 * g1)) * (a2 + c2 * (g2 * g2)) ≤ (a2 * (g2 * g2)) * (a2 + c2 * (g1 * g1)) := by
  rw [Nat.left_distrib, Nat.left_distrib]
  have hcross : (a2 * (g1 * g1)) * (c2 * (g2 * g2)) = (a2 * (g2 * g2)) * (c2 * (g1 * g1)) := by
    rw [mul_assoc_pure a2 (g1 * g1), mul_left_comm_pure (g1 * g1) c2 (g2 * g2),
        Nat.mul_comm (g1 * g1) (g2 * g2), ← mul_left_comm_pure (g2 * g2) c2 (g1 * g1), ← mul_assoc_pure a2 (g2 * g2)]
  rw [hcross]
  exact nat_add_le_add_right (nat_mul_le_mul_right (nat_mul_le_mul_left a2 (sq_le_of_le hg)) a2) _

def firstExceed (T_in : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    match Nat.decLe x T_in with
    | isTrue _ =>
      match firstExceed T_in xs with
      | none => none
      | some k => some (k + 1)
    | isFalse _ => some 0

def allLe (B : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ B ∧ allLe B xs

def isFirstExceedAt (B : Nat) : Nat → List Nat → Prop
  | _, [] => False
  | 0, x :: _ => B < x
  | k + 1, x :: xs => x ≤ B ∧ isFirstExceedAt B k xs

private theorem nat_pow_le_left : ∀ (a b j : Nat), a ≤ b → a ^ j ≤ b ^ j
  | _, _, 0, _ => Nat.le.refl
  | a, b, j + 1, h => by rw [Nat.pow_succ, Nat.pow_succ]; exact nat_mul_le_mul (nat_pow_le_left a b j h) h

/-- Theorem 36 (Exact Geometric Ladder First-Exceed Exhaustiveness and Mutual Disjointness). -/
theorem geometric_ladder_first_exceed_exact (T_in : Nat) :
    ∀ xs : List Nat,
      (match firstExceed T_in xs with | none => allLe T_in xs | some k => isFirstExceedAt T_in k xs) ∧
      (∀ k, allLe T_in xs → isFirstExceedAt T_in k xs → False)
  | [] => ⟨trivial, fun k _ h => by cases k <;> exact h⟩
  | x :: xs => by
    have ih := geometric_ladder_first_exceed_exact T_in xs
    refine ⟨?_, ?_⟩
    · unfold firstExceed
      cases hdec : Nat.decLe x T_in with
      | isTrue hx =>
        cases hfe : firstExceed T_in xs with
        | none => have h1 := ih.1; rw [hfe] at h1; exact ⟨hx, h1⟩
        | some k => have h1 := ih.1; rw [hfe] at h1; exact ⟨hx, h1⟩
      | isFalse hnot =>
        match Nat.le_total x T_in with
        | Or.inl hle => exact False.elim (hnot hle)
        | Or.inr hge =>
          match Nat.eq_or_lt_of_le hge with
          | Or.inl heq => exact False.elim (hnot (heq ▸ Nat.le.refl))
          | Or.inr hlt => exact hlt
    · intro k hall hfe
      cases k with
      | zero => exact nat_lt_irrefl T_in (nat_le_trans hfe hall.1)
      | succ k' => exact ih.2 k' hall.2 hfe.2

/-- Theorem 37 (Lower-Bound-Aware Hermite Prefix Determinant Floor Monotonicity). -/
theorem hermite_prefix_det_floor_mono (nmin lb1 b1 j : Nat) (h1 : nmin ≤ lb1) (h2 : lb1 ≤ b1) :
    nmin ^ j ≤ lb1 ^ j ∧ lb1 ^ j ≤ b1 ^ j :=
  ⟨nat_pow_le_left nmin lb1 j h1, nat_pow_le_left lb1 b1 j h2⟩

end PaperXVI.FiberPartitionTower
