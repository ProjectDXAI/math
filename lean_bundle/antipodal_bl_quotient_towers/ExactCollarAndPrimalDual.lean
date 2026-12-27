/-
Paper XVI Leaf 4: Primal-Dual Orthogonal-Complement Rank & Envelope, r = 13..18 Packing Budgets,
Exact-Collar HKZ Cylinder Floor, Separable Product Dominance, and Radial Shell-Hit Monotonicity.
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVI.ExactCollarAndPrimalDual

private def nMin (a b : Nat) : Nat :=
  match Nat.decLe a b with
  | isTrue _ => a
  | isFalse _ => b

private def npow (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * npow a n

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

private theorem nat_le_of_eq {a b : Nat} (h : a = b) : a ≤ b := h ▸ Nat.le.refl

private theorem sq_expand (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [mul_right_distrib, Nat.left_distrib, Nat.left_distrib, mul_two_eq_add (a * b),
      Nat.mul_comm b a, ← Nat.add_assoc (a * a + a * b) (a * b) (b * b),
      Nat.add_assoc (a * a) (a * b) (a * b)]

private theorem sq_le_of_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b := nat_mul_le_mul h h

/-- Theorem 21 (Primal-Dual Orthogonal-Complement Rank Conservation and Min-Envelope Soundness). -/
theorem primal_dual_rank_conservation_and_min_envelope (r c N U_du U_pr : Nat)
    (hc : c ≤ r - 1) (hr : 1 ≤ r) (h_du : N ≤ U_du) (h_pr : N ≤ U_pr) :
    (r - 1 - c) + c + 1 = r ∧ N ≤ nMin U_du U_pr := by
  constructor
  · rw [nat_sub_add_cancel hc]; exact nat_sub_add_cancel hr
  · unfold nMin
    cases Nat.decLe U_du U_pr with
    | isTrue _ => exact h_du
    | isFalse _ => exact h_pr

/-- Theorem 22 (Exact 128-Bit Alphabet Packing Certificates M^r <= 2^128 < (M+1)^r for r = 13..18). -/
theorem secp256k1_r13_to_r18_box_budget_cert :
    (920 ^ 13 ≤ 2 ^ 128 ∧ 2 ^ 128 < 921 ^ 13) ∧
    (565 ^ 14 ≤ 2 ^ 128 ∧ 2 ^ 128 < 566 ^ 14) ∧
    (370 ^ 15 ≤ 2 ^ 128 ∧ 2 ^ 128 < 371 ^ 15) ∧
    (256 ^ 16 = 2 ^ 128) ∧
    (184 ^ 17 ≤ 2 ^ 128 ∧ 2 ^ 128 < 185 ^ 17) ∧
    (138 ^ 18 ≤ 2 ^ 128 ∧ 2 ^ 128 < 139 ^ 18) :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
   by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Theorem 23 (Exact-Collar HKZ Cylinder Minimum-Radius Floor: 4*(R^2 - z^2) >= 3*R^2 for 2z <= R). -/
theorem exact_collar_hkz_t_floor (R z : Nat) (hz : 2 * z ≤ R) :
    3 * (R * R) ≤ 4 * (R * R - z * z) := by
  have h4z : 4 * (z * z) ≤ R * R := by
    have hsq := sq_le_of_le hz
    have heq : (2 * z) * (2 * z) = 4 * (z * z) := by
      rw [mul_assoc_pure, mul_left_comm_pure z 2 z, ← mul_assoc_pure 2 2]
    rw [heq] at hsq; exact hsq
  have hz_le : z * z ≤ R * R := by
    have h1 : 1 * (z * z) ≤ 4 * (z * z) := nat_mul_le_mul_right (by decide : 1 ≤ 4) (z * z)
    rw [Nat.one_mul] at h1
    exact nat_le_trans h1 h4z
  have hmul_sub : 4 * (R * R - z * z) + 4 * (z * z) = 4 * (R * R) := by
    rw [← Nat.left_distrib, nat_sub_add_cancel hz_le]
  have hcmp : 3 * (R * R) + 4 * (z * z) ≤ 4 * (R * R) := by
    have h4 : 4 * (R * R) = 3 * (R * R) + R * R := by rw [Nat.succ_mul 3]
    rw [h4]; exact nat_add_le_add_left h4z (3 * (R * R))
  rw [← hmul_sub] at hcmp
  exact nat_le_of_add_right hcmp

/-- Theorem 24 (Exact-Collar Volume Ratio Power Monotonicity for Arbitrary Dimension d). -/
theorem exact_collar_ratio_pow_mono (a1 a2 b1 b2 : Nat) (ha : a1 ≤ a2) (hb : b2 ≤ b1) :
    ∀ d : Nat, npow a1 d * npow b2 d ≤ npow a2 d * npow b1 d
  | 0 => Nat.le.refl
  | d + 1 => by
    have ih := exact_collar_ratio_pow_mono a1 a2 b1 b2 ha hb d
    change (a1 * npow a1 d) * (b2 * npow b2 d) ≤ (a2 * npow a2 d) * (b1 * npow b1 d)
    have hL : (a1 * npow a1 d) * (b2 * npow b2 d) = (a1 * b2) * (npow a1 d * npow b2 d) := by
      rw [mul_assoc_pure a1, mul_left_comm_pure (npow a1 d) b2, ← mul_assoc_pure a1 b2]
    have hR : (a2 * npow a2 d) * (b1 * npow b1 d) = (a2 * b1) * (npow a2 d * npow b1 d) := by
      rw [mul_assoc_pure a2, mul_left_comm_pure (npow a2 d) b1, ← mul_assoc_pure a2 b1]
    rw [hL, hR]
    exact nat_mul_le_mul (nat_mul_le_mul ha hb) ih

/-- Theorem 25 (Separable Independent Product Lower Bound Strictly Dominates Union Bound). -/
theorem separable_product_beats_union_bound (S pz py : Nat) (hz : pz ≤ S) (hy : py ≤ S) :
    S * ((pz + py) - S) ≤ pz * py := by
  match Nat.le_total (pz + py) S with
  | Or.inl hle => rw [nat_sub_eq_zero_of_le hle, Nat.mul_zero]; exact Nat.zero_le _
  | Or.inr hge =>
    have h1 : (S - pz) * py + pz * py = S * py := by rw [← mul_right_distrib, nat_sub_add_cancel hz]
    have h2 : (S - pz) * (S - py) + (S - pz) * py = (S - pz) * S := by rw [← Nat.left_distrib, nat_sub_add_cancel hy]
    have h3 : (S - pz) * S + pz * S = S * S := by rw [← mul_right_distrib, nat_sub_add_cancel hz]
    have hexp : S * pz + S * py + (S - pz) * (S - py) = pz * py + S * S := by
      have hc : S * pz + S * py + (S - pz) * (S - py) + (S - pz) * py = pz * py + S * S + (S - pz) * py := by
        rw [Nat.add_assoc (S * pz + S * py), h2, Nat.add_assoc (S * pz) (S * py),
            Nat.add_comm (S * py) ((S - pz) * S), ← Nat.add_assoc (S * pz),
            Nat.mul_comm S pz, Nat.add_comm (pz * S) ((S - pz) * S), h3, Nat.add_comm (S * S) (S * py)]
        rw [Nat.add_assoc (pz * py) (S * S), Nat.add_comm (S * S) ((S - pz) * py),
            ← Nat.add_assoc (pz * py), Nat.add_comm (pz * py) ((S - pz) * py), h1]
      exact nat_le_antisymm (nat_le_of_add_right (nat_le_of_eq hc)) (nat_le_of_add_right (nat_le_of_eq hc.symm))
    have h_key : S * (pz + py) ≤ pz * py + S * S := by rw [Nat.left_distrib, ← hexp]; exact nat_le_add_right _ _
    have hmul : S * ((pz + py) - S) + S * S = S * (pz + py) := by rw [← Nat.left_distrib, nat_sub_add_cancel hge]
    rw [← hmul] at h_key
    exact nat_le_of_add_right h_key

/-- Theorem 26 (Radial-Shift Shell-Hit Upper-Threshold Monotonicity in Y >= R). -/
theorem radial_shell_hit_monotone_in_Y (R Y u Dy Q : Nat)
    (hRY : R ≤ Y) (hu : u ≤ Dy)
    (hR : (R + u) * (R + u) + Q ≤ (R + Dy) * (R + Dy)) :
    (Y + u) * (Y + u) + Q ≤ (Y + Dy) * (Y + Dy) := by
  have hd : R + (Y - R) = Y := nat_add_sub_cancel hRY
  generalize Y - R = del at hd
  rw [← hd]
  have h1 : (R + del + u) * (R + del + u) = (R + u) * (R + u) + 2 * ((R + u) * del) + del * del := by
    rw [Nat.add_assoc R del u, Nat.add_comm del u, ← Nat.add_assoc R u del]; exact sq_expand (R + u) del
  have h2 : (R + del + Dy) * (R + del + Dy) = (R + Dy) * (R + Dy) + 2 * ((R + Dy) * del) + del * del := by
    rw [Nat.add_assoc R del Dy, Nat.add_comm del Dy, ← Nat.add_assoc R Dy del]; exact sq_expand (R + Dy) del
  rw [h1, h2]
  have hcross := nat_mul_le_mul_left 2 (nat_mul_le_mul_right (nat_add_le_add_left hu R) del)
  have hre : (R + u) * (R + u) + 2 * ((R + u) * del) + del * del + Q =
             ((R + u) * (R + u) + Q) + (2 * ((R + u) * del) + del * del) := by
    rw [Nat.add_assoc ((R + u) * (R + u) + 2 * ((R + u) * del)), Nat.add_comm (del * del) Q,
        ← Nat.add_assoc, Nat.add_assoc ((R + u) * (R + u)) (2 * ((R + u) * del)) Q,
        Nat.add_comm (2 * ((R + u) * del)) Q, ← Nat.add_assoc, Nat.add_assoc]
  rw [hre, Nat.add_assoc ((R + Dy) * (R + Dy))]
  exact nat_add_le_add hR (nat_add_le_add_right hcross (del * del))

end PaperXVI.ExactCollarAndPrimalDual
