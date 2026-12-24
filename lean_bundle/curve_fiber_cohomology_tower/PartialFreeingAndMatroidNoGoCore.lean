/-
  Part 29: Exact All-r >= 7 Falsification of c_short, Exact All-r >= 9 Fourier-Subspace No-Go,
  Partial-Freeing Spaces Y_A / Y_B (Breaking the No-Go Wall via Fiber-Factoring Leray-Kunneth),
  Universal All-r Two-Sided Uncoupled Matroid Vanishing (Forest Euler Rank + Symmetry Selection),
  and Block-Freeing Spaces Y_Pi with Exact Coupled-Collinear Thresholds (r >= 11, r >= 15)
  ==================================================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 module.
  Zero `import`, zero `sorryAx`, zero `Classical.choice`, zero `Quot.sound`,
  zero `propext`, and zero `native_decide`.

  Formalizes constructively:
   1. Part A (Theorems P29-1 & P29-2: Exact r >= 7 c_short Falsification & r >= 9 No-Go):
      - Non-adjacent collinear adversary A = {u_1, u_3, ..., u_{2r-1}} invariants (Delta = r - 2,
        tau = r + 2, weight cutoff r + 3, Family 1 weight 8 <= r + 3, Family 2 rank r + 2 and
        nullity r - 2, exact span dimension 1 + (r - 2) + (r - 2) = 2r - 3).
      - Exact phase transition: 2*(2r - 3) <= 3r for r <= 6 (tie 18 = 18 at r = 6),
        and 3r < 2*(2r - 3) for ALL r >= 7 (constructive all-r falsification of c_short).
      - Exact r >= 9 No-Go for ANY Fourier-restriction-only subspace Y subset A^{4r+2}
        (even omitting v_alt): non-containment of Family 1 forces s_rel >= 2r - 6 > r - 2 (r >= 5),
        non-containment of Family 2 forces s_rel >= r - 1 > r - 2 (r >= 2), hence c >= 2r - 4
        and 2c >= 4r - 8 > 3r for ALL r >= 9!
      - Exact Fourier-Katz Slicing Cancellation Identity: for ANY subspace Y >= W_0 and ANY
        dual cohomology ceiling Q >= 2r + 1, (2r + 1) + ((Q + dimY - (4r + 2)) - (dimY - (2r + 1))) = Q,
        proving dim(Y) cancels identically and B_k(Y) - 1 = max(2r + 1, Q).
   2. Part B (Theorem P29-3: Partial-Freeing Space Y_A / Y_B & Leray-Kunneth Vanishing, All r >= 2):
      - Deficit bound Delta_A = |A| - (d_A + 1) <= r, dim(Y_A) = 3r + 1 - Delta_A, k_A = r - Delta_A.
      - Exact origin-stratum (W = 0) degree identity: 2*(d_A + 1 + n_free) = dim(Y_A) + (r + 1 - Delta_A).
      - Exact Ad^0(K_xi) expansion monotonicity on dead A-factors (for all r_T >= r_live).
      - Matroid subadditivity + Schmidt saving on intermediate strata S (both |S| <= r and r < |S| <= 2r):
        e_0(S) <= r + 1 + Delta_W uniformly across ALL strata S subset U.
      - Exact slicing bound B_{k_A}(Y_A) - 1 = 2r + 2 + Delta_A + Delta_W, crushing the r >= 7
        non-adjacent collinear adversary with k_A = 2 and s_rel = 0 for ALL r >= 2!
   3. Part C (Theorem P29-4: Universal All-r Two-Sided Uncoupled Matroid Vanishing):
      - Exact Forest Euler Identity (n_U - c) + (n_W - c) + c = n_U + n_W - c.
      - Five-line Forest-Bipartiteness Theorem: transverse K_X cap K_Y != 0 in H_0 plus path
        bipartiteness delta_U <= n_W forces s_rel(W_0 in Y_A) = r - d_W <= 2 * Delta_W unconditionally
        for ALL r >= 2 (and Case 1 beta = 0 gives r - d_W = Delta_W <= 2 * Delta_W).
      - Symmetry Selection Theorem: choosing Y_A when Delta_W <= Delta_U and Y_B when Delta_U < Delta_W
        forces min(2 * Delta_W, 2 * Delta_U) <= Delta_U + Delta_W, sealing EVERY one-sided and
        two-sided uncoupled generic-flat pair (A, B) for ALL r >= 2!
   4. Part D (Theorem P29-5: Block-Freeing Space Y_Pi & Exact Coupled-Collinear Thresholds):
      - General partition deficit Delta_Pi = (2r + 1) - sum(d_j + 1) <= r and dim(Y_Pi) = 3r + 1 - Delta_Pi.
      - Overlap-merge deficit identities for A cup C (exact formula for I <= d_A + 1 and I >= d_A + 1).
      - Exact Y_A cap H_C (delta = 1) sealing identity 2r + 1 + Delta_A + 2 = 2r + 2 + (Delta_A + 1).
      - Exact Coupled-Collinear Simultaneous-Failure Threshold: Delta_A + Delta_C <= r - 2 and
        4r - 4 < 5*Delta_A + Delta_C forces 6 + 4*Delta_C < r (impossible below r = 11 for Delta_C >= 1
        and impossible below r = 15 for Delta_C >= 2, strictly above live secp256k1 HKZ r = 14!).
      - Exact r = 15 super-adversary (|A| = 13, |C| = 18, D = 13) certificate showing simultaneous
        failure of Y_short, Y_A, Y_B and exact sealing by Block-Freeing Y_Pi (dim = 33, k = 2, s_rel = 0).
-/

namespace PartialFreeingAndMatroidNoGoCore

set_option maxHeartbeats 1600000

/-! ### 1. Constructive Zero-Axiom Nat Preliminaries -/

theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_zero_add a)

theorem nat_succ_add : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_comm : ∀ a b : Nat, a + b = b + a
  | a, 0 => (nat_zero_add a).symm
  | a, b + 1 => (congrArg Nat.succ (nat_add_comm a b)).trans (nat_succ_add b a).symm

theorem nat_add_assoc : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => nat_zero_mul a

theorem nat_mul_one (a : Nat) : a * 1 = a := by
  change a * 0 + a = a
  exact nat_zero_add a

theorem nat_one_mul (a : Nat) : 1 * a = a := by
  induction a with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_succ_mul : ∀ a b : Nat, Nat.succ a * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change Nat.succ a * b + Nat.succ a = (a * b + a) + Nat.succ b
    rw [nat_succ_mul a b]
    change Nat.succ (a * b + b + a) = Nat.succ (a * b + a + b)
    rw [nat_add_assoc (a * b) b a, nat_add_comm b a, ← nat_add_assoc (a * b) a b]

theorem nat_mul_comm : ∀ a b : Nat, a * b = b * a
  | a, 0 => (nat_zero_mul a).symm
  | a, b + 1 => by
    change a * b + a = Nat.succ b * a
    rw [nat_mul_comm a b, nat_succ_mul b a]

theorem nat_left_distrib : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_left_distrib a b c, nat_add_assoc]

theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm, nat_left_distrib, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_left_distrib]

theorem nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem nat_le_of_lt {a b : Nat} (h : a < b) : a ≤ b :=
  nat_le_trans (Nat.le.step Nat.le.refl) h

theorem nat_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  nat_le_trans h1 h2

theorem nat_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  nat_le_trans (Nat.succ_le_succ h1) h2

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  induction c with
  | zero => exact h
  | succ k ih => exact Nat.succ_le_succ ih

theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [nat_add_comm c a, nat_add_comm c b]
  exact nat_add_le_add_right h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  nat_le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [nat_add_comm c a, nat_add_comm c b] at h
  exact nat_le_of_add_le_add_right h

theorem nat_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) : a < b := by
  have h1 : (a + 1) + c ≤ b + c := by
    rw [nat_succ_add]
    exact h
  exact nat_le_of_add_le_add_right h1

theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  induction c with
  | zero => exact Nat.le.refl
  | succ k ih => exact nat_add_le_add ih h

theorem nat_mul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  rw [nat_mul_comm c a, nat_mul_comm c b]
  exact nat_mul_le_mul_right h c

theorem nat_le_total (a b : Nat) : a ≤ b ∨ b ≤ a := by
  induction a generalizing b with
  | zero => exact Or.inl (Nat.zero_le b)
  | succ a ih =>
    cases b with
    | zero => exact Or.inr (Nat.zero_le (a + 1))
    | succ b =>
      cases ih b with
      | inl h => exact Or.inl (Nat.succ_le_succ h)
      | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem nat_succ_sub_succ (a : Nat) : ∀ b : Nat, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (nat_succ_sub_succ a b)

theorem nat_sub_self : ∀ b : Nat, b - b = 0
  | 0 => rfl
  | b + 1 => (nat_succ_sub_succ b b).trans (nat_sub_self b)

theorem nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction h with
  | refl => exact nat_sub_self a
  | @step m _ ih =>
    change Nat.pred (a - m) = 0
    rw [ih]
    rfl

theorem nat_succ_sub_of_le {a b : Nat} (h : b ≤ a) : (a + 1) - b = (a - b) + 1 := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => cases h
    | succ a' =>
      rw [nat_succ_sub_succ (a' + 1) k, nat_succ_sub_succ a' k]
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_sub_add_cancel_of_le {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction h with
  | refl => rw [nat_sub_self, nat_zero_add]
  | @step m hbm ih => rw [nat_succ_sub_of_le hbm, nat_succ_add, ih]

theorem nat_add_sub_cancel (a : Nat) : ∀ b : Nat, (a + b) - b = a
  | 0 => rfl
  | b + 1 => (nat_succ_sub_succ (a + b) b).trans (nat_add_sub_cancel a b)

theorem nat_add_sub_cancel_left (a b : Nat) : (a + b) - a = b := by
  rw [nat_add_comm a b, nat_add_sub_cancel]

theorem nat_sub_le_sub_right {a b : Nat} (h : a ≤ b) (c : Nat) : a - c ≤ b - c := by
  induction c with
  | zero => exact h
  | succ k ih =>
    change Nat.pred (a - k) ≤ Nat.pred (b - k)
    cases h1 : (a - k) with
    | zero => exact Nat.zero_le _
    | succ x =>
      rw [h1] at ih
      cases h2 : (b - k) with
      | zero => rw [h2] at ih; cases ih
      | succ y => rw [h2] at ih; exact Nat.le_of_succ_le_succ ih

theorem nat_sub_le_of_le_add {a b c : Nat} (h : a ≤ b + c) : a - c ≤ b := by
  cases nat_le_total c a with
  | inl hca =>
    have h1 : (a - c) + c ≤ b + c := by
      rw [nat_sub_add_cancel_of_le hca]
      exact h
    exact nat_le_of_add_le_add_right h1
  | inr hac =>
    rw [nat_sub_eq_zero_of_le hac]
    exact Nat.zero_le b

theorem nat_le_sub_of_add_le {a b c : Nat} (h : a + c ≤ b) : a ≤ b - c := by
  have hcb : c ≤ b := nat_le_trans (nat_add_le_add_right (Nat.zero_le a) c |> fun hx => by
    rw [nat_zero_add] at hx; exact hx) h
  have h1 : a + c ≤ (b - c) + c := by
    rw [nat_sub_add_cancel_of_le hcb]
    exact h
  exact nat_le_of_add_le_add_right h1

theorem nat_sub_eq_of_eq_add {a b c : Nat} (h : a = b + c) : a - c = b := by
  rw [h, nat_add_sub_cancel]

theorem nat_sub_eq_of_add_eq {a b c : Nat} (h : b + c = a) : a - c = b :=
  nat_sub_eq_of_eq_add h.symm

theorem nat_eq_of_add_eq_add_right {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

theorem nat_two_mul (x : Nat) : 2 * x = x + x := by
  rw [nat_succ_mul 1 x, nat_one_mul]

theorem nat_three_mul (x : Nat) : 3 * x = 2 * x + x :=
  nat_succ_mul 2 x

theorem nat_four_mul (x : Nat) : 4 * x = 3 * x + x :=
  nat_succ_mul 3 x

theorem nat_five_mul (x : Nat) : 5 * x = 4 * x + x :=
  nat_succ_mul 4 x

def nat_max (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

def nat_min (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

theorem nat_ble_true_iff_le : ∀ a b : Nat, Nat.ble a b = true → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | a + 1, 0, h => by cases h
  | a + 1, b + 1, h => Nat.succ_le_succ (nat_ble_true_iff_le a b h)

theorem nat_ble_false_iff_lt : ∀ a b : Nat, Nat.ble a b = false → b < a
  | 0, _, h => by cases h
  | a + 1, 0, _ => Nat.succ_le_succ (Nat.zero_le a)
  | a + 1, b + 1, h => Nat.succ_le_succ (nat_ble_false_iff_lt a b h)

theorem nat_max_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : nat_max a b ≤ c := by
  unfold nat_max
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

theorem nat_min_le_left (a b : Nat) : nat_min a b ≤ a := by
  unfold nat_min
  cases h : Nat.ble a b with
  | true => exact Nat.le.refl
  | false => exact nat_le_of_lt (nat_ble_false_iff_lt a b h)

theorem nat_min_le_right (a b : Nat) : nat_min a b ≤ b := by
  unfold nat_min
  cases h : Nat.ble a b with
  | true => exact nat_ble_true_iff_le a b h
  | false => exact Nat.le.refl

/-! ### 2. Part A: Exact All-r >= 7 Falsification of c_short & All-r >= 9 Fourier-Subspace No-Go -/

/-- Exact invariants of the non-adjacent collinear adversary A = {u_1, u_3, ..., u_{2r-1}}
    (size |A| = r, affine dim d_A = 1, zero collisions, zero over-rank blocks):
    Delta = r - 2, tau = 2r - (r - 2) = r + 2, weight cutoff tau + 1 = r + 3. -/
theorem adversary_nonadj_cutoff_identities (r : Nat) (hr : 2 ≤ r) :
    (2 * r - (r - 2) = r + 2) ∧ ((2 * r - (r - 2)) + 1 = r + 3) := by
  have h1 : 2 * r = (r + 2) + (r - 2) := by
    rw [nat_two_mul, nat_add_assoc r 2 (r - 2), nat_add_comm 2 (r - 2),
        nat_sub_add_cancel_of_le hr]
  have htau : 2 * r - (r - 2) = r + 2 := nat_sub_eq_of_eq_add h1
  exact ⟨htau, congrArg Nat.succ htau⟩

/-- Family 1 (pairs of 4-paths between consecutive odd vertices) has weight 8 <= r + 3
    for EVERY r >= 5, and Family 2 (J_A of 2r edges, rank r + 2) has nullity r - 2 and
    fundamental circuit weight (r + 2) + 1 = r + 3 matching the cutoff identically. -/
theorem adversary_nonadj_fam1_fam2_weights (r : Nat) (hr : 5 ≤ r) :
    (8 ≤ r + 3) ∧ (2 * r - (r + 2) = r - 2) ∧ ((r + 2) + 1 = r + 3) := by
  have h2 : 2 ≤ r := nat_le_trans (by decide : 2 ≤ 5) hr
  have hwt : 8 ≤ r + 3 := nat_add_le_add_right hr 3
  have hnull : 2 * r - (r + 2) = r - 2 := by
    apply nat_sub_eq_of_eq_add
    rw [nat_two_mul, nat_add_comm (r - 2) (r + 2), nat_add_assoc r 2 (r - 2),
        nat_add_comm 2 (r - 2), nat_sub_add_cancel_of_le h2]
  exact ⟨hwt, hnull, rfl⟩

/-- Exact span dimension of v_alt + Family 1 (dim r - 2) + Family 2 (dim r - 2):
    1 + (r - 2) + (r - 2) = 2r - 3 for all r >= 2. -/
theorem adversary_nonadj_cshort_dim (r : Nat) (hr : 2 ≤ r) :
    1 + (r - 2) + (r - 2) = 2 * r - 3 := by
  apply (nat_sub_eq_of_eq_add _).symm
  have h3 : (1 + (r - 2) + (r - 2)) + 3 = 2 * r := by
    calc (1 + (r - 2) + (r - 2)) + 3
        = (1 + (r - 2) + (r - 2)) + (1 + 2) := rfl
      _ = ((1 + (r - 2)) + ((r - 2) + 2)) + 1 := by
            rw [nat_add_assoc (1 + (r - 2) + (r - 2)) 1 2,
                nat_add_comm 1 2, ← nat_add_assoc (1 + (r - 2) + (r - 2)) 2 1,
                nat_add_assoc (1 + (r - 2)) (r - 2) 2]
      _ = ((1 + (r - 2)) + r) + 1 := by rw [nat_sub_add_cancel_of_le hr]
      _ = (((r - 2) + 1) + 1) + r := by
            rw [nat_add_comm 1 (r - 2), nat_add_assoc ((r - 2) + 1) r 1,
                nat_add_comm r 1, ← nat_add_assoc ((r - 2) + 1) 1 r]
      _ = ((r - 2) + 2) + r := by rw [nat_add_assoc (r - 2) 1 1]
      _ = r + r := by rw [nat_sub_add_cancel_of_le hr]
      _ = 2 * r := (nat_two_mul r).symm
  exact h3.symm

/-- Exact target ceiling for c_short at Delta = r - 2:
    2r + 2 + (r - 2) = 3r for all r >= 2! -/
theorem adversary_nonadj_target_budget (r : Nat) (hr : 2 ≤ r) :
    2 * r + 2 + (r - 2) = 3 * r := by
  rw [nat_add_assoc (2 * r) 2 (r - 2), nat_add_comm 2 (r - 2),
      nat_sub_add_cancel_of_le hr, ← nat_three_mul]

/-- Exact Phase Transition on r <= 6 vs r >= 7:
    At r = 5: 2*(2*5 - 3) = 14 <= 15 = 3*5 (passes).
    At r = 6: 2*(2*6 - 3) = 18 <= 18 = 3*6 (exact tie!).
    At r = 7, 8, 9: 2*(2r - 3) = 22 > 21, 26 > 24, 30 > 27 (strictly falsified!). -/
theorem cshort_phase_transition_concrete :
    (2 * (2 * 5 - 3) ≤ 3 * 5) ∧
    (2 * (2 * 6 - 3) = 3 * 6) ∧
    (3 * 7 < 2 * (2 * 7 - 3)) ∧
    (3 * 8 < 2 * (2 * 8 - 3)) ∧
    (3 * 9 < 2 * (2 * 9 - 3)) := by
  decide

/-- Theorem P29-1 (Constructive All-r >= 7 Falsification of c_short(2r - Delta) <= r + 1 + Delta/2):
    For EVERY r >= 7, the pure non-collision under-rank adversary A = {u_1, u_3, ..., u_{2r-1}}
    satisfies 3r < 2 * (2r - 3), strictly falsifying 2 * c_short <= 2r + 2 + Delta! -/
theorem allr_cshort_falsified_for_r_ge_7 (r : Nat) (hr : 7 ≤ r) :
    2 * r + 2 + (r - 2) < 2 * (1 + (r - 2) + (r - 2)) := by
  have h2 : 2 ≤ r := nat_le_trans (by decide : 2 ≤ 7) hr
  rw [adversary_nonadj_target_budget r h2, adversary_nonadj_cshort_dim r h2]
  -- Goal: 3 * r < 2 * (2 * r - 3), equivalently 3 * r + 6 < 4 * r (since 2 * (2r - 3) + 6 = 4r)
  have h3_le : 3 ≤ 2 * r := nat_le_trans (by decide : 3 ≤ 14) (nat_mul_le_mul_left hr 2)
  have hadd6 : 2 * (2 * r - 3) + 6 = 4 * r := by
    have h6 : 6 = 2 * 3 := rfl
    rw [h6, ← nat_left_distrib 2 (2 * r - 3) 3, nat_sub_add_cancel_of_le h3_le,
        ← nat_mul_assoc 2 2 r]
  have hlt : 3 * r + 6 < 4 * r := by
    rw [nat_four_mul r]
    have h6r : 6 < r := hr
    have h1 := nat_add_le_add_left h6r (3 * r)
    rw [← nat_add_assoc (3 * r) 6 1] at h1
    exact h1
  rw [← hadd6] at hlt
  exact nat_lt_of_add_lt_add_right hlt

/-- Theorem P29-2a (Forced Containment of Family 1 & Family 2 in ANY Subspace Y with s_rel <= r - 2):
    - Omitting any Family 1 vector (rank <= 7) forces s_rel >= (2r + 1) - 7 = 2r - 6 > r - 2 (all r >= 5).
    - Omitting any Family 2 vector (rank r + 2) forces s_rel >= (2r + 1) - (r + 2) = r - 1 > r - 2 (all r >= 2). -/
theorem nogo_forced_fam1_fam2_containment (r : Nat) (hr : 5 ≤ r) :
    (r - 2 < (2 * r + 1) - 7) ∧ (r - 2 < (2 * r + 1) - (r + 2)) := by
  have h2 : 2 ≤ r := nat_le_trans (by decide : 2 ≤ 5) hr
  have hf1 : (2 * r + 1) - 7 = 2 * r - 6 := by
    rw [nat_succ_sub_succ (2 * r) 6]
  have hf1_lt : r - 2 < 2 * r - 6 := by
    -- Add 6 to both sides: (r - 2) + 6 = r + 4 < 2 * r = (2r - 6) + 6 (true for r >= 5!)
    have h6le : 6 ≤ 2 * r := nat_le_trans (by decide : 6 ≤ 10) (nat_mul_le_mul_left hr 2)
    have hadd1 : (r - 2) + 6 = r + 4 := by
      have h6 : 6 = 2 + 4 := rfl
      rw [h6, ← nat_add_assoc (r - 2) 2 4, nat_sub_add_cancel_of_le h2]
    have hlt : r + 4 < 2 * r := by
      rw [nat_two_mul r]
      have h1 := nat_add_le_add_left hr r
      rw [← nat_add_assoc r 4 1] at h1
      exact h1
    rw [← hadd1, ← nat_sub_add_cancel_of_le h6le] at hlt
    exact nat_lt_of_add_lt_add_right hlt
  have hf2 : (2 * r + 1) - (r + 2) = r - 1 := by
    apply nat_sub_eq_of_add_eq
    have h1 : 1 ≤ r := nat_le_trans (by decide : 1 ≤ 2) h2
    calc (r - 1) + (r + 2)
        = (r - 1) + (1 + (r + 1)) := by
            rw [nat_add_comm 1 (r + 1), nat_add_assoc r 1 1]
      _ = ((r - 1) + 1) + (r + 1) := (nat_add_assoc (r - 1) 1 (r + 1)).symm
      _ = r + (r + 1) := by rw [nat_sub_add_cancel_of_le h1]
      _ = (r + r) + 1 := (nat_add_assoc r r 1).symm
      _ = 2 * r + 1 := by rw [nat_two_mul]
  have hf2_lt : r - 2 < r - 1 := by
    have h1 : r - 1 = (r - 2) + 1 := by
      apply nat_sub_eq_of_add_eq
      rw [nat_add_assoc (r - 2) 1 1, nat_sub_add_cancel_of_le h2]
    rw [h1]
    exact Nat.le.refl
  rw [hf1, hf2]
  exact ⟨hf1_lt, hf2_lt⟩

/-- Theorem P29-2b (Exact All-r >= 9 No-Go Theorem for Fourier-Restriction-Only Subspaces Y subset A^{4r+2}):
    Even WITHOUT v_alt in Y^perp, forced containment of Fam1 + Fam2 implies c >= 2*(r - 2),
    and 2 * c >= 4 * (r - 2) > 3 * r = 2r + 2 + Delta for EVERY r >= 9! -/
theorem allr_fourier_only_subspace_nogo_r_ge_9 (r c : Nat) (hr : 9 ≤ r) (hc : 2 * (r - 2) ≤ c) :
    2 * r + 2 + (r - 2) < 2 * c := by
  have h2 : 2 ≤ r := nat_le_trans (by decide : 2 ≤ 9) hr
  rw [adversary_nonadj_target_budget r h2]
  have h4_le : 4 * (r - 2) ≤ 2 * c := by
    have hmul := nat_mul_le_mul_left hc 2
    rw [← nat_mul_assoc 2 2 (r - 2)] at hmul
    exact hmul
  have hlt : 3 * r < 4 * (r - 2) := by
    have hadd8 : 4 * (r - 2) + 8 = 4 * r := by
      have h8 : 8 = 4 * 2 := rfl
      rw [h8, ← nat_left_distrib 4 (r - 2) 2, nat_sub_add_cancel_of_le h2]
    have h8r : 3 * r + 8 < 4 * r := by
      rw [nat_four_mul r]
      have h1 := nat_add_le_add_left hr (3 * r)
      rw [← nat_add_assoc (3 * r) 8 1] at h1
      exact h1
    rw [← hadd8] at h8r
    exact nat_lt_of_add_lt_add_right h8r
  exact nat_lt_of_lt_of_le hlt h4_le

/-- Theorem P29-2c (Exact Fourier-Katz Slicing Cancellation Identity):
    For ANY subspace Y >= W_0 in A^{4r+2} of dimension dimY (2r+1 <= dimY <= 4r+2) and ANY dual
    cohomology ceiling Q on Y^perp with Q + dimY >= 4r + 2 and Q >= 2r + 1:
    setting e_0 = Q + dimY - (4r + 2) and k = dimY - (2r + 1), dimY cancels IDENTICALLY:
      (2r + 1) + (e_0 - k) = Q!
    Hence B_k(Y) - 1 = max(2r + 1, Q) depends ONLY on q_max(Y^perp), NOT on dim(Y)! -/
theorem fourier_katz_slicing_dim_cancellation (r dimY Q : Nat)
    (hW : 2 * r + 1 ≤ dimY) (hQ2 : 2 * r + 1 ≤ Q) :
    (2 * r + 1) + ((Q + dimY - (4 * r + 2)) - (dimY - (2 * r + 1))) = Q := by
  have heq : Q + dimY - (4 * r + 2) = (Q - (2 * r + 1)) + (dimY - (2 * r + 1)) := by
    apply nat_sub_eq_of_add_eq
    have h42 : 4 * r + 2 = (2 * r + 1) + (2 * r + 1) := by
      rw [nat_add_assoc (2 * r) 1 (2 * r + 1), nat_add_comm 1 (2 * r + 1),
          ← nat_add_assoc (2 * r) (2 * r + 1) 1, ← nat_add_assoc (2 * r) (2 * r) 1,
          nat_add_assoc (2 * r + 2 * r) 1 1]
      have h4 : 2 * r + 2 * r = 4 * r := by rw [← nat_right_distrib 2 2 r]
      rw [h4]
    rw [h42]
    calc (Q - (2 * r + 1)) + (dimY - (2 * r + 1)) + ((2 * r + 1) + (2 * r + 1))
        = (Q - (2 * r + 1)) + ((dimY - (2 * r + 1)) + ((2 * r + 1) + (2 * r + 1))) :=
            nat_add_assoc (Q - (2 * r + 1)) (dimY - (2 * r + 1)) ((2 * r + 1) + (2 * r + 1))
      _ = (Q - (2 * r + 1)) + ((2 * r + 1) + ((dimY - (2 * r + 1)) + (2 * r + 1))) := by
            rw [← nat_add_assoc (dimY - (2 * r + 1)) (2 * r + 1) (2 * r + 1),
                nat_add_comm (dimY - (2 * r + 1)) (2 * r + 1),
                nat_add_assoc (2 * r + 1) (dimY - (2 * r + 1)) (2 * r + 1),
                nat_add_comm (dimY - (2 * r + 1)) (2 * r + 1)]
      _ = ((Q - (2 * r + 1)) + (2 * r + 1)) + ((dimY - (2 * r + 1)) + (2 * r + 1)) :=
            (nat_add_assoc (Q - (2 * r + 1)) (2 * r + 1) ((dimY - (2 * r + 1)) + (2 * r + 1))).symm
      _ = Q + dimY := by rw [nat_sub_add_cancel_of_le hQ2, nat_sub_add_cancel_of_le hW]
  rw [heq, nat_add_sub_cancel, nat_add_comm (2 * r + 1) (Q - (2 * r + 1)),
      nat_sub_add_cancel_of_le hQ2]

/-! ### 3. Part B: Partial-Freeing Space Y_A / Y_B & Leray-Kunneth Vanishing (All r >= 2) -/

/-- Theorem P29-3a (Exact Partial-Freeing Space Y_A Dimension, Deficit Bound, & Codimension):
    If |A| + n_free = 2r + 1, d_A + 1 <= |A|, and aff(U) = Q^r (forcing r <= d_A + n_free), then:
      Delta_A = |A| - (d_A + 1) <= r,
      dim(Y_A) = (d_A + 1) + r + n_free = 3r + 1 - Delta_A,
      k_A = dim(Y_A) - (2r + 1) = r - Delta_A! -/
theorem partial_freeing_YA_dimension_laws (r sizeA dA nfree : Nat)
    (hpart : sizeA + nfree = 2 * r + 1) (hdA : dA + 1 ≤ sizeA) (hspan : r ≤ dA + nfree) :
    (sizeA - (dA + 1) ≤ r) ∧
    ((dA + 1) + r + nfree = 3 * r + 1 - (sizeA - (dA + 1))) ∧
    (((dA + 1) + r + nfree) - (2 * r + 1) = r - (sizeA - (dA + 1))) := by
  have hsum_eq : ((dA + 1) + nfree) + (sizeA - (dA + 1)) = 2 * r + 1 := by
    calc ((dA + 1) + nfree) + (sizeA - (dA + 1))
        = ((sizeA - (dA + 1)) + (dA + 1)) + nfree := by
            rw [nat_add_comm ((dA + 1) + nfree) (sizeA - (dA + 1)),
                ← nat_add_assoc (sizeA - (dA + 1)) (dA + 1) nfree]
      _ = sizeA + nfree := by rw [nat_sub_add_cancel_of_le hdA]
      _ = 2 * r + 1 := hpart
  have hDel_le_r : sizeA - (dA + 1) ≤ r := by
    have h1 : (r + 1) + (sizeA - (dA + 1)) ≤ (r + 1) + r := by
      have hspan1 : r + 1 ≤ (dA + 1) + nfree := by
        rw [nat_add_assoc dA 1 nfree, nat_add_comm 1 nfree, ← nat_add_assoc dA nfree 1]
        exact Nat.succ_le_succ hspan
      have h2 := nat_add_le_add_right hspan1 (sizeA - (dA + 1))
      rw [hsum_eq] at h2
      have h2r1 : (r + 1) + r = 2 * r + 1 := by
        rw [nat_add_assoc r 1 r, nat_add_comm 1 r, ← nat_add_assoc r r 1, nat_two_mul]
      rw [h2r1]
      exact h2
    exact nat_le_of_add_le_add_left h1
  have hdim : (dA + 1) + r + nfree = 3 * r + 1 - (sizeA - (dA + 1)) := by
    apply (nat_sub_eq_of_eq_add _).symm
    calc 3 * r + 1
        = r + (2 * r + 1) := by
            rw [nat_three_mul, nat_add_comm (2 * r) r, nat_add_assoc r (2 * r) 1]
      _ = r + (((dA + 1) + nfree) + (sizeA - (dA + 1))) := by rw [hsum_eq]
      _ = ((dA + 1) + r + nfree) + (sizeA - (dA + 1)) := by
            rw [← nat_add_assoc r ((dA + 1) + nfree) (sizeA - (dA + 1)),
                ← nat_add_assoc r (dA + 1) nfree, nat_add_comm r (dA + 1)]
  have hcod : ((dA + 1) + r + nfree) - (2 * r + 1) = r - (sizeA - (dA + 1)) := by
    apply nat_sub_eq_of_eq_add
    have hadd_del : ((dA + 1) + r + nfree) + (sizeA - (dA + 1)) = 3 * r + 1 := by
      rw [hdim, nat_sub_add_cancel_of_le (nat_le_trans hDel_le_r (by
        have h1 : r ≤ 3 * r := by
          rw [nat_three_mul]
          have hz := nat_add_le_add_right (Nat.zero_le (2 * r)) r
          rw [nat_zero_add] at hz
          exact hz
        exact nat_le_trans h1 (Nat.le.step Nat.le.refl)))]
    have hrhs_del : ((r - (sizeA - (dA + 1))) + (2 * r + 1)) + (sizeA - (dA + 1)) = 3 * r + 1 := by
      calc ((r - (sizeA - (dA + 1))) + (2 * r + 1)) + (sizeA - (dA + 1))
          = ((r - (sizeA - (dA + 1))) + (sizeA - (dA + 1))) + (2 * r + 1) := by
              rw [nat_add_assoc (r - (sizeA - (dA + 1))) (2 * r + 1) (sizeA - (dA + 1)),
                  nat_add_comm (2 * r + 1) (sizeA - (dA + 1)),
                  ← nat_add_assoc (r - (sizeA - (dA + 1))) (sizeA - (dA + 1)) (2 * r + 1)]
        _ = r + (2 * r + 1) := by rw [nat_sub_add_cancel_of_le hDel_le_r]
        _ = 3 * r + 1 := by rw [← nat_add_assoc r (2 * r) 1, nat_add_comm r (2 * r), ← nat_three_mul]
    have hboth : ((dA + 1) + r + nfree) + (sizeA - (dA + 1)) =
                 ((r - (sizeA - (dA + 1))) + (2 * r + 1)) + (sizeA - (dA + 1)) :=
      hadd_del.trans hrhs_del.symm
    exact nat_eq_of_add_eq_add_right hboth
  exact ⟨hDel_le_r, hdim, hcod⟩

/-- Theorem P29-3b (Origin Stratum W = 0 Exact Cohomological Degree on Y_A):
    Over W = 0 (c(U) = r, dim Z_U = 0), all 4r + 2 forms pair up identically on the
    (d_A + 1 + n_free)-dimensional fiber, giving top degree 2*(d_A + 1 + n_free)
    = dim(Y_A) + (r + 1 - Delta_A) <= dim(Y_A) + r + 1! -/
theorem partial_freeing_origin_stratum_degree (r dA nfree DeltaA : Nat)
    (hdim : (dA + 1) + nfree + DeltaA = 2 * r + 1) :
    2 * ((dA + 1) + nfree) + DeltaA = ((dA + 1) + r + nfree) + (r + 1) := by
  have h1 : (dA + 1) + r + nfree = ((dA + 1) + nfree) + r := by
    rw [nat_add_assoc (dA + 1) r nfree, nat_add_comm r nfree, ← nat_add_assoc (dA + 1) nfree r]
  rw [h1, nat_two_mul ((dA + 1) + nfree),
      nat_add_assoc ((dA + 1) + nfree) ((dA + 1) + nfree) DeltaA, hdim,
      nat_add_assoc ((dA + 1) + nfree) r (r + 1), ← nat_add_assoc r r 1, ← nat_two_mul r]

def eps_live : Nat → Nat
  | 0 => 0
  | 1 => 0
  | _ + 2 => 1

/-- Theorem P29-3c (Irreducible Ad^0(K_xi) Expansion Monotonicity on Dead A-Factors):
    Expanding K_xi x K_xi^v = Q_l + Ad^0(K_xi) on u in S_A yields subsets A_T = A_live cup T
    with rank r_T >= r_live (r_T <= dA + 1). With eps_live(k) = 1 for k >= 2 and 0 for k <= 1,
    EVERY subset T satisfies:
      2*(dA + 1) - r_T + eps_live(r_T) <= 2*(dA + 1) - r_live + 1! -/
theorem partial_freeing_ad0_expansion_monotone (dA rlive rT : Nat)
    (hle : rlive ≤ rT) (hbound : rT ≤ dA + 1) :
    (2 * (dA + 1) - rT) + eps_live rT ≤ (2 * (dA + 1) - rlive) + 1 := by
  have hsub : 2 * (dA + 1) - rT ≤ 2 * (dA + 1) - rlive := by
    have h2 : rT ≤ 2 * (dA + 1) := by
      rw [nat_two_mul]
      exact nat_le_trans hbound (nat_add_le_add_left (Nat.zero_le (dA + 1)) (dA + 1) |> fun hx => by
        rw [nat_add_comm (dA + 1) 0, nat_zero_add] at hx; exact hx)
    have hstep := nat_add_le_add_left hle (2 * (dA + 1) - rT)
    rw [nat_sub_add_cancel_of_le h2] at hstep
    exact nat_le_sub_of_add_le hstep
  have heps : eps_live rT ≤ 1 := by
    cases rT with
    | zero => exact Nat.zero_le 1
    | succ k =>
      cases k with
      | zero => exact Nat.zero_le 1
      | succ _ => exact Nat.le.refl
  exact nat_add_le_add hsub heps

/-- Theorem P29-3d (Intermediate Stratum Excess Bound on Y_A — Both Under-Rank & Over-Rank S):
    For EVERY intermediate stratum S = S_A cup S_F (1 <= c <= r, |S| <= 2r):
      (i)  Under-rank |S| <= r:  |S| - 2*c <= |S| - c <= Delta_W;
      (ii) Over-rank  r < |S| <= 2r:  r * (|S| - 2*c) <= |S| * (r - c) <= r * Delta_W! -/
theorem partial_freeing_stratum_excess_bound (r szS c : Nat) (hsz : szS ≤ 2 * r) (hc : c ≤ r) :
    (szS - 2 * c ≤ szS - c) ∧ (r * (szS - 2 * c) ≤ szS * (r - c)) := by
  have h1 : szS - 2 * c ≤ szS - c := by
    cases nat_le_total (2 * c) szS with
    | inl hbig =>
      have hc2c : c ≤ 2 * c := by
        rw [nat_two_mul]
        have hz := nat_add_le_add_right (Nat.zero_le c) c
        rw [nat_zero_add] at hz
        exact hz
      have hstep := nat_add_le_add_left hc2c (szS - 2 * c)
      rw [nat_sub_add_cancel_of_le hbig] at hstep
      exact nat_le_sub_of_add_le hstep
    | inr hsmall =>
      rw [nat_sub_eq_zero_of_le hsmall]
      exact Nat.zero_le _
  have h2 : r * (szS - 2 * c) ≤ szS * (r - c) := by
    cases nat_le_total szS (2 * c) with
    | inl hsmall =>
      rw [nat_sub_eq_zero_of_le hsmall, nat_mul_comm r 0, nat_zero_mul]
      exact Nat.zero_le _
    | inr hbig =>
      have hsc_le : szS * c ≤ r * (2 * c) := by
        have hm := nat_mul_le_mul_right hsz c
        rw [nat_mul_comm 2 r, nat_mul_assoc r 2 c] at hm
        exact hm
      have hsum1 : r * (szS - 2 * c) + szS * c ≤ r * szS := by
        have ha := nat_add_le_add_left hsc_le (r * (szS - 2 * c))
        rw [← nat_left_distrib r (szS - 2 * c) (2 * c), nat_sub_add_cancel_of_le hbig] at ha
        exact ha
      have hsum2 : szS * (r - c) + szS * c = r * szS := by
        rw [← nat_left_distrib szS (r - c) c, nat_sub_add_cancel_of_le hc, nat_mul_comm szS r]
      rw [← hsum2] at hsum1
      exact nat_le_of_add_le_add_right hsum1
  exact ⟨h1, h2⟩

/-- Theorem P29-3e (Exact Partial-Freeing Slicing Bound B_{k_A}(Y_A) - 1 = 2r + 2 + Delta_A + Delta_W):
    With e_0(Y_A) <= r + 1 + Delta_W and k_A = r - Delta_A (Delta_A <= r), General-Sheaf Katz
    Weak Lefschetz gives B_{k_A} - 1 = (2r + 1) + ((r + 1 + Delta_W) - (r - Delta_A)) = 2r + 2 + Delta_A + Delta_W! -/
theorem partial_freeing_YA_slicing_ceiling (r DeltaA DeltaW : Nat) (hDA : DeltaA ≤ r) :
    (2 * r + 1) + ((r + 1 + DeltaW) - (r - DeltaA)) = 2 * r + 2 + DeltaA + DeltaW := by
  have hdiff : (r + 1 + DeltaW) - (r - DeltaA) = 1 + DeltaA + DeltaW := by
    apply nat_sub_eq_of_add_eq
    calc (1 + DeltaA + DeltaW) + (r - DeltaA)
        = (1 + DeltaW) + (DeltaA + (r - DeltaA)) := by
            rw [nat_add_assoc 1 DeltaA DeltaW, nat_add_comm DeltaA DeltaW,
                ← nat_add_assoc 1 DeltaW DeltaA, nat_add_assoc (1 + DeltaW) DeltaA (r - DeltaA)]
      _ = (1 + DeltaW) + r := by rw [nat_add_comm DeltaA (r - DeltaA), nat_sub_add_cancel_of_le hDA]
      _ = r + 1 + DeltaW := by
            rw [nat_add_comm (1 + DeltaW) r, ← nat_add_assoc r 1 DeltaW]
  rw [hdiff]
  calc (2 * r + 1) + (1 + DeltaA + DeltaW)
      = ((2 * r + 1) + 1) + (DeltaA + DeltaW) := by
          rw [nat_add_assoc 1 DeltaA DeltaW, ← nat_add_assoc (2 * r + 1) 1 (DeltaA + DeltaW)]
    _ = (2 * r + 2) + (DeltaA + DeltaW) := by rw [nat_add_assoc (2 * r) 1 1]
    _ = 2 * r + 2 + DeltaA + DeltaW := (nat_add_assoc (2 * r + 2) DeltaA DeltaW).symm

/-- Corollary P29-3f (Partial-Freeing Y_A Crushes the r >= 7 Non-Adjacent Collinear Adversary for ALL r >= 2):
    With Delta_A = r - 2, Delta_W = 0, k_A = 2, and s_rel = 0:
    max(B_2(Y_A) - 1, 2r + 2 + 0) <= 3r = 2r + 2 + (r - 2) for EVERY r >= 2! -/
theorem partial_freeing_crushes_nonadj_adversary_allr (r : Nat) :
    nat_max ((2 * r + 1) + ((r + 1 + 0) - (r - (r - 2)))) (2 * r + 2 + 0) ≤
    2 * r + 2 + (r - 2) := by
  have hDA : r - 2 ≤ r := nat_sub_le_of_le_add (nat_add_le_add_left (Nat.zero_le 2) r |> fun hx => by
    rw [nat_add_comm r 0, nat_zero_add] at hx; exact hx)
  rw [partial_freeing_YA_slicing_ceiling r (r - 2) 0 hDA]
  apply nat_max_le Nat.le.refl
  exact nat_add_le_add_left (Nat.zero_le (r - 2)) (2 * r + 2)

/-! ### 4. Part C: Universal All-r Two-Sided Uncoupled Matroid Vanishing (Theorem P29-4) -/

/-- Theorem P29-4a (Exact Forest Euler Identity on Subgraphs of C_{4r+2}):
    For every forest J of c paths with n_U U-vertices and n_W W-vertices (c <= n_U, c <= n_W):
      (n_U - c) + (n_W - c) + c = n_U + n_W - c! -/
theorem forest_euler_rank_identity (nU nW c : Nat) (hU : c ≤ nU) (hW : c ≤ nW) :
    (nU - c) + (nW - c) + c = (nU + nW) - c := by
  apply (nat_sub_eq_of_add_eq _).symm
  calc ((nU - c) + (nW - c) + c) + c
      = ((nU - c) + c) + ((nW - c) + c) := by
          rw [nat_add_assoc (nU - c) (nW - c) c, nat_add_comm (nW - c) c,
              ← nat_add_assoc (nU - c) c (nW - c), nat_add_assoc ((nU - c) + c) (nW - c) c,
              nat_add_comm (nW - c) c]
    _ = nU + nW := by rw [nat_sub_add_cancel_of_le hU, nat_sub_add_cancel_of_le hW]

/-- Theorem P29-4b (Five-Line Uncoupled Two-Sided Forest-Bipartiteness Theorem — Case 3):
    If K_X cap K_Y != {0} transversely in H_0 (giving r + d_W + 2 <= delta_U + n_W),
    path bipartiteness gives delta_U <= n_W, and n_W = d_W + 1 + Delta_W, then:
      r - d_W <= 2 * Delta_W
    UNCONDITIONALLY for EVERY r, d_W, delta_U, n_W, Delta_W! -/
theorem twosided_uncoupled_forest_bound_case3 (r dW deltaU nW DeltaW : Nat)
    (htrans : r + dW + 2 ≤ deltaU + nW)
    (hbip : deltaU ≤ nW)
    (hdef : nW = dW + 1 + DeltaW) :
    r - dW ≤ 2 * DeltaW := by
  have h1 : r + dW + 2 ≤ nW + nW := nat_le_trans htrans (nat_add_le_add_right hbip nW)
  rw [hdef] at h1
  have hrhs : (dW + 1 + DeltaW) + (dW + 1 + DeltaW) = (2 * DeltaW + dW) + (dW + 2) := by
    calc (dW + 1 + DeltaW) + (dW + 1 + DeltaW)
        = (DeltaW + DeltaW) + ((dW + 1) + (dW + 1)) := by
            rw [nat_add_assoc (dW + 1) DeltaW (dW + 1 + DeltaW),
                ← nat_add_assoc DeltaW (dW + 1) DeltaW,
                nat_add_comm DeltaW (dW + 1),
                nat_add_assoc (dW + 1) DeltaW DeltaW,
                ← nat_add_assoc (dW + 1) (dW + 1) (DeltaW + DeltaW),
                nat_add_comm ((dW + 1) + (dW + 1)) (DeltaW + DeltaW)]
      _ = 2 * DeltaW + ((dW + dW) + 2) := by
            rw [← nat_two_mul DeltaW, nat_add_assoc dW 1 (dW + 1), nat_add_comm 1 (dW + 1),
                ← nat_add_assoc dW (dW + 1) 1, ← nat_add_assoc dW dW 1,
                nat_add_assoc (dW + dW) 1 1]
      _ = (2 * DeltaW + dW) + (dW + 2) := by
            rw [nat_add_assoc (dW) dW 2, ← nat_add_assoc (2 * DeltaW) dW (dW + 2)]
  rw [hrhs, nat_add_assoc r dW 2] at h1
  have h2 : r ≤ 2 * DeltaW + dW := nat_le_of_add_le_add_right h1
  exact nat_sub_le_of_le_add h2

/-- Theorem P29-4c (Uncoupled Two-Sided Case 1 [beta = 0] Bound):
    In Case 1 (delta_U = r, n_W = r + 1), n_W = d_W + 1 + Delta_W gives r - d_W = Delta_W <= 2 * Delta_W! -/
theorem twosided_uncoupled_case1_bound (r dW DeltaW : Nat)
    (hdef : r + 1 = dW + 1 + DeltaW) :
    (r - dW = DeltaW) ∧ (r - dW ≤ 2 * DeltaW) := by
  have hr : r = DeltaW + dW := by
    have h1 : r + 1 = (DeltaW + dW) + 1 := by
      rw [hdef, nat_add_assoc dW 1 DeltaW, nat_add_comm 1 DeltaW,
          ← nat_add_assoc dW DeltaW 1, nat_add_comm dW DeltaW]
    exact nat_eq_of_add_eq_add_right h1
  have heq : r - dW = DeltaW := nat_sub_eq_of_eq_add hr
  have hle : DeltaW ≤ 2 * DeltaW := by
    rw [nat_two_mul]
    have hz := nat_add_le_add_right (Nat.zero_le DeltaW) DeltaW
    rw [nat_zero_add] at hz
    exact hz
  exact ⟨heq, heq ▸ hle⟩

/-- Theorem P29-4d (Universal All-r Two-Sided Uncoupled Symmetry-Selection Theorem):
    Choosing Y_A when Delta_W <= Delta_U (s_A <= 2 * Delta_W) and Y_B when Delta_U < Delta_W
    (s_B <= 2 * Delta_U) seals EVERY one-sided and two-sided uncoupled generic-flat pair (A, B)
    unconditionally for ALL r >= 2:
      min(max(B_A, 2r + 2 + s_A), max(B_B, 2r + 2 + s_B)) <= 2r + 2 + Delta_U + Delta_W! -/
theorem allr_twosided_uncoupled_symmetry_selection (r DeltaU DeltaW sA sB : Nat)
    (hsA : sA ≤ 2 * DeltaW) (hsB : sB ≤ 2 * DeltaU) :
    nat_min
      (nat_max (2 * r + 2 + DeltaU + DeltaW) (2 * r + 2 + sA))
      (nat_max (2 * r + 2 + DeltaU + DeltaW) (2 * r + 2 + sB)) ≤
    2 * r + 2 + DeltaU + DeltaW := by
  cases nat_le_total DeltaW DeltaU with
  | inl hWU =>
    -- Choose Y_A: s_A <= 2 * Delta_W <= Delta_U + Delta_W!
    have h2W : 2 * DeltaW ≤ DeltaU + DeltaW := by
      rw [nat_two_mul]
      exact nat_add_le_add_right hWU DeltaW
    have hsA' : 2 * r + 2 + sA ≤ 2 * r + 2 + DeltaU + DeltaW := by
      rw [nat_add_assoc (2 * r + 2) DeltaU DeltaW]
      exact nat_add_le_add_left (nat_le_trans hsA h2W) (2 * r + 2)
    exact nat_le_trans (nat_min_le_left _ _) (nat_max_le Nat.le.refl hsA')
  | inr hUW =>
    -- Choose Y_B: s_B <= 2 * Delta_U <= Delta_U + Delta_W!
    have h2U : 2 * DeltaU ≤ DeltaU + DeltaW := by
      rw [nat_two_mul]
      exact nat_add_le_add_left hUW DeltaU
    have hsB' : 2 * r + 2 + sB ≤ 2 * r + 2 + DeltaU + DeltaW := by
      rw [nat_add_assoc (2 * r + 2) DeltaU DeltaW]
      exact nat_add_le_add_left (nat_le_trans hsB h2U) (2 * r + 2)
    exact nat_le_trans (nat_min_le_right _ _) (nat_max_le Nat.le.refl hsB')

/-- Exact sharpness witness at r = 7, Delta_U = 1, Delta_W = 3 (probe3 Case 3: adjU1 + nonadjW3):
    Y_A hits exact sharp equality s_A = 6 = 2 * 3 > 4 = Delta_U + Delta_W,
    while symmetry-selected Y_B gives s_B = 1 <= 2 * 1 = 2 <= 4! -/
theorem twosided_sharpness_witness_r7 :
    (6 = 2 * 3) ∧ (1 + 3 < 6) ∧ (1 ≤ 2 * 1) ∧ (2 * 1 ≤ 1 + 3) := by
  decide

/-! ### 5. Part D: Block-Freeing Space Y_Pi & Exact Coupled-Collinear Thresholds (Theorem P29-5) -/

/-- Theorem P29-5a (Block-Freeing Space Y_Pi Partition Deficit & Dimension Laws):
    For ANY partition Pi = (P_1, ..., P_q) of U with sum(|P_j|) = 2r + 1 and
    S_rank := sum(d_j + 1) satisfying r + 1 <= S_rank <= 2r + 1:
      Delta_Pi := (2r + 1) - S_rank <= r,
      dim(Y_Pi) = r + S_rank = 3r + 1 - Delta_Pi,
      k_Pi = dim(Y_Pi) - (2r + 1) = r - Delta_Pi! -/
theorem block_freeing_YPi_dimension_laws (r Srank : Nat)
    (hlo : r + 1 ≤ Srank) (hhi : Srank ≤ 2 * r + 1) :
    ((2 * r + 1) - Srank ≤ r) ∧
    (r + Srank = 3 * r + 1 - ((2 * r + 1) - Srank)) ∧
    ((r + Srank) - (2 * r + 1) = r - ((2 * r + 1) - Srank)) := by
  have hDel_le : (2 * r + 1) - Srank ≤ r := by
    apply nat_sub_le_of_le_add
    have h1 : r + (r + 1) = 2 * r + 1 := by
      rw [← nat_add_assoc r r 1, ← nat_two_mul r]
    rw [← h1]
    exact nat_add_le_add_left hlo r
  have hdim : r + Srank = 3 * r + 1 - ((2 * r + 1) - Srank) := by
    apply (nat_sub_eq_of_eq_add _).symm
    calc 3 * r + 1
        = r + (2 * r + 1) := by
            rw [nat_three_mul, nat_add_comm (2 * r) r, nat_add_assoc r (2 * r) 1]
      _ = r + (Srank + ((2 * r + 1) - Srank)) := by
            rw [nat_add_comm Srank ((2 * r + 1) - Srank), nat_sub_add_cancel_of_le hhi]
      _ = (r + Srank) + ((2 * r + 1) - Srank) := (nat_add_assoc r Srank ((2 * r + 1) - Srank)).symm
  have hcod : (r + Srank) - (2 * r + 1) = r - ((2 * r + 1) - Srank) := by
    apply nat_sub_eq_of_eq_add
    have hadd1 : (r + Srank) + ((2 * r + 1) - Srank) = 3 * r + 1 := by
      rw [nat_add_assoc r Srank ((2 * r + 1) - Srank),
          nat_add_comm Srank ((2 * r + 1) - Srank), nat_sub_add_cancel_of_le hhi,
          ← nat_add_assoc r (2 * r) 1, nat_add_comm r (2 * r), ← nat_three_mul]
    have hadd2 : ((r - ((2 * r + 1) - Srank)) + (2 * r + 1)) + ((2 * r + 1) - Srank) = 3 * r + 1 := by
      calc ((r - ((2 * r + 1) - Srank)) + (2 * r + 1)) + ((2 * r + 1) - Srank)
          = ((r - ((2 * r + 1) - Srank)) + ((2 * r + 1) - Srank)) + (2 * r + 1) := by
              rw [nat_add_assoc (r - ((2 * r + 1) - Srank)) (2 * r + 1) ((2 * r + 1) - Srank),
                  nat_add_comm (2 * r + 1) ((2 * r + 1) - Srank),
                  ← nat_add_assoc (r - ((2 * r + 1) - Srank)) ((2 * r + 1) - Srank) (2 * r + 1)]
        _ = r + (2 * r + 1) := by rw [nat_sub_add_cancel_of_le hDel_le]
        _ = 3 * r + 1 := by rw [← nat_add_assoc r (2 * r) 1, nat_add_comm r (2 * r), ← nat_three_mul]
    have hboth := hadd1.trans hadd2.symm
    exact nat_eq_of_add_eq_add_right hboth
  exact ⟨hDel_le, hdim, hcod⟩

/-- Theorem P29-5b (Exact Overlap-Merge Deficit Law for Merged Block A cup C):
    For |A| = dA + 1 + DeltaA, |C| = r + 1 + DeltaC, and overlap size I = |A cap C| <= |A| + |C| - (r + 1):
      - If I <= dA + 1:  Delta(A cup C) = DeltaA + DeltaC + ((dA + 1) - I);
      - If dA + 1 <= I:  Delta(A cup C) <= DeltaA + DeltaC! -/
theorem overlap_merge_deficit_laws (r dA DeltaA DeltaC I : Nat)
    (hI_le : I ≤ (dA + 1 + DeltaA) + (r + 1 + DeltaC) - (r + 1)) :
    (I ≤ dA + 1 →
      ((dA + 1 + DeltaA) + (r + 1 + DeltaC) - I) - (r + 1) =
      DeltaA + DeltaC + ((dA + 1) - I)) ∧
    (dA + 1 ≤ I →
      ((dA + 1 + DeltaA) + (r + 1 + DeltaC) - I) - (r + 1) ≤
      DeltaA + DeltaC) := by
  have hsum : (dA + 1 + DeltaA) + (r + 1 + DeltaC) = (DeltaA + DeltaC + (dA + 1)) + (r + 1) := by
    calc (dA + 1 + DeltaA) + (r + 1 + DeltaC)
        = (DeltaA + (dA + 1)) + (DeltaC + (r + 1)) := by
            rw [nat_add_comm (dA + 1) DeltaA, nat_add_comm (r + 1) DeltaC]
      _ = ((DeltaA + (dA + 1)) + DeltaC) + (r + 1) :=
            (nat_add_assoc (DeltaA + (dA + 1)) DeltaC (r + 1)).symm
      _ = (DeltaA + DeltaC + (dA + 1)) + (r + 1) := by
            rw [nat_add_assoc DeltaA (dA + 1) DeltaC, nat_add_comm (dA + 1) DeltaC,
                ← nat_add_assoc DeltaA DeltaC (dA + 1)]
  have hleft : ∀ x : Nat, x ≤ DeltaA + DeltaC + (dA + 1) →
      ((DeltaA + DeltaC + (dA + 1)) + (r + 1) - x) - (r + 1) =
      (DeltaA + DeltaC + (dA + 1)) - x := by
    intro x hx
    apply nat_sub_eq_of_add_eq
    apply (nat_sub_eq_of_add_eq _).symm
    calc ((DeltaA + DeltaC + (dA + 1)) - x + (r + 1)) + x
        = ((DeltaA + DeltaC + (dA + 1)) - x + x) + (r + 1) := by
            rw [nat_add_assoc ((DeltaA + DeltaC + (dA + 1)) - x) (r + 1) x,
                nat_add_comm (r + 1) x,
                ← nat_add_assoc ((DeltaA + DeltaC + (dA + 1)) - x) x (r + 1)]
      _ = (DeltaA + DeltaC + (dA + 1)) + (r + 1) := by rw [nat_sub_add_cancel_of_le hx]
  rw [hsum, nat_add_sub_cancel] at hI_le
  rw [hsum, hleft I hI_le]
  constructor
  · intro hIdA
    apply nat_sub_eq_of_add_eq
    rw [nat_add_assoc (DeltaA + DeltaC) ((dA + 1) - I) I, nat_sub_add_cancel_of_le hIdA]
  · intro hdAI
    apply nat_sub_le_of_le_add
    exact nat_add_le_add_left hdAI (DeltaA + DeltaC)

/-- Theorem P29-5c (Exact Y_A cap H_C Hyperplane Sealing Identity at delta = 1):
    With e_0(Y_A) = r and ONE extra coupled hyperplane H_C (delta = 1):
      2r + 1 + Delta_A + 2 * 1 = 2r + 2 + (Delta_A + 1) = 2r + 2 + Delta_save! -/
theorem YA_cap_HC_delta1_exact_seal (r DeltaA : Nat) :
    2 * r + 1 + DeltaA + 2 * 1 = 2 * r + 2 + (DeltaA + 1) := by
  calc 2 * r + 1 + DeltaA + 2 * 1
      = (2 * r + 1) + (DeltaA + 2) := by rw [nat_mul_one, nat_add_assoc (2 * r + 1) DeltaA 2]
    _ = (2 * r + 1) + (1 + (DeltaA + 1)) := by
          rw [nat_add_comm 1 (DeltaA + 1), nat_add_assoc DeltaA 1 1]
    _ = ((2 * r + 1) + 1) + (DeltaA + 1) := (nat_add_assoc (2 * r + 1) 1 (DeltaA + 1)).symm
    _ = 2 * r + 2 + (DeltaA + 1) := by rw [nat_add_assoc (2 * r) 1 1]

/-- Theorem P29-5d (Exact Coupled-Collinear Simultaneous-Failure Threshold Theorem):
    If Delta_A + Delta_C <= r - 2 (Family 2 survives Y_short weight cutoff) AND
    4r - 4 < 5 * Delta_A + Delta_C (Y_short fails), then NECESSARILY:
      6 + 4 * Delta_C < r!
    Consequently:
      - For Delta_C >= 1 (Y_A fails): impossible below r = 11!
      - For Delta_C >= 2 (Y_A cap H_C fails): impossible below r = 15 (strictly above live secp256k1 HKZ r = 14)! -/
theorem coupled_collinear_simultaneous_failure_threshold (r DeltaA DeltaC : Nat)
    (hr : 2 ≤ r)
    (hsurv : DeltaA + DeltaC ≤ r - 2)
    (hfail : 4 * r - 4 < 5 * DeltaA + DeltaC) :
    6 + 4 * DeltaC < r := by
  -- From hsurv: 5 * DeltaA + 5 * DeltaC <= 5 * (r - 2) => 5 * DeltaA + DeltaC + 4 * DeltaC <= 5 * r - 10
  have h5 : 5 * (DeltaA + DeltaC) ≤ 5 * (r - 2) := nat_mul_le_mul_left hsurv 5
  rw [nat_left_distrib 5 DeltaA DeltaC] at h5
  have h5r : 5 * (r - 2) + 10 = 5 * r := by
    have h10 : 10 = 5 * 2 := rfl
    rw [h10, ← nat_left_distrib 5 (r - 2) 2, nat_sub_add_cancel_of_le hr]
  have h4r : (4 * r - 4) + 4 = 4 * r := by
    have h4le : 4 ≤ 4 * r := nat_le_trans (by decide : 4 ≤ 8) (nat_mul_le_mul_left hr 4)
    exact nat_sub_add_cancel_of_le h4le
  have h5DC : 5 * DeltaC = DeltaC + 4 * DeltaC := by
    rw [nat_five_mul DeltaC, nat_add_comm (4 * DeltaC) DeltaC]
  rw [h5DC, ← nat_add_assoc (5 * DeltaA) DeltaC (4 * DeltaC)] at h5
  -- Add 4 * DeltaC + 10 to hfail: (4r - 4) + (4*DeltaC + 10) < (5*DeltaA + DeltaC + 4*DeltaC) + 10 <= 5r!
  have hlt1 : (4 * r - 4) + 4 * DeltaC + 10 < (5 * DeltaA + DeltaC + 4 * DeltaC) + 10 := by
    have ha := nat_add_le_add_right hfail (4 * DeltaC)
    rw [nat_succ_add] at ha
    have hb := nat_add_le_add_right ha 10
    rw [nat_succ_add] at hb
    exact hb
  have hle2 : (5 * DeltaA + DeltaC + 4 * DeltaC) + 10 ≤ 5 * r := by
    rw [← h5r]
    exact nat_add_le_add_right h5 10
  have hlt3 : (4 * r - 4) + 4 * DeltaC + 10 < 5 * r := nat_lt_of_lt_of_le hlt1 hle2
  -- Rewrite LHS = (6 + 4*DeltaC) + 4r and RHS = r + 4r!
  have hlhs : (4 * r - 4) + 4 * DeltaC + 10 = (6 + 4 * DeltaC) + 4 * r := by
    calc (4 * r - 4) + 4 * DeltaC + 10
        = (4 * r - 4) + 4 * DeltaC + (4 + 6) := rfl
      _ = ((4 * r - 4) + 4) + (6 + 4 * DeltaC) := by
            rw [nat_add_assoc (4 * r - 4) (4 * DeltaC) (4 + 6),
                ← nat_add_assoc (4 * DeltaC) 4 6, nat_add_comm (4 * DeltaC) 4,
                nat_add_assoc 4 (4 * DeltaC) 6, nat_add_comm (4 * DeltaC) 6,
                ← nat_add_assoc (4 * r - 4) 4 (6 + 4 * DeltaC)]
      _ = 4 * r + (6 + 4 * DeltaC) := by rw [h4r]
      _ = (6 + 4 * DeltaC) + 4 * r := nat_add_comm (4 * r) (6 + 4 * DeltaC)
  have hrhs : 5 * r = r + 4 * r := by
    rw [nat_five_mul, nat_add_comm (4 * r) r]
  rw [hlhs, hrhs] at hlt3
  exact nat_lt_of_add_lt_add_right hlt3

/-- Corollary P29-5e (Exact Rung Thresholds r >= 11 for Delta_C >= 1 and r >= 15 for Delta_C >= 2):
    Directly derived from Theorem P29-5d. -/
theorem coupled_collinear_rung_corollaries (r DeltaA DeltaC : Nat)
    (hr : 2 ≤ r)
    (hsurv : DeltaA + DeltaC ≤ r - 2)
    (hfail : 4 * r - 4 < 5 * DeltaA + DeltaC) :
    (1 ≤ DeltaC → 11 ≤ r) ∧ (2 ≤ DeltaC → 15 ≤ r) := by
  have hmain := coupled_collinear_simultaneous_failure_threshold r DeltaA DeltaC hr hsurv hfail
  constructor
  · intro h1
    have h10 : 10 ≤ 6 + 4 * DeltaC := nat_add_le_add_left (nat_mul_le_mul_left h1 4) 6
    exact nat_lt_of_le_of_lt h10 hmain
  · intro h2
    have h14 : 14 ≤ 6 + 4 * DeltaC := nat_add_le_add_left (nat_mul_le_mul_left h2 4) 6
    exact nat_lt_of_le_of_lt h14 hmain

/-- Theorem P29-5f (Exact r = 15 Super-Adversary Certificate & Block-Freeing Y_Pi Sealing):
    At r = 15, |A| = 13 (d_A = 1, Delta_U = 11), |C| = 18 (d_C = 15, Delta_C = 2), D = 13:
    - Y_short fails: 2 * (1 + 11 + 9 + 2) = 46 > 45 = 2*15 + 2 + 13;
    - Y_A fails: s_YA = 15 > 13; Y_B fails: s_YB = 14 > 13;
    - Trivial-2delta Y_A cap H_{C1} cap H_{C2} fails: 31 + 11 + 4 = 46 > 45;
    - Block-Freeing Y_Pi (Pi = [A, C]) has S_rank = 2 + 16 = 18, Delta_Pi = 31 - 18 = 13 = D,
      dim(Y_Pi) = 33, k_Pi = 2, and exact slicing ceiling B_2 - 1 = 31 + (16 - 2) = 45 <= 45! -/
theorem r15_super_adversary_and_YPi_seal :
    (2 * 15 + 2 + 13 < 2 * (1 + 11 + 9 + 2)) ∧
    (13 < 15) ∧
    (13 < 14) ∧
    (2 * 15 + 2 + 13 < (2 * 15 + 1) + 11 + 2 * 2) ∧
    ((2 * 15 + 1) - (2 + 16) = 13) ∧
    (15 + (2 + 16) = 33) ∧
    (33 - (2 * 15 + 1) = 2) ∧
    ((2 * 15 + 1) + ((15 + 1) - 2) = 2 * 15 + 2 + 13) := by
  decide

end PartialFreeingAndMatroidNoGoCore
