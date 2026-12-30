-- Exact discrete arithmetic core of Theorem B Step 3 (Big and Nef integral
-- line bundle L_eff on the blow-up X_{>= 4}): Euclidean floor divisions div2/div3,
-- universal intersection floor L_eff . L_{j,nu} >= 1, bigness 2 * L_eff^2 >= 3m,
-- and arithmetic sharpness controls on the uncoupled additive budget.
-- Zero explicit imports, literal [] axioms.

namespace UnconditionalMultilimbP1Closure.BigNefIntersectionFloor

def div2 : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => div2 n + 1

def div3 : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 => div3 n + 1

def sumFloorHalf : List Nat -> Nat
  | [] => 0
  | n :: t => div2 n + sumFloorHalf t

def sumPred : List Nat -> Nat
  | [] => 0
  | n :: t => (n - 1) + sumPred t

def sumList : List Nat -> Nat
  | [] => 0
  | x :: t => x + sumList t

def allGe4 : List Nat -> Prop
  | [] => True
  | n :: t => 4 <= n ∧ allGe4 t

def allGe1 : List Nat -> Prop
  | [] => True
  | x :: t => 1 <= x ∧ allGe1 t

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add a (b * k) b, ih]

private theorem nSubAddCancel {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m =>
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, ih (Nat.le_of_succ_le_succ h)]

private theorem nLeOfAddLeAddRight {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem nLeSubOfAddLe {a b c : Nat} (h : a + b <= c) : a <= c - b := by
  induction b generalizing c with
  | zero => exact h
  | succ k ih =>
    cases c with
    | zero => exact False.elim (Nat.not_lt_zero (a + k) h)
    | succ m =>
      rw [Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem nLtOfMulLtMulLeft {a b c : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_lt_of_le (Nat.mul_le_mul_left c hge) h)

/-- Exact Euclidean floor characterization of div2: 2 * div2 n <= n < 2 * (div2 n + 1). -/
theorem div2_euclidean_spec : ∀ n : Nat, 2 * div2 n <= n ∧ n < 2 * (div2 n + 1)
  | 0 => ⟨Nat.le_refl 0, by decide⟩
  | 1 => ⟨Nat.zero_le 1, by decide⟩
  | n + 2 => by
    have ⟨hlo, hhi⟩ := div2_euclidean_spec n
    change 2 * (div2 n + 1) <= n + 2 ∧ n + 2 < 2 * (div2 n + 1 + 1)
    rw [Nat.mul_add 2 (div2 n) 1, Nat.mul_add 2 (div2 n + 1) 1, Nat.mul_one 2]
    exact ⟨Nat.add_le_add_right hlo 2, Nat.add_lt_add_right hhi 2⟩

/-- Exact Euclidean floor characterization of div3: 3 * div3 n <= n < 3 * (div3 n + 1). -/
theorem div3_euclidean_spec : ∀ n : Nat, 3 * div3 n <= n ∧ n < 3 * (div3 n + 1)
  | 0 => ⟨Nat.le_refl 0, by decide⟩
  | 1 => ⟨Nat.zero_le 1, by decide⟩
  | 2 => ⟨Nat.zero_le 2, by decide⟩
  | n + 3 => by
    have ⟨hlo, hhi⟩ := div3_euclidean_spec n
    change 3 * (div3 n + 1) <= n + 3 ∧ n + 3 < 3 * (div3 n + 1 + 1)
    rw [Nat.mul_add 3 (div3 n) 1, Nat.mul_add 3 (div3 n + 1) 1, Nat.mul_one 3]
    exact ⟨Nat.add_le_add_right hlo 3, Nat.add_lt_add_right hhi 3⟩

private theorem leDiv3OfMulLe {a b : Nat} (h : 3 * a <= b) : a <= div3 b := by
  have hhi : b < 3 * (div3 b + 1) := (div3_euclidean_spec b).2
  have hlt : 3 * a < 3 * (div3 b + 1) := Nat.lt_of_le_of_lt h hhi
  exact Nat.le_of_lt_succ (nLtOfMulLtMulLeft hlt)

/-- Per-point multiplicity ratio for every k(P) = n >= 4: 3 * floor(n/2) <= 2 * (n - 1). -/
theorem floor_half_three_le_two_pred (n : Nat) (hn : 4 <= n) :
    3 * div2 n <= 2 * (n - 1) := by
  have h2 : 2 * div2 n <= n := (div2_euclidean_spec n).1
  have hmul : 6 * div2 n <= 3 * n := by
    have h6 : 6 * div2 n = 3 * (2 * div2 n) := by rw [← nMulAssoc 3 2 (div2 n)]
    rw [h6]
    exact Nat.mul_le_mul_left 3 h2
  have htarget : 3 * n <= 4 * (n - 1) := by
    have h1 : 4 * (n - 1) + 4 = 4 * n := by
      have hge1 : 1 <= n := Nat.le_trans (by decide : 1 <= 4) hn
      rw [← Nat.mul_add 4 (n - 1) 1, nSubAddCancel hge1]
    have h2' : 3 * n + 4 <= 4 * n := by
      have h4n : 4 * n = 3 * n + n := by rw [Nat.succ_mul 3 n]
      rw [h4n]
      exact Nat.add_le_add_left hn (3 * n)
    rw [← h1] at h2'
    exact nLeOfAddLeAddRight h2'
  have h6le : 2 * (3 * div2 n) <= 2 * (2 * (n - 1)) := by
    rw [← nMulAssoc 2 3 (div2 n), ← nMulAssoc 2 2 (n - 1)]
    exact Nat.le_trans hmul htarget
  exact Nat.le_of_mul_le_mul_left h6le (by decide : 0 < 2)

/-- Sharpness of the per-point ratio at n = 4: 3 * floor(4/2) = 2 * (4 - 1) = 6. -/
theorem floor_half_ratio_sharp_at_four : 3 * div2 4 = 2 * (4 - 1) := by decide

/-- List-level affine Group-A bound over arbitrary k(P) >= 4 points on L_{j,nu}:
    3 * sum floor(n_i / 2) <= 2 * sum (n_i - 1). -/
theorem list_affine_group_a_scaled_bound :
    ∀ (ns : List Nat), allGe4 ns -> 3 * sumFloorHalf ns <= 2 * sumPred ns
  | [], _ => Nat.le_refl 0
  | n :: t, ⟨hn, ht⟩ => by
    change 3 * (div2 n + sumFloorHalf t) <= 2 * ((n - 1) + sumPred t)
    rw [Nat.mul_add 3 (div2 n) (sumFloorHalf t), Nat.mul_add 2 (n - 1) (sumPred t)]
    exact Nat.add_le_add (floor_half_three_le_two_pred n hn) (list_affine_group_a_scaled_bound t ht)

/-- Floor consequence for affine Group-A points with sum(n_i - 1) <= rem:
    sum floor(n_i / 2) <= floor(2 * rem / 3). -/
theorem list_affine_group_a_floor_bound (ns : List Nat) (rem : Nat)
    (h4 : allGe4 ns) (hrem : sumPred ns <= rem) :
    sumFloorHalf ns <= div3 (2 * rem) := by
  have h1 : 3 * sumFloorHalf ns <= 2 * rem :=
    Nat.le_trans (list_affine_group_a_scaled_bound ns h4) (Nat.mul_le_mul_left 2 hrem)
  exact leDiv3OfMulLe h1

/-- Exact scaled parallel-class + Group-A bound (5/6 margin cleared by factor 6):
    6 * (floor(3*a_s/2) + floor(2*(2k - a_s)/3)) + 5 <= 6 * (3k) for all k >= 1, a_s <= 2k - 1. -/
theorem six_times_line_subtraction_strict_lt (k a_s : Nat)
    (hk : 1 <= k) (ha2 : a_s <= 2 * k - 1) :
    6 * (div2 (3 * a_s) + div3 (2 * (2 * k - a_s))) + 5 <= 6 * (3 * k) := by
  have h1 : 6 * div2 (3 * a_s) <= 9 * a_s := by
    have h6 : 6 * div2 (3 * a_s) = 3 * (2 * div2 (3 * a_s)) := by rw [← nMulAssoc 3 2]
    have h9 : 9 * a_s = 3 * (3 * a_s) := by rw [← nMulAssoc 3 3 a_s]
    rw [h6, h9]
    exact Nat.mul_le_mul_left 3 (div2_euclidean_spec (3 * a_s)).1
  have h2 : 6 * div3 (2 * (2 * k - a_s)) <= 4 * (2 * k - a_s) := by
    have h6 : 6 * div3 (2 * (2 * k - a_s)) = 2 * (3 * div3 (2 * (2 * k - a_s))) := by
      rw [← nMulAssoc 2 3]
    have h4 : 4 * (2 * k - a_s) = 2 * (2 * (2 * k - a_s)) := by rw [← nMulAssoc 2 2]
    rw [h6, h4]
    exact Nat.mul_le_mul_left 2 (div3_euclidean_spec (2 * (2 * k - a_s))).1
  have h2k1 : 1 <= 2 * k := Nat.le_trans (by decide : 1 <= 2) (Nat.mul_le_mul_left 2 hk)
  have ha_le_2k : a_s <= 2 * k := Nat.le_trans ha2 (Nat.sub_le (2 * k) 1)
  have hlin : 9 * a_s + 4 * (2 * k - a_s) = 4 * (2 * k) + 5 * a_s := by
    have h9 : 9 * a_s = 5 * a_s + 4 * a_s := by rw [← nAddMul 5 4 a_s]
    rw [h9, Nat.add_assoc (5 * a_s) (4 * a_s) (4 * (2 * k - a_s)),
        ← Nat.mul_add 4 a_s (2 * k - a_s), Nat.add_comm a_s (2 * k - a_s),
        nSubAddCancel ha_le_2k, Nat.add_comm (5 * a_s) (4 * (2 * k))]
  have ha5 : 5 * a_s + 5 <= 5 * (2 * k) := by
    have hstep : a_s + 1 <= 2 * k := by
      have h := Nat.add_le_add_right ha2 1
      rw [nSubAddCancel h2k1] at h
      exact h
    have h5 := Nat.mul_le_mul_left 5 hstep
    rw [Nat.mul_add 5 a_s 1, Nat.mul_one 5] at h5
    exact h5
  have hsum : 4 * (2 * k) + 5 * a_s + 5 <= 6 * (3 * k) := by
    rw [Nat.add_assoc (4 * (2 * k)) (5 * a_s) 5]
    have h18 : 6 * (3 * k) = 4 * (2 * k) + 5 * (2 * k) := by
      rw [← nMulAssoc 6 3 k, ← nMulAssoc 4 2 k, ← nMulAssoc 5 2 k, ← nAddMul 8 10 k]
    rw [h18]
    exact Nat.add_le_add_left ha5 (4 * (2 * k))
  rw [Nat.mul_add 6]
  have hcomb := Nat.add_le_add h1 h2
  rw [hlin] at hcomb
  exact Nat.le_trans (Nat.add_le_add_right hcomb 5) hsum

/-- Strict factor-6 inequality 6 * (inf_sub + aff_sub) < 6 * (3k). -/
theorem six_times_line_subtraction_lt_target (k a_s : Nat)
    (hk : 1 <= k) (ha2 : a_s <= 2 * k - 1) :
    6 * (div2 (3 * a_s) + div3 (2 * (2 * k - a_s))) < 6 * (3 * k) :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 5))
    (six_times_line_subtraction_strict_lt k a_s hk ha2)

/-- Universal integrality floor: L_eff . L_{j,nu} >= 1 for all k >= 1 and 1 <= a_s <= 2k - 1. -/
theorem line_intersection_ge_one_universal (k a_s : Nat)
    (hk : 1 <= k) (ha2 : a_s <= 2 * k - 1) :
    1 <= 3 * k - (div2 (3 * a_s) + div3 (2 * (2 * k - a_s))) := by
  have hlt : div2 (3 * a_s) + div3 (2 * (2 * k - a_s)) < 3 * k :=
    nLtOfMulLtMulLeft (six_times_line_subtraction_lt_target k a_s hk ha2)
  exact nLeSubOfAddLe (Nat.add_comm 1 _ ▸ hlt)

/-- End-to-end list-level intersection floor for arbitrary k(P) >= 4 affine points on L_{j,nu}:
    L_eff . L_{j,nu} = 3k - (inf_sub + sumFloorHalf ns) >= 1. -/
theorem line_intersection_list_ge_one (k a_s : Nat) (ns : List Nat)
    (hk : 1 <= k) (ha2 : a_s <= 2 * k - 1) (h4 : allGe4 ns) (hrem : sumPred ns <= 2 * k - a_s) :
    1 <= 3 * k - (div2 (3 * a_s) + sumFloorHalf ns) := by
  have haff : sumFloorHalf ns <= div3 (2 * (2 * k - a_s)) :=
    list_affine_group_a_floor_bound ns (2 * k - a_s) h4 hrem
  have hsub : div2 (3 * a_s) + sumFloorHalf ns <= div2 (3 * a_s) + div3 (2 * (2 * k - a_s)) :=
    Nat.add_le_add_left haff (div2 (3 * a_s))
  have hlt : div2 (3 * a_s) + div3 (2 * (2 * k - a_s)) < 3 * k :=
    nLtOfMulLtMulLeft (six_times_line_subtraction_lt_target k a_s hk ha2)
  exact nLeSubOfAddLe (Nat.add_comm 1 _ ▸ Nat.lt_of_le_of_lt hsub hlt)

/-- Bigness of L_eff in scaled integer form (2 * L_eff^2 = L_eff . D >= 3m):
    summing >= 1 over all 3m strict-transform lines plus any odd exceptional sum gives >= 3m. -/
theorem bigness_two_L_eff_sq_ge_three_m (lineInts : List Nat) (excSum m : Nat)
    (hlen : lineInts.length = 3 * m) (hge1 : allGe1 lineInts) :
    3 * m <= sumList lineInts + excSum := by
  have haux : ∀ (xs : List Nat), allGe1 xs -> xs.length <= sumList xs := by
    intro xs
    induction xs with
    | nil => intro _; exact Nat.le_refl 0
    | cons x t ih =>
      intro ⟨hx, ht⟩
      change t.length + 1 <= x + sumList t
      rw [Nat.add_comm t.length 1]
      exact Nat.add_le_add hx (ih ht)
  have hlines : 3 * m <= sumList lineInts := by rw [← hlen]; exact haux lineInts hge1
  exact Nat.le_trans hlines (Nat.le_add_right (sumList lineInts) excSum)

/-- Verification that n = 3 STILL satisfies the per-point ratio 3 * floor(3/2) <= 2 * (3 - 1). -/
theorem three_still_satisfies_per_point_ratio : 3 * div2 3 <= 2 * (3 - 1) := by decide

/-- Arithmetic sharpness control 1: adding an uncoupled +(m - a_s) penalty to the Step 3
    additive budget breaks strict positivity (< 3k) at k = 2, m = 4, a_s = 1 (1 + 2 + 3 = 6). -/
theorem nc_uncoupled_additive_budget_fails_pos_at_k2_a1 :
    ¬ (div2 (3 * 1) + div3 (2 * (2 * 2 - 1)) + (2 * 2 - 1) < 3 * 2) := by decide

/-- Arithmetic sharpness control 2: adding an uncoupled +(m - a_s) penalty to the Step 3
    additive budget breaks non-negativity (<= 3k) at k = 4, m = 8, a_s = 2 (3 + 4 + 6 = 13 > 12). -/
theorem nc_uncoupled_additive_budget_fails_nef_at_k4_a2 :
    ¬ (div2 (3 * 2) + div3 (2 * (2 * 4 - 2)) + (2 * 4 - 2) <= 3 * 4) := by decide

end UnconditionalMultilimbP1Closure.BigNefIntersectionFloor
