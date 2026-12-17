/- Standalone arithmetic for the five Round 74 comparisons.
   All ring calculations below use the local natural number laws.
   The definitions in the first section are copied from the locked file. -/

namespace Round74Target

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

def towerWeight : Nat → Nat
  | 0 => 1
  | e + 1 => 2 * towerWeight e + 2 * pow2 e

end Round74Target

namespace ToeplitzFrontier74
open Round74Target

/- Natural number algebra. The inductive arguments recurse on the second
   operand of addition and multiplication, where reduction is definitional. -/

theorem zero_add (x : Nat) : 0 + x = x := by
  induction x with
  | zero => rfl
  | succ x ih => exact congrArg Nat.succ ih

theorem succ_add (x y : Nat) : (x + 1) + y = (x + y) + 1 := by
  induction y with
  | zero => rfl
  | succ y ih => exact congrArg Nat.succ ih

theorem add_assoc (x y z : Nat) : (x + y) + z = x + (y + z) := by
  induction z with
  | zero => rfl
  | succ z ih => exact congrArg Nat.succ ih

theorem add_comm (x y : Nat) : x + y = y + x := by
  induction y with
  | zero => exact (zero_add x).symm
  | succ y ih => exact (congrArg Nat.succ ih).trans (succ_add y x).symm

theorem add_swap (x y z : Nat) : x + y + z = x + z + y := by
  rw [add_assoc, add_comm y z, add_assoc]

theorem add_exchange (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [← add_assoc, add_swap a b c, add_assoc (a + c)]

theorem add_cancel (a b t : Nat) (h : a + t = b + t) : a = b := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (Nat.succ.inj h)

theorem zero_mul (x : Nat) : 0 * x = 0 := by
  induction x with
  | zero => rfl
  | succ x ih => exact ih

theorem mul_one (x : Nat) : x * 1 = x :=
  zero_add x

theorem one_mul (x : Nat) : 1 * x = x := by
  induction x with
  | zero => rfl
  | succ x ih => exact congrArg Nat.succ ih

theorem mul_add (x y z : Nat) : x * (y + z) = x * y + x * z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    change x * (y + z) + x = x * y + (x * z + x)
    rw [ih, add_assoc]

theorem add_mul (x y z : Nat) : (x + y) * z = x * z + y * z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    change (x + y) * z + (x + y) = (x * z + x) + (y * z + y)
    rw [ih, add_exchange]

theorem succ_mul (x y : Nat) : (x + 1) * y = x * y + y := by
  rw [add_mul, one_mul]

theorem mul_comm (x y : Nat) : x * y = y * x := by
  induction y with
  | zero => exact (zero_mul x).symm
  | succ y ih =>
    change x * y + x = (y + 1) * x
    rw [ih, succ_mul]

theorem mul_assoc (x y z : Nat) : (x * y) * z = x * (y * z) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    change (x * y) * z + x * y = x * (y * z + y)
    rw [ih, mul_add]

theorem mul_swap (x y z : Nat) : x * y * z = x * z * y := by
  rw [mul_assoc, mul_comm y z, mul_assoc]

theorem mul_exchange (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [← mul_assoc, mul_swap a b c, mul_assoc (a * c)]

theorem twice (x : Nat) : 2 * x = x + x := by
  exact (succ_mul 1 x).trans (congrArg (fun u => u + x) (one_mul x))

theorem three_times (x : Nat) : 3 * x = 2 * x + x :=
  succ_mul 2 x

theorem double_double (x : Nat) : 2 * x + 2 * x = 4 * x :=
  (add_mul 2 2 x).symm

theorem fourfold_square (x : Nat) : (2 * x) * (2 * x) = 4 * (x * x) :=
  mul_exchange 2 x 2 x

/- Additive order, cancellation, and exact gaps. -/

theorem add_le_right {x y : Nat} (h : x ≤ y) (t : Nat) : x + t ≤ y + t := by
  induction t with
  | zero => exact h
  | succ t ih => exact Nat.succ_le_succ ih

theorem add_le_left {x y : Nat} (h : x ≤ y) (t : Nat) : t + x ≤ t + y := by
  rw [add_comm t x, add_comm t y]
  exact add_le_right h t

theorem add_lt_right {x y : Nat} (h : x < y) (t : Nat) : x + t < y + t := by
  change (x + t) + 1 ≤ y + t
  rw [← succ_add]
  exact add_le_right h t

theorem add_lt_left {x y : Nat} (h : x < y) (t : Nat) : t + x < t + y := by
  rw [add_comm t x, add_comm t y]
  exact add_lt_right h t

theorem add_pair_le {x y a b : Nat} (h : x ≤ y) (k : a ≤ b) : x + a ≤ y + b :=
  Nat.le_trans (add_le_right h a) (add_le_left k y)

theorem add_pair_lt {x y a b : Nat} (h : x < y) (k : a ≤ b) : x + a < y + b :=
  Nat.lt_of_lt_of_le (add_lt_right h a) (add_le_left k y)

theorem le_plus (x y : Nat) : x ≤ x + y :=
  add_le_left (Nat.zero_le y) x

theorem le_suffix (x y : Nat) : y ≤ x + y := by
  rw [add_comm]
  exact le_plus y x

theorem lt_plus (x : Nat) {y : Nat} (h : 1 ≤ y) : x < x + y :=
  add_le_left h x

theorem lt_suffix (y : Nat) {x : Nat} (h : 1 ≤ x) : y < x + y := by
  rw [add_comm]
  exact lt_plus y h

theorem add_le_cancel {x y t : Nat} (h : x + t ≤ y + t) : x ≤ y := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (Nat.le_of_succ_le_succ h)

theorem add_lt_cancel {x y t : Nat} (h : x + t < y + t) : x < y := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (Nat.le_of_succ_le_succ h)

theorem gap_exists {x y : Nat} (h : x ≤ y) : ∃ g : Nat, x + g = y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨g + 1, congrArg Nat.succ hg⟩

theorem positive_gap {x y : Nat} (h : x < y) : ∃ g : Nat, x + (g + 1) = y := by
  obtain ⟨g, hg⟩ := gap_exists (show x + 1 ≤ y from h)
  exact ⟨g, (succ_add x g).symm.trans hg⟩

theorem gap_unique {x y g d : Nat} (h : x + g = y) (k : x + d = y) : g = d :=
  add_cancel g d x ((add_comm g x).trans (h.trans (k.symm.trans (add_comm x d))))

theorem lt_iff_gap (x y : Nat) : x < y ↔ ∃ g : Nat, x + (g + 1) = y := by
  constructor
  · exact positive_gap
  · intro h
    obtain ⟨g, hg⟩ := h
    rw [← hg]
    exact lt_plus x (Nat.succ_le_succ (Nat.zero_le g))

theorem sum_zero_iff (x y : Nat) : x + y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hz := Nat.le_of_eq h
    exact ⟨Nat.eq_zero_of_le_zero (Nat.le_trans (le_plus x y) hz),
           Nat.eq_zero_of_le_zero (Nat.le_trans (le_suffix x y) hz)⟩
  · intro h
    rw [h.1, h.2]

/- Order on products. Strict comparison also determines whether the
   common scale can vanish. -/

theorem mul_le_left {x y : Nat} (h : x ≤ y) (t : Nat) : t * x ≤ t * y := by
  obtain ⟨g, hg⟩ := gap_exists h
  rw [← hg, mul_add]
  exact le_plus _ _

theorem mul_le_right {x y : Nat} (h : x ≤ y) (t : Nat) : x * t ≤ y * t := by
  rw [mul_comm x t, mul_comm y t]
  exact mul_le_left h t

theorem mul_pair_le {x y a b : Nat} (h : x ≤ y) (k : a ≤ b) : x * a ≤ y * b :=
  Nat.le_trans (mul_le_right h a) (mul_le_left k y)

theorem le_mul_right (x : Nat) {y : Nat} (h : 1 ≤ y) : x ≤ x * y :=
  Nat.le_trans (Nat.le_of_eq (mul_one x).symm) (mul_le_left h x)

theorem le_mul_left (y : Nat) {x : Nat} (h : 1 ≤ x) : y ≤ x * y := by
  rw [mul_comm]
  exact le_mul_right y h

theorem mul_pos {x y : Nat} (h : 1 ≤ x) (k : 1 ≤ y) : 1 ≤ x * y :=
  Nat.le_trans h (le_mul_right x k)

theorem mul_lt_left {x y t : Nat} (h : x < y) (ht : 1 ≤ t) : t * x < t * y :=
  Nat.lt_of_lt_of_le (lt_plus (t * x) ht) (mul_le_left (show x + 1 ≤ y from h) t)

theorem mul_lt_right {x y t : Nat} (h : x < y) (ht : 1 ≤ t) : x * t < y * t := by
  rw [mul_comm x t, mul_comm y t]
  exact mul_lt_left h ht

theorem mul_pair_lt {x y a b : Nat} (h : x < y) (k : a ≤ b) (ha : 1 ≤ a) :
    x * a < y * b :=
  Nat.lt_of_lt_of_le (mul_lt_right h ha) (mul_le_left k y)

theorem strict_scale {x t : Nat} (hx : 1 ≤ x) (ht : 2 ≤ t) : x < t * x :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq (one_mul x).symm)
    (mul_lt_right (show 1 < t from ht) hx)

theorem doubled_larger {x : Nat} (hx : 1 ≤ x) : x < 2 * x :=
  strict_scale hx Nat.le.refl

theorem mul_lt_cancel {x y t : Nat} (h : x * t < y * t) : x < y :=
  Nat.lt_of_not_ge (fun k => Nat.not_lt_of_ge (mul_le_right k t) h)

theorem mul_le_cancel {x y t : Nat} (h : x * t ≤ y * t) (ht : 1 ≤ t) : x ≤ y :=
  Nat.le_of_not_lt (fun k => Nat.not_lt_of_ge h (mul_lt_right k ht))

theorem mul_eq_cancel {x y t : Nat} (h : x * t = y * t) (ht : 1 ≤ t) : x = y :=
  Nat.le_antisymm (mul_le_cancel (Nat.le_of_eq h) ht)
    (mul_le_cancel (Nat.le_of_eq h.symm) ht)

theorem product_positive_parts {x y : Nat} (h : 1 ≤ x * y) : 1 ≤ x ∧ 1 ≤ y := by
  constructor
  · change 0 < x
    apply Nat.lt_of_not_ge
    intro hz
    have he : x * y = 0 := (congrArg (fun u => u * y)
      (Nat.eq_zero_of_le_zero hz)).trans (zero_mul y)
    exact Nat.not_succ_le_zero 0 (Nat.le_trans h (Nat.le_of_eq he))
  · change 0 < y
    apply Nat.lt_of_not_ge
    intro hz
    have he : x * y = 0 := congrArg (fun u => x * u) (Nat.eq_zero_of_le_zero hz)
    exact Nat.not_succ_le_zero 0 (Nat.le_trans h (Nat.le_of_eq he))

theorem product_zero_iff (x y : Nat) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro he
    cases Nat.lt_or_ge 0 x with
    | inr hx => exact Or.inl (Nat.eq_zero_of_le_zero hx)
    | inl hx =>
      apply Or.inr
      apply Nat.eq_zero_of_le_zero
      exact Nat.le_trans (le_mul_left y hx) (Nat.le_of_eq he)
  · intro h
    cases h with
    | inl hx => rw [hx, zero_mul]
    | inr hy => rw [hy]; rfl

theorem strict_product_iff (x y t : Nat) : x * t < y * t ↔ x < y ∧ 1 ≤ t := by
  constructor
  · intro h
    exact ⟨mul_lt_cancel h,
      (product_positive_parts (Nat.lt_of_le_of_lt (Nat.zero_le _) h)).2⟩
  · intro h
    exact mul_lt_right h.1 h.2

theorem product_gap {a b g : Nat} (h : a + g = b) (t : Nat) :
    a * t + g * t = b * t := by
  rw [← add_mul, h]

theorem product_one_iff (x y : Nat) : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro h
    have hp := product_positive_parts (Nat.le_of_eq h.symm)
    exact ⟨Nat.le_antisymm (Nat.le_trans (le_mul_right x hp.2) (Nat.le_of_eq h)) hp.1,
           Nat.le_antisymm (Nat.le_trans (le_mul_left y hp.1) (Nat.le_of_eq h)) hp.2⟩
  · intro h
    rw [h.1, h.2]

/- Squares and cross terms, including all boundary cases. -/

theorem square_mono {x y : Nat} (h : x ≤ y) : x * x ≤ y * y :=
  mul_pair_le h h

theorem square_strict {x y : Nat} (h : x < y) : x * x < y * y :=
  Nat.lt_of_le_of_lt (mul_le_left (Nat.le_of_lt h) x)
    (mul_lt_right h (Nat.lt_of_le_of_lt (Nat.zero_le x) h))

theorem square_le_iff (x y : Nat) : x * x ≤ y * y ↔ x ≤ y :=
  ⟨fun h => Nat.le_of_not_lt (fun k => Nat.not_lt_of_ge h (square_strict k)), square_mono⟩

theorem square_lt_iff (x y : Nat) : x * x < y * y ↔ x < y :=
  ⟨fun h => Nat.lt_of_not_ge (fun k => Nat.not_lt_of_ge (square_mono k) h), square_strict⟩

theorem square_injective {x y : Nat} (h : x * x = y * y) : x = y :=
  Nat.le_antisymm ((square_le_iff x y).mp (Nat.le_of_eq h))
    ((square_le_iff y x).mp (Nat.le_of_eq h.symm))

theorem square_dominates (x : Nat) : x ≤ x * x := by
  cases x with
  | zero => exact Nat.le.refl
  | succ n => exact le_mul_right _ (Nat.succ_le_succ (Nat.zero_le n))

theorem square_grows {x : Nat} (hx : 2 ≤ x) : x < x * x :=
  strict_scale (Nat.le_trans (show 1 ≤ 2 from Nat.le.step Nat.le.refl) hx) hx

theorem square_grows_iff (x : Nat) : x < x * x ↔ 2 ≤ x := by
  constructor
  · intro h
    exact mul_lt_cancel (Nat.lt_of_le_of_lt (Nat.le_of_eq (one_mul x)) h)
  · exact square_grows

theorem square_product (x y : Nat) : (x * y) * (x * y) = x * x * (y * y) :=
  mul_exchange x y x y

theorem rectangle_sum (a b c d : Nat) :
    (a + b) * (c + d) = (a * c + b * d) + (a * d + b * c) := by
  rw [add_mul, mul_add, mul_add, add_comm (b * c) (b * d), add_exchange]

theorem square_expand (x y : Nat) :
    (x + y) * (x + y) = (x * x + y * y) + 2 * (x * y) := by
  rw [rectangle_sum, mul_comm y x, twice]

theorem square_step (x : Nat) : (x + 1) * (x + 1) = x * x + (2 * x + 1) := by
  rw [square_expand, mul_one x, add_swap (x * x) (1 * 1) (2 * x)]
  rfl

theorem square_gap (x g : Nat) :
    (x + g) * (x + g) = x * x + (2 * x + g) * g := by
  rw [square_expand, add_mul, mul_assoc, add_assoc, add_comm (g * g)]

theorem square_gap_factor {x y g : Nat} (h : x + g = y) :
    x * x + (x + y) * g = y * y := by
  rw [← h, square_gap x g, twice, add_assoc x x g]

theorem sum_squares_le (x y : Nat) : x * x + y * y ≤ (x + y) * (x + y) := by
  rw [square_expand]
  exact le_plus _ _

theorem cross_gap {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x * x + y * y < (x + y) * (x + y) := by
  rw [square_expand]
  exact lt_plus _ (mul_pos (Nat.le.step Nat.le.refl) (mul_pos hx hy))

theorem cross_gap_at_least_two {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (x * x + y * y) + 2 ≤ (x + y) * (x + y) := by
  rw [square_expand]
  exact add_le_left (le_mul_right 2 (mul_pos hx hy)) _

theorem cross_gap_iff (x y : Nat) :
    x * x + y * y < (x + y) * (x + y) ↔ 1 ≤ x ∧ 1 ≤ y := by
  constructor
  · intro h
    have h' := Nat.lt_of_lt_of_le h (Nat.le_of_eq (square_expand x y))
    have ht : 0 < 2 * (x * y) := add_lt_cancel
      (t := x * x + y * y)
      (Nat.lt_of_le_of_lt (Nat.le_of_eq (zero_add _))
        (Nat.lt_of_lt_of_le h' (Nat.le_of_eq (add_comm _ _))))
    exact product_positive_parts (product_positive_parts ht).2
  · intro h
    exact cross_gap h.1 h.2

theorem cross_equality_iff (x y : Nat) :
    (x + y) * (x + y) = x * x + y * y ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have he : 2 * (x * y) = 0 :=
      gap_unique ((square_expand x y).symm.trans h) rfl
    have hc : x * y = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans
      (le_mul_left (x * y) (show 1 ≤ 2 from Nat.le.step Nat.le.refl)) (Nat.le_of_eq he))
    exact (product_zero_iff x y).mp hc
  · intro h
    rw [square_expand, (product_zero_iff x y).mpr h]
    rfl

/- The locked doubling recurrence. In particular the order equivalences
   make explicit which hypotheses are necessary as well as sufficient. -/

theorem pow2_double (n : Nat) : pow2 (n + 1) = pow2 n + pow2 n :=
  twice (pow2 n)

theorem pow2_pos (n : Nat) : 1 ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ n ih => exact mul_pos (Nat.le.step Nat.le.refl) ih

theorem pow2_step_strict (n : Nat) : pow2 n < pow2 (n + 1) :=
  doubled_larger (pow2_pos n)

theorem pow2_mono {i j : Nat} (h : i ≤ j) : pow2 i ≤ pow2 j := by
  induction h with
  | refl => exact Nat.le.refl
  | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (pow2_step_strict j))

theorem pow2_strict {i j : Nat} (h : i < j) : pow2 i < pow2 j :=
  Nat.lt_of_lt_of_le (pow2_step_strict i) (pow2_mono h)

theorem pow2_le_iff (i j : Nat) : pow2 i ≤ pow2 j ↔ i ≤ j :=
  ⟨fun h => Nat.le_of_not_lt (fun k => Nat.not_lt_of_ge h (pow2_strict k)), pow2_mono⟩

theorem pow2_lt_iff (i j : Nat) : pow2 i < pow2 j ↔ i < j :=
  ⟨fun h => Nat.lt_of_not_ge (fun k => Nat.not_lt_of_ge (pow2_mono k) h), pow2_strict⟩

theorem pow2_injective {i j : Nat} (h : pow2 i = pow2 j) : i = j :=
  Nat.le_antisymm ((pow2_le_iff i j).mp (Nat.le_of_eq h))
    ((pow2_le_iff j i).mp (Nat.le_of_eq h.symm))

theorem pow2_one_iff (i : Nat) : pow2 i = 1 ↔ i = 0 :=
  ⟨fun h => pow2_injective (j := 0) h, fun h => congrArg pow2 h⟩

theorem pow2_ge_two_iff (i : Nat) : 2 ≤ pow2 i ↔ 1 ≤ i :=
  pow2_le_iff 1 i

theorem pow2_add (i j : Nat) : pow2 (i + j) = pow2 i * pow2 j := by
  induction j with
  | zero => exact (mul_one (pow2 i)).symm
  | succ j ih =>
    change 2 * pow2 (i + j) = pow2 i * (2 * pow2 j)
    rw [ih, ← mul_assoc, mul_comm 2 (pow2 i), mul_assoc]

theorem pow2_shift_right (i : Nat) : pow2 (i + 1) = pow2 i * 2 :=
  pow2_add i 1

theorem pow2_shift_two (i : Nat) : pow2 (i + 2) = 4 * pow2 i :=
  (mul_assoc 2 2 (pow2 i)).symm

theorem pow2_twice (i : Nat) : pow2 (2 * i) = pow2 i * pow2 i := by
  rw [twice, pow2_add]

theorem pow2_fourfold (i : Nat) :
    pow2 (4 * i) = (pow2 i * pow2 i) * (pow2 i * pow2 i) := by
  rw [← double_double, pow2_add, pow2_twice]

theorem pow2_rect (a b c d : Nat) :
    pow2 (a + b) * pow2 (c + d) = pow2 (a + c) * pow2 (b + d) := by
  rw [← pow2_add, ← pow2_add, add_exchange]

theorem pow2_product_le_iff (a b c d : Nat) :
    pow2 a * pow2 b ≤ pow2 c * pow2 d ↔ a + b ≤ c + d := by
  rw [← pow2_add, ← pow2_add]
  exact pow2_le_iff _ _

theorem pow2_product_lt_iff (a b c d : Nat) :
    pow2 a * pow2 b < pow2 c * pow2 d ↔ a + b < c + d := by
  rw [← pow2_add, ← pow2_add]
  exact pow2_lt_iff _ _

theorem pow2_above_index (n : Nat) : n < pow2 n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ n ih => exact Nat.lt_of_le_of_lt ih (pow2_step_strict n)

theorem pow2_above_double (n : Nat) : 2 * n ≤ pow2 n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact mul_le_left (pow2_above_index n) 2

theorem pow2_twice_index_bound (n : Nat) : (n + 1) * (n + 1) ≤ pow2 (2 * n) := by
  rw [pow2_twice]
  exact square_mono (pow2_above_index n)

theorem pow2_sum_bound {a b : Nat} (h : a ≤ b) : pow2 a + pow2 b ≤ pow2 (b + 1) := by
  rw [pow2_double]
  exact add_le_right (pow2_mono h) _

theorem pow2_sum_strict_iff (a b : Nat) :
    pow2 a + pow2 b < pow2 (b + 1) ↔ a < b := by
  rw [pow2_double]
  exact ⟨fun h => (pow2_lt_iff a b).mp (add_lt_cancel h),
    fun h => add_lt_right (pow2_strict h) _⟩

theorem pow2_sum_equal_iff (a b : Nat) :
    pow2 a + pow2 b = pow2 (b + 1) ↔ a = b := by
  rw [pow2_double]
  exact ⟨fun h => pow2_injective (add_cancel _ _ _ h),
    fun h => congrArg (fun i => pow2 i + pow2 b) h⟩

/- Prefix sums use half-open index ranges. All identities are written
   without natural subtraction, so none silently truncate below zero. -/

def partialSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => partialSum f i + f i

theorem prefix_add (f g : Nat → Nat) (n : Nat) :
    partialSum (fun i => f i + g i) n = partialSum f n + partialSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialSum _ n + (f n + g n) = (partialSum f n + f n) + (partialSum g n + g n)
    rw [ih, add_exchange]

theorem prefix_scale (a : Nat) (f : Nat → Nat) (n : Nat) :
    partialSum (fun i => a * f i) n = a * partialSum f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialSum _ n + a * f n = a * (partialSum f n + f n)
    rw [ih, mul_add]

theorem prefix_concat (f : Nat → Nat) (m n : Nat) :
    partialSum f (m + n) = partialSum f m + partialSum (fun i => f (m + i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialSum f (m + n) + f (m + n) =
      partialSum f m + (partialSum (fun i => f (m + i)) n + f (m + n))
    rw [ih, add_assoc]

theorem prefix_compare {f g : Nat → Nat} (h : ∀ i, f i ≤ g i) (n : Nat) :
    partialSum f n ≤ partialSum g n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ n ih => exact add_pair_le ih (h n)

theorem prefix_congr {f g : Nat → Nat} (h : ∀ i, f i = g i) (n : Nat) :
    partialSum f n = partialSum g n :=
  Nat.le_antisymm (prefix_compare (fun i => Nat.le_of_eq (h i)) n)
    (prefix_compare (fun i => Nat.le_of_eq (h i).symm) n)

theorem prefix_const (a n : Nat) : partialSum (fun _ => a) n = a * n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => x + a) ih

theorem prefix_geometric (n : Nat) : partialSum pow2 n + 1 = pow2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (partialSum pow2 n + pow2 n) + 1 = pow2 (n + 1)
    rw [add_swap, ih, pow2_double]

theorem geometric_interval (m n : Nat) :
    partialSum (fun i => pow2 (m + i)) n + pow2 m = pow2 (m + n) := by
  rw [← prefix_geometric (m + n), prefix_concat, add_comm (partialSum pow2 m),
      add_assoc, prefix_geometric]

theorem geometric_tail (m n : Nat) :
    partialSum (fun i => pow2 (m + i)) n = pow2 m * partialSum pow2 n :=
  (prefix_congr (f := fun i => pow2 (m + i)) (g := fun i => pow2 m * pow2 i)
    (pow2_add m) n).trans (prefix_scale _ _ _)

theorem pow2_increment (m n : Nat) :
    pow2 (m + n) = pow2 m + pow2 m * partialSum pow2 n := by
  rw [← geometric_interval, geometric_tail, add_comm]

theorem prefix_pow2_strict (n : Nat) : partialSum pow2 n < pow2 n :=
  Nat.le_of_eq (prefix_geometric n)

theorem prefix_square_indices (n : Nat) :
    partialSum (fun i => 2 * i + 1) n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialSum _ n + (2 * n + 1) = (n + 1) * (n + 1)
    rw [ih, square_step]

/- Weight identities. These are statements about the displayed recurrence,
   independent of an interpretation in any polynomial ring. -/

theorem weight_formula (e : Nat) : towerWeight e = (e + 1) * pow2 e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change 2 * towerWeight e + 2 * pow2 e = (e + 1 + 1) * (2 * pow2 e)
    rw [ih, succ_mul (e + 1) (2 * pow2 e), ← mul_assoc 2 (e + 1),
        mul_comm 2 (e + 1), mul_assoc]

theorem weight_unique (w : Nat → Nat) (base : w 0 = 1)
    (step : ∀ e, w (e + 1) = 2 * w e + 2 * pow2 e) (n : Nat) :
    w n = towerWeight n := by
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [step, ih]
    rfl

theorem weight_split (e : Nat) : towerWeight e = e * pow2 e + pow2 e := by
  rw [weight_formula, succ_mul]

theorem power_le_weight (e : Nat) : pow2 e ≤ towerWeight e := by
  rw [weight_split]
  exact le_suffix _ _

theorem weight_pos (e : Nat) : 1 ≤ towerWeight e :=
  Nat.le_trans (pow2_pos e) (power_le_weight e)

theorem index_lt_weight (e : Nat) : e < towerWeight e :=
  Nat.lt_of_lt_of_le (pow2_above_index e) (power_le_weight e)

theorem weight_exceeds_power_iff (e : Nat) : pow2 e < towerWeight e ↔ 1 ≤ e := by
  rw [weight_formula]
  constructor
  · intro h
    exact Nat.le_of_succ_le_succ (mul_lt_cancel
      (Nat.lt_of_le_of_lt (Nat.le_of_eq (one_mul (pow2 e))) h))
  · intro he
    exact strict_scale (pow2_pos e) (Nat.succ_le_succ he)

theorem weight_equals_power_iff (e : Nat) : towerWeight e = pow2 e ↔ e = 0 := by
  constructor
  · intro h
    have h₁ := (weight_formula e).symm.trans (h.trans (one_mul (pow2 e)).symm)
    exact Nat.succ.inj (mul_eq_cancel h₁ (pow2_pos e))
  · intro h
    rw [h]
    rfl

theorem weight_double_step (e : Nat) :
    towerWeight (e + 1) = 2 * (towerWeight e + pow2 e) :=
  (mul_add 2 (towerWeight e) (pow2 e)).symm

theorem weight_more_than_double (e : Nat) : 2 * towerWeight e < towerWeight (e + 1) :=
  lt_plus _ (pow2_pos (e + 1))

theorem weight_at_most_fourfold (e : Nat) : towerWeight (e + 1) ≤ 4 * towerWeight e := by
  rw [← double_double]
  exact add_le_left (mul_le_left (power_le_weight e) 2) _

theorem weight_step_strict (e : Nat) : towerWeight e < towerWeight (e + 1) :=
  Nat.lt_trans (doubled_larger (weight_pos e)) (weight_more_than_double e)

theorem weight_mono {i j : Nat} (h : i ≤ j) : towerWeight i ≤ towerWeight j := by
  rw [weight_formula, weight_formula]
  exact mul_pair_le (Nat.succ_le_succ h) (pow2_mono h)

theorem weight_strict {i j : Nat} (h : i < j) : towerWeight i < towerWeight j :=
  Nat.lt_of_lt_of_le (weight_step_strict i) (weight_mono h)

theorem weight_injective {i j : Nat} (h : towerWeight i = towerWeight j) : i = j :=
  Nat.le_antisymm
    (Nat.le_of_not_lt (fun k => Nat.not_lt_of_ge (Nat.le_of_eq h) (weight_strict k)))
    (Nat.le_of_not_lt (fun k => Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (weight_strict k)))

theorem weight_square_upper (e : Nat) : towerWeight e ≤ pow2 (2 * e) := by
  rw [weight_formula, pow2_twice]
  exact mul_le_right (pow2_above_index e) _

theorem weight_square_lower (e : Nat) : (e + 1) * (e + 1) ≤ towerWeight e := by
  rw [weight_formula]
  exact mul_le_left (pow2_above_index e) _

theorem weight_shift (i j : Nat) :
    towerWeight (i + j) = towerWeight i * pow2 j + j * pow2 (i + j) := by
  rw [weight_formula, weight_formula, mul_assoc, ← pow2_add, ← add_mul, succ_add]

theorem weight_shift_strict {j : Nat} (i : Nat) (h : 1 ≤ j) :
    towerWeight i * pow2 j < towerWeight (i + j) := by
  rw [weight_shift]
  exact lt_plus _ (mul_pos h (pow2_pos _))

theorem weight_add_symmetric (i j : Nat) :
    towerWeight (i + j) + pow2 (i + j) =
    towerWeight i * pow2 j + towerWeight j * pow2 i := by
  rw [weight_shift, weight_formula j, mul_assoc (j + 1), mul_comm (pow2 j) (pow2 i),
      ← pow2_add, succ_mul, add_assoc]

theorem weight_twice (e : Nat) :
    towerWeight (2 * e) + pow2 (2 * e) = 2 * (towerWeight e * pow2 e) := by
  rw [twice e, weight_add_symmetric, twice]

theorem weight_increment (e : Nat) :
    towerWeight (e + 1) = towerWeight e + (towerWeight e + pow2 (e + 1)) := by
  change 2 * towerWeight e + pow2 (e + 1) = _
  rw [twice, add_assoc]

theorem weight_second_order (e : Nat) :
    towerWeight (e + 2) + 4 * towerWeight e = 4 * towerWeight (e + 1) := by
  change (2 * towerWeight (e + 1) + 2 * (2 * pow2 e)) + 4 * towerWeight e = _
  rw [add_assoc, ← mul_assoc 2 2 (pow2 e), add_comm (2 * 2 * pow2 e),
      ← double_double (towerWeight (e + 1))]
  exact congrArg (fun t => 2 * towerWeight (e + 1) + t)
    (show 4 * towerWeight e + 4 * pow2 e = 2 * towerWeight (e + 1) by
      rw [weight_double_step, ← mul_assoc, mul_add])

theorem weight_prefix_identity (n : Nat) :
    partialSum towerWeight n + pow2 n = n * pow2 n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialSum towerWeight n + towerWeight n + pow2 (n + 1) =
      (n + 1) * pow2 (n + 1) + 1
    rw [pow2_double, ← add_assoc, add_swap (partialSum towerWeight n) (towerWeight n),
        ih, add_swap (n * pow2 n) 1 (towerWeight n), add_swap _ 1 (pow2 n),
        add_swap (n * pow2 n) (towerWeight n) (pow2 n), ← weight_split,
        mul_add, ← weight_formula]

theorem weight_prefix_gap (n : Nat) :
    partialSum towerWeight n + 2 * pow2 n = towerWeight n + 1 := by
  rw [twice, ← add_assoc, weight_prefix_identity, add_swap, weight_split]

theorem weight_prefix_strict (n : Nat) : partialSum towerWeight n < towerWeight n := by
  have h : partialSum towerWeight n + 2 ≤ towerWeight n + 1 :=
    Nat.le_trans (add_le_left (le_mul_right 2 (pow2_pos n)) _)
      (Nat.le_of_eq (weight_prefix_gap n))
  exact Nat.le_of_succ_le_succ h

theorem adjacent_square_gap (x : Nat) :
    (x + 1) * (x + 1) = x * (x + 2) + 1 := by
  rw [square_step, mul_add x x 2, mul_comm x 2, add_assoc]

theorem adjacent_power_balance (n : Nat) :
    pow2 n * pow2 (n + 2) = pow2 (n + 1) * pow2 (n + 1) := by
  rw [← pow2_add, ← pow2_add, ← add_assoc, succ_add, add_assoc]
  rfl

theorem weight_log_concavity_gap (n : Nat) :
    towerWeight (n + 1) * towerWeight (n + 1) =
    towerWeight n * towerWeight (n + 2) + pow2 (2 * (n + 1)) := by
  rw [weight_formula, weight_formula, weight_formula, square_product,
      mul_exchange (n + 1) (pow2 n), adjacent_power_balance, pow2_twice,
      adjacent_square_gap, succ_mul]

theorem weight_strict_log_concavity (n : Nat) :
    towerWeight n * towerWeight (n + 2) < towerWeight (n + 1) * towerWeight (n + 1) := by
  rw [weight_log_concavity_gap]
  exact lt_plus _ (pow2_pos _)

/- Exact ranges for the five locked comparisons. No complexity model
   or reachability claim is needed for any of these implications. -/

theorem linear_quadratic_bound {j : Nat} (hj : 1 ≤ j) :
    2 * j + 2 < 8 * (j * j) + 2 * j := by
  have h : 2 < 8 * (j * j) :=
    Nat.lt_of_lt_of_le (show 2 < 8 from le_plus 3 5) (le_mul_right _ (mul_pos hj hj))
  rw [add_comm (2 * j) 2]
  exact add_lt_right h _

theorem linear_quadratic_iff (j : Nat) :
    2 * j + 2 < 8 * (j * j) + 2 * j ↔ 1 ≤ j := by
  constructor
  · intro h
    have h' : 2 < 8 * (j * j) :=
      add_lt_cancel (t := 2 * j)
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (add_comm 2 (2 * j))) h)
    have hpos : 1 ≤ 8 * (j * j) := Nat.lt_of_le_of_lt (Nat.zero_le _) h'
    exact (product_positive_parts (product_positive_parts hpos).2).1
  · exact linear_quadratic_bound

theorem quadratic_margin {j : Nat} (hj : 1 ≤ j) :
    (2 * j + 2) + 6 * (j * j) ≤ 8 * (j * j) + 2 * j := by
  have hb : 2 + 6 * (j * j) ≤ (2 + 6) * (j * j) := by
    rw [add_mul]
    exact add_le_right (le_mul_right 2 (mul_pos hj hj)) _
  rw [add_assoc, add_comm (2 * j)]
  exact add_le_right hb _

theorem quadratic_exact_step (j : Nat) :
    8 * ((j + 1) * (j + 1)) + 2 * (j + 1) =
    (8 * (j * j) + 2 * j) + (8 * (2 * j + 1) + 2) := by
  rw [square_step, mul_add 8, mul_add 2 j, mul_one, add_exchange]

theorem pow2_scaled_lt_iff (c x g : Nat) :
    pow2 c * x < pow2 (c + g) ↔ x < pow2 g := by
  rw [pow2_add, mul_comm (pow2 c) x, mul_comm (pow2 c)]
  exact ⟨fun h => mul_lt_cancel h, fun h => mul_lt_right h (pow2_pos c)⟩

theorem pow2_scaled_le_iff (c x g : Nat) :
    pow2 c * x ≤ pow2 (c + g) ↔ x ≤ pow2 g := by
  rw [pow2_add, mul_comm (pow2 c) x, mul_comm (pow2 c)]
  exact ⟨fun h => mul_le_cancel h (pow2_pos c), fun h => mul_le_right h _⟩

theorem pow2_scaled_eq_iff (c x g : Nat) :
    pow2 c * x = pow2 (c + g) ↔ x = pow2 g := by
  rw [pow2_add, mul_comm (pow2 c) x, mul_comm (pow2 c)]
  exact ⟨fun h => mul_eq_cancel h (pow2_pos c),
    fun h => congrArg (fun y => y * pow2 c) h⟩

theorem pow2_scaled_gap {x g t : Nat} (c : Nat) (h : x + t = pow2 g) :
    pow2 c * x + pow2 c * t = pow2 (c + g) := by
  rw [← mul_add, h, pow2_add]

theorem pow2_shift_ge_iff (b d : Nat) :
    pow2 b * 2 ≤ pow2 (b + d) ↔ 1 ≤ d :=
  (pow2_scaled_le_iff b 2 d).trans (pow2_ge_two_iff d)

theorem pow2_shift_gt_iff (b d : Nat) :
    pow2 b * 2 < pow2 (b + d) ↔ 2 ≤ d :=
  (pow2_scaled_lt_iff b 2 d).trans (pow2_lt_iff 1 d)

theorem pow2_shift_eq_iff (b d : Nat) :
    pow2 b * 2 = pow2 (b + d) ↔ d = 1 := by
  rw [← pow2_shift_right]
  constructor
  · intro h
    exact gap_unique (x := b) (g := d) (d := 1) (pow2_injective h.symm) rfl
  · intro h
    rw [h]

theorem two_power_comparisons_iff (c g x b d : Nat) :
    (pow2 c * x < pow2 (c + g) ∧ pow2 b * 2 ≤ pow2 (b + d)) ↔
    (x < pow2 g ∧ 1 ≤ d) :=
  ⟨fun h => ⟨(pow2_scaled_lt_iff c x g).mp h.1, (pow2_shift_ge_iff b d).mp h.2⟩,
   fun h => ⟨(pow2_scaled_lt_iff c x g).mpr h.1, (pow2_shift_ge_iff b d).mpr h.2⟩⟩

theorem triple_margin (a m : Nat) :
    (2 * a + a) * m = (2 * a) * m + a * m :=
  add_mul _ _ _

theorem triple_form (a m : Nat) : (2 * a + a) * m = 3 * (a * m) := by
  rw [← three_times, mul_assoc]

theorem triple_strict_iff (a m : Nat) :
    (2 * a) * m < (2 * a + a) * m ↔ 1 ≤ a ∧ 1 ≤ m := by
  constructor
  · intro h
    have hu := (strict_product_iff _ _ _).mp h
    have ha : 0 < a := add_lt_cancel (t := 2 * a)
      (Nat.lt_of_le_of_lt (Nat.le_of_eq (zero_add _))
        (Nat.lt_of_lt_of_le hu.1 (Nat.le_of_eq (add_comm _ _))))
    exact ⟨ha, hu.2⟩
  · intro h
    exact mul_lt_right (lt_plus _ h.1) h.2

theorem triple_comparisons_iff (a r m : Nat) :
    ((2 * a) * m < (2 * a + a) * m ∧ r * m < (2 * a + a) * m) ↔
    (1 ≤ a ∧ r < 2 * a + a ∧ 1 ≤ m) := by
  constructor
  · intro h
    have p := (triple_strict_iff a m).mp h.1
    exact ⟨p.1, mul_lt_cancel h.2, p.2⟩
  · intro h
    exact ⟨(triple_strict_iff a m).mpr ⟨h.1, h.2.2⟩, mul_lt_right h.2.1 h.2.2⟩

theorem square_ge_four {r : Nat} (h : 2 ≤ r) : 4 ≤ r * r :=
  square_mono h

theorem square_exceeds_two_iff (r : Nat) : 2 < r * r ↔ 2 ≤ r := by
  constructor
  · intro h
    exact (square_lt_iff 1 r).mp (Nat.lt_trans (show 1 < 2 from Nat.le.refl) h)
  · intro h
    exact Nat.lt_of_lt_of_le (show 2 < 4 from Nat.le.step Nat.le.refl) (square_ge_four h)

theorem double_square_strict_iff (r : Nat) : 2 * r < 2 * (r * r) ↔ 2 ≤ r := by
  constructor
  · intro h
    have k : r * 2 < (r * r) * 2 := by
      rw [mul_comm r 2, mul_comm (r * r) 2]
      exact h
    exact (square_grows_iff r).mp (mul_lt_cancel k)
  · intro h
    exact mul_lt_left (square_grows h) (Nat.le.step Nat.le.refl)

theorem quartic_strict_iff (r : Nat) : 2 * (r * r) < (r * r) * (r * r) ↔ 2 ≤ r := by
  constructor
  · intro h
    exact (square_exceeds_two_iff r).mp (mul_lt_cancel h)
  · intro h
    have hr : 2 < r * r := (square_exceeds_two_iff r).mpr h
    exact mul_lt_right hr (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)

theorem quartic_comparisons_iff (r w : Nat) :
    ((2 * r) * w < (2 * (r * r)) * w ∧
     (2 * (r * r)) * w < ((r * r) * (r * r)) * w) ↔ 2 ≤ r ∧ 1 ≤ w := by
  constructor
  · intro h
    have p := (strict_product_iff _ _ _).mp h.2
    exact ⟨(quartic_strict_iff r).mp p.1, p.2⟩
  · intro h
    exact ⟨mul_lt_right ((double_square_strict_iff r).mpr h.1) h.2,
           mul_lt_right ((quartic_strict_iff r).mpr h.1) h.2⟩

theorem scaled_square_factor (r w : Nat) : (2 * (r * r)) * w = ((2 * r) * w) * r := by
  rw [← mul_assoc 2 r, mul_swap (2 * r)]

theorem scaled_quartic_factor (r w : Nat) :
    2 * (((r * r) * (r * r)) * w) = ((2 * (r * r)) * w) * (r * r) := by
  rw [← mul_assoc, ← mul_assoc, mul_swap (2 * (r * r))]

theorem scaled_square_doubles {r : Nat} (h : 2 ≤ r) (w : Nat) :
    ((2 * r) * w) * 2 ≤ (2 * (r * r)) * w := by
  rw [scaled_square_factor]
  exact mul_le_left h _

theorem scaled_quartic_doubles {r : Nat} (h : 2 ≤ r) (w : Nat) :
    ((2 * (r * r)) * w) * 2 ≤ ((r * r) * (r * r)) * w := by
  rw [mul_swap, mul_swap 2 (r * r) 2]
  exact mul_le_right (mul_le_right (square_ge_four h) _) _

theorem scaled_quartic_quadruples {r : Nat} (h : 2 ≤ r) (w : Nat) :
    ((2 * r) * w) * 4 ≤ ((r * r) * (r * r)) * w :=
  Nat.le_trans (Nat.le_of_eq (mul_assoc ((2 * r) * w) 2 2).symm)
    (Nat.le_trans (mul_le_right (scaled_square_doubles h w) 2) (scaled_quartic_doubles h w))

theorem weight_and_cross_iff (e x y : Nat) :
    (towerWeight e = (e + 1) * pow2 e ∧
      x * x + y * y < (x + y) * (x + y)) ↔ (1 ≤ x ∧ 1 ≤ y) :=
  ⟨fun h => (cross_gap_iff x y).mp h.2,
   fun h => ⟨weight_formula e, cross_gap h.1 h.2⟩⟩

/- Restore the literal natural subtraction in the window length. This
   bridges the first locked inequality and the stated size comparison. -/

def windowLength (j : Nat) : Nat := 8 * (j * j) + 2 * j - 2

theorem remove_two {n : Nat} (h : 2 ≤ n) : n - 2 + 2 = n := by
  obtain ⟨g, hg⟩ := gap_exists h
  rw [← hg, add_comm 2 g]
  rfl

theorem window_restore {j : Nat} (hj : 1 ≤ j) :
    windowLength j + 2 = 8 * (j * j) + 2 * j :=
  remove_two (Nat.le_trans (le_mul_right 2 hj) (le_suffix _ _))

theorem window_unique {j n : Nat} (hj : 1 ≤ j) (h : n + 2 = 8 * (j * j) + 2 * j) :
    n = windowLength j :=
  add_cancel _ _ 2 (h.trans (window_restore hj).symm)

theorem window_strict {j : Nat} (hj : 1 ≤ j) : 2 * j < windowLength j :=
  add_lt_cancel (t := 2) (Nat.lt_of_lt_of_le (linear_quadratic_bound hj)
    (Nat.le_of_eq (window_restore hj).symm))

theorem window_strict_iff (j : Nat) : 2 * j < windowLength j ↔ 1 ≤ j := by
  constructor
  · intro h
    cases j with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
  · exact window_strict

theorem window_positive_iff (j : Nat) : 1 ≤ windowLength j ↔ 1 ≤ j := by
  constructor
  · intro h
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 h)
    | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
  · intro h
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (window_strict h)

theorem window_exact_gap {j : Nat} (hj : 1 ≤ j) :
    windowLength j = 2 * j + (8 * (j * j) - 2) := by
  have h8 : 2 ≤ 8 * (j * j) :=
    Nat.le_trans (le_plus 2 6) (le_mul_right 8 (mul_pos hj hj))
  apply Eq.symm
  apply window_unique hj
  rw [add_assoc, remove_two h8, add_comm]

theorem window_lower_quadratic {j : Nat} (hj : 1 ≤ j) :
    8 * (j * j) ≤ windowLength j := by
  apply add_le_cancel (t := 2)
  rw [window_restore hj]
  exact add_le_left (le_mul_right 2 hj) _

theorem window_upper_quadratic {j : Nat} (hj : 1 ≤ j) :
    windowLength j < 10 * (j * j) := by
  have h := add_le_left (mul_le_left (square_dominates j) 2) (8 * (j * j))
  have hlt : windowLength j < windowLength j + 2 := lt_plus _ (Nat.le.step Nat.le.refl)
  exact Nat.lt_of_lt_of_le hlt (Nat.le_trans (Nat.le_of_eq (window_restore hj))
    (Nat.le_trans h (Nat.le_of_eq (add_mul 8 2 (j * j)).symm)))

theorem window_step {j : Nat} (hj : 1 ≤ j) :
    windowLength (j + 1) = windowLength j + (8 * (2 * j + 1) + 2) := by
  apply add_cancel _ _ 2
  rw [window_restore (Nat.le_trans hj (le_plus j 1)), quadratic_exact_step,
      add_swap (windowLength j), window_restore hj]

theorem window_strict_mono {i j : Nat} (h : i < j) : windowLength i < windowLength j := by
  cases Nat.lt_or_ge 0 i with
  | inl hi =>
    have hj := Nat.lt_trans hi h
    apply add_lt_cancel (t := 2)
    rw [window_restore hi, window_restore hj]
    exact add_pair_lt (mul_lt_left (square_strict h) (le_plus 1 7))
      (mul_le_left (Nat.le_of_lt h) 2)
  | inr hi =>
    have hj : 1 ≤ j := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    rw [Nat.eq_zero_of_le_zero hi]
    exact (window_positive_iff j).mpr hj

/- Why a complete independent count certifies a sound, duplicate-free
   pair report. Boolean matrices represent sets. Their cardinalities are
   sums of indicator values. No assumption about the source of hits enters
   the argument, and zero-sized rectangles are allowed. -/

theorem equal_parts_of_equal_sums {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d)
    (heq : a + c = b + d) : a = b ∧ c = d := by
  have hba : b ≤ a := add_le_cancel (t := c)
    (Nat.le_trans (add_le_left hcd b) (Nat.le_of_eq heq.symm))
  have h₁ := Nat.le_antisymm hab hba
  have h₂ : a + d = b + d := congrArg (fun x => x + d) h₁
  exact ⟨h₁, gap_unique heq h₂⟩

theorem partial_bounded_mono (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i ≤ g i) : partialSum f n ≤ partialSum g n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ n ih =>
    have hm := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    exact add_pair_le hm (h n (Nat.lt_succ_self n))

theorem partial_bounded_rigid (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i ≤ g i)
    (heq : partialSum f n = partialSum g n) :
    ∀ i, i < n → f i = g i := by
  induction n with
  | zero =>
    intro i hi
    exact False.elim (Nat.not_succ_le_zero i hi)
  | succ n ih =>
    have hp : ∀ i, i < n → f i ≤ g i :=
      fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))
    have parts := equal_parts_of_equal_sums
      (partial_bounded_mono f g n hp) (h n (Nat.lt_succ_self n)) heq
    intro i hi
    cases Nat.lt_or_ge i n with
    | inl hlo => exact ih hp parts.1 i hlo
    | inr hhi =>
      have hit : i = n := Nat.le_antisymm (Nat.le_of_succ_le_succ hi) hhi
      rw [hit]
      exact parts.2

def bitValue : Bool → Nat
  | false => 0
  | true => 1

theorem bit_order {u v : Bool} (h : u = true → v = true) : bitValue u ≤ bitValue v := by
  cases u with
  | false => exact Nat.zero_le _
  | true =>
    rw [h rfl]
    exact Nat.le.refl

theorem bit_injective {u v : Bool} (h : bitValue u = bitValue v) : u = v := by
  cases u <;> cases v
  · rfl
  · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_eq h.symm))
  · exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_eq h))
  · rfl

def rowCount (f : Nat → Nat → Bool) (n i : Nat) : Nat :=
  partialSum (fun j => bitValue (f i j)) n

def pairCount (f : Nat → Nat → Bool) (m n : Nat) : Nat :=
  partialSum (rowCount f n) m

theorem sound_row_counts {f g : Nat → Nat → Bool} {m n : Nat}
    (hs : ∀ i, i < m → ∀ j, j < n → f i j = true → g i j = true) :
    ∀ i, i < m → rowCount f n i ≤ rowCount g n i := by
  intro i hi
  exact partial_bounded_mono (fun j => bitValue (f i j)) (fun j => bitValue (g i j)) n
    (fun j hj => bit_order (hs i hi j hj))

theorem sound_count_le {f g : Nat → Nat → Bool} {m n : Nat}
    (hs : ∀ i, i < m → ∀ j, j < n → f i j = true → g i j = true) :
    pairCount f m n ≤ pairCount g m n :=
  partial_bounded_mono _ _ m (sound_row_counts hs)

theorem exact_from_sound_count {f g : Nat → Nat → Bool} {m n : Nat}
    (hs : ∀ i, i < m → ∀ j, j < n → f i j = true → g i j = true)
    (heq : pairCount f m n = pairCount g m n) :
    ∀ i, i < m → ∀ j, j < n → f i j = g i j := by
  intro i hi j hj
  have erow := partial_bounded_rigid (rowCount f n) (rowCount g n) m
    (sound_row_counts hs) heq i hi
  have ebit := partial_bounded_rigid (fun k => bitValue (f i k))
    (fun k => bitValue (g i k)) n (fun k hk => bit_order (hs i hi k hk)) erow j hj
  exact bit_injective ebit

theorem sound_omission_strict {f g : Nat → Nat → Bool} {m n i j : Nat}
    (hs : ∀ a, a < m → ∀ b, b < n → f a b = true → g a b = true)
    (hi : i < m) (hj : j < n) (miss : f i j ≠ g i j) :
    pairCount f m n < pairCount g m n :=
  Nat.lt_of_le_of_ne (sound_count_le hs)
    (fun he => miss (exact_from_sound_count hs he i hi j hj))

/- Epoch 2. Coverage of verification rows.
   The model fixes samples at both ends. A distance t between consecutive
   samples leaves t minus one internal rows. A fault affects every row of
   a nonempty interval, so there are t minus d possible missed starts for
   a fault of length d, with subtraction truncated below zero.
   No arithmetic on matrix entries or computational complexity is assumed. -/

theorem remove_trailing_sum (u v : Nat) : (u + v) - v = u := by
  induction v with
  | zero => rfl
  | succ v ih => exact (Nat.succ_sub_succ_eq_sub (u + v) v).trans ih

theorem restore_clipped {u d : Nat} (h : d ≤ u) : u - d + d = u := by
  obtain ⟨g, hg⟩ := gap_exists h
  have h' := (add_comm g d).trans hg
  rw [← h', remove_trailing_sum]

theorem clipped_zero {u d : Nat} (h : u ≤ d) : u - d = 0 := by
  induction d generalizing u with
  | zero =>
    exact Nat.eq_zero_of_le_zero h
  | succ d ih =>
    cases u with
    | zero => exact Nat.zero_sub _
    | succ u =>
      exact (Nat.succ_sub_succ_eq_sub u d).trans (ih (Nat.le_of_succ_le_succ h))

theorem clipped_zero_iff (u d : Nat) : u - d = 0 ↔ u ≤ d :=
  ⟨Nat.le_of_sub_eq_zero, clipped_zero⟩

theorem clipped_budget (u d : Nat) : u ≤ u - d + d := by
  cases Nat.le_total u d with
  | inl h => exact Nat.le_trans h (le_suffix _ _)
  | inr h => exact Nat.le_of_eq (restore_clipped h).symm

theorem clipped_le_iff (u d b : Nat) : u - d ≤ b ↔ u ≤ b + d := by
  constructor
  · intro h
    exact Nat.le_trans (clipped_budget u d) (add_le_right h d)
  · intro h
    cases Nat.le_total u d with
    | inl hz =>
      rw [clipped_zero hz]
      exact Nat.zero_le _
    | inr hp =>
      exact add_le_cancel (t := d) (Nat.le_trans (Nat.le_of_eq (restore_clipped hp)) h)

theorem clipped_start_iff (u d i : Nat) : i < u - d ↔ i + d < u :=
  ⟨fun h => Nat.lt_of_not_ge (fun k => Nat.not_lt_of_ge ((clipped_le_iff u d i).mpr k) h),
   fun h => Nat.lt_of_not_ge (fun k => Nat.not_lt_of_ge ((clipped_le_iff u d i).mp k) h)⟩

theorem missed_start_iff {a b t : Nat} (h : a + t = b) (d i : Nat) :
    i < t - d ↔ (a + 1 + i) + d ≤ b := by
  rw [← h, add_assoc a 1 i, add_assoc a (1 + i) d, add_assoc 1 i d,
      add_comm 1 (i + d)]
  apply Iff.trans (clipped_start_iff t d i)
  constructor
  · intro hh
    exact add_le_left hh a
  · intro hh
    apply add_le_cancel (t := a)
    rw [add_comm _ a, add_comm t a]
    exact hh

theorem bounded_sum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    partialSum f n = partialSum g n :=
  Nat.le_antisymm (partial_bounded_mono f g n (fun i hi => Nat.le_of_eq (h i hi)))
    (partial_bounded_mono g f n (fun i hi => Nat.le_of_eq (h i hi).symm))

theorem partial_sum_zero_iff (f : Nat → Nat) (n : Nat) :
    partialSum f n = 0 ↔ ∀ i, i < n → f i = 0 := by
  have hz : partialSum (fun _ => 0) n = 0 := (prefix_const 0 n).trans (zero_mul n)
  constructor
  · intro h i hi
    have eql := partial_bounded_rigid (fun _ => 0) f n (fun j _ => Nat.zero_le _)
      (hz.trans h.symm) i hi
    exact eql.symm
  · intro h
    exact (bounded_sum_congr (g := fun _ => 0) h).trans hz

def missedStarts (dist : Nat → Nat) (n d : Nat) : Nat :=
  partialSum (fun i => dist i - d) n

theorem missed_starts_zero_iff (dist : Nat → Nat) (n d : Nat) :
    missedStarts dist n d = 0 ↔ ∀ i, i < n → dist i ≤ d := by
  unfold missedStarts
  apply Iff.trans (partial_sum_zero_iff _ _)
  exact ⟨fun h i hi => (clipped_zero_iff _ _).mp (h i hi),
         fun h i hi => clipped_zero (h i hi)⟩

theorem missed_starts_concat (dist : Nat → Nat) (m n d : Nat) :
    missedStarts dist (m + n) d =
      missedStarts dist m d + missedStarts (fun i => dist (m + i)) n d :=
  prefix_concat (fun i => dist i - d) m n

theorem missed_starts_nonincreasing (dist : Nat → Nat) (n : Nat)
    {a b : Nat} (h : a ≤ b) : missedStarts dist n b ≤ missedStarts dist n a := by
  apply prefix_compare
  intro i
  exact (clipped_le_iff _ _ _).mpr
    (Nat.le_trans (clipped_budget (dist i) a) (add_le_left h _))

theorem interval_capacity (dist : Nat → Nat) (n d : Nat) :
    partialSum dist n ≤ missedStarts dist n d + d * n := by
  have bound := prefix_compare (f := dist) (g := fun i => (dist i - d) + d)
    (fun i => clipped_budget _ _) n
  have e := (prefix_add (fun i => dist i - d) (fun _ => d) n).trans
    (congrArg (fun v => missedStarts dist n d + v) (prefix_const d n))
  exact Nat.le_trans bound (Nat.le_of_eq e)

theorem unavoidable_misses (dist : Nat → Nat) (n d : Nat) :
    partialSum dist n - d * n ≤ missedStarts dist n d :=
  (clipped_le_iff _ _ _).mpr (interval_capacity dist n d)

theorem capacity_exact_when_long {dist : Nat → Nat} {n d : Nat}
    (h : ∀ i, i < n → d ≤ dist i) :
    missedStarts dist n d + d * n = partialSum dist n := by
  unfold missedStarts
  rw [← prefix_const d n, ← prefix_add]
  exact bounded_sum_congr (fun i hi => restore_clipped (h i hi))

theorem capacity_exact_when_short {dist : Nat → Nat} {n d : Nat}
    (h : ∀ i, i < n → dist i ≤ d) : partialSum dist n ≤ d * n :=
  Nat.le_trans (partial_bounded_mono dist (fun _ => d) n h)
    (Nat.le_of_eq (prefix_const d n))

def adjacentSizes (dist : Nat → Nat) (n q : Nat) : Prop :=
  ∀ i, i < n → q ≤ dist i ∧ dist i ≤ q + 1

theorem balanced_profile {dist : Nat → Nat} {n q : Nat}
    (h : adjacentSizes dist n q) (d : Nat) :
    missedStarts dist n d = partialSum dist n - d * n := by
  cases Nat.lt_or_ge q d with
  | inl hu =>
    have hsmall : ∀ i, i < n → dist i ≤ d := fun i hi => Nat.le_trans (h i hi).2 hu
    exact ((missed_starts_zero_iff _ _ _).mpr hsmall).trans
      (clipped_zero (capacity_exact_when_short hsmall)).symm
  | inr hl =>
    have hlarge : ∀ i, i < n → d ≤ dist i := fun i hi => Nat.le_trans hl (h i hi).1
    have e := capacity_exact_when_long hlarge
    exact (remove_trailing_sum (missedStarts dist n d) (d * n)).symm.trans
      (congrArg (fun u => u - d * n) e)

theorem balanced_minimizes_misses {f g : Nat → Nat} {n q : Nat}
    (hb : adjacentSizes f n q) (hs : partialSum f n = partialSum g n) (d : Nat) :
    missedStarts f n d ≤ missedStarts g n d := by
  rw [balanced_profile hb, hs]
  exact unavoidable_misses _ _ _

/- Two spans on opposite sides of consecutive mandatory checks.
   The distance between the two checks is one and contributes zero misses
   for positive lengths. The lengths of the other two spans are x and y.
   The budget allows p + 1 distances across those spans in total. -/

theorem two_span_capacity (u v : Nat → Nat) {a b p : Nat} (h : a + b = p + 1)
    (d : Nat) :
    partialSum u a + partialSum v b ≤
      (missedStarts u a d + missedStarts v b d) + d * (p + 1) := by
  have hle := add_pair_le (interval_capacity u a d) (interval_capacity v b d)
  exact Nat.le_trans hle (Nat.le_of_eq
    ((add_exchange _ _ _ _).trans (congrArg (fun z =>
      missedStarts u a d + missedStarts v b d + z)
      ((mul_add d a b).symm.trans (congrArg (fun n => d * n) h)))))

theorem mandatory_check_cap {a b p : Nat} (ha : 1 ≤ a) (h : a + b = p + 1) :
    b ≤ p := by
  have k : 1 + b ≤ p + 1 := Nat.le_trans (add_le_right ha b) (Nat.le_of_eq h)
  exact add_le_cancel (t := 1) (Nat.le_trans (Nat.le_of_eq (add_comm b 1)) k)

theorem long_span_capacity (v : Nat → Nat) {a b p : Nat}
    (ha : 1 ≤ a) (h : a + b = p + 1) (d : Nat) :
    partialSum v b ≤ missedStarts v b d + d * p :=
  Nat.le_trans (interval_capacity v b d)
    (add_le_left (mul_le_left (mandatory_check_cap ha h) d) _)

def guardedMisses (x y p d : Nat) : Nat := (x - d) + (y - d * p)

theorem guarded_long_block {x y p d : Nat} (hd : x ≤ d) :
    guardedMisses x y p d = y - d * p := by
  unfold guardedMisses
  rw [clipped_zero hd, zero_add]

theorem guarded_short_block {x y p d : Nat} (hxy : x * p ≤ y) (hd : d ≤ x) :
    guardedMisses x y p d + d * (p + 1) = x + y := by
  have hdy := Nat.le_trans (mul_le_right hd p) hxy
  unfold guardedMisses
  change (x - d) + (y - d * p) + (d * p + d) = x + y
  rw [add_comm (d * p) d, add_exchange, restore_clipped hd, restore_clipped hdy]

theorem guarded_formula {x y p : Nat} (hxy : x * p ≤ y) (d : Nat) :
    (d ≤ x → guardedMisses x y p d = x + y - d * (p + 1)) ∧
    (x ≤ d → guardedMisses x y p d = y - d * p) := by
  constructor
  · intro hd
    have he := guarded_short_block hxy hd
    exact (remove_trailing_sum (guardedMisses x y p d) (d * (p + 1))).symm.trans
      (congrArg (fun z => z - d * (p + 1)) he)
  · exact fun hd => guarded_long_block hd

theorem guarded_lower_bound {u v : Nat → Nat} {a b p x y : Nat}
    (ha : 1 ≤ a) (hbudget : a + b = p + 1) (hx : partialSum u a = x)
    (hy : partialSum v b = y) (hxy : x * p ≤ y) (d : Nat) :
    guardedMisses x y p d ≤ missedStarts u a d + missedStarts v b d := by
  cases Nat.le_total d x with
  | inl hd =>
    apply add_le_cancel (t := d * (p + 1))
    rw [guarded_short_block hxy hd, ← hx, ← hy]
    exact two_span_capacity u v hbudget d
  | inr hd =>
    rw [guarded_long_block hd, ← hy]
    have hm := (clipped_le_iff _ _ _).mpr (long_span_capacity v ha hbudget d)
    exact Nat.le_trans hm (le_suffix _ _)

theorem guarded_attainment {f : Nat → Nat} {p q y : Nat}
    (hb : adjacentSizes f p q) (hs : partialSum f p = y) (x d : Nat) :
    (x - d) + missedStarts f p d = guardedMisses x y p d := by
  rw [balanced_profile hb, hs]
  rfl

theorem guarded_simultaneous_optimum {f u v : Nat → Nat} {a b p q x y : Nat}
    (hb : adjacentSizes f p q) (hs : partialSum f p = y)
    (ha : 1 ≤ a) (hbudget : a + b = p + 1) (hx : partialSum u a = x)
    (hy : partialSum v b = y) (hxy : x * p ≤ y) :
    ∀ d, (x - d) + missedStarts f p d ≤ missedStarts u a d + missedStarts v b d := by
  intro d
  rw [guarded_attainment hb hs x d]
  exact guarded_lower_bound ha hbudget hx hy hxy d

theorem guarded_zero_iff {x y p : Nat} (hp : 1 ≤ p) (hxy : x * p ≤ y) (d : Nat) :
    guardedMisses x y p d = 0 ↔ y ≤ d * p := by
  constructor
  · intro h
    exact Nat.le_of_sub_eq_zero ((sum_zero_iff _ _).mp h).2
  · intro h
    have hd := mul_le_cancel (Nat.le_trans hxy h) hp
    rw [guarded_long_block hd, clipped_zero h]

theorem guaranteed_at {f : Nat → Nat} {x y p q d : Nat}
    (hp : 1 ≤ p) (hxy : x * p ≤ y) (hb : adjacentSizes f p q)
    (hs : partialSum f p = y) (h : y ≤ d * p) :
    x ≤ d ∧ ∀ i, i < p → f i ≤ d := by
  have hzero := (guarded_attainment hb hs x d).trans ((guarded_zero_iff hp hxy d).mpr h)
  exact ⟨Nat.le_of_sub_eq_zero ((sum_zero_iff _ _).mp hzero).1,
    (missed_starts_zero_iff _ _ _).mp ((sum_zero_iff _ _).mp hzero).2⟩

theorem shorter_cannot_guarantee {v : Nat → Nat} {a b p y d : Nat}
    (ha : 1 ≤ a) (hbudget : a + b = p + 1) (hy : partialSum v b = y) (h : d * p < y) :
    0 < missedStarts v b d := by
  have hl : d * p < missedStarts v b d + d * p :=
    Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_of_eq hy.symm)
      (long_span_capacity v ha hbudget d))
  exact add_lt_cancel (t := d * p) (Nat.lt_of_le_of_lt (Nat.le_of_eq (zero_add _)) hl)

/- Existence of an integer spacing certificate, proved without importing
   division lemmas. A quotient, a remainder and their identity suffice. -/

theorem euclidean_certificate (y : Nat) {p : Nat} (hp : 1 ≤ p) :
    ∃ q r : Nat, q * p + r = y ∧ r < p := by
  induction y with
  | zero => exact ⟨0,0,zero_mul p,hp⟩
  | succ y ih =>
    obtain ⟨q,r,he,hr⟩ := ih
    cases Nat.lt_or_ge (r + 1) p with
    | inl hh => exact ⟨q,r + 1,congrArg Nat.succ he,hh⟩
    | inr hh =>
      have hcarry : r + 1 = p := Nat.le_antisymm hr hh
      refine ⟨q + 1,0,?_,hp⟩
      change (q + 1) * p = y + 1
      rw [succ_mul, ← he, add_assoc, hcarry]

theorem certificate_positive {y p q r : Nat} (h : p ≤ y)
    (he : q * p + r = y) (hr : r < p) : 1 ≤ q := by
  cases q with
  | zero =>
    have h₀ : r = y :=
      (zero_add r).symm.trans ((congrArg (fun z => z + r) (zero_mul p).symm).trans he)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h (Nat.le_of_eq h₀.symm)) hr)
  | succ q => exact Nat.succ_le_succ (Nat.zero_le q)

def extraUnit (r i : Nat) := if i < r then (1 : Nat) else 0

theorem extra_unit_le_one (r i : Nat) : extraUnit r i ≤ 1 := by
  unfold extraUnit
  cases Nat.lt_or_ge i r with
  | inl h => rw [ite_eq_left h]; exact Nat.le.refl
  | inr h => rw [ite_eq_right (Nat.not_lt_of_ge h)]; exact Nat.zero_le _

theorem extra_units_sum {r p : Nat} (h : r ≤ p) : partialSum (extraUnit r) p = r := by
  induction h with
  | refl =>
    have hc : partialSum (extraUnit r) r = partialSum (fun _ => 1) r :=
      bounded_sum_congr (fun i hi => ite_eq_left hi)
    exact hc.trans ((prefix_const 1 r).trans (one_mul r))
  | @step p hp ih =>
    change partialSum (extraUnit r) p + extraUnit r p = r
    have hz : extraUnit r p = 0 := ite_eq_right (Nat.not_lt_of_ge hp)
    rw [ih,hz]
    rfl

def allocatedDistance (q r i : Nat) := q + extraUnit r i

theorem allocated_distance_balanced (q r p : Nat) :
    adjacentSizes (allocatedDistance q r) p q :=
  fun i _ => ⟨le_plus _ _,add_le_left (extra_unit_le_one r i) _⟩

theorem allocated_distance_sum {p r : Nat} (q : Nat) (h : r ≤ p) :
    partialSum (allocatedDistance q r) p = q * p + r :=
  (prefix_add (fun _ => q) (extraUnit r) p).trans
    ((congrArg (fun u => u + partialSum (extraUnit r) p) (prefix_const q p)).trans
     (congrArg (fun v => q * p + v) (extra_units_sum h)))

theorem balanced_span_exists {p y : Nat} (h : 1 ≤ p) (hy : p ≤ y) :
    ∃ (f : Nat → Nat) (q : Nat), 1 ≤ q ∧ adjacentSizes f p q ∧ partialSum f p = y := by
  obtain ⟨q,r,he,hr⟩ := euclidean_certificate y h
  exact ⟨allocatedDistance q r,q,certificate_positive hy he hr,
    allocated_distance_balanced q r p,(allocated_distance_sum q (Nat.le_of_lt hr)).trans he⟩

theorem guarded_design_exists {p x y : Nat} (hp : 1 ≤ p)
    (hx : 1 ≤ x) (hxy : x * p ≤ y) :
    ∃ f : Nat → Nat, partialSum f p = y ∧ (∀ i, i < p → 1 ≤ f i) ∧
      ∀ (u v : Nat → Nat) (a b d : Nat), 1 ≤ a → a + b = p + 1 →
        partialSum u a = x → partialSum v b = y →
        (x - d) + missedStarts f p d ≤ missedStarts u a d + missedStarts v b d := by
  obtain ⟨f,q,hq,hb,hs⟩ := balanced_span_exists hp (Nat.le_trans (le_mul_left p hx) hxy)
  exact ⟨f,hs,(fun i hi => Nat.le_trans hq (hb i hi).1),
    fun _ _ _ _ d ha hbudget hu hv =>
      guarded_simultaneous_optimum hb hs ha hbudget hu hv hxy d⟩

/- Finite phase experiments. Each row of plan is one complete choice of
   validation positions. Columns are the rows under test. The statements
   concern exact finite counts, with no probabilistic assumptions in Lean. -/

theorem sum_transpose (f : Nat → Nat → Nat) (m n : Nat) :
    partialSum (fun i => partialSum (f i) n) m =
      partialSum (fun j => partialSum (fun i => f i j) m) n := by
  induction n with
  | zero =>
    exact (prefix_const 0 m).trans (zero_mul m)
  | succ n ih =>
    change partialSum (fun i => partialSum (f i) n + f i n) m =
      partialSum (fun j => partialSum (fun i => f i j) m) n + partialSum (fun i => f i n) m
    exact (prefix_add (fun i => partialSum (f i) n) (fun i => f i n) m).trans
      (congrArg (fun z => z + partialSum (fun i => f i n) m) ih)

def exposure (plan : Nat → Nat → Bool) (phases i : Nat) : Nat :=
  partialSum (fun t => bitValue (plan t i)) phases

theorem exposure_budget {plan : Nat → Nat → Bool} {phases n k : Nat}
    (h : ∀ t, t < phases → rowCount plan n t = k) :
    partialSum (exposure plan phases) n = k * phases := by
  exact (sum_transpose (fun t i => bitValue (plan t i)) phases n).symm.trans
    ((bounded_sum_congr (f := rowCount plan n) (g := fun _ => k) h).trans
     (prefix_const k phases))

theorem some_small_or_all_large (f : Nat → Nat) (n k : Nat) :
    (∃ i : Nat, i < n ∧ f i ≤ k) ∨ (∀ i, i < n → k < f i) := by
  induction n with
  | zero => exact Or.inr (fun i h => False.elim (Nat.not_succ_le_zero i h))
  | succ n ih =>
    cases ih with
    | inl h =>
      obtain ⟨i,hi,hv⟩ := h
      exact Or.inl ⟨i,Nat.lt_trans hi (Nat.lt_succ_self n),hv⟩
    | inr h =>
      cases Nat.lt_or_ge k (f n) with
      | inr hv => exact Or.inl ⟨n,Nat.lt_succ_self n,hv⟩
      | inl hv =>
        apply Or.inr
        intro i hi
        cases Nat.lt_or_ge i n with
        | inl hlt => exact h i hlt
        | inr hge =>
          have he : i = n := Nat.le_antisymm (Nat.le_of_succ_le_succ hi) hge
          rw [he]
          exact hv

theorem singleton_minimum_bound {plan : Nat → Nat → Bool} {n k : Nat}
    (hn : 1 ≤ n) (h : ∀ t, t < n → rowCount plan n t = k) :
    ∃ i : Nat, i < n ∧ exposure plan n i ≤ k := by
  cases some_small_or_all_large (exposure plan n) n k with
  | inl hsmall => exact hsmall
  | inr hlarge =>
    have htotal := exposure_budget h
    have hle := partial_bounded_mono (fun _ => k + 1) (exposure plan n) n hlarge
    have hbad : (k + 1) * n ≤ k * n := Nat.le_trans
      (Nat.le_of_eq (prefix_const (k + 1) n).symm) (Nat.le_trans hle (Nat.le_of_eq htotal))
    exact False.elim (Nat.not_lt_of_ge hbad (mul_lt_right (Nat.lt_succ_self k) hn))

theorem uniformity_necessary {plan : Nat → Nat → Bool} {n k : Nat}
    (h : ∀ t, t < n → rowCount plan n t = k)
    (hmin : ∀ i, i < n → k ≤ exposure plan n i) :
    ∀ i, i < n → exposure plan n i = k := by
  have he := (prefix_const k n).trans (exposure_budget h).symm
  exact fun i hi => (partial_bounded_rigid (fun _ => k) (exposure plan n) n hmin he i hi).symm

def markHit : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

def markMiss : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

theorem exhaustive_mark (x : Nat) : markHit x + markMiss x = 1 := by
  cases x <;> rfl

theorem mark_hit_one (x : Nat) : markHit x ≤ 1 := by
  cases x with
  | zero => exact Nat.zero_le _
  | succ _ => exact Nat.le.refl

theorem mark_hit_le_load (x : Nat) : markHit x ≤ x := by
  cases x with
  | zero => exact Nat.le.refl
  | succ x => exact Nat.succ_le_succ (Nat.zero_le _)

theorem mark_miss_one_iff (x : Nat) : markMiss x = 1 ↔ x = 0 := by
  cases x with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ x =>
    exact ⟨fun h => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_eq h.symm)),
           fun h => False.elim (Nat.not_succ_le_zero x (Nat.le_of_eq h))⟩

theorem mark_miss_zero {x : Nat} (h : x ≠ 0) : markMiss x = 0 := by
  cases x with
  | zero => exact False.elim (h rfl)
  | succ _ => rfl

def blockLoad (plan : Nat → Nat → Bool) (start d phase : Nat) : Nat :=
  partialSum (fun j => bitValue (plan phase (start + j))) d

def hitPhases (plan : Nat → Nat → Bool) (n start d : Nat) : Nat :=
  partialSum (fun t => markHit (blockLoad plan start d t)) n

def missPhases (plan : Nat → Nat → Bool) (n start d : Nat) : Nat :=
  partialSum (fun t => markMiss (blockLoad plan start d t)) n

theorem phase_partition (plan : Nat → Nat → Bool) (n start d : Nat) :
    hitPhases plan n start d + missPhases plan n start d = n := by
  unfold hitPhases missPhases
  rw [← prefix_add]
  exact (prefix_congr (g := fun _ => 1) (fun _ => exhaustive_mark _) n).trans
    ((prefix_const 1 n).trans (one_mul n))

theorem phase_hits_bounded (plan : Nat → Nat → Bool) (n start d : Nat) :
    hitPhases plan n start d ≤ n :=
  Nat.le_trans (le_plus _ _) (Nat.le_of_eq (phase_partition plan n start d))

theorem load_from_marginals {plan : Nat → Nat → Bool} {n start d k : Nat}
    (h : ∀ j, j < d → exposure plan n (start + j) = k) :
    partialSum (blockLoad plan start d) n = k * d :=
  (sum_transpose (fun t j => bitValue (plan t (start + j))) n d).trans
    ((bounded_sum_congr (f := fun j => exposure plan n (start + j))
      (g := fun _ => k) h).trans (prefix_const k d))

theorem equal_exposure_block_ceiling {plan : Nat → Nat → Bool} {n start d k : Nat}
    (h : ∀ j, j < d → exposure plan n (start + j) = k) :
    hitPhases plan n start d ≤ k * d :=
  Nat.le_trans (prefix_compare (f := fun t => markHit (blockLoad plan start d t))
    (g := blockLoad plan start d) (fun _ => mark_hit_le_load _) n)
    (Nat.le_of_eq (load_from_marginals h))

/- A rotation is just a cut in a finite string, with the first piece
   moved to the end. The arguments below need at most one wrap. -/

def turnIndex (n a b : Nat) := if a + b < n then a + b else (a + b) - n

def rotatedChecks (pattern : Nat → Bool) (n phase i : Nat) : Bool :=
  pattern (turnIndex n phase i)

theorem turn_before {n a b : Nat} (h : a + b < n) :
    turnIndex n a b = a + b := ite_eq_left h

theorem turn_after {n a b : Nat} (h : n ≤ a + b) :
    turnIndex n a b = a + b - n := ite_eq_right (Nat.not_lt_of_ge h)

theorem turn_swap (n a b : Nat) : turnIndex n a b = turnIndex n b a := by
  unfold turnIndex
  rw [add_comm a b]

theorem sum_after_turn (f : Nat → Nat) {a n : Nat} (ha : a ≤ n) :
    partialSum (fun i => f (turnIndex n a i)) n = partialSum f n := by
  obtain ⟨r,hr⟩ := gap_exists ha
  have hr' := (add_comm r a).trans hr
  have h1 : partialSum (fun i => f (turnIndex n a i)) r =
      partialSum (fun i => f (a + i)) r := by
    apply bounded_sum_congr
    intro i hi
    exact congrArg f (turn_before (Nat.lt_of_lt_of_le (add_lt_left hi a) (Nat.le_of_eq hr)))
  have h2 : partialSum (fun i => f (turnIndex n a (r + i))) a = partialSum f a := by
    apply bounded_sum_congr
    intro i _
    apply congrArg f
    have he : a + (r + i) = n + i := by rw [← add_assoc,hr]
    have hle : n ≤ a + (r + i) := Nat.le_trans (le_plus _ _) (Nat.le_of_eq he.symm)
    rw [turn_after hle,he,add_comm n i,remove_trailing_sum]
  calc
    _ = partialSum (fun i => f (turnIndex n a i)) (r + a) :=
      congrArg (partialSum (fun i => f (turnIndex n a i))) hr'.symm
    _ = _ := prefix_concat _ r a
    _ = partialSum f a + partialSum (fun i => f (a + i)) r := by rw [h1,h2,add_comm]
    _ = partialSum f n := (prefix_concat f a r).symm.trans (congrArg (partialSum f) hr)

theorem rotated_row_count (pattern : Nat → Bool) {n t : Nat} (ht : t ≤ n) :
    rowCount (rotatedChecks pattern n) n t = partialSum (fun i => bitValue (pattern i)) n :=
  sum_after_turn (fun i => bitValue (pattern i)) ht

theorem uniform_by_rotation (pattern : Nat → Bool) {n i : Nat} (hi : i ≤ n) :
    exposure (rotatedChecks pattern n) n i = partialSum (fun j => bitValue (pattern j)) n := by
  have he : ∀ t, bitValue (pattern (turnIndex n t i)) = bitValue (pattern (turnIndex n i t)) :=
    fun t => congrArg (fun z => bitValue (pattern z)) (turn_swap n t i)
  exact (prefix_congr he n).trans (sum_after_turn (fun j => bitValue (pattern j)) hi)

theorem uniform_is_attainable {pattern : Nat → Bool} {n k : Nat}
    (hs : partialSum (fun j => bitValue (pattern j)) n = k) :
    (∀ t, t < n → rowCount (rotatedChecks pattern n) n t = k) ∧
    (∀ i, i < n → exposure (rotatedChecks pattern n) n i = k) :=
  ⟨fun _ ht => (rotated_row_count pattern (Nat.le_of_lt ht)).trans hs,
   fun _ hi => (uniform_by_rotation pattern (Nat.le_of_lt hi)).trans hs⟩

/- Divide the ordered free positions into consecutive positive distances,
   with one marked position at the end of each piece. A phase is the free
   position at which the validation block begins. -/

def markedEnds (pattern : Nat → Bool) (dist : Nat → Nat) (k : Nat) : Prop :=
  ∀ i, i < k → ∀ j, j < dist i →
    (pattern (partialSum dist i + j) = true ↔ j + 1 = dist i)

theorem partial_sum_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    partialSum f a ≤ partialSum f b := by
  obtain ⟨r,he⟩ := gap_exists h
  rw [← he,prefix_concat]
  exact le_plus _ _

theorem local_offset_in_range {dist : Nat → Nat} {i j k : Nat}
    (hi : i < k) (hj : j < dist i) : partialSum dist i + j < partialSum dist k :=
  Nat.lt_of_lt_of_le (add_lt_left hj _) (partial_sum_mono dist (show i + 1 ≤ k from hi))

theorem sum_by_distances (f dist : Nat → Nat) (k : Nat) :
    partialSum f (partialSum dist k) =
    partialSum (fun i => partialSum (fun j => f (partialSum dist i + j)) (dist i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change partialSum f (partialSum dist k + dist k) =
        partialSum (fun i => partialSum (fun j => f (partialSum dist i + j)) (dist i)) k +
        partialSum (fun j => f (partialSum dist k + j)) (dist k)
    rw [prefix_concat, ih]

theorem bit_zero_iff (v : Bool) : bitValue v = 0 ↔ v ≠ true := by
  cases v with
  | false =>
    constructor
    · intro _ h
      cases h
    · intro _
      rfl
  | true =>
    constructor
    · intro h _
      exact Nat.not_succ_le_zero 0 (Nat.le_of_eq h)
    · intro h
      exact False.elim (h rfl)

theorem zero_load_iff (plan : Nat → Nat → Bool) (a d t : Nat) :
    blockLoad plan a d t = 0 ↔ ∀ j, j < d → plan t (a + j) ≠ true := by
  unfold blockLoad
  apply Iff.trans (partial_sum_zero_iff _ _)
  exact ⟨fun h j hj => (bit_zero_iff _).mp (h j hj),
         fun h j hj => (bit_zero_iff _).mpr (h j hj)⟩

theorem rotated_inside_distance {pattern : Nat → Bool} {dist : Nat → Nat}
    {i k n t j : Nat} (hs : partialSum dist k = n) (hi : i < k)
    (hr : t + j < dist i) :
    rotatedChecks pattern n (partialSum dist i + t) (0 + j) =
      pattern (partialSum dist i + (t + j)) := by
  have hlt : partialSum dist i + t + j < n := by
    rw [add_assoc]
    exact Nat.lt_of_lt_of_le (local_offset_in_range hi hr) (Nat.le_of_eq hs)
  unfold rotatedChecks
  rw [zero_add,turn_before hlt,add_assoc]

theorem missed_inside_distance_iff {pattern : Nat → Bool} {dist : Nat → Nat}
    {i k n t : Nat} (hpat : markedEnds pattern dist k) (hs : partialSum dist k = n)
    (hi : i < k) (ht : t < dist i) (d : Nat) :
    blockLoad (rotatedChecks pattern n) 0 d (partialSum dist i + t) = 0 ↔ t + d < dist i := by
  apply Iff.trans (zero_load_iff _ _ _ _)
  constructor
  · intro hempty
    apply Nat.lt_of_not_ge
    intro hlong
    obtain ⟨j,he⟩ := positive_gap ht
    have hj : t + j < dist i := Nat.le_of_eq he
    have hjd : j < d :=
      Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge
        (Nat.le_trans hlong (add_le_left h t)) hj)
    apply hempty j hjd
    rw [rotated_inside_distance hs hi hj]
    exact (hpat i hi (t + j) hj).mpr he
  · intro hshort j hjd
    have hlt := add_lt_left hjd t
    have hj := Nat.lt_trans hlt hshort
    rw [rotated_inside_distance hs hi hj]
    intro htrue
    have he := (hpat i hi (t + j) hj).mp htrue
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq he.symm) hlt) hshort

theorem miss_bit_inside_distance {pattern : Nat → Bool} {dist : Nat → Nat}
    {i k n t : Nat} (hpat : markedEnds pattern dist k) (hs : partialSum dist k = n)
    (hi : i < k) (ht : t < dist i) (d : Nat) :
    markMiss (blockLoad (rotatedChecks pattern n) 0 d (partialSum dist i + t)) =
    extraUnit (dist i - d) t := by
  have h := (missed_inside_distance_iff hpat hs hi ht d).trans (clipped_start_iff _ _ _).symm
  unfold extraUnit
  cases Nat.lt_or_ge t (dist i - d) with
  | inl hl =>
    rw [ite_eq_left hl, h.mpr hl]
    rfl
  | inr hr =>
    have hn := Nat.not_lt_of_ge hr
    rw [ite_eq_right hn]
    exact mark_miss_zero (fun he => hn (h.mp he))

theorem phase_misses_at_origin {pattern : Nat → Bool} {dist : Nat → Nat}
    {k n : Nat} (hpat : markedEnds pattern dist k) (hs : partialSum dist k = n) (d : Nat) :
    missPhases (rotatedChecks pattern n) n 0 d = missedStarts dist k d := by
  let f := fun t => markMiss (blockLoad (rotatedChecks pattern n) 0 d t)
  change partialSum f n = _
  calc
    _ = partialSum f (partialSum dist k) := congrArg (partialSum f) hs.symm
    _ = _ := sum_by_distances f dist k
    _ = missedStarts dist k d := by
      apply bounded_sum_congr
      intro i hi
      exact (bounded_sum_congr (g := extraUnit (dist i - d))
        (fun t ht => miss_bit_inside_distance hpat hs hi ht d)).trans
        (extra_units_sum (Nat.sub_le _ _))

theorem turn_composes {n t a j : Nat} (ht : t < n) (h : a + j < n) :
    turnIndex n t (a + j) = turnIndex n (turnIndex n t a) j := by
  cases Nat.lt_or_ge (t + a) n with
  | inl hlt =>
    rw [turn_before hlt]
    unfold turnIndex
    rw [add_assoc]
  | inr hle =>
    have hbig : n ≤ t + (a + j) := by
      rw [← add_assoc]
      exact Nat.le_trans hle (le_plus _ _)
    have he : t + a - n + j + n = t + (a + j) := by
      rw [add_swap,restore_clipped hle,add_assoc]
    have hsmall : t + a - n + j < n :=
      add_lt_cancel (t := n) (Nat.lt_of_le_of_lt (Nat.le_of_eq he)
        (add_pair_lt ht (Nat.le_of_lt h)))
    rw [turn_after hbig,turn_after hle,turn_before hsmall,← he,remove_trailing_sum]

theorem rotated_load_shift (pattern : Nat → Bool) {n t a d : Nat}
    (ht : t < n) (h : a + d ≤ n) :
    blockLoad (rotatedChecks pattern n) a d t =
      blockLoad (rotatedChecks pattern n) 0 d (turnIndex n a t) := by
  apply bounded_sum_congr
  intro j hj
  have hlim := Nat.lt_of_lt_of_le (add_lt_left hj a) h
  unfold rotatedChecks
  rw [zero_add,turn_composes ht hlim,turn_swap n a t]

theorem phase_misses_all_starts {pattern : Nat → Bool} {dist : Nat → Nat}
    {k n a d : Nat} (hpat : markedEnds pattern dist k) (hs : partialSum dist k = n)
    (h : a + d ≤ n) :
    missPhases (rotatedChecks pattern n) n a d = missedStarts dist k d := by
  let f := fun t => markMiss (blockLoad (rotatedChecks pattern n) 0 d t)
  have ha : a ≤ n := Nat.le_trans (le_plus _ _) h
  have he : missPhases (rotatedChecks pattern n) n a d =
      partialSum (fun i => f (turnIndex n a i)) n :=
    bounded_sum_congr (fun _ hi => congrArg markMiss (rotated_load_shift pattern hi h))
  exact he.trans ((sum_after_turn f ha).trans (phase_misses_at_origin hpat hs d))

theorem rotated_miss_formula {pattern : Nat → Bool} {dist : Nat → Nat}
    {k n q a d : Nat} (hpat : markedEnds pattern dist k) (hs : partialSum dist k = n)
    (hb : adjacentSizes dist k q) (h : a + d ≤ n) :
    missPhases (rotatedChecks pattern n) n a d = n - k * d := by
  rw [phase_misses_all_starts hpat hs h,balanced_profile hb,hs,mul_comm d k]

theorem rotated_hit_formula {pattern : Nat → Bool} {dist : Nat → Nat}
    {k n q a d : Nat} (hpat : markedEnds pattern dist k) (hs : partialSum dist k = n)
    (hb : adjacentSizes dist k q) (h : a + d ≤ n) :
    (k * d ≤ n → hitPhases (rotatedChecks pattern n) n a d = k * d) ∧
    (n ≤ k * d → hitPhases (rotatedChecks pattern n) n a d = n) := by
  have eq := phase_partition (rotatedChecks pattern n) n a d
  have miss := rotated_miss_formula hpat hs hb h
  constructor
  · intro hsmall
    have he : k * d + missPhases (rotatedChecks pattern n) n a d = n := by
      rw [miss,add_comm,restore_clipped hsmall]
    exact add_cancel _ _ _ (eq.trans he.symm)
  · intro hlarge
    have hz := miss.trans (clipped_zero hlarge)
    exact (congrArg (fun x => hitPhases (rotatedChecks pattern n) n a d + x) hz.symm).trans eq

def canonicalPattern (dist : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, i => if i < partialSum dist k then canonicalPattern dist k i
      else if i + 1 = partialSum dist k + dist k then true else false

theorem canonical_pattern_marks (dist : Nat → Nat) (k : Nat) :
    markedEnds (canonicalPattern dist k) dist k := by
  induction k with
  | zero => exact fun i h => False.elim (Nat.not_succ_le_zero i h)
  | succ k ih =>
    let n := partialSum dist k
    intro i hi j hj
    cases Nat.lt_or_ge i k with
    | inl hprev =>
      have hb : partialSum dist i + j < partialSum dist k :=
        local_offset_in_range hprev hj
      rw [canonicalPattern,ite_eq_left hb]
      exact ih i hprev j hj
    | inr hlast =>
      have hik : i = k := Nat.le_antisymm (Nat.le_of_succ_le_succ hi) hlast
      rw [hik,canonicalPattern,ite_eq_right (Nat.not_lt_of_ge (le_plus (partialSum dist k) j)),
          add_assoc (partialSum dist k) j 1]
      constructor
      · intro h
        cases Nat.decEq (n + (j + 1)) (n + dist k) with
        | isTrue he => exact gap_unique he rfl
        | isFalse hn =>
          have hf : false = true := (ite_eq_right hn).symm.trans h
          cases hf
      · intro he
        exact ite_eq_left (congrArg (fun z => n + z) he)

theorem marked_pattern_exists (dist : Nat → Nat) (k : Nat) :
    ∃ pattern : Nat → Bool, markedEnds pattern dist k :=
  ⟨canonicalPattern dist k,canonical_pattern_marks dist k⟩

theorem one_position_hits (pattern : Nat → Bool) (n : Nat) :
    hitPhases (rotatedChecks pattern n) n 0 1 = partialSum (fun i => bitValue (pattern i)) n := by
  apply bounded_sum_congr
  intro i hi
  have h : turnIndex n i 0 = i := turn_before hi
  change markHit (0 + bitValue (pattern (turnIndex n i 0))) = bitValue (pattern i)
  rw [zero_add,h]
  cases pattern i <;> rfl

theorem marked_budget {pattern : Nat → Bool} {dist : Nat → Nat} {k n q : Nat}
    (hn : 1 ≤ n) (hk : k ≤ n) (hpat : markedEnds pattern dist k)
    (hs : partialSum dist k = n) (hb : adjacentSizes dist k q) :
    partialSum (fun i => bitValue (pattern i)) n = k := by
  have hh := (rotated_hit_formula hpat hs hb (show 0 + 1 ≤ n from hn)).1
    (Nat.le_trans (Nat.le_of_eq (mul_one k)) hk)
  exact (one_position_hits pattern n).symm.trans (hh.trans (mul_one k))

theorem rotated_blocks_optimal {pattern : Nat → Bool} {dist : Nat → Nat}
    {k n q : Nat} (hpat : markedEnds pattern dist k) (hs : partialSum dist k = n)
    (hb : adjacentSizes dist k q) (other : Nat → Nat → Bool)
    (ho : ∀ i, i < n → exposure other n i = k) {a d : Nat} (h : a + d ≤ n) :
    hitPhases other n a d ≤ hitPhases (rotatedChecks pattern n) n a d := by
  have formula := rotated_hit_formula hpat hs hb h
  cases Nat.le_total (k * d) n with
  | inl hshort =>
    rw [formula.1 hshort]
    exact equal_exposure_block_ceiling
      (fun j hj => ho (a + j) (Nat.lt_of_lt_of_le (add_lt_left hj a) h))
  | inr hlong =>
    rw [formula.2 hlong]
    exact phase_hits_bounded _ _ _ _

theorem fair_block_design_exists {k n : Nat} (hk : 1 ≤ k) (hn : k ≤ n) :
    ∃ plan : Nat → Nat → Bool,
      (∀ t, t < n → rowCount plan n t = k) ∧
      (∀ i, i < n → exposure plan n i = k) ∧
      (∀ a d, a + d ≤ n → missPhases plan n a d = n - k * d) ∧
      (∀ other : Nat → Nat → Bool, (∀ i, i < n → exposure other n i = k) →
        ∀ a d, a + d ≤ n → hitPhases other n a d ≤ hitPhases plan n a d) := by
  obtain ⟨dist,q,_,hb,hs⟩ := balanced_span_exists hk hn
  obtain ⟨pattern,hpat⟩ := marked_pattern_exists dist k
  have hcount := marked_budget (Nat.le_trans hk hn) hn hpat hs hb
  have hfair := uniform_is_attainable hcount
  exact ⟨rotatedChecks pattern n,hfair.1,hfair.2,
    fun _ _ h => rotated_miss_formula hpat hs hb h,
    fun other ho _ _ h => rotated_blocks_optimal hpat hs hb other ho h⟩

/- What changes if the two adjacent required rows are moved?
   A split uses a distances on the first span and b on the second.
   An optimum for one length need not be optimum for the next one. -/

def splitMisses (x y a b d : Nat) := (x - d * a) + (y - d * b)

theorem split_swap (x y a b d : Nat) :
    splitMisses x y a b d = splitMisses y x b a d := add_comm _ _

theorem split_at_fixed_budget {u v : Nat → Nat} {a b x y : Nat}
    (hx : partialSum u a = x) (hy : partialSum v b = y) (d : Nat) :
    splitMisses x y a b d ≤ missedStarts u a d + missedStarts v b d := by
  rw [← hx,← hy]
  exact add_pair_le (unavoidable_misses u a d) (unavoidable_misses v b d)

theorem split_attained {u v : Nat → Nat} {a b x y q r : Nat}
    (hu : adjacentSizes u a q) (hv : adjacentSizes v b r)
    (hx : partialSum u a = x) (hy : partialSum v b = y) (d : Nat) :
    missedStarts u a d + missedStarts v b d = splitMisses x y a b d := by
  rw [balanced_profile hu,balanced_profile hv,hx,hy]
  rfl

theorem split_construction {x y a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : a ≤ x) (hy : b ≤ y) :
    ∃ u v : Nat → Nat, partialSum u a = x ∧ partialSum v b = y ∧
      (∀ i, i < a → 1 ≤ u i) ∧ (∀ j, j < b → 1 ≤ v j) ∧
      ∀ d, missedStarts u a d + missedStarts v b d = splitMisses x y a b d := by
  obtain ⟨u,_,hq,hu,he⟩ := balanced_span_exists ha hx
  obtain ⟨v,_,hr,hv,hf⟩ := balanced_span_exists hb hy
  exact ⟨u,v,he,hf,(fun i hi => Nat.le_trans hq (hu i hi).1),
    (fun j hj => Nat.le_trans hr (hv j hj).1),split_attained hu hv he hf⟩

theorem split_global_bound (x y a b d : Nat) :
    x + y ≤ splitMisses x y a b d + d * (a + b) := by
  unfold splitMisses
  rw [mul_add,add_exchange (x - d * a) (y - d * b)]
  exact add_pair_le (clipped_budget x (d * a)) (clipped_budget y (d * b))

theorem split_global_equality {x y a b d : Nat} (hl : d * a ≤ x) (hr : d * b ≤ y) :
    splitMisses x y a b d + d * (a + b) = x + y := by
  unfold splitMisses
  rw [mul_add,add_exchange (x - d * a) (y - d * b),restore_clipped hl,restore_clipped hr]

theorem move_toward_ratio {x y a b r s : Nat}
    (hb : 1 ≤ b) (hr : r ≤ a) (h : r + s = a + b) (hside : y * a ≤ x * b) :
    ∀ d, splitMisses x y a b d ≤ splitMisses x y r s d := by
  intro d
  cases Nat.le_total (d * b) y with
  | inl hsmall =>
    have hle : d * a ≤ x := by
      apply mul_le_cancel (t := b) _ hb
      rw [mul_swap]
      exact Nat.le_trans (mul_le_right hsmall a) hside
    apply add_le_cancel (t := d * (a + b))
    rw [split_global_equality hle hsmall,← h]
    exact split_global_bound x y r s d
  | inr hlarge =>
    unfold splitMisses
    rw [clipped_zero hlarge]
    have hleft : x - d * a ≤ x - d * r :=
      (clipped_le_iff _ _ _).mpr (Nat.le_trans (clipped_budget x (d * r))
        (add_le_left (mul_le_left hr d) _))
    exact Nat.le_trans hleft (le_plus _ _)

theorem move_toward_ratio_right {x y a b r s : Nat}
    (ha : 1 ≤ a) (hs : s ≤ b) (h : r + s = a + b) (hside : x * b ≤ y * a) :
    ∀ d, splitMisses x y a b d ≤ splitMisses x y r s d := by
  intro d
  have h' := (add_comm s r).trans (h.trans (add_comm a b))
  rw [split_swap x y a b,split_swap x y r s]
  exact move_toward_ratio ha hs h' hside d

theorem opposite_count_bound {r s a b : Nat} (h : r + s = a + b) (hr : a ≤ r) :
    s ≤ b := by
  apply add_le_cancel (t := a)
  rw [add_comm s a,add_comm b a]
  exact Nat.le_trans (add_le_right hr s) (Nat.le_of_eq h)

theorem exact_ratio_minimizes {x y a b r s : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : r + s = a + b) (hratio : y * a = x * b) :
    ∀ d, splitMisses x y a b d ≤ splitMisses x y r s d := by
  cases Nat.le_total r a with
  | inl hl => exact move_toward_ratio hb hl h (Nat.le_of_eq hratio)
  | inr hr =>
    exact move_toward_ratio_right ha (opposite_count_bound h hr) h (Nat.le_of_eq hratio.symm)

theorem adjacent_split_envelope {x y a b r s : Nat}
    (h : r + s = a + (b + 1)) (hl : y * a ≤ x * (b + 1))
    (hr : x * b ≤ y * (a + 1)) :
    (∀ d, splitMisses x y a (b + 1) d ≤ splitMisses x y r s d) ∨
    (∀ d, splitMisses x y (a + 1) b d ≤ splitMisses x y r s d) := by
  cases Nat.lt_or_ge a r with
  | inr hle =>
    exact Or.inl (move_toward_ratio (Nat.succ_le_succ (Nat.zero_le b)) hle h hl)
  | inl hlt =>
    have he : r + s = (a + 1) + b := h.trans (succ_add a b).symm
    exact Or.inr (move_toward_ratio_right (Nat.succ_le_succ (Nat.zero_le a))
      (opposite_count_bound he hlt) he hr)

theorem two_candidate_coverage {x y a b r s : Nat} {u v : Nat → Nat}
    (h : r + s = a + (b + 1)) (hl : y * a ≤ x * (b + 1))
    (hr : x * b ≤ y * (a + 1)) (hx : partialSum u r = x) (hy : partialSum v s = y) :
    (∀ d, splitMisses x y a (b + 1) d ≤ missedStarts u r d + missedStarts v s d) ∨
    (∀ d, splitMisses x y (a + 1) b d ≤ missedStarts u r d + missedStarts v s d) := by
  cases adjacent_split_envelope h hl hr with
  | inl h1 => exact Or.inl (fun d => Nat.le_trans (h1 d) (split_at_fixed_budget hx hy d))
  | inr h2 => exact Or.inr (fun d => Nat.le_trans (h2 d) (split_at_fixed_budget hx hy d))

theorem conflicting_lengths {r s : Nat} {u v : Nat → Nat}
    (h : r + s = 5) (hx : partialSum u r = 5) (hy : partialSum v s = 12) :
    0 < missedStarts u r 4 + missedStarts v s 4 ∨
    2 < missedStarts u r 3 + missedStarts v s 3 := by
  have hsplit := two_candidate_coverage (a := 1) (b := 3) h
    (show 12 * 1 ≤ 5 * (3 + 1) from by decide)
    (show 5 * 3 ≤ 12 * (1 + 1) from by decide) hx hy
  cases hsplit with
  | inl h1 => exact Or.inl (Nat.lt_of_lt_of_le
      (show 0 < splitMisses 5 12 1 4 4 from by decide) (h1 4))
  | inr h2 => exact Or.inr (Nat.lt_of_lt_of_le
      (show 2 < splitMisses 5 12 2 3 3 from by decide) (h2 3))

theorem conflicting_values_attainable :
    (∃ u v : Nat → Nat, partialSum u 1 = 5 ∧ partialSum v 4 = 12 ∧
      missedStarts u 1 3 + missedStarts v 4 3 = 2) ∧
    (∃ u v : Nat → Nat, partialSum u 2 = 5 ∧ partialSum v 3 = 12 ∧
      missedStarts u 2 4 + missedStarts v 3 4 = 0) := by
  obtain ⟨u,v,hu,hv,_,_,e⟩ := split_construction (x := 5) (y := 12)
    (a := 1) (b := 4) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨w,z,hw,hz,_,_,f⟩ := split_construction (x := 5) (y := 12)
    (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨u,v,hu,hv,e 3⟩,⟨w,z,hw,hz,f 4⟩⟩

/- Small input certificates are assembled with these constructors. A proof
   of each neighbor comparison plus the sum is enough, regardless of the
   distance generator used to produce the proposed row schedule. -/

theorem adjacent_empty (f : Nat → Nat) (q : Nat) : adjacentSizes f 0 q :=
  fun i h => False.elim (Nat.not_succ_le_zero i h)

theorem adjacent_extend {f : Nat → Nat} {n q : Nat}
    (h : adjacentSizes f n q) (hl : q ≤ f n) (hu : f n ≤ q + 1) :
    adjacentSizes f (n + 1) q := by
  intro i hi
  cases Nat.lt_or_ge i n with
  | inl hlt => exact h i hlt
  | inr hge =>
    have he := Nat.le_antisymm (Nat.le_of_succ_le_succ hi) hge
    rw [he]
    exact ⟨hl,hu⟩

theorem distance_partition (dist : Nat → Nat) {k j : Nat} (h : j < partialSum dist k) :
    ∃ i t, i < k ∧ t < dist i ∧ j = partialSum dist i + t := by
  induction k with
  | zero => exact False.elim (Nat.not_succ_le_zero j h)
  | succ k ih =>
    cases Nat.lt_or_ge j (partialSum dist k) with
    | inl hprev =>
      obtain ⟨i,t,hi,ht,he⟩ := ih hprev
      exact ⟨i,t,Nat.lt_trans hi (Nat.lt_succ_self k),ht,he⟩
    | inr hlast =>
      obtain ⟨t,he⟩ := gap_exists hlast
      have ht : t < dist k := by
        apply add_lt_cancel (t := partialSum dist k)
        rw [add_comm t _,he,add_comm (dist k)]
        exact h
      exact ⟨k,t,Nat.lt_succ_self k,ht,he.symm⟩

theorem marked_position_iff {dist : Nat → Nat} {k j : Nat}
    (hp : ∀ i, i < k → 1 ≤ dist i) (hj : j < partialSum dist k) :
    canonicalPattern dist k j = true ↔
    ∃ i, i < k ∧ j + 1 = partialSum dist (i + 1) := by
  constructor
  · intro h
    obtain ⟨i,t,hi,ht,he⟩ := distance_partition dist hj
    have hh := (canonical_pattern_marks dist k i hi t ht).mp
      ((congrArg (canonicalPattern dist k) he.symm).trans h)
    refine ⟨i,hi,?_⟩
    rw [he,add_assoc,hh]
    rfl
  · intro h
    obtain ⟨i,hi,he⟩ := h
    obtain ⟨t,ht⟩ := positive_gap (show 0 < dist i from hp i hi)
    have e := (zero_add (t + 1)).symm.trans ht
    have j_eq : j = partialSum dist i + t :=
      add_cancel _ _ 1 (he.trans (congrArg (fun x => partialSum dist i + x) e.symm))
    rw [j_eq]
    exact (canonical_pattern_marks dist k i hi t (Nat.le_of_eq e)).mpr e

theorem fixed_certificate {f u v : Nat → Nat} {a b p q x y : Nat}
    (hp : 1 ≤ p) (hxy : x * p ≤ y) (hb : adjacentSizes f p q) (hs : partialSum f p = y)
    (ha : 1 ≤ a) (hbudget : a + b = p + 1) (hx : partialSum u a = x) (hy : partialSum v b = y) :
    ∀ d, ((x - d) + missedStarts f p d ≤ missedStarts u a d + missedStarts v b d) ∧
      ((x - d) + missedStarts f p d = 0 ↔ y ≤ d * p) := by
  intro d
  refine ⟨guarded_simultaneous_optimum hb hs ha hbudget hx hy hxy d,?_⟩
  rw [guarded_attainment hb hs]
  exact guarded_zero_iff hp hxy d

theorem phase_certificate {dist : Nat → Nat} {k n q : Nat} (hn : 1 ≤ n) (hk : k ≤ n)
    (hs : partialSum dist k = n) (hb : adjacentSizes dist k q) :
    (∀ t, t < n → rowCount (rotatedChecks (canonicalPattern dist k) n) n t = k) ∧
    (∀ i, i < n → exposure (rotatedChecks (canonicalPattern dist k) n) n i = k) ∧
    (∀ a d, a + d ≤ n → missPhases (rotatedChecks (canonicalPattern dist k) n) n a d =
       n - k * d) := by
  have pat := canonical_pattern_marks dist k
  have fair := uniform_is_attainable (marked_budget hn hk pat hs hb)
  exact ⟨fair.1,fair.2,fun _ _ h => rotated_miss_formula pat hs hb h⟩

/- Connect the sampling statements to the set semantics of a pair checker.
   The input is a pair of Boolean matrices over valid coordinates. Soundness
   means no false positives. A missing row here means that at least one
   positive cell is absent, not that the entire row was removed. -/

def soundReport (report truth : Nat → Nat → Bool) (m n : Nat) : Prop :=
  ∀ i, i < m → ∀ j, j < n → report i j = true → truth i j = true

def sampledAgreement (report truth : Nat → Nat → Bool)
    (selected : Nat → Bool) (m n : Nat) : Prop :=
  soundReport report truth m n ∧
    ∀ i, i < m → selected i = true → ∀ j, j < n → report i j = truth i j

def deficitInterval (report truth : Nat → Nat → Bool) (m n a d : Nat) : Prop :=
  ∀ i, i < m → (rowCount report n i < rowCount truth n i ↔
    ∃ j, j < d ∧ i = a + j)

theorem row_agreement_iff_count {report truth : Nat → Nat → Bool} {m n i : Nat}
    (hs : soundReport report truth m n) (hi : i < m) :
    (∀ j, j < n → report i j = truth i j) ↔ rowCount report n i = rowCount truth n i := by
  constructor
  · intro h
    exact bounded_sum_congr (fun j hj => congrArg bitValue (h j hj))
  · intro he j hj
    have hbit := partial_bounded_rigid (fun c => bitValue (report i c))
      (fun c => bitValue (truth i c)) n (fun c hc => bit_order (hs i hi c hc)) he j hj
    exact bit_injective hbit

theorem deficient_selected_rejected {report truth : Nat → Nat → Bool}
    {m n i : Nat} {selected : Nat → Bool} (hi : i < m) (hsel : selected i = true)
    (hloss : rowCount report n i < rowCount truth n i) :
    ¬ sampledAgreement report truth selected m n := by
  intro h
  have he := (row_agreement_iff_count h.1 hi).mp (h.2 i hi hsel)
  exact Nat.not_lt_of_ge (Nat.le_of_eq he.symm) hloss

theorem passed_interval_iff {report truth : Nat → Nat → Bool}
    {m n a d : Nat} (hs : soundReport report truth m n)
    (hloss : deficitInterval report truth m n a d) (hfit : a + d ≤ m) (selected : Nat → Bool) :
    sampledAgreement report truth selected m n ↔ ∀ j, j < d → selected (a + j) ≠ true := by
  constructor
  · intro h j hj hcheck
    have hi := Nat.lt_of_lt_of_le (add_lt_left hj a) hfit
    exact deficient_selected_rejected hi hcheck ((hloss _ hi).mpr ⟨j,hj,rfl⟩) h
  · intro h
    refine ⟨hs,?_⟩
    intro i hi hcheck
    apply (row_agreement_iff_count hs hi).mpr
    apply Nat.le_antisymm (sound_row_counts hs i hi)
    apply Nat.le_of_not_lt
    intro hgap
    obtain ⟨j,hj,he⟩ := (hloss i hi).mp hgap
    exact h j hj ((congrArg selected he.symm).trans hcheck)

theorem passed_interval_load_iff {report truth : Nat → Nat → Bool}
    {m n a d b : Nat} {selected : Nat → Bool} {plan : Nat → Nat → Bool} {t : Nat}
    (hs : soundReport report truth m n) (hloss : deficitInterval report truth m n a d)
    (hfit : a + d ≤ m) (hmap : ∀ j, j < d → selected (a + j) = plan t (b + j)) :
    sampledAgreement report truth selected m n ↔ blockLoad plan b d t = 0 := by
  apply Iff.trans (passed_interval_iff hs hloss hfit selected)
  apply Iff.trans _ (zero_load_iff plan b d t).symm
  exact ⟨fun h j hj hit => h j hj ((hmap j hj).trans hit),
         fun h j hj hit => h j hj ((hmap j hj).symm.trans hit)⟩

theorem verdict_mark {result : Bool} {load : Nat} (h : result = true ↔ load = 0) :
    bitValue result = markMiss load := by
  cases result with
  | true =>
    rw [h.mp rfl]
    rfl
  | false =>
    have hn : load ≠ 0 := by
      intro he
      cases h.mpr he
    exact (mark_miss_zero hn).symm

theorem silent_phase_count {report truth : Nat → Nat → Bool}
    {m n a d b k phases q : Nat} {selected : Nat → Nat → Bool}
    {dist : Nat → Nat} {verdict : Nat → Bool}
    (hs : soundReport report truth m n) (hloss : deficitInterval report truth m n a d)
    (hfit : a + d ≤ m) (hfree : b + d ≤ phases)
    (hsum : partialSum dist k = phases) (hb : adjacentSizes dist k q)
    (hmap : ∀ t, t < phases → ∀ j, j < d → selected t (a + j) =
      rotatedChecks (canonicalPattern dist k) phases t (b + j))
    (hv : ∀ t, t < phases → (verdict t = true ↔ sampledAgreement report truth (selected t) m n)) :
    partialSum (fun t => bitValue (verdict t)) phases = phases - k * d := by
  have he : partialSum (fun t => bitValue (verdict t)) phases =
      missPhases (rotatedChecks (canonicalPattern dist k) phases) phases b d := by
    apply bounded_sum_congr
    intro t ht
    exact verdict_mark ((hv t ht).trans (passed_interval_load_iff hs hloss hfit (hmap t ht)))
  exact he.trans (rotated_miss_formula (canonical_pattern_marks dist k) hsum hb hfree)

theorem mandatory_fault_never_passes {report truth : Nat → Nat → Bool}
    {m n i phases : Nat} {selected : Nat → Nat → Bool}
    (hi : i < m) (hcheck : ∀ t, t < phases → selected t i = true)
    (hmiss : rowCount report n i < rowCount truth n i) :
    ∀ t, t < phases → ¬ sampledAgreement report truth (selected t) m n :=
  fun t ht => deficient_selected_rejected hi (hcheck t ht) hmiss

def checksAtBoundaries (sel : Nat → Bool) (dist : Nat → Nat) (k : Nat) : Prop :=
  ∀ i, i ≤ k → sel (partialSum dist i) = true

def noInteriorChecks (sel : Nat → Bool) (dist : Nat → Nat) (k : Nat) : Prop :=
  ∀ i, i < k → ∀ j, 1 ≤ j → j < dist i → sel (partialSum dist i + j) ≠ true

def checksEveryBlock (sel : Nat → Bool) (m d : Nat) : Prop :=
  ∀ a, a + d ≤ m → ∃ j, j < d ∧ sel (a + j) = true

theorem gap_guarantees_detection {sel : Nat → Bool} {dist : Nat → Nat}
    {m k d : Nat} (hb : checksAtBoundaries sel dist k) (he : partialSum dist k + 1 = m)
    (hd : 1 ≤ d) (hgap : ∀ i, i < k → dist i ≤ d) : checksEveryBlock sel m d := by
  intro a hfit
  cases a with
  | zero => exact ⟨0,hd,hb 0 (Nat.zero_le _)⟩
  | succ a =>
    have hlt : a < partialSum dist k := by
      have hle := Nat.le_trans (add_le_left hd (a + 1))
        (Nat.le_trans hfit (Nat.le_of_eq he.symm))
      exact Nat.le_of_succ_le_succ hle
    obtain ⟨i,t,hi,ht,ha⟩ := distance_partition dist hlt
    have hstart : a + 1 ≤ partialSum dist (i + 1) :=
      Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ ha)) (add_lt_left ht (partialSum dist i))
    obtain ⟨j,hj⟩ := gap_exists hstart
    have hleft : partialSum dist i ≤ a :=
      Nat.le_trans (le_plus _ _) (Nat.le_of_eq ha.symm)
    have hupper : partialSum dist (i + 1) < (a + 1) + d :=
      add_pair_lt (Nat.lt_of_le_of_lt hleft (Nat.lt_succ_self _)) (hgap i hi)
    have hsmall : j < d := Nat.lt_of_not_ge (fun hg =>
      Nat.not_lt_of_ge (Nat.le_trans (add_le_left hg (a + 1)) (Nat.le_of_eq hj)) hupper)
    exact ⟨j,hsmall,(congrArg sel hj).trans (hb (i + 1) hi)⟩

theorem exact_block_guarantee {sel : Nat → Bool} {dist : Nat → Nat}
    {m k d : Nat} (hb : checksAtBoundaries sel dist k) (hg : noInteriorChecks sel dist k)
    (he : partialSum dist k + 1 = m) (hd : 1 ≤ d) :
    checksEveryBlock sel m d ↔ missedStarts dist k d = 0 := by
  apply Iff.trans _ (missed_starts_zero_iff dist k d).symm
  constructor
  · intro hall i hi
    apply Nat.le_of_not_lt
    intro hlarge
    have hf : (partialSum dist i + 1) + d ≤ m := by
      rw [succ_add,← he]
      exact Nat.succ_le_succ (Nat.le_of_lt (local_offset_in_range hi hlarge))
    obtain ⟨j,hj,hsel⟩ := hall _ hf
    have ht : 1 + j < dist i := by
      rw [add_comm 1 j]
      exact Nat.lt_of_le_of_lt hj hlarge
    apply hg i hi (1 + j) (le_plus _ _) ht
    exact (congrArg sel (add_assoc (partialSum dist i) 1 j).symm).trans hsel
  · exact gap_guarantees_detection hb he hd

theorem checked_interval_cannot_pass {report truth : Nat → Nat → Bool}
    {sel : Nat → Bool} {m n a d : Nat} (hloss : deficitInterval report truth m n a d)
    (hfit : a + d ≤ m) (hcover : checksEveryBlock sel m d) :
    ¬ sampledAgreement report truth sel m n := by
  obtain ⟨j,hj,hsel⟩ := hcover a hfit
  have hi := Nat.lt_of_lt_of_le (add_lt_left hj a) hfit
  exact deficient_selected_rejected hi hsel ((hloss _ hi).mpr ⟨j,hj,rfl⟩)

/- Repeated verification. Unlike a fresh random experiment, the report must
   remain fixed. Symmetry of a rotation exchanges phase and position. This
   identifies the number of unchecked positions after t consecutive phases
   with the number of missed starts of a block of length t. -/

def checksAcross (plan : Nat → Nat → Bool) (a passes i : Nat) : Nat :=
  partialSum (fun j => bitValue (plan (a + j) i)) passes

def untestedPositions (plan : Nat → Nat → Bool) (n a passes : Nat) : Nat :=
  partialSum (fun i => markMiss (checksAcross plan a passes i)) n

theorem positive_sum_witness (f : Nat → Nat) {n : Nat} (h : 1 ≤ partialSum f n) :
    ∃ i, i < n ∧ 1 ≤ f i := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 h)
  | succ n ih =>
    cases Nat.lt_or_ge 0 (f n) with
    | inl hyes => exact ⟨n,Nat.lt_succ_self n,hyes⟩
    | inr hno =>
      have he : partialSum f (n + 1) = partialSum f n :=
        congrArg (fun z => partialSum f n + z) (Nat.eq_zero_of_le_zero hno)
      obtain ⟨i,hi,hv⟩ := ih (Nat.le_trans h (Nat.le_of_eq he))
      exact ⟨i,Nat.lt_trans hi (Nat.lt_succ_self n),hv⟩

theorem mark_miss_vanishes (x : Nat) : markMiss x = 0 ↔ 1 ≤ x := by
  cases x with
  | zero =>
    exact ⟨fun h => Nat.le_of_eq h,fun h => False.elim (Nat.not_succ_le_zero 0 h)⟩
  | succ x => exact ⟨fun _ => Nat.succ_le_succ (Nat.zero_le _),fun _ => rfl⟩

theorem full_position_coverage_iff (plan : Nat → Nat → Bool) (n a passes : Nat) :
    untestedPositions plan n a passes = 0 ↔ ∀ i, i < n → 1 ≤ checksAcross plan a passes i := by
  unfold untestedPositions
  apply Iff.trans (partial_sum_zero_iff _ _)
  exact ⟨fun h i hi => (mark_miss_vanishes _).mp (h i hi),
    fun h i hi => (mark_miss_vanishes _).mpr (h i hi)⟩

theorem every_position_selected {plan : Nat → Nat → Bool} {n a passes : Nat}
    (h : untestedPositions plan n a passes = 0) {i : Nat} (hi : i < n) :
    ∃ j, j < passes ∧ plan (a + j) i = true := by
  have hp := (full_position_coverage_iff _ _ _ _).mp h i hi
  obtain ⟨j,hj,hval⟩ := positive_sum_witness (fun u => bitValue (plan (a + u) i)) hp
  refine ⟨j,hj,?_⟩
  cases he : plan (a + j) i with
  | true => rfl
  | false =>
    have hzero : bitValue (plan (a + j) i) = 0 := congrArg bitValue he
    exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hval (Nat.le_of_eq hzero)))

theorem repeated_agreement_exact {report truth plan : Nat → Nat → Bool} {m n a passes : Nat}
    (hcover : untestedPositions plan m a passes = 0)
    (hgood : ∀ j, j < passes → sampledAgreement report truth (plan (a + j)) m n) :
    ∀ i, i < m → ∀ c, c < n → report i c = truth i c := by
  intro i hi
  obtain ⟨j,hj,hsel⟩ := every_position_selected hcover hi
  exact (hgood j hj).2 i hi hsel

theorem total_test_budget {plan : Nat → Nat → Bool} {n k a passes : Nat}
    (h : ∀ j, j < passes → rowCount plan n (a + j) = k) :
    partialSum (checksAcross plan a passes) n = k * passes :=
  exposure_budget (plan := fun j => plan (a + j)) h

theorem unavoidable_untested {plan : Nat → Nat → Bool} {n k a passes : Nat}
    (h : ∀ j, j < passes → rowCount plan n (a + j) = k) :
    n - k * passes ≤ untestedPositions plan n a passes := by
  apply (clipped_le_iff _ _ _).mpr
  let f := checksAcross plan a passes
  have hle : ∀ i, 1 ≤ markMiss (f i) + f i := by
    intro i
    exact Nat.le_trans (Nat.le_of_eq (exhaustive_mark (f i)).symm)
      (Nat.le_trans (add_le_right (mark_hit_le_load (f i)) _)
        (Nat.le_of_eq (add_comm (f i) (markMiss (f i)))))
  have hsum := prefix_compare (f := fun _ => 1) (g := fun i => markMiss (f i) + f i) hle n
  have hr := prefix_add (fun i => markMiss (f i)) f n
  have hbudget : partialSum f n = k * passes := total_test_budget h
  exact Nat.le_trans (Nat.le_of_eq ((prefix_const 1 n).trans (one_mul n)).symm)
    (Nat.le_trans hsum (Nat.le_of_eq (hr.trans
      (congrArg (fun z => untestedPositions plan n a passes + z) hbudget))))

theorem full_coverage_requires_budget {plan : Nat → Nat → Bool} {n k a passes : Nat}
    (h : ∀ j, j < passes → rowCount plan n (a + j) = k)
    (hall : untestedPositions plan n a passes = 0) :
    n ≤ k * passes :=
  Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero
    (Nat.le_trans (unavoidable_untested h) (Nat.le_of_eq hall)))

theorem rotation_phase_position_swap (pattern : Nat → Bool) (n a passes i : Nat) :
    checksAcross (rotatedChecks pattern n) a passes i =
    blockLoad (rotatedChecks pattern n) a passes i :=
  prefix_congr (fun j => congrArg (fun z => bitValue (pattern z)) (turn_swap n (a + j) i)) passes

theorem rotation_untested_identity (pattern : Nat → Bool) (n a passes : Nat) :
    untestedPositions (rotatedChecks pattern n) n a passes =
      missPhases (rotatedChecks pattern n) n a passes :=
  prefix_congr (fun i => congrArg markMiss (rotation_phase_position_swap pattern n a passes i)) n

theorem rotation_untested_exact {pattern : Nat → Bool} {dist : Nat → Nat}
    {k n q a passes : Nat} (hpat : markedEnds pattern dist k) (hs : partialSum dist k = n)
    (hb : adjacentSizes dist k q) (h : a + passes ≤ n) :
    untestedPositions (rotatedChecks pattern n) n a passes = n - k * passes :=
  (rotation_untested_identity pattern n a passes).trans (rotated_miss_formula hpat hs hb h)

theorem rotation_full_coverage_iff {pattern : Nat → Bool} {dist : Nat → Nat}
    {k n q a passes : Nat} (hpat : markedEnds pattern dist k) (hs : partialSum dist k = n)
    (hb : adjacentSizes dist k q) (h : a + passes ≤ n) :
    untestedPositions (rotatedChecks pattern n) n a passes = 0 ↔ n ≤ k * passes := by
  rw [rotation_untested_exact hpat hs hb h]
  exact clipped_zero_iff _ _

theorem rotation_prefix_optimal {pattern : Nat → Bool} {dist : Nat → Nat}
    {k n q a passes : Nat} (hpat : markedEnds pattern dist k) (hs : partialSum dist k = n)
    (hb : adjacentSizes dist k q) (h : a + passes ≤ n)
    {other : Nat → Nat → Bool} {start : Nat}
    (ho : ∀ j, j < passes → rowCount other n (start + j) = k) :
    untestedPositions (rotatedChecks pattern n) n a passes ≤
      untestedPositions other n start passes :=
  Nat.le_trans (Nat.le_of_eq (rotation_untested_exact hpat hs hb h)) (unavoidable_untested ho)

theorem equal_exposure_limit {plan : Nat → Nat → Bool} {n start d k : Nat}
    (h : ∀ j, j < d → exposure plan n (start + j) = k) (hs : k * d < n) :
    ∃ t, t < n ∧ blockLoad plan start d t = 0 := by
  have hlt := Nat.lt_of_le_of_lt (equal_exposure_block_ceiling h) hs
  have hpos : 1 ≤ missPhases plan n start d := by
    have hstep := Nat.lt_of_lt_of_le hlt (Nat.le_of_eq (phase_partition plan n start d).symm)
    exact add_lt_cancel (t := hitPhases plan n start d)
      (Nat.lt_of_le_of_lt (Nat.le_of_eq (zero_add _))
        (Nat.lt_of_lt_of_le hstep (Nat.le_of_eq (add_comm _ _))))
  obtain ⟨t,ht,hv⟩ := positive_sum_witness (fun i => markMiss (blockLoad plan start d i)) hpos
  refine ⟨t,ht,?_⟩
  apply Nat.eq_zero_of_le_zero
  apply Nat.le_of_not_lt
  intro hp
  exact Nat.not_succ_le_zero 0
    (Nat.le_trans hv (Nat.le_of_eq ((mark_miss_vanishes _).mpr hp)))

/- Preserving the actual detections of a previous schedule is stronger
   than reducing the number of misses for each possible block length.
   Singletons force every old check to remain. With additional checks,
   each old distance can be treated separately. -/

def detectsBlock (sel : Nat → Bool) (a d : Nat) : Prop :=
  ∃ j, j < d ∧ sel (a + j) = true

def retainsDetections (before after : Nat → Bool) (m : Nat) : Prop :=
  ∀ a d, 1 ≤ d → a + d ≤ m → detectsBlock before a d → detectsBlock after a d

theorem detects_singleton_iff (sel : Nat → Bool) (i : Nat) :
    detectsBlock sel i 1 ↔ sel i = true := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := h
    have hz := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hj)
    exact (congrArg (fun t => sel (i + t)) hz.symm).trans he
  · intro h
    exact ⟨0,Nat.le.refl,h⟩

theorem retains_iff_subset (before after : Nat → Bool) (m : Nat) :
    retainsDetections before after m ↔ ∀ i, i < m → before i = true → after i = true := by
  constructor
  · intro h i hi hcheck
    exact (detects_singleton_iff after i).mp
      (h i 1 Nat.le.refl hi ((detects_singleton_iff before i).mpr hcheck))
  · intro h a d _ hf hb
    obtain ⟨j,hj,he⟩ := hb
    exact ⟨j,hj,h _ (Nat.lt_of_lt_of_le (add_lt_left hj a) hf) he⟩

theorem retention_same_budget {before after : Nat → Bool} {m : Nat}
    (hs : retainsDetections before after m)
    (hbudget : partialSum (fun i => bitValue (after i)) m ≤
      partialSum (fun i => bitValue (before i)) m) :
    ∀ i, i < m → before i = after i := by
  have hsub := (retains_iff_subset before after m).mp hs
  let f := fun i => bitValue (before i)
  let g := fun i => bitValue (after i)
  have hle : ∀ i, i < m → f i ≤ g i := fun i hi => bit_order (hsub i hi)
  have he := Nat.le_antisymm (partial_bounded_mono f g m hle) hbudget
  exact fun i hi => bit_injective (partial_bounded_rigid f g m hle he i hi)

theorem detects_when_retained {before after : Nat → Bool} {m d : Nat}
    (hd : 1 ≤ d) (h : retainsDetections before after m)
    (hcover : checksEveryBlock before m d) : checksEveryBlock after m d :=
  fun a ha => h a d hd ha (hcover a ha)

theorem local_addition_necessary {width d needed actual : Nat}
    (hl : d * needed < width) (hu : width ≤ d * (actual + 1)) : needed ≤ actual := by
  have hmul : needed * d < (actual + 1) * d := by
    rw [mul_comm needed d,mul_comm (actual + 1) d]
    exact Nat.lt_of_lt_of_le hl hu
  exact Nat.le_of_succ_le_succ (mul_lt_cancel hmul)

theorem local_addition_from_gaps {f : Nat → Nat} {width d needed actual : Nat}
    (hl : d * needed < width) (hw : partialSum f (actual + 1) = width)
    (hcover : missedStarts f (actual + 1) d = 0) : needed ≤ actual :=
  local_addition_necessary hl (Nat.le_trans (Nat.le_of_eq hw.symm)
    (capacity_exact_when_short ((missed_starts_zero_iff _ _ _).mp hcover)))

theorem local_addition_attained {width d needed : Nat}
    (hd : 1 ≤ d) (hl : d * needed < width) (hu : width ≤ d * (needed + 1)) :
    ∃ f : Nat → Nat, partialSum f (needed + 1) = width ∧
      (∀ i, i < needed + 1 → 1 ≤ f i) ∧ missedStarts f (needed + 1) d = 0 ∧
      ∀ g : Nat → Nat, partialSum g (needed + 1) = width →
        ∀ t, missedStarts f (needed + 1) t ≤ missedStarts g (needed + 1) t := by
  have hfit : needed + 1 ≤ width := Nat.lt_of_le_of_lt (le_mul_left needed hd) hl
  obtain ⟨f,q,hq,hb,hs⟩ := balanced_span_exists (Nat.succ_le_succ (Nat.zero_le _)) hfit
  have hzero : missedStarts f (needed + 1) d = 0 := by
    rw [balanced_profile hb,hs,clipped_zero hu]
  exact ⟨f,hs,(fun i hi => Nat.le_trans hq (hb i hi).1),hzero,
    (fun _ hg => balanced_minimizes_misses hb (hs.trans hg.symm))⟩

def sharpSubdivisions (width extras : Nat → Nat) (n d : Nat) : Prop :=
  ∀ i, i < n → d * extras i < width i ∧ width i ≤ d * (extras i + 1)

theorem subdivisions_empty (width extras : Nat → Nat) (d : Nat) :
    sharpSubdivisions width extras 0 d :=
  fun i hi => False.elim (Nat.not_succ_le_zero i hi)

theorem subdivisions_extend {width extras : Nat → Nat} {n d : Nat}
    (h : sharpSubdivisions width extras n d)
    (hl : d * extras n < width n) (hu : width n ≤ d * (extras n + 1)) :
    sharpSubdivisions width extras (n + 1) d := by
  intro i hi
  cases Nat.lt_or_ge i n with
  | inl hlt => exact h i hlt
  | inr hge =>
    have he := Nat.le_antisymm (Nat.le_of_succ_le_succ hi) hge
    rw [he]
    exact ⟨hl,hu⟩

theorem retained_budget_minimum {width extras : Nat → Nat} {n d : Nat}
    (h : sharpSubdivisions width extras n d)
    (other : Nat → Nat) (hother : ∀ i, i < n → width i ≤ d * (other i + 1)) :
    partialSum extras n ≤ partialSum other n :=
  partial_bounded_mono extras other n
    (fun i hi => local_addition_necessary (h i hi).1 (hother i hi))

theorem retained_budget_unique_counts {width extras other : Nat → Nat} {n d : Nat}
    (h : sharpSubdivisions width extras n d)
    (hother : ∀ i, i < n → width i ≤ d * (other i + 1))
    (he : partialSum extras n = partialSum other n) :
    ∀ i, i < n → extras i = other i :=
  partial_bounded_rigid extras other n
    (fun i hi => local_addition_necessary (h i hi).1 (hother i hi)) he

theorem retained_optimal_curve {width extras other : Nat → Nat} {n d : Nat}
    {chosen alt : Nat → Nat → Nat} {q : Nat → Nat}
    (h : sharpSubdivisions width extras n d)
    (hother : ∀ i, i < n → width i ≤ d * (other i + 1))
    (he : partialSum extras n = partialSum other n)
    (hb : ∀ i, i < n → adjacentSizes (chosen i) (extras i + 1) (q i))
    (hs : ∀ i, i < n → partialSum (chosen i) (extras i + 1) = width i)
    (halt : ∀ i, i < n → partialSum (alt i) (other i + 1) = width i) (t : Nat) :
    partialSum (fun i => missedStarts (chosen i) (extras i + 1) t) n ≤
    partialSum (fun i => missedStarts (alt i) (other i + 1) t) n := by
  apply partial_bounded_mono
  intro i hi
  have hiEq := retained_budget_unique_counts h hother he i hi
  have ha : partialSum (alt i) (extras i + 1) = width i := by
    rw [hiEq]
    exact halt i hi
  rw [← hiEq]
  exact balanced_minimizes_misses (hb i hi) ((hs i hi).trans ha.symm) t

/- End of verification row coverage. -/

/- Epoch 3. Diagnostic frame verification.
   Each coordinate consists of two little endian bytes. Comparison uses
   numerical row and column order. A frame is checked against an independent
   Boolean reference and a total obtained from that same reference. -/

def rowKey (width row col : Nat) : Nat := row * width + col

theorem row_key_before_next (width row : Nat) {col : Nat} (hc : col < width) :
    rowKey width row col < (row + 1) * width := by
  rw [succ_mul]
  exact add_lt_left hc _

theorem row_key_higher_row {width i j c : Nat} (d : Nat) (hi : i < j) (hc : c < width) :
    rowKey width i c < rowKey width j d :=
  Nat.lt_of_lt_of_le (row_key_before_next width i hc)
    (Nat.le_trans (mul_le_right hi width) (le_plus _ _))

theorem row_key_bound {width height i c : Nat} (hi : i < height) (hc : c < width) :
    rowKey width i c < height * width :=
  Nat.lt_of_lt_of_le (row_key_before_next width i hc) (mul_le_right hi width)

theorem row_key_equal_iff {width i j c d : Nat} (hc : c < width) (hd : d < width) :
    rowKey width i c = rowKey width j d ↔ i = j ∧ c = d := by
  constructor
  · intro h
    have he : i = j := Nat.le_antisymm
      (Nat.le_of_not_lt (fun hji => Nat.not_lt_of_ge (Nat.le_of_eq h) (row_key_higher_row c hji hd)))
      (Nat.le_of_not_lt (fun hij => Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (row_key_higher_row d hij hc)))
    have hs : i * width + d = j * width + d := congrArg (fun z => z * width + d) he
    exact ⟨he,gap_unique (x := i * width) (g := c) (d := d) h hs⟩
  · intro h
    rw [h.1,h.2]

theorem row_key_order_iff {width i j c d : Nat} (hc : c < width) (hd : d < width) :
    rowKey width i c < rowKey width j d ↔ i < j ∨ (i = j ∧ c < d) := by
  constructor
  · intro h
    cases Nat.lt_or_ge i j with
    | inl hlt => exact Or.inl hlt
    | inr hge =>
      have hle : i ≤ j :=
        Nat.le_of_not_lt (fun hji => Nat.lt_asymm h (row_key_higher_row c hji hd))
      have he := Nat.le_antisymm hle hge
      apply Or.inr
      refine ⟨he,?_⟩
      apply add_lt_cancel (t := i * width)
      rw [add_comm c _,add_comm d _]
      exact Nat.lt_of_lt_of_le h (Nat.le_of_eq (congrArg (fun row => row * width + d) he.symm))
  · intro h
    cases h with
    | inl hij => exact row_key_higher_row _ hij hc
    | inr hsame =>
      rw [hsame.1]
      exact add_lt_left hsame.2 _

def littleWord (low high : Nat) := rowKey 256 high low

theorem packed_word_bound {lo hi : Nat} (hl : lo < 256) (hh : hi < 256) :
    littleWord lo hi < 65536 := row_key_bound hh hl

theorem packed_word_unique {lo hi lo' hi' : Nat} (hl : lo < 256) (hl' : lo' < 256)
    (h : littleWord lo hi = littleWord lo' hi') : lo = lo' ∧ hi = hi' := by
  have e := (row_key_equal_iff hl hl').mp h
  exact ⟨e.2,e.1⟩

theorem word_decomposition {v : Nat} (hv : v < 65536) :
    ∃ lo hi, lo < 256 ∧ hi < 256 ∧ littleWord lo hi = v := by
  obtain ⟨hi,lo,he,hlo⟩ := euclidean_certificate v (show 1 ≤ 256 from by decide)
  have hm : hi * 256 < 256 * 256 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (le_plus _ lo) (Nat.le_of_eq he)) hv
  exact ⟨lo,hi,hlo,mul_lt_cancel hm,he⟩

theorem little_endian_order_witness :
    littleWord 255 0 < littleWord 0 1 ∧ 0 < (255 : Nat) := by decide

theorem coordinate_fields_unique {w a b c d e f g h : Nat}
    (ha : a < 256) (hc : c < 256) (he : e < 256) (hg : g < 256)
    (h1 : littleWord c d < w) (h2 : littleWord g h < w)
    (hk : rowKey w (littleWord a b) (littleWord c d) =
          rowKey w (littleWord e f) (littleWord g h)) :
    a = e ∧ b = f ∧ c = g ∧ d = h := by
  have pair := (row_key_equal_iff h1 h2).mp hk
  have row := packed_word_unique ha he pair.1
  exact ⟨row.1,row.2,packed_word_unique hc hg pair.2⟩

theorem frame_decomposition (bytes : Nat) :
    ∃ records tail, records * 4 + tail = bytes ∧ tail < 4 :=
  euclidean_certificate _ (by decide)

theorem frame_boundaries_unique {r s t u : Nat}
    (ht : t < 4) (hu : u < 4) (he : r * 4 + t = s * 4 + u) : r = s ∧ t = u :=
  (row_key_equal_iff ht hu).mp he

theorem complete_frame_iff {r t declared : Nat} (ht : t < 4) :
    r * 4 + t = declared * 4 ↔ r = declared ∧ t = 0 :=
  row_key_equal_iff ht (show 0 < 4 from by decide)

/- Edge checks include the join between nonempty adjacent pieces.
   An empty piece has neither a first nor a last edge to contribute. -/

def orderedEdges (key : Nat → Nat) (start len : Nat) : Prop :=
  ∀ j, j + 1 < len → key (start + j) < key (start + (j + 1))

def separatedAt (key : Nat → Nat) (start l r : Nat) : Prop :=
  ∀ j, j + 1 = l → 1 ≤ r → key (start + j) < key (start + l)

def strictlyOrdered (key : Nat → Nat) (len : Nat) : Prop :=
  ∀ i j, i < j → j < len → key i < key j

theorem empty_edges (key : Nat → Nat) (start : Nat) : orderedEdges key start 0 :=
  fun j h => False.elim (Nat.not_succ_le_zero (j + 1) h)

theorem order_from_edges {key : Nat → Nat} {n : Nat} (h : orderedEdges key 0 n) :
    strictlyOrdered key n := by
  intro i j hij hj
  induction j with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hij)
  | succ j ih =>
    have hedge : key j < key (j + 1) :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg key (zero_add j).symm))
        (Nat.lt_of_lt_of_le (h j hj) (Nat.le_of_eq (congrArg key (zero_add (j+1)))))
    cases Nat.lt_or_ge i j with
    | inl hlt => exact Nat.lt_trans (ih hlt (Nat.lt_trans (Nat.lt_succ_self j) hj)) hedge
    | inr hge =>
      have he := Nat.le_antisymm (Nat.le_of_succ_le_succ hij) hge
      rw [he]
      exact hedge

theorem edges_from_order {key : Nat → Nat} {n : Nat} (h : strictlyOrdered key n) :
    orderedEdges key 0 n := by
  intro j hj
  rw [zero_add,zero_add]
  exact h j (j+1) (Nat.lt_succ_self j) hj

theorem left_edges {key : Nat → Nat} {s l r : Nat} (h : orderedEdges key s (l + r)) :
    orderedEdges key s l :=
  fun j hj => h j (Nat.lt_of_lt_of_le hj (le_plus _ _))

theorem right_edges {key : Nat → Nat} {s l r : Nat} (h : orderedEdges key s (l + r)) :
    orderedEdges key (s + l) r := by
  intro j hj
  rw [add_assoc,add_assoc s l]
  exact h (l+j) (add_lt_left hj l)

theorem middle_edge {key : Nat → Nat} {s l r : Nat} (h : orderedEdges key s (l + r)) :
    separatedAt key s l r := by
  intro j he hr
  rw [← he]
  exact h j (Nat.lt_of_le_of_lt (Nat.le_of_eq he) (lt_plus _ hr))

theorem append_edges {key : Nat → Nat} {s l r : Nat}
    (hl : orderedEdges key s l) (hb : separatedAt key s l r)
    (hr : orderedEdges key (s + l) r) : orderedEdges key s (l + r) := by
  intro j hj
  cases Nat.lt_or_ge (j + 1) l with
  | inl h => exact hl j h
  | inr h =>
    cases Nat.lt_or_ge j l with
    | inl hi =>
      have he : j + 1 = l := Nat.le_antisymm hi h
      have hp : 0 < r := by
        apply add_lt_cancel (t := l)
        rw [zero_add,add_comm r l]
        exact Nat.lt_of_le_of_lt (Nat.le_of_eq he.symm) hj
      rw [he]
      exact hb j he hp
    | inr hi =>
      obtain ⟨u,hu⟩ := gap_exists hi
      have hnext : l + (u+1) = j+1 := congrArg Nat.succ hu
      have hup : u + 1 < r := by
        apply add_lt_cancel (t := l)
        rw [add_comm (u+1) l,hnext,add_comm r l]
        exact hj
      rw [← hnext,← hu,← add_assoc s l u,← add_assoc s l (u + 1)]
      exact hr u hup

theorem edges_split_iff (key : Nat → Nat) (s l r : Nat) :
    orderedEdges key s (l+r) ↔
      orderedEdges key s l ∧ separatedAt key s l r ∧ orderedEdges key (s+l) r :=
  ⟨fun h => ⟨left_edges h,middle_edge h,right_edges h⟩,
    fun h => append_edges h.1 h.2.1 h.2.2⟩

/- Counting multiplicity directly connects a list of coordinates to a
   finite Boolean matrix. Distinctness is a conclusion of edge checks. -/

def sameIndex (a b : Nat) : Nat := if a = b then 1 else 0

theorem same_index_diag (a : Nat) : sameIndex a a = 1 :=
  ite_eq_left rfl

theorem same_index_off {a b : Nat} (h : a ≠ b) : sameIndex a b = 0 :=
  ite_eq_right h

theorem same_index_positive {a b : Nat} (h : 1 ≤ sameIndex a b) : a = b := by
  cases Nat.decEq a b with
  | isTrue he => exact he
  | isFalse hn =>
    exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans h (Nat.le_of_eq (same_index_off hn))))

theorem same_index_sum {v n : Nat} (h : v < n) : partialSum (sameIndex v) n = 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih =>
    change partialSum (sameIndex v) n + sameIndex v n = 1
    cases Nat.lt_or_ge v n with
    | inl hv =>
      have hn : v ≠ n := fun he => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) hv
      rw [ih hv,same_index_off hn]
    | inr hv =>
      have he := Nat.le_antisymm (Nat.le_of_succ_le_succ h) hv
      rw [he,same_index_diag]
      have hz : partialSum (sameIndex n) n = 0 :=
        (partial_sum_zero_iff _ _).mpr (fun i hi =>
          same_index_off (fun e => Nat.not_lt_of_ge (Nat.le_of_eq e) hi))
      rw [hz]

def occurrences (key : Nat → Nat) (len value : Nat) : Nat :=
  partialSum (fun t => sameIndex (key t) value) len

theorem occurrence_witness {key : Nat → Nat} {len value : Nat}
    (h : 1 ≤ occurrences key len value) :
    ∃ i, i < len ∧ key i = value := by
  obtain ⟨i,hi,he⟩ := positive_sum_witness (fun t => sameIndex (key t) value) h
  exact ⟨i,hi,same_index_positive he⟩

theorem no_occurrence {key : Nat → Nat} {len value : Nat}
    (h : ∀ i, i < len → key i ≠ value) : occurrences key len value = 0 :=
  (partial_sum_zero_iff _ _).mpr (fun i hi => same_index_off (h i hi))

theorem ordered_key_injective {key : Nat → Nat} {len i j : Nat}
    (ho : strictlyOrdered key len) (hi : i < len) (hj : j < len) (he : key i = key j) :
    i = j :=
  Nat.le_antisymm
    (Nat.le_of_not_lt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (ho j i h hi)))
    (Nat.le_of_not_lt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (ho i j h hj)))

theorem ordered_occurrence_one {key : Nat → Nat} {len i : Nat}
    (ho : strictlyOrdered key len) (hi : i < len) : occurrences key len (key i) = 1 := by
  have he : ∀ j, j < len → sameIndex (key j) (key i) = sameIndex i j := by
    intro j hj
    cases Nat.decEq i j with
    | isTrue h => rw [h,same_index_diag,same_index_diag]
    | isFalse hn =>
      have hne : key j ≠ key i := fun e => hn (ordered_key_injective ho hi hj e.symm)
      rw [same_index_off hne,same_index_off hn]
  exact (bounded_sum_congr he).trans (same_index_sum hi)

theorem ordered_occurrences_bounded {key : Nat → Nat} {len : Nat}
    (ho : strictlyOrdered key len) (v : Nat) : occurrences key len v ≤ 1 := by
  cases Nat.lt_or_ge 0 (occurrences key len v) with
  | inl hp =>
    obtain ⟨i,hi,he⟩ := occurrence_witness hp
    rw [← he,ordered_occurrence_one ho hi]
    exact Nat.le.refl
  | inr hz => exact Nat.le_trans hz (Nat.zero_le _)

def emittedKey (width : Nat) (row col : Nat → Nat) (index : Nat) :=
  rowKey width (row index) (col index)

def cellMultiplicity (width : Nat) (row col : Nat → Nat) (len i j : Nat) :=
  occurrences (emittedKey width row col) len (rowKey width i j)

def streamSupported (truth : Nat → Nat → Bool) (m n : Nat)
    (row col : Nat → Nat) (len : Nat) : Prop :=
  ∀ t, t < len → row t < m ∧ col t < n ∧ truth (row t) (col t) = true

theorem delta_product {x y i j w : Nat} (hy : y < w) (hj : j < w) :
    sameIndex (rowKey w x y) (rowKey w i j) = sameIndex x i * sameIndex y j := by
  cases Nat.decEq x i with
  | isFalse h =>
    have hn : rowKey w x y ≠ rowKey w i j := fun he =>
      h ((row_key_equal_iff hy hj).mp he).1
    rw [same_index_off hn,same_index_off h,zero_mul]
  | isTrue h =>
    cases Nat.decEq y j with
    | isTrue e => rw [h,e,same_index_diag,same_index_diag,same_index_diag]
    | isFalse e =>
      have hn : rowKey w x y ≠ rowKey w i j := fun he =>
        e ((row_key_equal_iff hy hj).mp he).2
      rw [same_index_off hn,same_index_off e]
      rfl

theorem single_row_contribution {y n : Nat} (x i : Nat) (hy : y < n) :
    partialSum (fun j => sameIndex (rowKey n x y) (rowKey n i j)) n = sameIndex x i := by
  have he := bounded_sum_congr
    (f := fun j => sameIndex (rowKey n x y) (rowKey n i j))
    (g := fun j => sameIndex x i * sameIndex y j) (n := n)
    (fun _ hj => delta_product hy hj)
  exact he.trans ((prefix_scale (sameIndex x i) (sameIndex y) n).trans
    ((congrArg (fun z => sameIndex x i * z) (same_index_sum hy)).trans (mul_one _)))

theorem occurrence_row_sum {row col : Nat → Nat} {len n : Nat}
    (hc : ∀ t, t < len → col t < n) (i : Nat) :
    partialSum (cellMultiplicity n row col len i) n = occurrences row len i := by
  let f := fun j t => sameIndex (emittedKey n row col t) (rowKey n i j)
  exact (sum_transpose f n len).trans
    (bounded_sum_congr (fun t ht => single_row_contribution (row t) i (hc t ht)))

theorem multiplicity_conservation {row col : Nat → Nat} {len m n : Nat}
    (hr : ∀ t, t < len → row t < m) (hc : ∀ t, t < len → col t < n) :
    partialSum (fun i => partialSum (cellMultiplicity n row col len i) n) m = len := by
  have hrow := prefix_congr (occurrence_row_sum (row := row) hc) m
  have swap := sum_transpose (fun i t => sameIndex (row t) i) m len
  have hu : partialSum (fun t => partialSum (sameIndex (row t)) m) len =
      partialSum (fun _ => 1) len :=
    bounded_sum_congr (fun t ht => same_index_sum (hr t ht))
  exact hrow.trans (swap.trans (hu.trans ((prefix_const 1 len).trans (one_mul len))))

theorem emitted_hit_supported {truth : Nat → Nat → Bool} {m n len i j : Nat}
    {row col : Nat → Nat} (hs : streamSupported truth m n row col len) (hj : j < n)
    (hh : 1 ≤ cellMultiplicity n row col len i j) :
    truth i j = true := by
  obtain ⟨t,ht,he⟩ := occurrence_witness hh
  have hk := hs t ht
  have hp := (row_key_equal_iff hk.2.1 hj).mp he
  rw [← hp.1,← hp.2]
  exact hk.2.2

theorem emitted_dominated {truth : Nat → Nat → Bool} {m n len : Nat}
    {row col : Nat → Nat} (hs : streamSupported truth m n row col len)
    (ho : strictlyOrdered (emittedKey n row col) len)
    (i j : Nat) (hj : j < n) :
    cellMultiplicity n row col len i j ≤ bitValue (truth i j) := by
  cases Nat.lt_or_ge 0 (cellMultiplicity n row col len i j) with
  | inr hz => exact Nat.le_trans hz (Nat.zero_le _)
  | inl h =>
    rw [emitted_hit_supported hs hj h]
    exact ordered_occurrences_bounded ho _

theorem exact_emitted_multiplicities {truth : Nat → Nat → Bool} {m n len : Nat}
    {row col : Nat → Nat} (hs : streamSupported truth m n row col len)
    (ho : orderedEdges (emittedKey n row col) 0 len)
    (hc : len = pairCount truth m n) :
    ∀ i, i < m → ∀ j, j < n →
      cellMultiplicity n row col len i j = bitValue (truth i j) := by
  have hdom := emitted_dominated hs (order_from_edges ho)
  let a := fun i => partialSum (cellMultiplicity n row col len i) n
  have rows : ∀ i, i < m → a i ≤ rowCount truth n i :=
    fun i _ => partial_bounded_mono _ _ _ (hdom i)
  have he : partialSum a m = partialSum (rowCount truth n) m :=
    (multiplicity_conservation (row := row) (col := col)
      (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2.1)).trans hc
  intro i hi
  have hr := partial_bounded_rigid a (rowCount truth n) m rows he i hi
  exact partial_bounded_rigid _ _ n (hdom i) hr

theorem two_piece_exact {truth : Nat → Nat → Bool} {m n l r : Nat}
    {row col : Nat → Nat} (hs : streamSupported truth m n row col (l+r))
    (hl : orderedEdges (emittedKey n row col) 0 l)
    (hj : separatedAt (emittedKey n row col) 0 l r)
    (hr : orderedEdges (emittedKey n row col) (0+l) r)
    (hc : l+r = pairCount truth m n) :
    ∀ i, i < m → ∀ j, j < n →
      cellMultiplicity n row col (l+r) i j = bitValue (truth i j) :=
  exact_emitted_multiplicities hs (append_edges hl hj hr) hc

/- The absolute byte offsets are independent of the way the byte stream
   is broken into reads. Physical carry size is the residual length. -/

def wordAt (wire : Nat → Nat) (i : Nat) := littleWord (wire i) (wire (i+1))

def decodedRow (wire : Nat → Nat) (t : Nat) := wordAt wire (t*4)

def decodedCol (wire : Nat → Nat) (t : Nat) := wordAt wire (t*4+2)

def byteRange (f : Nat → Nat) (n : Nat) : Prop := ∀ i, i < n → f i < 256

theorem residual_transition {len r tail k next rest : Nat}
    (h : r*4+tail = len) (he : next*4+rest = tail+k) :
    (r+next)*4+rest = len+k := by
  rw [add_mul,add_assoc,he,← h,add_assoc]

theorem residual_deterministic {len r tail k a b u v : Nat}
    (h : r*4+tail = len) (he : a*4+u = tail+k) (hu : u < 4)
    (hfinal : b*4+v = len+k) (hv : v < 4) : r+a=b ∧ u=v :=
  frame_boundaries_unique hu hv ((residual_transition h he).trans hfinal.symm)

theorem residual_two_reads {tail x y a b c r s t : Nat}
    (h1 : a*4+r = tail+x) (h2 : b*4+s = r+y) (h3 : c*4+t = tail+(x+y))
    (hs : s < 4) (ht : t < 4) : a+b=c ∧ s=t :=
  frame_boundaries_unique hs ht
    ((residual_transition h1 h2).trans ((add_assoc tail x y).trans h3.symm))

theorem frame_byte_in_bounds {n i j : Nat} (hi : i < n) (hj : j < 4) :
    i*4+j < n*4 := row_key_bound hi hj

theorem decoded_row_bound {wire : Nat → Nat} {n i : Nat}
    (h : byteRange wire (n*4)) (hi : i < n) : decodedRow wire i < 65536 :=
  packed_word_bound (h _ (frame_byte_in_bounds hi (show 0 < 4 from by decide)))
                    (h _ (frame_byte_in_bounds hi (show 1 < 4 from by decide)))

theorem decoded_col_bound {wire : Nat → Nat} {n i : Nat}
    (h : byteRange wire (n*4)) (hi : i < n) : decodedCol wire i < 65536 :=
  packed_word_bound (h _ (frame_byte_in_bounds hi (show 2 < 4 from by decide)))
                    (h _ (frame_byte_in_bounds hi (show 3 < 4 from by decide)))

theorem frame_fields_equal {f g : Nat → Nat} {n i : Nat} (hi : i < n)
    (h : ∀ j, j < n*4 → f j = g j) :
    decodedRow f i = decodedRow g i ∧ decodedCol f i = decodedCol g i := by
  have h0 : f (i*4) = g (i*4) := h _ (frame_byte_in_bounds hi (show 0 < 4 from by decide))
  have h1 := h _ (frame_byte_in_bounds hi (show 1 < 4 from by decide))
  have h2 := h _ (frame_byte_in_bounds hi (show 2 < 4 from by decide))
  have h3 : f (i*4+2+1) = g (i*4+2+1) := h _ (frame_byte_in_bounds hi (show 3 < 4 from by decide))
  unfold decodedRow decodedCol wordAt
  rw [h0,h1,h2,h3]
  exact ⟨rfl,rfl⟩

theorem word_bytes_equal {f g : Nat → Nat} {n i : Nat}
    (hf : byteRange f n) (hg : byteRange g n) (hi : i < n)
    (hw : wordAt f i = wordAt g i) : f i = g i ∧ f (i+1) = g (i+1) :=
  packed_word_unique (hf i hi) (hg i hi) hw

theorem byte_of_same_fields {f g : Nat → Nat} {n i j : Nat}
    (hf : byteRange f (n*4)) (hg : byteRange g (n*4)) (hi : i < n) (hj : j < 4)
    (he : decodedRow f i = decodedRow g i ∧ decodedCol f i = decodedCol g i) :
    f (i*4+j) = g (i*4+j) := by
  have hr := word_bytes_equal hf hg
    (frame_byte_in_bounds hi (show 0 < 4 from by decide)) he.1
  have hc := word_bytes_equal hf hg
    (frame_byte_in_bounds hi (show 2 < 4 from by decide)) he.2
  cases j with
  | zero => exact hr.1
  | succ j =>
    cases j with
    | zero => exact hr.2
    | succ j =>
      cases j with
      | zero => exact hc.1
      | succ j =>
        cases j with
        | zero => exact hc.2
        | succ j =>
          have hbad := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj)))
          exact False.elim (Nat.not_succ_le_zero _ hbad)

theorem frames_equal_iff {f g : Nat → Nat} {n : Nat}
    (hf : byteRange f (n*4)) (hg : byteRange g (n*4)) :
    (∀ i, i < n → decodedRow f i = decodedRow g i ∧ decodedCol f i = decodedCol g i) ↔
    (∀ j, j < n*4 → f j = g j) := by
  constructor
  · intro he j hj
    obtain ⟨a,b,hab,hb⟩ := frame_decomposition j
    have ha : a < n :=
      mul_lt_cancel (Nat.lt_of_le_of_lt
        (Nat.le_trans (le_plus _ b) (Nat.le_of_eq hab)) hj)
    rw [← hab]
    exact byte_of_same_fields hf hg ha hb (he a ha)
  · intro h i hi
    exact frame_fields_equal hi h

theorem accepted_frame_complete {truth : Nat → Nat → Bool}
    {wire : Nat → Nat} {m n declared size decoded tail : Nat}
    (hsize : size = declared*4) (hdecoded : decoded*4 + tail = size)
    (ht : tail < 4) (hcount : declared = pairCount truth m n)
    (hs : streamSupported truth m n (decodedRow wire) (decodedCol wire) decoded)
    (ho : orderedEdges (emittedKey n (decodedRow wire) (decodedCol wire)) 0 decoded) :
    tail = 0 ∧ ∀ i, i < m → ∀ j, j < n →
      cellMultiplicity n (decodedRow wire) (decodedCol wire) decoded i j = bitValue (truth i j) := by
  have he := (complete_frame_iff ht).mp (hdecoded.trans hsize)
  exact ⟨he.2,exact_emitted_multiplicities hs ho (he.1.trans hcount)⟩

/- First error locations. Position zero denotes the first record of the
   current piece. No error is represented by none, independent of length. -/

def firstIssue (bad : Nat → Prop) (start len : Nat) : Option Nat → Prop
  | none => ∀ i, i < len → ¬ bad (start + i)
  | some j => j < len ∧ bad (start+j) ∧ ∀ i, i < j → ¬ bad (start+i)

def issueJoin (offset : Nat) : Option Nat → Option Nat → Option Nat
  | some j, _ => some j
  | none, none => none
  | none, some j => some (offset+j)

theorem issue_join_assoc (x y : Nat) (a b c : Option Nat) :
    issueJoin (x+y) (issueJoin x a b) c = issueJoin x a (issueJoin y b c) := by
  cases a with
  | some _ => rfl
  | none =>
    cases b with
    | some _ => rfl
    | none =>
      cases c with
      | none => rfl
      | some i => exact congrArg some (add_assoc x y i)

theorem issue_join_left_empty (k : Option Nat) : issueJoin 0 none k = k := by
  cases k with
  | none => rfl
  | some k => exact congrArg some (zero_add k)

theorem issue_join_right_empty (offset : Nat) (k : Option Nat) : issueJoin offset k none = k := by
  cases k <;> rfl

theorem first_issue_unique {bad : Nat → Prop} {s n : Nat} {a b : Option Nat}
    (ha : firstIssue bad s n a) (hb : firstIssue bad s n b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => exact False.elim (ha j hb.1 hb.2.1)
  | some i =>
    cases b with
    | none => exact False.elim (hb i ha.1 ha.2.1)
    | some j =>
      have hle : i ≤ j := Nat.le_of_not_lt (fun h => ha.2.2 _ h hb.2.1)
      have hge : j ≤ i := Nat.le_of_not_lt (fun h => hb.2.2 _ h ha.2.1)
      exact congrArg some (Nat.le_antisymm hle hge)

theorem clean_prefix_append {bad : Nat → Prop} {s l r : Nat}
    (h1 : ∀ i, i < l → ¬ bad (s+i)) (h2 : ∀ i, i < r → ¬ bad (s+l+i)) :
    ∀ i, i < l+r → ¬ bad (s+i) := by
  intro i hi
  cases Nat.lt_or_ge i l with
  | inl hp => exact h1 i hp
  | inr hp =>
    obtain ⟨g,he⟩ := gap_exists hp
    have hg : g < r := by
      apply add_lt_cancel (t := l)
      rw [add_comm g l,he,add_comm r l]
      exact hi
    rw [← he,← add_assoc]
    exact h2 g hg

theorem first_issue_combines {bad : Nat → Prop} {s l r : Nat} {a b : Option Nat}
    (ha : firstIssue bad s l a) (hb : firstIssue bad (s+l) r b) :
    firstIssue bad s (l+r) (issueJoin l a b) := by
  cases a with
  | some j =>
    exact ⟨Nat.lt_of_lt_of_le ha.1 (le_plus l r),ha.2⟩
  | none =>
    cases b with
    | none => exact clean_prefix_append ha hb
    | some j =>
      have he : bad (s+(l+j)) := by
        rw [← add_assoc]
        exact hb.2.1
      exact ⟨add_lt_left hb.1 l,he,clean_prefix_append ha hb.2.2⟩

/- Canonicality. A valid, complete, ordered stream has only one possible
   byte representation when all four byte positions lie in range. -/

theorem ordered_reflects_lt {key : Nat → Nat} {n i j : Nat} (ho : strictlyOrdered key n)
    (hi : i < n) (h : key i < key j) : i < j := by
  apply Nat.lt_of_not_ge
  intro hge
  cases Nat.lt_or_ge j i with
  | inl hji => exact Nat.lt_asymm h (ho j i hji hi)
  | inr hij =>
    have he := Nat.le_antisymm hge hij
    exact Nat.not_lt_of_ge (Nat.le_of_eq (congrArg key he)) h

def embedsInto (f g : Nat → Nat) (n m : Nat) : Prop :=
  ∀ i, i < n → ∃ j, j < m ∧ g j = f i

theorem ordered_witness_index {f g : Nat → Nat} {n m : Nat}
    (hf : strictlyOrdered f n) (hg : strictlyOrdered g m) (hsub : embedsInto f g n m)
    (i : Nat) (hi : i < n) (j : Nat) (hj : j < m) (he : g j = f i) : i ≤ j := by
  induction i generalizing j with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hprev := Nat.lt_trans (Nat.lt_succ_self i) hi
    obtain ⟨k,hk,heq⟩ := hsub i hprev
    have hlt : g k < g j := by
      rw [heq,he]
      exact hf i (i+1) (Nat.lt_succ_self i) hi
    exact Nat.lt_of_le_of_lt (ih hprev k hk heq) (ordered_reflects_lt hg hk hlt)

theorem mutual_ordered_unique {f g : Nat → Nat} {n : Nat}
    (hf : strictlyOrdered f n) (hg : strictlyOrdered g n)
    (hfg : embedsInto f g n n) (hgf : embedsInto g f n n) :
    ∀ i, i < n → f i = g i := by
  intro i hi
  obtain ⟨j,hj,he⟩ := hfg i hi
  have hl := ordered_witness_index hf hg hfg i hi j hj he
  have hr := ordered_witness_index hg hf hgf j hj i hi he.symm
  exact he.symm.trans (congrArg g (Nat.le_antisymm hr hl))

theorem supported_stream_embeds {truth : Nat → Nat → Bool} {m n len : Nat}
    {r c s t : Nat → Nat} (h1 : streamSupported truth m n r c len)
    (h2 : streamSupported truth m n s t len) (ho : orderedEdges (emittedKey n s t) 0 len)
    (hc : len = pairCount truth m n) :
    embedsInto (emittedKey n r c) (emittedKey n s t) len len := by
  intro i hi
  have hp := h1 i hi
  have he := exact_emitted_multiplicities h2 ho hc _ hp.1 _ hp.2.1
  have hone : cellMultiplicity n s t len (r i) (c i) = 1 :=
    he.trans (congrArg bitValue hp.2.2)
  exact occurrence_witness (Nat.le_of_eq hone.symm)

theorem canonical_keys {truth : Nat → Nat → Bool} {m n len : Nat}
    {r c s t : Nat → Nat} (h1 : streamSupported truth m n r c len)
    (h2 : streamSupported truth m n s t len) (ho1 : orderedEdges (emittedKey n r c) 0 len)
    (ho2 : orderedEdges (emittedKey n s t) 0 len) (hc : len = pairCount truth m n) :
    ∀ i, i < len → emittedKey n r c i = emittedKey n s t i :=
  mutual_ordered_unique (order_from_edges ho1) (order_from_edges ho2)
    (supported_stream_embeds h1 h2 ho2 hc) (supported_stream_embeds h2 h1 ho1 hc)

theorem canonical_frame_bytes {truth : Nat → Nat → Bool} {m n len : Nat}
    {f g : Nat → Nat} (hf : byteRange f (len*4)) (hg : byteRange g (len*4))
    (h1 : streamSupported truth m n (decodedRow f) (decodedCol f) len)
    (h2 : streamSupported truth m n (decodedRow g) (decodedCol g) len)
    (ho1 : orderedEdges (emittedKey n (decodedRow f) (decodedCol f)) 0 len)
    (ho2 : orderedEdges (emittedKey n (decodedRow g) (decodedCol g)) 0 len)
    (hc : len = pairCount truth m n) :
    ∀ j, j < len*4 → f j = g j := by
  apply (frames_equal_iff hf hg).mp
  intro i hi
  have he := canonical_keys h1 h2 ho1 ho2 hc i hi
  exact (row_key_equal_iff (h1 i hi).2.1 (h2 i hi).2.1).mp he

/- Separating witnesses for the three independent obligations. A frame of
   two records suffices for each example. -/

def firstTwoColumns (_ : Nat) (col : Nat) : Bool := if col < 2 then true else false

def oneRow (_ : Nat) : Nat := 0

def skipsMiddle (i : Nat) : Nat := 2 * i

theorem duplicate_supported : streamSupported firstTwoColumns 1 3 oneRow oneRow 2 :=
  fun _ _ => ⟨Nat.le.refl,show 0 < 3 from by decide,rfl⟩

theorem duplicate_count_exact : 2 = pairCount firstTwoColumns 1 3 := by rfl

theorem singleton_piece_order (key : Nat → Nat) (s : Nat) : orderedEdges key s 1 := by
  intro i hi
  exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hi))

theorem duplicate_seam_counterexample :
    let key := emittedKey 3 oneRow oneRow
    orderedEdges key 0 1 ∧ orderedEdges key 1 1 ∧
    ¬ separatedAt key 0 1 1 := by
  intro key
  refine ⟨singleton_piece_order _ _,singleton_piece_order _ _,?_⟩
  intro h
  exact Nat.lt_irrefl 0 (h 0 rfl Nat.le.refl)

theorem duplicate_false_multiplicity :
    cellMultiplicity 3 oneRow oneRow 2 0 0 = 2 ∧
    cellMultiplicity 3 oneRow oneRow 2 0 1 = 0 :=
  ⟨rfl,rfl⟩

theorem ordered_unsupported_counterexample :
    orderedEdges (emittedKey 3 oneRow skipsMiddle) 0 2 ∧
    2 = pairCount firstTwoColumns 1 3 ∧
    ¬ streamSupported firstTwoColumns 1 3 oneRow skipsMiddle 2 := by
  refine ⟨?_,duplicate_count_exact,?_⟩
  · intro i hi
    have he := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi))
    rw [he]
    exact (show 0 < 2 from by decide)
  · intro h
    have hf : false = true := (h 1 Nat.le.refl).2.2
    cases hf

theorem declared_only_counterexample :
    streamSupported firstTwoColumns 1 3 oneRow oneRow 1 ∧
    orderedEdges (emittedKey 3 oneRow oneRow) 0 1 ∧
    1 < pairCount firstTwoColumns 1 3 ∧
    cellMultiplicity 3 oneRow oneRow 1 0 1 = 0 :=
  ⟨fun _ _ => ⟨Nat.le.refl,show 0 < 3 from by decide,rfl⟩,
    singleton_piece_order _ _,Nat.le.refl,rfl⟩

/- Equivalence to a trusted canonical byte sequence. The frame length here
   counts whole records. No bytes may be left over after the last record. -/

def canonicalReport (truth : Nat → Nat → Bool) (m n len : Nat) (wire : Nat → Nat) : Prop :=
  byteRange wire (len*4) ∧
  streamSupported truth m n (decodedRow wire) (decodedCol wire) len ∧
  orderedEdges (emittedKey n (decodedRow wire) (decodedCol wire)) 0 len ∧
  len = pairCount truth m n

theorem ordered_edges_transfer {f g : Nat → Nat} {n : Nat}
    (he : ∀ i, i < n → f i = g i) (h : orderedEdges f 0 n) :
    orderedEdges g 0 n := by
  apply edges_from_order
  intro i j hij hj
  rw [← he i (Nat.lt_trans hij hj),← he j hj]
  exact order_from_edges h i j hij hj

theorem stream_transfer {truth : Nat → Nat → Bool} {m n len : Nat} {f g : Nat → Nat}
    (h : streamSupported truth m n (decodedRow f) (decodedCol f) len)
    (he : ∀ j, j < len*4 → f j = g j) :
    streamSupported truth m n (decodedRow g) (decodedCol g) len := by
  intro i hi
  have pair := frame_fields_equal hi he
  rw [← pair.1,← pair.2]
  exact h i hi

theorem canonical_transfer {truth : Nat → Nat → Bool} {m n len : Nat}
    {f g : Nat → Nat} (hf : canonicalReport truth m n len f)
    (he : ∀ j, j < len*4 → f j = g j) : canonicalReport truth m n len g := by
  refine ⟨?_,stream_transfer hf.2.1 he,?_,hf.2.2.2⟩
  · intro i hi
    rw [← he i hi]
    exact hf.1 i hi
  · apply ordered_edges_transfer _ hf.2.2.1
    intro i hi
    have pair := frame_fields_equal hi he
    unfold emittedKey
    rw [pair.1,pair.2]

theorem accepted_iff_canonical_bytes {truth : Nat → Nat → Bool} {m n a b : Nat}
    {ref candidate : Nat → Nat} (href : canonicalReport truth m n a ref) :
    canonicalReport truth m n b candidate ↔
      a = b ∧ ∀ j, j < a*4 → ref j = candidate j := by
  constructor
  · intro hc
    have hab := href.2.2.2.trans hc.2.2.2.symm
    cases hab
    exact ⟨rfl,canonical_frame_bytes href.1 hc.1 href.2.1 hc.2.1
      href.2.2.1 hc.2.2.1 href.2.2.2⟩
  · intro h
    obtain ⟨hab,he⟩ := h
    cases hab
    exact canonical_transfer href he

theorem canonical_split_iff {truth : Nat → Nat → Bool} {m n len l r : Nat}
    {wire : Nat → Nat} (h : l+r=len) :
    let key := emittedKey n (decodedRow wire) (decodedCol wire)
    canonicalReport truth m n len wire ↔
      byteRange wire (len*4) ∧
      streamSupported truth m n (decodedRow wire) (decodedCol wire) len ∧
      (orderedEdges key 0 l ∧ separatedAt key 0 l r ∧ orderedEdges key (0+l) r) ∧
      len = pairCount truth m n := by
  intro key
  cases h
  constructor
  · intro hc
    exact ⟨hc.1,hc.2.1,(edges_split_iff key 0 l r).mp hc.2.2.1,hc.2.2.2⟩
  · intro hc
    exact ⟨hc.1,hc.2.1,(edges_split_iff key 0 l r).mpr hc.2.2.1,hc.2.2.2⟩

theorem ordered_tree_shape_independent (key : Nat → Nat) (s a b c : Nat) :
    ((orderedEdges key s a ∧ separatedAt key s a b ∧ orderedEdges key (s+a) b) ∧
      separatedAt key s (a+b) c ∧ orderedEdges key (s+(a+b)) c) ↔
    (orderedEdges key s a ∧ separatedAt key s a (b+c) ∧
      (orderedEdges key (s+a) b ∧ separatedAt key (s+a) b c ∧ orderedEdges key (s+a+b) c)) := by
  constructor
  · intro h
    have left := (edges_split_iff key s a b).mpr h.1
    have full := append_edges left h.2.1 h.2.2
    have right : orderedEdges key s (a + (b+c)) := by
      rw [← add_assoc]
      exact full
    have parts := (edges_split_iff key s a (b+c)).mp right
    exact ⟨parts.1,parts.2.1,(edges_split_iff key (s+a) b c).mp parts.2.2⟩
  · intro h
    have right := (edges_split_iff key (s+a) b c).mpr h.2.2
    have full := append_edges h.1 h.2.1 right
    have left : orderedEdges key s (a+b+c) := by
      rw [add_assoc]
      exact full
    have parts := (edges_split_iff key s (a+b) c).mp left
    exact ⟨(edges_split_iff key s a b).mp parts.1,parts.2⟩

theorem aligned_two_reads {q h a b rem : Nat} (ha : q*4+rem=a)
    (hb : h*4 = a+b) :
    q ≤ h ∧ (∀ extra tail, extra*4+tail=rem+b → tail < 4 → q+extra=h ∧ tail=0) := by
  constructor
  · apply mul_le_cancel (t := 4) _ (by decide)
    rw [hb,← ha]
    exact Nat.le_trans (le_plus _ _) (le_plus _ _)
  · intro extra tail he ht
    exact residual_deterministic ha he ht (show h*4+0=a+b from hb) (by decide)

/- End of diagnostic frame verification. -/

end ToeplitzFrontier74

namespace Round74Target
open ToeplitzFrontier74

/-- Comparator 1 (Target 1 Modulo-2j Frontier-Ring Linear Memory Compression):
    For every jump parameter `2 <= j`, active modulo-`2j` frontier ring storage `2 * j`
    satisfies `2 * j + 2 < 8 * (j * j) + 2 * j` (i.e. `2 * j < L` for `L = 8 * j^2 + 2 * j - 2`). -/
theorem frontier_ring_linear_sub_coalescence_window
    (j : Nat) (hj : 2 ≤ j) :
    2 * j + 2 < 8 * (j * j) + 2 * j := by
  exact (linear_quadratic_iff j).mpr (Nat.le_trans (Nat.le.step Nat.le.refl) hj)

/-- Comparator 2 (Target 1 Parallel Chunked Three-Zone Overlap & Sub-0.16n Space Scaling):
    Splitting the left interval into `pow2 c_bits` parallel chunks with lead-in `L_pre < pow2 gap`
    bounds total lead-in overlap by `pow2 (c_bits + gap)` while shrinking resident table size
    `pow2 b_top` by at least `2x` relative to `pow2 (b_top + delta_bits)` for `1 <= delta_bits`. -/
theorem parallel_chunked_3zone_overlap_and_space_bound
    (c_bits gap L_pre b_top delta_bits : Nat)
    (hL : L_pre < pow2 gap)
    (hd : 1 ≤ delta_bits) :
    pow2 c_bits * L_pre < pow2 (c_bits + gap) ∧
    pow2 b_top * 2 ≤ pow2 (b_top + delta_bits) := by
  exact (two_power_comparisons_iff c_bits gap L_pre b_top delta_bits).mpr ⟨hL, hd⟩

/-- Comparator 3 (Target 1 Near-Linear Window-Limited Composed Toeplitz + Kingman Dominance):
    In the window-limited regime `1 <= a` and `r < 2 * a + a`, composed exponent reduction
    `(2 * a + a) * m` strictly exceeds both pure Toeplitz `(2 * a) * m` and pure 1D Kingman `r * m`
    for every `1 <= m`. -/
theorem composed_window_limited_reduction_beats_both
    (a r m : Nat)
    (ha : 1 ≤ a)
    (hr : r < 2 * a + a)
    (hm : 1 ≤ m) :
    (2 * a) * m < (2 * a + a) * m ∧ r * m < (2 * a + a) * m := by
  exact (triple_comparisons_iff a r m).mpr ⟨ha, hr, hm⟩

/-- Comparator 4 (Target 2 Macro-Tiled Cross-Panel `R^(1/4)` Batching Double Strict Dominance):
    Across `R = (r4 * r4) * (r4 * r4)` tiled progression-box panels (`2 <= r4`, `1 <= W`),
    cross-panel coalesced `R^(1/4)` batching `(2 * r4) * W` is strictly smaller than scattered
    `sqrt(R)` batching `(2 * (r4 * r4)) * W`, which is strictly smaller than `R * W`. -/
theorem macro_tiled_r_quarter_beats_scattered_and_indep
    (r4 W : Nat) (hr4 : 2 ≤ r4) (hW : 1 ≤ W) :
    (2 * r4) * W < (2 * (r4 * r4)) * W ∧
    (2 * (r4 * r4)) * W < ((r4 * r4) * (r4 * r4)) * W := by
  exact (quartic_comparisons_iff r4 W).mpr ⟨hr4, hW⟩

/-- Comparator 5 (Target 2 Invariant-Tower Homogeneity Weight & 2D-Box `r = 1` Optimality):
    The biquadratic tower homogeneity recurrence `W_{e+1} = 2 * W_e + 2 * 2^e` (`W_0 = 1`) equals
    `(e + 1) * pow2 e` for every `e`, and 1D-per-arm (`2D box`) radical width `L^2 + k^2` is
    strictly smaller than 2D-per-arm (`4D hyperbox`) width `(L + k)^2` for all `1 <= L, k`. -/
theorem invariant_tower_weight_and_2d_box_optimality
    (e L k : Nat) (hL : 1 ≤ L) (hk : 1 ≤ k) :
    towerWeight e = (e + 1) * pow2 e ∧
    (L * L) + (k * k) < (L + k) * (L + k) := by
  exact (weight_and_cross_iff e L k).mpr ⟨hL, hk⟩

end Round74Target

/- Dependency audit for every named local declaration. -/
#print axioms Round74Target.pow2
#print axioms Round74Target.towerWeight
#print axioms ToeplitzFrontier74.zero_add
#print axioms ToeplitzFrontier74.succ_add
#print axioms ToeplitzFrontier74.add_assoc
#print axioms ToeplitzFrontier74.add_comm
#print axioms ToeplitzFrontier74.add_swap
#print axioms ToeplitzFrontier74.add_exchange
#print axioms ToeplitzFrontier74.add_cancel
#print axioms ToeplitzFrontier74.zero_mul
#print axioms ToeplitzFrontier74.mul_one
#print axioms ToeplitzFrontier74.one_mul
#print axioms ToeplitzFrontier74.mul_add
#print axioms ToeplitzFrontier74.add_mul
#print axioms ToeplitzFrontier74.succ_mul
#print axioms ToeplitzFrontier74.mul_comm
#print axioms ToeplitzFrontier74.mul_assoc
#print axioms ToeplitzFrontier74.mul_swap
#print axioms ToeplitzFrontier74.mul_exchange
#print axioms ToeplitzFrontier74.twice
#print axioms ToeplitzFrontier74.three_times
#print axioms ToeplitzFrontier74.double_double
#print axioms ToeplitzFrontier74.fourfold_square
#print axioms ToeplitzFrontier74.add_le_right
#print axioms ToeplitzFrontier74.add_le_left
#print axioms ToeplitzFrontier74.add_lt_right
#print axioms ToeplitzFrontier74.add_lt_left
#print axioms ToeplitzFrontier74.add_pair_le
#print axioms ToeplitzFrontier74.add_pair_lt
#print axioms ToeplitzFrontier74.le_plus
#print axioms ToeplitzFrontier74.le_suffix
#print axioms ToeplitzFrontier74.lt_plus
#print axioms ToeplitzFrontier74.lt_suffix
#print axioms ToeplitzFrontier74.add_le_cancel
#print axioms ToeplitzFrontier74.add_lt_cancel
#print axioms ToeplitzFrontier74.gap_exists
#print axioms ToeplitzFrontier74.positive_gap
#print axioms ToeplitzFrontier74.gap_unique
#print axioms ToeplitzFrontier74.lt_iff_gap
#print axioms ToeplitzFrontier74.sum_zero_iff
#print axioms ToeplitzFrontier74.mul_le_left
#print axioms ToeplitzFrontier74.mul_le_right
#print axioms ToeplitzFrontier74.mul_pair_le
#print axioms ToeplitzFrontier74.le_mul_right
#print axioms ToeplitzFrontier74.le_mul_left
#print axioms ToeplitzFrontier74.mul_pos
#print axioms ToeplitzFrontier74.mul_lt_left
#print axioms ToeplitzFrontier74.mul_lt_right
#print axioms ToeplitzFrontier74.mul_pair_lt
#print axioms ToeplitzFrontier74.strict_scale
#print axioms ToeplitzFrontier74.doubled_larger
#print axioms ToeplitzFrontier74.mul_lt_cancel
#print axioms ToeplitzFrontier74.mul_le_cancel
#print axioms ToeplitzFrontier74.mul_eq_cancel
#print axioms ToeplitzFrontier74.product_positive_parts
#print axioms ToeplitzFrontier74.product_zero_iff
#print axioms ToeplitzFrontier74.strict_product_iff
#print axioms ToeplitzFrontier74.product_gap
#print axioms ToeplitzFrontier74.product_one_iff
#print axioms ToeplitzFrontier74.square_mono
#print axioms ToeplitzFrontier74.square_strict
#print axioms ToeplitzFrontier74.square_le_iff
#print axioms ToeplitzFrontier74.square_lt_iff
#print axioms ToeplitzFrontier74.square_injective
#print axioms ToeplitzFrontier74.square_dominates
#print axioms ToeplitzFrontier74.square_grows
#print axioms ToeplitzFrontier74.square_grows_iff
#print axioms ToeplitzFrontier74.square_product
#print axioms ToeplitzFrontier74.rectangle_sum
#print axioms ToeplitzFrontier74.square_expand
#print axioms ToeplitzFrontier74.square_step
#print axioms ToeplitzFrontier74.square_gap
#print axioms ToeplitzFrontier74.square_gap_factor
#print axioms ToeplitzFrontier74.sum_squares_le
#print axioms ToeplitzFrontier74.cross_gap
#print axioms ToeplitzFrontier74.cross_gap_at_least_two
#print axioms ToeplitzFrontier74.cross_gap_iff
#print axioms ToeplitzFrontier74.cross_equality_iff
#print axioms ToeplitzFrontier74.pow2_double
#print axioms ToeplitzFrontier74.pow2_pos
#print axioms ToeplitzFrontier74.pow2_step_strict
#print axioms ToeplitzFrontier74.pow2_mono
#print axioms ToeplitzFrontier74.pow2_strict
#print axioms ToeplitzFrontier74.pow2_le_iff
#print axioms ToeplitzFrontier74.pow2_lt_iff
#print axioms ToeplitzFrontier74.pow2_injective
#print axioms ToeplitzFrontier74.pow2_one_iff
#print axioms ToeplitzFrontier74.pow2_ge_two_iff
#print axioms ToeplitzFrontier74.pow2_add
#print axioms ToeplitzFrontier74.pow2_shift_right
#print axioms ToeplitzFrontier74.pow2_shift_two
#print axioms ToeplitzFrontier74.pow2_twice
#print axioms ToeplitzFrontier74.pow2_fourfold
#print axioms ToeplitzFrontier74.pow2_rect
#print axioms ToeplitzFrontier74.pow2_product_le_iff
#print axioms ToeplitzFrontier74.pow2_product_lt_iff
#print axioms ToeplitzFrontier74.pow2_above_index
#print axioms ToeplitzFrontier74.pow2_above_double
#print axioms ToeplitzFrontier74.pow2_twice_index_bound
#print axioms ToeplitzFrontier74.pow2_sum_bound
#print axioms ToeplitzFrontier74.pow2_sum_strict_iff
#print axioms ToeplitzFrontier74.pow2_sum_equal_iff
#print axioms ToeplitzFrontier74.partialSum
#print axioms ToeplitzFrontier74.prefix_add
#print axioms ToeplitzFrontier74.prefix_scale
#print axioms ToeplitzFrontier74.prefix_concat
#print axioms ToeplitzFrontier74.prefix_compare
#print axioms ToeplitzFrontier74.prefix_congr
#print axioms ToeplitzFrontier74.prefix_const
#print axioms ToeplitzFrontier74.prefix_geometric
#print axioms ToeplitzFrontier74.geometric_interval
#print axioms ToeplitzFrontier74.geometric_tail
#print axioms ToeplitzFrontier74.pow2_increment
#print axioms ToeplitzFrontier74.prefix_pow2_strict
#print axioms ToeplitzFrontier74.prefix_square_indices
#print axioms ToeplitzFrontier74.weight_formula
#print axioms ToeplitzFrontier74.weight_unique
#print axioms ToeplitzFrontier74.weight_split
#print axioms ToeplitzFrontier74.power_le_weight
#print axioms ToeplitzFrontier74.weight_pos
#print axioms ToeplitzFrontier74.index_lt_weight
#print axioms ToeplitzFrontier74.weight_exceeds_power_iff
#print axioms ToeplitzFrontier74.weight_equals_power_iff
#print axioms ToeplitzFrontier74.weight_double_step
#print axioms ToeplitzFrontier74.weight_more_than_double
#print axioms ToeplitzFrontier74.weight_at_most_fourfold
#print axioms ToeplitzFrontier74.weight_step_strict
#print axioms ToeplitzFrontier74.weight_mono
#print axioms ToeplitzFrontier74.weight_strict
#print axioms ToeplitzFrontier74.weight_injective
#print axioms ToeplitzFrontier74.weight_square_upper
#print axioms ToeplitzFrontier74.weight_square_lower
#print axioms ToeplitzFrontier74.weight_shift
#print axioms ToeplitzFrontier74.weight_shift_strict
#print axioms ToeplitzFrontier74.weight_add_symmetric
#print axioms ToeplitzFrontier74.weight_twice
#print axioms ToeplitzFrontier74.weight_increment
#print axioms ToeplitzFrontier74.weight_second_order
#print axioms ToeplitzFrontier74.weight_prefix_identity
#print axioms ToeplitzFrontier74.weight_prefix_gap
#print axioms ToeplitzFrontier74.weight_prefix_strict
#print axioms ToeplitzFrontier74.adjacent_square_gap
#print axioms ToeplitzFrontier74.adjacent_power_balance
#print axioms ToeplitzFrontier74.weight_log_concavity_gap
#print axioms ToeplitzFrontier74.weight_strict_log_concavity
#print axioms ToeplitzFrontier74.linear_quadratic_bound
#print axioms ToeplitzFrontier74.linear_quadratic_iff
#print axioms ToeplitzFrontier74.quadratic_margin
#print axioms ToeplitzFrontier74.quadratic_exact_step
#print axioms ToeplitzFrontier74.pow2_scaled_lt_iff
#print axioms ToeplitzFrontier74.pow2_scaled_le_iff
#print axioms ToeplitzFrontier74.pow2_scaled_eq_iff
#print axioms ToeplitzFrontier74.pow2_scaled_gap
#print axioms ToeplitzFrontier74.pow2_shift_ge_iff
#print axioms ToeplitzFrontier74.pow2_shift_gt_iff
#print axioms ToeplitzFrontier74.pow2_shift_eq_iff
#print axioms ToeplitzFrontier74.two_power_comparisons_iff
#print axioms ToeplitzFrontier74.triple_margin
#print axioms ToeplitzFrontier74.triple_form
#print axioms ToeplitzFrontier74.triple_strict_iff
#print axioms ToeplitzFrontier74.triple_comparisons_iff
#print axioms ToeplitzFrontier74.square_ge_four
#print axioms ToeplitzFrontier74.square_exceeds_two_iff
#print axioms ToeplitzFrontier74.double_square_strict_iff
#print axioms ToeplitzFrontier74.quartic_strict_iff
#print axioms ToeplitzFrontier74.quartic_comparisons_iff
#print axioms ToeplitzFrontier74.scaled_square_factor
#print axioms ToeplitzFrontier74.scaled_quartic_factor
#print axioms ToeplitzFrontier74.scaled_square_doubles
#print axioms ToeplitzFrontier74.scaled_quartic_doubles
#print axioms ToeplitzFrontier74.scaled_quartic_quadruples
#print axioms ToeplitzFrontier74.weight_and_cross_iff
#print axioms ToeplitzFrontier74.windowLength
#print axioms ToeplitzFrontier74.remove_two
#print axioms ToeplitzFrontier74.window_restore
#print axioms ToeplitzFrontier74.window_unique
#print axioms ToeplitzFrontier74.window_strict
#print axioms ToeplitzFrontier74.window_strict_iff
#print axioms ToeplitzFrontier74.window_positive_iff
#print axioms ToeplitzFrontier74.window_exact_gap
#print axioms ToeplitzFrontier74.window_lower_quadratic
#print axioms ToeplitzFrontier74.window_upper_quadratic
#print axioms ToeplitzFrontier74.window_step
#print axioms ToeplitzFrontier74.window_strict_mono
#print axioms ToeplitzFrontier74.equal_parts_of_equal_sums
#print axioms ToeplitzFrontier74.partial_bounded_mono
#print axioms ToeplitzFrontier74.partial_bounded_rigid
#print axioms ToeplitzFrontier74.bitValue
#print axioms ToeplitzFrontier74.bit_order
#print axioms ToeplitzFrontier74.bit_injective
#print axioms ToeplitzFrontier74.rowCount
#print axioms ToeplitzFrontier74.pairCount
#print axioms ToeplitzFrontier74.sound_row_counts
#print axioms ToeplitzFrontier74.sound_count_le
#print axioms ToeplitzFrontier74.exact_from_sound_count
#print axioms ToeplitzFrontier74.sound_omission_strict
#print axioms ToeplitzFrontier74.remove_trailing_sum
#print axioms ToeplitzFrontier74.restore_clipped
#print axioms ToeplitzFrontier74.clipped_zero
#print axioms ToeplitzFrontier74.clipped_zero_iff
#print axioms ToeplitzFrontier74.clipped_budget
#print axioms ToeplitzFrontier74.clipped_le_iff
#print axioms ToeplitzFrontier74.clipped_start_iff
#print axioms ToeplitzFrontier74.missed_start_iff
#print axioms ToeplitzFrontier74.bounded_sum_congr
#print axioms ToeplitzFrontier74.partial_sum_zero_iff
#print axioms ToeplitzFrontier74.missedStarts
#print axioms ToeplitzFrontier74.missed_starts_zero_iff
#print axioms ToeplitzFrontier74.missed_starts_concat
#print axioms ToeplitzFrontier74.missed_starts_nonincreasing
#print axioms ToeplitzFrontier74.interval_capacity
#print axioms ToeplitzFrontier74.unavoidable_misses
#print axioms ToeplitzFrontier74.capacity_exact_when_long
#print axioms ToeplitzFrontier74.capacity_exact_when_short
#print axioms ToeplitzFrontier74.adjacentSizes
#print axioms ToeplitzFrontier74.balanced_profile
#print axioms ToeplitzFrontier74.balanced_minimizes_misses
#print axioms ToeplitzFrontier74.two_span_capacity
#print axioms ToeplitzFrontier74.mandatory_check_cap
#print axioms ToeplitzFrontier74.long_span_capacity
#print axioms ToeplitzFrontier74.guardedMisses
#print axioms ToeplitzFrontier74.guarded_long_block
#print axioms ToeplitzFrontier74.guarded_short_block
#print axioms ToeplitzFrontier74.guarded_formula
#print axioms ToeplitzFrontier74.guarded_lower_bound
#print axioms ToeplitzFrontier74.guarded_attainment
#print axioms ToeplitzFrontier74.guarded_simultaneous_optimum
#print axioms ToeplitzFrontier74.guarded_zero_iff
#print axioms ToeplitzFrontier74.guaranteed_at
#print axioms ToeplitzFrontier74.shorter_cannot_guarantee
#print axioms ToeplitzFrontier74.euclidean_certificate
#print axioms ToeplitzFrontier74.certificate_positive
#print axioms ToeplitzFrontier74.extraUnit
#print axioms ToeplitzFrontier74.extra_unit_le_one
#print axioms ToeplitzFrontier74.extra_units_sum
#print axioms ToeplitzFrontier74.allocatedDistance
#print axioms ToeplitzFrontier74.allocated_distance_balanced
#print axioms ToeplitzFrontier74.allocated_distance_sum
#print axioms ToeplitzFrontier74.balanced_span_exists
#print axioms ToeplitzFrontier74.guarded_design_exists
#print axioms ToeplitzFrontier74.sum_transpose
#print axioms ToeplitzFrontier74.exposure
#print axioms ToeplitzFrontier74.exposure_budget
#print axioms ToeplitzFrontier74.some_small_or_all_large
#print axioms ToeplitzFrontier74.singleton_minimum_bound
#print axioms ToeplitzFrontier74.uniformity_necessary
#print axioms ToeplitzFrontier74.markHit
#print axioms ToeplitzFrontier74.markMiss
#print axioms ToeplitzFrontier74.exhaustive_mark
#print axioms ToeplitzFrontier74.mark_hit_one
#print axioms ToeplitzFrontier74.mark_hit_le_load
#print axioms ToeplitzFrontier74.mark_miss_one_iff
#print axioms ToeplitzFrontier74.mark_miss_zero
#print axioms ToeplitzFrontier74.blockLoad
#print axioms ToeplitzFrontier74.hitPhases
#print axioms ToeplitzFrontier74.missPhases
#print axioms ToeplitzFrontier74.phase_partition
#print axioms ToeplitzFrontier74.phase_hits_bounded
#print axioms ToeplitzFrontier74.load_from_marginals
#print axioms ToeplitzFrontier74.equal_exposure_block_ceiling
#print axioms ToeplitzFrontier74.turnIndex
#print axioms ToeplitzFrontier74.rotatedChecks
#print axioms ToeplitzFrontier74.turn_before
#print axioms ToeplitzFrontier74.turn_after
#print axioms ToeplitzFrontier74.turn_swap
#print axioms ToeplitzFrontier74.sum_after_turn
#print axioms ToeplitzFrontier74.rotated_row_count
#print axioms ToeplitzFrontier74.uniform_by_rotation
#print axioms ToeplitzFrontier74.uniform_is_attainable
#print axioms ToeplitzFrontier74.markedEnds
#print axioms ToeplitzFrontier74.partial_sum_mono
#print axioms ToeplitzFrontier74.local_offset_in_range
#print axioms ToeplitzFrontier74.sum_by_distances
#print axioms ToeplitzFrontier74.bit_zero_iff
#print axioms ToeplitzFrontier74.zero_load_iff
#print axioms ToeplitzFrontier74.rotated_inside_distance
#print axioms ToeplitzFrontier74.missed_inside_distance_iff
#print axioms ToeplitzFrontier74.miss_bit_inside_distance
#print axioms ToeplitzFrontier74.phase_misses_at_origin
#print axioms ToeplitzFrontier74.turn_composes
#print axioms ToeplitzFrontier74.rotated_load_shift
#print axioms ToeplitzFrontier74.phase_misses_all_starts
#print axioms ToeplitzFrontier74.rotated_miss_formula
#print axioms ToeplitzFrontier74.rotated_hit_formula
#print axioms ToeplitzFrontier74.canonicalPattern
#print axioms ToeplitzFrontier74.canonical_pattern_marks
#print axioms ToeplitzFrontier74.marked_pattern_exists
#print axioms ToeplitzFrontier74.one_position_hits
#print axioms ToeplitzFrontier74.marked_budget
#print axioms ToeplitzFrontier74.rotated_blocks_optimal
#print axioms ToeplitzFrontier74.fair_block_design_exists
#print axioms ToeplitzFrontier74.splitMisses
#print axioms ToeplitzFrontier74.split_swap
#print axioms ToeplitzFrontier74.split_at_fixed_budget
#print axioms ToeplitzFrontier74.split_attained
#print axioms ToeplitzFrontier74.split_construction
#print axioms ToeplitzFrontier74.split_global_bound
#print axioms ToeplitzFrontier74.split_global_equality
#print axioms ToeplitzFrontier74.move_toward_ratio
#print axioms ToeplitzFrontier74.move_toward_ratio_right
#print axioms ToeplitzFrontier74.opposite_count_bound
#print axioms ToeplitzFrontier74.exact_ratio_minimizes
#print axioms ToeplitzFrontier74.adjacent_split_envelope
#print axioms ToeplitzFrontier74.two_candidate_coverage
#print axioms ToeplitzFrontier74.conflicting_lengths
#print axioms ToeplitzFrontier74.conflicting_values_attainable
#print axioms ToeplitzFrontier74.adjacent_empty
#print axioms ToeplitzFrontier74.adjacent_extend
#print axioms ToeplitzFrontier74.distance_partition
#print axioms ToeplitzFrontier74.marked_position_iff
#print axioms ToeplitzFrontier74.fixed_certificate
#print axioms ToeplitzFrontier74.phase_certificate
#print axioms ToeplitzFrontier74.soundReport
#print axioms ToeplitzFrontier74.sampledAgreement
#print axioms ToeplitzFrontier74.deficitInterval
#print axioms ToeplitzFrontier74.row_agreement_iff_count
#print axioms ToeplitzFrontier74.deficient_selected_rejected
#print axioms ToeplitzFrontier74.passed_interval_iff
#print axioms ToeplitzFrontier74.passed_interval_load_iff
#print axioms ToeplitzFrontier74.verdict_mark
#print axioms ToeplitzFrontier74.silent_phase_count
#print axioms ToeplitzFrontier74.mandatory_fault_never_passes
#print axioms ToeplitzFrontier74.checksAtBoundaries
#print axioms ToeplitzFrontier74.noInteriorChecks
#print axioms ToeplitzFrontier74.checksEveryBlock
#print axioms ToeplitzFrontier74.gap_guarantees_detection
#print axioms ToeplitzFrontier74.exact_block_guarantee
#print axioms ToeplitzFrontier74.checked_interval_cannot_pass
#print axioms ToeplitzFrontier74.checksAcross
#print axioms ToeplitzFrontier74.untestedPositions
#print axioms ToeplitzFrontier74.positive_sum_witness
#print axioms ToeplitzFrontier74.mark_miss_vanishes
#print axioms ToeplitzFrontier74.full_position_coverage_iff
#print axioms ToeplitzFrontier74.every_position_selected
#print axioms ToeplitzFrontier74.repeated_agreement_exact
#print axioms ToeplitzFrontier74.total_test_budget
#print axioms ToeplitzFrontier74.unavoidable_untested
#print axioms ToeplitzFrontier74.full_coverage_requires_budget
#print axioms ToeplitzFrontier74.rotation_phase_position_swap
#print axioms ToeplitzFrontier74.rotation_untested_identity
#print axioms ToeplitzFrontier74.rotation_untested_exact
#print axioms ToeplitzFrontier74.rotation_full_coverage_iff
#print axioms ToeplitzFrontier74.rotation_prefix_optimal
#print axioms ToeplitzFrontier74.equal_exposure_limit
#print axioms ToeplitzFrontier74.detectsBlock
#print axioms ToeplitzFrontier74.retainsDetections
#print axioms ToeplitzFrontier74.detects_singleton_iff
#print axioms ToeplitzFrontier74.retains_iff_subset
#print axioms ToeplitzFrontier74.retention_same_budget
#print axioms ToeplitzFrontier74.detects_when_retained
#print axioms ToeplitzFrontier74.local_addition_necessary
#print axioms ToeplitzFrontier74.local_addition_from_gaps
#print axioms ToeplitzFrontier74.local_addition_attained
#print axioms ToeplitzFrontier74.sharpSubdivisions
#print axioms ToeplitzFrontier74.subdivisions_empty
#print axioms ToeplitzFrontier74.subdivisions_extend
#print axioms ToeplitzFrontier74.retained_budget_minimum
#print axioms ToeplitzFrontier74.retained_budget_unique_counts
#print axioms ToeplitzFrontier74.retained_optimal_curve
#print axioms ToeplitzFrontier74.rowKey
#print axioms ToeplitzFrontier74.row_key_before_next
#print axioms ToeplitzFrontier74.row_key_higher_row
#print axioms ToeplitzFrontier74.row_key_bound
#print axioms ToeplitzFrontier74.row_key_equal_iff
#print axioms ToeplitzFrontier74.row_key_order_iff
#print axioms ToeplitzFrontier74.littleWord
#print axioms ToeplitzFrontier74.packed_word_bound
#print axioms ToeplitzFrontier74.packed_word_unique
#print axioms ToeplitzFrontier74.word_decomposition
#print axioms ToeplitzFrontier74.little_endian_order_witness
#print axioms ToeplitzFrontier74.coordinate_fields_unique
#print axioms ToeplitzFrontier74.frame_decomposition
#print axioms ToeplitzFrontier74.frame_boundaries_unique
#print axioms ToeplitzFrontier74.complete_frame_iff
#print axioms ToeplitzFrontier74.orderedEdges
#print axioms ToeplitzFrontier74.separatedAt
#print axioms ToeplitzFrontier74.strictlyOrdered
#print axioms ToeplitzFrontier74.empty_edges
#print axioms ToeplitzFrontier74.order_from_edges
#print axioms ToeplitzFrontier74.edges_from_order
#print axioms ToeplitzFrontier74.left_edges
#print axioms ToeplitzFrontier74.right_edges
#print axioms ToeplitzFrontier74.middle_edge
#print axioms ToeplitzFrontier74.append_edges
#print axioms ToeplitzFrontier74.edges_split_iff
#print axioms ToeplitzFrontier74.sameIndex
#print axioms ToeplitzFrontier74.same_index_diag
#print axioms ToeplitzFrontier74.same_index_off
#print axioms ToeplitzFrontier74.same_index_positive
#print axioms ToeplitzFrontier74.same_index_sum
#print axioms ToeplitzFrontier74.occurrences
#print axioms ToeplitzFrontier74.occurrence_witness
#print axioms ToeplitzFrontier74.no_occurrence
#print axioms ToeplitzFrontier74.ordered_key_injective
#print axioms ToeplitzFrontier74.ordered_occurrence_one
#print axioms ToeplitzFrontier74.ordered_occurrences_bounded
#print axioms ToeplitzFrontier74.emittedKey
#print axioms ToeplitzFrontier74.cellMultiplicity
#print axioms ToeplitzFrontier74.streamSupported
#print axioms ToeplitzFrontier74.delta_product
#print axioms ToeplitzFrontier74.single_row_contribution
#print axioms ToeplitzFrontier74.occurrence_row_sum
#print axioms ToeplitzFrontier74.multiplicity_conservation
#print axioms ToeplitzFrontier74.emitted_hit_supported
#print axioms ToeplitzFrontier74.emitted_dominated
#print axioms ToeplitzFrontier74.exact_emitted_multiplicities
#print axioms ToeplitzFrontier74.two_piece_exact
#print axioms ToeplitzFrontier74.wordAt
#print axioms ToeplitzFrontier74.decodedRow
#print axioms ToeplitzFrontier74.decodedCol
#print axioms ToeplitzFrontier74.byteRange
#print axioms ToeplitzFrontier74.residual_transition
#print axioms ToeplitzFrontier74.residual_deterministic
#print axioms ToeplitzFrontier74.residual_two_reads
#print axioms ToeplitzFrontier74.frame_byte_in_bounds
#print axioms ToeplitzFrontier74.decoded_row_bound
#print axioms ToeplitzFrontier74.decoded_col_bound
#print axioms ToeplitzFrontier74.frame_fields_equal
#print axioms ToeplitzFrontier74.word_bytes_equal
#print axioms ToeplitzFrontier74.byte_of_same_fields
#print axioms ToeplitzFrontier74.frames_equal_iff
#print axioms ToeplitzFrontier74.accepted_frame_complete
#print axioms ToeplitzFrontier74.firstIssue
#print axioms ToeplitzFrontier74.issueJoin
#print axioms ToeplitzFrontier74.issue_join_assoc
#print axioms ToeplitzFrontier74.issue_join_left_empty
#print axioms ToeplitzFrontier74.issue_join_right_empty
#print axioms ToeplitzFrontier74.first_issue_unique
#print axioms ToeplitzFrontier74.clean_prefix_append
#print axioms ToeplitzFrontier74.first_issue_combines
#print axioms ToeplitzFrontier74.ordered_reflects_lt
#print axioms ToeplitzFrontier74.embedsInto
#print axioms ToeplitzFrontier74.ordered_witness_index
#print axioms ToeplitzFrontier74.mutual_ordered_unique
#print axioms ToeplitzFrontier74.supported_stream_embeds
#print axioms ToeplitzFrontier74.canonical_keys
#print axioms ToeplitzFrontier74.canonical_frame_bytes
#print axioms ToeplitzFrontier74.firstTwoColumns
#print axioms ToeplitzFrontier74.oneRow
#print axioms ToeplitzFrontier74.skipsMiddle
#print axioms ToeplitzFrontier74.duplicate_supported
#print axioms ToeplitzFrontier74.duplicate_count_exact
#print axioms ToeplitzFrontier74.singleton_piece_order
#print axioms ToeplitzFrontier74.duplicate_seam_counterexample
#print axioms ToeplitzFrontier74.duplicate_false_multiplicity
#print axioms ToeplitzFrontier74.ordered_unsupported_counterexample
#print axioms ToeplitzFrontier74.declared_only_counterexample
#print axioms ToeplitzFrontier74.canonicalReport
#print axioms ToeplitzFrontier74.ordered_edges_transfer
#print axioms ToeplitzFrontier74.stream_transfer
#print axioms ToeplitzFrontier74.canonical_transfer
#print axioms ToeplitzFrontier74.accepted_iff_canonical_bytes
#print axioms ToeplitzFrontier74.canonical_split_iff
#print axioms ToeplitzFrontier74.ordered_tree_shape_independent
#print axioms ToeplitzFrontier74.aligned_two_reads
#print axioms Round74Target.frontier_ring_linear_sub_coalescence_window
#print axioms Round74Target.parallel_chunked_3zone_overlap_and_space_bound
#print axioms Round74Target.composed_window_limited_reduction_beats_both
#print axioms Round74Target.macro_tiled_r_quarter_beats_scattered_and_indep
#print axioms Round74Target.invariant_tower_weight_and_2d_box_optimality
