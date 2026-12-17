/- Natural numbers, finite sums and integer intervals.
   The five statements in Round73Target use the supplied declarations. -/

namespace Round73Target

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

end Round73Target

namespace Arithmetic73

theorem group (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    calc
      (a * b) * (c + 1) = (a * b) * c + a * b := rfl
      _ = a * (b * c) + a * b := congrArg (fun t => t + a * b) ih
      _ = a * (b * c + b) := (Nat.mul_add a (b * c) b).symm
      _ = a * (b * (c + 1)) := rfl

theorem collect (a b c : Nat) : (a + b) * c = a * c + b * c := by
  calc
    (a + b) * c = c * (a + b) := Nat.mul_comm _ _
    _ = c * a + c * b := Nat.mul_add _ _ _
    _ = a * c + c * b := congrArg (· + c * b) (Nat.mul_comm c a)
    _ = a * c + b * c := congrArg (a * c + ·) (Nat.mul_comm c b)

theorem exchange (a b c : Nat) : (a * b) * c = (a * c) * b := by
  calc
    (a * b) * c = a * (b * c) := group _ _ _
    _ = a * (c * b) := congrArg (a * ·) (Nat.mul_comm b c)
    _ = (a * c) * b := (group _ _ _).symm

theorem moveLeft (a b c : Nat) : a * (b * c) = b * (a * c) := by
  calc
    a * (b * c) = (a * b) * c := (group _ _ _).symm
    _ = (b * a) * c := congrArg (· * c) (Nat.mul_comm a b)
    _ = b * (a * c) := group _ _ _

theorem rectangle (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  calc
    a * b * (c * d) = (a * b * c) * d := (group _ _ _).symm
    _ = (a * c * b) * d := congrArg (· * d) (exchange a b c)
    _ = a * c * (b * d) := group _ _ _

theorem addReflect {a b m : Nat} (h : m + a ≤ m + b) : a ≤ b :=
  Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge h (Nat.add_lt_add_left lt m))

theorem cancelLeft {a b m : Nat} (h : m + a = m + b) : a = b :=
  Nat.le_antisymm (addReflect (Nat.le_of_eq h)) (addReflect (Nat.le_of_eq h.symm))

theorem cancelRight {a b m : Nat} (h : a + m = b + m) : a = b :=
  cancelLeft ((Nat.add_comm m a).trans (h.trans (Nat.add_comm b m)))

theorem strictReflect {a b m : Nat} (h : a * m < b * m) : a < b :=
  Nat.lt_of_not_ge (fun le => Nat.not_lt_of_ge (Nat.mul_le_mul_right m le) h)

theorem mulCancel {a b m : Nat} (hm : 0 < m) (h : a * m = b * m) : a = b :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h) hm)
    (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h.symm) hm)

theorem squareStrict {a b : Nat} (lt : a < b) : a * a < b * b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt lt))
    (Nat.mul_lt_mul_of_pos_left lt (Nat.lt_of_le_of_lt (Nat.zero_le a) lt))

theorem squareOrder {a b : Nat} : a * a ≤ b * b ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge h (squareStrict lt)),
   fun h => Nat.mul_le_mul h h⟩

theorem squareUnique {a b : Nat} (eq : a * a = b * b) : a = b :=
  Nat.le_antisymm (squareOrder.mp (Nat.le_of_eq eq)) (squareOrder.mp (Nat.le_of_eq eq.symm))

theorem extendRight {a b : Nat} (h : a ≤ b) (c : Nat) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_right b c)

end Arithmetic73

open Arithmetic73
open Round73Target

namespace Doubling73

theorem positive (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos 1) ih

theorem next (n : Nat) : pow2 (n + 1) = pow2 n + pow2 n := Nat.two_mul _

theorem grows (n : Nat) : pow2 n < pow2 (n + 1) := by
  rw [next]
  exact Nat.lt_add_of_pos_right (positive n)

theorem mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_of_lt (grows _))

theorem strict {a b : Nat} (h : a < b) : pow2 a < pow2 b :=
  Nat.lt_of_lt_of_le (grows a) (mono h)

theorem order {a b : Nat} : pow2 a ≤ pow2 b ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge h (strict lt)), mono⟩

theorem strictOrder {a b : Nat} : pow2 a < pow2 b ↔ a < b :=
  ⟨fun h => Nat.lt_of_not_ge (fun le => Nat.not_lt_of_ge (mono le) h), strict⟩

theorem unique {a b : Nat} (h : pow2 a = pow2 b) : a = b :=
  Nat.le_antisymm (order.mp (Nat.le_of_eq h)) (order.mp (Nat.le_of_eq h.symm))

theorem sum (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih =>
    calc
      pow2 (a + (b + 1)) = 2 * pow2 (a + b) := rfl
      _ = 2 * (pow2 a * pow2 b) := congrArg (2 * ·) ih
      _ = pow2 a * (2 * pow2 b) := moveLeft _ _ _
      _ = pow2 a * pow2 (b + 1) := rfl

theorem square (n : Nat) : pow2 (2 * n) = pow2 n * pow2 n := by
  rw [Nat.two_mul, sum]

theorem lowerLinear (n : Nat) : n + 1 ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.lt_of_le_of_lt ih (grows n)

theorem factor {a b : Nat} (h : a ≤ b) : ∃ k : Nat, pow2 b = pow2 a * pow2 k := by
  obtain ⟨k, e⟩ := Nat.le.dest h
  exact ⟨k, (congrArg pow2 e.symm).trans (sum a k)⟩

theorem adjacent (a b c : Nat) :
    pow2 (a + (b + c)) = pow2 (a + b) * pow2 c :=
  (congrArg pow2 (Nat.add_assoc a b c).symm).trans (sum _ _)

theorem dyadicSquareOrder {n a : Nat} : pow2 n ≤ pow2 a * pow2 a ↔ n ≤ 2 * a := by
  rw [← square]
  exact order

theorem fourfold (k : Nat) : pow2 (2 * k) * pow2 (2 * k) = pow2 (4 * k) :=
  (sum _ _).symm.trans (congrArg pow2 (collect 2 2 k).symm)

theorem fifth (k : Nat) : 2 * pow2 (5 * k) = (2 * pow2 k) * pow2 (4 * k) := by
  calc
    2 * pow2 (5 * k) = 2 * pow2 (4 * k + k) :=
      congrArg (fun m => 2 * pow2 m) (Nat.succ_mul 4 k)
    _ = 2 * (pow2 (4 * k) * pow2 k) := congrArg (2 * ·) (sum _ _)
    _ = 2 * (pow2 k * pow2 (4 * k)) := congrArg (2 * ·) (Nat.mul_comm _ _)
    _ = (2 * pow2 k) * pow2 (4 * k) := (group _ _ _).symm

theorem sixfoldBound {u v : Nat} (h : v ≤ u) :
    (u + v) + 2 * (u + u) ≤ 6 * u := by
  calc
    (u + v) + 2 * (u + u) ≤ (u + u) + 2 * (u + u) :=
      Nat.add_le_add_right (Nat.add_le_add_left h u) _
    _ = 2 * u + 2 * (2 * u) := by rw [Nat.two_mul u]
    _ = 2 * u + (2 * 2) * u := congrArg (2 * u + ·) (group 2 2 u).symm
    _ = 6 * u := (collect 2 4 u).symm

end Doubling73

namespace Round73Target

theorem shannon_kingman_pigeonhole_duality
    (S_L W_L C_dom D_rep : Nat)
    (hpig : D_rep * C_dom ≤ S_L * S_L) :
    (C_dom * (W_L * W_L)) * D_rep ≤ (S_L * W_L) * (S_L * W_L) := by
  calc
    (C_dom * (W_L * W_L)) * D_rep = (C_dom * D_rep) * (W_L * W_L) := exchange _ _ _
    _ = (D_rep * C_dom) * (W_L * W_L) :=
      congrArg (· * (W_L * W_L)) (Nat.mul_comm C_dom D_rep)
    _ ≤ (S_L * S_L) * (W_L * W_L) := Nat.mul_le_mul_right _ hpig
    _ = (S_L * W_L) * (S_L * W_L) := rectangle _ _ _ _

theorem toeplitz_kingman_composed_improves_both
    (rem a r_half m : Nat)
    (ha : 1 ≤ a)
    (hr : 1 ≤ r_half)
    (hm : 1 ≤ m) :
    rem * m < (rem + r_half) * m ∧ rem * m < (rem + 2 * a) * m := by
  exact ⟨Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right hr) hm,
         Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 1) ha)) hm⟩

theorem three_zone_overlap_arbitrary_subhalf_memory
    (base delta : Nat) (hdelta : 1 ≤ delta) :
    pow2 base < pow2 (base + delta) ∧
    pow2 (base + (delta + delta)) = pow2 (base + delta) * pow2 delta := by
  exact ⟨Doubling73.strict (Nat.lt_add_of_pos_right hdelta), Doubling73.adjacent _ _ _⟩

theorem nested_1d_dual_arm_radical_sub_sqrt_dD
    (k : Nat) (hk : 3 ≤ k) :
    (pow2 (4 * k) + pow2 (2 * k)) + 2 * (pow2 (4 * k) + pow2 (2 * k) * pow2 (2 * k)) <
      2 * pow2 (5 * k) := by
  rw [Doubling73.fourfold, Doubling73.fifth]
  have h : 2 * k ≤ 4 * k := Nat.mul_le_mul_right k (Nat.le.step (Nat.le.step (Nat.le_refl 2)))
  have h6 : 6 < 2 * pow2 k :=
    Nat.lt_of_lt_of_le (show 6 < 2 * pow2 3 from by decide)
      (Nat.mul_le_mul_left 2 (Doubling73.mono hk))
  exact Nat.lt_of_le_of_lt (Doubling73.sixfoldBound (Doubling73.mono h))
    (Nat.mul_lt_mul_of_pos_right h6 (Doubling73.positive _))

theorem shared_lower_tower_multipanel_sqrt_R_speedup
    (r_sqrt W : Nat) (hr : 3 ≤ r_sqrt) (hW : 1 ≤ W) :
    (2 * r_sqrt) * W < (r_sqrt * r_sqrt) * W := by
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right hr (Nat.lt_of_le_of_lt (Nat.zero_le 2) hr)) hW

end Round73Target

#print axioms Round73Target.shannon_kingman_pigeonhole_duality
#print axioms Round73Target.toeplitz_kingman_composed_improves_both
#print axioms Round73Target.three_zone_overlap_arbitrary_subhalf_memory
#print axioms Round73Target.nested_1d_dual_arm_radical_sub_sqrt_dD
#print axioms Round73Target.shared_lower_tower_multipanel_sqrt_R_speedup

/- Entries of a finite list describe counts in labelled boxes.
   Empty lists and zero bounds are included. -/
namespace Occupancy73

def mass : List Nat → Nat
  | [] => 0
  | x :: xs => mass xs + x

def Lower (k : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => k ≤ x ∧ Lower k xs

def Upper (k : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ k ∧ Upper k xs

def Below (k : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => x < k ∨ Below k xs

def Above (k : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => k < x ∨ Above k xs

def Flat (k : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x = k ∧ Flat k xs

def uniformCounts (k : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => k :: uniformCounts k n

theorem appendMass (xs ys : List Nat) : mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    exact (congrArg (· + x) ih).trans (Nat.add_right_comm (mass xs) (mass ys) x)

theorem lowerSum (k : Nat) (xs : List Nat) (h : Lower k xs) : k * xs.length ≤ mass xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (ih h.2) h.1

theorem upperSum (k : Nat) (xs : List Nat) (h : Upper k xs) : mass xs ≤ k * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (ih h.2) h.1

theorem lowerOrBelow (k : Nat) (xs : List Nat) : Lower k xs ∨ Below k xs := by
  induction xs with
  | nil => exact .inl True.intro
  | cons x xs ih =>
    cases Nat.lt_or_ge x k with
    | inl lt => exact .inr (.inl lt)
    | inr le =>
      cases ih with
      | inl h => exact .inl ⟨le, h⟩
      | inr h => exact .inr (.inr h)

theorem upperOrAbove (k : Nat) (xs : List Nat) : Upper k xs ∨ Above k xs := by
  induction xs with
  | nil => exact .inl True.intro
  | cons x xs ih =>
    cases Nat.lt_or_ge k x with
    | inl lt => exact .inr (.inl lt)
    | inr le =>
      cases ih with
      | inl h => exact .inl ⟨le, h⟩
      | inr h => exact .inr (.inr h)

theorem pigeonhole (k : Nat) (xs : List Nat) (h : k * xs.length < mass xs) :
    Above k xs := by
  cases upperOrAbove k xs with
  | inl cap => exact False.elim (Nat.not_lt_of_ge (upperSum _ _ cap) h)
  | inr witness => exact witness

theorem shortfall (k : Nat) (xs : List Nat) (h : mass xs < k * xs.length) :
    Below k xs := by
  cases lowerOrBelow k xs with
  | inl floor => exact False.elim (Nat.not_lt_of_ge (lowerSum _ _ floor) h)
  | inr witness => exact witness

theorem lowerStrict (k : Nat) (xs : List Nat) (h : Lower k xs) (more : Above k xs) :
    k * xs.length < mass xs := by
  induction xs with
  | nil => exact False.elim more
  | cons x xs ih =>
    cases more with
    | inl lt =>
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (lowerSum _ _ h.2) k)
        (Nat.add_lt_add_left lt _)
    | inr rest =>
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (ih h.2 rest) k)
        (Nat.add_le_add_left h.1 _)

theorem upperStrict (k : Nat) (xs : List Nat) (h : Upper k xs) (less : Below k xs) :
    mass xs < k * xs.length := by
  induction xs with
  | nil => exact False.elim less
  | cons x xs ih =>
    cases less with
    | inl lt =>
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _)
        (Nat.add_le_add_right (upperSum _ _ h.2) k)
    | inr rest =>
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h.1 _)
        (Nat.add_lt_add_right (ih h.2 rest) k)

theorem flatBounds (k : Nat) (xs : List Nat) :
    Flat k xs ↔ Lower k xs ∧ Upper k xs := by
  induction xs with
  | nil => exact ⟨fun _ => ⟨True.intro, True.intro⟩, fun _ => True.intro⟩
  | cons x xs ih =>
    constructor
    · intro h
      have tail := ih.mp h.2
      exact ⟨⟨Nat.le_of_eq h.1.symm, tail.1⟩, ⟨Nat.le_of_eq h.1, tail.2⟩⟩
    · intro h
      exact ⟨Nat.le_antisymm h.2.1 h.1.1, ih.mpr ⟨h.1.2, h.2.2⟩⟩

theorem flatSum (k : Nat) (xs : List Nat) (flat : Flat k xs) : mass xs = k * xs.length := by
  have both := (flatBounds k xs).mp flat
  exact Nat.le_antisymm (upperSum _ _ both.2) (lowerSum _ _ both.1)

theorem tightLower (k : Nat) (xs : List Nat) (floor : Lower k xs) :
    mass xs ≤ k * xs.length ↔ Flat k xs := by
  constructor
  · intro le
    cases upperOrAbove k xs with
    | inl cap => exact (flatBounds _ _).mpr ⟨floor, cap⟩
    | inr more => exact False.elim (Nat.not_lt_of_ge le (lowerStrict k xs floor more))
  · exact fun h => Nat.le_of_eq (flatSum _ _ h)

theorem tightUpper (k : Nat) (xs : List Nat) (cap : Upper k xs) :
    k * xs.length ≤ mass xs ↔ Flat k xs := by
  constructor
  · intro le
    cases lowerOrBelow k xs with
    | inl floor => exact (flatBounds _ _).mpr ⟨floor, cap⟩
    | inr less => exact False.elim (Nat.not_lt_of_ge le (upperStrict k xs cap less))
  · exact fun h => Nat.le_of_eq (flatSum _ _ h).symm

theorem deviationsBalance (k : Nat) (xs : List Nat) (h : mass xs = k * xs.length) :
    Below k xs ↔ Above k xs := by
  constructor
  · intro less
    cases upperOrAbove k xs with
    | inl cap => exact False.elim (Nat.ne_of_lt (upperStrict _ _ cap less) h)
    | inr more => exact more
  · intro more
    cases lowerOrBelow k xs with
    | inl floor => exact False.elim (Nat.ne_of_lt (lowerStrict _ _ floor more) h.symm)
    | inr less => exact less

theorem uniformCountsLength (k c : Nat) : (uniformCounts k c).length = c := by
  induction c with
  | zero => rfl
  | succ c ih => exact congrArg Nat.succ ih

theorem uniformCountsFlat (k c : Nat) : Flat k (uniformCounts k c) := by
  induction c with
  | zero => exact True.intro
  | succ c ih => exact ⟨rfl, ih⟩

theorem uniformCountsMass (k c : Nat) : mass (uniformCounts k c) = k * c :=
  (flatSum _ _ (uniformCountsFlat k c)).trans (congrArg (k * ·) (uniformCountsLength _ _))

theorem flatUnique (k : Nat) (xs : List Nat) (h : Flat k xs) : xs = uniformCounts k xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (congrArg (fun y => y :: xs) h.1).trans (congrArg (List.cons k) (ih h.2))

theorem feasible (d c budget : Nat) :
    (∃ xs : List Nat, xs.length = c ∧ Lower d xs ∧ mass xs ≤ budget) ↔ d * c ≤ budget := by
  constructor
  · intro h
    obtain ⟨xs, len, floor, cap⟩ := h
    exact Nat.le_trans (Nat.le_of_eq (congrArg (d * ·) len.symm))
      (Nat.le_trans (lowerSum d xs floor) cap)
  · intro bound
    exact ⟨uniformCounts d c, uniformCountsLength _ _, ((flatBounds _ _).mp (uniformCountsFlat _ _)).1,
       Nat.le_trans (Nat.le_of_eq (uniformCountsMass _ _)) bound⟩

theorem fullBoxes (d : Nat) (xs : List Nat) (h : Lower d xs) (cap : mass xs ≤ d * xs.length) :
    xs = uniformCounts d xs.length := flatUnique _ _ ((tightLower _ _ h).mp cap)

theorem someEmpty (xs : List Nat) (h : mass xs < xs.length) : Below 1 xs := by
  have e : 1 * xs.length = xs.length := (Nat.mul_comm _ _).trans (Nat.mul_one _)
  exact shortfall _ _ (Nat.lt_of_lt_of_le h (Nat.le_of_eq e.symm))

end Occupancy73

/- A rational weight a/b is kept in cross multiplied form throughout.
   For b positive the inequality is the square of the corresponding
   nonnegative square root inequality. -/
namespace Squares73

def Weighted (n size a b : Nat) : Prop := pow2 n * b ≤ size * size * a

theorem normalize (c d w : Nat) : (c * (w * w)) * d = (d * c) * (w * w) :=
  (exchange _ _ _).trans (congrArg (· * (w * w)) (Nat.mul_comm _ _))

theorem unscale {s w c d : Nat} (hw : 0 < w) :
    (c * (w * w)) * d ≤ (s * w) * (s * w) ↔ d * c ≤ s * s := by
  constructor
  · intro h
    have scaled := Nat.le_trans (Nat.le_of_eq (normalize c d w).symm)
      (Nat.le_trans h (Nat.le_of_eq (rectangle s w s w)))
    exact Nat.le_of_mul_le_mul_right scaled (Nat.mul_pos hw hw)
  · exact Round73Target.shannon_kingman_pigeonhole_duality _ _ _ _

theorem strictScale {s w c d : Nat} (hw : 0 < w) :
    (c * (w * w)) * d < (s * w) * (s * w) ↔ d * c < s * s := by
  rw [normalize, rectangle s w s w]
  exact ⟨strictReflect, fun h => Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hw hw)⟩

theorem exactScale {s w c d : Nat} (hw : 0 < w) :
    (c * (w * w)) * d = (s * w) * (s * w) ↔ d * c = s * s := by
  rw [normalize, rectangle s w s w]
  exact ⟨mulCancel (Nat.mul_pos hw hw), fun h => congrArg (· * (w * w)) h⟩

theorem fromCounts (s w d : Nat) (xs : List Nat)
    (lower : Occupancy73.Lower d xs) (cap : Occupancy73.mass xs ≤ s * s) :
    xs.length * (w * w) * d ≤ (s * w) * (s * w) :=
  Round73Target.shannon_kingman_pigeonhole_duality _ _ _ _
    (Nat.le_trans (Occupancy73.lowerSum _ _ lower) cap)

theorem equalityProfile (s w d : Nat) (xs : List Nat)
    (hw : 0 < w) (lower : Occupancy73.Lower d xs) (cap : Occupancy73.mass xs ≤ s * s)
    (eq : xs.length * (w * w) * d = (s * w) * (s * w)) :
    xs = Occupancy73.uniformCounts d xs.length ∧ Occupancy73.mass xs = s * s := by
  have fill := (exactScale hw).mp eq
  have tight := Nat.le_trans cap (Nat.le_of_eq fill.symm)
  exact ⟨Occupancy73.fullBoxes d xs lower tight,
    Nat.le_antisymm cap (Nat.le_trans (Nat.le_of_eq fill.symm) (Occupancy73.lowerSum _ _ lower))⟩

theorem weightBound {volume size d a b : Nat}
    (boxes : volume * d ≤ size * size) (weight : b ≤ d * a) :
    volume * b ≤ size * size * a := by
  calc
    volume * b ≤ volume * (d * a) := Nat.mul_le_mul_left _ weight
    _ = volume * d * a := (group _ _ _).symm
    _ ≤ size * size * a := Nat.mul_le_mul_right _ boxes

theorem strictWeight {n size d a b : Nat}
    (boxes : pow2 n * d ≤ size * size) (weight : b < d * a) :
    pow2 n * b < size * size * a := by
  calc
    pow2 n * b < pow2 n * (d * a) := Nat.mul_lt_mul_of_pos_left weight (Doubling73.positive _)
    _ = pow2 n * d * a := (group _ _ _).symm
    _ ≤ size * size * a := Nat.mul_le_mul_right _ boxes

theorem scaledWeight {s w c d n a b : Nat}
    (vol : c * (w * w) = pow2 n) (count : d * c ≤ s * s) (weight : b ≤ d * a) :
    Weighted n (s * w) a b := by
  have boxes := Round73Target.shannon_kingman_pigeonhole_duality s w c d count
  exact weightBound (Nat.le_trans (Nat.le_of_eq (congrArg (· * d) vol.symm)) boxes) weight

theorem reciprocal {n size d : Nat} :
    Weighted n size 1 d ↔ pow2 n * d ≤ size * size := by
  unfold Weighted
  rw [Nat.mul_one]

theorem unitEven {h size : Nat} : Weighted (2 * h) size 1 1 ↔ pow2 h ≤ size := by
  apply Iff.trans reciprocal
  rw [Nat.mul_one, Doubling73.square]
  exact squareOrder

theorem dyadic {n z u v : Nat} :
    Weighted n (pow2 z) (pow2 u) (pow2 v) ↔ n + v ≤ 2 * z + u := by
  unfold Weighted
  rw [← Doubling73.square, ← Doubling73.sum, ← Doubling73.sum]
  exact Doubling73.order

theorem rescaleWeight {n size a b t : Nat} (ht : 0 < t) :
    Weighted n size (a * t) (b * t) ↔ Weighted n size a b := by
  unfold Weighted
  rw [← group (pow2 n), ← group (size * size)]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h ht, Nat.mul_le_mul_right _⟩

theorem largerWeight {n size a b u v : Nat} (hb : 0 < b)
    (bound : Weighted n size a b) (compare : a * v ≤ u * b) : Weighted n size u v := by
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    pow2 n * v * b = pow2 n * b * v := exchange _ _ _
    _ ≤ size * size * a * v := Nat.mul_le_mul_right v bound
    _ = size * size * (a * v) := group _ _ _
    _ ≤ size * size * (u * b) := Nat.mul_le_mul_left _ compare
    _ = size * size * u * b := (group _ _ _).symm

end Squares73

/- Compare a nonnegative fraction c/d with one half for d positive.
   The underlying integer comparisons also make sense at d = 0. -/
namespace Half73

def Above (c d : Nat) : Prop := d < 2 * c

def Shift (a scale offset : Nat) : Nat := offset + a * scale

theorem strictShift {a b m t : Nat} :
    Shift a m t < Shift b m t ↔ a < b ∧ 0 < m := by
  constructor
  · intro h
    have prod : a * m < b * m := Nat.lt_of_add_lt_add_left h
    have pos : 0 < m := by
      cases Nat.eq_zero_or_pos m with
      | inl e =>
        have eq : a * m = b * m := by rw [e, Nat.mul_zero, Nat.mul_zero]
        exact False.elim (Nat.ne_of_lt prod eq)
      | inr hp => exact hp
    exact ⟨strictReflect prod, pos⟩
  · intro h
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h.1 h.2) _

theorem weakShift {a b m t : Nat} (hm : 0 < m) :
    Shift a m t ≤ Shift b m t ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_mul_le_mul_right (addReflect h) hm,
   fun le => Nat.add_le_add_left (Nat.mul_le_mul_right m le) _⟩

theorem equalShift {a b m t : Nat} :
    Shift a m t = Shift b m t ↔ a = b ∨ m = 0 := by
  constructor
  · intro h
    cases Nat.eq_zero_or_pos m with
    | inl z => exact .inr z
    | inr pos => exact .inl (mulCancel pos (cancelLeft h))
  · intro h
    cases h with
    | inl e => rw [e]
    | inr e =>
      rw [e]
      rfl

theorem crossing {c d m t : Nat} (hm : 0 < m) :
    Shift d m t < Shift (2 * c) m t ↔ Above c d :=
  ⟨fun lt => (strictShift.mp lt).1, fun h => strictShift.mpr ⟨h, hm⟩⟩

theorem anyScale (c d t : Nat) :
    (∃ m : Nat, Shift d m t < Shift (2 * c) m t) ↔ Above c d := by
  constructor
  · intro h
    obtain ⟨m, lt⟩ := h
    exact (strictShift.mp lt).1
  · exact fun h => ⟨1, (crossing (Nat.succ_pos 0)).mpr h⟩

theorem everyScale (c d : Nat) :
    (∀ m t : Nat, 0 < m → Shift d m t < Shift (2 * c) m t) ↔ Above c d :=
  ⟨fun h => (crossing (Nat.succ_pos 0)).mp (h 1 0 (Nat.succ_pos 0)),
   fun h _ _ hm => (crossing hm).mpr h⟩

theorem positiveMargin {c d : Nat} :
    Above c d ↔ ∃ gap : Nat, 0 < gap ∧ d + gap = 2 * c := by
  constructor
  · intro h
    obtain ⟨k, e⟩ := Nat.le.dest (show d + 1 ≤ 2 * c from h)
    exact ⟨1 + k, Nat.add_pos_left (Nat.succ_pos 0) _, (Nat.add_assoc _ _ _).symm.trans e⟩
  · intro h
    obtain ⟨g, hg, e⟩ := h
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hg) (Nat.le_of_eq e)

theorem marginIdentity {c d gap : Nat} (e : d + gap = 2 * c) (m t : Nat) :
    Shift d m t + gap * m = Shift (2 * c) m t := by
  unfold Shift
  rw [← e, collect, Nat.add_assoc]

theorem invariant {c d k : Nat} (hk : 0 < k) : Above (c * k) (d * k) ↔ Above c d := by
  unfold Above
  rw [← group]
  exact ⟨strictReflect, fun lt => Nat.mul_lt_mul_of_pos_right lt hk⟩

theorem exactHalf {c d : Nat} (h : d = 2 * c) (m t : Nat) :
    Shift d m t = Shift (2 * c) m t := equalShift.mpr (.inl h)

theorem combine {a b c d : Nat} (ha : Above a b) (hc : d ≤ 2 * c) :
    Above (a + c) (b + d) := by
  unfold Above
  rw [Nat.mul_add]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha d) (Nat.add_le_add_left hc _)

theorem split {a b c d : Nat} (h : Above (a + c) (b + d)) : Above a b ∨ Above c d := by
  cases Nat.lt_or_ge b (2 * a) with
  | inl lt => exact .inl lt
  | inr le =>
    apply Or.inr
    apply Nat.lt_of_not_ge
    intro le'
    exact Nat.not_lt_of_ge
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_add 2 a c)) (Nat.add_le_add le le')) h

theorem leastNumerator {c d : Nat} : Above c (2 * d) ↔ d < c := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun le => Nat.not_lt_of_ge (Nat.mul_le_mul_left 2 le) h)
  · exact fun lt => Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos 1)

theorem oddDenominator {c d : Nat} : Above c (2 * d + 1) ↔ d < c := by
  constructor
  · intro h
    exact leastNumerator.mp (Nat.lt_trans (Nat.lt_succ_self _) h)
  · intro lt
    have twice : 2 * (d + 1) ≤ 2 * c := Nat.mul_le_mul_left 2 lt
    exact twice

end Half73

/- A rectangle in row order. No division operation is needed. -/
namespace Intervals73

def cell (w i j : Nat) : Nat := w * i + j

theorem lower (w i j : Nat) : w * i ≤ cell w i j := Nat.le_add_right _ _

theorem upper {w j : Nat} (hj : j < w) (i : Nat) : cell w i j < w * (i + 1) :=
  Nat.add_lt_add_left hj (w * i)

theorem inside {w rows i j : Nat} (hi : i < rows) (hj : j < w) :
    cell w i j < w * rows :=
  Nat.lt_of_lt_of_le (upper hj i) (Nat.mul_le_mul_left _ hi)

theorem earlier {w i j u : Nat} (hj : j < w) (hi : i < u) (v : Nat) :
    cell w i j < cell w u v := Nat.lt_of_lt_of_le (inside hi hj) (lower w u v)

theorem rowOrder {w i j u v : Nat} (hv : v < w) (le : cell w i j ≤ cell w u v) : i ≤ u :=
  Nat.le_of_not_lt (fun h => Nat.not_lt_of_ge le (earlier hv h _))

theorem sameRow {w i j u v : Nat} (hj : j < w) (hv : v < w)
    (e : cell w i j = cell w u v) : i = u :=
  Nat.le_antisymm (rowOrder hv (Nat.le_of_eq e)) (rowOrder hj (Nat.le_of_eq e.symm))

theorem unique {w i j u v : Nat} (hj : j < w) (hv : v < w)
    (e : cell w i j = cell w u v) : i = u ∧ j = v := by
  have rows := sameRow hj hv e
  cases rows
  exact ⟨rfl, cancelLeft e⟩

theorem lex {w i j u v : Nat} (hj : j < w) (hv : v < w) :
    cell w i j < cell w u v ↔ i < u ∨ (i = u ∧ j < v) := by
  constructor
  · intro lt
    cases Nat.eq_or_lt_of_le (rowOrder hv (Nat.le_of_lt lt)) with
    | inl same =>
      cases same
      exact .inr ⟨rfl, Nat.lt_of_add_lt_add_left lt⟩
    | inr before => exact .inl before
  · intro h
    cases h with
    | inl before => exact earlier hj before _
    | inr h =>
      obtain ⟨rfl, lt⟩ := h
      exact Nat.add_lt_add_left lt _

theorem adjacent {w i j : Nat} (hj : j + 1 = w) :
    cell w i j + 1 = cell w (i + 1) 0 := by
  calc
    cell w i j + 1 = w * i + (j + 1) := Nat.add_assoc _ _ _
    _ = w * i + w := congrArg (w * i + ·) hj
    _ = cell w (i + 1) 0 := rfl

theorem withinRow {w i x : Nat} (lo : w * i ≤ x) (hi : x < w * (i + 1)) :
    ∃ j : Nat, j < w ∧ cell w i j = x := by
  obtain ⟨j, eq⟩ := Nat.le.dest lo
  have bound : w * i + j < w * i + w := Nat.lt_of_le_of_lt (Nat.le_of_eq eq) hi
  exact ⟨j, Nat.lt_of_add_lt_add_left bound, eq⟩

theorem cover {w rows x : Nat} (h : x < w * rows) :
    ∃ i j : Nat, i < rows ∧ j < w ∧ cell w i j = x := by
  induction rows with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.zero_le x) h)
  | succ n ih =>
    cases Nat.lt_or_ge x (w * n) with
    | inl before =>
      obtain ⟨i, j, hi, hj, e⟩ := ih before
      exact ⟨i, j, Nat.lt_trans hi (Nat.lt_succ_self _), hj, e⟩
    | inr after =>
      obtain ⟨j, hj, e⟩ := withinRow after h
      exact ⟨n, j, Nat.lt_succ_self _, hj, e⟩

theorem range {w rows x : Nat} :
    (∃ i j : Nat, i < rows ∧ j < w ∧ cell w i j = x) ↔ x < w * rows := by
  constructor
  · intro h
    obtain ⟨i, j, hi, hj, e⟩ := h
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) (inside hi hj)
  · exact cover

theorem cut {w rows i j : Nat} (hj : j < w) : cell w i j < w * rows ↔ i < rows := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge
      (fun le => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left w le) (lower w i j)) h)
  · exact fun hi => inside hi hj

theorem offset (w i j s : Nat) : cell w (s + i) j = w * s + cell w i j := by
  unfold cell
  rw [Nat.mul_add, Nat.add_assoc]

theorem regroup (w b i j k : Nat) :
    cell w (cell b i j) k = cell (w * b) i (cell w j k) := by
  unfold cell
  rw [Nat.mul_add, group, Nat.add_assoc]

theorem overlapUnique {w i j u v x : Nat} (hi : cell w i j = x) (hu : cell w u v = x)
    (hj : j < w) (hv : v < w) : i = u ∧ j = v := unique hj hv (hi.trans hu.symm)

theorem translateCover {w r start x : Nat} (lo : start ≤ x) (hi : x < start + w * r) :
    ∃ i j : Nat, i < r ∧ j < w ∧ start + cell w i j = x := by
  obtain ⟨offsetValue, e⟩ := Nat.le.dest lo
  have h : offsetValue < w * r :=
    Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq e) hi)
  obtain ⟨i, j, h1, h2, eq⟩ := cover h
  exact ⟨i, j, h1, h2, (congrArg (start + ·) eq).trans e⟩

end Intervals73

namespace Digits73

open Intervals73

def Fits (a b c high mid low : Nat) : Prop := high < c ∧ mid < b ∧ low < a

def value (a b high mid low : Nat) : Nat := cell a (cell b high mid) low

def Pairing (a b c x y z : Nat) : Prop :=
  ∃ h m l : Nat, Fits a b c h m l ∧ cell a m l = x ∧ cell a h l = y ∧ value a b h m l = z

theorem valueBound {a b c h m l : Nat} (fit : Fits a b c h m l) :
    value a b h m l < a * (b * c) := inside (inside fit.1 fit.2.1) fit.2.2

theorem alternate (a b h m l : Nat) : value a b h m l = cell (a * b) h (cell a m l) :=
  regroup _ _ _ _ _

theorem representation {a b c z : Nat} (hz : z < a * (b * c)) :
    ∃ h m l : Nat, Fits a b c h m l ∧ value a b h m l = z := by
  obtain ⟨i, l, hi, hl, e⟩ := cover hz
  obtain ⟨h, m, hh, hm, u⟩ := cover hi
  exact ⟨h, m, l, ⟨hh, hm, hl⟩, (congrArg (fun t => cell a t l) u).trans e⟩

theorem uniqueDigits {a b c h m l i j k : Nat}
    (left : Fits a b c h m l) (right : Fits a b c i j k)
    (e : value a b h m l = value a b i j k) : h = i ∧ m = j ∧ l = k := by
  have pair := unique left.2.2 right.2.2 e
  have top := unique left.2.1 right.2.1 pair.1
  exact ⟨top.1, top.2, pair.2⟩

theorem exactlyOne {a b c z : Nat} (hz : z < a * (b * c)) :
    ∃ h m l : Nat, Fits a b c h m l ∧ value a b h m l = z ∧
      ∀ i j k : Nat, Fits a b c i j k → value a b i j k = z → h = i ∧ m = j ∧ l = k := by
  obtain ⟨h, m, l, fit, eq⟩ := representation hz
  exact ⟨h, m, l, fit, eq, fun _ _ _ other e => uniqueDigits fit other (eq.trans e.symm)⟩

theorem pairedBounds {a b c x y z : Nat} (p : Pairing a b c x y z) :
    x < a * b ∧ y < a * c ∧ z < a * (b * c) := by
  obtain ⟨h, m, l, fit, rfl, rfl, rfl⟩ := p
  exact ⟨inside fit.2.1 fit.2.2, inside fit.1 fit.2.2, valueBound fit⟩

theorem pairedRange {a b c z : Nat} :
    (∃ x y : Nat, Pairing a b c x y z) ↔ z < a * (b * c) := by
  constructor
  · intro p
    obtain ⟨x, y, hp⟩ := p
    exact (pairedBounds hp).2.2
  · intro hz
    obtain ⟨h, m, l, fit, eq⟩ := representation hz
    exact ⟨cell a m l, cell a h l, h, m, l, fit, rfl, rfl, eq⟩

theorem noRepeatedPair {a b c x y z u v : Nat}
    (p : Pairing a b c x y z) (q : Pairing a b c u v z) : x = u ∧ y = v := by
  obtain ⟨h, m, l, fit, rfl, rfl, eq⟩ := p
  obtain ⟨i, j, k, other, rfl, rfl, e⟩ := q
  obtain ⟨rfl, rfl, rfl⟩ := uniqueDigits fit other (eq.trans e.symm)
  exact ⟨rfl, rfl⟩

theorem samePairSameValue {a b c x y z t : Nat}
    (p : Pairing a b c x y z) (q : Pairing a b c x y t) : z = t := by
  obtain ⟨h, m, l, fit, ax, ay, rfl⟩ := p
  obtain ⟨i, j, k, other, bx, by', rfl⟩ := q
  have rows := sameRow fit.2.2 other.2.2 (ay.trans by'.symm)
  obtain ⟨rfl, rfl⟩ := unique fit.2.2 other.2.2 (ax.trans bx.symm)
  cases rows
  rfl

theorem pairCount (a b c : Nat) : (a * b) * (a * c) = a * (a * (b * c)) :=
  (rectangle a b a c).trans (group _ _ _)

theorem dyadicVolume (r s t : Nat) : pow2 r * (pow2 s * pow2 t) = pow2 (r + (s + t)) := by
  rw [← Doubling73.sum, ← Doubling73.sum]

theorem threeWidths (r s : Nat) :
    pow2 (2 * r) * (pow2 s * pow2 s) = pow2 (2 * (r + s)) := by
  rw [← Doubling73.square, ← Doubling73.sum, Nat.mul_add]

theorem twoRectangles (r s : Nat) :
    (pow2 (2 * r) * pow2 s) * (pow2 (2 * r) * pow2 s) =
      pow2 (2 * r) * pow2 (2 * (r + s)) := by
  rw [pairCount, threeWidths]

theorem pairedDyadic {r s z : Nat} (hz : z < pow2 (2 * (r + s))) :
    ∃ x y : Nat, Pairing (pow2 (2 * r)) (pow2 s) (pow2 s) x y z ∧
      ∀ u v : Nat, Pairing (pow2 (2 * r)) (pow2 s) (pow2 s) u v z → x = u ∧ y = v := by
  have h := Nat.lt_of_lt_of_le hz (Nat.le_of_eq (threeWidths r s).symm)
  obtain ⟨x, y, p⟩ := pairedRange.mpr h
  exact ⟨x, y, p, fun _ _ q => noRepeatedPair p q⟩

end Digits73

/- The label d of a diagonal is defined by i + b = d + j.
   Rows and columns run from zero to a and b inclusive.
   HasLength gives inverse maps between a diagonal and an initial interval. -/
namespace Diagonals73

def On (a b d i j : Nat) : Prop := i ≤ a ∧ j ≤ b ∧ i + b = d + j

def HasLength (a b d size : Nat) : Prop :=
  ∃ row col : Nat → Nat, ∃ pos : Nat → Nat → Nat,
    (∀ t : Nat, t < size → On a b d (row t) (col t) ∧ pos (row t) (col t) = t) ∧
    (∀ i j : Nat, On a b d i j →
      pos i j < size ∧ row (pos i j) = i ∧ col (pos i j) = j)

theorem label {a b i j : Nat} (hi : i ≤ a) (hj : j ≤ b) : ∃ d : Nat, On a b d i j := by
  have le := Nat.le_trans hj (Nat.le_add_left b i)
  obtain ⟨d, e⟩ := Nat.le.dest le
  exact ⟨d, hi, hj, e.symm.trans (Nat.add_comm j d)⟩

theorem oneLabel {a b d e i j : Nat} (h : On a b d i j) (g : On a b e i j) : d = e :=
  cancelRight (h.2.2.symm.trans g.2.2)

theorem labelBound {a b d i j : Nat} (h : On a b d i j) : d ≤ a + b := by
  calc
    d ≤ d + j := Nat.le_add_right _ _
    _ = i + b := h.2.2.symm
    _ ≤ a + b := Nat.add_le_add_right h.1 _

theorem sameRow {a b d i j k : Nat} (h : On a b d i j) (g : On a b d i k) : j = k :=
  cancelLeft (h.2.2.symm.trans g.2.2)

theorem sameColumn {a b d i j k : Nat} (h : On a b d i j) (g : On a b d k j) : i = k :=
  cancelRight (h.2.2.trans g.2.2.symm)

theorem shifted {a b d i j t : Nat} (h : On a b d i j) (hi : i + t ≤ a) (hj : j + t ≤ b) :
    On a b d (i + t) (j + t) := by
  have eq : i + t + b = d + (j + t) :=
    (Nat.add_right_comm i t b).trans
      ((congrArg (· + t) h.2.2).trans (Nat.add_assoc d j t))
  exact ⟨hi, hj, eq⟩

theorem transpose {a b d e i j : Nat} (s : d + e = a + b) (h : On a b d i j) :
    On b a e j i := by
  refine ⟨h.2.1, h.1, cancelLeft (m := d) ?_⟩
  calc
    d + (j + a) = d + j + a := (Nat.add_assoc _ _ _).symm
    _ = i + b + a := congrArg (· + a) h.2.2.symm
    _ = i + (b + a) := Nat.add_assoc _ _ _
    _ = i + (d + e) := congrArg (i + ·) ((Nat.add_comm b a).trans s.symm)
    _ = d + (i + e) := Nat.add_left_comm _ _ _
    _ = d + (e + i) := congrArg (d + ·) (Nat.add_comm _ _)

theorem reverseSum {a b d e : Nat} (s : d + e = a + b) : e + d = b + a :=
  (Nat.add_comm _ _).trans (s.trans (Nat.add_comm _ _))

theorem reflected {a b d e size : Nat} (s : d + e = a + b) (h : HasLength a b d size) :
    HasLength b a e size := by
  obtain ⟨row, col, pos, toLine, fromLine⟩ := h
  refine ⟨col, row, fun i j => pos j i, ?_, ?_⟩
  · intro t ht
    have u := toLine t ht
    exact ⟨transpose s u.1, u.2⟩
  · intro i j point
    have u := fromLine j i (transpose (reverseSum s) point)
    exact ⟨u.1, u.2.2, u.2.1⟩

theorem lowSide {a b d i j q : Nat} (offset : d + q = b) :
    On a b d i j ↔ i ≤ a ∧ i ≤ d ∧ j = i + q := by
  have eq : i + b = d + (i + q) :=
    (congrArg (i + ·) offset.symm).trans (Nat.add_left_comm i d q)
  constructor
  · intro h
    have e : j = i + q := cancelLeft (h.2.2.symm.trans eq)
    have bound : i + q ≤ d + q :=
      Nat.le_trans (Nat.le_of_eq e.symm) (Nat.le_trans h.2.1 (Nat.le_of_eq offset.symm))
    exact ⟨h.1, Nat.le_of_not_lt
      (fun lt => Nat.not_lt_of_ge bound (Nat.add_lt_add_right lt _)), e⟩
  · intro h
    obtain ⟨hi, hd, rfl⟩ := h
    exact ⟨hi, Nat.le_trans (Nat.add_le_add_right hd q) (Nat.le_of_eq offset), eq⟩

theorem hasPoint {a b d : Nat} (le : d ≤ a + b) : ∃ i j : Nat, On a b d i j := by
  cases Nat.le_total d b with
  | inl early =>
    obtain ⟨q, e⟩ := Nat.le.dest early
    exact ⟨0, 0 + q, (lowSide e).mpr ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩⟩
  | inr late =>
    obtain ⟨i, eq⟩ := Nat.le.dest late
    have hi : i ≤ a := addReflect (Nat.le_trans (Nat.le_of_eq eq)
      (Nat.le_trans le (Nat.le_of_eq (Nat.add_comm _ _))))
    exact ⟨i, 0, hi, Nat.zero_le _, (Nat.add_comm _ _).trans eq⟩

theorem interval {a b d : Nat} : (∃ i j : Nat, On a b d i j) ↔ d < a + b + 1 := by
  constructor
  · intro h
    obtain ⟨i, j, hit⟩ := h
    exact Nat.lt_succ_of_le (labelBound hit)
  · exact fun h => hasPoint (Nat.le_of_lt_succ h)

theorem squareWidth (n : Nat) : n + n + 1 = 2 * (n + 1) - 1 := by
  rw [Nat.mul_succ, Nat.two_mul]
  rfl

theorem squareLabels {n d : Nat} :
    (∃ i j : Nat, On n n d i j) ↔ d < 2 * (n + 1) - 1 := by
  rw [← squareWidth]
  exact interval

theorem lowLength {a b d k : Nat} (early : d ≤ b)
    (bound : ∀ i : Nat, i ≤ k ↔ i ≤ a ∧ i ≤ d) : HasLength a b d (k + 1) := by
  obtain ⟨q, e⟩ := Nat.le.dest early
  refine ⟨fun t => t, fun t => t + q, fun i _ => i, ?_, ?_⟩
  · intro t ht
    have u := (bound t).mp (Nat.le_of_lt_succ ht)
    exact ⟨(lowSide e).mpr ⟨u.1, u.2, rfl⟩, rfl⟩
  · intro i j p
    have u := (lowSide e).mp p
    exact ⟨Nat.lt_succ_of_le ((bound i).mpr ⟨u.1, u.2.1⟩), rfl, u.2.2.symm⟩

theorem rising {a b d : Nat} (ha : d ≤ a) (hb : d ≤ b) : HasLength a b d (d + 1) :=
  lowLength hb (fun _ => ⟨fun h => ⟨Nat.le_trans h ha, h⟩, fun h => h.2⟩)

theorem plateau {a b d : Nat} (ha : a ≤ d) (hb : d ≤ b) : HasLength a b d (a + 1) :=
  lowLength hb (fun _ => ⟨fun h => ⟨h, Nat.le_trans h ha⟩, fun h => h.1⟩)

theorem falling {a b d e : Nat} (s : d + e = a + b) (ha : e ≤ a) (hb : e ≤ b) :
    HasLength a b d (e + 1) := reflected (reverseSum s) (rising hb ha)

theorem squareLengths {n d e : Nat} (s : d + e = n + n) :
    (d ≤ n → HasLength n n d (d + 1)) ∧ (n ≤ d → HasLength n n d (e + 1)) := by
  refine ⟨fun h => rising h h, ?_⟩
  intro hd
  have he : e ≤ n := addReflect (Nat.le_trans (Nat.add_le_add_right hd e) (Nat.le_of_eq s))
  exact falling s he he

end Diagonals73

/- A profile assigns one proved length to each successive diagonal.
   Its mass counts the cells. The middle plateau may be empty. -/
namespace Profiles73

open Occupancy73 Diagonals73

def Profile (a b : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | d, k :: ks => HasLength a b d k ∧ Profile a b (d + 1) ks

def up : Nat → List Nat
  | 0 => []
  | n + 1 => up n ++ [n + 1]

def down : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: down n

def sizes (a t : Nat) : List Nat := (up (a + 1) ++ uniformCounts (a + 1) t) ++ down a

def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => triangle n + (n + 1)

theorem appendLength (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem upLength (n : Nat) : (up n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (appendLength (up n) [n + 1]).trans (congrArg (· + 1) ih)

theorem downLength (n : Nat) : (down n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem join {a b d : Nat} {xs ys : List Nat}
    (left : Profile a b d xs) (right : Profile a b (d + xs.length) ys) :
    Profile a b d (xs ++ ys) := by
  induction xs generalizing d with
  | nil => exact right
  | cons x xs ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    rw [Nat.add_right_comm d 1 xs.length]
    exact right

theorem first {a b k : Nat} (ha : k ≤ a + 1) (hb : k ≤ b + 1) :
    Profile a b 0 (up k) := by
  induction k with
  | zero => exact True.intro
  | succ k ih =>
    have xa := Nat.le_of_succ_le_succ ha
    have xb := Nat.le_of_succ_le_succ hb
    apply join (ih (Nat.le.step xa) (Nat.le.step xb))
    rw [Nat.zero_add, upLength]
    exact ⟨rising xa xb, True.intro⟩

theorem middle {a b d t : Nat} (lo : a ≤ d) (hi : d + t ≤ b + 1) :
    Profile a b d (uniformCounts (a + 1) t) := by
  induction t generalizing d with
  | zero => exact True.intro
  | succ t ih =>
    have dx : d ≤ b := Nat.le_trans (Nat.le_add_right d t) (Nat.le_of_succ_le_succ hi)
    refine ⟨plateau lo dx, ih (Nat.le.step lo) ?_⟩
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm d 1 t)) hi

theorem last {a b d k : Nat} (ha : k ≤ a) (hb : k ≤ b) (e : d + k = a + b + 1) :
    Profile a b d (down k) := by
  induction k generalizing d with
  | zero => exact True.intro
  | succ k ih =>
    have xa := Nat.le_trans (Nat.le_succ k) ha
    have xb := Nat.le_trans (Nat.le_succ k) hb
    exact ⟨falling (Nat.succ.inj e) xa xb, ih xa xb ((Nat.add_right_comm d 1 k).trans e)⟩

theorem count (a t : Nat) : (sizes a t).length = a + (a + t) + 1 := by
  unfold sizes
  rw [appendLength, appendLength, upLength, uniformCountsLength, downLength]
  calc
    a + 1 + t + a = a + t + 1 + a := congrArg (· + a) (Nat.add_right_comm _ _ _)
    _ = a + (a + t + 1) := Nat.add_comm _ _
    _ = a + (a + t) + 1 := rfl

theorem verifiedProfile (a t : Nat) : Profile a (a + t) 0 (sizes a t) := by
  have ab := Nat.le_add_right a t
  unfold sizes
  apply join
  · apply join (first (Nat.le_refl (a + 1)) (Nat.succ_le_succ ab))
    rw [Nat.zero_add, upLength]
    exact middle (Nat.le_succ a) (Nat.le_of_eq (Nat.add_right_comm a 1 t))
  · apply last (Nat.le_refl a) ab
    rw [Nat.zero_add, appendLength, upLength, uniformCountsLength, Nat.add_right_comm a 1 t]
    exact Nat.add_comm _ _

theorem upMass (n : Nat) : mass (up n) = triangle n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      mass (up (n + 1)) = mass (up n) + mass [n + 1] := appendMass _ _
      _ = triangle n + mass [n + 1] := congrArg (· + mass [n + 1]) ih
      _ = triangle n + (n + 1) := congrArg (triangle n + ·) (Nat.zero_add _)
      _ = triangle (n + 1) := rfl

theorem downMass (n : Nat) : mass (down n) = triangle n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + (n + 1)) ih

theorem twiceTriangle (n : Nat) : triangle n + triangle n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      triangle (n + 1) + triangle (n + 1) =
          (triangle n + triangle n) + ((n + 1) + (n + 1)) := Nat.add_add_add_comm _ _ _ _
      _ = n * (n + 1) + ((n + 1) + (n + 1)) := congrArg (· + ((n + 1) + (n + 1))) ih
      _ = (n * (n + 1) + (n + 1)) + (n + 1) := (Nat.add_assoc _ _ _).symm
      _ = (n + 1) * (n + 1) + (n + 1) := congrArg (· + (n + 1)) (Nat.succ_mul n (n + 1)).symm
      _ = (n + 1) * (n + 1 + 1) := rfl

theorem consecutive (n : Nat) : triangle (n + 1) + triangle n = (n + 1) * (n + 1) := by
  calc
    triangle (n + 1) + triangle n = triangle n + triangle n + (n + 1) :=
      Nat.add_right_comm _ _ _
    _ = n * (n + 1) + (n + 1) := congrArg (· + (n + 1)) (twiceTriangle _)
    _ = (n + 1) * (n + 1) := (Nat.succ_mul _ _).symm

theorem area (a t : Nat) : mass (sizes a t) = (a + 1) * (a + t + 1) := by
  unfold sizes
  rw [appendMass, appendMass, upMass, downMass, uniformCountsMass, Nat.add_right_comm, consecutive]
  rw [← Nat.mul_add, Nat.add_right_comm a 1 t]

theorem rectangularCensus {a b : Nat} (le : a ≤ b) :
    ∃ xs : List Nat, Profile a b 0 xs ∧ xs.length = a + b + 1 ∧ mass xs = (a + 1) * (b + 1) := by
  obtain ⟨t, rfl⟩ := Nat.le.dest le
  exact ⟨sizes a t, verifiedProfile _ _, count _ _, area _ _⟩

theorem squareCensus (n : Nat) :
    ∃ xs : List Nat, Profile n n 0 xs ∧ xs.length = 2 * (n + 1) - 1 ∧
      mass xs = (n + 1) * (n + 1) := by
  obtain ⟨xs, profile, len, total⟩ := rectangularCensus (Nat.le_refl n)
  exact ⟨xs, profile, len.trans (squareWidth n), total⟩

end Profiles73

namespace Profiles73

open Occupancy73 Diagonals73

def backwards : List Nat → List Nat
  | [] => []
  | x :: xs => backwards xs ++ [x]

theorem backwardsLength (xs : List Nat) : (backwards xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (appendLength _ [x]).trans (congrArg (· + 1) ih)

theorem backwardsMass (xs : List Nat) : mass (backwards xs) = mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    calc
      mass (backwards (x :: xs)) = mass (backwards xs) + mass [x] := appendMass _ _
      _ = mass xs + mass [x] := congrArg (· + mass [x]) ih
      _ = mass xs + x := congrArg (mass xs + ·) (Nat.zero_add _)
      _ = mass (x :: xs) := rfl

theorem reverseProfile {a b d e : Nat} {xs : List Nat}
    (p : Profile a b d xs) (edge : d + xs.length + e = a + b + 1) :
    Profile b a e (backwards xs) := by
  induction xs generalizing d with
  | nil => exact True.intro
  | cons x xs ih =>
    have tailEdge : d + 1 + xs.length + e = a + b + 1 :=
      (congrArg (· + e) (Nat.add_right_comm d 1 xs.length)).trans edge
    have headEdge : d + (e + xs.length) = a + b := by
      apply Nat.succ.inj
      calc
        d + (e + xs.length) + 1 = d + (xs.length + e) + 1 :=
          congrArg (fun r => d + r + 1) (Nat.add_comm _ _)
        _ = d + xs.length + e + 1 := congrArg Nat.succ (Nat.add_assoc _ _ _).symm
        _ = d + xs.length + 1 + e := Nat.add_right_comm _ _ _
        _ = a + b + 1 := edge
    apply join (ih p.2 tailEdge)
    rw [backwardsLength]
    exact ⟨reflected headEdge p.1, True.intro⟩

theorem allRectangles (a b : Nat) :
    ∃ xs : List Nat, Profile a b 0 xs ∧ xs.length = a + b + 1 ∧ mass xs = (a + 1) * (b + 1) := by
  cases Nat.le_total a b with
  | inl ab => exact rectangularCensus ab
  | inr ba =>
    obtain ⟨xs, p, len, total⟩ := rectangularCensus ba
    have e : 0 + xs.length + 0 = b + a + 1 := (Nat.zero_add _).trans len
    exact ⟨backwards xs, reverseProfile p e,
      (backwardsLength xs).trans (len.trans (congrArg Nat.succ (Nat.add_comm _ _))),
      (backwardsMass xs).trans (total.trans (Nat.mul_comm _ _))⟩

theorem positiveSquare (w : Nat) (hw : 0 < w) :
    ∃ xs : List Nat, Profile (w - 1) (w - 1) 0 xs ∧ xs.length = 2 * w - 1 ∧ mass xs = w * w := by
  cases w with
  | zero => exact False.elim (Nat.lt_irrefl _ hw)
  | succ n => exact squareCensus n

def copies (xs : List Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => copies xs k ++ xs

theorem copiesLength (xs : List Nat) (k : Nat) : (copies xs k).length = xs.length * k := by
  induction k with
  | zero => rfl
  | succ k ih => exact (appendLength _ _).trans (congrArg (· + xs.length) ih)

theorem copiesMass (xs : List Nat) (k : Nat) : mass (copies xs k) = mass xs * k := by
  induction k with
  | zero => rfl
  | succ k ih => exact (appendMass _ _).trans (congrArg (· + mass xs) ih)

theorem tiledSquares (s w : Nat) (hw : 0 < w) :
    ∃ xs : List Nat, Profile (w - 1) (w - 1) 0 xs ∧
      (copies xs (s * s)).length = (s * s) * (2 * w - 1) ∧
      mass (copies xs (s * s)) = (s * w) * (s * w) := by
  obtain ⟨xs, p, len, total⟩ := positiveSquare w hw
  refine ⟨xs, p, ?_, ?_⟩
  · rw [copiesLength, len, Nat.mul_comm (2 * w - 1)]
  · rw [copiesMass, total, Nat.mul_comm (w * w), rectangle]

end Profiles73

/- Unordered pairs within one box. The difference from the affine
   function through consecutive integers q and q + 1 is triangular. -/
namespace PairCounts73

open Profiles73

def pairs : Nat → Nat
  | 0 => 0
  | n + 1 => triangle n

def distance (q x : Nat) : Nat := (q - x) + (x - (q + 1))

theorem dropPrefix (x d : Nat) : (x + d) - x = d := by
  induction x with
  | zero => exact Nat.zero_add _
  | succ x ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact ih

theorem truncated (x d : Nat) : x - (x + d) = 0 := by
  induction x with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact ih

theorem pairStep (n : Nat) : triangle n = pairs n + n := by
  cases n with
  | zero => rfl
  | succ k => rfl

theorem sumSquare (n : Nat) : pairs n + triangle n = n * n := by
  cases n with
  | zero => rfl
  | succ k => exact (Nat.add_comm _ _).trans (consecutive k)

theorem triangleSum (x y : Nat) :
    triangle (x + y) = triangle x + x * y + triangle y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    calc
      triangle (x + (y + 1)) = triangle (x + y) + (x + (y + 1)) := rfl
      _ = triangle x + x * y + triangle y + (x + (y + 1)) := congrArg (· + (x + (y+1))) ih
      _ = (triangle x + x * y + x) + (triangle y + (y + 1)) := Nat.add_add_add_comm _ _ _ _
      _ = triangle x + x * (y + 1) + triangle (y + 1) :=
        congrArg (· + triangle (y + 1)) (Nat.add_assoc (triangle x) (x * y) x)

theorem pairSum (x y : Nat) : pairs (x + y) = pairs x + x * y + pairs y := by
  cases y with
  | zero => rfl
  | succ y =>
    calc
      pairs (x + (y+1)) = triangle x + x * y + triangle y := triangleSum x y
      _ = pairs x + x + x * y + triangle y := congrArg (fun z => z + x * y + triangle y) (pairStep x)
      _ = pairs x + x * y + x + triangle y := congrArg (· + triangle y) (Nat.add_right_comm _ _ _)
      _ = pairs x + x * (y+1) + pairs (y+1) :=
        congrArg (· + triangle y) (Nat.add_assoc (pairs x) (x*y) x)

theorem triangleZero (n : Nat) : triangle n = 0 ↔ n = 0 := by
  constructor
  · intro h
    have e : pairs n + n = 0 := (pairStep n).symm.trans h
    exact (Nat.add_eq_zero_iff.mp e).2
  · intro h
    cases h
    rfl

theorem triangleLower (n : Nat) : n ≤ triangle n := by
  rw [pairStep]
  exact Nat.le_add_left _ _

theorem triangleStrict (n : Nat) : triangle n < triangle (n + 1) :=
  Nat.lt_add_of_pos_right (Nat.succ_pos n)

theorem triangleOrder {i j : Nat} (h : i ≤ j) : triangle i ≤ triangle j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (triangleStrict _))

theorem lowerDistance (x t : Nat) : distance (x + t) x = t := by
  unfold distance
  rw [dropPrefix]
  exact congrArg (t + ·) (truncated x (t + 1))

theorem upperDistance (q t : Nat) : distance q (q + 1 + t) = t := by
  unfold distance
  rw [dropPrefix, Nat.add_assoc, truncated, Nat.zero_add]

theorem distanceZero (q x : Nat) : distance q x = 0 ↔ x = q ∨ x = q + 1 := by
  cases Nat.lt_or_ge q x with
  | inl hx =>
    obtain ⟨t, rfl⟩ := Nat.le.dest (show q + 1 ≤ x from hx)
    rw [upperDistance]
    constructor
    · intro h
      cases h
      exact .inr rfl
    · intro h
      cases h with
      | inl e => exact False.elim (Nat.ne_of_lt hx e.symm)
      | inr e => exact cancelLeft (m := q+1) e
  | inr hx =>
    obtain ⟨t, rfl⟩ := Nat.le.dest hx
    rw [lowerDistance]
    constructor
    · intro h
      cases h
      exact .inl rfl
    · intro h
      cases h with
      | inl e => exact cancelLeft (m := x) e.symm
      | inr e => exact False.elim (Nat.not_lt_of_ge hx (Nat.le_of_eq e.symm))

theorem penaltyAbove (q d : Nat) :
    pairs (q + d) + triangle q = q * (q + d) + pairs d := by
  calc
    pairs (q + d) + triangle q = pairs q + q * d + pairs d + triangle q :=
      congrArg (· + triangle q) (pairSum q d)
    _ = pairs q + q * d + triangle q + pairs d := Nat.add_right_comm _ _ _
    _ = pairs q + triangle q + q * d + pairs d :=
      congrArg (· + pairs d) (Nat.add_right_comm _ _ _)
    _ = q * q + q * d + pairs d := congrArg (fun z => z + q * d + pairs d) (sumSquare q)
    _ = q * (q + d) + pairs d := congrArg (· + pairs d) (Nat.mul_add _ _ _).symm

theorem penaltyBelow (x t : Nat) :
    pairs x + triangle (x + t) = (x + t) * x + triangle t := by
  rw [triangleSum, ← Nat.add_assoc, ← Nat.add_assoc, sumSquare, collect, Nat.mul_comm t x]

theorem pointIdentity (q x : Nat) :
    pairs x + triangle q = q * x + triangle (distance q x) := by
  cases Nat.lt_or_ge q x with
  | inl hx =>
    obtain ⟨t, rfl⟩ := Nat.le.dest (show q+1 ≤ x from hx)
    rw [upperDistance, Nat.add_right_comm q 1 t]
    exact penaltyAbove q (t+1)
  | inr hx =>
    obtain ⟨t, rfl⟩ := Nat.le.dest hx
    rw [lowerDistance]
    exact penaltyBelow x t

theorem equalAtNeighbours (q x : Nat) :
    pairs x + triangle q = q * x ↔ x = q ∨ x = q + 1 := by
  rw [pointIdentity]
  constructor
  · intro eq
    exact (distanceZero _ _).mp ((triangleZero _).mp (cancelLeft (m := q*x) eq))
  · intro h
    exact congrArg (q*x + ·) ((triangleZero _).mpr ((distanceZero _ _).mpr h))

end PairCounts73

/- Distributing a fixed integer total among labelled boxes.
   All definitions include the empty list. -/
namespace Balance73

open Occupancy73 PairCounts73 Profiles73

def withinPairs : List Nat → Nat
  | [] => 0
  | x :: xs => withinPairs xs + pairs x

def squares : List Nat → Nat
  | [] => 0
  | x :: xs => squares xs + x*x

def excess (q : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => excess q xs + triangle (distance q x)

def deviation (q : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => deviation q xs + distance q x

def Neighbours (q : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => (x = q ∨ x = q + 1) ∧ Neighbours q xs

def upperCount (q : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => upperCount q xs + (if x = q + 1 then 1 else 0)

def bound (n q r : Nat) : Nat := (q*q) * n + (2*q+1)*r

theorem listIdentity (q : Nat) (xs : List Nat) :
    withinPairs xs + triangle q * xs.length = q * mass xs + excess q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    calc
      withinPairs (x :: xs) + triangle q * (x :: xs).length =
        (withinPairs xs + triangle q * xs.length) + (pairs x + triangle q) :=
          Nat.add_add_add_comm _ _ _ _
      _ = (q * mass xs + excess q xs) + (q * x + triangle (distance q x)) := by
        rw [ih, pointIdentity q x]
      _ = (q * mass xs + q * x) + (excess q xs + triangle (distance q x)) :=
        Nat.add_add_add_comm _ _ _ _
      _ = q * mass (x :: xs) + excess q (x :: xs) :=
        congrArg (· + excess q (x :: xs)) (Nat.mul_add q (mass xs) x).symm

theorem zeroExcess (q : Nat) (xs : List Nat) : excess q xs = 0 ↔ Neighbours q xs := by
  induction xs with
  | nil => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | cons x xs ih =>
    constructor
    · intro h
      have pair := Nat.add_eq_zero_iff.mp
        (show excess q xs + triangle (distance q x) = 0 from h)
      exact ⟨(distanceZero q x).mp ((triangleZero _).mp pair.2), ih.mp pair.1⟩
    · intro h
      exact Nat.add_eq_zero_iff.mpr
        ⟨ih.mpr h.2, (triangleZero _).mpr ((distanceZero q x).mpr h.1)⟩

theorem deviationBound (q : Nat) (xs : List Nat) : deviation q xs ≤ excess q xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add ih (triangleLower _)

theorem pairIdentity {xs : List Nat} {q r : Nat} (e : mass xs = q * xs.length + r) :
    withinPairs xs = pairs q * xs.length + q*r + excess q xs := by
  apply cancelRight (m := triangle q * xs.length)
  calc
    withinPairs xs + triangle q * xs.length = q * mass xs + excess q xs := listIdentity q xs
    _ = (q*q) * xs.length + q*r + excess q xs := by
      rw [e, Nat.mul_add, group]
    _ = pairs q * xs.length + triangle q * xs.length + q*r + excess q xs := by
      rw [← collect, sumSquare]
    _ = pairs q * xs.length + q*r + excess q xs + triangle q * xs.length := by
      rw [Nat.add_right_comm (pairs q * xs.length) (triangle q * xs.length) (q*r),
          Nat.add_right_comm (pairs q * xs.length + q*r) (triangle q * xs.length)]

theorem pairMinimum {xs : List Nat} {q r : Nat} (e : mass xs = q * xs.length + r) :
    pairs q * xs.length + q*r ≤ withinPairs xs :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (pairIdentity e).symm)

theorem pairEquality {xs : List Nat} {q r : Nat} (e : mass xs = q * xs.length + r) :
    withinPairs xs = pairs q * xs.length + q*r ↔ Neighbours q xs := by
  rw [pairIdentity e]
  constructor
  · intro eq
    exact (zeroExcess q xs).mp (cancelLeft (m := pairs q * xs.length + q*r) eq)
  · intro h
    exact congrArg (pairs q * xs.length + q*r + ·) ((zeroExcess _ _).mpr h)

theorem twicePairs (x : Nat) : 2 * pairs x + x = x*x := by
  rw [Nat.two_mul, Nat.add_assoc, ← pairStep, sumSquare]

theorem secondMoment (xs : List Nat) : 2 * withinPairs xs + mass xs = squares xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    calc
      2 * withinPairs (x :: xs) + mass (x :: xs) =
        (2 * withinPairs xs + 2 * pairs x) + (mass xs + x) :=
          congrArg (· + (mass xs + x)) (Nat.mul_add _ _ _)
      _ = (2 * withinPairs xs + mass xs) + (2 * pairs x + x) := Nat.add_add_add_comm _ _ _ _
      _ = squares xs + x*x := by rw [ih, twicePairs]
      _ = squares (x :: xs) := rfl

theorem baseIdentity (n q r : Nat) :
    2 * (pairs q * n + q*r) + (q*n + r) = bound n q r := by
  unfold bound
  rw [Nat.mul_add, Nat.add_add_add_comm, ← group 2 (pairs q), ← group 2 q,
      ← collect, twicePairs, Nat.succ_mul (2*q) r]

theorem exactExcess {xs : List Nat} {q r : Nat} (e : mass xs = q * xs.length + r) :
    squares xs = bound xs.length q r + 2 * excess q xs := by
  calc
    squares xs = 2 * withinPairs xs + mass xs := (secondMoment _).symm
    _ = 2 * (pairs q * xs.length + q*r + excess q xs) + (q * xs.length + r) := by
      rw [pairIdentity e, e]
    _ = 2 * (pairs q * xs.length + q*r) + (q * xs.length + r) + 2 * excess q xs := by
      rw [Nat.mul_add 2 (pairs q * xs.length + q*r), Nat.add_right_comm]
    _ = bound xs.length q r + 2 * excess q xs := congrArg (· + 2 * excess q xs) (baseIdentity _ _ _)

theorem lowerBound {xs : List Nat} {q r : Nat} (e : mass xs = q * xs.length + r) :
    bound xs.length q r ≤ squares xs :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (exactExcess e).symm)

theorem stability {xs : List Nat} {q r : Nat} (e : mass xs = q * xs.length + r) :
    bound xs.length q r + 2 * deviation q xs ≤ squares xs := by
  rw [exactExcess e]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (deviationBound _ _)) _

theorem minimizers {xs : List Nat} {q r : Nat} (e : mass xs = q * xs.length + r) :
    squares xs = bound xs.length q r ↔ Neighbours q xs := by
  rw [exactExcess e]
  constructor
  · intro eq
    have twice : 2 * excess q xs = 2 * 0 := cancelLeft (m := bound xs.length q r) eq
    have single := Nat.le_of_mul_le_mul_left (Nat.le_of_eq twice) (Nat.succ_pos 1)
    exact (zeroExcess q xs).mp (Nat.eq_zero_of_le_zero single)
  · intro h
    rw [(zeroExcess _ _).mpr h]
    rfl

theorem gapOfTwo {xs : List Nat} {q r : Nat} (e : mass xs = q * xs.length + r)
    (h : ¬ Neighbours q xs) : bound xs.length q r + 2 ≤ squares xs := by
  cases Nat.eq_zero_or_pos (excess q xs) with
  | inl zero => exact False.elim (h ((zeroExcess _ _).mp zero))
  | inr pos =>
    rw [exactExcess e]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (show 1 ≤ excess q xs from pos)) _

theorem countHigh {q : Nat} {xs : List Nat} (h : Neighbours q xs) :
    mass xs = q * xs.length + upperCount q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have value : x = q + (if x = q+1 then 1 else 0) := by
      cases h.1 with
      | inl eq =>
        cases eq
        rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self q))]
        rfl
      | inr eq =>
        rw [ite_eq_left eq]
        exact eq
    calc
      mass (x :: xs) = (q * xs.length + upperCount q xs) + x := congrArg (· + x) (ih h.2)
      _ = (q * xs.length + upperCount q xs) + (q + (if x = q+1 then 1 else 0)) :=
        congrArg (q * xs.length + upperCount q xs + ·) value
      _ = q * (x :: xs).length + upperCount q (x :: xs) := Nat.add_add_add_comm _ _ _ _

theorem necessaryCounts {q r : Nat} {xs : List Nat} (e : mass xs = q * xs.length + r)
    (attains : squares xs = bound xs.length q r) : upperCount q xs = r :=
  cancelLeft ((countHigh ((minimizers e).mp attains)).symm.trans e)

theorem appendNeighbours {q : Nat} {xs ys : List Nat} (h : Neighbours q xs) (g : Neighbours q ys) :
    Neighbours q (xs ++ ys) := by
  induction xs with
  | nil => exact g
  | cons x xs ih => exact ⟨h.1, ih h.2⟩

theorem uniformNeighbours {x q : Nat} (h : x = q ∨ x = q + 1) (n : Nat) :
    Neighbours q (uniformCounts x n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨h, ih⟩

theorem attainable {n r : Nat} (q : Nat) (hr : r ≤ n) :
    ∃ xs : List Nat, xs.length = n ∧ mass xs = q*n+r ∧ squares xs = bound n q r ∧ upperCount q xs = r := by
  obtain ⟨t, h⟩ := Nat.le.dest hr
  let xs := uniformCounts (q+1) r ++ uniformCounts q t
  have length : xs.length = n := by
    unfold xs
    rw [appendLength, uniformCountsLength, uniformCountsLength, h]
  have shape : Neighbours q xs :=
    appendNeighbours (uniformNeighbours (.inr rfl) _) (uniformNeighbours (.inl rfl) _)
  have total : mass xs = q*n+r := by
    unfold xs
    rw [appendMass, uniformCountsMass, uniformCountsMass, Nat.succ_mul, Nat.add_right_comm,
      ← Nat.mul_add, h]
  have spec : mass xs = q * xs.length + r := by
    rw [length, total]
  have exactValue := (minimizers spec).mpr shape
  exact ⟨xs, length, total,
    exactValue.trans (congrArg (fun m => bound m q r) length), necessaryCounts spec exactValue⟩

end Balance73

/- Translation by one gives an exact correspondence of low degree
   coefficients. A zero entry marks precisely where the inverse can fail. -/
namespace Translation73

open Occupancy73 PairCounts73 Profiles73 Balance73

def Layer (n q r g : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ mass xs = q*n+r ∧ excess q xs = g

def raiseAll : List Nat → List Nat
  | [] => []
  | x :: xs => (x+1) :: raiseAll xs

def lowerAll : List Nat → List Nat
  | [] => []
  | x :: xs => x.pred :: lowerAll xs

theorem raiseLength (xs : List Nat) : (raiseAll xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

theorem raiseMass (xs : List Nat) : mass (raiseAll xs) = mass xs + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    calc
      mass (raiseAll (x :: xs)) = (mass xs + xs.length) + (x + 1) := congrArg (· + (x+1)) ih
      _ = (mass xs + x) + (xs.length + 1) := Nat.add_add_add_comm _ _ _ _
      _ = mass (x :: xs) + (x :: xs).length := rfl

theorem raiseDistance (q x : Nat) : distance (q + 1) (x + 1) = distance q x := by
  unfold distance
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem raiseExcess (q : Nat) (xs : List Nat) : excess (q + 1) (raiseAll xs) = excess q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change excess (q + 1) (raiseAll xs) + triangle (distance (q + 1) (x + 1)) =
      excess q xs + triangle (distance q x)
    rw [ih, raiseDistance]

theorem raisePositive (xs : List Nat) : Lower 1 (raiseAll xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨Nat.succ_pos _, ih⟩

theorem lowerRaise (xs : List Nat) : lowerAll (raiseAll xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem raiseLower {xs : List Nat} (h : Lower 1 xs) : raiseAll (lowerAll xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq := Nat.succ_pred_eq_of_pos (show 0 < x from h.1)
    exact (congrArg (fun t => t :: raiseAll (lowerAll xs)) eq).trans
      (congrArg (List.cons x) (ih h.2))

theorem injective {xs ys : List Nat} (e : raiseAll xs = raiseAll ys) : xs = ys :=
  (lowerRaise xs).symm.trans ((congrArg lowerAll e).trans (lowerRaise ys))

theorem inImage (ys : List Nat) : (∃ xs : List Nat, raiseAll xs = ys) ↔ Lower 1 ys := by
  constructor
  · intro h
    obtain ⟨xs, rfl⟩ := h
    exact raisePositive _
  · exact fun h => ⟨lowerAll ys, raiseLower h⟩

theorem layerForward {n q r g : Nat} {xs : List Nat} (h : Layer n q r g xs) :
    Layer n (q+1) r g (raiseAll xs) := by
  refine ⟨(raiseLength _).trans h.1, ?_, (raiseExcess q _).trans h.2.2⟩
  rw [raiseMass, h.2.1, h.1, Nat.succ_mul, Nat.add_right_comm]

theorem layerReflect {n q r g : Nat} {xs : List Nat} (h : Layer n (q+1) r g (raiseAll xs)) :
    Layer n q r g xs := by
  have len := (raiseLength xs).symm.trans h.1
  refine ⟨len, cancelRight (m := n) ?_, (raiseExcess q _).symm.trans h.2.2⟩
  calc
    mass xs + n = mass xs + xs.length := congrArg (mass xs + ·) len.symm
    _ = mass (raiseAll xs) := (raiseMass xs).symm
    _ = (q+1)*n+r := h.2.1
    _ = q*n+r+n := by rw [Nat.succ_mul, Nat.add_right_comm]

theorem zeroDistance (p : Nat) : distance p 0 = p := by
  unfold distance
  rw [Nat.zero_sub, Nat.sub_zero, Nat.add_zero]

theorem zeroPenalty {xs : List Nat} (q : Nat) (h : Below 1 xs) :
    triangle q ≤ excess q xs := by
  induction xs with
  | nil => exact False.elim h
  | cons x xs ih =>
    cases h with
    | inl lt =>
      have e := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
      cases e
      change triangle q ≤ excess q xs + triangle (distance q 0)
      rw [zeroDistance]
      exact Nat.le_add_left _ _
    | inr rest => exact extendRight (ih rest) _

theorem positiveBelow {q g n r : Nat} {ys : List Nat}
    (small : g < triangle q) (h : Layer n q r g ys) : Lower 1 ys := by
  cases lowerOrBelow 1 ys with
  | inl allPositive => exact allPositive
  | inr zero =>
    have bad := Nat.le_trans (zeroPenalty q zero) (Nat.le_of_eq h.2.2)
    exact False.elim (Nat.not_lt_of_ge bad small)

theorem layerInverse {n q r g : Nat} {ys : List Nat}
    (small : g < triangle (q+1)) (h : Layer n (q+1) r g ys) :
    Layer n q r g (lowerAll ys) ∧ raiseAll (lowerAll ys) = ys := by
  have e := raiseLower (positiveBelow small h)
  refine ⟨layerReflect ?_, e⟩
  rw [e]
  exact h

theorem uniquePreimage {n q r g : Nat} {ys : List Nat}
    (small : g < triangle (q+1)) (h : Layer n (q+1) r g ys) :
    ∃ xs : List Nat, Layer n q r g xs ∧ raiseAll xs = ys ∧
      ∀ zs : List Nat, raiseAll zs = ys → zs = xs := by
  have inv := layerInverse small h
  exact ⟨lowerAll ys, inv.1, inv.2, fun _ eq => injective (eq.trans inv.2.symm)⟩

end Translation73

namespace Boundary73

open Occupancy73 Profiles73 Balance73 Translation73

def insertZero : Nat → List Nat → List Nat
  | 0, xs => 0 :: xs
  | _ + 1, [] => [0]
  | i + 1, x :: xs => x :: insertZero i xs

theorem insertionLength (i : Nat) (xs : List Nat) :
    (insertZero i xs).length = xs.length + 1 := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact congrArg Nat.succ (ih xs)

theorem insertionMass (i : Nat) (xs : List Nat) : mass (insertZero i xs) = mass xs := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact congrArg (· + x) (ih xs)

theorem insertionExcess (p i : Nat) (xs : List Nat) :
    excess p (insertZero i xs) = excess p xs + triangle p := by
  induction i generalizing xs with
  | zero => exact congrArg (fun t => excess p xs + triangle t) (zeroDistance p)
  | succ i ih =>
    cases xs with
    | nil => exact congrArg (fun t => 0 + triangle t) (zeroDistance p)
    | cons x xs =>
      exact (congrArg (· + triangle (PairCounts73.distance p x)) (ih xs)).trans
        (Nat.add_right_comm _ _ _)

theorem insertionNotPositive (i : Nat) (xs : List Nat) : ¬ Lower 1 (insertZero i xs) := by
  induction i generalizing xs with
  | zero => exact fun h => Nat.not_succ_le_zero 0 h.1
  | succ i ih =>
    cases xs with
    | nil => exact fun h => Nat.not_succ_le_zero 0 h.1
    | cons x xs => exact fun h => ih _ h.2

theorem removeZero {ys : List Nat} (h : Below 1 ys) :
    ∃ i : Nat, ∃ xs : List Nat, i ≤ xs.length ∧ insertZero i xs = ys := by
  induction ys with
  | nil => exact False.elim h
  | cons y ys ih =>
    cases h with
    | inl lt =>
      have z := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
      exact ⟨0, ys, Nat.zero_le _, congrArg (fun x => x :: ys) z.symm⟩
    | inr tail =>
      obtain ⟨i, xs, hi, e⟩ := ih tail
      exact ⟨i + 1, y :: xs, Nat.succ_le_succ hi, congrArg (List.cons y) e⟩

theorem insertionUnique {i j : Nat} {xs ys : List Nat} (hi : i ≤ xs.length) (hj : j ≤ ys.length)
    (px : Lower 1 xs) (py : Lower 1 ys) (eq : insertZero i xs = insertZero j ys) :
    i = j ∧ xs = ys := by
  induction i generalizing j xs ys with
  | zero =>
    cases j with
    | zero => exact ⟨rfl, (List.cons.inj eq).2⟩
    | succ j =>
      cases ys with
      | nil => exact False.elim (Nat.not_succ_le_zero j hj)
      | cons y ys => exact False.elim (Nat.ne_of_lt (show 0 < y from py.1) (List.cons.inj eq).1)
  | succ i ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_succ_le_zero i hi)
    | cons x xs =>
      cases j with
      | zero => exact False.elim (Nat.ne_of_lt (show 0 < x from px.1) (List.cons.inj eq).1.symm)
      | succ j =>
        cases ys with
        | nil => exact False.elim (Nat.not_succ_le_zero j hj)
        | cons y ys =>
          have parts := List.cons.inj eq
          have sub := ih (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) px.2 py.2 parts.2
          exact ⟨congrArg Nat.succ sub.1,
            (congrArg (fun u => u :: xs) parts.1).trans (congrArg (List.cons y) sub.2)⟩

theorem neighboursPositive {q : Nat} {xs : List Nat} (h : Neighbours (q+1) xs) : Lower 1 xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    refine ⟨?_, ih h.2⟩
    cases h.1 with
    | inl eq => exact Nat.le_trans (Nat.succ_pos _) (Nat.le_of_eq eq.symm)
    | inr eq => exact Nat.le_trans (Nat.succ_pos _) (Nat.le_of_eq eq.symm)

theorem countAtMostLength (p : Nat) (xs : List Nat) : upperCount p xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change upperCount p xs + (if x = p+1 then 1 else 0) ≤ xs.length + 1
    apply Nat.add_le_add ih
    cases Nat.decEq x (p+1) with
    | isTrue eq =>
      rw [ite_eq_left eq]
      exact Nat.le_refl _
    | isFalse ne =>
      rw [ite_eq_right ne]
      exact Nat.zero_le _

def NewEntry (n q r : Nat) (ys : List Nat) : Prop :=
  Layer (n+1) (q+1) r (triangle (q+1)) ys ∧ ¬ (∃ xs : List Nat, raiseAll xs = ys)

def Description (n q r i : Nat) (xs : List Nat) : Prop :=
  i ≤ n ∧ xs.length = n ∧ Neighbours (q+1) xs ∧ upperCount (q+1) xs = r+(q+1)

theorem characterize {n q r : Nat} {ys : List Nat} :
    NewEntry n q r ys ↔
    ∃ i : Nat, ∃ xs : List Nat, Description n q r i xs ∧ insertZero i xs = ys := by
  constructor
  · intro new
    have low : Below 1 ys := by
      cases lowerOrBelow 1 ys with
      | inl positive => exact False.elim (new.2 ((inImage _).mpr positive))
      | inr z => exact z
    obtain ⟨i, xs, hi, rfl⟩ := removeZero low
    have h := new.1
    have len : xs.length = n := Nat.succ.inj ((insertionLength i xs).symm.trans h.1)
    have cost : excess (q+1) xs = 0 := by
      apply cancelRight (m := triangle (q+1))
      exact (insertionExcess _ _ _).symm.trans (h.2.2.trans (Nat.zero_add _).symm)
    have shape := (zeroExcess _ _).mp cost
    have top : upperCount (q+1) xs = r+(q+1) := by
      apply cancelLeft (m := (q+1)*xs.length)
      calc
        (q+1)*xs.length + upperCount (q+1) xs = mass xs := (countHigh shape).symm
        _ = mass (insertZero i xs) := (insertionMass _ _).symm
        _ = (q+1)*(n+1)+r := h.2.1
        _ = (q+1)*xs.length + (r+(q+1)) := by
          rw [len, Nat.mul_succ, Nat.add_right_comm, Nat.add_assoc]
    exact ⟨i, xs, ⟨Nat.le_trans hi (Nat.le_of_eq len), len, shape, top⟩, rfl⟩
  · intro witness
    obtain ⟨i, xs, desc, rfl⟩ := witness
    obtain ⟨_, len, shape, top⟩ := desc
    refine ⟨⟨(insertionLength _ _).trans (congrArg Nat.succ len), ?_, ?_⟩, ?_⟩
    · rw [insertionMass, countHigh shape, len, top, Nat.mul_succ, Nat.add_right_comm, Nat.add_assoc]
    · rw [insertionExcess, (zeroExcess _ _).mpr shape, Nat.zero_add]
    · exact fun h => insertionNotPositive i xs ((inImage _).mp h)

theorem uniqueDescription {n q r i j : Nat} {xs ys : List Nat}
    (x : Description n q r i xs) (y : Description n q r j ys)
    (e : insertZero i xs = insertZero j ys) : i = j ∧ xs = ys :=
  insertionUnique (Nat.le_trans x.1 (Nat.le_of_eq x.2.1.symm))
    (Nat.le_trans y.1 (Nat.le_of_eq y.2.1.symm))
    (neighboursPositive x.2.2.1) (neighboursPositive y.2.2.1) e

theorem sharpBoundary (n q r : Nat) :
    (∃ ys : List Nat, NewEntry n q r ys) ↔ r + (q + 1) ≤ n := by
  constructor
  · intro h
    obtain ⟨ys, new⟩ := h
    obtain ⟨i, xs, desc, _⟩ := characterize.mp new
    exact Nat.le_trans (Nat.le_of_eq desc.2.2.2.symm)
      (Nat.le_trans (countAtMostLength _ _) (Nat.le_of_eq desc.2.1))
  · intro room
    obtain ⟨xs, len, total, eq, high⟩ := attainable (q+1) room
    have e : mass xs = (q+1)*xs.length + (r+(q+1)) := by rw [len, total]
    have value : squares xs = bound xs.length (q+1) (r+(q+1)) := by rw [len, eq]
    have shape := (minimizers e).mp value
    exact ⟨insertZero 0 xs, characterize.mpr ⟨0, xs, ⟨Nat.zero_le _, len, shape, high⟩, rfl⟩⟩

end Boundary73

/- A count is witnessed by a map from a finite initial interval.
   Every in-range index is valid, every valid list has an index, and
   the map is one-to-one on the stated range. -/
namespace Counting73

def Count (P : List Nat → Prop) (n : Nat) : Prop :=
  ∃ f : Nat → List Nat,
    (∀ i : Nat, i < n → P (f i)) ∧
    (∀ xs : List Nat, P xs → ∃ i : Nat, i < n ∧ f i = xs) ∧
    (∀ i j : Nat, i < n → j < n → f i = f j → i = j)

def Image (P : List Nat → Prop) (f : List Nat → List Nat) (ys : List Nat) : Prop :=
  ∃ xs : List Nat, P xs ∧ f xs = ys

def Family (P : List Nat → Prop) (f : Nat → List Nat → List Nat) (k : Nat)
    (ys : List Nat) : Prop := ∃ i : Nat, ∃ xs : List Nat, i < k ∧ P xs ∧ f i xs = ys

theorem transfer {P Q : List Nat → Prop} {n : Nat} (h : Count P n)
    (equiv : ∀ xs, P xs ↔ Q xs) : Count Q n := by
  obtain ⟨f, valid, full, unique⟩ := h
  exact ⟨f, fun i hi => (equiv _).mp (valid i hi),
    fun xs hq => full xs ((equiv _).mpr hq), unique⟩

theorem empty {P : List Nat → Prop} (h : ∀ xs, ¬ P xs) : Count P 0 := by
  refine ⟨fun _ => [], ?_, ?_, ?_⟩
  · exact fun i hi => False.elim (Nat.not_succ_le_zero i hi)
  · exact fun xs hp => False.elim (h xs hp)
  · exact fun i _ hi => False.elim (Nat.not_succ_le_zero i hi)

theorem singleton {P : List Nat → Prop} (xs : List Nat) (h : P xs)
    (only : ∀ ys, P ys → ys = xs) : Count P 1 := by
  refine ⟨fun _ => xs, fun _ _ => h, fun ys p => ⟨0, Nat.succ_pos _, (only ys p).symm⟩, ?_⟩
  intro i j hi hj _
  exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)).trans
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)).symm

theorem image {P : List Nat → Prop} {n : Nat} {g : List Nat → List Nat}
    (h : Count P n) (one : ∀ xs ys, P xs → P ys → g xs = g ys → xs = ys) :
    Count (Image P g) n := by
  obtain ⟨f, valid, full, unique⟩ := h
  refine ⟨fun i => g (f i), ?_, ?_, ?_⟩
  · exact fun i hi => ⟨f i, valid i hi, rfl⟩
  · intro ys hy
    obtain ⟨xs, hp, e⟩ := hy
    obtain ⟨i, hi, value⟩ := full xs hp
    exact ⟨i, hi, (congrArg g value).trans e⟩
  · intro i j hi hj eq
    exact unique i j hi hj (one _ _ (valid i hi) (valid j hj) eq)

theorem indexSplit {i m n : Nat} (h : i < m+n) :
    i < m ∨ ∃ j : Nat, j < n ∧ i = m+j := by
  cases Nat.lt_or_ge i m with
  | inl lt => exact .inl lt
  | inr le =>
    obtain ⟨j, eq⟩ := Nat.le.dest le
    exact .inr ⟨j, Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq eq) h), eq.symm⟩

theorem disjointUnion {P Q : List Nat → Prop} {m n : Nat} (a : Count P m) (b : Count Q n)
    (disjoint : ∀ xs, P xs → Q xs → False) : Count (fun xs => P xs ∨ Q xs) (m+n) := by
  obtain ⟨f, vf, sf, uf⟩ := a
  obtain ⟨g, vg, sg, ug⟩ := b
  let u := fun i => if i < m then f i else g (i - m)
  have left (i : Nat) (hi : i < m) : u i = f i := ite_eq_left hi
  have right (i : Nat) : u (m+i) = g i := by
    unfold u
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right m i)), PairCounts73.dropPrefix]
  have distinct (i j : Nat) (hi : i < m) (hj : j < n) (eq : f i = g j) : False := by
    have claim : P (g j) := by
      rw [← eq]
      exact vf i hi
    exact disjoint _ claim (vg j hj)
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i hi
    cases indexSplit hi with
    | inl l =>
      rw [left i l]
      exact .inl (vf i l)
    | inr r =>
      obtain ⟨j, hj, rfl⟩ := r
      rw [right]
      exact .inr (vg j hj)
  · intro xs hx
    cases hx with
    | inl l =>
      obtain ⟨i, hi, e⟩ := sf xs l
      exact ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _), (left i hi).trans e⟩
    | inr r =>
      obtain ⟨i, hi, e⟩ := sg xs r
      exact ⟨m+i, Nat.add_lt_add_left hi _, (right i).trans e⟩
  · intro i j hi hj e
    cases indexSplit hi with
    | inl l =>
      cases indexSplit hj with
      | inl t => exact uf i j l t ((left i l).symm.trans (e.trans (left j t)))
      | inr t =>
        obtain ⟨v, hv, rfl⟩ := t
        exact False.elim (distinct i v l hv ((left i l).symm.trans (e.trans (right v))))
    | inr l =>
      obtain ⟨w, hw, rfl⟩ := l
      cases indexSplit hj with
      | inl t => exact False.elim (distinct j w t hw ((left j t).symm.trans (e.symm.trans (right w))))
      | inr t =>
        obtain ⟨v, hv, rfl⟩ := t
        exact congrArg (m+·) (ug w v hw hv ((right w).symm.trans (e.trans (right v))))

theorem family {P : List Nat → Prop} {f : Nat → List Nat → List Nat} {m k : Nat}
    (count : Count P m)
    (unique : ∀ i j xs ys, i < k → j < k → P xs → P ys → f i xs = f j ys → i = j ∧ xs = ys) :
    Count (Family P f k) (k*m) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    apply empty
    intro ys h
    obtain ⟨i, _, hi, _⟩ := h
    exact Nat.not_succ_le_zero i hi
  | succ k ih =>
    have first := ih (fun i j xs ys hi hj => unique i j xs ys (Nat.lt_succ_of_le (Nat.le_of_lt hi))
      (Nat.lt_succ_of_le (Nat.le_of_lt hj)))
    have last : Count (Image P (f k)) m :=
      image count (fun xs ys hx hy e =>
        (unique k k xs ys (Nat.lt_succ_self _) (Nat.lt_succ_self _) hx hy e).2)
    have separate : ∀ zs, Family P f k zs → Image P (f k) zs → False := by
      intro zs early late
      obtain ⟨i, xs, hi, hx, eq⟩ := early
      obtain ⟨ys, hy, e⟩ := late
      have tie := unique i k xs ys (Nat.le.step hi) (Nat.lt_succ_self k) hx hy (eq.trans e.symm)
      exact Nat.ne_of_lt hi tie.1
    rw [Nat.succ_mul]
    apply transfer (disjointUnion first last separate)
    intro zs
    constructor
    · intro h
      cases h with
      | inl early =>
        obtain ⟨i, xs, hi, hx, eq⟩ := early
        exact ⟨i, xs, Nat.le.step hi, hx, eq⟩
      | inr late =>
        obtain ⟨ys, hy, e⟩ := late
        exact ⟨k, ys, Nat.lt_succ_self _, hy, e⟩
    · intro h
      obtain ⟨i, xs, hi, hx, eq⟩ := h
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl e =>
        cases e
        exact .inr ⟨xs, hx, eq⟩
      | inr lt => exact .inl ⟨i, xs, lt, hx, eq⟩

end Counting73

/- The Pascal recurrence counts choices of the upper positions.
   Counts are expressed by bijections, including when the set is empty. -/
namespace LayerCounts73

open Occupancy73 Profiles73 Balance73 Translation73 Boundary73 Counting73

def binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, r+1 => binomial n (r+1) + binomial n r

def Balanced (n q r : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ Neighbours q xs ∧ upperCount q xs = r

theorem minimumLayer (n q r : Nat) (xs : List Nat) :
    Balanced n q r xs ↔ Layer n q r 0 xs := by
  constructor
  · intro h
    exact ⟨h.1, by rw [countHigh h.2.1, h.1, h.2.2], (zeroExcess _ _).mpr h.2.1⟩
  · intro h
    have shape := (zeroExcess _ _).mp h.2.2
    refine ⟨h.1, shape, cancelLeft (m := q*xs.length) ?_⟩
    exact (countHigh shape).symm.trans (h.2.1.trans (congrArg (fun z => q*z+r) h.1.symm))

theorem zeroUpper (n q : Nat) : Count (Balanced n q 0) 1 := by
  have shape : Neighbours q (uniformCounts q n) := uniformNeighbours (.inl rfl) _
  have ground : Layer n q 0 0 (uniformCounts q n) :=
    ⟨uniformCountsLength q n, uniformCountsMass q n, (zeroExcess _ _).mpr shape⟩
  apply singleton (uniformCounts q n) ((minimumLayer _ _ _ _).mpr ground)
  intro xs h
  have lower : Lower q xs := by
    have nn := h.2.1
    clear h
    induction xs with
    | nil => exact True.intro
    | cons x xs ih =>
      refine ⟨?_, ih nn.2⟩
      cases nn.1 with
      | inl eq => exact Nat.le_of_eq eq.symm
      | inr eq => exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq eq.symm)
  have tight : mass xs ≤ q*xs.length :=
    Nat.le_of_eq ((countHigh h.2.1).trans (congrArg (q*xs.length + ·) h.2.2))
  exact (fullBoxes q xs lower tight).trans (congrArg (uniformCounts q) h.1)

theorem prefixLow (q : Nat) (xs : List Nat) :
    upperCount q (q :: xs) = upperCount q xs := by
  change upperCount q xs + (if q = q+1 then 1 else 0) = upperCount q xs
  rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self q))]
  rfl

theorem prefixHigh (q : Nat) (xs : List Nat) :
    upperCount q ((q+1) :: xs) = upperCount q xs + 1 := by
  change upperCount q xs + (if q+1 = q+1 then 1 else 0) = upperCount q xs + 1
  rw [ite_eq_left rfl]

theorem headSplit (n q r : Nat) (ys : List Nat) :
    (Image (Balanced n q (r+1)) (List.cons q) ys ∨
      Image (Balanced n q r) (List.cons (q+1)) ys) ↔ Balanced (n+1) q (r+1) ys := by
  constructor
  · intro choice
    cases choice with
    | inl lo =>
      obtain ⟨xs, h, rfl⟩ := lo
      exact ⟨congrArg Nat.succ h.1, ⟨.inl rfl, h.2.1⟩, (prefixLow _ _).trans h.2.2⟩
    | inr hi =>
      obtain ⟨xs, h, rfl⟩ := hi
      exact ⟨congrArg Nat.succ h.1, ⟨.inr rfl, h.2.1⟩,
        (prefixHigh _ _).trans (congrArg Nat.succ h.2.2)⟩
  · intro h
    cases ys with
    | nil => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_eq h.1.symm))
    | cons x xs =>
      have len := Nat.succ.inj h.1
      cases h.2.1.1 with
      | inl eq =>
        subst x
        exact .inl ⟨xs, ⟨len, h.2.1.2, (prefixLow _ _).symm.trans h.2.2⟩, rfl⟩
      | inr eq =>
        subst x
        exact .inr ⟨xs, ⟨len, h.2.1.2, Nat.succ.inj ((prefixHigh _ _).symm.trans h.2.2)⟩, rfl⟩

theorem headCount {P : List Nat → Prop} {m : Nat} (x : Nat) (h : Count P m) :
    Count (Image P (List.cons x)) m :=
  image h (fun _ _ _ _ e => (List.cons.inj e).2)

theorem pascal (n q r : Nat) : Count (Balanced n q r) (binomial n r) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => exact zeroUpper 0 q
    | succ r =>
      apply empty
      intro xs h
      have le : r+1 ≤ 0 :=
        Nat.le_trans (Nat.le_of_eq h.2.2.symm) (Nat.le_trans (countAtMostLength _ _) (Nat.le_of_eq h.1))
      exact Nat.not_succ_le_zero _ le
  | succ n ih =>
    cases r with
    | zero => exact zeroUpper _ _
    | succ r =>
      have lo := headCount q (ih (r+1))
      have hi := headCount (q+1) (ih r)
      have disjoint : ∀ ys, Image (Balanced n q (r+1)) (List.cons q) ys →
          Image (Balanced n q r) (List.cons (q+1)) ys → False := by
        intro ys left right
        obtain ⟨xs, _, e⟩ := left
        obtain ⟨zs, _, f⟩ := right
        exact Nat.ne_of_lt (Nat.lt_succ_self q) (List.cons.inj (e.trans f.symm)).1
      exact transfer (disjointUnion lo hi disjoint) (headSplit n q r)

theorem groundCount (n q r : Nat) : Count (Layer n q r 0) (binomial n r) :=
  transfer (pascal n q r) (minimumLayer n q r)

theorem insertionFamily (n q r : Nat) (ys : List Nat) :
    Family (Balanced n (q+1) (r+(q+1))) insertZero (n+1) ys ↔ NewEntry n q r ys := by
  apply Iff.trans _ characterize.symm
  constructor
  · intro h
    obtain ⟨i, xs, hi, spec, eq⟩ := h
    exact ⟨i, xs, ⟨Nat.le_of_lt_succ hi, spec⟩, eq⟩
  · intro h
    obtain ⟨i, xs, desc, eq⟩ := h
    exact ⟨i, xs, Nat.lt_succ_of_le desc.1, desc.2, eq⟩

theorem boundaryCount (n q r : Nat) :
    Count (NewEntry n q r) ((n+1) * binomial n (r+(q+1))) := by
  apply transfer _ (insertionFamily n q r)
  apply family (pascal _ _ _)
  intro i j xs ys hi hj hx hy eq
  exact uniqueDescription (n := n) (q := q) (r := r) ⟨Nat.le_of_lt_succ hi, hx⟩
    ⟨Nat.le_of_lt_succ hj, hy⟩ eq

theorem translateCount {n q r g k : Nat} (small : g < triangle (q+1))
    (count : Count (Layer n q r g) k) : Count (Layer n (q+1) r g) k := by
  have img : Count (Image (Layer n q r g) raiseAll) k :=
    image count (fun _ _ _ _ eq => injective eq)
  apply transfer img
  intro ys
  constructor
  · intro t
    obtain ⟨xs, p, rfl⟩ := t
    exact layerForward p
  · intro h
    have inv := layerInverse small h
    exact ⟨lowerAll ys, inv.1, inv.2⟩

theorem countAtThreshold {n q r k : Nat}
    (count : Count (Layer (n+1) q r (triangle (q+1))) k) :
    Count (Layer (n+1) (q+1) r (triangle (q+1))) (k + (n+1)*binomial n (r+(q+1))) := by
  have img : Count (Image (Layer (n+1) q r (triangle (q+1))) raiseAll) k :=
    image count (fun _ _ _ _ eq => injective eq)
  have separate : ∀ ys, Image (Layer (n+1) q r (triangle (q+1))) raiseAll ys →
      NewEntry n q r ys → False := by
    intro ys old new
    obtain ⟨xs, _, eq⟩ := old
    exact new.2 ⟨xs, eq⟩
  apply transfer (disjointUnion img (boundaryCount _ _ _) separate)
  intro ys
  constructor
  · intro t
    cases t with
    | inl old =>
      obtain ⟨xs, p, rfl⟩ := old
      exact layerForward p
    | inr new => exact new.1
  · intro h
    cases lowerOrBelow 1 ys with
    | inl pos =>
      have eq := raiseLower pos
      refine .inl ⟨lowerAll ys, layerReflect ?_, eq⟩
      rw [eq]
      exact h
    | inr low =>
      obtain ⟨i, xs, _, rfl⟩ := removeZero low
      exact .inr ⟨h, fun old => insertionNotPositive i xs ((inImage _).mp old)⟩

end LayerCounts73

namespace Counting73

/- For the induction remove one range position and fill its place with
   the last value. This proves uniqueness without a choice principle. -/
theorem intervalBound {n m : Nat} (f g : Nat → List Nat)
    (distinct : ∀ i j, i < n → j < n → f i = f j → i = j)
    (included : ∀ i, i < n → ∃ j : Nat, j < m ∧ g j = f i) : n ≤ m := by
  induction n generalizing m g with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨z, hz, last⟩ := included n (Nat.lt_succ_self n)
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero z hz)
    | succ m =>
      let h := fun j => if j = z then g m else g j
      apply Nat.succ_le_succ
      apply ih h (fun i j hi hj => distinct i j (Nat.le.step hi) (Nat.le.step hj))
      intro i hi
      obtain ⟨j, hj, tie⟩ := included i (Nat.le.step hi)
      have ne : j ≠ z := by
        intro eq
        have same : f i = f n := tie.symm.trans ((congrArg g eq).trans last)
        exact Nat.ne_of_lt hi (distinct i n (Nat.le.step hi) (Nat.lt_succ_self _) same)
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
      | inr lt => exact ⟨j, lt, (show h j = g j from ite_eq_right ne).trans tie⟩
      | inl atEnd =>
        have before : z < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hz)
          (fun eq => ne (atEnd.trans eq.symm))
        exact ⟨z, before, (show h z = g m from ite_eq_left rfl).trans
          ((congrArg g atEnd.symm).trans tie)⟩

theorem subset {P Q : List Nat → Prop} {n m : Nat}
    (small : Count P n) (large : Count Q m) (sub : ∀ xs, P xs → Q xs) : n ≤ m := by
  obtain ⟨f, hf, _, inject⟩ := small
  obtain ⟨g, _, hg, _⟩ := large
  exact intervalBound f g inject (fun i hi => hg _ (sub _ (hf i hi)))

theorem unique {P : List Nat → Prop} {n m : Nat} (a : Count P n) (b : Count P m) : n = m :=
  Nat.le_antisymm (subset a b (fun _ h => h)) (subset b a (fun _ h => h))

def partialSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => partialSum f n + f n

def UnionTo (P : Nat → List Nat → Prop) (k : Nat) (xs : List Nat) : Prop :=
  ∃ i, i < k ∧ P i xs

theorem indexedSum {P : Nat → List Nat → Prop} {f : Nat → Nat} {k : Nat}
    (sizes : ∀ i, i < k → Count (P i) (f i))
    (different : ∀ i j xs, i < k → j < k → P i xs → P j xs → i = j) :
    Count (UnionTo P k) (partialSum f k) := by
  induction k with
  | zero =>
    apply empty
    intro xs h
    obtain ⟨i, bad, _⟩ := h
    exact Nat.not_succ_le_zero _ bad
  | succ k ih =>
    have head := ih (fun i hi => sizes i (Nat.le.step hi))
      (fun i j xs hi hj => different i j xs (Nat.le.step hi) (Nat.le.step hj))
    have tail := sizes k (Nat.lt_succ_self _)
    have separate : ∀ xs, UnionTo P k xs → P k xs → False := by
      intro xs first last
      obtain ⟨i, hi, p⟩ := first
      exact Nat.ne_of_lt hi (different i k xs (Nat.le.step hi) (Nat.lt_succ_self _) p last)
    apply transfer (disjointUnion head tail separate)
    intro xs
    constructor
    · intro h
      cases h with
      | inl left =>
        obtain ⟨i, hi, p⟩ := left
        exact ⟨i, Nat.le.step hi, p⟩
      | inr right => exact ⟨k, Nat.lt_succ_self _, right⟩
    · intro h
      obtain ⟨i, hi, p⟩ := h
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl eq =>
        subst i
        exact .inr p
      | inr lt => exact .inl ⟨i, lt, p⟩

end Counting73

/- Finite coefficients at arbitrary total m. The first entry partitions
   a set of lists into disjoint subsets. -/
namespace Coefficients73

open Occupancy73 Profiles73 PairCounts73 Balance73 Translation73 Counting73 LayerCounts73

def fee (q x : Nat) : Nat := triangle (distance q x)

def Slice (n q m g : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ mass xs = m ∧ excess q xs = g

def WithHead (n q m g x : Nat) (ys : List Nat) : Prop :=
  ∃ xs : List Nat, x :: xs = ys ∧ Slice (n+1) q m g ys

def coeff (q : Nat) : Nat → Nat → Nat → Nat
  | 0, m, g => if m+g = 0 then 1 else 0
  | n+1, m, g =>
    partialSum (fun x => if fee q x ≤ g then coeff q n (m-x) (g-fee q x) else 0) (m+1)

theorem initial {q m g : Nat} {xs : List Nat} (h : Slice 0 q m g xs) :
    xs = [] ∧ m = 0 ∧ g = 0 := by
  cases xs with
  | nil => exact ⟨rfl, h.2.1.symm, h.2.2.symm⟩
  | cons x xs => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_eq h.1))

theorem start (q m g : Nat) : Count (Slice 0 q m g) (coeff q 0 m g) := by
  rw [coeff]
  cases Nat.decEq (m+g) 0 with
  | isTrue h =>
    rw [ite_eq_left h]
    have e := Nat.add_eq_zero_iff.mp h
    exact singleton [] ⟨rfl, e.1.symm, e.2.symm⟩ (fun _ p => (initial p).1)
  | isFalse h =>
    rw [ite_eq_right h]
    exact empty (fun xs p => h (Nat.add_eq_zero_iff.mpr (initial p).2))

theorem removeTerm {x y t : Nat} (h : x ≤ t) : y + x = t ↔ y = t - x := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  rw [dropPrefix, Nat.add_comm x d]
  exact ⟨cancelRight, fun e => congrArg (· + x) e⟩

theorem headValid {x q m g n : Nat} {xs : List Nat} (h : Slice (n+1) q m g (x :: xs)) :
    x ≤ m ∧ fee q x ≤ g :=
  ⟨Nat.le_trans (Nat.le_add_left x (mass xs)) (Nat.le_of_eq h.2.1),
   Nat.le_trans (Nat.le_add_left (fee q x) (excess q xs)) (Nat.le_of_eq h.2.2)⟩

theorem headTail {x q m g n : Nat} (hx : x ≤ m) (hc : fee q x ≤ g) (ys : List Nat) :
    Image (Slice n q (m-x) (g-fee q x)) (List.cons x) ys ↔ WithHead n q m g x ys := by
  constructor
  · intro h
    obtain ⟨xs, s, rfl⟩ := h
    exact ⟨xs, rfl, congrArg Nat.succ s.1, (removeTerm hx).mpr s.2.1, (removeTerm hc).mpr s.2.2⟩
  · intro h
    obtain ⟨xs, rfl, s⟩ := h
    exact ⟨xs, ⟨Nat.succ.inj s.1, (removeTerm hx).mp s.2.1, (removeTerm hc).mp s.2.2⟩, rfl⟩

theorem partition (n q m g : Nat) (ys : List Nat) :
    UnionTo (WithHead n q m g) (m+1) ys ↔ Slice (n+1) q m g ys := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, s⟩ := h
    exact s
  · intro h
    cases ys with
    | nil => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_eq h.1.symm))
    | cons x xs => exact ⟨x, Nat.lt_succ_of_le (headValid h).1, xs, rfl, h⟩

theorem enumerate (q n m g : Nat) : Count (Slice n q m g) (coeff q n m g) := by
  induction n generalizing m g with
  | zero => exact start _ _ _
  | succ n ih =>
    rw [coeff]
    apply transfer _ (partition n q m g)
    apply indexedSum
    · intro x hx
      cases Nat.decLe (fee q x) g with
      | isTrue le =>
        rw [ite_eq_left le]
        exact transfer (headCount x (ih _ _)) (headTail (Nat.le_of_lt_succ hx) le)
      | isFalse impossible =>
        rw [ite_eq_right impossible]
        apply empty
        intro ys h
        obtain ⟨xs, rfl, s⟩ := h
        exact impossible (headValid s).2
    · intro i j ys _ _ a b
      obtain ⟨xs, e, _⟩ := a
      obtain ⟨zs, f, _⟩ := b
      exact (List.cons.inj (e.trans f.symm)).1

def level (n q r g : Nat) : Nat := coeff q n (q*n+r) g

theorem represents (n q r g : Nat) : Count (Layer n q r g) (level n q r g) :=
  enumerate _ _ _ _

theorem ground (n q r : Nat) : level n q r 0 = binomial n r :=
  Counting73.unique (represents _ _ _ _) (groundCount _ _ _)

theorem unchanged {q g : Nat} (small : g < triangle (q+1)) (n r : Nat) :
    level n (q+1) r g = level n q r g :=
  Counting73.unique (represents _ _ _ _) (translateCount small (represents _ _ _ _))

theorem threshold (n q r : Nat) :
    level (n+1) (q+1) r (triangle (q+1)) =
    level (n+1) q r (triangle (q+1)) + (n+1) * binomial n (r+(q+1)) :=
  Counting73.unique (represents _ _ _ _) (countAtThreshold (represents _ _ _ _))

end Coefficients73

namespace Coefficients73

open Occupancy73 Balance73 Translation73 Counting73

theorem degreeEquivalence (n q r g : Nat) (xs : List Nat) :
    Layer n q r g xs ↔
      xs.length = n ∧ mass xs = q*n+r ∧ squares xs = bound n q r + 2*g := by
  constructor
  · intro h
    have e : mass xs = q*xs.length+r := h.2.1.trans (congrArg (fun t => q*t+r) h.1.symm)
    exact ⟨h.1, h.2.1, by rw [exactExcess e, h.1, h.2.2]⟩
  · intro h
    have e : mass xs = q*xs.length+r := h.2.1.trans (congrArg (fun t => q*t+r) h.1.symm)
    have eq : 2 * excess q xs = 2*g := by
      apply cancelLeft (m := bound n q r)
      calc
        bound n q r + 2 * excess q xs = bound xs.length q r + 2 * excess q xs := by rw [h.1]
        _ = squares xs := (exactExcess e).symm
        _ = bound n q r + 2*g := h.2.2
    exact ⟨h.1, h.2.1, Nat.le_antisymm
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq eq) (Nat.succ_pos 1))
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq eq.symm) (Nat.succ_pos 1))⟩

theorem degreeCount (n q r g : Nat) :
    Count (fun xs => xs.length = n ∧ mass xs = q*n+r ∧
      squares xs = bound n q r + 2*g) (level n q r g) :=
  transfer (represents n q r g) (degreeEquivalence n q r g)

end Coefficients73

namespace Reflection73

open Occupancy73 Profiles73 PairCounts73 Balance73 Translation73 Counting73 Coefficients73

def cap (q : Nat) := q + (q+1)

def mirror (m : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (m-x) :: mirror m xs

theorem withinCap {q x : Nat} (small : triangle (distance q x) < triangle (q+1)) :
    x ≤ cap q := by
  apply Nat.le_of_not_lt
  intro big
  have le : (q+1) + (q+1) ≤ x :=
    Nat.le_trans (Nat.le_of_eq (Nat.succ_add q (q+1))) big
  obtain ⟨t, e⟩ := Nat.le.dest le
  have repr : x = q+1 + (q+1 + t) := e.symm.trans (Nat.add_assoc _ _ _)
  have dist : distance q x = q+1+t :=
    (congrArg (distance q) repr).trans (upperDistance _ _)
  have far : q+1 ≤ distance q x := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq dist.symm)
  exact Nat.not_lt_of_ge (triangleOrder far) small

theorem bounded {q : Nat} {xs : List Nat} (small : excess q xs < triangle (q+1)) :
    Upper (cap q) xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    have front := Nat.lt_of_le_of_lt (Nat.le_add_left (triangle (distance q x)) (excess q xs)) small
    have rest := Nat.lt_of_le_of_lt (Nat.le_add_right (excess q xs) (triangle (distance q x))) small
    exact ⟨withinCap front, ih rest⟩

theorem lowerSide {q x y : Nat} (lo : x ≤ q) (e : x+y = cap q) :
    distance q x = distance q y := by
  obtain ⟨d, eq⟩ := Nat.le.dest lo
  have high : y = q+1+d := by
    apply cancelLeft (m := x)
    calc
      x+y = q+(q+1) := e
      _ = x+d+(q+1) := congrArg (· + (q+1)) eq.symm
      _ = x+(q+1)+d := Nat.add_right_comm _ _ _
      _ = x+(q+1+d) := Nat.add_assoc _ _ _
  have lhs : distance q x = d := (congrArg (fun a => distance a x) eq.symm).trans (lowerDistance x d)
  have rhs : distance q y = d := (congrArg (distance q) high).trans (upperDistance _ _)
  exact lhs.trans rhs.symm

theorem distanceSymmetry {q x y : Nat} (e : x+y = cap q) :
    distance q x = distance q y := by
  cases Nat.lt_or_ge q x with
  | inl lt =>
    have le : y ≤ q := by
      apply addReflect (m := q+1)
      exact Nat.le_trans (Nat.add_le_add_right lt y) (Nat.le_of_eq (e.trans (Nat.add_comm _ _)))
    exact (lowerSide le ((Nat.add_comm _ _).trans e)).symm
  | inr le => exact lowerSide le e

theorem complement {m x : Nat} (h : x ≤ m) : x + (m-x) = m := by
  obtain ⟨t, rfl⟩ := Nat.le.dest h
  rw [dropPrefix]

theorem undoEntry {m x : Nat} (h : x ≤ m) : m - (m-x) = x :=
  ((removeTerm (Nat.sub_le m x)).mp (complement h)).symm

theorem length (m : Nat) (xs : List Nat) : (mirror m xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

theorem undo {m : Nat} {xs : List Nat} (h : Upper m xs) : mirror m (mirror m xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (congrArg (fun t => t :: mirror m (mirror m xs)) (undoEntry h.1)).trans
      (congrArg (List.cons x) (ih h.2))

theorem total {m : Nat} {xs : List Nat} (h : Upper m xs) :
    mass xs + mass (mirror m xs) = m*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    calc
      mass (x :: xs) + mass (mirror m (x :: xs)) =
        (mass xs + mass (mirror m xs)) + (x + (m-x)) := Nat.add_add_add_comm _ _ _ _
      _ = m*xs.length+m := by rw [ih h.2, complement h.1]
      _ = m*(x :: xs).length := rfl

theorem preserves {q : Nat} {xs : List Nat} (h : Upper (cap q) xs) :
    excess q (mirror (cap q) xs) = excess q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change excess q (mirror (cap q) xs) + triangle (distance q (cap q-x)) =
      excess q xs + triangle (distance q x)
    rw [ih h.2, distanceSymmetry (complement h.1)]

theorem layerBound {q n r g : Nat} {xs : List Nat} (small : g < triangle (q+1))
    (h : Layer n q r g xs) : Upper (cap q) xs :=
  bounded (Nat.lt_of_le_of_lt (Nat.le_of_eq h.2.2) small)

theorem reflect {n q r s g : Nat} {xs : List Nat} (split : r+s=n) (small : g < triangle (q+1))
    (h : Layer n q r g xs) : Layer n q s g (mirror (cap q) xs) := by
  have bound := layerBound small h
  refine ⟨(length _ _).trans h.1, cancelLeft (m := mass xs) ?_, (preserves bound).trans h.2.2⟩
  calc
    mass xs + mass (mirror (cap q) xs) = cap q * xs.length := total bound
    _ = q*n + (q*n+n) := by rw [h.1, cap, collect, Nat.succ_mul]
    _ = q*n + q*n + (r+s) := by rw [split, Nat.add_assoc]
    _ = (q*n+r)+(q*n+s) := Nat.add_add_add_comm _ _ _ _
    _ = mass xs + (q*n+s) := congrArg (· + (q*n+s)) h.2.1.symm

theorem symmetry {n q r s g : Nat} (split : r+s=n) (small : g < triangle (q+1)) :
    level n q r g = level n q s g := by
  have one : ∀ xs ys, Layer n q r g xs → Layer n q r g ys →
      mirror (cap q) xs = mirror (cap q) ys → xs = ys := by
    intro xs ys a b eq
    exact (undo (layerBound small a)).symm.trans
      ((congrArg (mirror (cap q)) eq).trans (undo (layerBound small b)))
  apply Counting73.unique _ (represents n q s g)
  apply transfer (image (represents n q r g) one)
  intro ys
  constructor
  · intro entry
    obtain ⟨xs, h, rfl⟩ := entry
    exact reflect split small h
  · intro h
    have rev := (Nat.add_comm s r).trans split
    exact ⟨mirror (cap q) ys, reflect rev small h, undo (layerBound small h)⟩

end Reflection73

/- An arbitrary list has a binary indicator of its zero positions.
   Erasing those positions and decreasing the remaining entries by one
   produces a second list. The two lists determine the original one. -/
namespace ZeroEntries73

open Occupancy73 Profiles73 PairCounts73 Balance73 Translation73 LayerCounts73

def marks : List Nat → List Nat
  | [] => []
  | 0 :: ys => 1 :: marks ys
  | (_ + 1) :: ys => 0 :: marks ys

def remove : List Nat → List Nat
  | [] => []
  | 0 :: ys => remove ys
  | (x+1) :: ys => x :: remove ys

def restore : List Nat → List Nat → List Nat
  | [], _ => []
  | 0 :: _, [] => []
  | 0 :: bs, x :: xs => (x+1) :: restore bs xs
  | (_+1) :: bs, xs => 0 :: restore bs xs

def zeros (ys : List Nat) : Nat := upperCount 0 (marks ys)

theorem zerosFront (ys : List Nat) : zeros (0 :: ys) = zeros ys + 1 := prefixHigh 0 _
theorem zerosOther (x : Nat) (ys : List Nat) : zeros ((x+1) :: ys) = zeros ys := prefixLow 0 _

theorem marksLength (ys : List Nat) : (marks ys).length = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | zero => exact congrArg Nat.succ ih
    | succ _ => exact congrArg Nat.succ ih

theorem marksBinary (ys : List Nat) : Neighbours 0 (marks ys) := by
  induction ys with
  | nil => exact True.intro
  | cons y ys ih =>
    cases y with
    | zero => exact ⟨.inr rfl, ih⟩
    | succ _ => exact ⟨.inl rfl, ih⟩

theorem marksValid (ys : List Nat) : Balanced ys.length 0 (zeros ys) (marks ys) :=
  ⟨marksLength _, marksBinary _, rfl⟩

theorem removeLength (ys : List Nat) : (remove ys).length + zeros ys = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | zero =>
      rw [zerosFront]
      exact congrArg Nat.succ ih
    | succ x =>
      rw [zerosOther]
      exact (Nat.succ_add (remove ys).length _).trans (congrArg Nat.succ ih)

theorem zerosBound (ys : List Nat) : zeros ys ≤ ys.length :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (removeLength ys))

theorem removeMass (ys : List Nat) : mass ys = mass (remove ys) + (remove ys).length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | zero => exact ih
    | succ x =>
      exact (congrArg (· + (x+1)) ih).trans
        (Nat.add_add_add_comm (mass (remove ys)) (remove ys).length x 1)

theorem removeExcess (q : Nat) (ys : List Nat) :
    excess (q+1) ys = excess q (remove ys) + triangle (q+1) * zeros ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | zero =>
      change excess (q+1) ys + triangle (distance (q+1) 0) =
        excess q (remove ys) + triangle (q+1)*zeros (0 :: ys)
      rw [zeroDistance, ih, zerosFront, Nat.mul_succ, Nat.add_assoc]
    | succ x =>
      change excess (q+1) ys + triangle (distance (q+1) (x+1)) =
        (excess q (remove ys) + triangle (distance q x)) + triangle (q+1)*zeros ((x+1) :: ys)
      rw [raiseDistance, ih, zerosOther, Nat.add_right_comm]

theorem rebuild (ys : List Nat) : restore (marks ys) (remove ys) = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | zero => exact congrArg (List.cons 0) ih
    | succ x => exact congrArg (List.cons (x+1)) ih

theorem extract {bs xs : List Nat} (binary : Neighbours 0 bs)
    (lengths : xs.length + upperCount 0 bs = bs.length) :
    marks (restore bs xs) = bs ∧ remove (restore bs xs) = xs := by
  induction bs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_eq lengths))
  | cons b bs ih =>
    cases binary.1 with
    | inl zero =>
      subst b
      have eq : xs.length + upperCount 0 bs = bs.length + 1 :=
        (congrArg (xs.length + ·) (prefixLow _ _).symm).trans lengths
      cases xs with
      | nil =>
        have bad : bs.length + 1 ≤ bs.length :=
          Nat.le_trans (Nat.le_of_eq (eq.symm.trans (Nat.zero_add _)))
            (Boundary73.countAtMostLength 0 bs)
        exact False.elim (Nat.lt_irrefl _ bad)
      | cons x xs =>
        have tails := Nat.succ.inj ((Nat.succ_add xs.length (upperCount 0 bs)).symm.trans eq)
        have inverse := ih binary.2 tails
        exact ⟨congrArg (List.cons 0) inverse.1, congrArg (List.cons x) inverse.2⟩
    | inr one =>
      subst b
      have eq : xs.length + (upperCount 0 bs + 1) = bs.length + 1 :=
        (congrArg (xs.length + ·) (prefixHigh _ _).symm).trans lengths
      have inverse := ih binary.2 (Nat.succ.inj eq)
      exact ⟨congrArg (List.cons 1) inverse.1, inverse.2⟩

theorem uniqueRestoration {bs cs xs ys : List Nat}
    (left : Neighbours 0 bs) (right : Neighbours 0 cs)
    (lenB : xs.length + upperCount 0 bs = bs.length)
    (lenC : ys.length + upperCount 0 cs = cs.length)
    (eq : restore bs xs = restore cs ys) : bs = cs ∧ xs = ys := by
  have a := extract left lenB
  have b := extract right lenC
  exact ⟨a.1.symm.trans ((congrArg marks eq).trans b.1),
    a.2.symm.trans ((congrArg remove eq).trans b.2)⟩

end ZeroEntries73

namespace Counting73

def ProductImage (P Q : List Nat → Prop) (f : List Nat → List Nat → List Nat)
    (ys : List Nat) : Prop := ∃ bs xs, P bs ∧ Q xs ∧ f bs xs = ys

theorem product {P Q : List Nat → Prop} {f : List Nat → List Nat → List Nat} {p k : Nat}
    (first : Count P p) (second : Count Q k)
    (one : ∀ bs cs xs ys, P bs → P cs → Q xs → Q ys → f bs xs = f cs ys → bs = cs ∧ xs = ys) :
    Count (ProductImage P Q f) (p*k) := by
  obtain ⟨u, valid, full, distinct⟩ := first
  have index : ∀ i j xs ys, i < p → j < p → Q xs → Q ys →
      f (u i) xs = f (u j) ys → i = j ∧ xs = ys := by
    intro i j xs ys hi hj a b e
    have together := one _ _ _ _ (valid i hi) (valid j hj) a b e
    exact ⟨distinct i j hi hj together.1, together.2⟩
  apply transfer (family (f := fun i => f (u i)) second index)
  intro ys
  constructor
  · intro h
    obtain ⟨i, xs, hi, hx, e⟩ := h
    exact ⟨u i, xs, valid i hi, hx, e⟩
  · intro h
    obtain ⟨bs, xs, hb, hx, e⟩ := h
    obtain ⟨i, hi, val⟩ := full bs hb
    exact ⟨i, xs, hi, hx, (congrArg (fun b => f b xs) val).trans e⟩

end Counting73

/- Partitioning by the exact number of zeros is disjoint at every
   degree, even when selecting just one zero would count a list twice. -/
namespace ZeroLayers73

open Occupancy73 Profiles73 Balance73 Translation73 Counting73 LayerCounts73 Coefficients73 ZeroEntries73

def Part (n q r g z : Nat) (ys : List Nat) : Prop := Layer n (q+1) r g ys ∧ zeros ys = z

def partSize (n q r g z : Nat) : Nat :=
  if triangle (q+1) * z ≤ g then
    binomial n z * level (n-z) q (r+(q+1)*z) (g-triangle (q+1)*z)
  else 0

theorem reassembleMass (k z q r : Nat) :
    q*k + (r+(q+1)*z) + k = (q+1)*(k+z)+r := by
  calc
    q*k + (r+(q+1)*z) + k = q*k + k + (r+(q+1)*z) := Nat.add_right_comm _ _ _
    _ = (q+1)*k + ((q+1)*z+r) := by rw [Nat.succ_mul q k, Nat.add_comm r]
    _ = (q+1)*k + (q+1)*z + r := (Nat.add_assoc _ _ _).symm
    _ = (q+1)*(k+z)+r := congrArg (· + r) (Nat.mul_add _ _ _).symm

theorem partBound {n q r g z : Nat} {ys : List Nat} (s : Part n q r g z ys) :
    z ≤ n ∧ triangle (q+1)*z ≤ g := by
  constructor
  · exact Nat.le_trans (Nat.le_of_eq s.2.symm) (Nat.le_trans (zerosBound _) (Nat.le_of_eq s.1.1))
  · calc
      triangle (q+1)*z = triangle (q+1)*zeros ys := congrArg (triangle (q+1) * ·) s.2.symm
      _ ≤ excess q (remove ys) + triangle (q+1)*zeros ys := Nat.le_add_left _ _
      _ = excess (q+1) ys := (removeExcess _ _).symm
      _ = g := s.1.2.2

theorem separate {n q r g z k t : Nat} (len : k+z=n) (cost : t+triangle (q+1)*z=g)
    (ys : List Nat) :
    Part n q r g z ys ↔
      Balanced n 0 z (marks ys) ∧ Layer k q (r+(q+1)*z) t (remove ys) := by
  constructor
  · intro h
    have shape : Balanced n 0 z (marks ys) :=
      ⟨(marksLength ys).trans h.1.1, marksBinary ys, h.2⟩
    have size : (remove ys).length = k := by
      apply cancelRight (m := z)
      exact (congrArg ((remove ys).length + ·) h.2.symm).trans
        ((removeLength ys).trans (h.1.1.trans len.symm))
    refine ⟨shape, size, cancelRight (m := k) ?_, cancelRight (m := triangle (q+1)*z) ?_⟩
    · calc
        mass (remove ys) + k = mass ys :=
          (congrArg (mass (remove ys) + ·) size.symm).trans (removeMass ys).symm
        _ = (q+1)*n+r := h.1.2.1
        _ = q*k + (r+(q+1)*z) + k := by rw [reassembleMass, len]
    · calc
        excess q (remove ys) + triangle (q+1)*z = excess (q+1) ys := by
          rw [← h.2, removeExcess]
        _ = g := h.1.2.2
        _ = t+triangle (q+1)*z := cost.symm
  · intro both
    have shape := both.1
    have remain := both.2
    have size : ys.length = n := (marksLength ys).symm.trans shape.1
    have nz : zeros ys = z := shape.2.2
    refine ⟨⟨size, ?_, ?_⟩, nz⟩
    · rw [removeMass, remain.1, remain.2.1, reassembleMass, len]
    · rw [removeExcess, nz, remain.2.2, cost]

theorem fits {n q z k r t : Nat} {bs xs : List Nat}
    (len : k+z=n) (mask : Balanced n 0 z bs) (rest : Layer k q r t xs) :
    xs.length + upperCount 0 bs = bs.length := by
  rw [rest.1, mask.2.2, len, mask.1]

theorem partCountExact {n q r g z k t : Nat} (len : k+z=n) (cost : t+triangle (q+1)*z=g) :
    Count (Part n q r g z) (binomial n z * level k q (r+(q+1)*z) t) := by
  have one : ∀ bs cs xs ys,
      Balanced n 0 z bs → Balanced n 0 z cs →
      Layer k q (r+(q+1)*z) t xs → Layer k q (r+(q+1)*z) t ys →
      restore bs xs = restore cs ys → bs = cs ∧ xs = ys := by
    intro bs cs xs ys hb hc hx hy eq
    exact uniqueRestoration hb.2.1 hc.2.1 (fits len hb hx) (fits len hc hy) eq
  apply transfer (product (pascal _ _ _) (represents _ _ _ _) one)
  intro ys
  apply Iff.trans _ (separate len cost ys).symm
  constructor
  · intro s
    obtain ⟨bs, xs, hb, hx, rfl⟩ := s
    have both := extract hb.2.1 (fits len hb hx)
    rw [both.1, both.2]
    exact ⟨hb,hx⟩
  · intro s
    exact ⟨marks ys, remove ys, s.1, s.2, rebuild ys⟩

theorem partCount {n z : Nat} (hz : z ≤ n) (q r g : Nat) :
    Count (Part n q r g z) (partSize n q r g z) := by
  unfold partSize
  cases Nat.decLe (triangle (q+1)*z) g with
  | isTrue hg =>
    rw [ite_eq_left hg]
    exact partCountExact ((removeTerm hz).mpr rfl) ((removeTerm hg).mpr rfl)
  | isFalse impossible =>
    rw [ite_eq_right impossible]
    exact empty (fun _ h => impossible (partBound h).2)

theorem zeroPartition (n q r g : Nat) :
    level n (q+1) r g = partialSum (partSize n q r g) (n+1) := by
  apply Counting73.unique (represents _ _ _ _)
  have classes := indexedSum (P := Part n q r g) (f := partSize n q r g) (k := n+1)
    (fun _ hi => partCount (Nat.le_of_lt_succ hi) q r g)
    (fun _ _ _ _ _ a b => a.2.symm.trans b.2)
  apply transfer classes
  intro ys
  constructor
  · intro h
    obtain ⟨_, _, p⟩ := h
    exact p.1
  · intro h
    exact ⟨zeros ys, Nat.lt_succ_of_le (Nat.le_trans (zerosBound _) (Nat.le_of_eq h.1)), h, rfl⟩

end ZeroLayers73

/- A marked zero gives a different counting problem. These identities
   distinguish the number of positions from the number of lists. -/
namespace Marked73

open Occupancy73 Profiles73 PairCounts73 Balance73 Translation73 Counting73 LayerCounts73
open Coefficients73 ZeroLayers73

def marked (n q r g : Nat) : Nat :=
  partialSum (fun z => z * partSize n q r g z) (n+1)

def extra (n q r g : Nat) : Nat :=
  partialSum (fun z => (z-1) * partSize n q r g z) (n+1)

theorem chooseNone (n : Nat) : binomial n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ _ => rfl

theorem chooseOne (n : Nat) : binomial n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change binomial n 1 + binomial n 0 = n+1
    rw [ih, chooseNone]

theorem markedChoices (n z : Nat) :
    (z+1) * binomial (n+1) (z+1) = (n+1) * binomial n z := by
  induction n generalizing z with
  | zero =>
    cases z with
    | zero => rfl
    | succ z => rfl
  | succ n ih =>
    cases z with
    | zero =>
      rw [chooseNone, chooseOne, Nat.mul_one, Nat.mul_comm 1, Nat.mul_one]
    | succ z =>
      calc
        (z+1+1) * binomial (n+1+1) (z+1+1) =
          (z+1+1) * (binomial (n+1) (z+1+1) + binomial (n+1) (z+1)) := rfl
        _ = (n+1) * binomial n (z+1) + ((z+1)*binomial (n+1) (z+1) + binomial (n+1) (z+1)) := by
          rw [Nat.mul_add, ih (z+1), Nat.succ_mul (z+1) (binomial (n+1) (z+1))]
        _ = (n+1) * binomial n (z+1) + ((n+1)*binomial n z + binomial (n+1) (z+1)) := by
          rw [ih z]
        _ = (n+1)*(binomial n (z+1) + binomial n z) + binomial (n+1) (z+1) := by
          rw [Nat.mul_add, Nat.add_assoc]
        _ = (n+1+1)*binomial (n+1) (z+1) := (Nat.succ_mul _ _).symm

theorem removeSuffix (a b k : Nat) : a+k-(b+k) = a-b := by
  induction k with
  | zero => rfl
  | succ k ih => exact (Nat.succ_sub_succ _ _).trans ih

theorem shiftSum (f : Nat → Nat) (k : Nat) :
    partialSum f (k+1) = f 0 + partialSum (fun i => f (i+1)) k := by
  induction k with
  | zero => exact Nat.zero_add _
  | succ k ih =>
    exact (congrArg (· + f (k+1)) ih).trans (Nat.add_assoc _ _ _)

theorem scaleSum {f h : Nat → Nat} (a k : Nat) (e : ∀ i, f i = a*h i) :
    partialSum f k = a * partialSum h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      partialSum f (k+1) = a * partialSum h k + f k := congrArg (· + f k) ih
      _ = a * partialSum h k + a * h k := congrArg (a * partialSum h k + ·) (e k)
      _ = a * partialSum h (k+1) := (Nat.mul_add _ _ _).symm

theorem markedTerm (n q r t z : Nat) :
    (z+1) * partSize (n+1) q r (t + triangle (q+1)) (z+1) =
      (n+1) * partSize n q (r+(q+1)) t z := by
  let T := triangle (q+1)
  unfold partSize
  cases Nat.decLe (T*z) t with
  | isTrue le =>
    have next : T*(z+1) ≤ t+T := Nat.add_le_add_right le T
    rw [ite_eq_left next, ite_eq_left le]
    rw [Nat.succ_sub_succ, Nat.mul_succ (triangle (q+1)) z, removeSuffix,
        Nat.mul_succ (q+1) z, ← Nat.add_assoc, Nat.add_right_comm r,
        ← group, markedChoices, group]
  | isFalse no =>
    have next : ¬T*(z+1) ≤ t+T := by
      intro le
      have bad : T*z ≤ t := Nat.le_of_not_lt
        (fun lt => Nat.not_lt_of_ge le (Nat.add_lt_add_right lt T))
      exact no bad
    rw [ite_eq_right next, ite_eq_right no, Nat.mul_zero, Nat.mul_zero]

theorem deleteMarked (n q r t : Nat) :
    marked (n+1) q r (t + triangle (q+1)) = (n+1) * level n (q+1) (r+(q+1)) t := by
  unfold marked
  rw [shiftSum, Nat.zero_mul, Nat.zero_add, zeroPartition]
  exact scaleSum _ _ (markedTerm n q r t)

theorem firstPart (n q r g : Nat) : partSize n q r g 0 = level n q r g := by
  unfold partSize
  rw [Nat.mul_zero, ite_eq_left (Nat.zero_le _), chooseNone, Nat.mul_zero, Nat.add_zero,
      Nat.sub_zero, Nat.sub_zero, Nat.mul_comm 1, Nat.mul_one]

theorem countMarks (f : Nat → Nat) (n : Nat) :
    f 0 + partialSum (fun z => z * f z) (n+1) =
    partialSum f (n+1) + partialSum (fun z => (z-1) * f z) (n+1) := by
  induction n with
  | zero =>
    change f 0 + (0 + 0 * f 0) = 0 + f 0 + (0 + 0 * f 0)
    rw [Nat.zero_add (f 0)]
  | succ n ih =>
    let a := partialSum f (n+1)
    let b := partialSum (fun z => (z-1) * f z) (n+1)
    calc
      f 0 + partialSum (fun z => z * f z) (n+1+1) =
        f 0 + partialSum (fun z => z * f z) (n+1) + (n+1) * f (n+1) :=
          (Nat.add_assoc _ _ _).symm
      _ = a+b+ (n*f (n+1) + f (n+1)) := by rw [ih, Nat.succ_mul]
      _ = a+b+ (f (n+1) + n*f (n+1)) := congrArg (a+b+·) (Nat.add_comm _ _)
      _ = (a+f (n+1)) + (b+n*f (n+1)) := Nat.add_add_add_comm _ _ _ _
      _ = partialSum f (n+1+1) + partialSum (fun z => (z-1)*f z) (n+1+1) := rfl

theorem correction (n q r g : Nat) :
    level n q r g + marked n q r g = level n (q+1) r g + extra n q r g := by
  rw [← firstPart n q r g, zeroPartition]
  exact countMarks _ _

end Marked73

namespace Marked73

open Occupancy73 Profiles73 PairCounts73 Balance73 Translation73 Counting73 LayerCounts73
open Coefficients73 ZeroLayers73

theorem atMost {f : Nat → Nat} {k n : Nat} (limit : k ≤ n) (stop : ∀ i, k ≤ i → f i = 0) :
    partialSum f n = partialSum f k := by
  induction limit with
  | refl => rfl
  | step le ih => exact (congrArg (partialSum f _ + ·) (stop _ le)).trans ih

theorem noContribution {g q k z : Nat} (n r : Nat)
    (small : g < triangle (q+1) * k) (large : k ≤ z) : partSize n q r g z = 0 := by
  have gt := Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left _ large)
  unfold partSize
  exact ite_eq_right (fun le => Nat.not_lt_of_ge le gt)

theorem beforeTwo {q g : Nat} (n r : Nat) (small : g < triangle (q+1)*2) :
    extra n q r g = 0 := by
  unfold extra
  have none (z : Nat) (_ : 0 ≤ z) : (z-1) * partSize n q r g z = 0 := by
    cases z with
    | zero => exact Nat.zero_mul _
    | succ z =>
      cases z with
      | zero => exact Nat.zero_mul _
      | succ j =>
        have le : 2 ≤ j+2 := Nat.succ_le_succ (Nat.succ_pos _)
        rw [noContribution n r small le, Nat.mul_zero]
  exact atMost (Nat.zero_le _) none

theorem markingExact {q g : Nat} (n r : Nat) (small : g < triangle (q+1)*2) :
    level n q r g + marked n q r g = level n (q+1) r g := by
  rw [correction, beforeTwo n r small, Nat.add_zero]

theorem firstPossible (n z q r : Nat) :
    partSize (n+z) q r (triangle (q+1)*z) z =
      binomial (n+z) z * binomial n (r+(q+1)*z) := by
  have diff : n+z-z = n := ((removeTerm (Nat.le_add_left z n)).mp rfl).symm
  unfold partSize
  rw [ite_eq_left (Nat.le_refl _), diff, Nat.sub_self, ground]

theorem threeTerms (f : Nat → Nat) :
    partialSum (fun z => (z-1) * f z) 3 = f 2 := by
  change 0 + 0*f 0 + 0*f 1 + 1*f 2 = f 2
  rw [Nat.zero_mul, Nat.zero_mul, Nat.mul_comm 1, Nat.mul_one, Nat.zero_add]

theorem doubleThreshold (n q r : Nat) :
    extra (n+2) q r (triangle (q+1)*2) =
      binomial (n+2) 2 * binomial n (r+(q+1)*2) := by
  let T := triangle (q+1)
  have positive : 0 < T := Nat.lt_of_lt_of_le (Nat.succ_pos q) (triangleLower _)
  have small : T*2 < T*3 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self 2) positive
  have room : 3 ≤ n+2+1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_pos n))
  let f := partSize (n+2) q r (T*2)
  have stop (z : Nat) (le : 3 ≤ z) : (z-1)*f z = 0 := by
    unfold f
    rw [noContribution _ _ small le, Nat.mul_zero]
  exact (atMost room stop).trans ((threeTerms f).trans (firstPossible n 2 q r))

theorem choosePositive (n r : Nat) : 0 < binomial n r ↔ r ≤ n := by
  obtain ⟨f, valid, full, _⟩ := pascal n 0 r
  constructor
  · intro pos
    have h := valid 0 pos
    exact Nat.le_trans (Nat.le_of_eq h.2.2.symm)
      (Nat.le_trans (Boundary73.countAtMostLength _ _) (Nat.le_of_eq h.1))
  · intro le
    obtain ⟨xs, len, eq, best, count⟩ := attainable 0 le
    have spec : mass xs = 0*xs.length+r := by rw [len, eq]
    have optimal : squares xs = bound xs.length 0 r := by rw [len, best]
    obtain ⟨i, hi, _⟩ := full xs ⟨len, (minimizers spec).mp optimal, count⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le i) hi

theorem doublePositive (n q r : Nat) :
    0 < extra (n+2) q r (triangle (q+1)*2) ↔ r+(q+1)*2 ≤ n := by
  rw [doubleThreshold]
  constructor
  · intro h
    apply (choosePositive _ _).mp
    cases Nat.eq_zero_or_pos (binomial n (r+(q+1)*2)) with
    | inl eq =>
      have zero := (congrArg (binomial (n+2) 2 * ·) eq).trans (Nat.mul_zero _)
      exact False.elim (Nat.ne_of_lt h zero.symm)
    | inr pos => exact pos
  · intro le
    have two : 2 ≤ n+2 := Nat.succ_le_succ (Nat.succ_pos n)
    exact Nat.mul_pos ((choosePositive _ _).mpr two) ((choosePositive _ _).mpr le)

theorem exactCriterion (n q r : Nat) :
    level (n+2) (q+1) r (triangle (q+1)*2) <
      level (n+2) q r (triangle (q+1)*2) + marked (n+2) q r (triangle (q+1)*2) ↔
      r+(q+1)*2 ≤ n := by
  rw [correction]
  apply Iff.trans _ (doublePositive n q r)
  exact ⟨fun h => Nat.lt_of_add_lt_add_left h, fun h => Nat.lt_add_of_pos_right h⟩

end Marked73

/- Fixing the total, length and a lower bound on the number of zero
   entries gives a sharper lower bound when the other boxes must be full. -/
namespace FixedSupport73

open Occupancy73 Profiles73 Balance73 Translation73 Counting73 LayerCounts73
open Coefficients73 ZeroEntries73 ZeroLayers73

def Fixed (n k z q r g : Nat) (ys : List Nat) : Prop :=
  ys.length = n ∧ zeros ys = z ∧ mass ys = (q+1)*k+r ∧
    squares ys = bound k (q+1) r + 2*g

def Least (n k z q r : Nat) (ys : List Nat) : Prop :=
  ys.length = n ∧ z ≤ zeros ys ∧ mass ys = (q+1)*k+r ∧ squares ys = bound k (q+1) r

theorem retainMass (ys : List Nat) : mass (raiseAll (remove ys)) = mass ys :=
  (raiseMass _).trans (removeMass _).symm

theorem retainSquares (ys : List Nat) : squares (raiseAll (remove ys)) = squares ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | zero => exact ih
    | succ x => exact congrArg (· + (x+1)*(x+1)) ih

theorem exactForm {n k z : Nat} (len : k+z=n) (q r g : Nat) (ys : List Nat) :
    Fixed n k z q r g ys ↔
      Balanced n 0 z (marks ys) ∧ Layer k q r g (remove ys) := by
  constructor
  · intro h
    have mask : Balanced n 0 z (marks ys) := ⟨(marksLength _).trans h.1, marksBinary _, h.2.1⟩
    have size : (remove ys).length = k := by
      apply cancelRight (m := z)
      exact (congrArg ((remove ys).length + ·) h.2.1.symm).trans
        ((removeLength ys).trans (h.1.trans len.symm))
    refine ⟨mask, layerReflect ((degreeEquivalence _ _ _ _ _).mpr ?_)⟩
    exact ⟨(raiseLength _).trans size, (retainMass _).trans h.2.2.1, (retainSquares _).trans h.2.2.2⟩
  · intro h
    have raised := (degreeEquivalence _ _ _ _ _).mp (layerForward h.2)
    exact ⟨(marksLength _).symm.trans h.1.1, h.1.2.2,
           (retainMass _).symm.trans raised.2.1, (retainSquares _).symm.trans raised.2.2⟩

theorem fixedCount {n k z : Nat} (len : k+z=n) (q r g : Nat) :
    Count (Fixed n k z q r g) (binomial n z * level k q r g) := by
  have one : ∀ bs cs xs ys, Balanced n 0 z bs → Balanced n 0 z cs →
      Layer k q r g xs → Layer k q r g ys → restore bs xs = restore cs ys → bs = cs ∧ xs = ys := by
    intro bs cs xs ys a b hx hy eq
    exact uniqueRestoration a.2.1 b.2.1 (fits len a hx) (fits len b hy) eq
  apply transfer (product (pascal _ _ _) (represents _ _ _ _) one)
  intro ys
  apply Iff.trans _ (exactForm len q r g ys).symm
  constructor
  · intro pair
    obtain ⟨bs, xs, a, b, rfl⟩ := pair
    have inv := extract a.2.1 (fits len a b)
    rw [inv.1, inv.2]
    exact ⟨a, b⟩
  · exact fun h => ⟨marks ys, remove ys, h.1, h.2, rebuild ys⟩

theorem discard {ys : List Nat} {z : Nat} (room : z ≤ zeros ys) :
    ∃ xs : List Nat, xs.length + z = ys.length ∧ mass xs = mass ys ∧
      squares xs = squares ys ∧ zeros xs + z = zeros ys := by
  induction ys generalizing z with
  | nil =>
    have e := Nat.eq_zero_of_le_zero room
    subst z
    exact ⟨[], rfl, rfl, rfl, rfl⟩
  | cons y ys ih =>
    cases z with
    | zero => exact ⟨y :: ys, rfl, rfl, rfl, rfl⟩
    | succ z =>
      cases y with
      | zero =>
        have hz := Nat.le_of_succ_le_succ (Nat.le_trans room (Nat.le_of_eq (zerosFront _)))
        obtain ⟨xs, size, amount, energy, nz⟩ := ih hz
        exact ⟨xs, congrArg Nat.succ size, amount, energy, (congrArg Nat.succ nz).trans (zerosFront _).symm⟩
      | succ t =>
        obtain ⟨xs, size, amount, energy, nz⟩ :=
          ih (Nat.le_trans room (Nat.le_of_eq (zerosOther _ _)))
        refine ⟨(t+1)::xs, (Nat.succ_add _ _).trans (congrArg Nat.succ size),
          congrArg (· + (t+1)) amount, congrArg (· + (t+1)*(t+1)) energy, ?_⟩
        rw [zerosOther, zerosOther, nz]

theorem positiveCount {xs : List Nat} (h : Lower 1 xs) : zeros xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 h.1)
    | succ x => exact (zerosOther x xs).trans (ih h.2)

theorem atLeastBound {n k z q r : Nat} {ys : List Nat} (len : k+z=n)
    (size : ys.length = n) (room : z ≤ zeros ys) (amount : mass ys = (q+1)*k+r) :
    bound k (q+1) r ≤ squares ys := by
  obtain ⟨xs, count, total, energy, _⟩ := discard room
  have dx : xs.length = k := cancelRight (count.trans (size.trans len.symm))
  have e : mass xs = (q+1)*xs.length+r := by rw [dx, total, amount]
  calc
    bound k (q+1) r = bound xs.length (q+1) r := congrArg (fun j => bound j (q+1) r) dx.symm
    _ ≤ squares xs := lowerBound e
    _ = squares ys := energy

theorem exactZeros {n k z q r : Nat} {ys : List Nat} (len : k+z=n)
    (h : Least n k z q r ys) : zeros ys = z := by
  obtain ⟨xs, size, total, energy, nz⟩ := discard h.2.1
  have dx : xs.length = k := cancelRight (size.trans (h.1.trans len.symm))
  have e : mass xs = (q+1)*xs.length+r := by rw [dx, total, h.2.2.1]
  have optimal : squares xs = bound xs.length (q+1) r := by rw [dx, energy, h.2.2.2]
  have positive := Boundary73.neighboursPositive ((minimizers e).mp optimal)
  exact nz.symm.trans ((congrArg (· + z) (positiveCount positive)).trans (Nat.zero_add z))

theorem leastCount {n k z : Nat} (len : k+z=n) (q r : Nat) :
    Count (Least n k z q r) (binomial n z * binomial k r) := by
  rw [← ground k q r]
  apply transfer (fixedCount len q r 0)
  intro ys
  constructor
  · exact fun h => ⟨h.1, Nat.le_of_eq h.2.1.symm, h.2.2⟩
  · exact fun h => ⟨h.1, exactZeros len h, h.2.2⟩

end FixedSupport73

namespace Onset73

open Occupancy73 Profiles73 Balance73 Translation73 Counting73 LayerCounts73 Coefficients73
open ZeroEntries73 ZeroLayers73 Marked73 FixedSupport73

theorem finiteCut {f : Nat → Nat} {k n : Nat} (len : k ≤ n)
    (stop : ∀ i, k ≤ i → i < n → f i = 0) : partialSum f n = partialSum f k := by
  induction len with
  | refl => rfl
  | step le ih =>
    have last := stop _ le (Nat.lt_succ_self _)
    have init := ih (fun i lo hi => stop i lo (Nat.le.step hi))
    exact (congrArg (partialSum f _ + ·) last).trans init

theorem emptyPart {n q r g z : Nat} (hz : z ≤ n) (absent : ∀ ys, ¬Part n q r g z ys) :
    partSize n q r g z = 0 :=
  Counting73.unique (partCount hz q r g) (empty absent)

theorem before {k q r a b g : Nat}
    (total : (q+1)*(k+2)+r = (a+1)*k+b)
    (low : bound (k+2) (q+1) r + 2*g < bound k (a+1) b) :
    extra (k+2) q r g = 0 := by
  let f := partSize (k+2) q r g
  have gone (z : Nat) (lo : 2 ≤ z) (hi : z < k+2+1) : (z-1)*f z = 0 := by
    have absent : ∀ ys, ¬Part (k+2) q r g z ys := by
      intro ys p
      have d := (degreeEquivalence _ _ _ _ _).mp p.1
      have room : 2 ≤ zeros ys := Nat.le_trans lo (Nat.le_of_eq p.2.symm)
      have lower := atLeastBound (k := k) rfl d.1 room (d.2.1.trans total)
      exact Nat.not_lt_of_ge (Nat.le_trans lower (Nat.le_of_eq d.2.2)) low
    have zf : f z = 0 := emptyPart (Nat.le_of_lt_succ hi) absent
    rw [zf, Nat.mul_zero]
  have len : 2 ≤ k+2+1 := Nat.le.step (Nat.succ_le_succ (Nat.succ_pos _))
  have first : partialSum (fun z => (z-1)*f z) 2 = 0 := by
    change 0+0*f 0+0*f 1 = 0
    rw [Nat.zero_mul, Nat.zero_mul]
  exact (finiteCut len gone).trans first

theorem minimumTwo {k q r a b g : Nat}
    (total : (q+1)*(k+2)+r = (a+1)*k+b)
    (edge : bound (k+2) (q+1) r + 2*g = bound k (a+1) b) :
    partSize (k+2) q r g 2 = binomial (k+2) 2 * binomial k b := by
  have hz : 2 ≤ k+2 := Nat.succ_le_succ (Nat.succ_pos _)
  apply Counting73.unique _ (leastCount (k := k) (z := 2) rfl a b)
  apply transfer (partCount hz q r g)
  intro ys
  constructor
  · intro h
    have d := (degreeEquivalence _ _ _ _ _).mp h.1
    exact ⟨d.1, Nat.le_of_eq h.2.symm, d.2.1.trans total, d.2.2.trans edge⟩
  · intro h
    have nz := exactZeros rfl h
    exact ⟨(degreeEquivalence _ _ _ _ _).mpr
      ⟨h.1, h.2.2.1.trans total.symm, h.2.2.2.trans edge.symm⟩, nz⟩

theorem atEdge {k q r a b g : Nat}
    (total : (q+1)*(k+2)+r = (a+1)*k+b)
    (edge : bound (k+2) (q+1) r + 2*g = bound k (a+1) b) :
    extra (k+2) q r g = binomial (k+2) 2 * binomial k b := by
  let f := partSize (k+2) q r g
  have gone (z : Nat) (lo : 3 ≤ z) (hi : z < k+2+1) : (z-1)*f z = 0 := by
    have absent : ∀ ys, ¬Part (k+2) q r g z ys := by
      intro ys p
      have d := (degreeEquivalence _ _ _ _ _).mp p.1
      have room : 2 ≤ zeros ys := Nat.le_trans (Nat.le_of_lt lo) (Nat.le_of_eq p.2.symm)
      have minimum : Least (k+2) k 2 a b ys :=
        ⟨d.1, room, d.2.1.trans total, d.2.2.trans edge⟩
      exact Nat.ne_of_lt lo ((exactZeros rfl minimum).symm.trans p.2)
    have zf : f z = 0 := emptyPart (Nat.le_of_lt_succ hi) absent
    rw [zf, Nat.mul_zero]
  have len : 3 ≤ k+2+1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_pos _))
  exact (finiteCut len gone).trans ((threeTerms f).trans (minimumTwo total edge))

theorem exactOnset {k q r a b : Nat}
    (total : (q+1)*(k+2)+r = (a+1)*k+b) (room : b ≤ k) :
    ∃ g : Nat, bound (k+2) (q+1) r + 2*g = bound k (a+1) b ∧
      (∀ h, h < g → extra (k+2) q r h = 0) ∧
      extra (k+2) q r g = binomial (k+2) 2 * binomial k b ∧ 0 < extra (k+2) q r g := by
  have pos : 0 < binomial (k+2) 2 * binomial k b :=
    Nat.mul_pos ((choosePositive _ _).mpr (Nat.succ_le_succ (Nat.succ_pos _)))
      ((choosePositive _ _).mpr room)
  obtain ⟨f, valid, _, _⟩ := leastCount (n := k+2) (k := k) (z := 2) rfl a b
  have h := valid 0 pos
  let g := excess (q+1) (f 0)
  have lhs : Layer (k+2) (q+1) r g (f 0) := ⟨h.1, h.2.2.1.trans total.symm, rfl⟩
  have eq := ((degreeEquivalence _ _ _ _ _).mp lhs).2.2.symm.trans h.2.2.2
  have amount := atEdge total eq
  refine ⟨g, eq, ?_, amount, Nat.lt_of_lt_of_le pos (Nat.le_of_eq amount.symm)⟩
  intro j hj
  have earlier := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hj (Nat.succ_pos 1))
    (bound (k+2) (q+1) r)
  exact before total (Nat.lt_of_lt_of_le earlier (Nat.le_of_eq eq))

end Onset73

/- Changing the reference level leaves the total unchanged. A large
   residual can be represented with a smaller one if the degree is
   shifted by the appropriate integer. -/
namespace Recentering73

open Occupancy73 Profiles73 PairCounts73 Balance73 Translation73 Counting73 Coefficients73

def shift (n a u : Nat) : Nat := pairs a * n + a*u

theorem step {xs : List Nat} {q u : Nat} (total : mass xs = (q+1)*xs.length+u) :
    excess q xs = u + excess (q+1) xs := by
  let n := xs.length
  apply cancelLeft (m := q * mass xs)
  apply cancelRight (m := (q+1)*n)
  calc
    q * mass xs + excess q xs + (q+1)*n =
      (withinPairs xs + triangle q * n) + (q+1)*n :=
        congrArg (· + (q+1)*n) (listIdentity q xs).symm
    _ = withinPairs xs + (triangle q + (q+1)) * n := by
      rw [Nat.add_assoc, collect (triangle q) (q+1) n]
    _ = (q+1)*mass xs + excess (q+1) xs := listIdentity (q+1) xs
    _ = q*mass xs + mass xs + excess (q+1) xs := by rw [Nat.succ_mul]
    _ = q*mass xs + ((q+1)*n+u) + excess (q+1) xs :=
      congrArg (fun t => q*mass xs + t + excess (q+1) xs) total
    _ = q*mass xs + (u + excess (q+1) xs) + (q+1)*n := by
      rw [← Nat.add_assoc (q*mass xs) ((q+1)*n) u,
          Nat.add_right_comm (q*mass xs) ((q+1)*n) u,
          Nat.add_right_comm (q*mass xs+u) ((q+1)*n), Nat.add_assoc (q*mass xs) u]

theorem shiftStep (n a u : Nat) :
    shift n (a+1) u = (a*n+u) + shift n a u := by
  unfold shift
  have h : pairs (a+1) = pairs a + a := pairStep _
  rw [h, collect, Nat.succ_mul, Nat.add_add_add_comm, Nat.add_comm (pairs a*n+a*u)]

theorem newTotal (n q a u : Nat) : q*n+(a*n+u) = (q+a)*n+u := by
  rw [collect, Nat.add_assoc]

theorem many {xs : List Nat} {q a u : Nat} (total : mass xs = (q+a)*xs.length+u) :
    excess q xs = shift xs.length a u + excess (q+a) xs := by
  induction a generalizing q with
  | zero =>
    unfold shift
    change excess q xs = 0 * xs.length + 0 * u + excess q xs
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add]
  | succ a ih =>
    have next : mass xs = (q+1+a)*xs.length+u :=
      total.trans (congrArg (fun x => x*xs.length+u) (Nat.add_right_comm q a 1))
    have first := next.trans (newTotal xs.length (q+1) a u).symm
    calc
      excess q xs = (a*xs.length+u) + excess (q+1) xs := step first
      _ = (a*xs.length+u) + (shift xs.length a u + excess (q+1+a) xs) :=
        congrArg (a*xs.length+u + ·) (ih next)
      _ = shift xs.length (a+1) u + excess (q+(a+1)) xs := by
        rw [shiftStep, Nat.add_assoc (a*xs.length+u) (shift xs.length a u), Nat.add_right_comm q 1 a]
        rfl

theorem massAt {n q a u : Nat} {xs : List Nat} (len : xs.length=n)
    (total : mass xs = q*n+(a*n+u)) :
    excess q xs = shift n a u + excess (q+a) xs := by
  have e : mass xs = (q+a)*xs.length+u := by rw [len, total, newTotal]
  exact (many e).trans (congrArg (fun t => shift t a u + excess (q+a) xs) len)

theorem tooLow {n a u g : Nat} (q : Nat) (h : g < shift n a u) :
    level n q (a*n+u) g = 0 := by
  apply Counting73.unique (represents _ _ _ _)
  apply empty
  intro xs p
  have eq := massAt p.1 p.2.1
  have le : shift n a u ≤ g :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (eq.symm.trans p.2.2))
  exact Nat.not_lt_of_ge le h

theorem changeLevel (n q a u t : Nat) :
    level n q (a*n+u) (shift n a u+t) = level n (q+a) u t := by
  apply Counting73.unique _ (represents _ _ _ _)
  apply transfer (represents n q (a*n+u) (shift n a u+t))
  intro xs
  constructor
  · intro h
    have e := massAt h.1 h.2.1
    exact ⟨h.1, h.2.1.trans (newTotal n q a u), cancelLeft (e.symm.trans h.2.2)⟩
  · intro h
    have eq := h.2.1.trans (newTotal n q a u).symm
    exact ⟨h.1, eq, (massAt h.1 eq).trans (congrArg (shift n a u + ·) h.2.2)⟩

theorem rewriteCount (n q a u g : Nat) :
    level n q (a*n+u) g =
      if shift n a u ≤ g then level n (q+a) u (g - shift n a u) else 0 := by
  cases Nat.lt_or_ge g (shift n a u) with
  | inl lt =>
    rw [ite_eq_right (fun h => Nat.not_lt_of_ge h lt)]
    exact tooLow q lt
  | inr le =>
    rw [ite_eq_left le]
    obtain ⟨t, rfl⟩ := Nat.le.dest le
    rw [dropPrefix]
    exact changeLevel _ _ _ _ _

theorem splitExists {n : Nat} (positive : 0 < n) (m : Nat) :
    ∃ a u : Nat, u < n ∧ m = a*n+u := by
  have stepOne : m+1 ≤ n*(m+1) := by
    have base := Nat.mul_le_mul_right (m+1) (show 1 ≤ n from positive)
    exact Nat.le_trans (Nat.le_of_eq ((Nat.mul_comm _ _).trans (Nat.mul_one _)).symm) base
  obtain ⟨a,u,_,small,eq⟩ := Intervals73.cover (show m < n*(m+1) from stepOne)
  exact ⟨a,u,small,eq.symm.trans (congrArg (· + u) (Nat.mul_comm _ _))⟩

theorem reduceResidual {n : Nat} (positive : 0 < n) (q r g : Nat) :
    ∃ a u : Nat, u < n ∧ r = a*n+u ∧
      level n q r g = if shift n a u ≤ g then level n (q+a) u (g-shift n a u) else 0 := by
  obtain ⟨a,u,lt,rfl⟩ := splitExists positive r
  exact ⟨a,u,lt,rfl,rewriteCount _ _ _ _ _⟩

end Recentering73

namespace Recentering73

open Profiles73 PairCounts73 Coefficients73 LayerCounts73

theorem oneStep (n q u t : Nat) : level n q (n+u) (u+t) = level n (q+1) u t := by
  have unit (v : Nat) : 1*v = v := (Nat.mul_comm _ _).trans (Nat.mul_one _)
  have sh : shift n 1 u = u := by
    change 0*n+1*u = u
    rw [Nat.zero_mul, Nat.zero_add, unit]
  calc
    level n q (n+u) (u+t) = level n q (1*n+u) (shift n 1 u+t) := by rw [sh, unit]
    _ = level n (q+1) u t := changeLevel _ _ _ _ _

theorem sameReferenceBelow {q t : Nat} (n u : Nat) (small : t < triangle (q+1)) :
    level n q (n+u) (u+t) = level n q u t :=
  (oneStep _ _ _ _).trans (unchanged small _ _)

theorem differenceAtBoundary (n q u : Nat) :
    level (n+1) q ((n+1)+u) (u+triangle (q+1)) =
      level (n+1) q u (triangle (q+1)) + (n+1)*binomial n (u+(q+1)) :=
  (oneStep _ _ _ _).trans (threshold _ _ _)

end Recentering73

namespace Onset73

open Occupancy73 Profiles73 Balance73 Translation73 Counting73 LayerCounts73
open Coefficients73 ZeroEntries73 ZeroLayers73 Marked73 FixedSupport73

theorem oneBox (q r g : Nat) : extra 1 q r g = 0 := by
  change 0 + 0 * partSize 1 q r g 0 + 0 * partSize 1 q r g 1 = 0
  rw [Nat.zero_mul, Nat.zero_mul]

theorem allZeroMass {ys : List Nat} (h : zeros ys = ys.length) : mass ys = 0 := by
  have e : (remove ys).length = 0 :=
    cancelRight ((removeLength ys).trans (h.symm.trans (Nat.zero_add _).symm))
  have nil : remove ys = [] := by
    cases term : remove ys with
    | nil => rfl
    | cons y xs =>
      have bad : (y :: xs).length = 0 := (congrArg List.length term).symm.trans e
      exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_eq bad))
  rw [removeMass, nil]
  rfl

theorem twoBoxes (q r g : Nat) : extra 2 q r g = 0 := by
  apply (threeTerms (partSize 2 q r g)).trans
  apply emptyPart (Nat.le_refl 2)
  intro ys h
  have zero := allZeroMass (h.2.trans h.1.1.symm)
  have positive : 0 < (q+1)*2+r := Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _
  exact Nat.ne_of_lt positive (zero.symm.trans h.1.2.1)

theorem divideRemaining (k q r : Nat) :
    ∃ a b : Nat, b < k+1 ∧ (q+1)*(k+3)+r = (a+1)*(k+1)+b := by
  have enough : k+1 ≤ (q+1)*(k+3)+r := by
    have h : k+1 ≤ k+3 := Nat.le.step (Nat.le.step (Nat.le_refl _))
    have width : k+3 ≤ (q+1)*(k+3) := by
      rw [Nat.succ_mul]
      exact Nat.le_add_left _ _
    exact extendRight (Nat.le_trans h width) _
  obtain ⟨a,b,small,e⟩ := Recentering73.splitExists (Nat.succ_pos k) ((q+1)*(k+3)+r)
  cases a with
  | zero =>
    have low : k+1 ≤ b := by
      have e' : (q+1)*(k+3)+r = b := e.trans
        ((congrArg (· + b) (Nat.zero_mul _)).trans (Nat.zero_add _))
      exact Nat.le_trans enough (Nat.le_of_eq e')
    exact False.elim (Nat.not_lt_of_ge low small)
  | succ a => exact ⟨a,b,small,e⟩

theorem allPositiveLevels (k q r : Nat) :
    ∃ a b g : Nat, b < k+1 ∧ (q+1)*(k+3)+r = (a+1)*(k+1)+b ∧
      bound (k+3) (q+1) r + 2*g = bound (k+1) (a+1) b ∧
      (∀ h, h < g → level (k+3) q r h + marked (k+3) q r h = level (k+3) (q+1) r h) ∧
      level (k+3) q r g + marked (k+3) q r g =
        level (k+3) (q+1) r g + binomial (k+3) 2 * binomial (k+1) b ∧
      0 < binomial (k+3) 2 * binomial (k+1) b := by
  obtain ⟨a,b,small,total⟩ := divideRemaining k q r
  obtain ⟨g,edge,prior,amount,positive⟩ := exactOnset total (Nat.le_of_lt small)
  refine ⟨a,b,g,small,total,edge,?_,?_,Nat.lt_of_lt_of_le positive (Nat.le_of_eq amount)⟩
  · intro h lt
    exact (correction (k+3) q r h).trans
      (congrArg (level (k+3) (q+1) r h + ·) (prior h lt))
  · exact (correction (k+3) q r g).trans
      (congrArg (level (k+3) (q+1) r g + ·) amount)

end Onset73

/- At the first change the remaining rows may need a new reference.
   Write N = k+1, p = q+1, r+p = a*k+u with u < k. -/
namespace FirstZero73

open Occupancy73 Profiles73 Balance73 Translation73 Boundary73 Counting73
open LayerCounts73 Coefficients73 Recentering73

def edge (k p a u : Nat) : Nat := triangle p + shift k a u

def Fresh (k q r g : Nat) (ys : List Nat) : Prop :=
  Layer (k+1) (q+1) r g ys ∧ ¬ Lower 1 ys

theorem totalSplit {k p r a u : Nat} (e : r+p = a*k+u) :
    p*(k+1)+r = (p+a)*k+u := by
  calc
    p*(k+1)+r = p*k+p+r := rfl
    _ = p*k+(r+p) := (Nat.add_right_comm _ _ _).trans (Nat.add_assoc _ _ _)
    _ = p*k+(a*k+u) := congrArg (p*k + ·) e
    _ = (p+a)*k+u := newTotal _ _ _ _

theorem feeIdentity {k p r a u : Nat} {xs : List Nat} (e : r+p = a*k+u)
    (len : xs.length = k) (weight : mass xs = p*(k+1)+r) (i : Nat) :
    excess p (insertZero i xs) = edge k p a u + excess (p+a) xs := by
  have h : mass xs = (p+a)*xs.length+u := by rw [len, weight, totalSplit e]
  calc
    excess p (insertZero i xs) = excess p xs + triangle p := insertionExcess _ _ _
    _ = (shift xs.length a u + excess (p+a) xs) + triangle p := congrArg (· + triangle p) (many h)
    _ = triangle p + (shift k a u + excess (p+a) xs) := by rw [len, Nat.add_comm _ (triangle p)]
    _ = edge k p a u + excess (p+a) xs := (Nat.add_assoc _ _ _).symm

theorem extract {k q r g : Nat} {ys : List Nat} (h : Fresh k q r g ys) :
    ∃ i : Nat, ∃ xs : List Nat, i ≤ k ∧ xs.length=k ∧ mass xs = (q+1)*(k+1)+r ∧
       excess (q+1) (insertZero i xs) = g ∧ insertZero i xs = ys := by
  have below : Below 1 ys := by
    cases lowerOrBelow 1 ys with
    | inl positive => exact False.elim (h.2 positive)
    | inr low => exact low
  obtain ⟨i,xs,hi,rfl⟩ := removeZero below
  have len := Nat.succ.inj ((insertionLength i xs).symm.trans h.1.1)
  exact ⟨i,xs,Nat.le_trans hi (Nat.le_of_eq len),len,
    (insertionMass _ _).symm.trans h.1.2.1,h.1.2.2,rfl⟩

theorem earliest {k q r g a u : Nat} {ys : List Nat}
    (e : r+(q+1) = a*k+u) (h : Fresh k q r g ys) : edge k (q+1) a u ≤ g := by
  obtain ⟨i,xs,_,len,weight,cost,_⟩ := extract h
  have eq := (feeIdentity e len weight i).symm.trans cost
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq)

theorem describe {k q r a u : Nat} (e : r+(q+1) = a*k+u) (t : Nat) (ys : List Nat) :
    Family (Layer k ((q+1)+a) u t) insertZero (k+1) ys ↔
      Fresh k q r (edge k (q+1) a u+t) ys := by
  constructor
  · intro h
    obtain ⟨i,xs,_,layer,rfl⟩ := h
    have weight := layer.2.1.trans (totalSplit e).symm
    exact ⟨⟨(insertionLength _ _).trans (congrArg Nat.succ layer.1),
       (insertionMass _ _).trans weight, (feeIdentity e layer.1 weight i).trans
       (congrArg (edge k (q+1) a u + ·) layer.2.2)⟩, insertionNotPositive _ _⟩
  · intro h
    obtain ⟨i,xs,hi,len,weight,cost,eq⟩ := extract h
    exact ⟨i,xs,Nat.lt_succ_of_le hi,⟨len,weight.trans (totalSplit e),
      cancelLeft ((feeIdentity e len weight i).symm.trans cost)⟩,eq⟩

theorem addFresh {k q r g count : Nat} (h : Count (Fresh k q r g) count) :
    level (k+1) (q+1) r g = level (k+1) q r g + count := by
  have old : Count (Image (Layer (k+1) q r g) raiseAll) (level (k+1) q r g) :=
    image (represents _ _ _ _) (fun _ _ _ _ eq => injective eq)
  have separate : ∀ ys, Image (Layer (k+1) q r g) raiseAll ys → Fresh k q r g ys → False := by
    intro ys previous changed
    obtain ⟨xs,_,rfl⟩ := previous
    exact changed.2 (raisePositive xs)
  apply Counting73.unique (represents _ _ _ _)
  apply transfer (disjointUnion old h separate)
  intro ys
  constructor
  · intro either
    cases either with
    | inl lifted =>
      obtain ⟨xs,p,rfl⟩ := lifted
      exact layerForward p
    | inr changed => exact changed.1
  · intro target
    cases lowerOrBelow 1 ys with
    | inl positive =>
      have eq := raiseLower positive
      refine .inl ⟨lowerAll ys, layerReflect ?_, eq⟩
      rw [eq]
      exact target
    | inr low =>
      obtain ⟨i,xs,_,rfl⟩ := removeZero low
      exact .inr ⟨target,insertionNotPositive i xs⟩

theorem before {k q r a u g : Nat} (e : r+(q+1) = a*k+u)
    (lt : g < edge k (q+1) a u) :
    level (k+1) (q+1) r g = level (k+1) q r g :=
  addFresh (count := 0) (empty (fun _ h => Nat.not_lt_of_ge (earliest e h) lt))

theorem positiveTail {q a k u t : Nat} {xs : List Nat}
    (small : t < triangle ((q+1)+a)) (h : Layer k ((q+1)+a) u t xs) :
    Lower 1 xs := positiveBelow small h

theorem firstBand {k q r a u t : Nat} (e : r+(q+1) = a*k+u)
    (small : t < triangle ((q+1)+a)) :
    level (k+1) (q+1) r (edge k (q+1) a u+t) =
    level (k+1) q r (edge k (q+1) a u+t) + (k+1)*level k ((q+1)+a) u t := by
  apply addFresh
  apply transfer _ (describe e t)
  apply family (represents _ _ _ _)
  intro i j xs ys hi hj hx hy same
  exact insertionUnique (Nat.le_trans (Nat.le_of_lt_succ hi) (Nat.le_of_eq hx.1.symm))
    (Nat.le_trans (Nat.le_of_lt_succ hj) (Nat.le_of_eq hy.1.symm))
    (positiveTail small hx) (positiveTail small hy) same

theorem atEdge {k q r a u : Nat} (e : r+(q+1) = a*k+u) :
    level (k+1) (q+1) r (edge k (q+1) a u) =
    level (k+1) q r (edge k (q+1) a u) + (k+1)*binomial k u := by
  have pos := Nat.lt_of_lt_of_le (Nat.add_pos_left (Nat.succ_pos q) a) (PairCounts73.triangleLower _)
  exact (firstBand e pos).trans
    (congrArg (fun c => level (k+1) q r (edge k (q+1) a u) + (k+1)*c) (ground _ _ _))

theorem strict {k q r a u : Nat} (e : r+(q+1) = a*k+u) (fit : u ≤ k) :
    level (k+1) q r (edge k (q+1) a u) < level (k+1) (q+1) r (edge k (q+1) a u) := by
  rw [atEdge e]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos k) ((Marked73.choosePositive _ _).mpr fit))

theorem sharp (k q r : Nat) :
    ∃ a u : Nat, u < k+1 ∧ r+(q+1) = a*(k+1)+u ∧
      (∀ g, g < edge (k+1) (q+1) a u → level (k+2) (q+1) r g = level (k+2) q r g) ∧
      level (k+2) (q+1) r (edge (k+1) (q+1) a u) =
        level (k+2) q r (edge (k+1) (q+1) a u) + (k+2)*binomial (k+1) u ∧
      0 < (k+2) * binomial (k+1) u := by
  obtain ⟨a,u,fit,e⟩ := splitExists (Nat.succ_pos k) (r+(q+1))
  exact ⟨a,u,fit,e,fun _ h => before e h, atEdge e,
    Nat.mul_pos (Nat.succ_pos _) ((Marked73.choosePositive _ _).mpr (Nat.le_of_lt fit))⟩

end FirstZero73

/- The least possible number of pairs at fixed length is increasing
   with the total. Its affine lower bound gives a strict comparison
   when there is at least one item per box on average. -/
namespace EdgeOrder73

open Occupancy73 Profiles73 PairCounts73 Balance73 Recentering73 FirstZero73
open LayerCounts73 Coefficients73

theorem supporting (k a u : Nat) :
    shift k a u + triangle a * k = a*(a*k+u) := by
  unfold shift
  rw [Nat.add_right_comm, ← collect, sumSquare, group, Nat.mul_add a (a*k) u]

theorem lowerLine {k v : Nat} (a b : Nat) (fit : v ≤ k) :
    a*(b*k+v) ≤ shift k b v + triangle a*k := by
  obtain ⟨xs,len,amount,best,_⟩ := attainable b fit
  have input : mass xs = b*xs.length+v := by rw [len,amount]
  have value : squares xs = bound xs.length b v := by rw [len,best]
  have massPairs := (pairEquality input).mpr ((minimizers input).mp value)
  have exactPairs : withinPairs xs = shift k b v :=
    massPairs.trans (congrArg (fun n => shift n b v) len)
  calc
    a*(b*k+v) = a*mass xs := congrArg (a*·) amount.symm
    _ ≤ a*mass xs + excess a xs := Nat.le_add_right _ _
    _ = withinPairs xs + triangle a*xs.length := (listIdentity a xs).symm
    _ = shift k b v + triangle a*k := by rw [len, exactPairs]

theorem monotone {k a b u v : Nat} (fit : v ≤ k) (le : a*k+u ≤ b*k+v) :
    shift k a u ≤ shift k b v := by
  have h := Nat.le_trans (Nat.le_of_eq (supporting k a u))
    (Nat.le_trans (Nat.mul_le_mul_left a le) (lowerLine a b fit))
  exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge h (Nat.add_lt_add_right lt (triangle a*k)))

theorem grows {k a b u v : Nat} (fit : v ≤ k) (ha : 0 < a) (lt : a*k+u < b*k+v) :
    shift k a u < shift k b v := by
  have h := Nat.lt_of_le_of_lt (Nat.le_of_eq (supporting k a u))
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt ha) (lowerLine a b fit))
  exact Nat.lt_of_add_lt_add_right h

theorem noShift {k a u : Nat} (le : a*k+u ≤ k) : shift k a u = 0 := by
  have endpt : a*k+u ≤ 0*k+k := by
    rw [Nat.zero_mul, Nat.zero_add]
    exact le
  have bound := monotone (Nat.le_refl k) endpt
  have zero : shift k 0 k = 0 := by
    change 0*k+0*k=0
    rw [Nat.zero_mul]
  exact Nat.eq_zero_of_le_zero (Nat.le_trans bound (Nat.le_of_eq zero))

theorem compareEdge {k p a b u v : Nat} (fit : v ≤ k) (le : a*k+u ≤ b*k+v) :
    edge k p a u ≤ edge k p b v := Nat.add_le_add_left (monotone fit le) _

theorem laterReference {k p r a u s : Nat} (e : r+p = a*k+u) (hk : 0 < k)
    (rs : r ≤ s) (d : Nat) {g : Nat} (small : g ≤ edge k p a u) :
    level (k+1) (p+d) s g = level (k+1) p s g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨b,v,fit,f⟩ := splitExists hk (s+(p+d+1))
    have mass : a*k+u ≤ b*k+v := by
      rw [← e, ← f]
      exact Nat.add_le_add rs (Nat.le.step (Nat.le_add_right p d))
    have time : triangle p < triangle (p+d+1) :=
      Nat.lt_of_lt_of_le (triangleStrict p) (triangleOrder (Nat.succ_le_succ (Nat.le_add_right p d)))
    have lt : edge k p a u < edge k (p+d+1) b v :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_right time _)
        (Nat.add_le_add_left (monotone (Nat.le_of_lt fit) mass) _)
    exact (before f (Nat.lt_of_le_of_lt small lt)).trans ih

theorem reflectedAbove {k r s p a u g : Nat} (split : r+s=k+1) (rs : r ≤ s)
    (hk : 0 < k) (e : r+p=a*k+u) (small : g ≤ edge k p a u) :
    level (k+1) p r g = level (k+1) p s g := by
  have l := laterReference e hk (Nat.le_refl r) g small
  have h := laterReference e hk rs g small
  have high : g < triangle (p+g+1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left g p)) (triangleLower _)
  exact l.symm.trans ((Reflection73.symmetry split high).trans h)

theorem reflectedBefore {k r s q a u g : Nat} (split : r+s=k+1) (rs : r ≤ s)
    (hk : 0 < k) (e : r+(q+1)=a*k+u) (small : g < edge k (q+1) a u) :
    level (k+1) q r g = level (k+1) q s g := by
  obtain ⟨b,v,fit,f⟩ := splitExists hk (s+(q+1))
  have le : a*k+u ≤ b*k+v := by
    rw [← e, ← f]
    exact Nat.add_le_add_right rs _
  have right := before f (Nat.lt_of_lt_of_le small (compareEdge (Nat.le_of_lt fit) le))
  exact (before e small).symm.trans
    ((reflectedAbove split rs hk e (Nat.le_of_lt small)).trans right)

end EdgeOrder73

namespace PascalOrder73

open LayerCounts73 Coefficients73 Marked73

theorem outside {n i : Nat} (h : n < i) : binomial n i = 0 := by
  cases Nat.eq_zero_or_pos (binomial n i) with
  | inl z => exact z
  | inr pos => exact False.elim (Nat.not_lt_of_ge ((choosePositive _ _).mp pos) h)

theorem reflected {n i j : Nat} (eq : i+j=n) : binomial n i = binomial n j :=
  (ground n 0 i).symm.trans
    ((Reflection73.symmetry eq (show 0 < Profiles73.triangle (0+1) from Nat.succ_pos 0)).trans
      (ground n 0 j))

theorem strictRight {n i j : Nat} (ij : i < j) (inside : i ≤ n) (past : n < i+j) :
    binomial n j < binomial n i := by
  induction n generalizing i j with
  | zero =>
    have positive := Nat.lt_of_le_of_lt (Nat.zero_le i) ij
    rw [outside positive]
    exact (choosePositive _ _).mpr inside
  | succ n ih =>
    cases Nat.lt_or_ge (n+1) j with
    | inl after =>
      rw [outside after]
      exact (choosePositive _ _).mpr inside
    | inr within =>
      cases i with
      | zero =>
        have h : j ≤ n+1 := within
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (Nat.zero_add j)) h) past)
      | succ i =>
        cases j with
        | zero => exact False.elim (Nat.not_succ_le_zero _ ij)
        | succ j =>
          have small := Nat.lt_of_succ_lt_succ ij
          have valid : i+1 ≤ n := Nat.le_trans small (Nat.le_of_succ_le_succ within)
          have first := ih ij valid (Nat.lt_trans (Nat.lt_succ_self n) past)
          have sum : n+2 ≤ i+j+2 :=
            Nat.le_trans past (Nat.le_of_eq (Nat.succ_add i (j+1)))
          have middle : n ≤ i+j := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ sum)
          have second : binomial n j ≤ binomial n i := by
            cases Nat.eq_or_lt_of_le middle with
            | inl eq => exact Nat.le_of_eq (reflected eq.symm).symm
            | inr lt => exact Nat.le_of_lt (ih small (Nat.le_of_lt valid) lt)
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right first (binomial n j))
            (Nat.add_le_add_left second (binomial n (i+1)))

theorem translated {k r s p : Nat} (split : r+s=k+1) (rs : r < s) (fit : r+p ≤ k) :
    binomial k (s+p) < binomial k (r+p) := by
  have room : k < r+s := Nat.le_of_eq split.symm
  exact strictRight (Nat.add_lt_add_right rs _) fit
    (Nat.lt_of_lt_of_le room (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

end PascalOrder73

namespace ReflectionEdge73

open Profiles73 Coefficients73 LayerCounts73 Recentering73 EdgeOrder73
open FirstZero73 PascalOrder73

theorem rightAtEdge {k q r s a u : Nat} (hk : 0 < k) (rs : r < s)
    (e : r+(q+1)=a*k+u) (fit : u < k) :
    level (k+1) (q+1) s (edge k (q+1) a u) =
      level (k+1) q s (edge k (q+1) a u) + (k+1)*binomial k (s+(q+1)) := by
  cases Nat.lt_or_ge k (r+(q+1)) with
  | inr room =>
    have h := noShift (Nat.le_trans (Nat.le_of_eq e.symm) room)
    rw [edge,h,Nat.add_zero]
    exact threshold _ _ _
  | inl delay =>
    have positive : 0 < a := by
      cases Nat.eq_zero_or_pos a with
      | inr pos => exact pos
      | inl eq =>
        have eq' : r+(q+1)=u := by rw [e,eq,Nat.zero_mul,Nat.zero_add]
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq eq') (Nat.le_of_lt fit)) delay)
    obtain ⟨b,v,size,f⟩ := splitExists hk (s+(q+1))
    have growth : a*k+u < b*k+v := by
      rw [← e,← f]
      exact Nat.add_lt_add_right rs _
    have lt : edge k (q+1) a u < edge k (q+1) b v :=
      Nat.add_lt_add_left (grows (Nat.le_of_lt size) positive growth) _
    have outsideRight := outside (Nat.lt_trans delay (Nat.add_lt_add_right rs (q+1)))
    rw [outsideRight,Nat.mul_zero,Nat.add_zero]
    exact before f lt

theorem firstIdentity {k q r s a u : Nat} (split : r+s=k+1) (hk : 0 < k)
    (rs : r < s) (e : r+(q+1)=a*k+u) (fit : u<k) :
    level (k+1) q r (edge k (q+1) a u) + (k+1)*binomial k u =
    level (k+1) q s (edge k (q+1) a u) + (k+1)*binomial k (s+(q+1)) :=
  (FirstZero73.atEdge e).symm.trans
    ((reflectedAbove split (Nat.le_of_lt rs) hk e (Nat.le_refl _)).trans (rightAtEdge hk rs e fit))

theorem leftJump {k q r a u : Nat} (e : r+(q+1)=a*k+u) (room : r+(q+1) ≤ k) :
    binomial k u = binomial k (r+(q+1)) := by
  have h := noShift (Nat.le_trans (Nat.le_of_eq e.symm) room)
  have g : edge k (q+1) a u = triangle (q+1) := by rw [edge,h,Nat.add_zero]
  have equal : (k+1) * binomial k u = (k+1) * binomial k (r+(q+1)) := by
    apply cancelLeft (m := level (k+1) q r (edge k (q+1) a u))
    apply (FirstZero73.atEdge e).symm.trans
    rw [g]
    exact threshold _ _ _
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq equal) (Nat.succ_pos k))
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq equal.symm) (Nat.succ_pos k))

theorem jumpOrder {k q r s a u : Nat} (split : r+s=k+1) (rs : r < s)
    (e : r+(q+1)=a*k+u) (fit : u<k) : binomial k (s+(q+1)) < binomial k u := by
  cases Nat.lt_or_ge k (r+(q+1)) with
  | inr room =>
    rw [leftJump e room]
    exact translated split rs room
  | inl delay =>
    rw [outside (Nat.lt_trans delay (Nat.add_lt_add_right rs (q+1)))]
    exact (Marked73.choosePositive _ _).mpr (Nat.le_of_lt fit)

theorem firstStrict {k q r s a u : Nat} (split : r+s=k+1) (hk : 0 < k) (rs : r < s)
    (e : r+(q+1)=a*k+u) (fit : u<k) :
    level (k+1) q r (edge k (q+1) a u) < level (k+1) q s (edge k (q+1) a u) := by
  have jump := Nat.mul_lt_mul_of_pos_left (jumpOrder split rs e fit) (Nat.succ_pos k)
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_le (Nat.add_lt_add_left jump _)
    (Nat.le_of_eq (firstIdentity split hk rs e fit)))

theorem sharp {k q r s : Nat} (hk : 0 < k) (split : r+s=k+1) (rs : r<s) :
    ∃ a u : Nat, r+(q+1)=a*k+u ∧ u<k ∧
      (∀ g, g < edge k (q+1) a u → level (k+1) q r g = level (k+1) q s g) ∧
      level (k+1) q r (edge k (q+1) a u) < level (k+1) q s (edge k (q+1) a u) ∧
      level (k+1) q r (edge k (q+1) a u) + (k+1)*binomial k u =
        level (k+1) q s (edge k (q+1) a u) + (k+1)*binomial k (s+(q+1)) := by
  obtain ⟨a,u,fit,e⟩ := splitExists hk (r+(q+1))
  exact ⟨a,u,e,fit,fun _ h => reflectedBefore split (Nat.le_of_lt rs) hk e h,
    firstStrict split hk rs e fit, firstIdentity split hk rs e fit⟩

end ReflectionEdge73

/- Successive costs of imposing another zero. The difference between
   adjacent costs is the sum of two nonnegative integer quantities. -/
namespace Increment73

open Occupancy73 Profiles73 PairCounts73 Balance73 Recentering73 EdgeOrder73 FirstZero73

theorem unitProduct (x : Nat) : 1*x=x := (Nat.mul_comm 1 x).trans (Nat.mul_one _)

theorem vanishing {n a u : Nat} (fit : u ≤ n) :
    shift n a u = 0 ↔ a*n+u ≤ n := by
  constructor
  · intro eq
    apply Nat.le_of_not_lt
    intro lt
    have bigger : 1*n+0 < a*n+u := by
      rw [unitProduct, Nat.add_zero]
      exact lt
    have strict := grows fit (Nat.succ_pos 0) bigger
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq eq) (Nat.zero_le _)) strict
  · exact noShift

theorem complementAmount {k a u p r s : Nat} (split : r+s=k+1) (e : r+p=a*k+u) :
    shift k a u + shift (k+1) a s = p*a + triangle a := by
  apply cancelRight (m := a*r)
  calc
    shift k a u + shift (k+1) a s + a*r =
        shift k a u + (pairs a * (k+1) + (a*s+a*r)) := by
      rw [Nat.add_assoc (shift k a u)]
      exact congrArg (shift k a u + ·) (Nat.add_assoc (pairs a * (k+1)) (a*s) (a*r))
    _ = shift k a u + (pairs a * (k+1) + a*(k+1)) := by
      rw [← Nat.mul_add, Nat.add_comm s r, split]
    _ = shift k a u + triangle a * (k+1) := by rw [← collect, pairStep]
    _ = shift k a u + triangle a * k + triangle a := (Nat.add_assoc _ _ _).symm
    _ = a*(r+p) + triangle a := by rw [supporting, e]
    _ = p*a + triangle a + a*r := by
      rw [Nat.mul_add, Nat.mul_comm a p, Nat.add_comm (a*r), Nat.add_right_comm]

theorem stepBalance {k a u p r s : Nat} (split : r+s=k+1) (e : r+p=a*k+u) :
    edge k p a u + shift (k+1) a s = triangle (p+a) := by
  unfold edge
  rw [Nat.add_assoc, complementAmount split e, triangleSum, Nat.add_assoc]

theorem costDifference {k p r s a u : Nat} (split : r+s=k+2)
    (e : r+p=a*(k+1)+u) (b v : Nat) :
    edge (k+1) p a u + (shift (k+2) a s + shift k b v) = edge k (p+a) b v :=
  (Nat.add_assoc _ _ _).symm.trans (congrArg (· + shift k b v) (stepBalance split e))

theorem nondecreasing {k p r a u : Nat} (fit : r ≤ k+2)
    (e : r+p=a*(k+1)+u) (b v : Nat) :
    edge (k+1) p a u ≤ edge k (p+a) b v := by
  obtain ⟨s,split⟩ := Nat.le.dest fit
  exact Nat.le.intro (costDifference split e b v)

theorem leftCriterion {k p r s a u : Nat} (split : r+s=k+1) (e : r+p=a*k+u) :
    shift (k+1) a s = 0 ↔ p+a ≤ u := by
  have fit := Nat.le_trans (Nat.le_add_left s r) (Nat.le_of_eq split)
  have joined : a*(k+1) + s + u = (k+1) + (p+a) := by
    calc
      a*(k+1)+s+u = (a*k+a)+(s+u) := Nat.add_assoc _ _ _
      _ = (a*k+a)+(u+s) := congrArg (a*k+a+·) (Nat.add_comm _ _)
      _ = (a*k+u)+(a+s) := Nat.add_add_add_comm _ _ _ _
      _ = (r+p)+(s+a) := by rw [← e, Nat.add_comm a s]
      _ = (r+s)+(p+a) := Nat.add_add_add_comm _ _ _ _
      _ = (k+1)+(p+a) := congrArg (· + (p+a)) split
  apply Iff.trans (vanishing fit)
  constructor
  · intro le
    exact addReflect (Nat.le_trans (Nat.le_of_eq joined.symm) (Nat.add_le_add_right le u))
  · intro le
    have h := Nat.le_trans (Nat.le_of_eq joined) (Nat.add_le_add_left le (k+1))
    exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge h (Nat.add_lt_add_right lt u))

theorem plateau {k p r a u b v : Nat} (fit : r ≤ k+2)
    (e : r+p=a*(k+1)+u) (next : u+(p+a)=b*k+v) (hv : v ≤ k) :
    edge (k+1) p a u = edge k (p+a) b v ↔ p+a ≤ u ∧ u+(p+a) ≤ k := by
  obtain ⟨s,split⟩ := Nat.le.dest fit
  have balance := costDifference split e b v
  constructor
  · intro h
    have zero : shift (k+2) a s + shift k b v = 0 :=
      cancelLeft (m := edge (k+1) p a u) (balance.trans h.symm)
    have terms := Nat.add_eq_zero_iff.mp zero
    exact ⟨(leftCriterion split e).mp terms.1,
      Nat.le_trans (Nat.le_of_eq next) ((vanishing hv).mp terms.2)⟩
  · intro h
    have left := (leftCriterion split e).mpr h.1
    have right := (vanishing hv).mpr (Nat.le_trans (Nat.le_of_eq next.symm) h.2)
    exact (congrArg (edge (k+1) p a u + ·)
      ((Nat.add_eq_zero_iff.mpr ⟨left,right⟩).symm)).trans balance

end Increment73

/- Delete one zero and recenter the remaining list. The admissible
   interval ends exactly at the first change for that shorter list. -/
namespace Consecutive73

open Occupancy73 Profiles73 Balance73 Boundary73 Translation73 Counting73
open LayerCounts73 Coefficients73 FirstZero73 Recentering73 Marked73

theorem degreeBridge {k p r a u : Nat} (e : r+p=a*k+u) (fit : u ≤ k) :
    bound (k+1) p r + 2*edge k p a u = bound k (p+a) u := by
  obtain ⟨xs,len,total,best,_⟩ := attainable (p+a) fit
  have weight := total.trans (totalSplit e).symm
  have spec : mass xs = (p+a)*xs.length+u := by rw [len, total]
  have opt : squares xs = bound xs.length (p+a) u := by rw [len, best]
  have z := (zeroExcess _ _).mpr ((minimizers spec).mp opt)
  have cost : excess p (0::xs) = edge k p a u :=
    (feeIdentity e len weight 0).trans (congrArg (edge k p a u + ·) z)
  exact ((degreeEquivalence _ _ _ _ (0::xs)).mp
    ⟨congrArg Nat.succ len,weight,cost⟩).2.2.symm.trans best

theorem joinedTotal {k p r a b u v : Nat}
    (e : r+p=a*(k+1)+u) (f : u+(p+a)=b*k+v) :
    p*(k+2)+r = (p+a+b)*k+v := (totalSplit e).trans (totalSplit f)

theorem joinedDegree {k p r a b u v : Nat}
    (e : r+p=a*(k+1)+u) (f : u+(p+a)=b*k+v) (hu : u ≤ k+1) (hv : v ≤ k) :
    bound (k+2) p r + 2*(edge (k+1) p a u + edge k (p+a) b v) =
      bound k (p+a+b) v := by
  rw [Nat.mul_add, ← Nat.add_assoc, degreeBridge e hu, degreeBridge f hv]

theorem markedShift {k q r a u : Nat} (e : r+(q+1)=a*k+u) (t : Nat) :
    marked (k+1) q r (edge k (q+1) a u + t) =
      (k+1) * level k (q+1+a) u t := by
  have cost : edge k (q+1) a u + t = shift k a u + t + triangle (q+1) := by
    rw [edge, Nat.add_assoc, Nat.add_comm (triangle (q+1))]
  rw [cost, deleteMarked, e, changeLevel]

theorem align (q a b : Nat) : q+1+a+b=q+a+b+1 :=
  (congrArg (· + b) (Nat.add_right_comm _ _ _)).trans (Nat.add_right_comm _ _ _)

theorem fullBand {k q r a b u v t : Nat}
    (e : r+(q+1)=a*(k+1)+u) (f : u+(q+1+a)=b*k+v)
    (hu : u ≤ k+1) (hv : v ≤ k) (lt : t < edge k (q+1+a) b v) :
    level (k+2) (q+1) r (edge (k+1) (q+1) a u + t) =
      level (k+2) q r (edge (k+1) (q+1) a u + t) +
      (k+2)*level (k+1) (q+1+a) u t := by
  have total := (joinedTotal e f).trans (congrArg (fun j => j*k+v) (align q a b))
  have degree := (joinedDegree e f hu hv).trans (congrArg (fun j => bound k j v) (align q a b))
  have lt' := Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_left lt (edge (k+1) (q+1) a u)) (Nat.succ_pos 1)
  have earlier := Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt' (bound (k+2) (q+1) r))
    (Nat.le_of_eq degree)
  have zero := Onset73.before total earlier
  rw [← markedShift e, correction, zero]
  rfl

theorem atSecond {k q r a b u v : Nat}
    (e : r+(q+1)=a*(k+1)+u) (f : u+(q+1+a)=b*k+v)
    (hu : u ≤ k+1) (hv : v ≤ k) :
    let g := edge (k+1) (q+1) a u + edge k (q+1+a) b v
    level (k+2) q r g + (k+2)*level (k+1) (q+1+a) u (edge k (q+1+a) b v) =
      level (k+2) (q+1) r g + binomial (k+2) 2 * binomial k v := by
  have total := (joinedTotal e f).trans (congrArg (fun j => j*k+v) (align q a b))
  have degree := (joinedDegree e f hu hv).trans (congrArg (fun j => bound k j v) (align q a b))
  have extra := Onset73.atEdge total degree
  intro g
  unfold g
  rw [← markedShift e, correction, extra]

theorem pairFactor (k x : Nat) :
    (k+2)*((k+1)*x) = binomial (k+2) 2 * x + binomial (k+2) 2 * x := by
  have paired : 2 * binomial (k+2) 2 = (k+2)*(k+1) :=
    (markedChoices (k+1) 1).trans (congrArg ((k+2)*·) (chooseOne _))
  rw [← group, ← paired, group, Nat.two_mul]

theorem twoTerms {k q r a b u v : Nat}
    (e : r+(q+1)=a*(k+1)+u) (f : u+(q+1+a)=b*k+v)
    (hu : u ≤ k+1) (hv : v ≤ k) :
    let t := edge k (q+1+a) b v
    let g := edge (k+1) (q+1) a u + t
    level (k+2) (q+1) r g =
      level (k+2) q r g + (k+2)*level (k+1) (q+a) u t + binomial (k+2) 2 * binomial k v := by
  have inc : level (k+1) (q+1+a) u (edge k (q+1+a) b v) =
      level (k+1) (q+a) u (edge k (q+1+a) b v) + (k+1) * binomial k v := by
    have f' : u+(q+a+1)=b*k+v :=
      (congrArg (u+·) (Nat.add_right_comm q a 1)).trans f
    rw [Nat.add_right_comm q 1 a]
    exact FirstZero73.atEdge f'
  intro t g
  unfold g t
  apply cancelRight (m := binomial (k+2) 2 * binomial k v)
  apply (atSecond e f hu hv).symm.trans
  rw [inc, Nat.mul_add (k+2), pairFactor]
  exact (Nat.add_assoc _ _ _).symm.trans (Nat.add_assoc _ _ _).symm

end Consecutive73

/- A strict first difference makes no assertion about later signs. -/
namespace FiniteExamples73
open Coefficients73

theorem firstDirection : level 3 1 1 4 = 0 ∧ level 3 1 2 4 = 6 := ⟨rfl,rfl⟩
theorem reversedNext : level 3 1 1 5 = 3 ∧ level 3 1 2 5 = 0 := ⟨rfl,rfl⟩
theorem holeInside :
    level 3 0 0 1 < level 3 1 0 1 ∧ level 3 0 0 2 = level 3 1 0 2 ∧
    level 3 0 0 3 < level 3 1 0 3 := by
  exact ⟨by decide,rfl,by decide⟩

end FiniteExamples73

/- At three consecutive support sizes k, k+1 and k+2, equality
   of the two increments requires a common adjacent pair of values. -/
namespace Bands73
open Profiles73 PairCounts73 FirstZero73 Increment73

def Common (m a k : Nat) : Prop := a*(k+2) ≤ m ∧ m ≤ (a+1)*k

theorem commonIff {m a k u : Nat} (mass : m = a*(k+1)+u) :
    Common m a k ↔ a ≤ u ∧ u+a ≤ k := by
  have upper : a*(k+1)+u = a*k + (u+a) :=
    (Nat.add_right_comm (a*k) a u).trans (Nat.add_assoc _ _ _)
  constructor
  · intro h
    have l : a*(k+1)+a ≤ a*(k+1)+u := Nat.le_trans h.1 (Nat.le_of_eq mass)
    have r : a*k+(u+a) ≤ a*k+k :=
      Nat.le_trans (Nat.le_of_eq (mass.trans upper).symm)
        (Nat.le_trans h.2 (Nat.le_of_eq (Nat.succ_mul _ _)))
    exact ⟨addReflect l,addReflect r⟩
  · intro h
    constructor
    · exact Nat.le_trans (Nat.add_le_add_left h.1 (a*(k+1))) (Nat.le_of_eq mass.symm)
    · exact Nat.le_trans (Nat.le_of_eq (mass.trans upper))
        (Nat.le_trans (Nat.add_le_add_left h.2 _) (Nat.le_of_eq (Nat.succ_mul _ _).symm))

theorem equalIff {k p r a u b v : Nat} (fit : r ≤ k+2)
    (e : r+p=a*(k+1)+u) (next : u+(p+a)=b*k+v) (hv : v ≤ k) :
    edge (k+1) p a u = edge k (p+a) b v ↔ Common (p*(k+2)+r) (p+a) k :=
  (Increment73.plateau fit e next hv).trans (commonIff (totalSplit e)).symm

theorem oneOwner {m a b k : Nat} (ha : Common m a k) (hb : Common m b k) : a = b := by
  have ordered {x y : Nat} (hx : Common m x k) (hy : Common m y k) : y ≤ x := by
    apply Nat.le_of_not_lt
    intro lt
    have more : (x+1)*k < y*(k+2) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k lt)
        (Nat.mul_lt_mul_of_pos_left (Nat.le.step (Nat.lt_succ_self k))
          (Nat.lt_of_le_of_lt (Nat.zero_le x) lt))
    exact Nat.not_lt_of_ge (Nat.le_trans hy.1 hx.2) more
  exact Nat.le_antisymm (ordered hb ha) (ordered ha hb)

theorem lowerSize {m a k : Nat} (h : Common m a k) : a*2 ≤ k := by
  have le : a*k + a*2 ≤ a*k + k :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_add a k 2).symm)
      (Nat.le_trans h.1 (Nat.le_trans h.2 (Nat.le_of_eq (Nat.succ_mul _ _))))
  exact addReflect le

theorem cutoff {m a k : Nat} (h : Common m a k) : a*((a+1)*2) ≤ m := by
  have small : (a+1)*2 ≤ k+2 :=
    Nat.le_trans (Nat.le_of_eq (Nat.succ_mul _ _)) (Nat.add_le_add_right (lowerSize h) 2)
  exact Nat.le_trans (Nat.mul_le_mul_left a small) h.1

theorem initialLower {m a k p n : Nat} (h : Common m a k) (size : k+2 ≤ n)
    (lo : p*n ≤ m) : p ≤ a := by
  apply Nat.le_of_not_lt
  intro lt
  have less : (a+1)*k < p*n :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_lt_of_le (Nat.le.step (Nat.lt_succ_self k)) size) (Nat.succ_pos a))
      (Nat.mul_le_mul_right n lt)
  exact Nat.not_lt_of_ge (Nat.le_trans lo h.2) less

theorem middleOwner {m a b k u : Nat} (h : Common m b k) (e : m=a*(k+1)+u)
    (lt : u < k+1) : a=b := by
  have bound : b*(k+1) ≤ m := Nat.le_trans
    (Nat.mul_le_mul_left b (Nat.le_succ _)) h.1
  have top : m < (b+1)*(k+1) := Nat.lt_of_le_of_lt h.2
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self k) (Nat.succ_pos b))
  have low : a*(k+1) ≤ m := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm)
  have high : m < (a+1)*(k+1) := by
    rw [e,Nat.succ_mul]
    exact Nat.add_lt_add_left lt _
  exact Nat.le_antisymm
    (Nat.le_of_lt_succ (strictReflect (Nat.lt_of_le_of_lt low top)))
    (Nat.le_of_lt_succ (strictReflect (Nat.lt_of_le_of_lt bound high)))

end Bands73

/- Integer endpoints of the bands. The denominator is always positive
   in applications. Quotients are characterized by the two inequalities. -/
namespace Endpoints73
open PairCounts73 Bands73

def whole (d : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => if d*(whole d m + 1) = m+1 then whole d m + 1 else whole d m

def ceilAt (d m : Nat) : Nat := if d * whole d m = m then whole d m else whole d m+1

def exactHit (d m : Nat) : Nat := if d * whole d m = m then 1 else 0

def single (n l : Nat) : Nat := if n=l then 1 else 0

def width (n l : Nat) : Nat := n - (l+1)

theorem brackets {d : Nat} (pos : 0 < d) (m : Nat) :
    d*whole d m ≤ m ∧ m < d*(whole d m+1) := by
  induction m with
  | zero =>
    have e : d*(0+1)=d := Nat.mul_one _
    exact ⟨Nat.le_refl 0,Nat.lt_of_lt_of_le pos (Nat.le_of_eq e.symm)⟩
  | succ m ih =>
    rw [whole]
    cases Nat.decEq (d*(whole d m+1)) (m+1) with
    | isTrue eq =>
      rw [ite_eq_left eq]
      exact ⟨Nat.le_of_eq eq,Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm)
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) pos)⟩
    | isFalse ne =>
      rw [ite_eq_right ne]
      exact ⟨Nat.le.step ih.1, Nat.lt_of_le_of_ne ih.2 (fun e => ne e.symm)⟩

theorem lowerIff {d m z : Nat} (pos : 0 < d) : d*z ≤ m ↔ z ≤ whole d m := by
  have h := brackets pos m
  constructor
  · intro le
    apply Nat.le_of_not_lt
    intro lt
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left d lt) le) h.2
  · exact fun h' => Nat.le_trans (Nat.mul_le_mul_left _ h') h.1

theorem upperIff {d m z : Nat} (pos : 0 < d) : m ≤ d*z ↔ ceilAt d m ≤ z := by
  unfold ceilAt
  have h := brackets pos m
  cases Nat.decEq (d*whole d m) m with
  | isTrue eq =>
    rw [ite_eq_left eq]
    exact ⟨fun le => Nat.le_of_mul_le_mul_left (Nat.le_trans h.1 le) pos,
      fun le => Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.mul_le_mul_left d le)⟩
  | isFalse ne =>
    rw [ite_eq_right ne]
    constructor
    · intro le
      have strict := Nat.lt_of_le_of_ne h.1 ne
      exact Nat.lt_of_not_ge (fun r => Nat.not_lt_of_ge
        (Nat.le_trans le (Nat.mul_le_mul_left d r)) strict)
    · exact fun le => Nat.le_trans (Nat.le_of_lt h.2) (Nat.mul_le_mul_left _ le)

theorem rounded (d m : Nat) : ceilAt d m + exactHit d m = whole d m + 1 := by
  unfold ceilAt exactHit
  cases Nat.decEq (d*whole d m) m with
  | isTrue eq => rw [ite_eq_left eq,ite_eq_left eq]
  | isFalse ne =>
    rw [ite_eq_right ne,ite_eq_right ne]

theorem endpoints {m a k : Nat} (pos : 0 < a) :
    Common m a k ↔ ceilAt (a+1) m ≤ k ∧ k+2 ≤ whole a m := by
  constructor
  · intro h
    exact ⟨(upperIff (Nat.succ_pos a)).mp h.2,(lowerIff pos).mp h.1⟩
  · intro h
    exact ⟨(lowerIff pos).mpr h.2,(upperIff (Nat.succ_pos a)).mpr h.1⟩

theorem wide {m a : Nat} (pos : 0 < a) (cut : a*((a+1)*2) ≤ m) :
    ceilAt (a+1) m + 1 ≤ whole a m := by
  have two : a*2 ≤ whole (a+1) m := by
    apply (lowerIff (Nat.succ_pos _)).mp
    exact Nat.le_trans (Nat.le_of_eq (moveLeft (a+1) a 2)) cut
  have grow : whole (a+1) m+2 ≤ whole a m := by
    apply (lowerIff pos).mp
    calc
      a*(whole (a+1) m + 2) = a*whole (a+1) m + a*2 := Nat.mul_add _ _ _
      _ ≤ a*whole (a+1) m + whole (a+1) m := Nat.add_le_add_left two _
      _ = (a+1)*whole (a+1) m := (Nat.succ_mul _ _).symm
      _ ≤ m := (brackets (Nat.succ_pos a) m).1
  have short : ceilAt (a+1) m ≤ whole (a+1) m + 1 :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (rounded _ _))
  exact Nat.le_trans (Nat.succ_le_succ short) grow

theorem widthEq {l n : Nat} (fit : l ≤ n) :
    n + single n l = width n l + (l+1) := by
  unfold single width
  cases Nat.eq_or_lt_of_le fit with
  | inl same =>
    subst n
    rw [ite_eq_left rfl,truncated l 1,Nat.zero_add]
  | inr lt =>
    rw [ite_eq_right (fun e => Nat.ne_of_lt lt e.symm)]
    exact ((Coefficients73.removeTerm lt).mpr rfl).symm

theorem bandCount {l n k : Nat} (fit : l ≤ n) :
    (l ≤ k ∧ k+2 ≤ n) ↔ ∃ j : Nat, j < width n l ∧ l+j=k := by
  cases Nat.eq_or_lt_of_le fit with
  | inl eq =>
    subst n
    constructor
    · intro h
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h.2 h.1) (Nat.le.step (Nat.lt_succ_self k)))
    · intro h
      obtain ⟨j,hj,_⟩ := h
      have zero : width l l=0 := truncated l 1
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq zero) (Nat.zero_le j)) hj)
  | inr lt =>
    have sum : l+1+width n l = n := (Nat.add_comm _ _).trans ((Coefficients73.removeTerm lt).mpr rfl)
    have express (j : Nat) : l+j+2=l+1+(j+1) :=
      congrArg Nat.succ (Nat.add_right_comm l j 1)
    constructor
    · intro h
      obtain ⟨j,rfl⟩ := Nat.le.dest h.1
      refine ⟨j,addReflect (m := l+1) ?_,rfl⟩
      exact Nat.le_trans (Nat.le_of_eq (express j).symm) (Nat.le_trans h.2 (Nat.le_of_eq sum.symm))
    · intro h
      obtain ⟨j,hj,rfl⟩ := h
      exact ⟨Nat.le_add_right _ _,Nat.le_trans (Nat.le_of_eq (express _))
        (Nat.le_trans (Nat.add_le_add_left hj (l+1)) (Nat.le_of_eq sum))⟩

end Endpoints73

namespace BandSum73

open Bands73 Endpoints73

/- The first band is truncated at n. Each further band starts
   at its natural upper endpoint. Parameter t denotes t+1 bands. -/
def repeats (m : Nat) : Nat → Nat → Nat → Nat
  | 0, a, n => width n (ceilAt (a+1) m)
  | t+1, a, n => width n (ceilAt (a+1) m) + repeats m t (a+1) (whole (a+1) m)

def hits (m : Nat) : Nat → Nat → Nat
  | 0, a => exactHit (a+1) m
  | t+1, a => exactHit (a+1) m + hits m t (a+1)

theorem term {m n a : Nat} (lo : ceilAt (a+1) m ≤ n) :
    n + (exactHit (a+1) m + single n (ceilAt (a+1) m)) =
      width n (ceilAt (a+1) m) + (whole (a+1) m + 2) := by
  let l := ceilAt (a+1) m
  let d := exactHit (a+1) m
  calc
    n + (d + single n l) = (n + single n l) + d :=
      (Nat.add_assoc _ _ _).symm.trans (Nat.add_right_comm _ _ _)
    _ = (width n l + (l+1)) + d := congrArg (· + d) (widthEq lo)
    _ = width n l + (l+1+d) := Nat.add_assoc _ _ _
    _ = width n l + (l+d+1) := congrArg (width n l + ·) (Nat.add_right_comm _ _ _)
    _ = width n l + (whole (a+1) m + 2) := congrArg (fun z => width n l + (z+1)) (rounded _ _)

theorem paste {x y z a b u v d t : Nat}
    (left : x+(a+d)=u+(y+2)) (right : y+b=v+(z+2*t)) :
    x+(a+b+d) = u+v+(z+2*(t+1)) := by
  calc
    x+(a+b+d) = x+(a+d+b) := congrArg (x+·) (Nat.add_right_comm _ _ _)
    _ = x+(a+d)+b := (Nat.add_assoc _ _ _).symm
    _ = u+(y+2)+b := congrArg (·+b) left
    _ = u+(y+b+2) := (Nat.add_assoc _ _ _).trans (congrArg (u+·) (Nat.add_right_comm _ _ _))
    _ = u+((v+(z+2*t))+2) := congrArg (fun r => u+(r+2)) right
    _ = u+(v+((z+2*t)+2)) := congrArg (u+·) (Nat.add_assoc _ _ _)
    _ = u+v+(z+2*(t+1)) := by
      rw [Nat.mul_succ 2 t,Nat.add_assoc z, Nat.add_assoc u v]

theorem noClip {n l : Nat} (h : l+1 ≤ n) : single n l = 0 := by
  unfold single
  exact ite_eq_right (fun eq => Nat.ne_of_lt h eq.symm)

theorem reverseCut {a b m : Nat} (le : a ≤ b) (cut : b*((b+1)*2) ≤ m) :
    a*((a+1)*2) ≤ m :=
  Nat.le_trans (Nat.mul_le_mul le (Nat.mul_le_mul_right 2 (Nat.succ_le_succ le))) cut

theorem telescope {m a n t : Nat} (lo : ceilAt (a+1) m ≤ n)
    (cut : (a+t)*((a+t+1)*2) ≤ m) :
    n + (hits m t a + single n (ceilAt (a+1) m)) =
      repeats m t a n + (whole (a+t+1) m + 2*(t+1)) := by
  induction t generalizing a n with
  | zero => exact term lo
  | succ t ih =>
    have e : a+1+t = a+(t+1) := Nat.add_right_comm _ _ _
    have cut' : (a+1+t)*((a+1+t+1)*2) ≤ m := by
      rw [e]
      exact cut
    have next := wide (Nat.succ_pos a) (reverseCut (Nat.le_add_right (a+1) t) cut')
    have rest := ih (Nat.le_trans (Nat.le_succ _) next) cut'
    have eq : whole (a+1) m + hits m t (a+1) =
        repeats m t (a+1) (whole (a+1) m) + (whole (a+(t+1)+1) m + 2*(t+1)) := by
      calc
        whole (a+1) m + hits m t (a+1) =
            whole (a+1) m + (hits m t (a+1) + single (whole (a+1) m) (ceilAt (a+1+1) m)) := by
              rw [noClip next, Nat.add_zero]
              rfl
        _ = _ := rest.trans (congrArg (fun j => repeats m t (a+1) (whole (a+1) m) +
          (whole (j+1) m + 2*(t+1))) e)
    exact paste (term lo) eq

theorem countFormula {m a n t d : Nat} (lo : ceilAt (a+1) m ≤ n)
    (cut : (a+t)*((a+t+1)*2) ≤ m) (partition : d+1+repeats m t a n = n) :
    d + 1 + (hits m t a + single n (ceilAt (a+1) m)) =
      whole (a+t+1) m + 2*(t+1) := by
  apply cancelLeft (m := repeats m t a n)
  calc
    repeats m t a n + (d+1+(hits m t a + single n (ceilAt (a+1) m))) =
      repeats m t a n + (d+1) + (hits m t a + single n (ceilAt (a+1) m)) :=
        (Nat.add_assoc _ _ _).symm
    _ = n + (hits m t a + single n (ceilAt (a+1) m)) :=
      congrArg (· + (hits m t a + single n (ceilAt (a+1) m))) ((Nat.add_comm _ _).trans partition)
    _ = _ := telescope lo cut

end BandSum73

/- Lists of one number label the positions of equal consecutive costs.
   This lets the previous finite count infrastructure certify the sum. -/
namespace PositionCount73

open Counting73 Bands73 Endpoints73 BandSum73

def Block (m a n : Nat) (xs : List Nat) : Prop :=
  ∃ k : Nat, [k] = xs ∧ k+2 ≤ n ∧ Common m a k

def Across (m a c n : Nat) (xs : List Nat) : Prop :=
  ∃ b : Nat, a ≤ b ∧ b ≤ c ∧ Block m b n xs

def EqualPosition (m n : Nat) (xs : List Nat) : Prop :=
  ∃ b : Nat, Block m b n xs

theorem blockCount {m a n : Nat} (pos : 0<a) (lo : ceilAt (a+1) m ≤ n)
    (hi : n ≤ whole a m) : Count (Block m a n) (width n (ceilAt (a+1) m)) := by
  let l := ceilAt (a+1) m
  refine ⟨fun j => [l+j], ?_, ?_, ?_⟩
  · intro i h
    have p := (bandCount (k := l+i) lo).mpr ⟨i,h,rfl⟩
    exact ⟨l+i,rfl,p.2,(endpoints pos).mpr ⟨p.1,Nat.le_trans p.2 hi⟩⟩
  · intro xs h
    obtain ⟨k,rfl,hk,common⟩ := h
    obtain ⟨j,hj,eq⟩ := (bandCount lo).mp ⟨((endpoints pos).mp common).1,hk⟩
    exact ⟨j,hj,congrArg (fun i => [i]) eq⟩
  · intro i j _ _ eq
    exact cancelLeft (List.cons.inj eq).1

theorem disjoint {m n u a b : Nat} {xs : List Nat}
    (left : Block m a n xs) (right : Block m b u xs) : a=b := by
  obtain ⟨i,rfl,_,li⟩ := left
  obtain ⟨j,eq,_,rj⟩ := right
  have same : j=i := (List.cons.inj eq).1
  subst j
  exact oneOwner li rj

theorem ceilingBound {m a n : Nat} (lo : ceilAt (a+1) m ≤ n) : whole (a+1) m ≤ n := by
  have mid := (upperIff (Nat.succ_pos a)).mpr lo
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (brackets (Nat.succ_pos a) m).1 mid) (Nat.succ_pos _)

theorem narrow {m a b n : Nat} {xs : List Nat} (ab : a+1 ≤ b)
    (h : Block m b n xs) : Block m b (whole (a+1) m) xs := by
  obtain ⟨k,rfl,_,common⟩ := h
  have cut := Nat.le_trans (Nat.mul_le_mul_right (k+2) ab) common.1
  exact ⟨k,rfl,(lowerIff (Nat.succ_pos a)).mp cut,common⟩

theorem widen {m b u n : Nat} {xs : List Nat} (le : u ≤ n)
    (h : Block m b u xs) : Block m b n xs := by
  obtain ⟨k,rfl,hk,c⟩ := h
  exact ⟨k,rfl,Nat.le_trans hk le,c⟩

theorem countRange {m a n t : Nat} (pos : 0<a)
    (lo : ceilAt (a+1) m ≤ n) (hi : n ≤ whole a m)
    (cut : (a+t)*((a+t+1)*2) ≤ m) : Count (Across m a (a+t) n) (repeats m t a n) := by
  induction t generalizing a n with
  | zero =>
    apply transfer (blockCount pos lo hi)
    intro xs
    constructor
    · exact fun h => ⟨a,Nat.le_refl _,Nat.le_refl _,h⟩
    · intro h
      obtain ⟨b,ab,ba,block⟩ := h
      have eq : b=a := Nat.le_antisymm ba ab
      subst b
      exact block
  | succ t ih =>
    have eq : a+1+t=a+(t+1) := Nat.add_right_comm _ _ _
    have cut' : (a+1+t)*((a+1+t+1)*2) ≤ m := by
      rw [eq]
      exact cut
    have next := wide (Nat.succ_pos a) (reverseCut (Nat.le_add_right _ _) cut')
    have rest := ih (Nat.succ_pos a) (Nat.le_trans (Nat.le_succ _) next) (Nat.le_refl _) cut'
    have apart : ∀ xs, Block m a n xs → Across m (a+1) (a+1+t) (whole (a+1) m) xs → False := by
      intro xs f g
      obtain ⟨b,gt,_,block⟩ := g
      exact Nat.ne_of_lt gt (disjoint f block)
    apply transfer (disjointUnion (blockCount pos lo hi) rest apart)
    intro xs
    constructor
    · intro h
      cases h with
      | inl first => exact ⟨a,Nat.le_refl _,Nat.le_add_right _ _,first⟩
      | inr later =>
        obtain ⟨b,ab,bc,block⟩ := later
        exact ⟨b,Nat.le_of_lt ab,Nat.le_trans bc (Nat.le_of_eq eq),widen (ceilingBound lo) block⟩
    · intro h
      obtain ⟨b,ab,bc,block⟩ := h
      cases Nat.eq_or_lt_of_le ab with
      | inl equal =>
        subst b
        exact .inl block
      | inr lt => exact .inr ⟨b,lt,Nat.le_trans bc (Nat.le_of_eq eq.symm),narrow lt block⟩

theorem upperOwner {m a k c : Nat} (common : Common m a k) (above : m < (c+1)*((c+2)*2)) :
    a ≤ c := by
  apply Nat.le_of_not_lt
  intro more
  exact Nat.not_lt_of_ge (reverseCut more (cutoff common)) above

theorem countAll {m a n t : Nat} (pos : 0<a) (hlo : a*n ≤ m) (hhi : m < (a+1)*n)
    (cut : (a+t)*((a+t+1)*2) ≤ m) (above : m < (a+t+1)*((a+t+2)*2)) :
    Count (EqualPosition m n) (repeats m t a n) := by
  have lo := (upperIff (Nat.succ_pos a)).mp (Nat.le_of_lt hhi)
  have hi := (lowerIff pos).mp hlo
  apply transfer (countRange pos lo hi cut)
  intro xs
  constructor
  · intro h
    obtain ⟨b,_,_,block⟩ := h
    exact ⟨b,block⟩
  · intro h
    obtain ⟨b,k,rfl,kn,common⟩ := h
    exact ⟨b,initialLower common kn hlo,upperOwner common above,k,rfl,kn,common⟩

theorem closedCount {m a n t : Nat} (pos : 0<a) (hlo : a*n ≤ m) (hhi : m < (a+1)*n)
    (cut : (a+t)*((a+t+1)*2) ≤ m) (above : m < (a+t+1)*((a+t+2)*2)) :
    ∃ w : Nat, Count (EqualPosition m n) w ∧
      n + (hits m t a + single n (ceilAt (a+1) m)) = w + (whole (a+t+1) m + 2*(t+1)) := by
  have lo := (upperIff (Nat.succ_pos a)).mp (Nat.le_of_lt hhi)
  exact ⟨repeats m t a n,countAll pos hlo hhi cut above,telescope lo cut⟩

theorem noPlateau {m a n : Nat} (hlo : a*n ≤ m) (small : m < a*((a+1)*2)) :
    Count (EqualPosition m n) 0 := by
  apply empty
  intro xs h
  obtain ⟨b,k,_,kn,common⟩ := h
  have lower := initialLower common kn hlo
  exact Nat.not_lt_of_ge (reverseCut lower (cutoff common)) small

end PositionCount73

/- There is one retained index per run of equal increments. An index
   k labels the reduction from k+2 boxes to k+1 boxes. -/
namespace Runs73

open FirstZero73 Bands73 PositionCount73 Counting73 Recentering73 BandSum73 Endpoints73

def Retained (m n bound : Nat) (xs : List Nat) : Prop :=
  ∃ k : Nat, k < bound ∧ [k] = xs ∧ ¬ EqualPosition m n xs

def AllIndices (bound : Nat) (xs : List Nat) : Prop :=
  ∃ k : Nat, k < bound ∧ [k] = xs

theorem allCount (b : Nat) : Count (AllIndices b) b := by
  exact ⟨fun i => [i],fun i hi => ⟨i,hi,rfl⟩,
    fun _ h => h,fun _ _ _ _ e => (List.cons.inj e).1⟩

theorem tieIff {m n k a u : Nat} (h : k+2 ≤ n) (e : m=a*(k+1)+u) (small : u<k+1) :
    EqualPosition m n [k] ↔ Common m a k := by
  constructor
  · intro p
    obtain ⟨b,j,ident,_,common⟩ := p
    have eq : j=k := (List.cons.inj ident).1
    subst j
    have label := middleOwner common e small
    subst b
    exact common
  · exact fun c => ⟨a,k,rfl,h,c⟩

theorem tiesAreEqual {m n k p r a u b v : Nat} (size : k+2 ≤ n)
    (mass : m=p*(k+2)+r) (fit : r ≤ k+2) (e : r+p=a*(k+1)+u)
    (next : u+(p+a)=b*k+v) (hu : u<k+1) (hv : v ≤ k) :
    EqualPosition m n [k] ↔ edge (k+1) p a u = edge k (p+a) b v := by
  subst m
  exact (tieIff size (totalSplit e) hu).trans (equalIff fit e next hv).symm

theorem hasDecision (m n k : Nat) : EqualPosition m n [k] ∨ ¬EqualPosition m n [k] := by
  cases Nat.lt_or_ge n (k+2) with
  | inl large =>
    apply Or.inr
    intro h
    obtain ⟨_,j,e,le,_⟩ := h
    have same : j=k := (List.cons.inj e).1
    subst j
    exact Nat.not_lt_of_ge le large
  | inr fit =>
    obtain ⟨a,u,small,eq⟩ := splitExists (Nat.succ_pos k) m
    have change := tieIff fit eq small
    cases Nat.lt_or_ge m (a*(k+2)) with
    | inl low => exact .inr (fun h => Nat.not_lt_of_ge (change.mp h).1 low)
    | inr left =>
      cases Nat.lt_or_ge ((a+1)*k) m with
      | inl high => exact .inr (fun h => Nat.not_lt_of_ge (change.mp h).2 high)
      | inr right => exact .inl (change.mpr ⟨left,right⟩)

theorem keepCount (m n b : Nat) : ∃ d, Count (Retained m n b) d := by
  induction b with
  | zero =>
    refine ⟨0,empty ?_⟩
    intro xs h
    obtain ⟨k,bad,_⟩ := h
    exact Nat.not_succ_le_zero _ bad
  | succ b ih =>
    obtain ⟨d,prior⟩ := ih
    cases hasDecision m n b with
    | inl tie =>
      refine ⟨d,transfer prior ?_⟩
      intro xs
      constructor
      · intro h
        obtain ⟨k,lt,e,keep⟩ := h
        exact ⟨k,Nat.le.step lt,e,keep⟩
      · intro h
        obtain ⟨k,lt,rfl,keep⟩ := h
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with
        | inl eq =>
          subst k
          exact False.elim (keep tie)
        | inr before => exact ⟨k,before,rfl,keep⟩
    | inr separate =>
      have one : Count (fun xs => xs=[b]) 1 := singleton [b] rfl (fun _ h => h)
      have apart : ∀ xs, Retained m n b xs → xs=[b] → False := by
        intro xs h eq
        obtain ⟨k,lt,ident,_⟩ := h
        exact Nat.ne_of_lt lt (List.cons.inj (ident.trans eq)).1
      refine ⟨d+1,transfer (disjointUnion prior one apart) ?_⟩
      intro xs
      constructor
      · intro h
        cases h with
        | inl p =>
          obtain ⟨k,lt,eq,free⟩ := p
          exact ⟨k,Nat.le.step lt,eq,free⟩
        | inr eq =>
          subst xs
          exact ⟨b,Nat.lt_succ_self _,rfl,separate⟩
      · intro h
        obtain ⟨k,lt,rfl,keep⟩ := h
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with
        | inl eq => exact .inr (congrArg (fun j => [j]) eq)
        | inr before => exact .inl ⟨k,before,rfl,keep⟩

theorem partition {m n d w : Nat} (left : Count (Retained m (n+1) n) d)
    (right : Count (EqualPosition m (n+1)) w) : d+1+w = n+1 := by
  have apart : ∀ xs, Retained m (n+1) n xs → EqualPosition m (n+1) xs → False := by
    intro xs h
    obtain ⟨_,_,_,keep⟩ := h
    exact keep
  have eq : d+w=n := by
    apply Counting73.unique _ (allCount n)
    apply transfer (disjointUnion left right apart)
    intro xs
    constructor
    · intro h
      cases h with
      | inl ok =>
        obtain ⟨k,lt,e,_⟩ := ok
        exact ⟨k,lt,e⟩
      | inr hit =>
        obtain ⟨_,k,e,le,_⟩ := hit
        exact ⟨k,Nat.le_of_succ_le_succ le,e⟩
    · intro h
      obtain ⟨k,lt,rfl⟩ := h
      cases hasDecision m (n+1) k with
      | inl yes => exact .inr yes
      | inr no => exact .inl ⟨k,lt,rfl,no⟩
  exact (Nat.add_right_comm d 1 w).trans (congrArg Nat.succ eq)

theorem exactCount {m a n t : Nat} (pos : 0<a)
    (hlo : a*(n+1) ≤ m) (hhi : m < (a+1)*(n+1))
    (cut : (a+t)*((a+t+1)*2) ≤ m) (above : m < (a+t+1)*((a+t+2)*2)) :
    ∃ d : Nat, Count (Retained m (n+1) n) d ∧
      d + 1 + (hits m t a + single (n+1) (ceilAt (a+1) m)) =
      whole (a+t+1) m + 2*(t+1) := by
  obtain ⟨d,h⟩ := keepCount m (n+1) n
  have total := partition h (countAll pos hlo hhi cut above)
  have lo := (upperIff (Nat.succ_pos a)).mp (Nat.le_of_lt hhi)
  exact ⟨d,h,countFormula lo cut total⟩

theorem shortCount {m a n : Nat} (hlo : a*(n+1) ≤ m) (small : m < a*((a+1)*2)) :
    Count (Retained m (n+1) n) n := by
  obtain ⟨d,h⟩ := keepCount m (n+1) n
  have eq : d=n := Nat.succ.inj (partition h (noPlateau hlo small))
  subst d
  exact h

end Runs73

/- The retained indices enumerate the distinct numerical costs. -/
namespace Distinct73
open Counting73 PositionCount73 Runs73 FirstZero73 Endpoints73 Recentering73

def residue (k m : Nat) := m - whole k m * k

def price (m i : Nat) : Nat :=
  let p := whole (i+2) m
  let x := residue (i+2) m + p
  edge (i+1) p (whole (i+1) x) (residue (i+1) x)

def Values (m n : Nat) (xs : List Nat) : Prop :=
  ∃ i : Nat, i < n ∧ [price m i] = xs

def tag (m : Nat) : List Nat → List Nat
  | [] => []
  | i :: _ => [price m i]

theorem quotient {m k a u : Nat} (e : m=a*k+u) (lt : u<k) :
    whole k m=a ∧ residue k m=u := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le u) lt
  have lo := (lowerIff (m:=m) (z:=a) pos).mp
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm)))
  have hi : m < k*(a+1) := by
    rw [e,Nat.mul_succ,Nat.mul_comm k a]
    exact Nat.add_lt_add_left lt _
  have le := Nat.le_of_not_lt
    (fun gt => Nat.not_lt_of_ge ((lowerIff (m:=m) (z:=a+1) pos).mpr gt) hi)
  have eq := Nat.le_antisymm le lo
  refine ⟨eq,?_⟩
  unfold residue
  rw [eq,e,PairCounts73.dropPrefix]

theorem atIndex {m i p r a u : Nat} (mass : m=p*(i+2)+r) (fit : r<i+2)
    (e : r+p=a*(i+1)+u) (small : u<i+1) : price m i = edge (i+1) p a u := by
  have x := quotient mass fit
  have y := quotient e small
  unfold price
  rw [x.1,x.2]
  change edge (i+1) p (whole (i+1) (r+p)) (residue (i+1) (r+p)) = edge (i+1) p a u
  rw [y.1,y.2]

theorem neighbours (m n i : Nat) (size : i+1<n) :
    price m (i+1) ≤ price m i ∧
    (price m (i+1) = price m i ↔ EqualPosition m (n+1) [i+1]) := by
  obtain ⟨p,r,fit,mass⟩ := splitExists (Nat.succ_pos (i+2)) m
  obtain ⟨a,u,hu,e⟩ := splitExists (Nat.succ_pos (i+1)) (r+p)
  obtain ⟨b,v,hv,f⟩ := splitExists (Nat.succ_pos i) (u+(p+a))
  have next := mass.trans (totalSplit e)
  rw [atIndex mass fit e hu,atIndex next hu f hv]
  exact ⟨Increment73.nondecreasing (Nat.le_of_lt fit) e b v,
    (tiesAreEqual (Nat.succ_le_succ size) mass (Nat.le_of_lt fit) e f hu (Nat.le_of_lt hv)).symm⟩

theorem ordered {m n i j : Nat} (h : i ≤ j) (hj : j<n) : price m j ≤ price m i := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    exact Nat.le_trans (neighbours m n _ hj).1 (ih (Nat.le_of_lt hj))

theorem jump {m n i j : Nat} (lt : i<j) (hj : j<n) (kept : ¬ EqualPosition m (n+1) [j]) :
    price m j < price m i := by
  cases j with
  | zero => exact False.elim (Nat.not_succ_le_zero _ lt)
  | succ j =>
    have h := neighbours m n j hj
    have strict := Nat.lt_of_le_of_ne h.1 (fun e => kept (h.2.mp e))
    exact Nat.lt_of_lt_of_le strict (ordered (Nat.le_of_lt_succ lt) (Nat.le_of_lt hj))

theorem firstKept {m n : Nat} (pos : 0<m) : ¬ EqualPosition m (n+1) [0] := by
  intro h
  obtain ⟨a,k,e,_,common⟩ := h
  have eq : k=0 := (List.cons.inj e).1
  subst k
  exact Nat.not_lt_of_ge common.2 pos

theorem representative {m n i : Nat} (pos : 0<m) (hi : i<n) :
    ∃ j : Nat, j<n ∧ ¬ EqualPosition m (n+1) [j] ∧ price m j = price m i := by
  induction i with
  | zero => exact ⟨0,hi,firstKept pos,rfl⟩
  | succ i ih =>
    cases hasDecision m (n+1) (i+1) with
    | inr fresh => exact ⟨i+1,hi,fresh,rfl⟩
    | inl tie =>
      obtain ⟨j,hj,kept,eq⟩ := ih (Nat.le_of_lt hi)
      exact ⟨j,hj,kept,eq.trans ((neighbours _ _ _ hi).2.mpr tie).symm⟩

theorem countValues {m n d : Nat} (pos : 0<m) (h : Count (Retained m (n+1) n) d) :
    Count (Values m n) d := by
  have one : ∀ xs ys, Retained m (n+1) n xs → Retained m (n+1) n ys →
      tag m xs = tag m ys → xs = ys := by
    intro xs ys left right same
    obtain ⟨i,hi,rfl,pi⟩ := left
    obtain ⟨j,hj,rfl,pj⟩ := right
    have eq : price m i = price m j := (List.cons.inj same).1
    cases Nat.lt_trichotomy i j with
    | inl lt => exact False.elim (Nat.ne_of_lt (jump lt hj pj) eq.symm)
    | inr other =>
      cases other with
      | inl e => exact congrArg (fun k => [k]) e
      | inr lt => exact False.elim (Nat.ne_of_lt (jump lt hi pi) eq)
  apply transfer (image h one)
  intro xs
  constructor
  · intro a
    obtain ⟨ys,⟨i,hi,rfl,_⟩,rfl⟩ := a
    exact ⟨i,hi,rfl⟩
  · intro a
    obtain ⟨i,hi,rfl⟩ := a
    obtain ⟨j,hj,kept,eq⟩ := representative pos hi
    exact ⟨[j],⟨j,hj,rfl,kept⟩,congrArg (fun x => [x]) eq⟩

theorem divisorFormula {m p n t : Nat} (pos : 0<p)
    (hlo : p*(n+1) ≤ m) (hhi : m < (p+1)*(n+1))
    (cut : (p+t)*((p+t+1)*2) ≤ m) (above : m < (p+t+1)*((p+t+2)*2)) :
    ∃ d : Nat, Count (Values m n) d ∧
      d + 1 + (BandSum73.hits m t p + single (n+1) (ceilAt (p+1) m)) =
      whole (p+t+1) m + 2*(t+1) := by
  obtain ⟨d,h,eq⟩ := exactCount pos hlo hhi cut above
  exact ⟨d,countValues (Nat.lt_of_lt_of_le (Nat.mul_pos pos (Nat.succ_pos _)) hlo) h,eq⟩

theorem shortRange {m p n : Nat} (pos : 0<p) (hlo : p*(n+1) ≤ m) (small : m < p*((p+1)*2)) :
    Count (Values m n) n :=
  countValues (Nat.lt_of_lt_of_le (Nat.mul_pos pos (Nat.succ_pos _)) hlo) (shortCount hlo small)

end Distinct73
