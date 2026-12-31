/- Exact integer checks for the 110-mark proof.  The final input is
   the implication from the Euclidean price comparison in PORTS.md. -/
namespace CompletePrice
set_option exponentiation.threshold 1024

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

private theorem plus (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem addPow (a b c : Nat) : a^(b+c) = a^b*a^c := by
  induction c with
  | zero => exact (Nat.mul_one (a^b)).symm
  | succ c ih => rw [Nat.add_succ, Nat.pow_succ, ih, Nat.pow_succ a c, assoc]

private theorem power (a b c : Nat) : (a^b)^c = a^(c*b) := by
  induction c with
  | zero => rw [Nat.zero_mul, Nat.pow_zero, Nat.pow_zero]
  | succ c ih => rw [Nat.pow_succ, ih, Nat.succ_mul, addPow]

def prodFrom (a : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => prodFrom a k * (a+k)

theorem halfCount : prodFrom 56 55 < 2^107 * prodFrom 1 55 :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

theorem halfForce : 815^2 ≤ 2*110*55^2 := Nat.le_of_ble_eq_true rfl

theorem smallerOrder :
    (16 * 27^2 > 2*28*(14^2)) ∧
    (1025*29)^2 < (2*30*15^2)*256^2 :=
  ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl),
    Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)⟩

theorem slots : 331 * 2^54 < 2^63 :=
    Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

theorem initial : 109*91+63 < 10000 :=
    Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

-- At rank-one exits, s >= 91 and W <= 9.3 give at least 19/2 bits per slot.
theorem scalar (s : Nat) (hs : 91 ≤ s) :
    (19*93 ≤ 20*s) ∧ (6*110)^2 < 2^19 :=
  ⟨Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.mul_le_mul_left 20 hs),
   Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)⟩

-- If n ≤ 2^(451s), a move by 364/E saves at least 364² s/E.
-- All half exits together can then supply less than half the target.
theorem charge (s : Nat) (hs : 91 ≤ s) :
    11990*108*93 < 10*364^2*s :=
  Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
    (Nat.mul_le_mul_left (10*364^2) hs)

theorem padding (m s : Nat) (hm : m ≤ 331 * 2^54 * 2^(109*(s+1))) :
    m ≤ 2^(109*s+172) := by
  have up := Nat.le_trans hm
    (Nat.mul_le_mul_right (2^(109*(s+1))) (Nat.le_of_lt slots))
  rw [← addPow, Nat.mul_add, Nat.mul_one, Nat.add_comm 63, Nat.add_assoc] at up
  exact up

theorem rate (s : Nat) (hs : 91 ≤ s) : 65*(109*s+172) ≤ 16*(451*s) := by
  have small : 65*172 ≤ 131*s :=
    Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.mul_le_mul_left 131 hs)
  rw [Nat.mul_add, ← assoc, ← assoc]
  have ok := Nat.add_le_add_left small ((65*109)*s)
  rw [← plus] at ok
  exact ok

theorem exponent (m n s : Nat) (hs : 91 ≤ s)
    (hm : m ≤ 331 * 2^54 * 2^(109*(s+1))) (hn : 2^(451*s) ≤ n) :
    m^65 ≤ n^16 := by
  have e : (2^(109*s+172))^65 ≤ (2^(451*s))^16 := by
    rw [power, power]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (rate s hs)
  exact Nat.le_trans (Nat.pow_le_pow_left (padding m s hm) 65)
    (Nat.le_trans e (Nat.pow_le_pow_left hn 16))

#print axioms halfCount
#print axioms halfForce
#print axioms smallerOrder
#print axioms slots
#print axioms initial
#print axioms scalar
#print axioms charge
#print axioms padding
#print axioms rate
#print axioms exponent

/- Rounded price accounting. For an exit type (one or two equal-sized groups)
   use the ceiling of 2^486 times its normalized spectral contribution.
   The three inequalities in Account express the external price comparison.
   In particular no lower bound on n is an input to the final theorem. -/
def choose (k : Nat) : Nat := prodFrom 1 110 / (prodFrom 1 k * prodFrom 1 (110-k))

def budget (a : Nat) : Nat := 2 * choose a * 2^(486-9*a)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f (k+1)

structure Account (s n : Nat) where
  pair : Nat → Nat
  half : Nat
  cover : 2^486 ≤ half + total pair 54
  small : ∀ a t, 1 ≤ a → a ≤ 54 → t ≤ 486 → 93*t ≤ 10*s*a →
      pair a ≤ 2 * choose a * 2^(486-t)
  middle : ∀ a b t, t ≤ 486 → n ≤ 2^b → a+b ≤ 815*s →
      11990*t*93*s ≤ 10*a^2 → half ≤ choose 55 * 2^(486-t)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem sumCheck :
    choose 55 * 2^(486-108) + total budget 54 < 2^486 :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem productSquare (a b : Nat) : (a*b)^2 = a^2*b*b := by
  have sq (x : Nat) : x^2 = x*x := by
    change x^((0+1)+1) = _
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [sq, sq,
      assoc a b, ← assoc b, Nat.mul_comm b a, ← assoc a (a*b), ← assoc a a]

theorem pairSum (s n : Nat) (x : Account s n) (hs : 91 ≤ s)
    (k : Nat) (hk : k ≤ 54) : total x.pair k ≤ total budget k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have small : 9*(k+1) ≤ 486 := Nat.mul_le_mul_left 9 hk
    have rate : 93*9 ≤ 10*s := Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.mul_le_mul_left 10 hs)
    have rate' := Nat.mul_le_mul_right (k+1) rate
    rw [assoc 93] at rate'
    exact Nat.add_le_add (ih (Nat.le_of_succ_le hk))
      (x.small _ _ (Nat.succ_pos _) hk small rate')

theorem halfSum (s n : Nat) (x : Account s n) (hs : 91 ≤ s)
    (h : n ≤ 2^(451*s)) : x.half ≤ choose 55 * 2^(486-108) := by
  apply x.middle (364*s) (451*s) 108 (Nat.le_of_ble_eq_true rfl) h
  · rw [← plus]
    exact Nat.le_refl _
  · have c := Nat.mul_le_mul_right s (Nat.le_of_lt (charge s hs))
    rw [productSquare, ← assoc 10 (364^2*s) s, ← assoc 10 (364^2) s]
    exact c

theorem forceSize (s n : Nat) (x : Account s n) (hs : 91 ≤ s) :
    2^(451*s) < n := by
  apply Nat.lt_of_not_le
  intro h
  have top := Nat.add_le_add (halfSum s n x hs h) (pairSum s n x hs 54 (Nat.le_refl _))
  exact Nat.not_lt_of_ge (Nat.le_trans x.cover top) sumCheck

theorem fromPriceComparison (m n s : Nat) (x : Account s n)
    (hs : 91 ≤ s) (hm : m ≤ 331 * 2^54 * 2^(109*(s+1))) :
    m^65 ≤ n^16 :=
  exponent m n s hs hm (Nat.le_of_lt (forceSize s n x hs))

#print axioms sumCheck
#print axioms pairSum
#print axioms halfSum
#print axioms forceSize
#print axioms fromPriceComparison

/- Select a fitting power of two with a non-fitting successor, including the root coordinate.
   No maximality assumption on the scale is needed from the caller. -/
def footprint (s : Nat) : Nat := (331 * 2^54 - 110) * 2^(109*s)

private theorem chooseBand (f : Nat → Nat) (a m : Nat) (ha : f a < m)
    (k : Nat) (hk : m ≤ f (a+k)) :
    ∃ s, a ≤ s ∧ f s < m ∧ m ≤ f (s+1) := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_of_ge hk ha)
  | succ k ih =>
    cases Nat.lt_or_ge (f (a+k)) m with
    | inl fit => exact ⟨a+k, Nat.le_add_right a k, fit, hk⟩
    | inr stop => exact ih stop

set_option exponentiation.threshold 10000 in
theorem scaleFromSize (m : Nat) (hm : 2^10000 ≤ m) :
    ∃ s, 91 ≤ s ∧ footprint s < m ∧ m ≤ footprint (s+1) := by
  have lo : footprint 91 < 2^10000 := by
    have p : 331 * 2^54 - 110 < 2^63 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) slots
    have v := Nat.mul_lt_mul_of_pos_right p (Nat.one_le_pow (109*91) 2 (Nat.succ_pos _))
    rw [← addPow, Nat.add_comm 63] at v
    exact Nat.lt_of_lt_of_le v (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt initial))
  apply chooseBand footprint 91 m (Nat.lt_of_lt_of_le lo hm) m
  have u : m ≤ 109*(91+m) := by
    have j : 1 ≤ 109 := Nat.succ_pos _
    have v := Nat.mul_le_mul_right (91+m) j
    rw [Nat.one_mul] at v
    exact Nat.le_trans (Nat.le_add_left _ _) v
  have p : 1 ≤ 331 * 2^54 - 110 := Nat.le_of_ble_eq_true rfl
  have v := Nat.mul_le_mul_right (2^(109*(91+m))) p
  rw [Nat.one_mul] at v
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) u) v)

set_option exponentiation.threshold 10000 in
theorem fromAllFittingCharts (m n : Nat) (hm : 2^10000 ≤ m)
    (supply : ∀ s, 91 ≤ s → footprint s < m → Account s n) : m^65 ≤ n^16 := by
  obtain ⟨s,hs,fit,top⟩ := scaleFromSize m hm
  exact fromPriceComparison m n s (supply s hs fit) hs
    (Nat.le_trans top (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))

#print axioms scaleFromSize
#print axioms fromAllFittingCharts
end CompletePrice
