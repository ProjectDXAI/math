/- One fixed integer background.  The independent label symmetries reduce
   each coefficient to a function of the vector of match bits. -/
namespace ExactChart

structure Diffs (K : Type) where
  zero : K
  sub : K → K → K
  same : ∀ a, sub a a = zero
  right : ∀ a, sub a zero = a

variable {K : Type} (g : Diffs K)

def gate : List Bool → Bool
  | [] => true
  | b::bs => b && gate bs

-- Replacing a row label with reference 0 always makes that comparison false.
def applyRows : List Bool → (List Bool → K) → K
  | [], f => f []
  | b::bs, f => applyRows bs (fun w => g.sub (f (b::w)) (f (false::w)))

private theorem nullRow (bs : List Bool) (f : List Bool → K)
    (h : ∀ t, f t = g.zero) : applyRows g bs f = g.zero := by
  induction bs generalizing f with
  | nil => exact h []
  | cons b bs ih =>
    rw [applyRows]
    exact ih _ (fun t => by rw [h, h, g.same])

theorem mismatch (bs : List Bool) (f : List Bool → K) (miss : gate bs = false) :
    applyRows g bs f = g.zero := by
  induction bs generalizing f with
  | nil => exact Bool.noConfusion miss
  | cons b bs ih =>
    rw [applyRows]
    cases b with
    | false => exact nullRow g _ _ (fun _ => g.same _)
    | true => exact ih _ miss

def keep : Bool → K → K
  | false, _ => g.zero
  | true, x => x

private theorem coincide (bs : List Bool) (f h : List Bool → K) (e : ∀ t, f t = h t) :
    applyRows g bs f = applyRows g bs h := by
  induction bs generalizing f h with
  | nil => exact e []
  | cons b t ih =>
    rw [applyRows, applyRows]
    exact ih _ _ (fun w => by rw [e, e])

-- The leading term is unchanged by every reference subtraction.
theorem leadingTable (bs : List Bool) (c : K) :
    applyRows g bs (fun t => keep g (gate t) c) = keep g (gate bs) c := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      exact mismatch g _ _ rfl
    | true =>
      rw [applyRows]
      exact (coincide g bs _ (fun t => keep g (gate t) c) (fun _ => g.right _)).trans ih

set_option maxRecDepth 4096

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

-- The magnitude of the leading coefficient for d = 2r.
def magnitude (r : Nat) :=
  (fact (r-1) * fact r)^(4*r-1) * fact r * fact (r+1)

private theorem notMultiple (c p q r : Nat) (cert : c = p*q+r)
    (hr : 0 < r) (hp : r < p) (a b : Nat) : c+p*a ≠ p*b := by
  rw [cert, Nat.add_right_comm, ← Nat.mul_add]
  intro h
  cases Nat.lt_or_ge (q+a) b with
  | inl step =>
    have bound := Nat.mul_le_mul_left p (Nat.succ_le_of_lt step)
    rw [Nat.mul_succ] at bound
    have gap := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hp (p*(q+a))) bound
    exact Nat.ne_of_lt gap h
  | inr step =>
    have gap := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p step)
      (Nat.lt_add_of_pos_right hr)
    exact Nat.ne_of_gt gap h

-- After removing the leading power, the higher coefficients give p times
-- a signed integer.  The two naturals a,b encode its positive and negative parts.
theorem survives4 (a b : Nat) : magnitude 2 + 5*a ≠ 5*b :=
  notMultiple (magnitude 2) 5 (magnitude 2 / 5) 1 rfl (Nat.succ_pos _)
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) a b

theorem survives30 (a b : Nat) : magnitude 15 + 17*a ≠ 17*b :=
  notMultiple (magnitude 15) 17 (magnitude 15 / 17) 15 rfl (Nat.succ_pos _)
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) a b

set_option maxHeartbeats 2000000 in
theorem survives110 (a b : Nat) : magnitude 55 + 59*a ≠ 59*b :=
  notMultiple (magnitude 55) 59 (magnitude 55 / 59) 35 rfl (Nat.succ_pos _)
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) a b

theorem retainedAlphabet :
    (100 < 2^91) ∧ (100^32 < 2*99^32) ∧
    2048*109 ≤ 2047*110 ∧ (2048*815)^2 ≤ 2047^2*665500 :=
  ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl),
   Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl),
   Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

#print axioms mismatch
#print axioms leadingTable
#print axioms survives4
#print axioms survives30
#print axioms survives110
#print axioms retainedAlphabet
end ExactChart
