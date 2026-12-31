/- Finite arithmetic for the arbitrary-width cut bound in WEIGHTS.md.
   A true entry means the derived squared upper bound is strictly below
   (num/den)^2.  Only positive cut sizes require the matching calculation. -/
namespace WeightedCuts

def mixTop (d : Nat) :=
  if d = 29 then 86 else if d = 28 then 13 else
    if d % 2 = 1 then 2 else 2*(d-4)

def mixBot (d : Nat) :=
  if d = 29 then 125 else if d = 28 then 20 else
    if d % 2 = 1 then 3 else 3*(d-3)

def corrTop (d k : Nat) :=
  if d % 2 = 1 then mixTop d * (d-1) * (k/2) * (d/2 - k/2)
  else mixTop d * (k*(d-k) - (k%2)*(d-1))

def corrBot (d : Nat) :=
  if d % 2 = 1 then mixBot d * d * (d/2) * (d/2-1)
  else mixBot d * d * (d-2)

def tangent (d k : Nat) :=
  k*(d-k)*corrBot d*(d-2) + corrTop d k * d*(d-1)*(d-1)

def radius (d : Nat) := d*(d-1)*corrBot d*(d-2)

def within (d k num den : Nat) : Bool :=
  if k = 0 then true
  else if d ≤ 14 ∨ k ≤ 2 then
    Nat.ble (den^2*4*k*(d-k)+1) (num^2*(d-1))
  else
    Nat.ble (den^2*d*corrBot d*(tangent d k)^2+1)
      (num^2*2*corrTop d k*(radius d)^2)

def all (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | k+1 => all f k && f (k+1)

private theorem both (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | true => exact ⟨rfl,h⟩
  | false => exact Bool.noConfusion h

private theorem get (f : Nat → Bool) (n : Nat) (h : all f n = true)
    (j : Nat) (hj : j ≤ n) : f j = true := by
  induction n with
  | zero =>
    have t := Nat.le_antisymm hj (Nat.zero_le _)
    subst j
    exact h
  | succ n ih =>
    have t := both (all f n) (f (n+1)) h
    cases Nat.lt_or_ge j (n+1) with
    | inl small => exact ih t.1 (Nat.le_of_lt_succ small)
    | inr last =>
      have e := Nat.le_antisymm hj last
      subst j
      exact t.2

def row (d : Nat) := all (fun k => within d k 3999 1000) (d/2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem allSizes : all row 29 = true := rfl

theorem ordinary (d k : Nat) (hd : d ≤ 29) (hk : k ≤ d/2) :
    within d k 3999 1000 = true :=
  get (fun j => within d j 3999 1000) (d/2) (get row 29 allSizes d hd) k hk

-- If a nearly isolated triangle is placed together, the remaining
-- graph has 25 or 26 vertices.  The needed smaller side has size
-- at most 10, or is 11 (on 25) or 12 (on 26).
set_option maxHeartbeats 2000000 in
theorem afterTriangle (k : Nat) (hk : k ≤ 10) :
    within 25 k 381 100 = true ∧ within 26 k 381 100 = true ∧
    within 25 11 381 100 = true ∧ within 26 12 381 100 = true :=
  ⟨get (fun j => within 25 j 381 100) 10 rfl k hk,
   get (fun j => within 26 j 381 100) 10 rfl k hk, rfl, rfl⟩

-- For the two exceptional mixtures, a triple of weight 5/117 or
-- 26/301 respectively already ensures matching cut mass at least one.
theorem triangleMargins :
    13*5*27 + 7*75*117 = 20*117*27 ∧
    28*86*26 + (39*78+3*125)*301 = 29*125*301 ∧
    5*301 ≤ 26*117 ∧ (3810*301 + 52000) < 3999*301 :=
  ⟨rfl,rfl,Nat.le_of_ble_eq_true rfl,
   Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)⟩

theorem largerOddCuts :
    20*27 < 7*5*23 ∧ 29*125 < 5*(39*24+125) :=
  ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl),
   Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)⟩

#print axioms allSizes
#print axioms ordinary
#print axioms afterTriangle
#print axioms triangleMargins
#print axioms largerOddCuts
end WeightedCuts
