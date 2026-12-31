/- A row carries the next path color, then the incoming and outgoing
   permutation colors. Pack them as three adjacent changes. -/
namespace Crossing

structure Row where
  x : Bool
  z : Bool
  y : Bool

def encode (a : Bool) (r : Row) : Row :=
  ⟨a ^^ r.x, r.x ^^ r.z, r.z ^^ r.y⟩

def decode (a : Bool) (r : Row) : Row :=
  let x := a ^^ r.x
  let z := x ^^ r.z
  ⟨x, z, z ^^ r.y⟩

def pack (a : Bool) : List Row → List Row
  | [] => []
  | r :: rs => encode a r :: pack r.x rs

def unpack (a : Bool) : List Row → List Row
  | [] => []
  | r :: rs => decode a r :: unpack (decode a r).x rs

private theorem undo (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

theorem oneRow (a : Bool) (r : Row) : decode a (encode a r) = r := by
  change (⟨a ^^ (a ^^ r.x), (a ^^ (a ^^ r.x)) ^^ (r.x ^^ r.z),
    ((a ^^ (a ^^ r.x)) ^^ (r.x ^^ r.z)) ^^ (r.z ^^ r.y)⟩ : Row) = r
  rw [undo, undo, undo]

theorem recover (a : Bool) (rs : List Row) : unpack a (pack a rs) = rs := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih => rw [pack, unpack, oneRow, ih]

def bit : Bool → Nat
  | true => 1
  | false => 0

def count (f : Row → Nat) : List Row → Nat
  | [] => 0
  | r :: rs => f r + count f rs

def weight (r : Row) : Nat := bit r.x + bit r.z + bit r.y
def changes := count weight
def incoming := count (fun r => bit r.z)
def outgoing := count (fun r => bit r.y)
def path := count (fun r => bit r.x)
def first (a : Bool) (rs : List Row) := bit a + path rs

private theorem mismatch (a b : Bool) : bit a ≤ bit b + bit (a ^^ b) := by
  cases a <;> cases b <;> exact Nat.le_of_ble_eq_true rfl

private theorem localBound (a : Bool) (r : Row) :
    bit r.x ≤ bit r.z + weight (encode a r) := by
  have h : bit (r.x ^^ r.z) ≤ weight (encode a r) :=
    Nat.le_trans (Nat.le_add_left _ (bit (a ^^ r.x))) (Nat.le_add_right _ (bit (r.z ^^ r.y)))
  exact Nat.le_trans (mismatch _ _) (Nat.add_le_add_left h _)

private theorem shuffle (w x y z : Nat) : w+x+(y+z) = w+y+(x+z) := by
  rw [Nat.add_assoc, Nat.add_left_comm x y z, ← Nat.add_assoc]

theorem pathBound (a : Bool) (rs : List Row) :
    path rs ≤ incoming rs + changes (pack a rs) := by
  induction rs generalizing a with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have h := Nat.add_le_add (localBound a r) (ih r.x)
    rw [shuffle] at h
    exact h

theorem lowWeight (a : Bool) (rs : List Row)
    (same : incoming rs = outgoing rs)
    (balanced : 683 ≤ first a rs + outgoing rs)
    (small : changes (pack a rs) ≤ 145) : 269 ≤ outgoing rs := by
  apply Nat.le_of_not_lt
  intro tiny
  have h : outgoing rs ≤ 268 := Nat.le_of_lt_succ tiny
  have hx : bit a ≤ 1 := by cases a <;> exact Nat.le_of_ble_eq_true rfl
  have hz : incoming rs ≤ 268 := same.symm ▸ h
  have hp := Nat.le_trans (pathBound a rs) (Nat.add_le_add hz small)
  have contra : 683 ≤ 682 :=
    Nat.le_trans balanced (Nat.add_le_add (Nat.add_le_add hx hp) h)
  exact Nat.not_le_of_gt (Nat.lt_succ_self 682) contra

#print axioms oneRow
#print axioms recover
#print axioms pathBound
#print axioms lowWeight
end Crossing
