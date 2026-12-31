/- The signed sum at one endpoint.  A list records the multiplicity
   of each outgoing channel in a fixed monomial, in channel order.
   A coefficient of that monomial can be arbitrary. -/
namespace FlagCover

structure Difference (K : Type) where
  zero : K
  sub : K → K → K
  same : ∀ x, sub x x = zero
  neutral : ∀ x, sub x zero = x

variable {K : Type} (g : Difference K)

def weight : List Nat → Nat
  | [] => 0
  | a :: m => a + weight m

def covered : List Nat → Bool
  | [] => true
  | 0 :: _ => false
  | (_+1) :: m => covered m

def oneEach : List Nat → Bool
  | [] => true
  | 1 :: m => oneEach m
  | _ :: _ => false

-- At each step the channel is enabled in the positive branch.
-- In the negative branch it is disabled, so a positive use kills the monomial.
def signed : List Nat → K → K
  | [], x => x
  | 0 :: m, x => g.sub (signed m x) (signed m x)
  | (_+1) :: m, x => g.sub (signed m x) (signed m g.zero)

private theorem vanish (m : List Nat) : signed g m g.zero = g.zero := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    cases a with
    | zero => exact g.same _
    | succ n => exact g.same _

theorem projection (m : List Nat) (x : K) :
    signed g m x = if covered m then x else g.zero := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    cases a with
    | zero => exact g.same _
    | succ n =>
      change g.sub (signed g m x) (signed g m g.zero) = _
      rw [vanish, g.neutral]
      exact ih

theorem necessary (m : List Nat) (h : covered m = true) : m.length ≤ weight m := by
  induction m with
  | nil => exact Nat.le_refl _
  | cons a m ih =>
    cases a with
    | zero => exact Bool.noConfusion h
    | succ n =>
      change m.length+1 ≤ (n+1)+weight m
      rw [Nat.succ_add]
      exact Nat.succ_le_succ (Nat.le_trans (ih h) (Nat.le_add_left _ _))

private theorem first (m : List Nat) (h : weight m ≤ m.length) : covered m = oneEach m := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    cases a with
    | zero => rfl
    | succ n =>
      change (n+1)+weight m ≤ m.length+1 at h
      rw [Nat.succ_add] at h
      have b := Nat.le_of_succ_le_succ h
      cases n with
      | zero =>
        rw [Nat.zero_add] at b
        exact ih b
      | succ n =>
        change covered m = false
        cases c : covered m with
        | false => rfl
        | true =>
          have z := necessary m c
          have f := Nat.lt_of_le_of_lt z (Nat.lt_of_le_of_lt
            (Nat.le_add_left (weight m) n) (Nat.lt_succ_self (n + weight m)))
          rw [Nat.succ_add] at b
          exact False.elim (Nat.not_lt_of_ge b f)

theorem lower (m : List Nat) (h : weight m < m.length) (x : K) : signed g m x = g.zero := by
  rw [projection]
  cases c : covered m with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge (necessary m c) h)

theorem leading (m : List Nat) (h : weight m = m.length) (x : K) :
    signed g m x = if oneEach m then x else g.zero := by
  rw [projection, first m (Nat.le_of_eq h)]

private theorem uncancel {x y z : Nat} (q : x+z ≤ y+z) : x ≤ y :=
  Nat.le_of_not_lt (fun bad => Nat.not_lt_of_ge q (Nat.add_lt_add_right bad z))

private theorem cancel {x y z : Nat} (q : z+x ≤ z+y) : x ≤ y :=
  Nat.le_of_not_lt (fun bad => Nat.not_lt_of_ge q (Nat.add_lt_add_left bad z))

-- A product containing several copies of the implicit equation can only
-- reach minimum degree if there is no excess degree in any of its factors.
theorem noExtra (a b x y e : Nat) (ha : a ≤ x) (hb : b ≤ y)
    (budget : x+y+e ≤ a+b) : x=a ∧ y=b ∧ e=0 := by
  have h : x+y ≤ a+b := Nat.le_trans (Nat.le_add_right _ _) budget
  have upper : x ≤ a := uncancel
    (Nat.le_trans (Nat.add_le_add_left hb x) h)
  have other : y ≤ b := cancel
    (Nat.le_trans (Nat.add_le_add_right ha y) h)
  have zero : e ≤ 0 := by
    apply cancel (z:=x+y)
    exact Nat.le_trans budget (show a+b ≤ x+y from Nat.add_le_add ha hb)
  exact ⟨Nat.le_antisymm upper ha,Nat.le_antisymm other hb,Nat.le_antisymm zero (Nat.zero_le _)⟩

#print axioms projection
#print axioms necessary
#print axioms lower
#print axioms leading
#print axioms noExtra
end FlagCover
