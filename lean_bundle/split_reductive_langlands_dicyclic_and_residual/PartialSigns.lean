/- A six-coefficient obstruction in the quartic field example.
   Words index sign coordinates, with XOR as vector addition.
   A bilinear form on two subspaces of the binary cube extends
   to the two ambient cubes by completing bases. -/
set_option autoImplicit false
namespace PartialSigns

def addLow : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, x, y => (x%2+y%2)%2 + 2 * addLow k (x/2) (y/2)

local infixl:58 " ⊕₈ " => addLow 8

abbrev Table := Nat → Nat → Bool
structure Total (e : Table) : Prop where
  rows : ∀ i j k, e (i ⊕₈ j) k = xor (e i k) (e j k)
  cols : ∀ i j k, e i (j ⊕₈ k) = xor (e i j) (e i k)

theorem square (x y z w : Bool) :
    xor (xor x y) (xor z w) = xor (xor x z) (xor y w) := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

theorem cancel (x : Bool) : xor x x = false := by cases x <;> rfl
theorem zero_right (x : Bool) : xor x false = x := by cases x <;> rfl
theorem cycle (x y z : Bool) :
    xor (xor x y) (xor z (xor (xor y z) x)) = false := by
  cases x <;> cases y <;> cases z <;> rfl

-- The two shifted evaluations differ by the sum of four entries.
theorem shift {e : Table} (h : Total e) (a b c u v t : Nat) :
    xor (e (a ⊕₈ c) (u ⊕₈ t)) (e (b ⊕₈ c) (v ⊕₈ t)) =
      xor (xor (e a u) (e b v)) (xor (e (a ⊕₈ b) t) (e c (u ⊕₈ v))) := by
  rw [h.rows, h.rows b, h.rows a b, h.cols a, h.cols c, h.cols b,
      h.cols c v, h.cols c u v, square (xor (e a u) _), square (e c u),
      cancel, zero_right, square (e a u)]
  cases e a u <;> cases e b v <;> cases e a t <;> cases e b t <;>
    cases e c u <;> cases e c v <;> rfl

def test (e : Table) (a b c u v t : Nat) : Bool :=
  xor (xor (e c (u ⊕₈ v)) (xor (e a u) (e b v)))
    (xor (e (a ⊕₈ b) t)
      (xor (e (a ⊕₈ c) (u ⊕₈ t)) (e (b ⊕₈ c) (v ⊕₈ t))))

theorem six_term {e : Table} (h : Total e) (a b c u v t : Nat) :
    test e a b c u v t = false := by
  unfold test
  rw [shift h]
  have assoc (x y z : Bool) : xor x (xor y z) = xor (xor x y) z := by
    cases x <;> cases y <;> cases z <;> rfl
  rw [assoc (xor (e a u) (e b v)), cycle]

def obstruction (e : Table) :=
  xor (xor (e 240 15) (xor (e 81 166) (e 82 169)))
      (xor (e 3 240) (xor (e 161 86) (e 162 89)))

theorem quartic_check {e : Table} (h : Total e) :
    obstruction e = false := six_term h 81 82 240 166 169 240

def altered (w c : Nat) : Bool :=
  (Nat.beq w 81 || Nat.beq w 88) && Nat.beq c 166

theorem changed_value : obstruction altered = true := rfl

def Agrees (e f : Table) : Prop :=
  e 240 15 = f 240 15 ∧ e 81 166 = f 81 166 ∧ e 82 169 = f 82 169 ∧
  e 3 240 = f 3 240 ∧ e 161 86 = f 161 86 ∧ e 162 89 = f 162 89

theorem determined {e f : Table} (h : Agrees e f) :
    obstruction e = obstruction f := by
  obtain ⟨a,b,c,d,u,v⟩ := h
  unfold obstruction
  rw [a,b,c,d,u,v]

theorem no_extension : ¬ ∃ e, Total e ∧ Agrees e altered := by
  rintro ⟨e,h,q⟩
  exact Bool.noConfusion
    ((quartic_check h).symm.trans ((determined q).trans changed_value))

-- A true correction arising from changing the common frame cancels.
def plus (f g : Table) : Table := fun w c => xor (f w c) (g w c)

theorem additive (e f : Table) :
    obstruction (plus e f) = xor (obstruction e) (obstruction f) := by
  unfold obstruction plus
  rw [square (e 81 166),square (e 240 15),square (e 161 86),square (e 3 240),square]

theorem stable {e : Table} (h : Total e) :
    obstruction (plus altered e) = true := by
  rw [additive, quartic_check h, changed_value]
  rfl

end PartialSigns
