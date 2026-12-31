/- Two signed Frobenius matrices suffice to test the D-series example.
   The block at (a,b,s) is (-I)^s P^a diag(1,-1)^b, with P the swap.
   The natural two-dimensional scalar field has characteristic zero.
   true encodes a minus sign. -/
set_option autoImplicit false
namespace CuspidalD

abbrev Point := Bool × Bool
inductive Pencil where | A | B | C
open Pencil

def coord (i : Pencil) (p : Point) : Point :=
  match i with
  | A => p
  | B => (p.2,xor p.1 p.2)
  | C => (p.1,xor p.1 p.2)

structure Block where
  a : Bool
  b : Bool
  s : Bool

def lift (i : Pencil) (p : Point) (s : Bool) : Block :=
  ⟨(coord i p).1,(coord i p).2,s⟩

def neg (x : Block) : Block := ⟨x.a,x.b,!x.s⟩

def mul (x y : Block) : Block :=
  ⟨xor x.a y.a, xor x.b y.b, xor (xor x.s y.s) (x.b && y.a)⟩

def det (x : Block) : Bool := xor x.a x.b
def rot (x : Block) : Bool := x.a && x.b

-- The three norm relations and both mutual quadratic residues.
theorem radicals :
    19^2 = 17 * 4^2 + 89 ∧ 267^2 = 89 * 28^2 + 17*89 ∧
    51^2 = 17 * 8^2 + 17*89 ∧ 89 % 17 = 2^2 ∧ 27^2 % 89 = 17 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def p : Point := (true,true)
def q : Point := (false,true)

theorem determinant (x y : Block) :
    det (mul x y) = xor (det x) (det y) := by
  obtain ⟨a,b,_⟩ := x
  obtain ⟨c,d,_⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem square (x : Block) : mul x x = ⟨false,false,rot x⟩ := by
  obtain ⟨a,b,s⟩ := x
  cases a <;> cases b <;> cases s <;> rfl

theorem anti (i : Pencil) (s t : Bool) :
    mul (lift i p s) (lift i q t) = neg (mul (lift i q t) (lift i p s)) := by
  cases i <;> cases s <;> cases t <;> rfl

def unit (x : Bool) : Nat := match x with | false => 0 | true => 1

-- Exactly one of X,Y,XY contributes the rotating skew block.
theorem exactly_one (i : Pencil) (s t : Bool) :
    unit (rot (lift i p s)) + unit (rot (lift i q t)) +
    unit (rot (mul (lift i p s) (lift i q t))) = 1 := by
  cases i <;> cases s <;> cases t <;> rfl

def fixesLine (i : Pencil) (v : Point) : Prop :=
  ∃ r : Block, det r = true ∧ ∀ s, mul r (lift i v s) = mul (lift i v s) r

-- The choice of a determinant-reversing centralizer works for
-- the whole preimage of a projective line, including both signs.
theorem local_reflection (v : Point) : fixesLine A v ∨ fixesLine B v := by
  obtain ⟨a,b⟩ := v
  cases a <;> cases b
  · exact .inl ⟨⟨true,false,false⟩,rfl,fun s => by cases s <;> rfl⟩
  · exact .inl ⟨⟨false,true,false⟩,rfl,fun s => by cases s <;> rfl⟩
  · exact .inl ⟨⟨true,false,false⟩,rfl,fun s => by cases s <;> rfl⟩
  · exact .inr ⟨⟨true,false,false⟩,rfl,fun s => by cases s <;> rfl⟩

theorem no_common_reflection (i : Pencil) (r : Block) (s t : Bool)
    (x : mul r (lift i p s) = mul (lift i p s) r)
    (y : mul r (lift i q t) = mul (lift i q t) r) : det r = false := by
  have u := congrArg Block.s x
  have v := congrArg Block.s y
  obtain ⟨a,b,c⟩ := r
  cases i <;> cases a <;> cases b <;> cases c <;> cases s <;> cases t <;>
    first | rfl | (cases u <;> cases v)

def parity (v : Point) : List Pencil → Bool
  | [] => false
  | i :: z => xor (det (lift i v false)) (parity v z)

theorem three (v : Point) : parity v [A,B,C] = false := by
  obtain ⟨a,b⟩ := v
  cases a <;> cases b <;> rfl

theorem four (v : Point) : parity v [A,A,B,B] = false := by
  obtain ⟨a,b⟩ := v
  cases a <;> cases b <;> rfl

theorem add_pair (v : Point) (z : List Pencil) (i : Pencil) :
    parity v (i :: i :: z) = parity v z := by
  have h : ∀ a b : Bool, xor a (xor a b) = b := by
    intro a b
    cases a <;> cases b <;> rfl
  exact h _ _

end CuspidalD
