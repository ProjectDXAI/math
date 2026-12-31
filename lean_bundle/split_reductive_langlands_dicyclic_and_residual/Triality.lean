/- A common root-channel obstruction for F4, E6, E7 and E8.
   The first four coordinates form a D4. Half roots are encoded by
   four signs. The two order-six torus generators are evaluated with
   doubled phases modulo 12, avoiding any division. -/
set_option autoImplicit false
namespace Triality

structure Signs where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def term (s : Bool) (n : Nat) : Nat :=
  match s with
  | true => n
  | false => 12 - n

-- Rows in the first D4 are (3,5), (-1,-3), (5,5), and either
-- (-7,7) or (1,-1). Colors are packed in base 12.
def color (other : Bool) (p : Signs) : Nat :=
  let i := match other with | true => 1 | false => 5
  let j := match other with | true => 11 | false => 7
  let x := (term p.a 3 + term p.b 11 + term p.c 5 + term p.d i) % 12
  let y := (term p.a 5 + term p.b 9 + term p.c 5 + term p.d j) % 12
  12 * x + y

def same (x y : Bool) : Nat :=
  match xor x y with | true => 0 | false => 1

-- In the sum of two half roots, exactly the equal signs survive.
def support (x y : Signs) : Nat :=
  same x.a y.a + same x.b y.b + same x.c y.c + same x.d y.d

def Active (other : Bool) : Prop :=
  ∃ x y, color other x = 2 ∧ color other y = 24 ∧ support x y = 1

private theorem distinct {x y : Nat} (no : Nat.beq x y = false)
    (yes : Nat.beq y y = true) (e : x = y) : False := by
  have z := no.symm.trans ((congrArg (fun n => Nat.beq n y) e).trans yes)
  exact Bool.noConfusion z

theorem first_half (x : Signs) (e : color false x = 2) :
    x = ⟨true,true,true,true⟩ := by
  obtain ⟨a,b,c,d⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact False.elim (distinct rfl rfl e)

theorem second_half (y : Signs) (e : color false y = 24) :
    y = ⟨true,true,true,false⟩ := by
  obtain ⟨a,b,c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact False.elim (distinct rfl rfl e)

theorem channel_zero : ¬ Active false := by
  rintro ⟨x,y,p,q,h⟩
  rw [first_half x p,second_half y q] at h
  have e : 3 = 1 := h
  exact distinct rfl rfl e

theorem channel_live : Active true :=
  ⟨⟨true,false,false,true⟩,⟨false,true,false,false⟩,rfl,rfl,rfl⟩

-- A second half-root pair supplies an output vector in the E-series.
-- The last three signs agree within each input, also allowing both
-- the E7 and the E6 orthogonality restrictions.
theorem complementary_half :
    ∃ x y : Signs, x.b = x.c ∧ x.c = x.d ∧ y.b = y.c ∧ y.c = y.d ∧
      x.a = y.a ∧ support x y = 1 :=
  ⟨⟨true,true,true,true⟩,⟨true,false,false,false⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- The Lie-theoretic input here is just the root-space bracket rule in the
-- two specified channels. No basis preservation by the candidate map
-- is assumed. Use its inverse to pull back the nonzero bracket.
variable {V : Type}

def HasBracket (P Q : V → Prop) (br : V → V → V) (z : V) : Prop :=
  ∃ x y, P x ∧ Q y ∧ br x y ≠ z

theorem no_transport (P Q : Bool → V → Prop) (br : V → V → V) (z : V)
    (rootRule : ∀ b, HasBracket (P b) (Q b) br z ↔ Active b)
    (f g : V → V) (left : ∀ x, f (g x) = x) (zero : f z = z)
    (law : ∀ x y, f (br x y) = br (f x) (f y))
    (p : ∀ x, P true x → P false (g x)) (q : ∀ y, Q true y → Q false (g y)) :
    False := by
  obtain ⟨x,y,h,k,ne⟩ := (rootRule true).mpr channel_live
  apply channel_zero
  refine (rootRule false).mp ⟨g x,g y,p x h,q y k,?_⟩
  intro collision
  have e := law (g x) (g y)
  rw [collision,zero,left,left] at e
  exact ne e.symm

end Triality
