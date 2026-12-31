/- An explicit D4 torus pair on (Z/3)^2.  A plane is a character
   modulo reversal.  The even sign condition is the type D Weyl law.
   Global failure below allows an arbitrary reindexing, even a
   non-bijective one, so in particular it rules out permutations. -/
set_option autoImplicit false

namespace Orientation

inductive Digit where | zero | pos | neg
open Digit
abbrev Source := Digit × Digit

def opp : Digit → Digit
  | zero => zero
  | pos => neg
  | neg => pos

def add (x y : Digit) : Digit :=
  match x with
  | zero => y
  | pos => match y with | zero => pos | pos => neg | neg => zero
  | neg => match y with | zero => neg | pos => zero | neg => pos

def plus (p q : Source) : Source := (add p.1 q.1,add p.2 q.2)

theorem assoc (a b c : Digit) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem comm (a b : Digit) : add a b = add b a := by
  cases a <;> cases b <;> rfl

theorem neg_sum (a b : Digit) : opp (add a b) = add (opp a) (opp b) := by
  cases a <;> cases b <;> rfl

theorem exchange (a b c d : Digit) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc a b, ← assoc b c, comm b c, assoc c b, ← assoc a c]

inductive Plane where | x | y | sum | diff
open Plane

def weight : Plane → Source → Digit
  | x,p => p.1
  | y,p => p.2
  | sum,p => add p.1 p.2
  | diff,p => add p.1 (opp p.2)

def sign : Bool → Digit → Digit
  | false,t => t
  | true,t => opp t

theorem character (i : Plane) (p q : Source) :
    weight i (plus p q) = add (weight i p) (weight i q) := by
  cases i with
  | x => rfl
  | y => rfl
  | sum => exact exchange ..
  | diff =>
    change add (add p.1 q.1) (opp (add p.2 q.2)) = _
    rw [neg_sum]
    exact exchange ..

theorem signed_character (i : Plane) (b : Bool) (p q : Source) :
    sign b (weight i (plus p q)) = add (sign b (weight i p)) (sign b (weight i q)) := by
  rw [character]
  cases b
  · rfl
  · exact neg_sum ..

def twist : Plane → Bool
  | diff => true
  | x => false
  | y => false
  | sum => false

def Even (s : Plane → Bool) : Prop :=
  xor (s x) (s y) = xor (s sum) (s diff)

def Carries (p : Source) (reindex : Plane → Plane) (s : Plane → Bool) : Prop :=
  ∀ i, sign (s i) (weight (reindex i) p) = sign (twist i) (weight i p)

-- The four possible corrective sign choices flip a zero coordinate.
def mask (a b c d : Bool) : Plane → Bool
  | x => a
  | y => b
  | sum => c
  | diff => d

def correction (p : Source) : Plane → Bool :=
  let X := mask true false false true
  let Y := mask false true false true
  let S := mask false false true true
  let D := mask false false false false
  match p.1 with
  | zero => X
  | pos => match p.2 with | zero => Y | pos => D | neg => S
  | neg => match p.2 with | zero => Y | pos => S | neg => D

theorem local_even (p : Source) : Even (correction p) := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> rfl

theorem local_match (p : Source) : Carries p id (correction p) := by
  obtain ⟨a,b⟩ := p
  intro i
  cases a <;> cases b <;> cases i <;> rfl

-- The first nonzero digit recovers the sign on all four chosen lines.
def readSign (a b : Digit) : Bool :=
  match a with
  | zero => match b with | zero => false | pos => false | neg => true
  | pos => false
  | neg => true

def first : Source := (pos,zero)
def second : Source := (zero,pos)

theorem recover (b : Bool) (i : Plane) :
    readSign (sign b (weight i first)) (sign b (weight i second)) = b := by
  cases b <;> cases i <;> rfl

theorem forced_sign {s : Plane → Bool} {f : Plane → Plane}
    (a : Carries first f s) (b : Carries second f s) (i : Plane) :
    s i = twist i := by
  calc
    _ = readSign (sign (s i) (weight (f i) first))
          (sign (s i) (weight (f i) second)) := (recover ..).symm
    _ = readSign (sign (twist i) (weight i first))
          (sign (twist i) (weight i second)) := by rw [a i,b i]
    _ = _ := recover ..

theorem no_joint_match {s : Plane → Bool} {f : Plane → Plane}
    (h : Even s) (a : Carries first f s) (b : Carries second f s) : False := by
  have t := forced_sign a b
  unfold Even at h
  rw [t x,t y,t sum,t diff] at h
  exact Bool.noConfusion (show false = true from h)

theorem orientation_defect :
    (∀ p, ∃ s, Even s ∧ Carries p id s) ∧
    (∃ s, ∀ p, Carries p id s) ∧
    ¬ (∃ f s, Even s ∧ ∀ p, Carries p f s) := by
  refine ⟨fun p => ⟨correction p,local_even p,local_match p⟩,⟨twist,fun _ _ => rfl⟩,?_⟩
  rintro ⟨_,_,h,m⟩
  exact no_joint_match h (m first) (m second)

end Orientation
