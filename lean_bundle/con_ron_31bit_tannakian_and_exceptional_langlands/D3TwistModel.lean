/-!
# D3TwistModel.lean  (zero imports, zero axioms, no numerals)

Exhaustive finite model of the SO_6 / O_6 situation on the torsion T[4] = (Z/4)³ of the maximal
torus T = SO_2³ ⊂ SO_6.  Conjugacy of torus elements/tuples under SO_6 is W(D_3)-conjugacy
(REPORT.md, Lemma 2.1); W(D_3) is the group of the 24 even signed permutations of the three
coordinates, listed explicitly below; the reflection c ∈ O_6 \ SO_6 acts as the odd flip of the first
coordinate.  List quantifiers are the hand-rolled `AnyP` (no `List.Mem`, no `noConfusion`).

* `twist_dichotomy_exhaustive` : for ALL 64 elements x ∈ (Z/4)³,
      (∃ w ∈ W(D_3), w x = c x)  ⟺  (2x₁ = 0 ∨ 2x₂ = 0 ∨ 2x₃ = 0),
   i.e. x is SO_6-conjugate to its O_6-twist iff x has an eigenvalue ±1  (both directions).
* `larsen_pair_pointwise`      : φ(a,b) = (a, b, a+b) and its twist are W(D_3)-conjugate at every
   one of the 16 elements of (Z/4)².
* `larsen_pair_not_global`     : no single w ∈ W(D_3) conjugates the generator pair (φ(1,0), φ(0,1))
   to the twisted pair.  Together: an element-conjugate, non-conjugate pair (Z/4)² → SO_6.
-/
namespace GCodes

inductive Z4 | z0 | z1 | z2 | z3

namespace Z4
def succ : Z4 → Z4
  | z0 => z1 | z1 => z2 | z2 => z3 | z3 => z0
def add : Z4 → Z4 → Z4
  | z0, b => b | z1, b => succ b | z2, b => succ (succ b) | z3, b => succ (succ (succ b))
def neg : Z4 → Z4
  | z0 => z0 | z1 => z3 | z2 => z2 | z3 => z1
def eqP : Z4 → Z4 → Prop
  | z0, z0 => True | z0, z1 => False | z0, z2 => False | z0, z3 => False
  | z1, z0 => False | z1, z1 => True | z1, z2 => False | z1, z3 => False
  | z2, z0 => False | z2, z1 => False | z2, z2 => True | z2, z3 => False
  | z3, z0 => False | z3, z1 => False | z3, z2 => False | z3, z3 => True
theorem eqP_refl : ∀ a : Z4, eqP a a := by intro a; cases a <;> exact True.intro
theorem eqP_of_eq {a b : Z4} (h : a = b) : eqP a b := Eq.subst (motive := fun x => eqP a x) h (eqP_refl a)
instance decEq : DecidableEq Z4 := fun a b =>
  match a, b with
  | z0, z0 => isTrue rfl | z1, z1 => isTrue rfl | z2, z2 => isTrue rfl | z3, z3 => isTrue rfl
  | z0, z1 => isFalse (fun h => eqP_of_eq h) | z0, z2 => isFalse (fun h => eqP_of_eq h)
  | z0, z3 => isFalse (fun h => eqP_of_eq h) | z1, z0 => isFalse (fun h => eqP_of_eq h)
  | z1, z2 => isFalse (fun h => eqP_of_eq h) | z1, z3 => isFalse (fun h => eqP_of_eq h)
  | z2, z0 => isFalse (fun h => eqP_of_eq h) | z2, z1 => isFalse (fun h => eqP_of_eq h)
  | z2, z3 => isFalse (fun h => eqP_of_eq h) | z3, z0 => isFalse (fun h => eqP_of_eq h)
  | z3, z1 => isFalse (fun h => eqP_of_eq h) | z3, z2 => isFalse (fun h => eqP_of_eq h)
def dbl (a : Z4) : Z4 := add a a
end Z4

/-- "Some element of the list satisfies P", by recursion (no membership predicate needed). -/
def AnyP {α : Type} (P : α → Prop) : List α → Prop
  | [] => False
  | x :: xs => P x ∨ AnyP P xs

instance decAnyP {α : Type} (P : α → Prop) [DecidablePred P] : (l : List α) → Decidable (AnyP P l)
  | [] => isFalse (fun h => h)
  | x :: xs =>
    match inferInstanceAs (Decidable (P x)), decAnyP P xs with
    | isTrue h, _ => isTrue (Or.inl h)
    | isFalse _, isTrue h => isTrue (Or.inr h)
    | isFalse h1, isFalse h2 => isFalse (fun h => match h with | Or.inl a => h1 a | Or.inr b => h2 b)

/-- Torus torsion points T[4] = (Z/4)³. -/
abbrev V := Z4 × Z4 × Z4

/-- The six coordinate permutations. -/
def perms : List (V → V) :=
  [ fun v => (v.1, v.2.1, v.2.2), fun v => (v.1, v.2.2, v.2.1), fun v => (v.2.1, v.1, v.2.2),
    fun v => (v.2.1, v.2.2, v.1), fun v => (v.2.2, v.1, v.2.1), fun v => (v.2.2, v.2.1, v.1) ]

/-- The four even sign patterns (identity and the three double flips). -/
def evenSigns : List (V → V) :=
  [ fun v => v, fun v => (Z4.neg v.1, Z4.neg v.2.1, v.2.2),
    fun v => (Z4.neg v.1, v.2.1, Z4.neg v.2.2), fun v => (v.1, Z4.neg v.2.1, Z4.neg v.2.2) ]

/-- W(D_3): the 24 even signed permutations  v ↦ ε(σ v). -/
def W : List (V → V) := perms.flatMap (fun σ => evenSigns.map (fun ε => fun v => ε (σ v)))

/-- The twist by the reflection c ∈ O_6 \ SO_6 (odd flip of the first coordinate). -/
def twist (v : V) : V := (Z4.neg v.1, v.2.1, v.2.2)

/-- x has an eigenvalue ±1 on C⁶ iff some coordinate satisfies 2x_j = 0. -/
abbrev HasPm1 (v : V) : Prop := Z4.dbl v.1 = Z4.z0 ∨ Z4.dbl v.2.1 = Z4.z0 ∨ Z4.dbl v.2.2 = Z4.z0

/-- "x is W(D_3)-conjugate to its twist". -/
abbrev TwistConj (v : V) : Prop := AnyP (fun w => w v = twist v) W

/-- Single-element dichotomy, both directions, all 64 torsion points. -/
theorem twist_dichotomy_exhaustive : ∀ v : V, TwistConj v ↔ HasPm1 v := by
  intro v
  match v with
  | (a, b, c) => cases a <;> cases b <;> cases c <;> decide

/-- The homomorphism φ : (Z/4)² → T[4], (a,b) ↦ (a, b, a+b), and its twist cφc. -/
def φ (a b : Z4) : V := (a, b, Z4.add a b)
def φc (a b : Z4) : V := twist (φ a b)

/-- Element-conjugacy of the pair (φ, cφc): each value is W(D_3)-conjugate to its twist. -/
theorem larsen_pair_pointwise : ∀ a b : Z4, AnyP (fun w => w (φ a b) = φc a b) W := by
  intro a b; cases a <;> cases b <;> decide

/-- Generators (1,0), (0,1) of (Z/4)² and their images. -/
def t1 : V := φ Z4.z1 Z4.z0
def t2 : V := φ Z4.z0 Z4.z1

/-- No element of W(D_3) conjugates the generator pair to the twisted generator pair:
by `globConj_iff_tuple` (WordReduction.lean) φ and cφc are not SO_6-conjugate. -/
theorem larsen_pair_not_global : ¬ AnyP (fun w => w t1 = twist t1 ∧ w t2 = twist t2) W := by decide

/-- The two statements together: an explicit element-conjugate, non-conjugate pair. -/
theorem larsen_pair : (∀ a b : Z4, AnyP (fun w => w (φ a b) = φc a b) W) ∧
    ¬ AnyP (fun w => w t1 = twist t1 ∧ w t2 = twist t2) W :=
  ⟨larsen_pair_pointwise, larsen_pair_not_global⟩

/-- Sanity: the odd twist is not realised by W(D_3) at a point with 2x_j ≠ 0 for all j. -/
theorem twist_not_in_W : ¬ TwistConj (Z4.z1, Z4.z1, Z4.z1) := by decide

/-- All values of φ have an eigenvalue ±1 (the covering property (Z/4)² = ⋃ ker χ_j²)... -/
theorem all_values_have_pm1 : ∀ a b : Z4, HasPm1 (φ a b) := by
  intro a b; cases a <;> cases b <;> decide

/-- ...while the generic torsion point does not, so the dichotomy is not vacuous. -/
theorem generic_point_no_pm1 : ¬ HasPm1 (Z4.z1, Z4.z1, Z4.z1) := by decide

end GCodes
