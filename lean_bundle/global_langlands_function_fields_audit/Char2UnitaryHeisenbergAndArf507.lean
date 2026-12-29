/-
  Paper XXXIX (Leaf 10): Char2UnitaryHeisenbergAndArf507.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes `liuxiv:2612.0205v1` Sections 5 to 7 characteristic-2 arithmetic:
    1. Exact `F_4 = F_2[w]/(w^2 + w + 1)` field laws, Frobenius involution `x -> x^2`,
       `F_4/F_2` trace linearity, and norm multiplicativity onto `F_2^x`.
    2. Exhaustive verification across all `4,096` vector triples (`(F_4)^2`) of the
       characteristic-2 `F_4/F_2` unitary Heisenberg 2-cocycle `c(u, v) = Tr_{F_4/F_2}(w * <u, v>)`,
       its associativity, and symplectic non-degeneracy.
    3. Characteristic-2 quadratic Arf dichotomy (`q_0(x, y) = x y` with `3` zeros over `F_2`
       vs. `q_1(x, y) = x^2 + x y + y^2` with `1` zero over `F_2`), and isotropic splitting
       of `q_1` (`7` zeros, matching `q_0`) after quadratic base change to `F_4`.
-/

namespace PaperXXXIX.Char2UnitaryHeisenbergAndArf507

inductive F4 where | z0 | z1 | w | w2
open F4

def f4Code : F4 → Nat | z0 => 0 | z1 => 1 | w => 2 | w2 => 3
def f4Eq (a b : F4) : Bool := Nat.beq (f4Code a) (f4Code b)

def boolEq (a b : Bool) : Bool :=
  match a with
  | true => match b with | true => true | false => false
  | false => match b with | true => false | false => true

def bxor (a b : Bool) : Bool :=
  match a with
  | true => match b with | true => false | false => true
  | false => match b with | true => true | false => false

def b2n : Bool → Nat | true => 1 | false => 0

def f4Add (a b : F4) : F4 :=
  match a with
  | z0 => b
  | z1 => match b with | z0 => z1 | z1 => z0 | w => w2 | w2 => w
  | w  => match b with | z0 => w  | z1 => w2 | w => z0 | w2 => z1
  | w2 => match b with | z0 => w2 | z1 => w  | w => z1 | w2 => z0

def f4Mul (a b : F4) : F4 :=
  match a with
  | z0 => z0
  | z1 => b
  | w  => match b with | z0 => z0 | z1 => w  | w => w2 | w2 => z1
  | w2 => match b with | z0 => z0 | z1 => w2 | w => z1 | w2 => w

def f4Conj : F4 → F4 | z0 => z0 | z1 => z1 | w => w2 | w2 => w
def f4Tr : F4 → Bool | z0 => false | z1 => false | w => true | w2 => true
def f4Norm : F4 → Bool | z0 => false | z1 => true | w => true | w2 => true

def checkAllF4_1 (p : F4 → Bool) : Bool := p z0 && p z1 && p w && p w2
def checkAllF4_2 (p : F4 → F4 → Bool) : Bool :=
  checkAllF4_1 (fun x => checkAllF4_1 (fun y => p x y))
def checkAllF4_3 (p : F4 → F4 → F4 → Bool) : Bool :=
  checkAllF4_1 (fun x => checkAllF4_2 (fun y z => p x y z))

/-- Theorem 1 (`F_4 / F_2` Field Axioms, Characteristic-2 Nilpotence, Frobenius, Trace & Norm). -/
theorem f4_field_frobenius_trace_and_norm_laws :
    checkAllF4_1 (fun x => f4Eq (f4Add x x) z0 && f4Eq (f4Conj x) (f4Mul x x)) = true ∧
    checkAllF4_3 (fun x y z =>
      f4Eq (f4Add (f4Add x y) z) (f4Add x (f4Add y z)) &&
      f4Eq (f4Mul (f4Mul x y) z) (f4Mul x (f4Mul y z)) &&
      f4Eq (f4Mul x (f4Add y z)) (f4Add (f4Mul x y) (f4Mul x z))) = true ∧
    checkAllF4_2 (fun x y =>
      f4Eq (f4Add x y) (f4Add y x) &&
      f4Eq (f4Mul x y) (f4Mul y x) &&
      f4Eq (f4Conj (f4Add x y)) (f4Add (f4Conj x) (f4Conj y)) &&
      boolEq (f4Tr (f4Add x y)) (bxor (f4Tr x) (f4Tr y)) &&
      boolEq (f4Norm (f4Mul x y)) (f4Norm x && f4Norm y)) = true :=
  ⟨rfl, rfl, rfl⟩

abbrev Vec2F4 := F4 × F4

def vecAdd (u v : Vec2F4) : Vec2F4 := (f4Add u.1 v.1, f4Add u.2 v.2)

def hermPair (u v : Vec2F4) : F4 :=
  f4Add (f4Mul u.1 (f4Conj v.1)) (f4Mul u.2 (f4Conj v.2))

def heisCocycle (u v : Vec2F4) : Bool :=
  f4Tr (f4Mul w (hermPair u v))

def heisMul (g1 g2 : Vec2F4 × Bool) : Vec2F4 × Bool :=
  (vecAdd g1.1 g2.1, bxor (bxor g1.2 g2.2) (heisCocycle g1.1 g2.1))

def heisEq (g1 g2 : Vec2F4 × Bool) : Bool :=
  f4Eq g1.1.1 g2.1.1 && f4Eq g1.1.2 g2.1.2 && boolEq g1.2 g2.2

def allVec2 : List Vec2F4 :=
  [(z0,z0),(z0,z1),(z0,w),(z0,w2),(z1,z0),(z1,z1),(z1,w),(z1,w2),
   (w,z0),(w,z1),(w,w),(w,w2),(w2,z0),(w2,z1),(w2,w),(w2,w2)]

def allList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allList p xs

def anyList {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || anyList p xs

def check4096Cocycle : Bool :=
  allList (fun u =>
    allList (fun v =>
      allList (fun z =>
        boolEq
          (bxor (heisCocycle u v) (heisCocycle (vecAdd u v) z))
          (bxor (heisCocycle u (vecAdd v z)) (heisCocycle v z)) &&
        heisEq (heisMul (heisMul (u, false) (v, true)) (z, true))
               (heisMul (u, false) (heisMul (v, true) (z, true))))
      allVec2)
    allVec2)
  allVec2

def checkSymplecticNonDegenerate : Bool :=
  allList (fun u =>
    match f4Eq u.1 z0 && f4Eq u.2 z0 with
    | true => true
    | false => anyList (fun v => bxor (heisCocycle u v) (heisCocycle v u)) allVec2)
  allVec2

/-- Theorem 2 (`Sections 6 to 7` Exhaustive `4,096`-Triple `F_4/F_2` Unitary Heisenberg Verification). -/
theorem unitary_f4_f2_heisenberg_4096_cocycle_and_nondegeneracy :
    Nat.beq allVec2.length 16 = true ∧
    check4096Cocycle = true ∧
    checkSymplecticNonDegenerate = true :=
  ⟨rfl, rfl, rfl⟩

def qSplitF2 (x y : Bool) : Bool := x && y
def qArf1F2 (x y : Bool) : Bool := bxor (bxor x (x && y)) y

def allF2Pairs : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def countZeros {α : Type} (isZero : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => b2n (isZero x) + countZeros isZero xs

def qSplitF4 (p : Vec2F4) : F4 := f4Mul p.1 p.2
def qArf1F4 (p : Vec2F4) : F4 :=
  f4Add (f4Add (f4Mul p.1 p.1) (f4Mul p.1 p.2)) (f4Mul p.2 p.2)

def arfSplitIso (p : Vec2F4) : Vec2F4 :=
  (f4Add p.1 (f4Mul w p.2), f4Add p.1 (f4Mul w2 p.2))

/-- Theorem 3 (`Section 5` Characteristic-2 Arf Plane Dichotomy & Quadratic `F_4` Splitting). -/
theorem char2_arf_dichotomy_and_quadratic_splitting :
    Nat.beq (countZeros (fun p => Bool.not (qSplitF2 p.1 p.2)) allF2Pairs) 3 = true ∧
    Nat.beq (countZeros (fun p => Bool.not (qArf1F2 p.1 p.2)) allF2Pairs) 1 = true ∧
    Nat.beq (countZeros (fun p => f4Eq (qSplitF4 p) z0) allVec2) 7 = true ∧
    Nat.beq (countZeros (fun p => f4Eq (qArf1F4 p) z0) allVec2) 7 = true ∧
    allList (fun p => f4Eq (qSplitF4 (arfSplitIso p)) (qArf1F4 p)) allVec2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end PaperXXXIX.Char2UnitaryHeisenbergAndArf507
