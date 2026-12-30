/-
  ExceptionalSatakeConjugacy.lean
  Zero-import Lean 4.37.1 formalization of the finite algebraic core of:
    - F_4 short-root representation r_26 = 2 + 8_v + 8_s + 8_c, proving that long D_4
      reflections stabilize each Spin_8 octet individually while the short simple reflections
      s_3 and s_4 generate the full transitive S_3 triality group on {8_v, 8_s, 8_c}
      (realizing ^L(^3 D_4) = Spin_8 rtimes S_3 subset F_4 with r_26 = 24 (+) 2);
    - Pollack-Shah (AJM 2018, arXiv:1503.08197) Spin_7(8)|_{G_2} = 1 (+) r_7 branching
      and exact Satake semisimple conjugacy separation by r_7 on G_2;
    - The (Z/4Z)^2 -> SO_6(C) subset Spin_8/{+-1} -> F_4 pointwise-conjugate yet globally
      non-conjugate obstruction showing why individual GL_N traces cannot replace coherent
      multi-element tensor intertwiners.
-/

namespace ExceptionalSatakeConjugacy

/-! ### Part 1: F_4 short roots, r_26 = 24 + 2, and Spin_8 rtimes S_3 triality branching -/

abbrev Vec4 := Int × Int × Int × Int

def dot4 (u v : Vec4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

/-- Exact orthogonal reflection in doubled coordinates (alpha has squared norm 4 or 8). -/
def reflect4 (alpha v : Vec4) : Vec4 :=
  let k := (2 * dot4 v alpha) / dot4 alpha alpha
  (v.1 - k * alpha.1, v.2.1 - k * alpha.2.1,
   v.2.2.1 - k * alpha.2.2.1, v.2.2.2 - k * alpha.2.2.2)

/-- Bourbaki simple reflections of F_4: alpha_1, alpha_2 (long), alpha_3, alpha_4 (short). -/
def s1 : Vec4 → Vec4 := reflect4 (0, 2, -2, 0)
def s2 : Vec4 → Vec4 := reflect4 (0, 0, 2, -2)
def s3 : Vec4 → Vec4 := reflect4 (0, 0, 0, 2)
def s4 : Vec4 → Vec4 := reflect4 (1, -1, -1, -1)

/-- The three 8-element Spin_8 trialitarian octets partitioning the 24 short roots of F_4. -/
def octetV : List Vec4 :=
  [(2,0,0,0), (-2,0,0,0), (0,2,0,0), (0,-2,0,0),
   (0,0,2,0), (0,0,-2,0), (0,0,0,2), (0,0,0,-2)]

def octetS : List Vec4 :=
  [(1,1,1,1), (1,1,-1,-1), (1,-1,1,-1), (1,-1,-1,1),
   (-1,1,1,-1), (-1,1,-1,1), (-1,-1,1,1), (-1,-1,-1,-1)]

def octetC : List Vec4 :=
  [(1,1,1,-1), (1,1,-1,1), (1,-1,1,1), (-1,1,1,1),
   (-1,-1,-1,1), (-1,-1,1,-1), (-1,1,-1,-1), (1,-1,-1,-1)]

def r26Weights : List Vec4 := [(0,0,0,0), (0,0,0,0)] ++ octetV ++ octetS ++ octetC

def eqInt : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false
  | Int.negSucc a, Int.negSucc b => Nat.beq a b

def leInt : Int → Int → Bool
  | Int.negSucc a, Int.negSucc b => Nat.ble b a
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.ofNat a, Int.ofNat b => Nat.ble a b

def eqBool : Bool → Bool → Bool
  | true, b => b
  | false, b => !b

def eqVec4 (u v : Vec4) : Bool :=
  eqInt u.1 v.1 && eqInt u.2.1 v.2.1 && eqInt u.2.2.1 v.2.2.1 && eqInt u.2.2.2 v.2.2.2

def vecMem (v : Vec4) : List Vec4 → Bool
  | [] => false
  | h :: t => if eqVec4 v h then true else vecMem v t

def sameSet (A B : List Vec4) : Bool :=
  Nat.beq A.length B.length && A.all (fun x => vecMem x B) && B.all (fun y => vecMem y A)

/-- Long simple reflections s_1, s_2 (in W(D_4)) preserve each Spin_8 octet 8_v, 8_s, 8_c individually. -/
theorem d4_long_reflections_preserve_each_octet :
    r26Weights.length = 26 ∧
    sameSet (octetV.map s1) octetV = true ∧
    sameSet (octetS.map s1) octetS = true ∧
    sameSet (octetC.map s1) octetS = false ∧
    sameSet (octetC.map s1) octetC = true ∧
    sameSet (octetV.map s2) octetV = true ∧
    sameSet (octetS.map s2) octetS = true ∧
    sameSet (octetC.map s2) octetC = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Short simple reflections s_3 and s_4 induce the transpositions (8_s 8_c) and (8_v 8_s),
    so s_3 o s_4 induces the 3-cycle 8_v -> 8_c -> 8_s -> 8_v generating full S_3 triality! -/
theorem f4_short_reflections_generate_S3_triality :
    sameSet (octetV.map s3) octetV = true ∧
    sameSet (octetS.map s3) octetC = true ∧
    sameSet (octetC.map s3) octetS = true ∧
    sameSet (octetV.map s4) octetS = true ∧
    sameSet (octetS.map s4) octetV = true ∧
    sameSet (octetC.map s4) octetC = true ∧
    sameSet (octetV.map (fun v => s3 (s4 v))) octetC = true ∧
    sameSet (octetC.map (fun v => s3 (s4 v))) octetS = true ∧
    sameSet (octetS.map (fun v => s3 (s4 v))) octetV = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Part 2: Pollack-Shah Spin_7(8)|_{G_2} = 1 (+) r_7 and G_2 Satake conjugacy separation -/

/-- Insert an integer into a sorted list to obtain canonical multiset equality. -/
def insertSortedInt (x : Int) : List Int → List Int
  | [] => [x]
  | h :: t => if leInt x h then x :: h :: t else h :: insertSortedInt x t

def sortInts : List Int → List Int
  | [] => []
  | h :: t => insertSortedInt h (sortInts t)

def eqListInt : List Int → List Int → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => eqInt a b && eqListInt as bs

/-- On any G_2 torus point (a, b, -a-b), the 8 half-spin weights (+-a +- b +- c)/2 of Spin_7 = ^L PGSp_6
    restrict to [0, 0, a, -a, b, -b, -a-b, a+b] = 1 (+) r_7 (Pollack-Shah arXiv:1503.08197). -/
def spin7OnG2 (a b : Int) : List Int :=
  let c := -(a + b)
  sortInts [
    (a + b + c) / 2, (-a - b - c) / 2,
    (a + b - c) / 2, (a - b + c) / 2, (-a + b + c) / 2,
    (-a - b + c) / 2, (-a + b - c) / 2, (a - b - c) / 2
  ]

def onePlusR7 (a b : Int) : List Int :=
  let c := -(a + b)
  sortInts [0, 0, a, -a, b, -b, c, -c]

def rangeNat : Nat → List Nat
  | 0 => []
  | n + 1 => rangeNat n ++ [n]

def checkSpin7BranchingGrid : Bool :=
  let coords : List Int := [-3, -2, -1, 0, 1, 2, 3]
  coords.all (fun a => coords.all (fun b => eqListInt (spin7OnG2 a b) (onePlusR7 a b)))

theorem pollack_shah_spin7_to_G2_branching :
    checkSpin7BranchingGrid = true := rfl

/-- Exact G_2 Satake conjugacy separation on the full torsion torus (Z/6Z)^2 (including 2- and 3-torsion walls):
    two elements have identical 7-element r_7 eigenvalue multisets iff they lie in the same 12-element W(G_2)-orbit. -/
abbrev TorG2 := Nat × Nat × Nat

def r7SpecMod6 (t : TorG2) : List Int :=
  sortInts [0, Int.ofNat t.1, Int.ofNat ((6 - t.1) % 6),
            Int.ofNat t.2.1, Int.ofNat ((6 - t.2.1) % 6),
            Int.ofNat t.2.2, Int.ofNat ((6 - t.2.2) % 6)]

def weylOrbitG2Mod6 (t : TorG2) : List TorG2 :=
  let (a, b, c) := t
  let perms : List TorG2 := [(a,b,c), (a,c,b), (b,a,c), (b,c,a), (c,a,b), (c,b,a)]
  perms ++ perms.map (fun p => ((6 - p.1) % 6, (6 - p.2.1) % 6, (6 - p.2.2) % 6))

def eqTorG2 (x y : TorG2) : Bool :=
  Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1 && Nat.beq x.2.2 y.2.2

def torMem (x : TorG2) : List TorG2 → Bool
  | [] => false
  | h :: t => if eqTorG2 x h then true else torMem x t

def allTorG2Mod6 : List TorG2 :=
  (rangeNat 6).foldl (fun acc a =>
    (rangeNat 6).foldl (fun acc2 b => (a, b, (12 - a - b) % 6) :: acc2) acc) []

def g2SatakeInjectiveMod6 : Bool :=
  allTorG2Mod6.all (fun t1 =>
    allTorG2Mod6.all (fun t2 =>
      eqBool (eqListInt (r7SpecMod6 t1) (r7SpecMod6 t2)) (torMem t2 (weylOrbitG2Mod6 t1))))

theorem g2_r7_separates_all_mod6_satake_classes :
    g2SatakeInjectiveMod6 = true := rfl

/-! ### Part 3: Pointwise-conjugate yet simultaneously non-conjugate (Z/4Z)^2 -> SO_6(C) obstruction -/

/-- Six exponent slots modulo 4 on 3 hyperbolic planes: (u, u^{-1}, v, v^{-1}, u*v, (u*v)^{-1}). -/
abbrev Diag6 := Nat × Nat × Nat × Nat × Nat × Nat

def rho1 (a b : Nat) : Diag6 :=
  (a % 4, (4 - (a % 4)) % 4, b % 4, (4 - (b % 4)) % 4, (a + b) % 4, (8 - (a % 4) - (b % 4)) % 4)

/-- Conjugating rho1 by the det = -1 reflection swapping plane 1 slots 0 <-> 1 yields rho2. -/
def rho2 (a b : Nat) : Diag6 :=
  ((4 - (a % 4)) % 4, a % 4, b % 4, (4 - (b % 4)) % 4, (a + b) % 4, (8 - (a % 4) - (b % 4)) % 4)

def getSlot (d : Diag6) : Nat → Nat
  | 0 => d.1
  | 1 => d.2.1
  | 2 => d.2.2.1
  | 3 => d.2.2.2.1
  | 4 => d.2.2.2.2.1
  | _ + 5 => d.2.2.2.2.2

def eqDiag6 (x y : Diag6) : Bool :=
  Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1 && Nat.beq x.2.2.1 y.2.2.1 &&
  Nat.beq x.2.2.2.1 y.2.2.2.1 && Nat.beq x.2.2.2.2.1 y.2.2.2.2.1 && Nat.beq x.2.2.2.2.2 y.2.2.2.2.2

/-- A 6-index permutation in O_6(C); its orthogonal determinant is +1 iff inversion count is even. -/
def applyPerm6 (p : Diag6) (d : Diag6) : Diag6 :=
  (getSlot d p.1, getSlot d p.2.1, getSlot d p.2.2.1,
   getSlot d p.2.2.2.1, getSlot d p.2.2.2.2.1, getSlot d p.2.2.2.2.2)

def permToList (p : Diag6) : List Nat :=
  [p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2]

def countInvPairs : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => Nat.ble (y + 1) x)).length + countInvPairs xs

def isEvenPermList (p : List Nat) : Bool := Nat.beq (Nat.mod (countInvPairs p) 2) 0
def isEvenPerm6 (p : Diag6) : Bool := isEvenPermList (permToList p)

/-- Three explicit even permutations in SO_6 (det = +1): each swaps plane 1 AND one fixed plane (2 or 3). -/
def so6Swap12 : Diag6 := (1, 0, 3, 2, 4, 5)
def so6Swap13 : Diag6 := (1, 0, 2, 3, 5, 4)
def so6Id : Diag6 := (0, 1, 2, 3, 4, 5)

def allZ4Sq : List (Nat × Nat) :=
  (rangeNat 4).foldl (fun acc a => (rangeNat 4).foldl (fun acc2 b => (a, b) :: acc2) acc) []

/-- Every element g in (Z/4Z)^2 has an explicit det = +1 matrix h_g in SO_6 conjugating rho1(g) to rho2(g). -/
def pointwiseSO6Conjugate : Bool :=
  isEvenPerm6 so6Id && isEvenPerm6 so6Swap12 && isEvenPerm6 so6Swap13 &&
  allZ4Sq.all (fun (a, b) =>
    let d1 := rho1 a b
    let d2 := rho2 a b
    eqDiag6 (applyPerm6 so6Id d1) d2 || eqDiag6 (applyPerm6 so6Swap12 d1) d2 || eqDiag6 (applyPerm6 so6Swap13 d1) d2)

theorem so6_pointwise_conjugate_on_all_elements :
    pointwiseSO6Conjugate = true := rfl

/-- Character table of slot i (0 <= i < 6) across all 16 elements of (Z/4Z)^2. -/
def charTable1 (i : Nat) : List Nat := allZ4Sq.map (fun (a, b) => getSlot (rho1 a b) i)
def charTable2 (i : Nat) : List Nat := allZ4Sq.map (fun (a, b) => getSlot (rho2 a b) i)

def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.beq a b && eqListNat as bs

/-- For each slot i of rho2, find all slots j of rho1 with identical character on (Z/4Z)^2. -/
def matchingRho1Slots (i : Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5].filter (fun j => eqListNat (charTable1 j) (charTable2 i))

/-- All 6 characters on (Z/4Z)^2 are pairwise distinct, forcing the unique global coordinate
    intertwiner [1, 0, 2, 3, 4, 5] of determinant -1; hence NO global intertwiner lies in SO_6! -/
theorem so6_global_intertwiner_has_det_minus_one_and_none_in_SO6 :
    [0, 1, 2, 3, 4, 5].map matchingRho1Slots = [[1], [0], [2], [3], [4], [5]] ∧
    isEvenPermList [1, 0, 2, 3, 4, 5] = false :=
  ⟨rfl, rfl⟩

end ExceptionalSatakeConjugacy
