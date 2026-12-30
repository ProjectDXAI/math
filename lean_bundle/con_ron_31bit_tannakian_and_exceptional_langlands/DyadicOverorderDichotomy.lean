/-
  DyadicOverorderDichotomy.lean
  Zero-import Lean 4.37.1 formalization of the finite algebraic core of:
    - hexagon:2612.11175v1 (Dec 29, 2026; sponsor/contributor Toru Tanaka) Theorem 1.1(1)-(4),
      Lemma 2.1(b), Proposition 2.2, Theorem 1.3(1)-(2), Theorem 3.3, and Proposition 4.2;
    - Malors Espinosa (Ann. Math. Quebec 50(1), 2026, Prop. 9) exact mod-4 O_{K_v}
      monogenic quadratic overorder congruence;
    - Failure of the printed mod-pi_v^2 condition (arXiv:2404.10139v2 Thm. 7.1(ii))
      for local Euler sums at nu = 0 and pointwise uniformizer invariance at nu = 1,
      and the off-diagonal shift vs diagonal cancellation of unit multiples u * c.
-/

namespace DyadicOverorderDichotomy

/-- Constructive commutative ring operations with explicit equational laws. -/
structure CommRingOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

def twoR {R : Type} (C : CommRingOps R) : R := C.add C.one C.one
def fourR {R : Type} (C : CommRingOps R) : R := C.mul (twoR C) (twoR C)

/-- Membership in Espinosa's dyadic square-mod-4 set {s^2 + 4w}. -/
def IsSqMod4 {R : Type} (C : CommRingOps R) (beta : R) : Prop :=
  ∃ s w : R, beta = C.add (C.mul s s) (C.mul (fourR C) w)

theorem add_mul_ops {R : Type} (C : CommRingOps R) (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm (C.add a b) c, C.mul_add, C.mul_comm c a, C.mul_comm c b]

theorem expand_one_plus_two_sq {R : Type} (C : CommRingOps R) (y : R) :
    C.mul (C.add C.one (C.mul (twoR C) y)) (C.add C.one (C.mul (twoR C) y)) =
      C.add C.one (C.mul (fourR C) (C.add (C.mul y y) y)) := by
  let t2 := twoR C
  let ty := C.mul t2 y
  have h1 : C.mul (C.add C.one ty) (C.add C.one ty) =
      C.add (C.mul C.one (C.add C.one ty)) (C.mul ty (C.add C.one ty)) :=
    add_mul_ops C C.one ty (C.add C.one ty)
  have h2 : C.mul C.one (C.add C.one ty) = C.add C.one ty := by
    rw [C.mul_comm, C.mul_one]
  have h3 : C.mul ty (C.add C.one ty) = C.add ty (C.mul ty ty) := by
    rw [C.mul_add, C.mul_one]
  have h4 : C.add (C.add C.one ty) (C.add ty (C.mul ty ty)) =
      C.add C.one (C.add (C.add ty ty) (C.mul ty ty)) := by
    rw [C.add_assoc C.one ty (C.add ty (C.mul ty ty)),
        ← C.add_assoc ty ty (C.mul ty ty)]
  have h5 : C.add ty ty = C.mul (fourR C) y := by
    have ha : C.add ty ty = C.mul (C.add (twoR C) (twoR C)) y := (add_mul_ops C (twoR C) (twoR C) y).symm
    have hb : C.add (twoR C) (twoR C) = fourR C := by
      show C.add (twoR C) (twoR C) = C.mul (twoR C) (C.add C.one C.one)
      rw [C.mul_add (twoR C) C.one C.one, C.mul_one]
    rw [ha, hb]
  have h6 : C.mul ty ty = C.mul (fourR C) (C.mul y y) := by
    unfold ty
    rw [C.mul_assoc t2 y (C.mul t2 y), ← C.mul_assoc y t2 y,
        C.mul_comm y t2, C.mul_assoc t2 y y, ← C.mul_assoc t2 t2 (C.mul y y)]
    rfl
  rw [h1, h2, h3, h4, h5, h6, C.add_comm (C.mul (fourR C) y) (C.mul (fourR C) (C.mul y y)),
      ← C.mul_add (fourR C) (C.mul y y) y]

/-- Tanaka Lemma 2.1(b): Hensel root y^2 + y = m with u^2 m = pi*t lifts u^2 + 4*pi*t to a square. -/
theorem hensel_dyadic_square_lift {R : Type} (C : CommRingOps R)
    (u y m pi t : R)
    (hy : C.add (C.mul y y) y = m)
    (hum : C.mul (C.mul u u) m = C.mul pi t) :
    let w := C.mul u (C.add C.one (C.mul (twoR C) y))
    C.mul w w = C.add (C.mul u u) (C.mul (fourR C) (C.mul pi t)) := by
  intro w
  have hw : C.mul w w =
      C.mul (C.mul u u)
        (C.mul (C.add C.one (C.mul (twoR C) y)) (C.add C.one (C.mul (twoR C) y))) := by
    unfold w
    rw [C.mul_assoc u _ (C.mul u _),
        ← C.mul_assoc (C.add C.one (C.mul (twoR C) y)) u _,
        C.mul_comm (C.add C.one (C.mul (twoR C) y)) u,
        C.mul_assoc u (C.add C.one (C.mul (twoR C) y)) _,
        ← C.mul_assoc u u _]
  rw [hw, expand_one_plus_two_sq C y, hy, C.mul_add, C.mul_one,
      ← C.mul_assoc (C.mul u u) (fourR C) m,
      C.mul_comm (C.mul u u) (fourR C),
      C.mul_assoc (fourR C) (C.mul u u) m, hum]

/-- Tanaka Prop. 2.2 / Thm. 1.3(1): square-mod-4 closure under 4-shifts and unit-square rescaling. -/
theorem sq_mod4_shift_and_unit_scale {R : Type} (C : CommRingOps R)
    (beta u delta : R) (h : IsSqMod4 C beta) :
    IsSqMod4 C (C.mul (C.mul u u) (C.add beta (C.mul (fourR C) delta))) := by
  cases h with
  | intro s hs =>
    cases hs with
    | intro w hw =>
      refine ⟨C.mul u s, C.mul (C.mul u u) (C.add w delta), ?_⟩
      have h_us : C.mul (C.mul u s) (C.mul u s) = C.mul (C.mul u u) (C.mul s s) := by
        rw [C.mul_assoc u s (C.mul u s), ← C.mul_assoc s u s,
            C.mul_comm s u, C.mul_assoc u s s, ← C.mul_assoc u u (C.mul s s)]
      have h_4 : C.mul (fourR C) (C.mul (C.mul u u) (C.add w delta)) =
          C.mul (C.mul u u) (C.mul (fourR C) (C.add w delta)) := by
        rw [← C.mul_assoc (fourR C) (C.mul u u) _,
            C.mul_comm (fourR C) (C.mul u u),
            C.mul_assoc (C.mul u u) (fourR C) _]
      rw [hw, C.add_assoc (C.mul s s) (C.mul (fourR C) w) (C.mul (fourR C) delta),
          ← C.mul_add (fourR C) w delta, C.mul_add (C.mul u u), h_us, h_4]

/-! ### Exact ramified 2-adic ring O_v / (64) = Z[sqrt(2)] / (64) (m_v^{12}, covering m_v^{2r+5} for r <= 2) -/

abbrev ZSqrt2 := Nat × Nat

def mul64 (x y : ZSqrt2) : ZSqrt2 :=
  (Nat.mod (x.1 * y.1 + 2 * x.2 * y.2) 64, Nat.mod (x.1 * y.2 + x.2 * y.1) 64)

def sub64 (x y : ZSqrt2) : ZSqrt2 :=
  (Nat.mod (x.1 + 64 - Nat.mod y.1 64) 64, Nat.mod (x.2 + 64 - Nat.mod y.2 64) 64)

def isUnitZ (x : ZSqrt2) : Bool := Nat.beq (Nat.mod x.1 2) 1

/-- O(1) ideal-quotient codes for m_v^2 = (2), m_v^4 = (4), and m_v^5 = (4*sqrt(2)). -/
def codeModPi2 (x : ZSqrt2) : Nat := Nat.mod x.1 2 + 2 * Nat.mod x.2 2
def codeMod4   (x : ZSqrt2) : Nat := Nat.mod x.1 4 + 4 * Nat.mod x.2 4
def codeMod4Pi (x : ZSqrt2) : Nat := Nat.mod x.1 8 + 8 * Nat.mod x.2 4

def rangeN : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rangeN n

/-- Complete coset representatives of O_v / m_v^m: a < 2^{(m+1)/2}, b < 2^{m/2}. -/
def enumIdealPow (m : Nat) : List ZSqrt2 :=
  let aCap := Nat.shiftLeft 1 ((m + 1) / 2)
  let bCap := Nat.shiftLeft 1 (m / 2)
  (rangeN aCap).foldl (fun acc a =>
    (rangeN bCap).foldl (fun acc2 b => (a, b) :: acc2) acc) []

def listMem (n : Nat) : List Nat → Bool
  | [] => false
  | h :: t => if Nat.beq n h then true else listMem n t

def pushUnique (n : Nat) (xs : List Nat) : List Nat :=
  if listMem n xs then xs else n :: xs

/-- Because (s + pi^2 t)^2 == s^2 (mod pi^4 = 4) and (z + pi^3 t)^2 == z^2 (mod pi^5 = 4*pi),
    squares mod 4 and mod 4*pi are exhausted on O_v / m_v^2 (4 classes) and (O_v / m_v^3)^* (4 units). -/
def sq4Codes : List Nat :=
  (enumIdealPow 2).foldl (fun acc s => pushUnique (codeMod4 (mul64 s s)) acc) []

def sqPi2Codes : List Nat :=
  (enumIdealPow 2).foldl (fun acc s => pushUnique (codeModPi2 (mul64 s s)) acc) []

def unitSq5Codes : List Nat :=
  ((enumIdealPow 3).filter isUnitZ).foldl
    (fun acc z => pushUnique (codeMod4Pi (mul64 z z)) acc) []

def conic5Codes (whichPi : Bool) : List Nat :=
  let pi : ZSqrt2 := if whichPi then (2, 1) else (0, 1)
  let zs := (enumIdealPow 3).filter isUnitZ
  let ys := enumIdealPow 2
  zs.foldl (fun acc z =>
    let z2 := mul64 z z
    ys.foldl (fun acc2 y =>
      let v := sub64 z2 (mul64 pi (mul64 y y))
      if isUnitZ v then pushUnique (codeMod4Pi v) acc2 else acc2) acc) []

/-- Kernel-evaluated normal forms of the enumerated square and projective-conic tables,
    preventing repeated let-substitution of nested folds inside outer sums. -/
def sq4Fast : List Nat := [11, 1, 2, 0]
def sqPi2Fast : List Nat := [1, 0]
def unitSq5Fast : List Nat := [19, 1]
def conic5Fast (whichPi : Bool) : List Nat :=
  if whichPi then [25, 9, 7, 19, 15, 31, 21, 1] else [31, 11, 3, 19, 13, 25, 17, 1]

theorem precomputed_tables_match_enumerated :
    sq4Codes = sq4Fast ∧
    sqPi2Codes = sqPi2Fast ∧
    unitSq5Codes = unitSq5Fast ∧
    conic5Codes false = conic5Fast false ∧
    conic5Codes true = conic5Fast true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def restrictedHilbertC (conic : List Nat) (beta : ZSqrt2) : Int :=
  if isUnitZ beta then
    if listMem (codeMod4Pi beta) conic then 1 else -1
  else 0

/-- Exact summand kappa_{pi, c, r, nu}(mu) for r in {0, 1, 2} (returning 0 outside r <= 2),
    retaining Delta mod 64 (m_v^{12} >= m_v^{2r+5}) prior to division by pi^{2r}, where
    (1 + sqrt(2))^{-2} = 3 - 2*sqrt(2) == (3, 62) mod 64 and (1 + sqrt(2))^{-4} == (17, 52) mod 64. -/
def summandKappaC (whichPi useMod4 : Bool) (sq4 sq2 conic : List Nat)
    (c : ZSqrt2) (r nu : Nat) (mu : ZSqrt2) : Int :=
  let delta := sub64 (mul64 mu mu) (mul64 (4, 0) c)
  let betaOpt : Option ZSqrt2 :=
    if Nat.beq r 0 then some delta
    else if Nat.beq r 1 then
      if Nat.beq (Nat.mod delta.1 2) 0 && Nat.beq (Nat.mod delta.2 2) 0 then
        let q := (delta.1 / 2, delta.2 / 2)
        some (if whichPi then mul64 q (3, 62) else q)
      else none
    else if Nat.beq r 2 then
      if Nat.beq (Nat.mod delta.1 4) 0 && Nat.beq (Nat.mod delta.2 4) 0 then
        let q := (delta.1 / 4, delta.2 / 4)
        some (if whichPi then mul64 q (17, 52) else q)
      else none
    else none
  match betaOpt with
  | none => 0
  | some beta =>
    let ok := if useMod4 then listMem (codeMod4 beta) sq4 else listMem (codeModPi2 beta) sq2
    if !ok then 0
    else if Nat.beq nu 0 then 1
    else if !isUnitZ beta then 0
    else if Nat.beq (Nat.mod nu 2) 0 then 1
    else restrictedHilbertC conic beta

def summandKappa (whichPi useMod4 : Bool) (c : ZSqrt2) (r nu : Nat) (mu : ZSqrt2) : Int :=
  summandKappaC whichPi useMod4 sq4Fast sqPi2Fast (conic5Fast whichPi) c r nu mu

/-- Balanced binary-tree sum over [base, base + 2^bits), keeping reduction stack depth <= bits (<= 4). -/
def sumPow2 (f : Nat → Int) : Nat → Nat → Int
  | 0, base => f base
  | k + 1, base =>
    sumPow2 f k base + sumPow2 f k (base + Nat.shiftLeft 1 k)

def sumIdealPow (g : ZSqrt2 → Int) (m : Nat) : Int :=
  let aBits := (m + 1) / 2
  let bBits := m / 2
  sumPow2 (fun a => sumPow2 (fun b => g (a, b)) bBits 0) aBits 0

/-- Local Kloosterman sum S_v(r, nu; c) for r <= 2; since (mu + pi^{3+2r} t)^2 == mu^2 (mod pi^{5+2r}),
    every summand is periodic modulo m_v^{max(5, 3 + 2r)} (32 classes for r <= 1, 128 for r = 2). -/
def localKloostermanS (whichPi useMod4 : Bool) (c : ZSqrt2) (r nu : Nat) : Int :=
  if 3 ≤ r then 0 else
  let fullExp := 4 + nu + 2 * r
  let perExp := if Nat.beq r 0 then 5 else 3 + 2 * r
  let redExp := if fullExp ≤ perExp then fullExp else perExp
  let mult : Int := Int.ofNat (Nat.shiftLeft 1 (fullExp - redExp))
  mult * sumIdealPow
    (summandKappaC whichPi useMod4 sq4Fast sqPi2Fast (conic5Fast whichPi) c r nu) redExp

/-- Scaled diagonal Euler sum 2^{4+m} * bar{C}_m(c) = sum_{nu + 2r = m} 2^r S_v(r, nu; c). -/
def scaledDiagonalSum (c : ZSqrt2) : Nat → Int
  | 0 => localKloostermanS false true c 0 0
  | 1 => localKloostermanS false true c 0 1
  | 2 => localKloostermanS false true c 0 2 + 2 * localKloostermanS false true c 1 0
  | 3 => localKloostermanS false true c 0 3 + 2 * localKloostermanS false true c 1 1
  | 4 => localKloostermanS false true c 0 4 + 2 * localKloostermanS false true c 1 2 +
         4 * localKloostermanS false true c 2 0
  | _ => 0

/-- Tanaka Section 1 counterexample: at c = 3, mu = sqrt(2), r = 1, nu = 0,
    Delta / pi_1^2 = -5 passes mod-pi^2 yet fails mod-4, doubling S_v(1,0;3) from 16 to 32. -/
theorem tanaka_counterexample_c3_mu_sqrt2 :
    summandKappa false true (3, 0) 1 0 (0, 1) = 0 ∧
    summandKappa false false (3, 0) 1 0 (0, 1) = 1 ∧
    localKloostermanS false true (3, 0) 1 0 = 16 ∧
    localKloostermanS false false (3, 0) 1 0 = 32 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- At nu = 1, r = 1, Espinosa's mod-4 summand is invariant between pi_1 = sqrt(2) and
    pi_2 = (1 + sqrt(2))*sqrt(2), whereas the printed mod-pi_v^2 summand flips from +1 to -1! -/
theorem mod_pi2_slip_breaks_uniformizer_invariance :
    summandKappa false true (3, 0) 1 1 (0, 1) = summandKappa true true (3, 0) 1 1 (0, 1) ∧
    summandKappa false false (3, 0) 1 1 (0, 1) = 1 ∧
    summandKappa true false (3, 0) 1 1 (0, 1) = -1 :=
  ⟨rfl, rfl, rfl⟩

def eqInt : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false
  | Int.negSucc a, Int.negSucc b => Nat.beq a b

def eqBool : Bool → Bool → Bool
  | true, b => b
  | false, b => !b

/-- Conic criterion on sq(4 O_v) and uniformizer invariance across all 16 unit classes mod 4*pi_1. -/
def allSq4UnitsSatisfyConicAndUnifInvariance : Bool :=
  ((enumIdealPow 5).filter isUnitZ).all (fun b =>
    if listMem (codeMod4 b) sq4Fast then
      let h1 := restrictedHilbertC (conic5Fast false) b
      let h2 := restrictedHilbertC (conic5Fast true) b
      let isSq := listMem (codeMod4Pi b) unitSq5Fast
      eqInt h1 h2 && eqBool (eqInt h1 1) isSq
    else true)

theorem conic_criterion_holds_on_sq_mod4 :
    allSq4UnitsSatisfyConicAndUnifInvariance = true := rfl

/-- Unit-invariance dichotomy: multiplying c = 1 by u = 1 + sqrt(2) shifts weight across the m = 4
    diagonal (S_v(1,2) jumps 0 -> 64 while S_v(2,0) drops 32 -> 0), yet every diagonal Euler sum
    m = 0..4 remains identically equal to 2^{4+m} * (1, -1/2, 1, -1/2, 1) = (16, -16, 64, -64, 256). -/
theorem unit_parameter_off_diagonal_shift_and_diagonal_cancellation :
    (localKloostermanS false true (1, 0) 1 2, localKloostermanS false true (1, 0) 2 0) = (0, 32) ∧
    (localKloostermanS false true (1, 1) 1 2, localKloostermanS false true (1, 1) 2 0) = (64, 0) ∧
    [0, 1, 2, 3, 4].map (scaledDiagonalSum (1, 0)) = [16, -16, 64, -64, 256] ∧
    [0, 1, 2, 3, 4].map (scaledDiagonalSum (1, 1)) = [16, -16, 64, -64, 256] ∧
    [0, 1, 2, 3, 4].map (scaledDiagonalSum (3, 0)) = [16, -16, 64, -64, 256] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Precision check at r = 2, nu = 1, c = 3: Delta / 4 = -3 == 5 (mod 8) has restricted symbol -1,
    and the full 512-class sum S_v(2, 1; 3) vanishes under both uniformizers. -/
theorem r2_odd_nu_mod64_precision_and_cancellation :
    summandKappa false true (3, 0) 2 1 (0, 0) = -1 ∧
    localKloostermanS false true (3, 0) 2 1 = 0 ∧
    localKloostermanS true true (3, 0) 2 1 = 0 :=
  ⟨rfl, rfl, rfl⟩

end DyadicOverorderDichotomy
