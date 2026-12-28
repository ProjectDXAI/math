/-!
# Paper XXIII (Leaf 5 of 6): Exact Cyclotomic `Z[zeta_8]` Algebra and Zero-Pole BGS Bounds

Standalone zero-explicit-import Lean 4.37.1 module (`<= 250` active non-comment lines,
literal empty axiom footprint `[]`). Formalizes:
  1. Exact 8th-cyclotomic ring `Zeta8 R` (`z^4 = -1`) over any `CRing R`, commutativity of
     multiplication, and ring homomorphism of complex conjugation `z8Conj (u * v) = z8Conj u * z8Conj v`.
  2. Unit inverse `zeta_8 * (-zeta_8^3) = 1`, self-conjugacy of `sqrt(2) = zeta_8 - zeta_8^3`,
     and `(zeta_8 - zeta_8^3)^2 = 2`.
  3. Nonsquare octic phase-collapse theorem in `Zeta8 R` proving `chi_8(a)^{-1} * S_8` lands
     identically in `(zeta_8 - zeta_8^3) * R` across all four odd residue classes `e in {1, 3, 5, 7}`.
  4. Constructive `Nat` zero-pole-crossing BGS index bounds for `p = 8*k + 1` (`k >= 1`)
     and the Weil-bound mod-`p` uniqueness threshold `64*p < p^2` for all `p >= 65`.
-/

namespace PaperXXIII.CyclotomicEightAndBGSBounds

private theorem nat_sub_add : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | _, 0, _ => rfl | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (nat_sub_add a b (Nat.le_of_succ_le_succ h))
private theorem nat_eq_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_beq a b h)
private theorem nat_le_ble_false (a b : Nat) (hf : Nat.ble a b = false) : b ≤ a := by
  cases Nat.le_total b a with | inl h => exact h | inr hab => have ht := Nat.ble_eq_true_of_le hab; rw [hf] at ht; exact nomatch ht

class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing
def sub {R : Type} [CRing R] (a b : R) : R := add a (neg b)
def sq {R : Type} [CRing R] (a : R) : R := mul a a
def ofNat {R : Type} [CRing R] : Nat → R | 0 => zero | n + 1 => add (ofNat n) one

section Engine
variable {R : Type} [CRing R]
private theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
private theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
private theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
private theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h; rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
private theorem mul_zero (a : R) : mul a zero = zero := add_left_cancel (a := mul a zero) (by rw [← left_distrib, add_zero, add_zero])
private theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]
private theorem neg_zero : neg (zero : R) = zero := add_left_cancel (a := zero) (by rw [add_neg, zero_add])
private theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := add_left_cancel (a := mul a b) (by rw [← left_distrib, add_neg, mul_zero, add_neg])
private theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by rw [mul_comm, mul_neg, mul_comm]
private theorem neg_neg (a : R) : neg (neg a) = a := add_left_cancel (a := neg a) (by rw [add_neg, neg_add])
private theorem add_swap_mid (a b c d : R) : add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc a b (add c d), ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc a c _]
private theorem neg_add_rev (a b : R) : neg (add a b) = add (neg a) (neg b) :=
  add_left_cancel (a := add a b) (by rw [add_neg, add_swap_mid a b (neg a) (neg b), add_neg, add_neg, zero_add])
private theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = add (ofNat m) (ofNat n) := by
  induction n with
  | zero => change ofNat (R := R) m = add (ofNat m) zero; rw [add_zero]
  | succ k ih => change add (ofNat (R := R) (m + k)) one = add (ofNat m) (add (ofNat k) one); rw [ih, add_assoc]
private theorem ofNat_mul (m n : Nat) : ofNat (R := R) (m * n) = mul (ofNat m) (ofNat n) := by
  induction n with
  | zero => change zero = mul (ofNat (R := R) m) zero; rw [mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNat_add, ih]; change add (mul (ofNat m) (ofNat k)) (ofNat m) = mul (ofNat m) (add (ofNat k) one); rw [left_distrib, mul_one]

structure SInt where
  pos : Nat
  neg : Nat
def SInt.norm (c : SInt) : SInt := match Nat.ble c.neg c.pos with | true => ⟨c.pos - c.neg, 0⟩ | false => ⟨0, c.neg - c.pos⟩
def SInt.add (a b : SInt) : SInt := SInt.norm ⟨a.pos + b.pos, a.neg + b.neg⟩
def SInt.negate (a : SInt) : SInt := SInt.norm ⟨a.neg, a.pos⟩
def SInt.mul (a b : SInt) : SInt := SInt.norm ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩
def SInt.isZero (c : SInt) : Bool := Nat.beq c.pos c.neg
def SInt.eval (c : SInt) : R := sub (ofNat c.pos) (ofNat c.neg)
private theorem sint_eval_norm (c : SInt) : SInt.eval (R := R) (SInt.norm c) = SInt.eval c := by
  unfold SInt.norm; cases h : Nat.ble c.neg c.pos with
  | true =>
    unfold SInt.eval sub; change add (ofNat (c.pos - c.neg)) (neg zero) = add (ofNat c.pos) (neg (ofNat c.neg))
    have h1 : ofNat (R := R) c.pos = add (ofNat (c.pos - c.neg)) (ofNat c.neg) := by rw [← ofNat_add, nat_sub_add c.pos c.neg (Nat.le_of_ble_eq_true h)]
    rw [neg_zero, add_zero, h1, add_assoc, add_neg, add_zero]
  | false =>
    unfold SInt.eval sub; change add zero (neg (ofNat (c.neg - c.pos))) = add (ofNat c.pos) (neg (ofNat c.neg))
    have h1 : ofNat (R := R) c.neg = add (ofNat (c.neg - c.pos)) (ofNat c.pos) := by rw [← ofNat_add, nat_sub_add c.neg c.pos (nat_le_ble_false c.neg c.pos h)]
    rw [zero_add, h1, neg_add_rev, add_comm (ofNat c.pos), add_assoc, neg_add, add_zero]
private theorem sint_eval_add (a b : SInt) : SInt.eval (R := R) (SInt.add a b) = add (SInt.eval a) (SInt.eval b) := by
  unfold SInt.add; rw [sint_eval_norm]; unfold SInt.eval sub; rw [ofNat_add, ofNat_add, neg_add_rev, add_swap_mid]
private theorem sint_eval_neg (a : SInt) : SInt.eval (R := R) (SInt.negate a) = neg (SInt.eval a) := by
  unfold SInt.negate; rw [sint_eval_norm]; unfold SInt.eval sub; rw [neg_add_rev, neg_neg, add_comm]
private theorem sint_eval_mul (a b : SInt) : SInt.eval (R := R) (SInt.mul a b) = mul (SInt.eval a) (SInt.eval b) := by
  unfold SInt.mul; rw [sint_eval_norm]; unfold SInt.eval sub
  rw [ofNat_add, ofNat_add, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, neg_add_rev, left_distrib, right_distrib, right_distrib,
      mul_neg, neg_mul, neg_mul, mul_neg, neg_neg, add_swap_mid, add_comm (mul (ofNat a.neg) (ofNat b.neg)) (neg (mul (ofNat a.neg) (ofNat b.pos))), add_swap_mid]
private theorem sint_eval_isZero (c : SInt) (hz : SInt.isZero c = true) : SInt.eval (R := R) c = zero := by
  unfold SInt.eval sub; rw [nat_eq_beq c.pos c.neg hz]; exact add_neg (ofNat c.neg)

def monInsert (x : Nat) : List Nat → List Nat | [] => [x] | y :: ys => match Nat.ble x y with | true => x :: y :: ys | false => y :: monInsert x ys
def monMul : List Nat → List Nat → List Nat | [], ms => ms | x :: xs, ms => monInsert x (monMul xs ms)
def monEval (env : Nat → R) : List Nat → R | [] => one | x :: xs => mul (env x) (monEval env xs)
private theorem monEval_insert (env : Nat → R) (x : Nat) : ∀ ms, monEval env (monInsert x ms) = mul (env x) (monEval env ms)
  | [] => rfl
  | y :: ys => by unfold monInsert; cases Nat.ble x y with | true => rfl | false => change mul (env y) (monEval env (monInsert x ys)) = mul (env x) (mul (env y) (monEval env ys)); rw [monEval_insert env x ys, ← mul_assoc, mul_comm (env y) (env x), mul_assoc]
private theorem monEval_mul (env : Nat → R) : ∀ m1 m2, monEval env (monMul m1 m2) = mul (monEval env m1) (monEval env m2)
  | [], m2 => by change monEval env m2 = mul one (monEval env m2); rw [one_mul]
  | x :: xs, m2 => by unfold monMul; rw [monEval_insert, monEval_mul env xs m2]; exact (mul_assoc _ _ _).symm

def monCmp : List Nat → List Nat → Ordering
  | [], [] => Ordering.eq | [], _ :: _ => Ordering.lt | _ :: _, [] => Ordering.gt
  | x :: xs, y :: ys => match Nat.beq x y with | true => monCmp xs ys | false => match Nat.ble x y with | true => Ordering.lt | false => Ordering.gt
private theorem monCmp_eq : ∀ m1 m2, monCmp m1 m2 = Ordering.eq → m1 = m2
  | [], [], _ => rfl | [], _ :: _, h => nomatch h | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    unfold monCmp at h; cases hxy : Nat.beq x y with
    | true => rw [hxy] at h; rw [nat_eq_beq x y hxy, monCmp_eq xs ys h]
    | false => rw [hxy] at h; cases hble : Nat.ble x y <;> (rw [hble] at h; exact nomatch h)

abbrev Poly := List (List Nat × SInt)
def polyEval (env : Nat → R) : Poly → R | [] => zero | (m, c) :: rest => add (mul (SInt.eval c) (monEval env m)) (polyEval env rest)
def polyInsertTerm (m : List Nat) (c : SInt) : Poly → Poly
  | [] => match SInt.isZero c with | true => [] | false => [(m, c)]
  | (m2, c2) :: rest => match monCmp m m2 with
    | Ordering.lt => match SInt.isZero c with | true => (m2, c2) :: rest | false => (m, c) :: (m2, c2) :: rest
    | Ordering.eq => let cs := SInt.add c c2; match SInt.isZero cs with | true => rest | false => (m2, cs) :: rest
    | Ordering.gt => (m2, c2) :: polyInsertTerm m c rest
private theorem polyEval_insert (env : Nat → R) (m : List Nat) (c : SInt) :
    ∀ p, polyEval env (polyInsertTerm m c p) = add (mul (SInt.eval c) (monEval env m)) (polyEval env p)
  | [] => by unfold polyInsertTerm; cases hz : SInt.isZero c with | true => change (zero : R) = add (mul (SInt.eval c) (monEval env m)) zero; rw [sint_eval_isZero c hz, zero_mul, zero_add] | false => rfl
  | (m2, c2) :: rest => by
    unfold polyInsertTerm; cases hcmp : monCmp m m2 with
    | lt => cases hz : SInt.isZero c with | true => change polyEval env ((m2, c2) :: rest) = add (mul (SInt.eval c) (monEval env m)) (polyEval env ((m2, c2) :: rest)); rw [sint_eval_isZero c hz, zero_mul, zero_add] | false => rfl
    | eq => dsimp only; have hm := monCmp_eq m m2 hcmp; cases hz : SInt.isZero (SInt.add c c2) with
      | true => change polyEval env rest = add (mul (SInt.eval c) (monEval env m)) (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest)); rw [hm, ← add_assoc, ← right_distrib, ← sint_eval_add, sint_eval_isZero _ hz, zero_mul, zero_add]
      | false => change add (mul (SInt.eval (SInt.add c c2)) (monEval env m2)) (polyEval env rest) = add (mul (SInt.eval c) (monEval env m)) (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest)); rw [hm, sint_eval_add, right_distrib, add_assoc]
    | gt => change add (mul (SInt.eval c2) (monEval env m2)) (polyEval env (polyInsertTerm m c rest)) = add (mul (SInt.eval c) (monEval env m)) (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest)); rw [polyEval_insert env m c rest, ← add_assoc, add_comm (mul (SInt.eval c2) _), add_assoc]

def polyAdd : Poly → Poly → Poly | [], q => q | (m, c) :: p, q => polyInsertTerm m c (polyAdd p q)
private theorem polyEval_add (env : Nat → R) : ∀ p q, polyEval env (polyAdd p q) = add (polyEval env p) (polyEval env q)
  | [], q => by change polyEval env q = add zero (polyEval env q); rw [zero_add]
  | (m, c) :: p, q => by unfold polyAdd; rw [polyEval_insert, polyEval_add env p q]; exact (add_assoc _ _ _).symm
def polyNeg : Poly → Poly | [] => [] | (m, c) :: p => polyInsertTerm m (SInt.negate c) (polyNeg p)
private theorem polyEval_neg (env : Nat → R) : ∀ p, polyEval env (polyNeg p) = neg (polyEval env p)
  | [] => by change (zero : R) = neg zero; rw [neg_zero]
  | (m, c) :: p => by unfold polyNeg; rw [polyEval_insert, polyEval_neg env p, sint_eval_neg, neg_mul]; exact (neg_add_rev _ _).symm
def polyMulTerm (m1 : List Nat) (c1 : SInt) : Poly → Poly | [] => [] | (m2, c2) :: q => polyInsertTerm (monMul m1 m2) (SInt.mul c1 c2) (polyMulTerm m1 c1 q)
private theorem polyEval_mulTerm (env : Nat → R) (m1 : List Nat) (c1 : SInt) : ∀ q, polyEval env (polyMulTerm m1 c1 q) = mul (mul (SInt.eval c1) (monEval env m1)) (polyEval env q)
  | [] => by change (zero : R) = mul (mul (SInt.eval c1) (monEval env m1)) zero; rw [mul_zero]
  | (m2, c2) :: q => by
    unfold polyMulTerm; rw [polyEval_insert, polyEval_mulTerm env m1 c1 q, sint_eval_mul, monEval_mul]
    have ht : mul (mul (SInt.eval c1) (SInt.eval c2)) (mul (monEval env m1) (monEval env m2)) = mul (mul (SInt.eval c1) (monEval env m1)) (mul (SInt.eval c2) (monEval env m2)) := by
      rw [mul_assoc (SInt.eval c1), ← mul_assoc (SInt.eval c2) (monEval env m1), mul_comm (SInt.eval c2), mul_assoc (monEval env m1), ← mul_assoc]
    rw [ht, ← left_distrib]; rfl
def polyMul : Poly → Poly → Poly | [], _ => [] | (m, c) :: p, q => polyAdd (polyMulTerm m c q) (polyMul p q)
private theorem polyEval_mul (env : Nat → R) : ∀ p q, polyEval env (polyMul p q) = mul (polyEval env p) (polyEval env q)
  | [], q => by change (zero : R) = mul zero (polyEval env q); rw [zero_mul]
  | (m, c) :: p, q => by unfold polyMul; rw [polyEval_add, polyEval_mulTerm, polyEval_mul env p q]; exact (right_distrib _ _ _).symm

inductive RExpr where | var : Nat → RExpr | cNat : Nat → RExpr | add : RExpr → RExpr → RExpr | neg : RExpr → RExpr | sub : RExpr → RExpr → RExpr | mul : RExpr → RExpr → RExpr | sq : RExpr → RExpr
def RExpr.eval (env : Nat → R) : RExpr → R
  | .var i => env i | .cNat n => ofNat n | .add a b => CRing.add (a.eval env) (b.eval env) | .neg a => CRing.neg (a.eval env)
  | .sub a b => CRing.sub (a.eval env) (b.eval env) | .mul a b => CRing.mul (a.eval env) (b.eval env) | .sq a => CRing.sq (a.eval env)
def toPoly : RExpr → Poly
  | .var i => [([i], ⟨1, 0⟩)] | .cNat n => polyInsertTerm [] ⟨n, 0⟩ [] | .add a b => polyAdd (toPoly a) (toPoly b)
  | .neg a => polyNeg (toPoly a) | .sub a b => polyAdd (toPoly a) (polyNeg (toPoly b)) | .mul a b => polyMul (toPoly a) (toPoly b) | .sq a => let pa := toPoly a; polyMul pa pa
private theorem polyEval_toPoly (env : Nat → R) : ∀ e, polyEval env (toPoly e) = e.eval env
  | .var i => by change add (mul (add (add zero one) (neg zero)) (mul (env i) one)) zero = env i; rw [zero_add, neg_zero, add_zero, add_zero, mul_one, one_mul]
  | .cNat n => by unfold toPoly; rw [polyEval_insert]; change add (mul (add (ofNat n) (neg zero)) one) zero = ofNat n; rw [neg_zero, add_zero, mul_one, add_zero]
  | .add a b => by unfold toPoly RExpr.eval; rw [polyEval_add, polyEval_toPoly env a, polyEval_toPoly env b]
  | .neg a => by unfold toPoly RExpr.eval; rw [polyEval_neg, polyEval_toPoly env a]
  | .sub a b => by unfold toPoly RExpr.eval CRing.sub; rw [polyEval_add, polyEval_neg, polyEval_toPoly env a, polyEval_toPoly env b]
  | .mul a b => by unfold toPoly RExpr.eval; rw [polyEval_mul, polyEval_toPoly env a, polyEval_toPoly env b]
  | .sq a => by unfold toPoly RExpr.eval CRing.sq; dsimp only; rw [polyEval_mul, polyEval_toPoly env a]
theorem ring_eq_of_norm (env : Nat → R) (lhs rhs : RExpr) (h : toPoly lhs = toPoly rhs) : lhs.eval env = rhs.eval env := by
  rw [← polyEval_toPoly env lhs, ← polyEval_toPoly env rhs, h]
end Engine
end CRing

open CRing

/-- Elements `c0 + c1*zeta_8 + c2*zeta_8^2 + c3*zeta_8^3` of `R[zeta_8]/(zeta_8^4 + 1)`. -/
structure Zeta8 (R : Type) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R

private theorem z8_ext {R : Type} {u v : Zeta8 R} (h0 : u.c0 = v.c0) (h1 : u.c1 = v.c1) (h2 : u.c2 = v.c2) (h3 : u.c3 = v.c3) : u = v := by
  cases u; cases v; dsimp at *; rw [h0, h1, h2, h3]

def z8One {R : Type} [CRing R] : Zeta8 R := ⟨one, zero, zero, zero⟩
def z8Gen {R : Type} [CRing R] : Zeta8 R := ⟨zero, one, zero, zero⟩
def z8Sqrt2 {R : Type} [CRing R] : Zeta8 R := ⟨zero, one, zero, neg one⟩
def z8Neg {R : Type} [CRing R] (u : Zeta8 R) : Zeta8 R := ⟨neg u.c0, neg u.c1, neg u.c2, neg u.c3⟩
def z8Conj {R : Type} [CRing R] (u : Zeta8 R) : Zeta8 R := ⟨u.c0, neg u.c3, neg u.c2, neg u.c1⟩
def z8Scale {R : Type} [CRing R] (s : R) (u : Zeta8 R) : Zeta8 R := ⟨mul s u.c0, mul s u.c1, mul s u.c2, mul s u.c3⟩

def z8Mul {R : Type} [CRing R] (u v : Zeta8 R) : Zeta8 R :=
  ⟨sub (mul u.c0 v.c0) (add (mul u.c1 v.c3) (add (mul u.c2 v.c2) (mul u.c3 v.c1))),
   sub (add (mul u.c0 v.c1) (mul u.c1 v.c0)) (add (mul u.c2 v.c3) (mul u.c3 v.c2)),
   sub (add (mul u.c0 v.c2) (add (mul u.c1 v.c1) (mul u.c2 v.c0))) (mul u.c3 v.c3),
   add (add (mul u.c0 v.c3) (mul u.c1 v.c2)) (add (mul u.c2 v.c1) (mul u.c3 v.c0))⟩

private def env8 {R : Type} [CRing R] (u v : Zeta8 R) : Nat → R
  | 0 => u.c0 | 1 => u.c1 | 2 => u.c2 | 3 => u.c3 | 4 => v.c0 | 5 => v.c1 | 6 => v.c2 | _ => v.c3

private def z8MulE (a0 a1 a2 a3 b0 b1 b2 b3 : RExpr) : RExpr × RExpr × RExpr × RExpr :=
  (.sub (.mul a0 b0) (.add (.mul a1 b3) (.add (.mul a2 b2) (.mul a3 b1))),
   .sub (.add (.mul a0 b1) (.mul a1 b0)) (.add (.mul a2 b3) (.mul a3 b2)),
   .sub (.add (.mul a0 b2) (.add (.mul a1 b1) (.mul a2 b0))) (.mul a3 b3),
   .add (.add (.mul a0 b3) (.mul a1 b2)) (.add (.mul a2 b1) (.mul a3 b0)))

/-- Commutativity of `z8Mul` and complex-conjugation homomorphism `z8Conj (u * v) = z8Conj u * z8Conj v`. -/
theorem z8Mul_comm_and_conj_hom {R : Type} [CRing R] (u v : Zeta8 R) :
    z8Mul u v = z8Mul v u ∧ z8Conj (z8Mul u v) = z8Mul (z8Conj u) (z8Conj v) := by
  let uv := z8MulE (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
  let vu := z8MulE (.var 4) (.var 5) (.var 6) (.var 7) (.var 0) (.var 1) (.var 2) (.var 3)
  let cu_cv := z8MulE (.var 0) (.neg (.var 3)) (.neg (.var 2)) (.neg (.var 1)) (.var 4) (.neg (.var 7)) (.neg (.var 6)) (.neg (.var 5))
  constructor
  · exact z8_ext (ring_eq_of_norm (env8 u v) uv.1 vu.1 rfl) (ring_eq_of_norm (env8 u v) uv.2.1 vu.2.1 rfl) (ring_eq_of_norm (env8 u v) uv.2.2.1 vu.2.2.1 rfl) (ring_eq_of_norm (env8 u v) uv.2.2.2 vu.2.2.2 rfl)
  · exact z8_ext (ring_eq_of_norm (env8 u v) uv.1 cu_cv.1 rfl) (ring_eq_of_norm (env8 u v) (.neg uv.2.2.2) cu_cv.2.1 rfl) (ring_eq_of_norm (env8 u v) (.neg uv.2.2.1) cu_cv.2.2.1 rfl) (ring_eq_of_norm (env8 u v) (.neg uv.2.1) cu_cv.2.2.2 rfl)

/-- Conjugation involution, `zeta_8 * conj(zeta_8) = 1`, and `(zeta_8 - zeta_8^3)^2 = 2` in `Zeta8 R`. -/
theorem zeta8_inv_conj_and_sqrt2 {R : Type} [CRing R] (u : Zeta8 R) :
    z8Conj (z8Conj u) = u ∧ z8Conj (z8Sqrt2 (R := R)) = z8Sqrt2 ∧
    z8Mul (z8Gen (R := R)) (z8Conj z8Gen) = z8One ∧
    z8Mul (z8Sqrt2 (R := R)) z8Sqrt2 = ⟨ofNat 2, zero, zero, zero⟩ := by
  have ho : (one : R) = ofNat 1 := (zero_add one).symm; let e0 : Nat → R := fun _ => u.c0
  let gg := z8MulE (.cNat 0) (.cNat 1) (.cNat 0) (.cNat 0) (.cNat 0) (.neg (.cNat 0)) (.neg (.cNat 0)) (.neg (.cNat 1))
  let s2 := z8MulE (.cNat 0) (.cNat 1) (.cNat 0) (.neg (.cNat 1)) (.cNat 0) (.cNat 1) (.cNat 0) (.neg (.cNat 1))
  unfold z8Conj z8Sqrt2 z8Mul z8Gen z8One; rw [ho]; refine ⟨?_, ?_, ?_, ?_⟩
  · exact z8_ext rfl (ring_eq_of_norm (env8 u u) (.neg (.neg (.var 1))) (.var 1) rfl) (ring_eq_of_norm (env8 u u) (.neg (.neg (.var 2))) (.var 2) rfl) (ring_eq_of_norm (env8 u u) (.neg (.neg (.var 3))) (.var 3) rfl)
  · exact z8_ext rfl (ring_eq_of_norm e0 (.neg (.neg (.cNat 1))) (.cNat 1) rfl) (ring_eq_of_norm e0 (.neg (.cNat 0)) (.cNat 0) rfl) rfl
  · exact z8_ext (ring_eq_of_norm e0 gg.1 (.cNat 1) rfl) (ring_eq_of_norm e0 gg.2.1 (.cNat 0) rfl) (ring_eq_of_norm e0 gg.2.2.1 (.cNat 0) rfl) (ring_eq_of_norm e0 gg.2.2.2 (.cNat 0) rfl)
  · exact z8_ext (ring_eq_of_norm e0 s2.1 (.cNat 2) rfl) (ring_eq_of_norm e0 s2.2.1 (.cNat 0) rfl) (ring_eq_of_norm e0 s2.2.2.1 (.cNat 0) rfl) (ring_eq_of_norm e0 s2.2.2.2 (.cNat 0) rfl)

/-- Exact nonsquare octic phase-collapse theorem in `Zeta8 R`:
    across all four odd exponents `e in {1, 3, 5, 7}`, `zeta_8^{-e} * (X +- i*X) = +- X*(zeta_8 - zeta_8^3)`. -/
theorem octic_nonsquare_phase_collapse {R : Type} [CRing R] (X : R) :
    z8Mul (z8Conj z8Gen) ⟨X, zero, X, zero⟩ = z8Scale X z8Sqrt2 ∧
    z8Mul ⟨zero, zero, zero, one⟩ ⟨X, zero, X, zero⟩ = z8Neg (z8Scale X z8Sqrt2) ∧
    z8Mul z8Gen ⟨X, zero, neg X, zero⟩ = z8Scale X z8Sqrt2 ∧
    z8Mul ⟨zero, neg one, zero, zero⟩ ⟨X, zero, neg X, zero⟩ = z8Neg (z8Scale X z8Sqrt2) := by
  have ho : (one : R) = ofNat 1 := (zero_add one).symm; let ex : Nat → R := fun _ => X
  let m1 := z8MulE (.cNat 0) (.neg (.cNat 0)) (.neg (.cNat 0)) (.neg (.cNat 1)) (.var 0) (.cNat 0) (.var 0) (.cNat 0)
  let m3 := z8MulE (.cNat 0) (.cNat 0) (.cNat 0) (.cNat 1) (.var 0) (.cNat 0) (.var 0) (.cNat 0)
  let m5 := z8MulE (.cNat 0) (.cNat 1) (.cNat 0) (.cNat 0) (.var 0) (.cNat 0) (.neg (.var 0)) (.cNat 0)
  let m7 := z8MulE (.cNat 0) (.neg (.cNat 1)) (.cNat 0) (.cNat 0) (.var 0) (.cNat 0) (.neg (.var 0)) (.cNat 0)
  unfold z8Mul z8Conj z8Gen z8Scale z8Sqrt2 z8Neg; rw [ho]; refine ⟨?_, ?_, ?_, ?_⟩
  · exact z8_ext (ring_eq_of_norm ex m1.1 (.mul (.var 0) (.cNat 0)) rfl) (ring_eq_of_norm ex m1.2.1 (.mul (.var 0) (.cNat 1)) rfl) (ring_eq_of_norm ex m1.2.2.1 (.mul (.var 0) (.cNat 0)) rfl) (ring_eq_of_norm ex m1.2.2.2 (.mul (.var 0) (.neg (.cNat 1))) rfl)
  · exact z8_ext (ring_eq_of_norm ex m3.1 (.neg (.mul (.var 0) (.cNat 0))) rfl) (ring_eq_of_norm ex m3.2.1 (.neg (.mul (.var 0) (.cNat 1))) rfl) (ring_eq_of_norm ex m3.2.2.1 (.neg (.mul (.var 0) (.cNat 0))) rfl) (ring_eq_of_norm ex m3.2.2.2 (.neg (.mul (.var 0) (.neg (.cNat 1)))) rfl)
  · exact z8_ext (ring_eq_of_norm ex m5.1 (.mul (.var 0) (.cNat 0)) rfl) (ring_eq_of_norm ex m5.2.1 (.mul (.var 0) (.cNat 1)) rfl) (ring_eq_of_norm ex m5.2.2.1 (.mul (.var 0) (.cNat 0)) rfl) (ring_eq_of_norm ex m5.2.2.2 (.mul (.var 0) (.neg (.cNat 1))) rfl)
  · exact z8_ext (ring_eq_of_norm ex m7.1 (.neg (.mul (.var 0) (.cNat 0))) rfl) (ring_eq_of_norm ex m7.2.1 (.neg (.mul (.var 0) (.cNat 1))) rfl) (ring_eq_of_norm ex m7.2.2.1 (.neg (.mul (.var 0) (.cNat 0))) rfl) (ring_eq_of_norm ex m7.2.2.2 (.neg (.mul (.var 0) (.neg (.cNat 1)))) rfl)

private theorem nat_mul_add_k (a b k : Nat) : (a + b) * k = a * k + b * k := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm k a, Nat.mul_comm k b]

/-- Zero-pole-crossing BGS target indices `< p` and reversed-index equalities for `p = 8*k + 1` (`k >= 1`). -/
theorem octic_bgs_zero_pole_indices (k : Nat) (hk : 1 ≤ k) :
    let p := 8 * k + 1
    4 * k < p ∧ 2 * k < p ∧ 6 * k < p ∧
    2 * (p - 1) = 12 * k + 4 * k ∧ 2 * (p - 1) = 10 * k + 6 * k ∧ 2 * (p - 1) = 14 * k + 2 * k := by
  intro p; have _ := hk
  have hp1 : p - 1 = 8 * k := rfl
  have h2p : 2 * (p - 1) = (8 + 8) * k := by rw [hp1, nat_mul_add_k 8 8 k, Nat.succ_mul 1 (8 * k), Nat.one_mul]
  have hlt : ∀ a b : Nat, a + b = 8 → a * k < 8 * k + 1 := fun a b hab =>
    Nat.lt_succ_of_le (by rw [← hab, nat_mul_add_k a b k]; exact Nat.le_add_right (a * k) (b * k))
  exact ⟨hlt 4 4 rfl, hlt 2 6 rfl, hlt 6 2 rfl,
         by rw [h2p, ← nat_mul_add_k 12 4 k], by rw [h2p, ← nat_mul_add_k 10 6 k], by rw [h2p, ← nat_mul_add_k 14 2 k]⟩

/-- Constructive Weil-bound mod-`p` uniqueness threshold: `64 * p < p * p` for all `p >= 65`. -/
theorem octic_weil_uniqueness_threshold (p : Nat) (hp : 65 ≤ p) : 64 * p < p * p :=
  let h64 : 64 < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self 64) hp
  Nat.mul_lt_mul_of_pos_right h64 (Nat.lt_trans (Nat.zero_lt_succ 63) h64)

end PaperXXIII.CyclotomicEightAndBGSBounds
