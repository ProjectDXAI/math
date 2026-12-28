/-!
# Paper XXIII (Leaf 1 of 6): Rational-Square Identity, Dual Charts, and 2-Torsion Involution

Standalone zero-explicit-import Lean 4.37.1 module (`<= 250` active non-comment lines,
literal empty axiom footprint `[]`). Formalizes over any commutative unital ring `CRing R`:
  1. Non-degenerate concrete `CRing Bool` witness (`1 != 0`).
  2. Cleared 2-torsion translation `P + T_2 = (D/x, -D*y/x^2)` curve preservation.
  3. Dual-chart equivalence `(a*y + b*x)*(a*y - b*x) = a*x*(x - a)*(a*x - D)` for `g_Q`.
  4. 2-torsion involution norm `g_Q(P)*g_Q(P + T_2) = a`.
  5. Chord cross-factorization `(y - b)*(a*y + b*x) = (x - a)*(a*x*(x + a) + b*y)`.
  6. Cleared rational-square chord identity `((y-b)^2 - (x+a)*(x-a)^2)*(a*y+b*x)^2 = a*x*(x-a)^2*(a*x-D)^2`
     and conjugate chord norm `(a*x^2 + (a^2 + D)*x + a*D)^2 - 4*b^2*y^2 = (x - a)^2*(a*x - D)^2`.
  7. Tangent-doubling rational-square match at `P = Q`: `(3*a^2 + D)^2 - 8*a*b^2 = (a^2 - D)^2`
     and `a * (4*a*b^2) * (a^2 - D)^2 = (a^2 - D)^2 * (2*a*b)^2`.
-/

namespace PaperXXIII.RationalSquareAndInvolutions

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

instance boolCRing : CRing Bool :=
  { zero := false, one := true, add := Bool.xor, neg := fun x => x, mul := Bool.and,
    add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl,
    add_comm := fun a b => by cases a <;> cases b <;> rfl,
    zero_add := fun a => by cases a <;> rfl, add_neg := fun a => by cases a <;> rfl,
    mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl,
    mul_comm := fun a b => by cases a <;> cases b <;> rfl,
    one_mul := fun a => by cases a <;> rfl,
    left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl }

theorem boolCRing_nontrivial : (CRing.one : Bool) ≠ (CRing.zero : Bool) := fun h => Bool.noConfusion h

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

private def env5 {R : Type} [CRing R] (x y a b D : R) : Nat → R | 0 => x | 1 => y | 2 => a | 3 => b | _ => D

/-- Cleared 2-torsion translation `P + T_2 = (D/x, -D*y/x^2)` preserves `y^2 = x*(x^2 + D)`. -/
theorem two_torsion_translation_on_curve {R : Type} [CRing R] (x y D : R) (hy : sq y = mul x (add (sq x) D)) :
    mul x (sq (neg (mul D y))) = mul (sq x) (mul D (add (sq D) (mul D (sq x)))) := by
  have h1 : sq (neg (mul D y)) = mul (sq D) (sq y) := ring_eq_of_norm (env5 x y zero zero D) (.sq (.neg (.mul (.var 4) (.var 1)))) (.mul (.sq (.var 4)) (.sq (.var 1))) rfl
  rw [h1, hy]; exact ring_eq_of_norm (env5 x y zero zero D) (.mul (.var 0) (.mul (.sq (.var 4)) (.mul (.var 0) (.add (.sq (.var 0)) (.var 4))))) (.mul (.sq (.var 0)) (.mul (.var 4) (.add (.sq (.var 4)) (.mul (.var 4) (.sq (.var 0)))))) rfl

/-- Dual-chart identity `(a*y + b*x)*(a*y - b*x) = a*x*(x - a)*(a*x - D)` and
    cleared 2-torsion involution norm `(a*y + b*x)*(b*x - a*y) = a*x*(a - x)*(a*x - D)` for `g_Q`. -/
theorem dual_chart_and_two_torsion_norm {R : Type} [CRing R] (x y a b D : R)
    (hy : sq y = mul x (add (sq x) D)) (hb : sq b = mul a (add (sq a) D)) :
    mul (add (mul a y) (mul b x)) (sub (mul a y) (mul b x)) = mul (mul a x) (mul (sub x a) (sub (mul a x) D)) ∧
    mul (add (mul a y) (mul b x)) (sub (mul b x) (mul a y)) = mul (mul a x) (mul (sub a x) (sub (mul a x) D)) := by
  constructor
  · have h1 : mul (add (mul a y) (mul b x)) (sub (mul a y) (mul b x)) = sub (mul (sq a) (sq y)) (mul (sq b) (sq x)) := ring_eq_of_norm (env5 x y a b D) (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.sub (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))) (.sub (.mul (.sq (.var 2)) (.sq (.var 1))) (.mul (.sq (.var 3)) (.sq (.var 0)))) rfl
    rw [h1, hy, hb]; exact ring_eq_of_norm (env5 x y a b D) (.sub (.mul (.sq (.var 2)) (.mul (.var 0) (.add (.sq (.var 0)) (.var 4)))) (.mul (.mul (.var 2) (.add (.sq (.var 2)) (.var 4))) (.sq (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.mul (.sub (.var 0) (.var 2)) (.sub (.mul (.var 2) (.var 0)) (.var 4)))) rfl
  · have h1 : mul (add (mul a y) (mul b x)) (sub (mul b x) (mul a y)) = sub (mul (sq b) (sq x)) (mul (sq a) (sq y)) := ring_eq_of_norm (env5 x y a b D) (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) (.sub (.mul (.var 3) (.var 0)) (.mul (.var 2) (.var 1)))) (.sub (.mul (.sq (.var 3)) (.sq (.var 0))) (.mul (.sq (.var 2)) (.sq (.var 1)))) rfl
    rw [h1, hy, hb]; exact ring_eq_of_norm (env5 x y a b D) (.sub (.mul (.mul (.var 2) (.add (.sq (.var 2)) (.var 4))) (.sq (.var 0))) (.mul (.sq (.var 2)) (.mul (.var 0) (.add (.sq (.var 0)) (.var 4))))) (.mul (.mul (.var 2) (.var 0)) (.mul (.sub (.var 2) (.var 0)) (.sub (.mul (.var 2) (.var 0)) (.var 4)))) rfl

/-- Chord cross-factorization `(y - b)*(a*y + b*x) = (x - a)*(a*x*(x + a) + b*y)`. -/
theorem chord_cross_factorization {R : Type} [CRing R] (x y a b D : R)
    (hy : sq y = mul x (add (sq x) D)) (hb : sq b = mul a (add (sq a) D)) :
    mul (sub y b) (add (mul a y) (mul b x)) = mul (sub x a) (add (mul (mul a x) (add x a)) (mul b y)) := by
  have h1 : mul (sub y b) (add (mul a y) (mul b x)) = add (sub (mul a (sq y)) (mul (sq b) x)) (mul (sub x a) (mul b y)) := ring_eq_of_norm (env5 x y a b D) (.mul (.sub (.var 1) (.var 3)) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))) (.add (.sub (.mul (.var 2) (.sq (.var 1))) (.mul (.sq (.var 3)) (.var 0))) (.mul (.sub (.var 0) (.var 2)) (.mul (.var 3) (.var 1)))) rfl
  rw [h1, hy, hb]; exact ring_eq_of_norm (env5 x y a b D) (.add (.sub (.mul (.var 2) (.mul (.var 0) (.add (.sq (.var 0)) (.var 4)))) (.mul (.mul (.var 2) (.add (.sq (.var 2)) (.var 4))) (.var 0))) (.mul (.sub (.var 0) (.var 2)) (.mul (.var 3) (.var 1)))) (.mul (.sub (.var 0) (.var 2)) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.var 0) (.var 2))) (.mul (.var 3) (.var 1)))) rfl

/-- Cleared rational-square chord identity and conjugate chord norm on `E_D`:
    `(a*x^2 + (a^2 + D)*x + a*D)^2 - 4*b^2*y^2 = (x - a)^2*(a*x - D)^2` and
    `((y - b)^2 - (x + a)*(x - a)^2)*(a*y + b*x)^2 = a*x*(x - a)^2*(a*x - D)^2`. -/
theorem rational_square_chord_identity {R : Type} [CRing R] (x y a b D : R)
    (hy : sq y = mul x (add (sq x) D)) (hb : sq b = mul a (add (sq a) D)) :
    sub (sq (add (add (mul a (sq x)) (mul (add (sq a) D) x)) (mul a D))) (mul (ofNat 4) (mul (sq b) (sq y))) =
      mul (sq (sub x a)) (sq (sub (mul a x) D)) ∧
    mul (sub (sq (sub y b)) (mul (add x a) (sq (sub x a)))) (sq (add (mul a y) (mul b x))) =
      mul (mul a x) (mul (sq (sub x a)) (sq (sub (mul a x) D))) := by
  constructor
  · rw [hy, hb]
    exact ring_eq_of_norm (env5 x y a b D)
      (.sub (.sq (.add (.add (.mul (.var 2) (.sq (.var 0))) (.mul (.add (.sq (.var 2)) (.var 4)) (.var 0))) (.mul (.var 2) (.var 4))))
            (.mul (.cNat 4) (.mul (.mul (.var 2) (.add (.sq (.var 2)) (.var 4))) (.mul (.var 0) (.add (.sq (.var 0)) (.var 4))))))
      (.mul (.sq (.sub (.var 0) (.var 2))) (.sq (.sub (.mul (.var 2) (.var 0)) (.var 4)))) rfl
  · let L := add (mul a y) (mul b x); let M := mul (mul a x) (add x a)
    have hstep1 : mul (sub (sq (sub y b)) (mul (add x a) (sq (sub x a)))) (sq L) =
                  sub (sq (mul (sub y b) L)) (mul (sq (sub x a)) (mul (add x a) (sq L))) :=
      ring_eq_of_norm (env5 x y a b D)
        (.mul (.sub (.sq (.sub (.var 1) (.var 3))) (.mul (.add (.var 0) (.var 2)) (.sq (.sub (.var 0) (.var 2))))) (.sq (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))))
        (.sub (.sq (.mul (.sub (.var 1) (.var 3)) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))) (.mul (.sq (.sub (.var 0) (.var 2))) (.mul (.add (.var 0) (.var 2)) (.sq (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))))) rfl
    have hbr1 : sub (sq (add M (mul b y))) (mul (add x a) (sq L)) =
                sub (add (sq M) (mul (sq b) (sq y))) (mul (add x a) (add (mul (sq a) (sq y)) (mul (sq b) (sq x)))) :=
      ring_eq_of_norm (env5 x y a b D)
        (.sub (.sq (.add (.mul (.mul (.var 2) (.var 0)) (.add (.var 0) (.var 2))) (.mul (.var 3) (.var 1)))) (.mul (.add (.var 0) (.var 2)) (.sq (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))))
        (.sub (.add (.sq (.mul (.mul (.var 2) (.var 0)) (.add (.var 0) (.var 2)))) (.mul (.sq (.var 3)) (.sq (.var 1)))) (.mul (.add (.var 0) (.var 2)) (.add (.mul (.sq (.var 2)) (.sq (.var 1))) (.mul (.sq (.var 3)) (.sq (.var 0)))))) rfl
    have hbr2 : sub (add (sq M) (mul (mul a (add (sq a) D)) (mul x (add (sq x) D))))
                    (mul (add x a) (add (mul (sq a) (mul x (add (sq x) D))) (mul (mul a (add (sq a) D)) (sq x)))) =
                mul (mul a x) (sq (sub (mul a x) D)) :=
      ring_eq_of_norm (env5 x y a b D)
        (.sub (.add (.sq (.mul (.mul (.var 2) (.var 0)) (.add (.var 0) (.var 2)))) (.mul (.mul (.var 2) (.add (.sq (.var 2)) (.var 4))) (.mul (.var 0) (.add (.sq (.var 0)) (.var 4)))))
              (.mul (.add (.var 0) (.var 2)) (.add (.mul (.sq (.var 2)) (.mul (.var 0) (.add (.sq (.var 0)) (.var 4)))) (.mul (.mul (.var 2) (.add (.sq (.var 2)) (.var 4))) (.sq (.var 0))))))
        (.mul (.mul (.var 2) (.var 0)) (.sq (.sub (.mul (.var 2) (.var 0)) (.var 4)))) rfl
    have hbr : sub (sq (add M (mul b y))) (mul (add x a) (sq L)) = mul (mul a x) (sq (sub (mul a x) D)) := by rw [hbr1, hy, hb]; exact hbr2
    have hfac : sub (sq (mul (sub x a) (add M (mul b y)))) (mul (sq (sub x a)) (mul (add x a) (sq L))) =
                mul (sq (sub x a)) (sub (sq (add M (mul b y))) (mul (add x a) (sq L))) :=
      ring_eq_of_norm (env5 x (add M (mul b y)) a (mul (add x a) (sq L)) D)
        (.sub (.sq (.mul (.sub (.var 0) (.var 2)) (.var 1))) (.mul (.sq (.sub (.var 0) (.var 2))) (.var 3)))
        (.mul (.sq (.sub (.var 0) (.var 2))) (.sub (.sq (.var 1)) (.var 3))) rfl
    rw [hstep1, chord_cross_factorization x y a b D hy hb, hfac, hbr]
    exact ring_eq_of_norm (env5 (mul a x) (sq (sub x a)) (sq (sub (mul a x) D)) zero zero)
      (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 2))) rfl

/-- Tangent-doubling rational-square match at `P = Q`:
    `(3*a^2 + D)^2 - 8*a*b^2 = (a^2 - D)^2` and `a * (4*a*b^2) * (a^2 - D)^2 = (a^2 - D)^2 * (2*a*b)^2`. -/
theorem tangent_doubling_rational_square {R : Type} [CRing R] (a b D : R) (hb : sq b = mul a (add (sq a) D)) :
    sub (sq (add (mul (ofNat 3) (sq a)) D)) (mul (ofNat 8) (mul a (sq b))) = sq (sub (sq a) D) ∧
    mul a (mul (mul (ofNat 4) (mul a (sq b))) (sq (sub (sq a) D))) =
      mul (sq (sub (sq a) D)) (sq (mul (ofNat 2) (mul a b))) := by
  constructor
  · rw [hb]
    exact ring_eq_of_norm (env5 zero zero a b D)
      (.sub (.sq (.add (.mul (.cNat 3) (.sq (.var 2))) (.var 4))) (.mul (.cNat 8) (.mul (.var 2) (.mul (.var 2) (.add (.sq (.var 2)) (.var 4))))))
      (.sq (.sub (.sq (.var 2)) (.var 4))) rfl
  · exact ring_eq_of_norm (env5 zero zero a b D)
      (.mul (.var 2) (.mul (.mul (.cNat 4) (.mul (.var 2) (.sq (.var 3)))) (.sq (.sub (.sq (.var 2)) (.var 4)))))
      (.mul (.sq (.sub (.sq (.var 2)) (.var 4))) (.sq (.mul (.cNat 2) (.mul (.var 2) (.var 3))))) rfl

end PaperXXIII.RationalSquareAndInvolutions
