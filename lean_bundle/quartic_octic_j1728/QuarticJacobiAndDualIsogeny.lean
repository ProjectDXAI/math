/-!
# Paper XXIII (Leaf 3 of 6): Quartic Jacobi Symmetrization and Dual 2-Isogeny Decomposition

Standalone zero-explicit-import Lean 4.37.1 module (`<= 250` active non-comment lines,
literal empty axiom footprint `[]`). Formalizes over any commutative unital ring `CRing R`:
  1. Jacobi symmetrization `(s +- r)^2 = s*(t +- 2*r)` on `s^2 + r^2 = t*s`.
  2. Exact `F_4(s) = a*s^2*(a*t^2 - 4*b*t + 4*a^2)` collapse on `b^2 = a*(a^2 + D)`.
  3. Fiber square relations `r*s*F_4(s)*(s +- r)^2 = (r*s^2)^2 * G_+- (t)`.
  4. Linear Weierstrass coordinate change from `G_+- (t)` to `X_1*(X_1^2 -+ 2*u_+-*X_1 + 4*a*u_+-)`.
  5. Dual 2-isogeny parameter quadratic `u_+-^2 - 4*a*u_+- - 4*D = 0`, Vieta product `u_+*u_- = -4*D`,
     2-isogeny discriminant `(-2*u_+-)^2 - 16*a*u_+- = 16*D`, and nondegeneracy `u_+-^2 - 4*D = 4*a*u_+-`.
  6. Quartic minus-sign twist equivalence `(Z, W) -> (-Z, iota*W)` (`iota^2 = -1`) for `p == 1 mod 4`.
-/

namespace PaperXXIII.QuarticJacobiAndDualIsogeny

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

private def env5 {R : Type} [CRing R] (v0 v1 v2 v3 v4 : R) : Nat → R | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | _ => v4

/-- Jacobi symmetrization `(s +- r)^2 = s*(t +- 2*r)` on `s^2 + r^2 = t*s`. -/
theorem jacobi_symmetrization_squares {R : Type} [CRing R] (r s t : R) (ht : add (sq s) (sq r) = mul t s) :
    sq (add s r) = mul s (add t (mul (ofNat 2) r)) ∧ sq (sub s r) = mul s (sub t (mul (ofNat 2) r)) := by
  have h1 : sq (add s r) = add (add (sq s) (sq r)) (mul (ofNat 2) (mul s r)) :=
    ring_eq_of_norm (env5 r s t zero zero) (.sq (.add (.var 1) (.var 0))) (.add (.add (.sq (.var 1)) (.sq (.var 0))) (.mul (.cNat 2) (.mul (.var 1) (.var 0)))) rfl
  have h2 : sq (sub s r) = sub (add (sq s) (sq r)) (mul (ofNat 2) (mul s r)) :=
    ring_eq_of_norm (env5 r s t zero zero) (.sq (.sub (.var 1) (.var 0))) (.sub (.add (.sq (.var 1)) (.sq (.var 0))) (.mul (.cNat 2) (.mul (.var 1) (.var 0)))) rfl
  constructor
  · rw [h1, ht]; exact ring_eq_of_norm (env5 r s t zero zero) (.add (.mul (.var 2) (.var 1)) (.mul (.cNat 2) (.mul (.var 1) (.var 0)))) (.mul (.var 1) (.add (.var 2) (.mul (.cNat 2) (.var 0)))) rfl
  · rw [h2, ht]; exact ring_eq_of_norm (env5 r s t zero zero) (.sub (.mul (.var 2) (.var 1)) (.mul (.cNat 2) (.mul (.var 1) (.var 0)))) (.mul (.var 1) (.sub (.var 2) (.mul (.cNat 2) (.var 0)))) rfl

/-- Exact Jacobi `F_4(s)` collapse and quartic fiber square identities on `s^2 + r^2 = t*s`. -/
theorem quartic_jacobi_fiber_identities {R : Type} [CRing R] (r b D s t : R)
    (hb : sq b = mul (sq r) (add (sq (sq r)) D)) (ht : add (sq s) (sq r) = mul t s) :
    let a := sq r
    let F4 := sub (sq (add (sub (mul a (sq s)) (mul (ofNat 2) (mul b s))) (sq a))) (mul (ofNat 4) (mul (mul a D) (sq s)))
    let Qt := add (sub (mul a (sq t)) (mul (ofNat 4) (mul b t))) (mul (ofNat 4) (sq a))
    F4 = mul (mul a (sq s)) Qt ∧
    mul (mul r (mul s F4)) (sq (add s r)) = mul (sq (mul r (sq s))) (mul r (mul (add t (mul (ofNat 2) r)) Qt)) ∧
    mul (mul r (mul s F4)) (sq (sub s r)) = mul (sq (mul r (sq s))) (mul r (mul (sub t (mul (ofNat 2) r)) Qt)) := by
  intro a F4 Qt
  have hlin : add (sub (mul a (sq s)) (mul (ofNat 2) (mul b s))) (sq a) = mul s (sub (mul a t) (mul (ofNat 2) b)) := by
    have hl : add (sub (mul a (sq s)) (mul (ofNat 2) (mul b s))) (sq a) = sub (mul a (add (sq s) (sq r))) (mul (ofNat 2) (mul b s)) :=
      ring_eq_of_norm (env5 r b D s t) (.add (.sub (.mul (.sq (.var 0)) (.sq (.var 3))) (.mul (.cNat 2) (.mul (.var 1) (.var 3)))) (.sq (.sq (.var 0)))) (.sub (.mul (.sq (.var 0)) (.add (.sq (.var 3)) (.sq (.var 0)))) (.mul (.cNat 2) (.mul (.var 1) (.var 3)))) rfl
    rw [hl, ht]; exact ring_eq_of_norm (env5 r b D s t) (.sub (.mul (.sq (.var 0)) (.mul (.var 4) (.var 3))) (.mul (.cNat 2) (.mul (.var 1) (.var 3)))) (.mul (.var 3) (.sub (.mul (.sq (.var 0)) (.var 4)) (.mul (.cNat 2) (.var 1)))) rfl
  have hF4 : F4 = mul (mul a (sq s)) Qt := by
    unfold F4; rw [hlin]
    have hq1 : sub (sq (mul s (sub (mul a t) (mul (ofNat 2) b)))) (mul (ofNat 4) (mul (mul a D) (sq s))) =
               mul (sq s) (add (sub (mul (sq a) (sq t)) (mul (ofNat 4) (mul a (mul b t)))) (sub (mul (ofNat 4) (sq b)) (mul (ofNat 4) (mul a D)))) :=
      ring_eq_of_norm (env5 r b D s t)
        (.sub (.sq (.mul (.var 3) (.sub (.mul (.sq (.var 0)) (.var 4)) (.mul (.cNat 2) (.var 1))))) (.mul (.cNat 4) (.mul (.mul (.sq (.var 0)) (.var 2)) (.sq (.var 3)))))
        (.mul (.sq (.var 3)) (.add (.sub (.mul (.sq (.sq (.var 0))) (.sq (.var 4))) (.mul (.cNat 4) (.mul (.sq (.var 0)) (.mul (.var 1) (.var 4))))) (.sub (.mul (.cNat 4) (.sq (.var 1))) (.mul (.cNat 4) (.mul (.sq (.var 0)) (.var 2)))))) rfl
    rw [hq1, hb]
    exact ring_eq_of_norm (env5 r b D s t)
      (.mul (.sq (.var 3)) (.add (.sub (.mul (.sq (.sq (.var 0))) (.sq (.var 4))) (.mul (.cNat 4) (.mul (.sq (.var 0)) (.mul (.var 1) (.var 4))))) (.sub (.mul (.cNat 4) (.mul (.sq (.var 0)) (.add (.sq (.sq (.var 0))) (.var 2)))) (.mul (.cNat 4) (.mul (.sq (.var 0)) (.var 2))))))
      (.mul (.mul (.sq (.var 0)) (.sq (.var 3))) (.add (.sub (.mul (.sq (.var 0)) (.sq (.var 4))) (.mul (.cNat 4) (.mul (.var 1) (.var 4)))) (.mul (.cNat 4) (.sq (.sq (.var 0)))))) rfl
  have hjs := jacobi_symmetrization_squares r s t ht
  refine ⟨hF4, ?_, ?_⟩
  · rw [hF4, hjs.1]
    exact ring_eq_of_norm (env5 r Qt zero s t)
      (.mul (.mul (.var 0) (.mul (.var 3) (.mul (.mul (.sq (.var 0)) (.sq (.var 3))) (.var 1)))) (.mul (.var 3) (.add (.var 4) (.mul (.cNat 2) (.var 0)))))
      (.mul (.sq (.mul (.var 0) (.sq (.var 3)))) (.mul (.var 0) (.mul (.add (.var 4) (.mul (.cNat 2) (.var 0))) (.var 1)))) rfl
  · rw [hF4, hjs.2]
    exact ring_eq_of_norm (env5 r Qt zero s t)
      (.mul (.mul (.var 0) (.mul (.var 3) (.mul (.mul (.sq (.var 0)) (.sq (.var 3))) (.var 1)))) (.mul (.var 3) (.sub (.var 4) (.mul (.cNat 2) (.var 0)))))
      (.mul (.sq (.mul (.var 0) (.sq (.var 3)))) (.mul (.var 0) (.mul (.sub (.var 4) (.mul (.cNat 2) (.var 0))) (.var 1)))) rfl

private def qEup : RExpr := .mul (.cNat 2) (.add (.var 0) (.var 1))
private def qEum : RExpr := .mul (.cNat 2) (.sub (.var 0) (.var 1))
private def qEX1 : RExpr := .add (.var 2) (.mul (.cNat 2) (.var 0))
private def qEX2 : RExpr := .sub (.var 2) (.mul (.cNat 2) (.var 0))
private def qEQ1 : RExpr := .add (.sub (.sq (.var 2)) (.mul (.cNat 4) (.mul (.var 1) (.var 2)))) (.mul (.cNat 4) (.sq (.var 0)))
private def qED  : RExpr := .sub (.sq (.var 1)) (.sq (.var 0))

/-- Linear Weierstrass coordinate change from `G_+-` to `C_+- : Y^2 = X_1*(X_1^2 -+ 2*u_+-*X_1 + 4*a*u_+-)`. -/
theorem quartic_cubic_weierstrass_models {R : Type} [CRing R] (r beta t1 : R) :
    let a := sq r; let up := mul (ofNat 2) (add a beta); let um := mul (ofNat 2) (sub a beta)
    let X1 := add t1 (mul (ofNat 2) a); let X2 := sub t1 (mul (ofNat 2) a)
    let Q1 := add (sub (sq t1) (mul (ofNat 4) (mul beta t1))) (mul (ofNat 4) (sq a))
    mul X1 (add (sub (sq X1) (mul (mul (ofNat 2) up) X1)) (mul (ofNat 4) (mul a up))) = mul X1 Q1 ∧
    mul X2 (add (add (sq X2) (mul (mul (ofNat 2) um) X2)) (mul (ofNat 4) (mul a um))) = mul X2 Q1 := by
  intro a up um X1 X2 Q1
  exact ⟨ring_eq_of_norm (env5 a beta t1 zero zero) (.mul qEX1 (.add (.sub (.sq qEX1) (.mul (.mul (.cNat 2) qEup) qEX1)) (.mul (.cNat 4) (.mul (.var 0) qEup)))) (.mul qEX1 qEQ1) rfl,
         ring_eq_of_norm (env5 a beta t1 zero zero) (.mul qEX2 (.add (.add (.sq qEX2) (.mul (.mul (.cNat 2) qEum) qEX2)) (.mul (.cNat 4) (.mul (.var 0) qEum)))) (.mul qEX2 qEQ1) rfl⟩

/-- Dual 2-isogeny parameter quadratic, Vieta product, discriminant match, and nondegeneracy. -/
theorem dual_two_isogeny_parameters_and_nondegeneracy {R : Type} [CRing R] (r beta : R) :
    let a := sq r; let D := sub (sq beta) (sq a)
    let up := mul (ofNat 2) (add a beta); let um := mul (ofNat 2) (sub a beta)
    sub (sub (sq up) (mul (ofNat 4) (mul a up))) (mul (ofNat 4) D) = zero ∧
    sub (sub (sq um) (mul (ofNat 4) (mul a um))) (mul (ofNat 4) D) = zero ∧
    add up um = mul (ofNat 4) a ∧ mul up um = neg (mul (ofNat 4) D) ∧
    sub (sq (neg (mul (ofNat 2) up))) (mul (ofNat 16) (mul a up)) = mul (ofNat 16) D ∧
    sub (sq up) (mul (ofNat 4) D) = mul (ofNat 4) (mul a up) ∧
    sub (sq um) (mul (ofNat 4) D) = mul (ofNat 4) (mul a um) := by
  intro a D up um
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ring_eq_of_norm (env5 a beta zero zero zero) (.sub (.sub (.sq qEup) (.mul (.cNat 4) (.mul (.var 0) qEup))) (.mul (.cNat 4) qED)) (.cNat 0) rfl
  · exact ring_eq_of_norm (env5 a beta zero zero zero) (.sub (.sub (.sq qEum) (.mul (.cNat 4) (.mul (.var 0) qEum))) (.mul (.cNat 4) qED)) (.cNat 0) rfl
  · exact ring_eq_of_norm (env5 a beta zero zero zero) (.add qEup qEum) (.mul (.cNat 4) (.var 0)) rfl
  · exact ring_eq_of_norm (env5 a beta zero zero zero) (.mul qEup qEum) (.neg (.mul (.cNat 4) qED)) rfl
  · exact ring_eq_of_norm (env5 a beta zero zero zero) (.sub (.sq (.neg (.mul (.cNat 2) qEup))) (.mul (.cNat 16) (.mul (.var 0) qEup))) (.mul (.cNat 16) qED) rfl
  · exact ring_eq_of_norm (env5 a beta zero zero zero) (.sub (.sq qEup) (.mul (.cNat 4) qED)) (.mul (.cNat 4) (.mul (.var 0) qEup)) rfl
  · exact ring_eq_of_norm (env5 a beta zero zero zero) (.sub (.sq qEum) (.mul (.cNat 4) qED)) (.mul (.cNat 4) (.mul (.var 0) qEum)) rfl

/-- Minus-sign twist isomorphism `(Z, W) -> (-Z, iota*W)` (`iota^2 = -1`) from `W^2 = Z^3 - u_-*Z^2 + D*Z` to `E_-`. -/
theorem quartic_minus_sign_twist_isomorphism {R : Type} [CRing R] (Z W um D iota : R) (hi : sq iota = neg one) :
    let Z' := neg Z; let W' := mul iota W
    sub (sq W') (add (sub (mul Z' (sq Z')) (mul um (sq Z'))) (mul D Z')) =
      neg (sub (sq W) (add (add (mul Z (sq Z)) (mul um (sq Z))) (mul D Z))) := by
  dsimp only; have ho : (one : R) = ofNat 1 := (zero_add one).symm
  have hW : sq (mul iota W) = mul (sq iota) (sq W) := ring_eq_of_norm (env5 Z W um D iota) (.sq (.mul (.var 4) (.var 1))) (.mul (.sq (.var 4)) (.sq (.var 1))) rfl
  rw [hW, hi, ho]
  exact ring_eq_of_norm (env5 Z W um D zero)
    (.sub (.mul (.neg (.cNat 1)) (.sq (.var 1))) (.add (.sub (.mul (.neg (.var 0)) (.sq (.neg (.var 0)))) (.mul (.var 2) (.sq (.neg (.var 0))))) (.mul (.var 3) (.neg (.var 0)))))
    (.neg (.sub (.sq (.var 1)) (.add (.add (.mul (.var 0) (.sq (.var 0))) (.mul (.var 2) (.sq (.var 0)))) (.mul (.var 3) (.var 0))))) rfl

end PaperXXIII.QuarticJacobiAndDualIsogeny
