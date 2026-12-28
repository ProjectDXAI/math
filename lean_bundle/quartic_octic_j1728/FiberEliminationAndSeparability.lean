/-!
# Paper XXIII (Leaf 2 of 6): Fiber Elimination, Vieta Chord Reflection, and `F_4` Separability

Standalone zero-explicit-import Lean 4.37.1 module (`<= 250` active non-comment lines,
literal empty axiom footprint `[]`). Formalizes over any commutative unital ring `CRing R`:
  1. Collinear Vieta proof of the chord-reflection norm `g_Q(P)*g_Q(-P - Q) = a`.
  2. Exact `(a*x - D)` elimination factoring `a^2*(x^3 + D*x) - ((a*s - b)*x - D*s)^2`.
  3. Completing-the-square fiber bijection and removable-pole evaluation at `x = D/a`.
  4. Weighted palindrome law `s^4 * F_4(a/s) = a^2 * F_4(s)`.
  5. Quadratic factorization and unconditional separability identities for `F_4(s)`.
-/

namespace PaperXXIII.FiberEliminationAndSeparability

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
theorem sub_self (a : R) : sub a a = zero := add_neg a
theorem eq_of_sub_zero {a b : R} (h : sub a b = zero) : a = b := by
  have h1 := congrArg (fun u => add u b) h; unfold sub at h1; rw [zero_add, add_assoc, neg_add, add_zero] at h1; exact h1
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

private def vEy  : RExpr := .add (.mul (.var 3) (.var 0)) (.var 4)
private def vEb  : RExpr := .add (.mul (.var 3) (.var 2)) (.var 4)
private def vEy3 : RExpr := .add (.mul (.var 3) (.var 1)) (.var 4)
private def vED  : RExpr := .add (.add (.mul (.var 2) (.var 0)) (.add (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 1)))) (.mul (.cNat 2) (.mul (.var 3) (.var 4)))
private def fEm  : RExpr := .add (.sub (.mul (.var 1) (.sq (.var 4))) (.mul (.cNat 2) (.mul (.var 2) (.var 4)))) (.sq (.var 1))
private def fEqp : RExpr := .add (.sub (.mul (.sq (.var 0)) (.sq (.var 3))) (.mul (.cNat 2) (.mul (.add (.var 1) (.mul (.var 0) (.var 2))) (.var 3)))) (.sq (.sq (.var 0)))
private def fEqm : RExpr := .add (.sub (.mul (.sq (.var 0)) (.sq (.var 3))) (.mul (.cNat 2) (.mul (.sub (.var 1) (.mul (.var 0) (.var 2))) (.var 3)))) (.sq (.sq (.var 0)))

/-- Collinear Vieta proof of the chord-reflection involution `g_Q(P)*g_Q(-P - Q) = a`. -/
theorem vieta_chord_reflection_norm {R : Type} [CRing R] (x x3 a lam mu : R)
    (hprod : sq mu = mul a (mul x x3)) :
    let y := add (mul lam x) mu
    let b := add (mul lam a) mu
    let y3neg := add (mul lam x3) mu
    let D := add (add (mul a x) (add (mul a x3) (mul x x3))) (mul (ofNat 2) (mul lam mu))
    mul (add (mul a y) (mul b x)) (add (mul a y3neg) (mul b x3)) =
      mul a (mul (sub (mul a x) D) (sub (mul a x3) D)) := by
  intro y b y3neg D; apply eq_of_sub_zero
  have hfac : sub (mul (add (mul a y) (mul b x)) (add (mul a y3neg) (mul b x3))) (mul a (mul (sub (mul a x) D) (sub (mul a x3) D))) =
              mul (sub (sq mu) (mul a (mul x x3))) (add (sub (sq a) (mul (ofNat 4) (mul a (sq lam)))) (add (mul a x) (add (mul a x3) (mul x x3)))) :=
    ring_eq_of_norm (env5 x x3 a lam mu) (.sub (.mul (.add (.mul (.var 2) vEy) (.mul vEb (.var 0))) (.add (.mul (.var 2) vEy3) (.mul vEb (.var 1)))) (.mul (.var 2) (.mul (.sub (.mul (.var 2) (.var 0)) vED) (.sub (.mul (.var 2) (.var 1)) vED)))) (.mul (.sub (.sq (.var 4)) (.mul (.var 2) (.mul (.var 0) (.var 1)))) (.add (.sub (.sq (.var 2)) (.mul (.cNat 4) (.mul (.var 2) (.sq (.var 3))))) (.add (.mul (.var 2) (.var 0)) (.add (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 1)))))) rfl
  rw [hfac, hprod, sub_self, zero_mul]

/-- Exact `(a*x - D)` fiber elimination identity:
    `a^2*(x^3 + D*x) - ((a*s - b)*x - D*s)^2 = (a*x - D)*(a*x^2 - (a*s^2 - 2*b*s + a^2)*x + D*s^2)`. -/
theorem fiber_ax_minus_D_elimination {R : Type} [CRing R] (x a b D s : R) (hb : sq b = mul a (add (sq a) D)) :
    sub (mul (sq a) (mul x (add (sq x) D))) (sq (sub (mul (sub (mul a s) b) x) (mul D s))) =
      mul (sub (mul a x) D) (add (sub (mul a (sq x)) (mul (add (sub (mul a (sq s)) (mul (ofNat 2) (mul b s))) (sq a)) x)) (mul D (sq s))) := by
  have h1 : sq (sub (mul (sub (mul a s) b) x) (mul D s)) =
            sub (add (mul (add (sub (mul (sq a) (sq s)) (mul (ofNat 2) (mul (mul a s) b))) (sq b)) (sq x)) (mul (sq D) (sq s))) (mul (ofNat 2) (mul (mul (sub (mul a s) b) x) (mul D s))) :=
    ring_eq_of_norm (env5 x a b D s) (.sq (.sub (.mul (.sub (.mul (.var 1) (.var 4)) (.var 2)) (.var 0)) (.mul (.var 3) (.var 4)))) (.sub (.add (.mul (.add (.sub (.mul (.sq (.var 1)) (.sq (.var 4))) (.mul (.cNat 2) (.mul (.mul (.var 1) (.var 4)) (.var 2)))) (.sq (.var 2))) (.sq (.var 0))) (.mul (.sq (.var 3)) (.sq (.var 4)))) (.mul (.cNat 2) (.mul (.mul (.sub (.mul (.var 1) (.var 4)) (.var 2)) (.var 0)) (.mul (.var 3) (.var 4))))) rfl
  rw [h1, hb]
  exact ring_eq_of_norm (env5 x a b D s) (.sub (.mul (.sq (.var 1)) (.mul (.var 0) (.add (.sq (.var 0)) (.var 3)))) (.sub (.add (.mul (.add (.sub (.mul (.sq (.var 1)) (.sq (.var 4))) (.mul (.cNat 2) (.mul (.mul (.var 1) (.var 4)) (.var 2)))) (.mul (.var 1) (.add (.sq (.var 1)) (.var 3)))) (.sq (.var 0))) (.mul (.sq (.var 3)) (.sq (.var 4)))) (.mul (.cNat 2) (.mul (.mul (.sub (.mul (.var 1) (.var 4)) (.var 2)) (.var 0)) (.mul (.var 3) (.var 4)))))) (.mul (.sub (.mul (.var 1) (.var 0)) (.var 3)) (.add (.sub (.mul (.var 1) (.sq (.var 0))) (.mul (.add (.sub (.mul (.var 1) (.sq (.var 4))) (.mul (.cNat 2) (.mul (.var 2) (.var 4)))) (.sq (.var 1))) (.var 0))) (.mul (.var 3) (.sq (.var 4))))) rfl

/-- Completing-the-square fiber bijection and removable-pole evaluation at `x = D/a`. -/
theorem completing_square_and_removable_pole {R : Type} [CRing R] (x a b D s : R) :
    let m := add (sub (mul a (sq s)) (mul (ofNat 2) (mul b s))) (sq a)
    let F4 := sub (sq m) (mul (ofNat 4) (mul (mul a D) (sq s)))
    sub (sq (sub (mul (ofNat 2) (mul a x)) m)) F4 =
      mul (mul (ofNat 4) a) (add (sub (mul a (sq x)) (mul m x)) (mul D (sq s))) ∧
    add (sub (mul a (sq D)) (mul m (mul a D))) (mul (sq a) (mul D (sq s))) =
      mul (mul a D) (sub (mul (ofNat 2) (mul b s)) (sub (sq a) D)) := by
  intro m F4; constructor
  · exact ring_eq_of_norm (env5 x a m D s)
      (.sub (.sq (.sub (.mul (.cNat 2) (.mul (.var 1) (.var 0))) (.var 2))) (.sub (.sq (.var 2)) (.mul (.cNat 4) (.mul (.mul (.var 1) (.var 3)) (.sq (.var 4))))))
      (.mul (.mul (.cNat 4) (.var 1)) (.add (.sub (.mul (.var 1) (.sq (.var 0))) (.mul (.var 2) (.var 0))) (.mul (.var 3) (.sq (.var 4))))) rfl
  · exact ring_eq_of_norm (env5 x a b D s)
      (.add (.sub (.mul (.var 1) (.sq (.var 3))) (.mul fEm (.mul (.var 1) (.var 3)))) (.mul (.sq (.var 1)) (.mul (.var 3) (.sq (.var 4)))))
      (.mul (.mul (.var 1) (.var 3)) (.sub (.mul (.cNat 2) (.mul (.var 2) (.var 4))) (.sub (.sq (.var 1)) (.var 3)))) rfl

/-- Weighted palindrome law `s^4 * F_4(a/s) = a^2 * F_4(s)`. -/
theorem F4_weighted_palindrome {R : Type} [CRing R] (a b D s : R) :
    sub (sq (add (sub (mul a (sq a)) (mul (ofNat 2) (mul b (mul a s)))) (mul (sq a) (sq s))))
        (mul (ofNat 4) (mul (mul a D) (mul (sq a) (sq s)))) =
      mul (sq a) (sub (sq (add (sub (mul a (sq s)) (mul (ofNat 2) (mul b s))) (sq a)))
                      (mul (ofNat 4) (mul (mul a D) (sq s)))) :=
  ring_eq_of_norm (env5 zero a b D s)
    (.sub (.sq (.add (.sub (.mul (.var 1) (.sq (.var 1))) (.mul (.cNat 2) (.mul (.var 2) (.mul (.var 1) (.var 4))))) (.mul (.sq (.var 1)) (.sq (.var 4)))))
          (.mul (.cNat 4) (.mul (.mul (.var 1) (.var 3)) (.mul (.sq (.var 1)) (.sq (.var 4))))))
    (.mul (.sq (.var 1)) (.sub (.sq (.add (.sub (.mul (.var 1) (.sq (.var 4))) (.mul (.cNat 2) (.mul (.var 2) (.var 4)))) (.sq (.var 1))))
                               (.mul (.cNat 4) (.mul (.mul (.var 1) (.var 3)) (.sq (.var 4)))))) rfl

/-- Quadratic factorization and unconditional separability identities for `F_4(s)`. -/
theorem F4_quadratic_split_and_separability {R : Type} [CRing R] (r b delta s : R)
    (hb : sq b = mul (sq r) (add (sq (sq r)) (sq delta))) :
    let a := sq r; let D := sq delta
    let qp := add (sub (mul a (sq s)) (mul (ofNat 2) (mul (add b (mul r delta)) s))) (sq a)
    let qm := add (sub (mul a (sq s)) (mul (ofNat 2) (mul (sub b (mul r delta)) s))) (sq a)
    sub (sq (add (sub (mul a (sq s)) (mul (ofNat 2) (mul b s))) (sq a))) (mul (ofNat 4) (mul (mul a D) (sq s))) = mul qp qm ∧
    sub qm qp = mul (ofNat 4) (mul (mul r delta) s) ∧
    mul (add (mul r delta) b) (sub (mul r delta) b) = neg (mul a (sq a)) := by
  intro a D qp qm; refine ⟨?_, ?_, ?_⟩
  · exact ring_eq_of_norm (env5 r b delta s zero)
      (.sub (.sq (.add (.sub (.mul (.sq (.var 0)) (.sq (.var 3))) (.mul (.cNat 2) (.mul (.var 1) (.var 3)))) (.sq (.sq (.var 0))))) (.mul (.cNat 4) (.mul (.mul (.sq (.var 0)) (.sq (.var 2))) (.sq (.var 3)))))
      (.mul fEqp fEqm) rfl
  · exact ring_eq_of_norm (env5 r b delta s zero) (.sub fEqm fEqp) (.mul (.cNat 4) (.mul (.mul (.var 0) (.var 2)) (.var 3))) rfl
  · have h1 : mul (add (mul r delta) b) (sub (mul r delta) b) = sub (mul (sq r) (sq delta)) (sq b) :=
      ring_eq_of_norm (env5 r b delta s zero) (.mul (.add (.mul (.var 0) (.var 2)) (.var 1)) (.sub (.mul (.var 0) (.var 2)) (.var 1))) (.sub (.mul (.sq (.var 0)) (.sq (.var 2))) (.sq (.var 1))) rfl
    rw [h1, hb]
    exact ring_eq_of_norm (env5 a zero D zero zero) (.sub (.mul (.var 0) (.var 2)) (.mul (.var 0) (.add (.sq (.var 0)) (.var 2)))) (.neg (.mul (.var 0) (.sq (.var 0)))) rfl

end PaperXXIII.FiberEliminationAndSeparability
