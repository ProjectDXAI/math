/-!
# Paper XXIII (Leaf 6 of 6): Howe-Zhu Frobenius Splitting Identities and Counterexample Certificates

Standalone zero-explicit-import Lean 4.37.1 module (`<= 250` active non-comment lines,
literal empty axiom footprint `[]`). Formalizes:
  1. Real-trace resolvent `(T^2 + q)^2 - a_1*T*(T^2 + q) + (a_2 - 2*q)*T^2` for genus-2 Frobenius polynomials.
  2. Exact quadratic-extension Frobenius polynomial `P(T)*P(-T) = P_2(T^2)`.
  3. Howe-Zhu quadratic-extension splitting `P_2(U) = (U^2 + a_2*U + q^2)^2` when `a_1 = 0`
     (explaining the `p = 41, D = 2, Q = (21, 18)` splitting `(1 - 34*T + 1681*T^2)^2`).
  4. Howe-Zhu quartic-extension splitting `P_4(V) = (V^2 + (a_2^2 - 4*q*a_2 + 2*q^2)*V + q^4)^2`
     when `a_1^2 = 2*a_2` (explaining `p = 41, D = 3, Q = (18, 8)` splitting `(1 + 734*T + 41^4*T^2)^2`).
  5. Constructive arithmetic certificates for the `p = 5, D = 1, Q = (2, 0)` repeated-root counterexample
     and the Howe-Zhu surviving absolute-simplicity witnesses at `p = 17` and `p = 41`.
-/

namespace PaperXXIII.HoweZhuResolventAndCounterexample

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

private def env4 {R : Type} [CRing R] (v0 v1 v2 v3 : R) : Nat → R | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3

def frobPoly {R : Type} [CRing R] (a1 a2 q T : R) : R :=
  add (sub (add (sub (sq (sq T)) (mul a1 (mul T (sq T)))) (mul a2 (sq T))) (mul (mul q a1) T)) (sq q)

private def frobE (a1 a2 q T : RExpr) : RExpr :=
  .add (.sub (.add (.sub (.sq (.sq T)) (.mul a1 (.mul T (.sq T)))) (.mul a2 (.sq T))) (.mul (.mul q a1) T)) (.sq q)
private def s1E : RExpr := .sub (.sq (.var 0)) (.mul (.cNat 2) (.var 1))
private def s2E : RExpr := .add (.sub (.sq (.var 1)) (.mul (.mul (.cNat 2) (.var 2)) (.sq (.var 0)))) (.mul (.cNat 2) (.sq (.var 2)))

/-- Real-trace resolvent and quadratic-extension Frobenius product `P(T)*P(-T) = P_2(T^2)`. -/
theorem frobenius_resolvent_and_quadratic_product {R : Type} [CRing R] (a1 a2 q T : R) :
    frobPoly a1 a2 q T = add (sub (sq (add (sq T) q)) (mul (mul a1 T) (add (sq T) q))) (mul (sub a2 (mul (ofNat 2) q)) (sq T)) ∧
    mul (frobPoly a1 a2 q T) (frobPoly a1 a2 q (neg T)) =
      frobPoly (sub (sq a1) (mul (ofNat 2) a2)) (add (sub (sq a2) (mul (mul (ofNat 2) q) (sq a1))) (mul (ofNat 2) (sq q))) (sq q) (sq T) :=
  ⟨ring_eq_of_norm (env4 a1 a2 q T) (frobE (.var 0) (.var 1) (.var 2) (.var 3))
     (.add (.sub (.sq (.add (.sq (.var 3)) (.var 2))) (.mul (.mul (.var 0) (.var 3)) (.add (.sq (.var 3)) (.var 2)))) (.mul (.sub (.var 1) (.mul (.cNat 2) (.var 2))) (.sq (.var 3)))) rfl,
   ring_eq_of_norm (env4 a1 a2 q T) (.mul (frobE (.var 0) (.var 1) (.var 2) (.var 3)) (frobE (.var 0) (.var 1) (.var 2) (.neg (.var 3))))
     (frobE s1E s2E (.sq (.var 2)) (.sq (.var 3))) rfl⟩

private theorem hz_a1_zero_split {R : Type} [CRing R] (a2 q U : R) :
    frobPoly (sub (sq zero) (mul (ofNat 2) a2)) (add (sub (sq a2) (mul (mul (ofNat 2) q) (sq zero))) (mul (ofNat 2) (sq q))) (sq q) U =
      sq (add (add (sq U) (mul a2 U)) (sq q)) :=
  ring_eq_of_norm (env4 zero a2 q U)
    (frobE (.sub (.sq (.cNat 0)) (.mul (.cNat 2) (.var 1))) (.add (.sub (.sq (.var 1)) (.mul (.mul (.cNat 2) (.var 2)) (.sq (.cNat 0)))) (.mul (.cNat 2) (.sq (.var 2)))) (.sq (.var 2)) (.var 3))
    (.sq (.add (.add (.sq (.var 3)) (.mul (.var 1) (.var 3))) (.sq (.var 2)))) rfl

/-- Howe-Zhu `a_1 = 0` quadratic splitting `P_2(U) = (U^2 + a_2*U + q^2)^2` and
    `a_1^2 = 2*a_2` quartic splitting `P_4(V) = (V^2 + (a_2^2 - 4*q*a_2 + 2*q^2)*V + q^4)^2`. -/
theorem howe_zhu_quadratic_and_quartic_splittings {R : Type} [CRing R] (a1 a2 q U : R) :
    frobPoly (sub (sq zero) (mul (ofNat 2) a2)) (add (sub (sq a2) (mul (mul (ofNat 2) q) (sq zero))) (mul (ofNat 2) (sq q))) (sq q) U =
      sq (add (add (sq U) (mul a2 U)) (sq q)) ∧
    (sq a1 = mul (ofNat 2) a2 →
      let c2 := add (sub (sq a2) (mul (mul (ofNat 2) q) (sq a1))) (mul (ofNat 2) (sq q))
      frobPoly (sub (sq (sub (sq a1) (mul (ofNat 2) a2))) (mul (ofNat 2) c2))
               (add (sub (sq c2) (mul (mul (ofNat 2) (sq q)) (sq (sub (sq a1) (mul (ofNat 2) a2))))) (mul (ofNat 2) (sq (sq q))))
               (sq (sq q)) U =
        sq (add (add (sq U) (mul (add (sub (sq a2) (mul (ofNat 4) (mul q a2))) (mul (ofNat 2) (sq q))) U)) (sq (sq q)))) := by
  refine ⟨hz_a1_zero_split a2 q U, ?_⟩
  intro h2a2; dsimp only; rw [h2a2]
  have hs0 : sub (mul (ofNat 2) a2) (mul (ofNat 2) a2) = zero :=
    ring_eq_of_norm (env4 a2 zero zero zero) (.sub (.mul (.cNat 2) (.var 0)) (.mul (.cNat 2) (.var 0))) (.cNat 0) rfl
  have hc2 : add (sub (sq a2) (mul (mul (ofNat 2) q) (mul (ofNat 2) a2))) (mul (ofNat 2) (sq q)) =
             add (sub (sq a2) (mul (ofNat 4) (mul q a2))) (mul (ofNat 2) (sq q)) :=
    ring_eq_of_norm (env4 a2 q zero zero) (.add (.sub (.sq (.var 0)) (.mul (.mul (.cNat 2) (.var 1)) (.mul (.cNat 2) (.var 0)))) (.mul (.cNat 2) (.sq (.var 1)))) (.add (.sub (.sq (.var 0)) (.mul (.cNat 4) (.mul (.var 1) (.var 0)))) (.mul (.cNat 2) (.sq (.var 1)))) rfl
  rw [hs0, hc2]
  exact hz_a1_zero_split (add (sub (sq a2) (mul (ofNat 4) (mul q a2))) (mul (ofNat 2) (sq q))) (sq q) U

/-- Constructive certificate for the Theorem A repeated-root counterexample `p = 5, D = 1, Q = (2, 0)`:
    `Q in E_1(F_5)` and `a = 2` is nonsquare mod `5`, yet `u = 4` is a repeated root of `u^2 - 8*u - 4 = 0 (mod 5)`. -/
theorem counterexample_p5_D1_Q20_certificate :
    (2 * 2 * 2 + 1 * 2) % 5 = 0 ∧
    (2 * 2) % 5 = 4 ∧
    (4 * 4 + 5 * 10 - 4 * 2 * 4 - 4 * 1) % 5 = 0 ∧
    (16 * 2 * 2 + 16 * 1) % 5 = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- Constructive Howe-Zhu criterion check on `(p, a1^2, a2_pos_flag, |a2|)` for ordinary simple abelian surfaces:
    certifies `a2 % p != 0`, `a1^2 != 0`, and non-satisfaction of the `d = 3, 4, 6` splitting relations,
    while confirming failure on `(p = 41, a1 = 0, a2 = -34)` (`d = 2`) and `(p = 41, a1 = 6, a2 = 18)` (`d = 4`). -/
def hzCheckPos (p a1sq a2 : Nat) : Bool :=
  Nat.beq (Nat.gcd a2 p) 1 && !Nat.beq a1sq 0 && !Nat.beq a1sq (p + a2) &&
  !Nat.beq a1sq (2 * a2) && !Nat.beq (a1sq + 3 * p) (3 * a2)

def hzCheckNeg (p a1sq a2abs : Nat) : Bool :=
  Nat.beq (Nat.gcd a2abs p) 1 && !Nat.beq a1sq 0 && !Nat.beq (a1sq + a2abs) p

theorem howe_zhu_witness_and_defect_certificates :
    hzCheckNeg 17 4 6 = true ∧
    hzCheckPos 17 4 22 = true ∧
    hzCheckPos 41 64 50 = true ∧
    hzCheckPos 41 16 54 = true ∧
    hzCheckPos 41 16 38 = true ∧
    hzCheckPos 41 36 74 = true ∧
    hzCheckPos 41 100 94 = true ∧
    hzCheckPos 41 4 70 = true ∧
    hzCheckNeg 41 0 34 = false ∧
    hzCheckPos 41 36 18 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PaperXXIII.HoweZhuResolventAndCounterexample
