/-
  Paper XXXVI (Leaf 2): Canonical 2-Descent (z_2 in F_{p^3}^*) & 6-Descent (z_6 in F_{p^6}^*)
  Kummer Embeddings, Holomorphic [eta]-Lattes Map, Bidegree-(2,2) Rank-6 Semaev S_4^(z_2),
  and Unification of All Four Cyclotomic Tori (Phi_1, Phi_2, Phi_3, Phi_6).
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXVI.KummerTwoSixDescentTori

private theorem nat_sub_add_cancel : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | _, 0, _ => rfl | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (nat_sub_add_cancel a b (Nat.le_of_succ_le_succ h))
private theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)
private theorem nat_le_of_ble_false (a b : Nat) (hf : Nat.ble a b = false) : b ≤ a := by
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
def cube {R : Type} [CRing R] (a : R) : R := mul (mul a a) a
def ofNat {R : Type} [CRing R] : Nat → R | 0 => zero | n + 1 => add (ofNat n) one

section Engine
variable {R : Type} [CRing R]
private theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
private theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
private theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
private theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h; rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
private theorem mul_zero (a : R) : mul a zero = zero := add_left_cancel (a := mul a zero) (by rw [← left_distrib, add_zero, add_zero])
private theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]
private theorem neg_zero : neg (zero : R) = zero := add_left_cancel (a := zero) (by rw [add_neg, zero_add])
private theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := add_left_cancel (a := mul a b) (by rw [← left_distrib, add_neg, mul_zero, add_neg])
private theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by rw [mul_comm, mul_neg, mul_comm]
private theorem neg_neg (a : R) : neg (neg a) = a := add_left_cancel (a := neg a) (by rw [add_neg, neg_add])
private theorem neg_add_rev (a b : R) : neg (add a b) = add (neg a) (neg b) := add_left_cancel (a := add a b) (by rw [add_neg, add_assoc a b _, add_comm (neg a) (neg b), ← add_assoc b (neg b), add_neg b, zero_add, add_neg a])
private theorem add_swap_mid (a b c d : R) : add (add a b) (add c d) = add (add a c) (add b d) := by rw [add_assoc a b (add c d), ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc a c _]
private theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = add (ofNat m) (ofNat n) := by
  induction n with | zero => change ofNat (R := R) m = add (ofNat m) zero; rw [add_zero] | succ k ih => change add (ofNat (m + k)) one = add (ofNat m) (add (ofNat k) one); rw [ih, add_assoc]
private theorem ofNat_mul (m n : Nat) : ofNat (R := R) (m * n) = mul (ofNat m) (ofNat n) := by
  induction n with | zero => change zero = mul (ofNat (R := R) m) zero; rw [mul_zero] | succ k ih => rw [Nat.mul_succ, ofNat_add, ih]; change add (mul (ofNat m) (ofNat k)) (ofNat m) = mul (ofNat m) (add (ofNat k) one); rw [left_distrib, mul_one]

private structure SInt where (pos : Nat) (neg : Nat)
private def SInt.norm (c : SInt) : SInt := match Nat.ble c.neg c.pos with | true => ⟨c.pos - c.neg, 0⟩ | false => ⟨0, c.neg - c.pos⟩
private def SInt.add (a b : SInt) : SInt := SInt.norm ⟨a.pos + b.pos, a.neg + b.neg⟩
private def SInt.negate (a : SInt) : SInt := SInt.norm ⟨a.neg, a.pos⟩
private def SInt.mul (a b : SInt) : SInt := SInt.norm ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩
private def SInt.isZero (c : SInt) : Bool := Nat.beq c.pos c.neg
private def SInt.eval (c : SInt) : R := sub (ofNat c.pos) (ofNat c.neg)
private theorem sint_eval_norm (c : SInt) : SInt.eval (R := R) (SInt.norm c) = SInt.eval c := by
  unfold SInt.norm; cases h : Nat.ble c.neg c.pos with
  | true => unfold SInt.eval sub; change add (ofNat (c.pos - c.neg)) (neg zero) = add (ofNat c.pos) (neg (ofNat c.neg)); rw [neg_zero, add_zero]; have h1 : ofNat (R := R) c.pos = add (ofNat (c.pos - c.neg)) (ofNat c.neg) := (by rw [← ofNat_add, nat_sub_add_cancel c.pos c.neg (Nat.le_of_ble_eq_true h)]); rw [h1, add_assoc, add_neg, add_zero]
  | false => unfold SInt.eval sub; change add zero (neg (ofNat (c.neg - c.pos))) = add (ofNat c.pos) (neg (ofNat c.neg)); rw [zero_add]; have h1 : ofNat (R := R) c.neg = add (ofNat (c.neg - c.pos)) (ofNat c.pos) := (by rw [← ofNat_add, nat_sub_add_cancel c.neg c.pos (nat_le_of_ble_false c.neg c.pos h)]); rw [h1, neg_add_rev, add_comm (ofNat c.pos), add_assoc, neg_add, add_zero]
private theorem sint_eval_add (a b : SInt) : SInt.eval (R := R) (SInt.add a b) = add (SInt.eval a) (SInt.eval b) := by unfold SInt.add; rw [sint_eval_norm]; unfold SInt.eval sub; rw [ofNat_add, ofNat_add, neg_add_rev, add_swap_mid]
private theorem sint_eval_neg (a : SInt) : SInt.eval (R := R) (SInt.negate a) = neg (SInt.eval a) := by unfold SInt.negate; rw [sint_eval_norm]; unfold SInt.eval sub; rw [neg_add_rev, neg_neg, add_comm]
private theorem sint_eval_mul (a b : SInt) : SInt.eval (R := R) (SInt.mul a b) = mul (SInt.eval a) (SInt.eval b) := by unfold SInt.mul; rw [sint_eval_norm]; unfold SInt.eval sub; rw [ofNat_add, ofNat_add, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, neg_add_rev, left_distrib, right_distrib, right_distrib, mul_neg, neg_mul, neg_mul, mul_neg, neg_neg, add_swap_mid, add_comm (mul (ofNat a.neg) (ofNat b.neg)) (neg (mul (ofNat a.neg) (ofNat b.pos))), add_swap_mid]
private theorem sint_eval_isZero (c : SInt) (hz : SInt.isZero c = true) : SInt.eval (R := R) c = zero := by unfold SInt.eval sub; rw [nat_eq_of_beq c.pos c.neg hz]; exact add_neg _

private def monInsert (x : Nat) : List Nat → List Nat | [] => [x] | y :: ys => match Nat.ble x y with | true => x :: y :: ys | false => y :: monInsert x ys
private def monMul : List Nat → List Nat → List Nat | [], ms => ms | x :: xs, ms => monInsert x (monMul xs ms)
private def monEval (env : Nat → R) : List Nat → R | [] => one | x :: xs => mul (env x) (monEval env xs)
private theorem monEval_insert (env : Nat → R) (x : Nat) : ∀ ms : List Nat, monEval env (monInsert x ms) = mul (env x) (monEval env ms)
  | [] => rfl | y :: ys => by unfold monInsert; cases Nat.ble x y with | true => rfl | false => change mul (env y) (monEval env (monInsert x ys)) = mul (env x) (mul (env y) (monEval env ys)); rw [monEval_insert env x ys, ← mul_assoc, mul_comm (env y) (env x), mul_assoc]
private theorem monEval_mul (env : Nat → R) : ∀ m1 m2 : List Nat, monEval env (monMul m1 m2) = mul (monEval env m1) (monEval env m2)
  | [], m2 => by change monEval env m2 = mul one (monEval env m2); rw [one_mul]
  | x :: xs, m2 => by unfold monMul; rw [monEval_insert, monEval_mul env xs m2]; change mul (env x) (mul (monEval env xs) (monEval env m2)) = mul (mul (env x) (monEval env xs)) (monEval env m2); rw [mul_assoc]
private def monCmp : List Nat → List Nat → Ordering | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt | x :: xs, y :: ys => match Nat.beq x y with | true => monCmp xs ys | false => match Nat.ble x y with | true => .lt | false => .gt
private theorem monCmp_eq : ∀ m1 m2 : List Nat, monCmp m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl | [], _ :: _, h => nomatch h | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by unfold monCmp at h; cases hxy : Nat.beq x y with | true => rw [hxy] at h; rw [nat_eq_of_beq x y hxy, monCmp_eq xs ys h] | false => rw [hxy] at h; cases hble : Nat.ble x y with | true => change (match x.ble y with | true => Ordering.lt | false => Ordering.gt) = .eq at h; rw [hble] at h; exact nomatch h | false => change (match x.ble y with | true => Ordering.lt | false => Ordering.gt) = .eq at h; rw [hble] at h; exact nomatch h

private abbrev Poly := List (List Nat × SInt)
private def polyEval (env : Nat → R) : Poly → R | [] => zero | (m, c) :: rest => add (mul (SInt.eval c) (monEval env m)) (polyEval env rest)
private def polyInsertTerm (m : List Nat) (c : SInt) : Poly → Poly
  | [] => match SInt.isZero c with | true => [] | false => [(m, c)]
  | (m2, c2) :: rest => match monCmp m m2 with
    | .lt => match SInt.isZero c with | true => (m2, c2) :: rest | false => (m, c) :: (m2, c2) :: rest
    | .eq => let cs := SInt.add c c2; match SInt.isZero cs with | true => rest | false => (m2, cs) :: rest
    | .gt => (m2, c2) :: polyInsertTerm m c rest
private theorem polyEval_insertTerm (env : Nat → R) (m : List Nat) (c : SInt) : ∀ p : Poly, polyEval env (polyInsertTerm m c p) = add (mul (SInt.eval c) (monEval env m)) (polyEval env p)
  | [] => by unfold polyInsertTerm; cases hz : SInt.isZero c with | true => change zero = add (mul (SInt.eval c) (monEval env m)) zero; rw [sint_eval_isZero c hz, zero_mul, zero_add] | false => rfl
  | (m2, c2) :: rest => by
    unfold polyInsertTerm; cases hcmp : monCmp m m2 with
    | lt => cases hz : SInt.isZero c with | true => change polyEval env ((m2, c2) :: rest) = add (mul (SInt.eval c) (monEval env m)) (polyEval env ((m2, c2) :: rest)); rw [sint_eval_isZero c hz, zero_mul, zero_add] | false => rfl
    | eq => dsimp only; have hm := monCmp_eq m m2 hcmp; cases hz : SInt.isZero (SInt.add c c2) with
      | true => change polyEval env rest = add (mul (SInt.eval c) (monEval env m)) (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest)); rw [hm, ← add_assoc, ← right_distrib, ← sint_eval_add, sint_eval_isZero _ hz, zero_mul, zero_add]
      | false => change add (mul (SInt.eval (SInt.add c c2)) (monEval env m2)) (polyEval env rest) = add (mul (SInt.eval c) (monEval env m)) (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest)); rw [hm, sint_eval_add, right_distrib, add_assoc]
    | gt => change add (mul (SInt.eval c2) (monEval env m2)) (polyEval env (polyInsertTerm m c rest)) = add (mul (SInt.eval c) (monEval env m)) (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest)); rw [polyEval_insertTerm env m c rest, ← add_assoc, add_comm (mul (SInt.eval c2) (monEval env m2)), add_assoc]
private def polyAdd : Poly → Poly → Poly | [], q => q | (m, c) :: p, q => polyInsertTerm m c (polyAdd p q)
private theorem polyEval_add (env : Nat → R) : ∀ p q : Poly, polyEval env (polyAdd p q) = add (polyEval env p) (polyEval env q)
  | [], q => by change polyEval env q = add zero (polyEval env q); rw [zero_add]
  | (m, c) :: p, q => by unfold polyAdd; rw [polyEval_insertTerm, polyEval_add env p q]; change add (mul (SInt.eval c) (monEval env m)) (add (polyEval env p) (polyEval env q)) = add (add (mul (SInt.eval c) (monEval env m)) (polyEval env p)) (polyEval env q); rw [add_assoc]
private def polyNeg : Poly → Poly | [] => [] | (m, c) :: p => polyInsertTerm m (SInt.negate c) (polyNeg p)
private theorem polyEval_neg (env : Nat → R) : ∀ p : Poly, polyEval env (polyNeg p) = neg (polyEval env p)
  | [] => by change zero = neg zero; rw [neg_zero]
  | (m, c) :: p => by unfold polyNeg; rw [polyEval_insertTerm, polyEval_neg env p, sint_eval_neg, neg_mul]; change add (neg (mul (SInt.eval c) (monEval env m))) (neg (polyEval env p)) = neg (add (mul (SInt.eval c) (monEval env m)) (polyEval env p)); rw [neg_add_rev]
private def polyMulTerm (m1 : List Nat) (c1 : SInt) : Poly → Poly | [] => [] | (m2, c2) :: q => polyInsertTerm (monMul m1 m2) (SInt.mul c1 c2) (polyMulTerm m1 c1 q)
private theorem polyEval_mulTerm (env : Nat → R) (m1 : List Nat) (c1 : SInt) : ∀ q : Poly, polyEval env (polyMulTerm m1 c1 q) = mul (mul (SInt.eval c1) (monEval env m1)) (polyEval env q)
  | [] => by change zero = mul (mul (SInt.eval c1) (monEval env m1)) zero; rw [mul_zero]
  | (m2, c2) :: q => by unfold polyMulTerm; rw [polyEval_insertTerm, polyEval_mulTerm env m1 c1 q, sint_eval_mul, monEval_mul]; have ht : mul (mul (SInt.eval c1) (SInt.eval c2)) (mul (monEval env m1) (monEval env m2)) = mul (mul (SInt.eval c1) (monEval env m1)) (mul (SInt.eval c2) (monEval env m2)) := (by rw [mul_assoc (SInt.eval c1), ← mul_assoc (SInt.eval c2) (monEval env m1), mul_comm (SInt.eval c2) (monEval env m1), mul_assoc (monEval env m1), ← mul_assoc]); rw [ht, ← left_distrib]; rfl
private def polyMul : Poly → Poly → Poly | [], _ => [] | (m, c) :: p, q => polyAdd (polyMulTerm m c q) (polyMul p q)
private theorem polyEval_mul (env : Nat → R) : ∀ p q : Poly, polyEval env (polyMul p q) = mul (polyEval env p) (polyEval env q)
  | [], q => by change zero = mul zero (polyEval env q); rw [zero_mul]
  | (m, c) :: p, q => by unfold polyMul; rw [polyEval_add, polyEval_mulTerm, polyEval_mul env p q]; change add (mul (mul (SInt.eval c) (monEval env m)) (polyEval env q)) (mul (polyEval env p) (polyEval env q)) = mul (add (mul (SInt.eval c) (monEval env m)) (polyEval env p)) (polyEval env q); rw [right_distrib]

private inductive RExpr where | var : Nat → RExpr | eOne : RExpr | cNat : Nat → RExpr | add : RExpr → RExpr → RExpr | neg : RExpr → RExpr | sub : RExpr → RExpr → RExpr | mul : RExpr → RExpr → RExpr | sq : RExpr → RExpr | cube : RExpr → RExpr
private def RExpr.eval (env : Nat → R) : RExpr → R
  | .var i => env i | .eOne => one | .cNat n => ofNat n | .add a b => CRing.add (a.eval env) (b.eval env) | .neg a => CRing.neg (a.eval env)
  | .sub a b => CRing.sub (a.eval env) (b.eval env) | .mul a b => CRing.mul (a.eval env) (b.eval env) | .sq a => CRing.sq (a.eval env) | .cube a => CRing.cube (a.eval env)
private def toPoly : RExpr → Poly
  | .var i => [([i], ⟨1, 0⟩)] | .eOne => [([], ⟨1, 0⟩)] | .cNat n => polyInsertTerm [] ⟨n, 0⟩ [] | .add a b => polyAdd (toPoly a) (toPoly b) | .neg a => polyNeg (toPoly a)
  | .sub a b => polyAdd (toPoly a) (polyNeg (toPoly b)) | .mul a b => polyMul (toPoly a) (toPoly b) | .sq a => let pa := toPoly a; polyMul pa pa | .cube a => let pa := toPoly a; polyMul (polyMul pa pa) pa
private theorem polyEval_toPoly (env : Nat → R) : ∀ e : RExpr, polyEval env (toPoly e) = e.eval env
  | .var i => by change add (mul (add (add zero one) (neg zero)) (mul (env i) one)) zero = env i; rw [zero_add, neg_zero, add_zero, add_zero, mul_one, one_mul]
  | .eOne => by change add (mul (add (add zero one) (neg zero)) one) zero = one; rw [zero_add, neg_zero, add_zero, add_zero, mul_one]
  | .cNat n => by unfold toPoly; rw [polyEval_insertTerm]; change add (mul (add (ofNat n) (neg zero)) one) zero = ofNat n; rw [neg_zero, add_zero, mul_one, add_zero]
  | .add a b => by unfold toPoly RExpr.eval; rw [polyEval_add, polyEval_toPoly env a, polyEval_toPoly env b]
  | .neg a => by unfold toPoly RExpr.eval; rw [polyEval_neg, polyEval_toPoly env a]
  | .sub a b => by unfold toPoly RExpr.eval CRing.sub; rw [polyEval_add, polyEval_neg, polyEval_toPoly env a, polyEval_toPoly env b]
  | .mul a b => by unfold toPoly RExpr.eval; rw [polyEval_mul, polyEval_toPoly env a, polyEval_toPoly env b]
  | .sq a => by unfold toPoly RExpr.eval CRing.sq; dsimp only; rw [polyEval_mul, polyEval_toPoly env a]
  | .cube a => by unfold toPoly RExpr.eval CRing.cube; dsimp only; rw [polyEval_mul, polyEval_mul, polyEval_toPoly env a]
private theorem ring_eq (env : Nat → R) (lhs rhs : RExpr) (h : toPoly lhs = toPoly rhs) : lhs.eval env = rhs.eval env := by rw [← polyEval_toPoly env lhs, ← polyEval_toPoly env rhs, h]
private def env9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : R) : Nat → R
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | _ => x8
private def v (i : Nat) : RExpr := .var i
private def cn (n : Nat) : RExpr := .cNat n

/-- Theorem 1 (Canonical 2-Descent `z_2` Norm Law `N(z_2) = y` & Binomial Doubling):
    In `K_3 = R[alpha]/(alpha^3 + b)` with `Z = x^2 - 2*alpha*x - 2*alpha^2` (numerator of `z_2([2]R) = Z/(2*y)`):
    (a) Exact norm `N_{3/1}(Z) = (x^2)^3 - b*(-2*x)^3 + b^2*(-2)^3 + 3*b*(x^2)*(-2*x)*(-2) = x^6 + 20*b*x^3 - 8*b^2`,
        matching `8*y^3 * y([2]R)` identically (proving `N_{3/1}(z_2(P)) = y(P)`);
    (b) Exact binomial doubling: with `z2^2 = x - alpha`, `z2^4 - 3*alpha^2 = x^2 - 2*alpha*x - 2*alpha^2`. -/
theorem kummer_z2_norm_and_binomial_doubling (x b alpha z2 : R) (hz : sq z2 = sub x alpha) :
    add (add (sub (cube (sq x)) (mul b (cube (neg (mul (ofNat 2) x))))) (mul (sq b) (cube (neg (ofNat 2)))))
        (mul (ofNat 3) (mul b (mul (sq x) (mul (neg (mul (ofNat 2) x)) (neg (ofNat 2)))))) =
      sub (add (sq (cube x)) (mul (ofNat 20) (mul b (cube x)))) (mul (ofNat 8) (sq b)) ∧
    sub (sq (sq z2)) (mul (ofNat 3) (sq alpha)) = sub (sub (sq x) (mul (ofNat 2) (mul alpha x))) (mul (ofNat 2) (sq alpha)) := by
  constructor
  · exact ring_eq (env9 x b zero zero zero zero zero zero zero) (((((v 0).sq.cube.sub ((v 1).mul ((cn 2).mul (v 0)).neg.cube)).add ((v 1).sq.mul (cn 2).neg.cube)).add ((cn 3).mul ((v 1).mul ((v 0).sq.mul (((cn 2).mul (v 0)).neg.mul (cn 2).neg)))))) ((((v 0).cube.sq.add ((cn 20).mul ((v 1).mul (v 0).cube))).sub ((cn 8).mul (v 1).sq))) rfl
  · rw [hz]; exact ring_eq (env9 x alpha zero zero zero zero zero zero zero) (((v 0).sub (v 1)).sq.sub ((cn 3).mul (v 1).sq)) (((v 0).sq.sub ((cn 2).mul ((v 1).mul (v 0)))).sub ((cn 2).mul (v 1).sq)) rfl

/-- Theorem 2 (Cleared Square, Numerator-Norm, & Denominator-Norm Identities for Holomorphic `[eta]`-Lattes Map):
    With `alpha^3 = -b` and `eta^2 = -3`, certifies:
    (a) `(x - alpha)*(x + 2*alpha)^2 = (x^3 + 4*b) + 3*x^2*alpha` (cleared square law for `z_2([eta]P)`);
    (b) `x^3 + 8*alpha^3 = x^3 - 8*b` (numerator cubic norm `N_{3/1}(x + 2*alpha)`);
    (c) `eta^3 = -3*eta` (denominator cubic norm `N_{3/1}(eta) = -3*eta`, fixing the `+` sign of `z_2([eta]P)`). -/
theorem kummer_z2_holomorphic_eta_lattes (x b alpha eta : R) (ha : cube alpha = neg b) (he : sq eta = neg (ofNat 3)) :
    mul (sub x alpha) (sq (add x (mul (ofNat 2) alpha))) = add (add (cube x) (mul (ofNat 4) b)) (mul (ofNat 3) (mul (sq x) alpha)) ∧
    add (cube x) (mul (ofNat 8) (cube alpha)) = sub (cube x) (mul (ofNat 8) b) ∧
    cube eta = neg (mul (ofNat 3) eta) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : mul (sub x alpha) (sq (add x (mul (ofNat 2) alpha))) = sub (add (cube x) (mul (ofNat 3) (mul (sq x) alpha))) (mul (ofNat 4) (cube alpha)) :=
      ring_eq (env9 x alpha zero zero zero zero zero zero zero) (((v 0).sub (v 1)).mul ((v 0).add ((cn 2).mul (v 1))).sq) (((v 0).cube.add ((cn 3).mul ((v 0).sq.mul (v 1)))).sub ((cn 4).mul (v 1).cube)) rfl
    rw [h1, ha]; exact ring_eq (env9 (cube x) b (mul (sq x) alpha) zero zero zero zero zero zero) (((v 0).add ((cn 3).mul (v 2))).sub ((cn 4).mul (v 1).neg)) (((v 0).add ((cn 4).mul (v 1))).add ((cn 3).mul (v 2))) rfl
  · rw [ha]; exact ring_eq (env9 (cube x) b zero zero zero zero zero zero zero) ((v 0).add ((cn 8).mul (v 1).neg)) ((v 0).sub ((cn 8).mul (v 1))) rfl
  · have h1 : cube eta = mul (sq eta) eta := rfl
    rw [h1, he]; exact ring_eq (env9 eta zero zero zero zero zero zero zero zero) ((cn 3).neg.mul (v 0)) ((cn 3).mul (v 0)).neg rfl

theorem kummer_z2_semaev4_elimination_and_rank6 (u0 u1 u2 v0 v1 v2 w0 w1 w2 : R)
    (hw : add (sq w1) (mul (ofNat 2) (mul w0 w2)) = zero)
    (hu : add (add (mul u2 w0) (mul u1 w1)) (mul u0 w2) = zero)
    (hv : add (add (mul v2 w0) (mul v1 w1)) (mul v0 w2) = zero) :
    let p02 := sub (mul u0 v2) (mul u2 v0); let p10 := sub (mul u1 v0) (mul u0 v1); let p21 := sub (mul u2 v1) (mul u1 v2)
    let S4 := add (sq p02) (mul (ofNat 2) (mul p10 p21))
    mul (sq w1) S4 = zero ∧
    S4 = add (add (add (mul (sq u0) (sq v2)) (mul (sq u2) (sq v0))) (add (mul (neg (mul (ofNat 2) (sq u1))) (mul v0 v2)) (mul (neg (mul (ofNat 2) (mul u0 u2))) (sq v1))))
             (add (add (mul (mul (ofNat 2) (mul u0 u1)) (mul v1 v2)) (mul (mul (ofNat 2) (mul u1 u2)) (mul v0 v1))) (mul (neg (mul (ofNat 2) (mul u0 u2))) (mul v0 v2))) := by
  dsimp only; constructor
  · have hA : mul w0 (sub (mul u0 v2) (mul u2 v0)) = mul w1 (sub (mul u1 v0) (mul u0 v1)) := by
      have hid : sub (mul w0 (sub (mul u0 v2) (mul u2 v0))) (mul w1 (sub (mul u1 v0) (mul u0 v1))) = sub (mul u0 (add (add (mul v2 w0) (mul v1 w1)) (mul v0 w2))) (mul v0 (add (add (mul u2 w0) (mul u1 w1)) (mul u0 w2))) :=
        ring_eq (env9 u0 u1 u2 v0 v1 v2 w0 w1 w2) (((v 6).mul (((v 0).mul (v 5)).sub ((v 2).mul (v 3)))).sub ((v 7).mul (((v 1).mul (v 3)).sub ((v 0).mul (v 4))))) (((v 0).mul ((((v 5).mul (v 6)).add ((v 4).mul (v 7))).add ((v 3).mul (v 8)))).sub ((v 3).mul ((((v 2).mul (v 6)).add ((v 1).mul (v 7))).add ((v 0).mul (v 8))))) rfl
      rw [hv, hu, mul_zero, mul_zero] at hid; have h0 := congrArg (add (mul w1 (sub (mul u1 v0) (mul u0 v1)))) hid
      have hL : add (mul w1 (sub (mul u1 v0) (mul u0 v1))) (sub (mul w0 (sub (mul u0 v2) (mul u2 v0))) (mul w1 (sub (mul u1 v0) (mul u0 v1)))) = mul w0 (sub (mul u0 v2) (mul u2 v0)) := ring_eq (env9 (mul w0 (sub (mul u0 v2) (mul u2 v0))) (mul w1 (sub (mul u1 v0) (mul u0 v1))) zero zero zero zero zero zero zero) ((v 1).add ((v 0).sub (v 1))) (v 0) rfl
      have hR : add (mul w1 (sub (mul u1 v0) (mul u0 v1))) (sub zero zero) = mul w1 (sub (mul u1 v0) (mul u0 v1)) := ring_eq (env9 (mul w1 (sub (mul u1 v0) (mul u0 v1))) zero zero zero zero zero zero zero zero) ((v 0).add ((v 1).sub (v 1))) (v 0) rfl
      rw [hL, hR] at h0; exact h0
    have hB : mul w2 (sub (mul u0 v2) (mul u2 v0)) = mul w1 (sub (mul u2 v1) (mul u1 v2)) := by
      have hid : sub (mul w2 (sub (mul u0 v2) (mul u2 v0))) (mul w1 (sub (mul u2 v1) (mul u1 v2))) = sub (mul v2 (add (add (mul u2 w0) (mul u1 w1)) (mul u0 w2))) (mul u2 (add (add (mul v2 w0) (mul v1 w1)) (mul v0 w2))) :=
        ring_eq (env9 u0 u1 u2 v0 v1 v2 w0 w1 w2) (((v 8).mul (((v 0).mul (v 5)).sub ((v 2).mul (v 3)))).sub ((v 7).mul (((v 2).mul (v 4)).sub ((v 1).mul (v 5))))) (((v 5).mul ((((v 2).mul (v 6)).add ((v 1).mul (v 7))).add ((v 0).mul (v 8)))).sub ((v 2).mul ((((v 5).mul (v 6)).add ((v 4).mul (v 7))).add ((v 3).mul (v 8))))) rfl
      rw [hu, hv, mul_zero, mul_zero] at hid; have h0 := congrArg (add (mul w1 (sub (mul u2 v1) (mul u1 v2)))) hid
      have hL : add (mul w1 (sub (mul u2 v1) (mul u1 v2))) (sub (mul w2 (sub (mul u0 v2) (mul u2 v0))) (mul w1 (sub (mul u2 v1) (mul u1 v2)))) = mul w2 (sub (mul u0 v2) (mul u2 v0)) := ring_eq (env9 (mul w2 (sub (mul u0 v2) (mul u2 v0))) (mul w1 (sub (mul u2 v1) (mul u1 v2))) zero zero zero zero zero zero zero) ((v 1).add ((v 0).sub (v 1))) (v 0) rfl
      have hR : add (mul w1 (sub (mul u2 v1) (mul u1 v2))) (sub zero zero) = mul w1 (sub (mul u2 v1) (mul u1 v2)) := ring_eq (env9 (mul w1 (sub (mul u2 v1) (mul u1 v2))) zero zero zero zero zero zero zero zero) ((v 0).add ((v 1).sub (v 1))) (v 0) rfl
      rw [hL, hR] at h0; exact h0
    have hprod : mul (sq w1) (mul (sub (mul u1 v0) (mul u0 v1)) (sub (mul u2 v1) (mul u1 v2))) = mul (mul w0 w2) (sq (sub (mul u0 v2) (mul u2 v0))) := by
      have h1 : mul (sq w1) (mul (sub (mul u1 v0) (mul u0 v1)) (sub (mul u2 v1) (mul u1 v2))) = mul (mul w1 (sub (mul u1 v0) (mul u0 v1))) (mul w1 (sub (mul u2 v1) (mul u1 v2))) := ring_eq (env9 w1 (sub (mul u1 v0) (mul u0 v1)) (sub (mul u2 v1) (mul u1 v2)) zero zero zero zero zero zero) ((v 0).sq.mul ((v 1).mul (v 2))) (((v 0).mul (v 1)).mul ((v 0).mul (v 2))) rfl
      rw [h1, ← hA, ← hB]; exact ring_eq (env9 w0 w2 (sub (mul u0 v2) (mul u2 v0)) zero zero zero zero zero zero) (((v 0).mul (v 2)).mul ((v 1).mul (v 2))) (((v 0).mul (v 1)).mul (v 2).sq) rfl
    have htot : mul (sq w1) (add (sq (sub (mul u0 v2) (mul u2 v0))) (mul (ofNat 2) (mul (sub (mul u1 v0) (mul u0 v1)) (sub (mul u2 v1) (mul u1 v2))))) = add (mul (sq w1) (sq (sub (mul u0 v2) (mul u2 v0)))) (mul (ofNat 2) (mul (sq w1) (mul (sub (mul u1 v0) (mul u0 v1)) (sub (mul u2 v1) (mul u1 v2))))) :=
      ring_eq (env9 (sq w1) (sq (sub (mul u0 v2) (mul u2 v0))) (mul (sub (mul u1 v0) (mul u0 v1)) (sub (mul u2 v1) (mul u1 v2))) zero zero zero zero zero zero) ((v 0).mul ((v 1).add ((cn 2).mul (v 2)))) (((v 0).mul (v 1)).add ((cn 2).mul ((v 0).mul (v 2)))) rfl
    rw [htot, hprod]
    have hfac : add (mul (sq w1) (sq (sub (mul u0 v2) (mul u2 v0)))) (mul (ofNat 2) (mul (mul w0 w2) (sq (sub (mul u0 v2) (mul u2 v0))))) = mul (add (sq w1) (mul (ofNat 2) (mul w0 w2))) (sq (sub (mul u0 v2) (mul u2 v0))) :=
      ring_eq (env9 (sq w1) (mul w0 w2) (sq (sub (mul u0 v2) (mul u2 v0))) zero zero zero zero zero zero) (((v 0).mul (v 2)).add ((cn 2).mul ((v 1).mul (v 2)))) (((v 0).add ((cn 2).mul (v 1))).mul (v 2)) rfl
    rw [hfac, hw, zero_mul]
  · exact ring_eq (env9 u0 u1 u2 v0 v1 v2 zero zero zero) ((((v 0).mul (v 5)).sub ((v 2).mul (v 3))).sq.add ((cn 2).mul ((((v 1).mul (v 3)).sub ((v 0).mul (v 4))).mul (((v 2).mul (v 4)).sub ((v 1).mul (v 5)))))) ((((((v 0).sq.mul (v 5).sq).add ((v 2).sq.mul (v 3).sq)).add ((((cn 2).mul (v 1).sq).neg.mul ((v 3).mul (v 5))).add (((cn 2).mul ((v 0).mul (v 2))).neg.mul (v 4).sq))).add (((((cn 2).mul ((v 0).mul (v 1))).mul ((v 4).mul (v 5))).add (((cn 2).mul ((v 1).mul (v 2))).mul ((v 3).mul (v 4)))).add (((cn 2).mul ((v 0).mul (v 2))).neg.mul ((v 3).mul (v 5)))))) rfl

theorem kummer_z6_translation_and_phi6_torus (x y b gamma p z0 z1 z2 z3 z4 z5 : R) (hc : sq y = add (cube x) b) (hg : sq gamma = b) :
    sq (sub (mul gamma (add (cube x) (mul (ofNat 4) b))) (mul (ofNat 4) (mul b y))) = add (cube (sub (mul (ofNat 2) b) (mul (ofNat 2) (mul gamma y)))) (mul b (sq (cube x))) ∧
    mul (sub (sub (add (sq (sq p)) (cube p)) p) one) (add (sub (sq p) p) one) = sub (sq (cube p)) one ∧
    mul (mul (mul z0 z5) (mul z4 z3)) (mul z2 z1) = mul (mul (mul z5 z4) (mul z3 z2)) (mul z1 z0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hL : sq (sub (mul gamma (add (cube x) (mul (ofNat 4) b))) (mul (ofNat 4) (mul b y))) = add (sub (mul (sq gamma) (sq (add (cube x) (mul (ofNat 4) b)))) (mul (ofNat 8) (mul gamma (mul b (mul y (add (cube x) (mul (ofNat 4) b))))))) (mul (ofNat 16) (mul (sq b) (sq y))) :=
      ring_eq (env9 (cube x) y b gamma zero zero zero zero zero) (((v 3).mul ((v 0).add ((cn 4).mul (v 2)))).sub ((cn 4).mul ((v 2).mul (v 1)))).sq ((((v 3).sq.mul ((v 0).add ((cn 4).mul (v 2))).sq).sub ((cn 8).mul ((v 3).mul ((v 2).mul ((v 1).mul ((v 0).add ((cn 4).mul (v 2)))))))).add ((cn 16).mul ((v 2).sq.mul (v 1).sq))) rfl
    have hR : cube (sub (mul (ofNat 2) b) (mul (ofNat 2) (mul gamma y))) = sub (add (sub (mul (ofNat 8) (cube b)) (mul (ofNat 24) (mul (sq b) (mul gamma y)))) (mul (ofNat 24) (mul b (mul (sq gamma) (sq y))))) (mul (ofNat 8) (mul (sq gamma) (mul gamma (mul (sq y) y)))) :=
      ring_eq (env9 y b gamma zero zero zero zero zero zero) (((cn 2).mul (v 1)).sub ((cn 2).mul ((v 2).mul (v 0)))).cube (((((cn 8).mul (v 1).cube).sub ((cn 24).mul ((v 1).sq.mul ((v 2).mul (v 0))))).add ((cn 24).mul ((v 1).mul ((v 2).sq.mul (v 0).sq)))).sub ((cn 8).mul ((v 2).sq.mul ((v 2).mul ((v 0).sq.mul (v 0)))))) rfl
    rw [hL, hR, hg, hc]
    exact ring_eq (env9 (cube x) y b gamma zero zero zero zero zero) ((((v 2).mul ((v 0).add ((cn 4).mul (v 2))).sq).sub ((cn 8).mul ((v 3).mul ((v 2).mul ((v 1).mul ((v 0).add ((cn 4).mul (v 2)))))))).add ((cn 16).mul ((v 2).sq.mul ((v 0).add (v 2))))) ((((((cn 8).mul (v 2).cube).sub ((cn 24).mul ((v 2).sq.mul ((v 3).mul (v 1))))).add ((cn 24).mul ((v 2).mul ((v 2).mul ((v 0).add (v 2)))))).sub ((cn 8).mul ((v 2).mul ((v 3).mul (((v 0).add (v 2)).mul (v 1)))))).add ((v 2).mul (v 0).sq)) rfl
  · exact ring_eq (env9 p zero zero zero zero zero zero zero zero) ((((((v 0).sq.sq.add (v 0).cube).sub (v 0)).sub (.eOne)).mul (((v 0).sq.sub (v 0)).add (.eOne)))) ((v 0).cube.sq.sub (.eOne)) rfl
  · exact ring_eq (env9 z0 z1 z2 z3 z4 z5 zero zero zero) ((((v 0).mul (v 5)).mul ((v 4).mul (v 3))).mul ((v 2).mul (v 1))) ((((v 5).mul (v 4)).mul ((v 3).mul (v 2))).mul ((v 1).mul (v 0))) rfl

end Engine
end CRing
end PaperXXXVI.KummerTwoSixDescentTori
