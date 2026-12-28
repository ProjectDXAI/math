/-
  Paper XXXVI (Leaf 4): Universal 3-Term Split Degree-7 CM Endomorphism alpha_7 = 3 + omega,
  Cayley Schwarzian Chain Rule, & Universal Elliptic-Lattes Schwarzian Identities on E_b.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXVI.SplitCMAlpha7AndSchwarzian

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
private def env6 (x0 x1 x2 x3 x4 x5 : R) : Nat → R | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5
private def v (i : Nat) : RExpr := .var i
private def cn (n : Nat) : RExpr := .cNat n
private def c1 : RExpr := .eOne

/-- Theorem 1 (Split Degree-7 CM Endomorphism `alpha_7 = 3 + omega` Norm, Denominator Square, & `b = 7` Specialization):
    For `beta^2 + beta + 1 = 0`:
    (a) `(3 + beta)*(2 - beta) = 7` and `(3 + beta)^2 = 8 + 5*beta`;
    (b) With `c7 = -4*(1 + 3*beta)`, `(3 + beta)*c7 = -28*beta`, `28*c7 + 84 = -28 - 336*beta`,
        and `7*c7^2 + 168*c7 = -1568 - 2352*beta`, proving the exact `b = 7` specialization of the
        general-`b` 3-term split degree-7 map `x(alpha_7(P)) = x*(u^2 - 4*b*(1+12*beta)*u - 16*b^2*(2+3*beta))/((3+beta)*u + 4*b*beta)^2`. -/
theorem split_deg7_norm_and_specialization (beta : R) (hb : add (sq beta) (add beta one) = zero) :
    let c7 := neg (mul (ofNat 4) (add one (mul (ofNat 3) beta)))
    mul (add (ofNat 3) beta) (sub (ofNat 2) beta) = ofNat 7 ∧ sq (add (ofNat 3) beta) = add (ofNat 8) (mul (ofNat 5) beta) ∧
    mul (add (ofNat 3) beta) c7 = neg (mul (ofNat 28) beta) ∧ add (mul (ofNat 28) c7) (ofNat 84) = sub (neg (ofNat 28)) (mul (ofNat 336) beta) ∧
    add (mul (ofNat 7) (sq c7)) (mul (ofNat 168) c7) = sub (neg (ofNat 1568)) (mul (ofNat 2352) beta) := by
  dsimp only
  have hsq : sq beta = neg (add beta one) := by have h := congrArg (add (neg (add beta one))) hb; have hL : add (neg (add beta one)) (add (sq beta) (add beta one)) = sq beta := ring_eq (env6 beta zero zero zero zero zero) (((v 0).add c1).neg.add ((v 0).sq.add ((v 0).add c1))) (v 0).sq rfl; rw [hL, add_zero] at h; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : mul (add (ofNat 3) beta) (sub (ofNat 2) beta) = sub (sub (ofNat 6) beta) (sq beta) := ring_eq (env6 beta zero zero zero zero zero) (((cn 3).add (v 0)).mul ((cn 2).sub (v 0))) (((cn 6).sub (v 0)).sub (v 0).sq) rfl
    rw [h1, hsq]; exact ring_eq (env6 beta zero zero zero zero zero) (((cn 6).sub (v 0)).sub ((v 0).add c1).neg) (cn 7) rfl
  · have h1 : sq (add (ofNat 3) beta) = add (add (ofNat 9) (mul (ofNat 6) beta)) (sq beta) := ring_eq (env6 beta zero zero zero zero zero) ((cn 3).add (v 0)).sq (((cn 9).add ((cn 6).mul (v 0))).add (v 0).sq) rfl
    rw [h1, hsq]; exact ring_eq (env6 beta zero zero zero zero zero) (((cn 9).add ((cn 6).mul (v 0))).add ((v 0).add c1).neg) ((cn 8).add ((cn 5).mul (v 0))) rfl
  · have h1 : mul (add (ofNat 3) beta) (neg (mul (ofNat 4) (add one (mul (ofNat 3) beta)))) = neg (add (add (ofNat 12) (mul (ofNat 40) beta)) (mul (ofNat 12) (sq beta))) := ring_eq (env6 beta zero zero zero zero zero) (((cn 3).add (v 0)).mul ((cn 4).mul (c1.add ((cn 3).mul (v 0)))).neg) ((((cn 12).add ((cn 40).mul (v 0))).add ((cn 12).mul (v 0).sq)).neg) rfl
    rw [h1, hsq]; exact ring_eq (env6 beta zero zero zero zero zero) ((((cn 12).add ((cn 40).mul (v 0))).add ((cn 12).mul ((v 0).add c1).neg)).neg) ((cn 28).mul (v 0)).neg rfl
  · exact ring_eq (env6 beta zero zero zero zero zero) (((cn 28).mul ((cn 4).mul (c1.add ((cn 3).mul (v 0)))).neg).add (cn 84)) ((cn 28).neg.sub ((cn 336).mul (v 0))) rfl
  · have h1 : add (mul (ofNat 7) (sq (neg (mul (ofNat 4) (add one (mul (ofNat 3) beta)))))) (mul (ofNat 168) (neg (mul (ofNat 4) (add one (mul (ofNat 3) beta))))) = add (add (neg (ofNat 560)) (neg (mul (ofNat 1344) beta))) (mul (ofNat 1008) (sq beta)) :=
      ring_eq (env6 beta zero zero zero zero zero) (((cn 7).mul ((cn 4).mul (c1.add ((cn 3).mul (v 0)))).neg.sq).add ((cn 168).mul ((cn 4).mul (c1.add ((cn 3).mul (v 0)))).neg)) (((cn 560).neg.add ((cn 1344).mul (v 0)).neg).add ((cn 1008).mul (v 0).sq)) rfl
    rw [h1, hsq]; exact ring_eq (env6 beta zero zero zero zero zero) (((cn 560).neg.add ((cn 1344).mul (v 0)).neg).add ((cn 1008).mul ((v 0).add c1).neg)) ((cn 1568).neg.sub ((cn 2352).mul (v 0))) rfl

theorem split_deg7_curve_preservation (u b beta : R) (hb : add (sq beta) (add beta one) = zero) :
    let N7 := sub (sub (sq u) (mul (ofNat 4) (mul b (mul (add one (mul (ofNat 12) beta)) u)))) (mul (ofNat 16) (mul (sq b) (add (ofNat 2) (mul (ofNat 3) beta))))
    let D7 := add (mul (add (ofNat 3) beta) u) (mul (ofNat 4) (mul b beta))
    let M7 := add (add (cube u) (mul (add (ofNat 12) (mul (ofNat 108) beta)) (mul b (sq u)))) (add (mul (add (ofNat 480) (mul (ofNat 432) beta)) (mul (sq b) u)) (mul (ofNat 64) (cube b)))
    add (mul u (cube N7)) (mul b (sq (cube D7))) = mul (add u b) (sq M7) := by
  dsimp only
  have hsq : sq beta = neg (add beta one) := by have h := congrArg (add (neg (add beta one))) hb; have hL : add (neg (add beta one)) (add (sq beta) (add beta one)) = sq beta := ring_eq (env6 beta zero zero zero zero zero) (((v 0).add c1).neg.add ((v 0).sq.add ((v 0).add c1))) (v 0).sq rfl; rw [hL, add_zero] at h; exact h
  have hcb : cube beta = one := by have h1 : cube beta = mul beta (sq beta) := ring_eq (env6 beta zero zero zero zero zero) (v 0).cube ((v 0).mul (v 0).sq) rfl; rw [h1, hsq]; have h2 : mul beta (neg (add beta one)) = neg (add (sq beta) beta) := ring_eq (env6 beta zero zero zero zero zero) ((v 0).mul ((v 0).add c1).neg) ((v 0).sq.add (v 0)).neg rfl; rw [h2, hsq]; exact ring_eq (env6 beta zero zero zero zero zero) (((v 0).add c1).neg.add (v 0)).neg c1 rfl
  have hD3 : cube (add (mul (add (ofNat 3) beta) u) (mul (ofNat 4) (mul b beta))) =
      add (add (mul (add (ofNat 19) (mul (ofNat 18) beta)) (cube u)) (mul (add (neg (ofNat 60)) (mul (ofNat 36) beta)) (mul b (sq u)))) (add (mul (neg (add (ofNat 96) (mul (ofNat 144) beta))) (mul (sq b) u)) (mul (ofNat 64) (cube b))) := by
    have hraw : cube (add (mul (add (ofNat 3) beta) u) (mul (ofNat 4) (mul b beta))) = add (add (mul (add (add (ofNat 27) (mul (ofNat 27) beta)) (add (mul (ofNat 9) (sq beta)) (cube beta))) (cube u)) (mul (mul (ofNat 12) (add (add (mul (ofNat 9) beta) (mul (ofNat 6) (sq beta))) (cube beta))) (mul b (sq u)))) (add (mul (mul (ofNat 48) (add (mul (ofNat 3) (sq beta)) (cube beta))) (mul (sq b) u)) (mul (mul (ofNat 64) (cube beta)) (cube b))) :=
      ring_eq (env6 u b beta zero zero zero) ((((cn 3).add (v 2)).mul (v 0)).add ((cn 4).mul ((v 1).mul (v 2)))).cube ((((((cn 27).add ((cn 27).mul (v 2))).add (((cn 9).mul (v 2).sq).add (v 2).cube)).mul (v 0).cube).add (((cn 12).mul ((((cn 9).mul (v 2)).add ((cn 6).mul (v 2).sq)).add (v 2).cube)).mul ((v 1).mul (v 0).sq))).add ((((cn 48).mul (((cn 3).mul (v 2).sq).add (v 2).cube)).mul ((v 1).sq.mul (v 0))).add (((cn 64).mul (v 2).cube).mul (v 1).cube))) rfl
    rw [hraw, hcb, hsq]; exact ring_eq (env6 u b beta zero zero zero) ((((((cn 27).add ((cn 27).mul (v 2))).add (((cn 9).mul ((v 2).add c1).neg).add c1)).mul (v 0).cube).add (((cn 12).mul ((((cn 9).mul (v 2)).add ((cn 6).mul ((v 2).add c1).neg)).add c1)).mul ((v 1).mul (v 0).sq))).add ((((cn 48).mul (((cn 3).mul ((v 2).add c1).neg).add c1)).mul ((v 1).sq.mul (v 0))).add (((cn 64).mul c1).mul (v 1).cube))) (((((cn 19).add ((cn 18).mul (v 2))).mul (v 0).cube).add (((cn 60).neg.add ((cn 36).mul (v 2))).mul ((v 1).mul (v 0).sq))).add (((((cn 96).add ((cn 144).mul (v 2))).neg).mul ((v 1).sq.mul (v 0))).add ((cn 64).mul (v 1).cube))) rfl
  rw [hD3]
  have hdiff : sub (add (mul u (cube (sub (sub (sq u) (mul (ofNat 4) (mul b (mul (add one (mul (ofNat 12) beta)) u)))) (mul (ofNat 16) (mul (sq b) (add (ofNat 2) (mul (ofNat 3) beta))))))) (mul b (sq (add (add (mul (add (ofNat 19) (mul (ofNat 18) beta)) (cube u)) (mul (add (neg (ofNat 60)) (mul (ofNat 36) beta)) (mul b (sq u)))) (add (mul (neg (add (ofNat 96) (mul (ofNat 144) beta))) (mul (sq b) u)) (mul (ofNat 64) (cube b))))))) (mul (add u b) (sq (add (add (cube u) (mul (add (ofNat 12) (mul (ofNat 108) beta)) (mul b (sq u)))) (add (mul (add (ofNat 480) (mul (ofNat 432) beta)) (mul (sq b) u)) (mul (ofNat 64) (cube b)))))) =
      mul (add (sq beta) (add beta one)) (mul (mul b u) (sub (add (add (sub (mul (ofNat 324) (mul (sq u) (cube u))) (mul (ofNat 3456) (mul b (sq (sq u))))) (sub (neg (mul (ofNat 12096) (mul (sq b) (cube u)))) (mul (ofNat 228096) (mul (cube b) (sq u))))) (sub (neg (mul (ofNat 304128) (mul (sq (sq b)) u))) (mul (ofNat 110592) (mul (sq b) (cube b))))) (mul (ofNat 110592) (mul (sq b) (mul (cube (add u b)) beta))))) :=
    ring_eq (env6 u b beta zero zero zero) ((((v 0).mul (((v 0).sq.sub ((cn 4).mul ((v 1).mul ((c1.add ((cn 12).mul (v 2))).mul (v 0))))).sub ((cn 16).mul ((v 1).sq.mul ((cn 2).add ((cn 3).mul (v 2)))))).cube).add ((v 1).mul (((((cn 19).add ((cn 18).mul (v 2))).mul (v 0).cube).add (((cn 60).neg.add ((cn 36).mul (v 2))).mul ((v 1).mul (v 0).sq))).add (((((cn 96).add ((cn 144).mul (v 2))).neg).mul ((v 1).sq.mul (v 0))).add ((cn 64).mul (v 1).cube))).sq)).sub (((v 0).add (v 1)).mul (((v 0).cube.add (((cn 12).add ((cn 108).mul (v 2))).mul ((v 1).mul (v 0).sq))).add ((((cn 480).add ((cn 432).mul (v 2))).mul ((v 1).sq.mul (v 0))).add ((cn 64).mul (v 1).cube))).sq))
      (((v 2).sq.add ((v 2).add c1)).mul (((v 1).mul (v 0)).mul ((((((cn 324).mul ((v 0).sq.mul (v 0).cube)).sub ((cn 3456).mul ((v 1).mul (v 0).sq.sq))).add (((cn 12096).mul ((v 1).sq.mul (v 0).cube)).neg.sub ((cn 228096).mul ((v 1).cube.mul (v 0).sq)))).add (((cn 304128).mul ((v 1).sq.sq.mul (v 0))).neg.sub ((cn 110592).mul ((v 1).sq.mul (v 1).cube)))).sub ((cn 110592).mul ((v 1).sq.mul (((v 0).add (v 1)).cube.mul (v 2))))))) rfl
  rw [hb, zero_mul] at hdiff
  have hfin := congrArg (add (mul (add u b) (sq (add (add (cube u) (mul (add (ofNat 12) (mul (ofNat 108) beta)) (mul b (sq u)))) (add (mul (add (ofNat 480) (mul (ofNat 432) beta)) (mul (sq b) u)) (mul (ofNat 64) (cube b))))))) hdiff
  rw [add_zero] at hfin
  have hL : add (mul (add u b) (sq (add (add (cube u) (mul (add (ofNat 12) (mul (ofNat 108) beta)) (mul b (sq u)))) (add (mul (add (ofNat 480) (mul (ofNat 432) beta)) (mul (sq b) u)) (mul (ofNat 64) (cube b)))))) (sub (add (mul u (cube (sub (sub (sq u) (mul (ofNat 4) (mul b (mul (add one (mul (ofNat 12) beta)) u)))) (mul (ofNat 16) (mul (sq b) (add (ofNat 2) (mul (ofNat 3) beta))))))) (mul b (sq (add (add (mul (add (ofNat 19) (mul (ofNat 18) beta)) (cube u)) (mul (add (neg (ofNat 60)) (mul (ofNat 36) beta)) (mul b (sq u)))) (add (mul (neg (add (ofNat 96) (mul (ofNat 144) beta))) (mul (sq b) u)) (mul (ofNat 64) (cube b))))))) (mul (add u b) (sq (add (add (cube u) (mul (add (ofNat 12) (mul (ofNat 108) beta)) (mul b (sq u)))) (add (mul (add (ofNat 480) (mul (ofNat 432) beta)) (mul (sq b) u)) (mul (ofNat 64) (cube b))))))) = add (mul u (cube (sub (sub (sq u) (mul (ofNat 4) (mul b (mul (add one (mul (ofNat 12) beta)) u)))) (mul (ofNat 16) (mul (sq b) (add (ofNat 2) (mul (ofNat 3) beta))))))) (mul b (sq (add (add (mul (add (ofNat 19) (mul (ofNat 18) beta)) (cube u)) (mul (add (neg (ofNat 60)) (mul (ofNat 36) beta)) (mul b (sq u)))) (add (mul (neg (add (ofNat 96) (mul (ofNat 144) beta))) (mul (sq b) u)) (mul (ofNat 64) (cube b)))))) :=
    ring_eq (env6 (add (mul u (cube (sub (sub (sq u) (mul (ofNat 4) (mul b (mul (add one (mul (ofNat 12) beta)) u)))) (mul (ofNat 16) (mul (sq b) (add (ofNat 2) (mul (ofNat 3) beta))))))) (mul b (sq (add (add (mul (add (ofNat 19) (mul (ofNat 18) beta)) (cube u)) (mul (add (neg (ofNat 60)) (mul (ofNat 36) beta)) (mul b (sq u)))) (add (mul (neg (add (ofNat 96) (mul (ofNat 144) beta))) (mul (sq b) u)) (mul (ofNat 64) (cube b))))))) (mul (add u b) (sq (add (add (cube u) (mul (add (ofNat 12) (mul (ofNat 108) beta)) (mul b (sq u)))) (add (mul (add (ofNat 480) (mul (ofNat 432) beta)) (mul (sq b) u)) (mul (ofNat 64) (cube b)))))) zero zero zero zero) ((v 1).add ((v 0).sub (v 1))) (v 0) rfl
  rw [hL] at hfin; exact hfin

theorem cayley_schwarzian_chain_rule_and_eb_potential (f1 f2 f3 g1 g2 g3 x b z1 z2 z3 : R)
    (hz2 : mul (mul (ofNat 2) (add (cube x) b)) z2 = neg (mul (ofNat 3) (mul (sq x) z1)))
    (hz3 : mul (mul (ofNat 4) (sq (add (cube x) b))) z3 = mul (sub (mul (ofNat 15) (sq (sq x))) (mul (ofNat 12) (mul b x))) z1) :
    let h1 := mul g1 f1; let h2 := add (mul g2 (sq f1)) (mul g1 f2); let h3 := add (add (mul g3 (cube f1)) (mul (ofNat 3) (mul g2 (mul f1 f2)))) (mul g1 f3)
    sub (mul (ofNat 2) (mul h1 h3)) (mul (ofNat 3) (sq h2)) = add (mul (sq g1) (sub (mul (ofNat 2) (mul f1 f3)) (mul (ofNat 3) (sq f2)))) (mul (sq (sq f1)) (sub (mul (ofNat 2) (mul g1 g3)) (mul (ofNat 3) (sq g2)))) ∧
    mul (mul (ofNat 4) (sq (add (cube x) b))) (sub (mul (ofNat 2) (mul z1 z3)) (mul (ofNat 3) (sq z2))) = mul (sub (mul (ofNat 3) (sq (sq x))) (mul (ofNat 24) (mul b x))) (sq z1) := by
  dsimp only; constructor
  · exact ring_eq (env6 f1 f2 f3 g1 g2 g3) (((cn 2).mul (((v 3).mul (v 0)).mul ((((v 5).mul (v 0).cube).add ((cn 3).mul ((v 4).mul ((v 0).mul (v 1))))).add ((v 3).mul (v 2))))).sub ((cn 3).mul (((v 4).mul (v 0).sq).add ((v 3).mul (v 1))).sq)) (((v 3).sq.mul (((cn 2).mul ((v 0).mul (v 2))).sub ((cn 3).mul (v 1).sq))).add ((v 0).sq.sq.mul (((cn 2).mul ((v 3).mul (v 5))).sub ((cn 3).mul (v 4).sq)))) rfl
  · have hsplit : mul (mul (ofNat 4) (sq (add (cube x) b))) (sub (mul (ofNat 2) (mul z1 z3)) (mul (ofNat 3) (sq z2))) = sub (mul (ofNat 2) (mul z1 (mul (mul (ofNat 4) (sq (add (cube x) b))) z3))) (mul (ofNat 3) (sq (mul (mul (ofNat 2) (add (cube x) b)) z2))) :=
      ring_eq (env6 (add (cube x) b) z1 z2 z3 zero zero) (((cn 4).mul (v 0).sq).mul (((cn 2).mul ((v 1).mul (v 3))).sub ((cn 3).mul (v 2).sq))) (((cn 2).mul ((v 1).mul (((cn 4).mul (v 0).sq).mul (v 3)))).sub ((cn 3).mul (((cn 2).mul (v 0)).mul (v 2)).sq)) rfl
    rw [hsplit, hz3, hz2]; exact ring_eq (env6 x b z1 zero zero zero) (((cn 2).mul ((v 2).mul ((((cn 15).mul (v 0).sq.sq).sub ((cn 12).mul ((v 1).mul (v 0)))).mul (v 2)))).sub ((cn 3).mul ((cn 3).mul ((v 0).sq.mul (v 2))).neg.sq)) ((((cn 3).mul (v 0).sq.sq).sub ((cn 24).mul ((v 1).mul (v 0)))).mul (v 2).sq) rfl

theorem elliptic_lattes_schwarzian_eta_and_doubling (u b : R) :
    add (neg (mul (ofNat 768) (mul b (cube (add u b))))) (mul (ofNat 3) (mul (add u (mul (ofNat 4) b)) (add (add (cube u) (mul (ofNat 228) (mul b (sq u)))) (add (mul (ofNat 48) (mul (sq b) u)) (mul (ofNat 64) (cube b)))))) = mul (ofNat 3) (mul u (cube (sub u (mul (ofNat 8) b)))) ∧
    add (mul (ofNat 576) (mul b (cube (add u b)))) (sub (sub (sub (sub (sq (sq u)) (mul (ofNat 536) (mul b (cube u)))) (mul (ofNat 1344) (mul (sq b) (sq u)))) (mul (ofNat 2048) (mul (cube b) u))) (mul (ofNat 512) (sq (sq b)))) = sq (sub (add (sq u) (mul (ofNat 20) (mul b u))) (mul (ofNat 8) (sq b))) := by
  constructor
  · exact ring_eq (env6 u b zero zero zero zero) ((((cn 768).mul ((v 1).mul ((v 0).add (v 1)).cube)).neg).add ((cn 3).mul (((v 0).add ((cn 4).mul (v 1))).mul ((((v 0).cube.add ((cn 228).mul ((v 1).mul (v 0).sq))).add (((cn 48).mul ((v 1).sq.mul (v 0))).add ((cn 64).mul (v 1).cube))))))) ((cn 3).mul ((v 0).mul ((v 0).sub ((cn 8).mul (v 1))).cube)) rfl
  · exact ring_eq (env6 u b zero zero zero zero) (((cn 576).mul ((v 1).mul ((v 0).add (v 1)).cube)).add (((((v 0).sq.sq.sub ((cn 536).mul ((v 1).mul (v 0).cube))).sub ((cn 1344).mul ((v 1).sq.mul (v 0).sq))).sub ((cn 2048).mul ((v 1).cube.mul (v 0)))).sub ((cn 512).mul (v 1).sq.sq))) ((((v 0).sq.add ((cn 20).mul ((v 1).mul (v 0)))).sub ((cn 8).mul (v 1).sq)).sq) rfl

end Engine
end CRing
end PaperXXXVI.SplitCMAlpha7AndSchwarzian
