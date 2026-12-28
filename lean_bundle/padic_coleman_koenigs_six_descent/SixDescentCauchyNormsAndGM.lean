/-
  Paper XXXI (Leaf 3): Gauss-Manin ODE Vector Field V_GM, Order-Free K_2/K_3/K_6
  6-Descent Division Engines, and 1-Line xi/eta/psi_6-Cauchy Norm Factorizations.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXI.SixDescentCauchyNormsAndGM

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

private inductive RExpr where | var : Nat → RExpr | cNat : Nat → RExpr | add : RExpr → RExpr → RExpr | neg : RExpr → RExpr | sub : RExpr → RExpr → RExpr | mul : RExpr → RExpr → RExpr | sq : RExpr → RExpr | cube : RExpr → RExpr
private def RExpr.eval (env : Nat → R) : RExpr → R
  | .var i => env i | .cNat n => ofNat n | .add a b => CRing.add (a.eval env) (b.eval env) | .neg a => CRing.neg (a.eval env)
  | .sub a b => CRing.sub (a.eval env) (b.eval env) | .mul a b => CRing.mul (a.eval env) (b.eval env) | .sq a => CRing.sq (a.eval env) | .cube a => CRing.cube (a.eval env)
private def toPoly : RExpr → Poly
  | .var i => [([i], ⟨1, 0⟩)] | .cNat n => polyInsertTerm [] ⟨n, 0⟩ [] | .add a b => polyAdd (toPoly a) (toPoly b) | .neg a => polyNeg (toPoly a)
  | .sub a b => polyAdd (toPoly a) (polyNeg (toPoly b)) | .mul a b => polyMul (toPoly a) (toPoly b) | .sq a => let pa := toPoly a; polyMul pa pa | .cube a => let pa := toPoly a; polyMul (polyMul pa pa) pa
private theorem polyEval_toPoly (env : Nat → R) : ∀ e : RExpr, polyEval env (toPoly e) = e.eval env
  | .var i => by change add (mul (add (add zero one) (neg zero)) (mul (env i) one)) zero = env i; rw [zero_add, neg_zero, add_zero, add_zero, mul_one, one_mul]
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
private theorem sub_self (a : R) : sub a a = zero := add_neg a
private theorem eq_of_sub_zero {a b : R} (h : sub a b = zero) : a = b :=
  add_left_cancel (a := neg b) (by rw [add_comm (neg b) a, ← sub, h, neg_add])

/-- Theorem 1 (Closed 3-Variable Gauss-Manin ODE Vector Field `V_GM` Curve Preservation):
    On `E_a : y^2 = x^3 + a x + b` (`Delta = 4 a^3 + 27 b^2`), the cleared vector field
    `(2 Delta x', 2 Delta y')` preserves `y^2 = x^3 + a x + b` identically for EVERY `Z`. -/
theorem gauss_manin_ode_curve_preservation (a b x y Z : R) (hc : sq y = add (add (cube x) (mul a x)) b) :
    sub (sub (mul (mul (ofNat 2) y)
      (add (mul (ofNat 6) (mul (sq a) y)) (mul (ofNat 9) (mul b (sub (mul (ofNat 3) (mul x y)) (mul (add (mul (ofNat 3) (sq x)) a) Z))))))
      (mul (add (mul (ofNat 3) (sq x)) a)
      (sub (add (add (mul (ofNat 18) (mul b (sq x))) (mul (ofNat 4) (mul (sq a) x))) (mul (ofNat 12) (mul a b))) (mul (ofNat 18) (mul b (mul y Z))))))
      (mul (mul (ofNat 2) (add (mul (ofNat 4) (cube a)) (mul (ofNat 27) (sq b)))) x) = zero := by
  have h1 : sub (sub (mul (mul (ofNat 2) y)
      (add (mul (ofNat 6) (mul (sq a) y)) (mul (ofNat 9) (mul b (sub (mul (ofNat 3) (mul x y)) (mul (add (mul (ofNat 3) (sq x)) a) Z))))))
      (mul (add (mul (ofNat 3) (sq x)) a)
      (sub (add (add (mul (ofNat 18) (mul b (sq x))) (mul (ofNat 4) (mul (sq a) x))) (mul (ofNat 12) (mul a b))) (mul (ofNat 18) (mul b (mul y Z))))))
      (mul (mul (ofNat 2) (add (mul (ofNat 4) (cube a)) (mul (ofNat 27) (sq b)))) x) =
      mul (add (mul (ofNat 12) (sq a)) (mul (ofNat 54) (mul b x))) (sub (sq y) (add (add (cube x) (mul a x)) b)) :=
    ring_eq (env6 a b x y Z zero)
      (((((cn 2).mul (v 3)).mul (((cn 6).mul ((v 0).sq.mul (v 3))).add ((cn 9).mul ((v 1).mul (((cn 3).mul ((v 2).mul (v 3))).sub ((((cn 3).mul (v 2).sq).add (v 0)).mul (v 4))))))).sub
        ((((cn 3).mul (v 2).sq).add (v 0)).mul (((((cn 18).mul ((v 1).mul (v 2).sq)).add ((cn 4).mul ((v 0).sq.mul (v 2)))).add ((cn 12).mul ((v 0).mul (v 1)))).sub ((cn 18).mul ((v 1).mul ((v 3).mul (v 4))))))).sub
        (((cn 2).mul (((cn 4).mul (v 0).cube).add ((cn 27).mul (v 1).sq))).mul (v 2)))
      ((((cn 12).mul (v 0).sq).add ((cn 54).mul ((v 1).mul (v 2)))).mul ((v 3).sq.sub (((v 2).cube.add ((v 0).mul (v 2))).add (v 1)))) rfl
  rw [h1, hc, sub_self, mul_zero]

/-- Theorem 2 (1-Line `K_2` `xi`-Cauchy Norm Factorization of `x(P_1 + P_2)`):
    `(y_1 x_2^2 - y_2 x_1^2)^2 - b (x_2^2 - x_1^2)^2 = (x_1 x_2)^2 (x_2 - x_1)^2 * x(P_1 + P_2)`. -/
theorem xi_cauchy_one_line_norm_factorization (x1 y1 x2 y2 b : R)
    (h1 : sq y1 = add (cube x1) b) (h2 : sq y2 = add (cube x2) b) :
    sub (sq (sub (mul y1 (sq x2)) (mul y2 (sq x1)))) (mul b (sq (sub (sq x2) (sq x1)))) =
    mul (sq (mul x1 x2)) (sub (sq (sub y2 y1)) (mul (add x1 x2) (sq (sub x2 x1)))) := by
  have hd : sub (sub (sq (sub (mul y1 (sq x2)) (mul y2 (sq x1)))) (mul b (sq (sub (sq x2) (sq x1)))))
      (mul (sq (mul x1 x2)) (sub (sq (sub y2 y1)) (mul (add x1 x2) (sq (sub x2 x1))))) =
      add (mul (sq x2) (mul (sub (sq x2) (sq x1)) (sub (sq y1) (add (cube x1) b))))
          (mul (sq x1) (mul (sub (sq x1) (sq x2)) (sub (sq y2) (add (cube x2) b)))) :=
    ring_eq (env6 x1 y1 x2 y2 b zero)
      (((((v 1).mul (v 2).sq).sub ((v 3).mul (v 0).sq)).sq.sub ((v 4).mul (((v 2).sq.sub (v 0).sq).sq))).sub
       (((v 0).mul (v 2)).sq.mul (((v 3).sub (v 1)).sq.sub (((v 0).add (v 2)).mul (((v 2).sub (v 0)).sq)))))
      ((((v 2).sq).mul (((v 2).sq.sub (v 0).sq).mul ((v 1).sq.sub ((v 0).cube.add (v 4))))).add
       (((v 0).sq).mul (((v 0).sq.sub (v 2).sq).mul ((v 3).sq.sub ((v 2).cube.add (v 4)))))) rfl
  rw [h1, h2, sub_self, sub_self, mul_zero, mul_zero, mul_zero, mul_zero, zero_add] at hd
  exact eq_of_sub_zero hd

/-- Theorem 3 (`K_3` Conic Halving & 1-Line `eta`-Cauchy Norm Factorization of `y(P_1 + P_2)`):
    (a) Conic identity `2 c_0 c_2 + c_1^2 = 0` for `rho([2]H)`.
    (b) Binomial `K_3/F_p` norm `(y_2 x_1 - y_1 x_2)^3 + b(y_2 - y_1)^3 = (x_2 - x_1)^3 y_1 y_2 * y(P_1 + P_2)`. -/
theorem k3_conic_and_eta_cauchy_norm_law (x1 y1 x2 y2 b : R)
    (h1 : sq y1 = add (cube x1) b) (h2 : sq y2 = add (cube x2) b) :
    add (mul (ofNat 2) (mul (sq x1) (neg (ofNat 2)))) (sq (neg (mul (ofNat 2) x1))) = zero ∧
    add (cube (sub (mul y2 x1) (mul y1 x2))) (mul b (cube (sub y2 y1))) =
      mul (mul y1 y2) (sub (mul (sub y2 y1) (sub (mul x1 (sq (sub x2 x1))) (sub (sq (sub y2 y1)) (mul (add x1 x2) (sq (sub x2 x1)))))) (mul y1 (cube (sub x2 x1)))) := by
  constructor
  · exact ring_eq (env6 x1 zero zero zero zero zero) (((cn 2).mul ((v 0).sq.mul (cn 2).neg)).add (((cn 2).mul (v 0)).neg.sq)) (cn 0) rfl
  · have hd : sub (add (cube (sub (mul y2 x1) (mul y1 x2))) (mul b (cube (sub y2 y1))))
        (mul (mul y1 y2) (sub (mul (sub y2 y1) (sub (mul x1 (sq (sub x2 x1))) (sub (sq (sub y2 y1)) (mul (add x1 x2) (sq (sub x2 x1)))))) (mul y1 (cube (sub x2 x1))))) =
        add (mul (sub (add (sub (sub (add (sub (neg (mul b y1)) (mul (ofNat 2) (mul b y2))) (mul (ofNat 4) (mul b y2)))
                  (mul (cube x2) y1)) (mul (sq y1) y2)) (add (mul (ofNat 2) (mul (cube x2) y2)) (mul (ofNat 3) (mul y1 (sq y2)))))
                  (mul (ofNat 3) (cube y2))) (sub (sq y1) (add (cube x1) b)))
            (mul (add (sub (add (sub (mul b y1) (mul (ofNat 2) (mul b y2))) (mul (cube x1) y1)) (mul (ofNat 2) (mul (cube x1) y2))) (mul y1 (sq y2)))
                  (sub (sq y2) (add (cube x2) b))) :=
      ring_eq (env6 x1 y1 x2 y2 b zero)
        (((((v 3).mul (v 0)).sub ((v 1).mul (v 2))).cube.add ((v 4).mul ((v 3).sub (v 1)).cube)).sub
         (((v 1).mul (v 3)).mul ((((v 3).sub (v 1)).mul (((v 0).mul ((v 2).sub (v 0)).sq).sub (((v 3).sub (v 1)).sq.sub (((v 0).add (v 2)).mul ((v 2).sub (v 0)).sq)))).sub ((v 1).mul ((v 2).sub (v 0)).cube))))
        ((((((((((v 4).mul (v 1)).neg.sub ((cn 2).mul ((v 4).mul (v 3)))).add ((cn 4).mul ((v 4).mul (v 3)))).sub ((v 2).cube.mul (v 1))).sub ((v 1).sq.mul (v 3))).add (((cn 2).mul ((v 2).cube.mul (v 3))).add ((cn 3).mul ((v 1).mul (v 3).sq)))).sub ((cn 3).mul (v 3).cube)).mul ((v 1).sq.sub ((v 0).cube.add (v 4)))).add
         (((((((v 4).mul (v 1)).sub ((cn 2).mul ((v 4).mul (v 3)))).add ((v 0).cube.mul (v 1))).sub ((cn 2).mul ((v 0).cube.mul (v 3)))).add ((v 1).mul (v 3).sq)).mul ((v 3).sq.sub ((v 2).cube.add (v 4))))) rfl
    rw [h1, h2, sub_self, sub_self, mul_zero, mul_zero, zero_add] at hd
    exact eq_of_sub_zero hd

/-- Theorem 4 (Order-Free `[1/sqrt(-3)]` Cube-Root Law, `K_6` Primitive `6`-Torsion `T_6`, & `L_1` Relative Norm):
    (a) `(y + s_3 s)^3 = y(x^3 - 8 b) + 3 s_3 s x^3` for `s_3^2 = -3`, `s^2 = b`, `y^2 = x^3 + b`.
    (b) `T_6 = (2 u^2, -3 u^3)` lies on `E_b(K_6)` (`u^6 = b`) and tangent `L_1 = y + 2 u x - u^3` satisfies
        `N_{K_6/K_3}(L_1) = (y + 2 u x - u^3)(y - 2 u x + u^3) = x(x - 2 u^2)^2`. -/
theorem k6_sqrtm3_cuberoot_T6_and_L1_norm (x y b s3 s u : R)
    (hc : sq y = add (cube x) b) (hs3 : sq s3 = neg (ofNat 3)) (hs : sq s = b) (hu : sq (cube u) = b) :
    cube (add y (mul s3 s)) = add (mul y (sub (cube x) (mul (ofNat 8) b))) (mul (ofNat 3) (mul (mul s3 s) (cube x))) ∧
    sq (neg (mul (ofNat 3) (cube u))) = add (cube (mul (ofNat 2) (sq u))) b ∧
    mul (sub (add y (mul (ofNat 2) (mul u x))) (cube u)) (add (sub y (mul (ofNat 2) (mul u x))) (cube u)) =
      mul x (sq (sub x (mul (ofNat 2) (sq u)))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : cube (add y (mul s3 s)) = add (mul y (add (sq y) (mul (ofNat 3) (mul (sq s3) (sq s)))))
        (mul (mul s3 s) (add (mul (ofNat 3) (sq y)) (mul (sq s3) (sq s)))) :=
      ring_eq (env6 y s3 s zero zero zero) (((v 0).add ((v 1).mul (v 2))).cube)
        (((v 0).mul ((v 0).sq.add ((cn 3).mul ((v 1).sq.mul (v 2).sq)))).add (((v 1).mul (v 2)).mul (((cn 3).mul (v 0).sq).add ((v 1).sq.mul (v 2).sq)))) rfl
    rw [h1, hc, hs3, hs]
    exact ring_eq (env6 x y b s3 s zero)
      (((v 1).mul (((v 0).cube.add (v 2)).add ((cn 3).mul ((cn 3).neg.mul (v 2))))).add (((v 3).mul (v 4)).mul (((cn 3).mul ((v 0).cube.add (v 2))).add ((cn 3).neg.mul (v 2)))))
      (((v 1).mul ((v 0).cube.sub ((cn 8).mul (v 2)))).add ((cn 3).mul (((v 3).mul (v 4)).mul (v 0).cube))) rfl
  · rw [← hu]; exact ring_eq (env6 u zero zero zero zero zero) (((cn 3).mul (v 0).cube).neg.sq) ((((cn 2).mul (v 0).sq).cube).add (v 0).cube.sq) rfl
  · have h1 : mul (sub (add y (mul (ofNat 2) (mul u x))) (cube u)) (add (sub y (mul (ofNat 2) (mul u x))) (cube u)) =
        sub (sq y) (add (mul (ofNat 4) (mul (sq u) (sq x))) (sub (sq (cube u)) (mul (ofNat 4) (mul (sq (sq u)) x)))) :=
      ring_eq (env6 x y u zero zero zero)
        ((((v 1).add ((cn 2).mul ((v 2).mul (v 0)))).sub (v 2).cube).mul (((v 1).sub ((cn 2).mul ((v 2).mul (v 0)))).add (v 2).cube))
        ((v 1).sq.sub (((cn 4).mul ((v 2).sq.mul (v 0).sq)).add ((v 2).cube.sq.sub ((cn 4).mul ((v 2).sq.sq.mul (v 0)))))) rfl
    rw [h1, hc, hu]
    exact ring_eq (env6 x b u zero zero zero)
      (((v 0).cube.add (v 1)).sub (((cn 4).mul ((v 2).sq.mul (v 0).sq)).add ((v 1).sub ((cn 4).mul ((v 2).sq.sq.mul (v 0))))))
      ((v 0).mul ((v 0).sub ((cn 2).mul (v 2).sq)).sq) rfl

/-- Theorem 5 (1-Line `K_6` `psi_6`-Cauchy Relative Norm Factorization -> `(x(P_1 + P_2)^3 - 8 b)`):
    With `w = u^2` (`w^3 = b`), the cleared `K_6/K_3` norm of `psi_6(P_2) - psi_6(P_1)` satisfies
    `((x_1 y_2 - x_2 y_1) + 2(y_1 - y_2) w)^2 - 9 b(x_1 - x_2)^2 = (x_1 - 2w)(x_2 - 2w)(x_2 - x_1)^2 (x(P_1+P_2) - 2w)`. -/
theorem k6_psi6_cauchy_relative_norm_law (x1 y1 x2 y2 b w : R)
    (h1 : sq y1 = add (cube x1) b) (h2 : sq y2 = add (cube x2) b) (hw : cube w = b) :
    sub (sq (add (sub (mul x1 y2) (mul x2 y1)) (mul (ofNat 2) (mul (sub y1 y2) w)))) (mul (ofNat 9) (mul b (sq (sub x1 x2)))) =
    mul (mul (sub x1 (mul (ofNat 2) w)) (sub x2 (mul (ofNat 2) w)))
        (sub (sq (sub y2 y1)) (mul (add (add x1 x2) (mul (ofNat 2) w)) (sq (sub x2 x1)))) := by
  have hd : sub (sub (sq (add (sub (mul x1 y2) (mul x2 y1)) (mul (ofNat 2) (mul (sub y1 y2) w)))) (mul (ofNat 9) (mul b (sq (sub x1 x2)))))
      (mul (mul (sub x1 (mul (ofNat 2) w)) (sub x2 (mul (ofNat 2) w)))
           (sub (sq (sub y2 y1)) (mul (add (add x1 x2) (mul (ofNat 2) w)) (sq (sub x2 x1))))) =
      add (add (mul (mul (sub (mul (ofNat 2) w) x2) (sub x1 x2)) (sub (sq y1) (add (cube x1) b)))
               (mul (mul (sub x1 (mul (ofNat 2) w)) (sub x1 x2)) (sub (sq y2) (add (cube x2) b))))
          (mul (mul (ofNat 8) (sq (sub x1 x2))) (sub (cube w) b)) :=
    ring_eq (env6 x1 y1 x2 y2 b w)
      (((((((v 0).mul (v 3)).sub ((v 2).mul (v 1))).add ((cn 2).mul (((v 1).sub (v 3)).mul (v 5)))).sq).sub ((cn 9).mul ((v 4).mul ((v 0).sub (v 2)).sq))).sub
       ((((v 0).sub ((cn 2).mul (v 5))).mul ((v 2).sub ((cn 2).mul (v 5)))).mul (((v 3).sub (v 1)).sq.sub ((((v 0).add (v 2)).add ((cn 2).mul (v 5))).mul ((v 2).sub (v 0)).sq))))
      (((((((cn 2).mul (v 5)).sub (v 2)).mul ((v 0).sub (v 2))).mul ((v 1).sq.sub ((v 0).cube.add (v 4)))).add
        ((((v 0).sub ((cn 2).mul (v 5))).mul ((v 0).sub (v 2))).mul ((v 3).sq.sub ((v 2).cube.add (v 4))))).add
       (((cn 8).mul ((v 0).sub (v 2)).sq).mul ((v 5).cube.sub (v 4)))) rfl
  rw [h1, h2, hw, sub_self, sub_self, sub_self, mul_zero, mul_zero, mul_zero, zero_add, zero_add] at hd
  exact eq_of_sub_zero hd

end Engine
end CRing
end PaperXXXI.SixDescentCauchyNormsAndGM
