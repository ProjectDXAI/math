/-
  Paper XXXI (Leaf 1): Coleman-Kedlaya Monsky-Washnitzer Reductions,
  Mazur-Tate Formal-Group Sigma Identities, and Cornacchia Frobenius Lifting.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXI.ColemanKedlayaMazurTate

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

/-- Theorem 1 (Kedlaya Vertical Reduction on `E_b : y^2 = x^3 + b`):
    Cleared-denominator exact differential identities for `d(x/y^m)` and `d(x^2/y^m)`
    driving Monsky-Washnitzer `H^1_{MW}(E_b / Z_p)` reduction (`dx/(2y^{m+2})` and `x dx/(2y^{m+2})`). -/
theorem kedlaya_vertical_reduction_omega0_omega1 (x y b m : R) (hc : sq y = add (cube x) b) :
    sub (mul (ofNat 2) (sq y)) (mul (ofNat 3) (mul m (cube x))) =
      add (mul (sub (ofNat 2) (mul (ofNat 3) m)) (sq y)) (mul (ofNat 3) (mul b m)) ∧
    sub (mul (ofNat 4) (mul x (sq y))) (mul (ofNat 3) (mul m (mul x (cube x)))) =
      add (mul (sub (ofNat 4) (mul (ofNat 3) m)) (mul x (sq y))) (mul (ofNat 3) (mul b (mul m x))) := by
  have hcb : cube x = sub (sq y) b := add_left_cancel (a := b) (by rw [add_comm b (cube x), ← hc, sub, add_comm (sq y) (neg b), ← add_assoc, add_neg, zero_add])
  rw [hcb]
  constructor
  · exact ring_eq (env6 y b m zero zero zero)
      (((cn 2).mul (v 0).sq).sub ((cn 3).mul ((v 2).mul ((v 0).sq.sub (v 1)))))
      ((((cn 2).sub ((cn 3).mul (v 2))).mul (v 0).sq).add ((cn 3).mul ((v 1).mul (v 2)))) rfl
  · exact ring_eq (env6 x y b m zero zero)
      (((cn 4).mul ((v 0).mul (v 1).sq)).sub ((cn 3).mul ((v 3).mul ((v 0).mul ((v 1).sq.sub (v 2))))))
      ((((cn 4).sub ((cn 3).mul (v 3))).mul ((v 0).mul (v 1).sq)).add ((cn 3).mul ((v 2).mul ((v 3).mul (v 0))))) rfl

/-- Theorem 2 (Kedlaya Horizontal Reduction & `Z_3`-CM Frobenius Diagonality):
    (a) `2 a y^2 + 3 x^3 = (2a + 3) x^3 + 2 a b` reduces `x^{a+2} dx/(2y)` to `x^{a-1} dx/(2y)`.
    (b) On `H^1_{MW}(E_b)` where `omega^*` acts by `(beta, beta^2)`, commutation with `M_F` forces
        `(beta - beta^2) m_{01} = 0` and `(beta^2 - beta) m_{10} = 0` (strict diagonality). -/
theorem kedlaya_horizontal_and_z3_diagonality (x y b a beta m01 m10 : R)
    (hc : sq y = add (cube x) b) (h01 : mul beta m01 = mul m01 (sq beta)) (h10 : mul (sq beta) m10 = mul m10 beta) :
    add (mul (mul (ofNat 2) a) (sq y)) (mul (ofNat 3) (cube x)) =
      add (mul (add (mul (ofNat 2) a) one) (cube x)) (add (mul (ofNat 2) (cube x)) (mul (mul (ofNat 2) a) b)) ∧
    mul (sub beta (sq beta)) m01 = zero ∧ mul (sub (sq beta) beta) m10 = zero := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]; exact ring_eq (env6 x b a zero zero zero)
      ((((cn 2).mul (v 2)).mul ((v 0).cube.add (v 1))).add ((cn 3).mul (v 0).cube))
      (((((cn 2).mul (v 2)).add c1).mul (v 0).cube).add (((cn 2).mul (v 0).cube).add (((cn 2).mul (v 2)).mul (v 1)))) rfl
  · have h : mul (sub beta (sq beta)) m01 = sub (mul beta m01) (mul m01 (sq beta)) :=
      ring_eq (env6 beta m01 zero zero zero zero) (((v 0).sub (v 0).sq).mul (v 1)) (((v 0).mul (v 1)).sub ((v 1).mul (v 0).sq)) rfl
    rw [h, h01]; exact add_neg _
  · have h : mul (sub (sq beta) beta) m10 = sub (mul (sq beta) m10) (mul m10 beta) :=
      ring_eq (env6 beta m10 zero zero zero zero) (((v 0).sq.sub (v 0)).mul (v 1)) (((v 0).sq.mul (v 1)).sub ((v 1).mul (v 0))) rfl
    rw [h, h10]; exact add_neg _

/-- Theorem 3 (`O(log n)` Coleman Chord-Slope Double-and-Add & `n`-Torsion Identity):
    For any odd map `Z` satisfying `Z(P + Q) = Z(P) + Z(Q) - lam(P, Q)`, accumulating
    `C(a + b) = C(a) + C(b) + lam([a]P, [b]P)` maintains `Z([k]P) = k*Z(P) - C(k)`, and
    at `k = n - 1` (`Z([n-1]P) = -Z(P)`) forces the exact formula `n * Z(P) = C_{n-2}(P)`. -/
theorem coleman_double_add_and_ntorsion_exact (zP zA zB zAB cA cB lam a b n cNm2 : R)
    (hA : zA = sub (mul a zP) cA) (hB : zB = sub (mul b zP) cB)
    (hcob : zAB = sub (add zA zB) lam) (hNm1 : neg zP = sub (mul (sub n one) zP) cNm2) :
    zAB = sub (mul (add a b) zP) (add (add cA cB) lam) ∧ mul n zP = cNm2 := by
  constructor
  · rw [hcob, hA, hB]
    exact ring_eq (env6 zP cA cB lam a b)
      (((((v 4).mul (v 0)).sub (v 1)).add (((v 5).mul (v 0)).sub (v 2))).sub (v 3))
      ((((v 4).add (v 5)).mul (v 0)).sub (((v 1).add (v 2)).add (v 3))) rfl
  · have h1 := congrArg (add (add zP cNm2)) hNm1
    have hL : add (add zP cNm2) (neg zP) = cNm2 :=
      ring_eq (env6 zP cNm2 zero zero zero zero) (((v 0).add (v 1)).add (v 0).neg) (v 1) rfl
    have hR : add (add zP cNm2) (sub (mul (sub n one) zP) cNm2) = mul n zP :=
      ring_eq (env6 zP cNm2 n zero zero zero) (((v 0).add (v 1)).add ((((v 2).sub c1).mul (v 0)).sub (v 1))) ((v 2).mul (v 0)) rfl
    rw [hL, hR] at h1; exact h1.symm

/-- Theorem 4 (Mazur-Tate Formal Differential `dx/(2y) = dt/(1 - 3 b w^2)`, `c_can = 0` by `Z_3`, and Truncated `s_1` Residual):
    (a) From `w = t^3 + b w^3` and `w'(1 - 3 b w^2) = 3 t^2`, `(t w' - w)(1 - 3 b w^2) = 2 w`.
    (b) `beta * c = c` with `beta^2 + beta + 1 = 0` forces `3 * c = 0` (`c_can = 0`).
    (c) Truncated `D(D(sigma_p)/sigma_p) + x(t)` residual at `u = t^6`:
        `(1 - 3 b u)(-1 + 5(6 s_1 - 3 b)u) + (1 - b u) = (30 s_1 - 13 b) u - 15 b(6 s_1 - 3 b) u^2`,
        so vanishing of the `u`-coefficient imposes `30 s_1 = 13 b` (`91` for `b = 7`). -/
theorem mazur_tate_differential_ccan_zero_and_s1 (t w wp b beta c u s1 : R)
    (hw : w = add (cube t) (mul b (cube w)))
    (hwp : mul wp (sub one (mul (ofNat 3) (mul b (sq w)))) = mul (ofNat 3) (sq t))
    (hb : add (sq beta) (add beta one) = zero) (hc : mul beta c = c) :
    mul (sub (mul t wp) w) (sub one (mul (ofNat 3) (mul b (sq w)))) = mul (ofNat 2) w ∧
    mul (ofNat 3) c = zero ∧
    add (mul (sub one (mul (ofNat 3) (mul b u)))
             (add (neg one) (mul (ofNat 5) (mul (sub (mul (ofNat 6) s1) (mul (ofNat 3) b)) u))))
        (sub one (mul b u)) =
      sub (mul (sub (mul (ofNat 30) s1) (mul (ofNat 13) b)) u)
          (mul (ofNat 15) (mul b (mul (sub (mul (ofNat 6) s1) (mul (ofNat 3) b)) (sq u)))) := by
  refine ⟨?_, ?_, ?_⟩
  · have ht3 : cube t = sub w (mul b (cube w)) := add_left_cancel (a := mul b (cube w)) (by rw [add_comm _ (cube t), ← hw, sub, add_comm w _, ← add_assoc, add_neg, zero_add])
    have hexp : mul (sub (mul t wp) w) (sub one (mul (ofNat 3) (mul b (sq w)))) =
        sub (mul t (mul wp (sub one (mul (ofNat 3) (mul b (sq w)))))) (mul w (sub one (mul (ofNat 3) (mul b (sq w))))) :=
      ring_eq (env6 t w wp b zero zero)
        ((((v 0).mul (v 2)).sub (v 1)).mul (c1.sub ((cn 3).mul ((v 3).mul (v 1).sq))))
        (((v 0).mul ((v 2).mul (c1.sub ((cn 3).mul ((v 3).mul (v 1).sq))))).sub ((v 1).mul (c1.sub ((cn 3).mul ((v 3).mul (v 1).sq))))) rfl
    rw [hexp, hwp]
    have h3t : mul t (mul (ofNat 3) (sq t)) = mul (ofNat 3) (cube t) :=
      ring_eq (env6 t zero zero zero zero zero) ((v 0).mul ((cn 3).mul (v 0).sq)) ((cn 3).mul (v 0).cube) rfl
    rw [h3t, ht3]
    exact ring_eq (env6 w b zero zero zero zero)
      (((cn 3).mul ((v 0).sub ((v 1).mul (v 0).cube))).sub ((v 0).mul (c1.sub ((cn 3).mul ((v 1).mul (v 0).sq)))))
      ((cn 2).mul (v 0)) rfl
  · have hb2c : mul (sq beta) c = c := by
      have h1 : mul (sq beta) c = mul beta (mul beta c) := ring_eq (env6 beta c zero zero zero zero) ((v 0).sq.mul (v 1)) ((v 0).mul ((v 0).mul (v 1))) rfl
      rw [h1, hc, hc]
    have hsum : mul (ofNat 3) c = mul (add (sq beta) (add beta one)) c := by
      have h1 : mul (add (sq beta) (add beta one)) c = add (mul (sq beta) c) (add (mul beta c) c) :=
        ring_eq (env6 beta c zero zero zero zero) (((v 0).sq.add ((v 0).add c1)).mul (v 1)) (((v 0).sq.mul (v 1)).add (((v 0).mul (v 1)).add (v 1))) rfl
      rw [h1, hb2c, hc]; exact ring_eq (env6 c zero zero zero zero zero) ((cn 3).mul (v 0)) ((v 0).add ((v 0).add (v 0))) rfl
    rw [hsum, hb, zero_mul]
  · exact ring_eq (env6 b u s1 zero zero zero)
      (((c1.sub ((cn 3).mul ((v 0).mul (v 1)))).mul
        (c1.neg.add ((cn 5).mul ((((cn 6).mul (v 2)).sub ((cn 3).mul (v 0))).mul (v 1))))).add
       (c1.sub ((v 0).mul (v 1))))
      (((((cn 30).mul (v 2)).sub ((cn 13).mul (v 0))).mul (v 1)).sub
       ((cn 15).mul ((v 0).mul ((((cn 6).mul (v 2)).sub ((cn 3).mul (v 0))).mul (v 1).sq)))) rfl

/-- Theorem 5 (Cornacchia Eisenstein Frobenius Norm, Trace, and Inseparable Contraction Factor):
    For `pi_p = a0 + a1 * omega` with `2*a0 - a1 = a_p` and `a1 = +- b_p`, `4 * (a0^2 - a0*a1 + a1^2) = a_p^2 + 3*b_p^2`,
    and the formal-group multiplier `a0 + a1*beta` times its conjugate `a0 + a1*beta^2` equals `a0^2 - a0*a1 + a1^2 = p`! -/
theorem cornacchia_eisenstein_frobenius_norm_and_contraction (a0 a1 beta : R)
    (hb : add (sq beta) (add beta one) = zero) :
    mul (ofNat 4) (add (sub (sq a0) (mul a0 a1)) (sq a1)) =
      add (sq (sub (mul (ofNat 2) a0) a1)) (mul (ofNat 3) (sq a1)) ∧
    mul (add a0 (mul a1 beta)) (add a0 (mul a1 (sq beta))) = add (sub (sq a0) (mul a0 a1)) (sq a1) := by
  constructor
  · exact ring_eq (env6 a0 a1 zero zero zero zero)
      ((cn 4).mul ((((v 0).sq).sub ((v 0).mul (v 1))).add (v 1).sq))
      ((((cn 2).mul (v 0)).sub (v 1)).sq.add ((cn 3).mul (v 1).sq)) rfl
  · have hb3 : cube beta = one := by
      have h : sub (cube beta) one = mul (sub beta one) (add (sq beta) (add beta one)) :=
        ring_eq (env6 beta zero zero zero zero zero) ((v 0).cube.sub c1) (((v 0).sub c1).mul ((v 0).sq.add ((v 0).add c1))) rfl
      rw [hb, mul_zero] at h
      exact add_left_cancel (a := neg one) (by rw [add_comm (neg one) (cube beta), ← sub, h, neg_add])
    have hb2 : sq beta = neg (add beta one) := add_left_cancel (a := add beta one) (by rw [add_comm (add beta one) (sq beta), hb, add_neg])
    have hexp : mul (add a0 (mul a1 beta)) (add a0 (mul a1 (sq beta))) =
        add (sq a0) (add (mul (mul a0 a1) (add beta (sq beta))) (mul (sq a1) (cube beta))) :=
      ring_eq (env6 a0 a1 beta zero zero zero)
        (((v 0).add ((v 1).mul (v 2))).mul ((v 0).add ((v 1).mul (v 2).sq)))
        ((v 0).sq.add ((((v 0).mul (v 1)).mul ((v 2).add (v 2).sq)).add ((v 1).sq.mul (v 2).cube))) rfl
    rw [hexp, hb3, hb2]
    exact ring_eq (env6 a0 a1 beta zero zero zero)
      ((v 0).sq.add ((((v 0).mul (v 1)).mul ((v 2).add ((v 2).add c1).neg)).add ((v 1).sq.mul c1)))
      (((v 0).sq.sub ((v 0).mul (v 1))).add (v 1).sq) rfl

end Engine
end CRing
end PaperXXXI.ColemanKedlayaMazurTate
