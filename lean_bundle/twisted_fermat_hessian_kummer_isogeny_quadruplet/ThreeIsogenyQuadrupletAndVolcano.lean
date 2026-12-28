/-
  Paper XXXVI (Leaf 3): Half-Step 2-Isogeny (j = 54000), Cyclic 4-Isogeny Volcano Descent,
  Full F_p-Rational 3-Isogeny Quadruplet (j = -12288000), 4-Isogeny Trace Law, & Depth-2 Cyclic 9-Isogeny.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXVI.ThreeIsogenyQuadrupletAndVolcano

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

/-- Theorem 1 (Half-Step 2-Isogeny `phi_1 : E_b -> E'_{54000}`, Dual Composition, & Trace Law):
    With `y^2 = x^3 + b` and `alpha^3 = -b`:
    (a) Cleared curve preservation: `y^2*((x-a)^2 - 3*a^2)^2 = ((x*(x-a)+3*a^2)^3 - 15*a^2*(x*(x-a)+3*a^2)*(x-a)^2 + 22*b*(x-a)^3)*(x - a)`;
    (b) Cleared dual composition `phi_1_hat(phi_1(x)) = x([2]P)`: with `N1 = x*(x-a)+3*a^2`, `D1 = x-a`,
        `N1*(N1 + 2*a*D1) - 3*a^2*D1^2 = x*(x^3 - 8*b)` and `4*D1*(N1 + 2*a*D1) = 4*(x^3 + b)`;
    (c) Exact trace law `Tr(X(phi_1(P))) = 2*x + 4*x([2]P)`: cleared `3*x*(x^3 + b) - 9*b*x = 2*x*(x^3 + b) + x*(x^3 - 8*b)`. -/
theorem halfstep_2isog_curve_dual_and_trace (x y b a : R) (hc : sq y = add (cube x) b) (ha : cube a = neg b) :
    let d := sub x a; let N1 := add (mul x d) (mul (ofNat 3) (sq a))
    mul (sq y) (sq (sub (sq d) (mul (ofNat 3) (sq a)))) = mul (add (sub (cube N1) (mul (ofNat 15) (mul (sq a) (mul N1 (sq d))))) (mul (ofNat 22) (mul b (cube d)))) d ∧
    sub (mul N1 (add N1 (mul (ofNat 2) (mul a d)))) (mul (ofNat 3) (mul (sq a) (sq d))) = mul x (sub (cube x) (mul (ofNat 8) b)) ∧
    mul (ofNat 4) (mul d (add N1 (mul (ofNat 2) (mul a d)))) = mul (ofNat 4) (add (cube x) b) ∧
    sub (mul (ofNat 3) (mul x (add (cube x) b))) (mul (ofNat 9) (mul b x)) = add (mul (ofNat 2) (mul x (add (cube x) b))) (mul x (sub (cube x) (mul (ofNat 8) b))) := by
  dsimp only; have hb : b = neg (cube a) := by rw [ha, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc, hb]; exact ring_eq (env6 x a zero zero zero zero) (((v 0).cube.add (v 1).cube.neg).mul (((v 0).sub (v 1)).sq.sub ((cn 3).mul (v 1).sq)).sq) ((((((v 0).mul ((v 0).sub (v 1))).add ((cn 3).mul (v 1).sq)).cube.sub ((cn 15).mul ((v 1).sq.mul ((((v 0).mul ((v 0).sub (v 1))).add ((cn 3).mul (v 1).sq)).mul ((v 0).sub (v 1)).sq)))).add ((cn 22).mul ((v 1).cube.neg.mul ((v 0).sub (v 1)).cube))).mul ((v 0).sub (v 1))) rfl
  · rw [hb]; exact ring_eq (env6 x a zero zero zero zero) ((((((v 0).mul ((v 0).sub (v 1))).add ((cn 3).mul (v 1).sq)).mul ((((v 0).mul ((v 0).sub (v 1))).add ((cn 3).mul (v 1).sq)).add ((cn 2).mul ((v 1).mul ((v 0).sub (v 1)))))).sub ((cn 3).mul ((v 1).sq.mul ((v 0).sub (v 1)).sq)))) ((v 0).mul ((v 0).cube.sub ((cn 8).mul (v 1).cube.neg))) rfl
  · rw [hb]; exact ring_eq (env6 x a zero zero zero zero) ((cn 4).mul (((v 0).sub (v 1)).mul ((((v 0).mul ((v 0).sub (v 1))).add ((cn 3).mul (v 1).sq)).add ((cn 2).mul ((v 1).mul ((v 0).sub (v 1))))))) ((cn 4).mul ((v 0).cube.add (v 1).cube.neg)) rfl
  · exact ring_eq (env6 x b zero zero zero zero) (((cn 3).mul ((v 0).mul ((v 0).cube.add (v 1)))).sub ((cn 9).mul ((v 1).mul (v 0)))) (((cn 2).mul ((v 0).mul ((v 0).cube.add (v 1)))).add ((v 0).mul ((v 0).cube.sub ((cn 8).mul (v 1))))) rfl

theorem cyclic4_kernel_and_volcano_j_invariants (b a delta x3 : R) (ha : cube a = neg b) (hd : sq delta = ofNat 3) (hx3 : cube x3 = neg (mul (ofNat 4) b)) :
    add (sub (cube (mul a (add one (mul (ofNat 2) delta)))) (mul (ofNat 15) (mul (sq a) (mul a (add one (mul (ofNat 2) delta)))))) (mul (ofNat 22) b) = zero ∧
    mul (ofNat 1728) (mul (ofNat 4) (cube (neg (mul (ofNat 15) (sq a))))) = mul (ofNat 54000) (add (mul (ofNat 4) (cube (neg (mul (ofNat 15) (sq a))))) (mul (ofNat 27) (sq (mul (ofNat 22) b)))) ∧
    mul (ofNat 1728) (mul (ofNat 4) (cube (neg (mul (ofNat 30) (sq x3))))) = mul (neg (ofNat 12288000)) (add (mul (ofNat 4) (cube (neg (mul (ofNat 30) (sq x3))))) (mul (ofNat 27) (sq (mul (ofNat 253) b)))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : add (sub (cube (mul a (add one (mul (ofNat 2) delta)))) (mul (ofNat 15) (mul (sq a) (mul a (add one (mul (ofNat 2) delta)))))) (mul (ofNat 22) b) =
        add (mul (cube a) (sub (add (add one (mul (ofNat 6) delta)) (add (mul (ofNat 12) (sq delta)) (mul (ofNat 8) (mul (sq delta) delta)))) (add (ofNat 15) (mul (ofNat 30) delta)))) (mul (ofNat 22) b) :=
      ring_eq (env6 a delta b zero zero zero) (((((v 0).mul (c1.add ((cn 2).mul (v 1)))).cube.sub ((cn 15).mul ((v 0).sq.mul ((v 0).mul (c1.add ((cn 2).mul (v 1))))))).add ((cn 22).mul (v 2)))) (((v 0).cube.mul (((c1.add ((cn 6).mul (v 1))).add (((cn 12).mul (v 1).sq).add ((cn 8).mul ((v 1).sq.mul (v 1))))).sub ((cn 15).add ((cn 30).mul (v 1))))).add ((cn 22).mul (v 2))) rfl
    rw [h1, hd, ha]; exact ring_eq (env6 b delta zero zero zero zero) (((v 0).neg.mul (((c1.add ((cn 6).mul (v 1))).add (((cn 12).mul (cn 3)).add ((cn 8).mul ((cn 3).mul (v 1))))).sub ((cn 15).add ((cn 30).mul (v 1))))).add ((cn 22).mul (v 0))) (cn 0) rfl
  · have hsq : cube (sq a) = sq (cube a) := ring_eq (env6 a zero zero zero zero zero) (v 0).sq.cube (v 0).cube.sq rfl
    have h6 : cube (neg (mul (ofNat 15) (sq a))) = mul (neg (ofNat 3375)) (sq (cube a)) := by rw [← hsq]; exact ring_eq (env6 (sq a) zero zero zero zero zero) ((cn 15).mul (v 0)).neg.cube ((cn 3375).neg.mul (v 0).cube) rfl
    rw [h6, ha]; exact ring_eq (env6 b zero zero zero zero zero) ((cn 1728).mul ((cn 4).mul ((cn 3375).neg.mul (v 0).neg.sq))) ((cn 54000).mul (((cn 4).mul ((cn 3375).neg.mul (v 0).neg.sq)).add ((cn 27).mul ((cn 22).mul (v 0)).sq))) rfl
  · have hsq : cube (sq x3) = sq (cube x3) := ring_eq (env6 x3 zero zero zero zero zero) (v 0).sq.cube (v 0).cube.sq rfl
    have h6 : cube (neg (mul (ofNat 30) (sq x3))) = mul (neg (ofNat 27000)) (sq (cube x3)) := by rw [← hsq]; exact ring_eq (env6 (sq x3) zero zero zero zero zero) ((cn 30).mul (v 0)).neg.cube ((cn 27000).neg.mul (v 0).cube) rfl
    rw [h6, hx3]; exact ring_eq (env6 b zero zero zero zero zero) ((cn 1728).mul ((cn 4).mul ((cn 27000).neg.mul ((cn 4).mul (v 0)).neg.sq))) ((cn 12288000).neg.mul (((cn 4).mul ((cn 27000).neg.mul ((cn 4).mul (v 0)).neg.sq)).add ((cn 27).mul ((cn 253).mul (v 0)).sq))) rfl

theorem three_isogeny_curve_and_four_isogeny_trace (x y b x3 : R) (hc : sq y = add (cube x) b) (hx3 : cube x3 = neg (mul (ofNat 4) b)) :
    let d := sub x x3; let Xn := sub (add (mul x (sq d)) (mul (ofNat 6) (mul (sq x3) d))) (mul (ofNat 12) b); let Yf := add (sub (cube d) (mul (ofNat 6) (mul (sq x3) d))) (mul (ofNat 24) b)
    mul (sq y) (sq Yf) = add (sub (cube Xn) (mul (ofNat 30) (mul (sq x3) (mul Xn (sq (sq d)))))) (mul (ofNat 253) (mul b (sq (cube d)))) ∧
    let U := add (cube x) (mul (ofNat 4) b)
    mul (sq x) (sub (sub (mul (ofNat 3) (mul x (sq U))) (mul (ofNat 72) (mul b (mul x U)))) (mul (ofNat 12) (mul b (sub (mul (ofNat 3) (sq (sq x))) (mul (ofNat 24) (mul b x)))))) =
      sub (add (mul (ofNat 12) (mul (cube x) (sq U))) (neg (cube U))) (mul (ofNat 8) (mul (add (cube x) b) (sub (add (sq (cube x)) (mul (ofNat 20) (mul b (cube x)))) (mul (ofNat 8) (sq b))))) := by
  dsimp only; constructor
  · rw [hc]; have hzero : add (cube x3) (mul (ofNat 4) b) = zero := by rw [hx3, neg_add]
    have hdiff : sub (mul (add (cube x) b) (sq (add (sub (cube (sub x x3)) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 24) b))))
                     (add (sub (cube (sub (add (mul x (sq (sub x x3))) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 12) b)))
                               (mul (ofNat 30) (mul (sq x3) (mul (sub (add (mul x (sq (sub x x3))) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 12) b)) (sq (sq (sub x x3)))))))
                          (mul (ofNat 253) (mul b (sq (cube (sub x x3)))))) =
        mul (add (cube x3) (mul (ofNat 4) b)) (add (add (add (mul (ofNat 576) (sq b)) (mul (ofNat 48) (mul b (cube x)))) (add (mul (ofNat 180) (mul b (mul (sq x) x3))) (neg (mul (ofNat 792) (mul b (mul x (sq x3))))))) (add (add (mul (ofNat 564) (mul b (cube x3))) (neg (mul (ofNat 42) (sq (cube x))))) (add (add (mul (ofNat 306) (mul (sq (sq x)) (mul x x3))) (neg (mul (ofNat 912) (mul (sq (sq x)) (sq x3))))) (add (add (mul (ofNat 1320) (mul (cube x) (cube x3))) (neg (mul (ofNat 882) (mul (sq x) (sq (sq x3)))))) (add (mul (ofNat 174) (mul x (mul (sq (sq x3)) x3))) (mul (ofNat 36) (sq (cube x3)))))))) :=
      ring_eq (env6 x x3 b zero zero zero) ((((v 0).cube.add (v 2)).mul ((((v 0).sub (v 1)).cube.sub ((cn 6).mul ((v 1).sq.mul ((v 0).sub (v 1))))).add ((cn 24).mul (v 2))).sq).sub (((((((v 0).mul ((v 0).sub (v 1)).sq).add ((cn 6).mul ((v 1).sq.mul ((v 0).sub (v 1))))).sub ((cn 12).mul (v 2))).cube.sub ((cn 30).mul ((v 1).sq.mul (((((v 0).mul ((v 0).sub (v 1)).sq).add ((cn 6).mul ((v 1).sq.mul ((v 0).sub (v 1))))).sub ((cn 12).mul (v 2))).mul ((v 0).sub (v 1)).sq.sq)))).add ((cn 253).mul ((v 2).mul ((v 0).sub (v 1)).cube.sq)))))
        (((v 1).cube.add ((cn 4).mul (v 2))).mul (((((cn 576).mul (v 2).sq).add ((cn 48).mul ((v 2).mul (v 0).cube))).add (((cn 180).mul ((v 2).mul ((v 0).sq.mul (v 1)))).add ((cn 792).mul ((v 2).mul ((v 0).mul (v 1).sq))).neg)).add (((((cn 564).mul ((v 2).mul (v 1).cube)).add ((cn 42).mul (v 0).cube.sq).neg).add ((((cn 306).mul ((v 0).sq.sq.mul ((v 0).mul (v 1)))).add ((cn 912).mul ((v 0).sq.sq.mul (v 1).sq)).neg).add ((((cn 1320).mul ((v 0).cube.mul (v 1).cube)).add ((cn 882).mul ((v 0).sq.mul (v 1).sq.sq)).neg).add (((cn 174).mul ((v 0).mul ((v 1).sq.sq.mul (v 1)))).add ((cn 36).mul (v 1).cube.sq)))))))) rfl
    rw [hzero, zero_mul] at hdiff
    have hfin := congrArg (add (add (sub (cube (sub (add (mul x (sq (sub x x3))) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 12) b))) (mul (ofNat 30) (mul (sq x3) (mul (sub (add (mul x (sq (sub x x3))) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 12) b)) (sq (sq (sub x x3))))))) (mul (ofNat 253) (mul b (sq (cube (sub x x3))))))) hdiff
    rw [add_zero] at hfin
    have hL : add (add (sub (cube (sub (add (mul x (sq (sub x x3))) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 12) b))) (mul (ofNat 30) (mul (sq x3) (mul (sub (add (mul x (sq (sub x x3))) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 12) b)) (sq (sq (sub x x3))))))) (mul (ofNat 253) (mul b (sq (cube (sub x x3)))))) (sub (mul (add (cube x) b) (sq (add (sub (cube (sub x x3)) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 24) b)))) (add (sub (cube (sub (add (mul x (sq (sub x x3))) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 12) b))) (mul (ofNat 30) (mul (sq x3) (mul (sub (add (mul x (sq (sub x x3))) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 12) b)) (sq (sq (sub x x3))))))) (mul (ofNat 253) (mul b (sq (cube (sub x x3))))))) = mul (add (cube x) b) (sq (add (sub (cube (sub x x3)) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 24) b))) :=
      ring_eq (env6 (mul (add (cube x) b) (sq (add (sub (cube (sub x x3)) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 24) b)))) (add (sub (cube (sub (add (mul x (sq (sub x x3))) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 12) b))) (mul (ofNat 30) (mul (sq x3) (mul (sub (add (mul x (sq (sub x x3))) (mul (ofNat 6) (mul (sq x3) (sub x x3)))) (mul (ofNat 12) b)) (sq (sq (sub x x3))))))) (mul (ofNat 253) (mul b (sq (cube (sub x x3)))))) zero zero zero zero) ((v 1).add ((v 0).sub (v 1))) (v 0) rfl
    rw [hL] at hfin; exact hfin
  · exact ring_eq (env6 x b zero zero zero zero) ((v 0).sq.mul (((((cn 3).mul ((v 0).mul ((v 0).cube.add ((cn 4).mul (v 1))).sq)).sub ((cn 72).mul ((v 1).mul ((v 0).mul ((v 0).cube.add ((cn 4).mul (v 1))))))).sub ((cn 12).mul ((v 1).mul (((cn 3).mul (v 0).sq.sq).sub ((cn 24).mul ((v 1).mul (v 0))))))))) (((((cn 12).mul ((v 0).cube.mul ((v 0).cube.add ((cn 4).mul (v 1))).sq)).add ((v 0).cube.add ((cn 4).mul (v 1))).cube.neg).sub ((cn 8).mul (((v 0).cube.add (v 1)).mul (((v 0).cube.sq.add ((cn 20).mul ((v 1).mul (v 0).cube))).sub ((cn 8).mul (v 1).sq)))))) rfl

theorem depth2_cyclic9_cubic_and_cardano_root (X x3 b theta : R) (hx3 : cube x3 = neg (mul (ofNat 4) b)) (hth : cube theta = ofNat 3) :
    let A1 := neg (mul (ofNat 30) (sq x3)); let B1 := mul (ofNat 253) b
    add (sub (add (mul (ofNat 3) (sq (sq X))) (mul (ofNat 6) (mul A1 (sq X)))) (sq A1)) (mul (ofNat 12) (mul B1 X)) =
      mul (ofNat 3) (mul (add X (mul (ofNat 3) x3)) (sub (sub (sub (cube X) (mul (ofNat 3) (mul x3 (sq X)))) (mul (ofNat 51) (mul (sq x3) X))) (mul (ofNat 100) (cube x3)))) ∧
    let W := add one (add (mul (ofNat 3) theta) (mul (ofNat 2) (sq theta)))
    sub (sub (sub (cube W) (mul (ofNat 3) (sq W))) (mul (ofNat 51) W)) (ofNat 100) = zero := by
  dsimp only; constructor
  · have h12b : mul (ofNat 12) (mul (ofNat 253) b) = mul (neg (ofNat 759)) (cube x3) := by
      have h : mul (ofNat 12) (mul (ofNat 253) b) = mul (ofNat 759) (mul (ofNat 4) b) := ring_eq (env6 b zero zero zero zero zero) ((cn 12).mul ((cn 253).mul (v 0))) ((cn 759).mul ((cn 4).mul (v 0))) rfl
      rw [h]; have h4b : mul (ofNat 4) b = neg (cube x3) := by rw [hx3, neg_neg]
      rw [h4b]; exact ring_eq (env6 (cube x3) zero zero zero zero zero) ((cn 759).mul (v 0).neg) ((cn 759).neg.mul (v 0)) rfl
    have hmul : mul (ofNat 12) (mul (mul (ofNat 253) b) X) = mul (mul (ofNat 12) (mul (ofNat 253) b)) X := ring_eq (env6 b X zero zero zero zero) ((cn 12).mul (((cn 253).mul (v 0)).mul (v 1))) (((cn 12).mul ((cn 253).mul (v 0))).mul (v 1)) rfl
    rw [hmul, h12b]; exact ring_eq (env6 X x3 zero zero zero zero) (((((cn 3).mul (v 0).sq.sq).add ((cn 6).mul (((cn 30).mul (v 1).sq).neg.mul (v 0).sq))).sub ((cn 30).mul (v 1).sq).neg.sq).add (((cn 759).neg.mul (v 1).cube).mul (v 0))) ((cn 3).mul (((v 0).add ((cn 3).mul (v 1))).mul ((((v 0).cube.sub ((cn 3).mul ((v 1).mul (v 0).sq))).sub ((cn 51).mul ((v 1).sq.mul (v 0)))).sub ((cn 100).mul (v 1).cube)))) rfl
  · have h1 : sub (sub (sub (cube (add one (add (mul (ofNat 3) theta) (mul (ofNat 2) (sq theta))))) (mul (ofNat 3) (sq (add one (add (mul (ofNat 3) theta) (mul (ofNat 2) (sq theta))))))) (mul (ofNat 51) (add one (add (mul (ofNat 3) theta) (mul (ofNat 2) (sq theta)))))) (ofNat 100) =
        mul (sub (cube theta) (ofNat 3)) (add (add (mul (ofNat 8) (cube theta)) (mul (ofNat 36) (sq theta))) (add (mul (ofNat 54) theta) (ofNat 51))) :=
      ring_eq (env6 theta zero zero zero zero zero) ((((c1.add (((cn 3).mul (v 0)).add ((cn 2).mul (v 0).sq))).cube.sub ((cn 3).mul (c1.add (((cn 3).mul (v 0)).add ((cn 2).mul (v 0).sq))).sq)).sub ((cn 51).mul (c1.add (((cn 3).mul (v 0)).add ((cn 2).mul (v 0).sq))))).sub (cn 100)) (((v 0).cube.sub (cn 3)).mul (((((cn 8).mul (v 0).cube).add ((cn 36).mul (v 0).sq)).add (((cn 54).mul (v 0)).add (cn 51))))) rfl
    rw [h1, hth]; exact ring_eq (env6 theta zero zero zero zero zero) (((cn 3).sub (cn 3)).mul (((((cn 8).mul (cn 3)).add ((cn 36).mul (v 0).sq)).add (((cn 54).mul (v 0)).add (cn 51))))) (cn 0) rfl

end Engine
end CRing
end PaperXXXVI.ThreeIsogenyQuadrupletAndVolcano
