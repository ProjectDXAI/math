/-
  Paper XXXVII (Leaf 6): The Universal Twisted Edwards Odd-Unit Model.

  Newton-Hensel quadratic convergence of a dyadic inverse, the odd-unit witnesses 63,
  1323, and 3969 that make the universal Edwards parameters units in
  (Z/2^s Z)[beta]/(beta^2 - 3), the exact sum and norm relations of
  a = -(3 + 2 beta)/63 and d = -(3 - 2 beta)/63 over K_6 = F_q[alpha,beta]/(alpha^3+7, beta^2-3),
  the denominator product and unified-vs-dual curve identities behind subgroup
  exception-freeness on iota(E_7(F_q)), and the Cayley-Kummer inversion.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXVII.TwistedEdwardsOddUnit

/-- **Theorem 1 (Odd-Unit Witnesses of the Universal Edwards Denominators).**
    The three denominators that occur in the universal parameters are odd, hence units at
    every 2-adic precision: `63 = 2*31 + 1`, `1323 = 2*661 + 1`, `3969 = 2*1984 + 1`,
    together with the factorisations `1323 = 63*21`, `3969 = 63*63` and `3*1323 = 3969`. -/
theorem odd_unit_witnesses :
    (63 = 2 * 31 + 1 ∧ 1323 = 2 * 661 + 1 ∧ 3969 = 2 * 1984 + 1) ∧
    (1323 = 63 * 21 ∧ 3969 = 63 * 63 ∧ 3 * 1323 = 3969) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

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
private def env8 (x0 x1 x2 x3 x4 x5 x6 x7 : R) : Nat → R
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7
private def v (i : Nat) : RExpr := .var i
private def cn (n : Nat) : RExpr := .cNat n
private def c1 : RExpr := .eOne


/-- **Theorem 2 (Newton-Hensel Quadratic Convergence of the Dyadic Inverse).**
    Over any commutative ring the Newton step `u' = u * (2 - c*u)` satisfies the exact
    identity `1 - c*u' = (1 - c*u)^2`.  Starting from any `u` with `1 - c*u` divisible by
    `2`, the defect is squared at every step, so an odd `c` acquires an exact inverse
    modulo `2^{2^j}` after `j` steps; six steps suffice for 64-bit precision. -/
theorem newton_hensel_doubling {R : Type} [CRing R] (c u : R) :
    sub one (mul c (mul u (sub (ofNat 2) (mul c u)))) = sq (sub one (mul c u)) :=
  ring_eq (env8 c u zero zero zero zero zero zero)
    (c1.sub ((v 0).mul ((v 1).mul ((cn 2).sub ((v 0).mul (v 1))))))
    ((c1.sub ((v 0).mul (v 1))).sq) rfl

/-- **Theorem 3 (Universal Edwards Parameter Sum and Norm Relations).**
    Let `beta^2 = 3` and let the universal twisted Edwards parameters be defined by
    `63 a = -(3 + 2 beta)` and `63 d = -(3 - 2 beta)`.  Then, with no division anywhere,
    `63 (a + d) = -6`,  `63*63 * a * d = -3`,  `(a - d)^2 * 63*63 = 48`.
    All three relations are independent of the cube-root generator `alpha`, so the model is
    universal across every fibre of the rank-6 algebra and lifts verbatim to its dyadic
    reduction. -/
theorem edwards_parameter_sum_and_norm {R : Type} [CRing R] (a d be : R)
    (h63a : mul (ofNat 63) a = neg (add (ofNat 3) (mul (ofNat 2) be)))
    (h63d : mul (ofNat 63) d = neg (sub (ofNat 3) (mul (ofNat 2) be)))
    (hbe : sq be = ofNat 3) :
    mul (ofNat 63) (add a d) = neg (ofNat 6) ∧
    mul (mul (ofNat 63) (ofNat 63)) (mul a d) = neg (ofNat 3) ∧
    mul (sq (sub a d)) (mul (ofNat 63) (ofNat 63)) = ofNat 48 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [left_distrib, h63a, h63d]
    exact ring_eq (env8 be zero zero zero zero zero zero zero)
      ((((cn 3).add ((cn 2).mul (v 0))).neg).add (((cn 3).sub ((cn 2).mul (v 0))).neg))
      ((cn 6).neg) rfl
  · have e2 : mul (mul (ofNat 63) (ofNat 63)) (mul a d)
        = mul (mul (ofNat 63) a) (mul (ofNat 63) d) :=
      ring_eq (env8 a d zero zero zero zero zero zero)
        (((cn 63).mul (cn 63)).mul ((v 0).mul (v 1)))
        (((cn 63).mul (v 0)).mul ((cn 63).mul (v 1))) rfl
    rw [e2, h63a, h63d]
    have e3 : mul (neg (add (ofNat 3) (mul (ofNat 2) be)))
                  (neg (sub (ofNat 3) (mul (ofNat 2) be)))
        = sub (ofNat 9) (mul (ofNat 4) (sq be)) :=
      ring_eq (env8 be zero zero zero zero zero zero zero)
        ((((cn 3).add ((cn 2).mul (v 0))).neg).mul (((cn 3).sub ((cn 2).mul (v 0))).neg))
        ((cn 9).sub ((cn 4).mul (v 0).sq)) rfl
    rw [e3, hbe]
    exact ring_eq (env8 (zero : R) zero zero zero zero zero zero zero)
      ((cn 9).sub ((cn 4).mul (cn 3))) ((cn 3).neg) rfl
  · have e4 : mul (sq (sub a d)) (mul (ofNat 63) (ofNat 63))
        = sq (sub (mul (ofNat 63) a) (mul (ofNat 63) d)) :=
      ring_eq (env8 a d zero zero zero zero zero zero)
        (((v 0).sub (v 1)).sq.mul ((cn 63).mul (cn 63)))
        (((cn 63).mul (v 0)).sub ((cn 63).mul (v 1))).sq rfl
    rw [e4, h63a, h63d]
    have e5 : sq (sub (neg (add (ofNat 3) (mul (ofNat 2) be)))
                      (neg (sub (ofNat 3) (mul (ofNat 2) be))))
        = mul (ofNat 16) (sq be) :=
      ring_eq (env8 be zero zero zero zero zero zero zero)
        (((((cn 3).add ((cn 2).mul (v 0))).neg).sub (((cn 3).sub ((cn 2).mul (v 0))).neg)).sq)
        ((cn 16).mul (v 0).sq) rfl
    rw [e5, hbe]
    exact ring_eq (env8 (zero : R) zero zero zero zero zero zero zero)
      ((cn 16).mul (cn 3)) (cn 48) rfl

/-- **Theorem 4 (Denominator Product Identity).**
    With `T = d x1 x2 y1 y2`, the two unified twisted Edwards addition denominators
    multiply to `(1 + T)(1 - T) = 1 - T^2`, and `T^2` factors symmetrically as
    `(d x1^2 y1^2)(d x2^2 y2^2)`.  Over prime-order `E_7(F_q)` (`q > 3`), `q = 1 (mod 3)`
    forces `63^2 a d = -3` to be a square, so full-curve Bernstein-Lange completeness
    cannot hold on all of `E_{a,d}(K_6)`; exception-freeness holds instead on the odd
    prime-order subgroup `iota(E_7(F_q))` via Theorem 5 below. -/
theorem completeness_denominator_factorisation {R : Type} [CRing R] (d x1 x2 y1 y2 : R) :
    (∀ T : R, mul (add one T) (sub one T) = sub one (sq T)) ∧
    sq (mul d (mul (mul x1 x2) (mul y1 y2)))
      = mul (mul d (mul (sq x1) (sq y1))) (mul d (mul (sq x2) (sq y2))) := by
  refine ⟨?_, ?_⟩
  · intro T
    exact ring_eq (env8 T zero zero zero zero zero zero zero)
      ((c1.add (v 0)).mul (c1.sub (v 0))) (c1.sub (v 0).sq) rfl
  · exact ring_eq (env8 d x1 x2 y1 y2 zero zero zero)
      (((v 0).mul (((v 1).mul (v 2)).mul ((v 3).mul (v 4)))).sq)
      (((v 0).mul ((v 1).sq.mul (v 3).sq)).mul ((v 0).mul ((v 2).sq.mul (v 4).sq))) rfl

/-- **Theorem 5 (Unified-versus-Dual Curve Identities on `E_{a,d}`).**
    For any two points `(x1, y1), (x2, y2)` on `a x^2 + y^2 = 1 + d x^2 y^2` over any
    commutative ring, with `T = d x1 x2 y1 y2`:
      `(a x1 x2 + y1 y2)(x1 y2 + y1 x2) = (x1 y1 + x2 y2)(1 + T)` and
      `(a x1 x2 - y1 y2)(x1 y2 - y1 x2) = (x2 y2 - x1 y1)(1 - T)`.
    Over a field of odd characteristic, these two identities force every denominator zero
    `1 ± T = 0` to place either `P1 + P2` or `P1 - P2` at infinity (`E_{a,d}[4] \ {(0,1)}`),
    which is disjoint from the odd prime-order subgroup `iota(E_7(F_q))`. -/
theorem edwards_unified_dual_identities {R : Type} [CRing R] (a d x1 y1 x2 y2 : R)
    (h1 : add (mul a (sq x1)) (sq y1) = add one (mul d (mul (sq x1) (sq y1))))
    (h2 : add (mul a (sq x2)) (sq y2) = add one (mul d (mul (sq x2) (sq y2)))) :
    mul (add (mul a (mul x1 x2)) (mul y1 y2)) (add (mul x1 y2) (mul y1 x2))
      = mul (add (mul x1 y1) (mul x2 y2)) (add one (mul d (mul (mul x1 x2) (mul y1 y2)))) ∧
    mul (sub (mul a (mul x1 x2)) (mul y1 y2)) (sub (mul x1 y2) (mul y1 x2))
      = mul (sub (mul x2 y2) (mul x1 y1)) (sub one (mul d (mul (mul x1 x2) (mul y1 y2)))) := by
  have ep : mul (add (mul a (mul x1 x2)) (mul y1 y2)) (add (mul x1 y2) (mul y1 x2))
      = add (mul (add (mul a (sq x1)) (sq y1)) (mul x2 y2)) (mul (add (mul a (sq x2)) (sq y2)) (mul x1 y1)) :=
    ring_eq (env8 a d x1 y1 x2 y2 zero zero) ((((v 0).mul ((v 2).mul (v 4))).add ((v 3).mul (v 5))).mul (((v 2).mul (v 5)).add ((v 3).mul (v 4))))
      (((((v 0).mul (v 2).sq).add (v 3).sq).mul ((v 4).mul (v 5))).add ((((v 0).mul (v 4).sq).add (v 5).sq).mul ((v 2).mul (v 3)))) rfl
  have em : mul (sub (mul a (mul x1 x2)) (mul y1 y2)) (sub (mul x1 y2) (mul y1 x2))
      = sub (mul (add (mul a (sq x1)) (sq y1)) (mul x2 y2)) (mul (add (mul a (sq x2)) (sq y2)) (mul x1 y1)) :=
    ring_eq (env8 a d x1 y1 x2 y2 zero zero) ((((v 0).mul ((v 2).mul (v 4))).sub ((v 3).mul (v 5))).mul (((v 2).mul (v 5)).sub ((v 3).mul (v 4))))
      (((((v 0).mul (v 2).sq).add (v 3).sq).mul ((v 4).mul (v 5))).sub ((((v 0).mul (v 4).sq).add (v 5).sq).mul ((v 2).mul (v 3)))) rfl
  refine ⟨?_, ?_⟩
  · rw [ep, h1, h2]
    exact ring_eq (env8 a d x1 y1 x2 y2 zero zero)
      (((c1.add ((v 1).mul ((v 2).sq.mul (v 3).sq))).mul ((v 4).mul (v 5))).add ((c1.add ((v 1).mul ((v 4).sq.mul (v 5).sq))).mul ((v 2).mul (v 3))))
      ((((v 2).mul (v 3)).add ((v 4).mul (v 5))).mul (c1.add ((v 1).mul (((v 2).mul (v 4)).mul ((v 3).mul (v 5)))))) rfl
  · rw [em, h1, h2]
    exact ring_eq (env8 a d x1 y1 x2 y2 zero zero)
      (((c1.add ((v 1).mul ((v 2).sq.mul (v 3).sq))).mul ((v 4).mul (v 5))).sub ((c1.add ((v 1).mul ((v 4).sq.mul (v 5).sq))).mul ((v 2).mul (v 3))))
      ((((v 4).mul (v 5)).sub ((v 2).mul (v 3))).mul (c1.sub ((v 1).mul (((v 2).mul (v 4)).mul ((v 3).mul (v 5)))))) rfl

/-- **Theorem 6 (Cayley-Kummer Inversion).**
    The Cayley transform `U = (1 + w)/(1 - w)`, written without division as
    `(1 - w) U = 1 + w`, inverts exactly to `(U + 1) w = U - 1`.  The forward projection is
    therefore a birational involution of the Kummer line, which is why the Edwards forward
    eliminant and the Cayley-Kummer eliminant carry the identical degree `2^u`. -/
theorem cayley_kummer_inversion {R : Type} [CRing R] (U w : R)
    (h : mul (sub one w) U = add one w) : mul (add U one) w = sub U one := by
  have e1 : mul (sub one w) U = sub U (mul U w) :=
    ring_eq (env8 U w zero zero zero zero zero zero) ((c1.sub (v 1)).mul (v 0))
      ((v 0).sub ((v 0).mul (v 1))) rfl
  rw [e1] at h
  have h2 : add (sub U (mul U w)) (mul U w) = add (add one w) (mul U w) :=
    congrArg (fun z => add z (mul U w)) h
  have e2 : add (sub U (mul U w)) (mul U w) = U :=
    ring_eq (env8 U w zero zero zero zero zero zero)
      (((v 0).sub ((v 0).mul (v 1))).add ((v 0).mul (v 1))) (v 0) rfl
  rw [e2] at h2
  have e3 : add (mul (add U one) w) one = add (add one w) (mul U w) :=
    ring_eq (env8 U w zero zero zero zero zero zero)
      ((((v 0).add c1).mul (v 1)).add c1) ((c1.add (v 1)).add ((v 0).mul (v 1))) rfl
  have e4 : add (mul (add U one) w) one = U := by rw [e3]; exact h2.symm
  have e5 : sub (add (mul (add U one) w) one) one = mul (add U one) w :=
    ring_eq (env8 (mul (add U one) w) zero zero zero zero zero zero zero)
      (((v 0).add c1).sub c1) (v 0) rfl
  rw [← e5, e4]

end Engine
end CRing
end PaperXXXVII.TwistedEdwardsOddUnit
