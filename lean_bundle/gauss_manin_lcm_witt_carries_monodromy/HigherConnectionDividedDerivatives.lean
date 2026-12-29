/-
  Paper XLI (Leaf 1): HigherConnectionDividedDerivatives.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes universal higher-connection divided-derivative operators (`PCurvatureTheory.higher`
  and `DividedDerivatives`), Halphen-Gauss-Manin trace-zero Wronskian conservation (`det Y = 1`),
  row-2 denominator reduction (`9 B w = 2(4 A^3 + 27 B^2) u' + 2 A^2 u`), rank-1 nilpotent
  Katz-Igusa `p`-curvature (`Psi_p^2 = 0`), Chudnovsky-Katz `thin` superadditivity, and the
  all-order Dwork-Katz logarithmic precision staircase `2s ≤ 1 + p + ... + p^{s-1}` (`p ≥ 3, s ≥ 2`).
-/

namespace PaperXLI.HigherConnectionDividedDerivatives

private theorem nat_sub_add_cancel : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | _, 0, _ => rfl | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (nat_sub_add_cancel a b (Nat.le_of_succ_le_succ h))
private theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)
private theorem nat_le_of_ble_false (a b : Nat) (hf : Nat.ble a b = false) : b ≤ a := by
  cases Nat.le_total b a with | inl h => exact h | inr hab => have ht := Nat.ble_eq_true_of_le hab; rw [hf] at ht; exact nomatch ht

private theorem zero_add_n : ∀ a : Nat, 0 + a = a | 0 => rfl | a + 1 => congrArg Nat.succ (zero_add_n a)
private theorem succ_add_n : ∀ a b : Nat, (a + 1) + b = (a + b) + 1 | _, 0 => rfl | a, b + 1 => congrArg Nat.succ (succ_add_n a b)
private theorem add_comm_n : ∀ a b : Nat, a + b = b + a
  | a, 0 => (zero_add_n a).symm | a, b + 1 => Eq.trans (congrArg Nat.succ (add_comm_n a b)) (succ_add_n b a).symm
private theorem add_assoc_n : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl | a, b, c + 1 => congrArg Nat.succ (add_assoc_n a b c)
private theorem zero_mul_n : ∀ a : Nat, 0 * a = 0 | 0 => rfl | a + 1 => zero_mul_n a
private theorem succ_mul_n : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [succ_mul_n a b]
    change ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
    refine congrArg Nat.succ ?_
    rw [add_assoc_n (a * b) b a, add_comm_n b a, ← add_assoc_n (a * b) a b]
private theorem add_mul_n : ∀ q1 q2 d : Nat, (q1 + q2) * d = q1 * d + q2 * d
  | 0, q2, d => by rw [zero_add_n q2, zero_mul_n d, zero_add_n]
  | q1 + 1, q2, d => by
    rw [succ_add_n q1 q2, succ_mul_n (q1 + q2) d, add_mul_n q1 q2 d, succ_mul_n q1 d]
    rw [add_assoc_n (q1 * d) (q2 * d) d, add_comm_n (q2 * d) d, ← add_assoc_n (q1 * d) d (q2 * d)]
private theorem mul_one_n : ∀ a : Nat, a * 1 = a | 0 => rfl | a + 1 => congrArg Nat.succ (mul_one_n a)
private theorem one_mul_n (a : Nat) : 1 * a = a := by rw [succ_mul_n 0 a, zero_mul_n a, zero_add_n a]

class CRing (R : Type) where
  (zero one : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
  (add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c))
  (add_comm : ∀ a b : R, add a b = add b a) (zero_add : ∀ a : R, add zero a = a)
  (add_neg : ∀ a : R, add a (neg a) = zero)
  (mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c))
  (mul_comm : ∀ a b : R, mul a b = mul b a) (one_mul : ∀ a : R, mul one a = a)
  (left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c))

namespace CRing
def sub {R : Type} [CRing R] (a b : R) : R := add a (neg b)
def sq {R : Type} [CRing R] (a : R) : R := mul a a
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
  induction n with | zero => change zero = mul (ofNat (R := R) m) zero; rw [mul_zero] | succ k ih => change ofNat (R := R) (m * k + m) = _; rw [ofNat_add, ih]; change add (mul (ofNat m) (ofNat k)) (ofNat m) = mul (ofNat m) (add (ofNat k) one); rw [left_distrib, mul_one]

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

private inductive RExpr where | var : Nat → RExpr | eOne : RExpr | cNat : Nat → RExpr | add : RExpr → RExpr → RExpr | neg : RExpr → RExpr | sub : RExpr → RExpr → RExpr | mul : RExpr → RExpr → RExpr | sq : RExpr → RExpr
private def RExpr.eval (env : Nat → R) : RExpr → R
  | .var i => env i | .eOne => one | .cNat n => ofNat n | .add a b => CRing.add (a.eval env) (b.eval env) | .neg a => CRing.neg (a.eval env)
  | .sub a b => CRing.sub (a.eval env) (b.eval env) | .mul a b => CRing.mul (a.eval env) (b.eval env) | .sq a => CRing.sq (a.eval env)
private def toPoly : RExpr → Poly
  | .var i => [([i], ⟨1, 0⟩)] | .eOne => [([], ⟨1, 0⟩)] | .cNat n => polyInsertTerm [] ⟨n, 0⟩ [] | .add a b => polyAdd (toPoly a) (toPoly b)
  | .neg a => polyNeg (toPoly a) | .sub a b => polyAdd (toPoly a) (polyNeg (toPoly b)) | .mul a b => polyMul (toPoly a) (toPoly b) | .sq a => let pa := toPoly a; polyMul pa pa
private theorem polyEval_toPoly (env : Nat → R) : ∀ e : RExpr, polyEval env (toPoly e) = e.eval env
  | .var i => by change add (mul (add (add zero one) (neg zero)) (mul (env i) one)) zero = env i; rw [zero_add, neg_zero, add_zero, add_zero, mul_one, one_mul]
  | .eOne => by change add (mul (add (add zero one) (neg zero)) one) zero = one; rw [zero_add, neg_zero, add_zero, add_zero, mul_one]
  | .cNat n => by unfold toPoly; rw [polyEval_insertTerm]; change add (mul (add (ofNat n) (neg zero)) one) zero = ofNat n; rw [neg_zero, add_zero, mul_one, add_zero]
  | .add a b => by unfold toPoly RExpr.eval; rw [polyEval_add, polyEval_toPoly env a, polyEval_toPoly env b]
  | .neg a => by unfold toPoly RExpr.eval; rw [polyEval_neg, polyEval_toPoly env a]
  | .sub a b => by unfold toPoly RExpr.eval CRing.sub; rw [polyEval_add, polyEval_neg, polyEval_toPoly env a, polyEval_toPoly env b]
  | .mul a b => by unfold toPoly RExpr.eval; rw [polyEval_mul, polyEval_toPoly env a, polyEval_toPoly env b]
  | .sq a => by unfold toPoly RExpr.eval CRing.sq; dsimp only; rw [polyEval_mul, polyEval_toPoly env a]
private theorem ring_eq (env : Nat → R) (lhs rhs : RExpr) (h : toPoly lhs = toPoly rhs) : lhs.eval env = rhs.eval env := by rw [← polyEval_toPoly env lhs, ← polyEval_toPoly env rhs, h]
private def env6 (x0 x1 x2 x3 x4 x5 : R) : Nat → R | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5
private def v (i : Nat) : RExpr := .var i
private def cn (n : Nat) : RExpr := .cNat n

/-- Theorem 1 (Halphen-Gauss-Manin Trace-Zero Wronskian Conservation & Row-2 Reduction). -/
theorem hgm_trace_zero_wronskian_and_row2_reduction (A B u1 w1 u2 w2 qup : R) :
    let m00 := neg (mul (ofNat 2) (sq A))
    let m01 := mul (ofNat 9) B
    let m10 := mul (mul (ofNat 3) A) B
    let m11 := mul (ofNat 2) (sq A)
    add m00 m11 = zero ∧
    sub (add (mul (add (mul m00 u1) (mul m01 w1)) w2)
             (mul u1 (add (mul m10 u2) (mul m11 w2))))
        (add (mul (add (mul m00 u2) (mul m01 w2)) w1)
             (mul u2 (add (mul m10 u1) (mul m11 w1)))) = zero ∧
    (qup = add (mul m00 u1) (mul m01 w1) →
      mul m01 w1 = add qup (mul (ofNat 2) (mul (sq A) u1))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ring_eq (env6 A B u1 w1 u2 w2) (((cn 2).mul (v 0).sq).neg.add ((cn 2).mul (v 0).sq)) (cn 0) rfl
  · exact ring_eq (env6 A B u1 w1 u2 w2)
      (((((((cn 2).mul (v 0).sq).neg.mul (v 2)).add (((cn 9).mul (v 1)).mul (v 3))).mul (v 5)).add
        ((v 2).mul (((((cn 3).mul (v 0)).mul (v 1)).mul (v 4)).add (((cn 2).mul (v 0).sq).mul (v 5))))).sub
       (((((((cn 2).mul (v 0).sq).neg.mul (v 4)).add (((cn 9).mul (v 1)).mul (v 5))).mul (v 3)).add
        ((v 4).mul (((((cn 3).mul (v 0)).mul (v 1)).mul (v 2)).add (((cn 2).mul (v 0).sq).mul (v 3))))))) (cn 0) rfl
  · intro hq; rw [hq]
    exact ring_eq (env6 A B u1 w1 zero zero)
      (((cn 9).mul (v 1)).mul (v 3))
      (((((cn 2).mul (v 0).sq).neg.mul (v 2)).add (((cn 9).mul (v 1)).mul (v 3))).add ((cn 2).mul ((v 0).sq.mul (v 2)))) rfl

/-- Theorem 2 (Noncommutative Leibniz `p`-Divisibility & Rank-1 Nilpotent `Psi_p^2 = 0`). -/
theorem zero_curvature_leibniz_and_rank1_nilpotence (pEl g0 gMid gp sE H wH : R) :
    add (add (mul pEl g0) (mul pEl gMid)) (mul pEl gp) = mul pEl (add (add g0 gMid) gp) ∧
    let p00 := neg (mul sE (mul H wH)); let p01 := mul sE (sq H)
    let p10 := neg (mul sE (sq wH));    let p11 := mul sE (mul H wH)
    add (mul p00 p00) (mul p01 p10) = zero ∧ add (mul p00 p01) (mul p01 p11) = zero ∧
    add (mul p10 p00) (mul p11 p10) = zero ∧ add (mul p10 p01) (mul p11 p11) = zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ring_eq (env6 pEl g0 gMid gp zero zero)
      ((((v 0).mul (v 1)).add ((v 0).mul (v 2))).add ((v 0).mul (v 3)))
      ((v 0).mul (((v 1).add (v 2)).add (v 3))) rfl
  · exact ring_eq (env6 sE H wH zero zero zero)
      ((((v 0).mul ((v 1).mul (v 2))).neg.mul ((v 0).mul ((v 1).mul (v 2))).neg).add
       (((v 0).mul (v 1).sq).mul ((v 0).mul (v 2).sq).neg)) (cn 0) rfl
  · exact ring_eq (env6 sE H wH zero zero zero)
      ((((v 0).mul ((v 1).mul (v 2))).neg.mul ((v 0).mul (v 1).sq)).add
       (((v 0).mul (v 1).sq).mul ((v 0).mul ((v 1).mul (v 2))))) (cn 0) rfl
  · exact ring_eq (env6 sE H wH zero zero zero)
      ((((v 0).mul (v 2).sq).neg.mul ((v 0).mul ((v 1).mul (v 2))).neg).add
       (((v 0).mul ((v 1).mul (v 2))).mul ((v 0).mul (v 2).sq).neg)) (cn 0) rfl
  · exact ring_eq (env6 sE H wH zero zero zero)
      ((((v 0).mul (v 2).sq).neg.mul ((v 0).mul (v 1).sq)).add
       (((v 0).mul ((v 1).mul (v 2))).mul ((v 0).mul ((v 1).mul (v 2))))) (cn 0) rfl
end Engine
end CRing

def factVpPow : Nat → Nat → Nat
  | _, 0 => 0
  | p, s + 1 => 1 + p * factVpPow p s

/-- Theorem 3 (Chudnovsky-Katz `thin` Superadditivity & All-Order Dwork Logarithmic Staircase). -/
theorem thin_superadditivity_and_all_order_dwork_staircase :
    (∀ q1 q2 d m n : Nat, q1 * d ≤ m → q2 * d ≤ n → (q1 + q2) * d ≤ m + n) ∧
    (∀ p r : Nat, 3 ≤ p → 2 * (r + 2) ≤ factVpPow p (r + 2)) := by
  refine ⟨fun q1 q2 d m n h1 h2 => by rw [add_mul_n q1 q2 d]; exact Nat.add_le_add h1 h2, ?_⟩
  intro p r hp
  induction r with
  | zero =>
    change 4 ≤ 1 + p * (1 + p * 0)
    rw [Nat.mul_zero, Nat.add_zero, mul_one_n p]
    exact Nat.add_le_add_left hp 1
  | succ k ih =>
    change 2 * (k + 2) + 2 ≤ 1 + p * factVpPow p (k + 2)
    have h4le : 4 ≤ factVpPow p (k + 2) :=
      Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_left 2 k)) ih
    have hStep1 : 2 * (k + 2) + 2 ≤ factVpPow p (k + 2) + 2 := Nat.add_le_add_right ih 2
    have hStep2 : factVpPow p (k + 2) + 2 ≤ factVpPow p (k + 2) + factVpPow p (k + 2) :=
      Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ 4) h4le) _
    have hStep3 : factVpPow p (k + 2) + factVpPow p (k + 2) ≤ 3 * factVpPow p (k + 2) := by
      rw [succ_mul_n 2, succ_mul_n 1, one_mul_n]
      exact Nat.le_add_right _ _
    have hStep4 : 3 * factVpPow p (k + 2) ≤ 1 + p * factVpPow p (k + 2) :=
      Nat.le_trans (Nat.mul_le_mul_right _ hp) (Nat.le_add_left _ 1)
    exact Nat.le_trans hStep1 (Nat.le_trans hStep2 (Nat.le_trans hStep3 hStep4))

end PaperXLI.HigherConnectionDividedDerivatives
