/-
  Paper XXXVI (Leaf 1): Universal Chebyshev-3 Belyi Cover, Q-Rational Doubling & [eta] Laws,
  Twisted Fermat-Hessian F_{p^2}^* Embedding, Rank-3 Bilinear Addition, & Semaev S_4^(a) Rank 8.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXVI.TwistedFermatHessianBilinear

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

/-- Theorem 1 (Universal Chebyshev-3 Belyi Cover & Q-Rational Doubling / `[eta]` Compatibility):
    Over any commutative ring `R`, for `t * ti = 1`, `s = t + ti`, `y^2 = x^3 + b`, `gamma^2 = b`,
    `t^3*(y+gamma) = -(y-gamma)`, `ti^3*(y-gamma) = -(y+gamma)`:
    (a) `x^3 * (s + 2) * (s - 1)^2 = -4*b` (universal Chebyshev-3 Belyi cover);
    (b) With `N2 = -(2*t^3 + 1)` and `D2 = t*(t^3 + 2)`, `N2^2 + D2^2 = t^4*(s^4 + 4*s - 6)` and
        `N2*D2 = -t^4*(2*s^3 - 6*s + 5)` (inducing `s([2]P) = -(s^4 + 4*s - 6)/(2*s^3 - 6*s + 5)`);
    (c) For `N_eta = s^3 - 3*s + 4` and `D_eta = s^3 - 3*s + 1`,
        `(N_eta + 2*D_eta)*(N_eta - D_eta)^2 = 27*(s + 2)*(s - 1)^2`. -/
theorem chebyshev3_belyi_and_universal_doubling_eta_s (x y b gamma t ti s : R)
    (hc : sq y = add (cube x) b) (hg : sq gamma = b) (hti : mul t ti = one) (hs : s = add t ti)
    (ht3 : mul (cube t) (add y gamma) = neg (sub y gamma)) (hti3 : mul (cube ti) (sub y gamma) = neg (add y gamma)) :
    mul (cube x) (mul (add s (ofNat 2)) (sq (sub s one))) = neg (mul (ofNat 4) b) ∧
    add (sq (neg (add (mul (ofNat 2) (cube t)) one))) (sq (mul t (add (cube t) (ofNat 2)))) = mul (sq (sq t)) (sub (add (sq (sq s)) (mul (ofNat 4) s)) (ofNat 6)) ∧
    mul (neg (add (mul (ofNat 2) (cube t)) one)) (mul t (add (cube t) (ofNat 2))) = neg (mul (sq (sq t)) (add (sub (mul (ofNat 2) (cube s)) (mul (ofNat 6) s)) (ofNat 5))) ∧
    mul (add (add (sub (cube s) (mul (ofNat 3) s)) (ofNat 4)) (mul (ofNat 2) (add (sub (cube s) (mul (ofNat 3) s)) one)))
        (sq (sub (add (sub (cube s) (mul (ofNat 3) s)) (ofNat 4)) (add (sub (cube s) (mul (ofNat 3) s)) one))) = mul (ofNat 27) (mul (add s (ofNat 2)) (sq (sub s one))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx3 : cube x = mul (add y gamma) (sub y gamma) := by
      have h1 : mul (add y gamma) (sub y gamma) = sub (sq y) (sq gamma) := ring_eq (env8 y gamma zero zero zero zero zero zero) (((v 0).add (v 1)).mul ((v 0).sub (v 1))) ((v 0).sq.sub (v 1).sq) rfl
      rw [h1, hc, hg]; exact ring_eq (env8 (cube x) b zero zero zero zero zero zero) (v 0) (((v 0).add (v 1)).sub (v 1)) rfl
    have hst : mul (add s (ofNat 2)) (sq (sub s one)) = add (add (cube t) (cube ti)) (ofNat 2) := by
      have h1 : mul (add s (ofNat 2)) (sq (sub s one)) = add (sub (cube s) (mul (ofNat 3) s)) (ofNat 2) := ring_eq (env8 s zero zero zero zero zero zero zero) (((v 0).add (cn 2)).mul ((v 0).sub c1).sq) (((v 0).cube.sub ((cn 3).mul (v 0))).add (cn 2)) rfl
      rw [h1, hs]
      have h2 : sub (cube (add t ti)) (mul (ofNat 3) (add t ti)) = add (add (cube t) (cube ti)) (mul (mul (ofNat 3) (sub (mul t ti) one)) (add t ti)) :=
        ring_eq (env8 t ti zero zero zero zero zero zero) (((v 0).add (v 1)).cube.sub ((cn 3).mul ((v 0).add (v 1)))) (((v 0).cube.add (v 1).cube).add (((cn 3).mul (((v 0).mul (v 1)).sub c1)).mul ((v 0).add (v 1)))) rfl
      rw [h2, hti]; exact ring_eq (env8 (cube t) (cube ti) t ti zero zero zero zero) (((v 0).add (v 1)).add (((cn 3).mul (c1.sub c1)).mul ((v 2).add (v 3))) |>.add (cn 2)) (((v 0).add (v 1)).add (cn 2)) rfl
    rw [hst]
    have hexp : mul (cube x) (add (add (cube t) (cube ti)) (ofNat 2)) = add (add (mul (sub y gamma) (mul (cube t) (add y gamma))) (mul (add y gamma) (mul (cube ti) (sub y gamma)))) (mul (ofNat 2) (cube x)) := by
      rw [hx3]; exact ring_eq (env8 y gamma (cube t) (cube ti) zero zero zero zero) ((((v 0).add (v 1)).mul ((v 0).sub (v 1))).mul (((v 2).add (v 3)).add (cn 2))) (((((v 0).sub (v 1)).mul ((v 2).mul ((v 0).add (v 1)))).add (((v 0).add (v 1)).mul ((v 3).mul ((v 0).sub (v 1))))).add ((cn 2).mul (((v 0).add (v 1)).mul ((v 0).sub (v 1))))) rfl
    rw [hexp, ht3, hti3]
    have hcomb : add (add (mul (sub y gamma) (neg (sub y gamma))) (mul (add y gamma) (neg (add y gamma)))) (mul (ofNat 2) (cube x)) = sub (mul (ofNat 2) (cube x)) (add (mul (ofNat 2) (sq y)) (mul (ofNat 2) (sq gamma))) :=
      ring_eq (env8 y gamma (cube x) zero zero zero zero zero) (((((v 0).sub (v 1)).mul ((v 0).sub (v 1)).neg).add (((v 0).add (v 1)).mul ((v 0).add (v 1)).neg)).add ((cn 2).mul (v 2))) (((cn 2).mul (v 2)).sub (((cn 2).mul (v 0).sq).add ((cn 2).mul (v 1).sq))) rfl
    rw [hcomb, hc, hg]; exact ring_eq (env8 (cube x) b zero zero zero zero zero zero) (((cn 2).mul (v 0)).sub (((cn 2).mul ((v 0).add (v 1))).add ((cn 2).mul (v 1)))) (((cn 4).mul (v 1)).neg) rfl
  · rw [hs]
    have hts : mul (sq (sq t)) (add t ti) = add (mul (sq (sq t)) t) (mul (cube t) (mul t ti)) :=
      ring_eq (env8 t ti zero zero zero zero zero zero) ((v 0).sq.sq.mul ((v 0).add (v 1))) (((v 0).sq.sq.mul (v 0)).add ((v 0).cube.mul ((v 0).mul (v 1)))) rfl
    have hts2 : mul (sq (sq t)) (sq (sq (add t ti))) =
        add (add (mul (sq (sq t)) (sq (sq t))) (mul (ofNat 4) (mul (sq (sq t)) (mul (cube t) ti))))
            (add (mul (ofNat 6) (mul (sq (sq t)) (mul (sq t) (sq ti)))) (add (mul (ofNat 4) (mul (sq (sq t)) (mul t (cube ti)))) (mul (sq (sq t)) (sq (sq ti))))) :=
      ring_eq (env8 t ti zero zero zero zero zero zero) ((v 0).sq.sq.mul ((v 0).add (v 1)).sq.sq)
        ((((v 0).sq.sq.mul (v 0).sq.sq).add ((cn 4).mul ((v 0).sq.sq.mul ((v 0).cube.mul (v 1))))).add (((cn 6).mul ((v 0).sq.sq.mul ((v 0).sq.mul (v 1).sq))).add (((cn 4).mul ((v 0).sq.sq.mul ((v 0).mul (v 1).cube))).add ((v 0).sq.sq.mul (v 1).sq.sq)))) rfl
    have h1 : mul (sq (sq t)) (mul (cube t) ti) = mul (sq (cube t)) (mul t ti) := ring_eq (env8 t ti zero zero zero zero zero zero) ((v 0).sq.sq.mul ((v 0).cube.mul (v 1))) ((v 0).cube.sq.mul ((v 0).mul (v 1))) rfl
    have h2 : mul (sq (sq t)) (mul (sq t) (sq ti)) = mul (sq (sq t)) (sq (mul t ti)) := ring_eq (env8 t ti zero zero zero zero zero zero) ((v 0).sq.sq.mul ((v 0).sq.mul (v 1).sq)) ((v 0).sq.sq.mul ((v 0).mul (v 1)).sq) rfl
    have h3 : mul (sq (sq t)) (mul t (cube ti)) = mul (sq t) (cube (mul t ti)) := ring_eq (env8 t ti zero zero zero zero zero zero) ((v 0).sq.sq.mul ((v 0).mul (v 1).cube)) ((v 0).sq.mul ((v 0).mul (v 1)).cube) rfl
    have h4 : mul (sq (sq t)) (sq (sq ti)) = sq (sq (mul t ti)) := ring_eq (env8 t ti zero zero zero zero zero zero) ((v 0).sq.sq.mul (v 1).sq.sq) ((v 0).mul (v 1)).sq.sq rfl
    have hlin : mul (sq (sq t)) (sub (add (sq (sq (add t ti))) (mul (ofNat 4) (add t ti))) (ofNat 6)) =
        sub (add (mul (sq (sq t)) (sq (sq (add t ti)))) (mul (ofNat 4) (mul (sq (sq t)) (add t ti)))) (mul (ofNat 6) (sq (sq t))) :=
      ring_eq (env8 (sq (sq t)) (sq (sq (add t ti))) (add t ti) zero zero zero zero zero) ((v 0).mul (((v 1).add ((cn 4).mul (v 2))).sub (cn 6))) ((((v 0).mul (v 1)).add ((cn 4).mul ((v 0).mul (v 2)))).sub ((cn 6).mul (v 0))) rfl
    rw [hlin, hts2, hts, h1, h2, h3, h4, hti]
    exact ring_eq (env8 t zero zero zero zero zero zero zero) ((((cn 2).mul (v 0).cube).add c1).neg.sq.add ((v 0).mul ((v 0).cube.add (cn 2))).sq)
      ((((((v 0).sq.sq.mul (v 0).sq.sq).add ((cn 4).mul ((v 0).cube.sq.mul c1))).add (((cn 6).mul ((v 0).sq.sq.mul c1.sq)).add (((cn 4).mul ((v 0).sq.mul c1.cube)).add c1.sq.sq))).add ((cn 4).mul (((v 0).sq.sq.mul (v 0)).add ((v 0).cube.mul c1)))).sub ((cn 6).mul (v 0).sq.sq)) rfl
  · rw [hs]
    have hcube : mul (sq (sq t)) (sub (mul (ofNat 2) (cube (add t ti))) (mul (ofNat 6) (add t ti))) =
        add (mul (ofNat 2) (mul (sq (sq t)) (cube t))) (mul (ofNat 2) (mul t (cube (mul t ti)))) := by
      have h1 : sub (mul (ofNat 2) (cube (add t ti))) (mul (ofNat 6) (add t ti)) =
          add (add (mul (ofNat 2) (cube t)) (mul (ofNat 2) (cube ti))) (mul (mul (ofNat 6) (sub (mul t ti) one)) (add t ti)) :=
        ring_eq (env8 t ti zero zero zero zero zero zero) (((cn 2).mul ((v 0).add (v 1)).cube).sub ((cn 6).mul ((v 0).add (v 1)))) ((((cn 2).mul (v 0).cube).add ((cn 2).mul (v 1).cube)).add (((cn 6).mul (((v 0).mul (v 1)).sub c1)).mul ((v 0).add (v 1)))) rfl
      rw [h1, hti]
      have h2 : mul (sq (sq t)) (add (add (mul (ofNat 2) (cube t)) (mul (ofNat 2) (cube ti))) (mul (mul (ofNat 6) (sub one one)) (add t ti))) =
          add (mul (ofNat 2) (mul (sq (sq t)) (cube t))) (mul (ofNat 2) (mul t (cube (mul t ti)))) :=
        ring_eq (env8 t ti zero zero zero zero zero zero) ((v 0).sq.sq.mul ((((cn 2).mul (v 0).cube).add ((cn 2).mul (v 1).cube)).add (((cn 6).mul (c1.sub c1)).mul ((v 0).add (v 1))))) (((cn 2).mul ((v 0).sq.sq.mul (v 0).cube)).add ((cn 2).mul ((v 0).mul ((v 0).mul (v 1)).cube))) rfl
      rw [h2, hti]
    have hlin : mul (sq (sq t)) (add (sub (mul (ofNat 2) (cube (add t ti))) (mul (ofNat 6) (add t ti))) (ofNat 5)) =
        add (mul (sq (sq t)) (sub (mul (ofNat 2) (cube (add t ti))) (mul (ofNat 6) (add t ti)))) (mul (ofNat 5) (sq (sq t))) :=
      ring_eq (env8 (sq (sq t)) (sub (mul (ofNat 2) (cube (add t ti))) (mul (ofNat 6) (add t ti))) zero zero zero zero zero zero) ((v 0).mul ((v 1).add (cn 5))) (((v 0).mul (v 1)).add ((cn 5).mul (v 0))) rfl
    rw [hlin, hcube, hti]
    exact ring_eq (env8 t zero zero zero zero zero zero zero) ((((cn 2).mul (v 0).cube).add c1).neg.mul ((v 0).mul ((v 0).cube.add (cn 2)))) (((((cn 2).mul ((v 0).sq.sq.mul (v 0).cube)).add ((cn 2).mul ((v 0).mul c1.cube))).add ((cn 5).mul (v 0).sq.sq)).neg) rfl
  · exact ring_eq (env8 s zero zero zero zero zero zero zero) (((((v 0).cube.sub ((cn 3).mul (v 0))).add (cn 4)).add ((cn 2).mul (((v 0).cube.sub ((cn 3).mul (v 0))).add c1))).mul ((((v 0).cube.sub ((cn 3).mul (v 0))).add (cn 4)).sub (((v 0).cube.sub ((cn 3).mul (v 0))).add c1)).sq) ((cn 27).mul (((v 0).add (cn 2)).mul ((v 0).sub c1).sq)) rfl

theorem twisted_fermat_cubic_and_norm_eta_bridge (x y b gamma eta : R) (hc : sq y = add (cube x) b) (hg : sq gamma = b) (he : sq eta = neg (ofNat 3)) :
    sub (cube (sub y (mul gamma eta))) (cube (add y (mul gamma eta))) = neg (mul (ofNat 6) (mul gamma (mul eta (cube x)))) ∧
    mul (sub y (mul gamma eta)) (add y (mul gamma eta)) = add (cube x) (mul (ofNat 4) b) := by
  constructor
  · have h1 : sub (cube (sub y (mul gamma eta))) (cube (add y (mul gamma eta))) = neg (mul (mul gamma eta) (add (mul (ofNat 6) (sq y)) (mul (ofNat 2) (mul (sq gamma) (sq eta))))) :=
      ring_eq (env8 y gamma eta zero zero zero zero zero) (((v 0).sub ((v 1).mul (v 2))).cube.sub ((v 0).add ((v 1).mul (v 2))).cube) ((((v 1).mul (v 2)).mul (((cn 6).mul (v 0).sq).add ((cn 2).mul ((v 1).sq.mul (v 2).sq)))).neg) rfl
    rw [h1, hc, hg, he]; exact ring_eq (env8 (cube x) b gamma eta zero zero zero zero) ((((v 2).mul (v 3)).mul (((cn 6).mul ((v 0).add (v 1))).add ((cn 2).mul ((v 1).mul (cn 3).neg)))).neg) (((cn 6).mul ((v 2).mul ((v 3).mul (v 0)))).neg) rfl
  · have h1 : mul (sub y (mul gamma eta)) (add y (mul gamma eta)) = sub (sq y) (mul (sq gamma) (sq eta)) :=
      ring_eq (env8 y gamma eta zero zero zero zero zero) (((v 0).sub ((v 1).mul (v 2))).mul ((v 0).add ((v 1).mul (v 2)))) ((v 0).sq.sub ((v 1).sq.mul (v 2).sq)) rfl
    rw [h1, hc, hg, he]; exact ring_eq (env8 (cube x) b zero zero zero zero zero zero) (((v 0).add (v 1)).sub ((v 1).mul (cn 3).neg)) ((v 0).add ((cn 4).mul (v 1))) rfl

theorem rank3_bilinear_addition_and_prod3_law (x1 x2 x3 lam nu b eta : R) (he1 : add (add x1 x2) x3 = sq lam)
    (he2 : add (add (mul x1 x2) (mul x2 x3)) (mul x3 x1) = neg (mul (ofNat 2) (mul lam nu))) (he3 : mul (mul x1 x2) x3 = sub (sq nu) b) (heta : sq eta = neg (ofNat 3)) :
    let y1 := add (mul lam x1) nu; let y2 := add (mul lam x2) nu; let y3 := add (mul lam x3) nu
    add (add (mul y1 y2) (mul y2 y3)) (mul y3 y1) = add (mul (ofNat 3) (mul (mul x1 x2) x3)) (mul (ofNat 3) b) ∧
    neg (add (mul eta (add (add (mul y1 y2) (mul y2 y3)) (mul y3 y1))) (mul (mul (sq eta) eta) b)) = neg (mul (ofNat 3) (mul eta (mul (mul x1 x2) x3))) := by
  dsimp only
  have hsum : add (add (mul (add (mul lam x1) nu) (add (mul lam x2) nu)) (mul (add (mul lam x2) nu) (add (mul lam x3) nu))) (mul (add (mul lam x3) nu) (add (mul lam x1) nu)) =
      add (add (mul (sq lam) (add (add (mul x1 x2) (mul x2 x3)) (mul x3 x1))) (mul (mul (ofNat 2) (mul lam nu)) (add (add x1 x2) x3))) (mul (ofNat 3) (sq nu)) :=
    ring_eq (env8 x1 x2 x3 lam nu zero zero zero) (((((v 3).mul (v 0)).add (v 4)).mul (((v 3).mul (v 1)).add (v 4))).add ((((v 3).mul (v 1)).add (v 4)).mul (((v 3).mul (v 2)).add (v 4))) |>.add ((((v 3).mul (v 2)).add (v 4)).mul (((v 3).mul (v 0)).add (v 4)))) ((((v 3).sq.mul ((((v 0).mul (v 1)).add ((v 1).mul (v 2))).add ((v 2).mul (v 0)))).add (((cn 2).mul ((v 3).mul (v 4))).mul (((v 0).add (v 1)).add (v 2)))).add ((cn 3).mul (v 4).sq)) rfl
  have h1 : add (add (mul (add (mul lam x1) nu) (add (mul lam x2) nu)) (mul (add (mul lam x2) nu) (add (mul lam x3) nu))) (mul (add (mul lam x3) nu) (add (mul lam x1) nu)) = add (mul (ofNat 3) (mul (mul x1 x2) x3)) (mul (ofNat 3) b) := by
    rw [hsum, he1, he2, he3]; exact ring_eq (env8 lam nu b zero zero zero zero zero) ((((v 0).sq.mul (((cn 2).mul ((v 0).mul (v 1))).neg)).add (((cn 2).mul ((v 0).mul (v 1))).mul (v 0).sq)).add ((cn 3).mul (v 1).sq)) (((cn 3).mul ((v 1).sq.sub (v 2))).add ((cn 3).mul (v 2))) rfl
  refine ⟨h1, ?_⟩; rw [h1, heta]; exact ring_eq (env8 (mul (mul x1 x2) x3) b eta zero zero zero zero zero) ((((v 2).mul (((cn 3).mul (v 0)).add ((cn 3).mul (v 1)))).add (((cn 3).neg.mul (v 2)).mul (v 1))).neg) (((cn 3).mul ((v 2).mul (v 0))).neg) rfl

theorem semaev4_a_rank8_and_anti_holomorphic_doubling (u0 u1 v0 v1 b A3 Ab3 c : R) (hcur : sub A3 Ab3 = c) :
    add (add (mul (ofNat 3) (mul (sq (sub u0 v0)) (add u1 v1))) (mul b (cube (add u1 v1)))) (mul (ofNat 1728) (cube (add (mul u0 v1) (mul u1 v0)))) =
      add (add (add (mul (cube u1) (add b (mul (ofNat 1728) (cube v0)))) (mul (mul (ofNat 3) (add (mul (ofNat 1728) (mul u0 (sq u1))) one)) (mul (sq v0) v1)))
               (add (mul (mul (ofNat 3) (mul (sq u0) u1)) (add (mul (ofNat 1728) (mul v0 (sq v1))) one)) (mul (add b (mul (ofNat 1728) (cube u0))) (cube v1))))
          (add (add (mul (mul (ofNat 3) u1) (add (sq v0) (mul b (sq v1)))) (mul (neg (mul (ofNat 6) u0)) (mul v0 v1)))
               (add (mul (neg (mul (ofNat 6) (mul u0 u1))) v0) (mul (mul (ofNat 3) (add (sq u0) (mul b (sq u1)))) v1))) ∧
    sub (mul Ab3 (cube (add A3 c))) (mul A3 (cube (sub Ab3 c))) = mul c (cube (sub (mul (ofNat 2) A3) c)) := by
  constructor
  · exact ring_eq (env8 u0 u1 v0 v1 b zero zero zero) (((((cn 3).mul (((v 0).sub (v 2)).sq.mul ((v 1).add (v 3)))).add ((v 4).mul ((v 1).add (v 3)).cube)).add ((cn 1728).mul (((v 0).mul (v 3)).add ((v 1).mul (v 2))).cube)))
      ((((((v 1).cube.mul ((v 4).add ((cn 1728).mul (v 2).cube))).add (((cn 3).mul (((cn 1728).mul ((v 0).mul (v 1).sq)).add c1)).mul ((v 2).sq.mul (v 3)))).add ((((cn 3).mul ((v 0).sq.mul (v 1))).mul (((cn 1728).mul ((v 2).mul (v 3).sq)).add c1)).add (((v 4).add ((cn 1728).mul (v 0).cube)).mul (v 3).cube))).add (((((cn 3).mul (v 1)).mul ((v 2).sq.add ((v 4).mul (v 3).sq))).add (((cn 6).mul (v 0)).neg.mul ((v 2).mul (v 3)))).add ((((cn 6).mul ((v 0).mul (v 1))).neg.mul (v 2)).add (((cn 3).mul ((v 0).sq.add ((v 4).mul (v 1).sq))).mul (v 3)))))) rfl
  · have hA : A3 = add Ab3 c := by have h := congrArg (add Ab3) hcur; have hL : add Ab3 (sub A3 Ab3) = A3 := ring_eq (env8 A3 Ab3 zero zero zero zero zero zero) ((v 1).add ((v 0).sub (v 1))) (v 0) rfl; rw [hL] at h; exact h
    rw [hA]; exact ring_eq (env8 Ab3 c zero zero zero zero zero zero) (((v 0).mul (((v 0).add (v 1)).add (v 1)).cube).sub (((v 0).add (v 1)).mul ((v 0).sub (v 1)).cube)) ((v 1).mul (((cn 2).mul ((v 0).add (v 1))).sub (v 1)).cube) rfl

end Engine
end CRing
end PaperXXXVI.TwistedFermatHessianBilinear
