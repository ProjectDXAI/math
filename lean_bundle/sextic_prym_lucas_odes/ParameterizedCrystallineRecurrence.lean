/-
  Paper XXIV Leaf 6: Leibniz Power Law and Complete Parameterized 2x2 Cardano-Lucas Differential
  System for (A_+, A_-) and (B_+, B_-) at All k >= 1 over Arbitrary Differential Rings.
  Standalone zero-import Lean 4.37.1 module; literal empty axiom footprint ([]).
-/

namespace SexticPrymLucas.ParameterizedCrystallineRecurrence

private theorem nat_sub_add_cancel : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | _, 0, _ => rfl | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (nat_sub_add_cancel a b (Nat.le_of_succ_le_succ h))
private theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)
private theorem nat_le_of_ble_eq_false (a b : Nat) (hf : Nat.ble a b = false) : b ≤ a := by
  cases Nat.le_total b a with | inl h => exact h | inr hab => have ht := Nat.ble_eq_true_of_le hab; rw [hf] at ht; exact nomatch ht

class CDiffRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  deriv : R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  deriv_one : deriv one = zero
  deriv_add : ∀ a b : R, deriv (add a b) = add (deriv a) (deriv b)
  deriv_mul : ∀ a b : R, deriv (mul a b) = add (mul (deriv a) b) (mul a (deriv b))

namespace CDiffRing
def sub {R : Type} [CDiffRing R] (a b : R) : R := add a (neg b)
def sq {R : Type} [CDiffRing R] (a : R) : R := mul a a
def ofNat {R : Type} [CDiffRing R] : Nat → R | 0 => zero | n + 1 => add (ofNat n) one
def pow {R : Type} [CDiffRing R] (x : R) : Nat → R | 0 => one | m + 1 => mul x (pow x m)

section Engine
variable {R : Type} [CDiffRing R]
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
private theorem neg_add_rev (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  refine add_left_cancel (a := add a b) ?_; rw [add_neg]
  calc zero = add a (neg a) := (add_neg a).symm
    _ = add a (add (add b (neg b)) (neg a)) := by rw [add_neg b, zero_add]
    _ = add (add a b) (add (neg a) (neg b)) := by rw [add_assoc b (neg b) (neg a), ← add_assoc a b _, add_comm (neg b) (neg a)]
private theorem add_swap_mid (a b c d : R) : add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc a b (add c d), ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc a c _]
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
  | true =>
    unfold SInt.eval sub; change add (ofNat (c.pos - c.neg)) (neg zero) = add (ofNat c.pos) (neg (ofNat c.neg)); rw [neg_zero, add_zero]
    have h1 : ofNat (R := R) c.pos = add (ofNat (c.pos - c.neg)) (ofNat c.neg) := (by rw [← ofNat_add, nat_sub_add_cancel c.pos c.neg (Nat.le_of_ble_eq_true h)])
    rw [h1, add_assoc, add_neg, add_zero]
  | false =>
    unfold SInt.eval sub; change add zero (neg (ofNat (c.neg - c.pos))) = add (ofNat c.pos) (neg (ofNat c.neg)); rw [zero_add]
    have h1 : ofNat (R := R) c.neg = add (ofNat (c.neg - c.pos)) (ofNat c.pos) := (by rw [← ofNat_add, nat_sub_add_cancel c.neg c.pos (nat_le_of_ble_eq_false c.neg c.pos h)])
    rw [h1, neg_add_rev, add_comm (ofNat c.pos), add_assoc, neg_add, add_zero]
private theorem sint_eval_add (a b : SInt) : SInt.eval (R := R) (SInt.add a b) = add (SInt.eval a) (SInt.eval b) := by unfold SInt.add; rw [sint_eval_norm]; unfold SInt.eval sub; rw [ofNat_add, ofNat_add, neg_add_rev, add_swap_mid]
private theorem sint_eval_neg (a : SInt) : SInt.eval (R := R) (SInt.negate a) = neg (SInt.eval a) := by unfold SInt.negate; rw [sint_eval_norm]; unfold SInt.eval sub; rw [neg_add_rev, neg_neg, add_comm]
private theorem sint_eval_mul (a b : SInt) : SInt.eval (R := R) (SInt.mul a b) = mul (SInt.eval a) (SInt.eval b) := by
  unfold SInt.mul; rw [sint_eval_norm]; unfold SInt.eval sub
  rw [ofNat_add, ofNat_add, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, neg_add_rev, left_distrib, right_distrib, right_distrib, mul_neg, neg_mul, neg_mul, mul_neg, neg_neg, add_swap_mid, add_comm (mul (ofNat a.neg) (ofNat b.neg)) (neg (mul (ofNat a.neg) (ofNat b.pos))), add_swap_mid]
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
  | [] => match c with | ⟨0, 0⟩ => [] | ⟨p, n⟩ => match Nat.beq p n with | true => [] | false => [(m, ⟨p, n⟩)]
  | (m2, c2) :: rest => match monCmp m m2 with
    | .lt => match SInt.isZero c with | true => (m2, c2) :: rest | false => (m, c) :: (m2, c2) :: rest
    | .eq => match SInt.add c c2 with | ⟨0, 0⟩ => rest | ⟨p + 1, 0⟩ => (m2, ⟨p + 1, 0⟩) :: rest | ⟨0, n + 1⟩ => (m2, ⟨0, n + 1⟩) :: rest | cs => match SInt.isZero cs with | true => rest | false => (m2, cs) :: rest
    | .gt => (m2, c2) :: polyInsertTerm m c rest
private theorem polyEval_insertTerm (env : Nat → R) (m : List Nat) (c : SInt) : ∀ p : Poly, polyEval env (polyInsertTerm m c p) = add (mul (SInt.eval c) (monEval env m)) (polyEval env p)
  | [] => by
    cases c with | mk cp cn =>
      cases cp with
      | zero => cases cn with
        | zero => change zero = add (mul (add zero (neg zero)) (monEval env m)) zero; rw [neg_zero, add_zero zero, zero_mul, zero_add]
        | succ n => rfl
      | succ p => change polyEval env (match Nat.beq (p + 1) cn with | true => [] | false => [(m, ⟨p + 1, cn⟩)]) = _; cases hz : Nat.beq (p + 1) cn with
        | true => change zero = add (mul (SInt.eval ⟨p + 1, cn⟩) (monEval env m)) zero; rw [sint_eval_isZero ⟨p + 1, cn⟩ hz, zero_mul, zero_add] | false => rfl
  | (m2, c2) :: rest => by
    unfold polyInsertTerm; cases hcmp : monCmp m m2 with
    | lt => cases hz : SInt.isZero c with | true => change polyEval env ((m2, c2) :: rest) = add (mul (SInt.eval c) (monEval env m)) (polyEval env ((m2, c2) :: rest)); rw [sint_eval_isZero c hz, zero_mul, zero_add] | false => rfl
    | eq =>
      dsimp only; have hm := monCmp_eq m m2 hcmp
      have hzero : SInt.eval (R := R) (SInt.add c c2) = zero → polyEval env rest = add (mul (SInt.eval c) (monEval env m)) (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest)) :=
        fun h0 => by rw [hm, ← add_assoc, ← right_distrib, ← sint_eval_add, h0, zero_mul, zero_add]
      have hkeep : ∀ cs : SInt, cs = SInt.add c c2 → polyEval env ((m2, cs) :: rest) = add (mul (SInt.eval c) (monEval env m)) (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest)) :=
        fun cs hcs => by change add (mul (SInt.eval cs) (monEval env m2)) (polyEval env rest) = _; rw [hcs, hm, sint_eval_add, right_distrib, add_assoc]
      revert hzero hkeep; generalize hcs : SInt.add c c2 = cs; intro hzero hkeep
      cases cs with | mk cp cn =>
        cases cp with
        | zero => cases cn with | zero => exact hzero (add_neg (zero : R)) | succ n => exact hkeep ⟨0, n + 1⟩ rfl
        | succ p => cases cn with
          | zero => exact hkeep ⟨p + 1, 0⟩ rfl
          | succ n => change polyEval env (match SInt.isZero ⟨p + 1, n + 1⟩ with | true => rest | false => (m2, ⟨p + 1, n + 1⟩) :: rest) = _; cases hz : SInt.isZero ⟨p + 1, n + 1⟩ with | true => exact hzero (sint_eval_isZero _ hz) | false => exact hkeep ⟨p + 1, n + 1⟩ rfl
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
  | (m2, c2) :: q => by
    unfold polyMulTerm; rw [polyEval_insertTerm, polyEval_mulTerm env m1 c1 q, sint_eval_mul, monEval_mul]
    have ht : mul (mul (SInt.eval c1) (SInt.eval c2)) (mul (monEval env m1) (monEval env m2)) = mul (mul (SInt.eval c1) (monEval env m1)) (mul (SInt.eval c2) (monEval env m2)) :=
      (by rw [mul_assoc (SInt.eval c1), ← mul_assoc (SInt.eval c2) (monEval env m1), mul_comm (SInt.eval c2) (monEval env m1), mul_assoc (monEval env m1), ← mul_assoc])
    rw [ht, ← left_distrib]; rfl
private def polyMul : Poly → Poly → Poly | [], _ => [] | (m, c) :: p, q => polyAdd (polyMulTerm m c q) (polyMul p q)
private theorem polyEval_mul (env : Nat → R) : ∀ p q : Poly, polyEval env (polyMul p q) = mul (polyEval env p) (polyEval env q)
  | [], q => by change zero = mul zero (polyEval env q); rw [zero_mul]
  | (m, c) :: p, q => by unfold polyMul; rw [polyEval_add, polyEval_mulTerm, polyEval_mul env p q]; change add (mul (mul (SInt.eval c) (monEval env m)) (polyEval env q)) (mul (polyEval env p) (polyEval env q)) = mul (add (mul (SInt.eval c) (monEval env m)) (polyEval env p)) (polyEval env q); rw [right_distrib]

private inductive RExpr where | var : Nat → RExpr | eOne : RExpr | cNat : Nat → RExpr | add : RExpr → RExpr → RExpr | neg : RExpr → RExpr | sub : RExpr → RExpr → RExpr | mul : RExpr → RExpr → RExpr
private def RExpr.eval (env : Nat → R) : RExpr → R
  | .var i => env i | .eOne => one | .cNat n => ofNat n | .add a b => CDiffRing.add (a.eval env) (b.eval env) | .neg a => CDiffRing.neg (a.eval env) | .sub a b => CDiffRing.sub (a.eval env) (b.eval env) | .mul a b => CDiffRing.mul (a.eval env) (b.eval env)
private def toPoly : RExpr → Poly
  | .var i => [([i], ⟨1, 0⟩)] | .eOne => [([], ⟨1, 0⟩)] | .cNat n => polyInsertTerm [] ⟨n, 0⟩ [] | .add a b => polyAdd (toPoly a) (toPoly b) | .neg a => polyNeg (toPoly a) | .sub a b => polyAdd (toPoly a) (polyNeg (toPoly b)) | .mul a b => polyMul (toPoly a) (toPoly b)
private theorem polyEval_toPoly (env : Nat → R) : ∀ e : RExpr, polyEval env (toPoly e) = e.eval env
  | .var i => by change add (mul (add (add zero one) (neg zero)) (mul (env i) one)) zero = env i; rw [zero_add, neg_zero, add_zero, add_zero, mul_one, one_mul]
  | .eOne => by change add (mul (add (add zero one) (neg zero)) one) zero = one; rw [zero_add, neg_zero, add_zero, add_zero, mul_one]
  | .cNat n => by unfold toPoly; rw [polyEval_insertTerm]; change add (mul (add (ofNat n) (neg zero)) one) zero = ofNat n; rw [neg_zero, add_zero, mul_one, add_zero]
  | .add a b => by unfold toPoly RExpr.eval; rw [polyEval_add, polyEval_toPoly env a, polyEval_toPoly env b]
  | .neg a => by unfold toPoly RExpr.eval; rw [polyEval_neg, polyEval_toPoly env a]
  | .sub a b => by unfold toPoly RExpr.eval CDiffRing.sub; rw [polyEval_add, polyEval_neg, polyEval_toPoly env a, polyEval_toPoly env b]
  | .mul a b => by unfold toPoly RExpr.eval; rw [polyEval_mul, polyEval_toPoly env a, polyEval_toPoly env b]
private theorem ring_eq (env : Nat → R) (lhs rhs : RExpr) (h : toPoly lhs = toPoly rhs) : lhs.eval env = rhs.eval env := by rw [← polyEval_toPoly env lhs, ← polyEval_toPoly env rhs, h]
private def env9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : R) : Nat → R | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | _ => x8
private def v (i : Nat) : RExpr := .var i
private def cn (n : Nat) : RExpr := .cNat n
private def c1 : RExpr := .eOne

theorem deriv_pow_succ (x : R) : ∀ m : Nat, deriv (pow x (m + 1)) = mul (ofNat (m + 1)) (mul (pow x m) (deriv x))
  | 0 => by
    change deriv (mul x one) = mul (ofNat 1) (mul one (deriv x)); rw [deriv_mul, deriv_one]
    exact ring_eq (env9 x (deriv x) zero zero zero zero zero zero zero) (((v 1).mul c1).add ((v 0).mul (cn 0))) ((cn 1).mul (c1.mul (v 1))) rfl
  | m + 1 => by
    change deriv (mul x (pow x (m + 1))) = mul (ofNat ((m + 1) + 1)) (mul (mul x (pow x m)) (deriv x))
    rw [deriv_mul, deriv_pow_succ x m, ofNat_add (m + 1) 1]
    exact ring_eq (env9 x (deriv x) (pow x m) (ofNat (m + 1)) zero zero zero zero zero)
      (((v 1).mul ((v 0).mul (v 2))).add ((v 0).mul ((v 3).mul ((v 2).mul (v 1)))))
      (((v 3).add (cn 1)).mul (((v 0).mul (v 2)).mul (v 1))) rfl

theorem parameterized_cardano_lucas_2x2_ode_system (S D4 W V2k U2k : R) (k0 : Nat)
    (hV : mul (mul (ofNat 2) S) (deriv V2k) = add (mul (mul (ofNat (2 * (k0 + 1))) (deriv S)) V2k) (mul (mul (ofNat (4 * (k0 + 1))) W) U2k))
    (hU : mul (mul (mul (ofNat 2) S) D4) (deriv U2k) =
            add (mul (sub (mul (mul (ofNat (2 * (k0 + 1))) (deriv S)) D4) (mul S (deriv D4))) U2k) (mul (mul (ofNat (4 * (k0 + 1))) W) V2k)) :
    let k := k0 + 1; let Ap := mul (pow S (5 * k)) V2k; let Am := mul (pow S (5 * k)) (mul D4 U2k)
    let Bp := mul (pow D4 (3 * k)) Ap; let Bm := mul (pow D4 (3 * k)) Am
    mul (mul (mul (ofNat 2) S) D4) (deriv Ap) = add (mul (mul (mul (ofNat (12 * k)) (deriv S)) D4) Ap) (mul (mul (ofNat (4 * k)) W) Am) ∧
    mul (mul (mul (ofNat 2) S) D4) (deriv Am) = add (mul (add (mul (mul (ofNat (12 * k)) (deriv S)) D4) (mul S (deriv D4))) Am) (mul (mul (mul (ofNat (4 * k)) W) D4) Ap) ∧
    mul (mul (mul (ofNat 2) S) D4) (deriv Bp) = add (mul (add (mul (mul (ofNat (12 * k)) (deriv S)) D4) (mul (mul (ofNat (6 * k)) S) (deriv D4))) Bp) (mul (mul (ofNat (4 * k)) W) Bm) ∧
    mul (mul (mul (ofNat 2) S) D4) (deriv Bm) = add (mul (add (mul (mul (ofNat (12 * k)) (deriv S)) D4) (mul (mul (ofNat (6 * k + 1)) S) (deriv D4))) Bm) (mul (mul (mul (ofNat (4 * k)) W) D4) Bp) := by
  have h5 : 5 * (k0 + 1) = (5 * k0 + 4) + 1 := rfl; have h3 : 3 * (k0 + 1) = (3 * k0 + 2) + 1 := rfl
  have hpS : pow S (5 * (k0 + 1)) = mul S (pow S (5 * k0 + 4)) := by rw [h5]; rfl
  have hpD : pow D4 (3 * (k0 + 1)) = mul D4 (pow D4 (3 * k0 + 2)) := by rw [h3]; rfl
  have hdS5 : deriv (pow S (5 * (k0 + 1))) = mul (ofNat (5 * (k0 + 1))) (mul (pow S (5 * k0 + 4)) (deriv S)) := by rw [h5, deriv_pow_succ]
  have hdD3 : deriv (pow D4 (3 * (k0 + 1))) = mul (ofNat (3 * (k0 + 1))) (mul (pow D4 (3 * k0 + 2)) (deriv D4)) := by rw [h3, deriv_pow_succ]
  have h2k := ofNat_mul (R := R) 2 (k0 + 1); have h3k := ofNat_mul (R := R) 3 (k0 + 1); have h4k := ofNat_mul (R := R) 4 (k0 + 1)
  have h5k := ofNat_mul (R := R) 5 (k0 + 1); have h6k := ofNat_mul (R := R) 6 (k0 + 1); have h12k := ofNat_mul (R := R) 12 (k0 + 1)
  have h6k1 : ofNat (R := R) (6 * (k0 + 1) + 1) = add (mul (ofNat 6) (ofNat (k0 + 1))) (ofNat 1) := by rw [ofNat_add, h6k]
  have hswap1 : mul (mul (mul (ofNat 2) S) D4) (mul (pow S (5 * (k0 + 1))) (deriv V2k)) = mul (mul D4 (pow S (5 * (k0 + 1)))) (mul (mul (ofNat 2) S) (deriv V2k)) :=
    ring_eq (env9 S D4 (pow S (5 * (k0 + 1))) (deriv V2k) zero zero zero zero zero) (((((cn 2).mul (v 0)).mul (v 1)).mul ((v 2).mul (v 3)))) (((v 1).mul (v 2)).mul (((cn 2).mul (v 0)).mul (v 3))) rfl
  have hswap2 : mul (mul (mul (ofNat 2) S) D4) (mul (pow S (5 * (k0 + 1))) (add (mul (deriv D4) U2k) (mul D4 (deriv U2k)))) =
                add (mul (mul (mul (ofNat 2) S) (mul D4 (deriv D4))) (mul (pow S (5 * (k0 + 1))) U2k)) (mul (mul (pow S (5 * (k0 + 1))) D4) (mul (mul (mul (ofNat 2) S) D4) (deriv U2k))) :=
    ring_eq (env9 S D4 (deriv D4) (pow S (5 * (k0 + 1))) U2k (deriv U2k) zero zero zero) ((((cn 2).mul (v 0)).mul (v 1)).mul ((v 3).mul (((v 2).mul (v 4)).add ((v 1).mul (v 5)))))
      (((((cn 2).mul (v 0)).mul ((v 1).mul (v 2))).mul ((v 3).mul (v 4))).add (((v 3).mul (v 1)).mul ((((cn 2).mul (v 0)).mul (v 1)).mul (v 5)))) rfl
  have hAp : mul (mul (mul (ofNat 2) S) D4) (deriv (mul (pow S (5 * (k0 + 1))) V2k)) =
             add (mul (mul (mul (ofNat (12 * (k0 + 1))) (deriv S)) D4) (mul (pow S (5 * (k0 + 1))) V2k)) (mul (mul (ofNat (4 * (k0 + 1))) W) (mul (pow S (5 * (k0 + 1))) (mul D4 U2k))) := by
    rw [deriv_mul, left_distrib, hswap1, hV, hdS5, hpS, h2k, h4k, h5k, h12k]
    exact ring_eq (env9 S (deriv S) D4 W V2k U2k (pow S (5 * k0 + 4)) (ofNat (k0 + 1)) zero)
      (((((cn 2).mul (v 0)).mul (v 2)).mul ((((cn 5).mul (v 7)).mul ((v 6).mul (v 1))).mul (v 4))).add (((v 2).mul ((v 0).mul (v 6))).mul (((((cn 2).mul (v 7)).mul (v 1)).mul (v 4)).add ((((cn 4).mul (v 7)).mul (v 3)).mul (v 5)))))
      ((((((cn 12).mul (v 7)).mul (v 1)).mul (v 2)).mul (((v 0).mul (v 6)).mul (v 4))).add ((((cn 4).mul (v 7)).mul (v 3)).mul (((v 0).mul (v 6)).mul ((v 2).mul (v 5))))) rfl
  have hAm : mul (mul (mul (ofNat 2) S) D4) (deriv (mul (pow S (5 * (k0 + 1))) (mul D4 U2k))) =
             add (mul (add (mul (mul (ofNat (12 * (k0 + 1))) (deriv S)) D4) (mul S (deriv D4))) (mul (pow S (5 * (k0 + 1))) (mul D4 U2k))) (mul (mul (mul (ofNat (4 * (k0 + 1))) W) D4) (mul (pow S (5 * (k0 + 1))) V2k)) := by
    rw [deriv_mul, deriv_mul, left_distrib, hswap2, hU, hdS5, hpS, h2k, h4k, h5k, h12k]
    exact ring_eq (env9 S (deriv S) D4 (deriv D4) W V2k U2k (pow S (5 * k0 + 4)) (ofNat (k0 + 1)))
      (((((cn 2).mul (v 0)).mul (v 2)).mul ((((cn 5).mul (v 8)).mul ((v 7).mul (v 1))).mul ((v 2).mul (v 6)))).add ((((((cn 2).mul (v 0)).mul ((v 2).mul (v 3))).mul (((v 0).mul (v 7)).mul (v 6)))).add ((((v 0).mul (v 7)).mul (v 2)).mul (((((((cn 2).mul (v 8)).mul (v 1)).mul (v 2)).sub ((v 0).mul (v 3))).mul (v 6)).add ((((cn 4).mul (v 8)).mul (v 4)).mul (v 5))))))
      (((((((cn 12).mul (v 8)).mul (v 1)).mul (v 2)).add ((v 0).mul (v 3))).mul (((v 0).mul (v 7)).mul ((v 2).mul (v 6)))).add (((((cn 4).mul (v 8)).mul (v 4)).mul (v 2)).mul (((v 0).mul (v 7)).mul (v 5)))) rfl
  refine ⟨hAp, hAm, ?_, ?_⟩
  · rw [deriv_mul, left_distrib]
    have hsB1 : mul (mul (mul (ofNat 2) S) D4) (mul (pow D4 (3 * (k0 + 1))) (deriv (mul (pow S (5 * (k0 + 1))) V2k))) = mul (pow D4 (3 * (k0 + 1))) (mul (mul (mul (ofNat 2) S) D4) (deriv (mul (pow S (5 * (k0 + 1))) V2k))) :=
      ring_eq (env9 (mul (mul (ofNat 2) S) D4) (pow D4 (3 * (k0 + 1))) (deriv (mul (pow S (5 * (k0 + 1))) V2k)) zero zero zero zero zero zero) ((v 0).mul ((v 1).mul (v 2))) ((v 1).mul ((v 0).mul (v 2))) rfl
    rw [hsB1, hAp, hdD3, hpD, h3k, h4k, h6k, h12k]
    exact ring_eq (env9 S (deriv S) D4 (deriv D4) W (mul (pow S (5 * (k0 + 1))) V2k) (mul (pow S (5 * (k0 + 1))) (mul D4 U2k)) (pow D4 (3 * k0 + 2)) (ofNat (k0 + 1)))
      (((((cn 2).mul (v 0)).mul (v 2)).mul ((((cn 3).mul (v 8)).mul ((v 7).mul (v 3))).mul (v 5))).add (((v 2).mul (v 7)).mul ((((((cn 12).mul (v 8)).mul (v 1)).mul (v 2)).mul (v 5)).add ((((cn 4).mul (v 8)).mul (v 4)).mul (v 6)))))
      (((((((cn 12).mul (v 8)).mul (v 1)).mul (v 2)).add ((((cn 6).mul (v 8)).mul (v 0)).mul (v 3))).mul (((v 2).mul (v 7)).mul (v 5))).add ((((cn 4).mul (v 8)).mul (v 4)).mul (((v 2).mul (v 7)).mul (v 6)))) rfl
  · rw [deriv_mul, left_distrib]
    have hsB2 : mul (mul (mul (ofNat 2) S) D4) (mul (pow D4 (3 * (k0 + 1))) (deriv (mul (pow S (5 * (k0 + 1))) (mul D4 U2k)))) = mul (pow D4 (3 * (k0 + 1))) (mul (mul (mul (ofNat 2) S) D4) (deriv (mul (pow S (5 * (k0 + 1))) (mul D4 U2k)))) :=
      ring_eq (env9 (mul (mul (ofNat 2) S) D4) (pow D4 (3 * (k0 + 1))) (deriv (mul (pow S (5 * (k0 + 1))) (mul D4 U2k))) zero zero zero zero zero zero) ((v 0).mul ((v 1).mul (v 2))) ((v 1).mul ((v 0).mul (v 2))) rfl
    rw [hsB2, hAm, hdD3, hpD, h3k, h4k, h12k, h6k1]
    exact ring_eq (env9 S (deriv S) D4 (deriv D4) W (mul (pow S (5 * (k0 + 1))) V2k) (mul (pow S (5 * (k0 + 1))) (mul D4 U2k)) (pow D4 (3 * k0 + 2)) (ofNat (k0 + 1)))
      (((((cn 2).mul (v 0)).mul (v 2)).mul ((((cn 3).mul (v 8)).mul ((v 7).mul (v 3))).mul (v 6))).add (((v 2).mul (v 7)).mul (((((((cn 12).mul (v 8)).mul (v 1)).mul (v 2)).add ((v 0).mul (v 3))).mul (v 6)).add (((((cn 4).mul (v 8)).mul (v 4)).mul (v 2)).mul (v 5)))))
      (((((((cn 12).mul (v 8)).mul (v 1)).mul (v 2)).add (((((cn 6).mul (v 8)).add (cn 1)).mul (v 0)).mul (v 3))).mul (((v 2).mul (v 7)).mul (v 6))).add (((((cn 4).mul (v 8)).mul (v 4)).mul (v 2)).mul (((v 2).mul (v 7)).mul (v 5)))) rfl
end Engine
end CDiffRing
end SexticPrymLucas.ParameterizedCrystallineRecurrence
