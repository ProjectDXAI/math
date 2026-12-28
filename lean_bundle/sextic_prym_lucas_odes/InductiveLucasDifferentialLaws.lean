/-
  Paper XXIV Leaf 5: 2-Step Inductive Lucas Differential Laws for (V_n(U, S), U_n(U, S))
  across All n in Nat over Arbitrary Commutative Differential Rings.
  Standalone zero-import Lean 4.37.1 module; literal empty axiom footprint ([]).
-/

namespace SexticPrymLucas.InductiveLucasDifferentialLaws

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
def lucasV {R : Type} [CDiffRing R] (U S : R) : Nat → R
  | 0 => ofNat 2 | 1 => U | n + 2 => sub (mul U (lucasV U S (n + 1))) (mul S (lucasV U S n))
def lucasU {R : Type} [CDiffRing R] (U S : R) : Nat → R
  | 0 => zero | 1 => one | n + 2 => sub (mul U (lucasU U S (n + 1))) (mul S (lucasU U S n))

section Engine
variable {R : Type} [CDiffRing R]
private theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
private theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
private theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
private theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by have h1 := congrArg (add (neg a)) h; rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
private theorem eq_sub_of_add_eq {a b c : R} (h : add a b = c) : a = sub c b := add_left_cancel (a := b) (by rw [add_comm b a, h, sub, add_comm c (neg b), ← add_assoc, add_neg, zero_add])
private theorem mul_zero (a : R) : mul a zero = zero := add_left_cancel (a := mul a zero) (by rw [← left_distrib, add_zero, add_zero])
private theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]
private theorem neg_zero : neg (zero : R) = zero := add_left_cancel (a := zero) (by rw [add_neg, zero_add])
private theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := add_left_cancel (a := mul a b) (by rw [← left_distrib, add_neg, mul_zero, add_neg])
private theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by rw [mul_comm, mul_neg, mul_comm]
private theorem neg_neg (a : R) : neg (neg a) = a := add_left_cancel (a := neg a) (by rw [add_neg, neg_add])
private theorem neg_add_rev (a b : R) : neg (add a b) = add (neg a) (neg b) := add_left_cancel (a := add a b) (by rw [add_neg, ← add_assoc, add_assoc a b (neg a), add_comm b (neg a), ← add_assoc a (neg a) b, add_neg, zero_add, add_neg])
private theorem add_swap_mid (a b c d : R) : add (add a b) (add c d) = add (add a c) (add b d) := by rw [add_assoc a b (add c d), ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc a c _]
private theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = add (ofNat m) (ofNat n) := by induction n with | zero => change ofNat (R := R) m = add (ofNat m) zero; rw [add_zero] | succ k ih => change add (ofNat (m + k)) one = add (ofNat m) (add (ofNat k) one); rw [ih, add_assoc]
private theorem ofNat_mul (m n : Nat) : ofNat (R := R) (m * n) = mul (ofNat m) (ofNat n) := by induction n with | zero => change zero = mul (ofNat (R := R) m) zero; rw [mul_zero] | succ k ih => rw [Nat.mul_succ, ofNat_add, ih]; change add (mul (ofNat m) (ofNat k)) (ofNat m) = mul (ofNat m) (add (ofNat k) one); rw [left_distrib, mul_one]

private theorem deriv_zero : deriv (zero : R) = zero := add_left_cancel (a := deriv zero) (by rw [← deriv_add, zero_add, add_zero])
private theorem deriv_neg (a : R) : deriv (neg a) = neg (deriv a) := add_left_cancel (a := deriv a) (by rw [← deriv_add, add_neg, deriv_zero, add_neg])
private theorem deriv_sub (a b : R) : deriv (sub a b) = sub (deriv a) (deriv b) := by unfold sub; rw [deriv_add, deriv_neg]
private theorem deriv_ofNat : ∀ n : Nat, deriv (ofNat (R := R) n) = zero | 0 => deriv_zero | n + 1 => by change deriv (add (ofNat n) one) = zero; rw [deriv_add, deriv_ofNat n, deriv_one, zero_add]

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

private inductive RExpr where | var : Nat → RExpr | eOne : RExpr | cNat : Nat → RExpr | add : RExpr → RExpr → RExpr | neg : RExpr → RExpr | sub : RExpr → RExpr → RExpr | mul : RExpr → RExpr → RExpr | sq : RExpr → RExpr
private def RExpr.eval (env : Nat → R) : RExpr → R
  | .var i => env i | .eOne => one | .cNat n => ofNat n | .add a b => CDiffRing.add (a.eval env) (b.eval env) | .neg a => CDiffRing.neg (a.eval env)
  | .sub a b => CDiffRing.sub (a.eval env) (b.eval env) | .mul a b => CDiffRing.mul (a.eval env) (b.eval env) | .sq a => CDiffRing.sq (a.eval env)
private def toPoly : RExpr → Poly
  | .var i => [([i], ⟨1, 0⟩)] | .eOne => [([], ⟨1, 0⟩)] | .cNat n => polyInsertTerm [] ⟨n, 0⟩ [] | .add a b => polyAdd (toPoly a) (toPoly b) | .neg a => polyNeg (toPoly a)
  | .sub a b => polyAdd (toPoly a) (polyNeg (toPoly b)) | .mul a b => polyMul (toPoly a) (toPoly b) | .sq a => let pa := toPoly a; polyMul pa pa
private theorem polyEval_toPoly (env : Nat → R) : ∀ e : RExpr, polyEval env (toPoly e) = e.eval env
  | .var i => by change add (mul (add (add zero one) (neg zero)) (mul (env i) one)) zero = env i; rw [zero_add, neg_zero, add_zero, add_zero, mul_one, one_mul]
  | .eOne => by change add (mul (add (add zero one) (neg zero)) one) zero = one; rw [zero_add, neg_zero, add_zero, add_zero, mul_one]
  | .cNat n => by unfold toPoly; rw [polyEval_insertTerm]; change add (mul (add (ofNat n) (neg zero)) one) zero = ofNat n; rw [neg_zero, add_zero, mul_one, add_zero]
  | .add a b => by unfold toPoly RExpr.eval; rw [polyEval_add, polyEval_toPoly env a, polyEval_toPoly env b]
  | .neg a => by unfold toPoly RExpr.eval; rw [polyEval_neg, polyEval_toPoly env a]
  | .sub a b => by unfold toPoly RExpr.eval CDiffRing.sub; rw [polyEval_add, polyEval_neg, polyEval_toPoly env a, polyEval_toPoly env b]
  | .mul a b => by unfold toPoly RExpr.eval; rw [polyEval_mul, polyEval_toPoly env a, polyEval_toPoly env b]
  | .sq a => by unfold toPoly RExpr.eval CDiffRing.sq; dsimp only; rw [polyEval_mul, polyEval_toPoly env a]
private theorem ring_eq (env : Nat → R) (lhs rhs : RExpr) (h : toPoly lhs = toPoly rhs) : lhs.eval env = rhs.eval env := by rw [← polyEval_toPoly env lhs, ← polyEval_toPoly env rhs, h]
private def env9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : R) : Nat → R | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | _ => x8
private def v (i : Nat) : RExpr := .var i
private def cn (n : Nat) : RExpr := .cNat n
private def c1 : RExpr := .eOne

def diffLawProp (U S : R) (n : Nat) : Prop :=
  let D4 := sub (sq U) (mul (ofNat 4) S); let D4p := sub (mul (mul (ofNat 2) U) (deriv U)) (mul (ofNat 4) (deriv S))
  let W2 := sub (mul (mul (ofNat 2) (deriv U)) S) (mul U (deriv S))
  mul (mul (ofNat 2) S) (deriv (lucasV U S n)) = add (mul (mul (ofNat n) (deriv S)) (lucasV U S n)) (mul (mul (ofNat n) W2) (lucasU U S n)) ∧
  mul (mul (mul (ofNat 2) S) D4) (deriv (lucasU U S n)) =
    add (mul (sub (mul (mul (ofNat n) (deriv S)) D4) (mul S D4p)) (lucasU U S n)) (mul (mul (ofNat n) W2) (lucasV U S n))

private def D4e := (v 0).sq.sub ((cn 4).mul (v 1))
private def D4pe := (((cn 2).mul (v 0)).mul (v 2)).sub ((cn 4).mul (v 3))
private def W2e := (((cn 2).mul (v 2)).mul (v 1)).sub ((v 0).mul (v 3))
private def V1e := ((v 0).mul (v 7)).sub (((cn 2).mul (v 1)).mul (v 6))
private def n1e := (v 4).add (cn 1)
private def n2e := n1e.add (cn 1)
private def stepVL := (((((cn 2).mul (v 1)).mul ((v 2).mul V1e)).add ((v 0).mul (((n1e.mul (v 3)).mul V1e).add ((n1e.mul W2e).mul (v 7))))).sub ((((cn 2).mul (v 1)).mul ((v 3).mul (v 5))).add ((v 1).mul ((((v 4).mul (v 3)).mul (v 5)).add (((v 4).mul W2e).mul (v 6))))))
private def stepVR := (((n2e.mul (v 3)).mul (((v 0).mul V1e).sub ((v 1).mul (v 5)))).add ((n2e.mul W2e).mul (((v 0).mul (v 7)).sub ((v 1).mul (v 6)))))
private def stepUL := ((((((cn 2).mul (v 1)).mul D4e).mul ((v 2).mul (v 8))).add ((v 0).mul (((((n1e.mul (v 3)).mul D4e).sub ((v 1).mul D4pe)).mul (v 8)).add ((n1e.mul W2e).mul (v 6))))).sub (((((cn 2).mul (v 1)).mul D4e).mul ((v 3).mul (v 7))).add ((v 1).mul ((((((v 4).mul (v 3)).mul D4e).sub ((v 1).mul D4pe)).mul (v 7)).add (((v 4).mul W2e).mul (v 5))))))
private def stepUR := (((((n2e.mul (v 3)).mul D4e).sub ((v 1).mul D4pe)).mul (((v 0).mul (v 8)).sub ((v 1).mul (v 7)))).add (((n2e.mul W2e).mul (((v 0).mul (v 6)).sub ((v 1).mul (v 5)))).add (W2e.mul ((D4e.mul (v 8)).sub (((v 0).mul (v 6)).sub (((cn 2).mul (v 1)).mul (v 5)))))))
private theorem stepV_ok : toPoly stepVL = toPoly stepVR := rfl
private theorem stepU_ok : toPoly stepUL = toPoly stepUR := rfl
private theorem stepEnd_ok : toPoly ((v 0).add ((v 1).add ((v 2).mul ((v 3).sub (v 3))))) = toPoly ((v 0).add (v 1)) := rfl

/-- Unconditional 2-step inductive Lucas differential laws across all `n in Nat` over any `CDiffRing R`. -/
theorem lucas_differential_laws (U S : R)
    (hcross : ∀ m : Nat, add (lucasV U S (m + 1)) (mul (mul (ofNat 2) S) (lucasU U S m)) = mul U (lucasU U S (m + 1)) ∧
                         add (mul (sub (sq U) (mul (ofNat 4) S)) (lucasU U S (m + 1))) (mul (mul (ofNat 2) S) (lucasV U S m)) = mul U (lucasV U S (m + 1)))
    (n : Nat) : diffLawProp U S n := by
  suffices h : diffLawProp U S n ∧ diffLawProp U S (n + 1) from h.1
  induction n with
  | zero =>
    unfold diffLawProp; change (mul (mul (ofNat 2) S) (deriv (ofNat 2)) = add (mul (mul (ofNat 0) (deriv S)) (ofNat 2)) (mul (mul (ofNat 0) _) zero) ∧
      mul (mul (mul (ofNat 2) S) _) (deriv zero) = add (mul (sub (mul (mul (ofNat 0) (deriv S)) _) _) zero) (mul (mul (ofNat 0) _) (ofNat 2))) ∧
      (mul (mul (ofNat 2) S) (deriv U) = add (mul (mul (ofNat 1) (deriv S)) U) (mul (mul (ofNat 1) _) one) ∧
       mul (mul (mul (ofNat 2) S) _) (deriv one) = add (mul (sub (mul (mul (ofNat 1) (deriv S)) _) _) one) (mul (mul (ofNat 1) _) U))
    rw [deriv_ofNat, deriv_zero, deriv_one]
    exact ⟨⟨ring_eq (env9 U S (deriv U) (deriv S) zero zero zero zero zero) (((cn 2).mul (v 1)).mul (cn 0)) ((((cn 0).mul (v 3)).mul (cn 2)).add (((cn 0).mul W2e).mul (cn 0))) rfl,
            ring_eq (env9 U S (deriv U) (deriv S) zero zero zero zero zero) ((((cn 2).mul (v 1)).mul D4e).mul (cn 0)) ((((((cn 0).mul (v 3)).mul D4e).sub ((v 1).mul D4pe)).mul (cn 0)).add (((cn 0).mul W2e).mul (cn 2))) rfl⟩,
           ⟨ring_eq (env9 U S (deriv U) (deriv S) zero zero zero zero zero) (((cn 2).mul (v 1)).mul (v 2)) ((((cn 1).mul (v 3)).mul (v 0)).add (((cn 1).mul W2e).mul c1)) rfl,
            ring_eq (env9 U S (deriv U) (deriv S) zero zero zero zero zero) ((((cn 2).mul (v 1)).mul D4e).mul (cn 0)) ((((((cn 1).mul (v 3)).mul D4e).sub ((v 1).mul D4pe)).mul c1).add (((cn 1).mul W2e).mul (v 0))) rfl⟩⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hv1 := eq_sub_of_add_eq (hcross k).1
    have hdU := eq_sub_of_add_eq (hcross k).2
    unfold diffLawProp; dsimp only
    change (mul (mul (ofNat 2) S) (deriv (sub (mul U (lucasV U S (k + 1))) (mul S (lucasV U S k)))) =
              add (mul (mul (ofNat ((k + 1) + 1)) (deriv S)) (sub (mul U (lucasV U S (k + 1))) (mul S (lucasV U S k))))
                  (mul (mul (ofNat ((k + 1) + 1)) _) (sub (mul U (lucasU U S (k + 1))) (mul S (lucasU U S k))))) ∧
           (mul (mul (mul (ofNat 2) S) _) (deriv (sub (mul U (lucasU U S (k + 1))) (mul S (lucasU U S k)))) =
              add (mul (sub (mul (mul (ofNat ((k + 1) + 1)) (deriv S)) _) _) (sub (mul U (lucasU U S (k + 1))) (mul S (lucasU U S k))))
                  (mul (mul (ofNat ((k + 1) + 1)) _) (sub (mul U (lucasV U S (k + 1))) (mul S (lucasV U S k)))))
    rw [deriv_sub, deriv_mul, deriv_mul, deriv_sub, deriv_mul, deriv_mul, ofNat_add (k + 1) 1, ofNat_add k 1]
    have hpull1 : ∀ a x y : R, mul a (sub x y) = sub (mul a x) (mul a y) := fun a x y => by unfold sub; rw [left_distrib, mul_neg]
    have hswap : ∀ a b c : R, mul a (mul b c) = mul b (mul a c) := fun a b c => by rw [← mul_assoc, mul_comm a b, mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [hpull1 (mul (ofNat 2) S), left_distrib (mul (ofNat 2) S), left_distrib (mul (ofNat 2) S), hswap (mul (ofNat 2) S) U (deriv (lucasV U S (k + 1))), hswap (mul (ofNat 2) S) S (deriv (lucasV U S k)), ih.2.1, ih.1.1, ofNat_add k 1, hv1]
      exact ring_eq (env9 U S (deriv U) (deriv S) (ofNat k) (lucasV U S k) (lucasU U S k) (lucasU U S (k + 1)) zero) stepVL stepVR stepV_ok
    · let D4 := sub (sq U) (mul (ofNat 4) S)
      rw [hpull1 (mul (mul (ofNat 2) S) D4), left_distrib (mul (mul (ofNat 2) S) D4), left_distrib (mul (mul (ofNat 2) S) D4), hswap (mul (mul (ofNat 2) S) D4) U (deriv (lucasU U S (k + 1))), hswap (mul (mul (ofNat 2) S) D4) S (deriv (lucasU U S k)), ih.2.2, ih.1.2, ofNat_add k 1]
      have hrew : sub (add (mul (mul (mul (ofNat 2) S) D4) (mul (deriv U) (lucasU U S (k + 1)))) (mul U (add (mul (sub (mul (mul (add (ofNat k) (ofNat 1)) (deriv S)) D4) (mul S (sub (mul (mul (ofNat 2) U) (deriv U)) (mul (ofNat 4) (deriv S))))) (lucasU U S (k + 1))) (mul (mul (add (ofNat k) (ofNat 1)) (sub (mul (mul (ofNat 2) (deriv U)) S) (mul U (deriv S)))) (lucasV U S (k + 1)))))) (add (mul (mul (mul (ofNat 2) S) D4) (mul (deriv S) (lucasU U S k))) (mul S (add (mul (sub (mul (mul (ofNat k) (deriv S)) D4) (mul S (sub (mul (mul (ofNat 2) U) (deriv U)) (mul (ofNat 4) (deriv S))))) (lucasU U S k)) (mul (mul (ofNat k) (sub (mul (mul (ofNat 2) (deriv U)) S) (mul U (deriv S)))) (lucasV U S k))))) =
          add (mul (sub (mul (mul (add (add (ofNat k) (ofNat 1)) (ofNat 1)) (deriv S)) D4) (mul S (sub (mul (mul (ofNat 2) U) (deriv U)) (mul (ofNat 4) (deriv S))))) (sub (mul U (lucasU U S (k + 1))) (mul S (lucasU U S k)))) (add (mul (mul (add (add (ofNat k) (ofNat 1)) (ofNat 1)) (sub (mul (mul (ofNat 2) (deriv U)) S) (mul U (deriv S)))) (sub (mul U (lucasV U S (k + 1))) (mul S (lucasV U S k)))) (mul (sub (mul (mul (ofNat 2) (deriv U)) S) (mul U (deriv S))) (sub (mul D4 (lucasU U S (k + 1))) (sub (mul U (lucasV U S (k + 1))) (mul (mul (ofNat 2) S) (lucasV U S k)))))) :=
        ring_eq (env9 U S (deriv U) (deriv S) (ofNat k) (lucasV U S k) (lucasV U S (k + 1)) (lucasU U S k) (lucasU U S (k + 1))) stepUL stepUR stepU_ok
      rw [hrew, hdU]
      exact ring_eq (env9 (mul (sub (mul (mul (add (add (ofNat k) (ofNat 1)) (ofNat 1)) (deriv S)) D4) (mul S (sub (mul (mul (ofNat 2) U) (deriv U)) (mul (ofNat 4) (deriv S))))) (sub (mul U (lucasU U S (k + 1))) (mul S (lucasU U S k)))) (mul (mul (add (add (ofNat k) (ofNat 1)) (ofNat 1)) (sub (mul (mul (ofNat 2) (deriv U)) S) (mul U (deriv S)))) (sub (mul U (lucasV U S (k + 1))) (mul S (lucasV U S k)))) (sub (mul (mul (ofNat 2) (deriv U)) S) (mul U (deriv S))) (sub (mul U (lucasV U S (k + 1))) (mul (mul (ofNat 2) S) (lucasV U S k))) zero zero zero zero zero) ((v 0).add ((v 1).add ((v 2).mul ((v 3).sub (v 3))))) ((v 0).add (v 1)) stepEnd_ok
end Engine
end CDiffRing
end SexticPrymLucas.InductiveLucasDifferentialLaws
