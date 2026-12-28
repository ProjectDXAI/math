/-
  Paper XXIV Leaf 4: Cardano Depressed-Cubic Identity, Wronskian & Quartic Discriminant Laws,
  and 2-Step Inductive Algebraic Lucas Cross-Identities over Arbitrary Differential Rings.
  Standalone zero-import Lean 4.37.1 module; literal empty axiom footprint ([]).
-/

namespace SexticPrymLucas.CardanoWronskianAndLucasCross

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
def cube {R : Type} [CDiffRing R] (a : R) : R := mul (mul a a) a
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
private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h; rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
private theorem eq_sub_of_add_eq {a b c : R} (h : add a b = c) : a = sub c b :=
  add_left_cancel (a := b) (by rw [add_comm b a, h, sub, add_comm c (neg b), ← add_assoc, add_neg, zero_add])
private theorem mul_zero (a : R) : mul a zero = zero := add_left_cancel (a := mul a zero) (by rw [← left_distrib, add_zero, add_zero])
private theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]
private theorem neg_zero : neg (zero : R) = zero := add_left_cancel (a := zero) (by rw [add_neg, zero_add])
private theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := add_left_cancel (a := mul a b) (by rw [← left_distrib, add_neg, mul_zero, add_neg])
private theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by rw [mul_comm, mul_neg, mul_comm]
private theorem neg_neg (a : R) : neg (neg a) = a := add_left_cancel (a := neg a) (by rw [add_neg, neg_add])
private theorem neg_add_rev (a b : R) : neg (add a b) = add (neg a) (neg b) := add_left_cancel (a := add a b) (by rw [add_neg, add_assoc a b _, add_comm (neg a) (neg b), ← add_assoc b (neg b), add_neg b, zero_add, add_neg a])
private theorem add_swap_mid (a b c d : R) : add (add a b) (add c d) = add (add a c) (add b d) := by rw [add_assoc a b (add c d), ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc a c _]
private theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = add (ofNat m) (ofNat n) := by induction n with | zero => change ofNat (R := R) m = add (ofNat m) zero; rw [add_zero] | succ k ih => change add (ofNat (m + k)) one = add (ofNat m) (add (ofNat k) one); rw [ih, add_assoc]
private theorem ofNat_mul (m n : Nat) : ofNat (R := R) (m * n) = mul (ofNat m) (ofNat n) := by induction n with | zero => change zero = mul (ofNat (R := R) m) zero; rw [mul_zero] | succ k ih => rw [Nat.mul_succ, ofNat_add, ih]; change add (mul (ofNat m) (ofNat k)) (ofNat m) = mul (ofNat m) (add (ofNat k) one); rw [left_distrib, mul_one]

private theorem deriv_zero : deriv (zero : R) = zero := add_left_cancel (a := deriv zero) (by rw [← deriv_add, zero_add, add_zero])
private theorem deriv_neg (a : R) : deriv (neg a) = neg (deriv a) := add_left_cancel (a := deriv a) (by rw [← deriv_add, add_neg, deriv_zero, add_neg])
private theorem deriv_sub (a b : R) : deriv (sub a b) = sub (deriv a) (deriv b) := by unfold sub; rw [deriv_add, deriv_neg]
private theorem deriv_ofNat : ∀ n : Nat, deriv (ofNat (R := R) n) = zero
  | 0 => deriv_zero | n + 1 => by change deriv (add (ofNat n) one) = zero; rw [deriv_add, deriv_ofNat n, deriv_one, zero_add]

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
  | false => unfold SInt.eval sub; change add zero (neg (ofNat (c.neg - c.pos))) = add (ofNat c.pos) (neg (ofNat c.neg)); rw [zero_add]; have h1 : ofNat (R := R) c.neg = add (ofNat (c.neg - c.pos)) (ofNat c.pos) := (by rw [← ofNat_add, nat_sub_add_cancel c.neg c.pos (nat_le_of_ble_eq_false c.neg c.pos h)]); rw [h1, neg_add_rev, add_comm (ofNat c.pos), add_assoc, neg_add, add_zero]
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
        | zero => cases cn with | zero => exact hzero (add_neg zero) | succ n => exact hkeep ⟨0, n + 1⟩ rfl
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

private inductive RExpr where | var : Nat → RExpr | eOne : RExpr | cNat : Nat → RExpr | add : RExpr → RExpr → RExpr | neg : RExpr → RExpr | sub : RExpr → RExpr → RExpr | mul : RExpr → RExpr → RExpr | sq : RExpr → RExpr | cube : RExpr → RExpr
private def RExpr.eval (env : Nat → R) : RExpr → R
  | .var i => env i | .eOne => one | .cNat n => ofNat n | .add a b => CDiffRing.add (a.eval env) (b.eval env) | .neg a => CDiffRing.neg (a.eval env)
  | .sub a b => CDiffRing.sub (a.eval env) (b.eval env) | .mul a b => CDiffRing.mul (a.eval env) (b.eval env) | .sq a => CDiffRing.sq (a.eval env) | .cube a => CDiffRing.cube (a.eval env)
private def toPoly : RExpr → Poly
  | .var i => [([i], ⟨1, 0⟩)] | .eOne => [([], ⟨1, 0⟩)] | .cNat n => polyInsertTerm [] ⟨n, 0⟩ [] | .add a b => polyAdd (toPoly a) (toPoly b) | .neg a => polyNeg (toPoly a)
  | .sub a b => polyAdd (toPoly a) (polyNeg (toPoly b)) | .mul a b => polyMul (toPoly a) (toPoly b) | .sq a => let pa := toPoly a; polyMul pa pa | .cube a => let pa := toPoly a; polyMul (polyMul pa pa) pa
private theorem polyEval_toPoly (env : Nat → R) : ∀ e : RExpr, polyEval env (toPoly e) = e.eval env
  | .var i => by change add (mul (add (add zero one) (neg zero)) (mul (env i) one)) zero = env i; rw [zero_add, neg_zero, add_zero, add_zero, mul_one, one_mul]
  | .eOne => by change add (mul (add (add zero one) (neg zero)) one) zero = one; rw [zero_add, neg_zero, add_zero, add_zero, mul_one]
  | .cNat n => by unfold toPoly; rw [polyEval_insertTerm]; change add (mul (add (ofNat n) (neg zero)) one) zero = ofNat n; rw [neg_zero, add_zero, mul_one, add_zero]
  | .add a b => by unfold toPoly RExpr.eval; rw [polyEval_add, polyEval_toPoly env a, polyEval_toPoly env b]
  | .neg a => by unfold toPoly RExpr.eval; rw [polyEval_neg, polyEval_toPoly env a]
  | .sub a b => by unfold toPoly RExpr.eval CDiffRing.sub; rw [polyEval_add, polyEval_neg, polyEval_toPoly env a, polyEval_toPoly env b]
  | .mul a b => by unfold toPoly RExpr.eval; rw [polyEval_mul, polyEval_toPoly env a, polyEval_toPoly env b]
  | .sq a => by unfold toPoly RExpr.eval CDiffRing.sq; dsimp only; rw [polyEval_mul, polyEval_toPoly env a]
  | .cube a => by unfold toPoly RExpr.eval CDiffRing.cube; dsimp only; rw [polyEval_mul, polyEval_mul, polyEval_toPoly env a]
private theorem ring_eq (env : Nat → R) (lhs rhs : RExpr) (h : toPoly lhs = toPoly rhs) : lhs.eval env = rhs.eval env := by rw [← polyEval_toPoly env lhs, ← polyEval_toPoly env rhs, h]
private def env6 (x0 x1 x2 x3 x4 x5 : R) : Nat → R | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5
private def v (i : Nat) : RExpr := .var i
private def cn (n : Nat) : RExpr := .cNat n
private def c1 : RExpr := .eOne

theorem cardano_depressed_cubic_identity (S U g1 g2 b1 b2 : R)
    (hg : add g1 g2 = U) (hb1 : cube b1 = mul S g1) (hb2 : cube b2 = mul S g2) (hp : mul b1 b2 = S) :
    sub (cube (add b1 b2)) (mul (mul (ofNat 3) S) (add b1 b2)) = mul S U := by
  have hc : cube (add b1 b2) = add (add (cube b1) (cube b2)) (mul (mul (ofNat 3) (mul b1 b2)) (add b1 b2)) :=
    ring_eq (env6 b1 b2 zero zero zero zero) ((v 0).add (v 1)).cube ((((v 0).cube).add ((v 1).cube)).add ((((cn 3).mul ((v 0).mul (v 1))).mul ((v 0).add (v 1))))) rfl
  rw [hc, hb1, hb2, hp, ← hg]
  exact ring_eq (env6 S g1 g2 b1 b2 zero)
    (((((v 0).mul (v 1)).add ((v 0).mul (v 2))).add (((cn 3).mul (v 0)).mul ((v 3).add (v 4)))).sub (((cn 3).mul (v 0)).mul ((v 3).add (v 4))))
    ((v 0).mul ((v 1).add (v 2))) rfl

theorem wronskian_and_quartic_derivative (a b t : R) (ha : deriv a = zero) (hb : deriv b = zero) (ht : deriv t = one) :
    let S := add (add (mul a (sq t)) (mul (mul (ofNat 2) b) t)) (sq a); let U := sub (sq t) a
    let W := add (add (add (mul a (cube t)) (mul (mul (ofNat 3) b) (sq t))) (mul (mul (ofNat 3) (sq a)) t)) (mul a b)
    sub (mul (mul (ofNat 2) (deriv U)) S) (mul U (deriv S)) = mul (ofNat 2) W ∧
    sub (sq U) (mul (ofNat 4) S) = sub (sub (sub (sq (sq t)) (mul (mul (ofNat 6) a) (sq t))) (mul (mul (ofNat 8) b) t)) (mul (ofNat 3) (sq a)) := by
  have hdS : deriv (add (add (mul a (sq t)) (mul (mul (ofNat 2) b) t)) (sq a)) = add (mul (mul (ofNat 2) a) t) (mul (ofNat 2) b) := by
    unfold sq; rw [deriv_add, deriv_add, deriv_mul, deriv_mul, deriv_mul, deriv_mul, deriv_mul, deriv_ofNat, ha, hb, ht]
    exact ring_eq (env6 a b t zero zero zero)
      ((((((cn 0).mul ((v 2).mul (v 2))).add ((v 0).mul ((c1.mul (v 2)).add ((v 2).mul c1)))).add
         (((((cn 0).mul (v 1)).add (((cn 2).mul (cn 0)))).mul (v 2)).add (((cn 2).mul (v 1)).mul c1))).add (((cn 0).mul (v 0)).add ((v 0).mul (cn 0)))))
      ((((cn 2).mul (v 0)).mul (v 2)).add ((cn 2).mul (v 1))) rfl
  have hdU : deriv (sub (sq t) a) = mul (ofNat 2) t := by
    unfold sq; rw [deriv_sub, deriv_mul, ha, ht]; exact ring_eq (env6 t zero zero zero zero zero) (((c1.mul (v 0)).add ((v 0).mul c1)).sub (cn 0)) ((cn 2).mul (v 0)) rfl
  dsimp only; rw [hdS, hdU]
  let Se := (((v 0).mul (v 2).sq).add (((cn 2).mul (v 1)).mul (v 2))).add (v 0).sq; let Ue := (v 2).sq.sub (v 0)
  let We := ((((v 0).mul (v 2).cube).add (((cn 3).mul (v 1)).mul (v 2).sq)).add (((cn 3).mul (v 0).sq).mul (v 2))).add ((v 0).mul (v 1))
  exact ⟨ring_eq (env6 a b t zero zero zero) ((((cn 2).mul ((cn 2).mul (v 2))).mul Se).sub (Ue.mul ((((cn 2).mul (v 0)).mul (v 2)).add ((cn 2).mul (v 1))))) ((cn 2).mul We) rfl,
         ring_eq (env6 a b t zero zero zero) (Ue.sq.sub ((cn 4).mul Se)) (((((v 2).sq.sq).sub (((cn 6).mul (v 0)).mul (v 2).sq)).sub (((cn 8).mul (v 1)).mul (v 2))).sub ((cn 3).mul (v 0).sq)) rfl⟩

def crossProp (U S : R) (n : Nat) : Prop :=
  add (lucasV U S (n + 1)) (mul (mul (ofNat 2) S) (lucasU U S n)) = mul U (lucasU U S (n + 1)) ∧
  add (mul (sub (sq U) (mul (ofNat 4) S)) (lucasU U S (n + 1))) (mul (mul (ofNat 2) S) (lucasV U S n)) = mul U (lucasV U S (n + 1))

theorem lucas_algebraic_cross_laws (U S : R) (n : Nat) : crossProp U S n := by
  suffices h : crossProp U S n ∧ crossProp U S (n + 1) from h.1
  induction n with
  | zero =>
    change (add U (mul (mul (ofNat 2) S) zero) = mul U one ∧ add (mul (sub (sq U) (mul (ofNat 4) S)) one) (mul (mul (ofNat 2) S) (ofNat 2)) = mul U U) ∧
           (add (sub (mul U U) (mul S (ofNat 2))) (mul (mul (ofNat 2) S) one) = mul U (sub (mul U one) (mul S zero)) ∧
            add (mul (sub (sq U) (mul (ofNat 4) S)) (sub (mul U one) (mul S zero))) (mul (mul (ofNat 2) S) U) = mul U (sub (mul U U) (mul S (ofNat 2))))
    exact ⟨⟨ring_eq (env6 U S zero zero zero zero) ((v 0).add (((cn 2).mul (v 1)).mul (cn 0))) ((v 0).mul c1) rfl,
            ring_eq (env6 U S zero zero zero zero) ((((v 0).sq.sub ((cn 4).mul (v 1))).mul c1).add (((cn 2).mul (v 1)).mul (cn 2))) ((v 0).mul (v 0)) rfl⟩,
           ⟨ring_eq (env6 U S zero zero zero zero) ((((v 0).mul (v 0)).sub ((v 1).mul (cn 2))).add (((cn 2).mul (v 1)).mul c1)) ((v 0).mul (((v 0).mul c1).sub ((v 1).mul (cn 0)))) rfl,
            ring_eq (env6 U S zero zero zero zero) ((((v 0).sq.sub ((cn 4).mul (v 1))).mul (((v 0).mul c1).sub ((v 1).mul (cn 0)))).add (((cn 2).mul (v 1)).mul (v 0))) ((v 0).mul (((v 0).mul (v 0)).sub ((v 1).mul (cn 2)))) rfl⟩⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hv1 := eq_sub_of_add_eq ih.1.1; have hv2 := eq_sub_of_add_eq ih.2.1
    have hd1 := eq_sub_of_add_eq ih.1.2; have hd2 := eq_sub_of_add_eq ih.2.2
    change (add (sub (mul U (lucasV U S (k + 2))) (mul S (lucasV U S (k + 1)))) (mul (mul (ofNat 2) S) (lucasU U S (k + 2))) = mul U (sub (mul U (lucasU U S (k + 2))) (mul S (lucasU U S (k + 1))))) ∧
           (add (mul (sub (sq U) (mul (ofNat 4) S)) (sub (mul U (lucasU U S (k + 2))) (mul S (lucasU U S (k + 1))))) (mul (mul (ofNat 2) S) (lucasV U S (k + 2))) = mul U (sub (mul U (lucasV U S (k + 2))) (mul S (lucasV U S (k + 1)))))
    refine ⟨?_, ?_⟩
    · rw [hv1, hv2]; change add (sub (mul U (sub (mul U (sub (mul U (lucasU U S (k + 1))) (mul S (lucasU U S k)))) (mul (mul (ofNat 2) S) (lucasU U S (k + 1))))) (mul S (sub (mul U (lucasU U S (k + 1))) (mul (mul (ofNat 2) S) (lucasU U S k))))) (mul (mul (ofNat 2) S) (sub (mul U (lucasU U S (k + 1))) (mul S (lucasU U S k)))) = mul U (sub (mul U (sub (mul U (lucasU U S (k + 1))) (mul S (lucasU U S k)))) (mul S (lucasU U S (k + 1))))
      let u2e := ((v 0).mul (v 3)).sub ((v 1).mul (v 2))
      exact ring_eq (env6 U S (lucasU U S k) (lucasU U S (k + 1)) zero zero) (((((v 0).mul (((v 0).mul u2e).sub (((cn 2).mul (v 1)).mul (v 3)))).sub ((v 1).mul (((v 0).mul (v 3)).sub (((cn 2).mul (v 1)).mul (v 2))))).add (((cn 2).mul (v 1)).mul u2e))) ((v 0).mul (((v 0).mul u2e).sub ((v 1).mul (v 3)))) rfl
    · have hsubd : ∀ a x y : R, mul a (sub x y) = sub (mul a x) (mul a y) := fun a x y => by unfold sub; rw [left_distrib, mul_neg]
      have hmul : ∀ a b c : R, mul a (mul b c) = mul b (mul a c) := fun a b c => by rw [← mul_assoc, mul_comm a b, mul_assoc]
      rw [hsubd (sub (sq U) (mul (ofNat 4) S)), hmul _ U (lucasU U S (k + 2)), hmul _ S (lucasU U S (k + 1)), hd1, hd2]
      change add (sub (mul U (sub (mul U (sub (mul U (lucasV U S (k + 1))) (mul S (lucasV U S k)))) (mul (mul (ofNat 2) S) (lucasV U S (k + 1))))) (mul S (sub (mul U (lucasV U S (k + 1))) (mul (mul (ofNat 2) S) (lucasV U S k))))) (mul (mul (ofNat 2) S) (sub (mul U (lucasV U S (k + 1))) (mul S (lucasV U S k)))) = mul U (sub (mul U (sub (mul U (lucasV U S (k + 1))) (mul S (lucasV U S k)))) (mul S (lucasV U S (k + 1))))
      let v2e := ((v 0).mul (v 3)).sub ((v 1).mul (v 2))
      exact ring_eq (env6 U S (lucasV U S k) (lucasV U S (k + 1)) zero zero) (((((v 0).mul (((v 0).mul v2e).sub (((cn 2).mul (v 1)).mul (v 3)))).sub ((v 1).mul (((v 0).mul (v 3)).sub (((cn 2).mul (v 1)).mul (v 2))))).add (((cn 2).mul (v 1)).mul v2e))) ((v 0).mul (((v 0).mul v2e).sub ((v 1).mul (v 3)))) rfl
end Engine

inductive DualF2 where | d00 | d10 | d01 | d11
private def df2Add : DualF2 → DualF2 → DualF2 | .d00, y => y | .d10, .d00 => .d10 | .d10, .d10 => .d00 | .d10, .d01 => .d11 | .d10, .d11 => .d01 | .d01, .d00 => .d01 | .d01, .d10 => .d11 | .d01, .d01 => .d00 | .d01, .d11 => .d10 | .d11, .d00 => .d11 | .d11, .d10 => .d01 | .d11, .d01 => .d10 | .d11, .d11 => .d00
private def df2Mul : DualF2 → DualF2 → DualF2 | .d00, _ => .d00 | .d10, y => y | .d01, .d00 => .d00 | .d01, .d10 => .d01 | .d01, .d01 => .d00 | .d01, .d11 => .d01 | .d11, .d00 => .d00 | .d11, .d10 => .d11 | .d11, .d01 => .d01 | .d11, .d11 => .d10
private def df2Deriv : DualF2 → DualF2 | .d00 => .d00 | .d10 => .d00 | .d01 => .d10 | .d11 => .d10

instance instCDiffRingDualF2 : CDiffRing DualF2 where
  zero := .d00; one := .d10; add := df2Add; neg := id; mul := df2Mul; deriv := df2Deriv
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  deriv_one := rfl
  deriv_add a b := by cases a <;> cases b <;> rfl
  deriv_mul a b := by cases a <;> cases b <;> rfl

theorem inhabited_nontrivial_diff_ring_witness :
    deriv DualF2.d01 = DualF2.d10 ∧ crossProp DualF2.d01 DualF2.d11 3 :=
  ⟨rfl, lucas_algebraic_cross_laws DualF2.d01 DualF2.d11 3⟩

end CDiffRing
end SexticPrymLucas.CardanoWronskianAndLucasCross
