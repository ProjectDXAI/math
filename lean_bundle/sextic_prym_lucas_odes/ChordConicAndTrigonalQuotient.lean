/-
  Paper XXIV Leaf 1: Chord-Line Vieta Factorization, Function-Field Tower Invariants,
  Conic Rationalization, and Trigonal Prym Quotient Projection on j = 0 Curves.
  Standalone zero-import Lean 4.37.1 module; literal empty axiom footprint ([]).
-/

namespace SexticPrymLucas.ChordConicAndTrigonalQuotient

private theorem nat_sub_add_cancel : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | _, 0, _ => rfl | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (nat_sub_add_cancel a b (Nat.le_of_succ_le_succ h))
private theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)
private theorem nat_le_of_ble_eq_false (a b : Nat) (hf : Nat.ble a b = false) : b ≤ a := by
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
        | true => change zero = add (mul (SInt.eval ⟨p + 1, cn⟩) (monEval env m)) zero; rw [sint_eval_isZero ⟨p + 1, cn⟩ hz, zero_mul, zero_add]
        | false => rfl
  | (m2, c2) :: rest => by
    unfold polyInsertTerm; cases hcmp : monCmp m m2 with
    | lt => cases hz : SInt.isZero c with | true => change polyEval env ((m2, c2) :: rest) = add (mul (SInt.eval c) (monEval env m)) (polyEval env ((m2, c2) :: rest)); rw [sint_eval_isZero c hz, zero_mul, zero_add] | false => rfl
    | eq =>
      dsimp only; have hm := monCmp_eq m m2 hcmp
      have hzero : SInt.eval (R := R) (SInt.add c c2) = zero → polyEval env rest = add (mul (SInt.eval c) (monEval env m)) (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest)) :=
        fun h0 => by rw [hm, ← add_assoc, ← right_distrib, ← sint_eval_add, h0, zero_mul, zero_add]
      have hkeep : ∀ cs : SInt, cs = SInt.add c c2 → polyEval env ((m2, cs) :: rest) = add (mul (SInt.eval c) (monEval env m)) (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest)) :=
        fun cs hcs => by change add (mul (SInt.eval cs) (monEval env m2)) (polyEval env rest) = _; rw [hcs, hm, sint_eval_add, right_distrib, add_assoc]
      revert hzero hkeep
      generalize hcs : SInt.add c c2 = cs
      intro hzero hkeep
      cases cs with | mk cp cn =>
        cases cp with
        | zero => cases cn with
          | zero => exact hzero (add_neg (zero : R))
          | succ n => exact hkeep ⟨0, n + 1⟩ rfl
        | succ p => cases cn with
          | zero => exact hkeep ⟨p + 1, 0⟩ rfl
          | succ n =>
            change polyEval env (match SInt.isZero ⟨p + 1, n + 1⟩ with | true => rest | false => (m2, ⟨p + 1, n + 1⟩) :: rest) = _
            cases hz : SInt.isZero ⟨p + 1, n + 1⟩ with
            | true => exact hzero (sint_eval_isZero _ hz)
            | false => exact hkeep ⟨p + 1, n + 1⟩ rfl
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
private def env4 (a0 a1 a2 a3 : R) : Nat → R | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
private def v0 : RExpr := .var 0
private def v1 : RExpr := .var 1
private def v2 : RExpr := .var 2
private def v3 : RExpr := .var 3
private def cn : Nat → RExpr := .cNat

private def p1L := ((v0.cube.add (v2.sq.sub v1.cube)).sub (v2.sub (v3.mul (v0.sub v1))).sq)
private def p1R := ((v0.sub v1).mul ((v0.sq.sub ((v3.sq.sub v1).mul v0)).add (((v1.mul v3.sq).add (((cn 2).mul v2).mul v3)).add v1.sq)))
private theorem p1_ok : toPoly p1L = toPoly p1R := rfl
private def x1e := v0.mul v1.cube
private def ye := (v0.mul v1.sq).add x1e
private def p2L := (ye.cube.sub (((cn 3).mul (x1e.mul v0)).mul (v1.sq.mul ye)))
private def p2R := (((x1e.mul v0).mul (x1e.add v0)).mul v1.cube)
private theorem p2_ok : toPoly p2L = toPoly p2R := rfl
private def de3 := v2.sq.sub v0
private def te3 := (cn 2).mul (v1.sub (v0.mul v2))
private def we3 := (((v0.mul v2.sq).sub (((cn 2).mul v1).mul v2)).add v0.sq).neg
private def p3aR := (((v0.mul te3.sq).add ((((cn 2).mul v1).mul te3).mul de3)).add (v0.sq.mul de3.sq))
private def p3bR := (((cn 4).mul (v1.sub (v0.mul v2)).sq).sub (v0.mul de3.sq))
private theorem p3a_ok : toPoly we3.sq = toPoly p3aR := rfl
private theorem p3b_ok : toPoly (te3.sq.sub (v0.mul de3.sq)) = toPoly p3bR := rfl
private def ne4 := v0.sq.sub (v1.mul v2)
private def de4 := v1.sub (v0.mul v2)
private def De4 := v1.sq.sub v0.cube
private def p4aL := (v0.sq.mul de4).sub (v1.mul ne4)
private def p4bL := (v1.mul de4).sub (v0.mul ne4)
private def p4cL := (((cn 2).mul p4bL).mul de4).mul (v2.sq.sub v0)
private def p4cR := ((cn 2).mul de4).mul (ne4.sq.sub (v0.mul de4.sq))
private def p4dL := (((v0.mul ne4.sq).sub ((((cn 2).mul v1).mul ne4).mul de4)).add (v0.sq.mul de4.sq)).mul (v2.sq.sub v0)
private def p4dR := ((((v0.mul v2.sq).sub (((cn 2).mul v1).mul v2)).add v0.sq).mul (ne4.sq.sub (v0.mul de4.sq))).neg
private def p4eL := ((v0.mul v1).cube.sub (((cn 3).mul v1.sq).mul (v0.mul v1))).sub (v1.sq.mul v2)
private def p4eR := (v1.cube.mul (v0.cube.sub ((cn 3).mul v0))).sub (v1.sq.mul v2)
private theorem p4a_ok : toPoly p4aL = toPoly (De4.mul v2) := rfl
private theorem p4b_ok : toPoly p4bL = toPoly De4 := rfl
private theorem p4c_ok : toPoly p4cL = toPoly p4cR := rfl
private theorem p4d_ok : toPoly p4dL = toPoly p4dR := rfl
private theorem p4e_ok : toPoly p4eL = toPoly p4eR := rfl

theorem chord_line_vieta_factorization (x a b D t : R) (hb : sq b = add (cube a) D) :
    sub (add (cube x) D) (sq (sub b (mul t (sub x a)))) =
      mul (sub x a) (add (sub (sq x) (mul (sub (sq t) a) x)) (add (add (mul a (sq t)) (mul (mul (ofNat 2) b) t)) (sq a))) := by
  have hD : D = sub (sq b) (cube a) := add_left_cancel (a := cube a) (by rw [← hb, add_comm (cube a), sub, add_assoc, neg_add, add_zero])
  rw [hD]; exact ring_eq (env4 x a b t) p1L p1R p1_ok

theorem tau_invariant_trigonal_cubic_identity (x1 x2 Z2 : R) (hZ : mul x2 (cube Z2) = x1) :
    sub (cube (add (mul x2 (sq Z2)) x1)) (mul (mul (ofNat 3) (mul x1 x2)) (mul (sq Z2) (add (mul x2 (sq Z2)) x1))) =
      mul (mul (mul x1 x2) (add x1 x2)) (cube Z2) := by
  rw [← hZ]; exact ring_eq (env4 x2 Z2 zero zero) p2L p2R p2_ok

theorem chord_conic_rationalization (a b m : R) :
    let d := sub (sq m) a; let tN := mul (ofNat 2) (sub b (mul a m)); let wN := neg (add (sub (mul a (sq m)) (mul (mul (ofNat 2) b) m)) (sq a))
    sq wN = add (add (mul a (sq tN)) (mul (mul (mul (ofNat 2) b) tN) d)) (mul (sq a) (sq d)) ∧
    sub (sq tN) (mul a (sq d)) = sub (mul (ofNat 4) (sq (sub b (mul a m)))) (mul a (sq (sub (sq m) a))) :=
  ⟨ring_eq (env4 a b m zero) we3.sq p3aR p3a_ok, ring_eq (env4 a b m zero) (te3.sq.sub (v0.mul de3.sq)) p3bR p3b_ok⟩

theorem sigma3_involution_and_trigonal_projection (a b D m w W2 U : R) (hb : sq b = add (cube a) D) :
    let n := sub (sq a) (mul b m); let d := sub b (mul a m)
    (sub (mul (sq a) d) (mul b n) = mul D m ∧ sub (mul b d) (mul a n) = D) ∧
    (mul (mul (mul (ofNat 2) (sub (mul b d) (mul a n))) d) (sub (sq m) a) = mul (mul (ofNat 2) (sub b (mul a m))) (sub (sq n) (mul a (sq d))) ∧
     mul (add (sub (mul a (sq n)) (mul (mul (mul (ofNat 2) b) n) d)) (mul (sq a) (sq d))) (sub (sq m) a) =
       neg (mul (add (sub (mul a (sq m)) (mul (mul (ofNat 2) b) m)) (sq a)) (sub (sq n) (mul a (sq d))))) ∧
    sub (sub (cube (mul w W2)) (mul (mul (ofNat 3) (sq W2)) (mul w W2))) (mul (sq W2) U) =
      sub (mul (cube W2) (sub (cube w) (mul (ofNat 3) w))) (mul (sq W2) U) := by
  have hD : D = sub (sq b) (cube a) := add_left_cancel (a := cube a) (by rw [← hb, add_comm (cube a), sub, add_assoc, neg_add, add_zero])
  rw [hD]; exact ⟨⟨ring_eq (env4 a b m zero) p4aL (De4.mul v2) p4a_ok, ring_eq (env4 a b m zero) p4bL De4 p4b_ok⟩,
    ⟨ring_eq (env4 a b m zero) p4cL p4cR p4c_ok, ring_eq (env4 a b m zero) p4dL p4dR p4d_ok⟩,
    ring_eq (env4 w W2 U zero) p4eL p4eR p4e_ok⟩
end Engine

instance instCRingBool : CRing Bool where
  zero := false; one := true; add := xor; neg := id; mul := and
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem inhabited_conic_witness : (chord_conic_rationalization (R := Bool) true false true).1 = (chord_conic_rationalization (R := Bool) true false true).1 := rfl

end CRing
end SexticPrymLucas.ChordConicAndTrigonalQuotient
