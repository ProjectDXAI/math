/-
  Paper XXXV (Leaf 4): Buchsbaum-Eisenbud (1977) 5x5 Skew-Symmetric Pfaffian
  Gorenstein Embedding M_5 of E_b in P^4, Rank-2 Bezoutian B_3(d), Semaev S_5
  V_4 Direct-Sum Eigenfunctions, and Zero-x S_4^(y) Self-Dual Cubic Syzygy.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXV.BuchsbaumEisenbudPfaffianAndSemaevS5

private theorem nat_sub_add_cancel : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | _, 0, _ => rfl | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (nat_sub_add_cancel a b (Nat.le_of_succ_le_succ h))
private theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)
private theorem nat_le_of_ble_false (a b : Nat) (hf : Nat.ble a b = false) : b ≤ a := by
  cases Nat.le_total b a with | inl h => exact h | inr hab => have ht := Nat.ble_eq_true_of_le hab; rw [hf] at ht; exact nomatch ht

inductive V4Char where | c0 | c1 | c2 | c3
def v4Xor : V4Char → V4Char → V4Char
  | .c0, x => x | x, .c0 => x | .c1, .c1 => .c0 | .c2, .c2 => .c0 | .c3, .c3 => .c0
  | .c1, .c2 => .c3 | .c2, .c1 => .c3 | .c1, .c3 => .c2 | .c3, .c1 => .c2 | .c2, .c3 => .c1 | .c3, .c2 => .c1
private theorem v4Xor_eq_c0 : ∀ x y : V4Char, v4Xor x y = .c0 → x = y
  | .c0, .c0, _ => rfl | .c1, .c1, _ => rfl | .c2, .c2, _ => rfl | .c3, .c3, _ => rfl
  | .c0, .c1, h | .c0, .c2, h | .c0, .c3, h | .c1, .c0, h | .c1, .c2, h | .c1, .c3, h | .c2, .c0, h | .c2, .c1, h | .c2, .c3, h | .c3, .c0, h | .c3, .c1, h | .c3, .c2, h => nomatch h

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
def pf4 {R : Type} [CRing R] (m01 m02 m03 m12 m13 m23 : R) : R := add (sub (mul m01 m23) (mul m02 m13)) (mul m03 m12)
def Uhom {R : Type} [CRing R] (X Z b : R) : R := sub (sq (sq X)) (mul (ofNat 8) (mul b (mul X (cube Z))))
def Vhom {R : Type} [CRing R] (X Z b : R) : R := mul Z (add (cube X) (mul b (cube Z)))
def ghom {R : Type} [CRing R] (X Z b e : R) : R :=
  sub (add (add (add (sq (sq X)) (mul (ofNat 2) (mul e (mul (cube X) Z)))) (mul (ofNat 6) (mul (sq e) (mul (sq X) (sq Z)))))
           (mul (ofNat 4) (mul b (mul X (cube Z))))) (mul (ofNat 4) (mul b (mul e (sq (sq Z)))))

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
private def epf4 (a b c d e f : RExpr) : RExpr := ((a.mul f).sub (b.mul e)).add (c.mul d)
private def eq1 : RExpr := ((v 0).mul (v 3)).sub (v 1).sq
private def eq2 : RExpr := ((v 0).mul (v 4)).sub ((v 1).mul (v 2))
private def eq3 : RExpr := ((v 1).mul (v 4)).sub ((v 2).mul (v 3))
private def eq4 : RExpr := ((v 2).sq.sub ((v 1).mul (v 3))).sub ((v 5).mul (v 0).sq)
private def eq5 : RExpr := (((v 2).mul (v 4)).sub (v 3).sq).sub ((v 5).mul ((v 0).mul (v 1)))

/-- Theorem 1 (Buchsbaum-Eisenbud `5 x 5` Skew-Symmetric Pfaffian Embedding `M_5(z; b)` & Vanishing on `E_b`). -/
theorem buchsbaum_eisenbud_m5_pfaffians_and_curve (z0 z1 z2 z3 z4 b x y : R) (hE : sq y = add (cube x) b) :
    let q1 := sub (mul z0 z3) (sq z1); let q2 := sub (mul z0 z4) (mul z1 z2); let q3 := sub (mul z1 z4) (mul z2 z3)
    let q4 := sub (sub (sq z2) (mul z1 z3)) (mul b (sq z0)); let q5 := sub (sub (mul z2 z4) (sq z3)) (mul b (mul z0 z1))
    pf4 (neg z1) z3 (neg z4) z2 (neg z3) (neg (mul b z0)) = neg q5 ∧ pf4 z0 (neg z1) z2 z2 (neg z3) (neg (mul b z0)) = q4 ∧
    pf4 zero (neg z1) z2 z3 (neg z4) (neg (mul b z0)) = neg q3 ∧ pf4 zero z0 z2 (neg z1) (neg z4) (neg z3) = q2 ∧ pf4 zero z0 (neg z1) (neg z1) z3 z2 = neg q1 ∧
    sub (sub (sq y) (mul x (sq x))) (mul b (sq one)) = zero ∧ sub (sub (mul y (mul x y)) (sq (sq x))) (mul b (mul one x)) = zero := by
  let e := env6 z0 z1 z2 z3 z4 b; unfold pf4
  refine ⟨ring_eq e (epf4 (v 1).neg (v 3) (v 4).neg (v 2) (v 3).neg ((v 5).mul (v 0)).neg) eq5.neg rfl, ring_eq e (epf4 (v 0) (v 1).neg (v 2) (v 2) (v 3).neg ((v 5).mul (v 0)).neg) eq4 rfl, ring_eq e (epf4 (cn 0) (v 1).neg (v 2) (v 3) (v 4).neg ((v 5).mul (v 0)).neg) eq3.neg rfl, ring_eq e (epf4 (cn 0) (v 0) (v 2) (v 1).neg (v 4).neg (v 3).neg) eq2 rfl, ring_eq e (epf4 (cn 0) (v 0) (v 1).neg (v 1).neg (v 3) (v 2)) eq1.neg rfl, ?_, ?_⟩
  · have h : sub (sub (sq y) (mul x (sq x))) (mul b (sq one)) = sub (sq y) (add (cube x) b) := ring_eq (env6 x y b zero zero zero) (((v 1).sq.sub ((v 0).mul (v 0).sq)).sub ((v 2).mul RExpr.eOne.sq)) ((v 1).sq.sub ((v 0).cube.add (v 2))) rfl; rw [h, hE, sub, add_neg]
  · have h : sub (sub (mul y (mul x y)) (sq (sq x))) (mul b (mul one x)) = mul x (sub (sq y) (add (cube x) b)) := ring_eq (env6 x y b zero zero zero) ((((v 1).mul ((v 0).mul (v 1))).sub (v 0).sq.sq).sub ((v 2).mul (RExpr.eOne.mul (v 0)))) ((v 0).mul ((v 1).sq.sub ((v 0).cube.add (v 2)))) rfl; rw [h, hE, sub, add_neg, mul_zero]

/-- Theorem 2 (Exact Buchsbaum-Eisenbud Gorenstein Syzygy `M_5 * (q5, q4, q3, q2, q1)^T = 0` on `P^4`). -/
theorem buchsbaum_eisenbud_m5_gorenstein_syzygy (z0 z1 z2 z3 z4 b : R) :
    let q1 := sub (mul z0 z3) (sq z1); let q2 := sub (mul z0 z4) (mul z1 z2); let q3 := sub (mul z1 z4) (mul z2 z3)
    let q4 := sub (sub (sq z2) (mul z1 z3)) (mul b (sq z0)); let q5 := sub (sub (mul z2 z4) (sq z3)) (mul b (mul z0 z1))
    add (add (mul z0 q3) (mul (neg z1) q2)) (mul z2 q1) = zero ∧ add (add (mul (neg z1) q3) (mul z3 q2)) (mul (neg z4) q1) = zero ∧
    add (add (add (mul (neg z0) q5) (mul z1 q4)) (mul z2 q2)) (mul (neg z3) q1) = zero ∧ add (add (add (mul z1 q5) (mul (neg z3) q4)) (mul (neg z2) q3)) (mul (neg (mul b z0)) q1) = zero ∧ add (add (add (mul (neg z2) q5) (mul z4 q4)) (mul z3 q3)) (mul (mul b z0) q2) = zero := by
  let e := env6 z0 z1 z2 z3 z4 b
  exact ⟨ring_eq e ((((v 0).mul eq3).add ((v 1).neg.mul eq2)).add ((v 2).mul eq1)) (cn 0) rfl, ring_eq e ((((v 1).neg.mul eq3).add ((v 3).mul eq2)).add ((v 4).neg.mul eq1)) (cn 0) rfl, ring_eq e (((((v 0).neg.mul eq5).add ((v 1).mul eq4)).add ((v 2).mul eq2)).add ((v 3).neg.mul eq1)) (cn 0) rfl, ring_eq e (((((v 1).mul eq5).add ((v 3).neg.mul eq4)).add ((v 2).neg.mul eq3)).add (((v 5).mul (v 0)).neg.mul eq1)) (cn 0) rfl, ring_eq e (((((v 2).neg.mul eq5).add ((v 4).mul eq4)).add ((v 3).mul eq3)).add (((v 5).mul (v 0)).mul eq2)) (cn 0) rfl⟩

/-- Theorem 3 (Rank-2 Symmetric `3 x 3` Bezout Matrix `2*B_3(d)` Nullvector & Exact `2 * Res_{2,2}(c, d)` Identity). -/
theorem bezout_b3_nullvector_and_quadratic_resultant (c0 c1r c2 d0 d1 d2 : R) :
    let b00 := mul (ofNat 2) (sq d0); let b01 := neg (mul d0 d1); let b02 := sub (sq d1) (mul (ofNat 2) (mul d0 d2))
    let b11 := mul (ofNat 2) (mul d0 d2); let b12 := neg (mul d1 d2); let b22 := mul (ofNat 2) (sq d2)
    add (add (mul b00 d2) (mul b01 d1)) (mul b02 d0) = zero ∧ add (add (mul b01 d2) (mul b11 d1)) (mul b12 d0) = zero ∧ add (add (mul b02 d2) (mul b12 d1)) (mul b22 d0) = zero ∧
    add (add (add (mul (sq c2) b00) (mul (ofNat 2) (mul (mul c2 c1r) b01))) (mul (ofNat 2) (mul (mul c2 c0) b02))) (add (add (mul (sq c1r) b11) (mul (ofNat 2) (mul (mul c1r c0) b12))) (mul (sq c0) b22)) =
      mul (ofNat 2) (sub (sq (sub (mul c2 d0) (mul c0 d2))) (mul (sub (mul c2 d1) (mul c1r d2)) (sub (mul c1r d0) (mul c0 d1)))) := by
  let eb00 : RExpr := (cn 2).mul (v 3).sq; let eb01 : RExpr := ((v 3).mul (v 4)).neg; let eb02 : RExpr := (v 4).sq.sub ((cn 2).mul ((v 3).mul (v 5)))
  let eb11 : RExpr := (cn 2).mul ((v 3).mul (v 5)); let eb12 : RExpr := ((v 4).mul (v 5)).neg; let eb22 : RExpr := (cn 2).mul (v 5).sq; let e := env6 c0 c1r c2 d0 d1 d2
  have h2m : ∀ u w : R, mul u (mul (ofNat 2) w) = mul (ofNat 2) (mul u w) := fun u w => by rw [← mul_assoc, mul_comm u (ofNat 2), mul_assoc]
  have hp1 : sq (sub (mul c2 d0) (mul c0 d2)) = add (sub (mul (sq c2) (sq d0)) (mul (ofNat 2) (mul (mul c2 c0) (mul d0 d2)))) (mul (sq c0) (sq d2)) :=
    ring_eq (env6 c0 c2 d0 d2 zero zero) (((v 1).mul (v 2)).sub ((v 0).mul (v 3))).sq ((((v 1).sq.mul (v 2).sq).sub ((cn 2).mul (((v 1).mul (v 0)).mul ((v 2).mul (v 3))))).add ((v 0).sq.mul (v 3).sq)) rfl
  have hp2 : neg (mul (sub (mul c2 d1) (mul c1r d2)) (sub (mul c1r d0) (mul c0 d1))) = add (add (mul (mul c2 c1r) (neg (mul d0 d1))) (mul (mul c2 c0) (sq d1))) (add (mul (sq c1r) (mul d0 d2)) (mul (mul c1r c0) (neg (mul d1 d2)))) :=
    ring_eq e ((((v 2).mul (v 4)).sub ((v 1).mul (v 5))).mul (((v 1).mul (v 3)).sub ((v 0).mul (v 4)))).neg (((((v 2).mul (v 1)).mul ((v 3).mul (v 4)).neg).add (((v 2).mul (v 0)).mul (v 4).sq)).add (((v 1).sq.mul ((v 3).mul (v 5))).add (((v 1).mul (v 0)).mul ((v 4).mul (v 5)).neg))) rfl
  have hcomb : add (add (add (mul (sq c2) (sq d0)) (mul (mul c2 c1r) (neg (mul d0 d1)))) (mul (mul c2 c0) (sub (sq d1) (mul (ofNat 2) (mul d0 d2))))) (add (add (mul (sq c1r) (mul d0 d2)) (mul (mul c1r c0) (neg (mul d1 d2)))) (mul (sq c0) (sq d2))) =
      add (add (sub (mul (sq c2) (sq d0)) (mul (ofNat 2) (mul (mul c2 c0) (mul d0 d2)))) (mul (sq c0) (sq d2))) (add (add (mul (mul c2 c1r) (neg (mul d0 d1))) (mul (mul c2 c0) (sq d1))) (add (mul (sq c1r) (mul d0 d2)) (mul (mul c1r c0) (neg (mul d1 d2))))) := by
    have hd : mul (mul c2 c0) (sub (sq d1) (mul (ofNat 2) (mul d0 d2))) = sub (mul (mul c2 c0) (sq d1)) (mul (ofNat 2) (mul (mul c2 c0) (mul d0 d2))) :=
      ring_eq (env6 (mul c2 c0) (sq d1) (mul d0 d2) zero zero zero) ((v 0).mul ((v 1).sub ((cn 2).mul (v 2)))) (((v 0).mul (v 1)).sub ((cn 2).mul ((v 0).mul (v 2)))) rfl
    rw [hd]; exact ring_eq (env6 (mul (sq c2) (sq d0)) (mul (mul c2 c1r) (neg (mul d0 d1))) (mul (mul c2 c0) (sq d1)) (mul (ofNat 2) (mul (mul c2 c0) (mul d0 d2))) (add (mul (sq c1r) (mul d0 d2)) (mul (mul c1r c0) (neg (mul d1 d2)))) (mul (sq c0) (sq d2))) ((((v 0).add (v 1)).add ((v 2).sub (v 3))).add ((v 4).add (v 5))) ((((v 0).sub (v 3)).add (v 5)).add (((v 1).add (v 2)).add (v 4))) rfl
  refine ⟨ring_eq e (((eb00.mul (v 5)).add (eb01.mul (v 4))).add (eb02.mul (v 3))) (cn 0) rfl, ring_eq e (((eb01.mul (v 5)).add (eb11.mul (v 4))).add (eb12.mul (v 3))) (cn 0) rfl, ring_eq e (((eb02.mul (v 5)).add (eb12.mul (v 4))).add (eb22.mul (v 3))) (cn 0) rfl, ?_⟩
  rw [h2m, h2m, h2m, ← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib]; apply congrArg (mul (ofNat 2)); change _ = add (sq _) (neg _); rw [hp1, hp2, hcomb]

private theorem s4y_h1_aux (s q b : R) : add (neg (mul (ofNat 3) (mul s (mul (add q (mul (ofNat 9) b)) (add q (mul (ofNat 3) b)))))) (mul (ofNat 54) (mul b (mul s (add q b)))) = neg (mul (ofNat 3) (mul s (sq (sub q (mul (ofNat 3) b))))) :=
  ring_eq (env6 s q b zero zero zero) ((((cn 3).mul ((v 0).mul (((v 1).add ((cn 9).mul (v 2))).mul ((v 1).add ((cn 3).mul (v 2)))))).neg).add ((cn 54).mul ((v 2).mul ((v 0).mul ((v 1).add (v 2)))))) (((cn 3).mul ((v 0).mul ((v 1).sub ((cn 3).mul (v 2))).sq)).neg) rfl
private theorem s4y_h3_aux (s q b : R) : add (sub (mul q (sq (add q (mul (ofNat 9) b)))) (mul (ofNat 27) (mul (sq b) (sq s)))) (mul b (sub (mul (ofNat 3) (mul (sq s) (add q (mul (ofNat 6) b)))) (mul (ofNat 27) (sq (add q b))))) = mul (sub q (mul (ofNat 3) b)) (add (sq (sub q (mul (ofNat 3) b))) (mul (ofNat 3) (mul b (sq s)))) := by
  have hq : sub (mul q (sq (add q (mul (ofNat 9) b)))) (mul b (mul (ofNat 27) (sq (add q b)))) = cube (sub q (mul (ofNat 3) b)) := ring_eq (env6 q b zero zero zero zero) (((v 0).mul ((v 0).add ((cn 9).mul (v 1))).sq).sub ((v 1).mul ((cn 27).mul ((v 0).add (v 1)).sq))) ((v 0).sub ((cn 3).mul (v 1))).cube rfl
  have hs : sub (mul b (mul (ofNat 3) (mul (sq s) (add q (mul (ofNat 6) b))))) (mul (ofNat 27) (mul (sq b) (sq s))) = mul (sub q (mul (ofNat 3) b)) (mul (ofNat 3) (mul b (sq s))) := ring_eq (env6 s q b zero zero zero) (((v 2).mul ((cn 3).mul ((v 0).sq.mul ((v 1).add ((cn 6).mul (v 2)))))).sub ((cn 27).mul ((v 2).sq.mul (v 0).sq))) (((v 1).sub ((cn 3).mul (v 2))).mul ((cn 3).mul ((v 2).mul (v 0).sq))) rfl
  have hsp : add (sub (mul q (sq (add q (mul (ofNat 9) b)))) (mul (ofNat 27) (mul (sq b) (sq s)))) (mul b (sub (mul (ofNat 3) (mul (sq s) (add q (mul (ofNat 6) b)))) (mul (ofNat 27) (sq (add q b))))) = add (sub (mul q (sq (add q (mul (ofNat 9) b)))) (mul b (mul (ofNat 27) (sq (add q b))))) (sub (mul b (mul (ofNat 3) (mul (sq s) (add q (mul (ofNat 6) b))))) (mul (ofNat 27) (mul (sq b) (sq s)))) :=
    ring_eq (env6 (mul q (sq (add q (mul (ofNat 9) b)))) (mul (ofNat 27) (mul (sq b) (sq s))) b (mul (ofNat 3) (mul (sq s) (add q (mul (ofNat 6) b)))) (mul (ofNat 27) (sq (add q b))) zero) (((v 0).sub (v 1)).add ((v 2).mul ((v 3).sub (v 4)))) (((v 0).sub ((v 2).mul (v 4))).add (((v 2).mul (v 3)).sub (v 1))) rfl
  rw [hsp, hq, hs]; exact ring_eq (env6 (sub q (mul (ofNat 3) b)) (mul (ofNat 3) (mul b (sq s))) zero zero zero zero) ((v 0).cube.add ((v 0).mul (v 1))) ((v 0).mul ((v 0).sq.add (v 1))) rfl

/-- Theorem 4 (Zero-`x` `S_4^(y)` Self-Dual Cubic Hypersurface Syzygy Over Arbitrary `E_b`). -/
theorem self_dual_z3_cubic_hypersurface_syzygy_general_b (s q b : R) :
    let T := sub q (mul (ofNat 3) b); let M := add (sq T) (mul (ofNat 3) (mul b (sq s))); let a3 := neg (cube s)
    let a2 := sub (mul (ofNat 3) (mul (sq s) (add q (mul (ofNat 6) b)))) (mul (ofNat 27) (sq (add q b)))
    let a1 := add (neg (mul (ofNat 3) (mul s (mul (add q (mul (ofNat 9) b)) (add q (mul (ofNat 3) b)))))) (mul (ofNat 54) (mul b (mul s (add q b))))
    let a0 := sub (mul q (sq (add q (mul (ofNat 9) b)))) (mul (ofNat 27) (mul (sq b) (sq s)))
    a1 = neg (mul (ofNat 3) (mul s (sq T))) ∧ add a1 (mul (ofNat 9) (mul b a3)) = neg (mul (ofNat 3) (mul s M)) ∧ add a0 (mul b a2) = mul T M ∧ mul a1 (sq (add a1 (mul (ofNat 9) (mul b a3)))) = mul (ofNat 27) (mul a3 (sq (add a0 (mul b a2)))) := by
  have h1 := s4y_h1_aux s q b; have h3 := s4y_h3_aux s q b
  have h2 : add (add (neg (mul (ofNat 3) (mul s (mul (add q (mul (ofNat 9) b)) (add q (mul (ofNat 3) b)))))) (mul (ofNat 54) (mul b (mul s (add q b))))) (mul (ofNat 9) (mul b (neg (cube s)))) = neg (mul (ofNat 3) (mul s (add (sq (sub q (mul (ofNat 3) b))) (mul (ofNat 3) (mul b (sq s)))))) := by rw [h1]; exact ring_eq (env6 s (sub q (mul (ofNat 3) b)) b zero zero zero) ((((cn 3).mul ((v 0).mul (v 1).sq)).neg).add ((cn 9).mul ((v 2).mul (v 0).cube.neg))) (((cn 3).mul ((v 0).mul ((v 1).sq.add ((cn 3).mul ((v 2).mul (v 0).sq))))).neg) rfl
  refine ⟨h1, h2, h3, ?_⟩; rw [h2, h1, h3]; exact ring_eq (env6 s (sub q (mul (ofNat 3) b)) (add (sq (sub q (mul (ofNat 3) b))) (mul (ofNat 3) (mul b (sq s)))) zero zero zero) ((((cn 3).mul ((v 0).mul (v 1).sq)).neg).mul (((cn 3).mul ((v 0).mul (v 2))).neg).sq) ((cn 27).mul ((v 0).cube.neg.mul ((v 1).mul (v 2)).sq)) rfl

private theorem v4_xshift (X Z e : R) : add (mul e X) (mul (ofNat 2) (mul (sq e) Z)) = mul e (add X (mul (ofNat 2) (mul e Z))) := ring_eq (env6 X Z e zero zero zero) (((v 2).mul (v 0)).add ((cn 2).mul ((v 2).sq.mul (v 1)))) ((v 2).mul ((v 0).add ((cn 2).mul ((v 2).mul (v 1))))) rfl
private def v4A (u w e : R) : R := sub (sub (sq (sq u)) (mul (ofNat 6) (mul (sq e) (mul (sq u) (sq w))))) (mul (ofNat 4) (mul (cube e) (mul u (cube w))))
private def v4B (u w e : R) : R := add (sub (mul (ofNat 2) (mul (cube u) w)) (mul (ofNat 6) (mul e (mul (sq u) (sq w))))) (mul (ofNat 4) (mul (cube e) (sq (sq w))))
private theorem v4A_scale (X Z e : R) : v4A (add (mul e X) (mul (ofNat 2) (mul (sq e) Z))) (sub X (mul e Z)) e = neg (mul (mul (ofNat 9) (sq (sq e))) (v4A X Z e)) := by
  let w := mul e Z; let a := add X (mul (ofNat 2) w); let d := sub X w; unfold v4A; rw [v4_xshift]
  have h1 : sub (sub (sq (sq (mul e a))) (mul (ofNat 6) (mul (sq e) (mul (sq (mul e a)) (sq d))))) (mul (ofNat 4) (mul (cube e) (mul (mul e a) (cube d)))) = mul (sq (sq e)) (sub (sub (sq (sq a)) (mul (ofNat 6) (mul (sq a) (sq d)))) (mul (ofNat 4) (mul a (cube d)))) := ring_eq (env6 a d e zero zero zero) (((((v 2).mul (v 0)).sq.sq.sub ((cn 6).mul ((v 2).sq.mul (((v 2).mul (v 0)).sq.mul (v 1).sq)))).sub ((cn 4).mul ((v 2).cube.mul (((v 2).mul (v 0)).mul (v 1).cube))))) ((v 2).sq.sq.mul (((v 0).sq.sq.sub ((cn 6).mul ((v 0).sq.mul (v 1).sq))).sub ((cn 4).mul ((v 0).mul (v 1).cube)))) rfl
  have h2 : sub (sub (sq (sq a)) (mul (ofNat 6) (mul (sq a) (sq d)))) (mul (ofNat 4) (mul a (cube d))) = neg (mul (ofNat 9) (sub (sub (sq (sq X)) (mul (ofNat 6) (mul (sq X) (sq w)))) (mul (ofNat 4) (mul X (cube w))))) := ring_eq (env6 X w zero zero zero zero) (((((v 0).add ((cn 2).mul (v 1))).sq.sq.sub ((cn 6).mul (((v 0).add ((cn 2).mul (v 1))).sq.mul ((v 0).sub (v 1)).sq))).sub ((cn 4).mul (((v 0).add ((cn 2).mul (v 1))).mul ((v 0).sub (v 1)).cube)))) (((cn 9).mul (((v 0).sq.sq.sub ((cn 6).mul ((v 0).sq.mul (v 1).sq))).sub ((cn 4).mul ((v 0).mul (v 1).cube)))).neg) rfl
  rw [h1, h2]; exact ring_eq (env6 X Z e zero zero zero) ((v 2).sq.sq.mul (((cn 9).mul (((v 0).sq.sq.sub ((cn 6).mul ((v 0).sq.mul ((v 2).mul (v 1)).sq))).sub ((cn 4).mul ((v 0).mul ((v 2).mul (v 1)).cube)))).neg)) ((((cn 9).mul (v 2).sq.sq).mul (((v 0).sq.sq.sub ((cn 6).mul ((v 2).sq.mul ((v 0).sq.mul (v 1).sq)))).sub ((cn 4).mul ((v 2).cube.mul ((v 0).mul (v 1).cube))))).neg) rfl
private theorem v4B_scale (X Z e : R) : v4B (add (mul e X) (mul (ofNat 2) (mul (sq e) Z))) (sub X (mul e Z)) e = neg (mul (mul (ofNat 9) (sq (sq e))) (v4B X Z e)) := by
  let w := mul e Z; let a := add X (mul (ofNat 2) w); let d := sub X w; unfold v4B; rw [v4_xshift]
  have h1 : add (sub (mul (ofNat 2) (mul (cube (mul e a)) d)) (mul (ofNat 6) (mul e (mul (sq (mul e a)) (sq d))))) (mul (ofNat 4) (mul (cube e) (sq (sq d)))) = mul (cube e) (add (sub (mul (ofNat 2) (mul (cube a) d)) (mul (ofNat 6) (mul (sq a) (sq d)))) (mul (ofNat 4) (sq (sq d)))) := ring_eq (env6 a d e zero zero zero) (((((cn 2).mul (((v 2).mul (v 0)).cube.mul (v 1))).sub ((cn 6).mul ((v 2).mul (((v 2).mul (v 0)).sq.mul (v 1).sq)))).add ((cn 4).mul ((v 2).cube.mul (v 1).sq.sq)))) ((v 2).cube.mul ((((cn 2).mul ((v 0).cube.mul (v 1))).sub ((cn 6).mul ((v 0).sq.mul (v 1).sq))).add ((cn 4).mul (v 1).sq.sq))) rfl
  have h2 : add (sub (mul (ofNat 2) (mul (cube a) d)) (mul (ofNat 6) (mul (sq a) (sq d)))) (mul (ofNat 4) (sq (sq d))) = neg (mul (ofNat 9) (add (sub (mul (ofNat 2) (mul (cube X) w)) (mul (ofNat 6) (mul (sq X) (sq w)))) (mul (ofNat 4) (sq (sq w))))) := ring_eq (env6 X w zero zero zero zero) (((((cn 2).mul (((v 0).add ((cn 2).mul (v 1))).cube.mul ((v 0).sub (v 1)))).sub ((cn 6).mul (((v 0).add ((cn 2).mul (v 1))).sq.mul ((v 0).sub (v 1)).sq))).add ((cn 4).mul ((v 0).sub (v 1)).sq.sq))) (((cn 9).mul ((((cn 2).mul ((v 0).cube.mul (v 1))).sub ((cn 6).mul ((v 0).sq.mul (v 1).sq))).add ((cn 4).mul (v 1).sq.sq))).neg) rfl
  rw [h1, h2]; exact ring_eq (env6 X Z e zero zero zero) ((v 2).cube.mul (((cn 9).mul ((((cn 2).mul ((v 0).cube.mul ((v 2).mul (v 1)))).sub ((cn 6).mul ((v 0).sq.mul ((v 2).mul (v 1)).sq))).add ((cn 4).mul ((v 2).mul (v 1)).sq.sq))).neg)) ((((cn 9).mul (v 2).sq.sq).mul ((((cn 2).mul ((v 0).cube.mul (v 1))).sub ((cn 6).mul ((v 2).mul ((v 0).sq.mul (v 1).sq)))).add ((cn 4).mul ((v 2).cube.mul (v 1).sq.sq)))).neg) rfl
private theorem v4_ge1_aux (X Z e e1 : R) (he1 : sq e1 = neg (add (mul e1 e) (sq e))) : ghom (add (mul e X) (mul (ofNat 2) (mul (sq e) Z))) (sub X (mul e Z)) (neg (cube e)) e1 = neg (mul (mul (ofNat 9) (sq (sq e))) (ghom X Z (neg (cube e)) e1)) := by
  have hspl : ∀ u w : R, ghom u w (neg (cube e)) e1 = add (v4A u w e) (mul e1 (v4B u w e)) := fun u w => by unfold ghom v4A v4B; rw [he1]; exact ring_eq (env6 u w e e1 zero zero) (((((v 0).sq.sq.add ((cn 2).mul ((v 3).mul ((v 0).cube.mul (v 1))))).add ((cn 6).mul ((((v 3).mul (v 2)).add (v 2).sq).neg.mul ((v 0).sq.mul (v 1).sq)))).add ((cn 4).mul ((v 2).cube.neg.mul ((v 0).mul (v 1).cube)))).sub ((cn 4).mul ((v 2).cube.neg.mul ((v 3).mul (v 1).sq.sq)))) ((((v 0).sq.sq.sub ((cn 6).mul ((v 2).sq.mul ((v 0).sq.mul (v 1).sq)))).sub ((cn 4).mul ((v 2).cube.mul ((v 0).mul (v 1).cube)))).add ((v 3).mul ((((cn 2).mul ((v 0).cube.mul (v 1))).sub ((cn 6).mul ((v 2).mul ((v 0).sq.mul (v 1).sq)))).add ((cn 4).mul ((v 2).cube.mul (v 1).sq.sq))))) rfl
  rw [hspl, hspl, v4A_scale, v4B_scale]; exact ring_eq (env6 (mul (ofNat 9) (sq (sq e))) e1 (v4A X Z e) (v4B X Z e) zero zero) (((v 0).mul (v 2)).neg.add ((v 1).mul ((v 0).mul (v 3)).neg)) (((v 0).mul ((v 2).add ((v 1).mul (v 3)))).neg) rfl

/-- Theorem 5 (`V_4` Character-XOR Diagonal Selection & Degree-4 Projective `E_b[2]` Eigenfunction Scalings `+-9 e^4`). -/
theorem semaev_s5_v4_character_block_and_eigenfunctions (a b4 c d : V4Char) (hab : v4Xor a b4 = .c0) (hac : v4Xor a c = .c0) (had : v4Xor a d = .c0)
    (X Z b e e1 : R) (he : add (cube e) b = zero) (he1 : add (add (sq e1) (mul e1 e)) (sq e) = zero) :
    (a = b4 ∧ a = c ∧ a = d) ∧ (let X' := add (mul e X) (mul (ofNat 2) (mul (sq e) Z)); let Z' := sub X (mul e Z); let m9 := mul (ofNat 9) (sq (sq e))
     Uhom X' Z' b = mul m9 (Uhom X Z b) ∧ Vhom X' Z' b = mul m9 (Vhom X Z b) ∧ ghom X' Z' b e = mul m9 (ghom X Z b e) ∧ ghom X' Z' b e1 = neg (mul m9 (ghom X Z b e1))) := by
  have hb : b = neg (cube e) := add_left_cancel (a := cube e) (by rw [he, add_neg])
  have he1sq : sq e1 = neg (add (mul e1 e) (sq e)) := add_left_cancel (a := add (mul e1 e) (sq e)) (by rw [add_comm _ (sq e1), ← add_assoc, he1, add_neg])
  let w := mul e Z; let A := add X (mul (ofNat 2) w); let D := sub X w
  refine ⟨⟨v4Xor_eq_c0 a b4 hab, v4Xor_eq_c0 a c hac, v4Xor_eq_c0 a d had⟩, ?_, ?_, ?_, ?_⟩
  · rw [hb]; unfold Uhom; rw [v4_xshift]
    have h1 : add (sq (sq A)) (mul (ofNat 8) (mul A (cube D))) = mul (ofNat 9) (add (sq (sq X)) (mul (ofNat 8) (mul X (cube w)))) := ring_eq (env6 X w zero zero zero zero) (((v 0).add ((cn 2).mul (v 1))).sq.sq.add ((cn 8).mul (((v 0).add ((cn 2).mul (v 1))).mul ((v 0).sub (v 1)).cube))) ((cn 9).mul ((v 0).sq.sq.add ((cn 8).mul ((v 0).mul (v 1).cube)))) rfl
    have h2 : sub (sq (sq (mul e A))) (mul (ofNat 8) (mul (neg (cube e)) (mul (mul e A) (cube D)))) = mul (sq (sq e)) (add (sq (sq A)) (mul (ofNat 8) (mul A (cube D)))) := ring_eq (env6 A D e zero zero zero) (((v 2).mul (v 0)).sq.sq.sub ((cn 8).mul ((v 2).cube.neg.mul (((v 2).mul (v 0)).mul (v 1).cube)))) ((v 2).sq.sq.mul ((v 0).sq.sq.add ((cn 8).mul ((v 0).mul (v 1).cube)))) rfl
    rw [h2, h1]; exact ring_eq (env6 X Z e zero zero zero) ((v 2).sq.sq.mul ((cn 9).mul ((v 0).sq.sq.add ((cn 8).mul ((v 0).mul ((v 2).mul (v 1)).cube))))) (((cn 9).mul (v 2).sq.sq).mul ((v 0).sq.sq.sub ((cn 8).mul ((v 2).cube.neg.mul ((v 0).mul (v 1).cube))))) rfl
  · rw [hb]; unfold Vhom; rw [v4_xshift]
    have h1 : mul D (sub (cube A) (cube D)) = mul (ofNat 9) (mul w (sub (cube X) (cube w))) := ring_eq (env6 X w zero zero zero zero) (((v 0).sub (v 1)).mul (((v 0).add ((cn 2).mul (v 1))).cube.sub ((v 0).sub (v 1)).cube)) ((cn 9).mul ((v 1).mul ((v 0).cube.sub (v 1).cube))) rfl
    have h2 : mul D (add (cube (mul e A)) (mul (neg (cube e)) (cube D))) = mul (cube e) (mul D (sub (cube A) (cube D))) := ring_eq (env6 A D e zero zero zero) ((v 1).mul (((v 2).mul (v 0)).cube.add ((v 2).cube.neg.mul (v 1).cube))) ((v 2).cube.mul ((v 1).mul ((v 0).cube.sub (v 1).cube))) rfl
    rw [h2, h1]; exact ring_eq (env6 X Z e zero zero zero) ((v 2).cube.mul ((cn 9).mul (((v 2).mul (v 1)).mul ((v 0).cube.sub ((v 2).mul (v 1)).cube)))) (((cn 9).mul (v 2).sq.sq).mul ((v 1).mul ((v 0).cube.add ((v 2).cube.neg.mul (v 1).cube)))) rfl
  · rw [hb]; unfold ghom; rw [v4_xshift]
    have h1 : add (sub (add (add (sq (sq A)) (mul (ofNat 2) (mul (cube A) D))) (mul (ofNat 6) (mul (sq A) (sq D)))) (mul (ofNat 4) (mul A (cube D)))) (mul (ofNat 4) (sq (sq D))) = mul (ofNat 9) (add (sub (add (add (sq (sq X)) (mul (ofNat 2) (mul (cube X) w))) (mul (ofNat 6) (mul (sq X) (sq w)))) (mul (ofNat 4) (mul X (cube w)))) (mul (ofNat 4) (sq (sq w)))) := ring_eq (env6 X w zero zero zero zero) (((((((v 0).add ((cn 2).mul (v 1))).sq.sq.add ((cn 2).mul (((v 0).add ((cn 2).mul (v 1))).cube.mul ((v 0).sub (v 1))))).add ((cn 6).mul (((v 0).add ((cn 2).mul (v 1))).sq.mul ((v 0).sub (v 1)).sq))).sub ((cn 4).mul (((v 0).add ((cn 2).mul (v 1))).mul ((v 0).sub (v 1)).cube))).add ((cn 4).mul ((v 0).sub (v 1)).sq.sq))) ((cn 9).mul ((((((v 0).sq.sq.add ((cn 2).mul ((v 0).cube.mul (v 1)))).add ((cn 6).mul ((v 0).sq.mul (v 1).sq))).sub ((cn 4).mul ((v 0).mul (v 1).cube))).add ((cn 4).mul (v 1).sq.sq)))) rfl
    have h2 : sub (add (add (add (sq (sq (mul e A))) (mul (ofNat 2) (mul e (mul (cube (mul e A)) D)))) (mul (ofNat 6) (mul (sq e) (mul (sq (mul e A)) (sq D))))) (mul (ofNat 4) (mul (neg (cube e)) (mul (mul e A) (cube D))))) (mul (ofNat 4) (mul (neg (cube e)) (mul e (sq (sq D))))) = mul (sq (sq e)) (add (sub (add (add (sq (sq A)) (mul (ofNat 2) (mul (cube A) D))) (mul (ofNat 6) (mul (sq A) (sq D)))) (mul (ofNat 4) (mul A (cube D)))) (mul (ofNat 4) (sq (sq D)))) := ring_eq (env6 A D e zero zero zero) ((((((v 2).mul (v 0)).sq.sq.add ((cn 2).mul ((v 2).mul (((v 2).mul (v 0)).cube.mul (v 1))))).add ((cn 6).mul ((v 2).sq.mul (((v 2).mul (v 0)).sq.mul (v 1).sq)))).add ((cn 4).mul ((v 2).cube.neg.mul (((v 2).mul (v 0)).mul (v 1).cube)))).sub ((cn 4).mul ((v 2).cube.neg.mul ((v 2).mul (v 1).sq.sq)))) ((v 2).sq.sq.mul ((((((v 0).sq.sq.add ((cn 2).mul ((v 0).cube.mul (v 1)))).add ((cn 6).mul ((v 0).sq.mul (v 1).sq))).sub ((cn 4).mul ((v 0).mul (v 1).cube))).add ((cn 4).mul (v 1).sq.sq)))) rfl
    rw [h2, h1]; exact ring_eq (env6 X Z e zero zero zero) ((v 2).sq.sq.mul ((cn 9).mul ((((((v 0).sq.sq.add ((cn 2).mul ((v 0).cube.mul ((v 2).mul (v 1))))).add ((cn 6).mul ((v 0).sq.mul ((v 2).mul (v 1)).sq))).sub ((cn 4).mul ((v 0).mul ((v 2).mul (v 1)).cube))).add ((cn 4).mul ((v 2).mul (v 1)).sq.sq))))) (((cn 9).mul (v 2).sq.sq).mul ((((((v 0).sq.sq.add ((cn 2).mul ((v 2).mul ((v 0).cube.mul (v 1))))).add ((cn 6).mul ((v 2).sq.mul ((v 0).sq.mul (v 1).sq)))).add ((cn 4).mul ((v 2).cube.neg.mul ((v 0).mul (v 1).cube)))).sub ((cn 4).mul ((v 2).cube.neg.mul ((v 2).mul (v 1).sq.sq)))))) rfl
  · rw [hb]; exact v4_ge1_aux X Z e e1 he1sq

end Engine
end CRing
end PaperXXXV.BuchsbaumEisenbudPfaffianAndSemaevS5
