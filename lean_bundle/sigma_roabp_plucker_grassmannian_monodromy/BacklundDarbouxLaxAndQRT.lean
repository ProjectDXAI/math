/-
  Paper XXXV (Leaf 5): Exact 2x2 Non-Commutative Backlund-Darboux Elliptic
  Lax Pair (L_P(z), M_{P,G}(z)), Spectral Nilpotence at z^3 + b = 0, k-Step Monodromy
  Intertwining Pell Factorization, Spectral Eigenvectors, and 4-Term QRT Curve.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXV.BacklundDarbouxLaxAndQRT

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
def det2 {R : Type} [CRing R] (a b c d : R) : R := sub (mul a d) (mul b c)
def qrtBiquad {R : Type} [CRing R] (J A B u v : R) : R := add (add (sub (mul (sq u) (sq v)) (mul J (mul u v))) (mul A (add u v))) B

section Engine
variable {R : Type} [CRing R]
private theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
private theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
private theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
private theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h; rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
private theorem eq_of_sub_zero {a b : R} (h : sub a b = zero) : a = b :=
  add_left_cancel (a := neg b) (by rw [add_comm (neg b) a, ← sub, h, neg_add])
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
private def c1 : RExpr := .eOne
private def eqrt (J A B u vv : RExpr) : RExpr := (((u.sq.mul vv.sq).sub (J.mul (u.mul vv))).add (A.mul (u.add vv))).add B

/-- Theorem 1 (Elliptic Lax Matrix `L_P(z)`: `det L_P(z) = -(z^3 + b)` & `L_P(z)^2 = (z^3 + b) I_2`,
    hence nilpotent whenever the spectral parameter `z` lies at a `2`-torsion abscissa `z^3 + b = 0`). -/
theorem lax_isospectral_and_two_torsion_nilpotence (x y z b : R) (hE : sq y = add (cube x) b) :
    let q := add (add (sq z) (mul x z)) (sq x)
    det2 y (sub z x) q (neg y) = neg (add (cube z) b) ∧
    add (sq y) (mul (sub z x) q) = add (cube z) b ∧
    add (mul y (sub z x)) (mul (sub z x) (neg y)) = zero ∧
    add (mul q y) (mul (neg y) q) = zero := by
  unfold det2; refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : sub (mul y (neg y)) (mul (sub z x) (add (add (sq z) (mul x z)) (sq x))) = neg (add (sq y) (sub (cube z) (cube x))) :=
      ring_eq (env6 x y z zero zero zero) (((v 1).mul (v 1).neg).sub (((v 2).sub (v 0)).mul (((v 2).sq.add ((v 0).mul (v 2))).add (v 0).sq))) ((v 1).sq.add ((v 2).cube.sub (v 0).cube)).neg rfl
    rw [h1, hE]; exact ring_eq (env6 x z b zero zero zero) (((v 0).cube.add (v 2)).add ((v 1).cube.sub (v 0).cube)).neg ((v 1).cube.add (v 2)).neg rfl
  · rw [hE]; exact ring_eq (env6 x z b zero zero zero) (((v 0).cube.add (v 2)).add (((v 1).sub (v 0)).mul (((v 1).sq.add ((v 0).mul (v 1))).add (v 0).sq))) ((v 1).cube.add (v 2)) rfl
  · exact ring_eq (env6 x y z zero zero zero) (((v 1).mul ((v 2).sub (v 0))).add (((v 2).sub (v 0)).mul (v 1).neg)) (cn 0) rfl
  · exact ring_eq (env6 x y z zero zero zero) (((((v 2).sq.add ((v 0).mul (v 2))).add (v 0).sq).mul (v 1)).add ((v 1).neg.mul (((v 2).sq.add ((v 0).mul (v 2))).add (v 0).sq))) (cn 0) rfl

/-- Theorem 2 (Exact `2 x 2` Non-Commutative Backlund-Darboux Elliptic Lax Intertwining). -/
theorem noncommutative_backlund_darboux_intertwining (xP yP xG xQ yQ lam z : R)
    (hch : sq lam = add (add xP xG) xQ) (hsum : add yP yQ = mul lam (sub xP xQ))
    (hdiff : mul lam (sub yP yQ) = add (add (sq xP) (mul xP xQ)) (sq xQ)) :
    let qP := add (add (sq z) (mul xP z)) (sq xP); let qQ := add (add (sq z) (mul xQ z)) (sq xQ); let s := add (add z xP) xQ
    det2 (neg lam) one s (neg lam) = sub xG z ∧
    add (mul yQ (neg lam)) (mul (sub z xQ) s) = add (mul (neg lam) yP) (mul one qP) ∧
    add (mul yQ one) (mul (sub z xQ) (neg lam)) = add (mul (neg lam) (sub z xP)) (mul one (neg yP)) ∧
    add (mul qQ (neg lam)) (mul (neg yQ) s) = add (mul s yP) (mul (neg lam) qP) ∧
    add (mul qQ one) (mul (neg yQ) (neg lam)) = add (mul s (sub z xP)) (mul (neg lam) (neg yP)) := by
  have hyQ : yQ = sub (mul lam (sub xP xQ)) yP := add_left_cancel (a := yP) (by rw [hsum]; unfold sub; rw [add_comm _ (neg yP), ← add_assoc, add_neg, zero_add])
  unfold det2; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : sub (mul (neg lam) (neg lam)) (mul one (add (add z xP) xQ)) = sub (sq lam) (add (add z xP) xQ) :=
      ring_eq (env6 lam z xP xQ zero zero) (((v 0).neg.mul (v 0).neg).sub (c1.mul (((v 1).add (v 2)).add (v 3)))) ((v 0).sq.sub (((v 1).add (v 2)).add (v 3))) rfl
    rw [h1, hch]; exact ring_eq (env6 xP xG xQ z zero zero) ((((v 0).add (v 1)).add (v 2)).sub (((v 3).add (v 0)).add (v 2))) ((v 1).sub (v 3)) rfl
  · apply eq_of_sub_zero
    have h1 : sub (add (mul yQ (neg lam)) (mul (sub z xQ) (add (add z xP) xQ))) (add (mul (neg lam) yP) (mul one (add (add (sq z) (mul xP z)) (sq xP)))) =
        sub (mul lam (sub yP yQ)) (add (add (sq xP) (mul xP xQ)) (sq xQ)) :=
      ring_eq (env6 xP yP xQ yQ lam z)
        (((((v 3).mul (v 4).neg).add (((v 5).sub (v 2)).mul (((v 5).add (v 0)).add (v 2)))).sub
          (((v 4).neg.mul (v 1)).add (c1.mul (((v 5).sq.add ((v 0).mul (v 5))).add (v 0).sq)))))
        (((v 4).mul ((v 1).sub (v 3))).sub (((v 0).sq.add ((v 0).mul (v 2))).add (v 2).sq)) rfl
    rw [h1, hdiff]; exact add_neg _
  · rw [hyQ]; exact ring_eq (env6 xP yP xQ lam z zero) (((((v 3).mul ((v 0).sub (v 2))).sub (v 1)).mul c1).add (((v 4).sub (v 2)).mul (v 3).neg)) (((v 3).neg.mul ((v 4).sub (v 0))).add (c1.mul (v 1).neg)) rfl
  · apply eq_of_sub_zero
    have h1 : sub (add (mul (add (add (sq z) (mul xQ z)) (sq xQ)) (neg lam)) (mul (neg yQ) (add (add z xP) xQ)))
                  (add (mul (add (add z xP) xQ) yP) (mul (neg lam) (add (add (sq z) (mul xP z)) (sq xP)))) =
        mul (add (add z xP) xQ) (sub (mul lam (sub xP xQ)) (add yP yQ)) :=
      ring_eq (env6 xP yP xQ yQ lam z)
        (((((((v 5).sq.add ((v 2).mul (v 5))).add (v 2).sq).mul (v 4).neg).add ((v 3).neg.mul (((v 5).add (v 0)).add (v 2)))).sub
          (((((v 5).add (v 0)).add (v 2)).mul (v 1)).add ((v 4).neg.mul (((v 5).sq.add ((v 0).mul (v 5))).add (v 0).sq)))))
        ((((v 5).add (v 0)).add (v 2)).mul (((v 4).mul ((v 0).sub (v 2))).sub ((v 1).add (v 3)))) rfl
    rw [h1, hsum]; unfold sub; rw [add_neg, mul_zero]
  · apply eq_of_sub_zero
    have h1 : sub (add (mul (add (add (sq z) (mul xQ z)) (sq xQ)) one) (mul (neg yQ) (neg lam)))
                  (add (mul (add (add z xP) xQ) (sub z xP)) (mul (neg lam) (neg yP))) =
        sub (add (add (sq xP) (mul xP xQ)) (sq xQ)) (mul lam (sub yP yQ)) :=
      ring_eq (env6 xP yP xQ yQ lam z)
        (((((((v 5).sq.add ((v 2).mul (v 5))).add (v 2).sq).mul c1).add ((v 3).neg.mul (v 4).neg)).sub
          (((((v 5).add (v 0)).add (v 2)).mul ((v 5).sub (v 0))).add ((v 4).neg.mul (v 1).neg))))
        ((((v 0).sq.add ((v 0).mul (v 2))).add (v 2).sq).sub ((v 4).mul ((v 1).sub (v 3)))) rfl
    rw [h1, hdiff]; exact add_neg _

/-- Theorem 3 (`2D` Intertwining Pell Determinant Identity & Spectral Eigenvectors `L_P(x_R) v_+- = +-y_R v_+-`). -/
theorem intertwining_pell_and_spectral_eigenvectors (U V xP yP xR yR z b : R)
    (hEP : sq yP = add (cube xP) b) (hER : sq yR = add (cube xR) b) :
    det2 (add U (mul V yP)) (mul V (sub z xP)) (mul V (add (add (sq z) (mul xP z)) (sq xP))) (add U (mul V (neg yP))) =
      sub (sq U) (mul (add (cube z) b) (sq V)) ∧
    add (mul yP (sub xR xP)) (mul (sub xR xP) (sub yR yP)) = mul yR (sub xR xP) ∧
    add (mul (add (add (sq xR) (mul xP xR)) (sq xP)) (sub xR xP)) (mul (neg yP) (sub yR yP)) = mul yR (sub yR yP) ∧
    add (mul yP (sub xR xP)) (mul (sub xR xP) (sub (neg yR) yP)) = mul (neg yR) (sub xR xP) ∧
    add (mul (add (add (sq xR) (mul xP xR)) (sq xP)) (sub xR xP)) (mul (neg yP) (sub (neg yR) yP)) = mul (neg yR) (sub (neg yR) yP) := by
  have hcb : sub (cube xR) (sq yR) = sub (cube xP) (sq yP) := by
    rw [hER, hEP]; exact ring_eq (env6 xP xR b zero zero zero) ((v 1).cube.sub ((v 1).cube.add (v 2))) ((v 0).cube.sub ((v 0).cube.add (v 2))) rfl
  unfold det2; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : sub (mul (add U (mul V yP)) (add U (mul V (neg yP)))) (mul (mul V (sub z xP)) (mul V (add (add (sq z) (mul xP z)) (sq xP)))) =
        sub (sq U) (mul (add (sq yP) (sub (cube z) (cube xP))) (sq V)) :=
      ring_eq (env6 U V xP yP z zero) ((((v 0).add ((v 1).mul (v 3))).mul ((v 0).add ((v 1).mul (v 3).neg))).sub (((v 1).mul ((v 4).sub (v 2))).mul ((v 1).mul (((v 4).sq.add ((v 2).mul (v 4))).add (v 2).sq)))) ((v 0).sq.sub (((v 3).sq.add ((v 4).cube.sub (v 2).cube)).mul (v 1).sq)) rfl
    rw [h1, hEP]; exact ring_eq (env6 U V xP z b zero) ((v 0).sq.sub ((((v 2).cube.add (v 4)).add ((v 3).cube.sub (v 2).cube)).mul (v 1).sq)) ((v 0).sq.sub (((v 3).cube.add (v 4)).mul (v 1).sq)) rfl
  · exact ring_eq (env6 xP yP xR yR zero zero) (((v 1).mul ((v 2).sub (v 0))).add (((v 2).sub (v 0)).mul ((v 3).sub (v 1)))) ((v 3).mul ((v 2).sub (v 0))) rfl
  · apply eq_of_sub_zero
    have h1 : sub (add (mul (add (add (sq xR) (mul xP xR)) (sq xP)) (sub xR xP)) (mul (neg yP) (sub yR yP))) (mul yR (sub yR yP)) = sub (sub (cube xR) (sq yR)) (sub (cube xP) (sq yP)) :=
      ring_eq (env6 xP yP xR yR zero zero) ((((((v 2).sq.add ((v 0).mul (v 2))).add (v 0).sq).mul ((v 2).sub (v 0))).add ((v 1).neg.mul ((v 3).sub (v 1)))).sub ((v 3).mul ((v 3).sub (v 1)))) (((v 2).cube.sub (v 3).sq).sub ((v 0).cube.sub (v 1).sq)) rfl
    rw [h1, hcb]; exact add_neg _
  · exact ring_eq (env6 xP yP xR yR zero zero) (((v 1).mul ((v 2).sub (v 0))).add (((v 2).sub (v 0)).mul ((v 3).neg.sub (v 1)))) ((v 3).neg.mul ((v 2).sub (v 0))) rfl
  · apply eq_of_sub_zero
    have h1 : sub (add (mul (add (add (sq xR) (mul xP xR)) (sq xP)) (sub xR xP)) (mul (neg yP) (sub (neg yR) yP))) (mul (neg yR) (sub (neg yR) yP)) = sub (sub (cube xR) (sq yR)) (sub (cube xP) (sq yP)) :=
      ring_eq (env6 xP yP xR yR zero zero) ((((((v 2).sq.add ((v 0).mul (v 2))).add (v 0).sq).mul ((v 2).sub (v 0))).add ((v 1).neg.mul ((v 3).neg.sub (v 1)))).sub ((v 3).neg.mul ((v 3).neg.sub (v 1)))) (((v 2).cube.sub (v 3).sq).sub ((v 0).cube.sub (v 1).sq)) rfl
    rw [h1, hcb]; exact add_neg _

/-- Theorem 4 (`4`-Term Integrable QRT / Somos-4 Biquadratic Conservation Law). -/
theorem qrt_four_term_biquadratic_conservation (J A B vm vk vp : R) :
    sub (mul vm (qrtBiquad J A B vk vp)) (mul vp (qrtBiquad J A B vm vk)) =
      mul (sub vp vm) (sub (mul (sq vk) (mul vp vm)) (add (mul A vk) B)) := by
  unfold qrtBiquad
  exact ring_eq (env6 J A B vm vk vp)
    (((v 3).mul (eqrt (v 0) (v 1) (v 2) (v 4) (v 5))).sub ((v 5).mul (eqrt (v 0) (v 1) (v 2) (v 3) (v 4))))
    (((v 5).sub (v 3)).mul (((v 4).sq.mul ((v 5).mul (v 3))).sub (((v 1).mul (v 4)).add (v 2)))) rfl

end Engine
end CRing
end PaperXXXV.BacklundDarbouxLaxAndQRT
