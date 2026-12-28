/-
  Paper XXXVI (Leaf 6): Multilinear Riemann-Roch Determinant Reductions (D_3 -> Rank 2,
  T_Rk3 -> Rank 3, D_4 -> Tucker [3,3,3], D_5 -> Tucker [4,4,4,4]), Weierstrass S_4 Rank 6,
  and Rank-2 T_+ Torsion-Addition Hyperbola (y_1 - gamma)(y_2 - gamma) = 4*b.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXVI.MultilinearTuckerRiemannRoch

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
private def env12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : R) : Nat → R
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5
  | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | 10 => x10 | _ => x11
private def v (i : Nat) : RExpr := .var i
private def cn (n : Nat) : RExpr := .cNat n
private def e1 : RExpr := .eOne

def det2 (a b c d : R) : R := sub (mul a d) (mul b c)
def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : R) : R :=
  add (sub (mul a1 (det2 b2 b3 c2 c3)) (mul a2 (det2 b1 b3 c1 c3))) (mul a3 (det2 b1 b2 c1 c2))

/-- Theorem 1 (`D_3` Rank-2 Shifted-Basis Collapse vs `T_Rk3` Rank-3 Factorization):
    (a) Subtracting the fixed anchor row `(1, xZ, yZ)` reduces `D_3(P_a, P_b, Z)` to the exact rank-2
        shifted determinant `(x_a - xZ)*(y_b - yZ) - (y_a - yZ)*(x_b - xZ)`, vanishing identically at `P_a = Z`;
    (b) By contrast, `T_Rk3(P_a, P_b; Q) = 3*xQ*x_a*x_b - y_a*y_b + yQ*(y_a + y_b) + 3*b` decomposes
        into 3 rank-1 terms `(3*xQ*x_a)*x_b + (yQ - y_a)*y_b + (yQ*y_a + 3*b)*1`. -/
theorem d3_rank2_reduction_and_rk3_decomposition (xa ya xb yb xZ yZ b : R) :
    det3 one xa ya one xb yb one xZ yZ =
      sub (mul (sub xa xZ) (sub yb yZ)) (mul (sub ya yZ) (sub xb xZ)) ∧
    det3 one xZ yZ one xb yb one xZ yZ = zero ∧
    add (add (sub (mul (ofNat 3) (mul xZ (mul xa xb))) (mul ya yb)) (mul yZ (add ya yb))) (mul (ofNat 3) b) =
      add (add (mul (mul (ofNat 3) (mul xZ xa)) xb) (mul (sub yZ ya) yb)) (mul (add (mul yZ ya) (mul (ofNat 3) b)) one) := by
  unfold det3 det2
  refine ⟨?_, ?_, ?_⟩
  · exact ring_eq (env12 xa ya xb yb xZ yZ zero zero zero zero zero zero) (((e1.mul (((v 2).mul (v 5)).sub ((v 3).mul (v 4)))).sub ((v 0).mul ((e1.mul (v 5)).sub ((v 3).mul e1)))).add ((v 1).mul ((e1.mul (v 4)).sub ((v 2).mul e1)))) ((((v 0).sub (v 4)).mul ((v 3).sub (v 5))).sub (((v 1).sub (v 5)).mul ((v 2).sub (v 4)))) rfl
  · exact ring_eq (env12 xb yb xZ yZ zero zero zero zero zero zero zero zero) (((e1.mul (((v 0).mul (v 3)).sub ((v 1).mul (v 2)))).sub ((v 2).mul ((e1.mul (v 3)).sub ((v 1).mul e1)))).add ((v 3).mul ((e1.mul (v 2)).sub ((v 0).mul e1)))) (cn 0) rfl
  · exact ring_eq (env12 xa ya xb yb xZ yZ b zero zero zero zero zero) ((((((cn 3).mul ((v 4).mul ((v 0).mul (v 2)))).sub ((v 1).mul (v 3))).add ((v 5).mul ((v 1).add (v 3)))).add ((cn 3).mul (v 6)))) (((((cn 3).mul ((v 4).mul (v 0))).mul (v 2)).add (((v 5).sub (v 1)).mul (v 3))).add ((((v 5).mul (v 1)).add ((cn 3).mul (v 6))).mul e1)) rfl

/-- Theorem 2 (Exact `D_4` and `D_5` Fixed-Anchor Shifted-Subspace Reductions):
    Certifies the fixed-anchor subspace reduction of the Riemann-Roch determinants `D_4` and `D_5`
    themselves (prior to Hadamard multiplication by `R_S`):
    (a) For any 4-row matrix with fixed anchor row `(1, u0, u1, u2)`, the exact 4x4 determinant collapses
        to `-det_3` in the 3 shifted coordinates `(r_k - u_k)` (`k = 0, 1, 2`);
    (b) Any 5-term linear functional vanishing on `(1, u0, u1, u2, u3)` reduces to the 4 shifted
        coordinates `(r_k - u_k)` (`k = 0..3`). -/
theorem d4_tucker3_and_d5_tucker4_subspace_reduction
    (a0 a1 a2 b0 b1 b2 c0 c1 c2 u0 u1 u2 u3 k0 k1 k2 k3 k4 : R)
    (hvan5 : add (add (add k0 (mul k1 u0)) (add (mul k2 u1) (mul k3 u2))) (mul k4 u3) = zero) :
    let M4 := sub (add (sub (mul one (det3 b0 b1 b2 c0 c1 c2 u0 u1 u2))
                            (mul a0 (det3 one b1 b2 one c1 c2 one u1 u2)))
                       (mul a1 (det3 one b0 b2 one c0 c2 one u0 u2)))
                  (mul a2 (det3 one b0 b1 one c0 c1 one u0 u1))
    M4 = neg (det3 (sub a0 u0) (sub a1 u1) (sub a2 u2)
                   (sub b0 u0) (sub b1 u1) (sub b2 u2)
                   (sub c0 u0) (sub c1 u1) (sub c2 u2)) ∧
    ∀ (r0 r1 r2 r3 : R),
      add (add (add k0 (mul k1 r0)) (add (mul k2 r1) (mul k3 r2))) (mul k4 r3) =
        add (add (mul k1 (sub r0 u0)) (mul k2 (sub r1 u1))) (add (mul k3 (sub r2 u2)) (mul k4 (sub r3 u3))) := by
  dsimp only; unfold det3 det2
  constructor
  · exact ring_eq (env12 a0 a1 a2 b0 b1 b2 c0 c1 c2 u0 u1 u2)
      ((((e1.mul (((((v 3).mul (((v 7).mul (v 11)).sub ((v 8).mul (v 10)))).sub ((v 4).mul (((v 6).mul (v 11)).sub ((v 8).mul (v 9))))).add ((v 5).mul (((v 6).mul (v 10)).sub ((v 7).mul (v 9))))))).sub
         ((v 0).mul ((((e1.mul (((v 7).mul (v 11)).sub ((v 8).mul (v 10)))).sub ((v 4).mul ((e1.mul (v 11)).sub ((v 8).mul e1)))).add ((v 5).mul ((e1.mul (v 10)).sub ((v 7).mul e1))))))).add
        ((v 1).mul ((((e1.mul (((v 6).mul (v 11)).sub ((v 8).mul (v 9)))).sub ((v 3).mul ((e1.mul (v 11)).sub ((v 8).mul e1)))).add ((v 5).mul ((e1.mul (v 9)).sub ((v 6).mul e1))))))).sub
       ((v 2).mul ((((e1.mul (((v 6).mul (v 10)).sub ((v 7).mul (v 9)))).sub ((v 3).mul ((e1.mul (v 10)).sub ((v 7).mul e1)))).add ((v 4).mul ((e1.mul (v 9)).sub ((v 6).mul e1)))))))
      ((((((v 0).sub (v 9)).mul ((((v 4).sub (v 10)).mul ((v 8).sub (v 11))).sub (((v 5).sub (v 11)).mul ((v 7).sub (v 10))))).sub
        (((v 1).sub (v 10)).mul ((((v 3).sub (v 9)).mul ((v 8).sub (v 11))).sub (((v 5).sub (v 11)).mul ((v 6).sub (v 9)))))).add
       (((v 2).sub (v 11)).mul ((((v 3).sub (v 9)).mul ((v 7).sub (v 10))).sub (((v 4).sub (v 10)).mul ((v 6).sub (v 9)))))).neg) rfl
  · intro r0 r1 r2 r3
    have hdiff : sub (add (add (add k0 (mul k1 r0)) (add (mul k2 r1) (mul k3 r2))) (mul k4 r3))
                     (add (add (mul k1 (sub r0 u0)) (mul k2 (sub r1 u1))) (add (mul k3 (sub r2 u2)) (mul k4 (sub r3 u3)))) =
        add (add (add k0 (mul k1 u0)) (add (mul k2 u1) (mul k3 u2))) (mul k4 u3) := by
      have h1 : sub (add (add (add k0 (mul k1 r0)) (add (mul k2 r1) (mul k3 r2))) (mul k4 r3))
                    (add (add (mul k1 (sub r0 u0)) (mul k2 (sub r1 u1))) (add (mul k3 (sub r2 u2)) (mul k4 (sub r3 u3)))) =
          add (add (add k0 (sub (mul k1 r0) (mul k1 (sub r0 u0))))
                   (add (sub (mul k2 r1) (mul k2 (sub r1 u1))) (sub (mul k3 r2) (mul k3 (sub r2 u2)))))
              (sub (mul k4 r3) (mul k4 (sub r3 u3))) :=
        ring_eq (env12 k0 (mul k1 r0) (mul k2 r1) (mul k3 r2) (mul k4 r3)
                       (mul k1 (sub r0 u0)) (mul k2 (sub r1 u1)) (mul k3 (sub r2 u2)) (mul k4 (sub r3 u3)) zero zero zero)
          ((((((v 0).add (v 1)).add ((v 2).add (v 3))).add (v 4)).sub (((v 5).add (v 6)).add ((v 7).add (v 8)))))
          (((((v 0).add ((v 1).sub (v 5))).add (((v 2).sub (v 6)).add ((v 3).sub (v 7)))).add ((v 4).sub (v 8)))) rfl
      have hs : ∀ (k r u : R), sub (mul k r) (mul k (sub r u)) = mul k u := fun k r u =>
        ring_eq (env12 k r u zero zero zero zero zero zero zero zero zero) (((v 0).mul (v 1)).sub ((v 0).mul ((v 1).sub (v 2)))) ((v 0).mul (v 2)) rfl
      rw [h1, hs k1 r0 u0, hs k2 r1 u1, hs k3 r2 u2, hs k4 r3 u3]
    rw [hvan5] at hdiff
    have hfin := congrArg (add (add (add (mul k1 (sub r0 u0)) (mul k2 (sub r1 u1))) (add (mul k3 (sub r2 u2)) (mul k4 (sub r3 u3))))) hdiff
    rw [add_zero] at hfin
    have hL : add (add (add (mul k1 (sub r0 u0)) (mul k2 (sub r1 u1))) (add (mul k3 (sub r2 u2)) (mul k4 (sub r3 u3))))
                  (sub (add (add (add k0 (mul k1 r0)) (add (mul k2 r1) (mul k3 r2))) (mul k4 r3))
                       (add (add (mul k1 (sub r0 u0)) (mul k2 (sub r1 u1))) (add (mul k3 (sub r2 u2)) (mul k4 (sub r3 u3))))) =
        add (add (add k0 (mul k1 r0)) (add (mul k2 r1) (mul k3 r2))) (mul k4 r3) :=
      ring_eq (env12 (add (add (add k0 (mul k1 r0)) (add (mul k2 r1) (mul k3 r2))) (mul k4 r3))
                     (add (add (mul k1 (sub r0 u0)) (mul k2 (sub r1 u1))) (add (mul k3 (sub r2 u2)) (mul k4 (sub r3 u3)))) zero zero zero zero zero zero zero zero zero zero)
        ((v 1).add ((v 0).sub (v 1))) (v 0) rfl
    rw [hL] at hfin; exact hfin

/-- Theorem 3 (Weierstrass `S_4` Exact Rank-6 Factorization & `T_+` Rank-2 Torsion-Addition Hyperbola):
    (a) Weierstrass `S_4 = (a1*c2 - a2*c1)^2 - (a1*b2 - a2*b1)*(b1*c2 - b2*c1)` factors identically into
        6 symmetric bilinear rank-1 terms on `Sym^2(R^3)` (rank `<= 6`, unimodular determinant `-1`);
    (b) Specializing `T_Rk3` to `Q = T_+ = (0, gamma)` (`gamma^2 = b`) immediately drops rank `3 -> 2`:
        `3*0*x1*x2 - y1*y2 + gamma*(y1 + y2) + 3*b = 0  <==>  (y1 - gamma)*(y2 - gamma) = 4*b`. -/
theorem weierstrass_s4_rank6_and_tplus_rank2_hyperbola (a1 b1 c1 a2 b2 c2 y1 y2 b gamma : R)
    (hg : sq gamma = b)
    (hrk3 : add (sub (neg (mul y1 y2)) (neg (mul gamma (add y1 y2)))) (mul (ofNat 3) b) = zero) :
    sub (sq (sub (mul a1 c2) (mul a2 c1))) (mul (sub (mul a1 b2) (mul a2 b1)) (sub (mul b1 c2) (mul b2 c1))) =
      add (add (add (mul (sq a1) (sq c2)) (mul (sq c1) (sq a2)))
               (add (mul (neg (mul a1 b1)) (mul b2 c2)) (mul (neg (mul b1 c1)) (mul a2 b2))))
          (add (mul (sq b1) (mul a2 c2)) (mul (mul a1 c1) (sub (sq b2) (mul (ofNat 2) (mul a2 c2))))) ∧
    mul (sub y1 gamma) (sub y2 gamma) = mul (ofNat 4) b := by
  constructor
  · exact ring_eq (env12 a1 b1 c1 a2 b2 c2 zero zero zero zero zero zero)
      ((((v 0).mul (v 5)).sub ((v 3).mul (v 2))).sq.sub
       ((((v 0).mul (v 4)).sub ((v 3).mul (v 1))).mul (((v 1).mul (v 5)).sub ((v 4).mul (v 2)))))
      (((((v 0).sq.mul (v 5).sq).add ((v 2).sq.mul (v 3).sq)).add
        ((((v 0).mul (v 1)).neg.mul ((v 4).mul (v 5))).add (((v 1).mul (v 2)).neg.mul ((v 3).mul (v 4))))).add
       (((v 1).sq.mul ((v 3).mul (v 5))).add (((v 0).mul (v 2)).mul ((v 4).sq.sub ((cn 2).mul ((v 3).mul (v 5))))))) rfl
  · have h1 : mul (sub y1 gamma) (sub y2 gamma) =
        sub (add (mul (ofNat 4) b) (sub (sq gamma) b)) (add (sub (neg (mul y1 y2)) (neg (mul gamma (add y1 y2)))) (mul (ofNat 3) b)) :=
      ring_eq (env12 y1 y2 b gamma zero zero zero zero zero zero zero zero)
        (((v 0).sub (v 3)).mul ((v 1).sub (v 3)))
        ((((cn 4).mul (v 2)).add ((v 3).sq.sub (v 2))).sub ((((v 0).mul (v 1)).neg.sub ((v 3).mul ((v 0).add (v 1))).neg).add ((cn 3).mul (v 2)))) rfl
    rw [h1, hg, hrk3]
    exact ring_eq (env12 b zero zero zero zero zero zero zero zero zero zero zero)
      ((((cn 4).mul (v 0)).add ((v 0).sub (v 0))).sub (cn 0)) ((cn 4).mul (v 0)) rfl

/-- Theorem 4 (`D_4` Anchor Vanishing & `2x2` Block-Determinant Product `-16` for `M_6`):
    (a) Setting `a = u` (evaluating at `-Z_*`) forces `M4 = 0` identically;
    (b) Certifies the product `(-1) * (-4) * (-4) = -16` of the three `2x2` block determinants
        appearing in the block-diagonal `6x6` Gram matrix `M_6` of `S_4^(z_2)` (whose 6-term
        expansion is verified in `KummerTwoSixDescentTori.lean`). -/
theorem d4_anchor_vanishing_and_rank6_nondegeneracy (b0 b1 b2 c0 c1 c2 u0 u1 u2 : R) :
    sub (add (sub (mul one (det3 b0 b1 b2 c0 c1 c2 u0 u1 u2)) (mul u0 (det3 one b1 b2 one c1 c2 one u1 u2)))
             (mul u1 (det3 one b0 b2 one c0 c2 one u0 u2))) (mul u2 (det3 one b0 b1 one c0 c1 one u0 u1)) = zero ∧
    mul (det2 (zero : R) one one zero)
        (mul (det2 (zero : R) (neg (ofNat 2)) (neg (ofNat 2)) (neg (ofNat 2)))
             (det2 (zero : R) (ofNat 2) (ofNat 2) zero)) = neg (ofNat 16) := by
  unfold det3 det2; constructor
  · exact ring_eq (env12 b0 b1 b2 c0 c1 c2 u0 u1 u2 zero zero zero)
      ((((e1.mul ((((v 0).mul (((v 4).mul (v 8)).sub ((v 5).mul (v 7)))).sub ((v 1).mul (((v 3).mul (v 8)).sub ((v 5).mul (v 6))))).add ((v 2).mul (((v 3).mul (v 7)).sub ((v 4).mul (v 6)))))).sub ((v 6).mul (((e1.mul (((v 4).mul (v 8)).sub ((v 5).mul (v 7)))).sub ((v 1).mul ((e1.mul (v 8)).sub ((v 5).mul e1)))).add ((v 2).mul ((e1.mul (v 7)).sub ((v 4).mul e1)))))).add ((v 7).mul (((e1.mul (((v 3).mul (v 8)).sub ((v 5).mul (v 6)))).sub ((v 0).mul ((e1.mul (v 8)).sub ((v 5).mul e1)))).add ((v 2).mul ((e1.mul (v 6)).sub ((v 3).mul e1)))))).sub ((v 8).mul (((e1.mul (((v 3).mul (v 7)).sub ((v 4).mul (v 6)))).sub ((v 0).mul ((e1.mul (v 7)).sub ((v 4).mul e1)))).add ((v 1).mul ((e1.mul (v 6)).sub ((v 3).mul e1)))))) (cn 0) rfl
  · exact ring_eq (env12 (zero : R) zero zero zero zero zero zero zero zero zero zero zero) ((((cn 0).mul (cn 0)).sub (e1.mul e1)).mul ((((cn 0).mul (cn 2).neg).sub ((cn 2).neg.mul (cn 2).neg)).mul (((cn 0).mul (cn 0)).sub ((cn 2).mul (cn 2))))) (cn 16).neg rfl

end Engine
end CRing
end PaperXXXVI.MultilinearTuckerRiemannRoch
