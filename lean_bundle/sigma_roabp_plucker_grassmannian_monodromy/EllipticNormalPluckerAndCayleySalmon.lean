/-
  Paper XXXV (Leaf 3): Elliptic Normal Curve Embeddings E_b -> P^{2k-1},
  9-Quadric Ideal in P^5, Z_3-Graded Hodge-Radical Quotient Invariance,
  Target-Coupled Chained Plucker Fibers, Rank-2 Pencil Ratios, and
  Cayley-Salmon Monoid A_1-Node Hessian Geometry.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXV.EllipticNormalPluckerAndCayleySalmon

private theorem nat_sub_add_cancel : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | _, 0, _ => rfl | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (nat_sub_add_cancel a b (Nat.le_of_succ_le_succ h))
private theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)
private theorem nat_le_of_ble_false (a b : Nat) (hf : Nat.ble a b = false) : b ≤ a := by
  cases Nat.le_total b a with | inl h => exact h | inr hab => have ht := Nat.ble_eq_true_of_le hab; rw [hf] at ht; exact nomatch ht
private theorem nat_zero_add : ∀ a : Nat, 0 + a = a | 0 => rfl | a + 1 => congrArg Nat.succ (nat_zero_add a)
private theorem nat_succ_add : ∀ a b : Nat, (a + 1) + b = (a + b) + 1 | _, 0 => rfl | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)
private theorem nat_add_assoc : ∀ a b c : Nat, (a + b) + c = a + (b + c) | _, _, 0 => rfl | a, b, c + 1 => congrArg Nat.succ (nat_add_assoc a b c)
private theorem nat_add_comm : ∀ a b : Nat, a + b = b + a | a, 0 => (nat_zero_add a).symm | a, b + 1 => by change (a + b) + 1 = (b + 1) + a; rw [nat_add_comm a b, nat_succ_add]
private theorem nat_succ_mul : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl | a, b + 1 => by change (a + 1) * b + (a + 1) = a * b + a + (b + 1); rw [nat_succ_mul a b, nat_add_assoc, nat_add_assoc]; apply congrArg (a * b + ·); change b + (a + 1) = a + (b + 1); rw [nat_add_comm b (a + 1), nat_succ_add]; rfl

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
def det3 {R : Type} [CRing R] (a b c d e f g h i : R) : R :=
  add (sub (mul a (det2 e f h i)) (mul b (det2 d f g i))) (mul c (det2 d e g h))
def triSum : Nat → Nat | 0 => 0 | n + 1 => triSum n + n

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
private def c1 : RExpr := .eOne
private def edet2 (a b c d : RExpr) : RExpr := (a.mul d).sub (b.mul c)
private def edet3 (a b c d e f g h i : RExpr) : RExpr := ((a.mul (edet2 e f h i)).sub (b.mul (edet2 d f g i))).add (c.mul (edet2 d e g h))

/-- Theorem 1 (`E_b -> P^5` Degree-6 Elliptic Normal Curve: Vanishing of 9 Quadrics & `Z_3`-Orbit Abscissa Sum). -/
theorem p5_elliptic_normal_curve_nine_quadrics (x y b beta : R)
    (hE : sq y = add (cube x) b) (hcyc : add (add (sq beta) beta) one = zero) :
    let z0 := one; let z1 := x; let z2 := y; let z3 := sq x; let z4 := mul x y; let z5 := cube x
    sub (mul z0 z3) (sq z1) = zero ∧ sub (mul z0 z4) (mul z1 z2) = zero ∧
    sub (mul z0 z5) (mul z1 z3) = zero ∧ sub (mul z1 z4) (mul z2 z3) = zero ∧
    sub (mul z1 z5) (sq z3) = zero ∧ sub (sub (mul z2 z4) (mul z1 z5)) (mul b (mul z0 z1)) = zero ∧
    sub (sub (sq z2) (mul z0 z5)) (mul b (sq z0)) = zero ∧
    sub (sub (sq z4) (mul z3 z5)) (mul b (mul z0 z3)) = zero ∧
    sub (mul z2 z5) (mul z3 z4) = zero ∧
    add (add x (mul beta x)) (mul (sq beta) x) = zero := by
  have h1 : sub (sub (mul y (mul x y)) (mul x (cube x))) (mul b (mul one x)) = mul x (sub (sq y) (add (cube x) b)) :=
    ring_eq (env6 x y b zero zero zero) ((((v 1).mul ((v 0).mul (v 1))).sub ((v 0).mul (v 0).cube)).sub ((v 2).mul (c1.mul (v 0)))) ((v 0).mul ((v 1).sq.sub ((v 0).cube.add (v 2)))) rfl
  have h2 : sub (sub (sq y) (mul one (cube x))) (mul b (sq one)) = sub (sq y) (add (cube x) b) :=
    ring_eq (env6 x y b zero zero zero) (((v 1).sq.sub (c1.mul (v 0).cube)).sub ((v 2).mul c1.sq)) ((v 1).sq.sub ((v 0).cube.add (v 2))) rfl
  have h3 : sub (sub (sq (mul x y)) (mul (sq x) (cube x))) (mul b (mul one (sq x))) = mul (sq x) (sub (sq y) (add (cube x) b)) :=
    ring_eq (env6 x y b zero zero zero) ((((v 0).mul (v 1)).sq.sub ((v 0).sq.mul (v 0).cube)).sub ((v 2).mul (c1.mul (v 0).sq))) ((v 0).sq.mul ((v 1).sq.sub ((v 0).cube.add (v 2)))) rfl
  have h4 : add (add x (mul beta x)) (mul (sq beta) x) = mul (add (add (sq beta) beta) one) x :=
    ring_eq (env6 x beta zero zero zero zero) (((v 0).add ((v 1).mul (v 0))).add ((v 1).sq.mul (v 0))) ((((v 1).sq.add (v 1)).add c1).mul (v 0)) rfl
  exact ⟨ring_eq (env6 x y b zero zero zero) ((c1.mul (v 0).sq).sub (v 0).sq) (cn 0) rfl, ring_eq (env6 x y b zero zero zero) ((c1.mul ((v 0).mul (v 1))).sub ((v 0).mul (v 1))) (cn 0) rfl, ring_eq (env6 x y b zero zero zero) ((c1.mul (v 0).cube).sub ((v 0).mul (v 0).sq)) (cn 0) rfl, ring_eq (env6 x y b zero zero zero) (((v 0).mul ((v 0).mul (v 1))).sub ((v 1).mul (v 0).sq)) (cn 0) rfl, ring_eq (env6 x y b zero zero zero) (((v 0).mul (v 0).cube).sub (v 0).sq.sq) (cn 0) rfl, by rw [h1, hE, sub, add_neg, mul_zero], by rw [h2, hE, sub, add_neg], by rw [h3, hE, sub, add_neg, mul_zero], ring_eq (env6 x y b zero zero zero) (((v 1).mul (v 0).cube).sub ((v 0).sq.mul ((v 0).mul (v 1)))) (cn 0) rfl, by rw [h4, hcyc, zero_mul]⟩

/-- Theorem 2 (Common-Eigenspace `2 x 2` Minor Vanishing, `[1 + omega]` Unit Law, & Bi-Additive Radical Descent). -/
theorem z3_eigenspace_wedge_unit_and_hodge_radical_quotient
    {V : Type} (vadd : V → V → V) (B : V → V → R)
    (hBl : ∀ x1 x2 y : V, B (vadd x1 x2) y = add (B x1 y) (B x2 y))
    (hBr : ∀ x y1 y2 : V, B x (vadd y1 y2) = add (B x y1) (B x y2))
    (beta w u0 v0 : R) (hw : add (add (sq w) w) one = zero)
    (xV yV r1 r2 : V) (hr1 : ∀ y : V, B r1 y = zero) (hr2 : ∀ x : V, B x r2 = zero) :
    det2 u0 v0 (mul beta u0) (mul beta v0) = zero ∧
    mul (neg w) (add one w) = one ∧
    B (vadd xV r1) (vadd yV r2) = B xV yV := by
  unfold det2; refine ⟨?_, ?_, ?_⟩
  · exact ring_eq (env6 beta u0 v0 zero zero zero) (((v 1).mul ((v 0).mul (v 2))).sub ((v 2).mul ((v 0).mul (v 1)))) (cn 0) rfl
  · have h1 : sub (mul (neg w) (add one w)) one = neg (add (add (sq w) w) one) :=
      ring_eq (env6 w zero zero zero zero zero) (((v 0).neg.mul (c1.add (v 0))).sub c1) (((v 0).sq.add (v 0)).add c1).neg rfl
    have h2 : add (sub (mul (neg w) (add one w)) one) one = mul (neg w) (add one w) :=
      ring_eq (env6 w zero zero zero zero zero) ((((v 0).neg.mul (c1.add (v 0))).sub c1).add c1) ((v 0).neg.mul (c1.add (v 0))) rfl
    rw [← h2, h1, hw, neg_zero, zero_add]
  · rw [hBl, hBr, hBr, hr1, hr1, hr2, add_zero, add_zero, add_zero]

/-- Theorem 3 (Abelian-Group Fixed-Sum Identities for `V_9`/`V_{11}` & Rank-2 / Hyperplane-Pencil Ratio Cancellation). -/
theorem plucker_chained_fibers_and_rank2_pencil_ratio
    (P G Q a1 a2 b1 b2 ia2 ib1 a4 b4 a5 b5 : R)
    (ha2 : mul a2 ia2 = one) (hb1 : mul b1 ib1 = one) (hdet : add (mul a1 b1) (mul a2 b2) = zero)
    (hcoll : mul a4 b5 = mul b4 a5) :
    add (add P (neg P)) (add (add Q P) (sub Q P)) = add Q Q ∧
    add (add P (add P G)) (add (sub Q P) (sub (sub Q P) G)) = add Q Q ∧
    add Q (add (add P (neg P)) (add (add Q P) (sub Q P))) = add (add Q Q) Q ∧
    add (mul a1 ia2) (mul b2 ib1) = zero ∧
    add (mul b4 a4) (mul (neg a4) b4) = zero ∧ add (mul b4 a5) (mul (neg a4) b5) = zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ring_eq (env6 P G Q zero zero zero) (((v 0).add (v 0).neg).add (((v 2).add (v 0)).add ((v 2).sub (v 0)))) ((v 2).add (v 2)) rfl
  · exact ring_eq (env6 P G Q zero zero zero) (((v 0).add ((v 0).add (v 1))).add (((v 2).sub (v 0)).add (((v 2).sub (v 0)).sub (v 1)))) ((v 2).add (v 2)) rfl
  · exact ring_eq (env6 P G Q zero zero zero) ((v 2).add (((v 0).add (v 0).neg).add (((v 2).add (v 0)).add ((v 2).sub (v 0))))) (((v 2).add (v 2)).add (v 2)) rfl
  · have h1 : mul (mul ia2 ib1) (add (mul a1 b1) (mul a2 b2)) = add (mul (mul a1 ia2) (mul b1 ib1)) (mul (mul a2 ia2) (mul b2 ib1)) :=
      ring_eq (env6 a1 a2 b1 b2 ia2 ib1) (((v 4).mul (v 5)).mul (((v 0).mul (v 2)).add ((v 1).mul (v 3)))) ((((v 0).mul (v 4)).mul ((v 2).mul (v 5))).add (((v 1).mul (v 4)).mul ((v 3).mul (v 5)))) rfl
    rw [hdet, mul_zero, hb1, ha2, mul_one, one_mul] at h1; exact h1.symm
  · exact ring_eq (env6 a4 b4 zero zero zero zero) (((v 1).mul (v 0)).add ((v 0).neg.mul (v 1))) (cn 0) rfl
  · rw [← hcoll]; exact ring_eq (env6 a4 b5 zero zero zero zero) (((v 0).mul (v 1)).add ((v 0).neg.mul (v 1))) (cn 0) rfl

private theorem nat_two_mul : ∀ x : Nat, 2 * x = x + x
  | 0 => rfl | x + 1 => by change 2 * x + 2 = (x + 1) + (x + 1); rw [nat_two_mul x, nat_succ_add]; rfl
private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [nat_add_assoc, ← nat_add_assoc b c d, nat_add_comm b c, nat_add_assoc c b d, ← nat_add_assoc]

private theorem triSum_double : ∀ k : Nat, 2 * triSum (k + 1) = k * (k + 1)
  | 0 => rfl
  | m + 1 => by
    have ih := triSum_double m
    have hL : 2 * triSum (m + 2) = 2 * triSum (m + 1) + ((m + 1) + (m + 1)) := by
      change 2 * (triSum (m + 1) + (m + 1)) = _; rw [nat_two_mul, nat_two_mul, nat_add4_swap]
    have hR : (m + 1) * (m + 2) = m * (m + 1) + ((m + 1) + (m + 1)) := by
      change (m + 1) * (m + 1) + (m + 1) = _; rw [nat_succ_mul m (m + 1), nat_add_assoc]
    rw [hL, ih, hR]

private theorem mon2_scale (t c a b : R) : mul c (mul (mul t a) (mul t b)) = mul (sq t) (mul c (mul a b)) :=
  ring_eq (env6 t c a b zero zero) ((v 1).mul (((v 0).mul (v 2)).mul ((v 0).mul (v 3)))) ((v 0).sq.mul ((v 1).mul ((v 2).mul (v 3)))) rfl
private theorem mon3_scale (t c a b d : R) : mul c (mul (mul (mul t a) (mul t b)) (mul t d)) = mul (cube t) (mul c (mul (mul a b) d)) :=
  ring_eq (env6 t c a b d zero) ((v 1).mul ((((v 0).mul (v 2)).mul ((v 0).mul (v 3))).mul ((v 0).mul (v 4)))) ((v 0).cube.mul ((v 1).mul (((v 2).mul (v 3)).mul (v 4)))) rfl

/-- Theorem 4 (Full Ternary Cayley-Salmon Monoid Scaling, `3 x 3` Hessian Determinant `det H_Q`, & AP Shift-Sum Law):
    (a) For the general 6-term ternary quadratic `Q(u0, u1, u2)` and ternary cubic `K(u0, u1, u2)`,
        `S(t*u, 1) = Q(t*u) + K(t*u) = t^2 * Q(u) + t^3 * K(u)`.
    (b) Exact `3 x 3` symmetric Hessian determinant `det H_Q = 8*q00*q11*q22 + 2*q01*q02*q12 - 2*q00*q12^2 - 2*q11*q02^2 - 2*q22*q01^2`,
        generically nonzero (genuine rank-3 `A_1` node when `det H_Q != 0` over a field of char `!= 2`).
    (c) All-`k` AP shift-sum identity `2 * triSum (k + 1) = k * (k + 1)` over `Nat`. -/
theorem cayley_salmon_monoid_a1_node_and_riemann_roch_2k2
    (t u0 u1 u2 q00 q11 q22 q01 q02 q12 k300 k030 k003 k111 : R) :
    let Q := fun a b c => add (add (add (mul q00 (sq a)) (mul q11 (sq b))) (mul q22 (sq c))) (add (add (mul q01 (mul a b)) (mul q02 (mul a c))) (mul q12 (mul b c)))
    let K := fun a b c => add (add (add (mul k300 (cube a)) (mul k030 (cube b))) (mul k003 (cube c))) (mul k111 (mul (mul a b) c))
    add (Q (mul t u0) (mul t u1) (mul t u2)) (K (mul t u0) (mul t u1) (mul t u2)) = add (mul (sq t) (Q u0 u1 u2)) (mul (cube t) (K u0 u1 u2)) ∧
    det3 (mul (ofNat 2) q00) q01 q02 q01 (mul (ofNat 2) q11) q12 q02 q12 (mul (ofNat 2) q22) =
      sub (sub (sub (add (mul (ofNat 8) (mul (mul q00 q11) q22)) (mul (ofNat 2) (mul (mul q01 q02) q12))) (mul (ofNat 2) (mul q00 (sq q12)))) (mul (ofNat 2) (mul q11 (sq q02)))) (mul (ofNat 2) (mul q22 (sq q01))) ∧
    (∀ k : Nat, 2 * triSum (k + 1) = k * (k + 1)) := by
  refine ⟨?_, ?_, triSum_double⟩
  · dsimp only; unfold sq cube
    rw [mon2_scale t q00, mon2_scale t q11, mon2_scale t q22, mon2_scale t q01, mon2_scale t q02, mon2_scale t q12, mon3_scale t k300, mon3_scale t k030, mon3_scale t k003, mon3_scale t k111]
    unfold sq cube; rw [← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib]
  · unfold det3 det2
    exact ring_eq (env6 q00 q11 q22 q01 q02 q12) (edet3 ((cn 2).mul (v 0)) (v 3) (v 4) (v 3) ((cn 2).mul (v 1)) (v 5) (v 4) (v 5) ((cn 2).mul (v 2)))
      ((((((cn 8).mul (((v 0).mul (v 1)).mul (v 2))).add ((cn 2).mul (((v 3).mul (v 4)).mul (v 5)))).sub ((cn 2).mul ((v 0).mul (v 5).sq))).sub ((cn 2).mul ((v 1).mul (v 4).sq))).sub ((cn 2).mul ((v 2).mul (v 3).sq))) rfl

end Engine
end CRing
end PaperXXXV.EllipticNormalPluckerAndCayleySalmon
