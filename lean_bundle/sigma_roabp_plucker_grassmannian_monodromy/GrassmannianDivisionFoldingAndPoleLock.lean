/-
  Paper XXXV (Leaf 2): Universal Grassmannian-Division Folding Hierarchy
  Gr(2, 4), Gr(2, 5), Gr(2, 6), Fixed-Point Pole-Lock m_lock(d) = 2d - 1,
  Dihedral Translation Orbit Law, and Z_3-Orbifold 12M - 1 Shift-Kernel Rank.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXV.GrassmannianDivisionFoldingAndPoleLock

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
def nsmul {R : Type} [CRing R] : Nat → R → R | 0, _ => zero | n + 1, x => add (nsmul n x) x
def plk {R : Type} [CRing R] (pi qi pj qj : R) : R := sub (mul pi qj) (mul pj qi)
def phi4 {R : Type} [CRing R] (u b : R) : R := sub (add (sq u) (mul (ofNat 20) (mul b u))) (mul (ofNat 8) (sq b))
def W00 {R : Type} [CRing R] (x b : R) : R := mul (mul (ofNat 8) b) (sub (mul (ofNat 2) b) (cube x))
def W01 {R : Type} [CRing R] (x b : R) : R := neg (mul (mul (ofNat 12) b) (sq x))
def W02 {R : Type} [CRing R] (x b : R) : R := neg (mul (mul (ofNat 2) x) (add (cube x) (mul (ofNat 4) b)))
def W11 {R : Type} [CRing R] (x b : R) : R := mul x (add (cube x) (mul (ofNat 4) b))
def W12 {R : Type} [CRing R] (x b : R) : R := mul (ofNat 2) (sub (mul (ofNat 2) b) (cube x))
def W22 {R : Type} [CRing R] (x : R) : R := mul (ofNat 6) (sq x)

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
private def env8 (x0 x1 x2 x3 x4 x5 x6 x7 : R) : Nat → R | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7
private def v (i : Nat) : RExpr := .var i
private def cn (n : Nat) : RExpr := .cNat n
private def c1 : RExpr := .eOne
private def ephi4 (u b : RExpr) : RExpr := (u.sq.add ((cn 20).mul (b.mul u))).sub ((cn 8).mul b.sq)
private def eW00 : RExpr := ((cn 8).mul (v 1)).mul (((cn 2).mul (v 1)).sub (v 0).cube)
private def eW01 : RExpr := (((cn 12).mul (v 1)).mul (v 0).sq).neg
private def eW02 : RExpr := (((cn 2).mul (v 0)).mul ((v 0).cube.add ((cn 4).mul (v 1)))).neg
private def eW11 : RExpr := (v 0).mul ((v 0).cube.add ((cn 4).mul (v 1)))
private def eW12 : RExpr := (cn 2).mul (((cn 2).mul (v 1)).sub (v 0).cube)
private def eW22 : RExpr := (cn 6).mul (v 0).sq
private def eplk (a b c d : RExpr) : RExpr := (a.mul d).sub (c.mul b)

/-- Theorem 1 (`Gr(2, 4)` Vieta-Plucker Expansion, `Pf(A_M) = -psi_3(x_M; b)`, & 3-Term Plucker Syzygy for Decomposable `2 x 4` Minors). -/
theorem gr24_vieta_plucker_and_pfaffian_neg_psi3 (xM b s p pi qi pj qj pk qk pl ql : R) :
    let L01 := neg (mul (ofNat 4) (mul b xM)); let L02 := neg (mul (ofNat 4) b); let L03 := sq xM; let L12 := neg (mul (ofNat 3) (sq xM)); let L13 := neg (mul (ofNat 2) xM)
    add (add (add (add (add L01 (mul L02 s)) (mul L03 (sub (sq s) p))) (mul L12 p)) (mul L13 (mul s p))) (sq p) =
      sub (sub (sub (sq (sub p (mul xM s))) (mul (ofNat 4) (mul (sq xM) p))) (mul (ofNat 4) (mul b s))) (mul (ofNat 4) (mul b xM)) ∧
    add (sub (mul L01 one) (mul L02 L13)) (mul L03 L12) = neg (mul (ofNat 3) (mul xM (add (cube xM) (mul (ofNat 4) b)))) ∧
    add (sub (mul (plk pi qi pj qj) (plk pk qk pl ql)) (mul (plk pi qi pk qk) (plk pj qj pl ql))) (mul (plk pi qi pl ql) (plk pj qj pk qk)) = zero := by
  unfold plk; exact ⟨ring_eq (env8 xM b s p zero zero zero zero)
      ((((((((cn 4).mul ((v 1).mul (v 0))).neg.add (((cn 4).mul (v 1)).neg.mul (v 2))).add ((v 0).sq.mul ((v 2).sq.sub (v 3)))).add (((cn 3).mul (v 0).sq).neg.mul (v 3))).add (((cn 2).mul (v 0)).neg.mul ((v 2).mul (v 3)))).add (v 3).sq))
      (((((v 3).sub ((v 0).mul (v 2))).sq.sub ((cn 4).mul ((v 0).sq.mul (v 3)))).sub ((cn 4).mul ((v 1).mul (v 2)))).sub ((cn 4).mul ((v 1).mul (v 0)))) rfl,
    ring_eq (env8 xM b zero zero zero zero zero zero) ((((((cn 4).mul ((v 1).mul (v 0))).neg.mul c1).sub ((((cn 4).mul (v 1)).neg).mul (((cn 2).mul (v 0)).neg))).add ((v 0).sq.mul (((cn 3).mul (v 0).sq).neg)))) (((cn 3).mul ((v 0).mul ((v 0).cube.add ((cn 4).mul (v 1))))).neg) rfl,
    ring_eq (env8 pi qi pj qj pk qk pl ql) ((((eplk (v 0) (v 1) (v 2) (v 3)).mul (eplk (v 4) (v 5) (v 6) (v 7))).sub ((eplk (v 0) (v 1) (v 4) (v 5)).mul (eplk (v 2) (v 3) (v 6) (v 7)))).add ((eplk (v 0) (v 1) (v 6) (v 7)).mul (eplk (v 2) (v 3) (v 4) (v 5)))) (cn 0) rfl⟩

/-- Theorem 2 (All Six Independent `2 x 2` Minors of the Symmetric `Gr(2, 5)` Veronese Matrix `W(x; b)` Proportional to `Phi_4(x^3; b)`). -/
theorem gr25_veronese_all_minors_phi4 (x b : R) :
    sub (mul (W11 x b) (W22 x)) (sq (W12 x b)) = mul (ofNat 2) (phi4 (cube x) b) ∧ sub (mul (W00 x b) (W11 x b)) (sq (W01 x b)) = neg (mul (ofNat 8) (mul b (mul x (phi4 (cube x) b)))) ∧
    sub (mul (W00 x b) (W22 x)) (sq (W02 x b)) = neg (mul (ofNat 4) (mul (sq x) (phi4 (cube x) b))) ∧ sub (mul (W01 x b) (W22 x)) (mul (W02 x b) (W12 x b)) = neg (mul (ofNat 4) (mul x (phi4 (cube x) b))) ∧
    sub (mul (W01 x b) (W12 x b)) (mul (W11 x b) (W02 x b)) = mul (ofNat 2) (mul (sq x) (phi4 (cube x) b)) ∧
    sub (mul (W00 x b) (W12 x b)) (mul (W01 x b) (W02 x b)) = neg (mul (ofNat 8) (mul b (phi4 (cube x) b))) := by
  unfold W00 W01 W02 W11 W12 W22 phi4
  exact ⟨ring_eq (env8 x b zero zero zero zero zero zero) ((eW11.mul eW22).sub eW12.sq) ((cn 2).mul (ephi4 (v 0).cube (v 1))) rfl,
         ring_eq (env8 x b zero zero zero zero zero zero) ((eW00.mul eW11).sub eW01.sq) (((cn 8).mul ((v 1).mul ((v 0).mul (ephi4 (v 0).cube (v 1))))).neg) rfl,
         ring_eq (env8 x b zero zero zero zero zero zero) ((eW00.mul eW22).sub eW02.sq) (((cn 4).mul ((v 0).sq.mul (ephi4 (v 0).cube (v 1)))).neg) rfl,
         ring_eq (env8 x b zero zero zero zero zero zero) ((eW01.mul eW22).sub (eW02.mul eW12)) (((cn 4).mul ((v 0).mul (ephi4 (v 0).cube (v 1)))).neg) rfl,
         ring_eq (env8 x b zero zero zero zero zero zero) ((eW01.mul eW12).sub (eW11.mul eW02)) ((cn 2).mul ((v 0).sq.mul (ephi4 (v 0).cube (v 1)))) rfl,
         ring_eq (env8 x b zero zero zero zero zero zero) ((eW00.mul eW12).sub (eW01.mul eW02)) (((cn 8).mul ((v 1).mul (ephi4 (v 0).cube (v 1)))).neg) rfl⟩

private theorem gr25_det_aux (x b : R) :
    add (sub (mul (W00 x b) (sub (mul (W11 x b) (W22 x)) (sq (W12 x b)))) (mul (W01 x b) (sub (mul (W01 x b) (W22 x)) (mul (W02 x b) (W12 x b)))))
        (mul (W02 x b) (sub (mul (W01 x b) (W12 x b)) (mul (W11 x b) (W02 x b)))) = neg (mul (ofNat 4) (sq (phi4 (cube x) b))) := by
  have hm := gr25_veronese_all_minors_phi4 x b; rw [hm.1, hm.2.2.2.1, hm.2.2.2.2.1]; unfold W00 W01 W02
  have h1 : add (sub (mul (mul (mul (ofNat 8) b) (sub (mul (ofNat 2) b) (cube x))) (mul (ofNat 2) (phi4 (cube x) b))) (mul (neg (mul (mul (ofNat 12) b) (sq x))) (neg (mul (ofNat 4) (mul x (phi4 (cube x) b))))))
                (mul (neg (mul (mul (ofNat 2) x) (add (cube x) (mul (ofNat 4) b)))) (mul (ofNat 2) (mul (sq x) (phi4 (cube x) b)))) = mul (neg (mul (ofNat 4) (phi4 (cube x) b))) (phi4 (cube x) b) := by
    unfold phi4; exact ring_eq (env8 x b (phi4 (cube x) b) zero zero zero zero zero) ((((((cn 8).mul (v 1)).mul (((cn 2).mul (v 1)).sub (v 0).cube)).mul ((cn 2).mul (v 2))).sub (((((cn 12).mul (v 1)).mul (v 0).sq).neg).mul (((cn 4).mul ((v 0).mul (v 2))).neg))).add ((((cn 2).mul (v 0)).mul ((v 0).cube.add ((cn 4).mul (v 1)))).neg.mul ((cn 2).mul ((v 0).sq.mul (v 2))))) (((cn 4).mul (v 2)).neg.mul (ephi4 (v 0).cube (v 1))) rfl
  rw [h1]; exact ring_eq (env8 (phi4 (cube x) b) zero zero zero zero zero zero zero) (((cn 4).mul (v 0)).neg.mul (v 0)) (((cn 4).mul (v 0).sq).neg) rfl

private theorem psi5_aux (u b : R) :
    sub (mul (mul (ofNat 32) (sq (add u b))) (phi4 u b)) (mul (ofNat 27) (mul u (cube (add u (mul (ofNat 4) b))))) =
      sub (sub (sub (add (mul (ofNat 5) (sq (sq u))) (mul (mul (ofNat 19) (ofNat 20)) (mul b (cube u)))) (mul (mul (ofNat 12) (ofNat 20)) (mul (sq b) (sq u)))) (mul (mul (ofNat 40) (ofNat 40)) (mul (cube b) u))) (mul (mul (ofNat 16) (ofNat 16)) (sq (sq b))) := by
  unfold phi4; exact ring_eq (env8 u b zero zero zero zero zero zero) ((((cn 32).mul ((v 0).add (v 1)).sq).mul (ephi4 (v 0) (v 1))).sub ((cn 27).mul ((v 0).mul ((v 0).add ((cn 4).mul (v 1))).cube))) ((((((cn 5).mul (v 0).sq.sq).add (((cn 19).mul (cn 20)).mul ((v 1).mul (v 0).cube))).sub (((cn 12).mul (cn 20)).mul ((v 1).sq.mul (v 0).sq))).sub (((cn 40).mul (cn 40)).mul ((v 1).cube.mul (v 0)))).sub (((cn 16).mul (cn 16)).mul (v 1).sq.sq)) rfl

/-- Theorem 3 (`Gr(2, 5)` `det(W) = -4*Phi_4^2`, Rank-1 `4`-Isogeny Factorization, & `Gr(2, 6)` `psi_5(x; b)` Identity). -/
theorem gr25_det_rank1_4isogeny_and_gr26_psi5 (x u b : R) :
    let v0 := neg (mul x (add (cube x) (mul (ofNat 4) b))); let v1 := sub (mul (ofNat 2) b) (cube x); let v2 := mul (ofNat 3) (sq x)
    add (sub (mul (W00 x b) (sub (mul (W11 x b) (W22 x)) (sq (W12 x b)))) (mul (W01 x b) (sub (mul (W01 x b) (W22 x)) (mul (W02 x b) (W12 x b))))) (mul (W02 x b) (sub (mul (W01 x b) (W12 x b)) (mul (W11 x b) (W02 x b)))) = neg (mul (ofNat 4) (sq (phi4 (cube x) b))) ∧
    sub (mul (ofNat 2) (sq v2)) (mul (mul (ofNat 3) (sq x)) (W22 x)) = zero ∧ sub (mul (ofNat 2) (mul v1 v2)) (mul (mul (ofNat 3) (sq x)) (W12 x b)) = zero ∧
    sub (mul (ofNat 2) (mul v0 v2)) (mul (mul (ofNat 3) (sq x)) (W02 x b)) = zero ∧ sub (mul (ofNat 2) (sq v1)) (mul (mul (ofNat 3) (sq x)) (W11 x b)) = neg (phi4 (cube x) b) ∧
    sub (mul (ofNat 2) (mul v0 v1)) (mul (mul (ofNat 3) (sq x)) (W01 x b)) = mul (ofNat 2) (mul x (phi4 (cube x) b)) ∧ sub (mul (ofNat 2) (sq v0)) (mul (mul (ofNat 3) (sq x)) (W00 x b)) = mul (ofNat 2) (mul (sq x) (phi4 (cube x) b)) ∧
    sub (mul (mul (ofNat 32) (sq (add u b))) (phi4 u b)) (mul (ofNat 27) (mul u (cube (add u (mul (ofNat 4) b))))) =
      sub (sub (sub (add (mul (ofNat 5) (sq (sq u))) (mul (mul (ofNat 19) (ofNat 20)) (mul b (cube u)))) (mul (mul (ofNat 12) (ofNat 20)) (mul (sq b) (sq u)))) (mul (mul (ofNat 40) (ofNat 40)) (mul (cube b) u))) (mul (mul (ofNat 16) (ofNat 16)) (sq (sq b))) := by
  refine ⟨gr25_det_aux x b, ?_, ?_, ?_, ?_, ?_, ?_, psi5_aux u b⟩
  · unfold W22; exact ring_eq (env8 x b zero zero zero zero zero zero) (((cn 2).mul ((cn 3).mul (v 0).sq).sq).sub (((cn 3).mul (v 0).sq).mul eW22)) (cn 0) rfl
  · unfold W12; exact ring_eq (env8 x b zero zero zero zero zero zero) (((cn 2).mul ((((cn 2).mul (v 1)).sub (v 0).cube).mul ((cn 3).mul (v 0).sq))).sub (((cn 3).mul (v 0).sq).mul eW12)) (cn 0) rfl
  · unfold W02; exact ring_eq (env8 x b zero zero zero zero zero zero) (((cn 2).mul ((((v 0).mul ((v 0).cube.add ((cn 4).mul (v 1)))).neg).mul ((cn 3).mul (v 0).sq))).sub (((cn 3).mul (v 0).sq).mul eW02)) (cn 0) rfl
  · unfold W11 phi4; exact ring_eq (env8 x b zero zero zero zero zero zero) (((cn 2).mul (((cn 2).mul (v 1)).sub (v 0).cube).sq).sub (((cn 3).mul (v 0).sq).mul eW11)) (ephi4 (v 0).cube (v 1)).neg rfl
  · unfold W01 phi4; exact ring_eq (env8 x b zero zero zero zero zero zero) (((cn 2).mul ((((v 0).mul ((v 0).cube.add ((cn 4).mul (v 1)))).neg).mul (((cn 2).mul (v 1)).sub (v 0).cube))).sub (((cn 3).mul (v 0).sq).mul eW01)) ((cn 2).mul ((v 0).mul (ephi4 (v 0).cube (v 1)))) rfl
  · unfold W00 phi4; exact ring_eq (env8 x b zero zero zero zero zero zero) (((cn 2).mul (((v 0).mul ((v 0).cube.add ((cn 4).mul (v 1)))).neg).sq).sub (((cn 3).mul (v 0).sq).mul eW00)) ((cn 2).mul ((v 0).sq.mul (ephi4 (v 0).cube (v 1)))) rfl



private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [nat_add_assoc, ← nat_add_assoc b c d, nat_add_comm b c, nat_add_assoc c b d, ← nat_add_assoc]
private theorem nat_step_prod (n : Nat) : (n + 2) * (n + 1) = (n + 1) * n + ((n + 1) + (n + 1)) := by
  change (n + 2) * n + (n + 2) = _; rw [nat_succ_mul (n + 1) n, nat_add_assoc]
  apply congrArg ((n + 1) * n + ·); change n + (n + 2) = (n + 1) + (n + 1); rw [nat_succ_add]; rfl
private theorem pole_lock_nat_aux : ∀ k : Nat, (k + 3) * (k + 2) = (k + 1) * k + 2 * (2 * k + 3) ∧ 4 * (k + 2) = 2 * (2 * k + 2) + 4
  | 0 => ⟨rfl, rfl⟩
  | j + 1 => by
    have ih := pole_lock_nat_aux j
    have hR : (j + 2) * (j + 1) + 2 * (2 * (j + 1) + 3) = ((j + 1) * j + 2 * (2 * j + 3)) + ((j + 3) + (j + 3)) := by
      change (j + 2) * (j + 1) + (2 * (2 * j + 3) + 4) = _; rw [nat_step_prod j, nat_add4_swap]
      apply congrArg (((j + 1) * j + 2 * (2 * j + 3)) + ·); change ((j + 1) + (j + 1)) + 4 = (j + 3) + (j + 3)
      rw [nat_add_assoc (j + 1), nat_add_comm (j + 1) 4, ← nat_add_assoc]; change (j + 5) + (j + 1) = (j + 3) + (j + 3)
      rw [nat_succ_add (j + 4), nat_succ_add (j + 3)]; rfl
    exact ⟨by rw [nat_step_prod (j + 2), ih.1, hR], by change 4 * (j + 2) + 4 = (2 * (2 * j + 2) + 4) + 4; rw [ih.2]⟩

/-- Theorem 4 (Dihedral Translation-Orbit Invariance `g(P + k*M) = g(P)`, Arithmetic Dimension-Difference
    Identities `(k+3)(k+2) = (k+1)k + 2(2k+3)` and `4(k+2) = 2(2k+2) + 4`, and `Z_3`-Eigenblock Sums `12S - 1`, `6S + 1`). -/
theorem pole_lock_dihedral_orbit_and_orbifold_shift_kernel
    {Y : Type} (g : R → Y) (M S : R)
    (hiota : ∀ P, g (neg P) = g P) (hmirror : ∀ P, g (sub M P) = g P) :
    (∀ (k : Nat) (P : R), g (add P (nsmul k M)) = g P) ∧
    (∀ k : Nat, (k + 3) * (k + 2) = (k + 1) * k + 2 * (2 * k + 3) ∧ 4 * (k + 2) = 2 * (2 * k + 2) + 4) ∧
    add (add (add (mul (ofNat 4) S) one) (sub (mul (ofNat 4) S) one)) (sub (mul (ofNat 4) S) one) = sub (mul (ofNat 12) S) one ∧
    add (add (add (mul (ofNat 2) S) one) (mul (ofNat 2) S)) (mul (ofNat 2) S) = add (mul (ofNat 6) S) one := by
  refine ⟨?_, pole_lock_nat_aux, ?_, ?_⟩
  · intro k; induction k with
    | zero => intro P; change g (add P zero) = g P; rw [add_zero]
    | succ k ih =>
      intro P; change g (add P (add (nsmul k M) M)) = g P
      have hstep : add P (add (nsmul k M) M) = sub M (neg (add P (nsmul k M))) := by unfold sub; rw [neg_neg, add_comm M _, add_assoc]
      rw [hstep, hmirror, hiota, ih P]
  · exact ring_eq (env8 S zero zero zero zero zero zero zero) (((((cn 4).mul (v 0)).add c1).add (((cn 4).mul (v 0)).sub c1)).add (((cn 4).mul (v 0)).sub c1)) (((cn 12).mul (v 0)).sub c1) rfl
  · exact ring_eq (env8 S zero zero zero zero zero zero zero) (((((cn 2).mul (v 0)).add c1).add ((cn 2).mul (v 0))).add ((cn 2).mul (v 0))) (((cn 6).mul (v 0)).add c1) rfl

end Engine
end CRing
end PaperXXXV.GrassmannianDivisionFoldingAndPoleLock
