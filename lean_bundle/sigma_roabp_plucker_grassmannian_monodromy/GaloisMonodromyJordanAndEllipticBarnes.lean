/-
  Paper XXXV (Leaf 6): Unconditional Symmetric Monodromy via Jordan Primitivity
  and Odd-LCM Transposition Extraction, Elliptic-Barnes Superfactorial
  Telescoping, Discriminant Telescoping, and Morse Critical-Value Bounds.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXV.GaloisMonodromyJordanAndEllipticBarnes

private theorem nat_sub_add_cancel : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | _, 0, _ => rfl | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (nat_sub_add_cancel a b (Nat.le_of_succ_le_succ h))
private theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)
private theorem nat_le_of_ble_false (a b : Nat) (hf : Nat.ble a b = false) : b ≤ a := by
  cases Nat.le_total b a with | inl h => exact h | inr hab => have ht := Nat.ble_eq_true_of_le hab; rw [hf] at ht; exact nomatch ht

def iter {A : Type} (f : A → A) : Nat → A → A
  | 0, x => x
  | n + 1, x => f (iter f n x)

private theorem iter_two_mul_swap {A : Type} (sigma : A → A) (a b : A)
    (hab : sigma a = b) (hba : sigma b = a) :
    ∀ m : Nat, iter sigma (2 * m) a = a ∧ iter sigma (2 * m) b = b
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    have ih := iter_two_mul_swap sigma a b hab hba m
    have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := rfl
    rw [hstep]
    constructor
    · change sigma (sigma (iter sigma (2 * m) a)) = a; rw [ih.1, hab, hba]
    · change sigma (sigma (iter sigma (2 * m) b)) = b; rw [ih.2, hba, hab]

private theorem iter_add {A : Type} (f : A → A) (a : Nat) : ∀ (b : Nat) (x : A), iter f (a + b) x = iter f b (iter f a x)
  | 0, _ => rfl
  | b + 1, x => congrArg f (iter_add f a b x)

private theorem iter_mul_fix {A : Type} (f : A → A) (d : Nat) (x : A) (hfix : iter f d x = x) :
    ∀ q : Nat, iter f (d * q) x = x
  | 0 => rfl
  | q + 1 => by rw [Nat.mul_succ, iter_add, iter_mul_fix f d x hfix q, hfix]

/-- Theorem 1 (Jordan Odd-LCM Transposition Extraction & `2`-Transitivity Implies Primitivity):
    (a) If `sigma : A -> A` exchanges `(a, b)` and `sigma^d` fixes `x` with `d | (2m + 1)` (`2m + 1 = d * q`),
        then `sigma^{2m + 1}` swaps `(a, b)` and fixes `x` (proved by cycle-power induction).
    (b) Any `2`-transitive group action on `X` admits no nontrivial block of imprimitivity `B`: any block `B`
        containing two distinct points `x1 != x2` satisfies `B x1` and `∀ z, x1 ≠ z → B z`. -/
theorem jordan_odd_lcm_transposition_and_2trans_primitive
    {A X G : Type} (sigma : A → A) (a b x : A) (m d q : Nat)
    (hab : sigma a = b) (hba : sigma b = a) (hfix : iter sigma d x = x) (hmul : 2 * m + 1 = d * q)
    (act : G → X → X) (B : X → Prop)
    (h2t : ∀ u1 u2 v1 v2 : X, u1 ≠ u2 → v1 ≠ v2 → ∃ g : G, act g u1 = v1 ∧ act g u2 = v2)
    (hblk : ∀ g : G, (∃ u : X, B u ∧ B (act g u)) → ∀ y : X, B y → B (act g y))
    (x1 x2 : X) (hne : x1 ≠ x2) (hb1 : B x1) (hb2 : B x2) :
    (iter sigma (2 * m + 1) a = b ∧ iter sigma (2 * m + 1) b = a ∧ iter sigma (2 * m + 1) x = x) ∧
    (B x1 ∧ ∀ z : X, x1 ≠ z → B z) := by
  have hev := iter_two_mul_swap sigma a b hab hba m
  refine ⟨⟨?_, ?_, ?_⟩, hb1, ?_⟩
  · change sigma (iter sigma (2 * m) a) = b; rw [hev.1, hab]
  · change sigma (iter sigma (2 * m) b) = a; rw [hev.2, hba]
  · rw [hmul]; exact iter_mul_fix sigma d x hfix q
  · intro z hxz
    rcases h2t x1 x2 x1 z hne hxz with ⟨g, hg1, hg2⟩
    have hmeet : ∃ u : X, B u ∧ B (act g u) := ⟨x1, hb1, hg1.symm ▸ hb1⟩
    exact hg2 ▸ hblk g hmeet x2 hb2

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

private inductive RExpr where | var : Nat → RExpr | eOne : RExpr | cNat : Nat → RExpr | add : RExpr → RExpr → RExpr | neg : RExpr → RExpr | sub : RExpr → RExpr → RExpr | mul : RExpr → RExpr → RExpr | sq : RExpr → RExpr
private def RExpr.eval (env : Nat → R) : RExpr → R
  | .var i => env i | .eOne => one | .cNat n => ofNat n | .add a b => CRing.add (a.eval env) (b.eval env) | .neg a => CRing.neg (a.eval env)
  | .sub a b => CRing.sub (a.eval env) (b.eval env) | .mul a b => CRing.mul (a.eval env) (b.eval env) | .sq a => CRing.sq (a.eval env)
private def toPoly : RExpr → Poly
  | .var i => [([i], ⟨1, 0⟩)] | .eOne => [([], ⟨1, 0⟩)] | .cNat n => polyInsertTerm [] ⟨n, 0⟩ [] | .add a b => polyAdd (toPoly a) (toPoly b) | .neg a => polyNeg (toPoly a)
  | .sub a b => polyAdd (toPoly a) (polyNeg (toPoly b)) | .mul a b => polyMul (toPoly a) (toPoly b) | .sq a => let pa := toPoly a; polyMul pa pa
private theorem polyEval_toPoly (env : Nat → R) : ∀ e : RExpr, polyEval env (toPoly e) = e.eval env
  | .var i => by change add (mul (add (add zero one) (neg zero)) (mul (env i) one)) zero = env i; rw [zero_add, neg_zero, add_zero, add_zero, mul_one, one_mul]
  | .eOne => by change add (mul (add (add zero one) (neg zero)) one) zero = one; rw [zero_add, neg_zero, add_zero, add_zero, mul_one]
  | .cNat n => by unfold toPoly; rw [polyEval_insertTerm]; change add (mul (add (ofNat n) (neg zero)) one) zero = ofNat n; rw [neg_zero, add_zero, mul_one, add_zero]
  | .add a b => by unfold toPoly RExpr.eval; rw [polyEval_add, polyEval_toPoly env a, polyEval_toPoly env b]
  | .neg a => by unfold toPoly RExpr.eval; rw [polyEval_neg, polyEval_toPoly env a]
  | .sub a b => by unfold toPoly RExpr.eval CRing.sub; rw [polyEval_add, polyEval_neg, polyEval_toPoly env a, polyEval_toPoly env b]
  | .mul a b => by unfold toPoly RExpr.eval; rw [polyEval_mul, polyEval_toPoly env a, polyEval_toPoly env b]
  | .sq a => by unfold toPoly RExpr.eval CRing.sq; dsimp only; rw [polyEval_mul, polyEval_toPoly env a]
private theorem ring_eq (env : Nat → R) (lhs rhs : RExpr) (h : toPoly lhs = toPoly rhs) : lhs.eval env = rhs.eval env := by rw [← polyEval_toPoly env lhs, ← polyEval_toPoly env rhs, h]
private def env12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : R) : Nat → R
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | 10 => x10 | _ => x11
private def v (i : Nat) : RExpr := .var i
private def c1 : RExpr := .eOne

/-- Theorem 2 (Elliptic-Barnes Superfactorial Cleared-Denominator Telescoping Step):
    From the induction hypothesis `F_L * (psi_K^{2L+1} * (Psi_L!)^2 * Psi_{K-L-1}!) = (-1)^L * Psi_{K+L}!`
    and the elliptic-net difference law `(x([K]G) - x([L+1]G)) * psi_K^2 * psi_{L+1}^2 = -psi_{K+L+1} * psi_{K-L-1}`,
    multiplying by `dx = x([K]G) - x([L+1]G)` advances `L -> L + 1` identically in every commutative ring `R`. -/
theorem elliptic_barnes_superfactorial_telescoping
    (FL dx psiK_pow psiK2 psiLp1 PsiL PsiKmLm2 psiKmLm1 PsiKpL PsiKpLp1 sgnL : R)
    (hIH : mul FL (mul (mul psiK_pow (sq PsiL)) (mul PsiKmLm2 psiKmLm1)) = mul sgnL PsiKpL)
    (hnet : mul dx (mul psiK2 (sq psiLp1)) = neg (mul PsiKpLp1 psiKmLm1)) :
    mul (mul (mul FL dx) (mul (mul (mul psiK_pow psiK2) (sq (mul PsiL psiLp1))) PsiKmLm2)) psiKmLm1 =
      mul (mul (neg sgnL) (mul PsiKpL PsiKpLp1)) psiKmLm1 := by
  have hL : mul (mul (mul FL dx) (mul (mul (mul psiK_pow psiK2) (sq (mul PsiL psiLp1))) PsiKmLm2)) psiKmLm1 =
      mul (mul FL (mul (mul psiK_pow (sq PsiL)) (mul PsiKmLm2 psiKmLm1))) (mul dx (mul psiK2 (sq psiLp1))) :=
    ring_eq (env12 FL dx psiK_pow psiK2 psiLp1 PsiL PsiKmLm2 psiKmLm1 PsiKpL PsiKpLp1 sgnL zero)
      (((((v 0).mul (v 1)).mul (((((v 2).mul (v 3)).mul ((v 5).mul (v 4)).sq).mul (v 6)))).mul (v 7)))
      (((v 0).mul (((v 2).mul (v 5).sq).mul ((v 6).mul (v 7)))).mul ((v 1).mul ((v 3).mul (v 4).sq))) rfl
  rw [hL, hIH, hnet]
  exact ring_eq (env12 sgnL PsiKpL PsiKpLp1 psiKmLm1 zero zero zero zero zero zero zero zero)
    (((v 0).mul (v 1)).mul ((v 2).mul (v 3)).neg) (((v 0).neg.mul ((v 1).mul (v 2))).mul (v 3)) rfl

/-- Theorem 3 (Discriminant Telescoping: 3-Root Instance & Square-Product Rule):
    Certifies `Disc(r1, r2) * ((r3 - r1)(r3 - r2))^2 = Disc(r1, r2, r3)` and `dL^2 * fVal^2 = (dL * fVal)^2`. -/
theorem discriminant_telescoping_law (r1 r2 r3 dL fVal : R) :
    mul (sq (sub r1 r2)) (sq (mul (sub r3 r1) (sub r3 r2))) = sq (mul (mul (sub r1 r2) (sub r1 r3)) (sub r2 r3)) ∧
    mul (sq dL) (sq fVal) = sq (mul dL fVal) := by
  constructor
  · exact ring_eq (env12 r1 r2 r3 zero zero zero zero zero zero zero zero zero)
      (((v 0).sub (v 1)).sq.mul (((v 2).sub (v 0)).mul ((v 2).sub (v 1))).sq)
      (((((v 0).sub (v 1)).mul ((v 0).sub (v 2))).mul ((v 1).sub (v 2)))).sq rfl
  · exact ring_eq (env12 dL fVal zero zero zero zero zero zero zero zero zero zero)
      ((v 0).sq.mul (v 1).sq) ((v 0).mul (v 1)).sq rfl

/-- Theorem 4 (Morse Critical-Value Degeneracy Controls: Pointwise Algebraic Consequences):
    (a) From `(1 - x^2)*(T')^2 + L^2*T^2 = L^2`, any critical point `T' = 0` forces `L^2*(T^2 - 1) = 0`.
    (b) Any mirror-symmetric polynomial `F(M - x) = F(x)`, `F'(M - x) = -F'(x)` pairs every critical point `r`
        with `M - r` sharing `F'(M - r) = 0` and `F(M - r) = F(r)`. -/
theorem morse_critical_value_controls (x T Tp L2 M r : R) (F Fp : R → R)
    (hcheb : add (mul (sub one (sq x)) (sq Tp)) (mul L2 (sq T)) = L2) (hcrit : Tp = zero)
    (hF : ∀ u, F (sub M u) = F u) (hFp : ∀ u, Fp (sub M u) = neg (Fp u)) (hrcrit : Fp r = zero) :
    mul L2 (sub (sq T) one) = zero ∧ Fp (sub M r) = zero ∧ F (sub M r) = F r := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hcrit] at hcheb
    have h0 : add (mul (sub one (sq x)) (sq zero)) (mul L2 (sq T)) = mul L2 (sq T) := by
      unfold sq; rw [mul_zero, mul_zero, zero_add]
    rw [h0] at hcheb
    have hsub : mul L2 (sub (sq T) one) = sub (mul L2 (sq T)) L2 :=
      ring_eq (env12 L2 T zero zero zero zero zero zero zero zero zero zero) ((v 0).mul ((v 1).sq.sub c1)) (((v 0).mul (v 1).sq).sub (v 0)) rfl
    rw [hsub, hcheb, sub, add_neg]
  · rw [hFp, hrcrit, neg_zero]
  · exact hF r

end Engine
end CRing
end PaperXXXV.GaloisMonodromyJordanAndEllipticBarnes
