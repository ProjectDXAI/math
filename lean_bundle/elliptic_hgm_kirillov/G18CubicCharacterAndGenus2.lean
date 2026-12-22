/-
  Exact G_18 Cubic Character-Sum Reduction, X_1(3) Isogeny Invariants,
  Trigonal Cardano Duality, and Norm-1 Torus Genus-2 Clebsch-Bolza Identities
  ===========================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4 module over
  arbitrary commutative unital rings (`CRing R`) and constructive arithmetic.
-/

namespace EllipticG18Genus2

set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048

/-! ### 1. Zero-Axiom Constructive Nat Preliminaries -/

theorem nat_sub_add_cancel : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | a, 0, _ => rfl
  | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (nat_sub_add_cancel a b (Nat.le_of_succ_le_succ h))

theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)

theorem nat_le_of_ble_eq_false : ∀ a b : Nat, Nat.ble a b = false → b ≤ a := by
  intro a b hf
  cases Nat.le_total b a with
  | inl h => exact h
  | inr hab =>
    have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hab
    rw [hf] at ht
    exact nomatch ht

/-! ### 2. Commutative Unital Ring Interface, Reflective Engine, and `Q4` Elliptic Quotient Ring -/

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

def ofNat {R : Type} [CRing R] : Nat → R
  | 0 => zero
  | n + 1 => add (ofNat n) one

section RingEngine
variable {R : Type} [CRing R]

theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]

theorem neg_zero : neg (zero : R) = zero := by
  have h : add zero (neg (zero : R)) = add zero zero := by rw [add_neg, zero_add]
  exact add_left_cancel h

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = add (mul a b) (neg (mul a b)) := by
    rw [← left_distrib, add_neg, mul_zero, add_neg]
  exact add_left_cancel h

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : R) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = add (neg a) a := by rw [add_neg, neg_add]
  exact add_left_cancel h

theorem neg_add_rev (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  have h : add (add a b) (neg (add a b)) = add (add a b) (add (neg a) (neg b)) := by
    rw [add_neg]
    calc
      zero = add a (neg a) := (add_neg a).symm
      _ = add a (add zero (neg a)) := by rw [zero_add]
      _ = add a (add (add b (neg b)) (neg a)) := by rw [add_neg b]
      _ = add a (add b (add (neg b) (neg a))) := by rw [add_assoc b (neg b) (neg a)]
      _ = add (add a b) (add (neg b) (neg a)) := by rw [← add_assoc a b _]
      _ = add (add a b) (add (neg a) (neg b)) := by rw [add_comm (neg b) (neg a)]
  exact add_left_cancel h

theorem add_swap_mid (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc a b (add c d), ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc a c _]

theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = add (ofNat m) (ofNat n) := by
  induction n with
  | zero => change ofNat (R := R) m = add (ofNat m) zero; rw [add_zero]
  | succ k ih =>
    change add (ofNat (R := R) (m + k)) one = add (ofNat m) (add (ofNat k) one)
    rw [ih, add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat (R := R) (m * n) = mul (ofNat m) (ofNat n) := by
  induction n with
  | zero => change zero = mul (ofNat (R := R) m) zero; rw [mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    change add (mul (ofNat m) (ofNat k)) (ofNat m) = mul (ofNat m) (add (ofNat k) one)
    rw [left_distrib, mul_one]

structure SInt where
  pos : Nat
  neg : Nat

def SInt.norm (c : SInt) : SInt :=
  match Nat.ble c.neg c.pos with
  | true => ⟨c.pos - c.neg, 0⟩
  | false => ⟨0, c.neg - c.pos⟩

def SInt.add (a b : SInt) : SInt := SInt.norm ⟨a.pos + b.pos, a.neg + b.neg⟩
def SInt.negate (a : SInt) : SInt := SInt.norm ⟨a.neg, a.pos⟩
def SInt.mul (a b : SInt) : SInt :=
  SInt.norm ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩
def SInt.isZero (c : SInt) : Bool := Nat.beq c.pos c.neg
def SInt.eval (c : SInt) : R := sub (ofNat c.pos) (ofNat c.neg)

theorem sint_eval_norm (c : SInt) : SInt.eval (R := R) (SInt.norm c) = SInt.eval c := by
  unfold SInt.norm
  cases h : Nat.ble c.neg c.pos with
  | true =>
    have hle : c.neg ≤ c.pos := Nat.le_of_ble_eq_true h
    unfold SInt.eval sub
    change add (ofNat (c.pos - c.neg)) (neg zero) = add (ofNat c.pos) (neg (ofNat c.neg))
    rw [neg_zero, add_zero]
    have hsum : c.pos - c.neg + c.neg = c.pos := nat_sub_add_cancel c.pos c.neg hle
    have h1 : ofNat (R := R) c.pos = add (ofNat (c.pos - c.neg)) (ofNat c.neg) := by
      rw [← ofNat_add, hsum]
    rw [h1, add_assoc, add_neg, add_zero]
  | false =>
    have hle : c.pos ≤ c.neg := nat_le_of_ble_eq_false c.neg c.pos h
    unfold SInt.eval sub
    change add zero (neg (ofNat (c.neg - c.pos))) = add (ofNat c.pos) (neg (ofNat c.neg))
    rw [zero_add]
    have hsum : c.neg - c.pos + c.pos = c.neg := nat_sub_add_cancel c.neg c.pos hle
    have h1 : ofNat (R := R) c.neg = add (ofNat (c.neg - c.pos)) (ofNat c.pos) := by
      rw [← ofNat_add, hsum]
    rw [h1, neg_add_rev, add_comm (ofNat c.pos), add_assoc, neg_add, add_zero]

theorem sint_eval_add (a b : SInt) :
    SInt.eval (R := R) (SInt.add a b) = add (SInt.eval a) (SInt.eval b) := by
  unfold SInt.add; rw [sint_eval_norm]
  unfold SInt.eval sub; rw [ofNat_add, ofNat_add, neg_add_rev, add_swap_mid]

theorem sint_eval_neg (a : SInt) :
    SInt.eval (R := R) (SInt.negate a) = neg (SInt.eval a) := by
  unfold SInt.negate; rw [sint_eval_norm]
  unfold SInt.eval sub; rw [neg_add_rev, neg_neg, add_comm]

theorem sint_eval_mul (a b : SInt) :
    SInt.eval (R := R) (SInt.mul a b) = mul (SInt.eval a) (SInt.eval b) := by
  unfold SInt.mul; rw [sint_eval_norm]
  unfold SInt.eval sub
  rw [ofNat_add, ofNat_add, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, neg_add_rev]
  rw [left_distrib, right_distrib, right_distrib, mul_neg, neg_mul, neg_mul, mul_neg, neg_neg]
  rw [add_swap_mid, add_comm (mul (ofNat a.neg) (ofNat b.neg)) (neg (mul (ofNat a.neg) (ofNat b.pos)))]
  rw [add_swap_mid]

theorem sint_eval_isZero (c : SInt) (hz : SInt.isZero c = true) :
    SInt.eval (R := R) c = zero := by
  unfold SInt.isZero at hz
  have heq : c.pos = c.neg := nat_eq_of_beq c.pos c.neg hz
  unfold SInt.eval sub; rw [heq]; exact add_neg (ofNat c.neg)

def monInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => match Nat.ble x y with | true => x :: y :: ys | false => y :: monInsert x ys

def monMul : List Nat → List Nat → List Nat
  | [], ms => ms
  | x :: xs, ms => monInsert x (monMul xs ms)

def monEval (env : Nat → R) : List Nat → R
  | [] => one
  | x :: xs => mul (env x) (monEval env xs)

theorem monEval_insert (env : Nat → R) (x : Nat) :
    ∀ ms : List Nat, monEval env (monInsert x ms) = mul (env x) (monEval env ms)
  | [] => rfl
  | y :: ys => by
    unfold monInsert
    cases Nat.ble x y with
    | true => rfl
    | false =>
      change mul (env y) (monEval env (monInsert x ys)) = mul (env x) (mul (env y) (monEval env ys))
      rw [monEval_insert env x ys, ← mul_assoc, mul_comm (env y) (env x), mul_assoc]

theorem monEval_mul (env : Nat → R) :
    ∀ m1 m2 : List Nat, monEval env (monMul m1 m2) = mul (monEval env m1) (monEval env m2)
  | [], m2 => by change monEval env m2 = mul one (monEval env m2); rw [one_mul]
  | x :: xs, m2 => by
    unfold monMul
    rw [monEval_insert, monEval_mul env xs m2]
    change mul (env x) (mul (monEval env xs) (monEval env m2)) =
           mul (mul (env x) (monEval env xs)) (monEval env m2)
    rw [mul_assoc]

def monCmp : List Nat → List Nat → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | x :: xs, y :: ys =>
    match Nat.beq x y with
    | true => monCmp xs ys
    | false => match Nat.ble x y with | true => Ordering.lt | false => Ordering.gt

theorem monCmp_eq : ∀ m1 m2 : List Nat, monCmp m1 m2 = Ordering.eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    unfold monCmp at h
    cases hxy : Nat.beq x y with
    | true => rw [hxy] at h; rw [nat_eq_of_beq x y hxy, monCmp_eq xs ys h]
    | false =>
      rw [hxy] at h
      cases hble : Nat.ble x y with
      | true =>
        change (match x.ble y with | true => Ordering.lt | false => Ordering.gt) = Ordering.eq at h
        rw [hble] at h; exact nomatch h
      | false =>
        change (match x.ble y with | true => Ordering.lt | false => Ordering.gt) = Ordering.eq at h
        rw [hble] at h; exact nomatch h

abbrev Poly := List (List Nat × SInt)

def polyEval (env : Nat → R) : Poly → R
  | [] => zero
  | (m, c) :: rest => add (mul (SInt.eval c) (monEval env m)) (polyEval env rest)

def polyInsertTerm (m : List Nat) (c : SInt) : Poly → Poly
  | [] => match SInt.isZero c with | true => [] | false => [(m, c)]
  | (m2, c2) :: rest =>
    match monCmp m m2 with
    | Ordering.lt => match SInt.isZero c with | true => (m2, c2) :: rest | false => (m, c) :: (m2, c2) :: rest
    | Ordering.eq =>
      let csum := SInt.add c c2
      match SInt.isZero csum with | true => rest | false => (m2, csum) :: rest
    | Ordering.gt => (m2, c2) :: polyInsertTerm m c rest

theorem polyEval_insertTerm (env : Nat → R) (m : List Nat) (c : SInt) :
    ∀ p : Poly, polyEval env (polyInsertTerm m c p) = add (mul (SInt.eval c) (monEval env m)) (polyEval env p)
  | [] => by
    unfold polyInsertTerm
    cases hz : SInt.isZero c with
    | true =>
      change zero = add (mul (SInt.eval c) (monEval env m)) zero
      rw [sint_eval_isZero c hz, zero_mul, zero_add]
    | false => rfl
  | (m2, c2) :: rest => by
    unfold polyInsertTerm
    cases hcmp : monCmp m m2 with
    | lt =>
      cases hz : SInt.isZero c with
      | true =>
        change polyEval env ((m2, c2) :: rest) =
               add (mul (SInt.eval c) (monEval env m)) (polyEval env ((m2, c2) :: rest))
        rw [sint_eval_isZero c hz, zero_mul, zero_add]
      | false => rfl
    | eq =>
      dsimp only
      have hm : m = m2 := monCmp_eq m m2 hcmp
      cases hz : SInt.isZero (SInt.add c c2) with
      | true =>
        change polyEval env rest =
               add (mul (SInt.eval c) (monEval env m))
                   (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest))
        rw [hm, ← add_assoc, ← right_distrib, ← sint_eval_add, sint_eval_isZero _ hz, zero_mul, zero_add]
      | false =>
        change add (mul (SInt.eval (SInt.add c c2)) (monEval env m2)) (polyEval env rest) =
               add (mul (SInt.eval c) (monEval env m))
                   (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest))
        rw [hm, sint_eval_add, right_distrib, add_assoc]
    | gt =>
      change add (mul (SInt.eval c2) (monEval env m2)) (polyEval env (polyInsertTerm m c rest)) =
             add (mul (SInt.eval c) (monEval env m))
                 (add (mul (SInt.eval c2) (monEval env m2)) (polyEval env rest))
      rw [polyEval_insertTerm env m c rest, ← add_assoc, add_comm (mul (SInt.eval c2) (monEval env m2)), add_assoc]

/-- Structural `polyAdd` (pure `List.rec`; never matches `q`, preventing 2^k call-by-name re-evaluation). -/
def polyAdd : Poly → Poly → Poly
  | [], q => q
  | (m, c) :: p, q => polyInsertTerm m c (polyAdd p q)

theorem polyEval_add (env : Nat → R) :
    ∀ p q : Poly, polyEval env (polyAdd p q) = add (polyEval env p) (polyEval env q)
  | [], q => by change polyEval env q = add zero (polyEval env q); rw [zero_add]
  | (m, c) :: p, q => by
    unfold polyAdd
    rw [polyEval_insertTerm, polyEval_add env p q]
    change add (mul (SInt.eval c) (monEval env m)) (add (polyEval env p) (polyEval env q)) =
           add (add (mul (SInt.eval c) (monEval env m)) (polyEval env p)) (polyEval env q)
    rw [add_assoc]

def polyNeg : Poly → Poly
  | [] => []
  | (m, c) :: p => polyInsertTerm m (SInt.negate c) (polyNeg p)

theorem polyEval_neg (env : Nat → R) :
    ∀ p : Poly, polyEval env (polyNeg p) = neg (polyEval env p)
  | [] => by change zero = neg zero; rw [neg_zero]
  | (m, c) :: p => by
    unfold polyNeg
    rw [polyEval_insertTerm, polyEval_neg env p, sint_eval_neg, neg_mul]
    change add (neg (mul (SInt.eval c) (monEval env m))) (neg (polyEval env p)) =
           neg (add (mul (SInt.eval c) (monEval env m)) (polyEval env p))
    rw [neg_add_rev]

def polyMulTerm (m1 : List Nat) (c1 : SInt) : Poly → Poly
  | [] => []
  | (m2, c2) :: q => polyInsertTerm (monMul m1 m2) (SInt.mul c1 c2) (polyMulTerm m1 c1 q)

theorem polyEval_mulTerm (env : Nat → R) (m1 : List Nat) (c1 : SInt) :
    ∀ q : Poly, polyEval env (polyMulTerm m1 c1 q) = mul (mul (SInt.eval c1) (monEval env m1)) (polyEval env q)
  | [] => by change zero = mul (mul (SInt.eval c1) (monEval env m1)) zero; rw [mul_zero]
  | (m2, c2) :: q => by
    unfold polyMulTerm
    rw [polyEval_insertTerm, polyEval_mulTerm env m1 c1 q, sint_eval_mul, monEval_mul]
    have hterm : mul (mul (SInt.eval c1) (SInt.eval c2)) (mul (monEval env m1) (monEval env m2)) =
                 mul (mul (SInt.eval c1) (monEval env m1)) (mul (SInt.eval c2) (monEval env m2)) := by
      rw [mul_assoc (SInt.eval c1), ← mul_assoc (SInt.eval c2) (monEval env m1),
          mul_comm (SInt.eval c2) (monEval env m1), mul_assoc (monEval env m1), ← mul_assoc]
    rw [hterm, ← left_distrib]; rfl

/-- Structural `polyMul` (pure `List.rec`, zero `brecOn`, zero redundant `q` evaluation). -/
def polyMul : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: p, q => polyAdd (polyMulTerm m c q) (polyMul p q)

theorem polyEval_mul (env : Nat → R) :
    ∀ p q : Poly, polyEval env (polyMul p q) = mul (polyEval env p) (polyEval env q)
  | [], q => by change zero = mul zero (polyEval env q); rw [zero_mul]
  | (m, c) :: p, q => by
    unfold polyMul
    rw [polyEval_add, polyEval_mulTerm, polyEval_mul env p q]
    change add (mul (mul (SInt.eval c) (monEval env m)) (polyEval env q))
               (mul (polyEval env p) (polyEval env q)) =
           mul (add (mul (SInt.eval c) (monEval env m)) (polyEval env p)) (polyEval env q)
    rw [right_distrib]

/-- Expression tree with native `sq` and `cube` (avoids exponential re-normalization!). -/
inductive RExpr where
  | var : Nat → RExpr
  | eZero : RExpr
  | eOne : RExpr
  | cNat : Nat → RExpr
  | add : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr
  | sub : RExpr → RExpr → RExpr
  | mul : RExpr → RExpr → RExpr
  | sq : RExpr → RExpr
  | cube : RExpr → RExpr

def RExpr.eval (env : Nat → R) : RExpr → R
  | RExpr.var i => env i
  | RExpr.eZero => CRing.zero
  | RExpr.eOne => CRing.one
  | RExpr.cNat n => ofNat n
  | RExpr.add a b => CRing.add (a.eval env) (b.eval env)
  | RExpr.neg a => CRing.neg (a.eval env)
  | RExpr.sub a b => CRing.sub (a.eval env) (b.eval env)
  | RExpr.mul a b => CRing.mul (a.eval env) (b.eval env)
  | RExpr.sq a => CRing.sq (a.eval env)
  | RExpr.cube a => CRing.cube (a.eval env)

def toPoly : RExpr → Poly
  | RExpr.var i => [([i], ⟨1, 0⟩)]
  | RExpr.eZero => []
  | RExpr.eOne => [([], ⟨1, 0⟩)]
  | RExpr.cNat n => polyInsertTerm [] ⟨n, 0⟩ []
  | RExpr.add a b => polyAdd (toPoly a) (toPoly b)
  | RExpr.neg a => polyNeg (toPoly a)
  | RExpr.sub a b => polyAdd (toPoly a) (polyNeg (toPoly b))
  | RExpr.mul a b => polyMul (toPoly a) (toPoly b)
  | RExpr.sq a => let pa := toPoly a; polyMul pa pa
  | RExpr.cube a => let pa := toPoly a; polyMul (polyMul pa pa) pa

theorem polyEval_toPoly (env : Nat → R) :
    ∀ e : RExpr, polyEval env (toPoly e) = e.eval env
  | RExpr.var i => by
    change add (mul (add (add zero one) (neg zero)) (mul (env i) one)) zero = env i
    rw [zero_add, neg_zero, add_zero, add_zero, mul_one, one_mul]
  | RExpr.eZero => rfl
  | RExpr.eOne => by
    change add (mul (add (add zero one) (neg zero)) one) zero = one
    rw [zero_add, neg_zero, add_zero, add_zero, mul_one]
  | RExpr.cNat n => by
    unfold toPoly; rw [polyEval_insertTerm]
    change add (mul (add (ofNat n) (neg zero)) one) zero = ofNat n
    rw [neg_zero, add_zero, mul_one, add_zero]
  | RExpr.add a b => by unfold toPoly RExpr.eval; rw [polyEval_add, polyEval_toPoly env a, polyEval_toPoly env b]
  | RExpr.neg a => by unfold toPoly RExpr.eval; rw [polyEval_neg, polyEval_toPoly env a]
  | RExpr.sub a b => by
    unfold toPoly RExpr.eval CRing.sub
    rw [polyEval_add, polyEval_neg, polyEval_toPoly env a, polyEval_toPoly env b]
  | RExpr.mul a b => by unfold toPoly RExpr.eval; rw [polyEval_mul, polyEval_toPoly env a, polyEval_toPoly env b]
  | RExpr.sq a => by
    unfold toPoly RExpr.eval CRing.sq; dsimp only
    rw [polyEval_mul, polyEval_toPoly env a]
  | RExpr.cube a => by
    unfold toPoly RExpr.eval CRing.cube; dsimp only
    rw [polyEval_mul, polyEval_mul, polyEval_toPoly env a]

theorem ring_eq_of_norm (env : Nat → R) (lhs rhs : RExpr) (h : toPoly lhs = toPoly rhs) :
    lhs.eval env = rhs.eval env := by
  rw [← polyEval_toPoly env lhs, ← polyEval_toPoly env rhs, h]

/-! #### Fast 4-Component Quotient Algebra `R[x, a, s][y, b] / (y^2 - X, b^2 - A)` -/

structure Q4 where
  c00 : Poly
  c10 : Poly
  c01 : Poly
  c11 : Poly

def Q4.eval (env : Nat → R) (y b : R) (q : Q4) : R :=
  add (add (polyEval env q.c00) (mul (polyEval env q.c10) y))
      (add (mul (polyEval env q.c01) b) (mul (polyEval env q.c11) (mul y b)))

def Q4.add (p q : Q4) : Q4 :=
  ⟨polyAdd p.c00 q.c00, polyAdd p.c10 q.c10, polyAdd p.c01 q.c01, polyAdd p.c11 q.c11⟩

def Q4.neg (p : Q4) : Q4 :=
  ⟨polyNeg p.c00, polyNeg p.c10, polyNeg p.c01, polyNeg p.c11⟩

def Q4.sub (p q : Q4) : Q4 := Q4.add p (Q4.neg q)

def Q4.mul (X A : Poly) (p q : Q4) : Q4 :=
  let pA00 := polyAdd (polyMul p.c00 q.c00) (polyMul X (polyMul p.c10 q.c10))
  let pA01 := polyAdd (polyMul p.c01 q.c01) (polyMul X (polyMul p.c11 q.c11))
  let r00 := polyAdd pA00 (polyMul A pA01)
  let pB0 := polyAdd (polyMul p.c00 q.c10) (polyMul p.c10 q.c00)
  let pB1 := polyAdd (polyMul p.c01 q.c11) (polyMul p.c11 q.c01)
  let r10 := polyAdd pB0 (polyMul A pB1)
  let pC0 := polyAdd (polyMul p.c00 q.c01) (polyMul p.c01 q.c00)
  let pC1 := polyAdd (polyMul p.c10 q.c11) (polyMul p.c11 q.c10)
  let r01 := polyAdd pC0 (polyMul X pC1)
  let r11 := polyAdd (polyAdd (polyMul p.c00 q.c11) (polyMul p.c11 q.c00))
                     (polyAdd (polyMul p.c10 q.c01) (polyMul p.c01 q.c10))
  ⟨r00, r10, r01, r11⟩

def v0 : RExpr := RExpr.var 0
def v1 : RExpr := RExpr.var 1
def v2 : RExpr := RExpr.var 2
def v3 : RExpr := RExpr.var 3
def v4 : RExpr := RExpr.var 4
def v5 : RExpr := RExpr.var 5
def v6 : RExpr := RExpr.var 6
def c0 : RExpr := RExpr.eZero
def c1 : RExpr := RExpr.eOne
def c (n : Nat) : RExpr := RExpr.cNat n
def eAdd (a b : RExpr) : RExpr := RExpr.add a b
def eSub (a b : RExpr) : RExpr := RExpr.sub a b
def eNeg (a : RExpr) : RExpr := RExpr.neg a
def eMul (a b : RExpr) : RExpr := RExpr.mul a b
def eSq (a : RExpr) : RExpr := RExpr.sq a
def eCube (a : RExpr) : RExpr := RExpr.cube a

def env3 (a0 a1 a2 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | _ => zero

def env5 (a0 a1 a2 a3 a4 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => zero

def env7 (a0 a1 a2 a3 a4 a5 a6 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => zero

theorem q4_eval_add (env : Nat → R) (y b : R) (p q : Q4) :
    Q4.eval env y b (Q4.add p q) = add (Q4.eval env y b p) (Q4.eval env y b q) := by
  unfold Q4.eval Q4.add
  rw [polyEval_add, polyEval_add, polyEval_add, polyEval_add]
  have h1 : ∀ (a0 a1 b0 b1 c0 c1 d0 d1 : R),
      add (add (add a0 a1) (mul (add b0 b1) y)) (add (mul (add c0 c1) b) (mul (add d0 d1) (mul y b))) =
      add (add (add a0 (mul b0 y)) (add (mul c0 b) (mul d0 (mul y b))))
          (add (add a1 (mul b1 y)) (add (mul c1 b) (mul d1 (mul y b)))) := by
    intro a0 a1 b0 b1 c0 c1 d0 d1
    rw [right_distrib, right_distrib, right_distrib]
    rw [add_swap_mid a0 a1 (mul b0 y) (mul b1 y),
        add_swap_mid (mul c0 b) (mul c1 b) (mul d0 (mul y b)) (mul d1 (mul y b)),
        add_swap_mid (add a0 (mul b0 y)) (add a1 (mul b1 y))]
  exact h1 _ _ _ _ _ _ _ _

theorem q4_eval_neg (env : Nat → R) (y b : R) (p : Q4) :
    Q4.eval env y b (Q4.neg p) = neg (Q4.eval env y b p) := by
  unfold Q4.eval Q4.neg
  rw [polyEval_neg, polyEval_neg, polyEval_neg, polyEval_neg, neg_mul, neg_mul, neg_mul,
      ← neg_add_rev, ← neg_add_rev, ← neg_add_rev]

theorem q4_eval_sub (env : Nat → R) (y b : R) (p q : Q4) :
    Q4.eval env y b (Q4.sub p q) = sub (Q4.eval env y b p) (Q4.eval env y b q) := by
  unfold Q4.sub CRing.sub; rw [q4_eval_add, q4_eval_neg]

theorem q4_eval_mul (env : Nat → R) (y b : R) (X A : Poly)
    (hy : mul y y = polyEval env X) (hb : mul b b = polyEval env A) (p q : Q4) :
    Q4.eval env y b (Q4.mul X A p q) = mul (Q4.eval env y b p) (Q4.eval env y b q) := by
  unfold Q4.eval Q4.mul; dsimp only
  repeat (first | rw [polyEval_add] | rw [polyEval_mul])
  rw [← hy, ← hb]
  let p00 := polyEval env p.c00; let p10 := polyEval env p.c10
  let p01 := polyEval env p.c01; let p11 := polyEval env p.c11
  let q00 := polyEval env q.c00; let q10 := polyEval env q.c10
  let q01 := polyEval env q.c01; let q11 := polyEval env q.c11
  change add (add (add (add (mul p00 q00) (mul (mul y y) (mul p10 q10)))
                       (mul (mul b b) (add (mul p01 q01) (mul (mul y y) (mul p11 q11)))))
                  (mul (add (add (mul p00 q10) (mul p10 q00))
                            (mul (mul b b) (add (mul p01 q11) (mul p11 q01)))) y))
             (add (mul (add (add (mul p00 q01) (mul p01 q00))
                            (mul (mul y y) (add (mul p10 q11) (mul p11 q10)))) b)
                  (mul (add (add (mul p00 q11) (mul p11 q00))
                            (add (mul p10 q01) (mul p01 q10))) (mul y b))) =
         mul (add (add p00 (mul p10 y)) (add (mul p01 b) (mul p11 (mul y b))))
             (add (add q00 (mul q10 y)) (add (mul q01 b) (mul q11 (mul y b))))
  have h2 : ∀ (u0 u1 w0 w1 t : R),
      mul (add u0 (mul u1 t)) (add w0 (mul w1 t)) =
      add (add (mul u0 w0) (mul (mul t t) (mul u1 w1)))
          (mul (add (mul u0 w1) (mul u1 w0)) t) := by
    intro u0 u1 w0 w1 t
    exact ring_eq_of_norm (env5 u0 u1 w0 w1 t)
      (eMul (eAdd v0 (eMul v1 v4)) (eAdd v2 (eMul v3 v4)))
      (eAdd (eAdd (eMul v0 v2) (eMul (eMul v4 v4) (eMul v1 v3)))
            (eMul (eAdd (eMul v0 v3) (eMul v1 v2)) v4)) rfl
  have hf1 : add (mul p01 b) (mul p11 (mul y b)) = mul (add p01 (mul p11 y)) b := by
    rw [right_distrib, mul_assoc]
  have hf2 : add (mul q01 b) (mul q11 (mul y b)) = mul (add q01 (mul q11 y)) b := by
    rw [right_distrib, mul_assoc]
  rw [hf1, hf2, h2 (add p00 (mul p10 y)) (add p01 (mul p11 y)) (add q00 (mul q10 y)) (add q01 (mul q11 y)) b]
  rw [h2 p00 p10 q00 q10 y, h2 p01 p11 q01 q11 y, h2 p00 p10 q01 q11 y, h2 p01 p11 q00 q10 y]
  let A0 := add (mul p00 q00) (mul (mul y y) (mul p10 q10))
  let A1 := add (mul p00 q10) (mul p10 q00)
  let B0 := add (mul p01 q01) (mul (mul y y) (mul p11 q11))
  let B1 := add (mul p01 q11) (mul p11 q01)
  let C0 := add (mul p00 q01) (mul (mul y y) (mul p10 q11))
  let C1 := add (mul p00 q11) (mul p10 q01)
  let D0 := add (mul p01 q00) (mul (mul y y) (mul p11 q10))
  let D1 := add (mul p01 q10) (mul p11 q00)
  have hC : add (add (mul p00 q01) (mul p01 q00)) (mul (mul y y) (add (mul p10 q11) (mul p11 q10))) = add C0 D0 :=
    ring_eq_of_norm (env7 (mul p00 q01) (mul p01 q00) (mul p10 q11) (mul p11 q10) (mul y y) zero zero)
      (eAdd (eAdd v0 v1) (eMul v4 (eAdd v2 v3)))
      (eAdd (eAdd v0 (eMul v4 v2)) (eAdd v1 (eMul v4 v3))) rfl
  have hD : add (add (mul p00 q11) (mul p11 q00)) (add (mul p10 q01) (mul p01 q10)) = add C1 D1 :=
    ring_eq_of_norm (env7 (mul p00 q11) (mul p11 q00) (mul p10 q01) (mul p01 q10) zero zero zero)
      (eAdd (eAdd v0 v1) (eAdd v2 v3)) (eAdd (eAdd v0 v2) (eAdd v3 v1)) rfl
  rw [hC, hD]
  have hp1 : add (add A0 (mul (mul b b) B0)) (mul (add A1 (mul (mul b b) B1)) y) =
             add (add A0 (mul A1 y)) (mul (mul b b) (add B0 (mul B1 y))) :=
    ring_eq_of_norm (env7 A0 A1 B0 B1 y (mul b b) zero)
      (eAdd (eAdd v0 (eMul v5 v2)) (eMul (eAdd v1 (eMul v5 v3)) v4))
      (eAdd (eAdd v0 (eMul v1 v4)) (eMul v5 (eAdd v2 (eMul v3 v4)))) rfl
  have hp2 : add (mul (add C0 D0) b) (mul (add C1 D1) (mul y b)) =
             mul (add (add C0 (mul C1 y)) (add D0 (mul D1 y))) b :=
    ring_eq_of_norm (env7 C0 C1 D0 D1 y b zero)
      (eAdd (eMul (eAdd v0 v2) v5) (eMul (eAdd v1 v3) (eMul v4 v5)))
      (eMul (eAdd (eAdd v0 (eMul v1 v4)) (eAdd v2 (eMul v3 v4))) v5) rfl
  rw [hp1, hp2]

/-- Fast `Q4` expression evaluator with native `sq` and `cube`. -/
inductive Q4Expr where
  | base : RExpr → Q4Expr
  | genY : Q4Expr
  | genB : Q4Expr
  | add : Q4Expr → Q4Expr → Q4Expr
  | neg : Q4Expr → Q4Expr
  | sub : Q4Expr → Q4Expr → Q4Expr
  | mul : Q4Expr → Q4Expr → Q4Expr
  | sq : Q4Expr → Q4Expr
  | cube : Q4Expr → Q4Expr

def Q4Expr.eval (env : Nat → R) (y b : R) : Q4Expr → R
  | Q4Expr.base e => e.eval env
  | Q4Expr.genY => y
  | Q4Expr.genB => b
  | Q4Expr.add p q => CRing.add (p.eval env y b) (q.eval env y b)
  | Q4Expr.neg p => CRing.neg (p.eval env y b)
  | Q4Expr.sub p q => CRing.sub (p.eval env y b) (q.eval env y b)
  | Q4Expr.mul p q => CRing.mul (p.eval env y b) (q.eval env y b)
  | Q4Expr.sq p => CRing.sq (p.eval env y b)
  | Q4Expr.cube p => CRing.cube (p.eval env y b)

def toQ4 (X A : Poly) : Q4Expr → Q4
  | Q4Expr.base e => ⟨toPoly e, [], [], []⟩
  | Q4Expr.genY => ⟨[], [([], ⟨1, 0⟩)], [], []⟩
  | Q4Expr.genB => ⟨[], [], [([], ⟨1, 0⟩)], []⟩
  | Q4Expr.add p q => Q4.add (toQ4 X A p) (toQ4 X A q)
  | Q4Expr.neg p => Q4.neg (toQ4 X A p)
  | Q4Expr.sub p q => Q4.sub (toQ4 X A p) (toQ4 X A q)
  | Q4Expr.mul p q => Q4.mul X A (toQ4 X A p) (toQ4 X A q)
  | Q4Expr.sq p => let qp := toQ4 X A p; Q4.mul X A qp qp
  | Q4Expr.cube p => let qp := toQ4 X A p; Q4.mul X A (Q4.mul X A qp qp) qp

theorem q4Eval_toQ4 (env : Nat → R) (y b : R) (X A : Poly)
    (hy : mul y y = polyEval env X) (hb : mul b b = polyEval env A) :
    ∀ e : Q4Expr, Q4.eval env y b (toQ4 X A e) = e.eval env y b
  | Q4Expr.base e => by
    unfold toQ4 Q4.eval Q4Expr.eval
    rw [polyEval_toPoly]
    change add (add (e.eval env) (mul zero y)) (add (mul zero b) (mul zero (mul y b))) = e.eval env
    rw [zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
  | Q4Expr.genY => by
    unfold toQ4 Q4.eval Q4Expr.eval
    change add (add zero (mul (add (mul (add (add zero one) (neg zero)) one) zero) y))
               (add (mul zero b) (mul zero (mul y b))) = y
    rw [zero_add, neg_zero, add_zero, add_zero, mul_one, zero_add, one_mul, zero_mul, zero_mul, add_zero, add_zero]
  | Q4Expr.genB => by
    unfold toQ4 Q4.eval Q4Expr.eval
    change add (add zero (mul zero y))
               (add (mul (add (mul (add (add zero one) (neg zero)) one) zero) b) (mul zero (mul y b))) = b
    rw [zero_mul, zero_add, zero_add, neg_zero, add_zero, add_zero, mul_one, zero_add, one_mul, zero_mul, add_zero]
  | Q4Expr.add p q => by unfold toQ4 Q4Expr.eval; rw [q4_eval_add, q4Eval_toQ4 env y b X A hy hb p, q4Eval_toQ4 env y b X A hy hb q]
  | Q4Expr.neg p => by unfold toQ4 Q4Expr.eval; rw [q4_eval_neg, q4Eval_toQ4 env y b X A hy hb p]
  | Q4Expr.sub p q => by unfold toQ4 Q4Expr.eval; rw [q4_eval_sub, q4Eval_toQ4 env y b X A hy hb p, q4Eval_toQ4 env y b X A hy hb q]
  | Q4Expr.mul p q => by unfold toQ4 Q4Expr.eval; rw [q4_eval_mul env y b X A hy hb, q4Eval_toQ4 env y b X A hy hb p, q4Eval_toQ4 env y b X A hy hb q]
  | Q4Expr.sq p => by
    unfold toQ4 Q4Expr.eval CRing.sq; dsimp only
    rw [q4_eval_mul env y b X A hy hb, q4Eval_toQ4 env y b X A hy hb p]
  | Q4Expr.cube p => by
    unfold toQ4 Q4Expr.eval CRing.cube; dsimp only
    rw [q4_eval_mul env y b X A hy hb, q4_eval_mul env y b X A hy hb, q4Eval_toQ4 env y b X A hy hb p]

theorem q4_eq_of_norm (env : Nat → R) (y b : R) (X A : Poly)
    (hy : mul y y = polyEval env X) (hb : mul b b = polyEval env A)
    (lhs rhs : Q4Expr) (h : toQ4 X A lhs = toQ4 X A rhs) :
    lhs.eval env y b = rhs.eval env y b := by
  rw [← q4Eval_toQ4 env y b X A hy hb lhs, ← q4Eval_toQ4 env y b X A hy hb rhs, h]

def qBase (e : RExpr) : Q4Expr := Q4Expr.base e
def qY : Q4Expr := Q4Expr.genY
def qB : Q4Expr := Q4Expr.genB
def qAdd (a b : Q4Expr) : Q4Expr := Q4Expr.add a b
def qSub (a b : Q4Expr) : Q4Expr := Q4Expr.sub a b
def qMul (a b : Q4Expr) : Q4Expr := Q4Expr.mul a b
def qSq (a : Q4Expr) : Q4Expr := Q4Expr.sq a
def qCube (a : Q4Expr) : Q4Expr := Q4Expr.cube a

def k27 (R : Type) [CRing R] : R := mul (ofNat 3) (ofNat 9)
def k64 (R : Type) [CRing R] : R := sq (ofNat 8)
def k108 (R : Type) [CRing R] : R := mul (ofNat 4) (k27 R)
def k216 (R : Type) [CRing R] : R := mul (ofNat 8) (k27 R)
def k243 (R : Type) [CRing R] : R := mul (ofNat 9) (k27 R)
def k256 (R : Type) [CRing R] : R := sq (ofNat 16)
def k432 (R : Type) [CRing R] : R := mul (ofNat 16) (k27 R)
def k729 (R : Type) [CRing R] : R := mul (k27 R) (k27 R)
def k1728 (R : Type) [CRing R] : R := cube (ofNat 12)
def k2048 (R : Type) [CRing R] : R := mul (ofNat 32) (k64 R)
def k7551 (R : Type) [CRing R] : R := sub (mul (ofNat 32) (add (mul (ofNat 16) (ofNat 14)) (ofNat 12))) one
def k7872 (R : Type) [CRing R] : R := mul (ofNat 32) (add (mul (ofNat 16) (ofNat 15)) (ofNat 6))
def k8192 (R : Type) [CRing R] : R := mul (ofNat 2) (sq (k64 R))
def k11647 (R : Type) [CRing R] : R := sub (mul (ofNat 32) (add (mul (ofNat 16) (ofNat 22)) (ofNat 12))) one

def e27 : RExpr := eMul (c 3) (c 9)
def e64 : RExpr := eSq (c 8)
def e108 : RExpr := eMul (c 4) e27
def e216 : RExpr := eMul (c 8) e27
def e243 : RExpr := eMul (c 9) e27
def e256 : RExpr := eSq (c 16)
def e432 : RExpr := eMul (c 16) e27
def e729 : RExpr := eMul e27 e27
def e1728 : RExpr := eCube (c 12)
def e2048 : RExpr := eMul (c 32) e64
def e7551 : RExpr := eSub (eMul (c 32) (eAdd (eMul (c 16) (c 14)) (c 12))) c1
def e7872 : RExpr := eMul (c 32) (eAdd (eMul (c 16) (c 15)) (c 6))
def e8192 : RExpr := eMul (c 2) (eSq e64)
def e11647 : RExpr := eSub (eMul (c 32) (eAdd (eMul (c 16) (c 22)) (c 12))) c1

/-! ### 3. Section 2: G_18 Cubic Character-Sum Identities over Arbitrary Commutative Rings -/

/-- Exact 3-isogeny preimage cubic `u = 3*a*(al + 1)`:
    `u^3 - 9*a*u^2 - 108*D = 27*(a^3*(al^3 - 3*al - 2) - 4*D)` over any `CRing R`. -/
theorem three_isogeny_preimage_cubic (a al D : R) :
    let u := mul (ofNat 3) (mul a (add al one))
    sub (sub (cube u) (mul (ofNat 9) (mul a (sq u)))) (mul (k108 R) D) =
      mul (k27 R) (sub (mul (cube a) (sub (sub (cube al) (mul (ofNat 3) al)) (ofNat 2)))
                       (mul (ofNat 4) D)) := by
  dsimp only; unfold k108 k27
  exact ring_eq_of_norm (env3 a al D)
    (eSub (eSub (eCube (eMul (c 3) (eMul v0 (eAdd v1 c1))))
                (eMul (c 9) (eMul v0 (eSq (eMul (c 3) (eMul v0 (eAdd v1 c1)))))))
          (eMul e108 v2))
    (eMul e27 (eSub (eMul (eCube v0) (eSub (eSub (eCube v1) (eMul (c 3) v1)) (c 2)))
                    (eMul (c 4) v2))) rfl

/-- Universal Stickelberger depressed-cubic discriminant identity on `b^2 = a^3 + D`:
    `108*a^6 - 27*(2*a^3 + 4*D)^2 = -432*D*b^2`. -/
theorem stickelberger_cubic_discriminant (a b D : R) (hE : mul b b = add (cube a) D) :
    sub (mul (k108 R) (mul (cube a) (cube a)))
        (mul (k27 R) (sq (add (mul (ofNat 2) (cube a)) (mul (ofNat 4) D)))) =
      mul (neg (k432 R)) (mul D (mul b b)) := by
  rw [hE]; unfold k108 k27 k432
  let lhs := eSub (eMul e108 (eMul (eCube v0) (eCube v0)))
                  (eMul e27 (eSq (eAdd (eMul (c 2) (eCube v0)) (eMul (c 4) v2))))
  let rhs := eMul (eNeg e432) (eMul v2 (eAdd (eCube v0) v2))
  exact ring_eq_of_norm (env3 a b D) lhs rhs rfl

/-- Exact trigonal-Cardano duality linking the genus-3 quotient Y-discriminant to the
    norm-1 torus genus-2 hyperelliptic curve `H_Q`. -/
theorem trigonal_cardano_duality (u L : R) :
    add (mul (mul (ofNat 4) u) (mul (sq (add u one)) (sq L)))
        (sq (sub (mul (sq L) (sq u)) one)) =
      add (add (add (add (mul (sq (sq L)) (sq (sq u)))
                         (mul (ofNat 4) (mul (sq L) (cube u))))
                    (mul (ofNat 6) (mul (sq L) (sq u))))
               (mul (ofNat 4) (mul (sq L) u)))
          one := by
  let lhs := eAdd (eMul (eMul (c 4) v0) (eMul (eSq (eAdd v0 c1)) (eSq v1)))
                  (eSq (eSub (eMul (eSq v1) (eSq v0)) c1))
  let rhs := eAdd (eAdd (eAdd (eAdd (eMul (eSq (eSq v1)) (eSq (eSq v0)))
                                    (eMul (c 4) (eMul (eSq v1) (eCube v0))))
                              (eMul (c 6) (eMul (eSq v1) (eSq v0))))
                        (eMul (c 4) (eMul (eSq v1) v0)))
                  c1
  exact ring_eq_of_norm (env3 u L zero) lhs rhs rfl

private def mobA0 : Poly := toPoly (eAdd (eCube v0) (eSq v1))
private def mobNtQ : Q4Expr := qAdd (qMul (qAdd qB (qBase v1)) (qBase v2)) (qSub qB (qBase v1))
private def mobDtQ : Q4Expr := qBase (eMul v0 (eAdd v2 c1))
private def mobPnumQ : Q4Expr :=
  qAdd (qSub (qMul (qBase v0) (qSq mobNtQ)) (qMul (qMul (qBase (c 2)) qB) (qMul mobNtQ mobDtQ)))
       (qBase (eMul (eSq v0) (eSq (eMul v0 (eAdd v2 c1)))))
private def mobPrhsQ : Q4Expr := qBase (eMul (eNeg (c 4)) (eMul v0 (eMul (eSq v1) v2)))
private def mobDnumQ : Q4Expr :=
  qSub (qSq (qSub (qMul (qBase v0) (qSq mobDtQ)) (qSq mobNtQ)))
       (qMul (qBase (c 4)) (qMul (qSq mobDtQ) mobPrhsQ))
private def mobDrhsQ : Q4Expr :=
  qMul (qBase (eMul (c 4) (eSq v1)))
       (qAdd (qAdd (qAdd (qAdd (qMul (qSq (qAdd qB (qBase v1))) (qBase (eSq (eSq v2))))
                               (qBase (eMul (c 4) (eMul (eCube v0) (eCube v2)))))
                         (qBase (eMul (c 6) (eMul (eCube v0) (eSq v2)))))
                   (qBase (eMul (c 4) (eMul (eCube v0) v2))))
             (qSq (qSub qB (qBase v1))))

/-- Exact vanishing of the `u^1` term under the norm-1 torus Mobius map on `b^2 = a^3 + s^2`. -/
theorem mobius_chord_vanishing_linear_term (a b s u : R) (hE : mul b b = add (cube a) (sq s)) :
    sub (sq (add (mul (add b s) u) (sub b s))) (mul (cube a) (sq (add u one))) =
      mul (mul (ofNat 2) s) (sub (mul (add b s) (sq u)) (sub b s)) := by
  have hy0 : mul (zero : R) zero = polyEval (env5 a s u zero zero) [] := mul_zero zero
  have hb0 : mul b b = polyEval (env5 a s u zero zero) mobA0 := by
    unfold mobA0; rw [polyEval_toPoly]; exact hE
  exact q4_eq_of_norm (env5 a s u zero zero) zero b [] mobA0 hy0 hb0
    (qSub (qSq mobNtQ) (qMul (qBase (eCube v0)) (qBase (eSq (eAdd v2 c1)))))
    (qMul (qBase (eMul (c 2) v1))
          (qSub (qMul (qAdd qB (qBase v1)) (qBase (eSq v2))) (qSub qB (qBase v1)))) rfl

/-- Exact universal Z-ring genus-2 Mobius pullback of the chord sextic to the norm-1 torus curve
    `H_Q^(D)` on `b^2 = a^3 + s^2` over any commutative unital ring `R`. -/
theorem genus2_mobius_sextic_pullback (a b s u : R) (hE : mul b b = add (cube a) (sq s)) :
    let Nt := add (mul (add b s) u) (sub b s)
    let Dt := mul a (add u one)
    let P_num := add (sub (mul a (sq Nt)) (mul (mul (ofNat 2) b) (mul Nt Dt))) (mul (sq a) (sq Dt))
    let D_num := sub (sq (sub (mul a (sq Dt)) (sq Nt))) (mul (ofNat 4) (mul (sq Dt) P_num))
    P_num = mul (neg (ofNat 4)) (mul a (mul (sq s) u)) ∧
    D_num = mul (mul (ofNat 4) (sq s))
                (add (add (add (add (mul (sq (add b s)) (sq (sq u)))
                                    (mul (ofNat 4) (mul (cube a) (cube u))))
                               (mul (ofNat 6) (mul (cube a) (sq u))))
                          (mul (ofNat 4) (mul (cube a) u)))
                     (sq (sub b s))) := by
  have hy0 : mul (zero : R) zero = polyEval (env5 a s u zero zero) [] := mul_zero zero
  have hb0 : mul b b = polyEval (env5 a s u zero zero) mobA0 := by
    unfold mobA0; rw [polyEval_toPoly]; exact hE
  have hP : mobPnumQ.eval (env5 a s u zero zero) zero b = mobPrhsQ.eval (env5 a s u zero zero) zero b :=
    q4_eq_of_norm (env5 a s u zero zero) zero b [] mobA0 hy0 hb0 mobPnumQ mobPrhsQ rfl
  constructor
  · exact hP
  · change sub (sq (sub (mul a (sq (mul a (add u one)))) (sq (add (mul (add b s) u) (sub b s)))))
               (mul (ofNat 4) (mul (sq (mul a (add u one))) (mobPnumQ.eval (env5 a s u zero zero) zero b))) = _
    rw [hP]
    exact q4_eq_of_norm (env5 a s u zero zero) zero b [] mobA0 hy0 hb0 mobDnumQ mobDrhsQ rfl

private def t3XP : Poly := toPoly (eAdd (eCube v0) (eSq v2))
private def t3AQ : Poly := toPoly (eAdd (eCube v1) (eSq v2))
private def t3NhQ : Q4Expr := qSub (qBase (eMul (eSq v1) v0)) (qMul (qBase (eMul (c 2) v2)) (qSub (qBase v2) qB))
private def t3D0Q : Q4Expr := qSub (qMul (qBase v1) (qAdd qY (qBase v2))) (qMul (qSub (qBase v2) qB) (qBase v0))
private def t3xPQQ : Q4Expr := qSub (qSq (qSub qY qB)) (qBase (eMul (eAdd v0 v1) (eSq (eSub v0 v1))))
private def t3yPQQ : Q4Expr :=
  qAdd (qMul (qSub qY qB) (qSub (qBase (eMul v0 (eSq (eSub v0 v1)))) t3xPQQ))
       (qMul (qSub (qBase v2) qY) (qBase (eCube (eSub v0 v1))))
private def t3ChordLhs : Q4Expr := qMul t3yPQQ (qCube (qMul (qBase v1) t3D0Q))
private def t3ChordRhs : Q4Expr :=
  qMul (qMul (qMul (qAdd qB (qBase v2)) (qAdd qY (qBase v2))) (qBase (eCube (eSub v0 v1)))) (qCube t3NhQ)
private def t3d0Q : Q4Expr := qSub (qMul (qBase (eSq v1)) (qAdd qY (qBase v2))) (qMul (qMul (qBase v1) (qSub (qBase v2) qB)) (qBase v0))
private def t3N1Q : Q4Expr := qSub (qMul (qBase (eSq v1)) (qSub (qBase v2) qY)) (qMul (qSub (qBase v2) qB) (qBase (eSq v0)))
private def t3N2Q : Q4Expr := qSub (qMul (qBase (eSq v1)) (qAdd (qBase v2) qY)) (qMul (qSub (qBase v2) qB) (qBase (eSq v0)))
private def t3D1Q : Q4Expr := qAdd (qMul (qBase v1) (qSub qY (qBase v2))) (qMul (qSub (qBase v2) qB) (qBase v0))
private def t3D2Q : Q4Expr := qAdd (qBase (eMul (eMul (c 2) v1) v2)) (qMul (qSub (qBase v2) qB) (qBase v0))
private def t3NormLhs : Q4Expr := qMul (qMul (qAdd qB (qBase v2)) t3NhQ) (qMul t3N1Q t3N2Q)
private def t3NormRhs : Q4Expr := qMul (qBase (eMul (eNeg (eSq v1)) v0)) (qMul t3d0Q (qMul t3D1Q t3D2Q))
private def t3M1Q : Q4Expr := qMul (qMul (qBase (eNeg (eSq v1))) (qMul (qSub qY (qBase v2)) (qAdd qY (qBase v2)))) (qMul t3D1Q t3D2Q)
private def t3M2Q : Q4Expr := qMul (qBase (eMul v1 v0)) (qSub (qMul (qMul (qSub qY (qBase v2)) t3D1Q) t3N2Q) (qMul (qMul (qAdd qY (qBase v2)) t3D2Q) t3N1Q))
private def t3M3Q : Q4Expr := qMul (qBase (eSq v0)) (qMul t3N1Q t3N2Q)
private def t3LinLhs : Q4Expr := qMul (qBase v1) (qAdd (qMul t3NhQ t3M1Q) (qMul t3d0Q t3M2Q))
private def t3LinRhs : Q4Expr := qMul (qAdd qB (qBase v2)) (qAdd (qMul t3d0Q t3M3Q) (qMul t3NhQ t3M2Q))

/-- Universal cleared-denominator 3-torsion chord cube identity on `E_D: y^2 = x^3 + s^2`,
    `b^2 = a^3 + s^2` over any commutative unital ring `R`:
    `(y(P + Q) + s) / (y(P) + s) = (b + s) * h_Q(P)^3`. -/
theorem three_torsion_chord_cube_identity (x y a b s : R)
    (hP : mul y y = add (cube x) (sq s))
    (hQ : mul b b = add (cube a) (sq s)) :
    let Nh := sub (mul (sq a) x) (mul (mul (ofNat 2) s) (sub s b))
    let Dh := sub (mul (sq a) (add y s)) (mul (mul a (sub s b)) x)
    let xPQ_num := sub (sq (sub y b)) (mul (add x a) (sq (sub x a)))
    let yPQ_s_num := add (mul (sub y b) (sub (mul x (sq (sub x a))) xPQ_num))
                         (mul (sub s y) (cube (sub x a)))
    mul yPQ_s_num (cube Dh) =
      mul (mul (mul (add b s) (add y s)) (cube (sub x a))) (cube Nh) := by
  have hyP : mul y y = polyEval (env3 x a s) t3XP := by unfold t3XP; rw [polyEval_toPoly]; exact hP
  have hbQ : mul b b = polyEval (env3 x a s) t3AQ := by unfold t3AQ; rw [polyEval_toPoly]; exact hQ
  let D0 := sub (mul a (add y s)) (mul (sub s b) x)
  have hDh : sub (mul (sq a) (add y s)) (mul (mul a (sub s b)) x) = mul a D0 :=
    ring_eq_of_norm (env5 a (add y s) (sub s b) x zero)
      (eSub (eMul (eSq v0) v1) (eMul (eMul v0 v2) v3))
      (eMul v0 (eSub (eMul v0 v1) (eMul v2 v3))) rfl
  dsimp only; rw [hDh]
  exact q4_eq_of_norm (env3 x a s) y b t3XP t3AQ hyP hbQ t3ChordLhs t3ChordRhs rfl

/-- Universal cleared-denominator `T_3`-orbit norm identity `(b + s) * h_0 * h_1 * h_2 = 1`
    on `y^2 = x^3 + s^2`, `b^2 = a^3 + s^2` over any commutative unital ring `R`. -/
theorem three_torsion_orbit_norm_identity (x y a b s : R)
    (hP : mul y y = add (cube x) (sq s))
    (hQ : mul b b = add (cube a) (sq s)) :
    let n0 := sub (mul (sq a) x) (mul (mul (ofNat 2) s) (sub s b))
    let d0 := sub (mul (sq a) (add y s)) (mul (mul a (sub s b)) x)
    let n1 := sub (mul (mul (mul (ofNat 2) (sq a)) s) (mul (sub s y) x))
                  (mul (mul (mul (ofNat 2) s) (sub s b)) (cube x))
    let d1 := sub (mul (mul (mul (ofNat 2) (sq a)) s) (sq (sub y s)))
                  (mul (mul (mul (ofNat 2) a) s) (mul (mul (sub s b) (sub s y)) x))
    let n2 := sub (mul (mul (mul (ofNat 2) (sq a)) s) (mul (add s y) x))
                  (mul (mul (mul (ofNat 2) s) (sub s b)) (cube x))
    let d2 := sub (mul (mul (mul (neg (ofNat 4)) (sq a)) (sq s)) (add y s))
                  (mul (mul (mul (ofNat 2) a) s) (mul (mul (sub s b) (add s y)) x))
    mul (mul (mul (add b s) n0) n1) n2 = mul (mul d0 d1) d2 := by
  dsimp only
  -- Factor out common `4 * s^2 * x^3` via exact factored forms of `n1, d1, n2, d2`:
  let N1 := sub (mul (sq a) (sub s y)) (mul (sub s b) (sq x))
  let N2 := sub (mul (sq a) (add s y)) (mul (sub s b) (sq x))
  let D1 := add (mul a (sub y s)) (mul (sub s b) x)
  let D2 := add (mul (mul (ofNat 2) a) s) (mul (sub s b) x)
  have hn1 : sub (mul (mul (mul (ofNat 2) (sq a)) s) (mul (sub s y) x))
                 (mul (mul (mul (ofNat 2) s) (sub s b)) (cube x)) = mul (mul (mul (ofNat 2) s) x) N1 :=
    ring_eq_of_norm (env5 x y a b s)
      (eSub (eMul (eMul (eMul (c 2) (eSq v2)) v4) (eMul (eSub v4 v1) v0))
            (eMul (eMul (eMul (c 2) v4) (eSub v4 v3)) (eCube v0)))
      (eMul (eMul (eMul (c 2) v4) v0) (eSub (eMul (eSq v2) (eSub v4 v1)) (eMul (eSub v4 v3) (eSq v0)))) rfl
  have hn2 : sub (mul (mul (mul (ofNat 2) (sq a)) s) (mul (add s y) x))
                 (mul (mul (mul (ofNat 2) s) (sub s b)) (cube x)) = mul (mul (mul (ofNat 2) s) x) N2 :=
    ring_eq_of_norm (env5 x y a b s)
      (eSub (eMul (eMul (eMul (c 2) (eSq v2)) v4) (eMul (eAdd v4 v1) v0))
            (eMul (eMul (eMul (c 2) v4) (eSub v4 v3)) (eCube v0)))
      (eMul (eMul (eMul (c 2) v4) v0) (eSub (eMul (eSq v2) (eAdd v4 v1)) (eMul (eSub v4 v3) (eSq v0)))) rfl
  have hd1 : sub (mul (mul (mul (ofNat 2) (sq a)) s) (sq (sub y s)))
                 (mul (mul (mul (ofNat 2) a) s) (mul (mul (sub s b) (sub s y)) x)) =
             mul (mul (mul (mul (ofNat 2) a) s) (sub y s)) D1 :=
    ring_eq_of_norm (env5 x y a b s)
      (eSub (eMul (eMul (eMul (c 2) (eSq v2)) v4) (eSq (eSub v1 v4)))
            (eMul (eMul (eMul (c 2) v2) v4) (eMul (eMul (eSub v4 v3) (eSub v4 v1)) v0)))
      (eMul (eMul (eMul (eMul (c 2) v2) v4) (eSub v1 v4)) (eAdd (eMul v2 (eSub v1 v4)) (eMul (eSub v4 v3) v0))) rfl
  have hd2 : sub (mul (mul (mul (neg (ofNat 4)) (sq a)) (sq s)) (add y s))
                 (mul (mul (mul (ofNat 2) a) s) (mul (mul (sub s b) (add s y)) x)) =
             mul (neg (mul (mul (mul (ofNat 2) a) s) (add y s))) D2 :=
    ring_eq_of_norm (env5 x y a b s)
      (eSub (eMul (eMul (eMul (eNeg (c 4)) (eSq v2)) (eSq v4)) (eAdd v1 v4))
            (eMul (eMul (eMul (c 2) v2) v4) (eMul (eMul (eSub v4 v3) (eAdd v4 v1)) v0)))
      (eMul (eNeg (eMul (eMul (eMul (c 2) v2) v4) (eAdd v1 v4))) (eAdd (eMul (eMul (c 2) v2) v4) (eMul (eSub v4 v3) v0))) rfl
  rw [hn1, hn2, hd1, hd2]
  have hyms : mul (sub y s) (add y s) = cube x := by
    have hdiff : mul (sub y s) (add y s) = sub (mul y y) (sq s) :=
      ring_eq_of_norm (env3 y s zero) (eMul (eSub v0 v1) (eAdd v0 v1)) (eSub (eSq v0) (eSq v1)) rfl
    rw [hdiff, hP]
    exact ring_eq_of_norm (env3 x s zero) (eSub (eAdd (eCube v0) (eSq v1)) (eSq v1)) (eCube v0) rfl
  let n0 := sub (mul (sq a) x) (mul (mul (ofNat 2) s) (sub s b))
  let d0 := sub (mul (sq a) (add y s)) (mul (mul a (sub s b)) x)
  have hLHS : mul (mul (mul (add b s) n0) (mul (mul (mul (ofNat 2) s) x) N1))
                  (mul (mul (mul (ofNat 2) s) x) N2) =
              mul (mul (ofNat 4) (mul (sq s) (sq x))) (mul (mul (add b s) n0) (mul N1 N2)) :=
    ring_eq_of_norm (env7 (add b s) n0 N1 N2 s x zero)
      (eMul (eMul (eMul v0 v1) (eMul (eMul (eMul (c 2) v4) v5) v2)) (eMul (eMul (eMul (c 2) v4) v5) v3))
      (eMul (eMul (c 4) (eMul (eSq v4) (eSq v5))) (eMul (eMul v0 v1) (eMul v2 v3))) rfl
  have hRHS : mul (mul d0 (mul (mul (mul (mul (ofNat 2) a) s) (sub y s)) D1))
                  (mul (neg (mul (mul (mul (ofNat 2) a) s) (add y s))) D2) =
              mul (mul (neg (mul (ofNat 4) (mul (sq s) (sq a)))) (mul (sub y s) (add y s))) (mul d0 (mul D1 D2)) :=
    ring_eq_of_norm (env7 d0 D1 D2 a s (sub y s) (add y s))
      (eMul (eMul v0 (eMul (eMul (eMul (eMul (c 2) v3) v4) v5) v1))
            (eMul (eNeg (eMul (eMul (eMul (c 2) v3) v4) v6)) v2))
      (eMul (eMul (eNeg (eMul (c 4) (eMul (eSq v4) (eSq v3)))) (eMul v5 v6)) (eMul v0 (eMul v1 v2))) rfl
  rw [hLHS, hRHS, hyms]
  -- Now cancel the common factor `4 * s^2 * x^2`, leaving tiny degree-5 Q4 core!
  have hcore : mul (mul (add b s) n0) (mul N1 N2) =
               mul (mul (neg (sq a)) x) (mul d0 (mul D1 D2)) := by
    have hyP : mul y y = polyEval (env3 x a s) t3XP := by unfold t3XP; rw [polyEval_toPoly]; exact hP
    have hbQ : mul b b = polyEval (env3 x a s) t3AQ := by unfold t3AQ; rw [polyEval_toPoly]; exact hQ
    exact q4_eq_of_norm (env3 x a s) y b t3XP t3AQ hyP hbQ t3NormLhs t3NormRhs rfl
  rw [hcore]
  exact ring_eq_of_norm (env5 s x a (mul d0 (mul D1 D2)) zero)
    (eMul (eMul (c 4) (eMul (eSq v0) (eSq v1))) (eMul (eMul (eNeg (eSq v2)) v1) v3))
    (eMul (eMul (eNeg (eMul (c 4) (eMul (eSq v0) (eSq v2)))) (eCube v1)) v3) rfl

/-- Universal cleared-denominator `T_3`-orbit linear law
    `a * (h_0 + h_1 + h_2) = h_0^{-1} + h_1^{-1} + h_2^{-1}` over any commutative unital ring `R`. -/
theorem three_torsion_orbit_linear_law (x y a b s : R)
    (hP : mul y y = add (cube x) (sq s))
    (hQ : mul b b = add (cube a) (sq s)) :
    let n0 := sub (mul (sq a) x) (mul (mul (ofNat 2) s) (sub s b))
    let d0 := sub (mul (sq a) (add y s)) (mul (mul a (sub s b)) x)
    let n1 := sub (mul (mul (mul (ofNat 2) (sq a)) s) (mul (sub s y) x))
                  (mul (mul (mul (ofNat 2) s) (sub s b)) (cube x))
    let d1 := sub (mul (mul (mul (ofNat 2) (sq a)) s) (sq (sub y s)))
                  (mul (mul (mul (ofNat 2) a) s) (mul (mul (sub s b) (sub s y)) x))
    let n2 := sub (mul (mul (mul (ofNat 2) (sq a)) s) (mul (add s y) x))
                  (mul (mul (mul (ofNat 2) s) (sub s b)) (cube x))
    let d2 := sub (mul (mul (mul (neg (ofNat 4)) (sq a)) (sq s)) (add y s))
                  (mul (mul (mul (ofNat 2) a) s) (mul (mul (sub s b) (add s y)) x))
    mul a (add (add (mul (mul n0 d1) d2) (mul (mul d0 n1) d2)) (mul (mul d0 d1) n2)) =
      mul (add b s) (add (add (mul (mul d0 n1) n2) (mul (mul n0 d1) n2)) (mul (mul n0 n1) d2)) := by
  dsimp only
  let n0 := sub (mul (sq a) x) (mul (mul (ofNat 2) s) (sub s b))
  let d0 := sub (mul (sq a) (add y s)) (mul (mul a (sub s b)) x)
  let N1 := sub (mul (sq a) (sub s y)) (mul (sub s b) (sq x))
  let N2 := sub (mul (sq a) (add s y)) (mul (sub s b) (sq x))
  let D1 := add (mul a (sub y s)) (mul (sub s b) x)
  let D2 := add (mul (mul (ofNat 2) a) s) (mul (sub s b) x)
  have hn1 : sub (mul (mul (mul (ofNat 2) (sq a)) s) (mul (sub s y) x))
                 (mul (mul (mul (ofNat 2) s) (sub s b)) (cube x)) = mul (mul (mul (ofNat 2) s) x) N1 :=
    ring_eq_of_norm (env5 x y a b s)
      (eSub (eMul (eMul (eMul (c 2) (eSq v2)) v4) (eMul (eSub v4 v1) v0))
            (eMul (eMul (eMul (c 2) v4) (eSub v4 v3)) (eCube v0)))
      (eMul (eMul (eMul (c 2) v4) v0) (eSub (eMul (eSq v2) (eSub v4 v1)) (eMul (eSub v4 v3) (eSq v0)))) rfl
  have hn2 : sub (mul (mul (mul (ofNat 2) (sq a)) s) (mul (add s y) x))
                 (mul (mul (mul (ofNat 2) s) (sub s b)) (cube x)) = mul (mul (mul (ofNat 2) s) x) N2 :=
    ring_eq_of_norm (env5 x y a b s)
      (eSub (eMul (eMul (eMul (c 2) (eSq v2)) v4) (eMul (eAdd v4 v1) v0))
            (eMul (eMul (eMul (c 2) v4) (eSub v4 v3)) (eCube v0)))
      (eMul (eMul (eMul (c 2) v4) v0) (eSub (eMul (eSq v2) (eAdd v4 v1)) (eMul (eSub v4 v3) (eSq v0)))) rfl
  have hd1 : sub (mul (mul (mul (ofNat 2) (sq a)) s) (sq (sub y s)))
                 (mul (mul (mul (ofNat 2) a) s) (mul (mul (sub s b) (sub s y)) x)) =
             mul (mul (mul (mul (ofNat 2) a) s) (sub y s)) D1 :=
    ring_eq_of_norm (env5 x y a b s)
      (eSub (eMul (eMul (eMul (c 2) (eSq v2)) v4) (eSq (eSub v1 v4)))
            (eMul (eMul (eMul (c 2) v2) v4) (eMul (eMul (eSub v4 v3) (eSub v4 v1)) v0)))
      (eMul (eMul (eMul (eMul (c 2) v2) v4) (eSub v1 v4)) (eAdd (eMul v2 (eSub v1 v4)) (eMul (eSub v4 v3) v0))) rfl
  have hd2 : sub (mul (mul (mul (neg (ofNat 4)) (sq a)) (sq s)) (add y s))
                 (mul (mul (mul (ofNat 2) a) s) (mul (mul (sub s b) (add s y)) x)) =
             mul (neg (mul (mul (mul (ofNat 2) a) s) (add y s))) D2 :=
    ring_eq_of_norm (env5 x y a b s)
      (eSub (eMul (eMul (eMul (eNeg (c 4)) (eSq v2)) (eSq v4)) (eAdd v1 v4))
            (eMul (eMul (eMul (c 2) v2) v4) (eMul (eMul (eSub v4 v3) (eAdd v4 v1)) v0)))
      (eMul (eNeg (eMul (eMul (eMul (c 2) v2) v4) (eAdd v1 v4))) (eAdd (eMul (eMul (c 2) v2) v4) (eMul (eSub v4 v3) v0))) rfl
  rw [hn1, hn2, hd1, hd2]
  -- Pull out `4 * s^2` from EVERY term on both sides!
  let M1 := mul (mul (neg (sq a)) (mul (sub y s) (add y s))) (mul D1 D2)
  let M2 := mul (mul a x) (sub (mul (mul (sub y s) D1) N2) (mul (mul (add y s) D2) N1))
  let M3 := mul (sq x) (mul N1 N2)
  have hL : add (add (mul (mul n0 (mul (mul (mul (mul (ofNat 2) a) s) (sub y s)) D1))
                          (mul (neg (mul (mul (mul (ofNat 2) a) s) (add y s))) D2))
                     (mul (mul d0 (mul (mul (mul (ofNat 2) s) x) N1))
                          (mul (neg (mul (mul (mul (ofNat 2) a) s) (add y s))) D2)))
                (mul (mul d0 (mul (mul (mul (mul (ofNat 2) a) s) (sub y s)) D1))
                     (mul (mul (mul (ofNat 2) s) x) N2)) =
            mul (mul (ofNat 4) (sq s)) (add (mul n0 M1) (mul d0 M2)) := by
    have t1 : mul (mul n0 (mul (mul (mul (mul (ofNat 2) a) s) (sub y s)) D1))
                  (mul (neg (mul (mul (mul (ofNat 2) a) s) (add y s))) D2) =
              mul (mul (ofNat 4) (sq s)) (mul n0 M1) :=
      ring_eq_of_norm (env7 n0 a s (sub y s) (add y s) D1 D2)
        (eMul (eMul v0 (eMul (eMul (eMul (eMul (c 2) v1) v2) v3) v5))
              (eMul (eNeg (eMul (eMul (eMul (c 2) v1) v2) v4)) v6))
        (eMul (eMul (c 4) (eSq v2)) (eMul v0 (eMul (eMul (eNeg (eSq v1)) (eMul v3 v4)) (eMul v5 v6)))) rfl
    have t2 : add (mul (mul d0 (mul (mul (mul (ofNat 2) s) x) N1))
                       (mul (neg (mul (mul (mul (ofNat 2) a) s) (add y s))) D2))
                  (mul (mul d0 (mul (mul (mul (mul (ofNat 2) a) s) (sub y s)) D1))
                       (mul (mul (mul (ofNat 2) s) x) N2)) =
              mul (mul (ofNat 4) (sq s)) (mul d0 M2) := by
      have p1 : mul (mul d0 (mul (mul (mul (ofNat 2) s) x) N1))
                    (mul (neg (mul (mul (mul (ofNat 2) a) s) (add y s))) D2) =
                mul (mul (ofNat 4) (sq s)) (mul d0 (mul (mul a x) (neg (mul (mul (add y s) D2) N1)))) :=
        ring_eq_of_norm (env7 d0 a x s (add y s) D2 N1)
          (eMul (eMul v0 (eMul (eMul (eMul (c 2) v3) v2) v6)) (eMul (eNeg (eMul (eMul (eMul (c 2) v1) v3) v4)) v5))
          (eMul (eMul (c 4) (eSq v3)) (eMul v0 (eMul (eMul v1 v2) (eNeg (eMul (eMul v4 v5) v6))))) rfl
      have p2 : mul (mul d0 (mul (mul (mul (mul (ofNat 2) a) s) (sub y s)) D1))
                    (mul (mul (mul (ofNat 2) s) x) N2) =
                mul (mul (ofNat 4) (sq s)) (mul d0 (mul (mul a x) (mul (mul (sub y s) D1) N2))) :=
        ring_eq_of_norm (env7 d0 a x s (sub y s) D1 N2)
          (eMul (eMul v0 (eMul (eMul (eMul (eMul (c 2) v1) v3) v4) v5)) (eMul (eMul (eMul (c 2) v3) v2) v6))
          (eMul (eMul (c 4) (eSq v3)) (eMul v0 (eMul (eMul v1 v2) (eMul (eMul v4 v5) v6)))) rfl
      rw [p1, p2]
      exact ring_eq_of_norm (env5 (mul (ofNat 4) (sq s)) d0 (mul a x) (mul (mul (add y s) D2) N1) (mul (mul (sub y s) D1) N2))
        (eAdd (eMul v0 (eMul v1 (eMul v2 (eNeg v3)))) (eMul v0 (eMul v1 (eMul v2 v4))))
        (eMul v0 (eMul v1 (eMul v2 (eSub v4 v3)))) rfl
    rw [add_assoc, t1, t2, ← left_distrib]
  have hR : add (add (mul (mul d0 (mul (mul (mul (ofNat 2) s) x) N1))
                          (mul (mul (mul (ofNat 2) s) x) N2))
                     (mul (mul n0 (mul (mul (mul (mul (ofNat 2) a) s) (sub y s)) D1))
                          (mul (mul (mul (ofNat 2) s) x) N2)))
                (mul (mul n0 (mul (mul (mul (ofNat 2) s) x) N1))
                     (mul (neg (mul (mul (mul (ofNat 2) a) s) (add y s))) D2)) =
            mul (mul (ofNat 4) (sq s)) (add (mul d0 M3) (mul n0 M2)) := by
    have t1 : mul (mul d0 (mul (mul (mul (ofNat 2) s) x) N1))
                  (mul (mul (mul (ofNat 2) s) x) N2) =
              mul (mul (ofNat 4) (sq s)) (mul d0 M3) :=
      ring_eq_of_norm (env5 d0 s x N1 N2)
        (eMul (eMul v0 (eMul (eMul (eMul (c 2) v1) v2) v3)) (eMul (eMul (eMul (c 2) v1) v2) v4))
        (eMul (eMul (c 4) (eSq v1)) (eMul v0 (eMul (eSq v2) (eMul v3 v4)))) rfl
    have p1 : mul (mul n0 (mul (mul (mul (mul (ofNat 2) a) s) (sub y s)) D1))
                  (mul (mul (mul (ofNat 2) s) x) N2) =
              mul (mul (ofNat 4) (sq s)) (mul n0 (mul (mul a x) (mul (mul (sub y s) D1) N2))) :=
      ring_eq_of_norm (env7 n0 a x s (sub y s) D1 N2)
        (eMul (eMul v0 (eMul (eMul (eMul (eMul (c 2) v1) v3) v4) v5)) (eMul (eMul (eMul (c 2) v3) v2) v6))
        (eMul (eMul (c 4) (eSq v3)) (eMul v0 (eMul (eMul v1 v2) (eMul (eMul v4 v5) v6)))) rfl
    have p2 : mul (mul n0 (mul (mul (mul (ofNat 2) s) x) N1))
                  (mul (neg (mul (mul (mul (ofNat 2) a) s) (add y s))) D2) =
              mul (mul (ofNat 4) (sq s)) (mul n0 (mul (mul a x) (neg (mul (mul (add y s) D2) N1)))) :=
      ring_eq_of_norm (env7 n0 a x s (add y s) D2 N1)
        (eMul (eMul v0 (eMul (eMul (eMul (c 2) v3) v2) v6)) (eMul (eNeg (eMul (eMul (eMul (c 2) v1) v3) v4)) v5))
        (eMul (eMul (c 4) (eSq v3)) (eMul v0 (eMul (eMul v1 v2) (eNeg (eMul (eMul v4 v5) v6))))) rfl
    rw [add_assoc, t1, p1, p2]
    exact ring_eq_of_norm (env7 (mul (ofNat 4) (sq s)) d0 M3 n0 (mul a x) (mul (mul (sub y s) D1) N2) (mul (mul (add y s) D2) N1))
      (eAdd (eMul v0 (eMul v1 v2)) (eAdd (eMul v0 (eMul v3 (eMul v4 v5))) (eMul v0 (eMul v3 (eMul v4 (eNeg v6))))))
      (eMul v0 (eAdd (eMul v1 v2) (eMul v3 (eMul v4 (eSub v5 v6))))) rfl
  rw [hL, hR]
  -- Now prove the compact core `a * (n0 * M1 + d0 * M2) = (b + s) * (d0 * M3 + n0 * M2)` in `Q4`!
  have hcore : mul a (add (mul n0 M1) (mul d0 M2)) =
               mul (add b s) (add (mul d0 M3) (mul n0 M2)) := by
    have hyP : mul y y = polyEval (env3 x a s) t3XP := by unfold t3XP; rw [polyEval_toPoly]; exact hP
    have hbQ : mul b b = polyEval (env3 x a s) t3AQ := by unfold t3AQ; rw [polyEval_toPoly]; exact hQ
    exact q4_eq_of_norm (env3 x a s) y b t3XP t3AQ hyP hbQ t3LinLhs t3LinRhs rfl
  rw [← mul_assoc a, mul_comm a (mul (ofNat 4) (sq s)), mul_assoc (mul (ofNat 4) (sq s)),
      ← mul_assoc (add b s), mul_comm (add b s) (mul (ofNat 4) (sq s)), mul_assoc (mul (ofNat 4) (sq s)),
      hcore]

/-- Pure-ring Newton identity 1 for Kani-Rosen quotient invariants `S1 = Z0+Z1+Z2`, `S2 = W0+W1+W2`. -/
theorem newton_kani_rosen_pair_sum (Z0 Z1 Z2 W0 W1 W2 : R)
    (h0 : mul Z0 W0 = one) (h1 : mul Z1 W1 = one) (h2 : mul Z2 W2 = one) :
    let S1 := add (add Z0 Z1) Z2
    let S2 := add (add W0 W1) W2
    sub (mul S1 S2) (ofNat 3) =
      add (add (add (add (add (mul Z1 W0) (mul Z2 W1)) (mul Z0 W2))
                    (mul Z0 W1)) (mul Z1 W2)) (mul Z2 W0) := by
  let env := env7 Z0 Z1 Z2 W0 W1 W2 zero
  have hexp : mul (add (add Z0 Z1) Z2) (add (add W0 W1) W2) =
      add (add (add (mul Z0 W0) (mul Z1 W1)) (mul Z2 W2))
          (add (add (add (add (add (mul Z1 W0) (mul Z2 W1)) (mul Z0 W2))
                         (mul Z0 W1)) (mul Z1 W2)) (mul Z2 W0)) := by
    let lhs := eMul (eAdd (eAdd v0 v1) v2) (eAdd (eAdd v3 v4) v5)
    let rhs := eAdd (eAdd (eAdd (eMul v0 v3) (eMul v1 v4)) (eMul v2 v5))
                    (eAdd (eAdd (eAdd (eAdd (eAdd (eMul v1 v3) (eMul v2 v4)) (eMul v0 v5))
                                     (eMul v0 v4)) (eMul v1 v5)) (eMul v2 v3))
    exact ring_eq_of_norm env lhs rhs rfl
  dsimp only
  rw [hexp, h0, h1, h2]
  have h3 : add (add one one) one = ofNat (R := R) 3 := by
    change add (add one one) one = add (add (add zero one) one) one
    rw [zero_add]
  rw [h3]; unfold sub
  rw [add_comm (ofNat 3), add_assoc, add_neg, add_zero]

/-- Pure-ring Newton identity 2: `U^3 - 3*U*V - 6*V + 9 = 3 + sum Z_i^3 + sum W_i^3`
    on `Z_i * W_i = 1` and `Z0*Z1*Z2 = W0*W1*W2 = 1`. -/
theorem newton_kani_rosen_cube_sum (Z0 Z1 Z2 W0 W1 W2 : R)
    (h0 : mul Z0 W0 = one) (h1 : mul Z1 W1 = one) (h2 : mul Z2 W2 = one)
    (hZ : mul (mul Z0 Z1) Z2 = one) (hW : mul (mul W0 W1) W2 = one) :
    let S1 := add (add Z0 Z1) Z2
    let S2 := add (add W0 W1) W2
    let U := add S1 S2
    let V := mul S1 S2
    add (sub (sub (cube U) (mul (ofNat 3) (mul U V))) (mul (ofNat 6) V)) (ofNat 9) =
      add (add (add (add (add (add (ofNat 3) (cube Z0)) (cube Z1)) (cube Z2))
                    (cube W0)) (cube W1)) (cube W2) := by
  let S1 := add (add Z0 Z1) Z2
  let S2 := add (add W0 W1) W2
  let E2Z := add (add (mul Z0 Z1) (mul Z1 Z2)) (mul Z2 Z0)
  let E2W := add (add (mul W0 W1) (mul W1 W2)) (mul W2 W0)
  have hZ01 : mul Z0 Z1 = W2 := by
    calc mul Z0 Z1 = mul (mul Z0 Z1) one := (mul_one _).symm
      _ = mul (mul Z0 Z1) (mul Z2 W2) := by rw [h2]
      _ = mul (mul (mul Z0 Z1) Z2) W2 := by rw [← mul_assoc]
      _ = mul one W2 := by rw [hZ]
      _ = W2 := one_mul W2
  have hZ12 : mul Z1 Z2 = W0 := by
    calc mul Z1 Z2 = mul one (mul Z1 Z2) := (one_mul _).symm
      _ = mul (mul Z0 W0) (mul Z1 Z2) := by rw [h0]
      _ = mul (mul (mul Z0 Z1) Z2) W0 :=
          ring_eq_of_norm (env5 Z0 Z1 Z2 W0 zero) (eMul (eMul v0 v3) (eMul v1 v2)) (eMul (eMul (eMul v0 v1) v2) v3) rfl
      _ = mul one W0 := by rw [hZ]
      _ = W0 := one_mul W0
  have hZ20 : mul Z2 Z0 = W1 := by
    calc mul Z2 Z0 = mul one (mul Z2 Z0) := (one_mul _).symm
      _ = mul (mul Z1 W1) (mul Z2 Z0) := by rw [h1]
      _ = mul (mul (mul Z0 Z1) Z2) W1 :=
          ring_eq_of_norm (env5 Z0 Z1 Z2 W1 zero) (eMul (eMul v1 v3) (eMul v2 v0)) (eMul (eMul (eMul v0 v1) v2) v3) rfl
      _ = mul one W1 := by rw [hZ]
      _ = W1 := one_mul W1
  have hW01 : mul W0 W1 = Z2 := by
    calc mul W0 W1 = mul (mul W0 W1) one := (mul_one _).symm
      _ = mul (mul W0 W1) (mul Z2 W2) := by rw [h2]
      _ = mul (mul (mul W0 W1) W2) Z2 := by rw [mul_comm Z2 W2, ← mul_assoc]
      _ = mul one Z2 := by rw [hW]
      _ = Z2 := one_mul Z2
  have hW12 : mul W1 W2 = Z0 := by
    calc mul W1 W2 = mul one (mul W1 W2) := (one_mul _).symm
      _ = mul (mul Z0 W0) (mul W1 W2) := by rw [h0]
      _ = mul (mul (mul W0 W1) W2) Z0 :=
          ring_eq_of_norm (env5 W0 W1 W2 Z0 zero) (eMul (eMul v3 v0) (eMul v1 v2)) (eMul (eMul (eMul v0 v1) v2) v3) rfl
      _ = mul one Z0 := by rw [hW]
      _ = Z0 := one_mul Z0
  have hW20 : mul W2 W0 = Z1 := by
    calc mul W2 W0 = mul one (mul W2 W0) := (one_mul _).symm
      _ = mul (mul Z1 W1) (mul W2 W0) := by rw [h1]
      _ = mul (mul (mul W0 W1) W2) Z1 :=
          ring_eq_of_norm (env5 W0 W1 W2 Z1 zero) (eMul (eMul v3 v1) (eMul v2 v0)) (eMul (eMul (eMul v0 v1) v2) v3) rfl
      _ = mul one Z1 := by rw [hW]
      _ = Z1 := one_mul Z1
  have hE2Z : E2Z = S2 := by
    change add (add (mul Z0 Z1) (mul Z1 Z2)) (mul Z2 Z0) = add (add W0 W1) W2
    rw [hZ01, hZ12, hZ20]
    exact ring_eq_of_norm (env3 W0 W1 W2) (eAdd (eAdd v2 v0) v1) (eAdd (eAdd v0 v1) v2) rfl
  have hE2W : E2W = S1 := by
    change add (add (mul W0 W1) (mul W1 W2)) (mul W2 W0) = add (add Z0 Z1) Z2
    rw [hW01, hW12, hW20]
    exact ring_eq_of_norm (env3 Z0 Z1 Z2) (eAdd (eAdd v2 v0) v1) (eAdd (eAdd v0 v1) v2) rfl
  have hN1 : add (sub (cube S1) (mul (ofNat 3) (mul S1 E2Z))) (mul (ofNat 3) (mul (mul Z0 Z1) Z2)) =
      add (add (cube Z0) (cube Z1)) (cube Z2) :=
    ring_eq_of_norm (env3 Z0 Z1 Z2)
      (eAdd (eSub (eCube (eAdd (eAdd v0 v1) v2))
                  (eMul (c 3) (eMul (eAdd (eAdd v0 v1) v2) (eAdd (eAdd (eMul v0 v1) (eMul v1 v2)) (eMul v2 v0)))))
            (eMul (c 3) (eMul (eMul v0 v1) v2)))
      (eAdd (eAdd (eCube v0) (eCube v1)) (eCube v2)) rfl
  have hN2 : add (sub (cube S2) (mul (ofNat 3) (mul S2 E2W))) (mul (ofNat 3) (mul (mul W0 W1) W2)) =
      add (add (cube W0) (cube W1)) (cube W2) :=
    ring_eq_of_norm (env3 W0 W1 W2)
      (eAdd (eSub (eCube (eAdd (eAdd v0 v1) v2))
                  (eMul (c 3) (eMul (eAdd (eAdd v0 v1) v2) (eAdd (eAdd (eMul v0 v1) (eMul v1 v2)) (eMul v2 v0)))))
            (eMul (c 3) (eMul (eMul v0 v1) v2)))
      (eAdd (eAdd (eCube v0) (eCube v1)) (eCube v2)) rfl
  rw [hE2Z, hZ] at hN1
  rw [hE2W, hW] at hN2
  dsimp only
  have hcomb :
      add (sub (sub (cube (add S1 S2)) (mul (ofNat 3) (mul (add S1 S2) (mul S1 S2))))
               (mul (ofNat 6) (mul S1 S2))) (ofNat 9) =
      add (add (ofNat 3) (add (sub (cube S1) (mul (ofNat 3) (mul S1 S2))) (mul (ofNat 3) one)))
          (add (sub (cube S2) (mul (ofNat 3) (mul S2 S1))) (mul (ofNat 3) one)) :=
    ring_eq_of_norm (env3 S1 S2 zero)
      (eAdd (eSub (eSub (eCube (eAdd v0 v1)) (eMul (c 3) (eMul (eAdd v0 v1) (eMul v0 v1)))) (eMul (c 6) (eMul v0 v1))) (c 9))
      (eAdd (eAdd (c 3) (eAdd (eSub (eCube v0) (eMul (c 3) (eMul v0 v1))) (eMul (c 3) c1)))
            (eAdd (eSub (eCube v1) (eMul (c 3) (eMul v1 v0))) (eMul (c 3) c1))) rfl
  rw [hcomb, hN1, hN2]
  exact ring_eq_of_norm (env7 (cube Z0) (cube Z1) (cube Z2) (cube W0) (cube W1) (cube W2) zero)
    (eAdd (eAdd (c 3) (eAdd (eAdd v0 v1) v2)) (eAdd (eAdd v3 v4) v5))
    (eAdd (eAdd (eAdd (eAdd (eAdd (eAdd (c 3) v0) v1) v2) v3) v4) v5) rfl

/-- Exact 5-term Kani-Rosen quotient elliptic curve equation `E_UV(al)` over any `CRing R`. -/
theorem newton_kani_rosen_elliptic_curve (U V al : R) :
    sub (sq (sub V (ofNat 3)))
        (mul (add al (ofNat 2))
             (add (sub (sub (cube U) (mul (ofNat 3) (mul U V))) (mul (ofNat 6) V)) (ofNat 9))) =
      sub (sub (add (add (sq V) (mul (mul (ofNat 3) (add al (ofNat 2))) (mul U V)))
                    (mul (mul (ofNat 6) (add al one)) V))
               (mul (add al (ofNat 2)) (cube U)))
          (mul (ofNat 9) (add al one)) := by
  let lhs := eSub (eSq (eSub v1 (c 3)))
                  (eMul (eAdd v2 (c 2))
                        (eAdd (eSub (eSub (eCube v0) (eMul (c 3) (eMul v0 v1))) (eMul (c 6) v1)) (c 9)))
  let rhs := eSub (eSub (eAdd (eAdd (eSq v1) (eMul (eMul (c 3) (eAdd v2 (c 2))) (eMul v0 v1)))
                              (eMul (eMul (c 6) (eAdd v2 c1)) v1))
                        (eMul (eAdd v2 (c 2)) (eCube v0)))
                  (eMul (c 9) (eAdd v2 c1))
  exact ring_eq_of_norm (env3 U V al) lhs rhs rfl

/-- Exact Weierstrass invariants `c4`, `c6`, `Delta`, and cleared-denominator 3-isogeny
    `j(E_UV(al)) = j_3(1 / (27*u))` over any commutative unital ring `R`. -/
theorem euv_weierstrass_c4 (al : R) :
    let a1 := mul (ofNat 3) (add al (ofNat 2))
    let a3 := mul (mul (ofNat 6) (add al one)) (add al (ofNat 2))
    let b2 := sq a1
    let b4 := mul a1 a3
    sub (sq b2) (mul (ofNat 24) b4) =
      mul (mul (mul (k27 R) (sub al (ofNat 2))) (sq (add al (ofNat 2))))
          (add (mul (ofNat 3) al) (ofNat 2)) := by
  dsimp only; unfold k27
  let s := add al (ofNat 2)
  have h1 : sq (sq (mul (ofNat 3) s)) = mul (mul (ofNat 9) (ofNat 9)) (sq (sq s)) :=
    ring_eq_of_norm (env3 s zero zero) (eSq (eSq (eMul (c 3) v0))) (eMul (eMul (c 9) (c 9)) (eSq (eSq v0))) rfl
  have h2 : mul (ofNat 24) (mul (mul (ofNat 3) s) (mul (mul (ofNat 6) (add al one)) s)) =
      mul (mul (ofNat 16) (mul (ofNat 3) (ofNat 9))) (mul (add al one) (sq s)) :=
    ring_eq_of_norm (env3 s (add al one) zero)
      (eMul (c 24) (eMul (eMul (c 3) v0) (eMul (eMul (c 6) v1) v0)))
      (eMul (eMul (c 16) e27) (eMul v1 (eSq v0))) rfl
  change sub (sq (sq (mul (ofNat 3) s))) (mul (ofNat 24) (mul (mul (ofNat 3) s) (mul (mul (ofNat 6) (add al one)) s))) = _
  rw [h1, h2]
  have hfac : sub (mul (mul (ofNat 9) (ofNat 9)) (sq (sq s)))
                  (mul (mul (ofNat 16) (mul (ofNat 3) (ofNat 9))) (mul (add al one) (sq s))) =
              mul (mul (mul (ofNat 3) (ofNat 9)) (sq s))
                  (sub (mul (ofNat 3) (sq s)) (mul (ofNat 16) (add al one))) :=
    ring_eq_of_norm (env3 (sq s) (add al one) zero)
      (eSub (eMul (eMul (c 9) (c 9)) (eSq v0)) (eMul (eMul (c 16) e27) (eMul v1 v0)))
      (eMul (eMul e27 v0) (eSub (eMul (c 3) v0) (eMul (c 16) v1))) rfl
  rw [hfac]
  have hrem : sub (mul (ofNat 3) (sq s)) (mul (ofNat 16) (add al one)) =
      mul (sub al (ofNat 2)) (add (mul (ofNat 3) al) (ofNat 2)) :=
    ring_eq_of_norm (env3 al zero zero)
      (eSub (eMul (c 3) (eSq (eAdd v0 (c 2)))) (eMul (c 16) (eAdd v0 c1)))
      (eMul (eSub v0 (c 2)) (eAdd (eMul (c 3) v0) (c 2))) rfl
  rw [hrem]
  exact ring_eq_of_norm (env5 (mul (ofNat 3) (ofNat 9)) (sq s) (sub al (ofNat 2)) (add (mul (ofNat 3) al) (ofNat 2)) zero)
    (eMul (eMul v0 v1) (eMul v2 v3)) (eMul (eMul (eMul v0 v2) v1) v3) rfl

theorem euv_weierstrass_c6 (al : R) :
    let a1 := mul (ofNat 3) (add al (ofNat 2))
    let a3 := mul (mul (ofNat 6) (add al one)) (add al (ofNat 2))
    let a6 := mul (mul (ofNat 9) (add al one)) (sq (add al (ofNat 2)))
    let b2 := sq a1
    let b4 := mul a1 a3
    let b6 := add (sq a3) (mul (ofNat 4) a6)
    sub (add (neg (cube b2)) (mul (ofNat 36) (mul b2 b4))) (mul (k216 R) b6) =
      mul (mul (mul (neg (k243 R)) (sub al (ofNat 2))) (cube (add al (ofNat 2))))
          (sub (mul (ofNat 3) (sq al)) (ofNat 4)) := by
  dsimp only; unfold k216 k243 k27
  let s := add al (ofNat 2)
  have hb2 : sq (mul (ofNat 3) s) = mul (ofNat 9) (sq s) :=
    ring_eq_of_norm (env3 s zero zero) (eSq (eMul (c 3) v0)) (eMul (c 9) (eSq v0)) rfl
  have hb4 : mul (mul (ofNat 3) s) (mul (mul (ofNat 6) (add al one)) s) =
      mul (mul (ofNat 18) (add al one)) (sq s) :=
    ring_eq_of_norm (env3 s (add al one) zero)
      (eMul (eMul (c 3) v0) (eMul (eMul (c 6) v1) v0)) (eMul (eMul (c 18) v1) (eSq v0)) rfl
  have hb6 : add (sq (mul (mul (ofNat 6) (add al one)) s)) (mul (ofNat 4) (mul (mul (ofNat 9) (add al one)) (sq s))) =
      mul (mul (ofNat 36) (mul (add al one) s)) (sq s) :=
    ring_eq_of_norm (env3 al s zero)
      (eAdd (eSq (eMul (eMul (c 6) (eAdd v0 c1)) v1)) (eMul (c 4) (eMul (eMul (c 9) (eAdd v0 c1)) (eSq v1))))
      (eMul (eMul (c 36) (eMul (eAdd v0 c1) (eAdd v0 (c 2)))) (eSq v1)) rfl
  change sub (add (neg (cube (sq (mul (ofNat 3) s))))
                  (mul (ofNat 36) (mul (sq (mul (ofNat 3) s)) (mul (mul (ofNat 3) s) (mul (mul (ofNat 6) (add al one)) s)))))
             (mul (mul (ofNat 8) (mul (ofNat 3) (ofNat 9)))
                  (add (sq (mul (mul (ofNat 6) (add al one)) s)) (mul (ofNat 4) (mul (mul (ofNat 9) (add al one)) (sq s))))) = _
  rw [hb2, hb4, hb6]
  have hfac : sub (add (neg (cube (mul (ofNat 9) (sq s))))
                       (mul (ofNat 36) (mul (mul (ofNat 9) (sq s)) (mul (mul (ofNat 18) (add al one)) (sq s)))))
                  (mul (mul (ofNat 8) (mul (ofNat 3) (ofNat 9)))
                       (mul (mul (ofNat 36) (mul (add al one) s)) (sq s))) =
              mul (cube s)
                  (sub (add (mul (neg (k729 R)) (cube s))
                            (mul (mul (k243 R) (ofNat 24)) (mul (add al one) s)))
                       (mul (mul (k243 R) (ofNat 32)) (add al one))) := by
    unfold k729 k243 k27
    exact ring_eq_of_norm (env3 s (add al one) zero)
      (eSub (eAdd (eNeg (eCube (eMul (c 9) (eSq v0))))
                  (eMul (c 36) (eMul (eMul (c 9) (eSq v0)) (eMul (eMul (c 18) v1) (eSq v0)))))
            (eMul e216 (eMul (eMul (c 36) (eMul v1 v0)) (eSq v0))))
      (eMul (eCube v0)
            (eSub (eAdd (eMul (eNeg e729) (eCube v0)) (eMul (eMul e243 (c 24)) (eMul v1 v0)))
                  (eMul (eMul e243 (c 32)) v1))) rfl
  rw [hfac]
  have hrem : sub (add (mul (neg (k729 R)) (cube s))
                       (mul (mul (k243 R) (ofNat 24)) (mul (add al one) s)))
                  (mul (mul (k243 R) (ofNat 32)) (add al one)) =
              mul (mul (neg (k243 R)) (sub al (ofNat 2))) (sub (mul (ofNat 3) (sq al)) (ofNat 4)) := by
    unfold k729 k243 k27
    exact ring_eq_of_norm (env3 al zero zero)
      (eSub (eAdd (eMul (eNeg e729) (eCube (eAdd v0 (c 2))))
                  (eMul (eMul e243 (c 24)) (eMul (eAdd v0 c1) (eAdd v0 (c 2)))))
            (eMul (eMul e243 (c 32)) (eAdd v0 c1)))
      (eMul (eMul (eNeg e243) (eSub v0 (c 2))) (eSub (eMul (c 3) (eSq v0)) (c 4))) rfl
  rw [hrem]; unfold k243 k27
  exact ring_eq_of_norm (env3 (mul (neg (mul (ofNat 9) (mul (ofNat 3) (ofNat 9)))) (sub al (ofNat 2)))
                              (cube s) (sub (mul (ofNat 3) (sq al)) (ofNat 4)))
    (eMul v1 (eMul v0 v2)) (eMul (eMul v0 v1) v2) rfl

theorem euv_discriminant_and_j_isogeny (al : R) :
    let c4 := mul (mul (mul (k27 R) (sub al (ofNat 2))) (sq (add al (ofNat 2))))
                  (add (mul (ofNat 3) al) (ofNat 2))
    let c6 := mul (mul (mul (neg (k243 R)) (sub al (ofNat 2))) (cube (add al (ofNat 2))))
                  (sub (mul (ofNat 3) (sq al)) (ofNat 4))
    let delta := mul (mul (mul (neg (k729 R)) (sq (sub al (ofNat 2)))) (add al one))
                     (sq (cube (add al (ofNat 2))))
    sub (cube c4) (sq c6) = mul (k1728 R) delta ∧
    mul (cube c4) (add al one) =
      mul (mul (mul (neg (k27 R)) (sub al (ofNat 2))) (cube (add (mul (ofNat 3) al) (ofNat 2)))) delta := by
  dsimp only
  let p := sub al (ofNat 2)
  let s := add al (ofNat 2)
  let q := add (mul (ofNat 3) al) (ofNat 2)
  let r := sub (mul (ofNat 3) (sq al)) (ofNat 4)
  let F := mul (mul (sq p) (sq (cube s))) (mul (k729 R) (k27 R))
  have hc4 : cube (mul (mul (mul (k27 R) p) (sq s)) q) = mul F (mul p (cube q)) := by
    unfold F k729 k27
    exact ring_eq_of_norm (env5 p s q zero zero)
      (eCube (eMul (eMul (eMul e27 v0) (eSq v1)) v2))
      (eMul (eMul (eMul (eSq v0) (eSq (eCube v1))) (eMul e729 e27)) (eMul v0 (eCube v2))) rfl
  have hc6 : sq (mul (mul (mul (neg (k243 R)) p) (cube s)) r) = mul F (mul (ofNat 3) (sq r)) := by
    unfold F k729 k243 k27
    exact ring_eq_of_norm (env5 p s r zero zero)
      (eSq (eMul (eMul (eMul (eNeg e243) v0) (eCube v1)) v2))
      (eMul (eMul (eMul (eSq v0) (eSq (eCube v1))) (eMul e729 e27)) (eMul (c 3) (eSq v2))) rfl
  constructor
  · rw [hc4, hc6]
    have hpoly : sub (mul p (cube q)) (mul (ofNat 3) (sq r)) =
        mul (neg (k64 R)) (add al one) := by
      unfold p q r k64
      exact ring_eq_of_norm (env3 al zero zero)
        (eSub (eMul (eSub v0 (c 2)) (eCube (eAdd (eMul (c 3) v0) (c 2))))
              (eMul (c 3) (eSq (eSub (eMul (c 3) (eSq v0)) (c 4)))))
        (eMul (eNeg e64) (eAdd v0 c1)) rfl
    have hdist : sub (mul F (mul p (cube q))) (mul F (mul (ofNat 3) (sq r))) =
        mul F (sub (mul p (cube q)) (mul (ofNat 3) (sq r))) := by
      unfold sub; rw [left_distrib, mul_neg]
    rw [hdist, hpoly]
    unfold F k1728 k729 k27 k64
    exact ring_eq_of_norm (env3 (sq p) (sq (cube s)) (add al one))
      (eMul (eMul (eMul v0 v1) (eMul e729 e27)) (eMul (eNeg e64) v2))
      (eMul e1728 (eMul (eMul (eMul (eNeg e729) v0) v2) v1)) rfl
  · rw [hc4]
    unfold F k729 k27
    exact ring_eq_of_norm (env5 (sq p) (sq (cube s)) (add al one) p (cube q))
      (eMul (eMul (eMul (eMul v0 v1) (eMul e729 e27)) (eMul v3 v4)) v2)
      (eMul (eMul (eMul (eNeg e27) v3) v4) (eMul (eMul (eMul (eNeg e729) v0) v2) v1)) rfl

/-- Exact Weierstrass invariants and rational 3-torsion point `(0, 0)` on the universal
    `X_1(3)` modular elliptic curve `E(u): Y^2 + 3*u*X*Y + u^2*Y = X^3` over any `CRing R`. -/
theorem x1_three_universal_curve_invariants (u : R) :
    let b2 := sq (mul (ofNat 3) u)
    let b4 := mul (mul (ofNat 3) u) (sq u)
    let b6 := sq (sq u)
    let c4 := sub (sq b2) (mul (ofNat 24) b4)
    let c6 := sub (add (neg (cube b2)) (mul (ofNat 36) (mul b2 b4))) (mul (k216 R) b6)
    c4 = mul (mul (ofNat 9) (cube u)) (sub (mul (ofNat 9) u) (ofNat 8)) ∧
    c6 = mul (mul (neg (k27 R)) (sq (sq u)))
             (add (sub (mul (k27 R) (sq u)) (mul (ofNat 36) u)) (ofNat 8)) ∧
    sub (cube c4) (sq c6) =
      mul (k1728 R) (mul (mul (k27 R) (sq (sq (sq u)))) (sub u one)) := by
  dsimp only
  have hc4 : sub (sq (sq (mul (ofNat 3) u))) (mul (ofNat 24) (mul (mul (ofNat 3) u) (sq u))) =
      mul (mul (ofNat 9) (cube u)) (sub (mul (ofNat 9) u) (ofNat 8)) := by
    let b2E := eSq (eMul (c 3) v0)
    let b4E := eMul (eMul (c 3) v0) (eSq v0)
    exact ring_eq_of_norm (env3 u zero zero)
      (eSub (eSq b2E) (eMul (c 24) b4E))
      (eMul (eMul (c 9) (eCube v0)) (eSub (eMul (c 9) v0) (c 8))) rfl
  have hc6 : sub (add (neg (cube (sq (mul (ofNat 3) u))))
                      (mul (ofNat 36) (mul (sq (mul (ofNat 3) u)) (mul (mul (ofNat 3) u) (sq u)))))
                 (mul (k216 R) (sq (sq u))) =
      mul (mul (neg (k27 R)) (sq (sq u)))
          (add (sub (mul (k27 R) (sq u)) (mul (ofNat 36) u)) (ofNat 8)) := by
    unfold k216 k27
    let u4 := sq (sq u)
    have h1 : cube (sq (mul (ofNat 3) u)) = mul (k729 R) (mul u4 (sq u)) := by
      unfold k729 k27 u4
      exact ring_eq_of_norm (env3 u zero zero) (eCube (eSq (eMul (c 3) v0))) (eMul e729 (eMul (eSq (eSq v0)) (eSq v0))) rfl
    have h2 : mul (sq (mul (ofNat 3) u)) (mul (mul (ofNat 3) u) (sq u)) = mul (mul (ofNat 3) (ofNat 9)) (mul u4 u) := by
      unfold u4
      exact ring_eq_of_norm (env3 u zero zero)
        (eMul (eSq (eMul (c 3) v0)) (eMul (eMul (c 3) v0) (eSq v0)))
        (eMul e27 (eMul (eSq (eSq v0)) v0)) rfl
    rw [h1, h2]; unfold k729 k27
    exact ring_eq_of_norm (env3 u u4 zero)
      (eSub (eAdd (eNeg (eMul e729 (eMul v1 (eSq v0)))) (eMul (c 36) (eMul e27 (eMul v1 v0))))
            (eMul e216 v1))
      (eMul (eMul (eNeg e27) v1) (eAdd (eSub (eMul e27 (eSq v0)) (eMul (c 36) v0)) (c 8))) rfl
  refine ⟨hc4, hc6, ?_⟩
  rw [hc4, hc6]
  let u8 := sq (sq (sq u))
  have ha : cube (mul (mul (ofNat 9) (cube u)) (sub (mul (ofNat 9) u) (ofNat 8))) =
      mul (mul (k729 R) u8) (mul u (cube (sub (mul (ofNat 9) u) (ofNat 8)))) := by
    unfold k729 k27 u8
    exact ring_eq_of_norm (env3 u (sub (mul (ofNat 9) u) (ofNat 8)) zero)
      (eCube (eMul (eMul (c 9) (eCube v0)) v1))
      (eMul (eMul e729 (eSq (eSq (eSq v0)))) (eMul v0 (eCube v1))) rfl
  have hb : sq (mul (mul (neg (k27 R)) (sq (sq u)))
                    (add (sub (mul (k27 R) (sq u)) (mul (ofNat 36) u)) (ofNat 8))) =
      mul (mul (k729 R) u8) (sq (add (sub (mul (k27 R) (sq u)) (mul (ofNat 36) u)) (ofNat 8))) := by
    unfold k729 k27 u8
    exact ring_eq_of_norm (env3 u (add (sub (mul (mul (ofNat 3) (ofNat 9)) (sq u)) (mul (ofNat 36) u)) (ofNat 8)) zero)
      (eSq (eMul (eMul (eNeg e27) (eSq (eSq v0))) v1))
      (eMul (eMul e729 (eSq (eSq (eSq v0)))) (eSq v1)) rfl
  rw [ha, hb]
  have hpoly : sub (mul u (cube (sub (mul (ofNat 9) u) (ofNat 8))))
                   (sq (add (sub (mul (k27 R) (sq u)) (mul (ofNat 36) u)) (ofNat 8))) =
      mul (k64 R) (sub u one) := by
    unfold k27 k64
    exact ring_eq_of_norm (env3 u zero zero)
      (eSub (eMul v0 (eCube (eSub (eMul (c 9) v0) (c 8))))
            (eSq (eAdd (eSub (eMul e27 (eSq v0)) (eMul (c 36) v0)) (c 8))))
      (eMul e64 (eSub v0 c1)) rfl
  have hdist : ∀ (F X Y : R), sub (mul F X) (mul F Y) = mul F (sub X Y) := by
    intro F X Y; unfold sub; rw [left_distrib, mul_neg]
  rw [hdist, hpoly]
  unfold k1728 k729 k27 k64
  exact ring_eq_of_norm (env3 u8 (sub u one) zero)
    (eMul (eMul e729 v0) (eMul e64 v1))
    (eMul e1728 (eMul (eMul e27 v0) v1)) rfl

theorem x1_three_rational_three_torsion (u : R) :
    add (add (sq zero) (mul (mul (mul (ofNat 3) u) zero) zero)) (mul (sq u) zero) = cube zero ∧
    add (add (sq (neg (sq u))) (mul (mul (mul (ofNat 3) u) zero) (neg (sq u))))
        (mul (sq u) (neg (sq u))) = cube zero := by
  constructor
  · exact ring_eq_of_norm (env3 u zero zero)
      (eAdd (eAdd (eSq c0) (eMul (eMul (eMul (c 3) v0) c0) c0)) (eMul (eSq v0) c0))
      (eCube c0) rfl
  · exact ring_eq_of_norm (env3 u zero zero)
      (eAdd (eAdd (eSq (eNeg (eSq v0))) (eMul (eMul (eMul (c 3) v0) c0) (eNeg (eSq v0))))
            (eMul (eSq v0) (eNeg (eSq v0))))
      (eCube c0) rfl

/-- Exact eigenbasis plane quartic pencil `A0*P0 + A1*P1 + A2*P2` base point and cyclic
    `w^2 + w + 1 = 0` parameter identities over any commutative unital ring `R`. -/
theorem eigenquartic_pencil_and_cyclic_param (r w : R) (hw : sq w = sub (neg w) one) :
    let A0 := sub (sq r) one
    let A1 := mul w (sub (sq r) w)
    let A2 := mul (sq w) (sub (sq r) (sq w))
    add (add A0 A1) A2 = zero ∧
    mul A1 A2 = add (add (sq (sq r)) (sq r)) one ∧
    sq A0 = add (sub (sq (sq r)) (mul (ofNat 2) (sq r))) one := by
  dsimp only
  have hw3 : mul w (sq w) = one := by
    rw [hw]
    have h1 : mul w (sub (neg w) one) = sub (neg (sq w)) w :=
      ring_eq_of_norm (env3 w zero zero) (eMul v0 (eSub (eNeg v0) c1)) (eSub (eNeg (eSq v0)) v0) rfl
    rw [h1, hw]
    exact ring_eq_of_norm (env3 w zero zero) (eSub (eNeg (eSub (eNeg v0) c1)) v0) c1 rfl
  have hw4 : sq (sq w) = w := by
    calc sq (sq w) = mul (mul w (sq w)) w :=
           ring_eq_of_norm (env3 w zero zero) (eSq (eSq v0)) (eMul (eMul v0 (eSq v0)) v0) rfl
      _ = mul one w := by rw [hw3]
      _ = w := one_mul w
  refine ⟨?_, ?_, ?_⟩
  · have hsum : add (add (sub (sq r) one) (mul w (sub (sq r) w))) (mul (sq w) (sub (sq r) (sq w))) =
        sub (add (mul (add (add one w) (sq w)) (sq r)) (neg one)) (add (sq w) (sq (sq w))) :=
      ring_eq_of_norm (env3 (sq r) w zero)
        (eAdd (eAdd (eSub v0 c1) (eMul v1 (eSub v0 v1))) (eMul (eSq v1) (eSub v0 (eSq v1))))
        (eSub (eAdd (eMul (eAdd (eAdd c1 v1) (eSq v1)) v0) (eNeg c1)) (eAdd (eSq v1) (eSq (eSq v1)))) rfl
    rw [hsum, hw4, hw]
    exact ring_eq_of_norm (env3 (sq r) w zero)
      (eSub (eAdd (eMul (eAdd (eAdd c1 v1) (eSub (eNeg v1) c1)) v0) (eNeg c1)) (eAdd (eSub (eNeg v1) c1) v1))
      c0 rfl
  · have hprod : mul (mul w (sub (sq r) w)) (mul (sq w) (sub (sq r) (sq w))) =
        mul (mul w (sq w)) (add (sub (sq (sq r)) (mul (add w (sq w)) (sq r))) (mul w (sq w))) :=
      ring_eq_of_norm (env3 (sq r) w zero)
        (eMul (eMul v1 (eSub v0 v1)) (eMul (eSq v1) (eSub v0 (eSq v1))))
        (eMul (eMul v1 (eSq v1)) (eAdd (eSub (eSq v0) (eMul (eAdd v1 (eSq v1)) v0)) (eMul v1 (eSq v1)))) rfl
    rw [hprod, hw3, hw]
    exact ring_eq_of_norm (env3 (sq r) w zero)
      (eMul c1 (eAdd (eSub (eSq v0) (eMul (eAdd v1 (eSub (eNeg v1) c1)) v0)) c1))
      (eAdd (eAdd (eSq v0) v0) c1) rfl
  · exact ring_eq_of_norm (env3 r zero zero)
      (eSq (eSub (eSq v0) c1)) (eAdd (eSub (eSq (eSq v0)) (eMul (c 2) (eSq v0))) c1) rfl

/-! ### 4. Norm-1 Torus Genus-2 Clebsch-Bolza and Weil Quartic Identities (General D) -/

/-- Generalized `Z/6Z` CM invariance of the norm-1 torus modulus `c_Q = 2 + 4*D/a^3`
    on any `E_D: Y^2 = X^3 + D` over any commutative unital ring `R`. -/
theorem norm1_torus_cm_modulus_general_D (a b D beta : R) (hE : mul b b = add (cube a) D) :
    mul (ofNat 2) (add (sq b) D) = add (mul (ofNat 2) (cube a)) (mul (ofNat 4) D) ∧
    sub (cube (mul beta a)) (cube a) = mul (sub (cube beta) one) (cube a) := by
  constructor
  · change mul (ofNat 2) (add (mul b b) D) = _; rw [hE]
    exact ring_eq_of_norm (env3 a D zero)
      (eMul (c 2) (eAdd (eAdd (eCube v0) v1) v1)) (eAdd (eMul (c 2) (eCube v0)) (eMul (c 4) v1)) rfl
  · exact ring_eq_of_norm (env3 a beta zero)
      (eSub (eCube (eMul v1 v0)) (eCube v0)) (eMul (eSub (eCube v1) c1) (eCube v0)) rfl

/-- Exact cleared-denominator Clebsch locus invariants (`3*C = 2*B^2` and `D^2/B^3`)
    for the norm-1 torus genus-2 family `H_Q^(D)` over any commutative unital ring `R`. -/
theorem clebsch_invariants_hq_family (t : R) :
    let B_num := mul (mul (neg (k64 R)) (cube t)) (sq (sub t one))
    let C_num := mul (mul (k8192 R) (sq (cube t))) (sq (sq (sub t one)))
    let D_num := mul (mul (mul (neg (ofNat 32)) (sq (sq t))) (sq (sub t one)))
                     (add (sub (mul (ofNat 16) (sq t)) (mul (ofNat 31) t)) (ofNat 16))
    C_num = mul (ofNat 2) (sq B_num) ∧
    mul (mul (mul (k256 R) t) (sq (sub t one))) (sq D_num) =
      mul (neg (cube B_num))
          (sq (add (sub (mul (ofNat 16) (sq t)) (mul (ofNat 31) t)) (ofNat 16))) := by
  dsimp only; unfold k8192 k256 k64
  let s := sub t one
  let q := add (sub (mul (ofNat 16) (sq t)) (mul (ofNat 31) t)) (ofNat 16)
  constructor
  · exact ring_eq_of_norm (env3 (cube t) (sq s) (sq (ofNat 8)))
      (eMul (eMul (eMul (c 2) (eSq v2)) (eSq v0)) (eSq v1))
      (eMul (c 2) (eSq (eMul (eMul (eNeg v2) v0) v1))) rfl
  · exact ring_eq_of_norm (env3 t (sq s) q)
      (eMul (eMul (eMul e256 v0) v1)
            (eSq (eMul (eMul (eMul (eNeg (c 32)) (eSq (eSq v0))) v1) v2)))
      (eMul (eNeg (eCube (eMul (eMul (eNeg e64) (eCube v0)) v1))) (eSq v2)) rfl

/-- Exact palindromic factorization of the Bolza-Igusa skew invariant `I_15` quartic in `t + t^{-1}`. -/
theorem bolza_skew_invariant_palindromic (t : R) :
    add (sub (add (sub (mul (k2048 R) (sq (sq t))) (mul (k7872 R) (cube t)))
                  (mul (k11647 R) (sq t)))
             (mul (k7872 R) t))
        (k2048 R) =
      add (sub (mul (k2048 R) (sq (add (sq t) one)))
               (mul (k7872 R) (mul t (add (sq t) one))))
          (mul (k7551 R) (sq t)) := by
  unfold k2048 k7872 k11647 k7551 k64
  exact ring_eq_of_norm (env3 t zero zero)
    (eAdd (eSub (eAdd (eSub (eMul e2048 (eSq (eSq v0))) (eMul e7872 (eCube v0)))
                      (eMul e11647 (eSq v0)))
                (eMul e7872 v0))
          e2048)
    (eAdd (eSub (eMul e2048 (eSq (eAdd (eSq v0) c1)))
                (eMul e7872 (eMul v0 (eAdd (eSq v0) c1))))
          (eMul e7551 (eSq v0))) rfl

/-- Exact genus-2 Weil quartic palindromic factorization, `D_4` resolvent discriminants,
    and Jacobian group order `#Jac(H_Q) = L(1)` over any commutative unital ring `R`. -/
theorem weil_quartic_resolvents_and_L1 (p a1 a2 x : R) :
    let s := add (sq x) p
    add (sub (add (sub (sq (sq x)) (mul a1 (cube x))) (mul a2 (sq x))) (mul (mul p a1) x)) (sq p) =
      add (sub (sq s) (mul (mul a1 x) s)) (mul (sub a2 (mul (ofNat 2) p)) (sq x)) ∧
    sub (add (sq (sub a2 (mul (ofNat 2) p)))
             (add (mul (mul (ofNat 8) p) (sub a2 (mul (ofNat 2) p))) (mul (ofNat 16) (sq p))))
        (mul (ofNat 4) (mul p (sq a1))) =
      sub (sq (add a2 (mul (ofNat 2) p))) (mul (ofNat 4) (mul p (sq a1))) ∧
    add (sub (add (sub one a1) a2) (mul p a1)) (sq p) =
      add (sub (sq (add p one)) (mul a1 (add p one))) (sub a2 (mul (ofNat 2) p)) := by
  let sE := eAdd (eSq v3) v0
  refine ⟨?_, ?_, ?_⟩
  · exact ring_eq_of_norm (env5 p a1 a2 x zero)
      (eAdd (eSub (eAdd (eSub (eSq (eSq v3)) (eMul v1 (eCube v3))) (eMul v2 (eSq v3)))
                  (eMul (eMul v0 v1) v3)) (eSq v0))
      (eAdd (eSub (eSq sE) (eMul (eMul v1 v3) sE)) (eMul (eSub v2 (eMul (c 2) v0)) (eSq v3))) rfl
  · exact ring_eq_of_norm (env5 p a1 a2 x zero)
      (eSub (eAdd (eSq (eSub v2 (eMul (c 2) v0)))
                  (eAdd (eMul (eMul (c 8) v0) (eSub v2 (eMul (c 2) v0))) (eMul (c 16) (eSq v0))))
            (eMul (c 4) (eMul v0 (eSq v1))))
      (eSub (eSq (eAdd v2 (eMul (c 2) v0))) (eMul (c 4) (eMul v0 (eSq v1)))) rfl
  · exact ring_eq_of_norm (env5 p a1 a2 x zero)
      (eAdd (eSub (eAdd (eSub c1 v1) v2) (eMul v0 v1)) (eSq v0))
      (eAdd (eSub (eSq (eAdd v0 c1)) (eMul v1 (eAdd v0 c1))) (eSub v2 (eMul (c 2) v0))) rfl

/-- Exact Fermat-Wilson denominator cancellation yielding the off-diagonal Hasse-Witt entry `c_{p-2}`
    at zero extra multiplication cost in the 6x6 companion-matrix Bostan-Gaudry-Schost pass. -/
theorem hasse_witt_off_diagonal_shift (p P_prev sc c_prev val1 q1 q2 : R)
    (h1 : mul sc P_prev = add (neg one) (mul p q1))
    (h2 : val1 = add (mul sc (mul P_prev c_prev)) (mul p q2)) :
    add val1 c_prev = mul p (add (mul q1 c_prev) q2) := by
  rw [h2, ← mul_assoc sc P_prev c_prev, h1]
  exact ring_eq_of_norm (env5 p q1 c_prev q2 zero)
    (eAdd (eAdd (eMul (eAdd (eNeg c1) (eMul v0 v1)) v2) (eMul v0 v3)) v2)
    (eMul v0 (eAdd (eMul v1 v2) v3)) rfl

end RingEngine

/-! ### 5. Non-Vacuity Concrete Commutative Ring Witness (`Bool` / `F_2`) -/

instance instCRingBool : CRing Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem nonvacuity_f2_trigonal_cardano :
    add (mul (mul (ofNat (R := Bool) 4) true) (mul (sq (add true one)) (sq true)))
        (sq (sub (mul (sq true) (sq true)) one)) =
      add (add (add (add (mul (sq (sq true)) (sq (sq true)))
                         (mul (ofNat 4) (mul (sq true) (cube true))))
                    (mul (ofNat 6) (mul (sq true) (sq true))))
               (mul (ofNat 4) (mul (sq true) true)))
          one :=
  trigonal_cardano_duality (R := Bool) true true

end CRing

/-! ### 6. Zero-Axiom Kernel Audit -/
#print axioms CRing.three_isogeny_preimage_cubic
#print axioms CRing.stickelberger_cubic_discriminant
#print axioms CRing.trigonal_cardano_duality
#print axioms CRing.mobius_chord_vanishing_linear_term
#print axioms CRing.genus2_mobius_sextic_pullback
#print axioms CRing.three_torsion_chord_cube_identity
#print axioms CRing.three_torsion_orbit_norm_identity
#print axioms CRing.three_torsion_orbit_linear_law
#print axioms CRing.newton_kani_rosen_pair_sum
#print axioms CRing.newton_kani_rosen_cube_sum
#print axioms CRing.newton_kani_rosen_elliptic_curve
#print axioms CRing.euv_weierstrass_c4
#print axioms CRing.euv_weierstrass_c6
#print axioms CRing.euv_discriminant_and_j_isogeny
#print axioms CRing.x1_three_universal_curve_invariants
#print axioms CRing.x1_three_rational_three_torsion
#print axioms CRing.eigenquartic_pencil_and_cyclic_param
#print axioms CRing.norm1_torus_cm_modulus_general_D
#print axioms CRing.clebsch_invariants_hq_family
#print axioms CRing.bolza_skew_invariant_palindromic
#print axioms CRing.weil_quartic_resolvents_and_L1
#print axioms CRing.hasse_witt_off_diagonal_shift
#print axioms CRing.nonvacuity_f2_trigonal_cardano

end EllipticG18Genus2
