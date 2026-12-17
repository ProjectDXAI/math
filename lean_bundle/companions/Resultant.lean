

namespace AppliedZKOpenAlgebraChallenge

set_option maxHeartbeats 800000
set_option exponentiation.threshold 2048

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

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

theorem nat_pos_pow2 : ∀ r : Nat, 1 ≤ 2 ^ r
  | 0 => Nat.le_refl 1
  | k + 1 => by
    have ih := nat_pos_pow2 k
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_one]
    rw [h2]
    exact Nat.le_trans ih (Nat.le_add_right (2 ^ k) (2 ^ k))

theorem nat_pow2_add : ∀ (a b : Nat), 2 ^ a * 2 ^ b = 2 ^ (a + b)
  | a, 0 => Nat.mul_one (2 ^ a)
  | a, b + 1 => by
    rw [Nat.pow_succ 2 b, ← nat_mul_assoc (2 ^ a) (2 ^ b) 2, nat_pow2_add a b, ← Nat.pow_succ 2 (a + b)]
    rfl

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

section RingLemmas
variable {R : Type} [CRing R]

theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = add (mul a b) (neg (mul a b)) := by
    rw [← left_distrib, add_neg, mul_zero, add_neg]
  exact add_left_cancel h

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : R) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = add (neg a) a := by rw [add_neg, neg_add]
  exact add_left_cancel h

theorem neg_zero : neg (zero : R) = zero := by
  have h : add (zero : R) (neg zero) = add zero zero := by rw [add_neg, add_zero]
  exact add_left_cancel h

theorem neg_add_rev (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  have h : add (add a b) (neg (add a b)) = add (add a b) (add (neg a) (neg b)) := by
    rw [add_neg, add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
        add_assoc (neg a) b (neg b), add_neg, add_zero, add_neg]
  exact add_left_cancel h

theorem add_swap_mid (a b c d : R) : add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc a b (add c d), ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc a c]

theorem sub_self (a : R) : sub a a = zero := add_neg a

theorem sub_zero (a : R) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem sub_eq_zero_of_eq {a b : R} (h : a = b) : sub a b = zero := by
  rw [h]; exact add_neg b

theorem eq_of_sub_eq_zero {a b : R} (h : sub a b = zero) : a = b := by
  have h1 : add (add a (neg b)) b = add zero b := congrArg (fun t => add t b) h
  rw [add_assoc, neg_add, add_zero, zero_add] at h1
  exact h1

theorem ofNat_one : ofNat (R := R) 1 = one := zero_add one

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
  unfold SInt.add
  rw [sint_eval_norm]
  unfold SInt.eval sub
  rw [ofNat_add, ofNat_add, neg_add_rev, add_swap_mid]

theorem sint_eval_neg (a : SInt) :
    SInt.eval (R := R) (SInt.negate a) = neg (SInt.eval a) := by
  unfold SInt.negate
  rw [sint_eval_norm]
  unfold SInt.eval sub
  rw [neg_add_rev, neg_neg, add_comm]

theorem sint_eval_mul (a b : SInt) :
    SInt.eval (R := R) (SInt.mul a b) = mul (SInt.eval a) (SInt.eval b) := by
  unfold SInt.mul
  rw [sint_eval_norm]
  unfold SInt.eval sub
  rw [ofNat_add, ofNat_add, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, neg_add_rev]
  rw [left_distrib, right_distrib, right_distrib, mul_neg, neg_mul, neg_mul, mul_neg, neg_neg]
  rw [add_swap_mid, add_comm (mul (ofNat a.neg) (ofNat b.neg)) (neg (mul (ofNat a.neg) (ofNat b.pos)))]
  rw [add_swap_mid]

theorem sint_eval_isZero (c : SInt) (hz : SInt.isZero c = true) :
    SInt.eval (R := R) c = zero := by
  unfold SInt.isZero at hz
  have heq : c.pos = c.neg := nat_eq_of_beq c.pos c.neg hz
  unfold SInt.eval sub
  rw [heq]
  exact add_neg (ofNat c.neg)

def monInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match Nat.ble x y with
    | true => x :: y :: ys
    | false => y :: monInsert x ys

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
    | false =>
      match Nat.ble x y with
      | true => Ordering.lt
      | false => Ordering.gt

theorem monCmp_eq : ∀ m1 m2 : List Nat, monCmp m1 m2 = Ordering.eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    unfold monCmp at h
    cases hxy : Nat.beq x y with
    | true =>
      rw [hxy] at h
      have hx : x = y := nat_eq_of_beq x y hxy
      have hxs : xs = ys := monCmp_eq xs ys h
      rw [hx, hxs]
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
  | [] =>
    match SInt.isZero c with
    | true => []
    | false => [(m, c)]
  | (m2, c2) :: rest =>
    match monCmp m m2 with
    | Ordering.lt =>
      match SInt.isZero c with
      | true => (m2, c2) :: rest
      | false => (m, c) :: (m2, c2) :: rest
    | Ordering.eq =>
      let csum := SInt.add c c2
      match SInt.isZero csum with
      | true => rest
      | false => (m2, csum) :: rest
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
    rw [hterm, ← left_distrib]
    rfl

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: p, q => polyAdd (polyMulTerm m c q) (polyMul p q)

theorem polyEval_mul (env : Nat → R) :
    ∀ p q : Poly, polyEval env (polyMul p q) = mul (polyEval env p) (polyEval env q)
  | [], q => by change zero = mul zero (polyEval env q); rw [zero_mul]
  | (m, c) :: p, q => by
    unfold polyMul
    rw [polyEval_add, polyEval_mulTerm, polyEval_mul env p q]
    change add (mul (mul (SInt.eval c) (monEval env m)) (polyEval env q)) (mul (polyEval env p) (polyEval env q)) =
           mul (add (mul (SInt.eval c) (monEval env m)) (polyEval env p)) (polyEval env q)
    rw [right_distrib]

inductive RExpr where
  | var : Nat → RExpr
  | cNat : Nat → RExpr
  | add : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr
  | sub : RExpr → RExpr → RExpr
  | mul : RExpr → RExpr → RExpr

def RExpr.eval (env : Nat → R) : RExpr → R
  | RExpr.var i => env i
  | RExpr.cNat n => ofNat n
  | RExpr.add a b => CRing.add (a.eval env) (b.eval env)
  | RExpr.neg a => CRing.neg (a.eval env)
  | RExpr.sub a b => CRing.sub (a.eval env) (b.eval env)
  | RExpr.mul a b => CRing.mul (a.eval env) (b.eval env)

def toPoly : RExpr → Poly
  | RExpr.var i => [([i], ⟨1, 0⟩)]
  | RExpr.cNat n => polyInsertTerm [] ⟨n, 0⟩ []
  | RExpr.add a b => polyAdd (toPoly a) (toPoly b)
  | RExpr.neg a => polyNeg (toPoly a)
  | RExpr.sub a b => polyAdd (toPoly a) (polyNeg (toPoly b))
  | RExpr.mul a b => polyMul (toPoly a) (toPoly b)

theorem polyEval_toPoly (env : Nat → R) :
    ∀ e : RExpr, polyEval env (toPoly e) = e.eval env
  | RExpr.var i => by
    change add (mul (add (add zero one) (neg zero)) (mul (env i) one)) zero = env i
    rw [zero_add, neg_zero, add_zero, add_zero, mul_one, one_mul]
  | RExpr.cNat n => by
    unfold toPoly
    rw [polyEval_insertTerm]
    change add (mul (add (ofNat n) (neg zero)) one) zero = ofNat n
    rw [neg_zero, add_zero, mul_one, add_zero]
  | RExpr.add a b => by unfold toPoly RExpr.eval; rw [polyEval_add, polyEval_toPoly env a, polyEval_toPoly env b]
  | RExpr.neg a => by unfold toPoly RExpr.eval; rw [polyEval_neg, polyEval_toPoly env a]
  | RExpr.sub a b => by
    unfold toPoly RExpr.eval CRing.sub
    rw [polyEval_add, polyEval_neg, polyEval_toPoly env a, polyEval_toPoly env b]
  | RExpr.mul a b => by unfold toPoly RExpr.eval; rw [polyEval_mul, polyEval_toPoly env a, polyEval_toPoly env b]

theorem ring_eq_of_norm (env : Nat → R) (lhs rhs : RExpr) (h : toPoly lhs = toPoly rhs) :
    lhs.eval env = rhs.eval env := by
  rw [← polyEval_toPoly env lhs, ← polyEval_toPoly env rhs, h]

end RingLemmas
end CRing

open CRing

theorem nat_lt_of_add_lt_add_right : ∀ {a b c : Nat}, a + c < b + c → a < b
  | _, _, 0, h => h
  | a, b, k + 1, h =>
    have h1 : Nat.succ (a + k) < Nat.succ (b + k) := by
      rw [← Nat.add_succ a k, ← Nat.add_succ b k]
      exact h
    nat_lt_of_add_lt_add_right (Nat.lt_of_succ_lt_succ h1)

theorem nat_add_le_add_left : ∀ {a b : Nat} (c : Nat), a ≤ b → c + a ≤ c + b
  | _, _, 0, h => by rw [Nat.zero_add, Nat.zero_add]; exact h
  | _, _, k + 1, h => by
    rw [Nat.succ_add, Nat.succ_add]
    exact Nat.succ_le_succ (nat_add_le_add_left k h)

theorem nat_mul_le_mul_left : ∀ {a b : Nat} (c : Nat), a ≤ b → c * a ≤ c * b
  | _, _, 0, _ => by rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | a, b, k + 1, h => by
    rw [Nat.succ_mul, Nat.succ_mul]
    have ih : k * a ≤ k * b := nat_mul_le_mul_left k h
    have h1 : k * a + a ≤ k * a + b := nat_add_le_add_left (k * a) h
    have h2 : k * a + b ≤ k * b + b := by
      rw [Nat.add_comm (k * a) b, Nat.add_comm (k * b) b]
      exact nat_add_le_add_left b ih
    exact Nat.le_trans h1 h2

theorem zk_top_third_strict_linear_bound (d m : Nat) (h3 : 3 * m ≤ d) :
    2 * d + 2 * m < 4 * (d - m) + 2 := by
  have h3_split : 3 * m = 2 * m + m := by
    change (2 + 1) * m = 2 * m + m
    rw [nat_add_mul 2 1 m, Nat.one_mul]
  have hm_le_d : m ≤ d := by
    have hm_le_3m : m ≤ 3 * m := by
      rw [h3_split]
      exact Nat.le_add_left m (2 * m)
    exact Nat.le_trans hm_le_3m h3
  have hd_sub : d - m + m = d := nat_sub_add_cancel d m hm_le_d
  have h4d : 4 * (d - m) + 4 * m = 4 * d := by
    rw [← Nat.mul_add 4 (d - m) m, hd_sub]
  have h6m_le_2d : 2 * (3 * m) ≤ 2 * d := nat_mul_le_mul_left 2 h3
  have h6m_eq : 2 * m + 4 * m = 2 * (3 * m) := by
    clear h6m_le_2d h4d hd_sub hm_le_d h3_split h3
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ 2 k, Nat.mul_succ 4 k, Nat.mul_succ 3 k, Nat.mul_add 2 (3 * k) 3]
      change (2 * k + 2) + (4 * k + 4) = 2 * (3 * k) + 6
      rw [Nat.add_assoc (2 * k) 2 (4 * k + 4), ← Nat.add_assoc 2 (4 * k) 4,
          Nat.add_comm 2 (4 * k), Nat.add_assoc (4 * k) 2 4, ← Nat.add_assoc (2 * k) (4 * k) 6, ih]
  have hL_le : (2 * d + 2 * m) + 4 * m ≤ 4 * d := by
    rw [Nat.add_assoc (2 * d) (2 * m) (4 * m), h6m_eq]
    have h2d2d : 2 * d + 2 * d = 4 * d := by
      change 2 * d + 2 * d = (2 + 2) * d
      rw [nat_add_mul 2 2 d]
    rw [← h2d2d]
    exact nat_add_le_add_left (2 * d) h6m_le_2d
  have hLt1 : 4 * d < 4 * d + 2 := by
    have h01 : 4 * d < Nat.succ (4 * d) := Nat.lt_succ_self (4 * d)
    have h12 : Nat.succ (4 * d) < Nat.succ (Nat.succ (4 * d)) := Nat.lt_succ_self (Nat.succ (4 * d))
    exact Nat.lt_trans h01 h12
  have hLt2 : (2 * d + 2 * m) + 4 * m < (4 * (d - m) + 2) + 4 * m := by
    have hR : (4 * (d - m) + 2) + 4 * m = 4 * d + 2 := by
      rw [Nat.add_assoc (4 * (d - m)) 2 (4 * m), Nat.add_comm 2 (4 * m),
          ← Nat.add_assoc (4 * (d - m)) (4 * m) 2, h4d]
    rw [hR]
    exact Nat.lt_of_le_of_lt hL_le hLt1
  exact nat_lt_of_add_lt_add_right hLt2

theorem polefree_core_3var {R : Type} [CRing R] (d u v : R) :
    sub (sq (sub (mul u v) (mul d (add u v))))
        (mul (ofNat 4) (mul (sq d) (mul u v))) =
    add (sub (mul (sq (sub v d)) (sq u))
             (mul (mul (ofNat 2) (mul d (mul v (add d v)))) u))
        (mul (sq d) (sq v)) := by
  have hSplitXY : sub (mul u v) (mul d (add u v)) = sub (mul (sub v d) u) (mul d v) := by
    let env : Nat → R | 0 => d | 1 => u | _ => v
    exact ring_eq_of_norm env
      (RExpr.sub (RExpr.mul (RExpr.var 1) (RExpr.var 2))
                 (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.var 2))))
      (RExpr.sub (RExpr.mul (RExpr.sub (RExpr.var 2) (RExpr.var 0)) (RExpr.var 1))
                 (RExpr.mul (RExpr.var 0) (RExpr.var 2))) rfl
  have hSq2 : ∀ (X Y F : R),
      sub (sq (sub X Y)) F =
      add (sub (sq X) (add (mul (ofNat 2) (mul X Y)) F)) (sq Y) := by
    intro X Y F
    let env : Nat → R | 0 => X | 1 => Y | _ => F
    let eX := RExpr.var 0; let eY := RExpr.var 1; let eF := RExpr.var 2
    exact ring_eq_of_norm env
      (RExpr.sub (RExpr.mul (RExpr.sub eX eY) (RExpr.sub eX eY)) eF)
      (RExpr.add (RExpr.sub (RExpr.mul eX eX) (RExpr.add (RExpr.mul (RExpr.cNat 2) (RExpr.mul eX eY)) eF))
                 (RExpr.mul eY eY)) rfl
  have hSqProd : ∀ (a b : R), sq (mul a b) = mul (sq a) (sq b) := by
    intro a b
    let env : Nat → R | 0 => a | _ => b
    exact ring_eq_of_norm env
      (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1)))
      (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) rfl
  have hMid3 : add (mul (ofNat 2) (mul (mul (sub v d) u) (mul d v)))
                   (mul (ofNat 4) (mul (sq d) (mul u v))) =
               mul (mul (ofNat 2) (mul d (mul v (add d v)))) u := by
    
    have hmA : mul (ofNat 2) (mul (mul (sub v d) u) (mul d v)) =
               mul (mul (ofNat 2) (sub v d)) (mul d (mul u v)) := by
      let env : Nat → R | 0 => sub v d | 1 => u | 2 => d | _ => v
      exact ring_eq_of_norm env
        (RExpr.mul (RExpr.cNat 2) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1))
                                             (RExpr.mul (RExpr.var 2) (RExpr.var 3))))
        (RExpr.mul (RExpr.mul (RExpr.cNat 2) (RExpr.var 0))
                   (RExpr.mul (RExpr.var 2) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))) rfl
    have hmB : mul (ofNat 4) (mul (sq d) (mul u v)) =
               mul (mul (ofNat 4) d) (mul d (mul u v)) := by
      let env : Nat → R | 0 => d | _ => mul u v
      exact ring_eq_of_norm env
        (RExpr.mul (RExpr.cNat 4) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.var 1)))
        (RExpr.mul (RExpr.mul (RExpr.cNat 4) (RExpr.var 0)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl
    have hmC : add (mul (ofNat 2) (sub v d)) (mul (ofNat 4) d) =
               mul (ofNat 2) (add d v) := by
      let env : Nat → R | 0 => d | _ => v
      exact ring_eq_of_norm env
        (RExpr.add (RExpr.mul (RExpr.cNat 2) (RExpr.sub (RExpr.var 1) (RExpr.var 0)))
                   (RExpr.mul (RExpr.cNat 4) (RExpr.var 0)))
        (RExpr.mul (RExpr.cNat 2) (RExpr.add (RExpr.var 0) (RExpr.var 1))) rfl
    rw [hmA, hmB, ← right_distrib, hmC]
    let env : Nat → R | 0 => add d v | 1 => d | 2 => u | _ => v
    exact ring_eq_of_norm env
      (RExpr.mul (RExpr.mul (RExpr.cNat 2) (RExpr.var 0))
                 (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 2) (RExpr.var 3))))
      (RExpr.mul (RExpr.mul (RExpr.cNat 2) (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 3) (RExpr.var 0))))
                 (RExpr.var 2)) rfl
  rw [hSplitXY, hSq2, hSqProd (sub v d) u, hSqProd d v, hMid3]

theorem polefree_curvesum_28_quadratic_u {R : Type} [CRing R] (d u v c28 : R) :
    let k2 := sq (sub v d)
    let j1 := add (mul (ofNat 2) (mul d (mul v (add d v)))) c28
    let h0 := sub (mul (sq d) (sq v)) (mul c28 (add d v))
    sub (sub (sq (sub (mul u v) (mul d (add u v))))
             (mul (ofNat 4) (mul (sq d) (mul u v))))
        (mul c28 (add (add d u) v)) =
    add (sub (mul k2 (sq u)) (mul j1 u)) h0 := by
  dsimp only
  rw [polefree_core_3var d u v]
  have hLinC : mul c28 (add (add d u) v) = add (mul c28 u) (mul c28 (add d v)) := by
    let env : Nat → R | 0 => c28 | 1 => d | 2 => u | _ => v
    exact ring_eq_of_norm env
      (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.add (RExpr.var 1) (RExpr.var 2)) (RExpr.var 3)))
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2))
                 (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.var 3)))) rfl
  have hLinJ : mul (add (mul (ofNat 2) (mul d (mul v (add d v)))) c28) u =
               add (mul (mul (ofNat 2) (mul d (mul v (add d v)))) u) (mul c28 u) :=
    right_distrib _ _ _
  have hSubAddR : ∀ (A B C : R), sub A (add B C) = sub (sub A B) C := by
    intro A B C
    let envS : Nat → R | 0 => A | 1 => B | _ => C
    exact ring_eq_of_norm envS
      (RExpr.sub (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.var 2)))
      (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2)) rfl
  rw [hLinC, hLinJ, hSubAddR (mul (sq (sub v d)) (sq u))]
  let env : Nat → R
    | 0 => sub (mul (sq (sub v d)) (sq u)) (mul (mul (ofNat 2) (mul d (mul v (add d v)))) u)
    | 1 => mul (sq d) (sq v)
    | 2 => mul c28 u
    | _ => mul c28 (add d v)
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
    (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 2)) (RExpr.sub (RExpr.var 1) (RExpr.var 3))) rfl

theorem target1_zk_cauchy_top_third_linear_and_polefree_curvesum :
    (∀ (d m : Nat), 3 * m ≤ d → 2 * d + 2 * m < 4 * (d - m) + 2) ∧
    (∀ {R : Type} [CRing R] (d u v : R),
      let k2 := sq (sub v d)
      let j1 := add (mul (ofNat 2) (mul d (mul v (add d v)))) (ofNat 28)
      let h0 := sub (mul (sq d) (sq v)) (mul (ofNat 28) (add d v))
      sub (sub (sq (sub (mul u v) (mul d (add u v))))
               (mul (ofNat 4) (mul (sq d) (mul u v))))
          (mul (ofNat 28) (add (add d u) v)) =
      add (sub (mul k2 (sq u)) (mul j1 u)) h0) := by
  refine And.intro zk_top_third_strict_linear_bound ?_
  intro R inst d u v
  exact polefree_curvesum_28_quadratic_u d u v (ofNat 28)

theorem polefree_curvesum_general_b {R : Type} [CRing R] (d u v b4 : R) :
    let k2 := sq (sub v d)
    let j1 := add (mul (ofNat 2) (mul d (mul v (add d v)))) b4
    let h0 := sub (mul (sq d) (sq v)) (mul b4 (add d v))
    sub (sub (sq (sub (mul u v) (mul d (add u v))))
             (mul (ofNat 4) (mul (sq d) (mul u v))))
        (mul b4 (add (add d u) v)) =
    add (sub (mul k2 (sq u)) (mul j1 u)) h0 :=
  polefree_curvesum_28_quadratic_u d u v b4

theorem target2_dif_fourier_involution_and_hqz_level1_norm {R : Type} [CRing R]
    (M idx v0 v1 r1 r2 : R) :
    let c1 := neg (add r1 r2)
    let c0 := mul r1 r2
    let alpha := v0
    let beta := add v1 (mul c1 v0)
    sub (sub (mul (ofNat 3) M) one) (sub (sub (mul (ofNat 3) M) one) idx) = idx ∧
    add (mul beta v1) (mul c0 (sq v0)) =
    mul (add (mul alpha r1) beta) (add (mul alpha r2) beta) := by
  dsimp only
  refine And.intro ?_ ?_
  · rw [← ofNat_one (R := R)]
    let env : Nat → R | 0 => M | _ => idx
    let eTop := RExpr.sub (RExpr.mul (RExpr.cNat 3) (RExpr.var 0)) (RExpr.cNat 1)
    exact ring_eq_of_norm env (RExpr.sub eTop (RExpr.sub eTop (RExpr.var 1))) (RExpr.var 1) rfl
  · let env : Nat → R | 0 => v0 | 1 => v1 | 2 => r1 | _ => r2
    let ev0 := RExpr.var 0
    let ev1 := RExpr.var 1
    let er1 := RExpr.var 2
    let er2 := RExpr.var 3
    let ec1 := RExpr.neg (RExpr.add er1 er2)
    let ec0 := RExpr.mul er1 er2
    let ebeta := RExpr.add ev1 (RExpr.mul ec1 ev0)
    let lhs := RExpr.add (RExpr.mul ebeta ev1) (RExpr.mul ec0 (RExpr.mul ev0 ev0))
    let rhs := RExpr.mul (RExpr.add (RExpr.mul ev0 er1) ebeta) (RExpr.add (RExpr.mul ev0 er2) ebeta)
    exact ring_eq_of_norm env lhs rhs rfl

theorem bez_bot_block {R : Type} [CRing R] (a1 a0 b1 b0 : R) (X Y : R) :
    sub (mul (add (mul a1 X) a0) (add (mul b1 Y) b0))
        (mul (add (mul a1 Y) a0) (add (mul b1 X) b0)) =
    mul (sub X Y) (sub (mul a1 b0) (mul a0 b1)) := by
  
  have h2 : sub (mul (mul a1 X) b0) (mul (mul a1 Y) b0) = mul (sub X Y) (mul a1 b0) := by
    let env : Nat → R | 0 => a1 | 1 => b0 | 2 => X | _ => Y
    exact ring_eq_of_norm env
      (RExpr.sub (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 1))
                 (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 3)) (RExpr.var 1)))
      (RExpr.mul (RExpr.sub (RExpr.var 2) (RExpr.var 3)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl
  have h3 : sub (mul (mul b1 X) a0) (mul (mul b1 Y) a0) = mul (sub X Y) (mul a0 b1) := by
    let env : Nat → R | 0 => a0 | 1 => b1 | 2 => X | _ => Y
    exact ring_eq_of_norm env
      (RExpr.sub (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 2)) (RExpr.var 0))
                 (RExpr.mul (RExpr.mul (RExpr.var 1) (RExpr.var 3)) (RExpr.var 0)))
      (RExpr.mul (RExpr.sub (RExpr.var 2) (RExpr.var 3)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) rfl
  have h4 : sub (mul (add (mul a1 X) a0) (add (mul b1 Y) b0))
                (mul (add (mul a1 Y) a0) (add (mul b1 X) b0)) =
            sub (sub (mul (mul a1 X) b0) (mul (mul a1 Y) b0))
                (sub (mul (mul b1 X) a0) (mul (mul b1 Y) a0)) := by
    
    have hxy : mul (mul a1 X) (mul b1 Y) = mul (mul a1 Y) (mul b1 X) := by
      let env : Nat → R | 0 => a1 | 1 => b1 | 2 => X | _ => Y
      exact ring_eq_of_norm env
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 3)) (RExpr.mul (RExpr.var 1) (RExpr.var 2))) rfl
    rw [right_distrib, right_distrib, left_distrib, left_distrib, left_distrib, left_distrib, hxy]
    let E1 := mul (mul a1 Y) (mul b1 X)
    let E2 := mul a0 b0
    have ha0X : mul a0 (mul b1 X) = mul (mul b1 X) a0 := mul_comm a0 (mul b1 X)
    have ha0Y : mul a0 (mul b1 Y) = mul (mul b1 Y) a0 := mul_comm a0 (mul b1 Y)
    rw [ha0X, ha0Y]
    let envA : Nat → R
      | 0 => add E1 E2
      | 1 => mul (mul a1 X) b0
      | 2 => mul (mul a1 Y) b0
      | _ => zero
    
    have hRearr : ∀ (e1 e2 A1 A2 B1 B2 : R),
        sub (add (add e1 A1) (add B2 e2)) (add (add e1 A2) (add B1 e2)) =
        sub (sub A1 A2) (sub B1 B2) := by
      intro e1 e2 A1 A2 B1 B2
      have hs1 : add (add e1 A1) (add B2 e2) = add (add e1 e2) (add A1 B2) := by
        let envS : Nat → R | 0 => e1 | 1 => e2 | 2 => A1 | _ => B2
        exact ring_eq_of_norm envS
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 2)) (RExpr.add (RExpr.var 3) (RExpr.var 1)))
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3))) rfl
      have hs2 : add (add e1 A2) (add B1 e2) = add (add e1 e2) (add A2 B1) := by
        let envS : Nat → R | 0 => e1 | 1 => e2 | 2 => A2 | _ => B1
        exact ring_eq_of_norm envS
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 2)) (RExpr.add (RExpr.var 3) (RExpr.var 1)))
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3))) rfl
      have hs3 : ∀ (E U V : R), sub (add E U) (add E V) = sub U V := by
        intro E U V
        let envS : Nat → R | 0 => E | 1 => U | _ => V
        exact ring_eq_of_norm envS
          (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 0) (RExpr.var 2)))
          (RExpr.sub (RExpr.var 1) (RExpr.var 2)) rfl
      rw [hs1, hs2, hs3 (add e1 e2)]
      let envS : Nat → R | 0 => A1 | 1 => A2 | 2 => B1 | _ => B2
      exact ring_eq_of_norm envS
        (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 3)) (RExpr.add (RExpr.var 1) (RExpr.var 2)))
        (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3))) rfl
    exact hRearr E1 E2 (mul (mul a1 X) b0) (mul (mul a1 Y) b0) (mul (mul b1 X) a0) (mul (mul b1 Y) a0)
  rw [h4, h2, h3]
  let envF : Nat → R | 0 => sub X Y | 1 => mul a1 b0 | _ => mul a0 b1
  exact ring_eq_of_norm envF
    (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 2)))
    (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.var 1) (RExpr.var 2))) rfl

theorem bez_top_block {R : Type} [CRing R] (a2 b2 X Y : R) :
    sub (mul (add (cube X) (mul a2 (sq X))) (add (cube Y) (mul b2 (sq Y))))
        (mul (add (cube Y) (mul a2 (sq Y))) (add (cube X) (mul b2 (sq X)))) =
    mul (sub X Y) (mul (sub b2 a2) (mul (sq X) (sq Y))) := by
  -- Both cubics in this block have a common square factor.
  have factor (t a : R) : add (cube t) (mul a (sq t)) = mul (add t a) (sq t) := by
    rw [right_distrib, mul_comm t (sq t)] <;> rfl
  have pair (a b x y : R) : mul (mul a x) (mul b y) = mul (mul a b) (mul x y) := by
    rw [mul_assoc a x, ← mul_assoc x b, mul_comm x b, mul_assoc b, ← mul_assoc]
  have linear := bez_bot_block one a2 one b2 X Y
  rw [one_mul, one_mul, one_mul, mul_one] at linear
  rw [factor X a2, factor Y b2, factor Y a2, factor X b2,
      pair _ _ (sq X) (sq Y), pair _ _ (sq Y) (sq X), mul_comm (sq Y) (sq X),
      ← mul_assoc (sub X Y), ← linear]
  unfold sub
  rw [right_distrib _ _ (mul (sq X) (sq Y)), neg_mul]


theorem bez_split_four_blocks {R : Type} [CRing R] (TX BX TY BY_ QTX QBX QTY QBY : R) :
    sub (mul (add TX BX) (add QTY QBY)) (mul (add TY BY_) (add QTX QBX)) =
    add (add (sub (mul TX QTY) (mul TY QTX))
             (sub (mul BX QBY) (mul BY_ QBX)))
        (sub (add (mul TX QBY) (mul BX QTY))
             (add (mul TY QBX) (mul BY_ QTX))) := by
  have hL : mul (add TX BX) (add QTY QBY) =
            add (add (mul TX QTY) (mul BX QBY)) (add (mul TX QBY) (mul BX QTY)) := by
    let env : Nat → R | 0 => TX | 1 => BX | 2 => QTY | _ => QBY
    exact ring_eq_of_norm env
      (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
                 (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 3)) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))) rfl
  have hR : mul (add TY BY_) (add QTX QBX) =
            add (add (mul TY QTX) (mul BY_ QBX)) (add (mul TY QBX) (mul BY_ QTX)) := by
    let env : Nat → R | 0 => TY | 1 => BY_ | 2 => QTX | _ => QBX
    exact ring_eq_of_norm env
      (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
                 (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 3)) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))) rfl
  have hSubAdd : ∀ (a1 a2 b1 b2 : R),
      sub (add a1 a2) (add b1 b2) = add (sub a1 b1) (sub a2 b2) := by
    intro a1 a2 b1 b2
    let env : Nat → R | 0 => a1 | 1 => a2 | 2 => b1 | _ => b2
    exact ring_eq_of_norm env
      (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
      (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 2)) (RExpr.sub (RExpr.var 1) (RExpr.var 3))) rfl
  rw [hL, hR, hSubAdd, hSubAdd]

theorem bez_cross_x3_term {R : Type} [CRing R] (b1 b0 a1 a0 X Y : R) :
    sub (add (mul (cube X) (add (mul b1 Y) b0))
             (mul (add (mul a1 X) a0) (cube Y)))
        (add (mul (cube Y) (add (mul b1 X) b0))
             (mul (add (mul a1 Y) a0) (cube X))) =
    mul (sub X Y)
        (add (mul (sub b0 a0) (add (add (sq X) (mul X Y)) (sq Y)))
             (mul (sub b1 a1) (mul (mul X Y) (add X Y)))) := by
  
  have hSplit : ∀ (X3 Y3 b1Y b0_ a1X a0_ b1X a1Y : R),
      sub (add (mul X3 (add b1Y b0_)) (mul (add a1X a0_) Y3))
          (add (mul Y3 (add b1X b0_)) (mul (add a1Y a0_) X3)) =
      add (sub (add (mul X3 b0_) (mul a0_ Y3)) (add (mul Y3 b0_) (mul a0_ X3)))
          (sub (add (mul X3 b1Y) (mul a1X Y3)) (add (mul Y3 b1X) (mul a1Y X3))) := by
    intro X3 Y3 b1Y b0_ a1X a0_ b1X a1Y
    rw [left_distrib X3, right_distrib a1X, left_distrib Y3, right_distrib a1Y]
    have h4 : ∀ (u1 u0 v1 v0 w1 w0 z1 z0 : R),
        sub (add (add u1 u0) (add v1 v0)) (add (add w1 w0) (add z1 z0)) =
        add (sub (add u0 v0) (add w0 z0)) (sub (add u1 v1) (add w1 z1)) := by
      intro u1 u0 v1 v0 w1 w0 z1 z0
      have hp1 : add (add u1 u0) (add v1 v0) = add (add u0 v0) (add u1 v1) := by
        let env : Nat → R | 0 => u1 | 1 => u0 | 2 => v1 | _ => v0
        exact ring_eq_of_norm env
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
          (RExpr.add (RExpr.add (RExpr.var 1) (RExpr.var 3)) (RExpr.add (RExpr.var 0) (RExpr.var 2))) rfl
      have hp2 : add (add w1 w0) (add z1 z0) = add (add w0 z0) (add w1 z1) := by
        let env : Nat → R | 0 => w1 | 1 => w0 | 2 => z1 | _ => z0
        exact ring_eq_of_norm env
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
          (RExpr.add (RExpr.add (RExpr.var 1) (RExpr.var 3)) (RExpr.add (RExpr.var 0) (RExpr.var 2))) rfl
      rw [hp1, hp2]
      let env : Nat → R | 0 => add u0 v0 | 1 => add u1 v1 | 2 => add w0 z0 | _ => add w1 z1
      exact ring_eq_of_norm env
        (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
        (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 2)) (RExpr.sub (RExpr.var 1) (RExpr.var 3))) rfl
    exact h4 _ _ _ _ _ _ _ _
  have h0 : sub (add (mul (cube X) b0) (mul a0 (cube Y)))
                (add (mul (cube Y) b0) (mul a0 (cube X))) =
            mul (sub X Y) (mul (sub b0 a0) (add (add (sq X) (mul X Y)) (sq Y))) := by
    have h0a : sub (add (mul (cube X) b0) (mul a0 (cube Y)))
                   (add (mul (cube Y) b0) (mul a0 (cube X))) =
               mul (sub b0 a0) (sub (cube X) (cube Y)) := by
      let env : Nat → R | 0 => b0 | 1 => a0 | 2 => cube X | _ => cube Y
      exact ring_eq_of_norm env
        (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 2) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
                   (RExpr.add (RExpr.mul (RExpr.var 3) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 2))))
        (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3))) rfl
    have h0b : sub (cube X) (cube Y) = mul (sub X Y) (add (add (sq X) (mul X Y)) (sq Y)) := by
      let env : Nat → R | 0 => X | _ => Y
      let eX := RExpr.var 0; let eY := RExpr.var 1
      let eX2 := RExpr.mul eX eX; let eY2 := RExpr.mul eY eY
      exact ring_eq_of_norm env
        (RExpr.sub (RExpr.mul eX2 eX) (RExpr.mul eY2 eY))
        (RExpr.mul (RExpr.sub eX eY) (RExpr.add (RExpr.add eX2 (RExpr.mul eX eY)) eY2)) rfl
    rw [h0a, h0b]
    let env : Nat → R | 0 => sub b0 a0 | 1 => sub X Y | _ => add (add (sq X) (mul X Y)) (sq Y)
    exact ring_eq_of_norm env
      (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
      (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 0) (RExpr.var 2))) rfl
  have h1 : sub (add (mul (cube X) (mul b1 Y)) (mul (mul a1 X) (cube Y)))
                (add (mul (cube Y) (mul b1 X)) (mul (mul a1 Y) (cube X))) =
            mul (sub X Y) (mul (sub b1 a1) (mul (mul X Y) (add X Y))) := by
    have h1a : sub (add (mul (cube X) (mul b1 Y)) (mul (mul a1 X) (cube Y)))
                   (add (mul (cube Y) (mul b1 X)) (mul (mul a1 Y) (cube X))) =
               mul (sub b1 a1) (sub (mul (cube X) Y) (mul X (cube Y))) := by
      have c1 : mul (cube X) (mul b1 Y) = mul b1 (mul (cube X) Y) := by
        let env : Nat → R | 0 => cube X | 1 => b1 | _ => Y
        exact ring_eq_of_norm env
          (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
          (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 0) (RExpr.var 2))) rfl
      have c2 : mul (cube Y) (mul b1 X) = mul b1 (mul X (cube Y)) := by
        let env : Nat → R | 0 => cube Y | 1 => b1 | _ => X
        exact ring_eq_of_norm env
          (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
          (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 2) (RExpr.var 0))) rfl
      have c3 : mul (mul a1 X) (cube Y) = mul a1 (mul X (cube Y)) := mul_assoc a1 X (cube Y)
      have c4 : mul (mul a1 Y) (cube X) = mul a1 (mul (cube X) Y) := by
        let env : Nat → R | 0 => a1 | 1 => Y | _ => cube X
        exact ring_eq_of_norm env
          (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
          (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 2) (RExpr.var 1))) rfl
      rw [c1, c2, c3, c4]
      let env : Nat → R | 0 => b1 | 1 => a1 | 2 => mul (cube X) Y | _ => mul X (cube Y)
      exact ring_eq_of_norm env
        (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))
                   (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 3)) (RExpr.mul (RExpr.var 1) (RExpr.var 2))))
        (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3))) rfl
    have h1b : sub (mul (cube X) Y) (mul X (cube Y)) = mul (sub X Y) (mul (mul X Y) (add X Y)) := by
      let env : Nat → R | 0 => X | _ => Y
      let eX := RExpr.var 0; let eY := RExpr.var 1
      let eX3 := RExpr.mul (RExpr.mul eX eX) eX; let eY3 := RExpr.mul (RExpr.mul eY eY) eY
      exact ring_eq_of_norm env
        (RExpr.sub (RExpr.mul eX3 eY) (RExpr.mul eX eY3))
        (RExpr.mul (RExpr.sub eX eY) (RExpr.mul (RExpr.mul eX eY) (RExpr.add eX eY))) rfl
    rw [h1a, h1b]
    let env : Nat → R | 0 => sub b1 a1 | 1 => sub X Y | _ => mul (mul X Y) (add X Y)
    exact ring_eq_of_norm env
      (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
      (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 0) (RExpr.var 2))) rfl
  rw [hSplit, h0, h1, ← left_distrib]

theorem bez_cross_x2_term {R : Type} [CRing R] (a2 b2 b1 b0 a1 a0 X Y : R) :
    sub (add (mul (mul a2 (sq X)) (add (mul b1 Y) b0))
             (mul (add (mul a1 X) a0) (mul b2 (sq Y))))
        (add (mul (mul a2 (sq Y)) (add (mul b1 X) b0))
             (mul (add (mul a1 Y) a0) (mul b2 (sq X)))) =
    mul (sub X Y)
        (add (mul (sub (mul a2 b0) (mul a0 b2)) (add X Y))
             (mul (sub (mul a2 b1) (mul a1 b2)) (mul X Y))) := by
  have hSplit : ∀ (A2X A2Y B2X B2Y b1Y b0_ a1X a0_ b1X a1Y : R),
      sub (add (mul A2X (add b1Y b0_)) (mul (add a1X a0_) B2Y))
          (add (mul A2Y (add b1X b0_)) (mul (add a1Y a0_) B2X)) =
      add (sub (add (mul A2X b0_) (mul a0_ B2Y)) (add (mul A2Y b0_) (mul a0_ B2X)))
          (sub (add (mul A2X b1Y) (mul a1X B2Y)) (add (mul A2Y b1X) (mul a1Y B2X))) := by
    intro A2X A2Y B2X B2Y b1Y b0_ a1X a0_ b1X a1Y
    rw [left_distrib A2X, right_distrib a1X, left_distrib A2Y, right_distrib a1Y]
    have hp : ∀ (u1 u0 v1 v0 w1 w0 z1 z0 : R),
        sub (add (add u1 u0) (add v1 v0)) (add (add w1 w0) (add z1 z0)) =
        add (sub (add u0 v0) (add w0 z0)) (sub (add u1 v1) (add w1 z1)) := by
      intro u1 u0 v1 v0 w1 w0 z1 z0
      have hp1 : add (add u1 u0) (add v1 v0) = add (add u0 v0) (add u1 v1) := by
        let env : Nat → R | 0 => u1 | 1 => u0 | 2 => v1 | _ => v0
        exact ring_eq_of_norm env
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
          (RExpr.add (RExpr.add (RExpr.var 1) (RExpr.var 3)) (RExpr.add (RExpr.var 0) (RExpr.var 2))) rfl
      have hp2 : add (add w1 w0) (add z1 z0) = add (add w0 z0) (add w1 z1) := by
        let env : Nat → R | 0 => w1 | 1 => w0 | 2 => z1 | _ => z0
        exact ring_eq_of_norm env
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
          (RExpr.add (RExpr.add (RExpr.var 1) (RExpr.var 3)) (RExpr.add (RExpr.var 0) (RExpr.var 2))) rfl
      rw [hp1, hp2]
      let env : Nat → R | 0 => add u0 v0 | 1 => add u1 v1 | 2 => add w0 z0 | _ => add w1 z1
      exact ring_eq_of_norm env
        (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
        (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 2)) (RExpr.sub (RExpr.var 1) (RExpr.var 3))) rfl
    exact hp _ _ _ _ _ _ _ _
  have h0 : sub (add (mul (mul a2 (sq X)) b0) (mul a0 (mul b2 (sq Y))))
                (add (mul (mul a2 (sq Y)) b0) (mul a0 (mul b2 (sq X)))) =
            mul (sub X Y) (mul (sub (mul a2 b0) (mul a0 b2)) (add X Y)) := by
    have hc1 : mul (mul a2 (sq X)) b0 = mul (mul a2 b0) (sq X) := by
      let env : Nat → R | 0 => a2 | 1 => sq X | _ => b0
      exact ring_eq_of_norm env
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 1)) rfl
    have hc2 : mul (mul a2 (sq Y)) b0 = mul (mul a2 b0) (sq Y) := by
      let env : Nat → R | 0 => a2 | 1 => sq Y | _ => b0
      exact ring_eq_of_norm env
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 1)) rfl
    rw [hc1, hc2, ← mul_assoc a0 b2 (sq Y), ← mul_assoc a0 b2 (sq X)]
    let env : Nat → R | 0 => mul a2 b0 | 1 => mul a0 b2 | 2 => X | _ => Y
    let eX := RExpr.var 2; let eY := RExpr.var 3
    exact ring_eq_of_norm env
      (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.mul eX eX))
                            (RExpr.mul (RExpr.var 1) (RExpr.mul eY eY)))
                 (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.mul eY eY))
                            (RExpr.mul (RExpr.var 1) (RExpr.mul eX eX))))
      (RExpr.mul (RExpr.sub eX eY)
                 (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.add eX eY))) rfl
  have h1 : sub (add (mul (mul a2 (sq X)) (mul b1 Y)) (mul (mul a1 X) (mul b2 (sq Y))))
                (add (mul (mul a2 (sq Y)) (mul b1 X)) (mul (mul a1 Y) (mul b2 (sq X)))) =
            mul (sub X Y) (mul (sub (mul a2 b1) (mul a1 b2)) (mul X Y)) := by
    have hd1 : mul (mul a2 (sq X)) (mul b1 Y) = mul (mul a2 b1) (mul (sq X) Y) := by
      let env : Nat → R | 0 => a2 | 1 => sq X | 2 => b1 | _ => Y
      exact ring_eq_of_norm env
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 3)))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3))) rfl
    have hd2 : mul (mul a2 (sq Y)) (mul b1 X) = mul (mul a2 b1) (mul (sq Y) X) := by
      let env : Nat → R | 0 => a2 | 1 => sq Y | 2 => b1 | _ => X
      exact ring_eq_of_norm env
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 3)))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3))) rfl
    have hd3 : mul (mul a1 X) (mul b2 (sq Y)) = mul (mul a1 b2) (mul X (sq Y)) := by
      let env : Nat → R | 0 => a1 | 1 => X | 2 => b2 | _ => sq Y
      exact ring_eq_of_norm env
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 3)))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3))) rfl
    have hd4 : mul (mul a1 Y) (mul b2 (sq X)) = mul (mul a1 b2) (mul Y (sq X)) := by
      let env : Nat → R | 0 => a1 | 1 => Y | 2 => b2 | _ => sq X
      exact ring_eq_of_norm env
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 3)))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3))) rfl
    rw [hd1, hd2, hd3, hd4]
    let env : Nat → R | 0 => mul a2 b1 | 1 => mul a1 b2 | 2 => X | _ => Y
    let eX := RExpr.var 2; let eY := RExpr.var 3
    let eX2 := RExpr.mul eX eX; let eY2 := RExpr.mul eY eY
    exact ring_eq_of_norm env
      (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.mul eX2 eY))
                            (RExpr.mul (RExpr.var 1) (RExpr.mul eX eY2)))
                 (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.mul eY2 eX))
                            (RExpr.mul (RExpr.var 1) (RExpr.mul eY eX2))))
      (RExpr.mul (RExpr.sub eX eY)
                 (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.mul eX eY))) rfl
  rw [hSplit, h0, h1, ← left_distrib]

theorem target3_division_free_cubic_bezoutian_identity {R : Type} [CRing R]
    (a2 a1 a0 b2 b1 b0 X Y : R) :
    let P_X := add (add (add (cube X) (mul a2 (sq X))) (mul a1 X)) a0
    let P_Y := add (add (add (cube Y) (mul a2 (sq Y))) (mul a1 Y)) a0
    let Q_X := add (add (add (cube X) (mul b2 (sq X))) (mul b1 X)) b0
    let Q_Y := add (add (add (cube Y) (mul b2 (sq Y))) (mul b1 Y)) b0
    let B00 := sub (mul a1 b0) (mul a0 b1)
    let B01 := sub (mul a2 b0) (mul a0 b2)
    let B02 := sub b0 a0
    let B11 := add (sub (mul a2 b1) (mul a1 b2)) B02
    let B12 := sub b1 a1
    let B22 := sub b2 a2
    let bezXY :=
      add (add (add B00 (mul B01 (add X Y)))
               (add (mul B02 (add (sq X) (sq Y))) (mul B11 (mul X Y))))
          (add (mul B12 (mul (mul X Y) (add X Y)))
               (mul B22 (mul (sq X) (sq Y))))
    mul (sub X Y) bezXY = sub (mul P_X Q_Y) (mul P_Y Q_X) := by
  dsimp only
  rw [add_assoc (add (cube X) (mul a2 (sq X))) (mul a1 X) a0,
      add_assoc (add (cube Y) (mul a2 (sq Y))) (mul a1 Y) a0,
      add_assoc (add (cube X) (mul b2 (sq X))) (mul b1 X) b0,
      add_assoc (add (cube Y) (mul b2 (sq Y))) (mul b1 Y) b0,
      bez_split_four_blocks,
      bez_top_block a2 b2 X Y,
      bez_bot_block a1 a0 b1 b0 X Y]
  have hCrossSplit : ∀ (X3 A2X BX Y3 A2Y BY_ B2X B2Y QBX QBY : R),
      sub (add (mul (add X3 A2X) QBY) (mul BX (add Y3 B2Y)))
          (add (mul (add Y3 A2Y) QBX) (mul BY_ (add X3 B2X))) =
      add (sub (add (mul X3 QBY) (mul BX Y3)) (add (mul Y3 QBX) (mul BY_ X3)))
          (sub (add (mul A2X QBY) (mul BX B2Y)) (add (mul A2Y QBX) (mul BY_ B2X))) := by
    intro X3 A2X BX Y3 A2Y BY_ B2X B2Y QBX QBY
    rw [right_distrib X3, left_distrib BX, right_distrib Y3, left_distrib BY_]
    have hp : ∀ (u1 u2 v1 v2 w1 w2 z1 z2 : R),
        sub (add (add u1 u2) (add v1 v2)) (add (add w1 w2) (add z1 z2)) =
        add (sub (add u1 v1) (add w1 z1)) (sub (add u2 v2) (add w2 z2)) := by
      intro u1 u2 v1 v2 w1 w2 z1 z2
      have hp1 : add (add u1 u2) (add v1 v2) = add (add u1 v1) (add u2 v2) := by
        let env : Nat → R | 0 => u1 | 1 => u2 | 2 => v1 | _ => v2
        exact ring_eq_of_norm env
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 2)) (RExpr.add (RExpr.var 1) (RExpr.var 3))) rfl
      have hp2 : add (add w1 w2) (add z1 z2) = add (add w1 z1) (add w2 z2) := by
        let env : Nat → R | 0 => w1 | 1 => w2 | 2 => z1 | _ => z2
        exact ring_eq_of_norm env
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
          (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 2)) (RExpr.add (RExpr.var 1) (RExpr.var 3))) rfl
      rw [hp1, hp2]
      let env : Nat → R | 0 => add u1 v1 | 1 => add u2 v2 | 2 => add w1 z1 | _ => add w2 z2
      exact ring_eq_of_norm env
        (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
        (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 2)) (RExpr.sub (RExpr.var 1) (RExpr.var 3))) rfl
    exact hp _ _ _ _ _ _ _ _
  rw [hCrossSplit, bez_cross_x3_term b1 b0 a1 a0 X Y, bez_cross_x2_term a2 b2 b1 b0 a1 a0 X Y,
      ← left_distrib, ← left_distrib, ← left_distrib]
  apply congrArg (mul (sub X Y))

  have hMid : ∀ (B02 D12 S2 XY : R),
      add (mul B02 S2) (mul (add D12 B02) XY) =
      add (mul B02 (add S2 XY)) (mul D12 XY) := by
    intro B02 D12 S2 XY
    let env : Nat → R | 0 => B02 | 1 => D12 | 2 => S2 | _ => XY
    exact ring_eq_of_norm env
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2))
                 (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.var 0)) (RExpr.var 3)))
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
                 (RExpr.mul (RExpr.var 1) (RExpr.var 3))) rfl
  have hS2 : add (add (sq X) (mul X Y)) (sq Y) = add (add (sq X) (sq Y)) (mul X Y) := by
    let env : Nat → R | 0 => sq X | 1 => mul X Y | _ => sq Y
    exact ring_eq_of_norm env
      (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
      (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 2)) (RExpr.var 1)) rfl
  rw [hMid (sub b0 a0) (sub (mul a2 b1) (mul a1 b2)) (add (sq X) (sq Y)) (mul X Y), hS2]
  
  have hPerm6 : ∀ (t0 t1 t2 t3 t4 t5 : R),
      add (add (add t0 t1) (add t2 t3)) (add t4 t5) =
      add (add t5 t0) (add (add t2 t4) (add t1 t3)) := by
    intro t0 t1 t2 t3 t4 t5
    rw [add_swap_mid t0 t1 t2 t3, ← add_assoc _ t4 t5, add_comm _ t5,
        add_assoc (add t0 t2) (add t1 t3) t4, add_comm (add t1 t3) t4,
        ← add_assoc (add t0 t2) t4, add_assoc t0 t2 t4,
        add_assoc t0 (add t2 t4), ← add_assoc t5 t0]
  exact hPerm6 _ _ _ _ _ _

theorem target4_ritt_chebyshev_semigroup_and_commutation_defect {R : Type} [CRing R]
    (x z : R) :
    let T2 := fun t : R => sub (sq t) (ofNat 2)
    let T3 := fun t : R => sub (cube t) (mul (ofNat 3) t)
    T2 (T3 x) = T3 (T2 x) ∧
    sub (sq (add (sq z) one)) (mul (ofNat 2) (sq z)) = add (sq (sq z)) one := by
  dsimp only
  refine And.intro ?_ ?_
  · let env : Nat → R | _ => x
    let ex := RExpr.var 0
    let eT2 (t : RExpr) := RExpr.sub (RExpr.mul t t) (RExpr.cNat 2)
    let eT3 (t : RExpr) := RExpr.sub (RExpr.mul (RExpr.mul t t) t) (RExpr.mul (RExpr.cNat 3) t)
    exact ring_eq_of_norm env (eT2 (eT3 ex)) (eT3 (eT2 ex)) rfl
  · rw [← ofNat_one (R := R)]
    let env : Nat → R | _ => z
    let ez2 := RExpr.mul (RExpr.var 0) (RExpr.var 0)
    let ez2p1 := RExpr.add ez2 (RExpr.cNat 1)
    exact ring_eq_of_norm env
      (RExpr.sub (RExpr.mul ez2p1 ez2p1) (RExpr.mul (RExpr.cNat 2) ez2))
      (RExpr.add (RExpr.mul ez2 ez2) (RExpr.cNat 1)) rfl

theorem ritt_quadratic_commutation_defect_at_origin {R : Type} [CRing R] (c : R) :
    let Gc := fun t : R => add (sq t) c
    let T3 := fun t : R => sub (cube t) (mul (ofNat 3) t)
    sub (Gc (T3 zero)) (T3 (Gc zero)) = neg (mul c (sub (sq c) (ofNat 4))) := by
  dsimp only
  have hz3 : sub (cube (zero : R)) (mul (ofNat 3) zero) = zero := by
    unfold cube; rw [mul_zero, mul_zero, sub_zero]
  have hgc0 : add (sq (zero : R)) c = c := by
    unfold sq; rw [mul_zero, zero_add]
  rw [hz3, hgc0]
  let env : Nat → R | _ => c
  let ec := RExpr.var 0
  exact ring_eq_of_norm env
    (RExpr.sub ec (RExpr.sub (RExpr.mul (RExpr.mul ec ec) ec) (RExpr.mul (RExpr.cNat 3) ec)))
    (RExpr.neg (RExpr.mul ec (RExpr.sub (RExpr.mul ec ec) (RExpr.cNat 4)))) rfl

theorem three_mul_quartic_coeff1_identity {R : Type} [CRing R] (a1 a0 b1 b0 : R) :
    let m0 := mul a0 b0
    let m1 := mul a1 b1
    let m2 := mul (add a1 a0) (add b1 b0)
    sub (sub m2 m0) m1 = add (mul a1 b0) (mul a0 b1) := by
  let env : Nat → R | 0 => a1 | 1 => a0 | 2 => b1 | _ => b0
  let ea1 := RExpr.var 0; let ea0 := RExpr.var 1; let eb1 := RExpr.var 2; let eb0 := RExpr.var 3
  let em0 := RExpr.mul ea0 eb0
  let em1 := RExpr.mul ea1 eb1
  let em2 := RExpr.mul (RExpr.add ea1 ea0) (RExpr.add eb1 eb0)
  exact ring_eq_of_norm env (RExpr.sub (RExpr.sub em2 em0) em1)
                            (RExpr.add (RExpr.mul ea1 eb0) (RExpr.mul ea0 eb1)) rfl

theorem monic_quad_product_by_X {R : Type} [CRing R] (X a1 a0 b1 b0 : R) :
    mul (add (add (sq X) (mul a1 X)) a0) (add (add (sq X) (mul b1 X)) b0) =
    add (add (add (add (sq (sq X)) (mul (add a1 b1) (cube X)))
                  (mul (add (add a0 b0) (mul a1 b1)) (sq X)))
             (mul (add (mul a1 b0) (mul a0 b1)) X))
        (mul a0 b0) := by
  
  have hTop : ∀ (X2 La Lb : R),
      mul (add X2 La) (add X2 Lb) = add (add (sq X2) (mul (add La Lb) X2)) (mul La Lb) := by
    intro X2 La Lb
    let env : Nat → R | 0 => X2 | 1 => La | _ => Lb
    exact ring_eq_of_norm env
      (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 0) (RExpr.var 2)))
      (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0))
                            (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.var 2)) (RExpr.var 0)))
                 (RExpr.mul (RExpr.var 1) (RExpr.var 2))) rfl
  have hLinSum : mul (add (add (mul a1 X) a0) (add (mul b1 X) b0)) (sq X) =
                 add (mul (add a1 b1) (cube X)) (mul (add a0 b0) (sq X)) := by
    have hs : add (add (mul a1 X) a0) (add (mul b1 X) b0) =
              add (mul (add a1 b1) X) (add a0 b0) := by
      let env : Nat → R | 0 => a1 | 1 => b1 | 2 => X | _ => add a0 b0
      rw [add_swap_mid (mul a1 X) a0 (mul b1 X) b0]
      exact ring_eq_of_norm env
        (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
                   (RExpr.var 3))
        (RExpr.add (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2)) (RExpr.var 3)) rfl
    rw [hs]
    let env : Nat → R | 0 => add a1 b1 | 1 => add a0 b0 | _ => X
    let eX := RExpr.var 2; let eX2 := RExpr.mul eX eX
    exact ring_eq_of_norm env
      (RExpr.mul (RExpr.add (RExpr.mul (RExpr.var 0) eX) (RExpr.var 1)) eX2)
      (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.mul eX2 eX)) (RExpr.mul (RExpr.var 1) eX2)) rfl
  have hLinProd : mul (add (mul a1 X) a0) (add (mul b1 X) b0) =
                  add (add (mul (mul a1 b1) (sq X)) (mul (add (mul a1 b0) (mul a0 b1)) X)) (mul a0 b0) := by
    have hp1 : mul (mul a1 X) (mul b1 X) = mul (mul a1 b1) (sq X) := by
      let env : Nat → R | 0 => a1 | 1 => b1 | _ => X
      exact ring_eq_of_norm env
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))
        (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 2) (RExpr.var 2))) rfl
    have hp2 : add (mul (mul a1 X) b0) (mul a0 (mul b1 X)) = mul (add (mul a1 b0) (mul a0 b1)) X := by
      have hc1 : mul (mul a1 X) b0 = mul (mul a1 b0) X := by
        let env : Nat → R | 0 => a1 | 1 => X | _ => b0
        exact ring_eq_of_norm env
          (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
          (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.var 1)) rfl
      rw [hc1, ← mul_assoc a0 b1 X, ← right_distrib]
    rw [right_distrib, left_distrib, left_distrib, hp1,
        add_assoc (mul (mul a1 b1) (sq X)) (mul (mul a1 X) b0),
        ← add_assoc (mul (mul a1 X) b0) (mul a0 (mul b1 X)) (mul a0 b0),
        hp2, ← add_assoc]
  rw [add_assoc (sq X) (mul a1 X) a0, add_assoc (sq X) (mul b1 X) b0,
      hTop (sq X) (add (mul a1 X) a0) (add (mul b1 X) b0),
      hLinSum, hLinProd]
  
  have hComb : ∀ (X4 C3X3 S0 A1B1 X2 C1X C0 : R),
      add (add X4 (add C3X3 (mul S0 X2))) (add (add (mul A1B1 X2) C1X) C0) =
      add (add (add (add X4 C3X3) (mul (add S0 A1B1) X2)) C1X) C0 := by
    intro X4 C3X3 S0 A1B1 X2 C1X C0
    rw [← add_assoc X4 C3X3 (mul S0 X2),
        ← add_assoc (add (add X4 C3X3) (mul S0 X2)) (add (mul A1B1 X2) C1X) C0,
        ← add_assoc (add (add X4 C3X3) (mul S0 X2)) (mul A1B1 X2) C1X,
        add_assoc (add X4 C3X3) (mul S0 X2) (mul A1B1 X2),
        ← right_distrib S0 A1B1 X2]
  exact hComb _ _ _ _ _ _ _

theorem target5_three_mul_quartic_merge_and_four_mul_res22 {R : Type} [CRing R]
    (X a1 a0 b1 b0 : R) :
    let m0 := mul a0 b0
    let m1 := mul a1 b1
    let m2 := mul (add a1 a0) (add b1 b0)
    let c3 := add a1 b1
    let c2 := add (add a0 b0) m1
    let c1 := sub (sub m2 m0) m1
    let c0 := m0
    let p1 := mul a0 b1
    let p2 := mul a1 b0
    let p3 := mul (sub a1 b1) (sub p1 p2)
    let p4 := sq (sub a0 b0)
    mul (add (add (sq X) (mul a1 X)) a0) (add (add (sq X) (mul b1 X)) b0) =
      add (add (add (add (sq (sq X)) (mul c3 (cube X))) (mul c2 (sq X))) (mul c1 X)) c0 ∧
    sub p4 p3 = sub (sq (sub a0 b0)) (mul (sub a1 b1) (sub (mul a0 b1) (mul a1 b0))) := by
  dsimp only
  refine And.intro ?_ rfl
  rw [three_mul_quartic_coeff1_identity a1 a0 b1 b0]
  exact monic_quad_product_by_X X a1 a0 b1 b0

theorem babybear_and_goldilocks_ntt_field_certificates :
    15 * (2 ^ 27) + 1 = 2013265921 ∧
    (2013265921 - 1) % (2 ^ 27) = 0 ∧
    (2 ^ 64 - 2 ^ 32 + 1 - 1) % (2 ^ 32) = 0 := by decide

theorem zk_nonnative_ec_witness_column_collapse_table :
    3 * 42 ≤ 128 ∧ 128 - 42 = 86 ∧ 2 * 128 + 1 = 257 ∧
    3 * 64 ≤ 192 ∧ 192 - 64 = 128 ∧ 2 * 192 + 1 = 385 := by decide

theorem cubic_bezoutian_entries_exact_plucker_syzygy {R : Type} [CRing R]
    (a2 a1 a0 b2 b1 b0 : R) :
    let B00 := sub (mul a1 b0) (mul a0 b1)
    let B01 := sub (mul a2 b0) (mul a0 b2)
    let B02 := sub b0 a0
    let D12 := sub (mul a2 b1) (mul a1 b2)
    let B12 := sub b1 a1
    let B22 := sub b2 a2
    add (sub (mul B02 D12) (mul B12 B01)) (mul B22 B00) = zero := by
  
  dsimp only
  have hRow : ∀ (u0 u1 u2 v0 v1 v2 : R),
      add (sub (mul u0 (sub (mul u2 v1) (mul u1 v2)))
               (mul u1 (sub (mul u2 v0) (mul u0 v2))))
          (mul u2 (sub (mul u1 v0) (mul u0 v1))) = zero := by
    intro u0 u1 u2 v0 v1 v2
    have hm1 : mul u0 (sub (mul u2 v1) (mul u1 v2)) =
               sub (mul (mul u0 u2) v1) (mul (mul u0 u1) v2) := by
      let env : Nat → R | 0 => u0 | 1 => u1 | 2 => u2 | _ => v1
      
      clear env
      have p1 : mul u0 (mul u2 v1) = mul (mul u0 u2) v1 := Eq.symm (mul_assoc u0 u2 v1)
      have p2 : mul u0 (mul u1 v2) = mul (mul u0 u1) v2 := Eq.symm (mul_assoc u0 u1 v2)
      unfold sub; rw [left_distrib, mul_neg, p1, p2]
    have hm2 : mul u1 (sub (mul u2 v0) (mul u0 v2)) =
               sub (mul (mul u1 u2) v0) (mul (mul u0 u1) v2) := by
      have p1 : mul u1 (mul u2 v0) = mul (mul u1 u2) v0 := Eq.symm (mul_assoc u1 u2 v0)
      have p2 : mul u1 (mul u0 v2) = mul (mul u0 u1) v2 := by
        rw [← mul_assoc u1 u0 v2, mul_comm u1 u0]
      unfold sub; rw [left_distrib, mul_neg, p1, p2]
    have hm3 : mul u2 (sub (mul u1 v0) (mul u0 v1)) =
               sub (mul (mul u1 u2) v0) (mul (mul u0 u2) v1) := by
      have p1 : mul u2 (mul u1 v0) = mul (mul u1 u2) v0 := by
        rw [← mul_assoc u2 u1 v0, mul_comm u2 u1]
      have p2 : mul u2 (mul u0 v1) = mul (mul u0 u2) v1 := by
        rw [← mul_assoc u2 u0 v1, mul_comm u2 u0]
      unfold sub; rw [left_distrib, mul_neg, p1, p2]
    rw [hm1, hm2, hm3]
    let env : Nat → R
      | 0 => mul (mul u0 u2) v1
      | 1 => mul (mul u0 u1) v2
      | _ => mul (mul u1 u2) v0
    exact ring_eq_of_norm env
      (RExpr.add (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1))
                            (RExpr.sub (RExpr.var 2) (RExpr.var 1)))
                 (RExpr.sub (RExpr.var 2) (RExpr.var 0)))
      (RExpr.cNat 0) rfl
  have ha : add (sub (mul a0 (sub (mul a2 b1) (mul a1 b2)))
                     (mul a1 (sub (mul a2 b0) (mul a0 b2))))
                (mul a2 (sub (mul a1 b0) (mul a0 b1))) = zero := hRow a0 a1 a2 b0 b1 b2
  have hb : add (sub (mul b0 (sub (mul a2 b1) (mul a1 b2)))
                     (mul b1 (sub (mul a2 b0) (mul a0 b2))))
                (mul b2 (sub (mul a1 b0) (mul a0 b1))) = zero := by
    have hb_neg := hRow b0 b1 b2 a0 a1 a2
    have hFlip : ∀ (x y : R), sub x y = neg (sub y x) := by
      intro x y
      let env : Nat → R | 0 => x | _ => y
      exact ring_eq_of_norm env (RExpr.sub (RExpr.var 0) (RExpr.var 1))
                                (RExpr.neg (RExpr.sub (RExpr.var 1) (RExpr.var 0))) rfl
    rw [hFlip (mul b2 a1) (mul b1 a2), mul_comm b2 a1, mul_comm b1 a2,
        hFlip (mul b2 a0) (mul b0 a2), mul_comm b2 a0, mul_comm b0 a2,
        hFlip (mul b1 a0) (mul b0 a1), mul_comm b1 a0, mul_comm b0 a1,
        mul_neg, mul_neg, mul_neg] at hb_neg
    have hNegZero : ∀ (z : R), neg z = zero → z = zero := by
      intro z hz
      have h1 := congrArg neg hz
      rw [neg_neg, neg_zero] at h1
      exact h1
    apply hNegZero
    have hPullNeg : ∀ (p q r : R),
        neg (add (sub p q) r) = add (sub (neg p) (neg q)) (neg r) := by
      intro p q r
      let env : Nat → R | 0 => p | 1 => q | _ => r
      exact ring_eq_of_norm env
        (RExpr.neg (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2)))
        (RExpr.add (RExpr.sub (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 1))) (RExpr.neg (RExpr.var 2))) rfl
    rw [hPullNeg]
    exact hb_neg
  have hDiffRows : ∀ (b0_ a0_ b1_ a1_ b2_ a2_ d12 b01 b00 : R),
      add (sub (mul (sub b0_ a0_) d12) (mul (sub b1_ a1_) b01)) (mul (sub b2_ a2_) b00) =
      sub (add (sub (mul b0_ d12) (mul b1_ b01)) (mul b2_ b00))
          (add (sub (mul a0_ d12) (mul a1_ b01)) (mul a2_ b00)) := by
    intro b0_ a0_ b1_ a1_ b2_ a2_ d12 b01 b00
    have hsm : ∀ (u v w : R), mul (sub u v) w = sub (mul u w) (mul v w) := by
      intro u v w; unfold sub; rw [right_distrib, neg_mul]
    rw [hsm, hsm, hsm]
    have h3s : ∀ (p1 p2 q1 q2 r1 r2 : R),
        add (sub (sub p1 p2) (sub q1 q2)) (sub r1 r2) =
        sub (add (sub p1 q1) r1) (add (sub p2 q2) r2) := by
      intro p1 p2 q1 q2 r1 r2
      have h2s : sub (sub p1 p2) (sub q1 q2) = sub (sub p1 q1) (sub p2 q2) := by
        let env : Nat → R | 0 => p1 | 1 => p2 | 2 => q1 | _ => q2
        exact ring_eq_of_norm env
          (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
          (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 2)) (RExpr.sub (RExpr.var 1) (RExpr.var 3))) rfl
      rw [h2s]
      let env : Nat → R | 0 => sub p1 q1 | 1 => sub p2 q2 | 2 => r1 | _ => r2
      exact ring_eq_of_norm env
        (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
        (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 2)) (RExpr.add (RExpr.var 1) (RExpr.var 3))) rfl
    exact h3s _ _ _ _ _ _
  rw [hDiffRows, hb, ha, sub_zero]


/-
  Bilinear substitution lower bound. Reduce a universal separated circuit to F2.
  In coordinates (D12, B01, B00), all signs disappear. We even permit an
  arbitrary decoder on the measured product bits. No restriction on fanout.
-/
namespace MinorBound

structure Vec where
  i : Bool
  j : Bool
  k : Bool

def origin : Vec := ⟨false, false, false⟩
def firstAxis : Vec := ⟨true, false, false⟩
def secondAxis : Vec := ⟨false, true, false⟩

def plus (x y : Vec) : Vec :=
  ⟨Bool.xor x.i y.i, Bool.xor x.j y.j, Bool.xor x.k y.k⟩

def dot (a x : Vec) : Bool :=
  Bool.xor (a.i && x.i) (Bool.xor (a.j && x.j) (a.k && x.k))

def minors (x y : Vec) : Vec :=
  ⟨Bool.xor (x.k && y.j) (x.j && y.k),
   Bool.xor (x.k && y.i) (x.i && y.k),
   Bool.xor (x.j && y.i) (x.i && y.j)⟩

theorem dot_origin (a : Vec) : dot a origin = false := by
  cases a with
  | mk i j k => cases i <;> cases j <;> cases k <;> rfl

theorem distribute_bit (a b c : Bool) :
    (a && Bool.xor b c) = Bool.xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem shuffle_bits (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) =
    Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem dot_plus (a x y : Vec) :
    dot a (plus x y) = Bool.xor (dot a x) (dot a y) := by
  change Bool.xor (a.i && Bool.xor x.i y.i)
    (Bool.xor (a.j && Bool.xor x.j y.j) (a.k && Bool.xor x.k y.k)) = _
  rw [distribute_bit, distribute_bit, distribute_bit,
      shuffle_bits (a.j && x.j) (a.j && y.j), shuffle_bits] <;> rfl

theorem interchange_bits (a b c d : Bool) :
    Bool.xor (a && b) (c && d) = Bool.xor (d && c) (b && a) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem minors_symmetric (x y : Vec) : minors x y = minors y x := by
  unfold minors
  rw [interchange_bits x.k y.j, interchange_bits x.k y.i, interchange_bits x.j y.i]

/-- Distinct nonzero vectors over F2 cannot be proportional. -/
theorem minors_kernel (x y : Vec) (hx : x ≠ origin) (hy : y ≠ origin)
    (h : minors x y = origin) : x = y := by
  cases x with
  | mk i j k =>
    cases y with
    | mk u v w =>
      cases i <;> cases j <;> cases k <;> cases u <;> cases v <;> cases w <;>
        first | rfl | exact False.elim (hx rfl) | exact False.elim (hy rfl) | exact nomatch h

def perpendicular (x : Vec) : Vec :=
  bif x.i || x.j then ⟨x.j, x.i, false⟩ else firstAxis

def intersection (a b : Vec) : Vec :=
  let t := minors a b
  bif t.i || t.j || t.k then t
  else bif a.i || a.j || a.k then perpendicular a else perpendicular b

/-- The construction handles zero or repeated forms as well. -/
theorem common_null (a b : Vec) :
    ∃ x : Vec, x ≠ origin ∧ dot a x = false ∧ dot b x = false := by
  refine ⟨intersection a b, ?_⟩
  cases a with
  | mk i j k =>
    cases b with
    | mk u v w =>
      cases i <;> cases j <;> cases k <;> cases u <;> cases v <;> cases w <;>
        exact ⟨(by intro h; exact nomatch h), rfl, rfl⟩

def hit (a p x y : Vec) : Bool := dot a x && dot p y

def Covers (a b c d p q r s : Vec) : Prop :=
  ∀ x y : Vec,
    (dot a x = false ∨ dot p y = false) →
    (dot b x = false ∨ dot q y = false) →
    (dot c x = false ∨ dot r y = false) →
    (dot d x = false ∨ dot s y = false) → minors x y = origin

variable {a b c d p q r s : Vec}

theorem hit_zero {u v x y : Vec} (h : dot u x = false ∨ dot v y = false) :
    hit u v x y = false := by
  unfold hit
  cases h with
  | inl hu => rw [hu] <;> rfl
  | inr hv => rw [hv] <;> cases dot u x <;> rfl

theorem hit_origin (u v : Vec) : hit u v origin origin = false :=
  hit_zero (Or.inl (dot_origin u))

theorem decoder_cover (f : Bool → Bool → Bool → Bool → Vec)
    (works : ∀ x y, minors x y =
      f (hit a p x y) (hit b q x y) (hit c r x y) (hit d s x y)) :
    Covers a b c d p q r s := by
  have ho := works origin origin
  rw [hit_origin, hit_origin, hit_origin, hit_origin] at ho
  intro x y h1 h2 h3 h4
  rw [works x y, hit_zero h1, hit_zero h2, hit_zero h3, hit_zero h4, ← ho] <;> rfl

theorem cover_swap23 (h : Covers a b c d p q r s) : Covers a c b d p r q s :=
  fun x y h1 h3 h2 h4 => h x y h1 h2 h3 h4

theorem cover_swap34 (h : Covers a b c d p q r s) : Covers a b d c p q s r :=
  fun x y h1 h2 h4 h3 => h x y h1 h2 h3 h4

theorem cover_cycle (h : Covers a b c d p q r s) : Covers b c d a q r s p :=
  fun x y h2 h3 h4 h1 => h x y h1 h2 h3 h4

theorem reverse_or {P Q : Prop} (h : P ∨ Q) : Q ∨ P := Or.elim h Or.inr Or.inl

theorem cover_transpose (h : Covers a b c d p q r s) : Covers p q r s a b c d := by
  intro x y h1 h2 h3 h4
  rw [minors_symmetric]
  exact h y x (reverse_or h1) (reverse_or h2) (reverse_or h3) (reverse_or h4)

theorem no_null_four (h : Covers a b c d p q r s) (x : Vec) (hx : x ≠ origin)
    (ha : dot a x = false) (hb : dot b x = false)
    (hc : dot c x = false) (hd : dot d x = false) : False := by
  have allY : ∀ y, minors x y = origin :=
    fun y => h x y (Or.inl ha) (Or.inl hb) (Or.inl hc) (Or.inl hd)
  have hu := minors_kernel x firstAxis hx (by intro e; exact nomatch e) (allY firstAxis)
  have hv := minors_kernel x secondAxis hx (by intro e; exact nomatch e) (allY secondAxis)
  have impossible := Eq.trans (Eq.symm hu) hv
  exact nomatch impossible

/-- A vector annihilating three left forms must also annihilate the last one. -/
theorem no_null_three (h : Covers a b c d p q r s) (x : Vec) (hx : x ≠ origin)
    (ha : dot a x = false) (hb : dot b x = false) (hc : dot c x = false) : False := by
  obtain ⟨y, hy, hdy, hsy⟩ := common_null d s
  have e := minors_kernel x y hx hy (h x y (Or.inl ha) (Or.inl hb) (Or.inl hc) (Or.inr hsy))
  exact no_null_four h x hx ha hb hc (Eq.trans (congrArg (dot d) e) hdy)

theorem third_active (h : Covers a b c d p q r s) (x : Vec) (hx : x ≠ origin)
    (ha : dot a x = false) (hb : dot b x = false) : dot c x = true := by
  cases hc : dot c x with
  | true => rfl
  | false => exact False.elim (no_null_three h x hx ha hb hc)

/-- Two silent left wires force silence on both complementary right wires. -/
theorem transfer_nulls (h : Covers a b c d p q r s) (x : Vec) (hx : x ≠ origin)
    (ha : dot a x = false) (hb : dot b x = false) :
    dot r x = false ∧ dot s x = false := by
  obtain ⟨y, hy, hry, hsy⟩ := common_null r s
  have e := minors_kernel x y hx hy (h x y (Or.inl ha) (Or.inl hb) (Or.inr hry) (Or.inr hsy))
  rw [e]
  exact ⟨hry, hsy⟩

theorem four_cannot_cover (a b c d p q r s : Vec) : ¬ Covers a b c d p q r s := by
  intro h
  obtain ⟨x, hx, hax, hbx⟩ := common_null a b
  obtain ⟨y, hy, hay, hcy⟩ := common_null a c
  have hby := third_active (cover_swap23 h) y hy hay hcy
  have hdx := third_active (cover_swap34 h) x hx hax hbx
  have hdy := third_active (cover_swap34 (cover_swap23 h)) y hy hay hcy
  have hsx := (transfer_nulls h x hx hax hbx).2
  have hsy := (transfer_nulls (cover_swap23 h) y hy hay hcy).2
  have nz : plus x y ≠ origin := by
    intro ez
    have hb : dot b (plus x y) = true := by rw [dot_plus, hbx, hby] <;> rfl
    rw [ez, dot_origin] at hb
    exact nomatch hb
  have ha : dot a (plus x y) = false := by rw [dot_plus, hax, hay] <;> rfl
  have hd : dot d (plus x y) = false := by rw [dot_plus, hdx, hdy] <;> rfl
  have hs : dot s (plus x y) = false := by rw [dot_plus, hsx, hsy] <;> rfl
  have qr := transfer_nulls (cover_swap23 (cover_swap34 h)) (plus x y) nz ha hd
  exact no_null_three (cover_cycle (cover_transpose h)) (plus x y) nz qr.1 qr.2 hs

theorem four_impossible (a b c d p q r s : Vec) (f : Bool → Bool → Bool → Bool → Vec)
    (works : ∀ x y, minors x y =
      f (hit a p x y) (hit b q x y) (hit c r x y) (hit d s x y)) : False :=
  four_cannot_cover a b c d p q r s (decoder_cover f works)

structure Product where
  l : Vec
  r : Vec

def readings (x y : Vec) : List Product → List Bool
  | [] => []
  | g :: gs => hit g.l g.r x y :: readings x y gs

/-- A lower bound even when the decoder can be nonlinear. Short lists are padded. -/
theorem five_products_required (gs : List Product) (f : List Bool → Vec)
    (works : ∀ x y, minors x y = f (readings x y gs)) : 5 ≤ gs.length := by
  cases gs with
  | nil => exact False.elim (four_impossible origin origin origin origin
      origin origin origin origin (fun _ _ _ _ => f []) works)
  | cons j js =>
    cases js with
    | nil => exact False.elim (four_impossible j.l origin origin origin
        j.r origin origin origin (fun u _ _ _ => f [u]) works)
    | cons k ks =>
      cases ks with
      | nil => exact False.elim (four_impossible j.l k.l origin origin
          j.r k.r origin origin (fun u v _ _ => f [u,v]) works)
      | cons l ls =>
        cases ls with
        | nil => exact False.elim (four_impossible j.l k.l l.l origin
            j.r k.r l.r origin (fun u v w _ => f [u,v,w]) works)
        | cons m ms =>
          cases ms with
          | nil => exact False.elim (four_impossible j.l k.l l.l m.l
              j.r k.r l.r m.r (fun u v w t => f [u,v,w,t]) works)
          | cons n ns =>
            exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le ns.length)))))

end MinorBound


namespace ResultantLab
open CRing
variable {R : Type} [CRing R]

local infixl:65 " ⊞ " => CRing.add
local infixl:65 " ⊟ " => CRing.sub
local infixl:70 " ⊠ " => CRing.mul



theorem incidence_terms (p q r : R) :
    (((p ⊟ q) ⊟ (p ⊟ r)) ⊞ (q ⊟ r)) = zero := by
  let env : Nat → R | 0 => p | 1 => q | _ => r
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.add (RExpr.sub (RExpr.sub v0 v1) (RExpr.sub v0 v2)) (RExpr.sub v1 v2))
    (RExpr.cNat 0) rfl

theorem neg_cycle (a b c : R) :
    (((neg a) ⊟ (neg b)) ⊞ (neg c)) = (neg ((a ⊟ b) ⊞ c)) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.add (RExpr.sub (RExpr.neg v0) (RExpr.neg v1)) (RExpr.neg v2))
    (RExpr.neg (RExpr.add (RExpr.sub v0 v1) v2)) rfl

theorem shift_left (a b c d : R) :
    ((a ⊞ ((b ⊞ c) ⊟ d)) ⊞ c) = (b ⊞ ((a ⊞ (c ⊞ c)) ⊟ d)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.add (RExpr.add v0 (RExpr.sub (RExpr.add v1 v2) v3)) v2)
    (RExpr.add v1 (RExpr.sub (RExpr.add v0 (RExpr.add v2 v2)) v3)) rfl

theorem tail_init (a b c : R) :
    ((a ⊞ b) ⊟ c) = (a ⊞ (b ⊟ c)) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.add v0 v1) v2)
    (RExpr.add v0 (RExpr.sub v1 v2)) rfl

theorem drop_shared (a b : R) :
    (a ⊟ (a ⊞ b)) = (neg b) := by
  let env : Nat → R | 0 => a | _ => b
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  exact ring_eq_of_norm env
    (RExpr.sub v0 (RExpr.add v0 v1))
    (RExpr.neg v1) rfl

theorem rem1_rule (x y z w : R) :
    (((x ⊟ y) ⊞ z) ⊟ w) = (neg ((y ⊟ z) ⊟ (x ⊟ w))) := by
  let env : Nat → R | 0 => x | 1 => y | 2 => z | _ => w
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.add (RExpr.sub v0 v1) v2) v3)
    (RExpr.neg (RExpr.sub (RExpr.sub v1 v2) (RExpr.sub v0 v3))) rfl

theorem rem0_rule (x y z : R) :
    ((x ⊟ y) ⊟ z) = ((x ⊟ z) ⊟ y) := by
  let env : Nat → R | 0 => x | 1 => y | _ => z
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.sub v0 v1) v2)
    (RExpr.sub (RExpr.sub v0 v2) v1) rfl

theorem minus_reorder (a b c d : R) :
    ((a ⊞ (b ⊟ c)) ⊟ (c ⊟ d)) = (((a ⊞ b) ⊞ d) ⊟ (c ⊞ c)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.add v0 (RExpr.sub v1 v2)) (RExpr.sub v2 v3))
    (RExpr.sub (RExpr.add (RExpr.add v0 v1) v3) (RExpr.add v2 v2)) rfl

theorem sub_remove_twice (a b : R) :
    ((a ⊟ b) ⊟ b) = (a ⊟ (b ⊞ b)) := by
  let env : Nat → R | 0 => a | _ => b
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.sub v0 v1) v1)
    (RExpr.sub v0 (RExpr.add v1 v1)) rfl

theorem pos_schur (a b c d : R) :
    (((a ⊞ b) ⊞ c) ⊟ d) = (neg (((neg a) ⊟ c) ⊟ (b ⊟ d))) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.add (RExpr.add v0 v1) v2) v3)
    (RExpr.neg (RExpr.sub (RExpr.sub (RExpr.neg v0) v2) (RExpr.sub v1 v3))) rfl

theorem rotate_a (a b c : R) :
    (a ⊠ (b ⊠ c)) = ((a ⊠ c) ⊠ b) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.mul v0 (RExpr.mul v1 v2))
    (RExpr.mul (RExpr.mul v0 v2) v1) rfl

theorem negative_three (x y z : R) :
    (neg ((x ⊟ y) ⊞ z)) = (((neg x) ⊞ y) ⊟ z) := by
  let env : Nat → R | 0 => x | 1 => y | _ => z
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.neg (RExpr.add (RExpr.sub v0 v1) v2))
    (RExpr.sub (RExpr.add (RExpr.neg v0) v1) v2) rfl

theorem tail_left (x y w z : R) :
    (((x ⊟ y) ⊞ w) ⊟ (z ⊞ z)) = ((x ⊟ ((y ⊞ z) ⊞ z)) ⊞ w) := by
  let env : Nat → R | 0 => x | 1 => y | 2 => w | _ => z
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.add (RExpr.sub v0 v1) v2) (RExpr.add v3 v3))
    (RExpr.add (RExpr.sub v0 (RExpr.add (RExpr.add v1 v3) v3)) v2) rfl

theorem schur_tail (b c : R) :
    ((b ⊟ c) ⊠ (b ⊟ c)) = ((((b ⊠ b) ⊟ (b ⊠ c)) ⊟ (b ⊠ c)) ⊞ (c ⊠ c)) := by
  let env : Nat → R | 0 => b | _ => c
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  exact ring_eq_of_norm env
    (RExpr.mul (RExpr.sub v0 v1) (RExpr.sub v0 v1))
    (RExpr.add (RExpr.sub (RExpr.sub (RExpr.mul v0 v0) (RExpr.mul v0 v1)) (RExpr.mul v0 v1)) (RExpr.mul v1 v1)) rfl

theorem schur_cross (a b c d : R) :
    ((a ⊟ b) ⊠ (c ⊟ d)) = ((((a ⊠ c) ⊟ (a ⊠ d)) ⊟ (b ⊠ c)) ⊞ (b ⊠ d)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.mul (RExpr.sub v0 v1) (RExpr.sub v2 v3))
    (RExpr.add (RExpr.sub (RExpr.sub (RExpr.mul v0 v2) (RExpr.mul v0 v3)) (RExpr.mul v1 v2)) (RExpr.mul v1 v3)) rfl

theorem horner_loop (a b x c : R) :
    (a ⊞ ((neg b) ⊞ (x ⊠ c))) = ((a ⊟ b) ⊞ (x ⊠ c)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => x | _ => c
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.add v0 (RExpr.add (RExpr.neg v1) (RExpr.mul v2 v3)))
    (RExpr.add (RExpr.sub v0 v1) (RExpr.mul v2 v3)) rfl

theorem horner_sub (a b c : R) :
    (a ⊟ (b ⊞ c)) = ((a ⊟ b) ⊟ c) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.sub v0 (RExpr.add v1 v2))
    (RExpr.sub (RExpr.sub v0 v1) v2) rfl

theorem cancel_pair (x y z : R) :
    (((x ⊞ (y ⊟ z)) ⊟ y) ⊞ z) = x := by
  let env : Nat → R | 0 => x | 1 => y | _ => z
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.add (RExpr.sub (RExpr.add v0 (RExpr.sub v1 v2)) v1) v2)
    v0 rfl

theorem exchange_sub (a b c d : R) :
    ((a ⊟ b) ⊟ (c ⊟ d)) = ((a ⊟ c) ⊟ (b ⊟ d)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.sub v0 v1) (RExpr.sub v2 v3))
    (RExpr.sub (RExpr.sub v0 v2) (RExpr.sub v1 v3)) rfl

theorem det_cofactor_a (a d f e : R) :
    (a ⊠ ((d ⊠ f) ⊟ (e ⊠ e))) = (((a ⊠ d) ⊠ f) ⊟ ((a ⊠ e) ⊠ e)) := by
  let env : Nat → R | 0 => a | 1 => d | 2 => f | _ => e
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.mul v0 (RExpr.sub (RExpr.mul v1 v2) (RExpr.mul v3 v3)))
    (RExpr.sub (RExpr.mul (RExpr.mul v0 v1) v2) (RExpr.mul (RExpr.mul v0 v3) v3)) rfl

theorem det_cofactor_c (c b e d : R) :
    (c ⊠ ((b ⊠ e) ⊟ (d ⊠ c))) = (neg (((c ⊠ d) ⊟ (e ⊠ b)) ⊠ c)) := by
  let env : Nat → R | 0 => c | 1 => b | 2 => e | _ => d
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.mul v0 (RExpr.sub (RExpr.mul v1 v2) (RExpr.mul v3 v0)))
    (RExpr.neg (RExpr.mul (RExpr.sub (RExpr.mul v0 v3) (RExpr.mul v2 v1)) v0)) rfl

theorem collect_first_two (p q r s : R) :
    ((p ⊟ q) ⊟ (r ⊟ s)) = ((p ⊟ r) ⊞ (s ⊟ q)) := by
  let env : Nat → R | 0 => p | 1 => q | 2 => r | _ => s
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.sub v0 v1) (RExpr.sub v2 v3))
    (RExpr.add (RExpr.sub v0 v2) (RExpr.sub v3 v1)) rfl

theorem minus_first (x y z : R) :
    ((x ⊠ y) ⊟ (z ⊠ y)) = ((z ⊟ x) ⊠ (neg y)) := by
  let env : Nat → R | 0 => x | 1 => y | _ => z
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.mul v0 v1) (RExpr.mul v2 v1))
    (RExpr.mul (RExpr.sub v2 v0) (RExpr.neg v1)) rfl

theorem tail_second (b f e c : R) :
    (b ⊠ ((b ⊠ f) ⊟ (e ⊠ c))) = ((f ⊠ (b ⊠ b)) ⊟ ((b ⊠ e) ⊠ c)) := by
  let env : Nat → R | 0 => b | 1 => f | 2 => e | _ => c
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.mul v0 (RExpr.sub (RExpr.mul v0 v1) (RExpr.mul v2 v3)))
    (RExpr.sub (RExpr.mul v1 (RExpr.mul v0 v0)) (RExpr.mul (RExpr.mul v0 v2) v3)) rfl

theorem tail_corr (k d c : R) :
    (((k ⊠ (d ⊞ c)) ⊞ (k ⊠ c)) ⊞ (k ⊠ c)) = (k ⊠ (((d ⊞ c) ⊞ c) ⊞ c)) := by
  let env : Nat → R | 0 => k | 1 => d | _ => c
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.add (RExpr.add (RExpr.mul v0 (RExpr.add v1 v2)) (RExpr.mul v0 v2)) (RExpr.mul v0 v2))
    (RExpr.mul v0 (RExpr.add (RExpr.add (RExpr.add v1 v2) v2) v2)) rfl

theorem tail_square (c d : R) :
    (((c ⊠ c) ⊠ (d ⊞ c)) ⊟ (((c ⊠ d) ⊠ c) ⊞ ((c ⊠ d) ⊠ c))) = ((c ⊠ c) ⊠ (c ⊟ d)) := by
  let env : Nat → R | 0 => c | _ => d
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.mul (RExpr.mul v0 v0) (RExpr.add v1 v0)) (RExpr.add (RExpr.mul (RExpr.mul v0 v1) v0) (RExpr.mul (RExpr.mul v0 v1) v0)))
    (RExpr.mul (RExpr.mul v0 v0) (RExpr.sub v0 v1)) rfl

theorem tail_split (u v c : R) :
    (((u ⊞ v) ⊠ c) ⊞ ((u ⊞ v) ⊠ c)) = (((u ⊠ c) ⊞ (u ⊠ c)) ⊞ ((v ⊠ c) ⊞ (v ⊠ c))) := by
  let env : Nat → R | 0 => u | 1 => v | _ => c
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.add (RExpr.mul (RExpr.add v0 v1) v2) (RExpr.mul (RExpr.add v0 v1) v2))
    (RExpr.add (RExpr.add (RExpr.mul v0 v2) (RExpr.mul v0 v2)) (RExpr.add (RExpr.mul v1 v2) (RExpr.mul v1 v2))) rfl

theorem tail_ends (x y v w : R) :
    ((x ⊞ y) ⊟ (v ⊞ w)) = ((x ⊟ v) ⊞ (y ⊟ w)) := by
  let env : Nat → R | 0 => x | 1 => y | 2 => v | _ => w
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.add v0 v1) (RExpr.add v2 v3))
    (RExpr.add (RExpr.sub v0 v2) (RExpr.sub v1 v3)) rfl

theorem plucker_move (x y z : R) :
    ((x ⊟ y) ⊞ z) = ((x ⊞ z) ⊟ y) := by
  let env : Nat → R | 0 => x | 1 => y | _ => z
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.add (RExpr.sub v0 v1) v2)
    (RExpr.sub (RExpr.add v0 v2) v1) rfl

theorem unit_det (u v w : R) :
    ((u ⊠ (neg v)) ⊟ ((neg w) ⊠ (neg w))) = (neg ((w ⊠ w) ⊞ (v ⊠ u))) := by
  let env : Nat → R | 0 => u | 1 => v | _ => w
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.mul v0 (RExpr.neg v1)) (RExpr.mul (RExpr.neg v2) (RExpr.neg v2)))
    (RExpr.neg (RExpr.add (RExpr.mul v2 v2) (RExpr.mul v1 v0))) rfl

theorem syl21 (b a c : R) :
    (((b ⊠ b) ⊟ (a ⊠ b)) ⊞ c) = (c ⊞ (b ⊠ (b ⊟ a))) := by
  let env : Nat → R | 0 => b | 1 => a | _ => c
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.add (RExpr.sub (RExpr.mul v0 v0) (RExpr.mul v1 v0)) v2)
    (RExpr.add v2 (RExpr.mul v0 (RExpr.sub v0 v1))) rfl

theorem quad_shift (a b x y : R) :
    ((a ⊠ (b ⊞ x)) ⊟ (b ⊠ (a ⊞ y))) = ((a ⊠ x) ⊟ (b ⊠ y)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => x | _ => y
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.mul v0 (RExpr.add v1 v2)) (RExpr.mul v1 (RExpr.add v0 v3)))
    (RExpr.sub (RExpr.mul v0 v2) (RExpr.mul v1 v3)) rfl

theorem quad_core (x y b a : R) :
    ((x ⊠ x) ⊟ (y ⊠ ((b ⊠ x) ⊟ (a ⊠ y)))) = ((x ⊠ x) ⊞ (y ⊠ ((a ⊠ y) ⊟ (b ⊠ x)))) := by
  let env : Nat → R | 0 => x | 1 => y | 2 => b | _ => a
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.mul v0 v0) (RExpr.mul v1 (RExpr.sub (RExpr.mul v2 v0) (RExpr.mul v3 v1))))
    (RExpr.add (RExpr.mul v0 v0) (RExpr.mul v1 (RExpr.sub (RExpr.mul v3 v1) (RExpr.mul v2 v0)))) rfl

theorem horner_shift (x y a b : R) :
    ((x ⊟ y) ⊠ (a ⊞ (x ⊠ b))) = ((neg (y ⊠ a)) ⊞ (x ⊠ (a ⊞ ((x ⊟ y) ⊠ b)))) := by
  let env : Nat → R | 0 => x | 1 => y | 2 => a | _ => b
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.mul (RExpr.sub v0 v1) (RExpr.add v2 (RExpr.mul v0 v3)))
    (RExpr.add (RExpr.neg (RExpr.mul v1 v2)) (RExpr.mul v0 (RExpr.add v2 (RExpr.mul (RExpr.sub v0 v1) v3)))) rfl

theorem horner_last (a x y b : R) :
    (a ⊞ ((x ⊟ y) ⊠ b)) = ((a ⊟ (y ⊠ b)) ⊞ (x ⊠ b)) := by
  let env : Nat → R | 0 => a | 1 => x | 2 => y | _ => b
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.add v0 (RExpr.mul (RExpr.sub v1 v2) v3))
    (RExpr.add (RExpr.sub v0 (RExpr.mul v2 v3)) (RExpr.mul v1 v3)) rfl

theorem horner_tail (a x b c : R) :
    ((a ⊞ (x ⊠ b)) ⊟ (x ⊠ c)) = (a ⊞ (x ⊠ (b ⊟ c))) := by
  let env : Nat → R | 0 => a | 1 => x | 2 => b | _ => c
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.add v0 (RExpr.mul v1 v2)) (RExpr.mul v1 v3))
    (RExpr.add v0 (RExpr.mul v1 (RExpr.sub v2 v3))) rfl

theorem mixed_rank_a (x y : R) :
    ((((x ⊞ y) ⊠ (x ⊞ y)) ⊟ (x ⊠ x)) ⊟ (y ⊠ y)) = ((x ⊠ y) ⊞ (x ⊠ y)) := by
  let env : Nat → R | 0 => x | _ => y
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.add v0 v1) (RExpr.add v0 v1)) (RExpr.mul v0 v0)) (RExpr.mul v1 v1))
    (RExpr.add (RExpr.mul v0 v1) (RExpr.mul v0 v1)) rfl

theorem mixed_rank_b (a b x y : R) :
    ((((a ⊞ b) ⊠ (x ⊞ y)) ⊟ (a ⊠ x)) ⊟ (b ⊠ y)) = ((a ⊠ y) ⊞ (b ⊠ x)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => x | _ => y
  let v0 := RExpr.var 0
  let v1 := RExpr.var 1
  let v2 := RExpr.var 2
  let v3 := RExpr.var 3
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.add v0 v1) (RExpr.add v2 v3)) (RExpr.mul v0 v2)) (RExpr.mul v1 v3))
    (RExpr.add (RExpr.mul v0 v3) (RExpr.mul v1 v2)) rfl

def edge (a b c d : R) := a ⊠ d ⊟ b ⊠ c

theorem edge_self (a b : R) : edge a b a b = zero := by
  unfold edge
  rw [mul_comm b a, sub_self]

theorem edge_flip (a b c d : R) : edge a b c d = neg (edge c d a b) := by
  unfold edge sub
  rw [neg_add_rev, neg_neg, add_comm, mul_comm b c, mul_comm a d]

theorem edge_unit (a b : R) : edge one one a b = b ⊟ a := by
  unfold edge
  rw [one_mul, one_mul]

theorem times_sub (a b c : R) : a ⊠ (b ⊟ c) = a ⊠ b ⊟ a ⊠ c := by
  unfold sub
  rw [left_distrib, mul_neg]

theorem sub_times (a b c : R) : (a ⊟ b) ⊠ c = a ⊠ c ⊟ b ⊠ c := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem exchange (a b c d : R) :
    (a ⊞ b) ⊟ (c ⊞ d) = (a ⊟ c) ⊞ (b ⊟ d) := by
  unfold sub
  rw [neg_add_rev, add_swap_mid]

theorem add_sub_cancel (a b : R) : a ⊞ b ⊟ b = a := by
  unfold sub
  rw [add_assoc, add_neg, add_zero]

theorem sub_add_cancel (a b : R) : a ⊟ b ⊞ b = a := by
  unfold sub
  rw [add_assoc, neg_add, add_zero]

theorem add_drop (a b c : R) : a ⊞ b ⊟ (c ⊞ b) = a ⊟ c := by
  rw [exchange, sub_self, add_zero]

theorem sub_remove (a b c : R) : a ⊟ (b ⊟ c) = (a ⊟ b) ⊞ c := by
  unfold sub
  rw [neg_add_rev, neg_neg, add_assoc]

theorem neg_sub (a b : R) : neg (a ⊟ b) = b ⊟ a := by
  unfold sub
  rw [neg_add_rev, neg_neg, add_comm]

theorem twice_neg (a b : R) : neg a ⊠ neg b = a ⊠ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem left_swap (a b c : R) : a ⊠ (b ⊠ c) = b ⊠ (a ⊠ c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem linear_x (a b u v s t x : R) :
    edge a b (u ⊞ x ⊠ s) (v ⊞ x ⊠ t) = edge a b u v ⊞ x ⊠ edge a b s t := by
  unfold edge
  rw [left_distrib, left_distrib, exchange, left_swap a x, left_swap b x, times_sub]

theorem linear_y (a b u v s t x : R) :
    edge (u ⊞ x ⊠ s) (v ⊞ x ⊠ t) a b = edge u v a b ⊞ x ⊠ edge s t a b := by
  unfold edge
  rw [right_distrib, right_distrib, exchange, mul_assoc, mul_assoc, times_sub]

theorem edge_split (u v a b c d : R) :
    edge u v (a ⊟ c) (b ⊟ d) = edge u v a b ⊟ edge u v c d := by
  unfold edge
  rw [times_sub, times_sub]
  exact exchange_sub _ _ _ _

theorem pivot_first (a b c d : R) :
    a ⊠ (d ⊞ b) ⊟ (c ⊞ a) ⊠ b = edge a b c d := by
  unfold edge
  rw [left_distrib, right_distrib, add_drop, mul_comm c b]

theorem pivot_second (a b c d v : R) :
    (a ⊟ c) ⊠ (v ⊞ b ⊞ d) ⊟ a ⊠ (v ⊞ b) ⊞ c ⊠ (v ⊞ d) = edge a b c d := by
  have h : v ⊞ b ⊞ d = v ⊞ d ⊞ b := by
    rw [add_assoc, add_comm b d, add_assoc]
  rw [sub_times, left_distrib a (v ⊞ b), h, left_distrib c (v ⊞ d)]
  rw [add_comm (a ⊠ (v ⊞ b)), add_comm (c ⊠ (v ⊞ d)), exchange]
  unfold edge
  rw [mul_comm c b]
  exact cancel_pair _ _ _

structure Triangle (R : Type) where
  a : R
  b : R
  d : R

def three (x y z u v w : R) : Triangle R :=
  let p := y ⊠ (u ⊞ v)
  let q := z ⊠ (u ⊞ w)
  ⟨p ⊟ (x ⊞ y) ⊠ v, q ⊟ (x ⊞ z) ⊠ w, (z ⊟ y) ⊠ (u ⊞ w ⊞ v) ⊟ q ⊞ p⟩

theorem five_gate_wedge (x y z u v w : R) :
    three x y z u v w = ⟨edge y v x u, edge z w x u, edge z w y v⟩ := by
  unfold three
  try dsimp only
  rw [pivot_second, pivot_first, pivot_first]

def diag3 (a b c d e f : R) :=
  a ⊠ (d ⊠ f ⊟ e ⊠ e) ⊟ b ⊠ (b ⊠ f ⊟ e ⊠ c) ⊞ c ⊠ (b ⊠ e ⊟ d ⊠ c)

def tail (a b c d e f : R) :=
  a ⊠ (e ⊠ e ⊟ f ⊠ (d ⊞ c ⊞ c ⊞ c)) ⊞ f ⊠ (b ⊠ b) ⊞ c ⊠ c ⊠ (c ⊟ d)

def symEight (a b c d e f : R) :=
  let t := three a b c b d e
  t.b ⊠ e ⊟ t.a ⊠ f ⊟ t.d ⊠ c

def triangleDet (a b c d e f : R) :=
  edge b d a b ⊠ neg f ⊞ edge c e a b ⊠ e ⊟ edge c e b d ⊠ c

theorem sym_eight_expansion (a b c d e f : R) :
    symEight a b c d e f = triangleDet a b c d e f := by
  unfold symEight triangleDet
  rw [five_gate_wedge, mul_neg, add_comm] <;> rfl

structure Hex (R : Type) where
  i10 : R
  i20 : R
  i30 : R
  i21 : R
  i31 : R
  i32 : R

def minors (a b c d e f g h : R) : Hex R :=
  ⟨edge b f a e,edge c g a e,edge d h a e,edge c g b f,edge d h b f,edge d h c g⟩

def nine (a b c d e f g h : R) : Hex R :=
  let p := b ⊠ (e ⊞ f)
  let q := c ⊠ (e ⊞ g)
  let r := d ⊠ (e ⊞ h)
  ⟨p ⊟ (a ⊞ b) ⊠ f,q ⊟ (a ⊞ c) ⊠ g,r ⊟ (a ⊞ d) ⊠ h,
   (c ⊟ b) ⊠ (e ⊞ g ⊞ f) ⊟ q ⊞ p,(d ⊟ b) ⊠ (e ⊞ h ⊞ f) ⊟ r ⊞ p,
   (d ⊟ c) ⊠ (e ⊞ h ⊞ g) ⊟ r ⊞ q⟩

theorem nine_gate_wedge (a b c d e f g h : R) :
    nine a b c d e f g h = minors a b c d e f g h := by
  unfold nine minors
  try dsimp only
  rw [pivot_second, pivot_second, pivot_second, pivot_first, pivot_first, pivot_first]

def restore (u : Hex R) : Hex R :=
  ⟨u.i10,u.i20 ⊞ u.i21,u.i30 ⊞ u.i31,u.i21,u.i31,u.i32⟩

def share (a b c d e f g h p q : R) : Hex R :=
  let v := e ⊟ f
  let z := a ⊟ b
  let l := c ⊠ (v ⊞ g)
  let m := d ⊠ (v ⊞ h)
  restore ⟨p ⊟ q,l ⊟ (z ⊞ c) ⊠ g,m ⊟ (z ⊞ d) ⊠ h,
     (c ⊟ b) ⊠ (v ⊞ g ⊞ f) ⊟ l ⊞ p,(d ⊟ b) ⊠ (v ⊞ h ⊞ f) ⊟ m ⊞ p,
     (d ⊟ c) ⊠ (v ⊞ h ⊞ g) ⊟ m ⊞ l⟩

theorem shear_input (a b c d e f g h : R) :
    share a b c d e f g h (b ⊠ e) (a ⊠ f) =
    restore (nine (a ⊟ b) b c d (e ⊟ f) f g h) := by
  unfold share nine
  try dsimp only
  rw [sub_add_cancel e f, sub_add_cancel a b]

theorem shear_recover (a b c d e f g h : R) :
    restore (minors (a ⊟ b) b c d (e ⊟ f) f g h) = minors a b c d e f g h := by
  unfold restore minors
  try dsimp only
  rw [edge_split, edge_self, sub_zero, edge_split, edge_split, sub_add_cancel, sub_add_cancel]

theorem shared_seven (a b c d e f g h : R) :
    share a b c d e f g h (b ⊠ e) (a ⊠ f) = minors a b c d e f g h := by
  rw [shear_input, nine_gate_wedge, shear_recover]

def pair (t u : Hex R) :=
  t.i10 ⊠ u.i32 ⊟ t.i20 ⊠ u.i31 ⊞ t.i30 ⊠ u.i21 ⊞ t.i21 ⊠ u.i30 ⊟
    t.i31 ⊠ u.i20 ⊞ t.i32 ⊠ u.i10

def rotated (t u : Hex R) :=
  t.i32 ⊠ u.i32 ⊞ t.i20 ⊠ u.i31 ⊟ t.i21 ⊠ u.i21 ⊟ t.i30 ⊠ u.i30 ⊞
    t.i31 ⊠ u.i20 ⊞ t.i10 ⊠ u.i10

theorem rotate_top (a b c d e f g h : R) (u : Hex R) :
    rotated (minors c d a b g h e f) u = pair (minors a b c d e f g h) u := by
  unfold rotated pair minors
  try dsimp only
  rw [edge_flip a e c g, edge_flip a e d h, edge_flip b f c g, edge_flip b f d h,
      neg_mul, neg_mul, neg_mul, neg_mul]
  unfold sub
  rw [neg_neg, neg_neg]

def diag4 (a b c d e f g h i j : R) :=
  pair (minors a b c d b e f g) (minors c f h i d g i j)

def sym22 (a b c d e f g h i j : R) :=
  let p := d ⊠ f
  let q := c ⊠ g
  rotated (share c d a b f g b e p q) (share c f h i d g i j p q)

theorem sym_twenty_two (a b c d e f g h i j : R) :
    sym22 a b c d e f g h i j = diag4 a b c d e f g h i j := by
  unfold sym22 diag4
  try dsimp only
  rw [shared_seven, mul_comm d f, shared_seven, rotate_top]

def apply4 (D : R → R → R → R → R → R → R → R → R → R → R)
    (v : Hex R) (x y z w : R) :=
  D v.i10 v.i20 v.i30 x (v.i30 ⊞ v.i21) (v.i31 ⊞ x) y (v.i32 ⊞ y) z w

def res44 (a b c d e f g h : R) :=
  apply4 sym22 (nine a b c d e f g h) (e ⊟ a) (f ⊟ b) (g ⊟ c) (h ⊟ d)

theorem quartic_thirty_one (a b c d e f g h : R) :
    res44 a b c d e f g h =
    apply4 diag4 (minors a b c d e f g h) (e ⊟ a) (f ⊟ b) (g ⊟ c) (h ⊟ d) := by
  unfold res44
  rw [nine_gate_wedge]
  unfold apply4
  exact sym_twenty_two _ _ _ _ _ _ _ _ _ _

-- The two-row expansion agrees with the ordinary cofactor determinant.
theorem cofactor_second (b c e f : R) :
    b ⊠ (b ⊠ f ⊟ e ⊠ c) = b ⊠ b ⊠ f ⊟ c ⊠ b ⊠ e := by
  rw [tail_second, mul_comm f, mul_comm (b ⊠ e) c, ← mul_assoc c b e]

theorem symmetric_eight (a b c d e f : R) :
    symEight a b c d e f = diag3 a b c d e f := by
  rw [sym_eight_expansion]
  unfold triangleDet diag3 edge
  rw [det_cofactor_a, cofactor_second, det_cofactor_c, collect_first_two,
      minus_first, ← sub_times (c ⊠ b) (a ⊠ e) e, mul_comm d a, mul_comm e a, mul_comm e b] <;> rfl

theorem collect_lead (a u e f : R) :
    neg (a ⊠ (u ⊠ f ⊟ e ⊠ e)) = a ⊠ (e ⊠ e) ⊟ a ⊠ f ⊠ u := by
  rw [times_sub, neg_sub, rotate_a a u f]

theorem collect_last (c b e u : R) :
    c ⊠ (b ⊠ e ⊟ u ⊠ c) = b ⊠ e ⊠ c ⊟ c ⊠ c ⊠ u := by
  rw [times_sub, mul_comm c (b ⊠ e), rotate_a c u c]

theorem expanded_cubic (a b c u e f : R) :
    neg (diag3 a b c u e f) =
    (a ⊠ (e ⊠ e) ⊟ a ⊠ f ⊠ u) ⊞ f ⊠ (b ⊠ b) ⊞ c ⊠ c ⊠ u ⊟
       (b ⊠ e ⊠ c ⊞ b ⊠ e ⊠ c) := by
  unfold diag3
  rw [negative_three, collect_lead, tail_second, collect_last]
  exact minus_reorder _ _ _ _

theorem plucker_be (a b c d e f : R)
    (h : c ⊠ d ⊟ e ⊠ b ⊞ f ⊠ a = zero) :
    b ⊠ e = a ⊠ f ⊞ c ⊠ d := by
  rw [plucker_move, mul_comm e b, mul_comm f a, add_comm (c ⊠ d)] at h
  exact (eq_of_sub_eq_zero h).symm

theorem plucker_cancel (a b c d e f : R)
    (h : c ⊠ d ⊟ e ⊠ b ⊞ f ⊠ a = zero) :
    tail a b c d e f = neg (diag3 a b c (d ⊞ c) e f) := by
  rw [expanded_cubic, plucker_be a b c d e f h, tail_split, tail_ends,
      tail_square, tail_left, tail_corr]
  unfold tail
  rw [times_sub, ← mul_assoc a f]

def cubRes (x y z u v w : R) :=
  let t := three x y z u v w
  tail t.a t.b (u ⊟ x) t.d (v ⊟ y) (w ⊟ z)

theorem cubic_twelve (x y z u v w : R) :
    cubRes x y z u v w =
    neg (diag3 (edge y v x u) (edge z w x u) (u ⊟ x)
      (edge z w y v ⊞ (u ⊟ x)) (v ⊟ y) (w ⊟ z)) := by
  unfold cubRes
  rw [five_gate_wedge]
  try dsimp only
  apply plucker_cancel
  unfold edge
  rw [mul_comm w y, mul_comm w x, mul_comm v x]
  exact cubic_bezoutian_entries_exact_plucker_syzygy z y x w v u

-- Coefficients are in ascending order. mon2 and mon3 use Horner evaluation.
def mon2 (a b x : R) := a ⊞ x ⊠ (b ⊞ x)
def mon3 (a b c x : R) := a ⊞ x ⊠ mon2 b c x
def mon4 (a b c d x : R) := a ⊞ x ⊠ mon3 b c d x
def res21 (a b u : R) := a ⊞ u ⊠ (u ⊟ b)
def norm2 (u v l k : R) := k ⊠ k ⊞ l ⊠ (u ⊠ l ⊟ v ⊠ k)

theorem eval_linear (a b u : R) : res21 a b u = mon2 a b (neg u) := by
  unfold res21 mon2
  rw [neg_mul, ← mul_neg, ← neg_sub b u] <;> rfl

theorem linear_sylvester (a b u : R) :
    res21 a b u = u ⊠ u ⊟ b ⊠ u ⊞ a := (syl21 u b a).symm

theorem quadratic_norm (a b u v : R) :
    norm2 a b (v ⊟ b) (u ⊟ a) =
      (u ⊟ a) ⊠ (u ⊟ a) ⊟ (v ⊟ b) ⊠ (b ⊠ u ⊟ a ⊠ v) := by
  unfold norm2
  have h := quad_shift b a (u ⊟ a) (v ⊟ b)
  rw [add_comm a, add_comm b (v ⊟ b), sub_add_cancel, sub_add_cancel] at h
  rw [h, quad_core]

theorem norm2_det (u v l k : R) :
    norm2 u v l k = neg ((u ⊠ l ⊟ v ⊠ k) ⊠ neg l ⊟ neg k ⊠ neg k) := by
  rw [unit_det, neg_neg] <;> rfl

theorem schur_neg (a b c d e : R) :
    neg (diag3 a b c d e one) =
      neg ((a ⊟ c ⊠ c) ⊠ (d ⊟ e ⊠ e) ⊟ (b ⊟ c ⊠ e) ⊠ (b ⊟ c ⊠ e)) := by
  have hc : c ⊠ c ⊠ (e ⊠ e) = c ⊠ e ⊠ (c ⊠ e) := by
    rw [mul_assoc c c, ← mul_assoc c e e, left_swap c (c ⊠ e)]
  have hb : b ⊠ (c ⊠ e) = b ⊠ e ⊠ c := rotate_a _ _ _
  rw [expanded_cubic, mul_one, one_mul, schur_cross, schur_tail,
      hc, hb, add_drop, sub_remove_twice, ← neg_sub (a ⊠ (e ⊠ e)) (a ⊠ d)]
  exact pos_schur _ _ _ _

def rem1 (b c u v : R) := b ⊟ u ⊟ (c ⊟ v) ⊠ v
def rem0 (a c u v : R) := a ⊟ (c ⊟ v) ⊠ u

theorem rem1_entry (b c u v : R) :
    c ⊠ v ⊟ b ⊞ u ⊟ v ⊠ v = neg (rem1 b c u v) := by
  unfold rem1
  rw [sub_times]
  exact rem1_rule _ _ _ _

theorem rem0_entry (a c u v : R) :
    c ⊠ u ⊟ a ⊟ u ⊠ v = neg (rem0 a c u v) := by
  unfold rem0
  rw [sub_times, mul_comm u v, neg_sub]
  exact rem0_rule _ _ _

theorem rem_norm_cancel (a b u v t : R) :
    u ⊠ (b ⊟ u ⊟ t ⊠ v) ⊟ v ⊠ (a ⊟ t ⊠ u) = b ⊠ u ⊟ a ⊠ v ⊟ u ⊠ u := by
  rw [times_sub, times_sub v, left_swap u t v, left_swap v t u, mul_comm v u,
      exchange_sub, sub_self, sub_zero, times_sub, mul_comm u b, mul_comm v a]
  exact rem0_rule _ _ _

def res32 (a b c u v : R) := norm2 u v (rem1 b c u v) (rem0 a c u v)
theorem cubic_quadratic_six (a b c u v : R) :
    res32 a b c u v = neg (diag3 (b ⊠ u ⊟ a ⊠ v) (c ⊠ u ⊟ a) u
      (c ⊠ v ⊟ b ⊞ u) v one) := by
  unfold res32
  rw [norm2_det, schur_neg, rem1_entry b c u v, rem0_entry a c u v]
  unfold rem1 rem0
  rw [rem_norm_cancel]

theorem horner_add (a b c d x : R) :
    (a ⊞ x ⊠ b) ⊞ (c ⊞ x ⊠ d) = (a ⊞ c) ⊞ x ⊠ (b ⊞ d) := by
  rw [add_swap_mid, left_distrib]

theorem step_remainder (a b t x : R) :
    (a ⊟ t ⊠ b) ⊞ (x ⊞ t) ⊠ b = a ⊞ x ⊠ b := by
  rw [right_distrib, add_comm (x ⊠ b), ← add_assoc, sub_add_cancel]

theorem lift_remainder (a b c d t x : R) :
    ((a ⊟ t ⊠ b) ⊞ x ⊠ c) ⊞ (x ⊞ t) ⊠ (b ⊞ x ⊠ d) =
    a ⊞ x ⊠ (b ⊞ (c ⊞ (x ⊞ t) ⊠ d)) := by
  rw [left_distrib (x ⊞ t), left_swap (x ⊞ t) x, add_swap_mid, step_remainder,
      add_assoc a, ← left_distrib, ← left_distrib]

theorem monic_remainder_step (a b c x : R) :
    a ⊟ (c ⊟ b) ⊠ b ⊞ (x ⊞ (c ⊟ b)) ⊠ (b ⊞ x) = a ⊞ x ⊠ (c ⊞ x) := by
  rw [left_distrib (x ⊞ (c ⊟ b)), ← add_assoc, step_remainder,
      mul_comm (x ⊞ (c ⊟ b)) x, add_assoc, ← left_distrib x b,
      add_comm x (c ⊟ b), ← add_assoc b, add_comm b (c ⊟ b), sub_add_cancel]

theorem cubic_remainder (a b c u v x : R) :
    (rem0 a c u v ⊞ x ⊠ rem1 b c u v) ⊞ (x ⊞ (c ⊟ v)) ⊠ mon2 u v x = mon3 a b c x := by
  unfold rem0 rem1 mon3 mon2
  rw [lift_remainder, monic_remainder_step, ← add_assoc u, add_comm u, sub_add_cancel]

theorem quartic_remainder (a b c d u v w x : R) :
    let t := d ⊟ w
    let h0 := a ⊟ t ⊠ u
    let h1 := b ⊟ u ⊟ t ⊠ v
    let h2 := c ⊟ v ⊟ t ⊠ w
    h0 ⊞ x ⊠ (h1 ⊞ x ⊠ h2) ⊞ (x ⊞ t) ⊠ mon3 u v w x = mon4 a b c d x := by
  dsimp only
  unfold mon4 mon3 mon2
  rw [lift_remainder, lift_remainder, monic_remainder_step,
      ← add_assoc u, add_comm u, sub_add_cancel, ← add_assoc v, add_comm v, sub_add_cancel]

def res43 (a b c d u v w : R) :=
  let t := d ⊟ w
  cubRes u v w (u ⊞ (a ⊟ t ⊠ u)) (v ⊞ (b ⊟ u ⊟ t ⊠ v)) (w ⊞ (c ⊟ v ⊟ t ⊠ w))

theorem reduced_cubic (a b c u v w : R) :
    cubRes u v w (u ⊞ a) (v ⊞ b) (w ⊞ c) =
    neg (diag3 (edge v u b a) (edge w u c a) a (edge w v c b ⊞ a) b c) := by
  rw [cubic_twelve]
  unfold edge
  rw [mul_comm (v ⊞ b) u, mul_comm (w ⊞ c) u, mul_comm (w ⊞ c) v,
      quad_shift, quad_shift, quad_shift, add_comm u a, add_comm v b, add_comm w c,
      add_sub_cancel, add_sub_cancel, add_sub_cancel]

theorem quartic_cubic_fifteen (a b c d u v w : R) :
    let t := d ⊟ w
    let k := a ⊟ t ⊠ u
    let l := b ⊟ u ⊟ t ⊠ v
    let m := c ⊟ v ⊟ t ⊠ w
    res43 a b c d u v w =
      neg (diag3 (edge v u l k) (edge w u m k) k (edge w v m l ⊞ k) l m) :=
  reduced_cubic _ _ _ _ _ _

-- Polynomial evaluation by rows, including the leading coefficient.
def ev4 (a b c d x : R) := a ⊞ x ⊠ (b ⊞ x ⊠ (c ⊞ x ⊠ d))
def ev5 (a b c d e x : R) := a ⊞ x ⊠ ev4 b c d e x

theorem monic_eval (a b c d x : R) : mon4 a b c d x = ev5 a b c d one x := by
  unfold mon4 mon3 mon2 ev5 ev4
  rw [mul_one]

theorem outer_eval (a b c d e f g h x u v : R) :
    edge (mon4 a b c d x) (mon4 e f g h x) u v =
    ev5 (edge a e u v) (edge b f u v) (edge c g u v) (edge d h u v) (edge one one u v) x := by
  rw [monic_eval, monic_eval]
  unfold ev5 ev4
  rw [linear_y, linear_y, linear_y, linear_y]

theorem inner_eval (a b c d e f g h y u v : R) :
    edge u v (mon4 a b c d y) (mon4 e f g h y) =
    ev5 (edge u v a e) (edge u v b f) (edge u v c g) (edge u v d h) (edge u v one one) y := by
  rw [monic_eval, monic_eval]
  unfold ev5 ev4
  rw [linear_x, linear_x, linear_x, linear_x]

theorem ev4_neg (a b c d x : R) :
    neg (ev4 a b c d x) = ev4 (neg a) (neg b) (neg c) (neg d) x := by
  unfold ev4
  rw [neg_add_rev, ← mul_neg, neg_add_rev, ← mul_neg, neg_add_rev, ← mul_neg]

theorem ev5_first (a b c d y : R) :
    ev5 zero (neg a) (neg b) (neg c) (neg d) y = neg (y ⊠ ev4 a b c d y) := by
  unfold ev5
  rw [zero_add, ← ev4_neg, mul_neg]

theorem ev5_last (a b c d y : R) :
    ev5 a b c d zero y = ev4 a b c d y := by
  unfold ev5 ev4
  rw [mul_zero, add_zero]

theorem horner_diff (a b c d x : R) :
    (a ⊞ x ⊠ b) ⊟ (c ⊞ x ⊠ d) = (a ⊟ c) ⊞ x ⊠ (b ⊟ d) := by
  rw [exchange, times_sub]

theorem ev4_diff (a b c d e f g h y : R) :
    ev4 a b c d y ⊟ y ⊠ ev4 e f g h y =
    ev5 a (b ⊟ e) (c ⊟ f) (d ⊟ g) (neg h) y := by
  unfold ev5 ev4
  rw [horner_tail, horner_diff, horner_diff, horner_sub d, mul_neg] <;> rfl

theorem row_one (p q r s t x y Y : R) :
    ev4 p q r x Y ⊟ Y ⊠ ev4 q (r ⊞ s) (t ⊞ x) y Y =
    ev5 p zero (neg s) (neg t) (neg y) Y := by
  rw [ev4_diff, sub_self, add_comm t x, drop_shared, drop_shared]

theorem row_two (q r s t u x y z Y : R) :
    ev4 q (r ⊞ s) (t ⊞ x) y Y ⊟ Y ⊠ ev4 r (t ⊞ x) (u ⊞ y) z Y =
    ev5 q s zero (neg u) (neg z) Y := by
  rw [ev4_diff, sub_self, add_comm r s, add_sub_cancel, add_comm u y, drop_shared]

theorem row_three (r t u x y z w Y : R) :
    ev4 r (t ⊞ x) (u ⊞ y) z Y ⊟ Y ⊠ ev4 x y z w Y =
    ev5 r t u zero (neg w) Y := by
  rw [ev4_diff, add_sub_cancel, add_sub_cancel, sub_self]

theorem diff_ev (a b c d x y : R) :
    (x ⊟ y) ⊠ ev4 a b c d x =
    ev5 (neg (y ⊠ a)) (a ⊟ y ⊠ b) (b ⊟ y ⊠ c) (c ⊟ y ⊠ d) d x := by
  unfold ev5 ev4
  rw [horner_shift, horner_shift, horner_loop a, horner_shift, horner_loop b, horner_last]

def biform (p q r s t u x y z w X Y : R) :=
  ev4 (ev4 p q r x Y) (ev4 q (r ⊞ s) (t ⊞ x) y Y)
      (ev4 r (t ⊞ x) (u ⊞ y) z Y) (ev4 x y z w Y) X

theorem difference_rows (p q r s t u x y z w X Y : R) :
    (X ⊟ Y) ⊠ biform p q r s t u x y z w X Y =
    ev5 (ev5 zero (neg p) (neg q) (neg r) (neg x) Y)
        (ev5 p zero (neg s) (neg t) (neg y) Y)
        (ev5 q s zero (neg u) (neg z) Y)
        (ev5 r t u zero (neg w) Y)
        (ev5 x y z w zero Y) X := by
  unfold biform
  rw [diff_ev, row_one, row_two, row_three, ev5_first, ev5_last]

def quarticForm (v : Hex R) (x y z w X Y : R) :=
  biform v.i10 v.i20 v.i30 v.i21 v.i31 v.i32 x y z w X Y

theorem quartic_divided_difference (a b c d e f g h X Y : R) :
    (X ⊟ Y) ⊠ quarticForm (nine a b c d e f g h) (e ⊟ a) (f ⊟ b) (g ⊟ c) (h ⊟ d) X Y =
    mon4 a b c d X ⊠ mon4 e f g h Y ⊟ mon4 a b c d Y ⊠ mon4 e f g h X := by
  rw [mul_comm (mon4 a b c d Y) (mon4 e f g h X)]
  change _ = edge (mon4 a b c d X) (mon4 e f g h X) (mon4 a b c d Y) (mon4 e f g h Y)
  rw [nine_gate_wedge, outer_eval, inner_eval, inner_eval, inner_eval, inner_eval, inner_eval]
  unfold quarticForm minors
  dsimp only
  rw [difference_rows, edge_self a, edge_self b, edge_self c, edge_self d, edge_self (one : R),
      edge_flip a e b f, edge_flip a e c g, edge_flip a e d h, edge_flip a e one one,
      edge_flip b f c g, edge_flip b f d h, edge_flip b f one one,
      edge_flip c g d h, edge_flip c g one one, edge_flip d h one one,
      edge_unit a, edge_unit b, edge_unit c, edge_unit d]

-- Incidence of the Plucker coordinates, also valid on a zero-divisor locus.
theorem incidence_row (a b c e f g : R) :
    c ⊠ edge b f a e ⊟ b ⊠ edge c g a e ⊞ a ⊠ edge c g b f = zero := by
  unfold edge
  rw [times_sub, times_sub, times_sub,
      left_swap c b e, left_swap a c f, mul_comm a f, left_swap a g b,
      left_swap b g a, mul_comm a b]
  exact incidence_terms _ _ _

theorem incidence_other (a b c e f g : R) :
    g ⊠ edge b f a e ⊟ f ⊠ edge c g a e ⊞ e ⊠ edge c g b f = zero := by
  have h := incidence_row e f g a b c
  unfold edge at h ⊢
  rw [← neg_sub (f ⊠ a) (b ⊠ e), ← neg_sub (g ⊠ a) (c ⊠ e), ← neg_sub (g ⊠ b) (c ⊠ f),
      mul_neg, mul_neg, mul_neg, neg_cycle, h, neg_zero]

theorem incidence_linear (a b c e f g u v w d h : R) :
    edge d h c g ⊠ u ⊟ edge d h b f ⊠ v ⊞ edge d h a e ⊠ w =
      d ⊠ (g ⊠ u ⊟ f ⊠ v ⊞ e ⊠ w) ⊟ h ⊠ (c ⊠ u ⊟ b ⊠ v ⊞ a ⊠ w) := by
  unfold edge
  rw [sub_times, sub_times, sub_times, exchange_sub, ← exchange,
      mul_assoc d g, mul_assoc d f, mul_assoc d e, mul_assoc h c,
      mul_assoc h b, mul_assoc h a, left_distrib d, left_distrib h, times_sub d, times_sub h]

def gp (v : Hex R) :=
  v.i32 ⊠ v.i10 ⊟ v.i31 ⊠ v.i20 ⊞ v.i30 ⊠ v.i21

theorem hex_plucker (a b c d e f g h : R) : gp (nine a b c d e f g h) = zero := by
  rw [nine_gate_wedge]
  unfold gp minors
  try dsimp only
  rw [incidence_linear, incidence_other, incidence_row, mul_zero, mul_zero, sub_zero]

theorem incidence_difference (a b c e f g : R) :
    (g ⊟ c) ⊠ edge b f a e ⊟ (f ⊟ b) ⊠ edge c g a e ⊞ (e ⊟ a) ⊠ edge c g b f = zero := by
  rw [sub_times, sub_times, sub_times, exchange_sub, ← exchange, incidence_other, incidence_row, sub_zero]

theorem all_five_relations (a b c d e f g h : R) :
    let m := nine a b c d e f g h
    let x := e ⊟ a
    let y := f ⊟ b
    let z := g ⊟ c
    let w := h ⊟ d
    gp m = zero ∧
    z ⊠ m.i10 ⊟ y ⊠ m.i20 ⊞ x ⊠ m.i21 = zero ∧
    w ⊠ m.i10 ⊟ y ⊠ m.i30 ⊞ x ⊠ m.i31 = zero ∧
    w ⊠ m.i20 ⊟ z ⊠ m.i30 ⊞ x ⊠ m.i32 = zero ∧
    w ⊠ m.i21 ⊟ z ⊠ m.i31 ⊞ y ⊠ m.i32 = zero := by
  dsimp only
  refine ⟨hex_plucker _ _ _ _ _ _ _ _, ?_⟩
  rw [nine_gate_wedge]
  exact ⟨incidence_difference a b c e f g, incidence_difference a b d e f h,
         incidence_difference a c d e g h, incidence_difference b c d f g h⟩

-- Shift y by 1 in R = x^2 + y*(a*y-b*x).
-- Its polar form has trivial kernel when doubling is injective.
def resDiff (x y a b : R) := x ⊠ x ⊞ y ⊠ (a ⊠ y ⊟ b ⊠ x)
def quad22 (x z a b : R) := x ⊠ x ⊞ (a ⊠ z ⊞ a ⊠ z) ⊟ b ⊠ x

theorem res22_difference (a b x y : R) :
    norm2 a b ((b ⊞ y) ⊟ b) ((a ⊞ x) ⊟ a) = resDiff x y a b := by
  rw [add_comm b y, add_comm a x, add_sub_cancel, add_sub_cancel] <;> rfl

theorem shifted_y (a x z b : R) :
    resDiff x (one ⊞ z) a b = a ⊞ quad22 x z a b ⊞ z ⊠ (a ⊠ z ⊟ b ⊠ x) := by
  unfold resDiff quad22
  rw [left_distrib a, mul_one, right_distrib, one_mul, tail_init, left_distrib z, mul_comm z a,
      ← add_assoc (x ⊠ x), ← add_assoc, ← tail_init, shift_left]

def polar22 (x z a b u v c d : R) :=
  quad22 (x ⊞ u) (z ⊞ v) (a ⊞ c) (b ⊞ d) ⊟ quad22 x z a b ⊟ quad22 u v c d

theorem polar_plus (x y u v p q : R) :
    (x ⊞ y) ⊟ (u ⊞ v) ⊟ (p ⊞ q) = (x ⊟ u ⊟ p) ⊞ (y ⊟ v ⊟ q) := by
  rw [exchange, exchange]

theorem polar_minus (x y u v p q : R) :
    (x ⊟ y) ⊟ (u ⊟ v) ⊟ (p ⊟ q) = (x ⊟ u ⊟ p) ⊟ (y ⊟ v ⊟ q) := by
  rw [exchange_sub x y u v, exchange_sub (x ⊟ u) (y ⊟ v) p q]

theorem polar_formula (x z a b u v c d : R) :
    polar22 x z a b u v c d =
      (x ⊠ u ⊞ x ⊠ u) ⊞ ((a ⊠ v ⊞ c ⊠ z) ⊞ (a ⊠ v ⊞ c ⊠ z)) ⊟ (b ⊠ u ⊞ d ⊠ x) := by
  unfold polar22 quad22
  rw [polar_minus, polar_plus, polar_plus, mixed_rank_a, mixed_rank_b, mixed_rank_b]

theorem polar_x (x z a b : R) : polar22 x z a b one zero zero zero = x ⊞ x ⊟ b := by
  rw [polar_formula]
  repeat first | rw [mul_zero] | rw [zero_mul] | rw [one_mul] | rw [mul_one]
               | rw [add_zero] | rw [zero_add] | rw [sub_zero]
  all_goals exact zero_add _

theorem polar_z (x z a b : R) : polar22 x z a b zero one zero zero = a ⊞ a := by
  rw [polar_formula]
  repeat first | rw [mul_zero] | rw [zero_mul] | rw [one_mul] | rw [mul_one]
               | rw [add_zero] | rw [zero_add] | rw [sub_zero]
  all_goals exact zero_add _

theorem polar_a (x z a b : R) : polar22 x z a b zero zero one zero = z ⊞ z := by
  rw [polar_formula]
  repeat first | rw [mul_zero] | rw [zero_mul] | rw [one_mul] | rw [mul_one]
               | rw [add_zero] | rw [zero_add] | rw [sub_zero]
  all_goals exact zero_add _

theorem polar_b (x z a b : R) : polar22 x z a b zero zero zero one = neg x := by
  rw [polar_formula]
  repeat first | rw [mul_zero] | rw [zero_mul] | rw [one_mul] | rw [mul_one]
               | rw [add_zero] | rw [zero_add] | rw [sub_zero]
  all_goals exact zero_add _

theorem polar_rank_four (cancel2 : ∀ t : R, t ⊞ t = zero → t = zero) (x z a b : R)
    (h : ∀ u v c d : R, polar22 x z a b u v c d = zero) :
    x = zero ∧ z = zero ∧ a = zero ∧ b = zero := by
  have hd := h zero zero zero one
  rw [polar_b] at hd
  have hx := congrArg neg hd
  rw [neg_neg, neg_zero] at hx
  have hb := h one zero zero zero
  rw [polar_x, hx, add_zero] at hb
  have ha := h zero one zero zero
  have hz := h zero zero one zero
  rw [polar_z] at ha
  rw [polar_a] at hz
  exact ⟨hx,cancel2 _ hz,cancel2 _ ha,(eq_of_sub_eq_zero hb).symm⟩

end ResultantLab
end AppliedZKOpenAlgebraChallenge
#print axioms AppliedZKOpenAlgebraChallenge.nat_add_mul
#print axioms AppliedZKOpenAlgebraChallenge.nat_mul_assoc
#print axioms AppliedZKOpenAlgebraChallenge.nat_mul_left_comm
#print axioms AppliedZKOpenAlgebraChallenge.nat_sub_add_cancel
#print axioms AppliedZKOpenAlgebraChallenge.nat_eq_of_beq
#print axioms AppliedZKOpenAlgebraChallenge.nat_le_of_ble_eq_false
#print axioms AppliedZKOpenAlgebraChallenge.nat_pos_pow2
#print axioms AppliedZKOpenAlgebraChallenge.nat_pow2_add
#print axioms AppliedZKOpenAlgebraChallenge.CRing.add_zero
#print axioms AppliedZKOpenAlgebraChallenge.CRing.mul_one
#print axioms AppliedZKOpenAlgebraChallenge.CRing.right_distrib
#print axioms AppliedZKOpenAlgebraChallenge.CRing.neg_add
#print axioms AppliedZKOpenAlgebraChallenge.CRing.add_left_cancel
#print axioms AppliedZKOpenAlgebraChallenge.CRing.mul_zero
#print axioms AppliedZKOpenAlgebraChallenge.CRing.zero_mul
#print axioms AppliedZKOpenAlgebraChallenge.CRing.mul_neg
#print axioms AppliedZKOpenAlgebraChallenge.CRing.neg_mul
#print axioms AppliedZKOpenAlgebraChallenge.CRing.neg_neg
#print axioms AppliedZKOpenAlgebraChallenge.CRing.neg_zero
#print axioms AppliedZKOpenAlgebraChallenge.CRing.neg_add_rev
#print axioms AppliedZKOpenAlgebraChallenge.CRing.add_swap_mid
#print axioms AppliedZKOpenAlgebraChallenge.CRing.sub_self
#print axioms AppliedZKOpenAlgebraChallenge.CRing.sub_zero
#print axioms AppliedZKOpenAlgebraChallenge.CRing.sub_eq_zero_of_eq
#print axioms AppliedZKOpenAlgebraChallenge.CRing.eq_of_sub_eq_zero
#print axioms AppliedZKOpenAlgebraChallenge.CRing.ofNat_one
#print axioms AppliedZKOpenAlgebraChallenge.CRing.ofNat_add
#print axioms AppliedZKOpenAlgebraChallenge.CRing.ofNat_mul
#print axioms AppliedZKOpenAlgebraChallenge.CRing.sint_eval_norm
#print axioms AppliedZKOpenAlgebraChallenge.CRing.sint_eval_add
#print axioms AppliedZKOpenAlgebraChallenge.CRing.sint_eval_neg
#print axioms AppliedZKOpenAlgebraChallenge.CRing.sint_eval_mul
#print axioms AppliedZKOpenAlgebraChallenge.CRing.sint_eval_isZero
#print axioms AppliedZKOpenAlgebraChallenge.CRing.monEval_insert
#print axioms AppliedZKOpenAlgebraChallenge.CRing.monEval_mul
#print axioms AppliedZKOpenAlgebraChallenge.CRing.monCmp_eq
#print axioms AppliedZKOpenAlgebraChallenge.CRing.polyEval_insertTerm
#print axioms AppliedZKOpenAlgebraChallenge.CRing.polyEval_add
#print axioms AppliedZKOpenAlgebraChallenge.CRing.polyEval_neg
#print axioms AppliedZKOpenAlgebraChallenge.CRing.polyEval_mulTerm
#print axioms AppliedZKOpenAlgebraChallenge.CRing.polyEval_mul
#print axioms AppliedZKOpenAlgebraChallenge.CRing.polyEval_toPoly
#print axioms AppliedZKOpenAlgebraChallenge.CRing.ring_eq_of_norm
#print axioms AppliedZKOpenAlgebraChallenge.nat_lt_of_add_lt_add_right
#print axioms AppliedZKOpenAlgebraChallenge.nat_add_le_add_left
#print axioms AppliedZKOpenAlgebraChallenge.nat_mul_le_mul_left
#print axioms AppliedZKOpenAlgebraChallenge.zk_top_third_strict_linear_bound
#print axioms AppliedZKOpenAlgebraChallenge.polefree_core_3var
#print axioms AppliedZKOpenAlgebraChallenge.polefree_curvesum_28_quadratic_u
#print axioms AppliedZKOpenAlgebraChallenge.target1_zk_cauchy_top_third_linear_and_polefree_curvesum
#print axioms AppliedZKOpenAlgebraChallenge.polefree_curvesum_general_b
#print axioms AppliedZKOpenAlgebraChallenge.target2_dif_fourier_involution_and_hqz_level1_norm
#print axioms AppliedZKOpenAlgebraChallenge.bez_bot_block
#print axioms AppliedZKOpenAlgebraChallenge.bez_top_block
#print axioms AppliedZKOpenAlgebraChallenge.bez_split_four_blocks
#print axioms AppliedZKOpenAlgebraChallenge.bez_cross_x3_term
#print axioms AppliedZKOpenAlgebraChallenge.bez_cross_x2_term
#print axioms AppliedZKOpenAlgebraChallenge.target3_division_free_cubic_bezoutian_identity
#print axioms AppliedZKOpenAlgebraChallenge.target4_ritt_chebyshev_semigroup_and_commutation_defect
#print axioms AppliedZKOpenAlgebraChallenge.ritt_quadratic_commutation_defect_at_origin
#print axioms AppliedZKOpenAlgebraChallenge.three_mul_quartic_coeff1_identity
#print axioms AppliedZKOpenAlgebraChallenge.monic_quad_product_by_X
#print axioms AppliedZKOpenAlgebraChallenge.target5_three_mul_quartic_merge_and_four_mul_res22
#print axioms AppliedZKOpenAlgebraChallenge.babybear_and_goldilocks_ntt_field_certificates
#print axioms AppliedZKOpenAlgebraChallenge.zk_nonnative_ec_witness_column_collapse_table
#print axioms AppliedZKOpenAlgebraChallenge.cubic_bezoutian_entries_exact_plucker_syzygy
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.dot_origin
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.distribute_bit
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.shuffle_bits
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.dot_plus
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.interchange_bits
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.minors_symmetric
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.minors_kernel
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.common_null
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.hit_zero
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.hit_origin
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.decoder_cover
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.cover_swap23
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.cover_swap34
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.cover_cycle
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.reverse_or
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.cover_transpose
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.no_null_four
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.no_null_three
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.third_active
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.transfer_nulls
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.four_cannot_cover
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.four_impossible
#print axioms AppliedZKOpenAlgebraChallenge.MinorBound.five_products_required
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.incidence_terms
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.neg_cycle
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.shift_left
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.tail_init
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.drop_shared
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.rem1_rule
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.rem0_rule
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.minus_reorder
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.sub_remove_twice
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.pos_schur
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.rotate_a
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.negative_three
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.tail_left
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.schur_tail
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.schur_cross
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.horner_loop
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.horner_sub
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.cancel_pair
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.exchange_sub
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.det_cofactor_a
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.det_cofactor_c
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.collect_first_two
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.minus_first
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.tail_second
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.tail_corr
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.tail_square
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.tail_split
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.tail_ends
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.plucker_move
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.unit_det
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.syl21
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.quad_shift
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.quad_core
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.horner_shift
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.horner_last
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.horner_tail
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.mixed_rank_a
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.mixed_rank_b
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.edge_self
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.edge_flip
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.edge_unit
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.times_sub
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.sub_times
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.exchange
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.add_sub_cancel
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.sub_add_cancel
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.add_drop
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.sub_remove
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.neg_sub
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.twice_neg
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.left_swap
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.linear_x
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.linear_y
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.edge_split
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.pivot_first
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.pivot_second
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.five_gate_wedge
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.sym_eight_expansion
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.nine_gate_wedge
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.shear_input
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.shear_recover
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.shared_seven
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.rotate_top
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.sym_twenty_two
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.quartic_thirty_one
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.cofactor_second
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.symmetric_eight
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.collect_lead
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.collect_last
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.expanded_cubic
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.plucker_be
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.plucker_cancel
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.cubic_twelve
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.eval_linear
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.linear_sylvester
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.quadratic_norm
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.norm2_det
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.schur_neg
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.rem1_entry
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.rem0_entry
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.rem_norm_cancel
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.cubic_quadratic_six
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.horner_add
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.step_remainder
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.lift_remainder
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.monic_remainder_step
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.cubic_remainder
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.quartic_remainder
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.reduced_cubic
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.quartic_cubic_fifteen
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.monic_eval
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.outer_eval
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.inner_eval
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.ev4_neg
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.ev5_first
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.ev5_last
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.horner_diff
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.ev4_diff
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.row_one
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.row_two
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.row_three
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.diff_ev
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.difference_rows
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.quartic_divided_difference
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.incidence_row
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.incidence_other
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.incidence_linear
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.hex_plucker
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.incidence_difference
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.all_five_relations
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.res22_difference
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.shifted_y
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.polar_plus
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.polar_minus
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.polar_formula
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.polar_x
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.polar_z
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.polar_a
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.polar_b
#print axioms AppliedZKOpenAlgebraChallenge.ResultantLab.polar_rank_four
