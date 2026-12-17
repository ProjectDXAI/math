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
  · have rearrange (a b c : R) :
        add (mul (add c (neg (add a b))) c) (mul a b) =
        mul (add a (add c (neg (add a b)))) (add b (add c (neg (add a b)))) := by
      have left (t u v : R) : add t (add v (neg (add t u))) = sub v u := by
        rw [neg_add_rev, ← add_assoc, add_comm t v, add_assoc, ← add_assoc t, add_neg, zero_add]
        rfl
      have h : add b (add c (neg (add a b))) = sub c a := by
        rw [add_comm a b, left]
      rw [h, left]
      let env : Nat → R | 0 => a | 1 => b | _ => c
      let x := RExpr.var 0
      let y := RExpr.var 1
      let z := RExpr.var 2
      exact ring_eq_of_norm env
        (RExpr.add (RExpr.mul (RExpr.sub z (RExpr.add x y)) z) (RExpr.mul x y))
        (RExpr.mul (RExpr.sub z y) (RExpr.sub z x)) rfl
    have h : mul (mul r1 r2) (sq v0) = mul (mul v0 r1) (mul v0 r2) := by
      unfold sq
      rw [mul_comm (mul r1 r2), mul_assoc, mul_assoc, ← mul_assoc v0 r1, mul_comm v0 r1,
          mul_assoc]
    rw [h, neg_mul, mul_comm (add r1 r2), left_distrib]
    exact rearrange _ _ _

theorem bez_top_block {R : Type} [CRing R] (a2 b2 X Y : R) :
    sub (mul (add (cube X) (mul a2 (sq X))) (add (cube Y) (mul b2 (sq Y))))
        (mul (add (cube Y) (mul a2 (sq Y))) (add (cube X) (mul b2 (sq X)))) =
    mul (sub X Y) (mul (sub b2 a2) (mul (sq X) (sq Y))) := by
  have fac (z t : R) : add (cube z) (mul t (sq z)) = mul (add z t) (sq z) := by
    rw [right_distrib, mul_comm z (sq z)]
    rfl
  have pair (a b u v : R) : mul (mul a u) (mul b v) = mul (mul a b) (mul u v) := by
    rw [mul_assoc, ← mul_assoc u b, mul_comm u b, mul_assoc b u, mul_assoc]
  have cross (x y a b : R) :
      sub (mul (add x a) (add y b)) (mul (add y a) (add x b)) =
      mul (sub x y) (sub b a) := by
    let env : Nat → R | 0 => x | 1 => y | 2 => a | _ => b
    let u := RExpr.var 0
    let v := RExpr.var 1
    let r := RExpr.var 2
    let s := RExpr.var 3
    exact ring_eq_of_norm env
      (RExpr.sub (RExpr.mul (RExpr.add u r) (RExpr.add v s)) (RExpr.mul (RExpr.add v r) (RExpr.add u s)))
      (RExpr.mul (RExpr.sub u v) (RExpr.sub s r)) rfl
  rw [fac, fac, fac, fac, pair, pair (add Y a2), mul_comm (sq Y) (sq X), ← mul_assoc (sub X Y), ← cross]
  unfold sub
  rw [right_distrib _ (neg _) (mul (sq X) (sq Y)), neg_mul]

theorem bez_bot_block {R : Type} [CRing R] (a1 a0 b1 b0 : R) (X Y : R) :
    sub (mul (add (mul a1 X) a0) (add (mul b1 Y) b0))
        (mul (add (mul a1 Y) a0) (add (mul b1 X) b0)) =
    mul (sub X Y) (sub (mul a1 b0) (mul a0 b1)) := by
  
  have h1 : ∀ (u0 v0 dX dY : R),
      sub (mul (add dX u0) (add dY v0)) (mul (add dY u0) (add dX v0)) =
      sub (sub (mul dX v0) (mul dY v0)) (sub (mul dX u0) (mul dY u0)) := by
    intro u0 v0 dX dY
    let env : Nat → R | 0 => u0 | 1 => v0 | 2 => dX | _ => dY
    let eu := RExpr.var 0; let ev := RExpr.var 1; let ex := RExpr.var 2; let ey := RExpr.var 3
    exact ring_eq_of_norm env
      (RExpr.sub (RExpr.mul (RExpr.add ex eu) (RExpr.add ey ev))
                 (RExpr.mul (RExpr.add ey eu) (RExpr.add ex ev)))
      (RExpr.sub (RExpr.sub (RExpr.mul ex ev) (RExpr.mul ey ev))
                 (RExpr.sub (RExpr.mul ex eu) (RExpr.mul ey eu))) rfl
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
    let env : Nat → R
      | 0 => mul (mul a1 Y) (mul b1 X)
      | 1 => mul (mul a1 X) b0
      | 2 => mul a0 (mul b1 Y)
      | 3 => mul a0 b0
      | _ => zero
    
    let env4 : Nat → R
      | 0 => mul (mul a1 Y) (mul b1 X)
      | 1 => mul a0 b0
      | 2 => sub (mul (mul a1 X) b0) (mul (mul a1 Y) b0)
      | _ => sub (mul (mul b1 X) a0) (mul (mul b1 Y) a0)
    
    clear h1 env env4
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
    let env : Nat → R | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3 | 4 => t4 | _ => t5
    exact ring_eq_of_norm env
      (RExpr.add (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1))
                            (RExpr.add (RExpr.var 2) (RExpr.var 3)))
                 (RExpr.add (RExpr.var 4) (RExpr.var 5)))
      (RExpr.add (RExpr.add (RExpr.var 5) (RExpr.var 0))
                 (RExpr.add (RExpr.add (RExpr.var 2) (RExpr.var 4))
                            (RExpr.add (RExpr.var 1) (RExpr.var 3)))) rfl
  exact hPerm6 _ _ _ _ _ _

theorem target4_ritt_chebyshev_semigroup_and_commutation_defect {R : Type} [CRing R]
    (x z : R) :
    let T2 := fun t : R => sub (sq t) (ofNat 2)
    let T3 := fun t : R => sub (cube t) (mul (ofNat 3) t)
    T2 (T3 x) = T3 (T2 x) ∧
    sub (sq (add (sq z) one)) (mul (ofNat 2) (sq z)) = add (sq (sq z)) one := by
  dsimp only
  refine And.intro ?_ ?_
  · have small (z : R) :
        sub (mul z (sq (sub z (ofNat 3)))) (ofNat 2) =
          sub (cube (sub z (ofNat 2))) (mul (ofNat 3) (sub z (ofNat 2))) := by
      let env : Nat → R := fun _ => z
      let u := RExpr.var 0
      let a := RExpr.sub u (RExpr.cNat 3)
      let b := RExpr.sub u (RExpr.cNat 2)
      exact ring_eq_of_norm env
        (RExpr.sub (RExpr.mul u (RExpr.mul a a)) (RExpr.cNat 2))
        (RExpr.sub (RExpr.mul (RExpr.mul b b) b) (RExpr.mul (RExpr.cNat 3) b)) rfl
    have fac : sub (cube x) (mul (ofNat 3) x) = mul x (sub (sq x) (ofNat 3)) := by
      unfold sub
      rw [left_distrib, mul_neg, mul_comm x (sq x), mul_comm x (ofNat 3)]
      rfl
    have ps (a b : R) : sq (mul a b) = mul (sq a) (sq b) := by
      unfold sq
      rw [mul_assoc, ← mul_assoc b a, mul_comm b a, mul_assoc a b, mul_assoc]
    rw [fac, ps, small]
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

/- A rim is a simultaneous Horner expansion in a single left coordinate.
   Right coefficients are actual functions shared across every left input. -/
namespace Channel
open CRing
variable {R X Y Z : Type} [CRing R]

theorem exchange (a b c d : R) :
    mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  rw [mul_assoc, ← mul_assoc b c, mul_comm b c, mul_assoc c, mul_assoc]

theorem swap (a b c : R) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem minusLeft (a b c : R) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem minusRight (a b c : R) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub
  rw [left_distrib, mul_neg]

theorem cancelPlus (a b : R) : sub (add a b) b = a := by
  unfold sub
  rw [add_assoc, add_neg, add_zero]

theorem restore (a b : R) : add (sub a b) b = a := by
  unfold sub
  rw [add_assoc, neg_add, add_zero]

def pw (x : R) : Nat → R
  | 0 => one
  | n+1 => mul x (pw x n)

theorem pwOne (x : R) : pw x 1 = x := mul_one x
theorem pwTwo (x : R) : pw x 2 = sq x := by change mul x (pw x 1) = _; rw [pwOne]; rfl
theorem pwAdd (x : R) (m n : Nat) : pw x (m+n) = mul (pw x m) (pw x n) := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih => rw [Nat.add_succ, pw, ih, pw, swap x]

theorem pwProduct (a b : R) (n : Nat) : pw (mul a b) n = mul (pw a n) (pw b n) := by
  induction n with
  | zero => exact (one_mul one).symm
  | succ n ih => rw [pw, ih, pw, pw, exchange]

theorem pwUnit (n : Nat) : pw (one : R) n = one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw, ih, one_mul]

theorem pwInverse {u v : R} (h : mul u v = one) (n : Nat) : mul (pw u n) (pw v n) = one := by
  rw [← pwProduct, h, pwUnit]

theorem pwIterate (x : R) (m n : Nat) : pw (pw x m) n = pw x (m*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw, ih, Nat.mul_succ, pwAdd, mul_comm]

inductive Sep (R X Y : Type) [CRing R] : Nat → (X → Y → R) → Prop where
  | nil {F} : (∀ a b, F a b = zero) → Sep R X Y 0 F
  | cons {n F G} (u : X → R) (v : Y → R) : Sep R X Y n G →
      (∀ a b, F a b = add (mul (u a) (v b)) (G a b)) → Sep R X Y (n+1) F

variable {n m : Nat} {F G : X → Y → R} {x : X → R}

theorem sepCongr (h : Sep R X Y n F) (e : ∀ a b, F a b = G a b) : Sep R X Y n G := by
  cases h with
  | nil t => exact .nil (fun a b => (e a b).symm.trans (t a b))
  | cons u v k t => exact .cons u v k (fun a b => (e a b).symm.trans (t a b))

theorem sepSimple (u : X → R) (v : Y → R) :
    Sep R X Y 1 (fun a b => mul (u a) (v b)) :=
  .cons u v (.nil (F := fun _ _ => zero) (fun _ _ => rfl)) (fun _ _ => (add_zero _).symm)

theorem sepScale (h : Sep R X Y n F) (g : X → R) :
    Sep R X Y n (fun a b => mul (g a) (F a b)) := by
  induction h with
  | nil t => exact .nil (by intro a b; rw [t, mul_zero])
  | cons u v _ t ih =>
    exact .cons (fun a => mul (g a) (u a)) v ih (by intro a b; rw [t, left_distrib, mul_assoc])

theorem sepFold (h : Sep R X Y n F) (f : Z → Y) :
    Sep R X Z n (fun a b => F a (f b)) := by
  induction h with
  | nil t => exact .nil (fun a b => t a (f b))
  | cons u v _ t ih => exact .cons u (fun b => v (f b)) ih (fun a b => t a (f b))

theorem sepLeft (h : Sep R X Y n F) (f : Z → X) :
    Sep R Z Y n (fun a b => F (f a) b) := by
  induction h with
  | nil t => exact .nil (fun a b => t (f a) b)
  | cons u v _ t ih => exact .cons (fun a => u (f a)) v ih (fun a b => t (f a) b)

theorem sepTranspose (h : Sep R X Y n F) : Sep R Y X n (fun a b => F b a) := by
  induction h with
  | nil t => exact .nil (fun a b => t b a)
  | cons u v _ t ih => exact .cons v u ih (by intro a b; rw [t, mul_comm])

theorem sepAdd (h : Sep R X Y n F) (g : Sep R X Y m G) :
    Sep R X Y (m+n) (fun a b => add (F a b) (G a b)) := by
  induction h with
  | nil t => exact sepCongr g (by intro a b; rw [t, zero_add])
  | cons u v _ t ih => exact .cons u v ih (by intro a b; rw [t, add_assoc])

inductive Rim (x : X → R) : Nat → (X → Y → R) → Prop where
  | base {F : X → Y → R} (c : Y → R) : (∀ a b, F a b = c b) → Rim x 0 F
  | step {n : Nat} {F G : X → Y → R} (c : Y → R) : Rim x n G →
      (∀ a b, F a b = add (c b) (mul (x a) (G a b))) → Rim x (n+1) F

theorem rimCongr (h : Rim x n F) (e : ∀ a b, F a b = G a b) : Rim x n G := by
  cases h with
  | base c t => exact .base c (fun a b => (e a b).symm.trans (t a b))
  | step c k t => exact .step c k (fun a b => (e a b).symm.trans (t a b))

theorem rimChannels (h : Rim x n F) : Sep R X Y (n+1) F := by
  induction h with
  | base c t => exact sepCongr (sepSimple (fun _ => one) c) (by intro a b; rw [one_mul, t])
  | step c _ t ih =>
    exact .cons (fun _ => one) c (sepScale ih x) (by intro a b; rw [one_mul, t])

theorem rimConst (x : X → R) (c : Y → R) (n : Nat) : Rim x n (fun _ b => c b) := by
  induction n generalizing c with
  | zero => exact .base c (fun _ _ => rfl)
  | succ n ih =>
    exact .step c (ih (fun _ : Y => zero)) (by intro a b; rw [mul_zero, add_zero])

theorem rimUp (h : Rim x n F) : Rim x (n+1) F := by
  induction h with
  | base c t => exact rimCongr (rimConst x c 1) (fun a b => (t a b).symm)
  | step c _ t ih => exact .step c ih t

theorem rimPad (h : Rim x n F) (m : Nat) : Rim x (n+m) F := by
  induction m with
  | zero => exact h
  | succ _ ih => exact rimUp ih

theorem rimShift (h : Rim x n F) : Rim x (n+1) (fun a b => mul (x a) (F a b)) :=
  .step (fun _ => zero) h (fun _ _ => (zero_add _).symm)

theorem rimVar (x : X → R) : Rim x 1 (fun a (_ : Y) => x a) :=
  rimCongr (rimShift (rimConst x (fun _ => one) 0)) (fun _ _ => mul_one _)

theorem rimScale (h : Rim x n F) (g : Y → R) :
    Rim x n (fun a b => mul (g b) (F a b)) := by
  induction h with
  | base c t => exact .base (fun b => mul (g b) (c b)) (by intro a b; rw [t])
  | step c _ t ih =>
    exact .step (fun b => mul (g b) (c b)) ih (by intro a b; rw [t, left_distrib, swap (g b)])

theorem rimBottom (h : Rim x n F) (hn : n = 0) : ∃ c : Y → R, ∀ a b, F a b = c b := by
  cases h with
  | base c t => exact ⟨c,t⟩
  | step c _ t => exact False.elim (Nat.noConfusion hn)

theorem rimPeel (h : Rim x n F) (hn : n = m+1) :
    ∃ (c : Y → R) (G : X → Y → R), Rim x m G ∧ ∀ a b, F a b = add (c b) (mul (x a) (G a b)) := by
  cases h with
  | base c t => exact False.elim (Nat.noConfusion hn)
  | @step k _ T c s t =>
    have e : k = m := Nat.succ.inj hn
    rw [e] at s
    exact ⟨c,T,s,t⟩

theorem rimSum (h : Rim x n F) (k : Rim x n G) : Rim x n (fun a b => add (F a b) (G a b)) := by
  induction h generalizing G with
  | base c t =>
    obtain ⟨d,s⟩ := rimBottom k rfl
    exact .base (fun b => add (c b) (d b)) (by intro a b; rw [t,s])
  | step c _ t ih =>
    obtain ⟨d,_,h,s⟩ := rimPeel k rfl
    exact .step (fun b => add (c b) (d b)) (ih h)
      (by intro a b; rw [t,s,add_swap_mid,left_distrib])

theorem rimMul (h : Rim x n F) (g : Rim x m G) :
    Rim x (m+n) (fun a b => mul (F a b) (G a b)) := by
  induction h with
  | base c t => exact rimCongr (rimScale g c) (by intro a b; rw [t])
  | @step n H T c _ t ih =>
    apply rimCongr (rimSum (rimPad (rimScale g c) (n+1)) (rimShift ih))
    intro a b
    rw [t, right_distrib, mul_assoc]

theorem rimPow (h : Rim x n F) (d : Nat) : Rim x (n*d) (fun a b => pw (F a b) d) := by
  induction d with
  | zero => exact rimConst x (fun _ => one) 0
  | succ d ih => rw [Nat.mul_succ]; exact rimMul h ih

theorem rimLinear (x : X → R) (a b : Y → R) :
    Rim x 1 (fun t y => add (a y) (mul (x t) (b y))) :=
  .step a (rimConst x b 0) (fun _ _ => rfl)

theorem rimAffine (x : X → R) (a b : R) :
    Rim x 1 (fun t (_ : Y) => add (mul a (x t)) b) :=
  rimCongr (rimLinear x (fun _ => b) (fun _ => a)) (by intro u v; rw [add_comm, mul_comm])

theorem rimKernel (h : Rim x n F) (y : Y → R) (d : Nat) :
    Rim x (n*d) (fun a b => pw (add one (mul (F a b) (y b))) d) := by
  apply rimPow
  exact rimCongr (rimSum (rimConst x (fun _ => one) n) (rimScale h y)) (by intro a b; rw [mul_comm])

def circuit (A : Nat → X → Y → R) : Nat → X → Y → R
  | 0, _, _ => one
  | w+1, a, b => mul (A w a b) (circuit A w a b)

theorem rimProduct (A : Nat → X → Y → R) (h : ∀ i, Rim x n (A i)) (w : Nat) :
    Rim x (n*w) (circuit A w) := by
  induction w with
  | zero => exact rimConst x (fun _ => one) 0
  | succ w ih => rw [Nat.mul_succ]; exact rimMul (h w) ih

theorem productChannels (A : Nat → X → Y → R) (h : ∀ i, Rim x n (A i)) (w : Nat) :
    Sep R X Y (n*w+1) (circuit A w) := rimChannels (rimProduct A h w)

theorem affineChannels (x : X → R) (a b : Nat → R) (v : Nat → Y → R) (w d : Nat) :
    Sep R X Y (d*w+1) (circuit (fun i t y => pw (add one (mul (add (mul (a i) (x t)) (b i)) (v i y))) d) w) := by
  apply productChannels (x := x)
  intro i
  have h := rimKernel (rimAffine x (a i) (b i)) (v i) d
  rw [Nat.one_mul] at h
  exact h

theorem productScale (A : Nat → X → Y → R) (s : X → R) (w : Nat) (a : X) (b : Y) :
    circuit (fun i t y => mul (s t) (A i t y)) w a b =
    mul (pw (s a) w) (circuit A w a b) := by
  induction w with
  | zero => exact (one_mul one).symm
  | succ w ih => rw [circuit, ih, pw, circuit, exchange]

theorem clearChannels (A : Nat → X → Y → R) (s t : X → R)
    (inv : ∀ a, mul (t a) (s a) = one) (h : ∀ i, Rim x n (fun a b => mul (s a) (A i a b))) (w : Nat) :
    Sep R X Y (n*w+1) (circuit A w) := by
  apply sepCongr (sepScale (productChannels _ h w) (fun a => pw (t a) w))
  intro a b
  rw [productScale A s, ← mul_assoc, pwInverse (inv a), one_mul]

/- Eliminate one separated summand without dividing by its first entry. -/
abbrev Matrix (R : Type) := Nat → Nat → R
def border (g : Nat → R) (A : Matrix R) : Matrix R :=
  fun i j => sub (mul (g 0) (A (i+1) (j+1))) (mul (g (i+1)) (A 0 (j+1)))
def wedge (g u : Nat → R) (i : Nat) := sub (mul (g 0) (u (i+1))) (mul (g (i+1)) (u 0))

variable {A B : Matrix R}

theorem subSums (a b c d : R) : sub (add a b) (add c d) = add (sub a c) (sub b d) := by
  unfold sub
  rw [neg_add_rev, add_swap_mid]

theorem borderCons (g u v : Nat → R) (e : ∀ i j, A i j = add (mul (u i) (v j)) (B i j))
    (i j : Nat) : border g A i j = add (mul (wedge g u i) (v (j+1))) (border g B i j) := by
  unfold border wedge
  rw [e, e 0, left_distrib, left_distrib (g (i+1)), subSums, minusLeft,
      mul_assoc, mul_assoc (g (i+1))]

theorem wedgeSelf (u : Nat → R) (i : Nat) : wedge u u i = zero := by
  unfold wedge
  rw [mul_comm, sub_self]

theorem borderKills (u v : Nat → R) (e : ∀ i j, A i j = add (mul (u i) (v j)) (B i j))
    (i j : Nat) : border u A i j = border u B i j := by
  rw [borderCons u u v e, wedgeSelf, zero_mul, zero_add]

theorem borderPreserves (g : Nat → R) (h : Sep R Nat Nat n A) : Sep R Nat Nat n (border g A) := by
  induction h with
  | nil t => exact .nil (by intro a b; unfold border; rw [t,t, mul_zero,mul_zero,sub_self])
  | cons u v _ t ih => exact .cons (wedge g u) (fun j => v (j+1)) ih (borderCons g u v t)

def SplitZero (R : Type) [CRing R] := ∀ a : R, a = zero ∨ a ≠ zero
def NoZD (R : Type) [CRing R] := ∀ a b : R, a ≠ zero → b ≠ zero → mul a b ≠ zero

theorem borderDrop (split : SplitZero R) (h : Sep R Nat Nat n A) (hn : A 0 0 ≠ zero) :
    ∃ (g : Nat → R) (k : Nat), n = k+1 ∧ g 0 ≠ zero ∧ Sep R Nat Nat k (border g A) := by
  induction h with
  | nil t => exact False.elim (hn (t 0 0))
  | @cons k C D u v h t ih =>
    cases split (u 0) with
    | inr nz =>
      exact ⟨u,k,rfl,nz,sepCongr (borderPreserves u h) (fun i j => (borderKills u v t i j).symm)⟩
    | inl zz =>
      have nd : D 0 0 ≠ zero := by
        intro e
        apply hn
        rw [t,zz,zero_mul,zero_add,e]
      obtain ⟨g,l,eq,ng,rest⟩ := ih nd
      exact ⟨g,l+1,congrArg Nat.succ eq,ng,.cons (wedge g u) (fun j => v (j+1)) rest (borderCons g u v t)⟩

def Triangle (n : Nat) (A : Matrix R) : Prop :=
  (∀ i, i < n → A i i ≠ zero) ∧ (∀ i j, i < j → j < n → A i j = zero)

theorem triangleFirst (h : Triangle (n+1) A) : A 0 0 ≠ zero := h.1 0 (Nat.zero_lt_succ _)
theorem triangleTop (h : Triangle (n+1) A) (j : Nat) (t : j < n) : A 0 (j+1) = zero :=
  h.2 0 (j+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ t)

def tailM (A : Matrix R) : Matrix R := fun i j => A (i+1) (j+1)
theorem triangleTail (h : Triangle (n+1) A) : Triangle n (tailM A) :=
  ⟨fun _ e => h.1 _ (Nat.succ_lt_succ e),fun _ _ e f => h.2 _ _ (Nat.succ_lt_succ e) (Nat.succ_lt_succ f)⟩

theorem borderValue (g : Nat → R) (h : Triangle (n+1) A) (i j : Nat) (t : j < n) :
    border g A i j = mul (g 0) (tailM A i j) := by
  unfold border
  rw [triangleTop h j t, mul_zero, sub_zero]
  rfl

theorem triangleBorder (dom : NoZD R) {g : Nat → R} (nz : g 0 ≠ zero) (h : Triangle (n+1) A) :
    Triangle n (border g A) := by
  constructor
  · intro i t
    rw [borderValue g h i i t]
    exact dom _ _ nz ((triangleTail h).1 i t)
  · intro i j e f
    rw [borderValue g h i j f, (triangleTail h).2 i j e f, mul_zero]

theorem triangleLower (split : SplitZero R) (dom : NoZD R)
    (h : Triangle m A) (s : Sep R Nat Nat n A) : m ≤ n := by
  induction m generalizing n A with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨g,k,e,nz,r⟩ := borderDrop split s (triangleFirst h)
    rw [e]
    exact Nat.succ_le_succ (ih (triangleBorder dom nz h) r)

theorem sampledLower (split : SplitZero R) (dom : NoZD R) (a : Nat → X) (b : Nat → Y)
    (h : Triangle m (fun i j => F (a i) (b j))) (s : Sep R X Y n F) : m ≤ n :=
  triangleLower split dom h (sepFold (sepLeft s a) b)

theorem foldedLower (split : SplitZero R) (dom : NoZD R) (a : Nat → X) (b : Nat → Z) (f : Z → Y)
    (h : Triangle m (fun i j => F (a i) (f (b j)))) (s : Sep R X Y n F) : m ≤ n :=
  sampledLower split dom a b h (sepFold s f)

/- First-row Laplace expansion, with a recursive alternating sum. -/
def alt : Nat → (Nat → R) → R
  | 0, _ => zero
  | n+1, a => sub (a 0) (alt n (fun i => a (i+1)))

theorem altZero (f : Nat → R) (e : ∀ i, i < n → f i = zero) : alt n f = zero := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [alt, e 0 (Nat.zero_lt_succ _), ih _ (fun i h => e (i+1) (Nat.succ_lt_succ h)), sub_zero]

def omitCol (A : Matrix R) (k : Nat) : Matrix R :=
  fun i j => A (i+1) (if Nat.ble k j then j+1 else j)

def laplace : Nat → Matrix R → R
  | 0, _ => one
  | n+1, A => alt (n+1) (fun k => mul (A 0 k) (laplace n (omitCol A k)))

def diagonal : Nat → Matrix R → R
  | 0, _ => one
  | n+1, A => mul (A 0 0) (diagonal n (tailM A))

omit [CRing R] in
theorem omitFirst (A : Matrix R) (i j : Nat) : omitCol A 0 i j = tailM A i j := by
  unfold omitCol
  rw [Nat.ble_eq_true_of_le (Nat.zero_le j)]
  rfl

theorem triangleOmit (h : Triangle (n+1) A) : Triangle n (omitCol A 0) := by
  constructor
  · intro i hi; rw [omitFirst]; exact (triangleTail h).1 i hi
  · intro i j hi hj; rw [omitFirst]; exact (triangleTail h).2 i j hi hj

theorem laplaceTop (h : Triangle (n+1) A) :
    laplace (n+1) A = mul (A 0 0) (laplace n (omitCol A 0)) := by
  rw [laplace, alt, altZero, sub_zero]
  intro i t
  rw [triangleTop h i t, zero_mul]

theorem diagonalCongr (e : ∀ i, A i i = B i i) (k : Nat) : diagonal k A = diagonal k B := by
  induction k generalizing A B with
  | zero => rfl
  | succ k ih => rw [diagonal,diagonal,e,ih (A := tailM A) (B := tailM B) (fun i => e (i+1))]

theorem triangleDet (h : Triangle n A) : laplace n A = diagonal n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [laplaceTop h, ih (triangleOmit h), diagonal,
        diagonalCongr (A := omitCol A 0) (B := tailM A) (fun i => omitFirst A i i)]

theorem diagNZ (dom : NoZD R) (unit : (one : R) ≠ zero) (h : Triangle n A) : diagonal n A ≠ zero := by
  induction n generalizing A with
  | zero => exact unit
  | succ n ih => exact dom _ _ (triangleFirst h) (ih (triangleTail h))

theorem minorNZ (dom : NoZD R) (unit : (one : R) ≠ zero) (h : Triangle n A) : laplace n A ≠ zero := by
  rw [triangleDet h]
  exact diagNZ dom unit h

def lowerToeplitz (a : Nat → R) : Matrix R :=
  fun i j => if Nat.ble j i then a (i-j) else zero

theorem toeDiag (a : Nat → R) (i : Nat) : lowerToeplitz a i i = a 0 := by
  unfold lowerToeplitz
  rw [Nat.ble_eq_true_of_le (Nat.le_refl _),Nat.sub_self]
  rfl

theorem toeUpper (a : Nat → R) {i j : Nat} (e : i < j) : lowerToeplitz a i j = zero := by
  unfold lowerToeplitz
  cases eq : Nat.ble j i with
  | false => rfl
  | true => exact False.elim (Nat.not_le_of_lt e (Nat.le_of_ble_eq_true eq))

theorem toeTriangle (a : Nat → R) (e : a 0 ≠ zero) (n : Nat) : Triangle n (lowerToeplitz a) :=
  ⟨fun i _ => by rw [toeDiag]; exact e, fun _ _ t _ => toeUpper a t⟩

theorem constantDiagonal (r : R) (e : ∀ i, A i i = r) (n : Nat) : diagonal n A = pw r n := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => rw [diagonal,e,ih (A := tailM A) (fun i => e (i+1)),pw]

theorem toeDet (a : Nat → R) (e : a 0 ≠ zero) (n : Nat) :
    laplace n (lowerToeplitz a) = pw (a 0) n := by
  rw [triangleDet (toeTriangle a e n), constantDiagonal _ (toeDiag a)]

theorem toeLower (split : SplitZero R) (dom : NoZD R) (a : Nat → R) (e : a 0 ≠ zero)
    (s : Sep R Nat Nat n (lowerToeplitz a)) (m : Nat) : m ≤ n :=
  triangleLower split dom (toeTriangle a e m) s

def newton (z : Nat → R) (t : R) : Nat → R
  | 0 => one
  | j+1 => mul (sub t (z j)) (newton z t j)
def vand (z : Nat → R) : Matrix R := fun i j => newton z (z i) j

theorem newtonRim (z : Nat → R) (j : Nat) :
    Rim (fun t : R => t) j (fun t (_ : Y) => newton z t j) := by
  induction j with
  | zero => exact rimConst _ (fun _ => one) 0
  | succ j ih =>
    have h : Rim (fun t : R => t) 1 (fun t (_ : Y) => sub t (z j)) := by
      apply rimCongr (rimAffine _ one (neg (z j)))
      intro a b; rw [one_mul]; rfl
    exact rimMul h ih

theorem newtonZero (z : Nat → R) {i j : Nat} (h : i < j) : newton z (z i) j = zero := by
  induction j with
  | zero => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ j ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with
    | inl e => rw [e,newton,sub_self,zero_mul]
    | inr t => rw [newton,ih t,mul_zero]

theorem newtonNZ (dom : NoZD R) (unit : (one : R) ≠ zero)
    (z : Nat → R) (r : R) (e : ∀ i, i < n → r ≠ z i) : newton z r n ≠ zero := by
  induction n with
  | zero => exact unit
  | succ n ih =>
    exact dom _ _ (fun h => e n (Nat.lt_succ_self _) (eq_of_sub_eq_zero h))
      (ih (fun i t => e i (Nat.lt_trans t (Nat.lt_succ_self _))))

theorem vandTriangle (dom : NoZD R) (unit : (one : R) ≠ zero) (z : Nat → R)
    (e : ∀ i j, i < j → j < n → z j ≠ z i) : Triangle n (vand z) :=
  ⟨fun i t => newtonNZ dom unit z (z i) (fun k h => e k i h t),fun _ _ h _ => newtonZero z h⟩

theorem vandDet (dom : NoZD R) (unit : (one : R) ≠ zero) (z : Nat → R)
    (e : ∀ i j, i < j → j < n → z j ≠ z i) :
    laplace n (vand z) = diagonal n (fun i _ => newton z (z i) i) :=
  (triangleDet (vandTriangle dom unit z e)).trans (diagonalCongr (A := vand z) (B := fun i _ => newton z (z i) i) (fun _ => rfl) n)

theorem vandNonzero (dom : NoZD R) (unit : (one : R) ≠ zero) (z : Nat → R)
    (e : ∀ i j, i < j → j < n → z j ≠ z i) : laplace n (vand z) ≠ zero :=
  minorNZ dom unit (vandTriangle dom unit z e)

theorem vandLower (split : SplitZero R) (dom : NoZD R) (unit : (one : R) ≠ zero) (z : Nat → R)
    (e : ∀ i j, i < j → j < m → z j ≠ z i) (s : Sep R Nat Nat n (vand z)) : m ≤ n :=
  triangleLower split dom (vandTriangle dom unit z e) s

/- The split conic and its centered involution. -/
def chord (z t a b : R) := add (mul z a) (mul t b)
theorem two : ofNat (R := R) 2 = add one one := by
  change add (ofNat 1) one = _
  rw [ofNat_one]
theorem twice (a : R) : mul (ofNat 2) a = add a a := by rw [two,right_distrib,one_mul]
theorem four : ofNat (R := R) 4 = add (ofNat 2) (ofNat 2) := ofNat_add 2 2
theorem sqMul (u v : R) : sq (mul u v) = mul (sq u) (sq v) := exchange u v u v
theorem sumSquare (u v : R) :
    sq (add u v) = add (add (sq u) (sq v)) (mul (ofNat 2) (mul u v)) := by
  unfold sq
  rw [twice, right_distrib, left_distrib, left_distrib v, mul_comm v u,add_swap_mid]
  rw [add_assoc, ← add_assoc (mul u v), add_comm (add (mul u v) (mul u v)),← add_assoc]

theorem unitSquare {u v : R} (e : mul u v = one) :
    sq (add u v) = add (add (sq u) (sq v)) (ofNat 2) := by
  rw [sumSquare,e,mul_one]

theorem chordSum (z t a b : R) :
    add (chord z t a b) (chord z t b a) = mul (add z t) (add a b) := by
  unfold chord
  rw [add_swap_mid, ← left_distrib, ← left_distrib t, add_comm b a, right_distrib]

theorem expandPair (a b c d : R) : mul (add a b) (add c d) =
    add (add (mul a c) (mul b d)) (add (mul a d) (mul b c)) := by
  rw [right_distrib, left_distrib, left_distrib b, add_assoc,
      ← add_assoc (mul a d), add_comm (add (mul a d) (mul b c)), ← add_assoc]

theorem chordProd {z t a b : R} (h : mul z t = one) (k : mul a b = one) :
    mul (chord z t a b) (chord z t b a) = add (add (sq z) (sq t)) (add (sq a) (sq b)) := by
  unfold chord
  rw [expandPair, exchange z a z b, exchange t b t a, exchange z a t a, exchange t b z b,
      mul_comm t z, mul_comm b a, h,k,one_mul,one_mul,mul_one,mul_one]
  rfl

theorem removeTwo (a b : R) : sub (add (add a (ofNat 2)) (add b (ofNat 2))) (ofNat 4) = add a b := by
  rw [four,add_swap_mid,cancelPlus]

theorem centeredProduct {z t a b : R} (h : mul z t = one) (k : mul a b = one) :
    mul (chord z t a b) (chord z t b a) =
    sub (add (sq (add z t)) (sq (add a b))) (ofNat 4) := by
  rw [chordProd h k,unitSquare h,unitSquare k,removeTwo]

theorem unitChord {z t a b : R} (h : mul z t = one) (k : mul a b = one) :
    mul (mul z a) (mul t b) = one := by rw [exchange,h,k,one_mul]

theorem shiftChord {z t a b : R} (k : mul a b = one) :
    chord (mul z a) (mul t b) b a = add z t := by
  unfold chord
  rw [mul_assoc,mul_assoc t,mul_comm b a,k,mul_one,mul_one]

theorem chordRec {a b : R} (k : mul a b = one) (z t : R) :
    chord (mul z a) (mul t b) a b = sub (mul (add a b) (chord z t a b)) (add z t) := by
  have e := chordSum (mul z a) (mul t b) a b
  have u : chord (mul z a) (mul t b) b a = add z t := by
    unfold chord
    rw [mul_assoc,mul_assoc t,mul_comm b a,k,mul_one,mul_one]
  rw [u, mul_comm (add (mul z a) (mul t b))] at e
  change _ = sub (mul (add a b) (add (mul z a) (mul t b))) _
  rw [← e,cancelPlus]

theorem conicCore (x u v a : R) (s : add u v = mul x a)
    (p : mul u v = sub (add (sq x) (sq a)) (ofNat 4)) :
    sub (add (sq x) (sq u)) (mul (mul x a) u) = sub (ofNat 4) (sq a) := by
  rw [← s, right_distrib, mul_comm v u]
  change sub (add (sq x) (sq u)) (add (sq u) (mul u v)) = _
  rw [p]
  let env : Nat → R | 0 => sq x | 1 => sq u | _ => sq a
  let X := RExpr.var 0
  let U := RExpr.var 1
  let A := RExpr.var 2
  exact ring_eq_of_norm env
    (RExpr.sub (RExpr.add X U) (RExpr.add U (RExpr.sub (RExpr.add X A) (RExpr.cNat 4))))
    (RExpr.sub (RExpr.cNat 4) A) rfl

theorem conicSign {z t a b : R} (h : mul z t = one) (k : mul a b = one) :
    sub (add (sq (add z t)) (sq (chord z t a b))) (mul (mul (add z t) (add a b)) (chord z t a b)) =
    sub (ofNat 4) (sq (add a b)) :=
  conicCore _ _ _ _ (chordSum z t a b) (centeredProduct h k)

theorem clearedChord {z t : R} (h : mul z t = one) (a b : R) :
    mul z (chord z t a b) = add (mul (sq z) a) b := by
  unfold chord
  rw [left_distrib, ← mul_assoc, ← mul_assoc z t, h,one_mul]
  rfl

theorem clearedLinear {z t : R} (h : mul z t = one) (a b y : R) :
    mul z (add one (mul (chord z t a b) y)) =
    add z (mul (add (mul (sq z) a) b) y) := by
  rw [left_distrib,mul_one,← mul_assoc,clearedChord h]

theorem rimSquare (x : X → R) : Rim x 2 (fun t (_ : Y) => sq (x t)) :=
  rimShift (rimVar x)

theorem rimCleared (z t : X → R) (h : ∀ u, mul (z u) (t u) = one) (a b : R) (y : Y → R) :
    Rim z 2 (fun u v => mul (z u) (add one (mul (chord (z u) (t u) a b) (y v)))) := by
  have sqA := rimScale (Y := Y) (rimSquare z) (fun _ => a)
  apply rimCongr (rimSum (rimUp (rimVar z)) (rimScale (rimSum sqA (rimConst z (fun _ => b) 2)) y))
  intro u v
  rw [clearedLinear (h u),mul_comm a, mul_comm (y v)]

theorem rimLaurentFactor (z t : X → R) (h : ∀ u, mul (z u) (t u) = one)
    (a b : R) (y : Y → R) (d : Nat) :
    Rim z (2*d) (fun u v => mul (pw (z u) d) (pw (add one (mul (chord (z u) (t u) a b) (y v))) d)) :=
  rimCongr (rimPow (rimCleared z t h a b y) d) (fun _ _ => pwProduct _ _ _)

theorem laurentChannels (z t : X → R) (h : ∀ u, mul (z u) (t u) = one)
    (a b : Nat → R) (y : Nat → Y → R) (d w : Nat) :
    Sep R X Y (2*d*w+1)
      (circuit (fun i u v => pw (add one (mul (chord (z u) (t u) (a i) (b i)) (y i v))) d) w) :=
  clearChannels _ (fun u => pw (z u) d) (fun u => pw (t u) d)
    (fun u => pwInverse ((mul_comm _ _).trans (h u)) d)
    (fun i => rimLaurentFactor z t h (a i) (b i) (y i) d) w

theorem linearPair (u v y : R) :
    mul (add one (mul u y)) (add one (mul v y)) =
    add (add one (mul (add u v) y)) (mul (mul u v) (sq y)) := by
  rw [right_distrib, one_mul, left_distrib, mul_one, exchange u y v y,
      right_distrib, add_comm (mul u y) (mul v y), add_assoc, add_assoc,add_assoc]
  rfl

def paired (x a y : R) := add (add one (mul (mul x a) y)) (mul (sub (add (sq x) (sq a)) (ofNat 4)) (sq y))

theorem pairReduction {z t a b : R} (h : mul z t = one) (k : mul a b = one) (y : R) :
    mul (add one (mul (chord z t a b) y)) (add one (mul (chord z t b a) y)) =
    paired (add z t) (add a b) y := by
  rw [linearPair,chordSum,centeredProduct h k]
  rfl

theorem pairPower {z t a b : R} (h : mul z t = one) (k : mul a b = one) (y : R) (d : Nat) :
    mul (pw (add one (mul (chord z t a b) y)) d) (pw (add one (mul (chord z t b a) y)) d) =
    pw (paired (add z t) (add a b) y) d := by
  rw [← pwProduct,pairReduction h k]

theorem rimPaired (x : X → R) (a : R) (y : Y → R) :
    Rim x 2 (fun u v => paired (x u) a (y v)) := by
  have e := rimSum (rimSquare (Y := Y) x) (rimConst x (fun _ => sq a) 2)
  have h := rimSum e (rimConst x (fun _ => neg (ofNat 4)) 2)
  have p := rimUp (rimLinear x (fun _ => one) (fun v => mul a (y v)))
  apply rimCongr (rimSum p (rimScale h (fun v => sq (y v))))
  intro u v
  unfold paired sub
  rw [mul_assoc,mul_comm (sq (y v))]

theorem centeredChannels (x : X → R) (a : Nat → R) (y : Nat → Y → R) (v : Y → R) (d m : Nat) :
    Sep R X Y (2*d*m+d+1)
      (fun t u => mul (pw (add one (mul (x t) (v u))) d)
        (circuit (fun i r s => pw (paired (x r) (a i) (y i s)) d) m t u)) := by
  have e := rimKernel (rimVar x) v d
  rw [Nat.one_mul] at e
  exact rimChannels (rimMul e (rimProduct _ (fun i => rimPow (rimPaired x (a i) (y i)) d) m))

/- Normalized quadratic dynamics. The cubic depends on the family. -/
def quad (c x : R) := add (sq x) c
def cubic (b x : R) := add (cube x) (mul b x)
def orbit (c x : R) : Nat → R
  | 0 => x
  | n+1 => quad c (orbit c x n)

theorem zeroQuad (x : R) : quad zero x = sq x := add_zero _
theorem zeroCubic (x : R) : cubic zero x = cube x := by unfold cubic; rw [zero_mul,add_zero]
theorem dickQuad (x : R) : quad (neg (ofNat 2)) x = sub (sq x) (ofNat 2) := rfl
theorem dickCubic (x : R) : cubic (neg (ofNat 3)) x = sub (cube x) (mul (ofNat 3) x) := by
  unfold cubic; rw [neg_mul]; rfl

theorem powerCommutes (x : R) : quad zero (cubic zero x) = cubic zero (quad zero x) := by
  rw [zeroQuad,zeroCubic,zeroCubic,zeroQuad]
  change sq (mul (sq x) x) = _
  rw [sqMul]
  rfl

theorem dickCommutes (x : R) :
    quad (neg (ofNat 2)) (cubic (neg (ofNat 3)) x) = cubic (neg (ofNat 3)) (quad (neg (ofNat 2)) x) := by
  rw [dickQuad,dickCubic,dickCubic,dickQuad]
  exact (target4_ritt_chebyshev_semigroup_and_commutation_defect x x).1

theorem powerOrbit (x : R) (n : Nat) : orbit zero x n = pw x (2^n) := by
  induction n with
  | zero => exact (pwOne x).symm
  | succ n ih => rw [orbit,zeroQuad,ih,Nat.pow_succ,← pwIterate,pwTwo]

theorem dickDouble {u v : R} (h : mul u v = one) :
    quad (neg (ofNat 2)) (add u v) = add (sq u) (sq v) := by
  rw [dickQuad,unitSquare h,cancelPlus]

theorem dickOrbit {u v : R} (h : mul u v = one) (n : Nat) :
    orbit (neg (ofNat 2)) (add u v) n = add (pw u (2^n)) (pw v (2^n)) := by
  induction n with
  | zero => change add u v = add (pw u 1) (pw v 1); rw [pwOne,pwOne]
  | succ n ih =>
    rw [orbit,ih,dickDouble (pwInverse h _),Nat.pow_succ,← pwIterate,← pwIterate,pwTwo,pwTwo]

theorem orbitCompose (c x : R) (m n : Nat) : orbit c x (m+n) = orbit c (orbit c x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,orbit,ih,orbit]

theorem orbitCommute (c b : R) (h : ∀ u, quad c (cubic b u) = cubic b (quad c u)) (x : R) (n : Nat) :
    orbit c (cubic b x) n = cubic b (orbit c x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit,ih,h,orbit]

def dp (x : R) : Nat → R × R
  | 0 => (ofNat 2,x)
  | n+1 => let p := dp x n; (p.2, sub (mul x p.2) p.1)
def dick (x : R) (n : Nat) := (dp x n).1

theorem dickOne (x : R) : dick x 1 = x := rfl
theorem dickNext (x : R) (n : Nat) :
    dick x (n+2) = sub (mul x (dick x (n+1))) (dick x n) := rfl
theorem dickTwo (x : R) : dick x 2 = quad (neg (ofNat 2)) x := rfl

theorem traceNext {u v : R} (e : mul u v = one) (n : Nat) :
    sub (mul (add u v) (add (pw u (n+1)) (pw v (n+1)))) (add (pw u n) (pw v n)) =
    add (pw u (n+2)) (pw v (n+2)) := by
  have a : mul u (pw v (n+1)) = pw v n := by rw [pw,← mul_assoc,e,one_mul]
  have b : mul v (pw u (n+1)) = pw u n := by rw [pw,← mul_assoc,mul_comm v u,e,one_mul]
  rw [expandPair,a,b,add_comm (pw v n),cancelPlus]
  rfl

theorem dickLiftPair {u v : R} (e : mul u v = one) (n : Nat) :
    dick (add u v) n = add (pw u n) (pw v n) ∧
    dick (add u v) (n+1) = add (pw u (n+1)) (pw v (n+1)) := by
  induction n with
  | zero =>
    refine ⟨two,?_⟩
    rw [dickOne,pwOne,pwOne]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [dickNext,ih.1,ih.2,traceNext e]

theorem dickLift {u v : R} (h : mul u v = one) (n : Nat) :
    dick (add u v) n = add (pw u n) (pw v n) := (dickLiftPair h n).1

theorem dickSemigroup {u v : R} (h : mul u v = one) (m n : Nat) :
    dick (dick (add u v) m) n = dick (add u v) (m*n) := by
  rw [dickLift h, dickLift (pwInverse h m), pwIterate,pwIterate, dickLift h]

theorem binaryIsDick {u v : R} (h : mul u v = one) (n : Nat) :
    orbit (neg (ofNat 2)) (add u v) n = dick (add u v) (2^n) := by
  rw [dickOrbit h,dickLift h]

/- Degree exactly n is witnessed in the polynomial interpretation by x^n plus a lower rim.
   The identity still holds pointwise in small characteristic. -/
def MonicAt (n : Nat) (f : R → R) :=
  ∃ r : R → Unit → R, Rim (fun x => x) n r ∧ ∀ x, f x = add (pw x (n+1)) (r x ())

theorem monicStart : MonicAt 0 (fun x : R => x) := by
  refine ⟨fun _ _ => zero,rimConst _ (fun _ => zero) 0,?_⟩
  intro x; rw [pwOne,add_zero]

theorem rimPure (n : Nat) : Rim (fun x : R => x) n (fun x (_ : Unit) => pw x n) := by
  induction n with
  | zero => exact rimConst _ (fun _ => one) 0
  | succ n ih => exact rimShift ih

theorem monicRim {f : R → R} (h : MonicAt n f) :
    Rim (fun x : R => x) (n+1) (fun x (_ : Unit) => f x) := by
  obtain ⟨r,g,e⟩ := h
  apply rimCongr (rimSum (rimPure _) (rimUp g))
  intro x y
  cases y
  exact (e x).symm

theorem sqLead (a b c : R) :
    quad c (add a b) = add (sq a) (add (add (sq b) (mul (ofNat 2) (mul a b))) c) := by
  unfold quad
  rw [sumSquare,add_assoc,add_assoc,add_assoc (sq b)]

theorem monicQuad {f : R → R} (h : MonicAt n f) (c : R) :
    MonicAt (n+(n+1)) (fun x => quad c (f x)) := by
  obtain ⟨r,g,e⟩ := h
  have a := rimUp (rimMul g g)
  have b := rimScale (rimMul (rimPure (n+1)) g) (fun _ => ofNat 2)
  refine ⟨_,rimSum (rimSum a b) (rimConst _ (fun _ => c) _),?_⟩
  intro x
  have t : n+(n+1)+1 = (n+1)+(n+1) := by rw [Nat.succ_add]
  dsimp only
  rw [e, sqLead,t,pwAdd x (n+1) (n+1)]
  rfl

def prevDegree : Nat → Nat
  | 0 => 0
  | n+1 => prevDegree n + (prevDegree n + 1)

theorem dyadicDegree (n : Nat) : prevDegree n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prevDegree,Nat.pow_succ,Nat.mul_succ,Nat.mul_one,← ih,Nat.succ_add]

theorem monicOrbit (c : R) (n : Nat) : MonicAt (prevDegree n) (fun x => orbit c x n) := by
  induction n with
  | zero => exact monicStart
  | succ n ih => exact monicQuad ih c

theorem orbitRim (c : R) (n : Nat) :
    Rim (fun x : R => x) (2^n) (fun x (_ : Unit) => orbit c x n) := by
  rw [← dyadicDegree]
  exact monicRim (monicOrbit c n)

/- After s = x^2 the commutator is a polynomial in s of degree at most two. -/
def defectCoeffs (c b : R) : R × R × R :=
  (sub (mul (ofNat 2) b) (mul (ofNat 3) c),
   sub (sq b) (add (mul (ofNat 3) (sq c)) b),
   sub c (add (cube c) (mul b c)))
theorem cubeBin (x y : R) :
    cube (add x y) = add (add (cube x)
      (mul x (add (mul x (mul (ofNat 3) y)) (mul (ofNat 3) (sq y))))) (cube y) := by
  let env : Nat → R | 0 => x | _ => y
  let a := RExpr.var 0
  let b := RExpr.var 1
  let T (u : RExpr) := RExpr.mul (RExpr.mul u u) u
  let t (u : RExpr) := RExpr.mul (RExpr.cNat 3) u
  exact ring_eq_of_norm env
    (T (RExpr.add a b))
    (RExpr.add (RExpr.add (T a)
      (RExpr.mul a (RExpr.add (RExpr.mul a (t b)) (t (RExpr.mul b b))))) (T b)) rfl

theorem mulSqBin (x y : R) :
    mul x (sq (add x y)) = add (cube x) (mul x (add (mul x (mul (ofNat 2) y)) (sq y))) := by
  rw [sumSquare,add_assoc, left_distrib,add_comm (sq y),swap (ofNat 2),mul_comm x (sq x)]
  rfl

theorem cubicBin (s b c : R) :
    cubic b (add s c) =
    add (add (cube s) (mul s (add (mul s (mul (ofNat 3) c)) (add (mul (ofNat 3) (sq c)) b))))
        (add (cube c) (mul b c)) := by
  unfold cubic
  rw [cubeBin, left_distrib b, add_swap_mid, mul_comm b s, add_assoc (cube s),
      ← left_distrib s,add_assoc (mul s (mul (ofNat 3) c))]

theorem commonMinus (x a b : R) : sub (add x a) (add x b) = sub a b := by
  rw [subSums,sub_self,zero_add]

theorem defectExpansion (s b c : R) :
    sub (add (mul s (sq (add s b))) c) (cubic b (add s c)) =
    add (mul s (add (mul s (defectCoeffs c b).1) (defectCoeffs c b).2.1)) (defectCoeffs c b).2.2 := by
  rw [mulSqBin,cubicBin,subSums,commonMinus,← minusRight,subSums,← minusRight]
  rfl

theorem cubicFactor (x b : R) : cubic b x = mul x (add (sq x) b) := by
  unfold cubic
  rw [left_distrib, mul_comm x (sq x), mul_comm x b]
  rfl

theorem defectLaw (x b c : R) :
    sub (quad c (cubic b x)) (cubic b (quad c x)) =
    add (mul (sq x) (add (mul (sq x) (defectCoeffs c b).1) (defectCoeffs c b).2.1)) (defectCoeffs c b).2.2 := by
  unfold quad
  rw [cubicFactor x,sqMul,defectExpansion]

theorem defectEliminate (b c : R) :
    sub (mul (ofNat 4) (defectCoeffs c b).2.1)
      (mul (defectCoeffs c b).1 (sub (add (mul (ofNat 2) b) (mul (ofNat 3) c)) (ofNat 2))) =
    neg (mul (ofNat 3) (mul c (add c (ofNat 2)))) := by
  let env : Nat → R | 0 => b | _ => c
  let x := RExpr.var 0
  let y := RExpr.var 1
  let M (n : Nat) (u : RExpr) := RExpr.mul (RExpr.cNat n) u
  let d2 := RExpr.sub (RExpr.mul x x) (RExpr.add (M 3 (RExpr.mul y y)) x)
  exact ring_eq_of_norm env
    (RExpr.sub (M 4 d2) (RExpr.mul (RExpr.sub (M 2 x) (M 3 y))
      (RExpr.sub (RExpr.add (M 2 x) (M 3 y)) (RExpr.cNat 2))))
    (RExpr.neg (M 3 (RExpr.mul y (RExpr.add y (RExpr.cNat 2))))) rfl

theorem defectRoots (split : SplitZero R) (dom : NoZD R) (three : (ofNat 3 : R) ≠ zero)
    (b c : R) (h : (defectCoeffs c b).1 = zero) (k : (defectCoeffs c b).2.1 = zero) :
    c = zero ∨ c = neg (ofNat 2) := by
  have e := defectEliminate b c
  rw [h,k,mul_zero,zero_mul,sub_zero] at e
  have g := congrArg neg e
  rw [neg_neg,neg_zero] at g
  cases split c with
  | inl t => exact Or.inl t
  | inr nz =>
    cases split (add c (ofNat 2)) with
    | inr u => exact False.elim (dom _ _ three (dom _ _ nz u) g.symm)
    | inl z =>
      apply Or.inr
      apply eq_of_sub_eq_zero
      unfold sub; rw [neg_neg,z]

/- At a quadratic field extension the even and odd projections give
   two shifted convolution equations. The 3 by 3 digit case needs 8 regular. -/
def Regular (a : R) := ∀ b : R, mul a b = zero → b = zero

theorem regularNZ (split : SplitZero R) (dom : NoZD R) {a : R} (e : a ≠ zero) : Regular a := by
  intro b h
  cases split b with
  | inl f => exact f
  | inr f => exact False.elim (dom _ _ e f h)

theorem regularMul {a b : R} (f : Regular a) (g : Regular b) : Regular (mul a b) := by
  intro u h
  rw [mul_assoc] at h
  exact g _ (f _ h)

theorem regularCancel {a b c : R} (r : Regular a) (e : mul a b = mul a c) : b = c := by
  apply eq_of_sub_eq_zero
  apply r
  rw [minusRight, e, sub_self]

theorem zeroSummand {a b : R} (h : add a b = zero) (e : b = zero) : a = zero := by
  rw [e,add_zero] at h
  exact h

theorem zeroOther {a b : R} (h : add a b = zero) (e : a = zero) : b = zero := by
  rw [e,zero_add] at h
  exact h

theorem evenOdd {a b z : R} (twoReg : Regular (ofNat (R := R) 2)) (reg : Regular z)
    (e : add a (mul z b) = zero) (f : sub a (mul z b) = zero) : a = zero ∧ b = zero := by
  have q := eq_of_sub_eq_zero f
  rw [q,← twice] at e
  exact ⟨q.trans (twoReg _ e),reg _ (twoReg _ e)⟩

theorem convolutionOne (t : R) (h : Regular t) (twoReg : Regular (ofNat (R := R) 2))
    (a b : R) (e : add a (mul t b) = zero) (f : sub a (mul t b) = zero) :
    a = zero ∧ b = zero := evenOdd twoReg h e f

theorem convolutionTwo (t : R) (h : Regular t) (twoReg : Regular (ofNat (R := R) 2))
    (a b c d : R) (u : add a (mul t c) = zero) (v : mul (ofNat 2) b = zero)
    (s : add b (mul t d) = zero) (r : mul (ofNat 2) c = zero) :
    a = zero ∧ b = zero ∧ c = zero ∧ d = zero := by
  have y := twoReg _ v
  have z := twoReg _ r
  exact ⟨zeroSummand u (by rw [z,mul_zero]),y,z,h _ (zeroOther s y)⟩

theorem eightIdentity (a b : R) :
    sub (mul (ofNat 3) (add (mul (ofNat 3) a) b)) (add a (mul (ofNat 3) b)) = mul (ofNat 8) a := by
  let env : Nat → R | 0 => a | _ => b
  let t (v : RExpr) := RExpr.mul (RExpr.cNat 3) v
  let x := RExpr.var 0
  let y := RExpr.var 1
  exact ring_eq_of_norm env
    (RExpr.sub (t (RExpr.add (t x) y)) (RExpr.add x (t y)))
    (RExpr.mul (RExpr.cNat 8) x) rfl

theorem eightRegular (e : Regular (ofNat (R := R) 2)) : Regular (ofNat (R := R) 8) := by
  change Regular (ofNat (R := R) (2*(2*2)))
  rw [ofNat_mul,ofNat_mul]
  exact regularMul e (regularMul e e)

def even3 (t a b : R) := add a (mul (ofNat 3) (mul t b))
def odd3 (t a b : R) := add (mul (ofNat 3) a) (mul t b)

theorem convolutionInterior {t a b : R} (h : Regular t) (r : Regular (ofNat (R := R) 2))
    (u : odd3 t a b = zero) (v : even3 t a b = zero) : a = zero ∧ b = zero := by
  have m := eightIdentity a (mul t b)
  unfold odd3 at u
  unfold even3 at v
  rw [u,v,mul_zero,sub_zero] at m
  have z := eightRegular r _ m.symm
  exact ⟨z,h _ (zeroOther u (by rw [z,mul_zero]))⟩

theorem convolutionThree {t : R} (h : Regular t) (r : Regular (ofNat (R := R) 2))
    (a b c d e f : R)
    (u : even3 t a c = zero) (v : odd3 t b d = zero)
    (s : even3 t b d = zero) (l : odd3 t c e = zero)
    (g : even3 t c e = zero) (p : odd3 t d f = zero) :
    a = zero ∧ b = zero ∧ c = zero ∧ d = zero ∧ e = zero ∧ f = zero := by
  have q := convolutionInterior h r v s
  have j := convolutionInterior h r l g
  unfold even3 at u
  unfold odd3 at p
  exact ⟨zeroSummand u (by rw [j.1,mul_zero,mul_zero]),q.1,j.1,q.2,j.2,
    h _ (zeroOther p (by rw [q.2,mul_zero]))⟩

theorem convolutionWindow {t : R} (h : Regular t) (r : Regular (ofNat (R := R) 2))
    (a : Nat → R) (e : ∀ i, i ≤ m+2 → even3 t (a i) (a (i+2)) = zero)
    (o : ∀ i, i ≤ m+2 → odd3 t (a (i+1)) (a (i+3)) = zero)
    (j : Nat) (hj : j ≤ m+5) : a j = zero := by
  induction m with
  | zero =>
    have z := convolutionThree h r (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      (e 0 (Nat.zero_le _)) (o 0 (Nat.zero_le _)) (e 1 (Nat.le_succ _)) (o 1 (Nat.le_succ _))
      (e 2 (Nat.le_refl _)) (o 2 (Nat.le_refl _))
    cases j with
    | zero => exact z.1
    | succ j =>
      cases j with
      | zero => exact z.2.1
      | succ j =>
        cases j with
        | zero => exact z.2.2.1
        | succ j =>
          cases j with
          | zero => exact z.2.2.2.1
          | succ j =>
            cases j with
            | zero => exact z.2.2.2.2.1
            | succ j =>
              have eq := Nat.le_zero.mp (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
                (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj)))))
              rw [eq]
              exact z.2.2.2.2.2
  | succ m ih =>
    cases Nat.eq_or_lt_of_le hj with
    | inr k =>
      exact ih (fun i t => e i (Nat.le.step t)) (fun i t => o i (Nat.le.step t)) (Nat.le_of_succ_le_succ k)
    | inl k =>
      rw [k]
      have z := convolutionThree h r (a (m+1)) (a (m+2)) (a (m+3)) (a (m+4)) (a (m+5)) (a (m+6))
        (e _ (Nat.le.step (Nat.le.step (Nat.le_refl _)))) (o _ (Nat.le.step (Nat.le.step (Nat.le_refl _))))
        (e _ (Nat.le_succ _)) (o _ (Nat.le_succ _)) (e _ (Nat.le_refl _)) (o _ (Nat.le_refl _))
      exact z.2.2.2.2.2

/- General degree d kernels via Horner coefficients in the right input. -/
def evaluate (c : Nat → Y → R) : Nat → R → Y → R
  | 0, _, y => c 0 y
  | d+1, x, y => add (c (d+1) y) (mul x (evaluate c d x y))

theorem substituteRim {u : X → Y → R} (h : Rim x n u) (c : Nat → Y → R) (d : Nat) :
    Rim x (n*d) (fun a b => evaluate c d (u a b) b) := by
  induction d with
  | zero => exact rimConst x (c 0) 0
  | succ d ih =>
    rw [Nat.mul_succ]
    exact rimSum (rimConst x (c (d+1)) _) (rimMul h ih)

theorem polynomialFamily (x : X → R) (u : Nat → X → Y → R) (h : ∀ i, Rim x n (u i))
    (c : Nat → Nat → Y → R) (w d : Nat) :
    Sep R X Y (n*d*w+1) (circuit (fun i a b => evaluate (c i) d (u i a b) b) w) :=
  productChannels _ (fun i => substituteRim (h i) (c i) d) w

theorem affineGeneral (x : X → R) (a b : Nat → R) (c : Nat → Nat → Y → R) (w d : Nat) :
    Sep R X Y (d*w+1)
      (circuit (fun i t y => evaluate (c i) d (add (mul (a i) (x t)) (b i)) y) w) := by
  have h := polynomialFamily x _ (fun i => rimAffine x (a i) (b i)) c w d
  rw [Nat.one_mul] at h
  exact h

theorem rimNegate (h : Rim x n F) : Rim x n (fun a b => neg (F a b)) := by
  apply rimCongr (rimScale h (fun _ => neg one))
  intro a b; rw [neg_mul,one_mul]

theorem dickRimPair (x : X → R) (n : Nat) :
    Rim x n (fun a (_ : Y) => dick (x a) n) ∧ Rim x (n+1) (fun a (_ : Y) => dick (x a) (n+1)) := by
  induction n with
  | zero => exact ⟨rimConst x (fun _ => ofNat 2) 0,rimVar x⟩
  | succ n ih =>
    exact ⟨ih.2,rimSum (rimShift ih.2) (rimNegate (rimUp (rimUp ih.1)))⟩

theorem dickRim (x : X → R) (n : Nat) : Rim x n (fun a (_ : Y) => dick (x a) n) :=
  (dickRimPair x n).1

def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n + (n+1)

theorem consecutiveProduct (x : X → R) (c : Nat → Nat → Y → R) (w d : Nat) :
    Rim x (triangular w*d)
      (circuit (fun i t y => evaluate (c i) d (dick (x t) (i+1)) y) w) := by
  induction w with
  | zero => rw [triangular,Nat.zero_mul]; exact rimConst _ (fun _ => one) 0
  | succ w ih =>
    rw [triangular,nat_add_mul]
    exact rimMul (substituteRim (dickRim x (w+1)) (c w) d) ih

theorem consecutiveChannels (x : X → R) (c : Nat → Nat → Y → R) (w d : Nat) :
    Sep R X Y (triangular w*d+1)
      (circuit (fun i t y => evaluate (c i) d (dick (x t) (i+1)) y) w) :=
  rimChannels (consecutiveProduct x c w d)

/- A pair of elliptic translates has a quadratic numerator after clearing its shared denominator. -/
def clearedPair (D S T y : R) := add (add D (mul S y)) (mul T (sq y))

theorem ellipticPair (D S T u v y : R) (s : mul D (add u v) = S) (t : mul D (mul u v) = T) :
    mul D (mul (add one (mul u y)) (add one (mul v y))) = clearedPair D S T y := by
  rw [linearPair,left_distrib,left_distrib,mul_one,← mul_assoc D (add u v),s,
      ← mul_assoc D (mul u v),t]
  rfl

theorem ellipticPairPow (D S T u v y : R) (s : mul D (add u v) = S) (t : mul D (mul u v) = T)
    (d : Nat) : mul (pw D d) (mul (pw (add one (mul u y)) d) (pw (add one (mul v y)) d)) =
      pw (clearedPair D S T y) d := by
  rw [← pwProduct,← pwProduct,ellipticPair D S T u v y s t]

theorem rimPairCleared {D S T : X → Y → R} (hD : Rim x 2 D) (hS : Rim x 2 S) (hT : Rim x 2 T)
    (y : Y → R) : Rim x 2 (fun u v => clearedPair (D u v) (S u v) (T u v) (y v)) := by
  apply rimCongr (rimSum (rimSum hD (rimScale hS y)) (rimScale hT (fun b => sq (y b))))
  intro a b
  unfold clearedPair
  rw [mul_comm (y b),mul_comm (sq (y b))]

theorem ellipticNumeratorChannels (x : X → R) (D S T : Nat → X → Y → R)
    (hD : ∀ i, Rim x 2 (D i)) (hS : ∀ i, Rim x 2 (S i)) (hT : ∀ i, Rim x 2 (T i))
    (y : Nat → Y → R) (v : Y → R) (d m : Nat) :
    Sep R X Y (2*d*m+d+1) (fun t u => mul (pw (add one (mul (x t) (v u))) d)
        (circuit (fun i r s => pw (clearedPair (D i r s) (S i r s) (T i r s) (y i s)) d) m t u)) := by
  have e := rimKernel (rimVar x) v d
  rw [Nat.one_mul] at e
  exact rimChannels (rimMul e (rimProduct _
    (fun i => rimPow (rimPairCleared (hD i) (hS i) (hT i) (y i)) d) m))

/- Extract two leading commutation coefficients by evaluation at 0, 1, 2. -/
def evenEval (a b c x : R) := add (mul (sq x) (add (mul (sq x) a) b)) c
theorem evenAtZero (a b c : R) : evenEval a b c zero = c := by
  unfold evenEval sq
  rw [mul_zero,zero_mul,zero_add]
theorem evenAtOne (a b : R) : evenEval a b zero one = add a b := by
  unfold evenEval sq
  rw [one_mul,one_mul,one_mul,add_zero]
theorem evenAtTwo (a b : R) : evenEval a b zero (ofNat 2) = mul (ofNat 4) (add (mul (ofNat 4) a) b) := by
  unfold evenEval sq
  rw [← ofNat_mul,add_zero]

theorem evenExtract (r : Regular (ofNat (R := R) 2)) (s : Regular (ofNat (R := R) 3))
    (a b c : R) (e : ∀ x, evenEval a b c x = zero) : a = zero ∧ b = zero := by
  have t := e zero
  rw [evenAtZero] at t
  have t1 := e one
  have t2 := e (ofNat 2)
  rw [t,evenAtOne] at t1
  rw [t,evenAtTwo] at t2
  have r4 : Regular (ofNat (R := R) 4) := by
    change Regular (ofNat (R := R) (2*2))
    rw [ofNat_mul]; exact regularMul r r
  have h := r4 _ t2
  change add (mul (add (ofNat 3) one) a) b = zero at h
  rw [right_distrib,one_mul,add_assoc,t1,add_zero] at h
  have z := s _ h
  exact ⟨z,zeroOther t1 z⟩

theorem cubicNecessity (split : SplitZero R) (dom : NoZD R)
    (twoNZ : (ofNat (R := R) 2) ≠ zero) (threeNZ : (ofNat (R := R) 3) ≠ zero)
    (c b : R) (comm : ∀ x, quad c (cubic b x) = cubic b (quad c x)) :
    c = zero ∨ c = neg (ofNat 2) := by
  have h : ∀ x, evenEval (defectCoeffs c b).1 (defectCoeffs c b).2.1 (defectCoeffs c b).2.2 x = zero := by
    intro x
    exact (defectLaw x b c).symm.trans (sub_eq_zero_of_eq (comm x))
  have e := evenExtract (regularNZ split dom twoNZ) (regularNZ split dom threeNZ) _ _ _ h
  exact defectRoots split dom threeNZ b c e.1 e.2

theorem normalizedCubicCriterion (split : SplitZero R) (dom : NoZD R)
    (twoNZ : (ofNat (R := R) 2) ≠ zero) (threeNZ : (ofNat (R := R) 3) ≠ zero) (c : R) :
    (∃ b, ∀ x, quad c (cubic b x) = cubic b (quad c x)) ↔ c = zero ∨ c = neg (ofNat 2) := by
  constructor
  · intro p
    obtain ⟨b,h⟩ := p
    exact cubicNecessity split dom twoNZ threeNZ c b h
  · intro e
    cases e with
    | inl h => rw [h]; exact ⟨zero,powerCommutes⟩
    | inr h => rw [h]; exact ⟨neg (ofNat 3),dickCommutes⟩

/- Complete dyadic cycles. If q^(m/2) is minus one, pair positions
   i and i + m/2 before recurring on the squared ratio. -/
def blockProd (a : Nat → R) : Nat → R
  | 0 => one
  | i+1 => mul (a i) (blockProd a i)

theorem blockSplit (a : Nat → R) (m n : Nat) :
    blockProd a (m+n) = mul (blockProd (fun i => a (m+i)) n) (blockProd a m) := by
  induction n with
  | zero => exact (one_mul _).symm
  | succ n ih =>
    rw [Nat.add_succ, blockProd, ih]
    exact (mul_assoc _ _ _).symm

theorem blockZip (a b : Nat → R) (n : Nat) :
    mul (blockProd a n) (blockProd b n) = blockProd (fun i => mul (a i) (b i)) n := by
  induction n with
  | zero => exact one_mul one
  | succ n ih =>
    change mul (mul (a n) (blockProd a n)) (mul (b n) (blockProd b n)) = _
    rw [exchange, ih]; rfl

theorem blockCongr (a b : Nat → R) (e : ∀ i, a i = b i) (n : Nat) :
    blockProd a n = blockProd b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mul (a n) (blockProd a n) = mul (b n) (blockProd b n)
    rw [e,ih]

def factor (q v : R) (i : Nat) := sub one (mul (pw q i) v)

theorem oppositePair (a : R) : mul (add one a) (sub one a) = sub one (sq a) := by
  rw [right_distrib,one_mul,minusRight,mul_one]
  unfold sub sq
  rw [add_assoc, ← add_assoc (neg a),neg_add,zero_add]

theorem halfPair {q : R} (h : pw q m = neg one) (v : R) (i : Nat) :
    mul (factor q v (m+i)) (factor q v i) = factor (sq q) (sq v) i := by
  unfold factor
  rw [pwAdd,h,neg_mul,one_mul,neg_mul]
  have a (t : R) : sub one (neg t) = add one t := by unfold sub; rw [neg_neg]
  rw [a,oppositePair,sqMul]
  have t : sq (pw q i) = pw (sq q) i := (pwProduct q q i).symm
  rw [t]

theorem halveCycle {q : R} (h : pw q m = neg one) (v : R) :
    blockProd (factor q v) (m+m) = blockProd (factor (sq q) (sq v)) m := by
  rw [blockSplit,blockZip]
  exact blockCongr _ _ (halfPair h v) m

theorem squareHalf {q : R} (h : pw q (m+m) = neg one) : pw (sq q) m = neg one := by
  rw [pwAdd] at h
  exact (pwProduct q q m).trans h

theorem rootCycle (s : Nat) (q v : R) (h : pw q (2^s) = neg one) :
    blockProd (factor q v) (2^(s+1)) = sub one (pw v (2^(s+1))) := by
  induction s generalizing q v with
  | zero =>
    change pw q 1 = neg one at h
    rw [show 2^(0+1) = 1+1 from rfl,halveCycle h,pwTwo]
    change mul (sub one (mul one (sq v))) one = _
    rw [one_mul,mul_one]
  | succ s ih =>
    have eq (k : Nat) : 2^(k+1) = 2^k+2^k := by rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
    have k := h
    rw [eq s] at k
    rw [eq (s+1),halveCycle h,ih _ _ (squareHalf k),pwAdd]
    exact congrArg (sub one) (pwProduct v v (2^(s+1)))

theorem sepRightScale (h : Sep R X Y n F) (g : Y → R) :
    Sep R X Y n (fun a b => mul (g b) (F a b)) := sepTranspose (sepScale (sepTranspose h) g)

theorem sepProduct (h : Sep R X Y n F) (k : Sep R X Y m G) :
    Sep R X Y (m*n) (fun a b => mul (F a b) (G a b)) := by
  induction h with
  | nil e => exact .nil (by intro a b; rw [e,zero_mul])
  | cons u v _ e ih =>
    rw [Nat.mul_succ]
    apply sepCongr (sepAdd (sepScale (sepRightScale k v) u) ih)
    intro a b; rw [e,right_distrib,mul_assoc]

theorem cycleRim (x : X → R) (y : Y → R) (q : R) (s : Nat) (h : pw q (2^s) = neg one) :
    Rim (fun a => pw (x a) (2^(s+1))) 1
      (fun a b => blockProd (factor q (mul (x a) (y b))) (2^(s+1))) := by
  apply rimCongr (rimLinear _ (fun _ => one) (fun b => neg (pw (y b) (2^(s+1)))))
  intro a b
  rw [rootCycle s q _ h,pwProduct,mul_neg]
  rfl

theorem cycleChannels (x : X → R) (y : Nat → Y → R) (q : R) (s k d : Nat)
    (h : pw q (2^s) = neg one) :
    Sep R X Y (d*k+1)
      (circuit (fun i a b => pw (blockProd (factor q (mul (x a) (y i b))) (2^(s+1))) d) k) := by
  have t := productChannels _ (fun i => rimPow (cycleRim x (y i) q s h) d) k
  rw [Nat.one_mul] at t
  exact t

theorem cycleWithTail (x : X → R) (y : Nat → Y → R) (q : R) (s k d r : Nat)
    (h : pw q (2^s) = neg one) (T : X → Y → R) (t : Rim x (d*r) T) :
    Sep R X Y ((d*r+1)*(d*k+1))
      (fun u v => mul (circuit (fun i a b =>
        pw (blockProd (factor q (mul (x a) (y i b))) (2^(s+1))) d) k u v) (T u v)) :=
  sepProduct (cycleChannels x y q s k d h) (rimChannels t)

/- A consecutive string of zeros ending immediately before a nonzero pivot.
   These hypotheses work after a field extension and after tying all right slots. -/
theorem circuitZero (A : Nat → X → Y → R) (a : X) (b : Y)
    (i w : Nat) (h : i < w) (e : A i a b = zero) : circuit A w a b = zero := by
  induction w with
  | zero => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ w ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with
    | inl t => rw [circuit,← t,e,zero_mul]
    | inr t => rw [circuit,ih t,mul_zero]

theorem circuitNZ (dom : NoZD R) (unit : (one : R) ≠ zero) (A : Nat → X → Y → R)
    (a : X) (b : Y) (w : Nat) (h : ∀ i, i < w → A i a b ≠ zero) :
    circuit A w a b ≠ zero := by
  induction w with
  | zero => exact unit
  | succ w ih =>
    exact dom _ _ (h w (Nat.lt_succ_self _)) (ih (fun i t => h i (Nat.lt_trans t (Nat.lt_succ_self _))))

def Stripe (L : Nat → X → Y → R) (w : Nat) (a : Nat → X) (b : Nat → Y) :=
  (∀ j, j < w+1 → ∀ t, t < w → L t (a j) (b j) ≠ zero) ∧
  (∀ i j, i < j → j < w+1 → ∃ t, t < w ∧ L t (a i) (b j) = zero)

theorem stripeTriangle (dom : NoZD R) (unit : (one : R) ≠ zero)
    {L : Nat → X → Y → R} {w : Nat} {a : Nat → X} {b : Nat → Y} (h : Stripe L w a b) :
    Triangle (w+1) (fun i j => circuit L w (a i) (b j)) := by
  constructor
  · intro j hj
    exact circuitNZ dom unit L _ _ _ (h.1 j hj)
  · intro i j u v
    obtain ⟨t,ht,e⟩ := h.2 i j u v
    exact circuitZero L _ _ t w ht e

theorem stripeMinor (dom : NoZD R) (unit : (one : R) ≠ zero)
    {L : Nat → X → Y → R} {w : Nat} {a : Nat → X} {b : Nat → Y} (h : Stripe L w a b) :
    laplace (w+1) (fun i j => circuit L w (a i) (b j)) ≠ zero :=
  minorNZ dom unit (stripeTriangle dom unit h)

theorem stripeLower (split : SplitZero R) (dom : NoZD R) (unit : (one : R) ≠ zero)
    {L : Nat → X → Y → R} {w : Nat} {a : Nat → X} {b : Nat → Y} (h : Stripe L w a b)
    (s : Sep R X Y n (circuit L w)) : w+1 ≤ n :=
  sampledLower split dom a b (stripeTriangle dom unit h) s

theorem consecutiveStripe (L : Nat → X → Y → R) (a : Nat → X) (b : Nat → Y) (w : Nat)
    (shift : ∀ t i y, L t (a i) y = L 0 (a (t+i)) y)
    (hit : ∀ j, j < w → L 0 (a j) (b (j+1)) = zero)
    (miss : ∀ j, j < w+1 → ∀ t, t < w → L 0 (a (t+j)) (b j) ≠ zero) :
    Stripe L w a b := by
  constructor
  · intro j e t f
    rw [shift]
    exact miss j e t f
  · intro i j e f
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero _ e)
    | succ k =>
      have ik := Nat.le_of_succ_le_succ e
      have kw := Nat.lt_of_succ_lt_succ f
      have eq := nat_sub_add_cancel k i ik
      have d : k-i ≤ k := by
        have le := Nat.le_add_right (k-i) i
        rw [eq] at le
        exact le
      refine ⟨k-i,Nat.lt_of_le_of_lt d kw,?_⟩
      rw [shift,eq]
      exact hit k kw

theorem stripeSharp (split : SplitZero R) (dom : NoZD R) (unit : (one : R) ≠ zero)
    {L : Nat → X → Y → R} {w : Nat} {a : Nat → X} {b : Nat → Y} (h : Stripe L w a b)
    (upper : ∀ i, Rim x 1 (L i)) :
    Sep R X Y (w+1) (circuit L w) ∧ (∀ k, Sep R X Y k (circuit L w) → w+1 ≤ k) := by
  have u := productChannels L upper w
  rw [Nat.one_mul] at u
  exact ⟨u,fun _ t => stripeLower split dom unit h t⟩

end Channel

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
#print axioms AppliedZKOpenAlgebraChallenge.bez_top_block
#print axioms AppliedZKOpenAlgebraChallenge.bez_bot_block
#print axioms AppliedZKOpenAlgebraChallenge.bez_split_four_blocks
#print axioms AppliedZKOpenAlgebraChallenge.bez_cross_x3_term
#print axioms AppliedZKOpenAlgebraChallenge.bez_cross_x2_term
#print axioms AppliedZKOpenAlgebraChallenge.target3_division_free_cubic_bezoutian_identity
#print axioms AppliedZKOpenAlgebraChallenge.target4_ritt_chebyshev_semigroup_and_commutation_defect
#print axioms AppliedZKOpenAlgebraChallenge.ritt_quadratic_commutation_defect_at_origin
#print axioms AppliedZKOpenAlgebraChallenge.three_mul_quartic_coeff1_identity
#print axioms AppliedZKOpenAlgebraChallenge.monic_quad_product_by_X
#print axioms AppliedZKOpenAlgebraChallenge.target5_three_mul_quartic_merge_and_four_mul_res22
#print axioms AppliedZKOpenAlgebraChallenge.Channel.exchange
#print axioms AppliedZKOpenAlgebraChallenge.Channel.swap
#print axioms AppliedZKOpenAlgebraChallenge.Channel.minusLeft
#print axioms AppliedZKOpenAlgebraChallenge.Channel.minusRight
#print axioms AppliedZKOpenAlgebraChallenge.Channel.cancelPlus
#print axioms AppliedZKOpenAlgebraChallenge.Channel.restore
#print axioms AppliedZKOpenAlgebraChallenge.Channel.pwOne
#print axioms AppliedZKOpenAlgebraChallenge.Channel.pwTwo
#print axioms AppliedZKOpenAlgebraChallenge.Channel.pwAdd
#print axioms AppliedZKOpenAlgebraChallenge.Channel.pwProduct
#print axioms AppliedZKOpenAlgebraChallenge.Channel.pwUnit
#print axioms AppliedZKOpenAlgebraChallenge.Channel.pwInverse
#print axioms AppliedZKOpenAlgebraChallenge.Channel.pwIterate
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sepCongr
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sepSimple
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sepScale
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sepFold
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sepLeft
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sepTranspose
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sepAdd
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimCongr
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimChannels
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimConst
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimUp
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimPad
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimShift
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimVar
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimScale
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimBottom
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimPeel
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimSum
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimMul
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimPow
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimLinear
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimAffine
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimKernel
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimProduct
#print axioms AppliedZKOpenAlgebraChallenge.Channel.productChannels
#print axioms AppliedZKOpenAlgebraChallenge.Channel.affineChannels
#print axioms AppliedZKOpenAlgebraChallenge.Channel.productScale
#print axioms AppliedZKOpenAlgebraChallenge.Channel.clearChannels
#print axioms AppliedZKOpenAlgebraChallenge.Channel.subSums
#print axioms AppliedZKOpenAlgebraChallenge.Channel.borderCons
#print axioms AppliedZKOpenAlgebraChallenge.Channel.wedgeSelf
#print axioms AppliedZKOpenAlgebraChallenge.Channel.borderKills
#print axioms AppliedZKOpenAlgebraChallenge.Channel.borderPreserves
#print axioms AppliedZKOpenAlgebraChallenge.Channel.borderDrop
#print axioms AppliedZKOpenAlgebraChallenge.Channel.triangleFirst
#print axioms AppliedZKOpenAlgebraChallenge.Channel.triangleTop
#print axioms AppliedZKOpenAlgebraChallenge.Channel.triangleTail
#print axioms AppliedZKOpenAlgebraChallenge.Channel.borderValue
#print axioms AppliedZKOpenAlgebraChallenge.Channel.triangleBorder
#print axioms AppliedZKOpenAlgebraChallenge.Channel.triangleLower
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sampledLower
#print axioms AppliedZKOpenAlgebraChallenge.Channel.foldedLower
#print axioms AppliedZKOpenAlgebraChallenge.Channel.altZero
#print axioms AppliedZKOpenAlgebraChallenge.Channel.omitFirst
#print axioms AppliedZKOpenAlgebraChallenge.Channel.triangleOmit
#print axioms AppliedZKOpenAlgebraChallenge.Channel.laplaceTop
#print axioms AppliedZKOpenAlgebraChallenge.Channel.diagonalCongr
#print axioms AppliedZKOpenAlgebraChallenge.Channel.triangleDet
#print axioms AppliedZKOpenAlgebraChallenge.Channel.diagNZ
#print axioms AppliedZKOpenAlgebraChallenge.Channel.minorNZ
#print axioms AppliedZKOpenAlgebraChallenge.Channel.toeDiag
#print axioms AppliedZKOpenAlgebraChallenge.Channel.toeUpper
#print axioms AppliedZKOpenAlgebraChallenge.Channel.toeTriangle
#print axioms AppliedZKOpenAlgebraChallenge.Channel.constantDiagonal
#print axioms AppliedZKOpenAlgebraChallenge.Channel.toeDet
#print axioms AppliedZKOpenAlgebraChallenge.Channel.toeLower
#print axioms AppliedZKOpenAlgebraChallenge.Channel.newtonRim
#print axioms AppliedZKOpenAlgebraChallenge.Channel.newtonZero
#print axioms AppliedZKOpenAlgebraChallenge.Channel.newtonNZ
#print axioms AppliedZKOpenAlgebraChallenge.Channel.vandTriangle
#print axioms AppliedZKOpenAlgebraChallenge.Channel.vandDet
#print axioms AppliedZKOpenAlgebraChallenge.Channel.vandNonzero
#print axioms AppliedZKOpenAlgebraChallenge.Channel.vandLower
#print axioms AppliedZKOpenAlgebraChallenge.Channel.two
#print axioms AppliedZKOpenAlgebraChallenge.Channel.twice
#print axioms AppliedZKOpenAlgebraChallenge.Channel.four
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sqMul
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sumSquare
#print axioms AppliedZKOpenAlgebraChallenge.Channel.unitSquare
#print axioms AppliedZKOpenAlgebraChallenge.Channel.chordSum
#print axioms AppliedZKOpenAlgebraChallenge.Channel.expandPair
#print axioms AppliedZKOpenAlgebraChallenge.Channel.chordProd
#print axioms AppliedZKOpenAlgebraChallenge.Channel.removeTwo
#print axioms AppliedZKOpenAlgebraChallenge.Channel.centeredProduct
#print axioms AppliedZKOpenAlgebraChallenge.Channel.unitChord
#print axioms AppliedZKOpenAlgebraChallenge.Channel.shiftChord
#print axioms AppliedZKOpenAlgebraChallenge.Channel.chordRec
#print axioms AppliedZKOpenAlgebraChallenge.Channel.conicCore
#print axioms AppliedZKOpenAlgebraChallenge.Channel.conicSign
#print axioms AppliedZKOpenAlgebraChallenge.Channel.clearedChord
#print axioms AppliedZKOpenAlgebraChallenge.Channel.clearedLinear
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimSquare
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimCleared
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimLaurentFactor
#print axioms AppliedZKOpenAlgebraChallenge.Channel.laurentChannels
#print axioms AppliedZKOpenAlgebraChallenge.Channel.linearPair
#print axioms AppliedZKOpenAlgebraChallenge.Channel.pairReduction
#print axioms AppliedZKOpenAlgebraChallenge.Channel.pairPower
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimPaired
#print axioms AppliedZKOpenAlgebraChallenge.Channel.centeredChannels
#print axioms AppliedZKOpenAlgebraChallenge.Channel.zeroQuad
#print axioms AppliedZKOpenAlgebraChallenge.Channel.zeroCubic
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickQuad
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickCubic
#print axioms AppliedZKOpenAlgebraChallenge.Channel.powerCommutes
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickCommutes
#print axioms AppliedZKOpenAlgebraChallenge.Channel.powerOrbit
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickDouble
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickOrbit
#print axioms AppliedZKOpenAlgebraChallenge.Channel.orbitCompose
#print axioms AppliedZKOpenAlgebraChallenge.Channel.orbitCommute
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickOne
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickNext
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickTwo
#print axioms AppliedZKOpenAlgebraChallenge.Channel.traceNext
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickLiftPair
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickLift
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickSemigroup
#print axioms AppliedZKOpenAlgebraChallenge.Channel.binaryIsDick
#print axioms AppliedZKOpenAlgebraChallenge.Channel.monicStart
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimPure
#print axioms AppliedZKOpenAlgebraChallenge.Channel.monicRim
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sqLead
#print axioms AppliedZKOpenAlgebraChallenge.Channel.monicQuad
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dyadicDegree
#print axioms AppliedZKOpenAlgebraChallenge.Channel.monicOrbit
#print axioms AppliedZKOpenAlgebraChallenge.Channel.orbitRim
#print axioms AppliedZKOpenAlgebraChallenge.Channel.cubeBin
#print axioms AppliedZKOpenAlgebraChallenge.Channel.mulSqBin
#print axioms AppliedZKOpenAlgebraChallenge.Channel.cubicBin
#print axioms AppliedZKOpenAlgebraChallenge.Channel.commonMinus
#print axioms AppliedZKOpenAlgebraChallenge.Channel.defectExpansion
#print axioms AppliedZKOpenAlgebraChallenge.Channel.cubicFactor
#print axioms AppliedZKOpenAlgebraChallenge.Channel.defectLaw
#print axioms AppliedZKOpenAlgebraChallenge.Channel.defectEliminate
#print axioms AppliedZKOpenAlgebraChallenge.Channel.defectRoots
#print axioms AppliedZKOpenAlgebraChallenge.Channel.regularNZ
#print axioms AppliedZKOpenAlgebraChallenge.Channel.regularMul
#print axioms AppliedZKOpenAlgebraChallenge.Channel.regularCancel
#print axioms AppliedZKOpenAlgebraChallenge.Channel.zeroSummand
#print axioms AppliedZKOpenAlgebraChallenge.Channel.zeroOther
#print axioms AppliedZKOpenAlgebraChallenge.Channel.evenOdd
#print axioms AppliedZKOpenAlgebraChallenge.Channel.convolutionOne
#print axioms AppliedZKOpenAlgebraChallenge.Channel.convolutionTwo
#print axioms AppliedZKOpenAlgebraChallenge.Channel.eightIdentity
#print axioms AppliedZKOpenAlgebraChallenge.Channel.eightRegular
#print axioms AppliedZKOpenAlgebraChallenge.Channel.convolutionInterior
#print axioms AppliedZKOpenAlgebraChallenge.Channel.convolutionThree
#print axioms AppliedZKOpenAlgebraChallenge.Channel.convolutionWindow
#print axioms AppliedZKOpenAlgebraChallenge.Channel.substituteRim
#print axioms AppliedZKOpenAlgebraChallenge.Channel.polynomialFamily
#print axioms AppliedZKOpenAlgebraChallenge.Channel.affineGeneral
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimNegate
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickRimPair
#print axioms AppliedZKOpenAlgebraChallenge.Channel.dickRim
#print axioms AppliedZKOpenAlgebraChallenge.Channel.consecutiveProduct
#print axioms AppliedZKOpenAlgebraChallenge.Channel.consecutiveChannels
#print axioms AppliedZKOpenAlgebraChallenge.Channel.ellipticPair
#print axioms AppliedZKOpenAlgebraChallenge.Channel.ellipticPairPow
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rimPairCleared
#print axioms AppliedZKOpenAlgebraChallenge.Channel.ellipticNumeratorChannels
#print axioms AppliedZKOpenAlgebraChallenge.Channel.evenAtZero
#print axioms AppliedZKOpenAlgebraChallenge.Channel.evenAtOne
#print axioms AppliedZKOpenAlgebraChallenge.Channel.evenAtTwo
#print axioms AppliedZKOpenAlgebraChallenge.Channel.evenExtract
#print axioms AppliedZKOpenAlgebraChallenge.Channel.cubicNecessity
#print axioms AppliedZKOpenAlgebraChallenge.Channel.normalizedCubicCriterion
#print axioms AppliedZKOpenAlgebraChallenge.Channel.blockSplit
#print axioms AppliedZKOpenAlgebraChallenge.Channel.blockZip
#print axioms AppliedZKOpenAlgebraChallenge.Channel.blockCongr
#print axioms AppliedZKOpenAlgebraChallenge.Channel.oppositePair
#print axioms AppliedZKOpenAlgebraChallenge.Channel.halfPair
#print axioms AppliedZKOpenAlgebraChallenge.Channel.halveCycle
#print axioms AppliedZKOpenAlgebraChallenge.Channel.squareHalf
#print axioms AppliedZKOpenAlgebraChallenge.Channel.rootCycle
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sepRightScale
#print axioms AppliedZKOpenAlgebraChallenge.Channel.sepProduct
#print axioms AppliedZKOpenAlgebraChallenge.Channel.cycleRim
#print axioms AppliedZKOpenAlgebraChallenge.Channel.cycleChannels
#print axioms AppliedZKOpenAlgebraChallenge.Channel.cycleWithTail
#print axioms AppliedZKOpenAlgebraChallenge.Channel.circuitZero
#print axioms AppliedZKOpenAlgebraChallenge.Channel.circuitNZ
#print axioms AppliedZKOpenAlgebraChallenge.Channel.stripeTriangle
#print axioms AppliedZKOpenAlgebraChallenge.Channel.stripeMinor
#print axioms AppliedZKOpenAlgebraChallenge.Channel.stripeLower
#print axioms AppliedZKOpenAlgebraChallenge.Channel.consecutiveStripe
#print axioms AppliedZKOpenAlgebraChallenge.Channel.stripeSharp
