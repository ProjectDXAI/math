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

end CRing

namespace CRing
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

theorem bez_top_block {R : Type} [CRing R] (a2 b2 X Y : R) :
    sub (mul (add (cube X) (mul a2 (sq X))) (add (cube Y) (mul b2 (sq Y))))
        (mul (add (cube Y) (mul a2 (sq Y))) (add (cube X) (mul b2 (sq X)))) =
    mul (sub X Y) (mul (sub b2 a2) (mul (sq X) (sq Y))) := by
  have factor (X a : R) : add (cube X) (mul a (sq X)) = mul (add X a) (sq X) := by
    rw [right_distrib, mul_comm X (sq X)]
    rfl
  have regroup (a b c d : R) : mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
    rw [mul_assoc, ← mul_assoc b, mul_comm b c, mul_assoc c, mul_assoc]
  have lin (X Y a b : R) :
      sub (mul (add X a) (add Y b)) (mul (add Y a) (add X b)) = mul (sub X Y) (sub b a) := by
    let env : Nat → R | 0 => X | 1 => Y | 2 => a | _ => b
    let x := RExpr.var 0
    let y := RExpr.var 1
    let u := RExpr.var 2
    let v := RExpr.var 3
    exact ring_eq_of_norm env
      (RExpr.sub (RExpr.mul (RExpr.add x u) (RExpr.add y v)) (RExpr.mul (RExpr.add y u) (RExpr.add x v)))
      (RExpr.mul (RExpr.sub x y) (RExpr.sub v u)) rfl
  rw [factor, factor, factor, factor, regroup (add X a2), regroup (add Y a2), mul_comm (sq Y) (sq X),
      ← mul_assoc (sub X Y), ← lin X Y a2 b2]
  unfold sub
  rw [right_distrib _ _ (mul (sq X) (sq Y)), neg_mul]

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
    rw [add_swap_mid t0 t1 t2 t3, add_comm t4 t5,
        add_assoc (add t0 t2) (add t1 t3) (add t5 t4),
        add_comm (add t1 t3) (add t5 t4),
        ← add_assoc (add t0 t2) (add t5 t4) (add t1 t3),
        add_swap_mid t0 t2 t5 t4, add_comm t0 t5, add_assoc (add t5 t0)]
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
    3 * 23 ≤ 69 ∧ 69 - 23 = 46 ∧ 2 * 69 + 1 = 139 := by decide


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


namespace Wave2A
open CRing
variable {R : Type} [CRing R]
local infixl:65 " +. " => CRing.add
local infixl:65 " -. " => CRing.sub
local infixl:70 " *. " => CRing.mul

theorem sub_reverse (a b : R) :
    (sub b a) = (neg (sub a b)) := by
  let env : Nat → R | 0 => a | _ => b
  exact ring_eq_of_norm env (RExpr.sub (RExpr.var 1) (RExpr.var 0))
    (RExpr.neg (RExpr.sub (RExpr.var 0) (RExpr.var 1))) rfl

theorem sub_recover (a b : R) :
    (sub a (sub a b)) = b := by
  let env : Nat → R | 0 => a | _ => b
  exact ring_eq_of_norm env (RExpr.sub (RExpr.var 0) (RExpr.sub (RExpr.var 0) (RExpr.var 1)))
    (RExpr.var 1) rfl

theorem sub_add_cancel (a b : R) :
    (add (sub a b) b) = a := by
  let env : Nat → R | 0 => a | _ => b
  exact ring_eq_of_norm env (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 1))
    (RExpr.var 0) rfl

theorem add_sub_cancel (a b : R) :
    (sub (add a b) b) = a := by
  let env : Nat → R | 0 => a | _ => b
  exact ring_eq_of_norm env (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 1))
    (RExpr.var 0) rfl

theorem sub_sum_cancel (a b c : R) :
    (sub (add a c) (add b c)) = (sub a b) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 2)) (RExpr.add (RExpr.var 1) (RExpr.var 2)))
    (RExpr.sub (RExpr.var 0) (RExpr.var 1)) rfl

theorem sub_sum_left (a b c : R) :
    (sub (add c a) (add c b)) = (sub a b) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.sub (RExpr.add (RExpr.var 2) (RExpr.var 0)) (RExpr.add (RExpr.var 2) (RExpr.var 1)))
    (RExpr.sub (RExpr.var 0) (RExpr.var 1)) rfl

theorem sum_difference (a b c d : R) :
    (sub (add a b) (add c d)) = (add (sub a c) (sub b d)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
    (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 2)) (RExpr.sub (RExpr.var 1) (RExpr.var 3))) rfl

theorem difference_sum (a b c d : R) :
    (add (sub a b) (sub c d)) = (sub (add a c) (add b d)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
    (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 2)) (RExpr.add (RExpr.var 1) (RExpr.var 3))) rfl

theorem difference_pair (a b c d : R) :
    (sub (sub a b) (sub c d)) = (sub (sub a c) (sub b d)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
    (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 2)) (RExpr.sub (RExpr.var 1) (RExpr.var 3))) rfl

theorem sub_chain (a b c : R) :
    (add (sub a b) (sub b c)) = (sub a c) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 1) (RExpr.var 2)))
    (RExpr.sub (RExpr.var 0) (RExpr.var 2)) rfl

theorem cycle_zero (a b c : R) :
    (add (sub (sub a b) (sub c b)) (sub c a)) = (ofNat 0) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.add (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 1))) (RExpr.sub (RExpr.var 2) (RExpr.var 0)))
    (RExpr.cNat 0) rfl

theorem wedge_pivot (a b c d : R) :
    (sub (mul a (add c d)) (mul (add b a) d)) = (sub (mul a c) (mul b d)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.var 2) (RExpr.var 3))) (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.var 0)) (RExpr.var 3)))
    (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3))) rfl

theorem cross_terms (a b c d : R) :
    (mul (sub a b) (add c d)) = (add (sub (mul a c) (mul b d)) (sub (mul a d) (mul b c))) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
    (RExpr.add (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3))) (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 3)) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))) rfl

theorem split_terms (a b c d : R) :
    (mul (sub a b) (add c d)) = (add (sub (mul a c) (mul b c)) (sub (mul a d) (mul b d))) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
    (RExpr.add (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 2))) (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 3)) (RExpr.mul (RExpr.var 1) (RExpr.var 3)))) rfl

theorem restore_column (a b c d : R) :
    (add (sub (sub a b) (sub c d)) (sub b d)) = (sub a c) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.add (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3))) (RExpr.sub (RExpr.var 1) (RExpr.var 3)))
    (RExpr.sub (RExpr.var 0) (RExpr.var 2)) rfl

theorem incidence_move (a b c : R) :
    (add (sub a b) c) = (sub a (sub b c)) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
    (RExpr.sub (RExpr.var 0) (RExpr.sub (RExpr.var 1) (RExpr.var 2))) rfl

theorem incidence_isolate (a b c : R) :
    (add (sub a b) c) = (sub (add a c) b) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
    (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 2)) (RExpr.var 1)) rfl

theorem sq_minus_prod (a b : R) :
    (mul (add a b) (sub a b)) = (sub (mul a a) (mul b b)) := by
  let env : Nat → R | 0 => a | _ => b
  exact ring_eq_of_norm env (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 0) (RExpr.var 1)))
    (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) rfl

theorem pair_mirror (a b c d : R) :
    (mul (add a b) (add c d)) = (add (add (mul a c) (mul b d)) (add (mul a d) (mul b c))) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3)))
    (RExpr.add (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 3)) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))) rfl

theorem double_diff (a b c d : R) :
    (mul (sub a b) (sub c d)) = (sub (add (mul a c) (mul b d)) (add (mul a d) (mul b c))) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.mul (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
    (RExpr.sub (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 3)) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))) rfl

theorem cancel_neg_pair (a b c d : R) :
    (sub (sub a b) (sub c d)) = (sub (add a d) (add b c)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
    (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 3)) (RExpr.add (RExpr.var 1) (RExpr.var 2))) rfl

theorem shift_sym (a b c d : R) :
    (sub (mul (add a b) (add c d)) (add (mul a c) (mul b d))) = (add (mul a d) (mul b c)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.sub (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 2)) (RExpr.mul (RExpr.var 1) (RExpr.var 3))))
    (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 3)) (RExpr.mul (RExpr.var 1) (RExpr.var 2))) rfl

theorem sign_shift (a b : R) :
    (mul (neg a) (neg b)) = (mul a b) := by
  let env : Nat → R | 0 => a | _ => b
  exact ring_eq_of_norm env (RExpr.mul (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 1)))
    (RExpr.mul (RExpr.var 0) (RExpr.var 1)) rfl

theorem distribute_gap (a b c d : R) :
    (sub (sub a b) (sub c d)) = (add (sub (sub a b) c) d) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
    (RExpr.add (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2)) (RExpr.var 3)) rfl

theorem pivot_cancel (a b c : R) :
    (add (sub (add (sub a b) c) a) b) = c := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.add (RExpr.sub (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2)) (RExpr.var 0)) (RExpr.var 1))
    (RExpr.var 2) rfl

theorem sum_cycle (a b c d : R) :
    (add (sub (sub a b) (sub c d)) (sub b a)) = (sub d c) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.add (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3))) (RExpr.sub (RExpr.var 1) (RExpr.var 0)))
    (RExpr.sub (RExpr.var 3) (RExpr.var 2)) rfl

theorem shift_difference (a b c d : R) :
    (sub (add (sub a b) c) d) = (sub (sub a d) (sub b c)) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.sub (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2)) (RExpr.var 3))
    (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 3)) (RExpr.sub (RExpr.var 1) (RExpr.var 2))) rfl

theorem sub_collect (a b c : R) :
    (sub a (add b c)) = (sub (sub a b) c) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.sub (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.var 2)))
    (RExpr.sub (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2)) rfl

theorem flip_cyclic (a b c : R) :
    (add (sub a b) c) = (add (sub c b) a) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
    (RExpr.add (RExpr.sub (RExpr.var 2) (RExpr.var 1)) (RExpr.var 0)) rfl

theorem cubic_balance (c d x y : R) :
    (sub (sub (mul (add d c) (sub x y)) (add (mul x d) (mul y c))) (add (mul x d) (mul y c))) = (sub (mul x (sub c d)) (mul y (add (add (add d c) c) c))) := by
  let env : Nat → R | 0 => c | 1 => d | 2 => x | _ => y
  exact ring_eq_of_norm env (RExpr.sub (RExpr.sub (RExpr.mul (RExpr.add (RExpr.var 1) (RExpr.var 0)) (RExpr.sub (RExpr.var 2) (RExpr.var 3))) (RExpr.add (RExpr.mul (RExpr.var 2) (RExpr.var 1)) (RExpr.mul (RExpr.var 3) (RExpr.var 0)))) (RExpr.add (RExpr.mul (RExpr.var 2) (RExpr.var 1)) (RExpr.mul (RExpr.var 3) (RExpr.var 0))))
    (RExpr.sub (RExpr.mul (RExpr.var 2) (RExpr.sub (RExpr.var 0) (RExpr.var 1))) (RExpr.mul (RExpr.var 3) (RExpr.add (RExpr.add (RExpr.add (RExpr.var 1) (RExpr.var 0)) (RExpr.var 0)) (RExpr.var 0)))) rfl

theorem cubic_order (a b c d : R) :
    (add (add a b) (sub c d)) = (add (add (sub a d) b) c) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.sub (RExpr.var 2) (RExpr.var 3)))
    (RExpr.add (RExpr.add (RExpr.sub (RExpr.var 0) (RExpr.var 3)) (RExpr.var 1)) (RExpr.var 2)) rfl

theorem trace_double_identity (a b : R) :
    (sub (mul (add a b) (add a b)) (add (mul a b) (mul a b))) = (add (mul a a) (mul b b)) := by
  let env : Nat → R | 0 => a | _ => b
  exact ring_eq_of_norm env (RExpr.sub (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 0) (RExpr.var 1))) (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.var 0) (RExpr.var 1))))
    (RExpr.add (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 1))) rfl

theorem torus_paired (a b c : R) :
    (mul (add (ofNat 1) (mul a b)) (add (ofNat 1) (mul a c))) = (add (add (ofNat 1) (mul a (add b c))) (mul (mul a a) (mul b c))) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.mul (RExpr.add (RExpr.cNat 1) (RExpr.mul (RExpr.var 0) (RExpr.var 1))) (RExpr.add (RExpr.cNat 1) (RExpr.mul (RExpr.var 0) (RExpr.var 2))))
    (RExpr.add (RExpr.add (RExpr.cNat 1) (RExpr.mul (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.var 2)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))) rfl

theorem cycle_pair (a : R) :
    (mul (add (ofNat 1) a) (sub (ofNat 1) a)) = (sub (ofNat 1) (mul a a)) := by
  let env : Nat → R | _ => a
  exact ring_eq_of_norm env (RExpr.mul (RExpr.add (RExpr.cNat 1) (RExpr.var 0)) (RExpr.sub (RExpr.cNat 1) (RExpr.var 0)))
    (RExpr.sub (RExpr.cNat 1) (RExpr.mul (RExpr.var 0) (RExpr.var 0))) rfl

theorem cycle_expand (a b c : R) :
    (mul (mul (add (ofNat 1) a) (sub (ofNat 1) b)) (add (ofNat 1) c)) = (sub (add (add (ofNat 1) a) (mul (add (ofNat 1) a) (sub c b))) (mul (add (ofNat 1) a) (mul b c))) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.mul (RExpr.mul (RExpr.add (RExpr.cNat 1) (RExpr.var 0)) (RExpr.sub (RExpr.cNat 1) (RExpr.var 1))) (RExpr.add (RExpr.cNat 1) (RExpr.var 2)))
    (RExpr.sub (RExpr.add (RExpr.add (RExpr.cNat 1) (RExpr.var 0)) (RExpr.mul (RExpr.add (RExpr.cNat 1) (RExpr.var 0)) (RExpr.sub (RExpr.var 2) (RExpr.var 1)))) (RExpr.mul (RExpr.add (RExpr.cNat 1) (RExpr.var 0)) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))) rfl

theorem cycle_coefficients (a b c : R) :
    (mul (mul (add (ofNat 1) a) (sub (ofNat 1) b)) (add (ofNat 1) c)) = (sub (sub (add (add (add (ofNat 1) a) (sub c b)) (mul a (sub c b))) (mul b c)) (mul a (mul b c))) := by
  let env : Nat → R | 0 => a | 1 => b | _ => c
  exact ring_eq_of_norm env (RExpr.mul (RExpr.mul (RExpr.add (RExpr.cNat 1) (RExpr.var 0)) (RExpr.sub (RExpr.cNat 1) (RExpr.var 1))) (RExpr.add (RExpr.cNat 1) (RExpr.var 2)))
    (RExpr.sub (RExpr.sub (RExpr.add (RExpr.add (RExpr.add (RExpr.cNat 1) (RExpr.var 0)) (RExpr.sub (RExpr.var 2) (RExpr.var 1))) (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.var 2) (RExpr.var 1)))) (RExpr.mul (RExpr.var 1) (RExpr.var 2))) (RExpr.mul (RExpr.var 0) (RExpr.mul (RExpr.var 1) (RExpr.var 2)))) rfl

theorem two_tail_expand (a b x : R) :
    (mul (add (ofNat 1) (mul a x)) (add (ofNat 1) (mul b (sub (mul x x) (ofNat 2))))) = (add (add (add (sub (ofNat 1) (mul (ofNat 2) b)) (mul (mul a (sub (ofNat 1) (mul (ofNat 2) b))) x)) (mul b (mul x x))) (mul (mul a b) (mul (mul x x) x))) := by
  let env : Nat → R | 0 => a | 1 => b | _ => x
  exact ring_eq_of_norm env (RExpr.mul (RExpr.add (RExpr.cNat 1) (RExpr.mul (RExpr.var 0) (RExpr.var 2))) (RExpr.add (RExpr.cNat 1) (RExpr.mul (RExpr.var 1) (RExpr.sub (RExpr.mul (RExpr.var 2) (RExpr.var 2)) (RExpr.cNat 2)))))
    (RExpr.add (RExpr.add (RExpr.add (RExpr.sub (RExpr.cNat 1) (RExpr.mul (RExpr.cNat 2) (RExpr.var 1))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.sub (RExpr.cNat 1) (RExpr.mul (RExpr.cNat 2) (RExpr.var 1)))) (RExpr.var 2))) (RExpr.mul (RExpr.var 1) (RExpr.mul (RExpr.var 2) (RExpr.var 2)))) (RExpr.mul (RExpr.mul (RExpr.var 0) (RExpr.var 1)) (RExpr.mul (RExpr.mul (RExpr.var 2) (RExpr.var 2)) (RExpr.var 2)))) rfl

theorem dickson_reassemble (a b c d : R) :
    (sub (add (add a b) (add c d)) (add c b)) = (add a d) := by
  let env : Nat → R | 0 => a | 1 => b | 2 => c | _ => d
  exact ring_eq_of_norm env (RExpr.sub (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.add (RExpr.var 2) (RExpr.var 3))) (RExpr.add (RExpr.var 2) (RExpr.var 1)))
    (RExpr.add (RExpr.var 0) (RExpr.var 3)) rfl



theorem mul_sub (a b c : R) : a *. (b -. c) = a *. b -. a *. c := by
  unfold sub
  rw [left_distrib, mul_neg]
theorem sub_mul (a b c : R) : (a -. b) *. c = a *. c -. b *. c := by
  unfold sub
  rw [right_distrib, neg_mul]
theorem mul_flip (a b c : R) : a *. (b *. c) = b *. (a *. c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem mul_swap (a b c : R) : a *. b *. c = a *. c *. b := by
  rw [mul_assoc, mul_comm b c, ← mul_assoc]
theorem mul_cross (a b c d : R) : (a *. b) *. (c *. d) = (a *. c) *. (b *. d) := by
  rw [mul_assoc, mul_flip b c, mul_assoc]
theorem sub_neg (a b : R) : neg (a -. b) = b -. a := (sub_reverse a b).symm

def br (a b c d : R) := a *. d -. b *. c

theorem br_swap (a b c d : R) : neg (br a b c d) = br b a d c := sub_neg _ _
theorem br_rows (a b c d : R) : neg (br a b c d) = br c d a b := by
  unfold br
  rw [sub_neg, mul_comm b c, mul_comm a d]
theorem br_transpose (a b c d : R) : br a b c d = br a c b d := by
  unfold br
  rw [mul_comm b c]
theorem br_singular (a b : R) : br a b a b = zero := by
  unfold br
  rw [mul_comm b a, sub_self]
theorem br_scale_first (a b c d k : R) : br (k *. a) (k *. b) c d = k *. br a b c d := by
  unfold br
  rw [mul_sub, mul_assoc, mul_assoc]
theorem br_scale_second (a b c d k : R) : br a b (k *. c) (k *. d) = k *. br a b c d := by
  unfold br
  rw [mul_sub, mul_flip a k, mul_flip b k]
theorem br_add_first (a b c d e f : R) : br (a +. e) (b +. f) c d = br a b c d +. br e f c d := by
  unfold br
  rw [right_distrib, right_distrib, sum_difference]
theorem br_add_second (a b c d e f : R) : br a b (c +. e) (d +. f) = br a b c d +. br a b e f := by
  unfold br
  rw [left_distrib, left_distrib, sum_difference]
theorem br_shear (a b c d k : R) : br a b (c +. k *. a) (d +. k *. b) = br a b c d := by
  rw [br_add_second, br_scale_second, br_singular, mul_zero, add_zero]

def pivotWire (a c d : R) := a *. (c +. d)
def pivotDiff (a b c d : R) := pivotWire a c d -. (b +. a) *. d
def pivotCross (a b c d e : R) :=
  (a -. b) *. (c +. d +. e) -. pivotWire a c d +. pivotWire b c e
theorem pivotDiff_ok (a b c d : R) : pivotDiff a b c d = br a b d c :=
  wedge_pivot a b c d
theorem pivotCross_ok (a b c d e : R) : pivotCross a b c d e = br a b d e := by
  unfold pivotCross pivotWire br
  rw [sub_mul, left_distrib a (c +. d), add_assoc c d e, add_comm d e, ← add_assoc c e d,
      left_distrib b (c +. e), sum_difference]
  exact pivot_cancel _ _ _

def incidence (x y z p q s : R) := z *. p -. y *. q +. x *. s
theorem row_left (a b c d e f : R) :
    incidence a b c (br b a e d) (br c a f d) (br c b f e) = zero := by
  unfold incidence br
  rw [mul_sub, mul_sub, mul_sub, mul_flip c b d, mul_flip c a e, mul_flip b a f]
  rw [flip_cyclic, cycle_zero]
  rfl
theorem row_right (a b c d e f : R) :
    incidence d e f (br b a e d) (br c a f d) (br c b f e) = zero := by
  have h := row_left d e f a b c
  unfold incidence at *
  rw [← br_rows b a e d, ← br_rows c a f d, ← br_rows c b f e,
      mul_neg, mul_neg, mul_neg] at h
  have hn (x y z : R) : neg x -. neg y +. neg z = neg (x -. y +. z) := by
    unfold sub
    rw [neg_add_rev, neg_add_rev]
  rw [hn] at h
  have hh := congrArg neg h
  rw [neg_neg, neg_zero] at hh
  exact hh
theorem incidence_diff (a b c d e f p q s : R) :
    incidence (a -. d) (b -. e) (c -. f) p q s =
      incidence a b c p q s -. incidence d e f p q s := by
  unfold incidence
  rw [sub_mul, sub_mul, sub_mul, difference_pair, difference_sum]
theorem row_difference (a b c d e f : R) :
    incidence (d -. a) (e -. b) (f -. c) (br b a e d) (br c a f d) (br c b f e) = zero := by
  rw [incidence_diff, row_left, row_right, sub_zero]
theorem incidence_scale (a b c d p q s : R) :
    incidence (d *. a) (d *. b) (d *. c) p q s = d *. incidence a b c p q s := by
  unfold incidence
  rw [left_distrib, mul_sub, mul_assoc, mul_assoc, mul_assoc]
theorem incidence012 (a b c A B C : R) :
    (C -. c) *. br b a B A -. (B -. b) *. br c a C A +. (A -. a) *. br c b C B = zero :=
  row_difference a b c A B C
theorem incidence013 (a b d A B D : R) :
    (D -. d) *. br b a B A -. (B -. b) *. br d a D A +. (A -. a) *. br d b D B = zero :=
  row_difference a b d A B D
theorem incidence023 (a c d A C D : R) :
    (D -. d) *. br c a C A -. (C -. c) *. br d a D A +. (A -. a) *. br d c D C = zero :=
  row_difference a c d A C D
theorem incidence123 (b c d B C D : R) :
    (D -. d) *. br c b C B -. (C -. c) *. br d b D B +. (B -. b) *. br d c D C = zero :=
  row_difference b c d B C D
theorem grassmannPlucker (a b c d A B C D : R) :
    br b a B A *. br d c D C -. br c a C A *. br d b D B +. br d a D A *. br c b C B = zero := by
  rw [mul_comm (br b a B A), mul_comm (br c a C A)]
  change incidence (d *. A -. a *. D) (d *. B -. b *. D) (d *. C -. c *. D)
    (br b a B A) (br c a C A) (br c b C B) = zero
  rw [mul_comm a D, mul_comm b D, mul_comm c D, incidence_diff, incidence_scale,
      incidence_scale, row_left, row_right, mul_zero, mul_zero, sub_zero]

-- The three types of products used after choosing two common pivot columns.
def anchored (a b c d v t : R) :=
  pivotDiff v (a -. b) (c -. d) t +. pivotCross v b (c -. d) t d
theorem anchorShift (a b c d v t : R) :
    br v (a -. b) t (c -. d) +. br v b t d = br v a t c := by
  unfold br
  rw [mul_sub, sub_mul, restore_column]
theorem anchored_ok (a b c d v t : R) : anchored a b c d v t = br v a t c := by
  rw [anchored, pivotDiff_ok, pivotCross_ok, anchorShift]
theorem pivotWire_shift (a c d : R) : pivotWire a (c -. d) d = a *. c := by
  rw [pivotWire, sub_add_cancel]
def anchoredCross (a b c d v : R) :=
  (a -. b) *. (c +. v) -. pivotWire a (c -. d) v +. b *. c
theorem anchoredCross_ok (a b c d v : R) : anchoredCross a b c d v = br a b v d := by
  have h := pivotCross_ok a b (c -. d) v d
  unfold pivotCross at h
  rw [add_assoc, add_comm v d, ← add_assoc, sub_add_cancel, pivotWire_shift] at h
  exact h
theorem eq_of_sub_eq_zero_iff (a b : R) : a -. b = zero ↔ a = b :=
  Iff.intro eq_of_sub_eq_zero sub_eq_zero_of_eq


-- Laplace expansion on rows 0,2. Columns 23 and 13 of the odd pair
-- are reversed to absorb signs. Upper triangle in row-major order.
def detSym4 (p q r x e f y h z w : R) :=
    br p q r f *. br y f w z -. br p r r h *. br y e w y -.
    br p x r z *. br e f y z -. br q r f h *. br q y x w +.
    br q x f z *. br q f x z -. br r x h z *. br q e x y

def detBez4 (p q r s t u x y z w : R) :=
  detSym4 p q r x (r +. s) (t +. x) y (u +. y) z w

theorem E_reuse (p q r s x y z : R) (h : z *. p -. y *. q +. x *. s = zero) :
    br q (r +. s) x y = br p x r z := by
  rw [incidence_isolate] at h
  have h := eq_of_sub_eq_zero h
  unfold br
  rw [mul_comm q y, ← h, right_distrib, mul_comm x s, sub_sum_cancel,
      mul_comm p z, mul_comm r x]

theorem G_reuse (q r u x y z w : R) (h : w *. q -. z *. r +. x *. u = zero) :
    br q y x w = br r x (u +. y) z := by
  rw [incidence_isolate] at h
  have h := eq_of_sub_eq_zero h
  unfold br
  rw [mul_comm r z, ← h, left_distrib, add_comm (x *. u) (x *. y), sub_sum_cancel, mul_comm w q, mul_comm x y]

theorem fold_last (a b c d e : R) :
    a -. b *. d +. c -. d *. e = a -. (b +. e) *. d +. c := by
  rw [right_distrib, sub_collect, mul_comm e d]
  unfold sub
  rw [add_assoc _ c, add_comm c, ← add_assoc]

def compact5 (B H E L S G I J K : R) :=
  B *. J -. H *. K -. E *. I -. (L +. E) *. G +. S *. S

theorem laplace_five (p q r s t u x y z w : R)
    (h1 : z *. p -. y *. q +. x *. s = zero)
    (h3 : w *. q -. z *. r +. x *. u = zero) :
    detBez4 p q r s t u x y z w =
    compact5 (br p q r (t +. x)) (br p r r (u +. y)) (br p x r z)
      (br q r (t +. x) (u +. y)) (br q x (t +. x) z) (br r x (u +. y) z)
      (br (r +. s) (t +. x) y z) (br y (t +. x) w z) (br y (r +. s) w y) := by
  unfold detBez4 detSym4 compact5
  rw [E_reuse _ _ _ _ _ _ _ h1, G_reuse _ _ _ _ _ _ _ h3,
      br_transpose q (t +. x) x z, fold_last]

-- Fourteen quadratic gates, followed by five products of their linear combinations.
def tail19 (p q r s t u x y z w : R) :=
  let e := r +. s
  let f := t +. x
  let h := u +. y
  let m := x *. f
  let n := q *. z
  let c := f -. z
  let d := q -. x
  let a := p *. (c +. r)
  let b := r *. (c +. h)
  let E := (p -. x) *. (c +. r +. z) -. a +. m
  let G := (r -. x) *. (c +. h +. z) -. b +. m
  let B := a -. (d +. p) *. r +. E
  let H := neg ((r -. p) *. (c +. h +. r) -. b +. a)
  let L := neg (b -. (d +. r) *. h +. G)
  let S := n -. m
  let k := x -. z
  let l := e *. (k +. y)
  let j := y *. (k +. w)
  let I := (e -. f) *. (x +. y) -. l +. m
  let J := (y -. f) *. (x +. w) -. j +. m
  let K := (y -. e) *. (k +. w +. y) -. j +. l
  compact5 B H E L S G I J K

theorem tail19_ok (p q r s t u x y z w : R)
    (h1 : z *. p -. y *. q +. x *. s = zero)
    (h3 : w *. q -. z *. r +. x *. u = zero) :
    tail19 p q r s t u x y z w = detBez4 p q r s t u x y z w := by
  rw [laplace_five _ _ _ _ _ _ _ _ _ _ h1 h3]
  let e := r +. s
  let f := t +. x
  let h := u +. y
  dsimp only [tail19]
  rw [← pivotWire_shift x f z]
  change compact5 (anchored q x f z p r) (neg (pivotCross r p (f -. z) h r))
    (pivotCross p x (f -. z) r z) (neg (anchored q x f z r h))
    (q *. z -. pivotWire x (f -. z) z) (pivotCross r x (f -. z) h z)
    ((e -. f) *. (x +. y) -. pivotWire e (x -. z) y +. pivotWire x (f -. z) z)
    ((y -. f) *. (x +. w) -. pivotWire y (x -. z) w +. pivotWire x (f -. z) z)
    (pivotCross y e (x -. z) w y) = _
  rw [anchored_ok, anchored_ok, pivotCross_ok, pivotCross_ok, pivotCross_ok, pivotCross_ok,
      br_swap, br_swap, pivotWire_shift, mul_comm x f]
  rw [← anchoredCross, ← anchoredCross, anchoredCross_ok, anchoredCross_ok, mul_comm f x]
  rfl

def slp28 (a b c d A B C D : R) :=
  let b1 := b *. (A +. B)
  let b2 := c *. (A +. C)
  let b3 := d *. (A +. D)
  let p := b1 -. (a +. b) *. B
  let q := b2 -. (a +. c) *. C
  let r := b3 -. (a +. d) *. D
  let s := (c -. b) *. (A +. C +. B) -. b2 +. b1
  let t := (d -. b) *. (A +. D +. B) -. b3 +. b1
  let u := (d -. c) *. (A +. D +. C) -. b3 +. b2
  tail19 p q r s t u (A -. a) (B -. b) (C -. c) (D -. d)

def bezoutianResultant4 (a b c d A B C D : R) :=
  detBez4 (br b a B A) (br c a C A) (br d a D A) (br c b C B) (br d b D B) (br d c D C)
    (A -. a) (B -. b) (C -. c) (D -. d)

theorem res44_28_products (a b c d A B C D : R) :
    slp28 a b c d A B C D = bezoutianResultant4 a b c d A B C D := by
  change tail19 (pivotDiff b a A B) (pivotDiff c a A C) (pivotDiff d a A D)
    (pivotCross c b A C B) (pivotCross d b A D B) (pivotCross d c A D C)
    (A -. a) (B -. b) (C -. c) (D -. d) = _
  rw [pivotDiff_ok, pivotDiff_ok, pivotDiff_ok, pivotCross_ok, pivotCross_ok, pivotCross_ok]
  exact tail19_ok _ _ _ _ _ _ _ _ _ _ (incidence012 a b c A B C) (incidence023 a c d A C D)

-- Apply the Klein quadric a second time, now to the compounds of B.
def compact3 (B H E L S G I J K : R) :=
  (B -. E) *. (J +. G) -. (H -. S) *. (K +. S) +. (G -. E) *. (I -. L)

theorem sum_rotate (a b c : R) : a +. (b +. c) = b +. (a +. c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem double_plucker (B H E L S G I J K : R) :
    compact3 B H E L S G I J K =
    compact5 B H E L S G I J K +. (G *. B -. S *. H +. E *. L) +.
      (neg J *. E -. neg K *. S +. G *. I) := by
  unfold compact3 compact5
  conv =>
    lhs
    simp only [sub, left_distrib, mul_neg, neg_add_rev, neg_neg,
             add_assoc, add_comm, sum_rotate, mul_comm]
  conv =>
    rhs
    simp only [sub, left_distrib, mul_neg, neg_add_rev, neg_neg,
             add_assoc, add_comm, sum_rotate, mul_comm]


theorem laplace_three (p q r s t u x y z w : R)
    (h1 : z *. p -. y *. q +. x *. s = zero)
    (h3 : w *. q -. z *. r +. x *. u = zero) :
    detBez4 p q r s t u x y z w =
    compact3 (br p q r (t +. x)) (br p r r (u +. y)) (br p x r z)
      (br q r (t +. x) (u +. y)) (br q x (t +. x) z) (br r x (u +. y) z)
      (br (r +. s) (t +. x) y z) (br y (t +. x) w z) (br y (r +. s) w y) := by
  have ev := grassmannPlucker x r q p z (u +. y) (t +. x) r
  have od := grassmannPlucker y (t +. x) (r +. s) q w z y x
  rw [E_reuse _ _ _ _ _ _ _ h1, G_reuse _ _ _ _ _ _ _ h3,
      br_transpose q (t +. x) x z, ← br_swap y (t +. x) w z, ← br_swap y (r +. s) w y] at od
  rw [laplace_five _ _ _ _ _ _ _ _ _ _ h1 h3, double_plucker, ev, od, add_zero, add_zero]

-- Fourteen quadratic gates, followed by three products of their linear combinations.
def tail17 (p q r s t u x y z w : R) :=
  let e := r +. s
  let f := t +. x
  let h := u +. y
  let m := x *. f
  let n := q *. z
  let c := f -. z
  let d := q -. x
  let a := p *. (c +. r)
  let b := r *. (c +. h)
  let E := (p -. x) *. (c +. r +. z) -. a +. m
  let G := (r -. x) *. (c +. h +. z) -. b +. m
  let B := a -. (d +. p) *. r +. E
  let H := neg ((r -. p) *. (c +. h +. r) -. b +. a)
  let L := neg (b -. (d +. r) *. h +. G)
  let S := n -. m
  let k := x -. z
  let l := e *. (k +. y)
  let j := y *. (k +. w)
  let I := (e -. f) *. (x +. y) -. l +. m
  let J := (y -. f) *. (x +. w) -. j +. m
  let K := (y -. e) *. (k +. w +. y) -. j +. l
  compact3 B H E L S G I J K

theorem tail17_ok (p q r s t u x y z w : R)
    (h1 : z *. p -. y *. q +. x *. s = zero)
    (h3 : w *. q -. z *. r +. x *. u = zero) :
    tail17 p q r s t u x y z w = detBez4 p q r s t u x y z w := by
  rw [laplace_three _ _ _ _ _ _ _ _ _ _ h1 h3]
  let e := r +. s
  let f := t +. x
  let h := u +. y
  dsimp only [tail17]
  rw [← pivotWire_shift x f z]
  change compact3 (anchored q x f z p r) (neg (pivotCross r p (f -. z) h r))
    (pivotCross p x (f -. z) r z) (neg (anchored q x f z r h))
    (q *. z -. pivotWire x (f -. z) z) (pivotCross r x (f -. z) h z)
    ((e -. f) *. (x +. y) -. pivotWire e (x -. z) y +. pivotWire x (f -. z) z)
    ((y -. f) *. (x +. w) -. pivotWire y (x -. z) w +. pivotWire x (f -. z) z)
    (pivotCross y e (x -. z) w y) = _
  rw [anchored_ok, anchored_ok, pivotCross_ok, pivotCross_ok, pivotCross_ok, pivotCross_ok,
      br_swap, br_swap, pivotWire_shift, mul_comm x f]
  rw [← anchoredCross, ← anchoredCross, anchoredCross_ok, anchoredCross_ok, mul_comm f x]
  rfl

def slp26 (a b c d A B C D : R) :=
  let b1 := b *. (A +. B)
  let b2 := c *. (A +. C)
  let b3 := d *. (A +. D)
  let p := b1 -. (a +. b) *. B
  let q := b2 -. (a +. c) *. C
  let r := b3 -. (a +. d) *. D
  let s := (c -. b) *. (A +. C +. B) -. b2 +. b1
  let t := (d -. b) *. (A +. D +. B) -. b3 +. b1
  let u := (d -. c) *. (A +. D +. C) -. b3 +. b2
  tail17 p q r s t u (A -. a) (B -. b) (C -. c) (D -. d)

theorem res44_26_products (a b c d A B C D : R) :
    slp26 a b c d A B C D = bezoutianResultant4 a b c d A B C D := by
  change tail17 (pivotDiff b a A B) (pivotDiff c a A C) (pivotDiff d a A D)
    (pivotCross c b A C B) (pivotCross d b A D B) (pivotCross d c A D C)
    (A -. a) (B -. b) (C -. c) (D -. d) = _
  rw [pivotDiff_ok, pivotDiff_ok, pivotDiff_ok, pivotCross_ok, pivotCross_ok, pivotCross_ok]
  exact tail17_ok _ _ _ _ _ _ _ _ _ _ (incidence012 a b c A B C) (incidence023 a c d A C D)



def negDetBez3 (a b c d e f : R) :=
  a *. (e *. e) +. f *. (b *. b) +.
  ((d +. c) *. (c *. c -. a *. f) -. c *. (b *. e) -. c *. (b *. e))

def cubic7 (a b c d e f : R) :=
  a *. (e *. e -. f *. (d +. c +. c +. c)) +. f *. (b *. b) +. (c *. c) *. (c -. d)

theorem cubic_mixed (a b c d e f : R) (h : f *. a -. e *. b +. c *. d = zero) :
    c *. (b *. e) = (c *. c) *. d +. (a *. f) *. c := by
  rw [flip_cyclic, incidence_isolate] at h
  have h := eq_of_sub_eq_zero h
  rw [mul_comm b e, ← h, left_distrib, ← mul_assoc, mul_comm f a, mul_comm c (a *. f)]
theorem cubic7_ok (a b c d e f : R) (h : f *. a -. e *. b +. c *. d = zero) :
    cubic7 a b c d e f = negDetBez3 a b c d e f := by
  unfold cubic7 negDetBez3
  rw [cubic_mixed _ _ _ _ _ _ h, cubic_balance, cubic_order, mul_sub a, ← mul_assoc a f]
def slp12 (a b c A B C : R) :=
  cubic7 (pivotDiff b a A B) (pivotDiff c a A C) (A -. a) (pivotCross c b A C B) (B -. b) (C -. c)
theorem res33_12_products (a b c A B C : R) :
    slp12 a b c A B C = negDetBez3 (br b a B A) (br c a C A) (A -. a) (br c b C B) (B -. b) (C -. c) := by
  rw [slp12, pivotDiff_ok, pivotDiff_ok, pivotCross_ok, cubic7_ok _ _ _ _ _ _ (incidence012 a b c A B C)]


-- Coefficients of the divided difference. The fifth row and column are
-- zero padding, so predecessor of zero can use the same sentinel.
inductive Ix where
  | i0 | i1 | i2 | i3 | i4
open Ix
def predecessor : Ix → Ix
  | i0 => i4
  | i1 => i0
  | i2 => i1
  | i3 => i2
  | i4 => i3
def monic4 (a b c d : R) : Ix → R
  | i0 => a
  | i1 => b
  | i2 => c
  | i3 => d
  | i4 => one
def pick (a b c d e : R) : Ix → R
  | i0 => a
  | i1 => b
  | i2 => c
  | i3 => d
  | i4 => e
def entry4 (p q r s t u x y z w : R) (i j : Ix) :=
  pick
    (pick p q r x zero j)
    (pick q (r +. s) (t +. x) y zero j)
    (pick r (t +. x) (u +. y) z zero j)
    (pick x y z w zero j)
    (pick zero zero zero zero zero j)
    i
theorem entry_symmetric (p q r s t u x y z w : R) (i j : Ix) :
    entry4 p q r s t u x y z w i j = entry4 p q r s t u x y z w j i := by
  cases i <;> cases j <;> rfl
theorem sub_strip (a b : R) : a +. b -. a = b := by rw [add_comm, add_sub_cancel]
theorem zero_sub (a : R) : zero -. a = neg a := zero_add _
theorem br_diagonal (a b : R) : br a a b b = zero := sub_self _
theorem br_monic (a b : R) : br one a one b = b -. a := by
  rw [br, one_mul, mul_one]
theorem strip_reverse (a b : R) : a -. (a +. b) = neg b := by rw [← sub_neg, sub_strip]
theorem strip_reverse2 (a b : R) : a -. (b +. a) = neg b := by rw [add_comm b, strip_reverse]

theorem quartic_divided_difference_coefficients (a b c d A B C D : R) (i j : Ix) :
    let H := entry4 (br b a B A) (br c a C A) (br d a D A)
            (br c b C B) (br d b D B) (br d c D C) (A -. a) (B -. b) (C -. c) (D -. d)
    H (predecessor i) j -. H i (predecessor j) =
      br (monic4 a b c d i) (monic4 a b c d j) (monic4 A B C D i) (monic4 A B C D j) := by
  cases i <;> cases j <;> dsimp only [predecessor, entry4, pick, monic4]
  all_goals first
    | rw [sub_self, br_diagonal]
    | rw [sub_zero, br_monic]
    | rw [zero_sub, ← br_swap, br_monic]
    | rw [zero_sub, br_swap]
    | rw [sub_zero]
    | rw [sub_strip]
    | rw [add_sub_cancel]
    | rw [strip_reverse, br_swap]
    | rw [strip_reverse2, br_swap]


def pw (u : R) : Nat → R
  | 0 => one
  | n+1 => pw u n *. u

theorem pw_zero (u : R) : pw u 0 = one := rfl
theorem pw_one (u : R) : pw u 1 = u := one_mul _
theorem pw_next (u : R) (n : Nat) : pw u (n+1) = pw u n *. u := rfl
theorem power_sum (u : R) (m n : Nat) :
    pw u (m+n) = pw u m *. pw u n := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih => rw [Nat.add_succ, pw_next, ih, pw_next, mul_assoc]
theorem power_product (u v : R) (n : Nat) :
    pw (u *. v) n = pw u n *. pw v n := by
  induction n with
  | zero => exact (one_mul _).symm
  | succ n ih => rw [pw_next, ih, pw_next, pw_next, mul_cross]
theorem power_compose (u : R) (m n : Nat) : pw (pw u m) n = pw u (m*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw_next, ih, Nat.mul_succ, power_sum]
theorem power_unit (n : Nat) : pw (one : R) n = one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw_next, ih, one_mul]
theorem power_inverse (u v : R) (h : u *. v = one) (n : Nat) :
    pw u n *. pw v n = one := by rw [← power_product, h, power_unit]
theorem cancel_powers (u v : R) (h : u *. v = one) (m n : Nat) :
    pw u (m+n) *. pw v n = pw u m := by
  rw [power_sum, mul_assoc, power_inverse _ _ h, mul_one]
theorem power_double (u : R) (n : Nat) : pw u (n+n) = sq (pw u n) := power_sum _ _ _
theorem power_period (u : R) (m n : Nat) (h : pw u n = one) :
    pw u (m+n) = pw u m := by rw [power_sum,h,mul_one]
theorem inverse_period (u v : R) (n : Nat) (h : u *. v = one) (period : pw u n = one) :
    pw v n = one := by
  have hh := power_inverse _ _ h n
  rw [period, one_mul] at hh
  exact hh

def tr (u v : R) (n : Nat) := pw u n +. pw v n
def dickson (x : R) : Nat → R
  | 0 => one +. one
  | 1 => x
  | n+2 => x *. dickson x (n+1) -. dickson x n

theorem trace_swap (u v : R) (n : Nat) : tr u v n = tr v u n := add_comm _ _
theorem trace_zero (u v : R) : tr u v 0 = one +. one := rfl
theorem trace_one (u v : R) : tr u v 1 = u +. v := by rw [tr,pw_one,pw_one]
theorem trace_period (u v : R) (m n : Nat) (h : u *. v = one) (p : pw u n = one) :
    tr u v (m+n) = tr u v m := by
  rw [tr, power_period _ _ _ p, power_period _ _ _ (inverse_period _ _ _ h p)]
  rfl
theorem trace_product (u v : R) (h : u *. v = one) (m n : Nat) :
    tr u v (m+n) *. tr u v n = tr u v (m+n+n) +. tr u v m := by
  unfold tr
  have g : v *. u = one := by rw [mul_comm, h]
  rw [pair_mirror, cancel_powers _ _ h, cancel_powers _ _ g, ← power_sum, ← power_sum]
theorem trace_recur (u v : R) (h : u *. v = one) (m : Nat) :
    tr u v (m+2) = (u +. v) *. tr u v (m+1) -. tr u v m := by
  rw [mul_comm, ← trace_one u v, trace_product _ _ h, add_sub_cancel]
theorem dickson_lift (u v : R) (h : u *. v = one) :
    ∀ n, dickson (u +. v) n = tr u v n
  | 0 => rfl
  | 1 => (trace_one _ _).symm
  | n+2 => by
    rw [dickson, dickson_lift _ _ h (n+1), dickson_lift _ _ h n, ← trace_recur _ _ h n]
theorem dickson_product_lift (u v : R) (h : u *. v = one) (m n : Nat) :
    dickson (u +. v) (m+n) *. dickson (u +. v) n =
      dickson (u +. v) (m+n+n) +. dickson (u +. v) m := by
  rw [dickson_lift _ _ h, dickson_lift _ _ h, dickson_lift _ _ h, dickson_lift _ _ h,
      trace_product _ _ h]
theorem trace_compose (u v : R) (m n : Nat) (h : u *. v = one) :
    dickson (tr u v m) n = tr u v (m*n) := by
  rw [tr, dickson_lift _ _ (power_inverse u v h m), tr, power_compose, power_compose]
  rfl
theorem dickson_compose (u v : R) (m n : Nat) (h : u *. v = one) :
    dickson (dickson (u +. v) m) n = dickson (u +. v) (m*n) := by
  rw [dickson_lift _ _ h, trace_compose _ _ _ _ h, dickson_lift _ _ h]
theorem trace_reflect (u v : R) (m n : Nat) (h : u *. v = one) (p : pw u n = one)
    (le : m ≤ n) : tr u v (n-m) = tr u v m := by
  have g : v *. u = one := by rw [mul_comm, h]
  have a := cancel_powers u v h (n-m) m
  have b := cancel_powers v u g (n-m) m
  rw [nat_sub_add_cancel n m le, p, one_mul] at a
  rw [nat_sub_add_cancel n m le, inverse_period _ _ _ h p, one_mul] at b
  rw [tr, ← a, ← b, add_comm]
  rfl
theorem trace_signed_shift (u v s : R) (m n : Nat) (a : pw u n = s) (b : pw v n = s) :
    tr u v (n+m) = s *. tr u v m := by
  rw [tr, tr, power_sum, power_sum, a, b, left_distrib]
theorem dickson_second (x : R) : dickson x 2 = x *. x -. ofNat 2 := by
  change x *. x -. (one +. one) = x *. x -. (ofNat 1 +. one)
  rw [ofNat_one]
theorem one_tail (u v y : R) (n : Nat) (h : u *. v = one) (p : pw u n = one) :
    one +. tr u v (n+1) *. y = one +. (u +. v) *. y := by
  rw [Nat.add_comm, trace_period _ _ _ _ h p, trace_one]

theorem dickson_step (x : R) (n : Nat) : dickson x (n+2) = x *. dickson x (n+1) -. dickson x n := by rw [dickson]
theorem dickson_adjacent (x : R) (n : Nat) :
    x *. dickson x (n+1) = dickson x (n+2) +. dickson x n := by
  rw [dickson_step x n, sub_add_cancel]

-- This recurrence uses no lift and works even when x is not a trace in R.
theorem dickson_product (x : R) (n : Nat) : ∀ m : Nat,
    dickson x (m+n) *. dickson x n = dickson x (m+n+n) +. dickson x m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m
    cases n with
    | zero =>
      change dickson x m *. (one +. one) = dickson x m +. dickson x m
      rw [left_distrib, mul_one]
    | succ n =>
      cases n with
      | zero =>
        change dickson x (m+1) *. x = _
        rw [mul_comm, dickson_adjacent]
      | succ n =>
        have h0 := ih n (Nat.lt_succ_of_lt (Nat.lt_succ_self n)) (m+2)
        have h1 := ih (n+1) (Nat.lt_succ_self _) m
        have h2 := ih (n+1) (Nat.lt_succ_self _) (m+2)
        have sh : m+2+n = m+n+2 := by rw [Nat.add_assoc, Nat.add_comm 2 n, Nat.add_assoc]
        rw [sh] at h0
        rw [Nat.add_succ (m+2), sh] at h2
        have eq1 : m+n+2+n = m+(n+1)+(n+1) := by
          rw [Nat.add_succ m, Nat.add_succ (m+n+1), Nat.succ_add]
        have eq2 : m+n+2+1+(n+1) = m+(n+2)+(n+2) := by
          rw [Nat.add_succ, Nat.succ_add (m+n+2), Nat.add_succ m (n+1)]
          rfl
        rw [eq1] at h0
        rw [eq2] at h2
        rw [dickson_step x n, mul_sub, ← mul_assoc, mul_comm _ x,
            Nat.add_succ m (n+1), dickson_adjacent, right_distrib, h1]
        rw [Nat.add_succ m n, h2, h0]
        exact dickson_reassemble _ _ _ _


-- Verify each quotient and upper bound using kernel arithmetic alone.
def validRem (n m : Nat) :=
  match Nat.beq (m%n + n * (m/n)) m with
  | true => Nat.ble (m%n) n
  | false => false
theorem valid_decomposition (m n : Nat) (e : validRem n m = true) :
    m%n + n * (m/n) = m ∧ m%n ≤ n := by
  unfold validRem at e
  cases h : Nat.beq (m%n + n * (m/n)) m with
  | false => rw [h] at e; exact nomatch e
  | true =>
    rw [h] at e
    exact And.intro (nat_eq_of_beq _ _ h) (Nat.le_of_ble_eq_true e)
def validList (n a : Nat) : List Nat → Bool
  | [] => true
  | i::is => match validRem n (a*i) with
    | true => validList n a is
    | false => false
theorem valid_cons (n a i : Nat) (is : List Nat) (e : validList n a (i::is) = true) :
    validRem n (a*i) = true ∧ validList n a is = true := by
  unfold validList at e
  cases h : validRem n (a*i) with
  | false => rw [h] at e; exact nomatch e
  | true => rw [h] at e; exact And.intro rfl e

theorem trace_mod (u v : R) (m n : Nat) (e : validRem n m = true) (h : u *. v = one) (p : pw u n = one) :
    tr u v m = tr u v (m % n) := by
  have a : pw u (n * (m/n)) = one := by rw [← power_compose, p, power_unit]
  have b := trace_period u v (m%n) (n * (m/n)) h a
  rw [(valid_decomposition _ _ e).1] at b
  exact b

def foldExp (n i : Nat) :=
  let r := i%n
  match Nat.ble r (n-r) with
  | true => r
  | false => n-r

theorem trace_fold (u v : R) (m n : Nat) (e : validRem n m = true) (h : u *. v = one) (p : pw u n = one) :
    tr u v m = tr u v (foldExp n m) := by
  rw [trace_mod u v m n e h p]
  unfold foldExp
  dsimp only
  cases Nat.ble (m%n) (n-m%n) with
  | true => rfl
  | false => exact (trace_reflect u v _ n h p (valid_decomposition _ _ e).2).symm

def sortFold (n a : Nat) : List Nat → List Nat
  | [] => []
  | i::is => monInsert (foldExp n (a*i)) (sortFold n a is)
def kernel (y : R) (d : Nat) (x : R) := pw (one +. x *. y) d
def slot (y x : R) (d : Nat) (indices : List Nat) :=
  monEval (fun i => kernel y d (dickson x i)) indices

theorem slot_nil (y x : R) (d : Nat) : slot y x d [] = one := rfl
theorem slot_cons (y x : R) (d i : Nat) (is : List Nat) :
    slot y x d (i::is) = kernel y d (dickson x i) *. slot y x d is := rfl
theorem slot_merge (y x : R) (d : Nat) (is js : List Nat) :
    slot y x d (monMul is js) = slot y x d is *. slot y x d js := monEval_mul _ _ _
theorem slot_fold (u v y : R) (n a d : Nat) (h : u *. v = one)
    (p : pw u n = one) (is : List Nat) (e : validList n a is = true) :
    slot y (tr u v a) d is = monEval (fun i => kernel y d (tr u v i)) (sortFold n a is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hv := valid_cons _ _ _ _ e
    rw [slot_cons, sortFold, monEval_insert, trace_compose _ _ _ _ h,
        trace_fold _ _ (a*i) _ hv.1 h p, ih hv.2]
theorem slot_collision (n a b : Nat) (is : List Nat) (ea : validList n a is = true) (eb : validList n b is = true)
    (he : sortFold n a is = sortFold n b is)
    (u v y : R) (d : Nat) (h : u *. v = one) (p : pw u n = one) :
    slot y (tr u v a) d is = slot y (tr u v b) d is := by
  rw [slot_fold _ _ _ _ _ _ h p _ ea, slot_fold _ _ _ _ _ _ h p _ eb, he]

def odd31 : List Nat := [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31]
def even31 : List Nat := [2,4,6,8,10,12,14,16,18,20,22,24,26,28,30]
def alt31 (y z x : R) (d : Nat) := slot y x d odd31 *. slot z x d even31
theorem two_slot_collision (n b : Nat)
    (oa : validList n 1 odd31 = true) (ob : validList n b odd31 = true)
    (ea : validList n 1 even31 = true) (eb : validList n b even31 = true)
    (ho : sortFold n 1 odd31 = sortFold n b odd31)
    (he : sortFold n 1 even31 = sortFold n b even31)
    (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u n = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v b) d := by
  unfold alt31
  rw [← trace_one u v, slot_collision _ _ _ _ oa ob ho _ _ _ _ h p,
      slot_collision _ _ _ _ ea eb he _ _ _ _ h p]


theorem collide31_n8_a3 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 8 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 3) d :=
  two_slot_collision 8 3 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n16_a3 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 16 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 3) d :=
  two_slot_collision 16 3 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n16_a5 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 16 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 5) d :=
  two_slot_collision 16 5 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n16_a7 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 16 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 7) d :=
  two_slot_collision 16 7 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a2 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 2) d :=
  two_slot_collision 31 2 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a3 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 3) d :=
  two_slot_collision 31 3 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a4 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 4) d :=
  two_slot_collision 31 4 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a5 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 5) d :=
  two_slot_collision 31 5 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a6 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 6) d :=
  two_slot_collision 31 6 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a7 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 7) d :=
  two_slot_collision 31 7 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a8 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 8) d :=
  two_slot_collision 31 8 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a9 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 9) d :=
  two_slot_collision 31 9 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a10 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 10) d :=
  two_slot_collision 31 10 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a11 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 11) d :=
  two_slot_collision 31 11 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a12 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 12) d :=
  two_slot_collision 31 12 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a13 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 13) d :=
  two_slot_collision 31 13 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a14 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 14) d :=
  two_slot_collision 31 14 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n31_a15 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 31 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 15) d :=
  two_slot_collision 31 15 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n32_a3 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 3) d :=
  two_slot_collision 32 3 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n32_a5 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 5) d :=
  two_slot_collision 32 5 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n32_a7 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 7) d :=
  two_slot_collision 32 7 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n32_a9 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 9) d :=
  two_slot_collision 32 9 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n32_a11 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 11) d :=
  two_slot_collision 32 11 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n32_a13 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 13) d :=
  two_slot_collision 32 13 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n32_a15 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 15) d :=
  two_slot_collision 32 15 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a3 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 3) d :=
  two_slot_collision 62 3 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a5 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 5) d :=
  two_slot_collision 62 5 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a7 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 7) d :=
  two_slot_collision 62 7 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a9 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 9) d :=
  two_slot_collision 62 9 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a11 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 11) d :=
  two_slot_collision 62 11 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a13 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 13) d :=
  two_slot_collision 62 13 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a15 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 15) d :=
  two_slot_collision 62 15 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a17 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 17) d :=
  two_slot_collision 62 17 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a19 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 19) d :=
  two_slot_collision 62 19 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a21 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 21) d :=
  two_slot_collision 62 21 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a23 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 23) d :=
  two_slot_collision 62 23 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a25 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 25) d :=
  two_slot_collision 62 25 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a27 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 27) d :=
  two_slot_collision 62 27 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n62_a29 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 62 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 29) d :=
  two_slot_collision 62 29 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a3 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 3) d :=
  two_slot_collision 64 3 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a5 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 5) d :=
  two_slot_collision 64 5 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a7 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 7) d :=
  two_slot_collision 64 7 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a9 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 9) d :=
  two_slot_collision 64 9 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a11 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 11) d :=
  two_slot_collision 64 11 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a13 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 13) d :=
  two_slot_collision 64 13 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a15 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 15) d :=
  two_slot_collision 64 15 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a17 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 17) d :=
  two_slot_collision 64 17 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a19 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 19) d :=
  two_slot_collision 64 19 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a21 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 21) d :=
  two_slot_collision 64 21 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a23 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 23) d :=
  two_slot_collision 64 23 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a25 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 25) d :=
  two_slot_collision 64 25 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a27 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 27) d :=
  two_slot_collision 64 27 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a29 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 29) d :=
  two_slot_collision 64 29 rfl rfl rfl rfl rfl rfl u v y z d h p

theorem collide31_n64_a31 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 64 = one) :
    alt31 y z (u +. v) d = alt31 y z (tr u v 31) d :=
  two_slot_collision 64 31 rfl rfl rfl rfl rfl rfl u v y z d h p


-- A complete dyadic cycle. No assumption that every nonzero element is a unit.
def strideProd (a r : R) : Nat → R
  | 0 => one
  | n+1 => strideProd a r n *. (one -. a *. pw r n)
theorem stride_single (a r : R) : strideProd a r 1 = one -. a := by
  change one *. (one -. a *. one) = _
  rw [one_mul,mul_one]
theorem stride_cut (a r : R) (m n : Nat) :
    strideProd a r (m+n) = strideProd a r m *. strideProd (a *. pw r m) r n := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih =>
    rw [Nat.add_succ, strideProd, ih, power_sum, ← mul_assoc a, mul_assoc, strideProd]
theorem paired_factor (a b : R) :
    (one -. a *. b) *. (one -. neg a *. b) = one -. (a *. a) *. (b *. b) := by
  have hn (t : R) : one -. neg t = one +. t := by rw [sub, neg_neg]
  rw [neg_mul, hn, mul_comm, sq_minus_prod, one_mul, mul_cross a b]
theorem stride_opposites (a r : R) (n : Nat) :
    strideProd a r n *. strideProd (neg a) r n = strideProd (a *. a) (r *. r) n := by
  induction n with
  | zero => exact one_mul _
  | succ n ih =>
    rw [strideProd, strideProd, mul_cross, ih, paired_factor, strideProd, power_product]
theorem stride_halve (a r : R) (m : Nat) (h : pw r m = neg one) :
    strideProd a r (m+m) = strideProd (a *. a) (r *. r) m := by
  rw [stride_cut, h, mul_neg, mul_one, stride_opposites]
def size2 : Nat → Nat
  | 0 => 1
  | n+1 => size2 n + size2 n
theorem size2_eq (n : Nat) : size2 n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [size2, ih, Nat.pow_succ, Nat.mul_two]
theorem stride_dyadic (k : Nat) (a r : R) (h : pw r (size2 k) = neg one) :
    strideProd a r (size2 (k+1)) = one -. pw a (size2 (k+1)) := by
  induction k generalizing a r with
  | zero =>
    rw [size2, stride_halve _ _ _ h, size2, stride_single]
    change one -. a *. a = one -. pw a 2
    rw [pw_next, pw_one]
  | succ k ih =>
    have rr : pw (r *. r) (size2 k) = neg one := by
      rw [power_product, ← power_sum]
      exact h
    rw [size2, stride_halve _ _ _ h, ih _ _ rr, power_product, power_sum]
theorem even_power_neg (a : R) (k : Nat) :
    pw (neg a) (size2 (k+1)) = pw a (size2 (k+1)) := by
  rw [size2, power_sum, power_sum a, ← power_product, sign_shift, power_product]
theorem cycle_even (k : Nat) (a r : R) (h : pw r (size2 k) = neg one) :
    strideProd (neg a) r (size2 (k+1)) = one -. pw a (size2 (k+1)) := by
  rw [stride_dyadic _ _ _ h, even_power_neg]
theorem cycle_odd (k : Nat) (b r : R) (h : pw (r *. r) (size2 k) = neg one) :
    strideProd (neg (b *. r)) (r *. r) (size2 (k+1)) = one +. pw b (size2 (k+1)) := by
  have hr : pw r (size2 (k+1)) = neg one := by
    rw [size2, power_sum, ← power_product, h]
  rw [cycle_even _ _ _ h, power_product, hr, mul_neg, mul_one, sub, neg_neg]
def streamCycle (k : Nat) (a b r : R) :=
  (one +. a) *. strideProd (neg a) (r *. r) (size2 (k+1)) *.
    strideProd (neg (b *. r)) (r *. r) (size2 (k+1))
def compactCycle (k : Nat) (a b : R) :=
  (one +. a) *. (one -. pw a (size2 (k+1))) *. (one +. pw b (size2 (k+1)))
theorem cycle_compact (k : Nat) (a b r : R) (h : pw (r *. r) (size2 k) = neg one) :
    streamCycle k a b r = compactCycle k a b := by
  rw [streamCycle, compactCycle, cycle_even _ _ _ h, cycle_odd _ _ _ h]
theorem cycle_six (k : Nat) (a b r : R) (h : pw (r *. r) (size2 k) = neg one) :
    let j := size2 (k+1)
    let d := pw b j -. pw a j
    let t := pw a j *. pw b j
    streamCycle k a b r = one +. a +. d +. a *. d -. t -. a *. t := by
  dsimp only
  rw [cycle_compact _ _ _ _ h, compactCycle, ← ofNat_one (R := R), cycle_coefficients]
theorem channel_gap (x a b : R) (m : Nat) :
    pw (x *. b) m -. pw (x *. a) m = pw x m *. (pw b m -. pw a m) := by
  rw [power_product, power_product, mul_sub]
theorem channel_top (x a b : R) (m : Nat) :
    pw (x *. a) m *. pw (x *. b) m = pw x (m+m) *. (pw a m *. pw b m) := by
  rw [power_product, power_product, mul_cross, power_sum]
theorem channel_next (x a c : R) (m : Nat) :
    (x *. a) *. (pw x m *. c) = pw x (m+1) *. (a *. c) := by
  rw [mul_cross, mul_comm x (pw x m), pw_next]
def rankSixEval (x a b : R) (m : Nat) :=
  let d := pw b m -. pw a m
  let t := pw a m *. pw b m
  one +. x *. a +. pw x m *. d +. pw x (m+1) *. (a *. d)
    -. pw x (m+m) *. t -. pw x (m+m+1) *. (a *. t)
theorem separated_six (k : Nat) (x a b r : R) (h : pw (r *. r) (size2 k) = neg one) :
    streamCycle k (x *. a) (x *. b) r = rankSixEval x a b (size2 (k+1)) := by
  have e := cycle_six k (x *. a) (x *. b) r h
  dsimp only at e
  rw [e, channel_gap, channel_top, channel_next, channel_next]
  rfl


def first29 (y z x : R) (d : Nat) :=
  slot y x d [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] *.
  slot z x d [2,4,6,8,10,12,14,16,18,20,22,24,26,28]
def first30 (y z x : R) (d : Nat) :=
  slot y x d [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] *. slot z x d even31

theorem slot_end (y x : R) (d j : Nat) (is : List Nat) :
    slot y x d (is ++ [j]) = slot y x d is *. kernel y d (dickson x j) := by
  induction is with
  | nil =>
    change _ *. one = one *. _
    rw [mul_one, one_mul]
  | cons i is ih =>
    change kernel y d (dickson x i) *. slot y x d (is ++ [j]) = _
    rw [ih, slot_cons, mul_assoc]

theorem peel_31 (y z x : R) (d : Nat) :
    alt31 y z x d = first30 y z x d *. kernel y d (dickson x 31) := by
  have h := slot_end y x d 31 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29]
  change slot y x d odd31 = _ at h
  rw [alt31, h, mul_swap, first30]

theorem peel_30 (y z x : R) (d : Nat) :
    first30 y z x d = first29 y z x d *. kernel z d (dickson x 30) := by
  have h := slot_end z x d 30 [2,4,6,8,10,12,14,16,18,20,22,24,26,28]
  change slot z x d even31 = _ at h
  rw [first30, h, ← mul_assoc, first29]

theorem peel_two (y z x : R) (d : Nat) :
    alt31 y z x d = first29 y z x d *.
      pw ((one +. dickson x 30 *. z) *. (one +. dickson x 31 *. y)) d := by
  rw [peel_31, peel_30, mul_assoc, power_product]
  rfl
theorem tail29_sign (u v y z s : R) (d : Nat) (h : u *. v = one)
    (a : pw u 29 = s) (b : pw v 29 = s) :
    let x := u +. v
    alt31 y z x d = first29 y z x d *.
      pw ((one +. s *. x *. z) *. (one +. s *. (x *. x -. ofNat 2) *. y)) d := by
  dsimp only
  have ha : dickson (u +. v) 30 = s *. (u +. v) := by
    rw [dickson_lift _ _ h, trace_signed_shift _ _ _ 1 29 a b, trace_one]
  have hb : dickson (u +. v) 31 = s *. ((u +. v) *. (u +. v) -. ofNat 2) := by
    rw [dickson_lift _ _ h, trace_signed_shift _ _ _ 2 29 a b,
        ← dickson_lift _ _ h, dickson_second]
  rw [peel_two, ha, hb]
theorem tail60_sign (u v y z : R) (d : Nat) (h : u *. v = one)
    (a : pw u 30 = neg one) (b : pw v 30 = neg one) :
    alt31 y z (u +. v) d = first30 y z (u +. v) d *. pw (one -. (u +. v) *. y) d := by
  have ha : dickson (u +. v) 31 = neg (u +. v) := by
    rw [dickson_lift _ _ h, trace_signed_shift _ _ _ 1 30 a b, trace_one, neg_mul, one_mul]
  rw [peel_31, ha, kernel, neg_mul]
  rfl

def word1 : List Nat := [1,5,9,13,17,21,25,29]
def word2 : List Nat := [2,6,10,14,18,22,26,30]
def word3 : List Nat := [3,7,11,15,19,23,27,31]
def word4 : List Nat := [4,8,12,16,20,24,28]
def four31 (y z s t x : R) (d : Nat) :=
  slot y x d word1 *. slot z x d word2 *. slot s x d word3 *. slot t x d word4

def collisionWord (n b : Nat) (is : List Nat) :=
  validList n 1 is = true ∧ validList n b is = true ∧ sortFold n 1 is = sortFold n b is
theorem invariant_slot (n b : Nat) (is : List Nat) (e : collisionWord n b is)
    (u v y : R) (d : Nat) (h : u *. v = one) (p : pw u n = one) :
    slot y (u +. v) d is = slot y (tr u v b) d is := by
  rw [← trace_one u v]
  exact slot_collision n 1 b is e.1 e.2.1 e.2.2 u v y d h p
theorem four_slot_collision (n b : Nat)
    (c1 : collisionWord n b word1) (c2 : collisionWord n b word2)
    (c3 : collisionWord n b word3) (c4 : collisionWord n b word4)
    (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u n = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v b) d := by
  rw [four31, four31, invariant_slot _ _ _ c1 _ _ _ _ h p, invariant_slot _ _ _ c2 _ _ _ _ h p,
    invariant_slot _ _ _ c3 _ _ _ _ h p, invariant_slot _ _ _ c4 _ _ _ _ h p]
theorem merge_equal {a b c d : R} (h : a = b) (g : c = d) : a *. c = b *. d := by rw [h, g]


theorem four31_n8_a3 (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u 8 = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v 3) d :=
  four_slot_collision 8 3 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ u v y z s t d h p

theorem four31_n16_a3 (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u 16 = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v 3) d :=
  four_slot_collision 16 3 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ u v y z s t d h p

theorem four31_n16_a5 (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u 16 = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v 5) d :=
  four_slot_collision 16 5 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ u v y z s t d h p

theorem four31_n16_a7 (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u 16 = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v 7) d :=
  four_slot_collision 16 7 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ u v y z s t d h p

theorem four31_n32_a3 (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v 3) d :=
  four_slot_collision 32 3 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ u v y z s t d h p

theorem four31_n32_a5 (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v 5) d :=
  four_slot_collision 32 5 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ u v y z s t d h p

theorem four31_n32_a7 (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v 7) d :=
  four_slot_collision 32 7 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ u v y z s t d h p

theorem four31_n32_a9 (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v 9) d :=
  four_slot_collision 32 9 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ u v y z s t d h p

theorem four31_n32_a11 (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v 11) d :=
  four_slot_collision 32 11 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ u v y z s t d h p

theorem four31_n32_a13 (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v 13) d :=
  four_slot_collision 32 13 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ u v y z s t d h p

theorem four31_n32_a15 (u v y z s t : R) (d : Nat) (h : u *. v = one) (p : pw u 32 = one) :
    four31 y z s t (u +. v) d = four31 y z s t (tr u v 15) d :=
  four_slot_collision 32 15 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ u v y z s t d h p

theorem prefix_n29_a2 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 2) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 2 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 2 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a3 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 3) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 3 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 3 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a4 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 4) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 4 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 4 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a5 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 5) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 5 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 5 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a6 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 6) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 6 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 6 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a7 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 7) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 7 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 7 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a8 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 8) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 8 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 8 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a9 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 9) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 9 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 9 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a10 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 10) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 10 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 10 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a11 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 11) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 11 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 11 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a12 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 12) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 12 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 12 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a13 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 13) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 13 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 13 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n29_a14 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 29 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 14) d := by
  unfold first29
  exact merge_equal (invariant_slot 29 14 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 29 14 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a3 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 3) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 3 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 3 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a5 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 5) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 5 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 5 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a7 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 7) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 7 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 7 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a9 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 9) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 9 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 9 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a11 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 11) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 11 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 11 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a13 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 13) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 13 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 13 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a15 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 15) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 15 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 15 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a17 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 17) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 17 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 17 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a19 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 19) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 19 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 19 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a21 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 21) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 21 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 21 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a23 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 23) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 23 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 23 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a25 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 25) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 25 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 25 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n58_a27 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 58 = one) :
    first29 y z (u +. v) d = first29 y z (tr u v 27) d := by
  unfold first29
  exact merge_equal (invariant_slot 58 27 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 58 27 [2,4,6,8,10,12,14,16,18,20,22,24,26,28] ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n60_a7 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 60 = one) :
    first30 y z (u +. v) d = first30 y z (tr u v 7) d := by
  unfold first30
  exact merge_equal (invariant_slot 60 7 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 60 7 even31 ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n60_a11 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 60 = one) :
    first30 y z (u +. v) d = first30 y z (tr u v 11) d := by
  unfold first30
  exact merge_equal (invariant_slot 60 11 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 60 11 even31 ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n60_a13 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 60 = one) :
    first30 y z (u +. v) d = first30 y z (tr u v 13) d := by
  unfold first30
  exact merge_equal (invariant_slot 60 13 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 60 13 even31 ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n60_a17 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 60 = one) :
    first30 y z (u +. v) d = first30 y z (tr u v 17) d := by
  unfold first30
  exact merge_equal (invariant_slot 60 17 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 60 17 even31 ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n60_a19 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 60 = one) :
    first30 y z (u +. v) d = first30 y z (tr u v 19) d := by
  unfold first30
  exact merge_equal (invariant_slot 60 19 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 60 19 even31 ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n60_a23 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 60 = one) :
    first30 y z (u +. v) d = first30 y z (tr u v 23) d := by
  unfold first30
  exact merge_equal (invariant_slot 60 23 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 60 23 even31 ⟨rfl,rfl,rfl⟩ u v z d h p)

theorem prefix_n60_a29 (u v y z : R) (d : Nat) (h : u *. v = one) (p : pw u 60 = one) :
    first30 y z (u +. v) d = first30 y z (tr u v 29) d := by
  unfold first30
  exact merge_equal (invariant_slot 60 29 [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29] ⟨rfl,rfl,rfl⟩ u v y d h p)
    (invariant_slot 60 29 even31 ⟨rfl,rfl,rfl⟩ u v z d h p)


end Wave2A
end AppliedZKOpenAlgebraChallenge
