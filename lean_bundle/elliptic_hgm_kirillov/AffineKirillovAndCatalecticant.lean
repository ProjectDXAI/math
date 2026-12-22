/-
  One-Dimensional Affine Kirillov Reduction of Bivariate Elliptic Chord-Product
  Kernels on General E_D: Y^2 = X^3 + D, Sylvester Catalecticant Powering-Rank
  Vanishing, and Prime-Order Progression-Product Tree/DAG Obstructions
  =============================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4 module over
  arbitrary commutative unital rings (`CRing R`) and constructive `Nat`.
-/

namespace AffineKirillovCatalecticant

set_option maxHeartbeats 400000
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

theorem nat_add_le_add_left : ∀ {a b : Nat} (c : Nat), a ≤ b → c + a ≤ c + b
  | _, _, 0, h => by rw [Nat.zero_add, Nat.zero_add]; exact h
  | _, _, k + 1, h => by
    rw [Nat.succ_add, Nat.succ_add]
    exact Nat.succ_le_succ (nat_add_le_add_left k h)

theorem nat_add_lt_add_left : ∀ {a b : Nat} (c : Nat), a < b → c + a < c + b
  | _, _, 0, h => by rw [Nat.zero_add, Nat.zero_add]; exact h
  | _, _, k + 1, h => by
    rw [Nat.succ_add, Nat.succ_add]
    exact Nat.succ_le_succ (nat_add_lt_add_left k h)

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

theorem nat_mul_lt_mul_of_pos_left : ∀ {L a b : Nat}, 0 < L → a < b → L * a < L * b
  | 0, _, _, hL, _ => nomatch hL
  | 1, a, b, _, hab => by rw [Nat.one_mul, Nat.one_mul]; exact hab
  | k + 2, a, b, _, hab => by
    rw [Nat.succ_mul (k + 1) a, Nat.succ_mul (k + 1) b]
    have ih : (k + 1) * a < (k + 1) * b := nat_mul_lt_mul_of_pos_left (Nat.succ_le_succ (Nat.zero_le k)) hab
    have h1 : (k + 1) * a + a < (k + 1) * a + b := nat_add_lt_add_left ((k + 1) * a) hab
    have h2 : (k + 1) * a + b ≤ (k + 1) * b + b := by
      rw [Nat.add_comm ((k + 1) * a) b, Nat.add_comm ((k + 1) * b) b]
      exact nat_add_le_add_left b (Nat.le_of_lt ih)
    exact Nat.lt_of_lt_of_le h1 h2

theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_le_of_dvd {a b : Nat} (hb : 0 < b) (h : a ∣ b) : a ≤ b := by
  cases h with
  | intro k hk =>
    cases k with
    | zero =>
      rw [Nat.mul_zero] at hk
      rw [hk] at hb
      exact nomatch hb
    | succ k' =>
      rw [hk, Nat.mul_succ]
      exact Nat.le_add_left a (a * k')

theorem nat_eq_one_of_dvd_one {r : Nat} (h : r ∣ 1) : r = 1 := by
  cases h with
  | intro k hk =>
    cases r with
    | zero =>
      rw [Nat.zero_mul] at hk
      exact nomatch hk
    | succ r' =>
      cases r' with
      | zero => rfl
      | succ r'' =>
        cases k with
        | zero =>
          rw [Nat.mul_zero] at hk
          exact nomatch hk
        | succ k' =>
          rw [Nat.mul_succ, Nat.add_succ] at hk
          have h0 : 0 = (r'' + 2) * k' + (r'' + 1) := Nat.succ.inj hk
          rw [Nat.add_succ] at h0
          exact nomatch h0

/-! ### 2. Commutative Unital Ring Interface and Reflective Polynomial Engine -/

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
  | eZero : RExpr
  | eOne : RExpr
  | cNat : Nat → RExpr
  | add : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr
  | sub : RExpr → RExpr → RExpr
  | mul : RExpr → RExpr → RExpr

def RExpr.eval (env : Nat → R) : RExpr → R
  | RExpr.var i => env i
  | RExpr.eZero => CRing.zero
  | RExpr.eOne => CRing.one
  | RExpr.cNat n => ofNat n
  | RExpr.add a b => CRing.add (a.eval env) (b.eval env)
  | RExpr.neg a => CRing.neg (a.eval env)
  | RExpr.sub a b => CRing.sub (a.eval env) (b.eval env)
  | RExpr.mul a b => CRing.mul (a.eval env) (b.eval env)

def toPoly : RExpr → Poly
  | RExpr.var i => [([i], ⟨1, 0⟩)]
  | RExpr.eZero => []
  | RExpr.eOne => [([], ⟨1, 0⟩)]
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

theorem ring_eq_of_norm (env : Nat → R) (lhs rhs : RExpr) (h : toPoly lhs = toPoly rhs) :
    lhs.eval env = rhs.eval env := by
  rw [← polyEval_toPoly env lhs, ← polyEval_toPoly env rhs, h]

def v0 : RExpr := RExpr.var 0
def v1 : RExpr := RExpr.var 1
def v2 : RExpr := RExpr.var 2
def v3 : RExpr := RExpr.var 3
def v4 : RExpr := RExpr.var 4
def v5 : RExpr := RExpr.var 5
def c0 : RExpr := RExpr.eZero
def c1 : RExpr := RExpr.eOne
def c (n : Nat) : RExpr := RExpr.cNat n
def eAdd (a b : RExpr) : RExpr := RExpr.add a b
def eSub (a b : RExpr) : RExpr := RExpr.sub a b
def eNeg (a : RExpr) : RExpr := RExpr.neg a
def eMul (a b : RExpr) : RExpr := RExpr.mul a b
def eSq (a : RExpr) : RExpr := RExpr.mul a a
def eCube (a : RExpr) : RExpr := RExpr.mul (RExpr.mul a a) a

def env6 (a0 a1 a2 a3 a4 a5 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => zero

/-! ### 3. General-D One-Dimensional Affine Kirillov Reduction on E_D: Y^2 = X^3 + D -/

/-- Universal ideal identity collapsing the bivariate elliptic chord-product kernel on ANY
    `E_D: Y^2 = X^3 + D` into a 1D prime-field affine Legendre kernel over any `CRing R`:
    `(x1^2*x2 - 2*D)^2 - 4*D*y1^2 = x1^2*(x1^2*x2^2 - 4*D*(x1 + x2)) - 4*D*(y1^2 - x1^3 - D)`. -/
theorem general_D_affine_chord_product_ideal (D x1 y1 x2 : R) :
    sub (sub (sq (sub (mul (sq x1) x2) (mul (ofNat 2) D))) (mul (mul (ofNat 4) D) (sq y1)))
        (mul (sq x1) (sub (mul (sq x1) (sq x2)) (mul (mul (ofNat 4) D) (add x1 x2)))) =
      mul (neg (mul (ofNat 4) D)) (sub (sub (sq y1) (cube x1)) D) := by
  let lhs := eSub (eSub (eSq (eSub (eMul (eSq v1) v3) (eMul (c 2) v0)))
                        (eMul (eMul (c 4) v0) (eSq v2)))
                  (eMul (eSq v1) (eSub (eMul (eSq v1) (eSq v3)) (eMul (eMul (c 4) v0) (eAdd v1 v3))))
  let rhs := eMul (eNeg (eMul (c 4) v0)) (eSub (eSub (eSq v2) (eCube v1)) v0)
  exact ring_eq_of_norm (env6 D x1 y1 x2 zero zero) lhs rhs rfl

theorem general_D_affine_chord_product_on_curve (D x1 y1 x2 : R) (hE : sq y1 = add (cube x1) D) :
    sub (sq (sub (mul (sq x1) x2) (mul (ofNat 2) D))) (mul (mul (ofNat 4) D) (sq y1)) =
      mul (sq x1) (sub (mul (sq x1) (sq x2)) (mul (mul (ofNat 4) D) (add x1 x2))) := by
  have hid := general_D_affine_chord_product_ideal D x1 y1 x2
  have hz : sub (sub (sq y1) (cube x1)) D = zero := by
    rw [hE]
    exact ring_eq_of_norm (env6 D x1 zero zero zero zero)
      (eSub (eSub (eAdd (eCube v1) v0) (eCube v1)) v0) c0 rfl
  rw [hz, mul_zero] at hid
  have hmove : ∀ a b : R, sub a b = zero → a = b := by
    intro a b hab
    have h1 : add b (sub a b) = add b zero := congrArg (add b) hab
    unfold sub at h1
    rw [add_zero, add_comm a (neg b), ← add_assoc, add_neg, zero_add] at h1
    exact h1
  exact hmove _ _ hid

/-- Universal cleared-denominator degree-4 affine dual curve in `Aff_1`:
    with `A = x1^2`, `B = -2*D`, `C = 2*y1`, `8*D*A^3*B + (B^2 - D*C^2)^2 = 16*D^2*(y1^2 - x1^3 - D)*(y1^2 + x1^3 - D)`. -/
theorem general_D_affine_dual_curve_ideal (D x1 y1 : R) :
    let A := sq x1
    let B := neg (mul (ofNat 2) D)
    let C := mul (ofNat 2) y1
    add (mul (mul (mul (ofNat 8) D) (cube A)) B) (sq (sub (sq B) (mul D (sq C)))) =
      mul (mul (mul (ofNat 16) (sq D)) (sub (sub (sq y1) (cube x1)) D))
          (sub (add (sq y1) (cube x1)) D) := by
  let AE := eSq v1
  let BE := eNeg (eMul (c 2) v0)
  let CE := eMul (c 2) v2
  let lhs := eAdd (eMul (eMul (eMul (c 8) v0) (eCube AE)) BE) (eSq (eSub (eSq BE) (eMul v0 (eSq CE))))
  let rhs := eMul (eMul (eMul (c 16) (eSq v0)) (eSub (eSub (eSq v2) (eCube v1)) v0))
                  (eSub (eAdd (eSq v2) (eCube v1)) v0)
  exact ring_eq_of_norm (env6 D x1 y1 zero zero zero) lhs rhs rfl

theorem general_D_affine_dual_curve_on_curve (D x1 y1 : R) (hE : sq y1 = add (cube x1) D) :
    let A := sq x1
    let B := neg (mul (ofNat 2) D)
    let C := mul (ofNat 2) y1
    add (mul (mul (mul (ofNat 8) D) (cube A)) B) (sq (sub (sq B) (mul D (sq C)))) = zero := by
  have hid := general_D_affine_dual_curve_ideal D x1 y1
  have hz : sub (sub (sq y1) (cube x1)) D = zero := by
    rw [hE]
    exact ring_eq_of_norm (env6 D x1 zero zero zero zero)
      (eSub (eSub (eAdd (eCube v1) v0) (eCube v1)) v0) c0 rfl
  dsimp only
  rw [hid, hz, mul_zero, zero_mul]

/-- Universal Brahmagupta-Fibonacci norm multiplicativity over `R[sqrt(D)]` for arbitrary `D`. -/
theorem general_D_brahmagupta_norm (D u1 v1_ r2 s2 : R) :
    mul (sub (sq u1) (mul D (sq v1_))) (sub (sq r2) (mul D (sq s2))) =
      sub (sq (add (mul u1 r2) (mul D (mul v1_ s2))))
          (mul D (sq (add (mul u1 s2) (mul v1_ r2)))) := by
  let lhs := eMul (eSub (eSq v1) (eMul v0 (eSq v2))) (eSub (eSq v3) (eMul v0 (eSq v4)))
  let rhs := eSub (eSq (eAdd (eMul v1 v3) (eMul v0 (eMul v2 v4))))
                  (eMul v0 (eSq (eAdd (eMul v1 v4) (eMul v2 v3))))
  exact ring_eq_of_norm (env6 D u1 v1_ r2 s2 zero) lhs rhs rfl

/-- Universal cleared-denominator 2-to-1 dual-map factorization:
    `x1^2 * (2*y2) - x2^2 * (2*y1) = 2*y1*(x1 - x2)*(x1 + x2) + 2*x1^2*(y2 - y1)`. -/
theorem general_D_dual_map_two_to_one_factor (x1 y1 x2 y2 : R) :
    sub (mul (sq x1) (mul (ofNat 2) y2)) (mul (sq x2) (mul (ofNat 2) y1)) =
      add (mul (mul (ofNat 2) y1) (mul (sub x1 x2) (add x1 x2)))
          (mul (mul (ofNat 2) (sq x1)) (sub y2 y1)) := by
  let lhs := eSub (eMul (eSq v0) (eMul (c 2) v3)) (eMul (eSq v2) (eMul (c 2) v1))
  let rhs := eAdd (eMul (eMul (c 2) v1) (eMul (eSub v0 v2) (eAdd v0 v2)))
                  (eMul (eMul (c 2) (eSq v0)) (eSub v3 v1))
  exact ring_eq_of_norm (env6 x1 y1 x2 y2 zero zero) lhs rhs rfl

/-! ### 4. Sylvester Catalecticant Powering-Rank Vanishing over Any Commutative Ring -/

/-- Exact 3x3 Hankel catalecticant determinant vanishes whenever the Hankel sequence obeys
    a degree-2 recurrence `h_{k+2} = s*h_{k+1} - p*h_k` (linear column dependence). -/
theorem hankel_det3_zero_of_rec2 (h0 h1 h2 h3 h4 s p : R)
    (hr2 : h2 = sub (mul s h1) (mul p h0))
    (hr3 : h3 = sub (mul s h2) (mul p h1))
    (hr4 : h4 = sub (mul s h3) (mul p h2)) :
    add (sub (mul h0 (sub (mul h2 h4) (sq h3)))
             (mul h1 (sub (mul h1 h4) (mul h2 h3))))
        (mul h2 (sub (mul h1 h3) (sq h2))) = zero := by
  rw [hr4, hr3]
  -- Eliminate h4, h3 via `hr4`, `hr3` first, then substitute `h2 = s*h1 - p*h0`!
  have hstep :
      add (sub (mul h0 (sub (mul h2 (sub (mul s (sub (mul s h2) (mul p h1))) (mul p h2)))
                            (sq (sub (mul s h2) (mul p h1)))))
               (mul h1 (sub (mul h1 (sub (mul s (sub (mul s h2) (mul p h1))) (mul p h2)))
                            (mul h2 (sub (mul s h2) (mul p h1))))))
          (mul h2 (sub (mul h1 (sub (mul s h2) (mul p h1))) (sq h2))) =
      mul (sub h2 (sub (mul s h1) (mul p h0)))
          (sub (mul h1 (sub (mul s h2) (mul p h1))) (sq h2)) := by
    let env := env6 h0 h1 h2 s p zero
    let h3E := eSub (eMul v3 v2) (eMul v4 v1)
    let h4E := eSub (eMul v3 h3E) (eMul v4 v2)
    let lhs := eAdd (eSub (eMul v0 (eSub (eMul v2 h4E) (eSq h3E)))
                          (eMul v1 (eSub (eMul v1 h4E) (eMul v2 h3E))))
                    (eMul v2 (eSub (eMul v1 h3E) (eSq v2)))
    let rhs := eMul (eSub v2 (eSub (eMul v3 v1) (eMul v4 v0)))
                    (eSub (eMul v1 h3E) (eSq v2))
    exact ring_eq_of_norm env lhs rhs rfl
  rw [hstep, hr2]
  have hz : sub (sub (mul s h1) (mul p h0)) (sub (mul s h1) (mul p h0)) = zero :=
    add_neg (sub (mul s h1) (mul p h0))
  rw [hz, zero_mul]

/-- Exact 3x3 Hankel catalecticant determinant vanishes identically for every depth-3 Waring
    rank-2 power sum `h_k = c1*r1^k + c2*r2^k` over any commutative unital ring `R`. -/
theorem sylvester_waring_rank2_catalecticant_zero (c1 c2 r1 r2 : R) :
    let h0 := add c1 c2
    let h1 := add (mul c1 r1) (mul c2 r2)
    let h2 := add (mul c1 (sq r1)) (mul c2 (sq r2))
    let h3 := add (mul c1 (cube r1)) (mul c2 (cube r2))
    let h4 := add (mul c1 (sq (sq r1))) (mul c2 (sq (sq r2)))
    add (sub (mul h0 (sub (mul h2 h4) (sq h3)))
             (mul h1 (sub (mul h1 h4) (mul h2 h3))))
        (mul h2 (sub (mul h1 h3) (sq h2))) = zero := by
  let s := add r1 r2
  let p := mul r1 r2
  have hrec : ∀ (a1 a2 : R),
      add (mul a1 (sq r1)) (mul a2 (sq r2)) =
      sub (mul s (add (mul a1 r1) (mul a2 r2))) (mul p (add a1 a2)) := by
    intro a1 a2
    exact ring_eq_of_norm (env6 a1 a2 r1 r2 zero zero)
      (eAdd (eMul v0 (eSq v2)) (eMul v1 (eSq v3)))
      (eSub (eMul (eAdd v2 v3) (eAdd (eMul v0 v2) (eMul v1 v3))) (eMul (eMul v2 v3) (eAdd v0 v1))) rfl
  have hr2 : add (mul c1 (sq r1)) (mul c2 (sq r2)) =
      sub (mul s (add (mul c1 r1) (mul c2 r2))) (mul p (add c1 c2)) := hrec c1 c2
  have hr3 : add (mul c1 (cube r1)) (mul c2 (cube r2)) =
      sub (mul s (add (mul c1 (sq r1)) (mul c2 (sq r2)))) (mul p (add (mul c1 r1) (mul c2 r2))) := by
    have h0 := hrec (mul c1 r1) (mul c2 r2)
    have ha : mul (mul c1 r1) (sq r1) = mul c1 (cube r1) :=
      ring_eq_of_norm (env6 c1 r1 zero zero zero zero) (eMul (eMul v0 v1) (eSq v1)) (eMul v0 (eCube v1)) rfl
    have hb : mul (mul c2 r2) (sq r2) = mul c2 (cube r2) :=
      ring_eq_of_norm (env6 c2 r2 zero zero zero zero) (eMul (eMul v0 v1) (eSq v1)) (eMul v0 (eCube v1)) rfl
    have hc : mul (mul c1 r1) r1 = mul c1 (sq r1) := mul_assoc c1 r1 r1
    have hd : mul (mul c2 r2) r2 = mul c2 (sq r2) := mul_assoc c2 r2 r2
    rw [ha, hb, hc, hd] at h0; exact h0
  have hr4 : add (mul c1 (sq (sq r1))) (mul c2 (sq (sq r2))) =
      sub (mul s (add (mul c1 (cube r1)) (mul c2 (cube r2)))) (mul p (add (mul c1 (sq r1)) (mul c2 (sq r2)))) := by
    have h0 := hrec (mul c1 (sq r1)) (mul c2 (sq r2))
    have ha : mul (mul c1 (sq r1)) (sq r1) = mul c1 (sq (sq r1)) := mul_assoc c1 (sq r1) (sq r1)
    have hb : mul (mul c2 (sq r2)) (sq r2) = mul c2 (sq (sq r2)) := mul_assoc c2 (sq r2) (sq r2)
    have hc : mul (mul c1 (sq r1)) r1 = mul c1 (cube r1) := mul_assoc c1 (sq r1) r1
    have hd : mul (mul c2 (sq r2)) r2 = mul c2 (cube r2) := mul_assoc c2 (sq r2) r2
    rw [ha, hb, hc, hd] at h0; exact h0
  exact hankel_det3_zero_of_rec2 _ _ _ _ _ s p hr2 hr3 hr4

end RingEngine

/-! ### 5. Exact Constructive Kirillov Cost Transition & Product-Doubling Rigidity (`Nat`) -/

/-- Sharp Kirillov 1D factorization cost transition: `L*p < L*L <-> p < L`, `p >= L -> L*p >= L*L`,
    and `p = L*L -> L*p = L*L*L` (literal empty axiom footprint `[]`). -/
theorem kirillov_cost_phase_transition (L p : Nat) (hL : 0 < L) :
    (L * p < L * L ↔ p < L) ∧
    (L ≤ p → L * L ≤ L * p) ∧
    (p = L * L → L * p = L * L * L) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro hlt
    cases Nat.lt_or_ge p L with
    | inl h => exact h
    | inr hge =>
      have hmul : L * L ≤ L * p := nat_mul_le_mul_left L hge
      exact absurd hlt (Nat.not_lt_of_ge hmul)
  · intro hlt
    exact nat_mul_lt_mul_of_pos_left hL hlt
  · intro hge
    exact nat_mul_le_mul_left L hge
  · intro hp
    rw [hp, nat_mul_assoc]

/-- Exact unmerged binary recursion tree node count `T(k) = 2^(k+1) - 1`. -/
def treeNodes : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * treeNodes k + 1

theorem product_doubling_tree_size : ∀ k : Nat, treeNodes k + 1 = 2 ^ (k + 1)
  | 0 => rfl
  | k + 1 => by
    unfold treeNodes
    have ih := product_doubling_tree_size k
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← ih, Nat.mul_add, Nat.mul_one]

/-- Prime-order DAG merge obstruction: if `N` is prime and `0 < q, d < N`, then `N` cannot divide `q * d`. -/
theorem prime_order_dag_merge_obstruction (N q d : Nat)
    (hPrime : ∀ a b, N ∣ a * b → N ∣ a ∨ N ∣ b)
    (hq0 : 0 < q) (hqN : q < N) (hd0 : 0 < d) (hdN : d < N) :
    ¬ (N ∣ q * d) := by
  intro hdiv
  cases hPrime q d hdiv with
  | inl hq => exact Nat.not_le_of_gt hqN (nat_le_of_dvd hq0 hq)
  | inr hd => exact Nat.not_le_of_gt hdN (nat_le_of_dvd hd0 hd)

/-- Exact Kummer `x`-coordinate double-cover disjointness: `[q+1..2q]` and `[0..q-1]` are disjoint. -/
theorem kummer_double_cover_branch_disjointness (q j1 j2 : Nat)
    (h1 : 1 ≤ j1) : q + j1 ≠ q - j2 := by
  intro heq
  have hle : q - j2 ≤ q := Nat.sub_le q j2
  have hlt : q < q + j1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self q) (nat_add_le_add_left q h1)
  rw [heq] at hlt
  exact Nat.not_lt_of_ge hle hlt

/-- Exact divisor-valuation non-power law: `ord(x) = 1` forces `r ∣ 1 → r = 1`. -/
theorem abscissa_valuation_non_power (r : Nat) (h : r ∣ 1) : r = 1 :=
  nat_eq_one_of_dvd_one h

/-- Concrete non-vacuity witness on `F_2` (`Bool`). -/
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

theorem nonvacuity_f2_dual_curve :
    let A := sq (false : Bool)
    let B := neg (mul (ofNat 2) true)
    let C := mul (ofNat 2) true
    add (mul (mul (mul (ofNat 8) true) (cube A)) B) (sq (sub (sq B) (mul true (sq C)))) = zero :=
  general_D_affine_dual_curve_on_curve (R := Bool) true false true rfl

end CRing

/-! ### 6. Zero-Axiom Kernel Audit -/
#print axioms CRing.general_D_affine_chord_product_ideal
#print axioms CRing.general_D_affine_chord_product_on_curve
#print axioms CRing.general_D_affine_dual_curve_ideal
#print axioms CRing.general_D_affine_dual_curve_on_curve
#print axioms CRing.general_D_brahmagupta_norm
#print axioms CRing.general_D_dual_map_two_to_one_factor
#print axioms CRing.hankel_det3_zero_of_rec2
#print axioms CRing.sylvester_waring_rank2_catalecticant_zero
#print axioms CRing.kirillov_cost_phase_transition
#print axioms CRing.product_doubling_tree_size
#print axioms CRing.prime_order_dag_merge_obstruction
#print axioms CRing.kummer_double_cover_branch_disjointness
#print axioms CRing.abscissa_valuation_non_power
#print axioms CRing.nonvacuity_f2_dual_curve

end AffineKirillovCatalecticant
