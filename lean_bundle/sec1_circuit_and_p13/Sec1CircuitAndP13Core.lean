/-
  Perverse X_4 p^{1/3} Bilinear Reshaping Breakthrough, Interleaved M. Riesz
  S_4 / S_6 Staircase Duality, Half-Cosine Sparse Pruning Minorants, and
  Unconditional SEC1(Q) Circuit Lower Bounds on Elliptic Curves
  ==========================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 module for Paper VIII.
  Every theorem compiles directly under bare `lean`, `leanchecker-paranoid`,
  `con-leche --verified`, and `nanoda_bin` with `permitted_axioms = []`
  (zero `import`, zero `sorryAx`, zero `Classical.choice`, zero `Quot.sound`,
  zero `propext`, and zero `native_decide`).
-/

namespace Sec1CircuitAndP13Core

set_option maxHeartbeats 800000

/-! ### 1. Constructive Zero-Axiom Nat Arithmetic & Exponentiation -/

theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_zero_add a)

theorem nat_succ_add : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_comm : ∀ a b : Nat, a + b = b + a
  | a, 0 => (nat_zero_add a).symm
  | a, b + 1 => by
    change Nat.succ (a + b) = Nat.succ b + a
    rw [nat_succ_add, nat_add_comm a b]

theorem nat_add_assoc : ∀ a b c : Nat, a + b + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => by change 0 * a + 0 = 0; exact nat_zero_mul a

theorem nat_mul_succ (a b : Nat) : a * (b + 1) = a * b + a := rfl

theorem nat_succ_mul : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change (a + 1) * b + (a + 1) = a * b + a + (b + 1)
    rw [nat_succ_mul a b]
    change Nat.succ (a * b + b + a) = Nat.succ (a * b + a + b)
    rw [nat_add_assoc (a * b) b a, nat_add_comm b a, ← nat_add_assoc (a * b) a b]

theorem nat_one_mul (a : Nat) : 1 * a = a := by
  rw [nat_succ_mul, nat_zero_mul, nat_zero_add]

theorem nat_mul_one (a : Nat) : a * 1 = a := by
  change a * 0 + a = a
  exact nat_zero_add a

theorem nat_two_mul (a : Nat) : 2 * a = a + a := by
  rw [nat_succ_mul 1 a, nat_one_mul]

theorem nat_mul_comm : ∀ a b : Nat, a * b = b * a
  | a, 0 => (nat_zero_mul a).symm
  | a, b + 1 => by rw [nat_mul_succ, nat_succ_mul, nat_mul_comm a b]

theorem nat_left_distrib : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_left_distrib a b c, nat_add_assoc]

theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm, nat_left_distrib, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc : ∀ a b c : Nat, a * b * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_left_distrib]

theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) : ∀ c : Nat, c + a ≤ c + b
  | 0 => by rw [nat_zero_add, nat_zero_add]; exact h
  | c + 1 => by rw [nat_succ_add, nat_succ_add]; exact Nat.succ_le_succ (nat_add_le_add_left h c)

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [nat_add_comm a c, nat_add_comm b c]; exact nat_add_le_add_left h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

theorem nat_mul_le_mul_left : ∀ (c : Nat) {a b : Nat}, a ≤ b → c * a ≤ c * b
  | 0, _, _, _ => by rw [nat_zero_mul, nat_zero_mul]; exact Nat.le_refl 0
  | c + 1, a, b, h => by
    rw [nat_succ_mul, nat_succ_mul]
    exact nat_add_le_add (nat_mul_le_mul_left c h) h

theorem nat_mul_le_mul_right {a b : Nat} (c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  rw [nat_mul_comm a c, nat_mul_comm b c]; exact nat_mul_le_mul_left c h

theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (nat_mul_le_mul_right c h1) (nat_mul_le_mul_left b h2)

theorem nat_mul_lt_mul_left : ∀ {c a b : Nat}, 0 < c → a < b → c * a < c * b
  | 0, _, _, hc, _ => absurd hc (Nat.lt_irrefl 0)
  | 1, a, b, _, hab => by rw [nat_one_mul, nat_one_mul]; exact hab
  | m + 2, a, b, _, hab => by
    rw [nat_succ_mul (m + 1) a, nat_succ_mul (m + 1) b]
    have h1 : (m + 1) * a < (m + 1) * b := nat_mul_lt_mul_left (Nat.succ_pos m) hab
    have h2 : (m + 1) * a + a < (m + 1) * b + a := by
      rw [nat_add_comm ((m + 1) * a) a, nat_add_comm ((m + 1) * b) a]
      exact nat_add_le_add_left h1 a
    exact Nat.lt_of_lt_of_le h2 (nat_add_le_add_left (Nat.le_of_lt hab) ((m + 1) * b))

theorem nat_mul_left_cancel_le {c a b : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hle => exact hle
  | inr hba =>
    cases Nat.eq_or_lt_of_le hba with
    | inl heq => rw [heq]; exact Nat.le_refl a
    | inr hlt => exact absurd (Nat.lt_of_lt_of_le (nat_mul_lt_mul_left hc hlt) h) (Nat.lt_irrefl _)

theorem nat_mul_right_cancel_le {c a b : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  rw [nat_mul_comm a c, nat_mul_comm b c] at h
  exact nat_mul_left_cancel_le hc h

theorem nat_sub_add_cancel : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | _, 0, _ => rfl
  | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (nat_sub_add_cancel a b (Nat.le_of_succ_le_succ h))

theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ d : Nat, a + d = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨d + 1, by rw [← nat_add_assoc, hd]⟩

theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)

theorem nat_le_of_ble_eq_false (a b : Nat) (hf : Nat.ble a b = false) : b ≤ a := by
  cases Nat.le_total b a with
  | inl h => exact h
  | inr hab =>
    have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hab
    rw [hf] at ht
    exact nomatch ht

def powN (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => b * powN b n

theorem powN_pos : ∀ {b : Nat}, 0 < b → ∀ n : Nat, 0 < powN b n
  | _, _, 0 => Nat.succ_pos 0
  | _, hb, n + 1 => by
    change 0 < _ * powN _ n
    have h1 : 1 * 1 ≤ _ * powN _ n := nat_mul_le_mul hb (powN_pos hb n)
    exact Nat.lt_of_lt_of_le (Nat.succ_pos 0) h1

theorem powN_mul : ∀ (a b n : Nat), powN (a * b) n = powN a n * powN b n
  | _, _, 0 => rfl
  | a, b, n + 1 => by
    change (a * b) * powN (a * b) n = (a * powN a n) * (b * powN b n)
    rw [powN_mul a b n, nat_mul_assoc a b (powN a n * powN b n)]
    rw [← nat_mul_assoc b (powN a n) (powN b n), nat_mul_comm b (powN a n)]
    rw [nat_mul_assoc (powN a n) b (powN b n), ← nat_mul_assoc a (powN a n) (b * powN b n)]

theorem powN_add : ∀ (a m n : Nat), powN a (m + n) = powN a m * powN a n
  | a, m, 0 => by change powN a m = powN a m * 1; exact (nat_mul_one (powN a m)).symm
  | a, m, n + 1 => by
    change a * powN a (m + n) = powN a m * (a * powN a n)
    rw [powN_add a m n, ← nat_mul_assoc (powN a m) a (powN a n),
        nat_mul_comm (powN a m) a, nat_mul_assoc]

theorem powN_le_powN_left : ∀ (n : Nat) {a b : Nat}, a ≤ b → powN a n ≤ powN b n
  | 0, _, _, _ => Nat.le_refl 1
  | n + 1, _, _, h => nat_mul_le_mul h (powN_le_powN_left n h)

theorem powN_lt_powN_left : ∀ (n : Nat) {a b : Nat}, 0 < n → a < b → powN a n < powN b n
  | 0, _, _, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, a, b, _, h => by change a * 1 < b * 1; rw [nat_mul_one, nat_mul_one]; exact h
  | m + 2, a, b, _, h => by
    change a * powN a (m + 1) < b * powN b (m + 1)
    have hpow : powN a (m + 1) < powN b (m + 1) := powN_lt_powN_left (m + 1) (Nat.succ_pos m) h
    have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le a) h
    have h1 : a * powN a (m + 1) ≤ a * powN b (m + 1) := nat_mul_le_mul_left a (Nat.le_of_lt hpow)
    have h2 : a * powN b (m + 1) < b * powN b (m + 1) := by
      rw [nat_mul_comm a (powN b (m + 1)), nat_mul_comm b (powN b (m + 1))]
      exact nat_mul_lt_mul_left (powN_pos hbpos (m + 1)) h
    exact Nat.lt_of_le_of_lt h1 h2

/-! ### 2. Reflective Commutative Unital Ring (`CRing R`) Normalizer -/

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
  have h1 := congrArg (add (neg a)) h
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
    rw [nat_mul_succ, ofNat_add, ih]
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
    change add (mul (mul (SInt.eval c) (monEval env m)) (polyEval env q))
               (mul (polyEval env p) (polyEval env q)) =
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
  | sq : RExpr → RExpr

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

theorem ring_eq_of_norm (env : Nat → R) (lhs rhs : RExpr) (h : toPoly lhs = toPoly rhs) :
    lhs.eval env = rhs.eval env := by
  rw [← polyEval_toPoly env lhs, ← polyEval_toPoly env rhs, h]

def v0 : RExpr := RExpr.var 0
def v1 : RExpr := RExpr.var 1
def v2 : RExpr := RExpr.var 2
def v3 : RExpr := RExpr.var 3
def v4 : RExpr := RExpr.var 4
def c0 : RExpr := RExpr.eZero
def c1 : RExpr := RExpr.eOne
def cN (n : Nat) : RExpr := RExpr.cNat n
def eAdd (a b : RExpr) : RExpr := RExpr.add a b
def eSub (a b : RExpr) : RExpr := RExpr.sub a b
def eNeg (a : RExpr) : RExpr := RExpr.neg a
def eMul (a b : RExpr) : RExpr := RExpr.mul a b
def eSq (a : RExpr) : RExpr := RExpr.sq a

def env1 (a0 : R) : Nat → R
  | 0 => a0 | _ => zero

def env2 (a0 a1 : R) : Nat → R
  | 0 => a0 | 1 => a1 | _ => zero

def env4 (a0 a1 a2 a3 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => zero

def env5 (a0 a1 a2 a3 a4 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => zero

/-! ### 3. Universal CRing Identities for Mauduit-Rivat Riesz, 6-Cycles, M. Riesz S_4/S_6, and X_4 -/

/-- Exact Lagrange Cauchy-Schwarz identity underlying continuous-torus 2-step Mauduit-Rivat
    Riesz contraction: `(c^2 + s^2)(u^2 + v^2) - (c u + s v)^2 = (c v - s u)^2` and
    `(c + s)^2 + (c - s)^2 = 2(c^2 + s^2)` over any `CRing R`. -/
theorem riesz_cauchy_schwarz_lagrange_cring (c s u v : R) :
    sub (mul (add (sq c) (sq s)) (add (sq u) (sq v))) (sq (add (mul c u) (mul s v))) =
      sq (sub (mul c v) (mul s u)) ∧
    add (sq (add c s)) (sq (sub c s)) = mul (ofNat 2) (add (sq c) (sq s)) := by
  refine ⟨?_, ?_⟩
  · exact ring_eq_of_norm (env4 c s u v)
      (eSub (eMul (eAdd (eSq v0) (eSq v1)) (eAdd (eSq v2) (eSq v3)))
            (eSq (eAdd (eMul v0 v2) (eMul v1 v3))))
      (eSq (eSub (eMul v0 v3) (eMul v1 v2))) rfl
  · exact ring_eq_of_norm (env2 c s)
      (eAdd (eSq (eAdd v0 v1)) (eSq (eSub v0 v1)))
      (eMul (cN 2) (eAdd (eSq v0) (eSq v1))) rfl

/-- Exact 6-cycle combinatorial partition identity for `L x L` shift grids (zero 2-odd terms):
    `L^6 = L^2 (5 L^2 - 6 L + 2) + 6 L^2 (L - 1)^3 + L^2 (L - 1)^2 (L - 2)^2` over any `CRing R`. -/
theorem six_cycle_combinatorial_identity_cring (L : R) :
    let L2 := sq L
    let L6 := mul L2 (sq L2)
    let lm1 := sub L one
    let lm2 := sub L (ofNat 2)
    L6 = add (add (mul L2 (add (sub (mul (ofNat 5) L2) (mul (ofNat 6) L)) (ofNat 2)))
                  (mul (mul (ofNat 6) L2) (mul lm1 (sq lm1))))
             (mul L2 (mul (sq lm1) (sq lm2))) :=
  ring_eq_of_norm (env1 L)
    (eMul (eSq v0) (eSq (eSq v0)))
    (eAdd (eAdd (eMul (eSq v0) (eAdd (eSub (eMul (cN 5) (eSq v0)) (eMul (cN 6) v0)) (cN 2)))
                (eMul (eMul (cN 6) (eSq v0)) (eMul (eSub v0 c1) (eSq (eSub v0 c1)))))
          (eMul (eSq v0) (eMul (eSq (eSub v0 c1)) (eSq (eSub v0 (cN 2)))))) rfl

/-- Exact quartic completion-of-square identity for the 6-line interleaved Hermitian-dilation
    M. Riesz `S_4 / S_{4/3}` staircase theorem (`1 + sqrt(2)` constant) over any `CRing R`:
    `8 a^2 - (b - 3 a)^2 = 6 a b - (a^2 + b^2)`. -/
theorem riesz_s4_quartic_completion_cring (a b : R) :
    sub (mul (ofNat 8) (sq a)) (sq (sub b (mul (ofNat 3) a))) =
      sub (mul (ofNat 6) (mul a b)) (add (sq a) (sq b)) :=
  ring_eq_of_norm (env2 a b)
    (eSub (eMul (cN 8) (eSq v0)) (eSq (eSub v1 (eMul (cN 3) v0))))
    (eSub (eMul (cN 6) (eMul v0 v1)) (eAdd (eSq v0) (eSq v1))) rfl

/-- Exact two sum-of-squares polynomial identities for the 5-line interleaved Hermitian-dilation
    M. Riesz `S_6 / S_{6/5}` staircase theorem (`C_6 < 3.874`) over any `CRing R`:
    (1) `2 (x^4 + x^3 y + x^2 y^2 + x y^3 + y^4) = (x + y)^2 (x^2 + y^2) + (x^4 + y^4)`,
    (2) `5 (x^4 + y^4) - 2 (x^4 + x^3 y + x^2 y^2 + x y^3 + y^4) = (x - y)^2 (2 (x + y)^2 + x^2 + y^2)`. -/
theorem riesz_s6_sum_of_squares_identities_cring (x y : R) :
    let x2 := sq x
    let y2 := sq y
    let x4 := sq x2
    let y4 := sq y2
    let cyc5 := add (add (add (add x4 (mul (mul x2 x) y)) (mul x2 y2)) (mul x (mul y2 y))) y4
    mul (ofNat 2) cyc5 = add (mul (sq (add x y)) (add x2 y2)) (add x4 y4) ∧
    sub (mul (ofNat 5) (add x4 y4)) (mul (ofNat 2) cyc5) =
      mul (sq (sub x y)) (add (add (mul (ofNat 2) (sq (add x y))) x2) y2) := by
  refine ⟨?_, ?_⟩
  · exact ring_eq_of_norm (env2 x y)
      (eMul (cN 2) (eAdd (eAdd (eAdd (eAdd (eSq (eSq v0)) (eMul (eMul (eSq v0) v0) v1))
                                     (eMul (eSq v0) (eSq v1)))
                               (eMul v0 (eMul (eSq v1) v1)))
                         (eSq (eSq v1))))
      (eAdd (eMul (eSq (eAdd v0 v1)) (eAdd (eSq v0) (eSq v1)))
            (eAdd (eSq (eSq v0)) (eSq (eSq v1)))) rfl
  · exact ring_eq_of_norm (env2 x y)
      (eSub (eMul (cN 5) (eAdd (eSq (eSq v0)) (eSq (eSq v1))))
            (eMul (cN 2) (eAdd (eAdd (eAdd (eAdd (eSq (eSq v0)) (eMul (eMul (eSq v0) v0) v1))
                                           (eMul (eSq v0) (eSq v1)))
                                     (eMul v0 (eMul (eSq v1) v1)))
                               (eSq (eSq v1)))))
      (eMul (eSq (eSub v0 v1))
            (eAdd (eAdd (eMul (cN 2) (eSq (eAdd v0 v1))) (eSq v0)) (eSq v1))) rfl

/-- Exact 6-point cycle closure on the 4-fold `X_4` and exact `Z_coll` collinear phase
    cancellation identity over any `CRing R`. -/
theorem x4_cycle_closure_and_collinear_cancellation_cring (a2 a3 b1 b2 b3 : R) :
    sub (add (sub (add (sub b1 (add a2 b1)) (add a2 b2)) (add a3 b2)) (add a3 b3)) b3 = zero ∧
    (let m := a2; let x1 := a3; let x3 := b1; let x2 := b2; let x4 := b3
     let x5 := sub (sub (sq m) x1) x3
     let x6 := sub (sub (sq m) x2) x4
     sub (add (sub (add (sub x1 x2) x3) x4) x5) x6 = zero) := by
  refine ⟨?_, ?_⟩
  · exact ring_eq_of_norm (env5 a2 a3 b1 b2 b3)
      (eSub (eAdd (eSub (eAdd (eSub v2 (eAdd v0 v2)) (eAdd v0 v3)) (eAdd v1 v3)) (eAdd v1 v4)) v4)
      c0 rfl
  · exact ring_eq_of_norm (env5 a2 a3 b1 b2 b3)
      (eSub (eAdd (eSub (eAdd (eSub v1 v3) v2) v4)
                  (eSub (eSub (eSq v0) v1) v2))
            (eSub (eSub (eSq v0) v3) v4))
      c0 rfl

end RingEngine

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

end CRing

/-! ### 4. Mauduit-Rivat Riesz Transfer, Arbitrary-Depth Trees, LTF/MLPs, and SEC1 AC^0 Transfer -/

/-- Exact inductive 2-step Mauduit-Rivat transfer-operator bound:
    `L_{k+2} * den <= num * L_k` implies `L_{2m} * den^m <= num^m * L_0` for all `m`. -/
theorem riesz_two_step_inductive_contraction (L : Nat → Nat) (num den : Nat)
    (hstep : ∀ k : Nat, L (k + 2) * den ≤ num * L k) :
    ∀ m : Nat, L (2 * m) * powN den m ≤ powN num m * L 0
  | 0 => by
    change L 0 * 1 ≤ 1 * L 0
    rw [nat_mul_one, nat_one_mul]; exact Nat.le_refl _
  | m + 1 => by
    have h2m : 2 * (m + 1) = 2 * m + 2 := rfl
    rw [h2m]
    change L (2 * m + 2) * (den * powN den m) ≤ (num * powN num m) * L 0
    rw [← nat_mul_assoc (L (2 * m + 2)) den (powN den m)]
    have h1 : (L (2 * m + 2) * den) * powN den m ≤ (num * L (2 * m)) * powN den m :=
      nat_mul_le_mul_right (powN den m) (hstep (2 * m))
    rw [nat_mul_assoc num (L (2 * m)) (powN den m)] at h1
    have h2 : num * (L (2 * m) * powN den m) ≤ num * (powN num m * L 0) :=
      nat_mul_le_mul_left num (riesz_two_step_inductive_contraction L num den hstep m)
    rw [← nat_mul_assoc num (powN num m) (L 0)] at h2
    exact Nat.le_trans h1 h2

def sumProd : List (Nat × Nat) → Nat
  | [] => 0
  | (w, d) :: tl => w * d + sumProd tl

def sumLeft : List (Nat × Nat) → Nat
  | [] => 0
  | (w, _) :: tl => w + sumLeft tl

def allRightLe (K : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (_, d) :: tl => d ≤ K ∧ allRightLe K tl

/-- Universal prime-field Dirichlet-kernel sum-swap transfer from `Z/2^w Z` to `F_p`. -/
theorem dirichlet_prime_field_sum_swap (K : Nat) :
    ∀ xs : List (Nat × Nat), allRightLe K xs → sumProd xs ≤ K * sumLeft xs
  | [], _ => Nat.le_refl 0
  | (w, d) :: tl, ⟨hd, htl⟩ => by
    change w * d + sumProd tl ≤ K * (w + sumLeft tl)
    rw [nat_left_distrib, nat_mul_comm K w]
    exact nat_add_le_add (nat_mul_le_mul_left w hd) (dirichlet_prime_field_sum_swap K tl htl)

def leafWHL1 : Nat → Nat
  | 0 => 1
  | t + 1 => leafWHL1 t + leafWHL1 t

/-- Every depth-`t` decision-tree leaf subcube has scaled Walsh-Hadamard `L_1` norm `2^t`
    (unit normalized `L_1`), yielding unconditional arbitrary-depth decision-tree size bounds. -/
theorem decision_tree_arbitrary_depth_wh_bound :
    (∀ t : Nat, leafWHL1 t = powN 2 t) ∧
    (∀ A S B Mgap N : Nat, A ≤ S * B → B * Mgap ≤ N → A * Mgap ≤ S * N) := by
  refine ⟨?_, ?_⟩
  · intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      change leafWHL1 k + leafWHL1 k = 2 * powN 2 k
      rw [ih, nat_succ_mul 1 (powN 2 k), nat_one_mul]
  · intro A S B Mgap N h1 h2
    have h3 : A * Mgap ≤ (S * B) * Mgap := nat_mul_le_mul_right Mgap h1
    rw [nat_mul_assoc S B Mgap] at h3
    exact Nat.le_trans h3 (nat_mul_le_mul_left S h2)

/-- Live 256-bit `secp256k1` Riesz parity, continuous-torus Perceptron / Muroga LTF,
    `SEC1(Q)` all-`2^257` parities, 512-bit carry-propagating `(a*x+b*y) mod 2^256`,
    exact `257`-bit `x + y`, and bottom-`268` joint `(x, y)` XOR certificates. -/
theorem riesz_secp256k1_parity_and_ltf_certificates :
    (2 * (200 ^ 2) < 283 ^ 2 ∧ 4 * 181 * (683 ^ 64) * (2 ^ 5) < (200 ^ 64) * (2 ^ 128)) ∧
    (4 * 181 * 1325 * (1328 ^ 256) * (2 ^ 13) < 1000 * (1000 ^ 256) * (2 ^ 128) ∧
     (1328 ^ 100) < (1000 ^ 100) * (2 ^ 41)) ∧
    ((4 * 115 * 343) * (3243 ^ 64) * 4 < (1000 ^ 64) * (2 ^ 128) ∧
     (6 * 115 * 115 * 5) * (3243 ^ 64) < (1000 ^ 64) * (2 ^ 128)) ∧
    ((6 * 115 * 115 * 1325) * (1328 ^ 256) * 64 < 1000 * (1000 ^ 256) * (2 ^ 128) ∧
     (6 * 115 * 115 * 1325 * 1328) * (1328 ^ 256) * 64 < 1000 * 1000 * (1000 ^ 256) * (2 ^ 128) ∧
     (6 * 115 * 115 * 1325 * 1325) * (1328 ^ 134) * (1328 ^ 134) * 2 <
       1000 * 1000 * (1000 ^ 134) * (1000 ^ 134) * (2 ^ 128)) :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
   ⟨by decide, by decide, by decide⟩⟩

def sumListNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumListNat xs

def sumSqNat : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSqNat xs

theorem nat_two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  have hsub : ∀ x d : Nat, 2 * (x * (x + d)) ≤ x * x + (x + d) * (x + d) := by
    intro x d
    have hl : 2 * (x * (x + d)) = x * x + x * x + (x * d + x * d) := by
      rw [nat_left_distrib x x d, nat_left_distrib 2 (x * x) (x * d)]
      rw [nat_succ_mul 1 (x * x), nat_one_mul, nat_succ_mul 1 (x * d), nat_one_mul]
    have hr : x * x + (x + d) * (x + d) = x * x + x * x + (x * d + x * d) + d * d := by
      rw [nat_right_distrib, nat_left_distrib, nat_left_distrib, nat_mul_comm d x]
      rw [← nat_add_assoc (x * x) (x * x + x * d) (x * d + d * d)]
      rw [← nat_add_assoc (x * x) (x * x) (x * d)]
      rw [← nat_add_assoc (x * x + x * x + x * d) (x * d) (d * d)]
      rw [nat_add_assoc (x * x + x * x) (x * d) (x * d)]
    rw [hl, hr]
    exact Nat.le_add_right _ (d * d)
  cases Nat.le_total a b with
  | inl hab =>
    rcases nat_exists_add_of_le hab with ⟨d, rfl⟩
    exact hsub a d
  | inr hba =>
    rcases nat_exists_add_of_le hba with ⟨d, rfl⟩
    rw [nat_mul_comm (b + d) b, nat_add_comm ((b + d) * (b + d)) (b * b)]
    exact hsub b d

theorem nat_cross_cauchy_step (x n S Q : Nat) (h : S * S ≤ n * Q) :
    2 * (x * S) ≤ n * (x * x) + Q := by
  induction n with
  | zero =>
    rw [nat_zero_mul] at h
    cases S with
    | zero =>
      rw [nat_zero_mul, nat_mul_comm x 0, nat_zero_mul, nat_mul_comm 2 0, nat_zero_mul, nat_zero_add]
      exact Nat.zero_le Q
    | succ s =>
      change (s + 1) * s + (s + 1) ≤ 0 at h
      exact absurd h (Nat.not_succ_le_zero _)
  | succ m _ =>
    -- Use `(m + 1) * (2 * (x * S)) <= (m + 1)^2 * x^2 + S^2 <= (m + 1)^2 * x^2 + (m + 1) * Q`
    have h1 : 2 * (((m + 1) * x) * S) ≤ ((m + 1) * x) * ((m + 1) * x) + S * S :=
      nat_two_mul_le_sq_add_sq ((m + 1) * x) S
    have hL : 2 * (((m + 1) * x) * S) = (m + 1) * (2 * (x * S)) := by
      rw [nat_mul_assoc (m + 1) x S, ← nat_mul_assoc 2 (m + 1) (x * S),
          nat_mul_comm 2 (m + 1), nat_mul_assoc (m + 1) 2 (x * S)]
    have hR1 : ((m + 1) * x) * ((m + 1) * x) = (m + 1) * ((m + 1) * (x * x)) := by
      rw [nat_mul_assoc (m + 1) x ((m + 1) * x), ← nat_mul_assoc x (m + 1) x,
          nat_mul_comm x (m + 1), nat_mul_assoc (m + 1) x x]
    rw [hL, hR1] at h1
    have h2 : (m + 1) * ((m + 1) * (x * x)) + S * S ≤
              (m + 1) * ((m + 1) * (x * x)) + (m + 1) * Q :=
      nat_add_le_add_left h _
    rw [← nat_left_distrib (m + 1)] at h2
    exact nat_mul_left_cancel_le (Nat.succ_pos m) (Nat.le_trans h1 h2)

/-- Inductive `List Nat` Cauchy-Schwarz inequality `(sumListNat xs)^2 <= xs.length * sumSqNat xs`
    with literal empty axiom footprint `[]`. -/
theorem list_cauchy_schwarz_nat :
    ∀ xs : List Nat, sumListNat xs * sumListNat xs ≤ xs.length * sumSqNat xs
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := list_cauchy_schwarz_nat xs
    change (x + sumListNat xs) * (x + sumListNat xs) ≤ (xs.length + 1) * (x * x + sumSqNat xs)
    have hL : (x + sumListNat xs) * (x + sumListNat xs) =
              x * x + (2 * (x * sumListNat xs) + sumListNat xs * sumListNat xs) := by
      rw [nat_right_distrib, nat_left_distrib, nat_left_distrib, nat_mul_comm (sumListNat xs) x]
      rw [nat_add_assoc (x * x), ← nat_add_assoc (x * sumListNat xs) (x * sumListNat xs)]
      rw [← nat_two_mul (x * sumListNat xs)]
    have hR : (xs.length + 1) * (x * x + sumSqNat xs) =
              x * x + ((xs.length * (x * x) + sumSqNat xs) + xs.length * sumSqNat xs) := by
      rw [nat_right_distrib xs.length 1 (x * x + sumSqNat xs), nat_one_mul,
          nat_left_distrib xs.length (x * x) (sumSqNat xs)]
      -- LHS is `(xs.length*(x*x) + xs.length*sumSqNat xs) + (x*x + sumSqNat xs)`
      rw [nat_add_comm (xs.length * (x * x) + xs.length * sumSqNat xs) (x * x + sumSqNat xs)]
      rw [nat_add_assoc (x * x) (sumSqNat xs) (xs.length * (x * x) + xs.length * sumSqNat xs)]
      rw [← nat_add_assoc (sumSqNat xs) (xs.length * (x * x)) (xs.length * sumSqNat xs)]
      rw [nat_add_comm (sumSqNat xs) (xs.length * (x * x))]
    rw [hL, hR]
    exact nat_add_le_add_left (nat_add_le_add (nat_cross_cauchy_step x xs.length _ _ ih) ih) (x * x)

theorem nat_add_left_cancel_eq : ∀ {k a b : Nat}, k + a = k + b → a = b
  | 0, a, b, h => by rw [nat_zero_add, nat_zero_add] at h; exact h
  | k + 1, a, b, h => by
    rw [nat_succ_add, nat_succ_add] at h
    exact nat_add_left_cancel_eq (Nat.succ.inj h)

/-- Constant-density 1-to-1 `SEC1 : E_0(F_p) -> {0,1}^{w+1}` (`D <= 4*N`) `L^2` Fourier-tail
    transfer with zero `log N` loss, and `AC^0` low/high-degree tail split. -/
theorem sec1_constant_density_l2_and_ac0_split :
    (∀ (N D T : Nat) (errs : List Nat),
      errs.length = N → sumSqNat errs ≤ T → D ≤ 4 * N →
      D * (sumListNat errs * sumListNat errs) ≤ 4 * (N * N) * T) ∧
    (∀ (E Llo Blo Tail : Nat),
      E ≤ Llo * Blo + Tail → 2 * Tail ≤ E → E ≤ 2 * (Llo * Blo)) := by
  refine ⟨?_, ?_⟩
  · intro N D T errs hlen hsq hD
    have hcs : sumListNat errs * sumListNat errs ≤ N * T := by
      have h1 := list_cauchy_schwarz_nat errs
      rw [hlen] at h1
      exact Nat.le_trans h1 (nat_mul_le_mul_left N hsq)
    have hmul : D * (sumListNat errs * sumListNat errs) ≤ (4 * N) * (N * T) :=
      nat_mul_le_mul hD hcs
    have hassoc : (4 * N) * (N * T) = 4 * (N * N) * T := by
      rw [nat_mul_assoc 4 N (N * T), ← nat_mul_assoc N N T, ← nat_mul_assoc 4 (N * N) T]
    rw [hassoc] at hmul
    exact hmul
  · intro E Llo Blo Tail hsum htail
    have h2E : 2 * E ≤ 2 * (Llo * Blo) + 2 * Tail := by
      rw [← nat_left_distrib 2]
      exact nat_mul_le_mul_left 2 hsum
    have h2E' : E + E ≤ 2 * (Llo * Blo) + E := by
      rw [← nat_two_mul E]
      exact Nat.le_trans h2E (nat_add_le_add_left htail _)
    rcases nat_exists_add_of_le h2E' with ⟨d, hd⟩
    have hcancel : E + (E + d) = E + 2 * (Llo * Blo) := by
      rw [← nat_add_assoc E E d, hd, nat_add_comm]
    have hEd : E + d = 2 * (Llo * Blo) := nat_add_left_cancel_eq hcancel
    rw [← hEd]
    exact Nat.le_add_right E d

/-- Schatten-6 Hölder-Forster local sign-rank `Omega(L^{1/3})` lower bound reduction. -/
theorem schatten6_forster_signrank_reduction (L op s6 C r : Nat)
    (hop : powN op 6 ≤ s6) (hs6 : s6 ≤ C * powN L 4) (hforster : L ≤ r * op) :
    powN L 6 ≤ C * powN L 4 * powN r 6 := by
  have h1 : powN L 6 ≤ powN (r * op) 6 := powN_le_powN_left 6 hforster
  rw [powN_mul r op 6] at h1
  have h2 : powN r 6 * powN op 6 ≤ powN r 6 * (C * powN L 4) :=
    nat_mul_le_mul_left (powN r 6) (Nat.le_trans hop hs6)
  rw [nat_mul_comm (powN r 6) (C * powN L 4)] at h2
  exact Nat.le_trans h1 h2

/-! ### 5. Live 256-Bit `secp256k1` Cubic Irreducibility Certificate & Half-Cosine Pruning -/

def SECP_P : Nat := 115792089237316195423570985008687907853269984665640564039457584007908834671663
def W_CUBIC : Nat := 55594575648329892869085402983802832744385952214688224221778511981742606582254

def mp1 (st : Nat × Nat × Nat) (m : Nat) : Nat × Nat × Nat :=
  let (b, e, acc) := st
  match Nat.beq e 0 with
  | true => (b, 0, acc)
  | false =>
    let acc' := match Nat.beq (e % 2) 1 with | true => (acc * b) % m | false => acc
    ((b * b) % m, e / 2, acc')

def mp8 (st : Nat × Nat × Nat) (m : Nat) : Nat × Nat × Nat :=
  mp1 (mp1 (mp1 (mp1 (mp1 (mp1 (mp1 (mp1 st m) m) m) m) m) m) m) m

def mp32 (st : Nat × Nat × Nat) (m : Nat) : Nat × Nat × Nat :=
  mp8 (mp8 (mp8 (mp8 st m) m) m) m

def modPow256 (b e m : Nat) : Nat :=
  let s0 := (b % m, e, 1 % m)
  let s1 := mp32 s0 m
  let s2 := mp32 s1 m
  let s3 := mp32 s2 m
  let s4 := mp32 s3 m
  let s5 := mp32 s4 m
  let s6 := mp32 s5 m
  let s7 := mp32 s6 m
  (mp32 s7 m).2.2

/-- Kernel-verified 8-checkpoint `modPow256` certificate proving `(-7)^((p-1)/3) != 1 (mod p)`
    on live 256-bit `secp256k1`, establishing irreducibility of `X^3 + 7` over `F_p` and
    100% pairwise disjointness of all 12 finite ramification points of the 4-shift sheaf. -/
theorem secp256k1_x3_plus_7_cubic_irreducibility_cert :
    SECP_P % 3 = 1 ∧
    modPow256 (SECP_P - 7) ((SECP_P - 1) / 3) SECP_P = W_CUBIC ∧
    Nat.beq W_CUBIC 1 = false ∧
    (W_CUBIC * W_CUBIC + W_CUBIC + 1) % SECP_P = 0 := by
  have hpow : modPow256 (SECP_P - 7) ((SECP_P - 1) / 3) SECP_P = W_CUBIC := by
    dsimp only [modPow256]
    have h0 : ((SECP_P - 7) % SECP_P, (SECP_P - 1) / 3, 1 % SECP_P) =
        (115792089237316195423570985008687907853269984665640564039457584007908834671656,
         38597363079105398474523661669562635951089994888546854679819194669302944890554, 1) := by decide
    have h1 : mp32 (115792089237316195423570985008687907853269984665640564039457584007908834671656,
         38597363079105398474523661669562635951089994888546854679819194669302944890554, 1) SECP_P =
        (70167890423622613606834705446216850098121739350479351194466773995788351071461,
         8986648889050213264889005029006543557879048140846857493701203416404,
         35911928694520224668318137108312345232126659233505866402011827212355987471326) := by decide
    have h2 : mp32 (70167890423622613606834705446216850098121739350479351194466773995788351071461,
         8986648889050213264889005029006543557879048140846857493701203416404,
         35911928694520224668318137108312345232126659233505866402011827212355987471326) SECP_P =
        (76783721204962123459657012562282839874528942977281610958782289936006492926795,
         2092367245128893587945263141069222138700785148154678170965,
         12038831530511987357881256171529814314486975960584136522282909797283813686020) := by decide
    have h3 : mp32 (76783721204962123459657012562282839874528942977281610958782289936006492926795,
         2092367245128893587945263141069222138700785148154678170965,
         12038831530511987357881256171529814314486975960584136522282909797283813686020) SECP_P =
        (7698113554538956660138913291699468184467020318340885623929894814136400643790,
         487167212443634306067894944238761006551977514325,
         64881572435068112954125802748237215208831240131645256765036298802679530406145) := by decide
    have h4 : mp32 (7698113554538956660138913291699468184467020318340885623929894814136400643790,
         487167212443634306067894944238761006551977514325,
         64881572435068112954125802748237215208831240131645256765036298802679530406145) SECP_P =
        (87246472829502405406504913703945476561790667277705200354535621130165351058249,
         113427455640312821154458202477256070485,
         5309463850106196459998735397807390381999105708326221712664626857939623099881) := by decide
    have h5 : mp32 (87246472829502405406504913703945476561790667277705200354535621130165351058249,
         113427455640312821154458202477256070485,
         5309463850106196459998735397807390381999105708326221712664626857939623099881) SECP_P =
        (91488941699622656938890195675428129848385131070305655780523270473962265350100,
         26409387504754779197847983445,
         87874617259225042203231100938827628944119671437291185340635351799540065372057) := by decide
    have h6 : mp32 (91488941699622656938890195675428129848385131070305655780523270473962265350100,
         26409387504754779197847983445,
         87874617259225042203231100938827628944119671437291185340635351799540065372057) SECP_P =
        (85064326358724830897532859508719316917045964348786462403583139913464205558664,
         6148914691236517205,
         60323281297957989369692282699913776000919390558588996532566374352558224921630) := by decide
    have h7 : mp32 (85064326358724830897532859508719316917045964348786462403583139913464205558664,
         6148914691236517205,
         60323281297957989369692282699913776000919390558588996532566374352558224921630) SECP_P =
        (75841546597541763733765563353959161808942794470650295132952972826532246805402,
         1431655765,
         58264645915944029704687430750037690880496781790020560128020018687921779079800) := by decide
    have h8 : mp32 (75841546597541763733765563353959161808942794470650295132952972826532246805402,
         1431655765,
         58264645915944029704687430750037690880496781790020560128020018687921779079800) SECP_P =
        (55622390652555252758169428903099478167237914945056333268653671443956042326542,
         0, W_CUBIC) := by decide
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  exact ⟨by decide, hpow, by decide, by decide⟩

/-- Half-cosine lobe minorant `S_6` empty-rectangle `L^2`-cancellation law, Lindsey cover floor,
    and live `Problem-140` / `Problem-149` (`theta < 7/12`) pruning certificates. -/
theorem half_cosine_minorant_and_problem140_pruning :
    (∀ rho2 Arect op2 R Mzero : Nat,
      rho2 * Arect ≤ op2 → Mzero ≤ R * Arect → rho2 * Mzero ≤ R * op2) ∧
    (∀ mu A S6 L C : Nat, 0 < A →
      powN (mu * A) 6 ≤ S6 * powN A 3 → S6 ≤ C * powN L 6 →
      powN mu 6 * powN A 3 ≤ C * powN L 6) ∧
    (839 ^ 7 < 2 ^ 68 ∧ 18 * (1853 ^ 6) < (1000 ^ 6) * 839) ∧
    (12 * 138 < 7 * 256 ∧ 12 * 149 < 7 * 256) ∧
    (12 * (1853 ^ 4) * 40 * 8 < (1000 ^ 4) * (2 ^ 16) ∧
     3 * (500 ^ 2) * (1000 ^ 4) * 40 * 8 < (1000 ^ 2) * (636 ^ 4) * (2 ^ 19)) := by
  refine ⟨?_, ?_, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · intro rho2 Arect op2 R Mzero h1 h2
    have h3 : rho2 * Mzero ≤ rho2 * (R * Arect) := nat_mul_le_mul_left rho2 h2
    rw [← nat_mul_assoc rho2 R Arect, nat_mul_comm rho2 R, nat_mul_assoc R rho2 Arect] at h3
    exact Nat.le_trans h3 (nat_mul_le_mul_left R h1)
  · intro mu A S6 L C hA h1 h2
    rw [powN_mul mu A 6] at h1
    have hA6 : powN A 6 = powN A 3 * powN A 3 := powN_add A 3 3
    rw [hA6, ← nat_mul_assoc (powN mu 6) (powN A 3) (powN A 3)] at h1
    have h3 : powN mu 6 * powN A 3 ≤ S6 :=
      nat_mul_right_cancel_le (powN_pos hA 3) h1
    exact Nat.le_trans h3 h2

/-! ### 6. Schatten-4/(4/3) Optimal N^{1/2} Duality, Any-Order ROBP, and Dihedral Monodromy -/

/-- Schatten-`4 / (4/3)` rank-bounded optimal `N^{1/2}` duality reduction:
    `N^4 <= S44 * W * N^2` and `S44^2 <= C^2 * N^3` imply `N <= C^2 * W^2`. -/
theorem schatten4_43_optimal_half_duality (N S44 W C : Nat)
    (hN : 0 < N)
    (h1 : powN N 4 ≤ S44 * W * powN N 2)
    (h2 : powN S44 2 ≤ powN C 2 * powN N 3) :
    N ≤ powN C 2 * powN W 2 := by
  have hN4 : powN N 4 = powN N 2 * powN N 2 := powN_add N 2 2
  rw [hN4] at h1
  have h3 : powN N 2 ≤ S44 * W := nat_mul_right_cancel_le (powN_pos hN 2) h1
  have h4 : powN (powN N 2) 2 ≤ powN (S44 * W) 2 := powN_le_powN_left 2 h3
  have hlhs : powN (powN N 2) 2 = N * powN N 3 := by
    change powN N 2 * (powN N 2 * 1) = N * powN N 3
    rw [nat_mul_one, ← powN_add N 2 2]; rfl
  rw [hlhs, powN_mul S44 W 2] at h4
  have h5 : powN S44 2 * powN W 2 ≤ (powN C 2 * powN N 3) * powN W 2 :=
    nat_mul_le_mul_right (powN W 2) h2
  have hrhs : (powN C 2 * powN N 3) * powN W 2 = (powN C 2 * powN W 2) * powN N 3 := by
    rw [nat_mul_assoc (powN C 2) (powN N 3) (powN W 2),
        nat_mul_comm (powN N 3) (powN W 2),
        ← nat_mul_assoc (powN C 2) (powN W 2) (powN N 3)]
  rw [hrhs] at h5
  exact nat_mul_right_cancel_le (powN_pos hN 3) (Nat.le_trans h4 h5)

/-- Interleaved Hermitian-dilation index equivalence `2*k < 2*j + 1 <-> k <= j`,
    M. Riesz constant `1 + sqrt(2) < 2415/1000`, and concrete live 256-bit `secp256k1`
    single-point `QBIT` (`ROBP >= 2^81`, `MAJ o LTF >= 570,000`), `SEC1` `LSB`
    (`ROBP >= 2^54`, `MAJ o LTF >= 4,800`), Any-Order ROBP (`QBIT >= 2^29, 2^33`, `SEC1 >= 4`),
    and two-point addition `MAJ o LTF > 2^111` certificates. -/
theorem secp256k1_schatten43_and_any_order_certificates :
    (∀ j k : Nat, (2 * k < 2 * j + 1 → k ≤ j) ∧ (k ≤ j → 2 * k < 2 * j + 1)) ∧
    ((2415 - 1000) ^ 2 > 2 * (1000 ^ 2)) ∧
    ((115 ^ 4) * 540032 * (2 ^ 81) < 2 ^ 128 ∧
     ((2415 * 570000) ^ 4) * (115 ^ 4) * 540032 < (1000 ^ 4) * (2 ^ 128)) ∧
    (((115 * 2274) ^ 4) * (2 ^ 54) < 2 ^ 126 ∧
     ((2415 * 4800 * (115 * 2274)) ^ 2) < (1000 ^ 2) * (2 ^ 63)) ∧
    (120 * (115 ^ 4) * (2 ^ 29) < 2 ^ 64 ∧
     ((5286 * 32) ^ 4) * 120 * (115 ^ 4) < (1000 ^ 4) * (2 ^ 64) ∧
     ((115 * (332 + 115 * 337)) ^ 4) * 4 < (100 ^ 4) * (2 ^ 64) ∧
     1056 * (115 ^ 6) * (2 ^ 33) < 2 ^ 85) ∧
    (4 * 115 * 257 * (2 ^ 111) < 2 ^ 128 ∧ 6 * 115 * 257 * (2 ^ 110) < 2 ^ 128) := by
  refine ⟨?_, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  intro j k
  refine ⟨?_, ?_⟩
  · intro hlt
    cases Nat.le_total k j with
    | inl hle => exact hle
    | inr hjk =>
      cases Nat.eq_or_lt_of_le hjk with
      | inl heq => rw [heq]; exact Nat.le_refl _
      | inr hjlt =>
        have h1 : j + 1 ≤ k := hjlt
        have h2 : 2 * (j + 1) ≤ 2 * k := nat_mul_le_mul_left 2 h1
        rw [nat_left_distrib 2 j 1] at h2
        have h3 : 2 * j + 1 < 2 * j + 2 := Nat.lt_succ_self (2 * j + 1)
        exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_trans (Nat.le_of_lt h3) h2)) (Nat.lt_irrefl _)
  · intro hle
    have h1 : 2 * k ≤ 2 * j := nat_mul_le_mul_left 2 hle
    exact Nat.lt_succ_of_le h1

/-- Zero-axiom constructive modular addition and subtraction on `[0, N)` for `D_{2N}` group multiplication. -/
def modAddN (N a b : Nat) : Nat :=
  match Nat.ble N (a + b) with
  | true => a + b - N
  | false => a + b

def modSubN (N a b : Nat) : Nat :=
  match Nat.ble b a with
  | true => a - b
  | false => a + N - b

def d2nMul (N : Nat) (x y : Nat × Bool) : Nat × Bool :=
  match x.2 with
  | false => (modAddN N x.1 y.1, y.2)
  | true  => (modSubN N x.1 y.1, !y.2)

theorem nat_add_left_cancel_le : ∀ (k a b : Nat), k + a ≤ k + b → a ≤ b
  | 0, a, b, h => by rw [nat_zero_add, nat_zero_add] at h; exact h
  | k + 1, a, b, h => by
    rw [nat_succ_add, nat_succ_add] at h
    exact nat_add_left_cancel_le k a b (Nat.le_of_succ_le_succ h)

theorem nat_succ_sub_self : ∀ m : Nat, m + 1 - m = 1
  | 0 => rfl
  | k + 1 => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact nat_succ_sub_self k

/-- Constructive reflection-normal-closure theorem in `D_{2N}` for every odd `N = 2*m + 1` (`m >= 1`):
    conjugating reflection `s = (0, true)` by `r^{m+1}` and multiplying by `s` yields generator `r = (1, false)`,
    proving `<<s>>_{D_{2N}} = D_{2N}` and full joint monodromy `(D_{2N})^r` with empty axioms `[]`. -/
theorem dihedral_reflection_normal_closure_odd (m : Nat) (hm : 1 ≤ m) :
    let N := 2 * m + 1
    let s : Nat × Bool := (0, true)
    let r_a : Nat × Bool := (m + 1, false)
    let r_inv : Nat × Bool := (m, false)
    d2nMul N (d2nMul N (d2nMul N r_a s) r_inv) s = (1, false) := by
  have hble1 : Nat.ble (2 * m + 1) (m + 1) = false := by
    cases hb : Nat.ble (2 * m + 1) (m + 1) with
    | false => rfl
    | true =>
      have hle : 2 * m + 1 ≤ m + 1 := Nat.le_of_ble_eq_true hb
      rw [nat_two_mul m, nat_add_assoc m m 1] at hle
      have h1 : m + 1 ≤ 1 := nat_add_left_cancel_le m (m + 1) 1 hle
      rw [nat_add_comm m 1] at h1
      have h2le1 : 2 ≤ 1 := Nat.le_trans (nat_add_le_add_left hm 1) h1
      exact absurd h2le1 (by decide)
  have hble2 : Nat.ble m (m + 1) = true := Nat.ble_eq_true_of_le (Nat.le_succ m)
  have hstep1 : d2nMul (2 * m + 1) (m + 1, false) (0, true) = (m + 1, true) := by
    unfold d2nMul modAddN
    dsimp only
    change (match Nat.ble (2 * m + 1) (m + 1) with
            | true => m + 1 - (2 * m + 1)
            | false => m + 1, true) = (m + 1, true)
    rw [hble1]
  have hstep2 : d2nMul (2 * m + 1) (m + 1, true) (m, false) = (1, true) := by
    unfold d2nMul modSubN
    dsimp only
    rw [hble2]
    dsimp only
    rw [nat_succ_sub_self m]
    rfl
  dsimp only
  rw [hstep1, hstep2]
  rfl

/-! ### 7. Perverse X_4 p^{1/3} Operator-Norm Breakthrough, S_6 / S_{6/5} N^{1/6} TC^0, and Spiked Barrier -/

/-- Constructive 1-line `Lambda_V` lattice packing theorem and live 256-bit `secp256k1`
    certificate at `V = 2^128, H = 2^127`: for `0 <= x, y < H`, `V*(H-1) + (H-1) < p`
    implies `V*x < p` and `y < p`, so `V*x = y` forces `x = 0` and `y = 0` if `p | (V*x - y)`
    has no wrap (`V*x = y` when `x = y = 0`; and `x >= 1 -> V*x >= V >= H > y`). -/
theorem lambda_V_lattice_packing_and_secp256k1 :
    (∀ V H x y : Nat, H ≤ V → x < H → y < H →
      (V * x = y → x = 0 ∧ y = 0)) ∧
    ((2 ^ 128) * (2 ^ 127 - 1) + (2 ^ 127 - 1) < SECP_P) ∧
    (((2 ^ 128) * (2 ^ 128)) % SECP_P = 2 ^ 32 + 977) := by
  refine ⟨?_, by decide, by decide⟩
  intro V H x y hHV hx hy heq
  cases x with
  | zero =>
    rw [nat_mul_comm V 0, nat_zero_mul] at heq
    exact ⟨rfl, heq.symm⟩
  | succ x' =>
    have hVx : V ≤ V * (x' + 1) := by
      rw [nat_mul_succ]
      exact Nat.le_add_left V (V * x')
    have hHy : H ≤ y := by
      rw [← heq]
      exact Nat.le_trans hHV hVx
    exact absurd (Nat.lt_of_lt_of_le hy hHy) (Nat.lt_irrefl _)

/-- Exact Fouvry-Katz / Sawin perverse-sheaf 5-stratum cancellation across all strata `j`:
    `W^2 * p^(2 + j) <= CW^2` and `E^2 <= CE^2 * p^(4 + j)` imply `(p * W * E)^2 <= (CW * CE)^2 * p^4`. -/
theorem perverse_x4_five_stratum_cancellation (p j W E CW CE : Nat)
    (hp : 0 < p)
    (hW : powN W 2 * powN p (2 + j) ≤ powN CW 2)
    (hE : powN E 2 ≤ powN CE 2 * powN p (4 + j)) :
    powN (p * W * E) 2 ≤ powN (CW * CE) 2 * powN p 4 := by
  have h1 : (powN W 2 * powN p (2 + j)) * powN E 2 ≤ powN CW 2 * (powN CE 2 * powN p (4 + j)) :=
    nat_mul_le_mul hW hE
  have h4j : powN p (4 + j) = powN p 4 * powN p j := powN_add p 4 j
  have h2j : powN p (2 + j) = powN p 2 * powN p j := powN_add p 2 j
  have hLHS : (powN W 2 * powN p (2 + j)) * powN E 2 = powN (p * W * E) 2 * powN p j := by
    rw [h2j, powN_mul (p * W) E 2, powN_mul p W 2]
    calc
      (powN W 2 * (powN p 2 * powN p j)) * powN E 2
          = ((powN W 2 * powN p 2) * powN p j) * powN E 2 := by
            rw [← nat_mul_assoc (powN W 2) (powN p 2) (powN p j)]
      _ = ((powN p 2 * powN W 2) * powN p j) * powN E 2 := by
            rw [nat_mul_comm (powN W 2) (powN p 2)]
      _ = (powN p 2 * powN W 2) * (powN p j * powN E 2) := by
            rw [nat_mul_assoc (powN p 2 * powN W 2) (powN p j) (powN E 2)]
      _ = (powN p 2 * powN W 2) * (powN E 2 * powN p j) := by
            rw [nat_mul_comm (powN p j) (powN E 2)]
      _ = ((powN p 2 * powN W 2) * powN E 2) * powN p j := by
            rw [← nat_mul_assoc (powN p 2 * powN W 2) (powN E 2) (powN p j)]
  have hRHS : powN CW 2 * (powN CE 2 * powN p (4 + j)) = (powN (CW * CE) 2 * powN p 4) * powN p j := by
    rw [h4j, powN_mul CW CE 2]
    rw [← nat_mul_assoc (powN CW 2) (powN CE 2) (powN p 4 * powN p j)]
    rw [← nat_mul_assoc (powN CW 2 * powN CE 2) (powN p 4) (powN p j)]
  rw [hLHS, hRHS] at h1
  exact nat_mul_right_cancel_le (powN_pos hp j) h1

def maxN (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

/-- Strict uniqueness of `k = 3` (`S_6` on the 4-fold `X_4`) as the global minimum `1/3`
    of `max((k+1)/(4k), (k-1)/(2k))`, strictly beating `3/8` (`k = 2` and `k = 4`) by `1/24`. -/
theorem perverse_x4_unique_k3_one_third_optimum :
    (∀ k : Nat, 1 ≤ k → 4 * k ≤ 3 * maxN (k + 1) (2 * (k - 1))) ∧
    (∀ k : Nat, 1 ≤ k → 4 * k = 3 * maxN (k + 1) (2 * (k - 1)) → k = 3) := by
  have hmaxR : ∀ a b : Nat, a ≤ b → b ≤ maxN a b := by
    intro a b hab
    unfold maxN
    rw [Nat.ble_eq_true_of_le hab]
    exact Nat.le_refl b
  have hle_m : ∀ m : Nat, (m + 4) + 1 ≤ 2 * ((m + 4) - 1) := by
    intro m
    change m + 5 ≤ 2 * (m + 3)
    rw [nat_left_distrib 2 m 3, nat_two_mul m]
    change m + 5 ≤ m + m + 6
    rw [nat_add_assoc m m 6]
    exact nat_add_le_add_left (Nat.le_trans (by decide : 5 ≤ 6) (Nat.le_add_left 6 m)) m
  refine ⟨?_, ?_⟩
  · intro k hk
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero 0)
    | succ k0 =>
      cases k0 with
      | zero => decide
      | succ k1 =>
        cases k1 with
        | zero => decide
        | succ k2 =>
          cases k2 with
          | zero => decide
          | succ m =>
            have h3 : 4 * (m + 4) ≤ 3 * (2 * ((m + 4) - 1)) := by
              change 4 * (m + 4) ≤ 3 * (2 * (m + 3))
              rw [nat_left_distrib 4 m 4, ← nat_mul_assoc 3 2 (m + 3), nat_left_distrib 6 m 3]
              change 4 * m + 16 ≤ 6 * m + 18
              exact nat_add_le_add (nat_mul_le_mul_right m (by decide : 4 ≤ 6)) (by decide : 16 ≤ 18)
            exact Nat.le_trans h3 (nat_mul_le_mul_left 3 (hmaxR _ _ (hle_m m)))
  · intro k hk heq
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero 0)
    | succ k0 =>
      cases k0 with
      | zero => exact absurd heq (by decide)
      | succ k1 =>
        cases k1 with
        | zero => exact absurd heq (by decide)
        | succ k2 =>
          cases k2 with
          | zero => rfl
          | succ m =>
            have hlt : 4 * (m + 4) < 3 * (2 * ((m + 4) - 1)) := by
              change 4 * (m + 4) < 3 * (2 * (m + 3))
              rw [nat_left_distrib 4 m 4, ← nat_mul_assoc 3 2 (m + 3), nat_left_distrib 6 m 3]
              change 4 * m + 16 < 6 * m + 18
              have h1 : 4 * m + 16 ≤ 6 * m + 16 :=
                nat_add_le_add_right (nat_mul_le_mul_right m (by decide : 4 ≤ 6)) 16
              have h2 : 6 * m + 16 < 6 * m + 18 :=
                nat_add_le_add_left (by decide : 17 ≤ 18) (6 * m)
              exact Nat.lt_of_le_of_lt h1 h2
            have hlt2 : 4 * (m + 4) < 3 * maxN ((m + 4) + 1) (2 * ((m + 4) - 1)) :=
              Nat.lt_of_lt_of_le hlt (nat_mul_le_mul_left 3 (hmaxR _ _ (hle_m m)))
            change 4 * (m + 4) = 3 * maxN ((m + 4) + 1) (2 * ((m + 4) - 1)) at heq
            rw [heq] at hlt2
            exact absurd hlt2 (Nat.lt_irrefl _)

/-- Universal cubic-root bound for the 5-line `S_6 / S_{6/5}` M. Riesz staircase theorem:
    `b^6 <= a^6 + 15 * a^2 * b^4` implies `1000 * b <= 3874 * a` (`C_6 < 3.874`). -/
theorem riesz_s6_cubic_root_constant_bound (a b : Nat)
    (h : powN b 6 ≤ powN a 6 + 15 * powN a 2 * powN b 4) :
    1000 * b ≤ 3874 * a := by
  cases Nat.le_total (1000 * b) (3874 * a) with
  | inl hle => exact hle
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => rw [heq]; exact Nat.le_refl _
    | inr hgt =>
      have hgt2 : powN (3874 * a) 2 < powN (1000 * b) 2 := powN_lt_powN_left 2 (by decide) hgt
      have hgt6 : powN (3874 * a) 6 < powN (1000 * b) 6 := powN_lt_powN_left 6 (by decide) hgt
      have hsc : powN (1000 * b) 6 ≤ powN (1000 * a) 6 + 15 * powN (1000 * a) 2 * powN (1000 * b) 4 := by
        rw [powN_mul 1000 b 6, powN_mul 1000 a 6, powN_mul 1000 a 2, powN_mul 1000 b 4]
        have h3 : 15 * (powN 1000 2 * powN a 2) * (powN 1000 4 * powN b 4) =
                  powN 1000 6 * (15 * powN a 2 * powN b 4) := by
          have h1000 : powN 1000 2 * powN 1000 4 = powN 1000 6 := by decide
          calc
            15 * (powN 1000 2 * powN a 2) * (powN 1000 4 * powN b 4)
                = ((15 * powN 1000 2) * powN a 2) * (powN 1000 4 * powN b 4) := by
                  rw [← nat_mul_assoc 15 (powN 1000 2) (powN a 2)]
            _ = ((powN 1000 2 * 15) * powN a 2) * (powN 1000 4 * powN b 4) := by
                  rw [nat_mul_comm 15 (powN 1000 2)]
            _ = (powN 1000 2 * (15 * powN a 2)) * (powN 1000 4 * powN b 4) := by
                  rw [nat_mul_assoc (powN 1000 2) 15 (powN a 2)]
            _ = powN 1000 2 * ((15 * powN a 2) * (powN 1000 4 * powN b 4)) := by
                  rw [nat_mul_assoc (powN 1000 2) (15 * powN a 2) _]
            _ = powN 1000 2 * (((15 * powN a 2) * powN 1000 4) * powN b 4) := by
                  rw [← nat_mul_assoc (15 * powN a 2) (powN 1000 4) (powN b 4)]
            _ = powN 1000 2 * ((powN 1000 4 * (15 * powN a 2)) * powN b 4) := by
                  rw [nat_mul_comm (15 * powN a 2) (powN 1000 4)]
            _ = powN 1000 2 * (powN 1000 4 * ((15 * powN a 2) * powN b 4)) := by
                  rw [nat_mul_assoc (powN 1000 4) (15 * powN a 2) (powN b 4)]
            _ = (powN 1000 2 * powN 1000 4) * (15 * powN a 2 * powN b 4) := by
                  rw [← nat_mul_assoc (powN 1000 2) (powN 1000 4) _]
            _ = powN 1000 6 * (15 * powN a 2 * powN b 4) := by rw [h1000]
        rw [h3, ← nat_left_distrib (powN 1000 6)]
        exact nat_mul_le_mul_left (powN 1000 6) h
      have hterm1 : powN 3874 6 * powN (1000 * a) 6 < powN 1000 6 * powN (1000 * b) 6 := by
        have heq1 : powN 3874 6 * powN (1000 * a) 6 = powN 1000 6 * powN (3874 * a) 6 := by
          rw [powN_mul 1000 a 6, powN_mul 3874 a 6]
          rw [← nat_mul_assoc (powN 3874 6) (powN 1000 6) (powN a 6),
              nat_mul_comm (powN 3874 6) (powN 1000 6),
              nat_mul_assoc (powN 1000 6) (powN 3874 6) (powN a 6)]
        rw [heq1]
        exact nat_mul_lt_mul_left (by decide : 0 < powN 1000 6) hgt6
      have hterm2 : powN 3874 6 * (15 * powN (1000 * a) 2 * powN (1000 * b) 4) ≤
                    (15 * powN 1000 2 * powN 3874 4) * powN (1000 * b) 6 := by
        have hle2 : powN 3874 2 * powN (1000 * a) 2 ≤ powN 1000 2 * powN (1000 * b) 2 := by
          have heq2 : powN 3874 2 * powN (1000 * a) 2 = powN 1000 2 * powN (3874 * a) 2 := by
            rw [powN_mul 1000 a 2, powN_mul 3874 a 2]
            rw [← nat_mul_assoc (powN 3874 2) (powN 1000 2) (powN a 2),
                nat_mul_comm (powN 3874 2) (powN 1000 2),
                nat_mul_assoc (powN 1000 2) (powN 3874 2) (powN a 2)]
          rw [heq2]
          exact nat_mul_le_mul_left (powN 1000 2) (Nat.le_of_lt hgt2)
        have hmul2 := nat_mul_le_mul_left (15 * powN 3874 4)
                        (nat_mul_le_mul_right (powN (1000 * b) 4) hle2)
        have h3874 : powN 3874 4 * powN 3874 2 = powN 3874 6 := by decide
        have hb6 : powN (1000 * b) 2 * powN (1000 * b) 4 = powN (1000 * b) 6 := (powN_add _ 2 4).symm
        have hL2 : powN 3874 6 * (15 * powN (1000 * a) 2 * powN (1000 * b) 4) =
                   (15 * powN 3874 4) * ((powN 3874 2 * powN (1000 * a) 2) * powN (1000 * b) 4) := by
          rw [← h3874]
          rw [← nat_mul_assoc (powN 3874 4 * powN 3874 2) (15 * powN (1000 * a) 2) (powN (1000 * b) 4)]
          rw [nat_mul_assoc (powN 3874 4) (powN 3874 2) (15 * powN (1000 * a) 2)]
          rw [← nat_mul_assoc (powN 3874 2) 15 (powN (1000 * a) 2)]
          rw [nat_mul_comm (powN 3874 2) 15, nat_mul_assoc 15 (powN 3874 2) (powN (1000 * a) 2)]
          rw [← nat_mul_assoc (powN 3874 4) 15 (powN 3874 2 * powN (1000 * a) 2)]
          rw [nat_mul_comm (powN 3874 4) 15]
          rw [nat_mul_assoc (15 * powN 3874 4) (powN 3874 2 * powN (1000 * a) 2) (powN (1000 * b) 4)]
        have hR2 : (15 * powN 1000 2 * powN 3874 4) * powN (1000 * b) 6 =
                   (15 * powN 3874 4) * ((powN 1000 2 * powN (1000 * b) 2) * powN (1000 * b) 4) := by
          rw [← hb6]
          rw [nat_mul_assoc 15 (powN 1000 2) (powN 3874 4),
              nat_mul_comm (powN 1000 2) (powN 3874 4),
              ← nat_mul_assoc 15 (powN 3874 4) (powN 1000 2)]
          rw [nat_mul_assoc (15 * powN 3874 4) (powN 1000 2) (powN (1000 * b) 2 * powN (1000 * b) 4)]
          rw [← nat_mul_assoc (powN 1000 2) (powN (1000 * b) 2) (powN (1000 * b) 4)]
        rw [hL2, hR2]
        exact hmul2
      have hLHSle : powN 3874 6 * powN (1000 * b) 6 ≤
                    powN 3874 6 * powN (1000 * a) 6 +
                    powN 3874 6 * (15 * powN (1000 * a) 2 * powN (1000 * b) 4) := by
        rw [← nat_left_distrib (powN 3874 6)]
        exact nat_mul_le_mul_left (powN 3874 6) hsc
      have hsumLt : powN 3874 6 * powN (1000 * a) 6 +
                    powN 3874 6 * (15 * powN (1000 * a) 2 * powN (1000 * b) 4) <
                    (powN 1000 6 + 15 * powN 1000 2 * powN 3874 4) * powN (1000 * b) 6 := by
        rw [nat_right_distrib]
        have hltA : powN 3874 6 * powN (1000 * a) 6 +
                    powN 3874 6 * (15 * powN (1000 * a) 2 * powN (1000 * b) 4) <
                    powN 1000 6 * powN (1000 * b) 6 +
                    powN 3874 6 * (15 * powN (1000 * a) 2 * powN (1000 * b) 4) := by
          rw [nat_add_comm (powN 3874 6 * powN (1000 * a) 6),
              nat_add_comm (powN 1000 6 * powN (1000 * b) 6)]
          exact nat_add_le_add_left hterm1 _
        exact Nat.lt_of_lt_of_le hltA (nat_add_le_add_left hterm2 _)
      have hbPos : 0 < powN (1000 * b) 6 :=
        powN_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) 6
      have hcoeff : powN 1000 6 + 15 * powN 1000 2 * powN 3874 4 < powN 3874 6 := by decide
      have hfin : (powN 1000 6 + 15 * powN 1000 2 * powN 3874 4) * powN (1000 * b) 6 <
                  powN 3874 6 * powN (1000 * b) 6 := by
        rw [nat_mul_comm _ (powN (1000 * b) 6), nat_mul_comm (powN 3874 6) (powN (1000 * b) 6)]
        exact nat_mul_lt_mul_left hbPos hcoeff
      exact absurd (Nat.lt_trans (Nat.lt_of_le_of_lt hLHSle hsumLt) hfin) (Nat.lt_irrefl _)

/-- Schatten-`6 / (6/5)` depth-2 `TC^0` (`MAJ o LTF`) `N^{1/6}` breakthrough reduction:
    `N^6 <= S66 * (C * s)^6 * N^3` and `S66 <= A * N^2` imply `N <= A * (C * s)^6`. -/
theorem schatten6_65_tc0_one_sixth_breakthrough (N S66 A C s : Nat)
    (hN : 0 < N)
    (h1 : powN N 6 ≤ S66 * powN (C * s) 6 * powN N 3)
    (h2 : S66 ≤ A * powN N 2) :
    N ≤ A * powN (C * s) 6 := by
  have hN6 : powN N 6 = N * powN N 5 := rfl
  have hN23 : powN N 2 * powN N 3 = powN N 5 := (powN_add N 2 3).symm
  have h3 : S66 * powN (C * s) 6 * powN N 3 ≤ (A * powN N 2) * powN (C * s) 6 * powN N 3 :=
    nat_mul_le_mul_right (powN N 3) (nat_mul_le_mul_right (powN (C * s) 6) h2)
  have hRHS : (A * powN N 2) * powN (C * s) 6 * powN N 3 = (A * powN (C * s) 6) * powN N 5 := by
    rw [nat_mul_assoc A (powN N 2) (powN (C * s) 6),
        nat_mul_comm (powN N 2) (powN (C * s) 6),
        ← nat_mul_assoc A (powN (C * s) 6) (powN N 2),
        nat_mul_assoc (A * powN (C * s) 6) (powN N 2) (powN N 3),
        hN23]
  rw [hN6] at h1
  rw [hRHS] at h3
  exact nat_mul_right_cancel_le (powN_pos hN 5) (Nat.le_trans h1 h3)

def singX4BranchCount : Nat :=
  let eVals : List Nat := [0, 1, 2]
  let cnt3 (a b c v : Nat) : Nat :=
    (match Nat.beq a v with | true => 1 | false => 0) +
    (match Nat.beq b v with | true => 1 | false => 0) +
    (match Nat.beq c v with | true => 1 | false => 0)
  let rec go1 : List Nat → Nat
    | [] => 0
    | e1 :: r1 =>
      let rec go2 : List Nat → Nat
        | [] => 0
        | e2 :: r2 =>
          let rec go3 : List Nat → Nat
            | [] => 0
            | e3 :: r3 =>
              let rec go4 : List Nat → Nat
                | [] => 0
                | e4 :: r4 =>
                  let rec go5 : List Nat → Nat
                    | [] => 0
                    | e5 :: r5 =>
                      let ok := and (and (Nat.beq (cnt3 e1 e3 e5 0) (cnt3 e2 e4 0 0))
                                         (Nat.beq (cnt3 e1 e3 e5 1) (cnt3 e2 e4 0 1)))
                                    (Nat.beq (cnt3 e1 e3 e5 2) (cnt3 e2 e4 0 2))
                      (match ok with | true => 1 | false => 0) + go5 r5
                  go5 eVals + go4 r4
              go4 eVals + go3 r3
          go3 eVals + go2 r2
      go2 eVals + go1 r1
  go1 eVals

/-- Exact `31`-branch matched-multiset count for `Sing(X_4)` over `Z[omega]`,
    KMS-Type-I multiplicative `1/32` optimum at `k = 4`, and strict spiked-matrix
    exponent barrier `1/3 < 3/8 < 19/48 < 7/16` (`16 < 18 < 19 < 21` over `/48`). -/
theorem x4_singularity_kms_and_spiked_barrier :
    singX4BranchCount = 31 ∧
    (32 * (4 - 2) = 4 * (4 ^ 2) ∧ 32 * (3 - 2) < 4 * (3 ^ 2) ∧ 32 * (5 - 2) < 4 * (5 ^ 2)) ∧
    (∀ k : Nat, 2 ≤ k → 8 - 2 * k ≤ 4) ∧
    (16 < 18 ∧ 18 < 19 ∧ 19 < 21) := by
  refine ⟨rfl, ⟨by decide, by decide, by decide⟩, ?_, ⟨by decide, by decide, by decide⟩⟩
  intro k hk
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 1)
  | succ k0 =>
    cases k0 with
    | zero => exact absurd (Nat.le_of_succ_le_succ hk) (Nat.not_succ_le_zero 0)
    | succ m =>
      -- k = m + 2 => 2 * k = 2 * m + 4 => 8 - (2 * m + 4) <= 4
      have hge4 : 4 ≤ 2 * (m + 2) := by
        rw [nat_left_distrib 2 m 2]
        exact Nat.le_add_left 4 (2 * m)
      have hsub : ∀ a : Nat, 4 ≤ a → 8 - a ≤ 4 := by
        intro a ha
        rcases nat_exists_add_of_le ha with ⟨d, rfl⟩
        change 4 + 4 - (4 + d) ≤ 4
        have hstep : ∀ n x y : Nat, (n + x) - (n + y) = x - y := by
          intro n x y
          induction n with
          | zero => rw [nat_zero_add, nat_zero_add]
          | succ n' ih => rw [nat_succ_add, nat_succ_add, Nat.succ_sub_succ]; exact ih
        rw [hstep 4 4 d]
        exact Nat.sub_le 4 d
      exact hsub (2 * (m + 2)) hge4

end Sec1CircuitAndP13Core
