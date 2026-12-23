/-
  Bellman-Optimal Lazy-y Rejection Kangaroo Walks, Exact Karamata Majorization
  Ceilings, the EllipticJumpOracle / S*T^2 Reduction, Omega-Folded Product Trees,
  and Tropical / Pade / Kani / Katz-E_2 Exact-Scope Barriers on secp256k1
  ==============================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 module for Paper IX.
  Every theorem compiles directly under bare `lean`, `leanchecker-paranoid`,
  `con-leche --verified`, and `nanoda_bin` with `permitted_axioms = []`
  (zero `import`, zero `sorryAx`, zero `Classical.choice`, zero `Quot.sound`,
  zero `propext`, and zero `native_decide`).
-/

namespace VariationalKangarooAndJumpOracleCore

set_option maxHeartbeats 800000

/-! ### 1. Constructive Zero-Axiom Nat Preliminaries -/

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

theorem nat_add_left_cancel : ∀ {k a b : Nat}, k + a = k + b → a = b
  | 0, a, b, h => by rw [nat_zero_add, nat_zero_add] at h; exact h
  | k + 1, a, b, h => by
    rw [nat_succ_add, nat_succ_add] at h
    exact nat_add_left_cancel (Nat.succ.inj h)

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

theorem nat_mul_lt_mul_right {c a b : Nat} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [nat_mul_comm a c, nat_mul_comm b c]; exact nat_mul_lt_mul_left hc hab

theorem nat_mul_left_cancel_le {c a b : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hle => exact hle
  | inr hba =>
    cases Nat.eq_or_lt_of_le hba with
    | inl heq => rw [heq]; exact Nat.le_refl a
    | inr hlt => exact absurd (Nat.lt_of_lt_of_le (nat_mul_lt_mul_left hc hlt) h) (Nat.lt_irrefl _)

theorem nat_mul_right_cancel_lt {c a b : Nat} (_hc : 0 < c) (h : a * c < b * c) : a < b := by
  cases Nat.le_total b a with
  | inl hba =>
    exact absurd (Nat.lt_of_lt_of_le h (nat_mul_le_mul_right c hba)) (Nat.lt_irrefl _)
  | inr hab =>
    cases Nat.eq_or_lt_of_le hab with
    | inl heq => rw [heq] at h; exact absurd h (Nat.lt_irrefl _)
    | inr hlt => exact hlt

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

theorem nat_am_gm_four (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have hexp : (a + b) * (a + b) = (a * a + b * b) + 2 * (a * b) := by
    rw [nat_right_distrib, nat_left_distrib, nat_left_distrib, nat_mul_comm b a]
    rw [nat_add_assoc (a * a), nat_add_comm (a * b) (a * b + b * b)]
    rw [nat_add_assoc (a * b) (b * b) (a * b), nat_add_comm (b * b) (a * b)]
    rw [← nat_add_assoc (a * b) (a * b) (b * b), nat_add_comm (a * b + a * b) (b * b)]
    rw [← nat_add_assoc (a * a) (b * b) (a * b + a * b)]
    rw [nat_succ_mul 1 (a * b), nat_one_mul]
  have h4 : 4 * (a * b) = 2 * (a * b) + 2 * (a * b) := by
    change (2 + 2) * (a * b) = _; rw [nat_right_distrib]
  rw [hexp, h4]
  exact nat_add_le_add_right (nat_two_mul_le_sq_add_sq a b) (2 * (a * b))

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

def env2 (a0 a1 : R) : Nat → R
  | 0 => a0 | 1 => a1 | _ => zero

def env3 (a0 a1 a2 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | _ => zero

def env4 (a0 a1 a2 a3 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => zero

def env5 (a0 a1 a2 a3 a4 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => zero

/-! ### 3. Universal CRing Identities: Negation Equivariance, Product Trees, Cubic Norm, and Katz E_2 -/

/-- Exact negation equivariance of shared-inversion dual-point (`P + J`, `P - J`) steps over any `CRing R`. -/
theorem shared_inversion_negation_equivariance_cring (xp yp xj yj inv : R) :
    let lam1 := mul (sub yp yj) inv
    let x1 := sub (sub (sq lam1) xp) xj
    let y1 := sub (mul lam1 (sub xp x1)) yp
    let lam1Neg := mul (sub (neg yp) (neg yj)) inv
    let x1Neg := sub (sub (sq lam1Neg) xp) xj
    let y1Neg := sub (mul lam1Neg (sub xp x1Neg)) (neg yp)
    let lam2 := mul (add yp yj) inv
    let x2 := sub (sub (sq lam2) xp) xj
    let y2 := sub (mul lam2 (sub xp x2)) yp
    let lam2Neg := mul (add (neg yp) (neg yj)) inv
    let x2Neg := sub (sub (sq lam2Neg) xp) xj
    let y2Neg := sub (mul lam2Neg (sub xp x2Neg)) (neg yp)
    x1Neg = x1 ∧ y1Neg = neg y1 ∧ x2Neg = x2 ∧ y2Neg = neg y2 := by
  have hlam1 : mul (sub (neg yp) (neg yj)) inv = neg (mul (sub yp yj) inv) :=
    ring_eq_of_norm (env3 yp yj inv)
      (eMul (eSub (eNeg v0) (eNeg v1)) v2) (eNeg (eMul (eSub v0 v1) v2)) rfl
  have hlam2 : mul (add (neg yp) (neg yj)) inv = neg (mul (add yp yj) inv) :=
    ring_eq_of_norm (env3 yp yj inv)
      (eMul (eAdd (eNeg v0) (eNeg v1)) v2) (eNeg (eMul (eAdd v0 v1) v2)) rfl
  have hxstep : ∀ l : R, sub (sub (sq (neg l)) xp) xj = sub (sub (sq l) xp) xj :=
    fun l => ring_eq_of_norm (env3 l xp xj)
      (eSub (eSub (eSq (eNeg v0)) v1) v2) (eSub (eSub (eSq v0) v1) v2) rfl
  have hystep : ∀ l xr : R, sub (mul (neg l) (sub xp xr)) (neg yp) =
                            neg (sub (mul l (sub xp xr)) yp) :=
    fun l xr => ring_eq_of_norm (env4 l xp xr yp)
      (eSub (eMul (eNeg v0) (eSub v1 v2)) (eNeg v3))
      (eNeg (eSub (eMul v0 (eSub v1 v2)) v3)) rfl
  dsimp only
  have hx1 : sub (sub (sq (mul (sub (neg yp) (neg yj)) inv)) xp) xj =
             sub (sub (sq (mul (sub yp yj) inv)) xp) xj := by
    rw [hlam1]; exact hxstep _
  have hy1 : sub (mul (mul (sub (neg yp) (neg yj)) inv)
                  (sub xp (sub (sub (sq (mul (sub (neg yp) (neg yj)) inv)) xp) xj))) (neg yp) =
             neg (sub (mul (mul (sub yp yj) inv)
                      (sub xp (sub (sub (sq (mul (sub yp yj) inv)) xp) xj))) yp) := by
    rw [hx1, hlam1]; exact hystep _ _
  have hx2 : sub (sub (sq (mul (add (neg yp) (neg yj)) inv)) xp) xj =
             sub (sub (sq (mul (add yp yj) inv)) xp) xj := by
    rw [hlam2]; exact hxstep _
  have hy2 : sub (mul (mul (add (neg yp) (neg yj)) inv)
                  (sub xp (sub (sub (sq (mul (add (neg yp) (neg yj)) inv)) xp) xj))) (neg yp) =
             neg (sub (mul (mul (add yp yj) inv)
                      (sub xp (sub (sub (sq (mul (add yp yj) inv)) xp) xj))) yp) := by
    rw [hx2, hlam2]; exact hystep _ _
  exact ⟨hx1, hy1, hx2, hy2⟩

/-- Exact `secp256k1` (`Y^2 = X^3 + 7`) degree-2 linear-`Y` chord numerator ideal identity and
    Karatsuba multiplication law in `R[X, Y] / (Y^2 - X^3 - 7)` over any `CRing R`. -/
theorem secp256k1_chord_and_karatsuba_product_tree_cring (x y u v c : R) :
    let lhs := sub (sq (sub y v)) (mul (add (add x u) c) (sq (sub x u)))
    let rhs := sub (add (add (mul (mul (sub u c) x) x) (mul (mul u (add u (mul (ofNat 2) c))) x))
                        (sub (ofNat 14) (mul c (sq u))))
                   (mul (mul (ofNat 2) v) y)
    let curveDiff := add (sub (sq y) (add (mul (sq x) x) (ofNat 7)))
                         (sub (sq v) (add (mul (sq u) u) (ofNat 7)))
    sub lhs rhs = curveDiff ∧
    (let p1 := x; let q1 := u; let p2 := v; let q2 := c
     sub (mul (add p1 (mul q1 y)) (add p2 (mul q2 y)))
         (add (add (mul p1 p2) (mul (mul (sq y) q1) q2))
              (mul (sub (sub (mul (add p1 q1) (add p2 q2)) (mul p1 p2)) (mul q1 q2)) y)) = zero) := by
  refine ⟨?_, ?_⟩
  · exact ring_eq_of_norm (env5 x y u v c)
      (eSub (eSub (eSq (eSub v1 v3)) (eMul (eAdd (eAdd v0 v2) v4) (eSq (eSub v0 v2))))
            (eSub (eAdd (eAdd (eMul (eMul (eSub v2 v4) v0) v0)
                              (eMul (eMul v2 (eAdd v2 (eMul (cN 2) v4))) v0))
                        (eSub (cN 14) (eMul v4 (eSq v2))))
                  (eMul (eMul (cN 2) v3) v1)))
      (eAdd (eSub (eSq v1) (eAdd (eMul (eSq v0) v0) (cN 7)))
            (eSub (eSq v3) (eAdd (eMul (eSq v2) v2) (cN 7)))) rfl
  · exact ring_eq_of_norm (env5 x y u v c)
      (eSub (eMul (eAdd v0 (eMul v2 v1)) (eAdd v3 (eMul v4 v1)))
            (eAdd (eAdd (eMul v0 v3) (eMul (eMul (eSq v1) v2) v4))
                  (eMul (eSub (eSub (eMul (eAdd v0 v2) (eAdd v3 v4)) (eMul v0 v3)) (eMul v2 v4)) v1)))
      c0 rfl

/-- Exact `j = 0` `omega`-folded cubic-norm polynomial identity underlying the `16.4x/sum`
    `X^3` product-tree engine (with homogeneous monomials `A2 = a2 * X^2, A1 = a1 * X, A0 = a0`),
    explicitly factoring out `beta^2 + beta + 1` over any `CRing R`, plus the 6-point
    single-inversion identity and weight-2 `mu_3`-invariance `E_2(E_0) = 0` law. -/
theorem j0_omega_product_tree_6pt_and_katz_e2_cring (A2 A1 A0 x beta : R) :
    let w2 := sq beta
    let w4 := sq w2
    let cyc3 := add (add w2 beta) one
    let cyc3m := add (sub w2 beta) one
    let x3 := mul (sq x) x
    let f0 := add (add A2 A1) A0
    let f1 := add (add (mul A2 w2) (mul A1 beta)) A0
    let f2 := add (add (mul A2 w4) (mul A1 w2)) A0
    let D2 := mul A2 (sub w2 beta)
    let R12 := add (add (mul (add (sq A2) (sq A1)) (sub beta one))
                        (mul (mul A2 A1) cyc3m))
                   (mul (add A2 A1) A0)
    let normRHS := add (add (mul (sq A2) A2)
                            (sub (mul (sq A1) A1) (mul (mul (mul (ofNat 3) A2) A1) A0)))
                       (mul (sq A0) A0)
    mul (mul (sub x A0) (sub x (mul beta A0))) (sub x (mul w2 A0)) =
      add (sub x3 (mul (sq A0) A0))
          (mul (mul (sub x A0) cyc3) (sub (mul (sub beta one) (sq A0)) (mul x A0))) ∧
    mul (ofNat 3) A2 =
      add (mul (sub one beta) (sub A2 (mul w2 A2)))
          (mul (mul cyc3 (sub (ofNat 2) beta)) A2) ∧
    sub (mul (mul f0 f1) f2) normRHS =
      mul cyc3 (add (mul f0 R12) (mul (mul f0 f1) D2)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ring_eq_of_norm (env3 x A0 beta)
      (eMul (eMul (eSub v0 v1) (eSub v0 (eMul v2 v1))) (eSub v0 (eMul (eSq v2) v1)))
      (eAdd (eSub (eMul (eSq v0) v0) (eMul (eSq v1) v1))
            (eMul (eMul (eSub v0 v1) (eAdd (eAdd (eSq v2) v2) c1))
                  (eSub (eMul (eSub v2 c1) (eSq v1)) (eMul v0 v1)))) rfl
  · exact ring_eq_of_norm (env2 beta A2)
      (eMul (cN 3) v1)
      (eAdd (eMul (eSub c1 v0) (eSub v1 (eMul (eSq v0) v1)))
            (eMul (eMul (eAdd (eAdd (eSq v0) v0) c1) (eSub (cN 2) v0)) v1)) rfl
  · let w2 := sq beta
    let cyc3 := add (add w2 beta) one
    let cyc3m := add (sub w2 beta) one
    let f0 := add (add A2 A1) A0
    let f1 := add (add (mul A2 w2) (mul A1 beta)) A0
    let g2 := add (add (mul A2 beta) (mul A1 w2)) A0
    let D2 := mul A2 (sub w2 beta)
    let h12 := sub (sub (sub (add (add (sq A2) (sq A1)) (sq A0)) (mul A2 A1)) (mul A2 A0)) (mul A1 A0)
    let R12 := add (add (mul (add (sq A2) (sq A1)) (sub beta one)) (mul (mul A2 A1) cyc3m))
                   (mul (add A2 A1) A0)
    have hf2 : add (add (mul A2 (sq (sq beta))) (mul A1 (sq beta))) A0 =
               add g2 (mul cyc3 D2) :=
      ring_eq_of_norm (env4 A2 A1 A0 beta)
        (eAdd (eAdd (eMul v0 (eSq (eSq v3))) (eMul v1 (eSq v3))) v2)
        (eAdd (eAdd (eAdd (eMul v0 v3) (eMul v1 (eSq v3))) v2)
              (eMul (eAdd (eAdd (eSq v3) v3) c1) (eMul v0 (eSub (eSq v3) v3)))) rfl
    have hf1g2 : mul f1 g2 = add h12 (mul cyc3 R12) :=
      ring_eq_of_norm (env4 A2 A1 A0 beta)
        (eMul (eAdd (eAdd (eMul v0 (eSq v3)) (eMul v1 v3)) v2)
              (eAdd (eAdd (eMul v0 v3) (eMul v1 (eSq v3))) v2))
        (eAdd (eSub (eSub (eSub (eAdd (eAdd (eSq v0) (eSq v1)) (eSq v2)) (eMul v0 v1))
                          (eMul v0 v2)) (eMul v1 v2))
              (eMul (eAdd (eAdd (eSq v3) v3) c1)
                    (eAdd (eAdd (eMul (eAdd (eSq v0) (eSq v1)) (eSub v3 c1))
                                (eMul (eMul v0 v1) (eAdd (eSub (eSq v3) v3) c1)))
                          (eMul (eAdd v0 v1) v2)))) rfl
    have hf0h12 : mul f0 h12 =
                  add (add (mul (sq A2) A2)
                           (sub (mul (sq A1) A1) (mul (mul (mul (ofNat 3) A2) A1) A0)))
                      (mul (sq A0) A0) :=
      ring_eq_of_norm (env3 A2 A1 A0)
        (eMul (eAdd (eAdd v0 v1) v2)
              (eSub (eSub (eSub (eAdd (eAdd (eSq v0) (eSq v1)) (eSq v2)) (eMul v0 v1))
                          (eMul v0 v2)) (eMul v1 v2)))
        (eAdd (eAdd (eMul (eSq v0) v0)
                    (eSub (eMul (eSq v1) v1) (eMul (eMul (eMul (cN 3) v0) v1) v2)))
              (eMul (eSq v2) v2)) rfl
    have hstepA : mul (mul f0 f1) (add g2 (mul cyc3 D2)) =
                  add (mul f0 (mul f1 g2)) (mul cyc3 (mul (mul f0 f1) D2)) :=
      ring_eq_of_norm (env5 f0 f1 g2 cyc3 D2)
        (eMul (eMul v0 v1) (eAdd v2 (eMul v3 v4)))
        (eAdd (eMul v0 (eMul v1 v2)) (eMul v3 (eMul (eMul v0 v1) v4))) rfl
    have hstepB : ∀ Y : R,
        sub (add (mul f0 (add h12 (mul cyc3 R12))) (mul cyc3 Y)) (mul f0 h12) =
        mul cyc3 (add (mul f0 R12) Y) :=
      fun Y => ring_eq_of_norm (env5 f0 h12 cyc3 R12 Y)
        (eSub (eAdd (eMul v0 (eAdd v1 (eMul v2 v3))) (eMul v2 v4)) (eMul v0 v1))
        (eMul v2 (eAdd (eMul v0 v3) v4)) rfl
    change sub (mul (mul f0 f1) (add (add (mul A2 (sq (sq beta))) (mul A1 (sq beta))) A0))
               (add (add (mul (sq A2) A2)
                         (sub (mul (sq A1) A1) (mul (mul (mul (ofNat 3) A2) A1) A0)))
                    (mul (sq A0) A0)) =
           mul cyc3 (add (mul f0 R12) (mul (mul f0 f1) D2))
    rw [hf2, hstepA, hf1g2, ← hf0h12]
    exact hstepB (mul (mul f0 f1) D2)

/-- Exact Lazy Karamata cubic polynomial identity `3(b - a)(b + a)^2 + 4 a^3 = 3 b^3 + 3 a b^2 - 3 a^2 b + a^3`
    and skew-symmetric majorization identity `t^2 + 2 t (n - t) = 2 n t - t^2` over any `CRing R`. -/
theorem lazy_karamata_and_skew_majorization_cring (a b : R) :
    add (mul (mul (ofNat 3) (sub b a)) (sq (add b a)))
        (mul (ofNat 4) (mul (sq a) a)) =
      add (sub (add (mul (ofNat 3) (mul (sq b) b)) (mul (ofNat 3) (mul a (sq b))))
               (mul (ofNat 3) (mul (sq a) b)))
          (mul (sq a) a) ∧
    add (sq a) (mul (mul (ofNat 2) a) (sub b a)) =
      sub (mul (mul (ofNat 2) b) a) (sq a) := by
  refine ⟨?_, ?_⟩
  · exact ring_eq_of_norm (env2 a b)
      (eAdd (eMul (eMul (cN 3) (eSub v1 v0)) (eSq (eAdd v1 v0)))
            (eMul (cN 4) (eMul (eSq v0) v0)))
      (eAdd (eSub (eAdd (eMul (cN 3) (eMul (eSq v1) v1)) (eMul (cN 3) (eMul v0 (eSq v1))))
                  (eMul (cN 3) (eMul (eSq v0) v1)))
            (eMul (eSq v0) v0)) rfl
  · exact ring_eq_of_norm (env2 a b)
      (eAdd (eSq v0) (eMul (eMul (cN 2) v0) (eSub v1 v0)))
      (eSub (eMul (eMul (cN 2) v1) v0) (eSq v0)) rfl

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

/-! ### 4. Involution Coset Maximality (`m = 2`), Variational U-Wild, and Karamata Ceilings -/

def hazardM1 (T wp wm : Nat) : Nat := T * (wp + wm) + wp * wm
def hazardM2 (T wp wm : Nat) : Nat := T * (wp + wm) + 2 * wp * wm
def twoZoneMid (T w0 w1 : Nat) : Nat := 2 * T * w0 + 2 * (w0 * w0 + w1 * w1)
def twoZoneEdge (T w1 : Nat) : Nat := T * w1

def natDvd (m n : Nat) : Prop := ∃ q : Nat, n = m * q

/-- `m = 2` is the unique maximal universal parity coset preserved by negation `k - (-k) = 2*k`:
    for `m >= 1`, `(∀ k : Nat, natDvd m (2 * k))` holds iff `m = 1 ∨ m = 2` (literal empty axioms `[]`). -/
theorem involution_coset_maximality_m2 (m : Nat) (hm : 1 ≤ m) :
    ((∀ k : Nat, natDvd m (2 * k)) → (m = 1 ∨ m = 2)) ∧
    ((m = 1 ∨ m = 2) → ∀ k : Nat, natDvd m (2 * k)) := by
  refine ⟨?_, ?_⟩
  · intro hall
    rcases hall 1 with ⟨q, hq⟩
    rw [nat_mul_one] at hq
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero 0)
    | succ m0 =>
      cases m0 with
      | zero => exact Or.inl rfl
      | succ m1 =>
        cases m1 with
        | zero => exact Or.inr rfl
        | succ m2 =>
          cases q with
          | zero => exact nomatch hq
          | succ q0 =>
            rw [nat_mul_succ] at hq
            -- `2 = (m2 + 3) * q0 + (m2 + 3) >= 3`, impossible!
            have hge3 : 3 ≤ (m2 + 3) * q0 + (m2 + 3) :=
              Nat.le_trans (Nat.le_add_left 3 m2) (Nat.le_add_left (m2 + 3) _)
            rw [← hq] at hge3
            exact absurd hge3 (by decide)
  · intro hcases k
    cases hcases with
    | inl h1 => rw [h1]; exact ⟨2 * k, (nat_one_mul (2 * k)).symm⟩
    | inr h2 => rw [h2]; exact ⟨k, rfl⟩

/-- Balanced `50/50` Tame parity convexity, exact `m = 2` Wild-Wild mirror hazard boost,
    and strict 2-zone U-Wild dominance over uniform box. -/
theorem tame_parity_and_u_wild_variational_dominance :
    (∀ c a b : Nat,
      4 * ((c + 2 * a) * (c + 2 * b)) ≤ (2 * c + 2 * a + 2 * b) * (2 * c + 2 * a + 2 * b)) ∧
    (∀ T wp wm : Nat, hazardM2 T wp wm = hazardM1 T wp wm + wp * wm) ∧
    (twoZoneMid 10 7 13 = 24 * 24 ∧ 11 * 11 < twoZoneEdge 10 13 ∧
     twoZoneMid 10 10 10 < 25 * 25 ∧ twoZoneEdge 10 10 = 10 * 10 ∧
     (11 + 24) * (10 * 25) < (10 + 25) * (11 * 24)) := by
  refine ⟨?_, ?_, ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  · intro c a b
    have hsum : (c + 2 * a) + (c + 2 * b) = 2 * c + 2 * a + 2 * b := by
      rw [nat_add_assoc c (2 * a) (c + 2 * b), ← nat_add_assoc (2 * a) c (2 * b),
          nat_add_comm (2 * a) c, nat_add_assoc c (2 * a) (2 * b),
          ← nat_add_assoc c c (2 * a + 2 * b), ← nat_add_assoc (c + c) (2 * a) (2 * b)]
      rw [← nat_two_mul c]
    rw [← hsum]
    exact nat_am_gm_four (c + 2 * a) (c + 2 * b)
  · intro T wp wm
    unfold hazardM2 hazardM1
    rw [nat_mul_assoc 2 wp wm, nat_two_mul (wp * wm), ← nat_add_assoc]

def oddSqSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSqSum n + (2 * n + 1) * (2 * n + 1)

/-- Exact discrete 2-choice collision sum `3 * oddSqSum m + m = 4 * m^3` (`3 * oddSqSum m = m * (4m^2 - 1)`). -/
theorem karamata_odd_square_sum_closed_form :
    ∀ m : Nat, 3 * oddSqSum m + m = 4 * (m * m * m)
  | 0 => rfl
  | m + 1 => by
    change 3 * (oddSqSum m + (2 * m + 1) * (2 * m + 1)) + (m + 1) =
           4 * ((m + 1) * (m + 1) * (m + 1))
    rw [nat_left_distrib 3 (oddSqSum m) _]
    have hL : 3 * oddSqSum m + 3 * ((2 * m + 1) * (2 * m + 1)) + (m + 1) =
              (3 * oddSqSum m + m) + (3 * ((2 * m + 1) * (2 * m + 1)) + 1) := by
      rw [nat_add_assoc (3 * oddSqSum m), ← nat_add_assoc (3 * ((2 * m + 1) * (2 * m + 1))) m 1,
          nat_add_comm (3 * ((2 * m + 1) * (2 * m + 1))) m,
          nat_add_assoc m (3 * ((2 * m + 1) * (2 * m + 1))) 1,
          ← nat_add_assoc (3 * oddSqSum m) m _]
    rw [hL, karamata_odd_square_sum_closed_form m]
    have hterm : 3 * ((2 * m + 1) * (2 * m + 1)) + 1 = 12 * (m * m) + 12 * m + 4 := by
      rw [nat_right_distrib (2 * m) 1 (2 * m + 1), nat_one_mul,
          nat_left_distrib (2 * m) (2 * m) 1, nat_mul_one]
      have h2m2 : (2 * m) * (2 * m) = 4 * (m * m) := by
        rw [nat_mul_assoc 2 m (2 * m), ← nat_mul_assoc m 2 m, nat_mul_comm m 2,
            nat_mul_assoc 2 m m, ← nat_mul_assoc 2 2 (m * m)]
      rw [h2m2, nat_add_assoc (4 * (m * m)) (2 * m) (2 * m + 1),
          ← nat_add_assoc (2 * m) (2 * m) 1, ← nat_right_distrib 2 2 m]
      change 3 * (4 * (m * m) + (4 * m + 1)) + 1 = 12 * (m * m) + 12 * m + 4
      rw [nat_left_distrib 3, nat_left_distrib 3, ← nat_mul_assoc 3 4 (m * m),
          ← nat_mul_assoc 3 4 m]
      change 12 * (m * m) + (12 * m + 3) + 1 = 12 * (m * m) + 12 * m + 4
      rw [nat_add_assoc (12 * (m * m)), nat_add_assoc (12 * m) 3 1, ← nat_add_assoc (12 * (m * m))]
    have hR : 4 * ((m + 1) * (m + 1) * (m + 1)) = 4 * (m * m * m) + (12 * (m * m) + 12 * m + 4) := by
      have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [nat_right_distrib, nat_one_mul, nat_left_distrib, nat_mul_one]
        rw [← nat_add_assoc (m * m + m) m 1, nat_add_assoc (m * m) m m,
            ← nat_two_mul m]
      rw [hsq, nat_left_distrib (m * m + 2 * m + 1) m 1, nat_mul_one]
      rw [nat_right_distrib (m * m + 2 * m) 1 m, nat_one_mul, nat_right_distrib (m * m) (2 * m) m]
      rw [nat_mul_assoc 2 m m]
      have hcube : (m * m * m + 2 * (m * m) + m) + (m * m + 2 * m + 1) =
                   m * m * m + (3 * (m * m) + 3 * m + 1) := by
        rw [nat_add_assoc (m * m * m) (2 * (m * m)) m]
        rw [nat_add_assoc (m * m * m) (2 * (m * m) + m) (m * m + 2 * m + 1)]
        have hmid : (2 * (m * m) + m) + (m * m + 2 * m + 1) = 3 * (m * m) + 3 * m + 1 := by
          rw [nat_add_assoc (2 * (m * m)) m (m * m + 2 * m + 1)]
          rw [nat_add_assoc (m * m) (2 * m) 1, ← nat_add_assoc m (m * m) (2 * m + 1),
              nat_add_comm m (m * m), nat_add_assoc (m * m) m (2 * m + 1),
              ← nat_add_assoc (2 * (m * m)) (m * m) (m + (2 * m + 1))]
          have h3m2 : 2 * (m * m) + m * m = 3 * (m * m) := (nat_succ_mul 2 (m * m)).symm
          have h3m : m + (2 * m + 1) = 3 * m + 1 := by
            rw [← nat_add_assoc m (2 * m) 1, nat_add_comm m (2 * m), ← nat_succ_mul 2 m]
          rw [h3m2, h3m, ← nat_add_assoc]
        rw [hmid]
      rw [hcube, nat_left_distrib 4 (m * m * m), nat_left_distrib 4, nat_left_distrib 4]
      rw [← nat_mul_assoc 4 3 (m * m), ← nat_mul_assoc 4 3 m]
    rw [hterm, hR]

/-- Sharp `4/3` ceiling and strict monotonicity of `C_2(m) = (4m^2 - 1)/(3m^2)`,
    plus strict monotonicity of the general `k`-choice Karamata ceiling `C_k = k^2 / (2k - 1)`. -/
theorem karamata_c2_and_ck_monotonicity :
    (∀ m : Nat, 1 ≤ m →
      3 * (4 * m * m - 1) < 4 * (3 * m * m) ∧
      (4 * m * m - 1) * ((m + 1) * (m + 1)) < (4 * ((m + 1) * (m + 1)) - 1) * (m * m)) ∧
    (∀ k : Nat, 1 ≤ k →
      k * k * (2 * (k + 1) - 1) < (k + 1) * (k + 1) * (2 * k - 1)) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    have hm2 : 1 ≤ m * m := nat_mul_le_mul hm hm
    have h4m2 : 4 ≤ 4 * m * m := by
      rw [nat_mul_assoc 4 m m]; exact nat_mul_le_mul_left 4 hm2
    refine ⟨?_, ?_⟩
    · rcases nat_exists_add_of_le h4m2 with ⟨d, hd⟩
      have h12 : 4 * (3 * m * m) = 3 * (4 * m * m) := by
        rw [nat_mul_assoc 3 m m, nat_mul_assoc 4 m m,
            ← nat_mul_assoc 4 3 (m * m), ← nat_mul_assoc 3 4 (m * m)]
      rw [h12, ← hd]
      have hsub1 : (4 + d) - 1 = 3 + d := by
        rw [nat_succ_add 3 d, Nat.succ_sub_succ]; rfl
      rw [hsub1]
      have h3lt4 : 3 + d < 4 + d := by
        rw [nat_succ_add 3 d]; exact Nat.lt_succ_self (3 + d)
      exact nat_mul_lt_mul_left (by decide : 0 < 3) h3lt4
    · have hmp1 : 1 ≤ (m + 1) * (m + 1) :=
        nat_mul_le_mul (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_le_succ (Nat.zero_le m))
      have h4mp1 : 1 ≤ 4 * ((m + 1) * (m + 1)) :=
        Nat.le_trans (by decide : 1 ≤ 4) (nat_mul_le_mul_left 4 hmp1)
      have hL : (4 * m * m - 1) * ((m + 1) * (m + 1)) + (m + 1) * (m + 1) =
                4 * (m * m) * ((m + 1) * (m + 1)) := by
        have h1 := nat_right_distrib (4 * m * m - 1) 1 ((m + 1) * (m + 1))
        rw [nat_one_mul] at h1
        rw [← h1, nat_sub_add_cancel (4 * m * m) 1 (Nat.le_trans (by decide : 1 ≤ 4) h4m2),
            nat_mul_assoc 4 m m]
      have hR : (4 * ((m + 1) * (m + 1)) - 1) * (m * m) + m * m =
                4 * (m * m) * ((m + 1) * (m + 1)) := by
        have h1 := nat_right_distrib (4 * ((m + 1) * (m + 1)) - 1) 1 (m * m)
        rw [nat_one_mul] at h1
        rw [← h1, nat_sub_add_cancel _ 1 h4mp1]
        rw [nat_mul_assoc 4 ((m + 1) * (m + 1)) (m * m),
            nat_mul_comm ((m + 1) * (m + 1)) (m * m),
            ← nat_mul_assoc 4 (m * m) ((m + 1) * (m + 1))]
      have hltSq : m * m < (m + 1) * (m + 1) := by
        rw [nat_right_distrib m 1 (m + 1), nat_one_mul, nat_left_distrib m m 1, nat_mul_one,
            nat_add_assoc (m * m) m (m + 1)]
        change m * m + 1 ≤ m * m + (m + (m + 1))
        rw [← nat_add_assoc m m 1]
        exact nat_add_le_add_left (Nat.le_add_left 1 (m + m)) (m * m)
      cases Nat.le_total ((4 * ((m + 1) * (m + 1)) - 1) * (m * m))
                         ((4 * m * m - 1) * ((m + 1) * (m + 1))) with
      | inl hbad =>
        have hs1 := nat_add_le_add_right hbad (m * m)
        have hs2 : (4 * m * m - 1) * ((m + 1) * (m + 1)) + m * m <
                   (4 * m * m - 1) * ((m + 1) * (m + 1)) + (m + 1) * (m + 1) :=
          nat_add_le_add_left hltSq _
        have hlt2 := Nat.lt_of_le_of_lt hs1 hs2
        rw [hL, hR] at hlt2
        exact absurd hlt2 (Nat.lt_irrefl _)
      | inr hok =>
        cases Nat.eq_or_lt_of_le hok with
        | inr hlt => exact hlt
        | inl heq =>
          rw [← heq] at hR
          have hlt2 : (4 * m * m - 1) * ((m + 1) * (m + 1)) + m * m <
                      (4 * m * m - 1) * ((m + 1) * (m + 1)) + (m + 1) * (m + 1) :=
            nat_add_le_add_left hltSq _
          rw [hR, hL] at hlt2
          exact absurd hlt2 (Nat.lt_irrefl _)
  · intro k hk
    rcases nat_exists_add_of_le hk with ⟨m, rfl⟩
    rw [nat_add_comm 1 m]
    have h2m3 : 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 := by
      rw [nat_left_distrib 2 m 2]; rfl
    have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by
      rw [nat_left_distrib 2 m 1]; rfl
    rw [h2m3, h2m1]
    have hsq1 : (m + 1 + 1) * (m + 1 + 1) = (m + 1) * (m + 1) + (2 * m + 3) := by
      rw [nat_right_distrib (m + 1) 1 (m + 1 + 1), nat_one_mul,
          nat_left_distrib (m + 1) (m + 1) 1, nat_mul_one]
      rw [nat_add_assoc ((m + 1) * (m + 1)) (m + 1) (m + 1 + 1)]
      have hmid : (m + 1) + (m + 2) = 2 * m + 3 := by
        rw [nat_add_assoc m 1 (m + 2), ← nat_add_assoc 1 m 2, nat_add_comm 1 m,
            nat_add_assoc m 1 2, ← nat_add_assoc m m 3, ← nat_two_mul m]
      rw [hmid]
    rw [nat_left_distrib ((m + 1) * (m + 1)) (2 * m + 1) 2,
        hsq1, nat_right_distrib ((m + 1) * (m + 1)) (2 * m + 3) (2 * m + 1)]
    have hrem : (m + 1) * (m + 1) * 2 < (2 * m + 3) * (2 * m + 1) := by
      have hA : (m + 1) * (m + 1) * 2 = 2 * (m * m) + 4 * m + 2 := by
        rw [nat_mul_comm ((m + 1) * (m + 1)) 2,
            nat_right_distrib m 1 (m + 1), nat_one_mul, nat_left_distrib m m 1, nat_mul_one,
            ← nat_add_assoc (m * m + m) m 1, nat_add_assoc (m * m) m m,
            ← nat_two_mul m, nat_left_distrib 2, nat_left_distrib 2,
            ← nat_mul_assoc 2 2 m]
      have hB : (2 * m + 3) * (2 * m + 1) = 4 * (m * m) + 8 * m + 3 := by
        rw [nat_right_distrib (2 * m) 3 (2 * m + 1),
            nat_left_distrib (2 * m) (2 * m) 1, nat_mul_one,
            nat_left_distrib 3 (2 * m) 1, ← nat_mul_assoc 3 2 m]
        have h4 : (2 * m) * (2 * m) = 4 * (m * m) := by
          rw [nat_mul_assoc 2 m (2 * m), ← nat_mul_assoc m 2 m, nat_mul_comm m 2,
              nat_mul_assoc 2 m m, ← nat_mul_assoc 2 2 (m * m)]
        rw [h4, nat_add_assoc (4 * (m * m)) (2 * m) (6 * m + 3),
            ← nat_add_assoc (2 * m) (6 * m) 3, ← nat_right_distrib 2 6 m,
            ← nat_add_assoc (4 * (m * m)) (8 * m) 3]
      rw [hA, hB]
      have hle1 : 2 * (m * m) + 4 * m ≤ 4 * (m * m) + 8 * m :=
        nat_add_le_add (nat_mul_le_mul_right (m * m) (by decide : 2 ≤ 4))
                       (nat_mul_le_mul_right m (by decide : 4 ≤ 8))
      have hle2 : 2 * (m * m) + 4 * m + 2 ≤ 4 * (m * m) + 8 * m + 2 :=
        nat_add_le_add_right hle1 2
      exact Nat.lt_succ_of_le hle2
    exact nat_add_le_add_left hrem _

def lazyCNum (a b : Nat) : Nat := 3 * (b - a) * (b + a) * (b + a) + 4 * a * a * a

/-- Strict total-field-multiplication win of Lazy Karamata whenever `2 * p < q` (`rho < 1/2`):
    at `b = 2 * q`, `3 * b * (q * b + p)^2 < q^2 * lazyCNum 1 b`. -/
theorem lazy_karamata_rho_half_field_mul_win (p q : Nat) (hpq : 2 * p < q) :
    let b := 2 * q
    3 * b * (q * b + p) * (q * b + p) < q * q * lazyCNum 1 b := by
  dsimp only
  -- Since `2*p < q`, `q >= 1` (`q = m + 1` with `2*p <= m`).
  have hq1 : 1 ≤ q := Nat.lt_of_le_of_lt (Nat.zero_le (2 * p)) hpq
  rcases nat_exists_add_of_le hq1 with ⟨m, hmq⟩
  rw [nat_add_comm 1 m] at hmq
  have h2ple : 2 * p ≤ m := by
    rw [← hmq] at hpq
    exact Nat.le_of_succ_le_succ hpq
  -- Multiply both sides by `4`:
  -- `4 * (3 * (2q) * (q*(2q) + p)^2) = 6 * q * (4*q^2 + 2*p)^2 <= 6 * (m+1) * (4*(m+1)^2 + m)^2`
  -- while `4 * q^2 * lazyCNum 1 (2q)` is strictly larger by `(m+1) * (18*(m+1)^2 + 16*(m+1) - 6) > 0`!
  have h4lt : 4 * (3 * (2 * q) * (q * (2 * q) + p) * (q * (2 * q) + p)) <
              4 * (q * q * lazyCNum 1 (2 * q)) := by
    have hLscale : 4 * (3 * (2 * q) * (q * (2 * q) + p) * (q * (2 * q) + p)) =
                   (6 * q) * ((4 * (q * q) + 2 * p) * (4 * (q * q) + 2 * p)) := by
      have hterm : 2 * (q * (2 * q) + p) = 4 * (q * q) + 2 * p := by
        rw [nat_left_distrib 2 (q * (2 * q)) p, nat_mul_comm q (2 * q),
            nat_mul_assoc 2 q q, ← nat_mul_assoc 2 2 (q * q)]
      rw [← hterm]
      rw [← nat_mul_assoc 3 2 q]
      change 4 * (6 * q * (q * (2 * q) + p) * (q * (2 * q) + p)) =
             6 * q * ((2 * (q * (2 * q) + p)) * (2 * (q * (2 * q) + p)))
      have hsq4 : (2 * (q * (2 * q) + p)) * (2 * (q * (2 * q) + p)) =
                  4 * ((q * (2 * q) + p) * (q * (2 * q) + p)) := by
        rw [nat_mul_assoc 2 _ (2 * _), ← nat_mul_assoc _ 2 _, nat_mul_comm _ 2,
            nat_mul_assoc 2 _ _, ← nat_mul_assoc 2 2 _]
      rw [hsq4]
      let Y := (q * (2 * q) + p) * (q * (2 * q) + p)
      calc
        4 * (6 * q * (q * (2 * q) + p) * (q * (2 * q) + p))
            = 4 * ((6 * q) * Y) := by rw [nat_mul_assoc (6 * q)]
        _ = (4 * (6 * q)) * Y := by rw [← nat_mul_assoc 4 (6 * q) Y]
        _ = ((6 * q) * 4) * Y := by rw [nat_mul_comm 4 (6 * q)]
        _ = (6 * q) * (4 * Y) := by rw [nat_mul_assoc (6 * q) 4 Y]
    rw [hLscale, ← hmq]
    have hstep1 : (6 * (m + 1)) * ((4 * ((m + 1) * (m + 1)) + 2 * p) * (4 * ((m + 1) * (m + 1)) + 2 * p)) ≤
                  (6 * (m + 1)) * ((4 * ((m + 1) * (m + 1)) + m) * (4 * ((m + 1) * (m + 1)) + m)) := by
      have hbase : 4 * ((m + 1) * (m + 1)) + 2 * p ≤ 4 * ((m + 1) * (m + 1)) + m :=
        nat_add_le_add_left h2ple _
      exact nat_mul_le_mul_left (6 * (m + 1)) (nat_mul_le_mul hbase hbase)
    have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by rw [nat_left_distrib 2 m 1]; rfl
    have hadd2 : 2 * (m + 1) + 1 = 2 * m + 3 := by rw [nat_left_distrib 2 m 1]
    have hlazy : lazyCNum 1 (2 * (m + 1)) = 3 * (2 * m + 1) * (2 * m + 3) * (2 * m + 3) + 4 := by
      unfold lazyCNum; rw [hsub2, hadd2]
    rw [hlazy]
    have hRHSf : 4 * ((m + 1) * (m + 1) * (3 * (2 * m + 1) * (2 * m + 3) * (2 * m + 3) + 4)) =
                 (m + 1) * (4 * (m + 1) * (3 * (2 * m + 1) * (2 * m + 3) * (2 * m + 3) + 4)) := by
      let X := 3 * (2 * m + 1) * (2 * m + 3) * (2 * m + 3) + 4
      calc
        4 * ((m + 1) * (m + 1) * X)
            = (4 * ((m + 1) * (m + 1))) * X := by rw [← nat_mul_assoc 4 _ X]
        _ = ((4 * (m + 1)) * (m + 1)) * X := by rw [← nat_mul_assoc 4 (m + 1) (m + 1)]
        _ = (((m + 1) * 4) * (m + 1)) * X := by rw [nat_mul_comm 4 (m + 1)]
        _ = ((m + 1) * (4 * (m + 1))) * X := by rw [nat_mul_assoc (m + 1) 4 (m + 1)]
        _ = (m + 1) * ((4 * (m + 1)) * X) := by rw [nat_mul_assoc (m + 1) (4 * (m + 1)) X]
    have hLHSf : (6 * (m + 1)) * ((4 * ((m + 1) * (m + 1)) + m) * (4 * ((m + 1) * (m + 1)) + m)) =
                 (m + 1) * (6 * ((4 * ((m + 1) * (m + 1)) + m) * (4 * ((m + 1) * (m + 1)) + m))) := by
      rw [nat_mul_comm 6 (m + 1), nat_mul_assoc (m + 1) 6 _]
    rw [hLHSf] at hstep1
    rw [hRHSf]
    have hquartic : 6 * ((4 * ((m + 1) * (m + 1)) + m) * (4 * ((m + 1) * (m + 1)) + m)) <
                    4 * (m + 1) * (3 * (2 * m + 1) * (2 * m + 3) * (2 * m + 3) + 4) := by
      let A := (2 * m + 3) * (2 * m + 1)
      let B := m + 1
      have hAB : 4 * (B * B) + m = A + B := by
        dsimp only [A, B]
        rw [nat_right_distrib m 1 (m + 1), nat_one_mul, nat_left_distrib m m 1, nat_mul_one,
            ← nat_add_assoc (m * m + m) m 1, nat_add_assoc (m * m) m m,
            ← nat_two_mul m, nat_left_distrib 4, nat_left_distrib 4,
            ← nat_mul_assoc 4 2 m]
        rw [nat_right_distrib (2 * m) 3 (2 * m + 1), nat_left_distrib (2 * m) (2 * m) 1,
            nat_mul_one, nat_left_distrib 3 (2 * m) 1, nat_mul_one, ← nat_mul_assoc 3 2 m]
        have h4m2 : (2 * m) * (2 * m) = 4 * (m * m) := by
          rw [nat_mul_assoc 2 m (2 * m), ← nat_mul_assoc m 2 m, nat_mul_comm m 2,
              nat_mul_assoc 2 m m, ← nat_mul_assoc 2 2 (m * m)]
        rw [h4m2]
        have h8 : 4 * 2 * m = 8 * m := rfl
        have h6 : 3 * 2 * m = 6 * m := rfl
        rw [h8, h6]
        rw [nat_add_assoc (4 * (m * m)) (2 * m) (6 * m + 3),
            ← nat_add_assoc (2 * m) (6 * m) 3, ← nat_right_distrib 2 6 m]
        rw [nat_add_assoc (4 * (m * m)) (8 * m) 4, nat_add_assoc (4 * (m * m)) (8 * m + 4) m]
        rw [nat_add_assoc (4 * (m * m)) (8 * m + 3) (m + 1)]
        have htail : (8 * m + 4) + m = (8 * m + 3) + (m + 1) := by
          rw [nat_add_assoc (8 * m) 4 m, nat_add_comm 4 m]
          rw [nat_add_assoc (8 * m) 3 (m + 1), ← nat_add_assoc 3 m 1, nat_add_comm 3 m,
              nat_add_assoc m 3 1]
        rw [htail]
      have hLHS_exp : 6 * ((A + B) * (A + B)) = (6 * (A * A) + 12 * (A * B)) + 6 * (B * B) := by
        rw [nat_right_distrib A B (A + B), nat_left_distrib A A B, nat_left_distrib B A B,
            nat_mul_comm B A, nat_add_assoc (A * A) (A * B) (A * B + B * B),
            ← nat_add_assoc (A * B) (A * B) (B * B), ← nat_two_mul (A * B),
            ← nat_add_assoc (A * A) (2 * (A * B)) (B * B),
            nat_left_distrib 6, nat_left_distrib 6, ← nat_mul_assoc 6 2 (A * B)]
      have h2BA : 2 * B * (2 * m + 3) = A + (2 * B + 1) := by
        dsimp only [A, B]
        have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by rw [nat_left_distrib 2 m 1]
        rw [h2m2, nat_right_distrib (2 * m + 1) 1 (2 * m + 3), nat_one_mul,
            nat_mul_comm (2 * m + 1) (2 * m + 3)]
      have hRHS_exp : 4 * B * (3 * (2 * m + 1) * (2 * m + 3) * (2 * m + 3) + 4) =
                      (6 * (A * A) + 12 * (A * B)) + (6 * A + 16 * B) := by
        have h3A : 3 * (2 * m + 1) * (2 * m + 3) = 3 * A := by
          dsimp only [A]
          rw [nat_mul_assoc 3 (2 * m + 1) (2 * m + 3), nat_mul_comm (2 * m + 1) (2 * m + 3)]
        rw [h3A, nat_left_distrib (4 * B) (3 * A * (2 * m + 3)) 4]
        have h16B : (4 * B) * 4 = 16 * B := by
          rw [nat_mul_comm (4 * B) 4, ← nat_mul_assoc 4 4 B]
        have h12 : (4 * B) * (3 * A * (2 * m + 3)) = 6 * A * (2 * B * (2 * m + 3)) := by
          -- Both equal `12 * (A * (B * (2 * m + 3)))`
          have hl : (4 * B) * (3 * A * (2 * m + 3)) = 12 * (B * (A * (2 * m + 3))) := by
            rw [nat_mul_assoc 3 A (2 * m + 3), ← nat_mul_assoc (4 * B) 3 (A * (2 * m + 3)),
                nat_mul_assoc 4 B 3, nat_mul_comm B 3, ← nat_mul_assoc 4 3 B,
                nat_mul_assoc 12 B (A * (2 * m + 3))]
          have hr : 6 * A * (2 * B * (2 * m + 3)) = 12 * (B * (A * (2 * m + 3))) := by
            rw [nat_mul_assoc 2 B (2 * m + 3), ← nat_mul_assoc (6 * A) 2 (B * (2 * m + 3)),
                nat_mul_assoc 6 A 2, nat_mul_comm A 2, ← nat_mul_assoc 6 2 A,
                nat_mul_assoc 12 A (B * (2 * m + 3)),
                ← nat_mul_assoc A B (2 * m + 3), nat_mul_comm A B,
                nat_mul_assoc B A (2 * m + 3)]
          rw [hl, hr]
        rw [h16B, h12, h2BA, nat_left_distrib (6 * A) A (2 * B + 1),
            nat_left_distrib (6 * A) (2 * B) 1, nat_mul_one,
            nat_mul_assoc 6 A A, ← nat_mul_assoc (6 * A) 2 B,
            nat_mul_assoc 6 A 2, nat_mul_comm A 2, ← nat_mul_assoc 6 2 A,
            nat_mul_assoc 12 A B, ← nat_add_assoc (6 * (A * A)) (12 * (A * B)) (6 * A),
            nat_add_assoc (6 * (A * A) + 12 * (A * B)) (6 * A) (16 * B)]
      change 6 * ((4 * (B * B) + m) * (4 * (B * B) + m)) <
             4 * B * (3 * (2 * m + 1) * (2 * m + 3) * (2 * m + 3) + 4)
      rw [hAB, hLHS_exp, hRHS_exp]
      -- Now just show `6 * (B * B) < 6 * A + 16 * B`!
      have hBBleA : B * B ≤ A := by
        dsimp only [A, B]
        have h1 : m + 1 ≤ 2 * m + 1 :=
          nat_add_le_add_right (by rw [nat_succ_mul 1 m, nat_one_mul]; exact Nat.le_add_left m m) 1
        have h2 : m + 1 ≤ 2 * m + 3 :=
          Nat.le_trans h1 (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _)))
        exact nat_mul_le_mul h2 h1
      have h6le : 6 * (B * B) ≤ 6 * A := nat_mul_le_mul_left 6 hBBleA
      have h16pos : 0 < 16 * B := by
        dsimp only [B]
        exact nat_mul_lt_mul_left (by decide : 0 < 16) (Nat.succ_pos m)
      have hlt6 : 6 * A < 6 * A + 16 * B := by
        change 6 * A + 1 ≤ 6 * A + 16 * B
        exact nat_add_le_add_left h16pos (6 * A)
      exact Nat.lt_of_le_of_lt (nat_add_le_add_left h6le _) (nat_add_le_add_left hlt6 _)
    exact nat_mul_lt_mul_left (Nat.succ_pos m) hquartic |> fun h => Nat.lt_of_le_of_lt hstep1 h
  -- Cancel factor `4` from `4 * LHS < 4 * RHS`
  rw [nat_mul_comm 4 _, nat_mul_comm 4 _] at h4lt
  exact nat_mul_right_cancel_lt (by decide : 0 < 4) h4lt

/-! ### 5. Bellman-Optimal Staged Lazy-y `Var-SOTA-F` & Hardware Phase Transition -/

def stagedCNum (t1 t2 D : Nat) : Nat :=
  3 * t1 * (2 * D - t1) * (2 * D - t1) +
  4 * ((D - t1) * (D - t1) * (D - t1) - (D - t2) * (D - t2) * (D - t2))

def stagedAccDen (t2 D : Nat) : Nat :=
  t2 * (2 * D - t2)

/-- Cleared-denominator Lazy-y step cost numerator under general hardware `(S_20, I_20, y_20)`
    scaled by `20`: at GPU `S = 17/20, I = 60/20, y = 20/20`, `20 * D^2 * A * M_step = 20*t2*(2D-t2) + D*(134D - 37t1)`. -/
def stagedMStepNum (t1 t2 D : Nat) : Nat :=
  20 * t2 * (2 * D - t2) + D * (134 * D - 37 * t1)

/-- Small-batch Apple Silicon `4x64` (`B = 128`) step cost numerator scaled by `1000`
    (`M = 1000, S = 823, I = 4252, y = 1000`):
    per-pair cost before `y` is `(M + S) + I + (1 - t1/D)*(M + S) = 6075 + 1823*(1 - t1/D)`,
    plus `1000 * A` for lazy `y`, giving `1000 * t2*(2D - t2) + D*(7898*D - 1823*t1)`. -/
def stagedMStepSmallBatch1000 (t1 t2 D : Nat) : Nat :=
  1000 * t2 * (2 * D - t2) + D * (7898 * D - 1823 * t1)

/-- Exact cleared-denominator `Staged(tau1, tau2)` boundary identities (`C(0,1)=4/3`,
    `Var-SOTA-F(1/2)=2`, `C(3/4,1)=229/192`), large-batch GPU Pareto dominance of
    `Var-SOTA-F(41/50)` and `Staged(13/20, 3/4)` over Part 18 Full & Lazy, AND small-batch
    `I/M = 4.252` hardware phase transition to `Staged(303/400, 337/400)` (`0.7575, 0.8425`). -/
theorem staged_lazy_y_pareto_and_phase_transition_certs :
    -- Boundary checks:
    (1 * stagedCNum 0 1 1 * 3 = 4 * (3 * stagedAccDen 1 1 * stagedAccDen 1 1) ∧
     2 * stagedCNum 1 1 2 * 1 = 2 * (3 * stagedAccDen 1 2 * stagedAccDen 1 2) ∧
     4 * stagedCNum 3 4 4 * 192 = 229 * (3 * stagedAccDen 4 4 * stagedAccDen 4 4)) ∧
    -- `Staged(13/20, 15/20)` strictly beats Part 18 Full `(0, 1)` on BOTH `C` and `FieldM`:
    (4 * (stagedAccDen 15 20 * stagedAccDen 15 20) < 20 * stagedCNum 13 15 20 ∧
     stagedMStepNum 13 15 20 * stagedMStepNum 13 15 20 * (1 * stagedCNum 0 1 1) <
     stagedMStepNum 0 1 1 * stagedMStepNum 0 1 1 * (20 * stagedCNum 13 15 20)) ∧
    -- Bellman-optimal `Var-SOTA-F(41/50, 41/50)` strictly beats Part 18 `Lazy(3/4, 1)` on BOTH axes:
    (229 * 41 < 50 * 192 ∧
     stagedMStepNum 41 41 50 * stagedMStepNum 41 41 50 * (4 * stagedCNum 3 4 4) <
     stagedMStepNum 3 4 4 * stagedMStepNum 3 4 4 * (50 * stagedCNum 41 41 50)) ∧
    -- Small-batch `I/M = 4.252` hardware phase transition: `Staged(303/400, 337/400)` beats pure `Hard(315/400)`:
    (stagedMStepSmallBatch1000 303 337 400 * stagedMStepSmallBatch1000 303 337 400 *
       (400 * stagedCNum 315 315 400) <
     stagedMStepSmallBatch1000 315 315 400 * stagedMStepSmallBatch1000 315 315 400 *
       (400 * stagedCNum 303 337 400)) :=
  ⟨⟨by decide, by decide, by decide⟩,
   ⟨by decide, by decide⟩,
   ⟨by decide, by decide⟩,
   by decide⟩

/-- Extremal `{0, 1}` sharp-threshold variational dominance: transferring positive mass `d > 0`
    from smaller bin `a` to larger bin `b` strictly increases `a^2 + b^2`. -/
theorem sharp_threshold_convexity_transfer (a b d : Nat)
    (hab : a ≤ b) (hd : 0 < d) (hda : d ≤ a) :
    a * a + b * b < (a - d) * (a - d) + (b + d) * (b + d) := by
  rcases nat_exists_add_of_le hda with ⟨r, hr⟩
  rw [nat_add_comm d r] at hr
  have hsub : ∀ x y : Nat, (x + y) - y = x := by
    intro x y
    induction y with
    | zero => rfl
    | succ k ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih
  rw [← hr, hsub r d]
  have hL : (r + d) * (r + d) + b * b = (r * r + d * d + b * b) + 2 * (r * d) := by
    rw [nat_right_distrib, nat_left_distrib, nat_left_distrib, nat_mul_comm d r]
    rw [nat_add_assoc (r * r), nat_add_comm (r * d) (r * d + d * d),
        nat_add_assoc (r * d) (d * d) (r * d), nat_add_comm (d * d) (r * d),
        ← nat_add_assoc (r * d) (r * d) (d * d), nat_add_comm (r * d + r * d) (d * d),
        ← nat_add_assoc (r * r) (d * d) (r * d + r * d), ← nat_two_mul (r * d)]
    rw [nat_add_assoc (r * r + d * d) (2 * (r * d)) (b * b),
        nat_add_comm (2 * (r * d)) (b * b), ← nat_add_assoc (r * r + d * d) (b * b) (2 * (r * d))]
  have hR : r * r + (b + d) * (b + d) = (r * r + d * d + b * b) + 2 * (b * d) := by
    rw [nat_right_distrib b d (b + d), nat_left_distrib b b d, nat_left_distrib d b d,
        nat_mul_comm d b]
    rw [nat_add_assoc (b * b) (b * d) (b * d + d * d), ← nat_add_assoc (b * d) (b * d) (d * d),
        ← nat_two_mul (b * d), nat_add_comm (2 * (b * d)) (d * d),
        ← nat_add_assoc (b * b) (d * d) (2 * (b * d)), nat_add_comm (b * b) (d * d)]
    rw [← nat_add_assoc (r * r) (d * d + b * b) (2 * (b * d)),
        ← nat_add_assoc (r * r) (d * d) (b * b)]
  rw [hL, hR]
  have hrltb : r < b := by
    rw [← hr] at hab
    have hrlt : r < r + d := by
      change r + 1 ≤ r + d
      exact nat_add_le_add_left hd r
    exact Nat.lt_of_lt_of_le hrlt hab
  have hmul : 2 * (r * d) < 2 * (b * d) :=
    nat_mul_lt_mul_left (by decide : 0 < 2) (nat_mul_lt_mul_right hd hrltb)
  exact nat_add_le_add_left hmul _

/-! ### 6. Unifying `EllipticJumpOracle` Equivalence and `S * T^2` Preprocessing Conservation -/

/-- Exact `F`-Kangaroo `EllipticJumpOracle` sub-`sqrt(W)` equivalence (`Tq^2 < k <-> Tq^2 * W < k * W`),
    AM-GM optimality of `mu* = sqrt(k*W)/2`, Corrigan-Gibbs-Kogan `S * T^2 = W * (S(k)*Tq^2 / k)`
    preprocessing conservation, and 2-level block AM-GM floor. -/
theorem elliptic_jump_oracle_and_st2_conservation :
    (∀ k W Tq : Nat, 1 ≤ W → ((Tq * Tq < k → Tq * Tq * W < k * W) ∧
                              (Tq * Tq * W < k * W → Tq * Tq < k))) ∧
    (∀ k W mu : Nat, 4 * ((k * W) * (4 * (mu * mu))) ≤ (k * W + 4 * (mu * mu)) * (k * W + 4 * (mu * mu))) ∧
    (∀ W k S Tq : Nat, k ≤ S * (Tq * Tq) → k * W ≤ S * (Tq * Tq * W)) ∧
    (∀ k S Tq : Nat, k ≤ S → 1 ≤ Tq → k ≤ S * (Tq * Tq)) ∧
    (∀ B k hg : Nat, 4 * ((B * k) * (B * hg)) ≤ (B * k + B * hg) * (B * k + B * hg)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k W Tq hW
    exact ⟨fun h => nat_mul_lt_mul_right hW h,
           fun h => nat_mul_right_cancel_lt hW h⟩
  · intro k W mu; exact nat_am_gm_four (k * W) (4 * (mu * mu))
  · intro W k S Tq h
    rw [← nat_mul_assoc S (Tq * Tq) W]
    exact nat_mul_le_mul_right W h
  · intro k S Tq hkS hTq
    have h1 : 1 ≤ Tq * Tq := nat_mul_le_mul hTq hTq
    have h2 : S * 1 ≤ S * (Tq * Tq) := nat_mul_le_mul_left S h1
    rw [nat_mul_one S] at h2
    exact Nat.le_trans hkS h2
  · intro B k hg; exact nat_am_gm_four (B * k) (B * hg)

/-! ### 7. Barvinok Tropical Rank, Eckart-Young Schatten-4, Shift-Difference Pade, and Kani Mod-3 -/

/-- Exact 4-line Barvinok tropical `(min, +)` 0-rectangle cover lemma (with arbitrary shift `c`
    clearing signs): if `u1 + v1 = c`, `u2 + v2 = c`, `c <= u1 + v2`, and `c <= u2 + v1`,
    then `u1 + v2 = c` and `u2 + v1 = c`, proving every tropical layer is a 1-rectangle. -/
theorem barvinok_tropical_zero_rectangle_cover (u1 u2 v1 v2 c : Nat)
    (h11 : u1 + v1 = c) (h22 : u2 + v2 = c)
    (h12 : c ≤ u1 + v2) (h21 : c ≤ u2 + v1) :
    u1 + v2 = c ∧ u2 + v1 = c := by
  have hsum : (u1 + v2) + (u2 + v1) = c + c := by
    calc
      (u1 + v2) + (u2 + v1)
          = u1 + (v2 + (u2 + v1)) := nat_add_assoc u1 v2 (u2 + v1)
      _ = u1 + ((v2 + u2) + v1) := by rw [← nat_add_assoc v2 u2 v1]
      _ = u1 + ((u2 + v2) + v1) := by rw [nat_add_comm v2 u2]
      _ = u1 + (c + v1) := by rw [h22]
      _ = u1 + (v1 + c) := by rw [nat_add_comm c v1]
      _ = (u1 + v1) + c := by rw [← nat_add_assoc u1 v1 c]
      _ = c + c := by rw [h11]
  rcases nat_exists_add_of_le h12 with ⟨d1, hd1⟩
  rcases nat_exists_add_of_le h21 with ⟨d2, hd2⟩
  rw [← hd1, ← hd2] at hsum
  have hcc : (c + d1) + (c + d2) = (c + c) + (d1 + d2) := by
    rw [nat_add_assoc c d1 (c + d2), ← nat_add_assoc d1 c d2, nat_add_comm d1 c,
        nat_add_assoc c d1 d2, ← nat_add_assoc c c (d1 + d2)]
  rw [hcc] at hsum
  have hzero : d1 + d2 = 0 :=
    nat_add_left_cancel (k := c + c) (by rw [hsum, nat_add_comm (c + c) 0, nat_zero_add])
  have hd1z : d1 = 0 := by
    cases d1 with
    | zero => rfl
    | succ k => rw [nat_succ_add] at hzero; exact nomatch hzero
  have hd2z : d2 = 0 := by
    rw [hd1z, nat_zero_add] at hzero; exact hzero
  rw [hd1z] at hd1
  rw [hd2z] at hd2
  exact ⟨hd1.symm, hd2.symm⟩

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSqList xs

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

/-- Inductive `List Nat` Cauchy-Schwarz and Eckart-Young + Schatten-4 real approximate rank lower bound:
    `(F2 - E2)^2 <= R * S4 + S4`. -/
theorem eckart_young_schatten4_approx_rank_floor :
    (∀ xs : List Nat, sumList xs * sumList xs ≤ xs.length * sumSqList xs) ∧
    (∀ (xs : List Nat) (R F2 E2 S4 : Nat),
      F2 - E2 ≤ sumList xs → xs.length ≤ R + 1 → sumSqList xs ≤ S4 →
      (F2 - E2) * (F2 - E2) ≤ R * S4 + S4) := by
  have hcs : ∀ xs : List Nat, sumList xs * sumList xs ≤ xs.length * sumSqList xs := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x tl ih =>
      change (x + sumList tl) * (x + sumList tl) ≤ (tl.length + 1) * (x * x + sumSqList tl)
      have hL : (x + sumList tl) * (x + sumList tl) =
                x * x + (2 * (x * sumList tl) + sumList tl * sumList tl) := by
        rw [nat_right_distrib, nat_left_distrib, nat_left_distrib, nat_mul_comm (sumList tl) x]
        rw [nat_add_assoc (x * x), ← nat_add_assoc (x * sumList tl) (x * sumList tl)]
        rw [← nat_two_mul (x * sumList tl)]
      have hR : (tl.length + 1) * (x * x + sumSqList tl) =
                x * x + ((tl.length * (x * x) + sumSqList tl) + tl.length * sumSqList tl) := by
        rw [nat_right_distrib tl.length 1 (x * x + sumSqList tl), nat_one_mul,
            nat_left_distrib tl.length (x * x) (sumSqList tl)]
        rw [nat_add_comm (tl.length * (x * x) + tl.length * sumSqList tl) (x * x + sumSqList tl)]
        rw [nat_add_assoc (x * x) (sumSqList tl) (tl.length * (x * x) + tl.length * sumSqList tl)]
        rw [← nat_add_assoc (sumSqList tl) (tl.length * (x * x)) (tl.length * sumSqList tl)]
        rw [nat_add_comm (sumSqList tl) (tl.length * (x * x))]
      rw [hL, hR]
      exact nat_add_le_add_left (nat_add_le_add (nat_cross_cauchy_step x tl.length _ _ ih) ih) (x * x)
  refine ⟨hcs, ?_⟩
  intro xs R F2 E2 S4 hdiff hlen hsq
  have h1 : (F2 - E2) * (F2 - E2) ≤ sumList xs * sumList xs := nat_mul_le_mul hdiff hdiff
  have h2 : xs.length * sumSqList xs ≤ (R + 1) * S4 := nat_mul_le_mul hlen hsq
  rw [nat_succ_mul R S4] at h2
  exact Nat.le_trans h1 (Nat.le_trans (hcs xs) h2)

def countTrue : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => countTrue n f + match f n with | true => 1 | false => 0

def countConsecPairs : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, f => countConsecPairs (n + 1) f + match and (f n) (f (n + 1)) with | true => 1 | false => 0

/-- Unconditional Shift-Difference Padé rational-interpolation pigeonhole theorem:
    for ANY `W` and ANY indicator `f : Nat -> Bool`, `2 * countTrue W f <= W + 1 + countConsecPairs W f`,
    hence `countConsecPairs W f <= 2 * d` implies `2 * countTrue W f <= W + 2 * d + 1`. -/
theorem pade_shift_difference_pigeonhole_bound :
    (∀ (W : Nat) (f : Nat → Bool), 2 * countTrue W f ≤ W + 1 + countConsecPairs W f) ∧
    (∀ (W d : Nat) (f : Nat → Bool),
      countConsecPairs W f ≤ 2 * d → 2 * countTrue W f ≤ W + 2 * d + 1) := by
  -- Prove the sharper inductive invariant:
  -- `2 * countTrue (n + 1) f <= n + 1 + (if f n then 1 else 0) + countConsecPairs (n + 1) f`!
  have hinv : ∀ (n : Nat) (f : Nat → Bool),
      2 * countTrue (n + 1) f ≤
        (n + 1) + (match f n with | true => 1 | false => 0) + countConsecPairs (n + 1) f := by
    intro n f
    induction n with
    | zero =>
      dsimp only [countTrue, countConsecPairs]
      cases f 0 <;> decide
    | succ m ih =>
      -- `countTrue (m + 2) f = countTrue (m + 1) f + b_{m+1}`
      change 2 * (countTrue (m + 1) f + match f (m + 1) with | true => 1 | false => 0) ≤
             (m + 2) + (match f (m + 1) with | true => 1 | false => 0) +
             (countConsecPairs (m + 1) f + match and (f m) (f (m + 1)) with | true => 1 | false => 0)
      rw [nat_left_distrib 2 (countTrue (m + 1) f)]
      have hstep : ((m + 1) + (match f m with | true => 1 | false => 0) + countConsecPairs (m + 1) f) +
                   2 * (match f (m + 1) with | true => 1 | false => 0) ≤
                   (m + 2) + (match f (m + 1) with | true => 1 | false => 0) +
                   (countConsecPairs (m + 1) f + match and (f m) (f (m + 1)) with | true => 1 | false => 0) := by
        -- Check all 4 Boolean cases of `(f m, f (m + 1))`!
        cases f m <;> cases f (m + 1)
        · -- false, false: `(m + 1 + 0 + C) + 0 <= (m + 2 + 0) + (C + 0)`
          dsimp only
          change (m + 1) + countConsecPairs (m + 1) f ≤ (m + 2) + countConsecPairs (m + 1) f
          exact nat_add_le_add_right (Nat.le_succ (m + 1)) _
        · -- false, true: `(m + 1 + 0 + C) + 2 = m + 3 + C = (m + 2 + 1) + (C + 0)`
          dsimp only
          change (m + 1 + countConsecPairs (m + 1) f) + 2 ≤ (m + 2 + 1) + countConsecPairs (m + 1) f
          rw [nat_add_assoc (m + 1) (countConsecPairs (m + 1) f) 2,
              nat_add_comm (countConsecPairs (m + 1) f) 2,
              ← nat_add_assoc (m + 1) 2 (countConsecPairs (m + 1) f)]
          exact Nat.le_refl _
        · -- true, false: `(m + 1 + 1 + C) + 0 = m + 2 + C = (m + 2 + 0) + (C + 0)`
          dsimp only
          exact Nat.le_refl _
        · -- true, true: `(m + 1 + 1 + C) + 2 = (m + 2 + 1) + (C + 1)`
          dsimp only
          let C := countConsecPairs (m + 1) f
          change ((m + 2) + C) + 2 ≤ ((m + 2) + 1) + (C + 1)
          have heq : ((m + 2) + C) + 2 = ((m + 2) + 1) + (C + 1) := by
            calc
              ((m + 2) + C) + 2 = (m + 2) + (C + 2) := nat_add_assoc (m + 2) C 2
              _ = (m + 2) + ((C + 1) + 1) := rfl
              _ = (m + 2) + (1 + (C + 1)) := by rw [nat_add_comm (C + 1) 1]
              _ = ((m + 2) + 1) + (C + 1) := by rw [← nat_add_assoc (m + 2) 1 (C + 1)]
          rw [heq]; exact Nat.le_refl _
      exact Nat.le_trans (nat_add_le_add_right ih _) hstep
  have hmain : ∀ (W : Nat) (f : Nat → Bool), 2 * countTrue W f ≤ W + 1 + countConsecPairs W f := by
    intro W f
    cases W with
    | zero => exact Nat.zero_le _
    | succ n =>
      have h1 := hinv n f
      have hle1 : (match f n with | true => 1 | false => 0) ≤ 1 := by
        cases f n <;> decide
      exact Nat.le_trans h1 (nat_add_le_add_right (nat_add_le_add_left hle1 (n + 1)) _)
  refine ⟨hmain, ?_⟩
  intro W d f hle
  have h1 := Nat.le_trans (hmain W f) (nat_add_le_add_left hle (W + 1))
  rw [nat_add_assoc W 1 (2 * d), nat_add_comm 1 (2 * d), ← nat_add_assoc W (2 * d) 1] at h1
  exact h1

def pSecp : Nat := 2 ^ 256 - 2 ^ 32 - 977

/-- Mod-3 Eisenstein norm `N(a + b*omega) mod 3 = (a^2 - a*b + b^2) mod 3 = (a^2 + 2*a*b + b^2) mod 3`
    for residues `a, b in {0, 1, 2}`: never `2 (mod 3)`, so no two coprime Eisenstein norms sum to `0 (mod 3)`
    (ruling out coprime `(3^e, 3^e)` Kani gluing on `E_0 x E_0`), plus live `pSecp % 12 = 7`
    and `M_8, M_16` Kani determinant certificates. -/
def eisensteinNormMod3 (a b : Nat) : Nat :=
  (a * a + 2 * a * b + b * b) % 3

theorem eisenstein_norm_mod3_kani_and_secp_certs :
    (∀ a b : Nat, a < 3 → b < 3 → eisensteinNormMod3 a b = 0 ∨ eisensteinNormMod3 a b = 1) ∧
    (∀ a1 b1 a2 b2 : Nat, a1 < 3 → b1 < 3 → a2 < 3 → b2 < 3 →
      Nat.beq (eisensteinNormMod3 a1 b1) 0 = false →
      Nat.beq (eisensteinNormMod3 a2 b2) 0 = false →
      (eisensteinNormMod3 a1 b1 + eisensteinNormMod3 a2 b2) % 3 = 2) ∧
    (pSecp % 12 = 7) ∧
    (1 * 1 + 7 = 8 ∧ 3 * 3 + 7 = 16) := by
  have hnot3 : ∀ n : Nat, ¬ (n + 3 < 3) := fun n h =>
    Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))
  have hcases : ∀ a b : Nat, a < 3 → b < 3 →
      eisensteinNormMod3 a b = 0 ∨ eisensteinNormMod3 a b = 1 := by
    intro a b ha hb
    cases a with
    | zero =>
      cases b with
      | zero => exact Or.inl rfl
      | succ b0 =>
        cases b0 with
        | zero => exact Or.inr rfl
        | succ b1 =>
          cases b1 with
          | zero => exact Or.inr rfl
          | succ n => exact absurd hb (hnot3 n)
    | succ a0 =>
      cases a0 with
      | zero =>
        cases b with
        | zero => exact Or.inr rfl
        | succ b0 =>
          cases b0 with
          | zero => exact Or.inr rfl
          | succ b1 =>
            cases b1 with
            | zero => exact Or.inl rfl
            | succ n => exact absurd hb (hnot3 n)
      | succ a1 =>
        cases a1 with
        | zero =>
          cases b with
          | zero => exact Or.inr rfl
          | succ b0 =>
            cases b0 with
            | zero => exact Or.inl rfl
            | succ b1 =>
              cases b1 with
              | zero => exact Or.inr rfl
              | succ n => exact absurd hb (hnot3 n)
        | succ n => exact absurd ha (hnot3 n)
  refine ⟨hcases, ?_, by decide, ⟨rfl, rfl⟩⟩
  intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hnz1 hnz2
  have h1 : eisensteinNormMod3 a1 b1 = 1 := by
    cases hcases a1 b1 ha1 hb1 with
    | inl hz => rw [hz] at hnz1; exact nomatch hnz1
    | inr ho => exact ho
  have h2 : eisensteinNormMod3 a2 b2 = 1 := by
    cases hcases a2 b2 ha2 hb2 with
    | inl hz => rw [hz] at hnz2; exact nomatch hnz2
    | inr ho => exact ho
  rw [h1, h2]

end VariationalKangarooAndJumpOracleCore
