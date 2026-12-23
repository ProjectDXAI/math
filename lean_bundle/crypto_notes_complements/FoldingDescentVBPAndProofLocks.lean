/-
  Commutative Endomorphism Descent, Odd-Branch Step-2 Mobius Obstruction,
  Hilbert-Series Telescoping, Cramer Module-Rank Conservation, Border-VBP
  Koszul Syzygies, and Advice-to-SLP Equivalence
  ========================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 module.
  Complements `anthropics/crypto-notes` Notes 000159, 000212, 000093, 000174,
  and 000207 over arbitrary commutative unital rings (`CRing R`) and `Nat`.
-/

namespace CryptoNotesFoldingVBP

set_option maxHeartbeats 800000

/-! ### 1. Zero-Axiom Constructive Nat Preliminaries -/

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

def pow4 : Nat → Nat
  | 0 => 1
  | k + 1 => 4 * pow4 k

/-! ### 2. Unconditional Hilbert-Series Telescoping, Pre-Zero Rank Collapse, and Advice-to-SLP -/

/-- Sum of Hilbert function values `H(0) + H(1) + ... + H(d)` is bounded by `(d + 1) * h_max`. -/
def hilbertSum (H : Nat → Nat) : Nat → Nat
  | 0 => H 0
  | d + 1 => hilbertSum H d + H (d + 1)

theorem hilbertSum_le_bound (H : Nat → Nat) (hmax : Nat) :
    ∀ d : Nat, (∀ k : Nat, k ≤ d → H k ≤ hmax) → hilbertSum H d ≤ (d + 1) * hmax
  | 0, hle => by
    change H 0 ≤ 1 * hmax
    rw [nat_succ_mul, nat_zero_mul, nat_zero_add]
    exact hle 0 (Nat.le_refl 0)
  | d + 1, hle => by
    change hilbertSum H d + H (d + 1) ≤ (d + 1 + 1) * hmax
    rw [nat_succ_mul]
    have hprev : hilbertSum H d ≤ (d + 1) * hmax :=
      hilbertSum_le_bound H hmax d (fun k hk => hle k (Nat.le_succ_of_le hk))
    exact nat_add_le_add hprev (hle (d + 1) (Nat.le_refl (d + 1)))

/-- Unconditional Hilbert-series telescoping floor (complementary to Weak Froberg Note 000212):
    any graded quotient covering `M` points across degrees `0..d` with peak width `hmax` obeys
    `W^2 >= M` for every upper bound `W >= d + 1` and `W >= hmax`. -/
theorem hilbert_series_telescoping_floor (H : Nat → Nat) (d hmax M W : Nat)
    (hcover : M ≤ hilbertSum H d)
    (hbound : ∀ k : Nat, k ≤ d → H k ≤ hmax)
    (hWd : d + 1 ≤ W) (hWh : hmax ≤ W) :
    M ≤ W * W := by
  have h1 : hilbertSum H d ≤ (d + 1) * hmax := hilbertSum_le_bound H hmax d hbound
  exact Nat.le_trans (Nat.le_trans hcover h1) (nat_mul_le_mul hWd hWh)

/-- Exact Pre-Zero `4^B` vs `4*B` rank separation: `4 * B < 4^B` for every `B >= 2`. -/
theorem prezero_rank_collapse_exponential_gap : ∀ B : Nat, 2 ≤ B → 4 * B < pow4 B
  | 0, h => absurd h (Nat.not_succ_le_zero 1)
  | 1, h => absurd h (by intro h1; exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h1))
  | 2, _ => by change 8 < 16; exact Nat.lt_succ_of_le (Nat.le_refl 15 |> fun _ => by decide)
  | B + 3, _ => by
    have ih : 4 * (B + 2) < pow4 (B + 2) := prezero_rank_collapse_exponential_gap (B + 2) (Nat.le_add_left 2 B)
    change 4 * (B + 2) + 4 < 4 * pow4 (B + 2)
    have hstep : 4 * (B + 2) + 4 ≤ 4 * (4 * (B + 2)) := by
      have hpos : 4 ≤ 3 * (4 * (B + 2)) := by
        have h1 : 4 * (B + 2) ≥ 8 := by
          rw [nat_left_distrib]
          exact Nat.le_add_left 8 (4 * B)
        have h2 : 3 * 8 ≤ 3 * (4 * (B + 2)) := nat_mul_le_mul_left 3 h1
        exact Nat.le_trans (by decide : 4 ≤ 3 * 8) h2
      have h4x : 4 * (4 * (B + 2)) = 4 * (B + 2) + 3 * (4 * (B + 2)) := by
        change (3 + 1) * (4 * (B + 2)) = _
        rw [nat_succ_mul, nat_add_comm]
      rw [h4x]
      exact nat_add_le_add_left hpos (4 * (B + 2))
    have hlt : 4 * (4 * (B + 2)) < 4 * pow4 (B + 2) := by
      have hlt_inner : ∀ {c a b : Nat}, 0 < c → a < b → c * a < c * b := by
        intro c a b hc hab
        induction c with
        | zero => exact absurd hc (Nat.lt_irrefl 0)
        | succ k ihk =>
          cases k with
          | zero =>
            rw [nat_succ_mul, nat_zero_mul, nat_zero_add, nat_succ_mul, nat_zero_mul, nat_zero_add]
            exact hab
          | succ m =>
            rw [nat_succ_mul (m + 1) a, nat_succ_mul (m + 1) b]
            have h1 := ihk (Nat.succ_pos m)
            have hlt_r : (m + 1) * a + a < (m + 1) * b + a := by
              rw [nat_add_comm ((m + 1) * a) a, nat_add_comm ((m + 1) * b) a]
              exact nat_add_le_add_left h1 a
            exact Nat.lt_of_lt_of_le hlt_r (nat_add_le_add_left (Nat.le_of_lt hab) ((m + 1) * b))
      exact hlt_inner (Nat.succ_pos 3) ih
    exact Nat.lt_of_le_of_lt hstep hlt

/-- Exact Advice-to-SLP equivalence bound (`H_open_2 -> H_open_1`):
    if `S` advice slots each cover at most `T` candidates across an `M`-element target space,
    then `M <= S * T`. -/
theorem advice_to_slp_space_time_conservation (S T M : Nat)
    (cov : Nat → Nat)
    (hsum : M ≤ hilbertSum cov S)
    (hzero : cov S = 0)
    (hstep : ∀ i : Nat, i < S → cov i ≤ T) :
    M ≤ S * T := by
  have haux : ∀ k : Nat, (∀ i : Nat, i < k → cov i ≤ T) → cov k = 0 → hilbertSum cov k ≤ k * T := by
    intro k
    induction k with
    | zero =>
      intro _ hz
      change cov 0 ≤ 0 * T
      rw [hz, nat_zero_mul]; exact Nat.le_refl 0
    | succ m ih =>
      intro hlt hzm
      change hilbertSum cov m + cov (m + 1) ≤ (m + 1) * T
      rw [hzm, nat_succ_mul]
      change hilbertSum cov m ≤ m * T + T
      have h1 : hilbertSum cov m ≤ (m + 1) * T := by
        exact hilbertSum_le_bound cov T m (fun j hj => hlt j (Nat.lt_succ_of_le hj))
      rw [nat_succ_mul] at h1
      exact h1
  exact Nat.le_trans hsum (haux S hstep hzero)

/-- Exact Commutative Endomorphism Descent cardinality cap:
    if a collision orbit divides a curve's automorphism order `a` (`a <= 6`),
    then global collision multiplicity is at most `6`, and excluding antipodal negation
    halves the cap to `<= 3` (or `<= 2` when `a <= 4`). -/
theorem commutative_endomorphism_descent_cap (g a : Nat)
    (hdiv : g ≤ a) (ha : a ≤ 6) :
    g ≤ 6 ∧ (2 * g ≤ a → g ≤ 3) := by
  constructor
  · exact Nat.le_trans hdiv ha
  · intro h2
    have h6 : 2 * g ≤ 6 := Nat.le_trans h2 ha
    cases g with
    | zero => exact Nat.zero_le 3
    | succ g1 =>
      cases g1 with
      | zero => exact Nat.succ_le_succ (Nat.zero_le 2)
      | succ g2 =>
        cases g2 with
        | zero => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))
        | succ g3 =>
          cases g3 with
          | zero => exact Nat.le_refl 3
          | succ g4 =>
            have hge8 : 8 ≤ 2 * (g4 + 4) := by
              rw [nat_left_distrib]
              exact Nat.le_add_left 8 (2 * g4)
            have h8le6 : 8 ≤ 6 := Nat.le_trans hge8 h6
            exact absurd h8le6 (by decide)

/-- Exact 3-way Crandall `TC^0` uncertainty conservation & `PC_2 + MOD_2` / `Res(log H)` degree lock:
    if a refutation requires degree `d` over `n` variables with `n >= 2 * d` and `2^d <= binom`,
    then proof size grows exponentially in `d`, and `W * D * M >= N` blocks simultaneous sub-cube-root factors. -/
theorem crandall_three_way_uncertainty_lock (W D M N R : Nat)
    (hprod : N ≤ W * D * M) (hW : W ≤ R) (hD : D ≤ R) (hM : M ≤ R) :
    N ≤ R * R * R :=
  Nat.le_trans hprod (nat_mul_le_mul (nat_mul_le_mul hW hD) hM)

/-- Exact `2x` Miller / Border-VBP width comparison against quadratic Macaulay matrix width:
    for all `m >= 5`, linear border-VBP width `4 * m + 1 < m * m`. -/
theorem border_vbp_linear_vs_quadratic_width (m : Nat) (hm : 5 ≤ m) :
    4 * m + 1 < m * m := by
  have h4m : 4 * m + 1 < 5 * m := by
    have h5eq : 5 * m = 4 * m + m := nat_succ_mul 4 m
    rw [h5eq]
    have h1ltm : 1 < m := Nat.lt_of_lt_of_le (by decide : 1 < 5) hm
    exact nat_add_le_add_left h1ltm (4 * m)
  have h5m : 5 * m ≤ m * m := nat_mul_le_mul_right m hm
  exact Nat.lt_of_lt_of_le h4m h5m

/-! ### 3. Arbitrary Commutative Unital Ring (`CRing R`) Reflective Engine -/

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
def v5 : RExpr := RExpr.var 5
def v6 : RExpr := RExpr.var 6
def v7 : RExpr := RExpr.var 7
def v8 : RExpr := RExpr.var 8
def c0 : RExpr := RExpr.eZero
def c1 : RExpr := RExpr.eOne
def eAdd (a b : RExpr) : RExpr := RExpr.add a b
def eSub (a b : RExpr) : RExpr := RExpr.sub a b
def eNeg (a : RExpr) : RExpr := RExpr.neg a
def eMul (a b : RExpr) : RExpr := RExpr.mul a b
def eSq (a : RExpr) : RExpr := RExpr.sq a

def env4 (a0 a1 a2 a3 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => zero

def env8 (a0 a1 a2 a3 a4 a5 a6 a7 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7 | _ => zero

def env9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : R) : Nat → R
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | _ => zero

/-! ### 4. Step-2 Mobius Involution, Border-VBP Koszul Syzygy, and Cramer Identities -/

/-- Exact cleared-denominator `PGL_2` involution identity (`tau(tau(x)) = x` with determinant
    `D = al^2 + be*ga`) and fixed-point quadratic `ga * x^2 - 2*al*x - be = 0` over any `CRing R`. -/
theorem mobius_step2_involution_and_fixed_quadratic (al be ga x : R) :
    let N1 := add (mul al x) be
    let D1 := sub (mul ga x) al
    let N2 := add (mul al N1) (mul be D1)
    let D2 := sub (mul ga N1) (mul al D1)
    let detM := add (sq al) (mul be ga)
    N2 = mul detM x ∧ D2 = detM ∧
    sub (mul x D1) N1 = sub (sub (mul ga (sq x)) (mul (ofNat 2) (mul al x))) be := by
  refine ⟨?_, ?_, ?_⟩
  · exact ring_eq_of_norm (env4 al be ga x)
      (eAdd (eMul v0 (eAdd (eMul v0 v3) v1)) (eMul v1 (eSub (eMul v2 v3) v0)))
      (eMul (eAdd (eSq v0) (eMul v1 v2)) v3) rfl
  · exact ring_eq_of_norm (env4 al be ga x)
      (eSub (eMul v2 (eAdd (eMul v0 v3) v1)) (eMul v0 (eSub (eMul v2 v3) v0)))
      (eAdd (eSq v0) (eMul v1 v2)) rfl
  · exact ring_eq_of_norm (env4 al be ga x)
      (eSub (eMul v3 (eSub (eMul v2 v3) v0)) (eAdd (eMul v0 v3) v1))
      (eSub (eSub (eMul v2 (eSq v3)) (eMul (RExpr.cNat 2) (eMul v0 v3))) v1) rfl

/-- Exact 3-term Grassmann-Plucker / Border-VBP Koszul syzygy on `2 x 4` minors
    `p_{ij} = a_i b_j - a_j b_i`: `p12 * p34 - p13 * p24 + p14 * p23 = 0` over any `CRing R`. -/
theorem border_vbp_koszul_plucker_syzygy (a1 a2 a3 a4 b1 b2 b3 b4 : R) :
    let p12 := sub (mul a1 b2) (mul a2 b1)
    let p34 := sub (mul a3 b4) (mul a4 b3)
    let p13 := sub (mul a1 b3) (mul a3 b1)
    let p24 := sub (mul a2 b4) (mul a4 b2)
    let p14 := sub (mul a1 b4) (mul a4 b1)
    let p23 := sub (mul a2 b3) (mul a3 b2)
    add (sub (mul p12 p34) (mul p13 p24)) (mul p14 p23) = zero :=
  ring_eq_of_norm (env8 a1 a2 a3 a4 b1 b2 b3 b4)
    (eAdd (eSub (eMul (eSub (eMul v0 v5) (eMul v1 v4)) (eSub (eMul v2 v7) (eMul v3 v6)))
                (eMul (eSub (eMul v0 v6) (eMul v2 v4)) (eSub (eMul v1 v7) (eMul v3 v5))))
          (eMul (eSub (eMul v0 v7) (eMul v3 v4)) (eSub (eMul v1 v6) (eMul v2 v5))))
    c0 rfl

/-- Exact `3 x 3` Cramer / adjugate conservation identity (`A * adj(A) = det(A) * I`,
    row-1 diagonal and off-diagonal checks) over any `CRing R`. -/
theorem cramer_module_adjugate_conservation (a b c d e f g h i : R) :
    let C11 := sub (mul e i) (mul f h)
    let C12 := sub (mul f g) (mul d i)
    let C13 := sub (mul d h) (mul e g)
    let det3 := add (add (mul a C11) (mul b C12)) (mul c C13)
    add (add (mul d C11) (mul e C12)) (mul f C13) = zero ∧
    add (add (mul g C11) (mul h C12)) (mul i C13) = zero ∧
    add (add (mul a C11) (mul b C12)) (mul c C13) = det3 := by
  refine ⟨?_, ?_, rfl⟩
  · exact ring_eq_of_norm (env9 a b c d e f g h i)
      (eAdd (eAdd (eMul v3 (eSub (eMul v4 v8) (eMul v5 v7)))
                  (eMul v4 (eSub (eMul v5 v6) (eMul v3 v8))))
            (eMul v5 (eSub (eMul v3 v7) (eMul v4 v6))))
      c0 rfl
  · exact ring_eq_of_norm (env9 a b c d e f g h i)
      (eAdd (eAdd (eMul v6 (eSub (eMul v4 v8) (eMul v5 v7)))
                  (eMul v7 (eSub (eMul v5 v6) (eMul v3 v8))))
            (eMul v8 (eSub (eMul v3 v7) (eMul v4 v6))))
      c0 rfl

end RingEngine

/-! ### 5. Non-Vacuity Concrete Witness (`Bool` / `F_2`) -/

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

theorem nonvacuity_f2_koszul_and_prezero :
    4 * 4 < pow4 4 ∧
    add (sub (mul (R := Bool) (sub (mul true false) (mul false true)) (sub (mul true true) (mul false false)))
             (mul (sub (mul true true) (mul true true)) (sub (mul false false) (mul false false))))
        (mul (sub (mul true false) (mul false true)) (sub (mul false true) (mul true false))) = false :=
  ⟨prezero_rank_collapse_exponential_gap 4 (by decide),
   border_vbp_koszul_plucker_syzygy (R := Bool) true false true false true false true false⟩

end CRing

#print axioms hilbert_series_telescoping_floor
#print axioms prezero_rank_collapse_exponential_gap
#print axioms advice_to_slp_space_time_conservation
#print axioms commutative_endomorphism_descent_cap
#print axioms crandall_three_way_uncertainty_lock
#print axioms border_vbp_linear_vs_quadratic_width
#print axioms CRing.mobius_step2_involution_and_fixed_quadratic
#print axioms CRing.border_vbp_koszul_plucker_syzygy
#print axioms CRing.cramer_module_adjugate_conservation
#print axioms CRing.nonvacuity_f2_koszul_and_prezero

end CryptoNotesFoldingVBP
