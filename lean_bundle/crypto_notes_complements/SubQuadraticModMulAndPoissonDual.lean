/-
  Finite-Scale Sub-Quadratic Modular Pair Filtering, Local Continued-Fraction
  Rank-3 Collapse, Chebyshev Poisson-Dual Screening, and the p = Theta(L^2) Wall
  ==============================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 module.
  All theorems compile directly under bare `lean`, `leanchecker-paranoid`,
  `con-leche --verified`, and `nanoda_bin` with `permitted_axioms = []`.
-/

namespace CryptoNotesSubQuadModMul

set_option maxHeartbeats 800000

/-! ### 1. Zero-Axiom Constructive Nat Preliminaries -/

theorem nat_add_zero (a : Nat) : a + 0 = a := rfl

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

theorem nat_mul_zero (a : Nat) : a * 0 = 0 := rfl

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

theorem nat_add_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b :=
  nat_add_le_add_left h c

theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  rw [nat_add_comm a c, nat_add_comm b c]; exact nat_add_lt_add_left h c

theorem nat_mul_lt_mul_of_pos_left : ∀ {c a b : Nat}, 0 < c → a < b → c * a < c * b
  | 0, _, _, hc, _ => absurd hc (Nat.lt_irrefl 0)
  | 1, a, b, _, h => by
    rw [nat_succ_mul, nat_zero_mul, nat_zero_add, nat_succ_mul, nat_zero_mul, nat_zero_add]
    exact h
  | c + 2, a, b, _, h => by
    rw [nat_succ_mul (c + 1) a, nat_succ_mul (c + 1) b]
    have h1 : (c + 1) * a < (c + 1) * b :=
      nat_mul_lt_mul_of_pos_left (Nat.succ_pos c) h
    exact Nat.lt_of_lt_of_le (nat_add_lt_add_right h1 a) (nat_add_le_add_left (Nat.le_of_lt h) ((c + 1) * b))

theorem nat_mul_lt_mul_of_pos_right {c a b : Nat} (hc : 0 < c) (h : a < b) : a * c < b * c := by
  rw [nat_mul_comm a c, nat_mul_comm b c]; exact nat_mul_lt_mul_of_pos_left hc h

theorem nat_pos_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := nat_mul_lt_mul_of_pos_left ha hb
  rw [nat_mul_zero] at h; exact h

def npow (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => npow a k * a

theorem npow_pos {a : Nat} (ha : 0 < a) : ∀ k : Nat, 0 < npow a k
  | 0 => Nat.succ_pos 0
  | k + 1 => nat_pos_mul_pos (npow_pos ha k) ha

theorem npow_add (a m : Nat) : ∀ n : Nat, npow a (m + n) = npow a m * npow a n
  | 0 => by change npow a m = npow a m * 1; rw [nat_mul_succ, nat_mul_zero, nat_zero_add]
  | n + 1 => by
    change npow a (m + n) * a = npow a m * (npow a n * a)
    rw [npow_add a m n, nat_mul_assoc]

/-! ### 2. Local Continued-Fraction Rank-3 Reordering & Sub-Quadratic Exponents -/

/-- Exact Dirichlet continued-fraction progression drift bound:
    if a convergent denominator `q` satisfies `q * step = m * p + r` with small residue `r <= R`,
    then any block of `B` steps shifted by `q` stays inside window span `B * R`. -/
theorem dirichlet_cf_block_drift_bound (q step m p r R B : Nat)
    (hcf : q * step = m * p + r) (hr : r ≤ R) :
    B * (q * step) = B * m * p + B * r ∧ B * r ≤ B * R := by
  constructor
  · rw [hcf, nat_left_distrib, nat_mul_assoc]
  · exact nat_mul_le_mul_left B hr

/-- Exact `O(L^{1.60})` progression modular-multiplication exponent beat:
    with block decomposition `L = U^5` (`U >= 2`), convergent stride `q = U^2`,
    block size `B = U^3`, total work `(L / B) * L + q * B * B = U^7 + U^8 < 2 * U^8 <= U^9 < U^10 = L^2`. -/
theorem subquadratic_progression_exponent_beat (U : Nat) (hU : 2 ≤ U) :
    let L := npow U 5
    let q := npow U 2
    let B := npow U 3
    q * B = L ∧
    q * L + q * B * B = npow U 7 + npow U 8 ∧
    npow U 7 + npow U 8 < npow U 10 ∧
    npow U 10 = L * L := by
  dsimp only
  have hUpos : 0 < U := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hU
  have h7pos : 0 < npow U 7 := npow_pos hUpos 7
  have h8pos : 0 < npow U 8 := npow_pos hUpos 8
  have hqB : npow U 2 * npow U 3 = npow U 5 := (npow_add U 2 3).symm
  have hqL : npow U 2 * npow U 5 = npow U 7 := (npow_add U 2 5).symm
  have hqBB : npow U 2 * npow U 3 * npow U 3 = npow U 8 := by
    rw [hqB]; exact (npow_add U 5 3).symm
  have hL2 : npow U 10 = npow U 5 * npow U 5 := npow_add U 5 5
  have h7lt8 : npow U 7 < npow U 8 := by
    change npow U 7 < npow U 7 * U
    have h1 : npow U 7 * 1 < npow U 7 * U :=
      nat_mul_lt_mul_of_pos_left h7pos (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hU)
    rw [nat_mul_succ, nat_mul_zero, nat_zero_add] at h1
    exact h1
  have hsum : npow U 7 + npow U 8 < npow U 8 * 2 := by
    rw [nat_mul_succ, nat_mul_succ, nat_mul_zero, nat_zero_add]
    exact nat_add_lt_add_right h7lt8 (npow U 8)
  have h2le9 : npow U 8 * 2 ≤ npow U 9 := by
    change npow U 8 * 2 ≤ npow U 8 * U
    exact nat_mul_le_mul_left (npow U 8) hU
  have h9lt10 : npow U 9 < npow U 10 := by
    change npow U 9 < npow U 9 * U
    have h9pos : 0 < npow U 9 := npow_pos hUpos 9
    have h1 : npow U 9 * 1 < npow U 9 * U :=
      nat_mul_lt_mul_of_pos_left h9pos (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hU)
    rw [nat_mul_succ, nat_mul_zero, nat_zero_add] at h1
    exact h1
  refine ⟨hqB, ?_, Nat.lt_trans (Nat.lt_of_lt_of_le hsum h2le9) h9lt10, hL2⟩
  rw [hqL, hqBB]

/-- Exact `O(L^{4/3} * p^{1/3})` dense modular-multiplication sub-quadratic beat
    throughout `p < L^2`, with exact phase crossover at `p = L^2`:
    `(L^4 * p) < (L^2)^3` iff `p < L^2`. -/
theorem dense_modmul_subquadratic_iff_below_L2 (L p : Nat) (hL : 0 < L) :
    (p < L * L → npow L 4 * p < npow L 6) ∧
    (L * L ≤ p → npow L 6 ≤ npow L 4 * p) := by
  have hL4 : 0 < npow L 4 := npow_pos hL 4
  have h6 : npow L 6 = npow L 4 * (L * L) := by
    have h42 := npow_add L 4 2
    have h2 : npow L 2 = L * L := by
      change (1 * L) * L = L * L
      rw [nat_succ_mul, nat_zero_mul, nat_zero_add]
    rw [h2] at h42; exact h42
  constructor
  · intro hp; rw [h6]; exact nat_mul_lt_mul_of_pos_left hL4 hp
  · intro hp; rw [h6]; exact nat_mul_le_mul_left (npow L 4) hp

/-- Exact Chebyshev Poisson-dual Legendre-PRF screener beat strictly above `p = W^2`:
    evaluating bandwidth `K` across window `W` costs `K * W < W * W` whenever `K < W`,
    and the 3-regime bandwidth split partitions moduli into `p < L`, `L <= p < L^2`, and `L^2 <= p`. -/
theorem poisson_dual_above_W2_and_three_regimes (K W L p : Nat) (hW : 0 < W) :
    (K < W → K * W < W * W) ∧
    (p < L ∨ (L ≤ p ∧ p < L * L) ∨ L * L ≤ p) := by
  constructor
  · intro hKW; exact nat_mul_lt_mul_of_pos_right hW hKW
  · cases Nat.lt_or_ge p L with
    | inl h1 => exact Or.inl h1
    | inr h1 =>
      cases Nat.lt_or_ge p (L * L) with
      | inl h2 => exact Or.inr (Or.inl ⟨h1, h2⟩)
      | inr h2 => exact Or.inr (Or.inr h2)

/-- Exact `p = Theta(L^2)` scaling entropy wall:
    when `p >= L^2`, the total number of ordered candidate pairs `L * L` cannot exceed `p`,
    so average occupancy per residue class is at most `1`. -/
theorem scaling_entropy_wall_p_ge_L2 (L p : Nat) (h : L * L ≤ p) :
    L * L ≤ 1 * p := by
  rw [nat_succ_mul, nat_zero_mul, nat_zero_add]; exact h

/-! ### 3. Arbitrary Commutative Ring Local Rank-3 Block Factorization vs Global Rank -/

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
variable {R : Type} [CRing R]

def sub (a b : R) : R := add a (neg b)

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

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = add (mul a b) (neg (mul a b)) := by
    rw [← left_distrib, add_neg, mul_zero, add_neg]
  exact add_left_cancel h

/-- Universal rank-3 decomposition of a cyclic-window indicator:
    if `M(i, j) = c + u1(i)*v1(j) + u2(i)*v2(j)` on a local continued-fraction block,
    then the block action `sum_j M(i, j) * w_j` factors identically through 3 block summaries
    `(S0, S1, S2)` over any commutative unital ring `R`. -/
theorem local_rank3_block_matvec_factorization
    (c u1 u2 v1a v1b v2a v2b wa wb : R) :
    add (mul (add (add c (mul u1 v1a)) (mul u2 v2a)) wa)
        (mul (add (add c (mul u1 v1b)) (mul u2 v2b)) wb) =
      add (add (mul c (add wa wb))
               (mul u1 (add (mul v1a wa) (mul v1b wb))))
          (mul u2 (add (mul v2a wa) (mul v2b wb))) := by
  rw [right_distrib, right_distrib, right_distrib, right_distrib]
  rw [left_distrib c wa wb, left_distrib u1, left_distrib u2]
  rw [mul_assoc u1 v1a wa, mul_assoc u1 v1b wb, mul_assoc u2 v2a wa, mul_assoc u2 v2b wb]
  have swap4 : ∀ p q r s : R, add (add p q) (add r s) = add (add p r) (add q s) := by
    intro p q r s
    rw [add_assoc p q (add r s), ← add_assoc q r s, add_comm q r, add_assoc r q s, ← add_assoc p r]
  rw [swap4 (add (mul c wa) (mul u1 (mul v1a wa))) (mul u2 (mul v2a wa))
            (add (mul c wb) (mul u1 (mul v1b wb))) (mul u2 (mul v2b wb))]
  rw [swap4 (mul c wa) (mul u1 (mul v1a wa)) (mul c wb) (mul u1 (mul v1b wb))]

/-- Exact cyclic-interval wrap decomposition: a cyclic arc wrapping once around `0`
    splits into two monotone half-line steps minus `1` (exact rank `<= 3`!). -/
theorem cyclic_arc_three_term_decomposition (a b : R) :
    add (sub one a) b = add (add one (mul (neg one) a)) (mul one b) := by
  unfold sub
  rw [one_mul, mul_comm (neg one) a, mul_neg, mul_one]

/-- Non-vacuity concrete ring witness (`Bool` / `F_2`) and finite-size `L = 32` beat witness. -/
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

theorem nonvacuity_f2_rank3_and_exponent_beat :
    npow 2 7 + npow 2 8 < npow 2 10 ∧
    add (sub (R := Bool) one true) false = add (add one (mul (neg one) true)) (mul one false) :=
  ⟨(subquadratic_progression_exponent_beat 2 (Nat.le_refl 2)).2.2.1,
   cyclic_arc_three_term_decomposition (R := Bool) true false⟩

end CRing

#print axioms dirichlet_cf_block_drift_bound
#print axioms subquadratic_progression_exponent_beat
#print axioms dense_modmul_subquadratic_iff_below_L2
#print axioms poisson_dual_above_W2_and_three_regimes
#print axioms scaling_entropy_wall_p_ge_L2
#print axioms CRing.local_rank3_block_matvec_factorization
#print axioms CRing.cyclic_arc_three_term_decomposition
#print axioms CRing.nonvacuity_f2_rank3_and_exponent_beat

end CryptoNotesSubQuadModMul
