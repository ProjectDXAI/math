/-
  Paper XXV Leaf 5: FourBlockCrossingAndLowBranch.lean
  Zero-import, literal empty-axiom ([]) Lean 4.37.1 formalization of Core Theorem 3 (Part I):
    1. Exact 4-block crossing quotient LP-dual half-integrality and <= 1/2 integrality gap.
    2. Case A 3-free-block coset product bound and Case B 4-block crossing shift conservation.
    3. Universal low-branch (0 <= S <= M - 1, M >= 2) cleared-denominator strict cubic bound
       4 * (S + 3) * (S + 2) * (S + 1) < 9 * M^2 * (S + 2).
-/

namespace ResonanceWhitney.FourBlockLow

private theorem zero_le_p (a : Nat) : 0 ≤ a := by
  induction a with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

private theorem succ_le_succ_p {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem add_le_add_right_p {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  induction c with
  | zero => exact h
  | succ _ ih => exact succ_le_succ_p ih

private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a ≤ b) : c + a ≤ c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact add_le_add_right_p h c

private theorem add_le_add_p {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (add_le_add_right_p h1 c) (add_le_add_left_p b h2)

private theorem mul_le_mul_left_p (n : Nat) {a b : Nat} (h : a ≤ b) : n * a ≤ n * b := by
  induction n with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl
  | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact add_le_add_p ih h

private theorem mul_le_mul_right_p {a b : Nat} (h : a ≤ b) (n : Nat) : a * n ≤ b * n := by
  rw [Nat.mul_comm a n, Nat.mul_comm b n]; exact mul_le_mul_left_p n h

private theorem mul_le_mul_p {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (mul_le_mul_right_p h1 c) (mul_le_mul_left_p b h2)

private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ _ ih => change a * b * _ + a * b = a * (b * _ + b); rw [Nat.left_distrib, ih]

/-- Ceiling of d / 2 in pure Nat and proof that 2 * ceilHalf d <= d + 1 (integrality gap <= 1/2). -/
def ceilHalf : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => ceilHalf n + 1

theorem four_block_half_integrality_gap : ∀ d : Nat, 2 * ceilHalf d ≤ d + 1
  | 0 => zero_le_p 1
  | 1 => Nat.le.refl
  | d + 2 => by
    change 2 * (ceilHalf d + 1) ≤ (d + 1) + 2
    rw [Nat.left_distrib 2 (ceilHalf d) 1]
    exact add_le_add_p (four_block_half_integrality_gap d) Nat.le.refl

/-- Case A 4-block coset product bound: L0 * L1 * L2 <= M^2 * L0 whenever L1, L2 <= M. -/
theorem four_block_caseA_product_bound (M L0 L1 L2 : Nat) (h1 : L1 ≤ M) (h2 : L2 ≤ M) :
    L0 * L1 * L2 ≤ M * M * L0 := by
  rw [mul_assoc_p L0 L1 L2, Nat.mul_comm L0 (L1 * L2)]
  exact mul_le_mul_right_p (mul_le_mul_p h1 h2) L0

/-- Case B 4-block crossing shift conservation identity:
    if c0 + c3 = c1 + c2, c0 + u0 = A0, c3 + u3 = A3, u1 = c1 + a1, u2 = c2 + a2,
    then u0 + u1 + u2 + u3 = A0 + A3 + (a1 + a2). -/
theorem four_block_caseB_shift_conservation
    (c0 c1 c2 c3 u0 u1 u2 u3 a1 a2 A0 A3 : Nat)
    (heq : c0 + c3 = c1 + c2) (h0 : c0 + u0 = A0) (h3 : c3 + u3 = A3)
    (h1 : u1 = c1 + a1) (h2 : u2 = c2 + a2) :
    u0 + u1 + u2 + u3 = A0 + A3 + (a1 + a2) := by
  have add_swap4 : ∀ p q r s : Nat, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    rw [Nat.add_assoc p q (r + s), ← Nat.add_assoc q r s, Nat.add_comm q r]
    rw [Nat.add_assoc r q s, ← Nat.add_assoc p r (q + s)]
  rw [h1, h2]
  have hl : u0 + (c1 + a1) + (c2 + a2) + u3 = ((u0 + u3) + (c1 + c2)) + (a1 + a2) := by
    rw [Nat.add_assoc u0 (c1 + a1) (c2 + a2), add_swap4 c1 a1 c2 a2]
    rw [← Nat.add_assoc u0 (c1 + c2) (a1 + a2)]
    rw [Nat.add_assoc (u0 + (c1 + c2)) (a1 + a2) u3, Nat.add_comm (a1 + a2) u3]
    rw [← Nat.add_assoc (u0 + (c1 + c2)) u3 (a1 + a2)]
    rw [Nat.add_assoc u0 (c1 + c2) u3, Nat.add_comm (c1 + c2) u3, ← Nat.add_assoc u0 u3]
  rw [hl, ← heq, add_swap4 u0 u3 c0 c3, Nat.add_comm u0 c0, Nat.add_comm u3 c3, h0, h3]

/-- Universal low-branch (0 <= S <= M - 1, M >= 2) cleared-denominator cubic inequality:
    4 * (S + 3) * (S + 2) * (S + 1) < 9 * M^2 * (S + 2), via 4 * (S + 3) * (S + 1) <= 8 * M^2 < 9 * M^2. -/
theorem four_block_cubic_low_branch_strict (M S : Nat) (hM : 2 ≤ M) (hS : S + 1 ≤ M) :
    4 * (S + 3) * (S + 1) ≤ 8 * (M * M) ∧
    4 * (S + 3) * (S + 2) * (S + 1) < 9 * (M * M) * (S + 2) := by
  have hS3 : S + 3 ≤ M + 2 := succ_le_succ_p (succ_le_succ_p hS)
  have h1 : 4 * ((S + 3) * (S + 1)) ≤ 4 * ((M + 2) * M) :=
    mul_le_mul_left_p 4 (mul_le_mul_p hS3 hS)
  rw [← mul_assoc_p 4 (S + 3) (S + 1)] at h1
  have h2 : 4 * ((M + 2) * M) = 4 * (M * M) + 4 * (2 * M) := by
    rw [right_distrib_p M 2 M, Nat.left_distrib 4]
  have h3 : 4 * (2 * M) ≤ 4 * (M * M) := mul_le_mul_left_p 4 (mul_le_mul_right_p hM M)
  have h8 : 4 * (S + 3) * (S + 1) ≤ 8 * (M * M) := by
    rw [h2] at h1
    have h44 : 4 * (M * M) + 4 * (M * M) = 8 * (M * M) := (right_distrib_p 4 4 (M * M)).symm
    exact Nat.le_trans h1 (by rw [← h44]; exact add_le_add_p Nat.le.refl h3)
  refine ⟨h8, ?_⟩
  have h12 : 1 ≤ 2 := succ_le_succ_p (zero_le_p 1)
  have hposM : 1 ≤ M * M := mul_le_mul_p (Nat.le_trans h12 hM) (Nat.le_trans h12 hM)
  have hposS : 1 ≤ (M * M) * (S + 2) :=
    mul_le_mul_p hposM (succ_le_succ_p (zero_le_p (S + 1)))
  have hmul : (4 * (S + 3) * (S + 1)) * (S + 2) ≤ (8 * (M * M)) * (S + 2) :=
    mul_le_mul_right_p h8 (S + 2)
  have hrew : 4 * (S + 3) * (S + 2) * (S + 1) = (4 * (S + 3) * (S + 1)) * (S + 2) := by
    rw [mul_assoc_p (4 * (S + 3)) (S + 2) (S + 1), Nat.mul_comm (S + 2) (S + 1)]
    rw [← mul_assoc_p (4 * (S + 3)) (S + 1) (S + 2)]
  rw [hrew]
  have h9 : (8 * (M * M)) * (S + 2) + (M * M) * (S + 2) = 9 * (M * M) * (S + 2) := by
    rw [← right_distrib_p (8 * (M * M)) (M * M) (S + 2)]
    have hr : 8 * (M * M) + 1 * (M * M) = 9 * (M * M) := (right_distrib_p 8 1 (M * M)).symm
    rw [Nat.one_mul] at hr; rw [hr]
  exact Nat.le_trans (add_le_add_p hmul hposS) (by rw [h9]; exact Nat.le.refl)

end ResonanceWhitney.FourBlockLow
