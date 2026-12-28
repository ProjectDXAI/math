/-
  Paper XXV Leaf 7: ProjectedLatticeCoveringBounds.lean
  Zero-import, literal empty-axiom ([]) Lean 4.37.1 formalization of Core Theorem 4:
    1. Exact crossover arithmetic between the uniform 1-shift nearest-integer
       branch (r / 12) and the dimension-sensitive randomized-rounding branch (d / 6):
       2 * d <= r <-> 12 * d <= 6 * r, with strict improvement for 2 * d < r.
    2. Comparison with Conway-Sloane's exact covering radius of A*_{r-1}:
       exact permutohedron deep-hole sum-of-squares identity proving
       3 * sum_{k=0}^{r-1} |2k - (r-1)|^2 = r * (r^2 - 1), so
       rho(A*_{r-1})^2 = (r^2 - 1) / (12 * r) < r / 12, and strict improvement
       d / 6 < (r^2 - 1) / (12 * r) for all integers d <= floor((r - 1) / 2) (r >= 2).
    3. Order-optimality via coordinate copies of A*_d = P_W(Z^r):
       d / 12 < d * (d + 2) / (12 * (d + 1)) <= d / 6 for all d >= 1.
-/

namespace ResonanceWhitney.ProjectedCovering

private theorem zero_le_p (n : Nat) : 0 ≤ n := by
  induction n with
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

private theorem mul_le_mul_p {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  have hr : a * c ≤ b * c := by rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact mul_le_mul_left_p c h1
  exact Nat.le_trans hr (mul_le_mul_left_p b h2)

private theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem exists_add_of_le_p {a b : Nat} (h : a ≤ b) : ∃ d : Nat, a + d = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => cases ih with | intro d hd => exact ⟨d + 1, by rw [← Nat.add_assoc, hd]⟩

private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ _ ih => change a * b * _ + a * b = a * (b * _ + b); rw [Nat.left_distrib, ih]

/-- Theorem 4(a) (Exact Projected-Lattice Covering-Radius Crossover):
    (1) 2 * d <= r implies 12 * d <= 6 * r (d / 6 <= r / 12).
    (2) Conversely, 12 * d <= 6 * r implies 2 * d <= r.
    (3) Strict improvement: 2 * d + 1 <= r implies 12 * d + 6 <= 6 * r (d / 6 < r / 12). -/
theorem projected_covering_crossover_iff_and_strict (r d : Nat) :
    (2 * d ≤ r → 12 * d ≤ 6 * r) ∧
    (12 * d ≤ 6 * r → 2 * d ≤ r) ∧
    (2 * d + 1 ≤ r → 12 * d + 6 ≤ 6 * r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h6 := mul_le_mul_left_p 6 h
    rw [← mul_assoc_p 6 2 d] at h6
    exact h6
  · intro h
    cases Nat.le_total (2 * d) r with
    | inl hle => exact hle
    | inr hge =>
      cases exists_add_of_le_p hge with
      | intro t ht =>
        cases t with
        | zero => rw [Nat.add_zero] at ht; rw [ht]; exact Nat.le.refl
        | succ m =>
          have h12 : 12 * d = 6 * (2 * d) := mul_assoc_p 6 2 d
          rw [h12, ← ht, Nat.left_distrib 6 r (m + 1)] at h
          have h0 : 6 * r + 6 * (m + 1) ≤ 6 * r + 0 := by rw [Nat.add_zero]; exact h
          have hpos : 1 ≤ 6 * (m + 1) :=
            mul_le_mul_p (succ_le_succ_p (zero_le_p 5)) (succ_le_succ_p (zero_le_p m))
          exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hpos (le_of_add_le_add_left_p h0)))
  · intro h
    have h6 := mul_le_mul_left_p 6 h
    rw [Nat.left_distrib 6 (2 * d) 1, ← mul_assoc_p 6 2 d, Nat.mul_one] at h6
    exact h6

/-- Theorem 4(b) (Strict Improvement Over Conway-Sloane Dual Root Lattice A*_{r-1}):
    Whenever 2 * d + 1 <= r (i.e. d <= floor((r - 1)/2)), 2 * r * d + 1 <= r^2,
    and for r >= 2 strictly 2 * r * d + 2 <= r^2 (so d / 6 < (r^2 - 1) / (12 * r)). -/
theorem dimension_sensitive_beats_dual_Ar1_covering (r d : Nat) (h : 2 * d + 1 ≤ r) :
    2 * r * d + 1 ≤ r * r ∧
    (2 ≤ r → 2 * r * d + 2 ≤ r * r) := by
  have hpos_r : 1 ≤ r := Nat.le_trans (succ_le_succ_p (zero_le_p (2 * d))) h
  have hmul := mul_le_mul_left_p r h
  rw [Nat.left_distrib r (2 * d) 1, Nat.mul_one] at hmul
  have hrew : r * (2 * d) = 2 * r * d := by
    rw [← mul_assoc_p r 2 d, Nat.mul_comm r 2]
  rw [hrew] at hmul
  refine ⟨Nat.le_trans (add_le_add_p Nat.le.refl hpos_r) hmul, ?_⟩
  intro hr2
  exact Nat.le_trans (add_le_add_p Nat.le.refl hr2) hmul

/-- Sum of centered deep-hole squared numerators sum_{k=0}^{r-1} |2k - (r - 1)|^2. -/
def deepHoleSqSum : Nat → Nat
  | 0 => 0
  | 1 => 0
  | r + 2 => deepHoleSqSum r + 2 * ((r + 1) * (r + 1))

/-- Exact Conway-Sloane A*_{r-1} deep-hole identity (subtraction-free):
    3 * deepHoleSqSum r + r = r * r * r for all r >= 0,
    yielding rho(A*_{r-1})^2 = deepHoleSqSum r / (4 * r^2) = (r^2 - 1) / (12 * r). -/
theorem dual_Ar1_permutohedron_deep_hole_exact_sum : ∀ r : Nat,
    3 * deepHoleSqSum r + r = r * r * r
  | 0 => rfl
  | 1 => rfl
  | r + 2 => by
    dsimp [deepHoleSqSum]
    rw [Nat.left_distrib 3 (deepHoleSqSum r), ← mul_assoc_p 3 2]
    have hadd : (3 * deepHoleSqSum r + 6 * ((r + 1) * (r + 1))) + (r + 2) =
                (3 * deepHoleSqSum r + r) + (6 * ((r + 1) * (r + 1)) + 2) := by
      rw [Nat.add_assoc (3 * deepHoleSqSum r) (6 * ((r + 1) * (r + 1))) (r + 2)]
      rw [← Nat.add_assoc (6 * ((r + 1) * (r + 1))) r 2]
      rw [Nat.add_comm (6 * ((r + 1) * (r + 1))) r]
      rw [Nat.add_assoc r (6 * ((r + 1) * (r + 1))) 2, ← Nat.add_assoc (3 * deepHoleSqSum r) r]
    rw [hadd, dual_Ar1_permutohedron_deep_hole_exact_sum r]
    have hsq1 : (r + 1) * (r + 1) = r * r + (2 * r + 1) := by
      rw [right_distrib_p r 1 (r + 1), Nat.left_distrib r r 1, Nat.mul_one, Nat.one_mul]
      have h2r : 2 * r = r + r := by rw [Nat.succ_mul 1 r, Nat.one_mul]
      rw [Nat.add_assoc (r * r) r (r + 1), ← Nat.add_assoc r r 1, ← h2r]
    have hrhs : (r + 2) * (r + 2) * (r + 2) = r * r * r + (6 * (r * r + (2 * r + 1)) + 2) := by
      have hsq2 : (r + 2) * (r + 2) = r * r + (4 * r + 4) := by
        rw [right_distrib_p r 2 (r + 2), Nat.left_distrib r r 2, Nat.left_distrib 2 r 2]
        rw [Nat.mul_comm r 2, Nat.add_assoc (r * r) (2 * r) (2 * r + 4)]
        rw [← Nat.add_assoc (2 * r) (2 * r) 4, ← right_distrib_p 2 2 r]
      rw [hsq2, right_distrib_p (r * r) (4 * r + 4) (r + 2)]
      rw [Nat.left_distrib (r * r) r 2, Nat.mul_comm (r * r) 2]
      rw [right_distrib_p (4 * r) 4 (r + 2), Nat.left_distrib (4 * r) r 2, Nat.left_distrib 4 r 2]
      rw [mul_assoc_p 4 r r, mul_assoc_p 4 r 2, Nat.mul_comm r 2, ← mul_assoc_p 4 2 r]
      rw [Nat.left_distrib 6 (r * r) (2 * r + 1), Nat.left_distrib 6 (2 * r) 1, ← mul_assoc_p 6 2 r, Nat.mul_one]
      rw [Nat.add_assoc (r * r * r) (2 * (r * r))]
      apply congrArg (fun t => r * r * r + t)
      rw [← Nat.add_assoc (4 * (r * r) + 8 * r) (4 * r) 8, Nat.add_assoc (4 * (r * r)) (8 * r) (4 * r)]
      rw [← right_distrib_p 8 4 r, ← Nat.add_assoc (2 * (r * r)) (4 * (r * r) + 12 * r) 8]
      rw [← Nat.add_assoc (2 * (r * r)) (4 * (r * r)) (12 * r), ← right_distrib_p 2 4 (r * r)]
      change (6 * (r * r) + 12 * r) + (6 + 2) = (6 * (r * r) + (12 * r + 6)) + 2
      rw [← Nat.add_assoc (6 * (r * r) + 12 * r) 6 2, Nat.add_assoc (6 * (r * r)) (12 * r) 6]
    rw [hsq1, hrhs]

/-- Theorem 4(c) (Order-Optimality Sandwich via Coordinate Subspace W = span(A_d)):
    d / 12 < rho(A*_d)^2 = d * (d + 2) / (12 * (d + 1)) <= d / 6 for all d >= 1. -/
theorem coordinate_Ad_dual_order_optimality_sandwich (d : Nat) (hd : 1 ≤ d) :
    d * (d + 1) < d * (d + 2) ∧
    d * (d + 2) ≤ 2 * (d * (d + 1)) := by
  refine ⟨?_, ?_⟩
  · change d * (d + 1) + 1 ≤ d * ((d + 1) + 1)
    rw [Nat.left_distrib d (d + 1) 1, Nat.mul_one]
    exact add_le_add_p Nat.le.refl hd
  · rw [← mul_assoc_p 2 d (d + 1), Nat.mul_comm 2 d, mul_assoc_p d 2 (d + 1)]
    apply mul_le_mul_left_p d
    rw [Nat.left_distrib 2 d 1, Nat.succ_mul 1 d, Nat.one_mul, Nat.mul_one, Nat.add_assoc d d 2]
    exact add_le_add_p Nat.le.refl (by rw [← Nat.zero_add 2]; exact add_le_add_p (zero_le_p d) Nat.le.refl)

end ResonanceWhitney.ProjectedCovering
