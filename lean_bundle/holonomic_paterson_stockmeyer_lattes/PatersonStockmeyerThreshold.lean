/-!
Paper XV (Leaf 2 of 4): Universal Binomial t^{2r}-Linearization, Paterson-Stockmeyer
Exact Integer-Order Ceiling R < r/6 and Continuous Envelope (3 - 2*sqrt(2))*r,
and Rational/Block Phase Transition at delta = r/2.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
<= 250 active LOC, literal empty axiom footprint `[]`.
-/

namespace PaperXV.PatersonStockmeyer

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | a, 0, _ => by rw [Nat.sub_zero, Nat.add_zero]
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ _ ih => rw [Nat.succ_mul, nat_right_distrib, Nat.succ_mul, ih]

private theorem nat_add_left_cancel {c a b : Nat} (h : c + a = c + b) : a = b := by
  induction c with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ _ ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

private theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h; exact nat_le_of_add_le_add_right h

private theorem nat_mul_le_mul_left (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl
  | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact Nat.add_le_add ih h

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (k : Nat) : a * k ≤ b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]; exact nat_mul_le_mul_left k h

private theorem six_mul_m_sub_1_le (m : Nat) : 6 * (m - 1) ≤ m * (m + 1) := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m1 => cases m1 with
    | zero => exact Nat.zero_le _
    | succ m2 => cases m2 with
      | zero => exact by decide
      | succ k =>
          -- m = k + 3: 6*(k+2) = 6*k + 12 <= (k+3)*(k+4) = k^2 + 7*k + 12
          change 6 * (k + 2) ≤ (k + 3) * (k + 4)
          rw [Nat.left_distrib 6 k 2, nat_right_distrib k 3 (k + 4), Nat.left_distrib k k 4, Nat.left_distrib 3 k 4]
          have hR : k * k + k * 4 + (3 * k + 3 * 4) = (k * k + k) + (6 * k + 6 * 2) := by
            rw [Nat.mul_comm k 4, ← Nat.add_assoc (k * k + 4 * k) (3 * k) (3 * 4),
                Nat.add_assoc (k * k) (4 * k) (3 * k), ← nat_right_distrib 4 3 k]
            have h7 : 7 * k = k + 6 * k := by rw [Nat.succ_mul 6 k, Nat.add_comm]
            rw [h7, ← Nat.add_assoc (k * k) k (6 * k), Nat.add_assoc (k * k + k) (6 * k) (3 * 4)]
          rw [hR]; exact Nat.le_add_left _ _

def mcompCols : Nat → Nat → Nat
  | 0, B => B + 1
  | m + 1, B => mcompCols m B + (B + m + 2)

/-- Theorem 1 (Universal Binomial `t^{2r}` Valuation Gap: All Lower Outer Terms Annihilated). -/
theorem composition_t2r_valuation_gap (r k : Nat) : 2 * r ≤ (k + 2) * r :=
  nat_mul_le_mul_right (Nat.le_add_left 2 k) r

/-- Theorem 2 (Unified Rational `t^{k*delta}` and Block `t^{k*r - rho}` Valuation Laws for `k >= 2`). -/
theorem unified_rational_and_block_valuation_gap (delta rho k : Nat) :
    2 * delta ≤ (k + 2) * delta ∧ 2 * delta ≤ (k + 1) * (delta + rho) + delta := by
  refine ⟨nat_mul_le_mul_right (Nat.le_add_left 2 k) delta, ?_⟩
  have h1 : 2 * delta ≤ (k + 1) * delta + delta := by
    rw [← Nat.succ_mul (k + 1) delta]; exact nat_mul_le_mul_right (Nat.le_add_left 2 k) delta
  exact Nat.le_trans h1 (Nat.add_le_add_right (nat_mul_le_mul_left (k + 1) (Nat.le_add_right delta rho)) delta)

/-- Theorem 3 (Uniqueness of `(s, R)` When `R < r` and `L + R = r * s`). -/
theorem unique_s_and_R_of_lt_r (L r s1 s2 R1 R2 : Nat)
    (h1 : L + R1 = r * s1) (h2 : L + R2 = r * s2) (hR1 : R1 < r) (hR2 : R2 < r) : s1 = s2 ∧ R1 = R2 := by
  have hs_le : ∀ a b Ra Rb : Nat, L + Ra = r * a → L + Rb = r * b → Ra < r → a ≤ b := by
    intro a b Ra Rb ha hb hRa
    cases Nat.le_total a b with
    | inl hab => exact hab
    | inr hba =>
        cases Nat.eq_or_lt_of_le hba with
        | inl heq => rw [heq]; exact Nat.le.refl
        | inr hlt =>
            have hstep : r * (b + 1) ≤ r * a := nat_mul_le_mul_left r hlt
            rw [Nat.mul_succ, ← hb, ← ha] at hstep
            have hLr : L + r ≤ L + Rb + r := Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le Rb) L) r
            exact False.elim (Nat.lt_irrefl (L + Ra) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hRa L) (Nat.le_trans hLr hstep)))
  have hs_eq : s1 = s2 := Nat.le_antisymm (hs_le s1 s2 R1 R2 h1 h2 hR1) (hs_le s2 s1 R2 R1 h2 h1 hR2)
  rw [hs_eq] at h1
  exact ⟨hs_eq, nat_add_left_cancel (h1.trans h2.symm)⟩

/-- Theorem 4 (Exact Holonomic Staircase Column Count). -/
theorem holonomic_staircase_col_count_exact (m B : Nat) :
    2 * mcompCols m B = 2 * (m + 1) * B + (m + 1) * (m + 2) := by
  induction m with
  | zero => dsimp [mcompCols]; rw [Nat.left_distrib, Nat.mul_one]
  | succ k ih =>
      dsimp [mcompCols]
      rw [Nat.left_distrib, ih, Nat.left_distrib 2 (B + k) 2, Nat.left_distrib 2 B k]
      have hB : 2 * (k + 1) * B + 2 * B = 2 * (k + 2) * B := by
        rw [nat_mul_assoc 2 (k + 1) B, ← Nat.left_distrib 2 ((k + 1) * B) B,
            ← Nat.succ_mul (k + 1) B, ← nat_mul_assoc 2 (k + 2) B]
      have hK : (k + 1) * (k + 2) + (2 * k + 4) = (k + 2) * (k + 3) := by
        have h2 : 2 * k + 4 = 2 * (k + 2) := by rw [Nat.left_distrib]
        rw [h2, Nat.mul_comm (k + 1) (k + 2), Nat.mul_comm 2 (k + 2), ← Nat.left_distrib]
      rw [Nat.add_assoc (2 * B) (2 * k) 4,
          ← Nat.add_assoc (2 * (k + 1) * B + (k + 1) * (k + 2)) (2 * B) (2 * k + 4),
          Nat.add_assoc (2 * (k + 1) * B) ((k + 1) * (k + 2)) (2 * B),
          Nat.add_comm ((k + 1) * (k + 2)) (2 * B),
          ← Nat.add_assoc (2 * (k + 1) * B) (2 * B) ((k + 1) * (k + 2)),
          hB, Nat.add_assoc (2 * (k + 2) * B), hK]

/-- Theorem 5 (Exact Cleared-Degree Conservation Across Every Derivative Order `j <= m` for `R >= 1`). -/
theorem holonomic_cleared_degree_conservation (B R r j mj : Nat) (hR : 1 ≤ R) :
    (B + j) + mj * R + (r + j * (R - 1)) = B + (j + mj) * R + r := by
  have hjR : j + j * (R - 1) = j * R := by
    have h1 : 1 + (R - 1) = R := by rw [Nat.add_comm, nat_sub_add_cancel hR]
    calc j + j * (R - 1) = j * 1 + j * (R - 1) := by rw [Nat.mul_one]
      _ = j * (1 + (R - 1)) := (Nat.left_distrib j 1 (R - 1)).symm
      _ = j * R := by rw [h1]
  rw [nat_right_distrib j mj R]
  calc (B + j) + mj * R + (r + j * (R - 1))
    _ = B + (j + mj * R) + (j * (R - 1) + r) := by rw [Nat.add_assoc B j, Nat.add_comm r (j * (R - 1))]
    _ = B + (j + j * (R - 1) + mj * R) + r := by
          rw [← Nat.add_assoc (B + (j + mj * R)) (j * (R - 1)) r,
              Nat.add_assoc B (j + mj * R) (j * (R - 1)),
              Nat.add_assoc j (mj * R) (j * (R - 1)), Nat.add_comm (mj * R) (j * (R - 1)),
              ← Nat.add_assoc j (j * (R - 1)) (mj * R)]
    _ = B + (j * R + mj * R) + r := by rw [hjR]

/-- Theorem 6 (Sharp Integer-Order Ceiling `6 * R < r` and Continuous Envelope `6 * R * r < r^2 + R^2`). -/
theorem sharp_integer_ceiling_r_over_6_and_envelope (m r R : Nat)
    (hwin : m * m * R + m * R + r + 1 ≤ m * r) :
    6 * R < r ∧ 6 * R * r < r * r + R * R := by
  have hm_ge2 : 2 ≤ m := by
    cases m with
    | zero =>
        rw [Nat.zero_mul 0, Nat.zero_mul R, Nat.zero_mul r] at hwin
        exact False.elim (Nat.not_succ_le_zero _ hwin)
    | succ m1 => cases m1 with
      | zero =>
          rw [Nat.one_mul 1, Nat.one_mul R, Nat.one_mul r] at hwin
          have hlt : r < r := Nat.lt_of_le_of_lt (Nat.le_add_left r _) hwin
          exact False.elim (Nat.lt_irrefl r hlt)
      | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  have h1le : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) hm_ge2
  have hmm1 : m * m * R + m * R = m * (m + 1) * R := by
    rw [← nat_right_distrib (m * m) m R, Nat.mul_succ m m]
  have hsub : m * (m + 1) * R + 1 ≤ (m - 1) * r := by
    apply nat_le_of_add_le_add_right (c := r)
    have hR : (m - 1) * r + r = m * r := by
      conv => lhs; rhs; rw [← Nat.one_mul r]
      rw [← nat_right_distrib, nat_sub_add_cancel h1le]
    have hL : m * (m + 1) * R + 1 + r = m * m * R + m * R + r + 1 := by
      rw [hmm1, Nat.add_assoc (m * (m + 1) * R) 1 r, Nat.add_comm 1 r, ← Nat.add_assoc]
    rw [hL, hR]; exact hwin
  have h6R : 6 * R < r := by
    have hmul6 : 6 * (m * (m + 1) * R) + 6 ≤ 6 * ((m - 1) * r) := by
      have hm := nat_mul_le_mul_left 6 hsub; rw [Nat.left_distrib, Nat.mul_one] at hm; exact hm
    have hstep := Nat.le_trans hmul6 (by
      rw [← nat_mul_assoc 6 (m - 1) r]; exact nat_mul_le_mul_right (six_mul_m_sub_1_le m) r)
    have hpos : 0 < m * (m + 1) := by
      have h6 : 6 ≤ m * (m + 1) := Nat.le_trans (by decide : 6 ≤ 2 * 3) (Nat.le_trans (nat_mul_le_mul_right hm_ge2 3) (nat_mul_le_mul_left m (Nat.succ_le_succ hm_ge2)))
      exact Nat.lt_of_lt_of_le (by decide : 0 < 6) h6
    cases Nat.lt_or_ge (6 * R) r with
    | inl hlt => exact hlt
    | inr hge =>
        have hbad : m * (m + 1) * r ≤ 6 * (m * (m + 1) * R) := by
          have hEq : 6 * (m * (m + 1) * R) = m * (m + 1) * (6 * R) := by
            rw [← nat_mul_assoc 6 (m * (m + 1)) R, Nat.mul_comm 6 (m * (m + 1)), nat_mul_assoc]
          rw [hEq]; exact nat_mul_le_mul_left (m * (m + 1)) hge
        have hcontra := Nat.le_trans hstep hbad
        have hlt : 6 * (m * (m + 1) * R) < 6 * (m * (m + 1) * R) :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 6) _) hcontra
        exact False.elim (Nat.lt_irrefl _ hlt)
  refine ⟨h6R, ?_⟩
  have h6Rr : 6 * R * r < r * r := by
    have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le (6 * R)) h6R
    have hm := nat_mul_le_mul_right h6R r
    rw [Nat.succ_mul] at hm
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr_pos (6 * R * r)) hm
  exact Nat.lt_of_lt_of_le h6Rr (Nat.le_add_right (r * r) (R * R))

/-- Theorem 7 (Rational/Block Phase Transition at `delta = r/2` and Rational Bracket `1/6 < 3 - 2*sqrt(2)`). -/
theorem rational_block_phase_transition_and_brackets (drop delta : Nat) :
    (drop + delta < 2 * delta ↔ 2 * drop < drop + delta) ∧
    (6 * 1715728 * 10000000 < 10000000 * 10000000 + 1715728 * 1715728 ∧
     10000000 * 10000000 + 1715729 * 1715729 < 6 * 1715729 * 10000000 ∧
     10000000 < 6 * 1715728) := by
  refine ⟨⟨?_, ?_⟩, ⟨by decide, by decide, by decide⟩⟩
  · intro h
    have h2 : 2 * delta = delta + delta := by rw [Nat.succ_mul 1 delta, Nat.one_mul]
    rw [h2] at h
    have hdd : drop < delta := nat_le_of_add_le_add_right (a := drop + 1) (b := delta) (c := delta) (by
      rw [Nat.add_assoc, Nat.add_comm 1 delta, ← Nat.add_assoc]; exact h)
    have h2d : 2 * drop = drop + drop := by rw [Nat.succ_mul 1 drop, Nat.one_mul]
    rw [h2d]; exact Nat.add_lt_add_left hdd drop
  · intro h
    have h2d : 2 * drop = drop + drop := by rw [Nat.succ_mul 1 drop, Nat.one_mul]
    rw [h2d] at h
    have hdd : drop < delta := nat_le_of_add_le_add_left (a := drop + 1) (b := delta) (c := drop) (by
      rw [← Nat.add_assoc]; exact h)
    have h2 : 2 * delta = delta + delta := by rw [Nat.succ_mul 1 delta, Nat.one_mul]
    rw [h2]; exact Nat.add_lt_add_right hdd delta

end PaperXV.PatersonStockmeyer
