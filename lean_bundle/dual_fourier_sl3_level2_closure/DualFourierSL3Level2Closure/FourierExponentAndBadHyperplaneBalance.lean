-- Standalone zero-import Lean 4.37.1 leaf 2 for Paper L (Dual-Fourier SL_3
-- Monodromy Level-2 Closure): exact dual-Fourier p-exponent balance on good x
-- (3(k - 2) + 1 + (k + 2) = 4k - 3 => p^{-3/2}), exact bad-hyperplane exponent
-- balance (3(k - 3) + 1 + (k + 2) + 2 = 4k - 4 => p^{-2}), generalized q-variable
-- master exponent law, exact GOS Betti ceiling (|S| - 1)*3^{m_t} + 3^{m_t} <= m_t*3^{m_t},
-- and exact secp256k1 margin beats 9/p by > 90 bits at r = 18 and > 60 bits at r = 37.
-- Zero explicit imports, literal [] axioms.

namespace DualFourierSL3Level2Closure.FourierExponentAndBadHyperplaneBalance

private theorem nSubAddCancel {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m =>
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, ih (Nat.le_of_succ_le_succ h)]

private theorem nAddLeftCancel {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ m ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

private theorem nMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add a (b * k) b, ih]

private theorem nPowAdd (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, nMulAssoc]

private theorem nPowMonoExp (a m n : Nat) (ha : 1 <= a) (hmn : m <= n) : a ^ m <= a ^ n := by
  have heq : m + (n - m) = n := by rw [Nat.add_comm, nSubAddCancel hmn]
  rw [← heq, nPowAdd]
  have hpos : 1 <= a ^ (n - m) := by
    induction (n - m) with
    | zero => exact Nat.le_refl 1
    | succ k ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul ih ha
  have hmul := Nat.mul_le_mul_left (a ^ m) hpos
  rw [Nat.mul_one] at hmul
  exact hmul

/-- Cardinality balance of E = (I_1 \ {i_*}) \sqcup J_x \sqcup J_t for |E| = 2k, |I_1| = k - 1:
    if (k - 2) + m_x + m_t = 2k (with k >= 2), then m_x + m_t = k + 2. -/
theorem dual_partition_count_balance (k m_x m_t : Nat) (hk : 2 <= k)
    (hpart : (k - 2) + m_x + m_t = 2 * k) :
    m_x + m_t = k + 2 := by
  have h2 : (k - 2) + (m_x + m_t) = (k - 2) + (k + 2) := by
    rw [← Nat.add_assoc, hpart, Nat.two_mul]
    rw [← Nat.add_assoc, Nat.add_comm (k - 2) k, Nat.add_assoc, nSubAddCancel hk]
  exact nAddLeftCancel h2

/-- Good-x dual-Fourier p-exponent balance (cleared of denominator 2):
    3(k - 2) [L^1 Parseval on x] + 1 [1D t-cancellation] + (m_x + m_t) [pointwise 3*sqrt(p)]
    + 3 [net p^{-3/2} saving] = 4k [denominator p^{2k}]. -/
theorem good_x_fourier_exponent_three_halves (k m_x m_t : Nat) (hk : 2 <= k)
    (hsum : m_x + m_t = k + 2) :
    3 * (k - 2) + 1 + (m_x + m_t) + 3 = 4 * k := by
  rw [hsum]
  have h3k : 3 * (k - 2) + 6 = 3 * k := by
    have h1 : 3 * (k - 2) + 3 * 2 = 3 * ((k - 2) + 2) := (Nat.mul_add 3 (k - 2) 2).symm
    rw [nSubAddCancel hk] at h1
    exact h1
  have hstep : 3 * (k - 2) + 1 + (k + 2) + 3 = (3 * (k - 2) + 6) + k := by
    rw [Nat.add_assoc (3 * (k - 2)) 1 (k + 2), Nat.add_assoc (3 * (k - 2)) (1 + (k + 2)) 3]
    have hc : 1 + (k + 2) + 3 = 6 + k := by
      rw [Nat.add_comm k 2, ← Nat.add_assoc 1 2 k, Nat.add_comm (1 + 2) k,
          Nat.add_assoc k 3 3, Nat.add_comm k 6]
    rw [hc, ← Nat.add_assoc]
  rw [hstep, h3k, Nat.succ_mul 3 k]

/-- Bad-hyperplane dual-Fourier p-exponent balance (cleared of denominator 2):
    3(k - 3) [free x] + 1 [eliminated x_{i0}] + (m_x + m_t) [J_x, J_t] + 2 [trivial t-sum p]
    + 4 [net p^{-2} saving] = 4k [denominator p^{2k}]. -/
theorem bad_hyperplane_fourier_exponent_two (k m_x m_t : Nat) (hk : 3 <= k)
    (hsum : m_x + m_t = k + 2) :
    3 * (k - 3) + 1 + (m_x + m_t) + 2 + 4 = 4 * k := by
  rw [hsum]
  have h3k : 3 * (k - 3) + 9 = 3 * k := by
    have h1 : 3 * (k - 3) + 3 * 3 = 3 * ((k - 3) + 3) := (Nat.mul_add 3 (k - 3) 3).symm
    rw [nSubAddCancel hk] at h1
    exact h1
  have hstep : 3 * (k - 3) + 1 + (k + 2) + 2 + 4 = (3 * (k - 3) + 9) + k := by
    rw [Nat.add_assoc (3 * (k - 3)) 1 (k + 2),
        Nat.add_assoc (3 * (k - 3)) (1 + (k + 2)) 2,
        Nat.add_assoc (3 * (k - 3)) (1 + (k + 2) + 2) 4]
    have hc : 1 + (k + 2) + 2 + 4 = 9 + k := by
      rw [Nat.add_comm k 2, ← Nat.add_assoc 1 2 k, Nat.add_comm (1 + 2) k,
          Nat.add_assoc k 3 2, Nat.add_assoc k 5 4, Nat.add_comm k 9]
    rw [hc, ← Nat.add_assoc]
  rw [hstep, h3k, Nat.succ_mul 3 k]

/-- Generalized q-variable good-fiber exponent identity (cleared of denominator 2):
    holding k' - q dual variables in L^1 Parseval and obtaining q/2-cancellation in the
    remaining q variables saves (2*d_odd - m + q)/2 powers of p on good fibers. -/
theorem generalized_q_variable_master_exponent (m d_odd kprime q : Nat)
    (hk' : kprime + d_odd = m) (hq : q <= kprime) (hpos : m <= 2 * d_odd) :
    3 * (kprime - q) + q + (m - (kprime - q)) + (2 * d_odd - m + q) = 2 * m := by
  have hkq_le_m : kprime - q <= m :=
    Nat.le_trans (Nat.sub_le kprime q) (Nat.le_trans (Nat.le_add_right kprime d_odd) (Nat.le_of_eq hk'))
  have h1 : 3 * (kprime - q) + q + (m - (kprime - q)) = 2 * (kprime - q) + q + m := by
    have hsplit : 3 * (kprime - q) = 2 * (kprime - q) + (kprime - q) := Nat.succ_mul 2 (kprime - q)
    rw [hsplit, Nat.add_assoc (2 * (kprime - q)) (kprime - q) q,
        Nat.add_comm (kprime - q) q, ← Nat.add_assoc (2 * (kprime - q)) q (kprime - q),
        Nat.add_assoc (2 * (kprime - q) + q) (kprime - q) (m - (kprime - q)),
        Nat.add_comm (kprime - q) (m - (kprime - q)), nSubAddCancel hkq_le_m]
  rw [h1]
  have h2 : 2 * (kprime - q) + q + m + (2 * d_odd - m + q) = 2 * (kprime - q) + 2 * q + 2 * d_odd := by
    rw [Nat.add_assoc (2 * (kprime - q)) q m,
        Nat.add_assoc (2 * (kprime - q)) (q + m) (2 * d_odd - m + q)]
    have hc : q + m + (2 * d_odd - m + q) = 2 * q + 2 * d_odd := by
      rw [Nat.add_assoc q m (2 * d_odd - m + q), ← Nat.add_assoc m (2 * d_odd - m) q,
          Nat.add_comm m (2 * d_odd - m), nSubAddCancel hpos,
          Nat.add_comm (2 * d_odd) q, ← Nat.add_assoc q q (2 * d_odd), ← Nat.two_mul q]
    rw [hc, ← Nat.add_assoc]
  rw [h2, ← Nat.mul_add 2 (kprime - q) q, nSubAddCancel hq, ← Nat.mul_add 2 kprime d_odd, hk']

/-- Codimension-c bad-locus exponent identity with trivial q-variable fiber bound p^q:
    eliminating c of the (k' - q) Parseval coordinates saves (2*d_odd - m + 2*c)/2 powers
    of p. Matching the good-fiber saving (2*d_odd - m + q)/2 therefore requires 2*c >= q
    (so codimension c = 1 hyperplanes suffice iff q <= 2). -/
theorem generalized_q_codim_c_bad_locus_exponent (m d_odd kprime q c : Nat)
    (hk' : kprime + d_odd = m) (hqc : q + c <= kprime) (hpos : m <= 2 * d_odd) :
    3 * (kprime - q - c) + c + (m - (kprime - q)) + 2 * q + (2 * d_odd - m + 2 * c) = 2 * m := by
  have hq : q <= kprime := Nat.le_trans (Nat.le_add_right q c) hqc
  have hc_le : c <= kprime - q := by
    have h1 : (kprime - q) + q = kprime := nSubAddCancel hq
    cases Nat.lt_or_ge (kprime - q) c with
    | inr hge => exact hge
    | inl hlt =>
      have hbad : kprime < q + c := by
        rw [← h1, Nat.add_comm (kprime - q) q]
        exact Nat.add_lt_add_left hlt q
      exact False.elim (Nat.not_lt_of_le hqc hbad)
  have hkq_le_m : kprime - q <= m :=
    Nat.le_trans (Nat.sub_le kprime q) (Nat.le_trans (Nat.le_add_right kprime d_odd) (Nat.le_of_eq hk'))
  have hstep1 : 3 * (kprime - q - c) + c + 2 * c = 3 * (kprime - q) := by
    rw [Nat.add_assoc, Nat.add_comm c (2 * c), ← Nat.succ_mul 2 c, ← Nat.mul_add 3 (kprime - q - c) c,
        nSubAddCancel hc_le]
  have hre : 3 * (kprime - q - c) + c + (m - (kprime - q)) + 2 * q + (2 * d_odd - m + 2 * c) =
      (3 * (kprime - q - c) + c + 2 * c) + (m - (kprime - q)) + 2 * q + (2 * d_odd - m) := by
    rw [Nat.add_assoc (3 * (kprime - q - c) + c) (m - (kprime - q)) (2 * q),
        Nat.add_assoc (3 * (kprime - q - c) + c) ((m - (kprime - q)) + 2 * q) (2 * d_odd - m + 2 * c),
        ← Nat.add_assoc ((m - (kprime - q)) + 2 * q) (2 * d_odd - m) (2 * c),
        Nat.add_comm ((m - (kprime - q)) + 2 * q + (2 * d_odd - m)) (2 * c),
        ← Nat.add_assoc (3 * (kprime - q - c) + c) (2 * c),
        Nat.add_assoc (3 * (kprime - q - c) + c + 2 * c) (m - (kprime - q)) (2 * q),
        Nat.add_assoc (3 * (kprime - q - c) + c + 2 * c) ((m - (kprime - q)) + 2 * q) (2 * d_odd - m)]
  rw [hre, hstep1]
  have hsplit : 3 * (kprime - q) + (m - (kprime - q)) = 2 * (kprime - q) + m := by
    rw [Nat.succ_mul 2 (kprime - q), Nat.add_assoc, Nat.add_comm (kprime - q) (m - (kprime - q)),
        nSubAddCancel hkq_le_m]
  rw [hsplit, Nat.add_assoc (2 * (kprime - q)) m (2 * q), Nat.add_comm m (2 * q),
      ← Nat.add_assoc (2 * (kprime - q)) (2 * q) m, Nat.add_assoc (2 * (kprime - q) + 2 * q) m (2 * d_odd - m),
      Nat.add_comm m (2 * d_odd - m), nSubAddCancel hpos,
      ← Nat.mul_add 2 (kprime - q) q, nSubAddCancel hq, ← Nat.mul_add 2 kprime d_odd, hk']

/-- Exact Grothendieck-Ogg-Shafarevich Betti ceiling on A^1 \ S(x):
    with 1 <= s <= m_t tame finite singularities, rank 3^{m_t}, and Swan_infty <= 3^{m_t},
    dim H_c^1 = (s - 1) * 3^{m_t} + swan <= m_t * 3^{m_t}. -/
theorem gos_betti_ceiling_on_line (s m_t swan : Nat)
    (hs1 : 1 <= s) (hsm : s <= m_t) (hswan : swan <= 3 ^ m_t) :
    (s - 1) * 3 ^ m_t + swan <= m_t * 3 ^ m_t := by
  have h1 : (s - 1) * 3 ^ m_t + swan <= (s - 1) * 3 ^ m_t + 3 ^ m_t :=
    Nat.add_le_add_left hswan _
  have h2 : (s - 1) * 3 ^ m_t + 3 ^ m_t = s * 3 ^ m_t := by
    rw [Nat.mul_comm (s - 1) (3 ^ m_t), ← Nat.mul_succ (3 ^ m_t) (s - 1),
        Nat.succ_eq_add_one, nSubAddCancel hs1, Nat.mul_comm]
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right (3 ^ m_t) hsm)

/-- Combined good-x + bad-hyperplane explicit constant consolidation:
    3^{m_x} * m_t * 3^{m_t} = m_t * 3^{k + 2} <= (r + 2) * 3^{r + 2},
    and excised points + bad hyperplanes satisfy m_t + 3 * (m_t - 1) <= 4 * (r + 2). -/
theorem level2_explicit_constant_consolidation (r k m_x m_t : Nat)
    (hkr : k <= r) (hsum : m_x + m_t = k + 2) :
    3 ^ m_x * (m_t * 3 ^ m_t) <= (r + 2) * 3 ^ (r + 2) ∧
    m_t + 3 * (m_t - 1) <= 4 * (r + 2) := by
  have hmt_le : m_t <= r + 2 := by
    have h1 : m_t <= m_x + m_t := Nat.le_add_left m_t m_x
    rw [hsum] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_right hkr 2)
  have hpow_eq : 3 ^ m_x * (m_t * 3 ^ m_t) = m_t * 3 ^ (k + 2) := by
    rw [Nat.mul_comm (3 ^ m_x) (m_t * 3 ^ m_t), nMulAssoc m_t (3 ^ m_t) (3 ^ m_x),
        Nat.mul_comm (3 ^ m_t) (3 ^ m_x), ← nPowAdd 3 m_x m_t, hsum]
  have h3_le : 3 ^ (k + 2) <= 3 ^ (r + 2) :=
    nPowMonoExp 3 (k + 2) (r + 2) (by decide : 1 <= 3) (Nat.add_le_add_right hkr 2)
  have hleft : 3 ^ m_x * (m_t * 3 ^ m_t) <= (r + 2) * 3 ^ (r + 2) := by
    rw [hpow_eq]; exact Nat.mul_le_mul hmt_le h3_le
  have hright : m_t + 3 * (m_t - 1) <= 4 * (r + 2) := by
    have hsub : 3 * (m_t - 1) <= 3 * m_t := Nat.mul_le_mul_left 3 (Nat.sub_le m_t 1)
    have h1 : m_t + 3 * (m_t - 1) <= m_t + 3 * m_t := Nat.add_le_add_left hsub m_t
    have h4 : m_t + 3 * m_t = 4 * m_t := by
      rw [Nat.add_comm m_t (3 * m_t), Nat.succ_mul 3 m_t]
    rw [h4] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 4 hmt_le)
  exact ⟨hleft, hright⟩

/-- Exact full-bound secp256k1 Level-2 improvement over Theorem A's 9/p, INCLUDING
    the +4*C*p^{-2} correction: C*p^{-3/2} + 4*C*p^{-2} < (9/p) / 2^B is equivalent to
    4*C*2^B < 9*p and (C*2^B)^2 * p < (9*p - 4*C*2^B)^2.
    Certifies > 95 bits at r = 18 and > 64 bits at r = 37 with zero approximation. -/
theorem secp256k1_level2_sl3_beats_9_over_p_r18_and_r37 :
    let p := 2 ^ 256 - 2 ^ 32 - 977
    let c18 := 20 * 3 ^ 20 * 2 ^ 95
    let c37 := 39 * 3 ^ 39 * 2 ^ 64
    (4 * c18 < 9 * p) ∧ (c18 ^ 2 * p < (9 * p - 4 * c18) ^ 2) ∧
    (4 * c37 < 9 * p) ∧ (c37 ^ 2 * p < (9 * p - 4 * c37) ^ 2) := by
  decide

/-- Theorem A contraction exit check: whenever max_B(|B| - 2*rk(B)) >= 1 at d_odd = k + 1,
    2*d' - m' >= 3, so Theorem A alone already yields <= 27 * p^{-3/2} <= (r + 2)*3^{r + 2}*p^{-3/2}. -/
theorem contraction_exit_dominates_level2 (r gap : Nat) (hr : 1 <= r) (hgap : 1 <= gap) :
    3 <= 2 + gap ∧ 27 <= (r + 2) * 3 ^ (r + 2) := by
  have h3 : 3 <= 2 + gap := Nat.add_le_add_left hgap 2
  have hr3 : 3 <= r + 2 := Nat.add_le_add_right hr 2
  have h27 : 27 <= 3 ^ (r + 2) := by
    have hp := nPowMonoExp 3 3 (r + 2) (by decide : 1 <= 3) hr3
    exact hp
  have hmul : 27 <= (r + 2) * 3 ^ (r + 2) := by
    have h1 := Nat.mul_le_mul (Nat.le_trans (by decide : 1 <= 3) hr3) h27
    rw [Nat.one_mul] at h1
    exact h1
  exact ⟨h3, hmul⟩

end DualFourierSL3Level2Closure.FourierExponentAndBadHyperplaneBalance
