-- Discrete algebraic core of Theorem A (Principal-Partition Edmonds-Parseval):
-- principal contraction condition, dual-rank Edmonds partition inequality,
-- Parseval/Cauchy-Schwarz exponent algebra (both signed directions), p >= 9
-- contraction monotonicity, Paper XVI exponent equality min(2(d - r), d - 2) = 2(d - r),
-- and odd-row reduction dominance. Zero explicit imports, literal [] axioms.

namespace UnconditionalMultilimbP1Closure.PrincipalPartitionEdmonds

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add a (b * k) b, ih]

private theorem nAddRightCancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

private theorem nLeOfAddLeAddRight {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem nLeOfAddLeAddLeft {a b c : Nat} (h : c + a <= c + b) : a <= b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact nLeOfAddLeAddRight h

private theorem nAddSubCancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih

private theorem nSubAddCancel {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m => rw [Nat.succ_sub_succ, ← Nat.add_assoc, ih (Nat.le_of_succ_le_succ h)]

private theorem nSubEqOfAddEq {a b c : Nat} (h : c + b = a) : a - b = c := by
  rw [← h, nAddSubCancel c b]

private theorem nPowMonoBase : ∀ (e a b : Nat), a <= b -> a ^ e <= b ^ e
  | 0, _, _, _ => Nat.le_refl 1
  | e + 1, a, b, h => Nat.mul_le_mul (nPowMonoBase e a b h) h

private theorem nPowTwo (a : Nat) : a ^ 2 = a * a := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem nPowMulTwo (a e : Nat) : (a ^ e) ^ 2 = (a * a) ^ e := by
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [nPowTwo, Nat.pow_succ, Nat.pow_succ, nMulAssoc (a ^ k) a (a ^ k * a),
        Nat.mul_comm a (a ^ k * a), nMulAssoc (a ^ k) a a,
        ← nMulAssoc (a ^ k) (a ^ k) (a * a), ← nPowTwo (a ^ k), ih]

private theorem nPowAdd (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih => rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, nMulAssoc]

/-- Principal-partition contraction (truncated Nat form with Delta(B) >= 0):
    maximality Delta(B union C) <= Delta(B) implies |C| <= 2 * rk_{M'}(C). -/
theorem principal_contraction_edmonds_nat (b c rkB rkC : Nat)
    (hB : 2 * rkB <= b)
    (hmax : (b + c) - 2 * (rkB + rkC) <= b - 2 * rkB) :
    c <= 2 * rkC := by
  cases Nat.le_total (2 * (rkB + rkC)) (b + c) with
  | inl hle =>
    have h1 : (b + c) - 2 * (rkB + rkC) + 2 * (rkB + rkC) <= (b - 2 * rkB) + 2 * (rkB + rkC) :=
      Nat.add_le_add_right hmax (2 * (rkB + rkC))
    rw [nSubAddCancel hle, Nat.mul_add 2 rkB rkC, ← Nat.add_assoc (b - 2 * rkB),
        nSubAddCancel hB] at h1
    exact nLeOfAddLeAddLeft h1
  | inr hge =>
    have h1 : b + c <= b + 2 * rkC := by
      have h2 : 2 * rkB + 2 * rkC <= b + 2 * rkC := Nat.add_le_add_right hB (2 * rkC)
      rw [Nat.mul_add 2 rkB rkC] at hge
      exact Nat.le_trans hge h2
    exact nLeOfAddLeAddLeft h1

/-- Principal-partition contraction (unconditional cleared-subtraction form equivalent
    to Delta(B union C) <= Delta(B) over Z): no sign hypothesis on Delta(B) required. -/
theorem principal_contraction_edmonds_cleared (b c rkB rkC : Nat)
    (hmax : (b + c) + 2 * rkB <= b + 2 * (rkB + rkC)) :
    c <= 2 * rkC := by
  rw [Nat.mul_add 2 rkB rkC, ← Nat.add_assoc b (2 * rkB) (2 * rkC),
      Nat.add_assoc b c (2 * rkB), Nat.add_comm c (2 * rkB),
      ← Nat.add_assoc b (2 * rkB) c] at hmax
  exact nLeOfAddLeAddLeft hmax

/-- Exact dual-rank identity for (M')^* on E' \ S:
    |S| + 2 * rk_{(M')^*}(E' \ S) = 2 * k' + (2 * rk_{M'}(S) - |S|). -/
theorem dual_rank_edmonds_exact_identity (m' d' s rkS : Nat)
    (hs : s <= m') (hd : d' <= m') (hsub : d' <= (m' - s) + rkS) (hedm : s <= 2 * rkS) :
    s + 2 * ((m' - s) + rkS - d') = 2 * (m' - d') + (2 * rkS - s) := by
  have hL : (s + 2 * ((m' - s) + rkS - d')) + 2 * d' = 2 * m' + 2 * rkS - s := by
    have hstep1 : 2 * ((m' - s) + rkS - d') + 2 * d' = 2 * ((m' - s) + rkS) := by
      rw [← Nat.mul_add 2 ((m' - s) + rkS - d') d', nSubAddCancel hsub]
    have hstep2 : s + 2 * ((m' - s) + rkS) = (2 * m' + 2 * rkS) - s := by
      apply Eq.symm; apply nSubEqOfAddEq
      rw [Nat.mul_add 2 (m' - s) rkS, Nat.add_comm (2 * (m' - s)) (2 * rkS),
          ← Nat.add_assoc s (2 * rkS), Nat.add_assoc (s + 2 * rkS) (2 * (m' - s)) s,
          Nat.add_comm (2 * (m' - s)) s, ← Nat.add_assoc (s + 2 * rkS) s,
          Nat.add_comm s (2 * rkS), Nat.add_assoc (2 * rkS) s s,
          Nat.add_assoc (2 * rkS) (s + s), ← Nat.two_mul s, ← Nat.mul_add 2 s (m' - s),
          Nat.add_comm s (m' - s), nSubAddCancel hs, Nat.add_comm (2 * rkS) (2 * m')]
    rw [Nat.add_assoc, hstep1, hstep2]
  have hR : (2 * (m' - d') + (2 * rkS - s)) + 2 * d' = 2 * m' + 2 * rkS - s := by
    have hstep3 : 2 * (m' - d') + 2 * d' = 2 * m' := by
      rw [← Nat.mul_add 2 (m' - d') d', nSubAddCancel hd]
    rw [Nat.add_assoc, Nat.add_comm (2 * rkS - s) (2 * d'), ← Nat.add_assoc, hstep3]
    apply Eq.symm; apply nSubEqOfAddEq
    rw [Nat.add_assoc, nSubAddCancel hedm]
  exact nAddRightCancel (hL.trans hR.symm)

/-- Edmonds Matroid Partition inequality for the dual matroid (M')^*:
    |S| + 2 * rk_{(M')^*}(E' \ S) >= 2 * k' where k' = m' - d'. -/
theorem dual_rank_edmonds_partition_ineq (m' d' s rkS : Nat)
    (hs : s <= m') (hd : d' <= m') (hsub : d' <= (m' - s) + rkS) (hedm : s <= 2 * rkS) :
    2 * (m' - d') <= s + 2 * ((m' - s) + rkS - d') := by
  rw [dual_rank_edmonds_exact_identity m' d' s rkS hs hd hsub hedm]
  exact Nat.le_add_right (2 * (m' - d')) (2 * rkS - s)

/-- Exact Parseval exponent algebra (d >= r):
    2 * d' - m' = 2 * (d - r) + Delta(B) where m' = 2r - b, d' = d - rkB. -/
theorem parseval_exponent_pos_identity (r d b rkB : Nat)
    (hb : b <= 2 * r) (hrk : rkB <= d) (hB : 2 * rkB <= b) (hrd : r <= d) :
    2 * (d - rkB) - (2 * r - b) = 2 * (d - r) + (b - 2 * rkB) := by
  apply nSubEqOfAddEq
  have h1 : (2 * (d - r) + (b - 2 * rkB)) + (2 * r - b) + 2 * rkB = 2 * d := by
    calc
      (2 * (d - r) + (b - 2 * rkB)) + (2 * r - b) + 2 * rkB
          = 2 * (d - r) + ((b - 2 * rkB) + 2 * rkB) + (2 * r - b) := by
            rw [Nat.add_assoc (2 * (d - r) + (b - 2 * rkB)) (2 * r - b) (2 * rkB),
                Nat.add_comm (2 * r - b) (2 * rkB),
                ← Nat.add_assoc (2 * (d - r) + (b - 2 * rkB)) (2 * rkB) (2 * r - b),
                Nat.add_assoc (2 * (d - r)) (b - 2 * rkB) (2 * rkB)]
      _ = 2 * (d - r) + (b + (2 * r - b)) := by rw [nSubAddCancel hB, Nat.add_assoc]
      _ = 2 * (d - r) + 2 * r := by rw [Nat.add_comm b (2 * r - b), nSubAddCancel hb]
      _ = 2 * d := by rw [← Nat.mul_add 2 (d - r) r, nSubAddCancel hrd]
  have h2 : 2 * (d - rkB) + 2 * rkB = 2 * d := by
    rw [← Nat.mul_add 2 (d - rkB) rkB, nSubAddCancel hrk]
  exact nAddRightCancel (h1.trans h2.symm)

/-- Exact Parseval exponent algebra (complementary direction m' - 2 * d' = 2 * (r - d) - Delta(B)):
    holds whenever d <= r and Delta(B) <= 2 * (r - d). -/
theorem parseval_exponent_neg_identity (r d b rkB : Nat)
    (hb : b <= 2 * r) (hrk : rkB <= d) (hB : 2 * rkB <= b)
    (hdr : d <= r) (hdel : b - 2 * rkB <= 2 * (r - d)) :
    (2 * r - b) - 2 * (d - rkB) = 2 * (r - d) - (b - 2 * rkB) := by
  apply nSubEqOfAddEq
  have hrearr : ∀ (x y z w : Nat), (x + y) + (z + w) = (x + z) + (y + w) := fun x y z w => by
    rw [Nat.add_assoc x y (z + w), ← Nat.add_assoc y z w, Nat.add_comm y z,
        Nat.add_assoc z y w, ← Nat.add_assoc x z (y + w)]
  have h1 : (2 * (r - d) - (b - 2 * rkB)) + 2 * (d - rkB) + b = 2 * r := by
    calc
      (2 * (r - d) - (b - 2 * rkB)) + 2 * (d - rkB) + b
          = ((2 * (r - d) - (b - 2 * rkB)) + 2 * (d - rkB)) + ((b - 2 * rkB) + 2 * rkB) :=
            congrArg (_ + ·) (nSubAddCancel hB).symm
      _ = ((2 * (r - d) - (b - 2 * rkB)) + (b - 2 * rkB)) + (2 * (d - rkB) + 2 * rkB) :=
            hrearr _ _ _ _
      _ = 2 * (r - d) + 2 * d := by
            rw [nSubAddCancel hdel, ← Nat.mul_add 2 (d - rkB) rkB, nSubAddCancel hrk]
      _ = 2 * r := by rw [← Nat.mul_add 2 (r - d) d, nSubAddCancel hdr]
  exact nAddRightCancel (h1.trans (nSubAddCancel hb).symm)

/-- Universal sign-free Parseval exponent balance: 2 * d' + 2 * r + 2 * rkB = m' + 2 * d + b. -/
theorem parseval_exponent_universal_balance (r d b rkB : Nat) (hb : b <= 2 * r) (hrk : rkB <= d) :
    2 * (d - rkB) + 2 * r + 2 * rkB = (2 * r - b) + 2 * d + b := by
  have hL : 2 * (d - rkB) + 2 * r + 2 * rkB = 2 * d + 2 * r := by
    rw [Nat.add_assoc (2 * (d - rkB)) (2 * r) (2 * rkB), Nat.add_comm (2 * r) (2 * rkB),
        ← Nat.add_assoc (2 * (d - rkB)) (2 * rkB) (2 * r), ← Nat.mul_add 2 (d - rkB) rkB,
        nSubAddCancel hrk]
  have hR : (2 * r - b) + 2 * d + b = 2 * d + 2 * r := by
    rw [Nat.add_assoc (2 * r - b) (2 * d) b, Nat.add_comm (2 * d) b,
        ← Nat.add_assoc (2 * r - b) b (2 * d), nSubAddCancel hb, Nat.add_comm (2 * r) (2 * d)]
  exact hL.trans hR.symm

/-- Exact Cauchy-Schwarz + Parseval p-exponent balance: 4 * k' + 2 * (2 * d' - m') = 2 * m'. -/
theorem parseval_cauchy_schwarz_p_exponent_balance (m' d' : Nat)
    (hdm : d' <= m') (hm2d : m' <= 2 * d') :
    4 * (m' - d') + 2 * (2 * d' - m') = 2 * m' := by
  have h1 : 4 * (m' - d') + 4 * d' = 4 * m' := by
    rw [← Nat.mul_add 4 (m' - d') d', nSubAddCancel hdm]
  have h2 : 2 * (2 * d' - m') + 2 * m' = 4 * d' := by
    rw [← Nat.mul_add 2 (2 * d' - m') m', nSubAddCancel hm2d, ← nMulAssoc 2 2 d']
  have h3 : (4 * (m' - d') + 2 * (2 * d' - m')) + 2 * m' = 2 * m' + 2 * m' := by
    rw [Nat.add_assoc, h2, h1, ← nAddMul 2 2 m']
  exact nAddRightCancel h3

/-- Monotonicity 3^(2*delta) = 9^delta <= p^delta for every prime p >= 9. -/
theorem nine_le_p_power_mono (p delta : Nat) (hp : 9 <= p) :
    (3 ^ delta) ^ 2 <= p ^ delta := by
  rw [nPowMulTwo 3 delta]
  exact nPowMonoBase delta 9 p hp

/-- Cleared-denominator squared form of (3 / sqrt(p))^delta <= 1 for p >= 9:
    (3^(A + delta))^2 * p^A <= (3^A)^2 * p^(A + delta). -/
theorem theorem_a_contraction_factor_le_one (p A delta : Nat) (hp : 9 <= p) :
    (3 ^ (A + delta)) ^ 2 * p ^ A <= (3 ^ A) ^ 2 * p ^ (A + delta) := by
  rw [nPowAdd 3 A delta, nPowAdd p A delta]
  have hmul : (3 ^ A * 3 ^ delta) ^ 2 = (3 ^ A) ^ 2 * (3 ^ delta) ^ 2 := by
    rw [nPowTwo, nPowTwo, nPowTwo, nMulAssoc (3 ^ A) (3 ^ delta) (3 ^ A * 3 ^ delta),
        Nat.mul_comm (3 ^ delta) (3 ^ A * 3 ^ delta), nMulAssoc (3 ^ A) (3 ^ delta) (3 ^ delta),
        ← nMulAssoc (3 ^ A) (3 ^ A) (3 ^ delta * 3 ^ delta)]
  rw [hmul, nPowMulTwo 3 A, nPowMulTwo 3 delta]
  change 9 ^ A * 9 ^ delta * p ^ A <= 9 ^ A * (p ^ A * p ^ delta)
  have hstep : 9 ^ A * 9 ^ delta * p ^ A <= 9 ^ A * p ^ delta * p ^ A :=
    Nat.mul_le_mul_right (p ^ A) (Nat.mul_le_mul_left (9 ^ A) (nPowMonoBase delta 9 p hp))
  rw [Nat.mul_comm (p ^ A) (p ^ delta), ← nMulAssoc (9 ^ A) (p ^ delta) (p ^ A)]
  exact hstep

/-- Exact Paper XVI exponent equality: min(2(d - r), d - 2) = 2(d - r) for all r <= d <= 2r - 2. -/
theorem paper16_exponent_min_eq (r d : Nat) (hrd : r <= d) (hd2 : d <= 2 * r - 2) :
    (if 2 * (d - r) <= d - 2 then 2 * (d - r) else d - 2) = 2 * (d - r) := by
  have hle : 2 * (d - r) <= d - 2 := by
    cases r with
    | zero =>
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd2
      rw [hd0]; exact Nat.le_refl 0
    | succ k =>
      have h2r' : 2 <= 2 * (k + 1) := by rw [Nat.mul_succ]; exact Nat.le_add_left 2 (2 * k)
      have hd2' : d + 2 <= 2 * (k + 1) := by
        have h := Nat.add_le_add_right hd2 2
        rw [nSubAddCancel h2r'] at h
        exact h
      have h2d : 2 <= d := by
        have h1 : (k + 1) + 2 <= 2 * (k + 1) := Nat.le_trans (Nat.add_le_add_right hrd 2) hd2'
        rw [Nat.two_mul (k + 1)] at h1
        exact Nat.le_trans (nLeOfAddLeAddLeft h1) hrd
      have hsum : 2 * (d - (k + 1)) + 2 + 2 * (k + 1) <= (d - 2) + 2 + 2 * (k + 1) := by
        have hL : 2 * (d - (k + 1)) + 2 * (k + 1) = 2 * d := by
          rw [← Nat.mul_add 2 (d - (k + 1)) (k + 1), nSubAddCancel hrd]
        rw [Nat.add_assoc (2 * (d - (k + 1))) 2 (2 * (k + 1)),
            Nat.add_comm 2 (2 * (k + 1)), ← Nat.add_assoc, hL,
            nSubAddCancel h2d, Nat.two_mul d, Nat.add_assoc d d 2]
        exact Nat.add_le_add_left hd2' d
      exact nLeOfAddLeAddRight (nLeOfAddLeAddRight hsum)
  split
  · rfl
  · next h => exact False.elim (h hle)

/-- Boundary check at d = 2r - 1: 2 * (d - r) = 2r - 2 for all r >= 1. -/
theorem paper16_boundary_two_r_minus_one (r : Nat) (hr : 1 <= r) :
    2 * ((2 * r - 1) - r) = 2 * r - 2 := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero 0 hr)
  | succ k =>
    have h1 : 2 * (k + 1) - 1 = k + (k + 1) := by
      rw [Nat.two_mul (k + 1), Nat.add_succ (k + 1) k, nAddSubCancel (k + 1 + k) 1,
          Nat.add_comm (k + 1) k]
    rw [h1, nAddSubCancel k (k + 1), Nat.mul_succ, nAddSubCancel (2 * k) 2]

/-- Reduced-matrix rank drop dominance: d - d_odd <= r - k implies k <= d_odd and d - r <= d_odd - k. -/
theorem odd_reduction_rank_drop_dominates (r d k d_odd : Nat)
    (hkr : k <= r) (hrd : r <= d) (hdd : d_odd <= d) (hdrop : d - d_odd <= r - k) :
    k <= d_odd ∧ d - r <= d_odd - k := by
  have h1 : d + k <= d_odd + r := by
    have hstep := Nat.add_le_add_right (Nat.add_le_add_left hdrop d_odd) k
    rw [Nat.add_comm d_odd (d - d_odd), nSubAddCancel hdd,
        Nat.add_assoc d_odd (r - k) k, nSubAddCancel hkr] at hstep
    exact hstep
  have hk_dodd : k <= d_odd := by
    have h2 : r + k <= r + d_odd := by
      rw [Nat.add_comm r d_odd]
      exact Nat.le_trans (Nat.add_le_add_right hrd k) h1
    exact nLeOfAddLeAddLeft h2
  have hgap : d - r <= d_odd - k := by
    have h3 : (d - r) + (r + k) <= (d_odd - k) + (r + k) := by
      rw [← Nat.add_assoc (d - r) r k, nSubAddCancel hrd,
          Nat.add_comm r k, ← Nat.add_assoc (d_odd - k) k r, nSubAddCancel hk_dodd]
      exact h1
    exact nLeOfAddLeAddRight h3
  exact ⟨hk_dodd, hgap⟩

/-- Duplicate-pair odd reduction strictly improves (or matches) Theorem A's bound for all p >= 9. -/
theorem odd_reduction_improves_theorem_a_bound (p r d k d_odd : Nat)
    (hp : 9 <= p) (hkr : k <= r) (hrd : r <= d) (hdd : d_odd <= d) (hdrop : d - d_odd <= r - k) :
    (3 ^ (d_odd - k)) ^ 2 * p ^ (d - r) <= (3 ^ (d - r)) ^ 2 * p ^ (d_odd - k) := by
  have hle : d - r <= d_odd - k := (odd_reduction_rank_drop_dominates r d k d_odd hkr hrd hdd hdrop).2
  have hdecomp : (d - r) + ((d_odd - k) - (d - r)) = d_odd - k := by
    rw [Nat.add_comm, nSubAddCancel hle]
  rw [← hdecomp]
  exact theorem_a_contraction_factor_le_one p (d - r) ((d_odd - k) - (d - r)) hp

end UnconditionalMultilimbP1Closure.PrincipalPartitionEdmonds
