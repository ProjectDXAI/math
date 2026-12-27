/-
Paper XVI Leaf 2: Solinas/Generic Circle-Gap Congruences, Schatten-4/3 Log-Free Gate Law,
Short-Interval Crossover, and Live 256-Bit secp256k1 570.91M / 363.45M Gate Certificates.
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVI.Secp256k1SolinasGates

private theorem mul_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_pure (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

private theorem nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

private theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih =>
    rw [Nat.mul_succ]
    exact nat_le_trans ih (nat_add_le_add_left (Nat.zero_le c) (c * _))

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact nat_mul_le_mul_left c h

private theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  nat_le_trans (nat_mul_le_mul_right h1 c) (nat_mul_le_mul_left b h2)

private theorem nat_succ_le_succ {a b : Nat} (h : a ≤ b) : Nat.succ a ≤ Nat.succ b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_pred_le_pred {a b : Nat} (h : a ≤ b) : Nat.pred a ≤ Nat.pred b := by
  induction h with
  | refl => exact Nat.le.refl
  | step h' ih =>
    rename_i k
    induction k with
    | zero => exact ih
    | succ _ _ => exact Nat.le.step ih

private theorem nat_le_of_succ_le_succ {a b : Nat} (h : Nat.succ a ≤ Nat.succ b) : a ≤ b :=
  nat_pred_le_pred h

private theorem nat_not_succ_le_zero (n : Nat) (h : Nat.succ n ≤ 0) : False := by
  generalize hz : (0 : Nat) = z at h
  induction h with
  | refl => exact Nat.noConfusion hz
  | step _ _ => exact Nat.noConfusion hz

private theorem nat_lt_irrefl (n : Nat) (h : n < n) : False := by
  induction n with
  | zero => exact nat_not_succ_le_zero 0 h
  | succ k ih => exact ih (nat_le_of_succ_le_succ h)

private theorem nat_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  nat_le_trans (nat_succ_le_succ h1) h2

private theorem nat_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  nat_le_trans h1 h2

private theorem nat_mul_lt_mul_of_pos_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := nat_mul_le_mul_right h c
  rw [mul_right_distrib, Nat.one_mul] at h1
  exact nat_le_trans (nat_add_le_add_left hc (a * c)) h1

private theorem nat_mul_lt_mul_of_pos_left {a b c : Nat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]
  exact nat_mul_lt_mul_of_pos_right h hc

private theorem nat_le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  match Nat.le_total a b with
  | Or.inl hab => exact hab
  | Or.inr hba =>
    match Nat.eq_or_lt_of_le hba with
    | Or.inl heq => rw [heq]; exact Nat.le.refl
    | Or.inr hlt =>
      exact False.elim (nat_lt_irrefl (a * c) (nat_lt_of_le_of_lt h (nat_mul_lt_mul_of_pos_right hlt hc)))

private theorem nat_pow_le_pow {a b : Nat} (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ k ih => rw [Nat.pow_succ, Nat.pow_succ]; exact nat_mul_le_mul ih h

private theorem nat_pow_mul_distrib (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih,
        mul_assoc_pure (a ^ k) (b ^ k) (a * b), ← mul_assoc_pure (b ^ k) a b,
        Nat.mul_comm (b ^ k) a, mul_assoc_pure a (b ^ k) b, ← mul_assoc_pure (a ^ k) a (b ^ k * b)]

private theorem nat_pow_4_eq (a : Nat) : a ^ 4 = a * a * a * a := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

/-- Theorem 8 (Exact Solinas Circle-Gap Congruence: p + Delta = L^2). -/
theorem solinas_circle_gap_congruence (L p Delta q r : Nat) (hsol : p + Delta = L * L) :
    L * (q * L + r) = q * p + (r * L + q * Delta) := by
  rw [Nat.left_distrib L (q * L) r, Nat.mul_comm L (q * L), mul_assoc_pure q L L,
      ← hsol, Nat.left_distrib q p Delta, Nat.mul_comm L r,
      Nat.add_assoc (q * p) (q * Delta) (r * L), Nat.add_comm (q * Delta) (r * L)]

/-- Theorem 9 (Exact Generic-Prime Circle-Gap Congruence: p = L^2 + Delta). -/
theorem generic_prime_circle_gap_congruence (L p Delta q r : Nat) (hgen : p = L * L + Delta) :
    L * (q * L + r) + q * Delta = q * p + r * L := by
  rw [hgen, Nat.left_distrib q (L * L) Delta, Nat.left_distrib L (q * L) r,
      Nat.mul_comm L (q * L), mul_assoc_pure q L L, Nat.mul_comm L r,
      Nat.add_assoc (q * (L * L)) (r * L) (q * Delta), Nat.add_comm (r * L) (q * Delta),
      ← Nat.add_assoc (q * (L * L)) (q * Delta) (r * L)]

def secpL : Nat := 2 ^ 128
def secpDelta : Nat := 2 ^ 32 + 977
def secpP : Nat := 2 ^ 256 - secpDelta

/-- Theorem 10 (Live 256-Bit secp256k1 Solinas Identity and Mod-12 Residue Classification). -/
theorem secp256k1_solinas_and_mod12_cert :
    secpP + secpDelta = secpL * secpL ∧ secpP % 12 = 7 ∧ secpP % 3 = 1 ∧ secpP % 4 = 3 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Theorem 11 (Log-Free Schatten-4/3 Discriminator Exponent Law: G >= (C43^{-1} S^{-1/4}) L^{1/4}). -/
theorem schatten43_logfree_p18_gate_law (G C43 L K4 S : Nat) (hL : 0 < L)
    (hdisc : L * L ≤ G * C43 * L * K4) (hS4 : K4 ^ 4 ≤ S * (L * L * L)) :
    L ≤ (G * C43) ^ 4 * S := by
  have h1 : L ≤ G * C43 * K4 := by
    have hr : G * C43 * L * K4 = (G * C43 * K4) * L := by
      rw [mul_assoc_pure (G * C43) L K4, Nat.mul_comm L K4, ← mul_assoc_pure (G * C43) K4 L]
    rw [hr] at hdisc
    exact nat_le_of_mul_le_mul_right hdisc hL
  have h2 : L ^ 4 ≤ (G * C43) ^ 4 * K4 ^ 4 := by
    have hp := nat_pow_le_pow h1 4
    rw [nat_pow_mul_distrib (G * C43) K4 4] at hp
    exact hp
  have h3 : L ^ 4 ≤ (G * C43) ^ 4 * (S * (L * L * L)) :=
    nat_le_trans h2 (nat_mul_le_mul_left ((G * C43) ^ 4) hS4)
  have hL3_pos : 0 < L * L * L := by
    have hL2 : 0 < L * L := by
      have hm := nat_mul_lt_mul_of_pos_right hL hL; rw [Nat.zero_mul] at hm; exact hm
    have hm3 := nat_mul_lt_mul_of_pos_right hL2 hL; rw [Nat.zero_mul] at hm3; exact hm3
  have hpow : L ^ 4 = L * (L * L * L) := by
    rw [nat_pow_4_eq L, mul_assoc_pure (L * L) L L, mul_assoc_pure L L (L * L), ← mul_assoc_pure L L L]
  rw [hpow, ← mul_assoc_pure ((G * C43) ^ 4) S (L * L * L)] at h3
  exact nat_le_of_mul_le_mul_right h3 hL3_pos

/-- Theorem 12 (Short-Interval Schatten-6/5 Crossover: eta/6 > 1/8 iff eta > 3/4). -/
theorem short_interval_beats_zero_param_iff (num den : Nat) :
    (6 * den < 8 * num) ↔ (3 * den < 4 * num) := by
  constructor
  · intro h
    have h2 : 2 * (3 * den) < 2 * (4 * num) := by
      rw [← mul_assoc_pure 2 3 den, ← mul_assoc_pure 2 4 num]; exact h
    match Nat.le_total (4 * num) (3 * den) with
    | Or.inl hle =>
      exact False.elim (nat_lt_irrefl (2 * (3 * den)) (nat_lt_of_lt_of_le h2 (nat_mul_le_mul_left 2 hle)))
    | Or.inr hgt =>
      match Nat.eq_or_lt_of_le hgt with
      | Or.inl heq => rw [heq] at h2; exact False.elim (nat_lt_irrefl (2 * (4 * num)) h2)
      | Or.inr hlt => exact hlt
  · intro h
    have h2 : 2 * (3 * den) < 2 * (4 * num) := nat_mul_lt_mul_of_pos_left h (by decide : 0 < 2)
    rw [← mul_assoc_pure 2 3 den, ← mul_assoc_pure 2 4 num] at h2
    exact h2

/-- Theorem 13 (Exact Integer Certification of Live secp256k1 ||K_0||_{S_4} < 3.9274 p^{3/8},
    G(phi_0) > 570,910,000 > 2^{29.08}, and Deterministic Fixed-xi G(f_xi) > 363,455,000 > 2^{28.43},
    from the 8,000-bin outward-rounded upper bounds S_4/L^3 <= 237.91 and C_{4/3}(2^128) <= 1.915505). -/
theorem secp256k1_zero_param_concrete_gate_certificates :
    ((23791 ^ 2) * (10000 ^ 8) * (secpL ^ 6) < (100 ^ 2) * (39274 ^ 8) * (secpP ^ 3)) ∧
    ((1915505 * 570910000) ^ 4 * 23791 < 1000000 ^ 4 * 100 * secpL) ∧
    (2 ^ 29 < 570910000) ∧
    ((314159266 * 1915505 * 363455000) ^ 4 * 23791 * secpL ^ 7 <
      (2 * 100000000 * 1000000) ^ 4 * 100 * secpP ^ 4) ∧
    (2 ^ 28 < 363455000) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

end PaperXVI.Secp256k1SolinasGates
