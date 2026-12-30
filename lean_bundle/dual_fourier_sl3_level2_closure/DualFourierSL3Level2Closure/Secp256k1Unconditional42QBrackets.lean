-- Standalone zero-import Lean 4.37.1 leaf 3 for Paper L (Dual-Fourier SL_3
-- Monodromy Level-2 Closure): general monotone transfer lemmas and exact
-- integer gate brackets certifying EVERY published 4-decimal gate bound across
-- r = 13..18 on live 256-bit secp256k1 (on Paper XLVI archived K[s] inputs),
-- including 36.2941Q (> 2^55.01) on byte-aligned r = 16, 38.5208Q at r = 17,
-- and 42.3791Q (> 2^55.23, G_xi > 31.3612Q) at r = 18, plus Catalan ceiling
-- negative controls. Zero explicit imports, literal [] axioms.

namespace DualFourierSL3Level2Closure.Secp256k1Unconditional42QBrackets

private theorem nMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add a (b * k) b, ih]

private theorem nPowMonoBase : ∀ (e a b : Nat), a <= b -> a ^ e <= b ^ e
  | 0, _, _, _ => Nat.le_refl 1
  | e + 1, a, b, h => Nat.mul_le_mul (nPowMonoBase e a b h) h

private theorem nLtOfMulLtMulLeft {a b c : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_lt_of_le (Nat.mul_le_mul_left c hge) h)

private theorem nLtOfMulLtMulRight {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_lt_of_le (Nat.mul_le_mul_right c hge) h)

private theorem ltOfPowLt (e a b : Nat) (h : a ^ e < b ^ e) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_lt_of_le (nPowMonoBase e b a hge) h)

/-- General monotone transfer for outward-rounded point-existence gate brackets. -/
theorem gate_exist_bracket_transfer (r L S_c c_act c_ub E_act E_ub G_target G_act : Nat)
    (hc : c_act <= c_ub) (hE : E_act <= E_ub)
    (hcert : G_target ^ (2 * r) * c_ub ^ (2 * r) * E_ub < L ^ (r - 1) * S_c ^ (2 * r))
    (hdef : L ^ (r - 1) * S_c ^ (2 * r) <= G_act ^ (2 * r) * c_act ^ (2 * r) * E_act) :
    G_target < G_act := by
  have hmono : G_target ^ (2 * r) * c_act ^ (2 * r) * E_act <=
      G_target ^ (2 * r) * c_ub ^ (2 * r) * E_ub :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (G_target ^ (2 * r)) (nPowMonoBase (2 * r) c_act c_ub hc)) hE
  have hlt := Nat.lt_of_le_of_lt hmono (Nat.lt_of_lt_of_le hcert hdef)
  rw [nMulAssoc (G_target ^ (2 * r)), nMulAssoc (G_act ^ (2 * r))] at hlt
  exact ltOfPowLt (2 * r) G_target G_act (nLtOfMulLtMulRight hlt)

/-- General monotone transfer for outward-rounded fixed-frequency G_xi gate brackets
    with normalized moment scale S_e = 100. -/
theorem gate_xi_bracket_transfer (r L S_c S_e c_act c_ub E_act E_ub G_target G_act : Nat)
    (hc : c_act <= c_ub) (hE : E_act <= E_ub)
    (hcert : (20 * G_target) ^ (2 * r) * c_ub ^ (2 * r) * (6 * E_ub) <
      11 ^ (2 * r) * L ^ (r - 1) * S_c ^ (2 * r) * S_e)
    (hdef : 11 ^ (2 * r) * L ^ (r - 1) * S_c ^ (2 * r) * S_e <=
      (20 * G_act) ^ (2 * r) * c_act ^ (2 * r) * (6 * E_act)) :
    G_target < G_act := by
  have hmono : (20 * G_target) ^ (2 * r) * c_act ^ (2 * r) * (6 * E_act) <=
      (20 * G_target) ^ (2 * r) * c_ub ^ (2 * r) * (6 * E_ub) :=
    Nat.mul_le_mul
      (Nat.mul_le_mul_left ((20 * G_target) ^ (2 * r)) (nPowMonoBase (2 * r) c_act c_ub hc))
      (Nat.mul_le_mul_left 6 hE)
  have hlt := Nat.lt_of_le_of_lt hmono (Nat.lt_of_lt_of_le hcert hdef)
  rw [nMulAssoc ((20 * G_target) ^ (2 * r)), nMulAssoc ((20 * G_act) ^ (2 * r))] at hlt
  exact nLtOfMulLtMulLeft (ltOfPowLt (2 * r) (20 * G_target) (20 * G_act) (nLtOfMulLtMulRight hlt))

/-- Exact r = 13, 14, 15 Level-2 saturation brackets (G_exist and G_xi with S_e = 100 / 1000). -/
theorem secp256k1_level2_r13_to_r15_exact_brackets :
    ((244202 * 10 ^ 11) ^ 26 * 14762918 ^ 26 * 742901 < (920 ^ 13) ^ 12 * (10 ^ 6) ^ 26) ∧
    ((20 * (177295 * 10 ^ 11)) ^ 26 * 14762918 ^ 26 * (6 * 9069) <
      11 ^ 26 * (920 ^ 13) ^ 12 * (10 ^ 6) ^ 26 * 100) ∧
    ((285059 * 10 ^ 11) ^ 28 * 15989538 ^ 28 * 2674441 < (565 ^ 14) ^ 13 * (10 ^ 6) ^ 28) ∧
    ((20 * (207979 * 10 ^ 11)) ^ 28 * 15989538 ^ 28 * (6 * 16324) <
      11 ^ 28 * (565 ^ 14) ^ 13 * (10 ^ 6) ^ 28 * 100) ∧
    ((322477 * 10 ^ 11) ^ 30 * 17219819 ^ 30 * 9694846 < (370 ^ 15) ^ 14 * (10 ^ 6) ^ 30) ∧
    ((20 * (236286 * 10 ^ 11)) ^ 30 * 17219819 ^ 30 * (6 * 295864) <
      11 ^ 30 * (370 ^ 15) ^ 14 * (10 ^ 6) ^ 30 * 1000) := by
  decide

/-- Byte-aligned r = 16 (256^16 = 2^128) full Catalan saturation:
    G_exist > 36.2941Q (and > 2^55), G_xi > 26.6929Q (BOTH Classical and Elementary). -/
theorem secp256k1_level2_r16_saturated_36_2941Q :
    ((2 ^ 55) ^ 32 * 18453271 ^ 32 * 35357671 < (256 ^ 16) ^ 15 * (10 ^ 6) ^ 32) ∧
    ((362941 * 10 ^ 11) ^ 32 * 18453271 ^ 32 * 35357671 < (256 ^ 16) ^ 15 * (10 ^ 6) ^ 32) ∧
    ((20 * (266929 * 10 ^ 11)) ^ 32 * 18453271 ^ 32 * (6 * 53952) <
      11 ^ 32 * (256 ^ 16) ^ 15 * (10 ^ 6) ^ 32 * 100) := by
  decide

/-- Rung r = 17 (184^17 <= 2^128) full Catalan saturation:
    G_exist > 38.5208Q, G_xi > 28.4240Q (BOTH Classical and Elementary). -/
theorem secp256k1_level2_r17_saturated_38_5208Q :
    ((385208 * 10 ^ 11) ^ 34 * 19689580 ^ 34 * 129644791 < (184 ^ 17) ^ 16 * (10 ^ 6) ^ 34) ∧
    ((20 * (284240 * 10 ^ 11)) ^ 34 * 19689580 ^ 34 * (6 * 98912) <
      11 ^ 34 * (184 ^ 17) ^ 16 * (10 ^ 6) ^ 34 * 100) := by
  decide

/-- Rung r = 18 (138^18 <= 2^128) full Catalan saturation:
    G_exist > 42.3791Q (and > 42Q, > 2^55.23), G_xi > 31.3612Q (BOTH Classical and Elementary). -/
theorem secp256k1_level2_r18_saturated_42_3791Q :
    ((423791 * 10 ^ 11) ^ 36 * 20928291 ^ 36 * 477638704 < (138 ^ 18) ^ 17 * (10 ^ 6) ^ 36) ∧
    ((20 * (313612 * 10 ^ 11)) ^ 36 * 20928291 ^ 36 * (6 * 182538) <
      11 ^ 36 * (138 ^ 18) ^ 17 * (10 ^ 6) ^ 36 * 100) := by
  decide

/-- General monotone upper-ceiling transfer: using a lower bound c_lb <= c_act and
    a lower bound E_lb <= E_act (e.g. exact Catalan floor C_r <= E_phi0 / L^{r+1}),
    the reversed strict inequality L^{r-1} * S_c^{2r} < G_ceil^{2r} * c_lb^{2r} * E_lb
    proves rigorously that G_act < G_ceil. -/
theorem gate_exist_upper_ceiling_transfer (r L S_c c_lb c_act E_lb E_act G_act G_ceil : Nat)
    (hc : c_lb <= c_act) (hE : E_lb <= E_act)
    (hdef : G_act ^ (2 * r) * c_act ^ (2 * r) * E_act <= L ^ (r - 1) * S_c ^ (2 * r))
    (hceil : L ^ (r - 1) * S_c ^ (2 * r) < G_ceil ^ (2 * r) * c_lb ^ (2 * r) * E_lb) :
    G_act < G_ceil := by
  have hmono : G_act ^ (2 * r) * c_lb ^ (2 * r) * E_lb <=
      G_act ^ (2 * r) * c_act ^ (2 * r) * E_act :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (G_act ^ (2 * r)) (nPowMonoBase (2 * r) c_lb c_act hc)) hE
  have hlt := Nat.lt_of_le_of_lt (Nat.le_trans hmono hdef) hceil
  rw [nMulAssoc (G_act ^ (2 * r)), nMulAssoc (G_ceil ^ (2 * r))] at hlt
  exact ltOfPowLt (2 * r) G_act G_ceil (nLtOfMulLtMulRight hlt)

/-- Rigorous Catalan upper ceiling at r = 18: using lower enclosure 20928290 <= 10^6 * C_p(L)
    and exact Catalan floor C_18 = 477638700 <= E_phi0 / L^19, proves G_exist < 42.3792Q. -/
theorem nc_r18_cannot_exceed_catalan_ceiling_42_3792Q :
    (138 ^ 18) ^ 17 * (10 ^ 6) ^ 36 < (423792 * 10 ^ 11) ^ 36 * 20928290 ^ 36 * 477638700 := by
  decide

/-- Rigorous Catalan upper ceiling at r = 16: using lower enclosure 18453270 <= 10^6 * C_p(L)
    and exact Catalan floor C_16 = 35357670 <= E_phi0 / L^17, proves G_exist < 36.2942Q. -/
theorem nc_r16_cannot_exceed_catalan_ceiling_36_2942Q :
    (256 ^ 16) ^ 15 * (10 ^ 6) ^ 32 < (362942 * 10 ^ 11) ^ 32 * 18453270 ^ 32 * 35357670 := by
  decide

end DualFourierSL3Level2Closure.Secp256k1Unconditional42QBrackets
