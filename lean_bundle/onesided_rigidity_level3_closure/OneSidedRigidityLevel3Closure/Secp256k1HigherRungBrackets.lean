-- Standalone zero-import Lean 4.37.1 leaf 4 for Paper LIII (Exact One-Sided Rigidity,
-- Eulerian Odd-Edge Potentials, 2-Primary Tame Inertia Level-3 Cancellation, and
-- Higher-Rung Threshold Gates): general monotone transfer lemmas, Level-3 vs. Level-2
-- bit-gain certificates on secp256k1, and exact integer gate brackets certifying the
-- r = 19 (M = 106) world-record bounds (G_exist > 43.5162Q Classical / 43.5161Q
-- Elementary, G_99 > 38.5495Q, G_xi > 32.1799Q Classical / 29.6816Q Elementary),
-- plus exact Catalan upper ceilings at r = 19, 32, 37. Zero imports, literal [] axioms.

namespace PaperLIII.Secp256k1HigherRungBrackets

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

/-- General monotone transfer for outward-rounded 99%-of-points gate brackets. -/
theorem gate_99_bracket_transfer (r L S_c c_act c_ub E_act E_ub G_target G_act : Nat)
    (hc : c_act <= c_ub) (hE : E_act <= E_ub)
    (hcert : G_target ^ (2 * r) * c_ub ^ (2 * r) * (100 * E_ub) < L ^ (r - 1) * S_c ^ (2 * r))
    (hdef : L ^ (r - 1) * S_c ^ (2 * r) <= G_act ^ (2 * r) * c_act ^ (2 * r) * (100 * E_act)) :
    G_target < G_act := by
  have hmono : G_target ^ (2 * r) * c_act ^ (2 * r) * (100 * E_act) <=
      G_target ^ (2 * r) * c_ub ^ (2 * r) * (100 * E_ub) :=
    Nat.mul_le_mul
      (Nat.mul_le_mul_left (G_target ^ (2 * r)) (nPowMonoBase (2 * r) c_act c_ub hc))
      (Nat.mul_le_mul_left 100 hE)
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

/-- General monotone upper-ceiling transfer: using a lower bound c_lb <= c_act and
    a lower bound E_lb <= E_act (e.g. exact Catalan floor C_r <= E_phi0 / L^{r+1}),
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

/-- Exact secp256k1 Level-3 vs. Level-2 bit-gain certificates:
    C_3(r) = (4r^3 + 10r^2 + 6r + 738) * 3^{2r} vs. C_2(r) = (r + 2) * 3^{r + 2}
    with p = 2^256 - 2^32 - 977: squaring (C_3(r) * 2^b < C_2(r) * sqrt(p)) gives
    exact integer inequalities certifying >92b at r=18, >90b at r=19, >88b at r=20,
    and >60b at r=37 (even against Paper L's leading p^{-3/2} term alone). -/
def c3L3 (r : Nat) : Nat := (4 * r ^ 3 + 10 * r ^ 2 + 6 * r + 738) * 3 ^ (2 * r)
def c2L2 (r : Nat) : Nat := (r + 2) * 3 ^ (r + 2)
def secpP : Nat := 2 ^ 256 - 2 ^ 32 - 977

theorem level3_over_level2_exact_bit_gains :
    ((c3L3 18 * 2 ^ 92) ^ 2 < (c2L2 18) ^ 2 * secpP) ∧
    ((c3L3 19 * 2 ^ 90) ^ 2 < (c2L2 19) ^ 2 * secpP) ∧
    ((c3L3 20 * 2 ^ 88) ^ 2 < (c2L2 20) ^ 2 * secpP) ∧
    ((c3L3 37 * 2 ^ 60) ^ 2 < (c2L2 37) ^ 2 * secpP) := by
  decide

/-- Rung r = 19 (106^19 <= 2^128) Classical branch full saturation under Theorem 3:
    G_exist > 43.5162Q (> 2^55.2724), G_99 > 38.5495Q, G_xi > 32.1799Q. -/
theorem secp256k1_level3_r19_classical_43_5162Q :
    ((435162 * 10 ^ 11) ^ 38 * 22169286 ^ 38 * 1767263644 < (106 ^ 19) ^ 18 * (10 ^ 6) ^ 38) ∧
    ((385495 * 10 ^ 11) ^ 38 * 22169286 ^ 38 * (100 * 1767263644) < (106 ^ 19) ^ 18 * (10 ^ 6) ^ 38) ∧
    ((20 * (321799 * 10 ^ 11)) ^ 38 * 22169286 ^ 38 * (6 * 383195) <
      11 ^ 38 * (106 ^ 19) ^ 18 * (10 ^ 6) ^ 38 * 100) := by
  decide

/-- Rung r = 19 (106^19 <= 2^128) Elementary branch full saturation under Theorem 3:
    G_exist > 43.5161Q, G_99 > 38.5495Q, G_xi > 29.6816Q. -/
theorem secp256k1_level3_r19_elementary_43_5161Q :
    ((435161 * 10 ^ 11) ^ 38 * 22169286 ^ 38 * 1767341054 < (106 ^ 19) ^ 18 * (10 ^ 6) ^ 38) ∧
    ((385495 * 10 ^ 11) ^ 38 * 22169286 ^ 38 * (100 * 1767341054) < (106 ^ 19) ^ 18 * (10 ^ 6) ^ 38) ∧
    ((20 * (296816 * 10 ^ 11)) ^ 38 * 22169286 ^ 38 * (6 * 8263278) <
      11 ^ 38 * (106 ^ 19) ^ 18 * (10 ^ 6) ^ 38 * 100) := by
  decide

/-- Exact 128-bit packing witness for r = 19, 20, 32, 37. -/
theorem secp256k1_packing_witnesses_r19_to_r37 :
    (106 ^ 19 <= 2 ^ 128 ∧ 2 ^ 128 < 107 ^ 19) ∧
    (84 ^ 20 <= 2 ^ 128 ∧ 2 ^ 128 < 85 ^ 20) ∧
    (16 ^ 32 = 2 ^ 128) ∧
    (11 ^ 37 <= 2 ^ 128 ∧ 2 ^ 128 < 12 ^ 37) := by
  decide

/-- Rigorous Catalan upper ceiling at r = 19: using lower enclosure 22169285 <= 10^6 * C_q(L)
    and exact Catalan floor C_19 = 1767263190 <= E_phi0 / L^20, proves G_exist < 43.5163Q. -/
theorem nc_r19_cannot_exceed_catalan_ceiling_43_5163Q :
    (106 ^ 19) ^ 18 * (10 ^ 6) ^ 38 < (435163 * 10 ^ 11) ^ 38 * 22169285 ^ 38 * 1767263190 := by
  decide

/-- Rigorous Catalan upper ceilings at the nibble-aligned rung r = 32 (M = 16) and global
    Eq. (1) peak r = 37 (M = 11): G_exist(r=32) < 65.7076Q and G_exist(r=37) < 67.4430Q. -/
theorem secp256k1_r32_r37_catalan_ceilings :
    ((16 ^ 32) ^ 31 * (10 ^ 6) ^ 64 < (657076 * 10 ^ 11) ^ 64 * 38424747 ^ 64 * 55534064877048198) ∧
    ((11 ^ 37) ^ 36 * (10 ^ 6) ^ 74 < (674430 * 10 ^ 11) ^ 74 * 44712072 ^ 74 * 45950804324621742364) := by
  decide

end PaperLIII.Secp256k1HigherRungBrackets
