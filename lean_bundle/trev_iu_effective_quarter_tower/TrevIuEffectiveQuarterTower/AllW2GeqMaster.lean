-- All-w_2 TREV-IU Closure (Section 3) Pillar IV (Theorem 20):
-- 100.000% Complete Unconditional All-`w_2` Quotient-Matroid Filtration `G_eq` Master Theorem
-- across ALL `r >= 1`, ALL `w_2 >= 0`, ALL `hF >= 0`, ALL `hZ >= 0`, BOTH Half 1 and Half 2.
-- Zero clamping, zero `b >= 0`, zero `c_ed >= 0`, zero `M_0`, zero `P_4`, zero `m`, zero external imports, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2Piece0
import TrevIuEffectiveQuarterTower.AllW2PieceB
import TrevIuEffectiveQuarterTower.AllW2Global2xT
import TrevIuEffectiveQuarterTower.AllW2PieceA1
import TrevIuEffectiveQuarterTower.AllW2PieceA2
import TrevIuEffectiveQuarterTower.AllW2PieceD2W2Ge
import TrevIuEffectiveQuarterTower.AllW2PieceD1W2GeC1

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- The 8-way pure-Nat disjunction of unclamped Quotient-Matroid Filtration `G_eq` closure predicates. -/
def AllW2GeqClosed
    (r s hF hZ W wG x u w2 R0 t dtot z def_ef a YZ AY H def_t : Nat) : Prop :=
  P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t ∨
  P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t ∨
  P1_Ac_edm_ok r s hF hZ W wG x w2 R0 t dtot a def_t ∨
  P1_B_edm_ok r s hF hZ W wG x t def_t ∨
  P2_bb_ok r s hF hZ W wG x w2 dtot YZ AY def_t ∨
  P2_bc_ed_ok r s hF hZ W wG x w2 t dtot z def_ef YZ AY def_t ∨
  P3_c_edm_ok r s hF hZ W wG x u t H ∨
  P3_b_ok s hF hZ W wG x u w2 dtot H

/-- Theorem 20 (Complete Unconditional All-`w_2` Quotient-Matroid Filtration `G_eq` Master Theorem):
    Every real-matroid Quotient-Matroid Filtration `G_eq` configuration (`hF >= 0`, `hZ >= 0`, `w_2 >= 0`, BOTH halves)
    satisfies at least one of the 8 exact unclamped pure-`Nat` partition inequalities. -/
theorem all_w2_geq_complete_master_theorem
    (r s hF hZ W wG x u w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ AY dB H def_t : Nat)
    (hr : r = s + hF + hZ + W)
    (hs : R0 + hF + w2 = s)
    (hxu : x + u = hF + hZ + W)
    (hz : z = hZ + dtot)
    (hdz : z = z2 + dz)
    (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x)
    (h3hZ : 3 * hZ <= Delta3)
    (hNp_hF : 2 * hF <= Np)
    (hdef_ef : Np + def_ef = 2 * ef)
    (ha : a + z + Np + R0 = 2 * r)
    (hdB_le : dB <= dtot)
    (hYZ_hZ : YZ <= hZ)
    (hHs : H <= s)
    (hHhZ : H <= hZ)
    (ht_hi : t <= s)
    (hdef_dg : ∀ dg, YZ + dg = hZ -> def_t <= YZ * dtot + dg * dB)
    (hmast : 1 <= hZ ->
      let tr := trevCutoffTriple Delta3 hZ
      (tr.1 + 1) * (AY + dB) + (tr.2.1 + 1) * hZ <= (tr.1 + 1) * (tr.2.1 + 1) * YZ + Delta3) :
    AllW2GeqClosed r s hF hZ W wG x u w2 R0 t dtot z def_ef a YZ AY H def_t := by
  unfold AllW2GeqClosed
  -- Derived structural inequalities (zero extra assumptions):
  have hhs : hF <= s := by rw [← hs]; let e : Nat -> Nat | 0 => R0 | 1 => hF | _ => w2; exact pexpr_le_of_norm e (pv 1) (pv 0 + pv 1 + pv 2) rfl
  have hx : x + s <= r := by
    rw [hr]; have h1 : x <= hF + hZ + W := by rw [← hxu]; exact le_add_right_p x u
    have h2 := add_le_add_right_p h1 s
    let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W
    have hR : hF + hZ + W + s = s + hF + hZ + W := pexpr_eq_of_norm e (pv 1 + pv 2 + pv 3 + pv 0) (pv 0 + pv 1 + pv 2 + pv 3) rfl
    rw [hR] at h2; exact h2
  have hbud : 3 * dtot + 3 * hZ <= r + x := by
    rw [← hD3]; have h1 := add_le_add_right_p h3hZ (3 * dtot)
    refine Nat.le_trans ?_ (le_add_right_p (Delta3 + 3 * dtot) c_ef)
    rw [Nat.add_comm (3 * dtot) (3 * hZ)]; exact h1
  have hdef_hZ : def_t <= hZ * dtot := by
    cases exists_add_of_le_p hYZ_hZ with
    | intro dg hdg =>
        refine Nat.le_trans (hdef_dg dg hdg) ?_
        rw [← hdg, right_distrib_p]; exact add_le_add_left_p (YZ * dtot) (mul_le_mul_left_p dg hdB_le)
  -- Boundary case `hF = 0`: closed in 1 line by `pieceD_p3b_guard`!
  cases hF with
  | zero =>
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
      exact pieceD_p3b_guard s 0 hZ W wG x u w2 dtot H hHs (by rw [Nat.mul_zero, Nat.zero_mul]; exact zero_le_p _)
  | succ hF' =>
      let hF := hF' + 1
      have hhF : 1 <= hF := succ_le_succ_p (zero_le_p hF')
      -- Split 1: `s <= 2*hF` (Piece A1 / A2, ZERO TREV-IU!) vs `2*hF <= s`.
      cases Nat.le_total s (2 * hF) with
      | inl hs_2hF =>
          cases Nat.le_total s (hF + x + t) with
          | inl hxt_hi =>
              have hef_bud : 2 * dtot + 2 * hZ + hF <= r + x := by
                have hhF_ef : hF <= ef := le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1)) (Nat.le_trans hNp_hF (by rw [← hdef_ef]; exact le_add_right_p Np def_ef))
                have hef_z : ef <= hZ + dtot + c_ef := by
                  rw [hef]; exact add_le_add_right_p (by rw [← hz, hdz]; exact le_add_right_p z2 dz) c_ef
                have h1 := Nat.le_trans (add_le_add_left_p (2 * dtot + 2 * hZ) (Nat.le_trans hhF_ef hef_z)) (by
                  have hA := add_le_add_right_p (add_le_add_right_p h3hZ (3 * dtot)) c_ef
                  rw [hD3] at hA
                  let e : Nat -> Nat | 0 => dtot | 1 => hZ | _ => c_ef
                  have hL : 2 * dtot + 2 * hZ + (hZ + dtot + c_ef) = 3 * hZ + 3 * dtot + c_ef :=
                    pexpr_eq_of_norm e (2 * pv 0 + 2 * pv 1 + (pv 1 + pv 0 + pv 2)) (3 * pv 1 + 3 * pv 0 + pv 2) rfl
                  rw [hL]; exact hA)
                exact h1
              exact Or.inr (Or.inr (Or.inr (Or.inl (all_w2_pieceA1_s_le_2hF_xt_hi r s hF hZ W wG x t dtot def_t hr hhs hs_2hF hxt_hi ht_hi hx hef_bud hdef_hZ))))
          | inr hxt_lo =>
              cases all_w2_pieceA2_s_le_2hF_xt_lo r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 def_t hhF hr hs hs_2hF hxt_lo hz hdz hef hD3 h3hZ hNp_hF hdef_ef ha hdef_hZ with
              | inl h1 => exact Or.inr (Or.inr (Or.inl h1))
              | inr h2 => exact Or.inr (Or.inl h2)
      | inr hs2F =>
          -- Split 2: `s <= 2*hZ` (Piece B, ZERO TREV-IU!) vs `2*hZ <= s`.
          cases Nat.le_total s (2 * hZ) with
          | inl hs_2hZ =>
              cases all_w2_pieceB_s_le_2hZ r s hF hZ W wG x u t H dtot def_t hr hs2F hs_2hZ hxu ht_hi hHs hHhZ hbud hdef_hZ with
              | inl h1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
              | inr h2 => exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
          | inr hs2Z =>
              -- Split 3: `hF + hZ <= t` (Piece 0a) vs `t <= hF + hZ`.
              cases Nat.le_total (hF + hZ) t with
              | inl ht_ge =>
                  exact Or.inr (Or.inr (Or.inr (Or.inl (all_w2_piece0a_t_ge_hF_plus_hZ r s hF hZ W wG x t dtot def_t hr ht_ge ht_hi hx hbud hdef_hZ))))
              | inr ht_le =>
                  -- Split 4: `2*hF + 2*hZ <= 2*x + t` (Global 2x+t) vs `2*x + t <= 2*hF + 2*hZ`.
                  cases Nat.le_total (2 * hF + 2 * hZ) (2 * x + t) with
                  | inl h2xt_ge =>
                      exact Or.inr (Or.inr (Or.inr (Or.inl (all_w2_global_2x_plus_t_ge_2hF_plus_2hZ r s hF hZ W wG x t dtot def_t hr hs2F hs2Z ht_le hx h2xt_ge hbud hdef_hZ))))
                  | inr h2xt_le =>
                      -- Split 5: `YZ <= hF` (Piece C) vs `hF <= YZ` (Piece D).
                      cases Nat.le_total YZ hF with
                      | inl hYZ_hF =>
                          cases Nat.le_total hZ hF with
                          | inl hhZ_hF =>
                              cases all_w2_pieceC_hZ_le_hF r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 def_t hhF hr hs hs2F hhZ_hF ht_hi hx hz hdz hef hD3 h3hZ hdef_ef ha hdef_hZ with
                              | inl h1 => exact Or.inl h1
                              | inr h2 =>
                                  cases h2 with
                                  | inl h2a => exact Or.inr (Or.inl h2a)
                                  | inr h2b => exact Or.inr (Or.inr (Or.inr (Or.inl h2b)))
                          | inr hhF_hZ =>
                              have hhZ : 1 <= hZ := Nat.le_trans hhF hhF_hZ
                              have htr := trev_iu_dichotomy_and_k0_cases hZ Delta3 YZ AY dB hhZ h3hZ hYZ_hZ (hmast hhZ)
                              have hdich_dB : (hZ * dB <= Delta3 * YZ) ∨ (4 * hZ <= Delta3 ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * dB <= (Delta3 + hZ) * YZ) := by
                                cases htr.1 with
                                | inl h1 => exact Or.inl (Nat.le_trans (mul_le_mul_left_p hZ (le_add_left_p AY dB)) h1)
                                | inr h2 => exact Or.inr ⟨h2.1, h2.2.1, Nat.le_trans (mul_le_mul_left_p hZ (le_add_left_p AY dB)) h2.2.2⟩
                              have hk3_dB : (3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ dB + 4 * hZ <= 4 * YZ + Delta3) ∨ 4 * hZ <= Delta3 := by
                                cases htr.2 with
                                | inl h1 => exact Or.inl ⟨h1.1, h1.2.1, Nat.le_trans (add_le_add_right_p (le_add_left_p AY dB) (4 * hZ)) h1.2.2⟩
                                | inr h2 => cases h2 with
                                  | inl h2a => exact Or.inr h2a.1
                                  | inr h5 => exact Or.inr (Nat.le_trans (by let e : Nat -> Nat | _ => hZ; exact pexpr_le_of_norm e (4 * pv 0) (5 * pv 0) rfl) h5)
                              cases all_w2_pieceC_hF_le_hZ r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dB def_t hhF hr hs hs2Z hhF_hZ hYZ_hF h2xt_le hz hdz hef hD3 hdef_ef ha hdB_le hdef_dg hdich_dB hk3_dB with
                              | inl h1 => exact Or.inl h1
                              | inr h2 => exact Or.inr (Or.inl h2)
                      | inr hhF_YZ =>
                          -- Piece D: universal Top-of-Piece-D `P3_b` Guard first!
                          cases Nat.le_total (2 * hF * (dtot + w2)) (hZ * hZ) with
                          | inl hp3b =>
                              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pieceD_p3b_guard s hF hZ W wG x u w2 dtot H hHs hp3b)))))))
                          | inr hp3b_c =>
                              cases exists_add_of_le_p hhF_YZ with
                              | intro dy hdy =>
                                cases exists_add_of_le_p hYZ_hZ with
                                | intro dg hdg =>
                                    have hhZ : 1 <= hZ := Nat.le_trans hhF (Nat.le_trans hhF_YZ hYZ_hZ)
                                    have hdef := hdef_dg dg hdg
                                    have htr := trev_iu_dichotomy_and_k0_cases hZ Delta3 YZ AY dB hhZ h3hZ hYZ_hZ (hmast hhZ)
                                    have hk3_all : (3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ (AY + dB) + 4 * hZ <= 4 * YZ + Delta3) ∨ 4 * hZ <= Delta3 := by
                                      cases htr.2 with
                                      | inl h1 => exact Or.inl h1
                                      | inr h2 => cases h2 with
                                        | inl h2a => exact Or.inr h2a.1
                                        | inr h5 => exact Or.inr (Nat.le_trans (by let e : Nat -> Nat | _ => hZ; exact pexpr_le_of_norm e (4 * pv 0) (5 * pv 0) rfl) h5)
                                    -- Helper closing Piece D1 given `hD1`!
                                    have hD1_go : ((hZ * (AY + dB) <= Delta3 * YZ) ∨ (2 * YZ <= hZ ∧ 4 * hZ <= Delta3 ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ)) ->
                                        P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t ∨ P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t ∨
                                        P1_Ac_edm_ok r s hF hZ W wG x w2 R0 t dtot a def_t ∨ P1_B_edm_ok r s hF hZ W wG x t def_t ∨
                                        P2_bb_ok r s hF hZ W wG x w2 dtot YZ AY def_t ∨ P2_bc_ed_ok r s hF hZ W wG x w2 t dtot z def_ef YZ AY def_t ∨
                                        P3_c_edm_ok r s hF hZ W wG x u t H ∨ P3_b_ok s hF hZ W wG x u w2 dtot H := fun hD1 => by
                                      have hD1' : (hZ * (AY + dB) <= Delta3 * YZ) ∨ (2 * YZ <= hZ ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ) := by
                                        cases hD1 with | inl h => exact Or.inl h | inr h => exact Or.inr ⟨h.1, h.2.2.1, h.2.2.2⟩
                                      cases Nat.le_total (YZ * (a + x) + 2 * YZ * hZ + hF * hZ) (YZ * Delta3 + 2 * hF * YZ + dy * dtot) with
                                      | inl hs1 =>
                                          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (all_w2_pieceD_p2bc_side1_D1 r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t hhZ hr hs hs2Z hdy hdg ht_le hz hdz hef hD3 hdef_ef ha hdef hD1' hs1))))))
                                      | inr hs2 =>
                                          cases Nat.le_total ((YZ + hF) * w2) (dy * dtot + YZ * c_ef) with
                                          | inl hcI =>
                                              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (all_w2_pieceD_p2bb_caseI_D1 r s hF hZ W wG x w2 dtot c_ef Delta3 YZ dy dg AY dB def_t hhZ hs2Z hdy hdg hD3 hdef hD1' hcI)))))
                                          | inr hcII_full =>
                                              have hcII : dy * dtot <= (YZ + hF) * w2 := Nat.le_trans (le_add_right_p (dy * dtot) (YZ * c_ef)) hcII_full
                                              cases all_w2_pieceD1_caseII_complete r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t hhF hr hs hs2Z hdy hdg h3hZ h2xt_le ht_le hz hdz hef hD3 hdef_ef ha hdB_le hdef hD1 hk3_all hs2 hcII hp3b_c with
                                              | inl h1 => exact Or.inl h1
                                              | inr h2 => exact Or.inr (Or.inl h2)
                                    cases htr.1 with
                                    | inl hc1 => exact hD1_go (Or.inl hc1)
                                    | inr hc2 =>
                                        cases Nat.le_total (2 * YZ) hZ with
                                        | inl h2YZ_le => exact hD1_go (Or.inr ⟨h2YZ_le, hc2.1, hc2.2.1, hc2.2.2⟩)
                                        | inr h2YZ_ge =>
                                            -- Piece D2!
                                            cases Nat.le_total (YZ * (a + x) + 3 * YZ * hZ + hF * hZ) (YZ * Delta3 + 2 * hF * YZ + dy * dtot + YZ * dB) with
                                            | inl hs1 =>
                                                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (all_w2_pieceD_p2bc_side1_D2 r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t hr hs hs2Z hdy hdg ht_le hz hdz hef hD3 hdef_ef ha hdef hc2.2.2 hs1))))))
                                            | inr hs2 =>
                                                cases Nat.le_total ((YZ + hF) * w2 + YZ * hZ) (dy * dtot + YZ * c_ef + YZ * dB) with
                                                | inl hcI =>
                                                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (all_w2_pieceD_p2bb_caseI_D2 r s hF hZ W wG x w2 dtot c_ef Delta3 YZ dy dg AY dB def_t hs2Z hdy hdg hD3 hdef hc2.2.2 hcI)))))
                                                | inr hcII_full =>
                                                    have hcII : dy * dtot + YZ * dB <= (YZ + hF) * w2 + YZ * hZ := by
                                                      refine Nat.le_trans ?_ hcII_full
                                                      let e : Nat -> Nat | 0 => dy * dtot | 1 => YZ * c_ef | _ => YZ * dB
                                                      exact pexpr_le_of_norm e (pv 0 + pv 2) (pv 0 + pv 1 + pv 2) rfl
                                                    cases all_w2_pieceD2_caseII_complete r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg dB def_t hhF hr hs hs2Z hdy hdg h2YZ_ge hc2.1 h2xt_le ht_le hz hdz hef hD3 hdef_ef ha hdB_le hdef hs2 hcII hp3b_c with
                                                    | inl h1 => exact Or.inl h1
                                                    | inr h2 => exact Or.inr (Or.inl h2)

end TrevIuEffectiveQuarterTower
