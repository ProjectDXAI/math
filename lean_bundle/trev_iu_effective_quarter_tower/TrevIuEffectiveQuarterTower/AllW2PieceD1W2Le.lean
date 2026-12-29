-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Theorem 17):
-- Piece D1 Case II (`w_2 <= hF`): Complete Unconditional Closure with `P3_b` Guard Complement.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceD1W2LeCore

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

-- Top-level normalized polynomial proofs (all degree 2-3, 6-15 terms, instant rfl).
private def s2a_dw : PExpr := pv 1 + (2 * pv 2 + pv 3)
private def s2a_hF : PExpr := pv 0 + s2a_dw
private def s2a_YZ : PExpr := s2a_hF + (pv 0 + pv 1)
private def s2a_hZ : PExpr := s2a_YZ + pv 2
private theorem d1_w2le_sub2_a : polyLe
    (normExpr (s2a_dw * (s2a_hF + 2 * pv 0) + pv 0 * (4 * s2a_hZ) + ((pv 0 + pv 1) + pv 2) * (s2a_YZ + s2a_hF)))
    (normExpr (s2a_dw * (3 * s2a_hZ) + pv 0 * (6 * s2a_hZ))) = true := rfl

private def s2b_dw : PExpr := pv 1 + pv 2
private def s2b_hF : PExpr := pv 0 + s2b_dw
private def s2b_YZ : PExpr := s2b_hF + (pv 0 + pv 1)
private def s2b_hZ : PExpr := s2b_YZ + pv 3
private theorem d1_w2le_sub2_b : polyLe
    (normExpr (s2b_dw * (s2b_hF + 2 * pv 0) + pv 0 * (4 * s2b_hZ) + ((pv 0 + pv 1) + pv 3) * (s2b_YZ + s2b_hF)))
    (normExpr (s2b_dw * (3 * s2b_hZ) + pv 0 * (6 * s2b_hZ) + pv 0 * (s2b_hF + s2b_hZ))) = true := rfl

private def s3a_w2 : PExpr := pv 0 + (pv 1 + pv 2)
private def s3a_hF : PExpr := s3a_w2 + pv 3
private def s3a_YZ : PExpr := s3a_hF + pv 0
private def s3a_hZ : PExpr := s3a_YZ + pv 1
private theorem d1_w2le_3a_c1_4 : polyLe
    (normExpr (pv 3 * (s3a_hF + 2 * s3a_w2) + s3a_w2 * (4 * s3a_hZ) + (s3a_YZ + s3a_hF) * s3a_w2 + pv 1 * (4 * s3a_YZ)))
    (normExpr (pv 3 * (4 * s3a_hZ) + s3a_w2 * (8 * s3a_hZ) + (pv 0 + pv 1) * (s3a_hF + s3a_hZ))) = true := rfl

private theorem d1_w2le_3a_k3_3 : polyLe
    (normExpr (pv 3 * (s3a_hF + 2 * s3a_w2) + s3a_w2 * (4 * s3a_hZ) + (s3a_YZ + s3a_hF) * s3a_w2 + pv 1 * (3 * s3a_hZ)))
    (normExpr (pv 3 * (3 * s3a_hZ) + s3a_w2 * (6 * s3a_hZ) + (pv 0 + pv 1) * (s3a_hF + s3a_hZ) + 4 * pv 1 * pv 1)) = true := rfl

private def s3b_w2 : PExpr := pv 0 + pv 1
private def s3b_hF : PExpr := s3b_w2 + pv 2
private def s3b_YZ : PExpr := s3b_hF + pv 0
private def s3b_hZ : PExpr := s3b_YZ + pv 3
private theorem d1_w2le_3b_c1_4_sos : polyLe
    (normExpr (s3b_hF * (pv 2 * (s3b_hF + 2 * s3b_w2) + s3b_w2 * (4 * s3b_hZ) + (s3b_YZ + s3b_hF) * s3b_w2 + pv 3 * (4 * s3b_YZ)) + 4 * s3b_hF * s3b_YZ * s3b_w2 + pv 0 * (pv 3 * pv 3 + s3b_hF * s3b_hF)))
    (normExpr (s3b_hF * (pv 2 * (4 * s3b_hZ) + s3b_w2 * (8 * s3b_hZ) + s3b_w2 * (s3b_hF + s3b_hZ)) + pv 0 * (s3b_hZ * s3b_hZ) + pv 0 * (2 * pv 3 * s3b_hF))) = true := rfl

private theorem d1_w2le_3b_k3_3_sos : polyLe
    (normExpr (4 * (pv 2 * (s3b_hF + 2 * s3b_w2) + s3b_w2 * (4 * s3b_hZ) + (s3b_YZ + s3b_hF) * s3b_w2 + pv 3 * (3 * s3b_hZ)) + (4 * pv 3 * pv 3 + 9 * pv 0 * pv 0)))
    (normExpr (4 * (pv 2 * (3 * s3b_hZ) + s3b_w2 * (6 * s3b_hZ) + s3b_w2 * (s3b_hF + s3b_hZ) + 4 * pv 3 * pv 3) + 12 * pv 3 * pv 0)) = true := rfl

private def s3c2_dg : PExpr := s3b_YZ + pv 3
private def s3c2_hZ : PExpr := s3b_YZ + s3c2_dg
private def s3c2_D3YZ : PExpr := s3c2_hZ * s3c2_hZ + 2 * s3c2_hZ * s3b_YZ
private theorem d1_w2le_3b_c2 : polyLe
    (normExpr (pv 2 * (s3b_hF + 2 * s3b_w2) * s3b_YZ + s3b_w2 * (4 * s3c2_hZ) * s3b_YZ + (s3b_YZ + s3b_hF) * s3b_w2 * s3b_YZ + 4 * s3b_hF * s3b_YZ * s3b_w2))
    (normExpr (pv 1 * s3c2_D3YZ + s3b_w2 * (s3b_hF + s3c2_hZ) * s3b_YZ + 3 * s3b_YZ * s3b_YZ * s3b_YZ + pv 0 * (s3c2_hZ * s3c2_hZ))) = true := rfl

private def s1_hF : PExpr := pv 0 + pv 1
private def s1_dy : PExpr := s1_hF + pv 2
private def s1_hZ : PExpr := s1_hF + s1_dy + pv 3
private theorem d1_w2le_sub1_core : polyLe
    (normExpr (pv 1 * (s1_hF + 2 * pv 0) + pv 0 * (4 * s1_hZ) + 3 * pv 0 * (s1_dy + pv 3)))
    (normExpr (pv 1 * (3 * s1_hZ) + pv 0 * (6 * s1_hZ) + pv 0 * (s1_hF + s1_hZ))) = true := rfl

private theorem d1_w2le_3b_c2_R_id :
    normExpr ((pv 1 * (pv 3 * ((pv 0 + pv 1 + pv 2) + pv 0)) + pv 5) + ((pv 0 + pv 1) * ((pv 0 + pv 1 + pv 2) + pv 4) * ((pv 0 + pv 1 + pv 2) + pv 0) + 3 * ((pv 0 + pv 1 + pv 2) + pv 0) * ((pv 0 + pv 1 + pv 2) + pv 0) * ((pv 0 + pv 1 + pv 2) + pv 0) + pv 3 * ((pv 0 + pv 1 + pv 2) + pv 0) * ((pv 0 + pv 1 + pv 2) + pv 0))) =
    normExpr ((pv 2 * pv 3 + (pv 0 + pv 1) * (2 * pv 3) + (pv 0 + pv 1) * ((pv 0 + pv 1 + pv 2) + pv 4)) * ((pv 0 + pv 1 + pv 2) + pv 0) + (3 * ((pv 0 + pv 1 + pv 2) + pv 0) * ((pv 0 + pv 1 + pv 2) + pv 0) * ((pv 0 + pv 1 + pv 2) + pv 0) + pv 5)) := rfl

/-- Theorem 17 (Piece D1 Case II `w_2 <= hF` Complete Closure, with `P3_b` Guard Complement):
    Proves `P1_Ab_ok ∨ P1_Ac_ed_ok` unconditionally for ALL `w_2 <= hF`. -/
theorem all_w2_pieceD1_caseII_w2_le_hF
    (r s hF hZ W wG x w2 dw R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t : Nat)
    (hhF : 1 <= hF) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s)
    (hw : w2 + dw = hF) (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ)
    (h3hZ : 3 * hZ <= Delta3) (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) (ht : t <= hF + hZ)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdB_le : dB <= dtot) (hdef : def_t <= YZ * dtot + dg * dB)
    (hD1 : (hZ * (AY + dB) <= Delta3 * YZ) ∨ (2 * YZ <= hZ ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ))
    (hk3 : (3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ (AY + dB) + 4 * hZ <= 4 * YZ + Delta3) ∨ 4 * hZ <= Delta3)
    (hcII : dy * dtot <= (YZ + hF) * w2)
    (hp3b_c : hZ * hZ <= 2 * hF * (dtot + w2)) :
    P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t ∨
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t := by
  have hhFhZ : hF <= hZ := by rw [← hdg, ← hYZ_F, Nat.add_assoc]; exact le_add_right_p hF (dy + dg)
  have hhZ : 1 <= hZ := Nat.le_trans hhF hhFhZ
  have hYZ1 : 1 <= YZ := Nat.le_trans hhF (by rw [← hYZ_F]; exact le_add_right_p hF dy)
  have hdef_split : def_t <= hF * dtot + (dy * dtot + dg * dB) := by
    refine Nat.le_trans hdef ?_; rw [← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dtot | _ => dg * dB
    exact pexpr_le_of_norm e ((pv 0 + pv 1) * pv 2 + pv 3) (pv 0 * pv 2 + (pv 1 * pv 2 + pv 3)) rfl
  have hdef_dt : def_t <= hF * dtot + (dy + dg) * dtot :=
    Nat.le_trans hdef_split (add_le_add_left_p _ (by rw [right_distrib_p]; exact add_le_add_left_p _ (mul_le_mul_left_p dg hdB_le)))
  have hD3_3 : dw * (3 * hZ) + w2 * (6 * hZ) <= dw * Delta3 + w2 * (2 * Delta3) := by
    have h1 := add_le_add_p (mul_le_mul_left_p dw h3hZ) (mul_le_mul_left_p (2 * w2) h3hZ)
    let e : Nat -> Nat | 0 => dw | 1 => hZ | 2 => w2 | _ => Delta3
    have hL : dw * (3 * hZ) + w2 * (6 * hZ) = dw * (3 * hZ) + 2 * w2 * (3 * hZ) := pexpr_eq_of_norm e (pv 0 * (3 * pv 1) + pv 2 * (6 * pv 1)) (pv 0 * (3 * pv 1) + 2 * pv 2 * (3 * pv 1)) rfl
    have hR : dw * Delta3 + 2 * w2 * Delta3 = dw * Delta3 + w2 * (2 * Delta3) := pexpr_eq_of_norm e (pv 0 * pv 3 + 2 * pv 2 * pv 3) (pv 0 * pv 3 + pv 2 * (2 * pv 3)) rfl
    rw [hL, ← hR]; exact h1
  -- Subcase 1: `hF <= dy` => `dtot <= 3*w2` + automatic FULL bonus `w2*(hF + hZ)`, ZERO TREV-IU!
  cases Nat.le_total hF dy with
  | inl hhF_dy =>
      have hdt3 : dtot <= 3 * w2 := le_of_mul_le_mul_left_p (Nat.le_trans hhF hhF_dy) (Nat.le_trans hcII (by
        have h1 : YZ + hF <= 3 * dy := by
          rw [← hYZ_F]; cases exists_add_of_le_p hhF_dy with
          | intro r1 hr1 => rw [← hr1]; let e : Nat -> Nat | 0 => hF | _ => r1; exact pexpr_le_of_norm e ((pv 0 + (pv 0 + pv 1)) + pv 0) (3 * (pv 0 + pv 1)) rfl
        have h2 := mul_le_mul_right_p h1 w2
        let e : Nat -> Nat | 0 => dy | _ => w2
        have hR : 3 * dy * w2 = dy * (3 * w2) := pexpr_eq_of_norm e (3 * pv 0 * pv 1) (pv 0 * (3 * pv 1)) rfl
        rw [← hR]; exact h2))
      have hdefE : def_t <= hF * dtot + 3 * w2 * (dy + dg) := Nat.le_trans hdef_dt (add_le_add_left_p _ (by rw [Nat.mul_comm (3 * w2)]; exact mul_le_mul_left_p (dy + dg) hdt3))
      have hR0_w2 : dw + 2 * w2 <= R0 := Nat.le_trans (add_le_add_left_p dw (mul_le_mul_left_p 2 (Nat.le_trans (by rw [← hw]; exact le_add_right_p w2 dw) (Nat.le_trans hhF_dy (le_add_right_p dy dg))))) (pieceD_R0_ge_dw_2dydg hs hs2Z hw hYZ_F hdg)
      refine pieceD_w2le_lift_engine hhF hr hs hw hz hdz hef hD3 hdef_ef ha hdefE (pieceD_w2le_bonB Nat.le.refl hR0_w2 h2xt ht) ?_
      refine Nat.le_trans ?_ (add_le_add_right_p hD3_3 _)
      cases exists_add_of_le_p hhF_dy with
      | intro r1 hr1 => rw [← hdg, ← hYZ_F, ← hr1, ← hw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | 2 => r1 | _ => dg; exact pexpr_le_of_norm e _ _ d1_w2le_sub1_core
  | inr hdy_hF =>
      cases le_or_succ_le_p dy w2 with
      | inr hw2_lt_dy =>
          -- Subcase 2: `w2 < dy <= hF` => `1 <= dy`, `dtot <= YZ + hF`, ZERO TREV-IU!
          have hw2_dy : w2 <= dy := Nat.le_trans (le_add_right_p w2 1) hw2_lt_dy
          have hdy1 : 1 <= dy := Nat.le_trans (succ_le_succ_p (zero_le_p w2)) hw2_lt_dy
          have hdt : dtot <= YZ + hF := le_of_mul_le_mul_left_p hdy1 (Nat.le_trans hcII (by rw [Nat.mul_comm dy]; exact mul_le_mul_left_p (YZ + hF) hw2_dy))
          have hdefE : def_t <= hF * dtot + (dy + dg) * (YZ + hF) := Nat.le_trans hdef_dt (add_le_add_left_p _ (mul_le_mul_left_p (dy + dg) hdt))
          cases exists_add_of_le_p hw2_dy with
          | intro r1 hr1 =>
              have hr1_dw : r1 <= dw := le_of_add_le_add_left_p (c := w2) (by rw [hr1, hw]; exact hdy_hF)
              cases exists_add_of_le_p hr1_dw with
              | intro r2 hr2 =>
                  cases Nat.le_total R0 (2 * hF) with
                  | inl hR0_le =>
                      have h2dg_r2 : 2 * dg <= r2 := by
                        apply le_of_add_le_add_left_p (c := 2 * w2 + 2 * hF + 2 * r1)
                        have hL : 2 * w2 + 2 * hF + 2 * r1 + 2 * dg = 2 * hZ := by
                          rw [← hdg, ← hYZ_F, ← hr1]; let e : Nat -> Nat | 0 => w2 | 1 => hF | 2 => r1 | _ => dg
                          exact pexpr_eq_of_norm e (2 * pv 0 + 2 * pv 1 + 2 * pv 2 + 2 * pv 3) (2 * ((pv 1 + (pv 0 + pv 2)) + pv 3)) rfl
                        have hR : s <= 2 * w2 + 2 * hF + 2 * r1 + r2 := by
                          rw [← hs]; refine Nat.le_trans (add_le_add_right_p (add_le_add_right_p hR0_le hF) w2) ?_
                          rw [← hw, ← hr2]; let e : Nat -> Nat | 0 => w2 | 1 => r1 | _ => r2
                          exact pexpr_le_of_norm e (2 * (pv 0 + (pv 1 + pv 2)) + (pv 0 + (pv 1 + pv 2)) + pv 0) (2 * pv 0 + 2 * (pv 0 + (pv 1 + pv 2)) + 2 * pv 1 + pv 2) rfl
                        rw [hL]; exact Nat.le_trans hs2Z hR
                      cases exists_add_of_le_p h2dg_r2 with
                      | intro r3 hr3 =>
                          refine pieceD_w2le_lift_engine hhF hr hs hw hz hdz hef hD3 hdef_ef ha hdefE (pieceD_w2le_bon0 hs hs2Z hhFhZ hw h2xt) ?_
                          rw [Nat.add_zero]; refine Nat.le_trans ?_ hD3_3
                          rw [← hdg, ← hYZ_F, ← hr1, ← hw, ← hr2, ← hr3]; let e : Nat -> Nat | 0 => w2 | 1 => r1 | 2 => dg | _ => r3
                          exact pexpr_le_of_norm e _ _ d1_w2le_sub2_a
                  | inr hR0_ge =>
                      have hR0_bon : dw + 2 * w2 <= R0 := Nat.le_trans (by rw [← hw]; let e : Nat -> Nat | 0 => w2 | _ => dw; exact pexpr_le_of_norm e (pv 1 + 2 * pv 0) (2 * (pv 0 + pv 1)) rfl) hR0_ge
                      refine pieceD_w2le_lift_engine hhF hr hs hw hz hdz hef hD3 hdef_ef ha hdefE (pieceD_w2le_bonB Nat.le.refl hR0_bon h2xt ht) ?_
                      refine Nat.le_trans ?_ (add_le_add_right_p hD3_3 _)
                      rw [← hdg, ← hYZ_F, ← hr1, ← hw, ← hr2]; let e : Nat -> Nat | 0 => w2 | 1 => r1 | 2 => r2 | _ => dg
                      exact pexpr_le_of_norm e _ _ d1_w2le_sub2_b
      | inl hdy_w2 =>
          -- Subcase 3: `dy <= w2` (`w2 = dy + r1`) with universal `R0` bonus `b = min(w2, dy + dg)`!
          have hdefE : def_t <= hF * dtot + ((YZ + hF) * w2 + dg * dB) := Nat.le_trans hdef_split (add_le_add_left_p _ (add_le_add_right_p hcII _))
          have hR0_dd : dw + 2 * (dy + dg) <= R0 := pieceD_R0_ge_dw_2dydg hs hs2Z hw hYZ_F hdg
          have hP3b : dy * (hZ * hZ) <= 4 * hF * YZ * w2 := pieceD_p3b_compl_D1 hYZ_F hp3b_c hcII
          cases exists_add_of_le_p hdy_w2 with
          | intro r1 hr1 =>
              cases Nat.le_total dg r1 with
              | inl hdg_r1 =>
                  cases exists_add_of_le_p hdg_r1 with
                  | intro r2 hr2 =>
                      have hb_le : dy + dg <= w2 := by rw [← hr1, ← hr2]; exact add_le_add_left_p dy (le_add_right_p dg r2)
                      refine pieceD_w2le_lift_engine hhF hr hs hw hz hdz hef hD3 hdef_ef ha hdefE (pieceD_w2le_bonB hb_le hR0_dd h2xt ht) ?_
                      cases hD1 with
                      | inl hc1 =>
                          refine d1_w2le_c1_core hhZ hw hYZ_F hdg hdy_w2 hc1 hk3 ?_ ?_
                          · rw [← hdg, ← hYZ_F, ← hw, ← hr1, ← hr2]; let e : Nat -> Nat | 0 => dy | 1 => dg | 2 => r2 | _ => dw; exact pexpr_le_of_norm e _ _ d1_w2le_3a_c1_4
                          · rw [← hdg, ← hYZ_F, ← hw, ← hr1, ← hr2]; let e : Nat -> Nat | 0 => dy | 1 => dg | 2 => r2 | _ => dw; exact pexpr_le_of_norm e _ _ d1_w2le_3a_k3_3
                      | inr hc2 =>
                          have hYZ_dg : YZ <= dg := le_of_add_le_add_left_p (c := YZ) (by rw [hdg, ← Nat.two_mul]; exact hc2.1)
                          have hzero : 2 * dy + r2 + dw = 0 := Nat.le_antisymm (le_of_add_le_add_left_p (c := dg) (by
                            have hL : dg + (2 * dy + r2 + dw) = YZ := by rw [← hYZ_F, ← hw, ← hr1, ← hr2]; let e : Nat -> Nat | 0 => dg | 1 => dy | 2 => r2 | _ => dw; exact pexpr_eq_of_norm e (pv 0 + (2 * pv 1 + pv 2 + pv 3)) ((pv 1 + (pv 0 + pv 2) + pv 3) + pv 1) rfl
                            rw [hL, Nat.add_zero]; exact hYZ_dg)) (zero_le_p _)
                          have hdw0 : dw = 0 := Nat.le_antisymm (by rw [← hzero]; exact le_add_left_p _ dw) (zero_le_p _)
                          have hdy0 : dy = 0 := Nat.le_antisymm (by rw [← hzero]; let e : Nat -> Nat | 0 => dy | 1 => r2 | _ => dw; exact pexpr_le_of_norm e (pv 0) (2 * pv 0 + pv 1 + pv 2) rfl) (zero_le_p _)
                          have hr20 : r2 = 0 := Nat.le_antisymm (by rw [← hzero]; let e : Nat -> Nat | 0 => dy | 1 => r2 | _ => dw; exact pexpr_le_of_norm e (pv 1) (2 * pv 0 + pv 1 + pv 2) rfl) (zero_le_p _)
                          have hdg_dB : dg * dB <= Delta3 * YZ := Nat.le_trans (le_add_left_p (YZ * AY) _) (pieceD1_AY_dB_bound hhZ hdg (Or.inr hc2))
                          have h4hZ : 8 * YZ <= Delta3 := le_of_mul_le_mul_right_p hYZ1 (Nat.le_trans (by
                            have h2hZ : 2 * YZ <= hZ := hc2.1
                            have h1 := add_le_add_p (mul_le_mul_p h2hZ h2hZ) (mul_le_mul_right_p (mul_le_mul_left_p 2 h2hZ) YZ)
                            let e : Nat -> Nat | _ => YZ; exact Nat.le_trans (pexpr_le_of_norm e (8 * pv 0 * pv 0) (2 * pv 0 * (2 * pv 0) + 2 * (2 * pv 0) * pv 0) rfl) h1) hc2.2.1)
                          have hw2_eq : w2 = dg := by rw [← hr1, ← hr2, hdy0, hr20, Nat.zero_add, Nat.add_zero]
                          have hhF_eq : hF = dg := by rw [← hw, hdw0, Nat.add_zero, hw2_eq]
                          have hYZ_eq : YZ = dg := by rw [← hYZ_F, hdy0, Nat.add_zero, hhF_eq]
                          have hhZ_eq : hZ = 2 * dg := by rw [← hdg, hYZ_eq, Nat.two_mul]
                          rw [hdw0, Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add, hw2_eq, hhF_eq, hhZ_eq, hYZ_eq, hdy0]
                          rw [hYZ_eq] at hdg_dB h4hZ
                          refine Nat.le_trans (add_le_add_left_p (dg * (4 * (2 * dg))) (add_le_add_left_p ((dg + dg) * dg) hdg_dB)) ?_
                          have h1 := mul_le_mul_left_p dg h4hZ
                          let e : Nat -> Nat | 0 => dg | _ => Delta3
                          have hL : dg * (4 * (2 * dg)) + ((dg + dg) * dg + Delta3 * dg) <= dg * (8 * dg) + dg * Delta3 + (0 + dg) * (dg + 2 * dg) :=
                            pexpr_le_of_norm e (pv 0 * (4 * (2 * pv 0)) + ((pv 0 + pv 0) * pv 0 + pv 1 * pv 0)) (pv 0 * (8 * pv 0) + pv 0 * pv 1 + (0 + pv 0) * (pv 0 + 2 * pv 0)) rfl
                          have hR : dg * Delta3 + dg * Delta3 + (0 + dg) * (dg + 2 * dg) = dg * (2 * Delta3) + (0 + dg) * (dg + 2 * dg) :=
                            pexpr_eq_of_norm e (pv 0 * pv 1 + pv 0 * pv 1 + (0 + pv 0) * (pv 0 + 2 * pv 0)) (pv 0 * (2 * pv 1) + (0 + pv 0) * (pv 0 + 2 * pv 0)) rfl
                          rw [← hR]; exact Nat.le_trans hL (add_le_add_right_p (add_le_add_right_p h1 _) _)
              | inr hr1_dg =>
                  have hR0_w2 : dw + 2 * w2 <= R0 := Nat.le_trans (add_le_add_left_p dw (mul_le_mul_left_p 2 (by rw [← hr1]; exact add_le_add_left_p dy hr1_dg))) hR0_dd
                  refine pieceD_w2le_lift_engine hhF hr hs hw hz hdz hef hD3 hdef_ef ha hdefE (pieceD_w2le_bonB Nat.le.refl hR0_w2 h2xt ht) ?_
                  cases hD1 with
                  | inl hc1 =>
                      refine d1_w2le_c1_core hhZ hw hYZ_F hdg hdy_w2 hc1 hk3 ?_ ?_
                      · apply le_of_mul_le_mul_left_p hhF
                        apply le_of_add_le_add_right_p (c := 4 * hF * YZ * w2 + dy * (dg * dg + hF * hF))
                        have hsq : 2 * dg * hF <= dg * dg + hF * hF := two_mul_le_sq_w2le dg hF
                        have hadd := add_le_add_p hP3b (mul_le_mul_left_p dy hsq)
                        have hstep : hF * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 + dg * (4 * YZ)) + 4 * hF * YZ * w2 + dy * (dg * dg + hF * hF) <=
                                     hF * (dw * (4 * hZ) + w2 * (8 * hZ) + w2 * (hF + hZ)) + dy * (hZ * hZ) + dy * (2 * dg * hF) := by
                          rw [← hdg, ← hYZ_F, ← hw, ← hr1]; let e : Nat -> Nat | 0 => dy | 1 => r1 | 2 => dw | _ => dg
                          exact pexpr_le_of_norm e _ _ d1_w2le_3b_c1_4_sos
                        have hR_assoc : hF * (dw * (4 * hZ) + w2 * (8 * hZ) + w2 * (hF + hZ)) + dy * (hZ * hZ) + dy * (2 * dg * hF) =
                                        hF * (dw * (4 * hZ) + w2 * (8 * hZ) + w2 * (hF + hZ)) + (dy * (hZ * hZ) + dy * (2 * dg * hF)) := by rw [Nat.add_assoc]
                        rw [← Nat.add_assoc]; refine Nat.le_trans hstep (by rw [hR_assoc]; exact add_le_add_left_p _ hadd)
                      · apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 3))
                        apply le_of_add_le_add_right_p (c := 4 * dg * dg + 9 * dy * dy)
                        have hsq : 12 * dg * dy <= 4 * dg * dg + 9 * dy * dy := by
                          have h1 := two_mul_le_sq_w2le (2 * dg) (3 * dy)
                          let e : Nat -> Nat | 0 => dg | _ => dy
                          have hL : 12 * dg * dy = 2 * (2 * dg) * (3 * dy) := pexpr_eq_of_norm e (12 * pv 0 * pv 1) (2 * (2 * pv 0) * (3 * pv 1)) rfl
                          have hR : 2 * dg * (2 * dg) + 3 * dy * (3 * dy) = 4 * dg * dg + 9 * dy * dy := pexpr_eq_of_norm e (2 * pv 0 * (2 * pv 0) + 3 * pv 1 * (3 * pv 1)) (4 * pv 0 * pv 0 + 9 * pv 1 * pv 1) rfl
                          rw [hL, ← hR]; exact h1
                        have hstep : 4 * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 + dg * (3 * hZ)) + (4 * dg * dg + 9 * dy * dy) <=
                                     4 * (dw * (3 * hZ) + w2 * (6 * hZ) + w2 * (hF + hZ) + 4 * dg * dg) + 12 * dg * dy := by
                          rw [← hdg, ← hYZ_F, ← hw, ← hr1]; let e : Nat -> Nat | 0 => dy | 1 => r1 | 2 => dw | _ => dg
                          exact pexpr_le_of_norm e _ _ d1_w2le_3b_k3_3_sos
                        exact Nat.le_trans hstep (add_le_add_left_p _ hsq)
                  | inr hc2 =>
                      have hYZ_dg : YZ <= dg := le_of_add_le_add_left_p (c := YZ) (by rw [hdg, ← Nat.two_mul]; exact hc2.1)
                      cases exists_add_of_le_p hYZ_dg with
                      | intro r2 hr2 =>
                          have hdg_dB : dg * dB + 3 * YZ * YZ <= Delta3 * YZ := (case2_dg_dB_master hhZ hdg hc2.2.1 hc2.2.2).1
                          apply le_of_mul_le_mul_right_p hYZ1
                          apply le_of_add_le_add_right_p (c := 3 * YZ * YZ * YZ + 4 * hF * YZ * w2)
                          have h1 : (dw * (hF + 2 * w2) + w2 * (4 * hZ) + ((YZ + hF) * w2 + dg * dB)) * YZ + (3 * YZ * YZ * YZ + 4 * hF * YZ * w2) <=
                                    (dw * (hF + 2 * w2) * YZ + w2 * (4 * hZ) * YZ + (YZ + hF) * w2 * YZ + 4 * hF * YZ * w2) + (Delta3 * YZ) * YZ := by
                            have hA := add_le_add_left_p (dw * (hF + 2 * w2) * YZ + w2 * (4 * hZ) * YZ + (YZ + hF) * w2 * YZ + 4 * hF * YZ * w2) (mul_le_mul_right_p hdg_dB YZ)
                            let e : Nat -> Nat | 0 => dw * (hF + 2 * w2) | 1 => w2 * (4 * hZ) | 2 => (YZ + hF) * w2 | 3 => dg * dB | 4 => YZ | _ => 4 * hF * YZ * w2
                            have hL : (dw * (hF + 2 * w2) + w2 * (4 * hZ) + ((YZ + hF) * w2 + dg * dB)) * YZ + (3 * YZ * YZ * YZ + 4 * hF * YZ * w2) =
                                      (dw * (hF + 2 * w2) * YZ + w2 * (4 * hZ) * YZ + (YZ + hF) * w2 * YZ + 4 * hF * YZ * w2) + (dg * dB + 3 * YZ * YZ) * YZ :=
                              pexpr_eq_of_norm e ((pv 0 + pv 1 + (pv 2 + pv 3)) * pv 4 + (3 * pv 4 * pv 4 * pv 4 + pv 5)) ((pv 0 * pv 4 + pv 1 * pv 4 + pv 2 * pv 4 + pv 5) + (pv 3 + 3 * pv 4 * pv 4) * pv 4) rfl
                            rw [hL]; exact hA
                          have hstep : dw * (hF + 2 * w2) * YZ + w2 * (4 * hZ) * YZ + (YZ + hF) * w2 * YZ + 4 * hF * YZ * w2 <=
                                       r1 * (hZ * hZ + 2 * hZ * YZ) + w2 * (hF + hZ) * YZ + 3 * YZ * YZ * YZ + dy * (hZ * hZ) := by
                            rw [← hdg, ← hr2, ← hYZ_F, ← hw, ← hr1]; let e : Nat -> Nat | 0 => dy | 1 => r1 | 2 => dw | _ => r2
                            exact pexpr_le_of_norm e _ _ d1_w2le_3b_c2
                          refine Nat.le_trans h1 (Nat.le_trans (add_le_add_right_p hstep _) ?_)
                          have h2 := add_le_add_p (mul_le_mul_left_p r1 hc2.2.1) hP3b
                          have hR_id : (r1 * (Delta3 * YZ) + 4 * hF * YZ * w2) + (w2 * (hF + hZ) * YZ + 3 * YZ * YZ * YZ + (Delta3 * YZ) * YZ) =
                                       (dw * Delta3 + w2 * (2 * Delta3) + w2 * (hF + hZ)) * YZ + (3 * YZ * YZ * YZ + 4 * hF * YZ * w2) := by
                            generalize 4 * hF * YZ * w2 = P4
                            rw [← hYZ_F, ← hw, ← hr1]; let e : Nat -> Nat | 0 => dy | 1 => r1 | 2 => dw | 3 => Delta3 | 4 => hZ | _ => P4
                            exact pexpr_eq_of_norm e _ _ d1_w2le_3b_c2_R_id
                          rw [← hR_id]
                          have hL2 : r1 * (hZ * hZ + 2 * hZ * YZ) + w2 * (hF + hZ) * YZ + 3 * YZ * YZ * YZ + dy * (hZ * hZ) + (Delta3 * YZ) * YZ =
                                     (r1 * (hZ * hZ + 2 * hZ * YZ) + dy * (hZ * hZ)) + (w2 * (hF + hZ) * YZ + 3 * YZ * YZ * YZ + (Delta3 * YZ) * YZ) := by
                            let e : Nat -> Nat | 0 => r1 * (hZ * hZ + 2 * hZ * YZ) | 1 => w2 * (hF + hZ) * YZ | 2 => 3 * YZ * YZ * YZ | 3 => dy * (hZ * hZ) | _ => (Delta3 * YZ) * YZ
                            exact pexpr_eq_of_norm e (pv 0 + pv 1 + pv 2 + pv 3 + pv 4) ((pv 0 + pv 3) + (pv 1 + pv 2 + pv 4)) rfl
                          rw [hL2]; exact add_le_add_right_p h2 _

end TrevIuEffectiveQuarterTower
