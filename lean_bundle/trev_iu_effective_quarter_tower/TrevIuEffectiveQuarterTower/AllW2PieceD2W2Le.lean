-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Theorem 14):
-- Piece D2 Case II (`w_2 <= hF`): Complete Unconditional Closure with `P3_b` Guard Complement.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceDW2LeCore

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def d2_hF : PExpr := pv 0 + pv 1
private def d2_YZ4 : PExpr := 4 * d2_hF + pv 2
private def d2_hZ4 : PExpr := d2_YZ4 + pv 3
private theorem d2_w2le_contra4 : polyLe
    (normExpr (4 * d2_hF * d2_YZ4 * pv 0 + 2 * d2_hF * d2_YZ4 * d2_hZ4 + pv 1 * pv 1 * pv 1))
    (normExpr ((3 * d2_hF + pv 2) * (d2_hZ4 * d2_hZ4))) = true := rfl

private theorem d2_w2le_r0le_a : polyLe
    (normExpr ((pv 2 + pv 1) * ((pv 0 + (pv 2 + pv 1)) + 2 * pv 0) + (((pv 0 + (pv 2 + pv 1) + (pv 0 + pv 2)) + (pv 0 + (pv 2 + pv 1))) * pv 0 + (pv 0 + (pv 2 + pv 1) + (pv 0 + pv 2)) * (pv 0 + (pv 2 + pv 1) + (pv 0 + pv 2) + pv 3))))
    (normExpr (4 * (pv 0 + (pv 2 + pv 1) + (pv 0 + pv 2) + pv 3) * (pv 0 + (pv 2 + pv 1)))) = true := rfl

private theorem d2_w2le_r0le_b : polyLe
    (normExpr (pv 2 * (((pv 0 + pv 1) + pv 2) + 2 * (pv 0 + pv 1)) + ((((pv 0 + pv 1) + pv 2 + pv 0) + ((pv 0 + pv 1) + pv 2)) * (pv 0 + pv 1) + ((pv 0 + pv 1) + pv 2 + pv 0) * ((pv 0 + pv 1) + pv 2 + pv 0 + pv 3))))
    (normExpr (4 * ((pv 0 + pv 1) + pv 2 + pv 0 + pv 3) * ((pv 0 + pv 1) + pv 2))) = true := rfl

private theorem d2_w2le_r0ge_dy0 : polyLe
    (normExpr (pv 1 * (d2_hF + 2 * pv 0) + (d2_hF + d2_hF) * pv 0 + d2_hF * d2_hF))
    (normExpr (4 * d2_hF * d2_hF + pv 0 * (d2_hF + d2_hF))) = true := rfl

private theorem d2_w2le_r0ge_dy2 : polyLe
    (normExpr (pv 1 * (d2_hF + 2 * pv 0) + ((d2_hF + 2 * d2_hF) + d2_hF) * pv 0 + (d2_hF + 2 * d2_hF) * (d2_hF + 2 * d2_hF)))
    (normExpr (4 * (d2_hF + 2 * d2_hF) * d2_hF + pv 0 * (d2_hF + (d2_hF + 2 * d2_hF)))) = true := rfl

private def d2_m1_u : PExpr := pv 0 + pv 1
private def d2_m1_hF : PExpr := d2_m1_u + pv 2
private def d2_m1_dy : PExpr := 3 * pv 0 + 2 * pv 1 + 2 * pv 2
private def d2_m1_YZ : PExpr := d2_m1_hF + d2_m1_dy
private def d2_m1_hZ : PExpr := d2_m1_YZ + pv 3
private theorem d2_w2le_mid_1 : polyLe
    (normExpr (5 * d2_m1_hF * (pv 2 * (d2_m1_hF + 2 * d2_m1_u) + ((d2_m1_YZ + d2_m1_hF) * d2_m1_u + d2_m1_YZ * d2_m1_hZ)) + (4 * d2_m1_hF * d2_m1_YZ * d2_m1_u + 2 * d2_m1_hF * d2_m1_YZ * d2_m1_hZ)))
    (normExpr (5 * d2_m1_hF * (4 * d2_m1_hZ * d2_m1_hF + d2_m1_u * (d2_m1_hF + d2_m1_hZ)) + d2_m1_dy * (d2_m1_hZ * d2_m1_hZ))) = true := rfl

private def d2_m2_v : PExpr := pv 1 + pv 2
private def d2_m2_hF : PExpr := pv 0 + d2_m2_v
private def d2_m2_dy : PExpr := 3 * pv 0 + 3 * pv 1 + 2 * pv 2
private def d2_m2_YZ : PExpr := d2_m2_hF + d2_m2_dy
private def d2_m2_hZ : PExpr := d2_m2_YZ + pv 3
private theorem d2_w2le_mid_2 : polyLe
    (normExpr (5 * d2_m2_hF * (d2_m2_v * (d2_m2_hF + 2 * pv 0) + ((d2_m2_YZ + d2_m2_hF) * pv 0 + d2_m2_YZ * d2_m2_hZ)) + (4 * d2_m2_hF * d2_m2_YZ * pv 0 + 2 * d2_m2_hF * d2_m2_YZ * d2_m2_hZ)))
    (normExpr (5 * d2_m2_hF * (4 * d2_m2_hZ * d2_m2_hF + pv 0 * (d2_m2_hF + d2_m2_hZ)) + d2_m2_dy * (d2_m2_hZ * d2_m2_hZ))) = true := rfl

/-- Theorem 14 (Piece D2 Case II `w_2 < hF` Complete Closure, with `P3_b` Guard Complement):
    Proves `P1_Ab_ok ∨ P1_Ac_ed_ok` unconditionally for ALL `w_2 < hF` (`1 <= dw`). -/
theorem all_w2_pieceD2_caseII_w2_le_hF
    (r s hF hZ W wG x w2 dw R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg dB def_t : Nat)
    (hhF : 1 <= hF) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s)
    (hw : w2 + dw = hF) (hdw_pos : 1 <= dw) (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ)
    (h2YZ_ge : hZ <= 2 * YZ) (h4hZ : 4 * hZ <= Delta3)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) (ht : t <= hF + hZ)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdef : def_t <= YZ * dtot + dg * dB)
    (hcII : dy * dtot + YZ * dB <= (YZ + hF) * w2 + YZ * hZ)
    (hp3b_c : hZ * hZ <= 2 * hF * (dtot + w2)) :
    P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t ∨
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t := by
  have hhFhZ : hF <= hZ := by rw [← hdg, ← hYZ_F, Nat.add_assoc]; exact le_add_right_p hF (dy + dg)
  have hdg_le_YZ : dg <= YZ := le_of_add_le_add_left_p (c := YZ) (by rw [hdg, ← Nat.two_mul]; exact h2YZ_ge)
  have hdefE : def_t <= hF * dtot + ((YZ + hF) * w2 + YZ * hZ) := by
    refine Nat.le_trans hdef ?_
    have h1 : YZ * dtot + dg * dB <= hF * dtot + (dy * dtot + YZ * dB) := by
      have hA : dg * dB <= (hF + dy) * dB := by rw [hYZ_F]; exact mul_le_mul_right_p hdg_le_YZ dB
      rw [← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dtot | 3 => dg * dB | _ => (hF + dy) * dB
      have hL : (hF + dy) * dtot + dg * dB = (hF * dtot + dy * dtot) + dg * dB := pexpr_eq_of_norm e ((pv 0 + pv 1) * pv 2 + pv 3) ((pv 0 * pv 2 + pv 1 * pv 2) + pv 3) rfl
      have hR : hF * dtot + (dy * dtot + (hF + dy) * dB) = (hF * dtot + dy * dtot) + (hF + dy) * dB := pexpr_eq_of_norm e (pv 0 * pv 2 + (pv 1 * pv 2 + pv 4)) ((pv 0 * pv 2 + pv 1 * pv 2) + pv 4) rfl
      rw [hL, hR]; exact add_le_add_left_p _ hA
    exact Nat.le_trans h1 (add_le_add_left_p (hF * dtot) hcII)
  have hPex : dy * (hZ * hZ) <= 4 * hF * YZ * w2 + 2 * hF * YZ * hZ :=
    Nat.le_trans (le_add_right_p _ (2 * hF * YZ * dB)) (pieceD_p3b_compl_D2 hYZ_F hp3b_c hcII)
  have hD3_red : ∀ (bon : Nat),
      (dw * (hF + 2 * w2) + ((YZ + hF) * w2 + YZ * hZ) <= 4 * hZ * hF + bon) ->
      dw * (hF + 2 * w2) + w2 * (4 * hZ) + ((YZ + hF) * w2 + YZ * hZ) <= dw * Delta3 + w2 * (2 * Delta3) + bon := fun bon h => by
    have h4 : 4 * hZ * hF + w2 * (4 * hZ) <= dw * Delta3 + w2 * (2 * Delta3) := by
      have h1 := add_le_add_p (mul_le_mul_left_p dw h4hZ) (mul_le_mul_left_p (2 * w2) h4hZ)
      have hL : 4 * hZ * hF + w2 * (4 * hZ) <= dw * (4 * hZ) + 2 * w2 * (4 * hZ) := by
        rw [← hw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | _ => hZ
        exact pexpr_le_of_norm e (4 * pv 2 * (pv 0 + pv 1) + pv 0 * (4 * pv 2)) (pv 1 * (4 * pv 2) + 2 * pv 0 * (4 * pv 2)) rfl
      have hR : dw * Delta3 + 2 * w2 * Delta3 = dw * Delta3 + w2 * (2 * Delta3) := by
        let e : Nat -> Nat | 0 => dw | 1 => Delta3 | _ => w2
        exact pexpr_eq_of_norm e (pv 0 * pv 1 + 2 * pv 2 * pv 1) (pv 0 * pv 1 + pv 2 * (2 * pv 1)) rfl
      rw [← hR]; exact Nat.le_trans hL h1
    have hadd := add_le_add_right_p h (w2 * (4 * hZ))
    let e : Nat -> Nat | 0 => dw * (hF + 2 * w2) | 1 => (YZ + hF) * w2 + YZ * hZ | 2 => w2 * (4 * hZ) | 3 => 4 * hZ * hF | _ => bon
    have hL : dw * (hF + 2 * w2) + w2 * (4 * hZ) + ((YZ + hF) * w2 + YZ * hZ) = (dw * (hF + 2 * w2) + ((YZ + hF) * w2 + YZ * hZ)) + w2 * (4 * hZ) :=
      pexpr_eq_of_norm e (pv 0 + pv 2 + pv 1) ((pv 0 + pv 1) + pv 2) rfl
    have hR : (4 * hZ * hF + bon) + w2 * (4 * hZ) = (4 * hZ * hF + w2 * (4 * hZ)) + bon := pexpr_eq_of_norm e ((pv 3 + pv 4) + pv 2) ((pv 3 + pv 2) + pv 4) rfl
    rw [hL]; exact Nat.le_trans hadd (by rw [hR]; exact add_le_add_right_p h4 bon)
  cases Nat.le_total (3 * hF) dy with
  | inl hdy3 =>
      cases exists_add_of_le_p hdy3 with
      | intro r2 hr2 =>
          have hcontra : 4 * hF * YZ * w2 + 2 * hF * YZ * hZ + dw * dw * dw <= dy * (hZ * hZ) := by
            have hYZ4 : YZ = 4 * hF + r2 := by rw [← hYZ_F, ← hr2]; let e : Nat -> Nat | 0 => hF | _ => r2; exact pexpr_eq_of_norm e (pv 0 + (3 * pv 0 + pv 1)) (4 * pv 0 + pv 1) rfl
            rw [← hdg, hYZ4, ← hr2, ← hw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | 2 => r2 | _ => dg
            exact pexpr_le_of_norm e _ _ d2_w2le_contra4
          have hpos2 : 1 <= dw * dw := Nat.le_trans hdw_pos (by have h1 := mul_le_mul_left_p dw hdw_pos; rw [Nat.mul_one] at h1; exact h1)
          have hpos3 : 1 <= dw * dw * dw := Nat.le_trans hpos2 (by have h1 := mul_le_mul_left_p (dw * dw) hdw_pos; rw [Nat.mul_one] at h1; exact h1)
          have hbad := Nat.le_trans (add_le_add_left_p (4 * hF * YZ * w2 + 2 * hF * YZ * hZ) hpos3) (Nat.le_trans hcontra hPex)
          have h0 : 1 <= 0 := le_of_add_le_add_left_p (c := 4 * hF * YZ * w2 + 2 * hF * YZ * hZ) (by rw [Nat.add_zero]; exact hbad)
          exact absurd h0 (Nat.not_succ_le_zero 0)
  | inr hdy_le3 =>
      cases Nat.le_total R0 (2 * hF) with
      | inl hR0_le =>
          have hdy_le_hF : dy <= hF := by
            apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1))
            apply le_of_add_le_add_left_p (c := 2 * hF)
            have h1 : 2 * hF + 2 * dy <= 2 * hZ := by rw [← hdg, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_le_of_norm e (2 * pv 0 + 2 * pv 1) (2 * ((pv 0 + pv 1) + pv 2)) rfl
            have hw2_hF : w2 <= hF := by rw [← hw]; exact le_add_right_p w2 dw
            have h2 : s <= 2 * hF + 2 * hF := by
              rw [← hs]; have hA := add_le_add_p hR0_le (add_le_add_left_p hF hw2_hF)
              rw [Nat.add_assoc R0 hF w2]
              have hR : 2 * hF + (hF + hF) = 2 * hF + 2 * hF := by let e0 : Nat -> Nat | _ => hF; exact pexpr_eq_of_norm e0 (2 * pv 0 + (pv 0 + pv 0)) (2 * pv 0 + 2 * pv 0) rfl
              rw [← hR]; exact hA
            exact Nat.le_trans h1 (Nat.le_trans hs2Z h2)
          refine pieceD_w2le_lift_engine hhF hr hs hw hz hdz hef hD3 hdef_ef ha hdefE
            (pieceD_w2le_bon0 hs hs2Z hhFhZ hw h2xt) (hD3_red 0 ?_)
          rw [Nat.add_zero]
          cases Nat.le_total w2 dy with
          | inl hwdy =>
              cases exists_add_of_le_p hwdy with
              | intro r2 hr2 =>
                  have hr2_dw : r2 <= dw := le_of_add_le_add_left_p (c := w2) (by rw [hr2, hw]; exact hdy_le_hF)
                  cases exists_add_of_le_p hr2_dw with
                  | intro r1 hr1 =>
                      rw [← hdg, ← hYZ_F, ← hr2, ← hw, ← hr1]; let e : Nat -> Nat | 0 => w2 | 1 => r1 | 2 => r2 | _ => dg
                      exact pexpr_le_of_norm e _ _ d2_w2le_r0le_a
          | inr hdyw =>
              cases exists_add_of_le_p hdyw with
              | intro r1 hr1 =>
                  rw [← hdg, ← hYZ_F, ← hw, ← hr1]; let e : Nat -> Nat | 0 => dy | 1 => r1 | 2 => dw | _ => dg
                  exact pexpr_le_of_norm e _ _ d2_w2le_r0le_b
      | inr hR0_ge =>
          have hR0_bon : dw + 2 * w2 <= R0 := Nat.le_trans (by rw [← hw]; let e : Nat -> Nat | 0 => w2 | _ => dw; exact pexpr_le_of_norm e (pv 1 + 2 * pv 0) (2 * (pv 0 + pv 1)) rfl) hR0_ge
          refine pieceD_w2le_lift_engine hhF hr hs hw hz hdz hef hD3 hdef_ef ha hdefE
            (pieceD_w2le_bonB Nat.le.refl hR0_bon h2xt ht) (hD3_red (w2 * (hF + hZ)) ?_)
          cases Nat.le_total dy (2 * hF) with
          | inl hdy2 =>
              have hconc : ∀ (D : Nat), D <= 2 * hF ->
                  dw * (hF + 2 * w2) + (((hF + D) + hF) * w2 + (hF + D) * ((hF + D) + dg)) <=
                  4 * ((hF + D) + dg) * hF + w2 * (hF + ((hF + D) + dg)) := fun D hD => by
                have hdg_mono : dw * (hF + 2 * w2) + ((hF + D) + hF) * w2 + (hF + D) * (hF + D) <=
                                4 * (hF + D) * hF + w2 * (hF + (hF + D)) ->
                                dw * (hF + 2 * w2) + (((hF + D) + hF) * w2 + (hF + D) * ((hF + D) + dg)) <=
                                4 * ((hF + D) + dg) * hF + w2 * (hF + ((hF + D) + dg)) := fun h0 => by
                  have hdg_le : (hF + D) * dg <= 4 * dg * hF + w2 * dg := by
                    have h1 : hF + D <= 3 * hF := Nat.le_trans (add_le_add_left_p hF hD) (by let e : Nat -> Nat | _ => hF; exact pexpr_le_of_norm e (pv 0 + 2 * pv 0) (3 * pv 0) rfl)
                    refine Nat.le_trans (mul_le_mul_right_p h1 dg) ?_
                    let e : Nat -> Nat | 0 => hF | 1 => dg | _ => w2
                    exact pexpr_le_of_norm e ((3 * pv 0) * pv 1) (4 * pv 1 * pv 0 + pv 2 * pv 1) rfl
                  have hadd := add_le_add_p h0 hdg_le
                  let e : Nat -> Nat | 0 => dw * (hF + 2 * w2) | 1 => ((hF + D) + hF) * w2 | 2 => hF + D | 3 => dg | 4 => hF | _ => w2
                  have hL : dw * (hF + 2 * w2) + (((hF + D) + hF) * w2 + (hF + D) * ((hF + D) + dg)) =
                            (dw * (hF + 2 * w2) + ((hF + D) + hF) * w2 + (hF + D) * (hF + D)) + (hF + D) * dg :=
                    pexpr_eq_of_norm e (pv 0 + (pv 1 + pv 2 * (pv 2 + pv 3))) ((pv 0 + pv 1 + pv 2 * pv 2) + pv 2 * pv 3) rfl
                  have hR : (4 * (hF + D) * hF + w2 * (hF + (hF + D))) + (4 * dg * hF + w2 * dg) =
                            4 * ((hF + D) + dg) * hF + w2 * (hF + ((hF + D) + dg)) :=
                    pexpr_eq_of_norm e ((4 * pv 2 * pv 4 + pv 5 * (pv 4 + pv 2)) + (4 * pv 3 * pv 4 + pv 5 * pv 3)) (4 * (pv 2 + pv 3) * pv 4 + pv 5 * (pv 4 + (pv 2 + pv 3))) rfl
                  rw [hL, ← hR]; exact hadd
                apply hdg_mono
                let A0 := dw * (hF + 2 * w2) + 2 * hF * w2 + hF * hF
                let B0 := 4 * hF * hF + 2 * hF * w2
                have hL0 : ∀ (v : Nat), (A0 + v * v) + (w2 + 2 * hF) * v = dw * (hF + 2 * w2) + ((hF + v) + hF) * w2 + (hF + v) * (hF + v) := fun v => by
                  let e : Nat -> Nat | 0 => dw * (hF + 2 * w2) | 1 => hF | 2 => w2 | _ => v
                  exact pexpr_eq_of_norm e (((pv 0 + 2 * pv 1 * pv 2 + pv 1 * pv 1) + pv 3 * pv 3) + (pv 2 + 2 * pv 1) * pv 3) (pv 0 + ((pv 1 + pv 3) + pv 1) * pv 2 + (pv 1 + pv 3) * (pv 1 + pv 3)) rfl
                have hR0 : ∀ (v : Nat), (B0 + (2 * hF) * v) + (w2 + 2 * hF) * v = 4 * (hF + v) * hF + w2 * (hF + (hF + v)) := fun v => by
                  let e : Nat -> Nat | 0 => hF | 1 => w2 | _ => v
                  exact pexpr_eq_of_norm e (((4 * pv 0 * pv 0 + 2 * pv 0 * pv 1) + (2 * pv 0) * pv 2) + (pv 1 + 2 * pv 0) * pv 2) (4 * (pv 0 + pv 2) * pv 0 + pv 1 * (pv 0 + (pv 0 + pv 2))) rfl
                have hpt0 : A0 + 0 * 0 <= B0 + (2 * hF) * 0 := le_of_add_le_add_right_p (c := (w2 + 2 * hF) * 0) (by
                  rw [hL0 0, hR0 0, Nat.add_zero, ← hw]; let e : Nat -> Nat | 0 => w2 | _ => dw; exact pexpr_le_of_norm e _ _ d2_w2le_r0ge_dy0)
                have hpt2 : A0 + (2 * hF) * (2 * hF) <= B0 + (2 * hF) * (2 * hF) := le_of_add_le_add_right_p (c := (w2 + 2 * hF) * (2 * hF)) (by
                  rw [hL0 (2 * hF), hR0 (2 * hF), ← hw]; let e : Nat -> Nat | 0 => w2 | _ => dw; exact pexpr_le_of_norm e _ _ d2_w2le_r0ge_dy2)
                have hmid := concave_quad_le_of_endpoints_p (zero_le_p D) hD hpt0 hpt2
                have hadd := add_le_add_right_p hmid ((w2 + 2 * hF) * D)
                rw [hL0 D, hR0 D] at hadd; exact hadd
              rw [← hdg, ← hYZ_F]; exact hconc dy hdy2
          | inr h2dy =>
              cases exists_add_of_le_p h2dy with
              | intro dy3 hdy3 =>
                  have hdy3_le : dy3 <= hF := le_of_add_le_add_left_p (c := 2 * hF) (by
                    rw [hdy3]; have hR : 2 * hF + hF = 3 * hF := by let e : Nat -> Nat | _ => hF; exact pexpr_eq_of_norm e (2 * pv 0 + pv 0) (3 * pv 0) rfl
                    rw [hR]; exact hdy_le3)
                  have h5hF_pos : 1 <= 5 * hF := Nat.le_trans hhF (by let e : Nat -> Nat | _ => hF; exact pexpr_le_of_norm e (pv 0) (5 * pv 0) rfl)
                  apply le_of_mul_le_mul_left_p h5hF_pos
                  have hstep : 5 * hF * (dw * (hF + 2 * w2) + ((YZ + hF) * w2 + YZ * hZ)) + (4 * hF * YZ * w2 + 2 * hF * YZ * hZ) <=
                               5 * hF * (4 * hZ * hF + w2 * (hF + hZ)) + dy * (hZ * hZ) := by
                    cases Nat.le_total dy3 w2 with
                    | inl h3w =>
                        cases exists_add_of_le_p h3w with
                        | intro r1 hr1 =>
                            have hdy_eq : dy = 3 * dy3 + 2 * r1 + 2 * dw := by
                              rw [← hdy3, ← hw, ← hr1]; let e : Nat -> Nat | 0 => dy3 | 1 => r1 | _ => dw
                              exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2) + pv 0) (3 * pv 0 + 2 * pv 1 + 2 * pv 2) rfl
                            rw [← hdg, ← hYZ_F, hdy_eq, ← hw, ← hr1]
                            let e : Nat -> Nat | 0 => dy3 | 1 => r1 | 2 => dw | _ => dg
                            exact pexpr_le_of_norm e _ _ d2_w2le_mid_1
                    | inr hw3 =>
                        cases exists_add_of_le_p hw3 with
                        | intro r1 hr1 =>
                            have hr1_dw : r1 <= dw := le_of_add_le_add_left_p (c := w2) (by rw [hr1, hw]; exact hdy3_le)
                            cases exists_add_of_le_p hr1_dw with
                            | intro r2 hr2 =>
                                have hdy_eq : dy = 3 * w2 + 3 * r1 + 2 * r2 := by
                                  rw [← hdy3, ← hw, ← hr1, ← hr2]; let e : Nat -> Nat | 0 => w2 | 1 => r1 | _ => r2
                                  exact pexpr_eq_of_norm e (2 * (pv 0 + (pv 1 + pv 2)) + (pv 0 + pv 1)) (3 * pv 0 + 3 * pv 1 + 2 * pv 2) rfl
                                rw [← hdg, ← hYZ_F, hdy_eq, ← hw, ← hr2]
                                let e : Nat -> Nat | 0 => w2 | 1 => r1 | 2 => r2 | _ => dg
                                exact pexpr_le_of_norm e _ _ d2_w2le_mid_2
                  exact le_of_add_le_add_right_p (c := 4 * hF * YZ * w2 + 2 * hF * YZ * hZ)
                    (Nat.le_trans hstep (add_le_add_left_p _ hPex))

end TrevIuEffectiveQuarterTower
