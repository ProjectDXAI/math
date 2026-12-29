-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Theorems 15-16):
-- Piece D2 Case II (`w_2 >= hF`) + Complete Unified Piece D2 Case II Closure (`ALL w_2 >= 0`).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceD2Miracle1

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

-- Top-level normalized polynomial checks for Piece D2 Miracle 2 (`R0 >= 2*hF + dw2`, `0 <= dw2 <= YZ`).
private def m2_YZ : PExpr := pv 0 + pv 1
private def m2_hZ : PExpr := m2_YZ + pv 2
-- Exact `slope >= YZ*hZ`: `hF*hZ + YZ*(YZ+hF) + YZ*hZ <= 2*YZ*hZ + hF*(2*YZ) + (YZ+hF)*hF`!
private theorem d2_m2_sl_exact : polyLe
    (normExpr (pv 0 * m2_hZ + m2_YZ * (m2_YZ + pv 0) + m2_YZ * m2_hZ))
    (normExpr (2 * m2_YZ * m2_hZ + pv 0 * (2 * m2_YZ) + (m2_YZ + pv 0) * pv 0)) = true := rfl

private def m2_YZ4 : PExpr := 4 * pv 0 + pv 1
private def m2_hZ4 : PExpr := m2_YZ4 + pv 2
private theorem d2_m2_hi4_ok : polyLe
    (normExpr (4 * pv 0 * m2_YZ4 * (m2_YZ4 * m2_hZ4 + m2_YZ4 * pv 0) + (2 * pv 0 * m2_YZ4 * m2_hZ4 + 4 * pv 0 * pv 0 * m2_YZ4) * m2_hZ4))
    (normExpr (4 * pv 0 * m2_YZ4 * (5 * pv 0 * m2_hZ4) + (3 * pv 0 + pv 1) * (m2_hZ4 * m2_hZ4) * m2_hZ4)) = true := rfl

private theorem d2_m2_lin_id : polyLe
    (normExpr (((pv 0 + pv 1) * pv 2 * (3 * pv 3 + pv 2) + pv 0 * (3 * (pv 0 + pv 1) * pv 3 + pv 2 * pv 3) + pv 1 * (((pv 0 + pv 1) + pv 2) * (pv 2 + pv 0) + (pv 0 + pv 1) * pv 3)) + ((pv 0 + pv 1) * (5 * pv 2 * pv 3) + pv 0 * (2 * (pv 0 + pv 1) * pv 3 + pv 2 * (2 * (pv 0 + pv 1)) + ((pv 0 + pv 1) + pv 2) * pv 2))))
    (normExpr (((pv 0 + pv 1) * pv 2 * (2 * pv 2 + 2 * (4 * pv 3)) + pv 0 * ((pv 0 + pv 1) * (4 * pv 3) + 2 * pv 2 * (pv 0 + pv 1))) + ((pv 0 + pv 1) * ((pv 0 + pv 1) * pv 3 + (pv 0 + pv 1) * pv 2) + pv 0 * (pv 2 * pv 3 + (pv 0 + pv 1) * ((pv 0 + pv 1) + pv 2))))) = true := rfl

/-- Theorem 15 (Piece D2 Case II `w_2 >= hF` Complete Closure, with `P3_b` Guard Complement):
    Proves `P1_Ac_ed_ok` unconditionally for ALL `w_2 >= hF`. -/
theorem all_w2_pieceD2_caseII_w2_ge_hF
    (r s hF hZ W wG x w2 dw2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg dB def_t : Nat)
    (hhF : 1 <= hF) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s)
    (hw : hF + dw2 = w2) (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ)
    (h2YZ_ge : hZ <= 2 * YZ) (h4hZ : 4 * hZ <= Delta3)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) (ht : t <= hF + hZ)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdB_le : dB <= dtot) (hdef : def_t <= YZ * dtot + dg * dB)
    (hside2 : YZ * Delta3 + 2 * hF * YZ + dy * dtot + YZ * dB <= YZ * (a + x) + 3 * YZ * hZ + hF * hZ)
    (hcII : dy * dtot + YZ * dB <= (YZ + hF) * w2 + YZ * hZ)
    (hp3b_c : hZ * hZ <= 2 * hF * (dtot + w2)) :
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t := by
  refine p1_Ac_ed_exact_reduction hr hs hz hdz hef hD3 hdef_ef ha ?_
  have hdg_le_YZ : dg <= YZ := le_of_add_le_add_left_p (c := YZ) (by rw [hdg, ← Nat.two_mul]; exact h2YZ_ge)
  have hdefE : def_t <= hF * dtot + (dy * dtot + YZ * dB) := by
    refine Nat.le_trans hdef ?_
    have hA : dg * dB <= (hF + dy) * dB := by rw [hYZ_F]; exact mul_le_mul_right_p hdg_le_YZ dB
    rw [← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dtot | 3 => dg * dB | _ => (hF + dy) * dB
    have hL : (hF + dy) * dtot + dg * dB = (hF * dtot + dy * dtot) + dg * dB := pexpr_eq_of_norm e ((pv 0 + pv 1) * pv 2 + pv 3) ((pv 0 * pv 2 + pv 1 * pv 2) + pv 3) rfl
    have hR : hF * dtot + (dy * dtot + (hF + dy) * dB) = (hF * dtot + dy * dtot) + (hF + dy) * dB := pexpr_eq_of_norm e (pv 0 * pv 2 + (pv 1 * pv 2 + pv 4)) ((pv 0 * pv 2 + pv 1 * pv 2) + pv 4) rfl
    rw [hL, hR]; exact add_le_add_left_p _ hA
  have hred_to : (hF * (2 * hZ + 2 * x + t) + def_t <= x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3)) ->
      hF * (a + 2 * hZ + 2 * x + t) + def_t <= W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) := fun h => by
    have h1 := add_le_add_left_p (hF * a) h
    have hL : hF * (a + 2 * hZ + 2 * x + t) + def_t = hF * a + (hF * (2 * hZ + 2 * x + t) + def_t) := by
      let e : Nat -> Nat | 0 => hF | 1 => a | 2 => 2 * hZ | 3 => 2 * x | 4 => t | _ => def_t
      exact pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2 + pv 3 + pv 4) + pv 5) (pv 0 * pv 1 + (pv 0 * (pv 2 + pv 3 + pv 4) + pv 5)) rfl
    have hR : hF * a + (x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3)) <=
              W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) := by
      rw [← hw]; let e : Nat -> Nat | 0 => hF | 1 => a | 2 => x * R0 | 3 => dw2 | 4 => dtot | 5 => Delta3 | 6 => W * (hZ + wG) | 7 => W | _ => dz
      exact pexpr_le_of_norm e (pv 0 * pv 1 + (pv 2 + pv 3 * pv 1 + pv 0 * (2 * pv 0 + pv 4 + 2 * pv 5)))
        (pv 6 + pv 2 + pv 1 * (pv 0 + pv 3) + pv 0 * (2 * pv 0 + 3 * pv 7 + pv 4 + 2 * pv 8 + 2 * pv 5)) rfl
    rw [hL]; exact Nat.le_trans h1 hR
  apply hred_to
  -- Branch 1: `YZ <= dw2`: 6-line universal closure!
  cases Nat.le_total YZ dw2 with
  | inl hYZ_le =>
      have h2x_le : x <= hF + hZ := le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1)) (Nat.le_trans (le_add_right_p (2 * x) t) (by rw [Nat.left_distrib]; exact h2xt))
      have ha_YZ : YZ * Delta3 + 2 * hF * YZ + (dy * dtot + YZ * dB) <= YZ * a + YZ * (hF + hZ) + 3 * YZ * hZ + hF * hZ := by
        refine Nat.le_trans (by rw [← Nat.add_assoc]; exact hside2) ?_
        have h1 := mul_le_mul_left_p YZ h2x_le
        let e : Nat -> Nat | 0 => YZ | 1 => a | 2 => x | _ => 3 * YZ * hZ + hF * hZ
        have hL : YZ * (a + x) + 3 * YZ * hZ + hF * hZ = YZ * a + YZ * x + (3 * YZ * hZ + hF * hZ) := by
          rw [Nat.add_assoc (YZ * (a + x))]; exact pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2) + pv 3) (pv 0 * pv 1 + pv 0 * pv 2 + pv 3) rfl
        rw [hL, Nat.add_assoc (YZ * a + YZ * (hF + hZ))]; exact add_le_add_right_p (add_le_add_left_p (YZ * a) h1) _
      have h1 := add_le_add_p (mul_le_mul_left_p hF (add_le_add_left_p (2 * hZ) h2xt)) hdefE
      have h2 : hF * (2 * hZ + 2 * x + t) + def_t <= hF * (2 * hF + 4 * hZ) + hF * dtot + (dy * dtot + YZ * dB) := by
        let e : Nat -> Nat | 0 => hF | 1 => hZ | 2 => x | 3 => t | 4 => def_t | 5 => dtot | _ => dy * dtot + YZ * dB
        have hL : hF * (2 * hZ + 2 * x + t) + def_t = hF * (2 * hZ + (2 * x + t)) + def_t := by rw [Nat.add_assoc (2 * hZ) (2 * x) t]
        have hR : hF * (2 * hZ + (2 * hF + 2 * hZ)) + (hF * dtot + (dy * dtot + YZ * dB)) = hF * (2 * hF + 4 * hZ) + hF * dtot + (dy * dtot + YZ * dB) :=
          pexpr_eq_of_norm e (pv 0 * (2 * pv 1 + (2 * pv 0 + 2 * pv 1)) + (pv 0 * pv 5 + pv 6)) (pv 0 * (2 * pv 0 + 4 * pv 1) + pv 0 * pv 5 + pv 6) rfl
        rw [hL, ← hR]; exact h1
      refine Nat.le_trans h2 ?_
      apply le_of_add_le_add_right_p (c := YZ * Delta3 + 2 * hF * YZ)
      have hYZ_a : YZ * a <= dw2 * a := mul_le_mul_right_p hYZ_le a
      have h3 := add_le_add_p ha_YZ (add_le_add_p (mul_le_mul_left_p YZ h4hZ) (mul_le_mul_left_p (2 * hF) h4hZ))
      refine Nat.le_trans ?_ (add_le_add_right_p (add_le_add_right_p (add_le_add_left_p (x * R0) hYZ_a) _) _)
      apply le_of_add_le_add_right_p (c := YZ * (4 * hZ) + 2 * hF * (4 * hZ))
      have hA : ((hF * (2 * hF + 4 * hZ) + hF * dtot + (dy * dtot + YZ * dB)) + (YZ * Delta3 + 2 * hF * YZ)) + (YZ * (4 * hZ) + 2 * hF * (4 * hZ)) =
                ((YZ * Delta3 + 2 * hF * YZ + (dy * dtot + YZ * dB)) + (YZ * (4 * hZ) + 2 * hF * (4 * hZ))) + (hF * (2 * hF + 4 * hZ) + hF * dtot) := by
        let e : Nat -> Nat | 0 => hF * (2 * hF + 4 * hZ) + hF * dtot | 1 => dy * dtot + YZ * dB | 2 => YZ * Delta3 + 2 * hF * YZ | _ => YZ * (4 * hZ) + 2 * hF * (4 * hZ)
        exact pexpr_eq_of_norm e (((pv 0 + pv 1) + pv 2) + pv 3) (((pv 2 + pv 1) + pv 3) + pv 0) rfl
      rw [hA]; refine Nat.le_trans (add_le_add_right_p h3 _) ?_
      let e : Nat -> Nat | 0 => YZ | 1 => a | 2 => hF | 3 => hZ | 4 => Delta3 | 5 => dtot | _ => x * R0
      exact pexpr_le_of_norm e (((pv 0 * pv 1 + pv 0 * (pv 2 + pv 3) + 3 * pv 0 * pv 3 + pv 2 * pv 3) + (pv 0 * pv 4 + 2 * pv 2 * pv 4)) + (pv 2 * (2 * pv 2 + 4 * pv 3) + pv 2 * pv 5))
        (((pv 6 + pv 0 * pv 1 + pv 2 * (2 * pv 2 + pv 5 + 2 * pv 4)) + (pv 0 * pv 4 + 2 * pv 2 * pv 0)) + (pv 0 * (4 * pv 3) + 2 * pv 2 * (4 * pv 3))) rfl
  -- Branch 2: `dw2 <= YZ`: split on `R0 <= 2*hF + dw2` (Miracle 1) vs `2*hF + dw2 <= R0` (Miracle 2)!
  | inr hdw2_le =>
      cases Nat.le_total R0 (2 * hF + dw2) with
      | inl hR0_le =>
          have hB := (monster_and_R0_a_2x_identities r s hF hZ W x w2 R0 dtot z z2 dz c_ef ef Np def_ef a Delta3 hr hs hz hdz hef hD3 hdef_ef ha).2
          have h1B : 2 * Delta3 + 3 * dtot <= R0 + a + 2 * x + 3 * hZ := by rw [hB]; let e : Nat -> Nat | 0 => 2 * Delta3 + 3 * dtot | 1 => 2 * dz | _ => def_ef; exact pexpr_le_of_norm e (pv 0) (pv 0 + pv 1 + pv 2) rfl
          exact pieceD2_miracle1_core (r := r) (z := z) (z2 := z2) (dz := dz) (c_ef := c_ef) (ef := ef) (Np := Np) (def_ef := def_ef)
            hs hs2Z hw hYZ_F hdg h4hZ h2xt ht hdB_le hdef hdefE hcII h1B hdw2_le hR0_le
      | inr hR0_ge =>
          have hYZ1 : 1 <= YZ := Nat.le_trans hhF (by rw [← hYZ_F]; exact le_add_right_p hF dy)
          apply le_of_mul_le_mul_left_p hYZ1
          have h1 : YZ * (hF * (2 * hZ + 2 * x + t) + def_t) <= YZ * hF * (2 * hZ + hF + hZ) + YZ * (2 * hF * x) + YZ * hF * dtot + YZ * (dy * dtot + YZ * dB) := by
            have hA := add_le_add_p (mul_le_mul_left_p (YZ * hF) (add_le_add_left_p (2 * hZ + 2 * x) ht)) (mul_le_mul_left_p YZ hdefE)
            let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => hZ | 3 => x | 4 => t | 5 => def_t | 6 => dtot | _ => dy * dtot + YZ * dB
            have hL : YZ * (hF * (2 * hZ + 2 * x + t) + def_t) = YZ * hF * (2 * hZ + 2 * x + t) + YZ * def_t :=
              pexpr_eq_of_norm e (pv 0 * (pv 1 * (2 * pv 2 + 2 * pv 3 + pv 4) + pv 5)) (pv 0 * pv 1 * (2 * pv 2 + 2 * pv 3 + pv 4) + pv 0 * pv 5) rfl
            have hR : YZ * hF * (2 * hZ + 2 * x + (hF + hZ)) + YZ * (hF * dtot + (dy * dtot + YZ * dB)) =
                      YZ * hF * (2 * hZ + hF + hZ) + YZ * (2 * hF * x) + YZ * hF * dtot + YZ * (dy * dtot + YZ * dB) :=
              pexpr_eq_of_norm e (pv 0 * pv 1 * (2 * pv 2 + 2 * pv 3 + (pv 1 + pv 2)) + pv 0 * (pv 1 * pv 6 + pv 7))
                (pv 0 * pv 1 * (2 * pv 2 + pv 1 + pv 2) + pv 0 * (2 * pv 1 * pv 3) + pv 0 * pv 1 * pv 6 + pv 0 * pv 7) rfl
            rw [hL, ← hR]; exact hA
          have hxR0 : YZ * (2 * hF * x) + dw2 * (YZ * x) <= YZ * (x * R0) := by
            have hA := mul_le_mul_left_p YZ (mul_le_mul_right_p hR0_ge x)
            let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => dw2 | 3 => x | _ => R0
            have hL : YZ * (2 * hF * x) + dw2 * (YZ * x) = YZ * ((2 * hF + dw2) * x) := pexpr_eq_of_norm e (pv 0 * (2 * pv 1 * pv 3) + pv 2 * (pv 0 * pv 3)) (pv 0 * ((2 * pv 1 + pv 2) * pv 3)) rfl
            have hR : YZ * (R0 * x) = YZ * (x * R0) := by rw [Nat.mul_comm R0 x]
            rw [hL, ← hR]; exact hA
          cases exists_add_of_le_p hdw2_le with
          | intro q hq =>
            cases exists_add_of_le_p h4hZ with
            | intro dd hdd =>
              have hpoly : YZ * hF * (3 * hZ + hF) + dw2 * (3 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2 + YZ * hZ) <=
                           YZ * hF * (2 * hF + 2 * Delta3) + dw2 * (YZ * Delta3 + 2 * hF * YZ) := by
                have hbase_m2 : YZ * hF * (3 * hZ + hF) + dw2 * (3 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2 + YZ * hZ) <=
                                YZ * hF * (2 * hF + 2 * (4 * hZ)) + dw2 * (YZ * (4 * hZ) + 2 * hF * YZ) := by
                  -- Exact identity: `RHS - LHS = YZ*(5*hF*hZ - YZ*hZ - YZ*hF) + dw2*(YZ*hZ + 2*hF*YZ + (YZ+hF)*hF + YZ*hZ - hF*hZ - YZ*(YZ+hF) - YZ*hZ) + dw2^2*(YZ+hF)`
                  -- And `slope >= YZ*hZ` unconditionally (`d2_m2_sl_exact`)!
                  have hsl : hF * hZ + YZ * (YZ + hF) + YZ * hZ <= 2 * YZ * hZ + hF * (2 * YZ) + (YZ + hF) * hF := by
                    rw [← hdg, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_le_of_norm e _ _ d2_m2_sl_exact
                  have hlin : YZ * (YZ * hZ + YZ * hF) <= YZ * (5 * hF * hZ) + dw2 * (YZ * hZ) ->
                              YZ * hF * (3 * hZ + hF) + dw2 * (3 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2 + YZ * hZ) <=
                              YZ * hF * (2 * hF + 2 * (4 * hZ)) + dw2 * (YZ * (4 * hZ) + 2 * hF * YZ) := fun h0 => by
                    have hcomb0 : YZ * (YZ * hZ + YZ * hF) + dw2 * (hF * hZ + YZ * (YZ + hF)) <=
                                  YZ * (5 * hF * hZ) + dw2 * (2 * YZ * hZ + hF * (2 * YZ) + (YZ + hF) * hF) := by
                      have hadd := add_le_add_p h0 (mul_le_mul_left_p dw2 hsl)
                      apply le_of_add_le_add_right_p (c := dw2 * (YZ * hZ))
                      let e : Nat -> Nat | 0 => YZ * (YZ * hZ + YZ * hF) | 1 => dw2 | 2 => hF * hZ + YZ * (YZ + hF) | 3 => YZ * hZ | 4 => YZ * (5 * hF * hZ) | _ => 2 * YZ * hZ + hF * (2 * YZ) + (YZ + hF) * hF
                      have hL : (YZ * (YZ * hZ + YZ * hF) + dw2 * (hF * hZ + YZ * (YZ + hF))) + dw2 * (YZ * hZ) =
                                YZ * (YZ * hZ + YZ * hF) + dw2 * (hF * hZ + YZ * (YZ + hF) + YZ * hZ) :=
                        pexpr_eq_of_norm e ((pv 0 + pv 1 * pv 2) + pv 1 * pv 3) (pv 0 + pv 1 * (pv 2 + pv 3)) rfl
                      have hR : (YZ * (5 * hF * hZ) + dw2 * (YZ * hZ)) + dw2 * (2 * YZ * hZ + hF * (2 * YZ) + (YZ + hF) * hF) =
                                (YZ * (5 * hF * hZ) + dw2 * (2 * YZ * hZ + hF * (2 * YZ) + (YZ + hF) * hF)) + dw2 * (YZ * hZ) :=
                        pexpr_eq_of_norm e ((pv 4 + pv 1 * pv 3) + pv 1 * pv 5) ((pv 4 + pv 1 * pv 5) + pv 1 * pv 3) rfl
                      rw [hL, ← hR]; exact hadd
                    have hid : (YZ * hF * (3 * hZ + hF) + dw2 * (3 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2 + YZ * hZ)) +
                               (YZ * (5 * hF * hZ) + dw2 * (2 * YZ * hZ + hF * (2 * YZ) + (YZ + hF) * hF)) <=
                               (YZ * hF * (2 * hF + 2 * (4 * hZ)) + dw2 * (YZ * (4 * hZ) + 2 * hF * YZ)) +
                               (YZ * (YZ * hZ + YZ * hF) + dw2 * (hF * hZ + YZ * (YZ + hF))) := by
                      rw [← hq, ← hw]; let e : Nat -> Nat | 0 => dw2 | 1 => q | 2 => hF | _ => hZ
                      exact pexpr_le_of_norm e _ _ d2_m2_lin_id
                    exact le_of_add_le_add_right_p (Nat.le_trans hid (add_le_add_left_p _ hcomb0))
                  apply hlin
                  cases Nat.le_total YZ (4 * hF) with
                  | inl hYZ4 =>
                      have h1 : YZ * hZ + YZ * hF <= 5 * hF * hZ := by
                        have hA := add_le_add_p (mul_le_mul_right_p hYZ4 hZ) (mul_le_mul_right_p (show YZ <= hZ by rw [← hdg]; exact le_add_right_p YZ dg) hF)
                        let e : Nat -> Nat | 0 => hF | _ => hZ
                        have hR : 4 * hF * hZ + hZ * hF = 5 * hF * hZ := pexpr_eq_of_norm e (4 * pv 0 * pv 1 + pv 1 * pv 0) (5 * pv 0 * pv 1) rfl
                        rw [← hR]; exact hA
                      exact Nat.le_trans (mul_le_mul_left_p YZ h1) (le_add_right_p _ _)
                  | inr h4YZ =>
                      have hPex : dy * (hZ * hZ) <= 4 * hF * YZ * w2 + 2 * hF * YZ * hZ :=
                        Nat.le_trans (le_add_right_p _ (2 * hF * YZ * dB)) (pieceD_p3b_compl_D2 hYZ_F hp3b_c hcII)
                      have h4dw : dy * (hZ * hZ) <= 4 * hF * YZ * dw2 + (2 * hF * YZ * hZ + 4 * hF * hF * YZ) := by
                        rw [← hw] at hPex; let e : Nat -> Nat | 0 => hF | 1 => YZ | 2 => dw2 | _ => hZ
                        have hR : 4 * hF * YZ * (hF + dw2) + 2 * hF * YZ * hZ = 4 * hF * YZ * dw2 + (2 * hF * YZ * hZ + 4 * hF * hF * YZ) :=
                          pexpr_eq_of_norm e (4 * pv 0 * pv 1 * (pv 0 + pv 2) + 2 * pv 0 * pv 1 * pv 3) (4 * pv 0 * pv 1 * pv 2 + (2 * pv 0 * pv 1 * pv 3 + 4 * pv 0 * pv 0 * pv 1)) rfl
                        rw [← hR]; exact hPex
                      cases exists_add_of_le_p h4YZ with
                      | intro r2 hr2 =>
                          have hdy_eq : dy = 3 * hF + r2 := by
                            apply add_left_cancel_p (c := hF); rw [hYZ_F, ← hr2]
                            let e : Nat -> Nat | 0 => hF | _ => r2; exact pexpr_eq_of_norm e (4 * pv 0 + pv 1) (pv 0 + (3 * pv 0 + pv 1)) rfl
                          have hcore4 : 4 * hF * YZ * (YZ * hZ + YZ * hF) + (2 * hF * YZ * hZ + 4 * hF * hF * YZ) * hZ <=
                                        4 * hF * YZ * (5 * hF * hZ) + dy * (hZ * hZ) * hZ := by
                            rw [← hdg, ← hr2, hdy_eq]; let e : Nat -> Nat | 0 => hF | 1 => r2 | _ => dg
                            exact pexpr_le_of_norm e _ _ d2_m2_hi4_ok
                          have h4hF_pos : 1 <= 4 * hF := Nat.le_trans hhF (by let e : Nat -> Nat | _ => hF; exact pexpr_le_of_norm e (pv 0) (4 * pv 0) rfl)
                          apply le_of_mul_le_mul_left_p h4hF_pos
                          have h1 := Nat.le_trans hcore4 (add_le_add_left_p _ (mul_le_mul_right_p h4dw hZ))
                          have h2 := le_of_add_le_add_right_p (c := (2 * hF * YZ * hZ + 4 * hF * hF * YZ) * hZ) (by
                            let e : Nat -> Nat | 0 => 4 * hF * YZ * (5 * hF * hZ) | 1 => 4 * hF * YZ * dw2 * hZ | _ => (2 * hF * YZ * hZ + 4 * hF * hF * YZ) * hZ
                            have hR : 4 * hF * YZ * (5 * hF * hZ) + (4 * hF * YZ * dw2 + (2 * hF * YZ * hZ + 4 * hF * hF * YZ)) * hZ =
                                      (4 * hF * YZ * (5 * hF * hZ) + 4 * hF * YZ * dw2 * hZ) + (2 * hF * YZ * hZ + 4 * hF * hF * YZ) * hZ := by
                              rw [right_distrib_p, Nat.add_assoc]
                            rw [hR] at h1; exact h1)
                          let e : Nat -> Nat | 0 => hF | 1 => YZ | 2 => hZ | _ => dw2
                          have hL : 4 * hF * (YZ * (YZ * hZ + YZ * hF)) = 4 * hF * YZ * (YZ * hZ + YZ * hF) := by rw [← mul_assoc_p]
                          have hR : 4 * hF * (YZ * (5 * hF * hZ) + dw2 * (YZ * hZ)) = 4 * hF * YZ * (5 * hF * hZ) + 4 * hF * YZ * dw2 * hZ :=
                            pexpr_eq_of_norm e (4 * pv 0 * (pv 1 * (5 * pv 0 * pv 2) + pv 3 * (pv 1 * pv 2))) (4 * pv 0 * pv 1 * (5 * pv 0 * pv 2) + 4 * pv 0 * pv 1 * pv 3 * pv 2) rfl
                          rw [hL, hR]; exact h2
                rw [← hdd]; refine Nat.le_trans hbase_m2 ?_
                let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => hZ | 3 => dw2 | _ => dd
                exact pexpr_le_of_norm e (pv 0 * pv 1 * (2 * pv 1 + 2 * (4 * pv 2)) + pv 3 * (pv 0 * (4 * pv 2) + 2 * pv 1 * pv 0))
                  (pv 0 * pv 1 * (2 * pv 1 + 2 * (4 * pv 2 + pv 4)) + pv 3 * (pv 0 * (4 * pv 2 + pv 4) + 2 * pv 1 * pv 0)) rfl
              have hS2 := mul_le_mul_left_p dw2 hside2
              have hE_q := mul_le_mul_left_p q hcII
              have htot : YZ * (hF * (2 * hZ + 2 * x + t) + def_t) + dw2 * (YZ * Delta3 + 2 * hF * YZ + dy * dtot + YZ * dB) + dw2 * (YZ * x) <=
                          YZ * (x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3)) + dw2 * (YZ * Delta3 + 2 * hF * YZ + dy * dtot + YZ * dB) + dw2 * (YZ * x) := by
                have hL : (YZ * hF * (2 * hZ + hF + hZ) + YZ * (2 * hF * x) + YZ * hF * dtot + YZ * (dy * dtot + YZ * dB)) +
                          dw2 * (YZ * Delta3 + 2 * hF * YZ + dy * dtot + YZ * dB) + dw2 * (YZ * x) =
                          (YZ * hF * (3 * hZ + hF) + q * (dy * dtot + YZ * dB)) + dw2 * (YZ * Delta3 + 2 * hF * YZ + dy * dtot + YZ * dB) +
                          (YZ * (2 * hF * x) + dw2 * (YZ * x)) + (YZ * hF * dtot + dw2 * (dy * dtot + YZ * dB)) := by
                  rw [← hq]; let e : Nat -> Nat | 0 => dw2 | 1 => q | 2 => hF | 3 => hZ | 4 => 2 * hF * x | 5 => dtot | 6 => dy * dtot | 7 => (dw2 + q) * dB | 8 => Delta3 | _ => x
                  exact pexpr_eq_of_norm e (((pv 0 + pv 1) * pv 2 * (2 * pv 3 + pv 2 + pv 3) + (pv 0 + pv 1) * pv 4 + (pv 0 + pv 1) * pv 2 * pv 5 + (pv 0 + pv 1) * (pv 6 + pv 7)) + pv 0 * ((pv 0 + pv 1) * pv 8 + 2 * pv 2 * (pv 0 + pv 1) + pv 6 + pv 7) + pv 0 * ((pv 0 + pv 1) * pv 9))
                    (((pv 0 + pv 1) * pv 2 * (3 * pv 3 + pv 2) + pv 1 * (pv 6 + pv 7)) + pv 0 * ((pv 0 + pv 1) * pv 8 + 2 * pv 2 * (pv 0 + pv 1) + pv 6 + pv 7) + ((pv 0 + pv 1) * pv 4 + pv 0 * ((pv 0 + pv 1) * pv 9)) + ((pv 0 + pv 1) * pv 2 * pv 5 + pv 0 * (pv 6 + pv 7))) rfl
                exact Nat.le_trans (add_le_add_right_p (add_le_add_right_p h1 _) _) (by
                  rw [hL]
                  have hmid1 := add_le_add_p (add_le_add_left_p (YZ * hF * (3 * hZ + hF)) hE_q) hS2
                  have hmid2 := add_le_add_right_p (add_le_add_p hmid1 hxR0) (YZ * hF * dtot + dw2 * (dy * dtot + YZ * dB))
                  refine Nat.le_trans hmid2 ?_
                  have hmid3 := add_le_add_right_p hpoly (dw2 * (YZ * (a + x)) + YZ * (x * R0) + (YZ * hF * dtot + dw2 * (dy * dtot + YZ * dB)))
                  have hA : (YZ * hF * (3 * hZ + hF) + q * ((YZ + hF) * w2 + YZ * hZ) + dw2 * (YZ * (a + x) + 3 * YZ * hZ + hF * hZ)) + YZ * (x * R0) + (YZ * hF * dtot + dw2 * (dy * dtot + YZ * dB)) =
                            (YZ * hF * (3 * hZ + hF) + dw2 * (3 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2 + YZ * hZ)) + (dw2 * (YZ * (a + x)) + YZ * (x * R0) + (YZ * hF * dtot + dw2 * (dy * dtot + YZ * dB))) := by
                    let e : Nat -> Nat | 0 => YZ * hF * (3 * hZ + hF) | 1 => q * ((YZ + hF) * w2 + YZ * hZ) | 2 => dw2 | 3 => YZ * (a + x) | 4 => 3 * YZ * hZ | 5 => hF * hZ | 6 => YZ * (x * R0) | _ => YZ * hF * dtot + dw2 * (dy * dtot + YZ * dB)
                    exact pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2 * (pv 3 + pv 4 + pv 5)) + pv 6 + pv 7) ((pv 0 + pv 2 * (pv 4 + pv 5) + pv 1) + (pv 2 * pv 3 + pv 6 + pv 7)) rfl
                  have hB2 : (YZ * hF * (2 * hF + 2 * Delta3) + dw2 * (YZ * Delta3 + 2 * hF * YZ)) + (dw2 * (YZ * (a + x)) + YZ * (x * R0) + (YZ * hF * dtot + dw2 * (dy * dtot + YZ * dB))) =
                             YZ * (x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3)) + dw2 * (YZ * Delta3 + 2 * hF * YZ + dy * dtot + YZ * dB) + dw2 * (YZ * x) := by
                    let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => Delta3 | 3 => dw2 | 4 => a | 5 => x | 6 => R0 | 7 => dtot | 8 => dy * dtot | _ => YZ * dB
                    exact pexpr_eq_of_norm e ((pv 0 * pv 1 * (2 * pv 1 + 2 * pv 2) + pv 3 * (pv 0 * pv 2 + 2 * pv 1 * pv 0)) + (pv 3 * (pv 0 * (pv 4 + pv 5)) + pv 0 * (pv 5 * pv 6) + (pv 0 * pv 1 * pv 7 + pv 3 * (pv 8 + pv 9))))
                      (pv 0 * (pv 5 * pv 6 + pv 3 * pv 4 + pv 1 * (2 * pv 1 + pv 7 + 2 * pv 2)) + pv 3 * (pv 0 * pv 2 + 2 * pv 1 * pv 0 + pv 8 + pv 9) + pv 3 * (pv 0 * pv 5)) rfl
                  rw [hA, ← hB2]; exact hmid3)
              exact le_of_add_le_add_right_p (le_of_add_le_add_right_p htot)

/-- Theorem 16 (Complete Unified Piece D2 Case II Closure, ALL `w_2 >= 0`). -/
theorem all_w2_pieceD2_caseII_complete
    (r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg dB def_t : Nat)
    (hhF : 1 <= hF) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s)
    (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ) (h2YZ_ge : hZ <= 2 * YZ) (h4hZ : 4 * hZ <= Delta3)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) (ht : t <= hF + hZ)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdB_le : dB <= dtot) (hdef : def_t <= YZ * dtot + dg * dB)
    (hside2 : YZ * Delta3 + 2 * hF * YZ + dy * dtot + YZ * dB <= YZ * (a + x) + 3 * YZ * hZ + hF * hZ)
    (hcII : dy * dtot + YZ * dB <= (YZ + hF) * w2 + YZ * hZ)
    (hp3b_c : hZ * hZ <= 2 * hF * (dtot + w2)) :
    P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t ∨
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t := by
  cases Nat.le_total hF w2 with
  | inl hge =>
      cases exists_add_of_le_p hge with
      | intro dw2 hdw2 =>
          exact Or.inr (all_w2_pieceD2_caseII_w2_ge_hF r s hF hZ W wG x w2 dw2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg dB def_t
            hhF hr hs hs2Z hdw2 hYZ_F hdg h2YZ_ge h4hZ h2xt ht hz hdz hef hD3 hdef_ef ha hdB_le hdef hside2 hcII hp3b_c)
  | inr hle =>
      cases exists_add_of_le_p hle with
      | intro dw hdw =>
          cases dw with
          | zero =>
              rw [Nat.add_zero] at hdw
              exact Or.inr (all_w2_pieceD2_caseII_w2_ge_hF r s hF hZ W wG x w2 0 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg dB def_t
                hhF hr hs hs2Z (by rw [Nat.add_zero, hdw]) hYZ_F hdg h2YZ_ge h4hZ h2xt ht hz hdz hef hD3 hdef_ef ha hdB_le hdef hside2 hcII hp3b_c)
          | succ dw' =>
              exact all_w2_pieceD2_caseII_w2_le_hF r s hF hZ W wG x w2 (dw' + 1) R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg dB def_t
                hhF hr hs hs2Z hdw (succ_le_succ_p (zero_le_p dw')) hYZ_F hdg h2YZ_ge h4hZ h2xt ht hz hdz hef hD3 hdef_ef ha hdef hcII hp3b_c

end TrevIuEffectiveQuarterTower
