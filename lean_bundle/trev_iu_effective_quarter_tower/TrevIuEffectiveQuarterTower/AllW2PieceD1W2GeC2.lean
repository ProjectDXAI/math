-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Piece D1 `w_2 >= hF`, `R0 >= 2*hF + w`, Miracle 2 Core + Case 2):
-- Shared Miracle 2 lifting engines (`w >= YZ` and `dw2 <= YZ`) + complete Case 2 (`2*YZ <= hZ`) closure.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceD1M2Core

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

-- All 5 top-level polynomials are degree 2-3, <= 19 terms, instant rfl!
private def c2_YZ : PExpr := pv 0 + pv 1
private def c2_dg : PExpr := c2_YZ + pv 2
private def c2_hZ : PExpr := c2_YZ + c2_dg
private def c2_D3YZ : PExpr := c2_hZ * c2_hZ + 2 * c2_hZ * c2_YZ

private theorem d1_c2_w_eq_hZ : polyLe
    (normExpr (c2_YZ * pv 0 * (3 * c2_hZ + pv 0) + c2_hZ * (2 * c2_YZ * c2_hZ + pv 0 * c2_hZ)))
    (normExpr (c2_YZ * pv 0 * (2 * pv 0) + (2 * pv 0 + c2_dg) * c2_D3YZ + c2_hZ * (2 * pv 0 * c2_YZ) + 3 * c2_YZ * c2_YZ * c2_YZ)) = true := rfl

private theorem d1_c2_dw2_ge_YZ : polyLe
    (normExpr (c2_YZ * pv 0 * (3 * c2_hZ + pv 0) + (c2_YZ + pv 3) * (2 * c2_YZ * c2_hZ + pv 0 * c2_hZ) + 4 * pv 0 * c2_YZ * (pv 0 + (c2_YZ + pv 3))))
    (normExpr (c2_YZ * pv 0 * (2 * pv 0) + (2 * pv 0 + pv 3) * c2_D3YZ + (c2_YZ + pv 3) * (2 * pv 0 * c2_YZ) + 3 * c2_YZ * c2_YZ * c2_YZ + pv 1 * (c2_hZ * c2_hZ))) = true := rfl

private def c2i_YZ : PExpr := 2 * pv 0 + pv 1 + pv 2
private def c2i_dy : PExpr := pv 0 + pv 1 + pv 2
private def c2i_hZ : PExpr := c2i_YZ + (c2i_YZ + pv 3)
private theorem d1_c2_q_ge_2hF_contra : polyLe
    (normExpr (4 * pv 0 * c2i_YZ * (pv 0 + pv 1) + pv 2 * pv 2 * pv 2))
    (normExpr (c2i_dy * (c2i_hZ * c2i_hZ))) = true := rfl

private def c2a_hF : PExpr := pv 0 + pv 1
private def c2a_YZ : PExpr := c2a_hF + pv 0
private def c2a_dg : PExpr := c2a_YZ + pv 2
private def c2a_hZ : PExpr := c2a_YZ + c2a_dg
private def c2a_D3YZ : PExpr := c2a_hZ * c2a_hZ + 2 * c2a_hZ * c2a_YZ
private theorem d1_c2_a_base : polyLe
    (normExpr (c2a_YZ * c2a_hF * (3 * c2a_hZ + c2a_hF) + c2a_YZ * ((c2a_YZ + c2a_hF) * c2a_hF) + 4 * c2a_hF * c2a_YZ * c2a_hF))
    (normExpr (c2a_YZ * c2a_hF * (2 * c2a_hF) + pv 1 * c2a_D3YZ + 3 * c2a_YZ * c2a_YZ * c2a_YZ + pv 0 * (c2a_hZ * c2a_hZ))) = true := rfl
private theorem d1_c2_a_slope : polyLe
    (normExpr ((2 * c2a_YZ * c2a_hZ + c2a_hF * c2a_hZ) + c2a_YZ * (c2a_YZ + c2a_hF) + 4 * c2a_hF * c2a_YZ))
    (normExpr (c2a_D3YZ + 2 * c2a_hF * c2a_YZ + (c2a_YZ + c2a_hF) * c2a_hF)) = true := rfl

private def c2b_2hF : PExpr := pv 0 + pv 1
private def c2b_2YZ : PExpr := 2 * c2b_2hF + 2 * pv 2
private def c2b_2dy : PExpr := c2b_2hF + 2 * pv 2
private def c2b_2hZ : PExpr := c2b_2YZ + (c2b_2YZ + 2 * pv 3)
private def c2b_2dw2 : PExpr := 2 * pv 2 + 2 * pv 1
private def c2b_4D3YZ : PExpr := c2b_2hZ * c2b_2hZ + 2 * c2b_2hZ * c2b_2YZ
private theorem d1_c2_b_exact : polyLe
    (normExpr (c2b_2YZ * c2b_2hF * (3 * c2b_2hZ + c2b_2hF) + c2b_2dw2 * (2 * c2b_2YZ * c2b_2hZ + c2b_2hF * c2b_2hZ) + (2 * pv 0) * ((c2b_2YZ + c2b_2hF) * (c2b_2hF + c2b_2dw2)) + 4 * c2b_2hF * c2b_2YZ * (c2b_2hF + c2b_2dw2)))
    (normExpr (c2b_2YZ * c2b_2hF * (2 * c2b_2hF) + (2 * pv 1) * c2b_4D3YZ + c2b_2dw2 * (2 * c2b_2hF * c2b_2YZ) + 3 * c2b_2YZ * c2b_2YZ * c2b_2YZ + c2b_2dy * (c2b_2hZ * c2b_2hZ))) = true := rfl

/-- Piece D1 `w_2 >= hF`, `R0 >= 2*hF + w`, Case 2 (`2*YZ <= hZ`) Complete Closure (for BOTH `w = hZ <= dw2` and `w = dw2 <= hZ`). -/
theorem Internal.pieceD1_m2_case2_core
    {hF hZ x w2 dw2 R0 t dtot a Delta3 YZ dy dg AY dB def_t : Nat}
    (hhF : 1 <= hF) (hw : hF + dw2 = w2) (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ) (ht : t <= hF + hZ)
    (hdef : def_t <= YZ * dtot + dg * dB)
    (hc2 : 2 * YZ <= hZ ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ)
    (hside2 : YZ * Delta3 + 2 * hF * YZ + dy * dtot <= YZ * (a + x) + 2 * YZ * hZ + hF * hZ)
    (hcII : dy * dtot <= (YZ + hF) * w2) (hp3b_c : hZ * hZ <= 2 * hF * (dtot + w2))
    (hR0_min : (hZ <= dw2 ∧ 2 * hF + hZ <= R0) ∨ (dw2 <= hZ ∧ 2 * hF + dw2 <= R0)) :
    hF * (2 * hZ + 2 * x + t) + def_t <= x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3) := by
  have hhZ : 1 <= hZ := Nat.le_trans hhF (by rw [← hdg, ← hYZ_F, Nat.add_assoc]; exact le_add_right_p hF (dy + dg))
  have hdg_dB : dg * dB + 3 * YZ * YZ <= Delta3 * YZ := (case2_dg_dB_master hhZ hdg hc2.2.1 hc2.2.2).1
  have hP3b : dy * (hZ * hZ) <= 4 * hF * YZ * w2 := pieceD_p3b_compl_D1 hYZ_F hp3b_c hcII
  have hYZ_dg : YZ <= dg := le_of_add_le_add_left_p (c := YZ) (by rw [hdg, ← Nat.two_mul]; exact hc2.1)
  cases exists_add_of_le_p hYZ_dg with
  | intro r2 hr2 =>
      -- Helper: given `coeff_D3 + YZ = 2*hF + w` and `base <= coeff_D3 * (hZ^2 + 2*hZ*YZ) + rhs0 + 3*YZ^3`, concludes `base + YZ*(dg*dB) <= YZ*hF*(2*hF+2*D3) + w*(YZ*D3+2*hF*YZ)`.
      have hD3_elim : ∀ (w cD base : Nat), cD + YZ = 2 * hF + w ->
          base <= YZ * hF * (2 * hF) + cD * (hZ * hZ + 2 * hZ * YZ) + w * (2 * hF * YZ) + 3 * YZ * YZ * YZ ->
          base + YZ * (dg * dB) <= YZ * hF * (2 * hF + 2 * Delta3) + w * (YZ * Delta3 + 2 * hF * YZ) := fun w cD base hcD hbase => by
        apply le_of_add_le_add_right_p (c := 3 * YZ * YZ * YZ)
        have h1 := add_le_add_p hbase (mul_le_mul_left_p YZ hdg_dB)
        have h2 := mul_le_mul_left_p cD hc2.2.1
        have hL : base + YZ * (dg * dB) + 3 * YZ * YZ * YZ = base + YZ * (dg * dB + 3 * YZ * YZ) := by
          let e : Nat -> Nat | 0 => base | 1 => YZ | 2 => dg * dB | _ => YZ * YZ
          exact pexpr_eq_of_norm e (pv 0 + pv 1 * pv 2 + 3 * pv 1 * pv 1 * pv 1) (pv 0 + pv 1 * (pv 2 + 3 * pv 1 * pv 1)) rfl
        rw [hL]; refine Nat.le_trans h1 ?_
        have hM : (YZ * hF * (2 * hF) + cD * (hZ * hZ + 2 * hZ * YZ) + w * (2 * hF * YZ) + 3 * YZ * YZ * YZ) + YZ * (Delta3 * YZ) <=
                  (YZ * hF * (2 * hF) + cD * (Delta3 * YZ) + w * (2 * hF * YZ) + 3 * YZ * YZ * YZ) + YZ * (Delta3 * YZ) := by
          have hA := add_le_add_right_p (add_le_add_left_p (YZ * hF * (2 * hF)) h2) (w * (2 * hF * YZ) + 3 * YZ * YZ * YZ + YZ * (Delta3 * YZ))
          let e : Nat -> Nat | 0 => YZ * hF * (2 * hF) | 1 => cD * (hZ * hZ + 2 * hZ * YZ) | 2 => w * (2 * hF * YZ) | 3 => 3 * YZ * YZ * YZ | 4 => YZ * (Delta3 * YZ) | _ => cD * (Delta3 * YZ)
          have hL3 : (YZ * hF * (2 * hF) + cD * (hZ * hZ + 2 * hZ * YZ) + w * (2 * hF * YZ) + 3 * YZ * YZ * YZ) + YZ * (Delta3 * YZ) = (YZ * hF * (2 * hF) + cD * (hZ * hZ + 2 * hZ * YZ)) + (w * (2 * hF * YZ) + 3 * YZ * YZ * YZ + YZ * (Delta3 * YZ)) :=
            pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2 + pv 3) + pv 4) ((pv 0 + pv 1) + (pv 2 + pv 3 + pv 4)) rfl
          have hR3 : (YZ * hF * (2 * hF) + cD * (Delta3 * YZ) + w * (2 * hF * YZ) + 3 * YZ * YZ * YZ) + YZ * (Delta3 * YZ) = (YZ * hF * (2 * hF) + cD * (Delta3 * YZ)) + (w * (2 * hF * YZ) + 3 * YZ * YZ * YZ + YZ * (Delta3 * YZ)) :=
            pexpr_eq_of_norm e ((pv 0 + pv 5 + pv 2 + pv 3) + pv 4) ((pv 0 + pv 5) + (pv 2 + pv 3 + pv 4)) rfl
          rw [hL3, hR3]; exact hA
        refine Nat.le_trans hM ?_
        have hR : (YZ * hF * (2 * hF) + cD * (Delta3 * YZ) + w * (2 * hF * YZ) + 3 * YZ * YZ * YZ) + YZ * (Delta3 * YZ) =
                  YZ * hF * (2 * hF + 2 * Delta3) + w * (YZ * Delta3 + 2 * hF * YZ) + 3 * YZ * YZ * YZ := by
          have hc : cD * (Delta3 * YZ) + YZ * (Delta3 * YZ) = (2 * hF + w) * (Delta3 * YZ) := by rw [← right_distrib_p, hcD]
          have hA : (YZ * hF * (2 * hF) + cD * (Delta3 * YZ) + w * (2 * hF * YZ) + 3 * YZ * YZ * YZ) + YZ * (Delta3 * YZ) =
                    (cD * (Delta3 * YZ) + YZ * (Delta3 * YZ)) + (YZ * hF * (2 * hF) + w * (2 * hF * YZ) + 3 * YZ * YZ * YZ) := by
            let e : Nat -> Nat | 0 => YZ * hF * (2 * hF) | 1 => cD * (Delta3 * YZ) | 2 => w * (2 * hF * YZ) | 3 => 3 * YZ * YZ * YZ | _ => YZ * (Delta3 * YZ)
            exact pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2 + pv 3) + pv 4) ((pv 1 + pv 4) + (pv 0 + pv 2 + pv 3)) rfl
          rw [hA, hc]; let e : Nat -> Nat | 0 => hF | 1 => w | 2 => Delta3 | 3 => YZ | _ => 3 * YZ * YZ * YZ
          exact pexpr_eq_of_norm e ((2 * pv 0 + pv 1) * (pv 2 * pv 3) + (pv 3 * pv 0 * (2 * pv 0) + pv 1 * (2 * pv 0 * pv 3) + pv 4))
            (pv 3 * pv 0 * (2 * pv 0 + 2 * pv 2) + pv 1 * (pv 3 * pv 2 + 2 * pv 0 * pv 3) + pv 4) rfl
        rw [hR]; exact Nat.le.refl
      cases hR0_min with
      | inl hbig =>
          refine pieceD1_m2_lift_ge hhF hbig.1 hbig.2 hYZ_F ht hdef hside2 (by rw [← hdg]; exact le_add_right_p YZ dg) ?_
          refine hD3_elim hZ (2 * hF + dg) _ (by rw [← hdg]; let e : Nat -> Nat | 0 => hF | 1 => YZ | _ => dg; exact pexpr_eq_of_norm e ((2 * pv 0 + pv 2) + pv 1) (2 * pv 0 + (pv 1 + pv 2)) rfl) ?_
          rw [← hdg, ← hr2, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => r2; exact pexpr_le_of_norm e _ _ d1_c2_w_eq_hZ
      | inr hsm =>
          cases Nat.le_total YZ dw2 with
          | inl hYZ_dw2 =>
              cases exists_add_of_le_p hYZ_dw2 with
              | intro q hq =>
                  refine pieceD1_m2_lift_ge hhF Nat.le.refl hsm.2 hYZ_F ht hdef hside2 hYZ_dw2 ?_
                  refine hD3_elim dw2 (2 * hF + q) _ (by rw [← hq]; let e : Nat -> Nat | 0 => hF | 1 => q | _ => YZ; exact pexpr_eq_of_norm e ((2 * pv 0 + pv 1) + pv 2) (2 * pv 0 + (pv 2 + pv 1)) rfl) ?_
                  apply le_of_add_le_add_right_p (c := 4 * hF * YZ * w2)
                  have hstep : YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + 4 * hF * YZ * w2 <=
                               YZ * hF * (2 * hF) + (2 * hF + q) * (hZ * hZ + 2 * hZ * YZ) + dw2 * (2 * hF * YZ) + 3 * YZ * YZ * YZ + dy * (hZ * hZ) := by
                    rw [← hw, ← hq, ← hdg, ← hr2, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => r2 | _ => q; exact pexpr_le_of_norm e _ _ d1_c2_dw2_ge_YZ
                  exact Nat.le_trans hstep (add_le_add_left_p _ hP3b)
          | inr hdw2_YZ =>
              cases exists_add_of_le_p hdw2_YZ with
              | intro q hq =>
                  refine pieceD1_m2_lift_le hhF hq hsm.2 hYZ_F ht hdef hside2 hcII ?_
                  cases le_or_succ_le_p q (2 * hF) with
                  | inr hq_gt =>
                      -- `2*hF + 1 <= q`, so `YZ = 2*hF + dw2 + u` (`u >= 1`): IMPOSSIBLE by `P3b`!
                      cases exists_add_of_le_p hq_gt with
                      | intro u0 hu0 =>
                          let u := u0 + 1
                          have hYZ_u : YZ = 2 * hF + dw2 + u := by rw [← hq, ← hu0]; dsimp only [u]; let e : Nat -> Nat | 0 => dw2 | 1 => hF | _ => u0; exact pexpr_eq_of_norm e (pv 0 + (2 * pv 1 + 1 + pv 2)) (2 * pv 1 + pv 0 + (pv 2 + 1)) rfl
                          have hdy_u : dy = hF + dw2 + u := by apply add_left_cancel_p (c := hF); rw [hYZ_F, hYZ_u]; let e : Nat -> Nat | 0 => hF | 1 => dw2 | _ => u; exact pexpr_eq_of_norm e (2 * pv 0 + pv 1 + pv 2) (pv 0 + (pv 0 + pv 1 + pv 2)) rfl
                          have hcontra : 4 * hF * YZ * w2 + u * u * u <= dy * (hZ * hZ) := by
                            rw [← hw, ← hdg, ← hr2, hYZ_u, hdy_u]; let e : Nat -> Nat | 0 => hF | 1 => dw2 | 2 => u | _ => r2; exact pexpr_le_of_norm e _ _ d1_c2_q_ge_2hF_contra
                          have hu1 : 1 <= u := succ_le_succ_p (zero_le_p u0)
                          have hu3 : 1 <= u * u * u := Nat.le_trans hu1 (Nat.le_trans (by have h1 := mul_le_mul_left_p u hu1; rw [Nat.mul_one] at h1; exact h1) (by have h1 := mul_le_mul_left_p (u * u) hu1; rw [Nat.mul_one] at h1; exact h1))
                          have hbad : 1 <= 0 := le_of_add_le_add_left_p (c := 4 * hF * YZ * w2) (by rw [Nat.add_zero]; exact Nat.le_trans (add_le_add_left_p _ hu3) (Nat.le_trans hcontra hP3b))
                          exact absurd hbad (Nat.not_succ_le_zero 0)
                  | inl hq_le =>
                      cases exists_add_of_le_p hq_le with
                      | intro cD hcD =>
                          refine hD3_elim dw2 cD _ (by rw [← hq]; let e : Nat -> Nat | 0 => cD | 1 => dw2 | 2 => q | _ => hF; rw [← hcD]; exact pexpr_eq_of_norm e (pv 0 + (pv 1 + pv 2)) ((pv 2 + pv 0) + pv 1) rfl) ?_
                          cases Nat.le_total YZ (2 * hF) with
                          | inl hYZ_2hF =>
                              have hdy_hF : dy <= hF := le_of_add_le_add_left_p (c := hF) (by rw [hYZ_F, ← Nat.two_mul]; exact hYZ_2hF)
                              cases exists_add_of_le_p hdy_hF with
                              | intro r1 hr1 =>
                                  have hcD_eq : cD = r1 + dw2 := by
                                    apply add_left_cancel_p (c := q); rw [hcD]
                                    have hL : q + (r1 + dw2) = YZ + r1 := by rw [← hq]; let e : Nat -> Nat | 0 => q | 1 => r1 | _ => dw2; exact pexpr_eq_of_norm e (pv 0 + (pv 1 + pv 2)) ((pv 2 + pv 0) + pv 1) rfl
                                    rw [hL, ← hYZ_F, ← hr1]; let e : Nat -> Nat | 0 => dy | _ => r1; exact pexpr_eq_of_norm e (2 * (pv 0 + pv 1)) ((pv 0 + pv 1 + pv 0) + pv 1) rfl
                                  apply le_of_add_le_add_right_p (c := 4 * hF * YZ * w2)
                                  have hbase : YZ * hF * (3 * hZ + hF) + YZ * ((YZ + hF) * hF) + 4 * hF * YZ * hF <=
                                               YZ * hF * (2 * hF) + r1 * (hZ * hZ + 2 * hZ * YZ) + 3 * YZ * YZ * YZ + dy * (hZ * hZ) := by
                                    rw [← hdg, ← hr2, ← hYZ_F, ← hr1]; let e : Nat -> Nat | 0 => dy | 1 => r1 | _ => r2; exact pexpr_le_of_norm e _ _ d1_c2_a_base
                                  have hsl : (2 * YZ * hZ + hF * hZ) + YZ * (YZ + hF) + 4 * hF * YZ <=
                                             (hZ * hZ + 2 * hZ * YZ) + 2 * hF * YZ + (YZ + hF) * hF := by
                                    rw [← hdg, ← hr2, ← hYZ_F, ← hr1]; let e : Nat -> Nat | 0 => dy | 1 => r1 | _ => r2; exact pexpr_le_of_norm e _ _ d1_c2_a_slope
                                  have hadd := add_le_add_p hbase (mul_le_mul_left_p dw2 hsl)
                                  have hstep : YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + 4 * hF * YZ * w2 <=
                                               YZ * hF * (2 * hF) + cD * (hZ * hZ + 2 * hZ * YZ) + dw2 * (2 * hF * YZ) + 3 * YZ * YZ * YZ + dy * (hZ * hZ) := by
                                    apply le_of_add_le_add_right_p (c := dw2 * ((YZ + hF) * hF))
                                    have hL : YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + 4 * hF * YZ * w2 + dw2 * ((YZ + hF) * hF) <=
                                              (YZ * hF * (3 * hZ + hF) + YZ * ((YZ + hF) * hF) + 4 * hF * YZ * hF) + dw2 * ((2 * YZ * hZ + hF * hZ) + YZ * (YZ + hF) + 4 * hF * YZ) := by
                                      rw [← hw, ← hq]; let e : Nat -> Nat | 0 => dw2 | 1 => q | 2 => hF | _ => hZ
                                      exact pexpr_le_of_norm e ((pv 0 + pv 1) * pv 2 * (3 * pv 3 + pv 2) + pv 0 * (2 * (pv 0 + pv 1) * pv 3 + pv 2 * pv 3) + pv 1 * (((pv 0 + pv 1) + pv 2) * (pv 2 + pv 0)) + 4 * pv 2 * (pv 0 + pv 1) * (pv 2 + pv 0) + pv 0 * (((pv 0 + pv 1) + pv 2) * pv 2))
                                        (((pv 0 + pv 1) * pv 2 * (3 * pv 3 + pv 2) + (pv 0 + pv 1) * (((pv 0 + pv 1) + pv 2) * pv 2) + 4 * pv 2 * (pv 0 + pv 1) * pv 2) + pv 0 * ((2 * (pv 0 + pv 1) * pv 3 + pv 2 * pv 3) + (pv 0 + pv 1) * ((pv 0 + pv 1) + pv 2) + 4 * pv 2 * (pv 0 + pv 1))) rfl
                                    have hR : (YZ * hF * (2 * hF) + r1 * (hZ * hZ + 2 * hZ * YZ) + 3 * YZ * YZ * YZ + dy * (hZ * hZ)) + dw2 * ((hZ * hZ + 2 * hZ * YZ) + 2 * hF * YZ + (YZ + hF) * hF) =
                                              (YZ * hF * (2 * hF) + cD * (hZ * hZ + 2 * hZ * YZ) + dw2 * (2 * hF * YZ) + 3 * YZ * YZ * YZ + dy * (hZ * hZ)) + dw2 * ((YZ + hF) * hF) := by
                                      rw [hcD_eq]; let e : Nat -> Nat | 0 => YZ * hF * (2 * hF) | 1 => r1 | 2 => hZ * hZ + 2 * hZ * YZ | 3 => 3 * YZ * YZ * YZ | 4 => dy * (hZ * hZ) | 5 => dw2 | 6 => 2 * hF * YZ | _ => (YZ + hF) * hF
                                      exact pexpr_eq_of_norm e ((pv 0 + pv 1 * pv 2 + pv 3 + pv 4) + pv 5 * (pv 2 + pv 6 + pv 7)) ((pv 0 + (pv 1 + pv 5) * pv 2 + pv 5 * pv 6 + pv 3 + pv 4) + pv 5 * pv 7) rfl
                                    rw [← hR]; exact Nat.le_trans hL hadd
                                  exact Nat.le_trans hstep (add_le_add_left_p _ hP3b)
                          | inr h2hF_YZ =>
                              cases exists_add_of_le_p h2hF_YZ with
                              | intro r1 hr1 =>
                                  have hdw2_eq : dw2 = r1 + cD := by
                                    apply add_right_cancel_p (c := q); rw [hq, ← hr1, Nat.add_assoc, Nat.add_comm cD q, hcD, Nat.add_comm]
                                  have hdy_eq : 2 * dy = 2 * hF + 2 * r1 := by
                                    apply add_left_cancel_p (c := 2 * hF); rw [← Nat.left_distrib, hYZ_F, ← hr1]
                                    let e : Nat -> Nat | 0 => hF | _ => r1; exact pexpr_eq_of_norm e (2 * (2 * pv 0 + pv 1)) (2 * pv 0 + (2 * pv 0 + 2 * pv 1)) rfl
                                  apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 7))
                                  apply le_of_add_le_add_right_p (c := 8 * (4 * hF * YZ * w2))
                                  have hstep8 : 8 * (YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2)) + 8 * (4 * hF * YZ * w2) <=
                                                8 * (YZ * hF * (2 * hF) + cD * (hZ * hZ + 2 * hZ * YZ) + dw2 * (2 * hF * YZ) + 3 * YZ * YZ * YZ) + 8 * (dy * (hZ * hZ)) := by
                                    have hL8 : 8 * (YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2)) + 8 * (4 * hF * YZ * w2) =
                                               (2 * YZ) * (2 * hF) * (3 * (2 * hZ) + 2 * hF) + (2 * dw2) * (2 * (2 * YZ) * (2 * hZ) + (2 * hF) * (2 * hZ)) + (2 * q) * ((2 * YZ + 2 * hF) * (2 * hF + 2 * dw2)) + 4 * (2 * hF) * (2 * YZ) * (2 * hF + 2 * dw2) := by
                                      rw [← hw]; let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => hZ | 3 => dw2 | _ => q
                                      exact pexpr_eq_of_norm e (8 * (pv 0 * pv 1 * (3 * pv 2 + pv 1) + pv 3 * (2 * pv 0 * pv 2 + pv 1 * pv 2) + pv 4 * ((pv 0 + pv 1) * (pv 1 + pv 3))) + 8 * (4 * pv 1 * pv 0 * (pv 1 + pv 3)))
                                        ((2 * pv 0) * (2 * pv 1) * (3 * (2 * pv 2) + 2 * pv 1) + (2 * pv 3) * (2 * (2 * pv 0) * (2 * pv 2) + (2 * pv 1) * (2 * pv 2)) + (2 * pv 4) * ((2 * pv 0 + 2 * pv 1) * (2 * pv 1 + 2 * pv 3)) + 4 * (2 * pv 1) * (2 * pv 0) * (2 * pv 1 + 2 * pv 3)) rfl
                                    have hR8 : 8 * (YZ * hF * (2 * hF) + cD * (hZ * hZ + 2 * hZ * YZ) + dw2 * (2 * hF * YZ) + 3 * YZ * YZ * YZ) + 8 * (dy * (hZ * hZ)) =
                                               (2 * YZ) * (2 * hF) * (2 * (2 * hF)) + (2 * cD) * ((2 * hZ) * (2 * hZ) + 2 * (2 * hZ) * (2 * YZ)) + (2 * dw2) * (2 * (2 * hF) * (2 * YZ)) + 3 * (2 * YZ) * (2 * YZ) * (2 * YZ) + (2 * dy) * ((2 * hZ) * (2 * hZ)) := by
                                      let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => cD | 3 => hZ | 4 => dw2 | _ => dy
                                      exact pexpr_eq_of_norm e (8 * (pv 0 * pv 1 * (2 * pv 1) + pv 2 * (pv 3 * pv 3 + 2 * pv 3 * pv 0) + pv 4 * (2 * pv 1 * pv 0) + 3 * pv 0 * pv 0 * pv 0) + 8 * (pv 5 * (pv 3 * pv 3)))
                                        ((2 * pv 0) * (2 * pv 1) * (2 * (2 * pv 1)) + (2 * pv 2) * ((2 * pv 3) * (2 * pv 3) + 2 * (2 * pv 3) * (2 * pv 0)) + (2 * pv 4) * (2 * (2 * pv 1) * (2 * pv 0)) + 3 * (2 * pv 0) * (2 * pv 0) * (2 * pv 0) + (2 * pv 5) * ((2 * pv 3) * (2 * pv 3))) rfl
                                    rw [hL8, hR8]
                                    have h2hZ : 2 * hZ = 2 * YZ + (2 * YZ + 2 * r2) := by rw [← hdg, ← hr2]; let e : Nat -> Nat | 0 => YZ | _ => r2; exact pexpr_eq_of_norm e (2 * (pv 0 + (pv 0 + pv 1))) (2 * pv 0 + (2 * pv 0 + 2 * pv 1)) rfl
                                    have h2YZ : 2 * YZ = 2 * (2 * hF) + 2 * r1 := by rw [← hr1, Nat.left_distrib]
                                    have h2dw : 2 * dw2 = 2 * r1 + 2 * cD := by rw [hdw2_eq, Nat.left_distrib]
                                    rw [h2hZ, h2YZ, hdy_eq, h2dw, ← hcD]; let e : Nat -> Nat | 0 => q | 1 => cD | 2 => r1 | _ => r2
                                    exact pexpr_le_of_norm e _ _ d1_c2_b_exact
                                  exact Nat.le_trans hstep8 (add_le_add_left_p _ (mul_le_mul_left_p 8 hP3b))

end TrevIuEffectiveQuarterTower
