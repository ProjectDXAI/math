-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Piece D1 Miracle 1 Case 2 Trapezoid Helper):
-- Proves the Case 2 (`2*YZ <= hZ`, `4*hZ <= Delta3`, `dg*dB + 3*YZ^2 <= Delta3*YZ`) D1 Trapezoid branch cleanly.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2Miracle1Core

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def tc2_2dw2 : PExpr := 4 * pv 0 + pv 1 + pv 2 + pv 3
private def tc2_2hF : PExpr := 2 * tc2_2dw2 + pv 4 + pv 1
private def tc2_2R0 : PExpr := 5 * tc2_2dw2 + 2 * pv 4
private def tc2_2YZ : PExpr := tc2_2hF + 2 * pv 0
private def tc2_2hZ : PExpr := tc2_2YZ + (tc2_2YZ + pv 3)
private theorem d1_tr_c2_exact : polyLe
    (normExpr (2 * tc2_2dw2 * tc2_2R0 + 2 * (2 * tc2_2hF + tc2_2dw2) * (tc2_2hF + tc2_2hZ) + 2 * (tc2_2YZ + tc2_2hF) * (tc2_2hF + tc2_2dw2) + 8 * tc2_2hZ * tc2_2YZ))
    (normExpr (10 * tc2_2dw2 * tc2_2hZ + 2 * tc2_2hF * (2 * tc2_2hF + 6 * tc2_2hZ) + tc2_2R0 * (tc2_2hF + tc2_2hZ) + 6 * tc2_2YZ * tc2_2YZ)) = true := rfl

-- 1-line completing-the-square Trapezoid identities (all degree 2, 11-15 terms, instant rfl).
private def t1_2hF : PExpr := 4 * pv 0 + (pv 1 + pv 2) + pv 3
private def t1_R0 : PExpr := 5 * pv 0 + (pv 1 + pv 2)
private def t1_S : PExpr := 6 * pv 0 + pv 1
private def t1_2hZ : PExpr := t1_2hF + t1_S
private def t1_2YZ : PExpr := t1_2hF + pv 4

theorem Internal.d1_tr_c1_4_sos_exact : polyLe
    (normExpr (16 * (4 * pv 0 * t1_R0 + (2 * t1_2hF + 2 * pv 0) * (t1_2hF + t1_2hZ) + (t1_2YZ + t1_2hF) * (t1_2hF + 2 * pv 0) + 4 * t1_S * t1_2YZ) + (8 * pv 4 * (8 * pv 4) + (14 * pv 0 + pv 1) * (14 * pv 0 + pv 1))))
    (normExpr (16 * (10 * pv 0 * t1_2hZ + t1_2hF * (2 * t1_2hF + 6 * t1_2hZ) + t1_R0 * (t1_2hF + t1_2hZ) + 4 * pv 4 * t1_2YZ) + 2 * (8 * pv 4) * (14 * pv 0 + pv 1))) = true := rfl

theorem Internal.d1_tr_k3_3_sos_exact : polyLe
    (normExpr (16 * (4 * pv 0 * t1_R0 + (2 * t1_2hF + 2 * pv 0) * (t1_2hF + t1_2hZ) + (t1_2YZ + t1_2hF) * (t1_2hF + 2 * pv 0) + 3 * t1_S * t1_2hZ + 8 * t1_S * pv 4) + (8 * pv 4 * (8 * pv 4) + (24 * pv 0 + 3 * pv 1) * (24 * pv 0 + 3 * pv 1))))
    (normExpr (16 * (6 * pv 0 * t1_2hZ + t1_2hF * (2 * t1_2hF + 4 * t1_2hZ) + t1_R0 * (t1_2hF + t1_2hZ) + 3 * pv 4 * t1_2hZ + 4 * (t1_S * t1_S + pv 4 * pv 4)) + 2 * (8 * pv 4) * (24 * pv 0 + 3 * pv 1))) = true := rfl

theorem Internal.two_mul_le_sq_m1 (a b : Nat) : 2 * a * b <= a * a + b * b := by
  cases Nat.le_total a b with
  | inl h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => a | _ => d; exact pexpr_le_of_norm e (2 * pv 0 * (pv 0 + pv 1)) (pv 0 * pv 0 + (pv 0 + pv 1) * (pv 0 + pv 1)) rfl
  | inr h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => b | _ => d; exact pexpr_le_of_norm e (2 * (pv 0 + pv 1) * pv 0) ((pv 0 + pv 1) * (pv 0 + pv 1) + pv 0 * pv 0) rfl

/-- Case 2 Trapezoid closure for `AllW2PieceD1Miracle1`. -/
theorem Internal.pieceD1_tr_c2_core
    {hF hZ dw2 R0 dr r2 Delta3 YZ dy dg AY dB : Nat}
    (hhZ : 1 <= hZ) (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ)
    (hr2 : 5 * dw2 + r2 = R0) (h2hF_eq : 2 * hF = 4 * dw2 + r2 + dr) (h2YZ_u : 2 * YZ = 2 * hF + 2 * dy)
    (hS_hi : 2 * dy + 2 * dg <= 6 * dw2 + r2)
    (hc2 : 2 * YZ <= hZ ∧ 4 * hZ <= Delta3 ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ) :
    4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * dg * dB + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) <=
    (8 * dw2 + 4 * (2 * hF)) * Delta3 + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) := by
  have hYZ_dg : YZ <= dg := le_of_add_le_add_left_p (c := YZ) (by rw [hdg, ← Nat.two_mul]; exact hc2.1)
  cases exists_add_of_le_p hYZ_dg with
  | intro q0 hq0 =>
      have h4dy_le : 4 * dy + dr + 2 * q0 <= 2 * dw2 := le_of_add_le_add_left_p (c := 4 * dw2 + r2) (by
        have hL : (4 * dw2 + r2) + (4 * dy + dr + 2 * q0) = 2 * dy + 2 * dg := by
          rw [← hq0, ← hYZ_F]; have hE : 2 * hF = 4 * dw2 + r2 + dr := h2hF_eq
          let e : Nat -> Nat | 0 => dw2 | 1 => r2 | 2 => dy | 3 => dr | 4 => q0 | _ => hF
          have h1 : 2 * dy + 2 * (hF + dy + q0) = 2 * hF + 4 * dy + 2 * q0 := pexpr_eq_of_norm e (2 * pv 2 + 2 * (pv 5 + pv 2 + pv 4)) (2 * pv 5 + 4 * pv 2 + 2 * pv 4) rfl
          rw [h1, hE]; exact pexpr_eq_of_norm e ((4 * pv 0 + pv 1) + (4 * pv 2 + pv 3 + 2 * pv 4)) ((4 * pv 0 + pv 1 + pv 3) + 4 * pv 2 + 2 * pv 4) rfl
        have hR : (4 * dw2 + r2) + 2 * dw2 = 6 * dw2 + r2 := by let e : Nat -> Nat | 0 => dw2 | _ => r2; exact pexpr_eq_of_norm e ((4 * pv 0 + pv 1) + 2 * pv 0) (6 * pv 0 + pv 1) rfl
        rw [hL, hR]; exact hS_hi)
      cases exists_add_of_le_p h4dy_le with
      | intro q1 hq1 =>
          have hdg_dB : dg * dB + 3 * YZ * YZ <= Delta3 * YZ := (case2_dg_dB_master hhZ hdg hc2.2.2.1 hc2.2.2.2).1
          have h4YZ_le : 4 * YZ <= 8 * dw2 + 4 * (2 * hF) := by
            have h1 : 2 * YZ <= 2 * hF + (6 * dw2 + r2) := by rw [h2YZ_u]; exact add_le_add_left_p _ (Nat.le_trans (le_add_right_p (2 * dy) (2 * dg)) hS_hi)
            have h42 : 4 * YZ = 2 * (2 * YZ) := by let e : Nat -> Nat | _ => YZ; exact pexpr_eq_of_norm e (4 * pv 0) (2 * (2 * pv 0)) rfl
            rw [h42]; refine Nat.le_trans (mul_le_mul_left_p 2 h1) ?_
            rw [h2hF_eq]; let e : Nat -> Nat | 0 => dw2 | 1 => r2 | _ => dr
            exact pexpr_le_of_norm e (2 * ((4 * pv 0 + pv 1 + pv 2) + (6 * pv 0 + pv 1))) (8 * pv 0 + 4 * (4 * pv 0 + pv 1 + pv 2)) rfl
          cases exists_add_of_le_p h4YZ_le with
          | intro cD hcD =>
              apply le_of_mul_le_mul_left_p (k := 2) (succ_le_succ_p (zero_le_p 1))
              apply le_of_add_le_add_right_p (c := 24 * YZ * YZ)
              have hstep1 : 2 * (4 * dg * dB) + 24 * YZ * YZ <= 2 * (4 * YZ * Delta3) := by
                have h1 := mul_le_mul_left_p 8 hdg_dB
                let e : Nat -> Nat | 0 => dg | 1 => dB | 2 => YZ | _ => Delta3
                have hL : 2 * (4 * dg * dB) + 24 * YZ * YZ = 8 * (dg * dB + 3 * YZ * YZ) := pexpr_eq_of_norm e (2 * (4 * pv 0 * pv 1) + 24 * pv 2 * pv 2) (8 * (pv 0 * pv 1 + 3 * pv 2 * pv 2)) rfl
                have hR : 8 * (Delta3 * YZ) = 2 * (4 * YZ * Delta3) := pexpr_eq_of_norm e (8 * (pv 3 * pv 2)) (2 * (4 * pv 2 * pv 3)) rfl
                rw [hL, ← hR]; exact h1
              have hbase2 : 2 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ))) + 2 * (4 * YZ * (4 * hZ)) <=
                            2 * ((8 * dw2 + 4 * (2 * hF)) * (4 * hZ) + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ)) + 24 * YZ * YZ := by
                have hL : 2 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2)) + 8 * (2 * hZ) * (2 * YZ) <=
                          10 * (2 * dw2) * (2 * hZ) + 2 * (2 * hF) * (2 * (2 * hF) + 6 * (2 * hZ)) + (2 * R0) * (2 * hF + 2 * hZ) + 6 * (2 * YZ) * (2 * YZ) := by
                  have h2R0 : 2 * R0 = 5 * (2 * dw2) + 2 * r2 := by rw [← hr2]; let e : Nat -> Nat | 0 => dw2 | _ => r2; exact pexpr_eq_of_norm e (2 * (5 * pv 0 + pv 1)) (5 * (2 * pv 0) + 2 * pv 1) rfl
                  have h2hFc : 2 * hF = 2 * (2 * dw2) + r2 + dr := by rw [h2hF_eq]; let e : Nat -> Nat | 0 => dw2 | 1 => r2 | _ => dr; exact pexpr_eq_of_norm e (4 * pv 0 + pv 1 + pv 2) (2 * (2 * pv 0) + pv 1 + pv 2) rfl
                  have h2hZc : 2 * hZ = 2 * YZ + (2 * YZ + 2 * q0) := by rw [← hdg, ← hq0]; let e : Nat -> Nat | 0 => YZ | _ => q0; exact pexpr_eq_of_norm e (2 * (pv 0 + (pv 0 + pv 1))) (2 * pv 0 + (2 * pv 0 + 2 * pv 1)) rfl
                  have hL0 : 2 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2)) + 8 * (2 * hZ) * (2 * YZ) =
                             2 * (2 * dw2) * (2 * R0) + 2 * (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + 2 * (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 8 * (2 * hZ) * (2 * YZ) := by
                    let e : Nat -> Nat | 0 => dw2 | 1 => R0 | 2 => hF | 3 => hZ | _ => YZ
                    exact pexpr_eq_of_norm e (2 * (4 * pv 0 * pv 1 + (2 * (2 * pv 2) + 2 * pv 0) * (2 * pv 2 + 2 * pv 3) + (2 * pv 4 + 2 * pv 2) * (2 * pv 2 + 2 * pv 0)) + 8 * (2 * pv 3) * (2 * pv 4))
                      (2 * (2 * pv 0) * (2 * pv 1) + 2 * (2 * (2 * pv 2) + 2 * pv 0) * (2 * pv 2 + 2 * pv 3) + 2 * (2 * pv 4 + 2 * pv 2) * (2 * pv 2 + 2 * pv 0) + 8 * (2 * pv 3) * (2 * pv 4)) rfl
                  rw [hL0, h2hZc, h2YZ_u, h2hFc, h2R0, ← hq1]
                  let e : Nat -> Nat | 0 => dy | 1 => dr | 2 => q1 | 3 => 2 * q0 | _ => r2
                  have hq_norm : 4 * dy + dr + 2 * q0 + q1 = 4 * dy + dr + q1 + 2 * q0 := pexpr_eq_of_norm e (4 * pv 0 + pv 1 + pv 3 + pv 2) (4 * pv 0 + pv 1 + pv 2 + pv 3) rfl
                  rw [hq_norm]; exact pexpr_le_of_norm e _ _ d1_tr_c2_exact
                have hadd := add_le_add_right_p hL (2 * (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)))
                let e : Nat -> Nat | 0 => 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) | 1 => dw2 | 2 => hZ | 3 => hF | 4 => YZ | _ => R0
                have hA : 2 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ))) + 2 * (4 * YZ * (4 * hZ)) =
                          (2 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2)) + 8 * (2 * hZ) * (2 * YZ)) + 2 * (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) :=
                  pexpr_eq_of_norm e (2 * (pv 0 + (6 * pv 1 * (2 * pv 2) + 2 * (2 * pv 3) * (2 * pv 2))) + 2 * (4 * pv 4 * (4 * pv 2))) ((2 * pv 0 + 8 * (2 * pv 2) * (2 * pv 4)) + 2 * (6 * pv 1 * (2 * pv 2) + 2 * (2 * pv 3) * (2 * pv 2))) rfl
                have hB : (10 * (2 * dw2) * (2 * hZ) + 2 * (2 * hF) * (2 * (2 * hF) + 6 * (2 * hZ)) + (2 * R0) * (2 * hF + 2 * hZ) + 6 * (2 * YZ) * (2 * YZ)) + 2 * (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) =
                          2 * ((8 * dw2 + 4 * (2 * hF)) * (4 * hZ) + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ)) + 24 * YZ * YZ :=
                  pexpr_eq_of_norm e ((10 * (2 * pv 1) * (2 * pv 2) + 2 * (2 * pv 3) * (2 * (2 * pv 3) + 6 * (2 * pv 2)) + (2 * pv 5) * (2 * pv 3 + 2 * pv 2) + 6 * (2 * pv 4) * (2 * pv 4)) + 2 * (6 * pv 1 * (2 * pv 2) + 2 * (2 * pv 3) * (2 * pv 2)))
                    (2 * ((8 * pv 1 + 4 * (2 * pv 3)) * (4 * pv 2) + (2 * pv 3) * (2 * (2 * pv 3)) + pv 5 * (2 * pv 3 + 2 * pv 2)) + 24 * pv 4 * pv 4) rfl
                rw [hA, ← hB]; exact hadd
              cases exists_add_of_le_p hc2.2.1 with
              | intro dd hdd =>
                  have hadd := add_le_add_p hstep1 hbase2
                  apply le_of_add_le_add_right_p (c := 2 * (4 * YZ * Delta3) + 2 * (4 * YZ * (4 * hZ)))
                  rw [← hdd, ← hcD] at hadd ⊢
                  let e : Nat -> Nat | 0 => 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) | 1 => 6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ) | 2 => dg | 3 => YZ | 4 => hZ | 5 => dd | 6 => cD | 7 => (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) | _ => dB
                  have hL2 : (2 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * dg * dB + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ))) + 24 * YZ * YZ) + (2 * (4 * YZ * (4 * hZ + dd)) + 2 * (4 * YZ * (4 * hZ))) =
                             ((2 * (4 * dg * dB) + 24 * YZ * YZ) + (2 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ))) + 2 * (4 * YZ * (4 * hZ)))) + 2 * (4 * YZ * (4 * hZ + dd)) :=
                    pexpr_eq_of_norm e ((2 * (pv 0 + 4 * pv 2 * pv 8 + pv 1) + 24 * pv 3 * pv 3) + (2 * (4 * pv 3 * (4 * pv 4 + pv 5)) + 2 * (4 * pv 3 * (4 * pv 4))))
                      (((2 * (4 * pv 2 * pv 8) + 24 * pv 3 * pv 3) + (2 * (pv 0 + pv 1) + 2 * (4 * pv 3 * (4 * pv 4)))) + 2 * (4 * pv 3 * (4 * pv 4 + pv 5))) rfl
                  rw [hL2]; refine Nat.le_trans (add_le_add_right_p hadd _) ?_
                  have hR_assoc : (4 * YZ + cD) * (4 * hZ) + 2 * hF * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) = (4 * YZ + cD) * (4 * hZ) + (2 * hF * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ)) := by rw [Nat.add_assoc]
                  have hR_assoc2 : (4 * YZ + cD) * (4 * hZ + dd) + 2 * hF * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) = (4 * YZ + cD) * (4 * hZ + dd) + (2 * hF * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ)) := by rw [Nat.add_assoc]
                  rw [hR_assoc, hR_assoc2]
                  exact pexpr_le_of_norm e ((2 * (4 * pv 3 * (4 * pv 4 + pv 5)) + (2 * ((4 * pv 3 + pv 6) * (4 * pv 4) + pv 7) + 24 * pv 3 * pv 3)) + 2 * (4 * pv 3 * (4 * pv 4 + pv 5)))
                    ((2 * ((4 * pv 3 + pv 6) * (4 * pv 4 + pv 5) + pv 7) + 24 * pv 3 * pv 3) + (2 * (4 * pv 3 * (4 * pv 4 + pv 5)) + 2 * (4 * pv 3 * (4 * pv 4)))) rfl

end TrevIuEffectiveQuarterTower
