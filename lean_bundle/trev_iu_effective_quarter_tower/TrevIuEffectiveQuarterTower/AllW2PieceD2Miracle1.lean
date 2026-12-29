-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Piece D2 Miracle 1 Helper):
-- `w_2 >= hF`, `dw2 <= YZ`, `R0 <= 2*hF + dw2`, `4*hZ <= Delta3` => `P1_Ac_ed` reduced inequality.
-- Reuses `AllW2Miracle1Core` for ZERO-`dtot` + `xt` penalties; proves the D2 Trapezoid cleanly.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceD2W2Le
import TrevIuEffectiveQuarterTower.AllW2Miracle1Core

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def tr_2hF : PExpr := 4 * pv 0 + pv 1 + pv 2
private def tr_R0 : PExpr := 5 * pv 0 + pv 1
private def tr_L (p2dy pS : PExpr) : PExpr :=
  let p2YZ := tr_2hF + p2dy
  let p2hZ := tr_2hF + pS
  4 * pv 0 * tr_R0 + (2 * tr_2hF + 2 * pv 0) * (tr_2hF + p2hZ) + ((p2YZ + tr_2hF) * (tr_2hF + 2 * pv 0) + p2YZ * p2hZ)
private def tr_R (pS : PExpr) : PExpr :=
  let p2hZ := tr_2hF + pS
  10 * pv 0 * p2hZ + tr_2hF * (2 * tr_2hF + 6 * p2hZ) + tr_R0 * (tr_2hF + p2hZ)

private theorem d2_tr_V1 : polyLe (normExpr (tr_L (6 * pv 0) (6 * pv 0))) (normExpr (tr_R (6 * pv 0))) = true := rfl
private theorem d2_tr_V2 : polyLe (normExpr (tr_L 0 (6 * pv 0))) (normExpr (tr_R (6 * pv 0))) = true := rfl
private theorem d2_tr_V3 : polyLe (normExpr (tr_L (6 * pv 0 + pv 1) (6 * pv 0 + pv 1))) (normExpr (tr_R (6 * pv 0 + pv 1))) = true := rfl
private theorem d2_tr_V4 : polyLe (normExpr (tr_L 0 (6 * pv 0 + pv 1))) (normExpr (tr_R (6 * pv 0 + pv 1))) = true := rfl

/-- Miracle 1 Core (`w_2 >= hF`, `dw2 <= YZ`, `R0 <= 2*hF + dw2`, `4*hZ <= Delta3`):
    Proves `hF * (2*hZ + 2*x + t) + def_t <= x*R0 + dw2*a + hF*(2*hF + dtot + 2*Delta3)`. -/
theorem Internal.pieceD2_miracle1_core
    {r s hF hZ x w2 dw2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg dB def_t : Nat}
    (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s) (hw : hF + dw2 = w2)
    (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ) (h4hZ : 4 * hZ <= Delta3)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) (ht : t <= hF + hZ)
    (hdB_le : dB <= dtot) (hdef : def_t <= YZ * dtot + dg * dB)
    (hdefE : def_t <= hF * dtot + (dy * dtot + YZ * dB))
    (hcII : dy * dtot + YZ * dB <= (YZ + hF) * w2 + YZ * hZ)
    (h1B : 2 * Delta3 + 3 * dtot <= R0 + a + 2 * x + 3 * hZ)
    (hdw2_le : dw2 <= YZ) (hR0_le : R0 <= 2 * hF + dw2) :
    hF * (2 * hZ + 2 * x + t) + def_t <= x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3) := by
  have _ := (z, z2, dz, c_ef, ef, Np, def_ef, r)
  have h3hZ : 3 * hZ <= Delta3 := Nat.le_trans (by let e : Nat -> Nat | _ => hZ; exact pexpr_le_of_norm e (3 * pv 0) (4 * pv 0) rfl) h4hZ
  have hdw2_hZ : dw2 <= hZ := Nat.le_trans hdw2_le (by rw [← hdg]; exact le_add_right_p YZ dg)
  cases Nat.le_total (dy + dg) (3 * dw2) with
  | inl hzd =>
      exact pieceD_m1_zero_dtot Nat.le.refl hdw2_hZ hR0_le hYZ_F hdg h3hZ h2xt ht hdB_le hdef h1B hzd
  | inr h3dw =>
      have h2hZ_s : 2 * (dy + dg) <= R0 + dw2 := by
        apply le_of_add_le_add_left_p (c := 2 * hF)
        have hL : 2 * hF + 2 * (dy + dg) = 2 * hZ := by rw [← hdg, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_eq_of_norm e (2 * pv 0 + 2 * (pv 1 + pv 2)) (2 * ((pv 0 + pv 1) + pv 2)) rfl
        have hR : 2 * hF + (R0 + dw2) = s := by rw [← hs, ← hw]; let e : Nat -> Nat | 0 => hF | 1 => R0 | _ => dw2; exact pexpr_eq_of_norm e (2 * pv 0 + (pv 1 + pv 2)) (pv 1 + pv 0 + (pv 0 + pv 2)) rfl
        rw [hL, hR]; exact hs2Z
      have h5dwR : 5 * dw2 <= R0 := le_of_add_le_add_right_p (c := dw2) (Nat.le_trans (by let e : Nat -> Nat | _ => dw2; exact pexpr_le_of_norm e (5 * pv 0 + pv 0) (2 * (3 * pv 0)) rfl) (Nat.le_trans (mul_le_mul_left_p 2 h3dw) h2hZ_s))
      have h2dwR : 2 * dw2 <= R0 := Nat.le_trans (by let e : Nat -> Nat | _ => dw2; exact pexpr_le_of_norm e (2 * pv 0) (5 * pv 0) rfl) h5dwR
      cases exists_add_of_le_p hR0_le with
      | intro dr hdr =>
        cases exists_add_of_le_p h5dwR with
        | intro r2 hr2 =>
            refine pieceD_m1_xt_pen Nat.le.refl h1B (pieceD_m1_hxt_a hdr h2dwR h2xt ht) ?_
            have hdef_ub : 2 * def_t <= 2 * hF * dtot + 2 * ((YZ + hF) * w2 + YZ * hZ) :=
              Nat.le_trans (mul_le_mul_left_p 2 hdefE) (by rw [Nat.left_distrib, ← mul_assoc_p]; exact add_le_add_left_p _ (mul_le_mul_left_p 2 hcII))
            have hSa : (2 * hF + dr + dw2) + R0 = 2 * (2 * hF) + 2 * dw2 := by
              have hL : (2 * hF + dr + dw2) + R0 = 2 * hF + (R0 + dr) + dw2 := by let e : Nat -> Nat | 0 => hF | 1 => dr | 2 => dw2 | _ => R0; exact pexpr_eq_of_norm e ((2 * pv 0 + pv 1 + pv 2) + pv 3) (2 * pv 0 + (pv 3 + pv 1) + pv 2) rfl
              rw [hL, hdr]; let e : Nat -> Nat | 0 => hF | _ => dw2; exact pexpr_eq_of_norm e (2 * pv 0 + (2 * pv 0 + pv 1) + pv 1) (2 * (2 * pv 0) + 2 * pv 1) rfl
            have h2hZ_eq : 2 * hZ = 2 * hF + 2 * dy + 2 * dg := by
              rw [← hdg, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2)) (2 * pv 0 + 2 * pv 1 + 2 * pv 2) rfl
            have hbase : 2 * dw2 * R0 + (2 * hF + dr + dw2) * (hF + hZ) + 2 * ((YZ + hF) * w2 + YZ * hZ) <=
                         2 * dw2 * (5 * hZ) + 2 * hF * (2 * hF + 6 * hZ) := by
              apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1))
              apply le_of_add_le_add_right_p (c := R0 * (2 * hF + 2 * hZ))
              have h2hF_eq : 2 * hF = 4 * dw2 + r2 + dr := by
                apply add_right_cancel_p (c := dw2); rw [← hdr, ← hr2]
                let e : Nat -> Nat | 0 => dw2 | 1 => r2 | _ => dr; exact pexpr_eq_of_norm e ((5 * pv 0 + pv 1) + pv 2) ((4 * pv 0 + pv 1 + pv 2) + pv 0) rfl
              let S := 2 * dy + 2 * dg
              have hS_lo : 6 * dw2 <= S := by
                dsimp only [S]; have h1 := mul_le_mul_left_p 2 h3dw
                let e : Nat -> Nat | 0 => dw2 | 1 => dy | _ => dg
                have hL : 6 * dw2 = 2 * (3 * dw2) := pexpr_eq_of_norm e (6 * pv 0) (2 * (3 * pv 0)) rfl
                rw [hL, ← Nat.left_distrib]; exact h1
              have hS_hi : S <= 6 * dw2 + r2 := by
                dsimp only [S]; rw [← Nat.left_distrib]; refine Nat.le_trans h2hZ_s ?_
                rw [← hr2]; let e : Nat -> Nat | 0 => dw2 | _ => r2; exact pexpr_le_of_norm e ((5 * pv 0 + pv 1) + pv 0) (6 * pv 0 + pv 1) rfl
              have htr_at : ∀ (d2y Sv : Nat), 6 * dw2 <= Sv -> Sv <= 6 * dw2 + r2 -> d2y <= Sv ->
                  4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + Sv)) + (((2 * hF + d2y) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + d2y) * (2 * hF + Sv)) <=
                  10 * dw2 * (2 * hF + Sv) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + Sv)) + R0 * (2 * hF + (2 * hF + Sv)) := fun d2y Sv hSlo hShi hd2y => by
                let env : Nat -> Nat | 0 => dw2 | 1 => r2 | _ => dr
                have hV2 : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + 6 * dw2)) + (((2 * hF + 0) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + 0) * (2 * hF + 6 * dw2)) <=
                           10 * dw2 * (2 * hF + 6 * dw2) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + 6 * dw2)) + R0 * (2 * hF + (2 * hF + 6 * dw2)) := by rw [h2hF_eq, ← hr2]; exact pexpr_le_of_norm env _ _ d2_tr_V2
                have hV4 : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + (6 * dw2 + r2))) + (((2 * hF + 0) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + 0) * (2 * hF + (6 * dw2 + r2))) <=
                           10 * dw2 * (2 * hF + (6 * dw2 + r2)) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + (6 * dw2 + r2))) + R0 * (2 * hF + (2 * hF + (6 * dw2 + r2))) := by rw [h2hF_eq, ← hr2]; exact pexpr_le_of_norm env _ _ d2_tr_V4
                have hV1 : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + 6 * dw2)) + (((2 * hF + 6 * dw2) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + 6 * dw2) * (2 * hF + 6 * dw2)) <=
                           10 * dw2 * (2 * hF + 6 * dw2) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + 6 * dw2)) + R0 * (2 * hF + (2 * hF + 6 * dw2)) := by rw [h2hF_eq, ← hr2]; exact pexpr_le_of_norm env _ _ d2_tr_V1
                have hV3 : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + (6 * dw2 + r2))) + (((2 * hF + (6 * dw2 + r2)) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + (6 * dw2 + r2)) * (2 * hF + (6 * dw2 + r2))) <=
                           10 * dw2 * (2 * hF + (6 * dw2 + r2)) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + (6 * dw2 + r2))) + R0 * (2 * hF + (2 * hF + (6 * dw2 + r2))) := by rw [h2hF_eq, ← hr2]; exact pexpr_le_of_norm env _ _ d2_tr_V3
                have h_0 : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + Sv)) + (((2 * hF + 0) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + 0) * (2 * hF + Sv)) <=
                           10 * dw2 * (2 * hF + Sv) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + Sv)) + R0 * (2 * hF + (2 * hF + Sv)) := by
                  cases exists_add_of_le_p hSlo with
                  | intro d1 hd1 =>
                    cases exists_add_of_le_p hShi with
                    | intro d2 hd2 =>
                      have hsum : 6 * dw2 + r2 = 6 * dw2 + (d1 + d2) := by rw [← hd2, ← hd1, Nat.add_assoc]
                      have hL : ∀ (u : Nat), 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + (6 * dw2 + u))) + (((2 * hF + 0) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + 0) * (2 * hF + (6 * dw2 + u))) =
                                (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + 6 * dw2)) + (((2 * hF + 0) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + 0) * (2 * hF + 6 * dw2))) + (3 * (2 * hF) + 2 * dw2) * u := fun u => by
                        let e : Nat -> Nat | 0 => dw2 | 1 => R0 | 2 => 2 * hF | _ => u
                        exact pexpr_eq_of_norm e (4 * pv 0 * pv 1 + (2 * pv 2 + 2 * pv 0) * (pv 2 + (pv 2 + (6 * pv 0 + pv 3))) + (((pv 2 + 0) + pv 2) * (pv 2 + 2 * pv 0) + (pv 2 + 0) * (pv 2 + (6 * pv 0 + pv 3))))
                          ((4 * pv 0 * pv 1 + (2 * pv 2 + 2 * pv 0) * (pv 2 + (pv 2 + 6 * pv 0)) + (((pv 2 + 0) + pv 2) * (pv 2 + 2 * pv 0) + (pv 2 + 0) * (pv 2 + 6 * pv 0))) + (3 * pv 2 + 2 * pv 0) * pv 3) rfl
                      have hR : ∀ (u : Nat), 10 * dw2 * (2 * hF + (6 * dw2 + u)) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + (6 * dw2 + u))) + R0 * (2 * hF + (2 * hF + (6 * dw2 + u))) =
                                (10 * dw2 * (2 * hF + 6 * dw2) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + 6 * dw2)) + R0 * (2 * hF + (2 * hF + 6 * dw2))) + (10 * dw2 + 6 * (2 * hF) + R0) * u := fun u => by
                        let e : Nat -> Nat | 0 => dw2 | 1 => 2 * hF | 2 => R0 | _ => u
                        exact pexpr_eq_of_norm e (10 * pv 0 * (pv 1 + (6 * pv 0 + pv 3)) + pv 1 * (2 * pv 1 + 6 * (pv 1 + (6 * pv 0 + pv 3))) + pv 2 * (pv 1 + (pv 1 + (6 * pv 0 + pv 3))))
                          ((10 * pv 0 * (pv 1 + 6 * pv 0) + pv 1 * (2 * pv 1 + 6 * (pv 1 + 6 * pv 0)) + pv 2 * (pv 1 + (pv 1 + 6 * pv 0))) + (10 * pv 0 + 6 * pv 1 + pv 2) * pv 3) rfl
                      rw [hsum, hL (d1 + d2), hR (d1 + d2)] at hV4; rw [← hd1, hL d1, hR d1]
                      exact affine_le_of_endpoints_p (le_add_right_p d1 d2) hV2 hV4
                have h_S : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + Sv)) + (((2 * hF + Sv) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + Sv) * (2 * hF + Sv)) <=
                           10 * dw2 * (2 * hF + Sv) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + Sv)) + R0 * (2 * hF + (2 * hF + Sv)) := by
                  let AL := 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (4 * hF) + (4 * hF * (2 * hF + 2 * dw2) + (2 * hF) * (2 * hF))
                  let BR := 10 * dw2 * (2 * hF) + (2 * hF) * (8 * (2 * hF)) + R0 * (4 * hF)
                  have hC_le : 5 * (2 * hF) + 4 * dw2 <= 10 * dw2 + 6 * (2 * hF) + R0 := by let e : Nat -> Nat | 0 => 2 * hF | 1 => dw2 | _ => R0; exact pexpr_le_of_norm e (5 * pv 0 + 4 * pv 1) (10 * pv 1 + 6 * pv 0 + pv 2) rfl
                  cases exists_add_of_le_p hC_le with
                  | intro C hC =>
                      have hIdL : ∀ (u : Nat), (AL + u * u) + (5 * (2 * hF) + 4 * dw2) * u =
                            4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + u)) + (((2 * hF + u) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + u) * (2 * hF + u)) := fun u => by
                        let e : Nat -> Nat | 0 => dw2 | 1 => R0 | 2 => hF | _ => u
                        exact pexpr_eq_of_norm e (((4 * pv 0 * pv 1 + (2 * (2 * pv 2) + 2 * pv 0) * (4 * pv 2) + (4 * pv 2 * (2 * pv 2 + 2 * pv 0) + (2 * pv 2) * (2 * pv 2))) + pv 3 * pv 3) + (5 * (2 * pv 2) + 4 * pv 0) * pv 3)
                          (4 * pv 0 * pv 1 + (2 * (2 * pv 2) + 2 * pv 0) * (2 * pv 2 + (2 * pv 2 + pv 3)) + (((2 * pv 2 + pv 3) + 2 * pv 2) * (2 * pv 2 + 2 * pv 0) + (2 * pv 2 + pv 3) * (2 * pv 2 + pv 3))) rfl
                      have hIdR : ∀ (u : Nat), (BR + C * u) + (5 * (2 * hF) + 4 * dw2) * u =
                            10 * dw2 * (2 * hF + u) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + u)) + R0 * (2 * hF + (2 * hF + u)) := fun u => by
                        have hCu : (5 * (2 * hF) + 4 * dw2) * u + C * u = (10 * dw2 + 6 * (2 * hF) + R0) * u := by rw [← right_distrib_p, hC]
                        let e : Nat -> Nat | 0 => dw2 | 1 => hF | 2 => R0 | 3 => C * u | 4 => (5 * (2 * hF) + 4 * dw2) * u | _ => u
                        have hA : (BR + C * u) + (5 * (2 * hF) + 4 * dw2) * u = BR + ((5 * (2 * hF) + 4 * dw2) * u + C * u) := by
                          let e0 : Nat -> Nat | 0 => BR | 1 => C * u | _ => (5 * (2 * hF) + 4 * dw2) * u
                          exact pexpr_eq_of_norm e0 ((pv 0 + pv 1) + pv 2) (pv 0 + (pv 2 + pv 1)) rfl
                        rw [hA, hCu]; dsimp only [BR]
                        exact pexpr_eq_of_norm e ((10 * pv 0 * (2 * pv 1) + (2 * pv 1) * (8 * (2 * pv 1)) + pv 2 * (4 * pv 1)) + (10 * pv 0 + 6 * (2 * pv 1) + pv 2) * pv 5)
                          (10 * pv 0 * (2 * pv 1 + pv 5) + (2 * pv 1) * (2 * (2 * pv 1) + 6 * (2 * pv 1 + pv 5)) + pv 2 * (2 * pv 1 + (2 * pv 1 + pv 5))) rfl
                      have hto : ∀ (u : Nat), (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + u)) + (((2 * hF + u) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + u) * (2 * hF + u)) <=
                          10 * dw2 * (2 * hF + u) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + u)) + R0 * (2 * hF + (2 * hF + u))) -> AL + u * u <= BR + C * u := fun u h =>
                        le_of_add_le_add_right_p (by rw [hIdL u, hIdR u]; exact h)
                      have hmid := concave_quad_le_of_endpoints_p hSlo hShi (hto _ hV1) (hto _ hV3)
                      have hadd := add_le_add_right_p hmid ((5 * (2 * hF) + 4 * dw2) * Sv)
                      rw [hIdL Sv, hIdR Sv] at hadd; exact hadd
                have hL : ∀ (u : Nat), 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + Sv)) + (((2 * hF + u) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + u) * (2 * hF + Sv)) =
                          (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + Sv)) + (((2 * hF + 0) + 2 * hF) * (2 * hF + 2 * dw2) + (2 * hF + 0) * (2 * hF + Sv))) + (2 * (2 * hF) + 2 * dw2 + Sv) * u := fun u => by
                  let e : Nat -> Nat | 0 => 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + (2 * hF + Sv)) | 1 => 2 * hF | 2 => 2 * dw2 | 3 => Sv | _ => u
                  exact pexpr_eq_of_norm e (pv 0 + (((pv 1 + pv 4) + pv 1) * (pv 1 + pv 2) + (pv 1 + pv 4) * (pv 1 + pv 3)))
                    ((pv 0 + (((pv 1 + 0) + pv 1) * (pv 1 + pv 2) + (pv 1 + 0) * (pv 1 + pv 3))) + (2 * pv 1 + pv 2 + pv 3) * pv 4) rfl
                rw [hL Sv] at h_S; rw [hL d2y]
                have hR0 : 10 * dw2 * (2 * hF + Sv) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + Sv)) + R0 * (2 * hF + (2 * hF + Sv)) =
                           (10 * dw2 * (2 * hF + Sv) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + Sv)) + R0 * (2 * hF + (2 * hF + Sv))) + 0 * d2y := by rw [Nat.zero_mul, Nat.add_zero]
                have hRS : 10 * dw2 * (2 * hF + Sv) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + Sv)) + R0 * (2 * hF + (2 * hF + Sv)) =
                           (10 * dw2 * (2 * hF + Sv) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hF + Sv)) + R0 * (2 * hF + (2 * hF + Sv))) + 0 * Sv := by rw [Nat.zero_mul, Nat.add_zero]
                rw [hR0]; rw [hRS] at h_S; exact affine_le_of_endpoints_p hd2y h_0 h_S
              have hinst := htr_at (2 * dy) S hS_lo hS_hi (le_add_right_p (2 * dy) (2 * dg))
              have h2hZ_S : 2 * hF + S = 2 * hZ := by dsimp only [S]; rw [h2hZ_eq, Nat.add_assoc]
              have h2YZ_eq : 2 * hF + 2 * dy = 2 * YZ := by rw [← hYZ_F, Nat.left_distrib]
              rw [h2hZ_S, h2YZ_eq] at hinst
              have hL : 2 * (2 * dw2 * R0 + (2 * hF + dr + dw2) * (hF + hZ) + 2 * ((YZ + hF) * w2 + YZ * hZ)) + R0 * (2 * hF + 2 * hZ) =
                        4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + ((2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (2 * YZ) * (2 * hZ)) := by
                rw [← hSa, ← hw]; let e : Nat -> Nat | 0 => dw2 | 1 => R0 | 2 => 2 * hF + dr + dw2 | 3 => hF | 4 => hZ | _ => YZ
                exact pexpr_eq_of_norm e (2 * (2 * pv 0 * pv 1 + pv 2 * (pv 3 + pv 4) + 2 * ((pv 5 + pv 3) * (pv 3 + pv 0) + pv 5 * pv 4)) + pv 1 * (2 * pv 3 + 2 * pv 4))
                  (4 * pv 0 * pv 1 + (pv 2 + pv 1) * (2 * pv 3 + 2 * pv 4) + ((2 * pv 5 + 2 * pv 3) * (2 * pv 3 + 2 * pv 0) + (2 * pv 5) * (2 * pv 4))) rfl
              have hR : 2 * (2 * dw2 * (5 * hZ) + 2 * hF * (2 * hF + 6 * hZ)) + R0 * (2 * hF + 2 * hZ) =
                        10 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) := by
                let e : Nat -> Nat | 0 => dw2 | 1 => hZ | 2 => hF | _ => R0
                exact pexpr_eq_of_norm e (2 * (2 * pv 0 * (5 * pv 1) + 2 * pv 2 * (2 * pv 2 + 6 * pv 1)) + pv 3 * (2 * pv 2 + 2 * pv 1))
                  (10 * pv 0 * (2 * pv 1) + (2 * pv 2) * (2 * (2 * pv 2) + 6 * (2 * pv 1)) + pv 3 * (2 * pv 2 + 2 * pv 1)) rfl
              rw [hL, hR]; exact hinst
            refine Nat.le_trans (add_le_add_left_p _ hdef_ub) ?_
            have hadd := add_le_add_p hbase (add_le_add_p (mul_le_mul_left_p (4 * dw2) h4hZ) (mul_le_mul_left_p (4 * hF) h4hZ))
            apply le_of_add_le_add_right_p (c := 4 * dw2 * (4 * hZ) + 4 * hF * (4 * hZ))
            let e : Nat -> Nat | 0 => dw2 | 1 => R0 | 2 => hZ | 3 => hF | 4 => (2 * hF + dr + dw2) * (hF + hZ) | 5 => dtot | 6 => (YZ + hF) * w2 + YZ * hZ | _ => Delta3
            have hL : 2 * dw2 * R0 + 6 * dw2 * hZ + 4 * hF * hZ + (2 * hF + dr + dw2) * (hF + hZ) + (2 * hF * dtot + 2 * ((YZ + hF) * w2 + YZ * hZ)) + (4 * dw2 * (4 * hZ) + 4 * hF * (4 * hZ)) =
                      ((2 * dw2 * R0 + (2 * hF + dr + dw2) * (hF + hZ) + 2 * ((YZ + hF) * w2 + YZ * hZ)) + (4 * dw2 * (4 * hZ) + 4 * hF * (4 * hZ))) + (6 * dw2 * hZ + 4 * hF * hZ + 2 * hF * dtot) :=
              pexpr_eq_of_norm e (2 * pv 0 * pv 1 + 6 * pv 0 * pv 2 + 4 * pv 3 * pv 2 + pv 4 + (2 * pv 3 * pv 5 + 2 * pv 6) + (4 * pv 0 * (4 * pv 2) + 4 * pv 3 * (4 * pv 2)))
                (((2 * pv 0 * pv 1 + pv 4 + 2 * pv 6) + (4 * pv 0 * (4 * pv 2) + 4 * pv 3 * (4 * pv 2))) + (6 * pv 0 * pv 2 + 4 * pv 3 * pv 2 + 2 * pv 3 * pv 5)) rfl
            rw [hL]; refine Nat.le_trans (add_le_add_right_p hadd _) ?_
            exact pexpr_le_of_norm e (((2 * pv 0 * (5 * pv 2) + 2 * pv 3 * (2 * pv 3 + 6 * pv 2)) + (4 * pv 0 * pv 7 + 4 * pv 3 * pv 7)) + (6 * pv 0 * pv 2 + 4 * pv 3 * pv 2 + 2 * pv 3 * pv 5))
              ((2 * pv 0 * (2 * pv 7 + 3 * pv 5) + 2 * pv 3 * (2 * pv 3 + pv 5 + 2 * pv 7)) + (4 * pv 0 * (4 * pv 2) + 4 * pv 3 * (4 * pv 2))) rfl

end TrevIuEffectiveQuarterTower
