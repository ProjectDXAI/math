-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Piece D1 Case 1 `0 <= dw2 <= YZ`, `Delta3 = 3*hZ` Helper):
-- Proves the `0 <= dw2 <= YZ` Case 1 `k0 = 3` base inequality at `Delta3 = 3*hZ` for ALL `hF, dy, dg >= 0`.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceD1C1Core

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def p1_YZ : PExpr := pv 0 + pv 1
private def p1_hZ : PExpr := p1_YZ + pv 2
private def p1_F3L : PExpr := p1_YZ * (3 * pv 2 * pv 1)
private def p1_F3R : PExpr := p1_YZ * (pv 2 * pv 2 + 2 * pv 0 * p1_YZ)
private def p1_s3 : PExpr := pv 2 * pv 1 + pv 1 * pv 0 + 2 * pv 0 * pv 0

private theorem d1_c1_f3_exact : polyLe
    (normExpr ((p1_YZ * pv 0 * (3 * p1_hZ + pv 0) + pv 3 * (2 * p1_YZ * p1_hZ + pv 0 * p1_hZ) + p1_YZ * ((p1_YZ + pv 0) * (pv 0 + pv 3)) + p1_YZ * pv 2 * (3 * p1_hZ)) + (p1_F3R + pv 3 * p1_s3)))
    (normExpr ((p1_YZ * pv 0 * (2 * pv 0 + 2 * (3 * p1_hZ)) + pv 3 * (p1_YZ * (3 * p1_hZ) + 2 * pv 0 * p1_YZ) + 4 * p1_YZ * pv 2 * pv 2 + pv 3 * ((p1_YZ + pv 0) * (pv 0 + pv 3))) + p1_F3L)) = true := rfl

private theorem d1_c1_f3_small : polyLe
    (normExpr (2 * pv 0 * (3 * pv 2 * pv 1) + 4 * pv 0 * pv 0 * p1_YZ + 2 * pv 0 * (pv 2 * pv 2 + pv 1 * pv 1)))
    (normExpr (2 * pv 0 * (pv 2 * pv 2 + 2 * pv 0 * p1_YZ) + pv 1 * (p1_hZ * p1_hZ) + 2 * pv 0 * (2 * pv 2 * pv 1))) = true := rfl

private def sos3_sq : PExpr :=
  pv 0 * pv 0 * pv 1 * (9 * pv 2 * pv 2 + 4 * pv 0 * pv 0) +
  pv 0 * pv 1 * pv 1 * (4 * pv 2 * pv 2 + 16 * pv 0 * pv 0) +
  pv 0 * pv 1 * pv 1 * (pv 2 * pv 2 + 9 * pv 0 * pv 0) +
  2 * pv 1 * pv 1 * pv 1 * (pv 2 * pv 2 + 4 * pv 0 * pv 0)
private def sos3_mid : PExpr :=
  pv 0 * pv 0 * pv 1 * (12 * pv 2 * pv 0) +
  pv 0 * pv 1 * pv 1 * (16 * pv 2 * pv 0) +
  pv 0 * pv 1 * pv 1 * (6 * pv 2 * pv 0) +
  2 * pv 1 * pv 1 * pv 1 * (4 * pv 2 * pv 0)
private theorem d1_c1_f3_combo : polyLe
    (normExpr (4 * pv 0 * p1_YZ * p1_F3L + (4 * pv 0 * pv 0 * p1_YZ) * p1_s3 + sos3_sq))
    (normExpr (4 * pv 0 * p1_YZ * p1_F3R + (pv 1 * (p1_hZ * p1_hZ)) * p1_s3 + sos3_mid)) = true := rfl

/-- Proves the `0 <= dw2 <= YZ` Case 1 `k0 = 3` base inequality at `Delta3 = 3*hZ` (ALL `hF, dy, dg >= 0`). -/
theorem Internal.pieceD1_c1_le_at3
    {hF hZ w2 dw2 q YZ dy dg : Nat}
    (hhF : 1 <= hF) (hw : hF + dw2 = w2) (hq : dw2 + q = YZ) (hYZ : hF + dy = YZ) (hdg : YZ + dg = hZ)
    (hP3b : dy * (hZ * hZ) <= 4 * hF * YZ * w2) :
    YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + YZ * dg * (3 * hZ) <=
    YZ * hF * (2 * hF + 2 * (3 * hZ)) + dw2 * (YZ * (3 * hZ) + 2 * hF * YZ) + 4 * YZ * dg * dg := by
  have hYZ1 : 1 <= YZ := Nat.le_trans hhF (by rw [← hYZ]; exact le_add_right_p hF dy)
  let s3 := dg * dy + dy * hF + 2 * hF * hF
  have hF3_red : YZ * (3 * dg * dy) <= YZ * (dg * dg + 2 * hF * YZ) + dw2 * s3 ->
      YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + YZ * dg * (3 * hZ) <=
      YZ * hF * (2 * hF + 2 * (3 * hZ)) + dw2 * (YZ * (3 * hZ) + 2 * hF * YZ) + 4 * YZ * dg * dg := fun hF3 => by
    apply le_of_add_le_add_right_p (c := dw2 * ((YZ + hF) * w2))
    apply le_of_add_le_add_right_p (c := YZ * (dg * dg + 2 * hF * YZ) + dw2 * s3)
    have hL : YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + YZ * dg * (3 * hZ) + dw2 * ((YZ + hF) * w2) =
              YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + YZ * ((YZ + hF) * w2) + YZ * dg * (3 * hZ) := by
      have hqw : q * ((YZ + hF) * w2) + dw2 * ((YZ + hF) * w2) = YZ * ((YZ + hF) * w2) := by rw [← right_distrib_p, Nat.add_comm q dw2, hq]
      let e : Nat -> Nat | 0 => YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) | 1 => q * ((YZ + hF) * w2) | 2 => YZ * dg * (3 * hZ) | _ => dw2 * ((YZ + hF) * w2)
      have hB : YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + YZ * dg * (3 * hZ) + dw2 * ((YZ + hF) * w2) =
                YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + (q * ((YZ + hF) * w2) + dw2 * ((YZ + hF) * w2)) + YZ * dg * (3 * hZ) :=
        pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2) + pv 3) (pv 0 + (pv 1 + pv 3) + pv 2) rfl
      rw [hB, hqw]
    rw [hL]; have hstep : (YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + YZ * ((YZ + hF) * w2) + YZ * dg * (3 * hZ)) + (YZ * (dg * dg + 2 * hF * YZ) + dw2 * s3) <=
                          (YZ * hF * (2 * hF + 2 * (3 * hZ)) + dw2 * (YZ * (3 * hZ) + 2 * hF * YZ) + 4 * YZ * dg * dg + dw2 * ((YZ + hF) * w2)) + YZ * (3 * dg * dy) := by
      dsimp only [s3]; rw [← hw, ← hdg, ← hYZ]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dg | _ => dw2
      exact pexpr_le_of_norm e _ _ d1_c1_f3_exact
    exact Nat.le_trans hstep (add_le_add_left_p _ hF3)
  apply hF3_red
  cases Nat.le_total (dy * (hZ * hZ)) (4 * hF * hF * YZ) with
  | inl hsm =>
      refine Nat.le_trans ?_ (le_add_right_p _ _)
      refine mul_le_mul_left_p YZ ?_
      have h2hF : 1 <= 2 * hF := Nat.le_trans hhF (by let e : Nat -> Nat | _ => hF; exact pexpr_le_of_norm e (pv 0) (2 * pv 0) rfl)
      apply le_of_mul_le_mul_left_p h2hF
      apply le_of_add_le_add_right_p (c := 4 * hF * hF * YZ + 2 * hF * (dg * dg + dy * dy))
      have hstep : 2 * hF * (3 * dg * dy) + 4 * hF * hF * YZ + 2 * hF * (dg * dg + dy * dy) <=
                   2 * hF * (dg * dg + 2 * hF * YZ) + dy * (hZ * hZ) + 2 * hF * (2 * dg * dy) := by
        rw [← hdg, ← hYZ]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_le_of_norm e _ _ d1_c1_f3_small
      have hadd := add_le_add_p hsm (mul_le_mul_left_p (2 * hF) (am_gm_c1 dg dy))
      rw [← Nat.add_assoc]; refine Nat.le_trans hstep (by rw [Nat.add_assoc]; exact add_le_add_left_p _ hadd)
  | inr hbig =>
      have h4FYZ : 1 <= 4 * hF * YZ := Nat.le_trans hhF (by
        have h1 : hF <= 4 * hF := by let e : Nat -> Nat | _ => hF; exact pexpr_le_of_norm e (pv 0) (4 * pv 0) rfl
        have h2 := mul_le_mul_left_p (4 * hF) hYZ1; rw [Nat.mul_one] at h2; exact Nat.le_trans h1 h2)
      apply le_of_mul_le_mul_left_p h4FYZ
      have hP3b_w : dy * (hZ * hZ) <= 4 * hF * hF * YZ + 4 * hF * YZ * dw2 := by
        rw [← hw] at hP3b; let e : Nat -> Nat | 0 => hF | 1 => YZ | _ => dw2
        have hR : 4 * hF * YZ * (hF + dw2) = 4 * hF * hF * YZ + 4 * hF * YZ * dw2 := pexpr_eq_of_norm e (4 * pv 0 * pv 1 * (pv 0 + pv 2)) (4 * pv 0 * pv 0 * pv 1 + 4 * pv 0 * pv 1 * pv 2) rfl
        rw [← hR]; exact hP3b
      have hsq : hF * hF * dy * (12 * dg * hF) + hF * dy * dy * (16 * dg * hF) + hF * dy * dy * (6 * dg * hF) + 2 * dy * dy * dy * (4 * dg * hF) <=
                 hF * hF * dy * (9 * dg * dg + 4 * hF * hF) + hF * dy * dy * (4 * dg * dg + 16 * hF * hF) + hF * dy * dy * (dg * dg + 9 * hF * hF) + 2 * dy * dy * dy * (dg * dg + 4 * hF * hF) := by
        have h1 : 12 * dg * hF <= 9 * dg * dg + 4 * hF * hF := am_gm_scaled 3 2 dg hF
        have h2 : 16 * dg * hF <= 4 * dg * dg + 16 * hF * hF := am_gm_scaled 2 4 dg hF
        have h3 : 6 * dg * hF <= dg * dg + 9 * hF * hF := by have h := am_gm_scaled 1 3 dg hF; rw [Nat.one_mul] at h; exact h
        have h4 : 4 * dg * hF <= dg * dg + 4 * hF * hF := by have h := am_gm_scaled 1 2 dg hF; rw [Nat.one_mul] at h; exact h
        exact add_le_add_p (add_le_add_p (add_le_add_p (mul_le_mul_left_p _ h1) (mul_le_mul_left_p _ h2)) (mul_le_mul_left_p _ h3)) (mul_le_mul_left_p _ h4)
      apply le_of_add_le_add_right_p (c := (4 * hF * hF * YZ) * s3 + (hF * hF * dy * (9 * dg * dg + 4 * hF * hF) + hF * dy * dy * (4 * dg * dg + 16 * hF * hF) + hF * dy * dy * (dg * dg + 9 * hF * hF) + 2 * dy * dy * dy * (dg * dg + 4 * hF * hF)))
      have hstep : 4 * hF * YZ * (YZ * (3 * dg * dy)) + (4 * hF * hF * YZ) * s3 + (hF * hF * dy * (9 * dg * dg + 4 * hF * hF) + hF * dy * dy * (4 * dg * dg + 16 * hF * hF) + hF * dy * dy * (dg * dg + 9 * hF * hF) + 2 * dy * dy * dy * (dg * dg + 4 * hF * hF)) <=
                   4 * hF * YZ * (YZ * (dg * dg + 2 * hF * YZ)) + (dy * (hZ * hZ)) * s3 + (hF * hF * dy * (12 * dg * hF) + hF * dy * dy * (16 * dg * hF) + hF * dy * dy * (6 * dg * hF) + 2 * dy * dy * dy * (4 * dg * hF)) := by
        dsimp only [s3]; rw [← hdg, ← hYZ]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_le_of_norm e _ _ d1_c1_f3_combo
      have hadd := add_le_add_p (mul_le_mul_right_p hP3b_w s3) hsq
      rw [← Nat.add_assoc]; refine Nat.le_trans hstep ?_; rw [Nat.add_assoc]
      refine Nat.le_trans (add_le_add_left_p _ hadd) ?_
      have hR_eq : 4 * hF * YZ * (YZ * (dg * dg + 2 * hF * YZ)) + ((4 * hF * hF * YZ + 4 * hF * YZ * dw2) * s3 + (hF * hF * dy * (9 * dg * dg + 4 * hF * hF) + hF * dy * dy * (4 * dg * dg + 16 * hF * hF) + hF * dy * dy * (dg * dg + 9 * hF * hF) + 2 * dy * dy * dy * (dg * dg + 4 * hF * hF))) =
                   4 * hF * YZ * (YZ * (dg * dg + 2 * hF * YZ) + dw2 * s3) + ((4 * hF * hF * YZ) * s3 + (hF * hF * dy * (9 * dg * dg + 4 * hF * hF) + hF * dy * dy * (4 * dg * dg + 16 * hF * hF) + hF * dy * dy * (dg * dg + 9 * hF * hF) + 2 * dy * dy * dy * (dg * dg + 4 * hF * hF))) := by
        let e : Nat -> Nat | 0 => 4 * hF * YZ | 1 => YZ * (dg * dg + 2 * hF * YZ) | 2 => 4 * hF * hF * YZ | 3 => dw2 | 4 => s3 | _ => hF * hF * dy * (9 * dg * dg + 4 * hF * hF) + hF * dy * dy * (4 * dg * dg + 16 * hF * hF) + hF * dy * dy * (dg * dg + 9 * hF * hF) + 2 * dy * dy * dy * (dg * dg + 4 * hF * hF)
        exact pexpr_eq_of_norm e (pv 0 * pv 1 + ((pv 2 + pv 0 * pv 3) * pv 4 + pv 5)) (pv 0 * (pv 1 + pv 3 * pv 4) + (pv 2 * pv 4 + pv 5)) rfl
      rw [hR_eq]; exact Nat.le.refl

end TrevIuEffectiveQuarterTower
