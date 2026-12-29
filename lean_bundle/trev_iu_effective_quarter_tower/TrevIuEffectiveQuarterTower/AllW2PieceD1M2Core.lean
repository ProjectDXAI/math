-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Piece D1 Miracle 2 Lifting Core):
-- Shared Miracle 2 lifting engines (`w >= YZ` and `dw2 <= YZ`, `2*hF + w <= R0`) for BOTH Case 1 and Case 2.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceD1Miracle1

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Shared D1 Miracle 2 Lift (`YZ <= w`, `w <= dw2`, `2*hF + w <= R0`): ZERO `hcII` needed! -/
theorem Internal.pieceD1_m2_lift_ge
    {hF hZ x w dw2 R0 t dtot a Delta3 YZ dy dg dB def_t : Nat}
    (hhF : 1 <= hF) (hw_le : w <= dw2) (hR0_ge : 2 * hF + w <= R0)
    (hYZ_F : hF + dy = YZ) (ht : t <= hF + hZ) (hdef : def_t <= YZ * dtot + dg * dB)
    (hside2 : YZ * Delta3 + 2 * hF * YZ + dy * dtot <= YZ * (a + x) + 2 * YZ * hZ + hF * hZ)
    (hYZ_w : YZ <= w)
    (hpoly : YZ * hF * (3 * hZ + hF) + w * (2 * YZ * hZ + hF * hZ) + YZ * (dg * dB) <=
             YZ * hF * (2 * hF + 2 * Delta3) + w * (YZ * Delta3 + 2 * hF * YZ)) :
    hF * (2 * hZ + 2 * x + t) + def_t <= x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3) := by
  refine Nat.le_trans ?_ (add_le_add_right_p (add_le_add_left_p (x * R0) (mul_le_mul_right_p hw_le a)) _)
  have hYZ1 : 1 <= YZ := Nat.le_trans hhF (by rw [← hYZ_F]; exact le_add_right_p hF dy)
  apply le_of_mul_le_mul_left_p hYZ1
  have hdefE : def_t <= hF * dtot + (dy * dtot + dg * dB) := by
    refine Nat.le_trans hdef ?_; rw [← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dtot | _ => dg * dB
    exact pexpr_le_of_norm e ((pv 0 + pv 1) * pv 2 + pv 3) (pv 0 * pv 2 + (pv 1 * pv 2 + pv 3)) rfl
  have h1 : YZ * (hF * (2 * hZ + 2 * x + t) + def_t) <= YZ * hF * (3 * hZ + hF) + YZ * (2 * hF * x) + YZ * hF * dtot + YZ * (dy * dtot) + YZ * (dg * dB) := by
    have hA := add_le_add_p (mul_le_mul_left_p (YZ * hF) (add_le_add_left_p (2 * hZ + 2 * x) ht)) (mul_le_mul_left_p YZ hdefE)
    let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => hZ | 3 => x | 4 => t | 5 => def_t | 6 => dtot | 7 => dy * dtot | _ => dg * dB
    have hL : YZ * (hF * (2 * hZ + 2 * x + t) + def_t) = YZ * hF * (2 * hZ + 2 * x + t) + YZ * def_t :=
      pexpr_eq_of_norm e (pv 0 * (pv 1 * (2 * pv 2 + 2 * pv 3 + pv 4) + pv 5)) (pv 0 * pv 1 * (2 * pv 2 + 2 * pv 3 + pv 4) + pv 0 * pv 5) rfl
    have hR : YZ * hF * (2 * hZ + 2 * x + (hF + hZ)) + YZ * (hF * dtot + (dy * dtot + dg * dB)) =
              YZ * hF * (3 * hZ + hF) + YZ * (2 * hF * x) + YZ * hF * dtot + YZ * (dy * dtot) + YZ * (dg * dB) :=
      pexpr_eq_of_norm e (pv 0 * pv 1 * (2 * pv 2 + 2 * pv 3 + (pv 1 + pv 2)) + pv 0 * (pv 1 * pv 6 + (pv 7 + pv 8)))
        (pv 0 * pv 1 * (3 * pv 2 + pv 1) + pv 0 * (2 * pv 1 * pv 3) + pv 0 * pv 1 * pv 6 + pv 0 * pv 7 + pv 0 * pv 8) rfl
    rw [hL, ← hR]; exact hA
  have hxR0 : YZ * (2 * hF * x) + w * (YZ * x) <= YZ * (x * R0) := by
    have hA := mul_le_mul_left_p YZ (mul_le_mul_right_p hR0_ge x)
    let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => w | 3 => x | _ => R0
    have hL : YZ * (2 * hF * x) + w * (YZ * x) = YZ * ((2 * hF + w) * x) := pexpr_eq_of_norm e (pv 0 * (2 * pv 1 * pv 3) + pv 2 * (pv 0 * pv 3)) (pv 0 * ((2 * pv 1 + pv 2) * pv 3)) rfl
    rw [hL, Nat.mul_comm x R0]; exact hA
  apply le_of_add_le_add_right_p (c := w * (YZ * Delta3 + 2 * hF * YZ + dy * dtot) + w * (YZ * x) + w * (2 * YZ * hZ + hF * hZ))
  have htot := add_le_add_p (add_le_add_p hpoly (mul_le_mul_left_p w hside2)) (add_le_add_p hxR0 (mul_le_mul_right_p hYZ_w (dy * dtot)))
  refine Nat.le_trans (add_le_add_right_p h1 _) ?_
  have hL : (YZ * hF * (3 * hZ + hF) + YZ * (2 * hF * x) + YZ * hF * dtot + YZ * (dy * dtot) + YZ * (dg * dB)) + (w * (YZ * Delta3 + 2 * hF * YZ + dy * dtot) + w * (YZ * x) + w * (2 * YZ * hZ + hF * hZ)) =
            ((YZ * hF * (3 * hZ + hF) + w * (2 * YZ * hZ + hF * hZ) + YZ * (dg * dB) + w * (YZ * Delta3 + 2 * hF * YZ + dy * dtot)) + (YZ * (2 * hF * x) + w * (YZ * x) + YZ * (dy * dtot))) + YZ * hF * dtot := by
    let e : Nat -> Nat | 0 => YZ * hF * (3 * hZ + hF) | 1 => YZ * (2 * hF * x) | 2 => YZ * hF * dtot | 3 => YZ * (dy * dtot) | 4 => YZ * (dg * dB) | 5 => w * (YZ * Delta3 + 2 * hF * YZ + dy * dtot) | 6 => w * (YZ * x) | _ => w * (2 * YZ * hZ + hF * hZ)
    exact pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2 + pv 3 + pv 4) + (pv 5 + pv 6 + pv 7)) (((pv 0 + pv 7 + pv 4 + pv 5) + (pv 1 + pv 6 + pv 3)) + pv 2) rfl
  have hR : ((YZ * hF * (2 * hF + 2 * Delta3) + w * (YZ * Delta3 + 2 * hF * YZ) + w * (YZ * (a + x) + 2 * YZ * hZ + hF * hZ)) + (YZ * (x * R0) + w * (dy * dtot))) + YZ * hF * dtot =
            YZ * (x * R0 + w * a + hF * (2 * hF + dtot + 2 * Delta3)) + (w * (YZ * Delta3 + 2 * hF * YZ + dy * dtot) + w * (YZ * x) + w * (2 * YZ * hZ + hF * hZ)) := by
    let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => Delta3 | 3 => w | 4 => a | 5 => x | 6 => hZ | 7 => R0 | 8 => dy * dtot | _ => dtot
    exact pexpr_eq_of_norm e (((pv 0 * pv 1 * (2 * pv 1 + 2 * pv 2) + pv 3 * (pv 0 * pv 2 + 2 * pv 1 * pv 0) + pv 3 * (pv 0 * (pv 4 + pv 5) + 2 * pv 0 * pv 6 + pv 1 * pv 6)) + (pv 0 * (pv 5 * pv 7) + pv 3 * pv 8)) + pv 0 * pv 1 * pv 9)
      (pv 0 * (pv 5 * pv 7 + pv 3 * pv 4 + pv 1 * (2 * pv 1 + pv 9 + 2 * pv 2)) + (pv 3 * (pv 0 * pv 2 + 2 * pv 1 * pv 0 + pv 8) + pv 3 * (pv 0 * pv 5) + pv 3 * (2 * pv 0 * pv 6 + pv 1 * pv 6))) rfl
  rw [hL, ← hR]; exact add_le_add_right_p htot (YZ * hF * dtot)

/-- Shared D1 Miracle 2 Lift (`dw2 + q = YZ`, `2*hF + dw2 <= R0`, `hcII`). -/
theorem Internal.pieceD1_m2_lift_le
    {hF hZ x w2 dw2 q R0 t dtot a Delta3 YZ dy dg dB def_t : Nat}
    (hhF : 1 <= hF) (hq : dw2 + q = YZ) (hR0_ge : 2 * hF + dw2 <= R0)
    (hYZ_F : hF + dy = YZ) (ht : t <= hF + hZ) (hdef : def_t <= YZ * dtot + dg * dB)
    (hside2 : YZ * Delta3 + 2 * hF * YZ + dy * dtot <= YZ * (a + x) + 2 * YZ * hZ + hF * hZ)
    (hcII : dy * dtot <= (YZ + hF) * w2)
    (hpoly : YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + YZ * (dg * dB) <=
             YZ * hF * (2 * hF + 2 * Delta3) + dw2 * (YZ * Delta3 + 2 * hF * YZ)) :
    hF * (2 * hZ + 2 * x + t) + def_t <= x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3) := by
  have hYZ1 : 1 <= YZ := Nat.le_trans hhF (by rw [← hYZ_F]; exact le_add_right_p hF dy)
  apply le_of_mul_le_mul_left_p hYZ1
  have hdefE : def_t <= hF * dtot + (dy * dtot + dg * dB) := by
    refine Nat.le_trans hdef ?_; rw [← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dtot | _ => dg * dB
    exact pexpr_le_of_norm e ((pv 0 + pv 1) * pv 2 + pv 3) (pv 0 * pv 2 + (pv 1 * pv 2 + pv 3)) rfl
  have h1 : YZ * (hF * (2 * hZ + 2 * x + t) + def_t) <= YZ * hF * (3 * hZ + hF) + YZ * (2 * hF * x) + YZ * hF * dtot + dw2 * (dy * dtot) + q * ((YZ + hF) * w2) + YZ * (dg * dB) := by
    have hA := add_le_add_p (mul_le_mul_left_p (YZ * hF) (add_le_add_left_p (2 * hZ + 2 * x) ht)) (mul_le_mul_left_p YZ hdefE)
    have hq_dt : YZ * (dy * dtot) <= dw2 * (dy * dtot) + q * ((YZ + hF) * w2) := by
      have hE : YZ * (dy * dtot) = dw2 * (dy * dtot) + q * (dy * dtot) := by rw [← hq, right_distrib_p]
      rw [hE]; exact add_le_add_left_p _ (mul_le_mul_left_p q hcII)
    let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => hZ | 3 => x | 4 => t | 5 => def_t | 6 => dtot | 7 => dy * dtot | _ => dg * dB
    have hL : YZ * (hF * (2 * hZ + 2 * x + t) + def_t) = YZ * hF * (2 * hZ + 2 * x + t) + YZ * def_t :=
      pexpr_eq_of_norm e (pv 0 * (pv 1 * (2 * pv 2 + 2 * pv 3 + pv 4) + pv 5)) (pv 0 * pv 1 * (2 * pv 2 + 2 * pv 3 + pv 4) + pv 0 * pv 5) rfl
    have hM : YZ * hF * (2 * hZ + 2 * x + (hF + hZ)) + YZ * (hF * dtot + (dy * dtot + dg * dB)) =
              (YZ * hF * (3 * hZ + hF) + YZ * (2 * hF * x) + YZ * hF * dtot + YZ * (dg * dB)) + YZ * (dy * dtot) :=
      pexpr_eq_of_norm e (pv 0 * pv 1 * (2 * pv 2 + 2 * pv 3 + (pv 1 + pv 2)) + pv 0 * (pv 1 * pv 6 + (pv 7 + pv 8)))
        ((pv 0 * pv 1 * (3 * pv 2 + pv 1) + pv 0 * (2 * pv 1 * pv 3) + pv 0 * pv 1 * pv 6 + pv 0 * pv 8) + pv 0 * pv 7) rfl
    rw [hL]; refine Nat.le_trans hA (by rw [hM]; refine Nat.le_trans (add_le_add_left_p _ hq_dt) ?_; let e2 : Nat -> Nat | 0 => YZ * hF * (3 * hZ + hF) | 1 => YZ * (2 * hF * x) | 2 => YZ * hF * dtot | 3 => YZ * (dg * dB) | 4 => dw2 * (dy * dtot) | _ => q * ((YZ + hF) * w2); exact pexpr_le_of_norm e2 ((pv 0 + pv 1 + pv 2 + pv 3) + (pv 4 + pv 5)) (pv 0 + pv 1 + pv 2 + pv 4 + pv 5 + pv 3) rfl)
  have hxR0 : YZ * (2 * hF * x) + dw2 * (YZ * x) <= YZ * (x * R0) := by
    have hA := mul_le_mul_left_p YZ (mul_le_mul_right_p hR0_ge x)
    let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => dw2 | 3 => x | _ => R0
    have hL : YZ * (2 * hF * x) + dw2 * (YZ * x) = YZ * ((2 * hF + dw2) * x) := pexpr_eq_of_norm e (pv 0 * (2 * pv 1 * pv 3) + pv 2 * (pv 0 * pv 3)) (pv 0 * ((2 * pv 1 + pv 2) * pv 3)) rfl
    rw [hL, Nat.mul_comm x R0]; exact hA
  apply le_of_add_le_add_right_p (c := dw2 * (YZ * Delta3 + 2 * hF * YZ + dy * dtot) + dw2 * (YZ * x) + dw2 * (2 * YZ * hZ + hF * hZ))
  have htot := add_le_add_p (add_le_add_p hpoly (mul_le_mul_left_p dw2 hside2)) hxR0
  refine Nat.le_trans (add_le_add_right_p h1 _) ?_
  have hL : (YZ * hF * (3 * hZ + hF) + YZ * (2 * hF * x) + YZ * hF * dtot + dw2 * (dy * dtot) + q * ((YZ + hF) * w2) + YZ * (dg * dB)) + (dw2 * (YZ * Delta3 + 2 * hF * YZ + dy * dtot) + dw2 * (YZ * x) + dw2 * (2 * YZ * hZ + hF * hZ)) =
            ((YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + YZ * (dg * dB) + dw2 * (YZ * Delta3 + 2 * hF * YZ + dy * dtot)) + (YZ * (2 * hF * x) + dw2 * (YZ * x))) + (YZ * hF * dtot + dw2 * (dy * dtot)) := by
    let e : Nat -> Nat | 0 => YZ * hF * (3 * hZ + hF) | 1 => YZ * (2 * hF * x) | 2 => YZ * hF * dtot | 3 => dw2 * (dy * dtot) | 4 => q * ((YZ + hF) * w2) | 5 => YZ * (dg * dB) | 6 => dw2 * (YZ * Delta3 + 2 * hF * YZ + dy * dtot) | 7 => dw2 * (YZ * x) | _ => dw2 * (2 * YZ * hZ + hF * hZ)
    exact pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2 + pv 3 + pv 4 + pv 5) + (pv 6 + pv 7 + pv 8)) (((pv 0 + pv 8 + pv 4 + pv 5 + pv 6) + (pv 1 + pv 7)) + (pv 2 + pv 3)) rfl
  have hR : ((YZ * hF * (2 * hF + 2 * Delta3) + dw2 * (YZ * Delta3 + 2 * hF * YZ) + dw2 * (YZ * (a + x) + 2 * YZ * hZ + hF * hZ)) + YZ * (x * R0)) + (YZ * hF * dtot + dw2 * (dy * dtot)) =
            YZ * (x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3)) + (dw2 * (YZ * Delta3 + 2 * hF * YZ + dy * dtot) + dw2 * (YZ * x) + dw2 * (2 * YZ * hZ + hF * hZ)) := by
    let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => Delta3 | 3 => dw2 | 4 => a | 5 => x | 6 => hZ | 7 => R0 | 8 => dy * dtot | _ => dtot
    exact pexpr_eq_of_norm e (((pv 0 * pv 1 * (2 * pv 1 + 2 * pv 2) + pv 3 * (pv 0 * pv 2 + 2 * pv 1 * pv 0) + pv 3 * (pv 0 * (pv 4 + pv 5) + 2 * pv 0 * pv 6 + pv 1 * pv 6)) + pv 0 * (pv 5 * pv 7)) + (pv 0 * pv 1 * pv 9 + pv 3 * pv 8))
      (pv 0 * (pv 5 * pv 7 + pv 3 * pv 4 + pv 1 * (2 * pv 1 + pv 9 + 2 * pv 2)) + (pv 3 * (pv 0 * pv 2 + 2 * pv 1 * pv 0 + pv 8) + pv 3 * (pv 0 * pv 5) + pv 3 * (2 * pv 0 * pv 6 + pv 1 * pv 6))) rfl
  rw [hL, ← hR]; exact add_le_add_right_p htot _

end TrevIuEffectiveQuarterTower
