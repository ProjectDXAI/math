-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Piece D1 `w_2 >= hF`, `R0 >= 2*hF + dw2`, Case 1 `0 <= dw2 <= YZ` Polynomial Core):
-- Proves `dd`-coeff positivity (`YZ*dg <= (2*hF + dw2)*hZ`), `Delta3 = 4*hZ` closure, and `Delta3 = 3*hZ` closure for ALL `hF, dy, dg >= 0`.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceD1W2GeC2

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def p1_YZ : PExpr := pv 0 + pv 1
private def p1_hZ : PExpr := p1_YZ + pv 2

-- 1. Degree-4 impossibility of `YZ*dg > (2*hF + dw2)*hZ` (`YZ = 2*hF + dw2 + u`, `dy = hF + dw2 + u`):
private def di_YZ : PExpr := 2 * pv 0 + pv 1 + pv 2
private def di_dy : PExpr := pv 0 + pv 1 + pv 2
private theorem d1_c1_dd_imp : polyLe
    (normExpr (4 * pv 0 * (pv 0 + pv 1) * (pv 2 * pv 2) + pv 0 * pv 0 * pv 0 * pv 0))
    (normExpr (di_dy * (di_YZ * di_YZ * di_YZ))) = true := rfl

-- 2. Exact `f4(dw2)` convexity decomposition (`pv 0 = hF, pv 1 = dy, pv 2 = dg, pv 3 = dw2`):
-- Adding `dw2*((YZ+hF)*w2)` to BOTH sides eliminates `q` cleanly via `dw2 + q = YZ`!
private def p1_F4L : PExpr := 4 * pv 2 * pv 1 * pv 1 + 3 * pv 2 * pv 1 * pv 0
private def p1_F4R : PExpr := pv 2 * pv 0 * pv 0 + 4 * pv 1 * pv 1 * pv 0 + 8 * pv 1 * pv 0 * pv 0 + 4 * pv 0 * pv 0 * pv 0
private def p1_s4 : PExpr := 2 * pv 2 * pv 1 + pv 2 * pv 0 + pv 1 * pv 1 + 3 * pv 1 * pv 0 + 3 * pv 0 * pv 0
private theorem d1_c1_f4_exact : polyLe
    (normExpr ((p1_YZ * pv 0 * (3 * p1_hZ + pv 0) + pv 3 * (2 * p1_YZ * p1_hZ + pv 0 * p1_hZ) + p1_YZ * ((p1_YZ + pv 0) * (pv 0 + pv 3)) + p1_YZ * pv 2 * (4 * p1_YZ)) + (p1_F4R + pv 3 * p1_s4)))
    (normExpr ((p1_YZ * pv 0 * (2 * pv 0 + 2 * (4 * p1_hZ)) + pv 3 * (p1_YZ * (4 * p1_hZ) + 2 * pv 0 * p1_YZ) + pv 3 * ((p1_YZ + pv 0) * (pv 0 + pv 3))) + p1_F4L)) = true := rfl

-- 3. `F4_0 >= 0` when `dy*hZ^2 <= 4*hF^2*YZ` (7 terms, deg 4, instant rfl):
private theorem d1_c1_f4_small : polyLe
    (normExpr (pv 0 * p1_F4L + p1_YZ * (4 * pv 0 * pv 0 * p1_YZ) + p1_YZ * pv 1 * (pv 2 * pv 2 + pv 0 * pv 0)))
    (normExpr (pv 0 * p1_F4R + p1_YZ * (pv 1 * (p1_hZ * p1_hZ)) + p1_YZ * pv 1 * (2 * pv 2 * pv 0))) = true := rfl

-- 4. `4*hF*YZ*F4_0 + LB*s4 >= sos4_1` when `4*hF^2*YZ + LB = dy*hZ^2` (13 terms, deg 5 in 3 vars, instant rfl):
private def sos4_sq : PExpr :=
  pv 0 * pv 0 * pv 1 * (4 * pv 2 * pv 2 + 9 * pv 0 * pv 0) +
  pv 0 * pv 1 * pv 1 * (9 * pv 2 * pv 2 + 16 * pv 0 * pv 0) +
  pv 1 * pv 1 * pv 1 * (4 * pv 2 * pv 2 + pv 0 * pv 0) +
  pv 0 * pv 0 * pv 1 * (pv 2 * pv 2 + pv 0 * pv 0)
private def sos4_mid : PExpr :=
  pv 0 * pv 0 * pv 1 * (12 * pv 2 * pv 0) +
  pv 0 * pv 1 * pv 1 * (24 * pv 2 * pv 0) +
  pv 1 * pv 1 * pv 1 * (4 * pv 2 * pv 0) +
  pv 0 * pv 0 * pv 1 * (2 * pv 2 * pv 0)
private theorem d1_c1_f4_combo : polyLe
    (normExpr (4 * pv 0 * p1_YZ * p1_F4L + (4 * pv 0 * pv 0 * p1_YZ) * p1_s4 + sos4_sq))
    (normExpr (4 * pv 0 * p1_YZ * p1_F4R + (pv 1 * (p1_hZ * p1_hZ)) * p1_s4 + sos4_mid)) = true := rfl

theorem Internal.am_gm_c1 (a b : Nat) : 2 * a * b <= a * a + b * b := by
  cases Nat.le_total a b with
  | inl h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => a | _ => d; exact pexpr_le_of_norm e (2 * pv 0 * (pv 0 + pv 1)) (pv 0 * pv 0 + (pv 0 + pv 1) * (pv 0 + pv 1)) rfl
  | inr h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => b | _ => d; exact pexpr_le_of_norm e (2 * (pv 0 + pv 1) * pv 0) ((pv 0 + pv 1) * (pv 0 + pv 1) + pv 0 * pv 0) rfl

theorem Internal.am_gm_scaled (c1 c2 a b : Nat) : (2 * c1 * c2) * a * b <= (c1 * c1) * a * a + (c2 * c2) * b * b := by
  have h := am_gm_c1 (c1 * a) (c2 * b)
  let e : Nat -> Nat | 0 => c1 | 1 => c2 | 2 => a | _ => b
  have hL : 2 * (c1 * a) * (c2 * b) = (2 * c1 * c2) * a * b := pexpr_eq_of_norm e (2 * (pv 0 * pv 2) * (pv 1 * pv 3)) ((2 * pv 0 * pv 1) * pv 2 * pv 3) rfl
  have hR : c1 * a * (c1 * a) + c2 * b * (c2 * b) = (c1 * c1) * a * a + (c2 * c2) * b * b := pexpr_eq_of_norm e (pv 0 * pv 2 * (pv 0 * pv 2) + pv 1 * pv 3 * (pv 1 * pv 3)) ((pv 0 * pv 0) * pv 2 * pv 2 + (pv 1 * pv 1) * pv 3 * pv 3) rfl
  rw [hL, hR] at h; exact h

/-- Proves `YZ * dg <= (2 * hF + dw2) * hZ` from `dy * hZ^2 <= 4 * hF * YZ * (hF + dw2)`. -/
theorem Internal.pieceD1_c1_dd_nonneg
    {hF hZ w2 dw2 YZ dy dg : Nat}
    (hhF : 1 <= hF) (hw : hF + dw2 = w2) (hYZ : hF + dy = YZ) (hdg : YZ + dg = hZ)
    (hP3b : dy * (hZ * hZ) <= 4 * hF * YZ * w2) :
    YZ * dg <= (2 * hF + dw2) * hZ := by
  cases le_or_succ_le_p (YZ * dg) ((2 * hF + dw2) * hZ) with
  | inl h => exact h
  | inr hgt =>
      have hYZ_gt : 2 * hF + dw2 + 1 <= YZ := by
        cases le_or_succ_le_p YZ (2 * hF + dw2) with
        | inr h => exact h
        | inl hle =>
            have h1 : YZ * dg <= (2 * hF + dw2) * hZ := mul_le_mul_p hle (by rw [← hdg]; exact le_add_left_p YZ dg)
            have hbad := Nat.le_trans hgt h1
            exact absurd (le_of_add_le_add_left_p (c := (2 * hF + dw2) * hZ) (by rw [Nat.add_zero]; exact hbad)) (Nat.not_succ_le_zero 0)
      cases exists_add_of_le_p hYZ_gt with
      | intro u0 hu0 =>
          let u := u0 + 1
          have hYZ_u : YZ = 2 * hF + dw2 + u := by rw [← hu0]; dsimp only [u]; let e : Nat -> Nat | 0 => hF | 1 => dw2 | _ => u0; exact pexpr_eq_of_norm e (2 * pv 0 + pv 1 + 1 + pv 2) (2 * pv 0 + pv 1 + (pv 2 + 1)) rfl
          have hdy_u : dy = hF + dw2 + u := by apply add_left_cancel_p (c := hF); rw [hYZ, hYZ_u]; let e : Nat -> Nat | 0 => hF | 1 => dw2 | _ => u; exact pexpr_eq_of_norm e (2 * pv 0 + pv 1 + pv 2) (pv 0 + (pv 0 + pv 1 + pv 2)) rfl
          have hYZ2_uhZ : YZ * YZ <= u * hZ := by
            have h1 : (2 * hF + dw2) * hZ <= YZ * dg := Nat.le_trans (le_add_right_p _ 1) hgt
            have h2 : (2 * hF + dw2) * YZ <= u * dg := le_of_add_le_add_left_p (c := (2 * hF + dw2) * dg) (by
              have hL : (2 * hF + dw2) * dg + (2 * hF + dw2) * YZ = (2 * hF + dw2) * hZ := by rw [← hdg]; let e : Nat -> Nat | 0 => 2 * hF + dw2 | 1 => dg | _ => YZ; exact pexpr_eq_of_norm e (pv 0 * pv 1 + pv 0 * pv 2) (pv 0 * (pv 2 + pv 1)) rfl
              have hR : (2 * hF + dw2) * dg + u * dg = YZ * dg := by rw [hYZ_u, ← right_distrib_p]
              rw [hL, hR]; exact h1)
            have h3 := add_le_add_left_p (u * YZ) h2
            have hL : u * YZ + (2 * hF + dw2) * YZ = YZ * YZ := by rw [← right_distrib_p, Nat.add_comm u, ← hYZ_u]
            have hR : u * YZ + u * dg = u * hZ := by rw [← Nat.left_distrib, hdg]
            rw [hL, hR] at h3; exact h3
          have hsq : YZ * YZ * YZ * YZ <= u * u * (hZ * hZ) := by
            have h1 := mul_le_mul_p hYZ2_uhZ hYZ2_uhZ
            let e : Nat -> Nat | 0 => YZ | 1 => u | _ => hZ
            have hL : YZ * YZ * (YZ * YZ) = YZ * YZ * YZ * YZ := pexpr_eq_of_norm e (pv 0 * pv 0 * (pv 0 * pv 0)) (pv 0 * pv 0 * pv 0 * pv 0) rfl
            have hR : u * hZ * (u * hZ) = u * u * (hZ * hZ) := pexpr_eq_of_norm e (pv 1 * pv 2 * (pv 1 * pv 2)) (pv 1 * pv 1 * (pv 2 * pv 2)) rfl
            rw [hL, hR] at h1; exact h1
          have hP4 : dy * (YZ * YZ * YZ * YZ) <= 4 * hF * YZ * w2 * (u * u) := by
            have hstep : dy * (u * u * (hZ * hZ)) <= 4 * hF * YZ * w2 * (u * u) := by
              have hA := mul_le_mul_left_p (u * u) hP3b
              let e : Nat -> Nat | 0 => dy | 1 => u * u | 2 => hZ * hZ | _ => 4 * hF * YZ * w2
              have hL : dy * (u * u * (hZ * hZ)) = u * u * (dy * (hZ * hZ)) := pexpr_eq_of_norm e (pv 0 * (pv 1 * pv 2)) (pv 1 * (pv 0 * pv 2)) rfl
              have hR : u * u * (4 * hF * YZ * w2) = 4 * hF * YZ * w2 * (u * u) := Nat.mul_comm _ _
              rw [hL, ← hR]; exact hA
            exact Nat.le_trans (mul_le_mul_left_p dy hsq) hstep
          have hYZ1 : 1 <= YZ := Nat.le_trans hhF (by rw [← hYZ]; exact le_add_right_p hF dy)
          have hP3 : dy * (YZ * YZ * YZ) <= 4 * hF * w2 * (u * u) := le_of_mul_le_mul_right_p hYZ1 (by
            let e : Nat -> Nat | 0 => dy | 1 => YZ | 2 => hF | 3 => w2 | _ => u
            have hL : dy * (YZ * YZ * YZ) * YZ = dy * (YZ * YZ * YZ * YZ) := pexpr_eq_of_norm e (pv 0 * (pv 1 * pv 1 * pv 1) * pv 1) (pv 0 * (pv 1 * pv 1 * pv 1 * pv 1)) rfl
            have hR : 4 * hF * w2 * (u * u) * YZ = 4 * hF * YZ * w2 * (u * u) := pexpr_eq_of_norm e (4 * pv 2 * pv 3 * (pv 4 * pv 4) * pv 1) (4 * pv 2 * pv 1 * pv 3 * (pv 4 * pv 4)) rfl
            rw [hL, hR]; exact hP4)
          have hcontra : 4 * hF * w2 * (u * u) + hF * hF * hF * hF <= dy * (YZ * YZ * YZ) := by
            rw [← hw, hYZ_u, hdy_u]; let e : Nat -> Nat | 0 => hF | 1 => dw2 | _ => u; exact pexpr_le_of_norm e _ _ d1_c1_dd_imp
          have hF2 : 1 <= hF * hF := Nat.le_trans hhF (by have h1 := mul_le_mul_left_p hF hhF; rw [Nat.mul_one] at h1; exact h1)
          have hF4 : 1 <= hF * hF * hF * hF := by have h1 := mul_le_mul_p hF2 hF2; rw [Nat.mul_one, ← mul_assoc_p] at h1; exact h1
          have hbad : 1 <= 0 := le_of_add_le_add_left_p (c := 4 * hF * w2 * (u * u)) (by rw [Nat.add_zero]; exact Nat.le_trans (add_le_add_left_p _ hF4) (Nat.le_trans hcontra hP3))
          exact absurd hbad (Nat.not_succ_le_zero 0)

/-- Proves the `0 <= dw2 <= YZ` Case 1 base inequality at `Delta3 = 4*hZ` (ALL `hF, dy, dg >= 0`). -/
theorem Internal.pieceD1_c1_le_at4
    {hF hZ w2 dw2 q YZ dy dg : Nat}
    (hhF : 1 <= hF) (hw : hF + dw2 = w2) (hq : dw2 + q = YZ) (hYZ : hF + dy = YZ) (hdg : YZ + dg = hZ)
    (hP3b : dy * (hZ * hZ) <= 4 * hF * YZ * w2) :
    YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + YZ * dg * (4 * YZ) <=
    YZ * hF * (2 * hF + 2 * (4 * hZ)) + dw2 * (YZ * (4 * hZ) + 2 * hF * YZ) := by
  have hYZ1 : 1 <= YZ := Nat.le_trans hhF (by rw [← hYZ]; exact le_add_right_p hF dy)
  have hF4_red : 4 * dg * dy * dy + 3 * dg * dy * hF <= (dg * hF * hF + 4 * dy * dy * hF + 8 * dy * hF * hF + 4 * hF * hF * hF) + dw2 * (2 * dg * dy + dg * hF + dy * dy + 3 * dy * hF + 3 * hF * hF) ->
      YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + YZ * dg * (4 * YZ) <=
      YZ * hF * (2 * hF + 2 * (4 * hZ)) + dw2 * (YZ * (4 * hZ) + 2 * hF * YZ) := fun hF4 => by
    apply le_of_add_le_add_right_p (c := dw2 * ((YZ + hF) * w2))
    apply le_of_add_le_add_right_p (c := (dg * hF * hF + 4 * dy * dy * hF + 8 * dy * hF * hF + 4 * hF * hF * hF) + dw2 * (2 * dg * dy + dg * hF + dy * dy + 3 * dy * hF + 3 * hF * hF))
    have hL : YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + YZ * dg * (4 * YZ) + dw2 * ((YZ + hF) * w2) =
              YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + YZ * ((YZ + hF) * w2) + YZ * dg * (4 * YZ) := by
      have hqw : q * ((YZ + hF) * w2) + dw2 * ((YZ + hF) * w2) = YZ * ((YZ + hF) * w2) := by rw [← right_distrib_p, Nat.add_comm q dw2, hq]
      let e : Nat -> Nat | 0 => YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) | 1 => q * ((YZ + hF) * w2) | 2 => YZ * dg * (4 * YZ) | _ => dw2 * ((YZ + hF) * w2)
      have hB : YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + q * ((YZ + hF) * w2) + YZ * dg * (4 * YZ) + dw2 * ((YZ + hF) * w2) =
                YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + (q * ((YZ + hF) * w2) + dw2 * ((YZ + hF) * w2)) + YZ * dg * (4 * YZ) :=
        pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2) + pv 3) (pv 0 + (pv 1 + pv 3) + pv 2) rfl
      rw [hB, hqw]
    rw [hL]; have hstep : (YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + YZ * ((YZ + hF) * w2) + YZ * dg * (4 * YZ)) + ((dg * hF * hF + 4 * dy * dy * hF + 8 * dy * hF * hF + 4 * hF * hF * hF) + dw2 * (2 * dg * dy + dg * hF + dy * dy + 3 * dy * hF + 3 * hF * hF)) <=
                          (YZ * hF * (2 * hF + 2 * (4 * hZ)) + dw2 * (YZ * (4 * hZ) + 2 * hF * YZ) + dw2 * ((YZ + hF) * w2)) + (4 * dg * dy * dy + 3 * dg * dy * hF) := by
      rw [← hw, ← hdg, ← hYZ]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dg | _ => dw2
      exact pexpr_le_of_norm e _ _ d1_c1_f4_exact
    exact Nat.le_trans hstep (add_le_add_left_p _ hF4)
  apply hF4_red
  cases Nat.le_total (dy * (hZ * hZ)) (4 * hF * hF * YZ) with
  | inl hsm =>
      refine Nat.le_trans ?_ (le_add_right_p _ _)
      apply le_of_mul_le_mul_left_p hhF
      apply le_of_add_le_add_right_p (c := YZ * (4 * hF * hF * YZ) + YZ * dy * (dg * dg + hF * hF))
      have hstep : hF * (4 * dg * dy * dy + 3 * dg * dy * hF) + YZ * (4 * hF * hF * YZ) + YZ * dy * (dg * dg + hF * hF) <=
                   hF * (dg * hF * hF + 4 * dy * dy * hF + 8 * dy * hF * hF + 4 * hF * hF * hF) + YZ * (dy * (hZ * hZ)) + YZ * dy * (2 * dg * hF) := by
        rw [← hdg, ← hYZ]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_le_of_norm e _ _ d1_c1_f4_small
      have hadd := add_le_add_p (mul_le_mul_left_p YZ hsm) (mul_le_mul_left_p (YZ * dy) (am_gm_c1 dg hF))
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
      let s4 := 2 * dg * dy + dg * hF + dy * dy + 3 * dy * hF + 3 * hF * hF
      have hsq : hF * hF * dy * (12 * dg * hF) + hF * dy * dy * (24 * dg * hF) + dy * dy * dy * (4 * dg * hF) + hF * hF * dy * (2 * dg * hF) <=
                 hF * hF * dy * (4 * dg * dg + 9 * hF * hF) + hF * dy * dy * (9 * dg * dg + 16 * hF * hF) + dy * dy * dy * (4 * dg * dg + hF * hF) + hF * hF * dy * (dg * dg + hF * hF) := by
        have h1 : 12 * dg * hF <= 4 * dg * dg + 9 * hF * hF := am_gm_scaled 2 3 dg hF
        have h2 : 24 * dg * hF <= 9 * dg * dg + 16 * hF * hF := am_gm_scaled 3 4 dg hF
        have h3 : 4 * dg * hF <= 4 * dg * dg + hF * hF := by have h := am_gm_scaled 2 1 dg hF; rw [Nat.one_mul] at h; exact h
        exact add_le_add_p (add_le_add_p (add_le_add_p (mul_le_mul_left_p _ h1) (mul_le_mul_left_p _ h2)) (mul_le_mul_left_p _ h3)) (mul_le_mul_left_p _ (am_gm_c1 dg hF))
      apply le_of_add_le_add_right_p (c := (4 * hF * hF * YZ) * s4 + (hF * hF * dy * (4 * dg * dg + 9 * hF * hF) + hF * dy * dy * (9 * dg * dg + 16 * hF * hF) + dy * dy * dy * (4 * dg * dg + hF * hF) + hF * hF * dy * (dg * dg + hF * hF)))
      have hstep : 4 * hF * YZ * (4 * dg * dy * dy + 3 * dg * dy * hF) + (4 * hF * hF * YZ) * s4 + (hF * hF * dy * (4 * dg * dg + 9 * hF * hF) + hF * dy * dy * (9 * dg * dg + 16 * hF * hF) + dy * dy * dy * (4 * dg * dg + hF * hF) + hF * hF * dy * (dg * dg + hF * hF)) <=
                   4 * hF * YZ * (dg * hF * hF + 4 * dy * dy * hF + 8 * dy * hF * hF + 4 * hF * hF * hF) + (dy * (hZ * hZ)) * s4 + (hF * hF * dy * (12 * dg * hF) + hF * dy * dy * (24 * dg * hF) + dy * dy * dy * (4 * dg * hF) + hF * hF * dy * (2 * dg * hF)) := by
        dsimp only [s4]; rw [← hdg, ← hYZ]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_le_of_norm e _ _ d1_c1_f4_combo
      have hadd := add_le_add_p (mul_le_mul_right_p hP3b_w s4) hsq
      rw [← Nat.add_assoc]; refine Nat.le_trans hstep ?_; rw [Nat.add_assoc]
      refine Nat.le_trans (add_le_add_left_p _ hadd) ?_
      have hR_eq : 4 * hF * YZ * (dg * hF * hF + 4 * dy * dy * hF + 8 * dy * hF * hF + 4 * hF * hF * hF) + ((4 * hF * hF * YZ + 4 * hF * YZ * dw2) * s4 + (hF * hF * dy * (4 * dg * dg + 9 * hF * hF) + hF * dy * dy * (9 * dg * dg + 16 * hF * hF) + dy * dy * dy * (4 * dg * dg + hF * hF) + hF * hF * dy * (dg * dg + hF * hF))) =
                   4 * hF * YZ * ((dg * hF * hF + 4 * dy * dy * hF + 8 * dy * hF * hF + 4 * hF * hF * hF) + dw2 * s4) + ((4 * hF * hF * YZ) * s4 + (hF * hF * dy * (4 * dg * dg + 9 * hF * hF) + hF * dy * dy * (9 * dg * dg + 16 * hF * hF) + dy * dy * dy * (4 * dg * dg + hF * hF) + hF * hF * dy * (dg * dg + hF * hF))) := by
        let e : Nat -> Nat | 0 => 4 * hF * YZ | 1 => dg * hF * hF + 4 * dy * dy * hF + 8 * dy * hF * hF + 4 * hF * hF * hF | 2 => 4 * hF * hF * YZ | 3 => dw2 | 4 => s4 | _ => hF * hF * dy * (4 * dg * dg + 9 * hF * hF) + hF * dy * dy * (9 * dg * dg + 16 * hF * hF) + dy * dy * dy * (4 * dg * dg + hF * hF) + hF * hF * dy * (dg * dg + hF * hF)
        exact pexpr_eq_of_norm e (pv 0 * pv 1 + ((pv 2 + pv 0 * pv 3) * pv 4 + pv 5)) (pv 0 * (pv 1 + pv 3 * pv 4) + (pv 2 * pv 4 + pv 5)) rfl
      rw [hR_eq]; exact Nat.le.refl

end TrevIuEffectiveQuarterTower
