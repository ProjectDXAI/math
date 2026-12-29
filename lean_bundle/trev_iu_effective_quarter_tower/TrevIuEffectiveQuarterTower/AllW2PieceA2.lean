-- All-w_2 TREV-IU Closure (Section 3) Pillar I (Theorem 8):
-- Piece A2: All-w_2 `1 <= hF`, `hF <= s <= 2*hF`, `hF + x + t <= s` Closure (`P1_Ac_edm_ok ∨ P1_Ac_ed_ok`, ZERO TREV-IU).
import TrevIuEffectiveQuarterTower.AllW2PieceA1

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def a2_dw : PExpr := pv 1 + pv 2
private def a2_hF : PExpr := (pv 1 + pv 0) + pv 2
private def a2_s : PExpr := 2 * pv 1 + 2 * pv 0 + pv 2
private def a2_r : PExpr := a2_s + a2_hF + pv 3 + pv 4
private def a2_pos_L : PExpr := a2_dw * (pv 1 + pv 0 + 2 * pv 0) + 2 * pv 0 * (pv 1 + pv 0)
private def a2_pos_R : PExpr := 2 * (pv 4 * (pv 3 + pv 5)) + a2_dw * (a2_s + a2_hF + 3 * pv 3 + 5 * pv 4) + 2 * pv 0 * (2 * a2_hF + 4 * pv 3 + 3 * pv 4)

private theorem a2_ok_pos0 : polyLe (normExpr a2_pos_L) (normExpr a2_pos_R) = true := rfl
private theorem a2_ok_pos1 : polyLe (normExpr (a2_pos_L + 2 * pv 0 * (pv 1 + pv 0))) (normExpr (a2_pos_R + 2 * pv 1 * (pv 1 + pv 0))) = true := rfl

private def a2_neg_L (px : PExpr) : PExpr :=
  (a2_dw + pv 3) * (a2_r + px) + pv 0 * (2 * pv 3 + a2_hF) + a2_dw * (pv 1 + pv 0 + 2 * pv 0) + 2 * pv 0 * (pv 1 + pv 0) + 2 * pv 0 * px
private def a2_neg_R (px : PExpr) : PExpr :=
  (a2_dw + pv 3) * (2 * pv 3 + a2_hF) + pv 0 * (a2_r + px) + 2 * (pv 4 * (pv 3 + pv 5)) + a2_dw * (a2_s + a2_hF + 3 * pv 3 + 5 * pv 4) + 2 * pv 0 * (2 * a2_hF + 4 * pv 3 + 3 * pv 4) + 2 * pv 1 * px

private theorem a2_ok_neg0 : polyLe (normExpr (a2_neg_L 0)) (normExpr (a2_neg_R 0)) = true := rfl
private theorem a2_ok_neg1 : polyLe (normExpr (a2_neg_L (pv 1 + pv 0))) (normExpr (a2_neg_R (pv 1 + pv 0))) = true := rfl

private theorem a2_ok_lift : polyLe
    (normExpr ((pv 0 * (2 * pv 1 + 2 * pv 2 * pv 12) + (2 * pv 4) * (pv 1 + pv 2 * pv 12)) + pv 0 * (pv 3 + pv 11) + (pv 0 * (2 * pv 5 * pv 4) + (2 * pv 4) * (pv 5 * pv 4)) + (2 * pv 4) * (pv 6 * (pv 7 + 2 * pv 8)) + 8 * pv 4 * pv 6 * pv 9))
    (normExpr ((pv 0 * (2 * pv 1 + 2 * pv 2 * pv 12 + 2 * pv 5 * pv 4 + pv 3 + pv 11) + (2 * pv 4) * (pv 1 + pv 2 * pv 12 + pv 5 * pv 4 + pv 6 * (pv 7 + 2 * pv 10 + 2 * pv 8))) + 8 * pv 4 * pv 6 * pv 9)) = true := rfl

private theorem a2_ok_combL :
    normExpr (pv 0 * (pv 1 * (2 * pv 1 + 2 * pv 2 + 2 * pv 3 + 2 * pv 4 + pv 5 + 2 * pv 6 + pv 7) + 2 * pv 10) + (2 * pv 4) * (pv 1 * (pv 8 + 2 * pv 9 + 2 * pv 5 + pv 7) + pv 10) + 8 * pv 4 * pv 1 * pv 9) =
    normExpr ((pv 0 * (2 * pv 10) + 2 * pv 4 * pv 10) + (pv 1 * (pv 0 * (pv 5 + pv 7 + 2 * pv 3 + 2 * pv 4) + 2 * pv 4 * (2 * pv 5 + pv 7)) + 4 * pv 4 * pv 1 * (3 * pv 9) + (pv 0 * pv 1 * (2 * pv 1 + 2 * pv 2 + 2 * pv 6) + 2 * pv 4 * pv 1 * pv 8))) := rfl

private theorem a2_ok_combR :
    normExpr (pv 0 * (2 * pv 1 + pv 2 * pv 3 + 2 * pv 4 * (2 * pv 0 + 4 * pv 7 + 3 * pv 5 + pv 6)) + 4 * pv 4 * pv 0 * pv 8 + (pv 2 * pv 0 * pv 9 + 2 * pv 4 * pv 0 * pv 10)) =
    normExpr (2 * pv 0 * pv 1 + (pv 2 * pv 0 * pv 3 + pv 2 * pv 0 * pv 9) + 2 * pv 4 * pv 0 * pv 10 + (2 * pv 4) * (pv 0 * (2 * pv 0 + 3 * pv 5 + pv 6 + 2 * pv 8)) + 8 * pv 4 * pv 0 * pv 7) := rfl

/-- Theorem 8 (Piece A2: All-w_2 `1 <= hF`, `hF <= s <= 2*hF`, `hF + x + t <= s` Closure):
    Proves `P1_Ac_edm_ok ∨ P1_Ac_ed_ok` unconditionally via `(hF - w_2)*(2*P1_Ac_edm) + w_2*(2*P1_Ac_ed) >= 0`. -/
theorem all_w2_pieceA2_s_le_2hF_xt_lo
    (r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 def_t : Nat)
    (hhF : 1 <= hF) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs_2hF : s <= 2 * hF)
    (hxt : hF + x + t <= s)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (h3hZ : 3 * hZ <= Delta3)
    (hNp_hF : 2 * hF <= Np) (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdef : def_t <= hZ * dtot) :
    P1_Ac_edm_ok r s hF hZ W wG x w2 R0 t dtot a def_t ∨
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t := by
  have hef_bud := ef_ge_hF_budget hz hdz hef hD3 h3hZ hNp_hF (by rw [← hdef_ef]; exact le_add_right_p Np def_ef)
  have hd1_le : R0 + w2 <= hF := le_of_add_le_add_left_p (c := hF) (by
    rw [← Nat.two_mul]; exact Nat.le_trans (by rw [← hs]; let e : Nat -> Nat | 0 => R0 | 1 => hF | _ => w2; exact pexpr_le_of_norm e (pv 1 + (pv 0 + pv 2)) (pv 0 + pv 1 + pv 2) rfl) hs_2hF)
  cases exists_add_of_le_p hd1_le with
  | intro d2 hd2 =>
      let dw := R0 + d2
      have hdw : w2 + dw = hF := by
        dsimp only [dw]; rw [← hd2]; let e : Nat -> Nat | 0 => w2 | 1 => R0 | _ => d2
        exact pexpr_eq_of_norm e (pv 0 + (pv 1 + pv 2)) ((pv 1 + pv 0) + pv 2) rfl
      have hs_eq : s = 2 * R0 + 2 * w2 + d2 := by
        rw [← hs, ← hd2]; let e : Nat -> Nat | 0 => R0 | 1 => w2 | _ => d2
        exact pexpr_eq_of_norm e (pv 0 + ((pv 0 + pv 1) + pv 2) + pv 1) (2 * pv 0 + 2 * pv 1 + pv 2) rfl
      have hxt_d1 : x + t <= R0 + w2 := le_of_add_le_add_left_p (c := hF) (by
        have hL : hF + (x + t) = hF + x + t := by rw [← Nat.add_assoc]
        have hR : hF + (R0 + w2) = s := by rw [← hs]; let e : Nat -> Nat | 0 => R0 | 1 => hF | _ => w2; exact pexpr_eq_of_norm e (pv 1 + (pv 0 + pv 2)) (pv 0 + pv 1 + pv 2) rfl
        rw [hL, hR]; exact hxt)
      cases exists_add_of_le_p hxt_d1 with
      | intro dx hdx =>
          have ht_le : dw * (x + t + 2 * w2) + 2 * w2 * (2 * x + t) <= dw * (R0 + w2 + 2 * w2) + 2 * w2 * (x + R0 + w2) := by
            have h1 : dw * (x + t + 2 * w2) + 2 * w2 * (2 * x + t) + (dw + 2 * w2) * dx = dw * (R0 + w2 + 2 * w2) + 2 * w2 * (x + (R0 + w2)) := by
              rw [← hdx]; let e2 : Nat -> Nat | 0 => dw | 1 => x | 2 => t | 3 => w2 | _ => dx
              exact pexpr_eq_of_norm e2 (pv 0 * (pv 1 + pv 2 + 2 * pv 3) + 2 * pv 3 * (2 * pv 1 + pv 2) + (pv 0 + 2 * pv 3) * pv 4)
                (pv 0 * (pv 1 + pv 2 + pv 4 + 2 * pv 3) + 2 * pv 3 * (pv 1 + (pv 1 + pv 2 + pv 4))) rfl
            rw [Nat.add_assoc x R0 w2]; rw [← h1]; exact le_add_right_p _ _
          have hx_le : x <= R0 + w2 := Nat.le_trans (le_add_right_p x t) hxt_d1
          let env : Nat -> Nat | 0 => w2 | 1 => R0 | 2 => d2 | 3 => hZ | 4 => W | _ => wG
          have hdiv : 2 * def_t + dw * (x + t + 2 * dtot + 2 * w2) + 2 * w2 * (2 * x + t) <=
                      2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W + dtot) := by
            have hdt_elim : 2 * hZ * dtot + dw * (x + t + 2 * dtot + 2 * w2) + 2 * w2 * (2 * x + t) <=
                            2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W + dtot) := by
              cases Nat.le_total (dw + hZ) w2 with
              | inl hpos =>
                  have hdt_ge : 2 * hZ * dtot + 2 * dw * dtot <= 2 * w2 * dtot := by
                    have h3 := mul_le_mul_left_p 2 (mul_le_mul_right_p hpos dtot)
                    let e : Nat -> Nat | 0 => dw | 1 => hZ | 2 => w2 | _ => dtot
                    have hL2 : 2 * hZ * dtot + 2 * dw * dtot = 2 * ((dw + hZ) * dtot) := pexpr_eq_of_norm e (2 * pv 1 * pv 3 + 2 * pv 0 * pv 3) (2 * ((pv 0 + pv 1) * pv 3)) rfl
                    have hR2 : 2 * (w2 * dtot) = 2 * w2 * dtot := by rw [mul_assoc_p]
                    rw [hL2, ← hR2]; exact h3
                  have hx_bnd : (dw * (R0 + w2 + 2 * w2) + 2 * w2 * (R0 + w2)) + (2 * w2) * x <=
                                (2 * (W * (hZ + wG)) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W)) + (2 * R0) * x := by
                    apply affine_le_of_endpoints_p hx_le
                    · dsimp only [dw]; rw [hs_eq, ← hd2]; exact pexpr_le_of_norm env _ _ a2_ok_pos0
                    · dsimp only [dw]; rw [hs_eq, ← hd2]; exact pexpr_le_of_norm env _ _ a2_ok_pos1
                  have h0 : dw * (x + t + 2 * w2) + 2 * w2 * (2 * x + t) <=
                            2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W) :=
                    Nat.le_trans ht_le (by
                      have hL1 : dw * (R0 + w2 + 2 * w2) + 2 * w2 * (x + R0 + w2) = (dw * (R0 + w2 + 2 * w2) + 2 * w2 * (R0 + w2)) + 2 * w2 * x := by
                        let e3 : Nat -> Nat | 0 => dw * (R0 + w2 + 2 * w2) | 1 => w2 | 2 => x | 3 => R0 | _ => w2
                        exact pexpr_eq_of_norm e3 (pv 0 + 2 * pv 1 * (pv 2 + pv 3 + pv 1)) ((pv 0 + 2 * pv 1 * (pv 3 + pv 1)) + 2 * pv 1 * pv 2) rfl
                      have hR1 : 2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W) =
                                 (2 * (W * (hZ + wG)) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W)) + 2 * R0 * x := by
                        let e3 : Nat -> Nat | 0 => W * (hZ + wG) | 1 => x | 2 => R0 | 3 => dw * (s + hF + 3 * hZ + 5 * W) | _ => 2 * w2 * (2 * hF + 4 * hZ + 3 * W)
                        exact pexpr_eq_of_norm e3 (2 * (pv 0 + pv 1 * pv 2) + pv 3 + pv 4) ((2 * pv 0 + pv 3 + pv 4) + 2 * pv 2 * pv 1) rfl
                      rw [hL1, hR1]; exact hx_bnd)
                  have hadd := add_le_add_p hdt_ge h0
                  let e3 : Nat -> Nat | 0 => hZ | 1 => dtot | 2 => dw | 3 => x | 4 => t | 5 => w2 | 6 => 2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) | _ => 2 * hF + 4 * hZ + 3 * W
                  have hL3 : 2 * hZ * dtot + dw * (x + t + 2 * dtot + 2 * w2) + 2 * w2 * (2 * x + t) = (2 * hZ * dtot + 2 * dw * dtot) + (dw * (x + t + 2 * w2) + 2 * w2 * (2 * x + t)) :=
                    pexpr_eq_of_norm e3 (2 * pv 0 * pv 1 + pv 2 * (pv 3 + pv 4 + 2 * pv 1 + 2 * pv 5) + 2 * pv 5 * (2 * pv 3 + pv 4)) ((2 * pv 0 * pv 1 + 2 * pv 2 * pv 1) + (pv 2 * (pv 3 + pv 4 + 2 * pv 5) + 2 * pv 5 * (2 * pv 3 + pv 4))) rfl
                  have hR3 : 2 * w2 * dtot + (2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W)) =
                             2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W + dtot) :=
                    pexpr_eq_of_norm e3 (2 * pv 5 * pv 1 + (pv 6 + 2 * pv 5 * pv 7)) (pv 6 + 2 * pv 5 * (pv 7 + pv 1)) rfl
                  rw [hL3, ← hR3]; exact hadd
              | inr hneg =>
                  cases exists_add_of_le_p hneg with
                  | intro C hC =>
                      have hpt : ∀ (xv : Nat),
                          ((dw + hZ) * (r + xv) + w2 * (2 * hZ + hF) + dw * (R0 + w2 + 2 * w2) + 2 * w2 * (R0 + w2) + 2 * w2 * xv <=
                           (dw + hZ) * (2 * hZ + hF) + w2 * (r + xv) + 2 * (W * (hZ + wG)) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W) + 2 * R0 * xv) ->
                          (C * r + dw * (R0 + w2 + 2 * w2) + 2 * w2 * (R0 + w2)) + (C + 2 * w2) * xv <=
                          (C * (2 * hZ + hF) + 2 * (W * (hZ + wG)) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W)) + (2 * R0) * xv := fun xv hp => by
                        apply le_of_add_le_add_right_p (c := w2 * (r + xv) + w2 * (2 * hZ + hF))
                        let e4 : Nat -> Nat | 0 => w2 | 1 => C | 2 => r | 3 => xv | 4 => 2 * hZ + hF | 5 => dw * (R0 + w2 + 2 * w2) | 6 => 2 * (W * (hZ + wG)) | 7 => 2 * R0 | 8 => 2 * w2 * (R0 + w2) | 9 => dw * (s + hF + 3 * hZ + 5 * W) | _ => 2 * w2 * (2 * hF + 4 * hZ + 3 * W)
                        have hL : ((C * r + dw * (R0 + w2 + 2 * w2) + 2 * w2 * (R0 + w2)) + (C + 2 * w2) * xv) + (w2 * (r + xv) + w2 * (2 * hZ + hF)) =
                                  (w2 + C) * (r + xv) + w2 * (2 * hZ + hF) + dw * (R0 + w2 + 2 * w2) + 2 * w2 * (R0 + w2) + 2 * w2 * xv :=
                          pexpr_eq_of_norm e4 (((pv 1 * pv 2 + pv 5 + pv 8) + (pv 1 + 2 * pv 0) * pv 3) + (pv 0 * (pv 2 + pv 3) + pv 0 * pv 4))
                            ((pv 0 + pv 1) * (pv 2 + pv 3) + pv 0 * pv 4 + pv 5 + pv 8 + 2 * pv 0 * pv 3) rfl
                        have hR : ((C * (2 * hZ + hF) + 2 * (W * (hZ + wG)) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W)) + (2 * R0) * xv) + (w2 * (r + xv) + w2 * (2 * hZ + hF)) =
                                  (w2 + C) * (2 * hZ + hF) + w2 * (r + xv) + 2 * (W * (hZ + wG)) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W) + 2 * R0 * xv :=
                          pexpr_eq_of_norm e4 (((pv 1 * pv 4 + pv 6 + pv 9 + pv 10) + pv 7 * pv 3) + (pv 0 * (pv 2 + pv 3) + pv 0 * pv 4))
                            ((pv 0 + pv 1) * pv 4 + pv 0 * (pv 2 + pv 3) + pv 6 + pv 9 + pv 10 + pv 7 * pv 3) rfl
                        rw [hL, hR, hC]; exact hp
                      have haff := affine_le_of_endpoints_p hx_le
                        (hpt 0 (by dsimp only [dw]; rw [hr, hs_eq, ← hd2]; exact pexpr_le_of_norm env _ _ a2_ok_neg0))
                        (hpt (R0 + w2) (by dsimp only [dw]; rw [hr, hs_eq, ← hd2]; exact pexpr_le_of_norm env _ _ a2_ok_neg1))
                      have hCb := mul_le_mul_left_p C hef_bud
                      have hstep := Nat.le_trans (add_le_add_p hCb ht_le) (by
                        have hL : C * (r + x) + (dw * (R0 + w2 + 2 * w2) + 2 * w2 * (x + R0 + w2)) =
                                  (C * r + dw * (R0 + w2 + 2 * w2) + 2 * w2 * (R0 + w2)) + (C + 2 * w2) * x := by
                          let e5 : Nat -> Nat | 0 => C | 1 => r | 2 => x | 3 => dw * (R0 + w2 + 2 * w2) | 4 => w2 | _ => R0
                          exact pexpr_eq_of_norm e5 (pv 0 * (pv 1 + pv 2) + (pv 3 + 2 * pv 4 * (pv 2 + pv 5 + pv 4))) ((pv 0 * pv 1 + pv 3 + 2 * pv 4 * (pv 5 + pv 4)) + (pv 0 + 2 * pv 4) * pv 2) rfl
                        rw [hL]; exact haff)
                      have hfin : (2 * hZ * dtot + dw * (x + t + 2 * dtot + 2 * w2) + 2 * w2 * (2 * x + t)) + C * (2 * hZ + hF) <=
                                  (2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W + dtot)) + C * (2 * hZ + hF) := by
                        have hadd2 := add_le_add_right_p hstep (2 * w2 * dtot)
                        have hL2 : (2 * hZ * dtot + dw * (x + t + 2 * dtot + 2 * w2) + 2 * w2 * (2 * x + t)) + C * (2 * hZ + hF) =
                                   (C * (2 * dtot + 2 * hZ + hF) + (dw * (x + t + 2 * w2) + 2 * w2 * (2 * x + t))) + 2 * w2 * dtot := by
                          have h2C : 2 * (dw + hZ) * dtot = 2 * (w2 + C) * dtot := by rw [hC]
                          let e6 : Nat -> Nat | 0 => hZ | 1 => dtot | 2 => dw | 3 => x | 4 => t | 5 => w2 | 6 => C | _ => hF
                          have hA : (2 * hZ * dtot + dw * (x + t + 2 * dtot + 2 * w2) + 2 * w2 * (2 * x + t)) + C * (2 * hZ + hF) =
                                    2 * (dw + hZ) * dtot + (dw * (x + t + 2 * w2) + 2 * w2 * (2 * x + t)) + C * (2 * hZ + hF) :=
                            pexpr_eq_of_norm e6 ((2 * pv 0 * pv 1 + pv 2 * (pv 3 + pv 4 + 2 * pv 1 + 2 * pv 5) + 2 * pv 5 * (2 * pv 3 + pv 4)) + pv 6 * (2 * pv 0 + pv 7))
                              (2 * (pv 2 + pv 0) * pv 1 + (pv 2 * (pv 3 + pv 4 + 2 * pv 5) + 2 * pv 5 * (2 * pv 3 + pv 4)) + pv 6 * (2 * pv 0 + pv 7)) rfl
                          rw [hA, h2C]
                          exact pexpr_eq_of_norm e6 (2 * (pv 5 + pv 6) * pv 1 + (pv 2 * (pv 3 + pv 4 + 2 * pv 5) + 2 * pv 5 * (2 * pv 3 + pv 4)) + pv 6 * (2 * pv 0 + pv 7))
                            ((pv 6 * (2 * pv 1 + 2 * pv 0 + pv 7) + (pv 2 * (pv 3 + pv 4 + 2 * pv 5) + 2 * pv 5 * (2 * pv 3 + pv 4))) + 2 * pv 5 * pv 1) rfl
                        have hR2 : ((C * (2 * hZ + hF) + 2 * (W * (hZ + wG)) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W)) + 2 * R0 * x) + 2 * w2 * dtot =
                                   (2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W + dtot)) + C * (2 * hZ + hF) := by
                          let e6 : Nat -> Nat | 0 => C * (2 * hZ + hF) | 1 => W * (hZ + wG) | 2 => dw * (s + hF + 3 * hZ + 5 * W) | 3 => w2 | 4 => 2 * hF + 4 * hZ + 3 * W | 5 => R0 | 6 => x | _ => dtot
                          exact pexpr_eq_of_norm e6 (((pv 0 + 2 * pv 1 + pv 2 + 2 * pv 3 * pv 4) + 2 * pv 5 * pv 6) + 2 * pv 3 * pv 7)
                            ((2 * (pv 1 + pv 6 * pv 5) + pv 2 + 2 * pv 3 * (pv 4 + pv 7)) + pv 0) rfl
                        rw [hL2, ← hR2]; exact hadd2
                      exact le_of_add_le_add_right_p hfin
            have h2def : 2 * def_t <= 2 * hZ * dtot := by rw [mul_assoc_p 2 hZ dtot]; exact mul_le_mul_left_p 2 hdef
            exact Nat.le_trans (add_le_add_right_p (add_le_add_right_p h2def _) _) hdt_elim
          -- Lift hdiv (multiplied by hF) to weighted disjunction dw * P1_Ac_edm + (2*w2) * P1_Ac_ed_red!
          have hpos : 1 <= dw + 2 * w2 := by
            have h1 : hF <= dw + 2 * w2 := by rw [← hdw]; let e : Nat -> Nat | 0 => w2 | _ => dw; exact pexpr_le_of_norm e (pv 0 + pv 1) (pv 1 + 2 * pv 0) rfl
            exact Nat.le_trans hhF h1
          have hcomb : dw * (hF * (2 * hF + 2 * r + 2 * dtot + 2 * w2 + x + 2 * s + t) + 2 * def_t) +
                       (2 * w2) * (hF * (a + 2 * hZ + 2 * x + t) + def_t) <=
                       dw * (2 * (W * (hZ + wG)) + 2 * x * R0 + 2 * a * w2 + 2 * hF * (r + W) + hF * (3 * r)) +
                       (2 * w2) * (W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) := by
            have h1 := add_le_add_p (mul_le_mul_left_p hF hdiv) (mul_le_mul_left_p (4 * w2 * hF) h3hZ)
            -- Avoid subtraction completely: move `8*w2*hF*hZ` to LHS via `4*w2*hF*hZ + 4*w2*hF*(2*hZ) = 4*w2*hF*(3*hZ)`!
            have hstep : hF * (2 * def_t + dw * (x + t + 2 * dtot + 2 * w2) + 2 * w2 * (2 * x + t)) + 4 * w2 * hF * (3 * hZ) +
                         (dw * hF * (2 * hF + 2 * r + 2 * s) + 2 * w2 * hF * a) <=
                         hF * (2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W + dtot)) +
                         4 * w2 * hF * Delta3 + (dw * hF * (2 * hF + 2 * r + 2 * s) + 2 * w2 * hF * a) :=
              add_le_add_right_p h1 _
            have hA : dw * (hF * (2 * hF + 2 * r + 2 * dtot + 2 * w2 + x + 2 * s + t) + 2 * def_t) +
                      (2 * w2) * (hF * (a + 2 * hZ + 2 * x + t) + def_t) + 8 * w2 * hF * hZ =
                      hF * (2 * def_t + dw * (x + t + 2 * dtot + 2 * w2) + 2 * w2 * (2 * x + t)) + 4 * w2 * hF * (3 * hZ) +
                      (dw * hF * (2 * hF + 2 * r + 2 * s) + 2 * w2 * hF * a) := by
              have hdef2 : dw * (2 * def_t) + 2 * w2 * def_t = 2 * hF * def_t := by
                rw [← hdw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | _ => def_t
                exact pexpr_eq_of_norm e (pv 1 * (2 * pv 2) + 2 * pv 0 * pv 2) (2 * (pv 0 + pv 1) * pv 2) rfl
              let e : Nat -> Nat | 0 => dw | 1 => hF | 2 => r | 3 => dtot | 4 => w2 | 5 => x | 6 => s | 7 => t | 8 => a | 9 => hZ | _ => def_t
              have hX : dw * (hF * (2 * hF + 2 * r + 2 * dtot + 2 * w2 + x + 2 * s + t) + 2 * def_t) +
                        (2 * w2) * (hF * (a + 2 * hZ + 2 * x + t) + def_t) + 8 * w2 * hF * hZ =
                        (dw * (2 * def_t) + 2 * w2 * def_t) + (hF * (dw * (x + t + 2 * dtot + 2 * w2) + 2 * w2 * (2 * x + t)) + 4 * w2 * hF * (3 * hZ) +
                        (dw * hF * (2 * hF + 2 * r + 2 * s) + 2 * w2 * hF * a)) :=
                pexpr_eq_of_norm e _ _ a2_ok_combL
              rw [hX, hdef2]
              let e2 : Nat -> Nat | 0 => hF | 1 => def_t | 2 => dw * (x + t + 2 * dtot + 2 * w2) | 3 => 2 * w2 * (2 * x + t) | 4 => 4 * w2 * hF * (3 * hZ) | _ => dw * hF * (2 * hF + 2 * r + 2 * s) + 2 * w2 * hF * a
              exact pexpr_eq_of_norm e2 (2 * pv 0 * pv 1 + (pv 0 * (pv 2 + pv 3) + pv 4 + pv 5)) (pv 0 * (2 * pv 1 + pv 2 + pv 3) + pv 4 + pv 5) rfl
            have hB : hF * (2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W + dtot)) +
                      4 * w2 * hF * Delta3 + (dw * hF * (2 * hF + 2 * r + 2 * s) + 2 * w2 * hF * a) <=
                      (dw * (2 * (W * (hZ + wG)) + 2 * x * R0 + 2 * a * w2 + 2 * hF * (r + W) + hF * (3 * r)) +
                       (2 * w2) * (W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3))) + 8 * w2 * hF * hZ := by
              have ha_eq : 2 * w2 * hF * a = dw * (2 * a * w2) + (2 * w2) * (a * w2) := by
                rw [← hdw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | _ => a
                exact pexpr_eq_of_norm e (2 * pv 0 * (pv 0 + pv 1) * pv 2) (pv 1 * (2 * pv 2 * pv 0) + 2 * pv 0 * (pv 2 * pv 0)) rfl
              have hbase : 2 * hF * (W * (hZ + wG) + x * R0) = dw * (2 * (W * (hZ + wG)) + 2 * x * R0) + (2 * w2) * (W * (hZ + wG) + x * R0) := by
                rw [← hdw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | 2 => W * (hZ + wG) | 3 => x | _ => R0
                exact pexpr_eq_of_norm e (2 * (pv 0 + pv 1) * (pv 2 + pv 3 * pv 4)) (pv 1 * (2 * pv 2 + 2 * pv 3 * pv 4) + (2 * pv 0) * (pv 2 + pv 3 * pv 4)) rfl
              have hr_dw : dw * hF * (s + hF + 3 * hZ + 5 * W) + dw * hF * (2 * hF + 2 * r + 2 * s) = dw * (2 * hF * (r + W) + hF * (3 * r)) := by
                rw [hr]; let e : Nat -> Nat | 0 => dw | 1 => hF | 2 => s | 3 => hZ | _ => W
                exact pexpr_eq_of_norm e (pv 0 * pv 1 * (pv 2 + pv 1 + 3 * pv 3 + 5 * pv 4) + pv 0 * pv 1 * (2 * pv 1 + 2 * (pv 2 + pv 1 + pv 3 + pv 4) + 2 * pv 2))
                  (pv 0 * (2 * pv 1 * ((pv 2 + pv 1 + pv 3 + pv 4) + pv 4) + pv 1 * (3 * (pv 2 + pv 1 + pv 3 + pv 4)))) rfl
              have hL1 : hF * (2 * (W * (hZ + wG) + x * R0) + dw * (s + hF + 3 * hZ + 5 * W) + 2 * w2 * (2 * hF + 4 * hZ + 3 * W + dtot)) +
                         4 * w2 * hF * Delta3 + (dw * hF * (2 * hF + 2 * r + 2 * s) + 2 * w2 * hF * a) =
                         2 * hF * (W * (hZ + wG) + x * R0) + (dw * hF * (s + hF + 3 * hZ + 5 * W) + dw * hF * (2 * hF + 2 * r + 2 * s)) +
                         (2 * w2 * hF * a) + (2 * w2) * (hF * (2 * hF + 3 * W + dtot + 2 * Delta3)) + 8 * w2 * hF * hZ := by
                let e2 : Nat -> Nat | 0 => hF | 1 => W * (hZ + wG) + x * R0 | 2 => dw | 3 => s + hF + 3 * hZ + 5 * W | 4 => w2 | 5 => W | 6 => dtot | 7 => hZ | 8 => Delta3 | 9 => 2 * hF + 2 * r + 2 * s | _ => a
                exact pexpr_eq_of_norm e2 _ _ a2_ok_combR
              rw [hL1, hbase, hr_dw, ha_eq]
              let e3 : Nat -> Nat | 0 => dw | 1 => W * (hZ + wG) | 2 => x | 3 => 2 * hF * (r + W) | 4 => w2 | 5 => a | 6 => hF | 7 => 2 * hF + 3 * W + dtot | 8 => Delta3 | 9 => hZ | 10 => dz | 11 => hF * (3 * r) | _ => R0
              exact pexpr_le_of_norm e3 _ _ a2_ok_lift
            exact le_of_add_le_add_right_p (c := 8 * w2 * hF * hZ) (by rw [hA]; exact Nat.le_trans hstep hB)
          cases comb_or_of_weighted_p hpos hcomb with
          | inl h1 => exact Or.inl h1
          | inr h2 => exact Or.inr (p1_Ac_ed_exact_reduction hr hs hz hdz hef hD3 hdef_ef ha h2)

end TrevIuEffectiveQuarterTower
