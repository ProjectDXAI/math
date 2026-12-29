-- All-w_2 TREV-IU Closure (Section 3) Pillar II (Piece C Half 2 `dB` Core Helper):
-- Unified `hF <= hZ`, `YZ <= hF` `dB` bound (`w2 + dw = hF` covers BOTH `w2 <= hF` and `w2 >= hF` at `dw = 0`).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceCHzLe

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private theorem pc_c1_d4 : polyLe
    (normExpr ((pv 0 + pv 1 + pv 2) * pv 1 * ((pv 0 + pv 1) + 2 * pv 0) + (pv 0 + pv 1 + pv 2) * pv 0 * (4 * (pv 0 + pv 1 + pv 2)) + pv 2 * (4 * (pv 0 + pv 1 + pv 2) + pv 3) * (pv 0 + pv 1)))
    (normExpr ((pv 0 + pv 1 + pv 2) * pv 1 * (4 * (pv 0 + pv 1 + pv 2) + pv 3) + (pv 0 + pv 1 + pv 2) * pv 0 * (2 * (4 * (pv 0 + pv 1 + pv 2) + pv 3)))) = true := rfl

private theorem pc_k3_4 : polyLe
    (normExpr (pv 1 * ((pv 0 + pv 1) + 2 * pv 0) + pv 0 * (4 * (pv 0 + pv 1 + pv 2)) + pv 2 * (4 * (pv 0 + pv 1) + 4 * (pv 0 + pv 1 + pv 2))))
    (normExpr (pv 1 * (4 * (pv 0 + pv 1 + pv 2)) + pv 0 * (2 * (4 * (pv 0 + pv 1 + pv 2))) + pv 2 * (4 * (pv 0 + pv 1 + pv 2)))) = true := rfl

private theorem pc_k3_3_lo : polyLe
    (normExpr (4 * (pv 1 * ((pv 0 + pv 1) + 2 * pv 0) + pv 0 * (4 * (pv 0 + pv 1 + pv 2)) + pv 2 * (4 * (pv 0 + pv 1) + 3 * (pv 0 + pv 1 + pv 2))) + (4 * pv 2 * pv 2 + pv 0 * pv 0)))
    (normExpr (4 * (pv 1 * (3 * (pv 0 + pv 1 + pv 2)) + pv 0 * (2 * (3 * (pv 0 + pv 1 + pv 2))) + pv 2 * (4 * (pv 0 + pv 1 + pv 2))) + 4 * pv 0 * pv 2)) = true := rfl

private theorem pc_c2a_1 : polyLe
    (normExpr ((pv 0 + pv 1 + pv 2 + pv 2) * pv 0 * ((pv 0 + pv 1 + pv 2) + 2 * (pv 1 + pv 2)) + (pv 0 + pv 1 + pv 2 + pv 2) * (pv 1 + pv 2) * (4 * (pv 0 + pv 1 + pv 2 + pv 2)) + pv 2 * (5 * (pv 0 + pv 1 + pv 2 + pv 2) + pv 3) * (pv 0 + pv 1 + pv 2)))
    (normExpr ((pv 0 + pv 1 + pv 2 + pv 2) * pv 0 * (4 * (pv 0 + pv 1 + pv 2 + pv 2) + pv 3) + (pv 0 + pv 1 + pv 2 + pv 2) * (pv 1 + pv 2) * (2 * (4 * (pv 0 + pv 1 + pv 2 + pv 2) + pv 3)))) = true := rfl

private theorem pc_c2a_2 : polyLe
    (normExpr ((pv 0 + (pv 1 + pv 2) + (pv 0 + pv 1)) * (pv 1 + pv 2) * ((pv 0 + (pv 1 + pv 2)) + 2 * pv 0) + (pv 0 + (pv 1 + pv 2) + (pv 0 + pv 1)) * pv 0 * (4 * (pv 0 + (pv 1 + pv 2) + (pv 0 + pv 1))) + (pv 0 + pv 1) * (5 * (pv 0 + (pv 1 + pv 2) + (pv 0 + pv 1)) + pv 3) * (pv 0 + (pv 1 + pv 2))))
    (normExpr ((pv 0 + (pv 1 + pv 2) + (pv 0 + pv 1)) * (pv 1 + pv 2) * (4 * (pv 0 + (pv 1 + pv 2) + (pv 0 + pv 1)) + pv 3) + (pv 0 + (pv 1 + pv 2) + (pv 0 + pv 1)) * pv 0 * (2 * (4 * (pv 0 + (pv 1 + pv 2) + (pv 0 + pv 1)) + pv 3)))) = true := rfl

private def c2b1_u : PExpr := pv 0 + pv 1
private def c2b1_hF : PExpr := c2b1_u + pv 2
private def c2b1_dh : PExpr := c2b1_hF + pv 3
private def c2b1_hZ : PExpr := c2b1_hF + c2b1_dh
private theorem pc_c2b_1 : polyLe
    (normExpr (pv 2 * (c2b1_hF * pv 0 + 2 * c2b1_u * pv 0) + c2b1_u * (4 * c2b1_hZ * pv 0) + c2b1_dh * (c2b1_hZ + 3 * pv 0) * pv 0))
    (normExpr (pv 2 * (c2b1_hZ * c2b1_hZ + 2 * c2b1_hZ * pv 0) + c2b1_u * (2 * (c2b1_hZ * c2b1_hZ + 2 * c2b1_hZ * pv 0)))) = true := rfl

private def c2b2_YZ : PExpr := pv 0 + pv 1
private def c2b2_v : PExpr := pv 1 + pv 2
private def c2b2_hF : PExpr := pv 0 + c2b2_v
private def c2b2_dh : PExpr := c2b2_hF + pv 3
private def c2b2_hZ : PExpr := c2b2_hF + c2b2_dh
private theorem pc_c2b_2 : polyLe
    (normExpr (c2b2_v * (c2b2_hF * c2b2_YZ + 2 * pv 0 * c2b2_YZ) + pv 0 * (4 * c2b2_hZ * c2b2_YZ) + c2b2_dh * (c2b2_hZ + 3 * c2b2_YZ) * c2b2_YZ))
    (normExpr (c2b2_v * (c2b2_hZ * c2b2_hZ + 2 * c2b2_hZ * c2b2_YZ) + pv 0 * (2 * (c2b2_hZ * c2b2_hZ + 2 * c2b2_hZ * c2b2_YZ)))) = true := rfl

/-- Helper 2: Unified `hF <= hZ` Piece C `dB` bound (`w2 + dw = hF` covers BOTH `w2 <= hF` and `w2 >= hF` at `dw = 0`). -/
theorem pieceC_hF_le_hZ_dB_bound
    (hF hZ YZ Delta3 dB w2 dw dh : Nat)
    (hhZ : 1 <= hZ) (hdh : hF + dh = hZ) (hYZ : YZ <= hF) (hw : w2 + dw = hF)
    (hdich : (hZ * dB <= Delta3 * YZ) ∨ (4 * hZ <= Delta3 ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * dB <= (Delta3 + hZ) * YZ))
    (hk3 : (3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ dB + 4 * hZ <= 4 * YZ + Delta3) ∨ 4 * hZ <= Delta3) :
    dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * dB <= dw * Delta3 + w2 * (2 * Delta3) := by
  cases hdich with
  | inl hc1 =>
      have hc1_hF : hZ * dB <= Delta3 * hF := Nat.le_trans hc1 (mul_le_mul_left_p Delta3 hYZ)
      cases hk3 with
      | inr h4hZ =>
          cases exists_add_of_le_p h4hZ with
          | intro dd hdd =>
              apply le_of_mul_le_mul_left_p hhZ
              have h1 := add_le_add_left_p (hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ))) (mul_le_mul_left_p dh hc1_hF)
              have hL : hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * dB) = hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ)) + dh * (hZ * dB) := by
                let e : Nat -> Nat | 0 => hZ | 1 => dw * (hF + 2 * w2) + w2 * (4 * hZ) | 2 => dh | _ => dB
                exact pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2 * pv 3)) (pv 0 * pv 1 + pv 2 * (pv 0 * pv 3)) rfl
              rw [hL]; refine Nat.le_trans h1 ?_; rw [← hdd, ← hdh, ← hw]
              let e : Nat -> Nat | 0 => w2 | 1 => dw | 2 => dh | _ => dd
              have hL2 : (w2 + dw + dh) * (dw * (w2 + dw + 2 * w2) + w2 * (4 * (w2 + dw + dh))) + dh * ((4 * (w2 + dw + dh) + dd) * (w2 + dw)) =
                         (w2 + dw + dh) * dw * (w2 + dw + 2 * w2) + (w2 + dw + dh) * w2 * (4 * (w2 + dw + dh)) + dh * (4 * (w2 + dw + dh) + dd) * (w2 + dw) := by
                let e2 : Nat -> Nat | 0 => w2 + dw + dh | 1 => dw | 2 => w2 + dw + 2 * w2 | 3 => w2 | 4 => dh | 5 => 4 * (w2 + dw + dh) + dd | _ => w2 + dw
                exact pexpr_eq_of_norm e2 (pv 0 * (pv 1 * pv 2 + pv 3 * (4 * pv 0)) + pv 4 * (pv 5 * pv 6)) (pv 0 * pv 1 * pv 2 + pv 0 * pv 3 * (4 * pv 0) + pv 4 * pv 5 * pv 6) rfl
              have hR2 : (w2 + dw + dh) * (dw * (4 * (w2 + dw + dh) + dd) + w2 * (2 * (4 * (w2 + dw + dh) + dd))) =
                         (w2 + dw + dh) * dw * (4 * (w2 + dw + dh) + dd) + (w2 + dw + dh) * w2 * (2 * (4 * (w2 + dw + dh) + dd)) := by
                rw [Nat.left_distrib, mul_assoc_p, mul_assoc_p]
              rw [hL2, hR2]; exact pexpr_le_of_norm e _ _ pc_c1_d4
      | inl hk =>
          have hdB4 : dB + 4 * hZ <= 4 * hF + Delta3 := Nat.le_trans hk.2.2 (add_le_add_right_p (mul_le_mul_left_p 4 hYZ) Delta3)
          apply le_of_add_le_add_right_p (c := dh * (4 * hZ))
          have h1 : (dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * dB) + dh * (4 * hZ) <= dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * (4 * hF + Delta3) := by
            have hL : (dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * dB) + dh * (4 * hZ) = dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * (dB + 4 * hZ) := by
              let e : Nat -> Nat | 0 => dw * (hF + 2 * w2) + w2 * (4 * hZ) | 1 => dh | 2 => dB | _ => 4 * hZ
              exact pexpr_eq_of_norm e ((pv 0 + pv 1 * pv 2) + pv 1 * pv 3) (pv 0 + pv 1 * (pv 2 + pv 3)) rfl
            rw [hL]; exact add_le_add_left_p _ (mul_le_mul_left_p dh hdB4)
          refine Nat.le_trans h1 ?_
          cases exists_add_of_le_p hk.1 with
          | intro d1 hd1 =>
            cases exists_add_of_le_p hk.2.1 with
            | intro d2 hd2 =>
              have h4eq : 4 * hZ = 3 * hZ + (d1 + d2) := by rw [← hd2, ← hd1, Nat.add_assoc]
              have h3 : dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * (4 * hF + 3 * hZ) <= dw * (3 * hZ) + w2 * (2 * (3 * hZ)) + dh * (4 * hZ) := by
                apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 3))
                have hsq : 4 * w2 * dh <= 4 * dh * dh + w2 * w2 := by
                  cases Nat.le_total w2 (2 * dh) with
                  | inl hle =>
                      cases exists_add_of_le_p hle with
                      | intro q hq =>
                          have h1 : 4 * w2 * dh <= (w2 + q) * (w2 + q) + w2 * w2 := by
                            have h2 : 4 * w2 * dh = 2 * w2 * (2 * dh) := by let e : Nat -> Nat | 0 => w2 | _ => dh; exact pexpr_eq_of_norm e (4 * pv 0 * pv 1) (2 * pv 0 * (2 * pv 1)) rfl
                            rw [h2, ← hq]; let e : Nat -> Nat | 0 => w2 | _ => q; exact pexpr_le_of_norm e (2 * pv 0 * (pv 0 + pv 1)) ((pv 0 + pv 1) * (pv 0 + pv 1) + pv 0 * pv 0) rfl
                          have hR : (w2 + q) * (w2 + q) = 4 * dh * dh := by rw [hq]; let e : Nat -> Nat | _ => dh; exact pexpr_eq_of_norm e ((2 * pv 0) * (2 * pv 0)) (4 * pv 0 * pv 0) rfl
                          rw [hR] at h1; exact h1
                  | inr hge =>
                      cases exists_add_of_le_p hge with
                      | intro q hq =>
                          rw [← hq]; let e : Nat -> Nat | 0 => dh | _ => q
                          exact pexpr_le_of_norm e (4 * (2 * pv 0 + pv 1) * pv 0) (4 * pv 0 * pv 0 + (2 * pv 0 + pv 1) * (2 * pv 0 + pv 1)) rfl
                have hstep : 4 * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * (4 * hF + 3 * hZ)) + (4 * dh * dh + w2 * w2) <=
                             4 * (dw * (3 * hZ) + w2 * (2 * (3 * hZ)) + dh * (4 * hZ)) + 4 * w2 * dh := by
                  rw [← hdh, ← hw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | _ => dh; exact pexpr_le_of_norm e _ _ pc_k3_3_lo
                exact le_of_add_le_add_right_p (c := 4 * w2 * dh) (Nat.le_trans (add_le_add_left_p _ hsq) hstep)
              have h4 : dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * (4 * hF + (3 * hZ + (d1 + d2))) <=
                        dw * (3 * hZ + (d1 + d2)) + w2 * (2 * (3 * hZ + (d1 + d2))) + dh * (4 * hZ) := by
                rw [← h4eq, ← hdh, ← hw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | _ => dh; exact pexpr_le_of_norm e _ _ pc_k3_4
              have hL : ∀ (v : Nat), dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * (4 * hF + (3 * hZ + v)) =
                        (dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * (4 * hF + 3 * hZ)) + dh * v := fun v => by
                let e : Nat -> Nat | 0 => dw * (hF + 2 * w2) + w2 * (4 * hZ) | 1 => dh | 2 => 4 * hF | 3 => 3 * hZ | _ => v
                exact pexpr_eq_of_norm e (pv 0 + pv 1 * (pv 2 + (pv 3 + pv 4))) ((pv 0 + pv 1 * (pv 2 + pv 3)) + pv 1 * pv 4) rfl
              have hR : ∀ (v : Nat), dw * (3 * hZ + v) + w2 * (2 * (3 * hZ + v)) + dh * (4 * hZ) =
                        (dw * (3 * hZ) + w2 * (2 * (3 * hZ)) + dh * (4 * hZ)) + (dw + 2 * w2) * v := fun v => by
                let e : Nat -> Nat | 0 => dw | 1 => 3 * hZ | 2 => v | 3 => w2 | _ => dh * (4 * hZ)
                exact pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2) + pv 3 * (2 * (pv 1 + pv 2)) + pv 4) ((pv 0 * pv 1 + pv 3 * (2 * pv 1) + pv 4) + (pv 0 + 2 * pv 3) * pv 2) rfl
              rw [hL (d1 + d2), hR (d1 + d2)] at h4; rw [← hd1, hL d1, hR d1]
              exact affine_le_of_endpoints_p (le_add_right_p d1 d2) h3 h4
  | inr hc2 =>
      cases Nat.le_total dh hF with
      | inl hdh_le =>
          cases exists_add_of_le_p hc2.1 with
          | intro dd hdd =>
              have hc2_hF : hZ * dB <= (Delta3 + hZ) * hF := Nat.le_trans hc2.2.2 (mul_le_mul_left_p _ hYZ)
              apply le_of_mul_le_mul_left_p hhZ
              have h1 := add_le_add_left_p (hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ))) (mul_le_mul_left_p dh hc2_hF)
              have hL : hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * dB) = hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ)) + dh * (hZ * dB) := by
                let e : Nat -> Nat | 0 => hZ | 1 => dw * (hF + 2 * w2) + w2 * (4 * hZ) | 2 => dh | _ => dB
                exact pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2 * pv 3)) (pv 0 * pv 1 + pv 2 * (pv 0 * pv 3)) rfl
              rw [hL]; refine Nat.le_trans h1 ?_
              have hA : hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ)) + dh * ((Delta3 + hZ) * hF) =
                        hZ * dw * (hF + 2 * w2) + hZ * w2 * (4 * hZ) + dh * (5 * hZ + dd) * hF := by
                rw [← hdd]; let e : Nat -> Nat | 0 => hZ | 1 => dw | 2 => hF + 2 * w2 | 3 => w2 | 4 => dh | 5 => dd | _ => hF
                exact pexpr_eq_of_norm e (pv 0 * (pv 1 * pv 2 + pv 3 * (4 * pv 0)) + pv 4 * (((4 * pv 0 + pv 5) + pv 0) * pv 6)) (pv 0 * pv 1 * pv 2 + pv 0 * pv 3 * (4 * pv 0) + pv 4 * (5 * pv 0 + pv 5) * pv 6) rfl
              have hB : hZ * (dw * Delta3 + w2 * (2 * Delta3)) = hZ * dw * (4 * hZ + dd) + hZ * w2 * (2 * (4 * hZ + dd)) := by
                rw [← hdd, Nat.left_distrib, mul_assoc_p, mul_assoc_p]
              rw [hA, hB]
              cases Nat.le_total dh w2 with
              | inl hdw2 =>
                  cases exists_add_of_le_p hdw2 with
                  | intro r1 hr1 =>
                      rw [← hdh, ← hw, ← hr1]; let e : Nat -> Nat | 0 => dw | 1 => r1 | 2 => dh | _ => dd
                      have h1 : dh + r1 + dw = dw + r1 + dh := by let e0 : Nat -> Nat | 0 => dh | 1 => r1 | _ => dw; exact pexpr_eq_of_norm e0 (pv 0 + pv 1 + pv 2) (pv 2 + pv 1 + pv 0) rfl
                      have h2 : dh + r1 = r1 + dh := Nat.add_comm dh r1
                      rw [h1, h2]; exact pexpr_le_of_norm e _ _ pc_c2a_1
              | inr hw2d =>
                  cases exists_add_of_le_p hw2d with
                  | intro r1 hr1 =>
                      have hr1_dw : r1 <= dw := le_of_add_le_add_left_p (c := w2) (by rw [hr1, hw]; exact hdh_le)
                      cases exists_add_of_le_p hr1_dw with
                      | intro r2 hr2 =>
                          rw [← hdh, ← hw, ← hr1, ← hr2]; let e : Nat -> Nat | 0 => w2 | 1 => r1 | 2 => r2 | _ => dd
                          exact pexpr_le_of_norm e _ _ pc_c2a_2
      | inr hhF_le =>
          cases exists_add_of_le_p hhF_le with
          | intro dr hdr =>
            cases exists_add_of_le_p hc2.2.1 with
            | intro dd hdd =>
              cases YZ with
              | zero =>
                  have hdB0 : hZ * dB <= 0 := by rw [Nat.mul_zero] at hc2; exact hc2.2.2
                  have hdBz : dB = 0 := by
                    cases dB with
                    | zero => rfl
                    | succ b' =>
                        have hpos : 1 <= hZ * (b' + 1) := by rw [Nat.mul_succ]; exact Nat.le_trans hhZ (le_add_left_p _ _)
                        exact absurd (Nat.le_trans hpos hdB0) (Nat.not_succ_le_zero 0)
                  rw [hdBz, Nat.mul_zero, Nat.add_zero]
                  have hD4 := hc2.1
                  have h1 : dw * (hF + 2 * w2) <= dw * Delta3 := mul_le_mul_left_p dw (Nat.le_trans (by
                    rw [← hdh, ← hdr, ← hw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | _ => dr
                    exact pexpr_le_of_norm e ((pv 0 + pv 1) + 2 * pv 0) (4 * ((pv 0 + pv 1) + ((pv 0 + pv 1) + pv 2))) rfl) hD4)
                  have h2 : w2 * (4 * hZ) <= w2 * (2 * Delta3) := mul_le_mul_left_p w2 (Nat.le_trans (by let e : Nat -> Nat | _ => hZ; exact pexpr_le_of_norm e (4 * pv 0) (2 * (4 * pv 0)) rfl) (mul_le_mul_left_p 2 hD4))
                  exact add_le_add_p h1 h2
              | succ yz' =>
                  have hYZ1 : 1 <= yz' + 1 := succ_le_succ_p (zero_le_p yz')
                  apply le_of_mul_le_mul_left_p hhZ; apply le_of_mul_le_mul_right_p hYZ1
                  have h1 := add_le_add_left_p (hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ)) * (yz' + 1)) (mul_le_mul_right_p (mul_le_mul_left_p dh hc2.2.2) (yz' + 1))
                  have hL : hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * dB) * (yz' + 1) = hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ)) * (yz' + 1) + dh * (hZ * dB) * (yz' + 1) := by
                    let e : Nat -> Nat | 0 => hZ | 1 => dw * (hF + 2 * w2) + w2 * (4 * hZ) | 2 => dh | 3 => dB | _ => yz' + 1
                    exact pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2 * pv 3) * pv 4) (pv 0 * pv 1 * pv 4 + pv 2 * (pv 0 * pv 3) * pv 4) rfl
                  rw [hL]; refine Nat.le_trans h1 ?_
                  have hA : hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ)) * (yz' + 1) + dh * ((Delta3 + hZ) * (yz' + 1)) * (yz' + 1) =
                            hZ * dw * (hF * (yz' + 1) + 2 * w2 * (yz' + 1)) + hZ * w2 * (4 * hZ * (yz' + 1)) + dh * (Delta3 * (yz' + 1) + hZ * (yz' + 1)) * (yz' + 1) := by
                    let e : Nat -> Nat | 0 => hZ | 1 => dw | 2 => hF | 3 => w2 | 4 => yz' + 1 | 5 => dh | _ => Delta3
                    exact pexpr_eq_of_norm e (pv 0 * (pv 1 * (pv 2 + 2 * pv 3) + pv 3 * (4 * pv 0)) * pv 4 + pv 5 * ((pv 6 + pv 0) * pv 4) * pv 4)
                      (pv 0 * pv 1 * (pv 2 * pv 4 + 2 * pv 3 * pv 4) + pv 0 * pv 3 * (4 * pv 0 * pv 4) + pv 5 * (pv 6 * pv 4 + pv 0 * pv 4) * pv 4) rfl
                  have hB : hZ * (dw * Delta3 + w2 * (2 * Delta3)) * (yz' + 1) = hZ * dw * (Delta3 * (yz' + 1)) + hZ * w2 * (2 * (Delta3 * (yz' + 1))) := by
                    let e : Nat -> Nat | 0 => hZ | 1 => dw | 2 => Delta3 | 3 => w2 | _ => yz' + 1
                    exact pexpr_eq_of_norm e (pv 0 * (pv 1 * pv 2 + pv 3 * (2 * pv 2)) * pv 4) (pv 0 * pv 1 * (pv 2 * pv 4) + pv 0 * pv 3 * (2 * (pv 2 * pv 4))) rfl
                  rw [hA, hB, ← hdd]
                  have hdd_step : dh * dd * (yz' + 1) <= hZ * dw * dd + hZ * w2 * (2 * dd) := by
                    have h1 : dh * (yz' + 1) <= hZ * hF := mul_le_mul_p (by rw [← hdh]; exact le_add_left_p hF dh) hYZ
                    have h2 := mul_le_mul_right_p h1 dd
                    have hL : dh * dd * (yz' + 1) = dh * (yz' + 1) * dd := by let e : Nat -> Nat | 0 => dh | 1 => dd | _ => yz' + 1; exact pexpr_eq_of_norm e (pv 0 * pv 1 * pv 2) (pv 0 * pv 2 * pv 1) rfl
                    have hR : hZ * hF * dd <= hZ * dw * dd + hZ * w2 * (2 * dd) := by rw [← hw]; let e : Nat -> Nat | 0 => hZ | 1 => w2 | 2 => dw | _ => dd; exact pexpr_le_of_norm e (pv 0 * (pv 1 + pv 2) * pv 3) (pv 0 * pv 2 * pv 3 + pv 0 * pv 1 * (2 * pv 3)) rfl
                    rw [hL]; exact Nat.le_trans h2 hR
                  have h0_deg3 : dw * (hF * (yz' + 1) + 2 * w2 * (yz' + 1)) + w2 * (4 * hZ * (yz' + 1)) + dh * (hZ + 3 * (yz' + 1)) * (yz' + 1) <=
                                 dw * (hZ * hZ + 2 * hZ * (yz' + 1)) + w2 * (2 * (hZ * hZ + 2 * hZ * (yz' + 1))) := by
                    cases Nat.le_total (yz' + 1) w2 with
                    | inl hyw =>
                        cases exists_add_of_le_p hyw with
                        | intro df hdf =>
                            rw [← hdh, ← hdr, ← hw, ← hdf]; let e : Nat -> Nat | 0 => yz' + 1 | 1 => df | 2 => dw | _ => dr
                            exact pexpr_le_of_norm e _ _ pc_c2b_1
                    | inr hwy =>
                        cases exists_add_of_le_p hwy with
                        | intro df hdf =>
                            have hdf_dw : df <= dw := le_of_add_le_add_left_p (c := w2) (by rw [hdf, hw]; exact hYZ)
                            cases exists_add_of_le_p hdf_dw with
                            | intro dt hdt =>
                                rw [← hdh, ← hdr, ← hw, ← hdf, ← hdt]; let e : Nat -> Nat | 0 => w2 | 1 => df | 2 => dt | _ => dr
                                exact pexpr_le_of_norm e _ _ pc_c2b_2
                  have h0 : hZ * dw * (hF * (yz' + 1) + 2 * w2 * (yz' + 1)) + hZ * w2 * (4 * hZ * (yz' + 1)) + dh * ((hZ * hZ + 2 * hZ * (yz' + 1)) + hZ * (yz' + 1)) * (yz' + 1) <=
                            hZ * dw * (hZ * hZ + 2 * hZ * (yz' + 1)) + hZ * w2 * (2 * (hZ * hZ + 2 * hZ * (yz' + 1))) := by
                    have hmul := mul_le_mul_left_p hZ h0_deg3
                    let e : Nat -> Nat | 0 => hZ | 1 => dw | 2 => hF * (yz' + 1) + 2 * w2 * (yz' + 1) | 3 => w2 | 4 => yz' + 1 | 5 => dh | _ => hZ * hZ + 2 * hZ * (yz' + 1)
                    have hL3 : hZ * dw * (hF * (yz' + 1) + 2 * w2 * (yz' + 1)) + hZ * w2 * (4 * hZ * (yz' + 1)) + dh * ((hZ * hZ + 2 * hZ * (yz' + 1)) + hZ * (yz' + 1)) * (yz' + 1) =
                               hZ * (dw * (hF * (yz' + 1) + 2 * w2 * (yz' + 1)) + w2 * (4 * hZ * (yz' + 1)) + dh * (hZ + 3 * (yz' + 1)) * (yz' + 1)) :=
                      pexpr_eq_of_norm e (pv 0 * pv 1 * pv 2 + pv 0 * pv 3 * (4 * pv 0 * pv 4) + pv 5 * ((pv 0 * pv 0 + 2 * pv 0 * pv 4) + pv 0 * pv 4) * pv 4)
                        (pv 0 * (pv 1 * pv 2 + pv 3 * (4 * pv 0 * pv 4) + pv 5 * (pv 0 + 3 * pv 4) * pv 4)) rfl
                    have hR3 : hZ * (dw * (hZ * hZ + 2 * hZ * (yz' + 1)) + w2 * (2 * (hZ * hZ + 2 * hZ * (yz' + 1)))) =
                               hZ * dw * (hZ * hZ + 2 * hZ * (yz' + 1)) + hZ * w2 * (2 * (hZ * hZ + 2 * hZ * (yz' + 1))) :=
                      pexpr_eq_of_norm e (pv 0 * (pv 1 * pv 6 + pv 3 * (2 * pv 6))) (pv 0 * pv 1 * pv 6 + pv 0 * pv 3 * (2 * pv 6)) rfl
                    rw [hL3, ← hR3]; exact hmul
                  have hadd := add_le_add_p h0 hdd_step
                  let e : Nat -> Nat | 0 => hZ | 1 => dw | 2 => hF * (yz' + 1) + 2 * w2 * (yz' + 1) | 3 => w2 | 4 => 4 * hZ * (yz' + 1) | 5 => dh | 6 => hZ * hZ + 2 * hZ * (yz' + 1) | 7 => dd | 8 => hZ * (yz' + 1) | _ => yz' + 1
                  have hL2 : hZ * dw * (hF * (yz' + 1) + 2 * w2 * (yz' + 1)) + hZ * w2 * (4 * hZ * (yz' + 1)) + dh * (hZ * hZ + 2 * hZ * (yz' + 1) + dd + hZ * (yz' + 1)) * (yz' + 1) =
                             (hZ * dw * (hF * (yz' + 1) + 2 * w2 * (yz' + 1)) + hZ * w2 * (4 * hZ * (yz' + 1)) + dh * ((hZ * hZ + 2 * hZ * (yz' + 1)) + hZ * (yz' + 1)) * (yz' + 1)) + dh * dd * (yz' + 1) :=
                    pexpr_eq_of_norm e (pv 0 * pv 1 * pv 2 + pv 0 * pv 3 * pv 4 + pv 5 * (pv 6 + pv 7 + pv 8) * pv 9) ((pv 0 * pv 1 * pv 2 + pv 0 * pv 3 * pv 4 + pv 5 * (pv 6 + pv 8) * pv 9) + pv 5 * pv 7 * pv 9) rfl
                  have hR2 : (hZ * dw * (hZ * hZ + 2 * hZ * (yz' + 1)) + hZ * w2 * (2 * (hZ * hZ + 2 * hZ * (yz' + 1)))) + (hZ * dw * dd + hZ * w2 * (2 * dd)) =
                             hZ * dw * (hZ * hZ + 2 * hZ * (yz' + 1) + dd) + hZ * w2 * (2 * (hZ * hZ + 2 * hZ * (yz' + 1) + dd)) :=
                    pexpr_eq_of_norm e ((pv 0 * pv 1 * pv 6 + pv 0 * pv 3 * (2 * pv 6)) + (pv 0 * pv 1 * pv 7 + pv 0 * pv 3 * (2 * pv 7))) (pv 0 * pv 1 * (pv 6 + pv 7) + pv 0 * pv 3 * (2 * (pv 6 + pv 7))) rfl
                  rw [hL2, ← hR2]; exact hadd

end TrevIuEffectiveQuarterTower
