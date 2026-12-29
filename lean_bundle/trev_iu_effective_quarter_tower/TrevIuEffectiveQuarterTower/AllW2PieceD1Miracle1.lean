-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Piece D1 Miracle 1 Helper):
-- `w_2 >= hF`, `dw2 <= hZ`, `R0 <= 2*hF + dw2`, `3*hZ <= Delta3` => `P1_Ac_ed` reduced inequality.
-- Uses shared `AllW2Miracle1Core` + 1-line completing-the-square Trapezoid proofs (zero interpolation!).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceD1Miracle1C2

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Piece D1 Miracle 1 (`w_2 >= hF`, `dw2 <= hZ`, `R0 <= 2*hF + dw2`, `3*hZ <= Delta3`):
    Proves `hF * (2*hZ + 2*x + t) + def_t <= x*R0 + dw2*a + hF*(2*hF + dtot + 2*Delta3)`. -/
theorem Internal.pieceD1_miracle1_core
    {s hF hZ x w2 dw2 R0 t dtot a Delta3 YZ dy dg AY dB def_t : Nat}
    (hhF : 1 <= hF) (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s) (hw : hF + dw2 = w2)
    (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ) (h3hZ : 3 * hZ <= Delta3)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) (ht : t <= hF + hZ)
    (hdB_le : dB <= dtot) (hdef : def_t <= YZ * dtot + dg * dB)
    (hD1 : (hZ * (AY + dB) <= Delta3 * YZ) ∨ (2 * YZ <= hZ ∧ 4 * hZ <= Delta3 ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ))
    (hk3 : (3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ (AY + dB) + 4 * hZ <= 4 * YZ + Delta3) ∨ 4 * hZ <= Delta3)
    (hcII : dy * dtot <= (YZ + hF) * w2)
    (h1B : 2 * Delta3 + 3 * dtot <= R0 + a + 2 * x + 3 * hZ)
    (hdw2_hZ : dw2 <= hZ) (hR0_le : R0 <= 2 * hF + dw2) :
    hF * (2 * hZ + 2 * x + t) + def_t <= x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3) := by
  have hhZ : 1 <= hZ := Nat.le_trans hhF (by rw [← hdg, ← hYZ_F, Nat.add_assoc]; exact le_add_right_p hF (dy + dg))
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
            have hdef_ub : 2 * def_t <= 2 * hF * dtot + (2 * ((YZ + hF) * w2) + 2 * (dg * dB)) := by
              have h1 : def_t <= hF * dtot + ((YZ + hF) * w2 + dg * dB) := by
                have hA : YZ * dtot + dg * dB = hF * dtot + (dy * dtot + dg * dB) := by rw [← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dtot | _ => dg * dB; exact pexpr_eq_of_norm e ((pv 0 + pv 1) * pv 2 + pv 3) (pv 0 * pv 2 + (pv 1 * pv 2 + pv 3)) rfl
                exact Nat.le_trans hdef (by rw [hA]; exact add_le_add_left_p _ (add_le_add_right_p hcII _))
              have h2 := mul_le_mul_left_p 2 h1
              let e : Nat -> Nat | 0 => hF | 1 => dtot | 2 => (YZ + hF) * w2 | _ => dg * dB
              have hR : 2 * (hF * dtot + ((YZ + hF) * w2 + dg * dB)) = 2 * hF * dtot + (2 * ((YZ + hF) * w2) + 2 * (dg * dB)) :=
                pexpr_eq_of_norm e (2 * (pv 0 * pv 1 + (pv 2 + pv 3))) (2 * pv 0 * pv 1 + (2 * pv 2 + 2 * pv 3)) rfl
              rw [hR] at h2; exact h2
            suffices hbase : 2 * dw2 * R0 + 6 * dw2 * hZ + 4 * hF * hZ + (2 * hF + dr + dw2) * (hF + hZ) + 2 * ((YZ + hF) * w2) + 2 * (dg * dB) <=
                             4 * dw2 * Delta3 + 2 * hF * (2 * hF + 2 * Delta3) by
              refine Nat.le_trans (add_le_add_left_p _ hdef_ub) ?_
              have hL : 2 * dw2 * R0 + 6 * dw2 * hZ + 4 * hF * hZ + (2 * hF + dr + dw2) * (hF + hZ) + (2 * hF * dtot + (2 * ((YZ + hF) * w2) + 2 * (dg * dB))) =
                        (2 * dw2 * R0 + 6 * dw2 * hZ + 4 * hF * hZ + (2 * hF + dr + dw2) * (hF + hZ) + 2 * ((YZ + hF) * w2) + 2 * (dg * dB)) + 2 * hF * dtot := by
                let e : Nat -> Nat | 0 => 2 * dw2 * R0 + 6 * dw2 * hZ + 4 * hF * hZ + (2 * hF + dr + dw2) * (hF + hZ) | 1 => 2 * hF * dtot | 2 => 2 * ((YZ + hF) * w2) | _ => 2 * (dg * dB)
                exact pexpr_eq_of_norm e (pv 0 + (pv 1 + (pv 2 + pv 3))) ((pv 0 + pv 2 + pv 3) + pv 1) rfl
              rw [hL]; refine Nat.le_trans (add_le_add_right_p hbase _) ?_
              let e : Nat -> Nat | 0 => dw2 | 1 => Delta3 | 2 => hF | _ => dtot
              exact pexpr_le_of_norm e ((4 * pv 0 * pv 1 + 2 * pv 2 * (2 * pv 2 + 2 * pv 1)) + 2 * pv 2 * pv 3) (2 * pv 0 * (2 * pv 1 + 3 * pv 3) + 2 * pv 2 * (2 * pv 2 + pv 3 + 2 * pv 1)) rfl
            -- Normalize `2 * hbase + R0 * (2*hF + 2*hZ)`:
            have h2hF_eq : 2 * hF = 4 * dw2 + r2 + dr := by
              apply add_right_cancel_p (c := dw2); rw [← hdr, ← hr2]
              let e : Nat -> Nat | 0 => dw2 | 1 => r2 | _ => dr; exact pexpr_eq_of_norm e ((5 * pv 0 + pv 1) + pv 2) ((4 * pv 0 + pv 1 + pv 2) + pv 0) rfl
            have hSa : (2 * hF + dr + dw2) + R0 = 2 * (2 * hF) + 2 * dw2 := by
              have h1 : (2 * hF + dr + dw2) + R0 = 2 * hF + (R0 + dr) + dw2 := by let e : Nat -> Nat | 0 => hF | 1 => dr | 2 => dw2 | _ => R0; exact pexpr_eq_of_norm e ((2 * pv 0 + pv 1 + pv 2) + pv 3) (2 * pv 0 + (pv 3 + pv 1) + pv 2) rfl
              rw [h1, hdr]; let e : Nat -> Nat | 0 => hF | _ => dw2; exact pexpr_eq_of_norm e (2 * pv 0 + (2 * pv 0 + pv 1) + pv 1) (2 * (2 * pv 0) + 2 * pv 1) rfl
            have h2hZ_eq : 2 * hZ = 2 * hF + (2 * dy + 2 * dg) := by rw [← hdg, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2)) (2 * pv 0 + (2 * pv 1 + 2 * pv 2)) rfl
            have hS_lo : 6 * dw2 <= 2 * dy + 2 * dg := by
              have h1 := mul_le_mul_left_p 2 h3dw
              rw [Nat.left_distrib] at h1; exact Nat.le_trans (by let e : Nat -> Nat | _ => dw2; exact pexpr_le_of_norm e (6 * pv 0) (2 * (3 * pv 0)) rfl) h1
            have hS_hi : 2 * dy + 2 * dg <= 6 * dw2 + r2 := by
              rw [← Nat.left_distrib]; refine Nat.le_trans h2hZ_s ?_; rw [← hr2]
              let e : Nat -> Nat | 0 => dw2 | _ => r2; exact pexpr_le_of_norm e ((5 * pv 0 + pv 1) + pv 0) (6 * pv 0 + pv 1) rfl
            cases exists_add_of_le_p hS_lo with
            | intro u1 hu1 =>
              have hu1_r2 : u1 <= r2 := le_of_add_le_add_left_p (c := 6 * dw2) (by rw [hu1]; exact hS_hi)
              cases exists_add_of_le_p hu1_r2 with
              | intro u2 hu2 =>
                  have h2hF_u : 2 * hF = 4 * dw2 + (u1 + u2) + dr := by rw [h2hF_eq, ← hu2]
                  have hR0_u : R0 = 5 * dw2 + (u1 + u2) := by rw [← hr2, ← hu2]
                  have h2hZ_u : 2 * hZ = 2 * hF + (6 * dw2 + u1) := by rw [h2hZ_eq, ← hu1]
                  have h2YZ_u : 2 * YZ = 2 * hF + 2 * dy := by rw [← hYZ_F, Nat.left_distrib]
                  -- Reduce `hbase` to the doubled form `2*hbase + R0*(2*hF + 2*hZ)`!
                  apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1))
                  apply le_of_add_le_add_right_p (c := R0 * (2 * hF + 2 * hZ))
                  have hL_dbl : 2 * (2 * dw2 * R0 + 6 * dw2 * hZ + 4 * hF * hZ + (2 * hF + dr + dw2) * (hF + hZ) + 2 * ((YZ + hF) * w2) + 2 * (dg * dB)) + R0 * (2 * hF + 2 * hZ) =
                                4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * dg * dB + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) := by
                    rw [← hSa, ← hw]; let e : Nat -> Nat | 0 => dw2 | 1 => R0 | 2 => hZ | 3 => hF | 4 => 2 * hF + dr + dw2 | 5 => YZ | 6 => dg | _ => dB
                    exact pexpr_eq_of_norm e (2 * (2 * pv 0 * pv 1 + 6 * pv 0 * pv 2 + 4 * pv 3 * pv 2 + pv 4 * (pv 3 + pv 2) + 2 * ((pv 5 + pv 3) * (pv 3 + pv 0)) + 2 * (pv 6 * pv 7)) + pv 1 * (2 * pv 3 + 2 * pv 2))
                      (4 * pv 0 * pv 1 + (pv 4 + pv 1) * (2 * pv 3 + 2 * pv 2) + (2 * pv 5 + 2 * pv 3) * (2 * pv 3 + 2 * pv 0) + 4 * pv 6 * pv 7 + (6 * pv 0 * (2 * pv 2) + 2 * (2 * pv 3) * (2 * pv 2))) rfl
                  have hR_dbl : 2 * (4 * dw2 * Delta3 + 2 * hF * (2 * hF + 2 * Delta3)) + R0 * (2 * hF + 2 * hZ) =
                                (8 * dw2 + 4 * (2 * hF)) * Delta3 + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) := by
                    let e : Nat -> Nat | 0 => dw2 | 1 => Delta3 | 2 => hF | 3 => R0 | _ => hZ
                    exact pexpr_eq_of_norm e (2 * (4 * pv 0 * pv 1 + 2 * pv 2 * (2 * pv 2 + 2 * pv 1)) + pv 3 * (2 * pv 2 + 2 * pv 4)) ((8 * pv 0 + 4 * (2 * pv 2)) * pv 1 + (2 * pv 2) * (2 * (2 * pv 2)) + pv 3 * (2 * pv 2 + 2 * pv 4)) rfl
                  rw [hL_dbl, hR_dbl]
                  -- Reusable 1-line `C1_4hZ` proof (`4*dg*(4*YZ)`):
                  have h_at4 : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * (2 * dg) * (2 * YZ) <=
                               10 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) := by
                    apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 15))
                    apply le_of_add_le_add_right_p (c := 16 * (4 * (2 * dy) * (2 * YZ)) + (8 * (2 * dy) * (8 * (2 * dy)) + (14 * dw2 + u1) * (14 * dw2 + u1)))
                    have hsq := two_mul_le_sq_m1 (8 * (2 * dy)) (14 * dw2 + u1)
                    have hmain : 16 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * (6 * dw2 + u1) * (2 * YZ)) +
                                 (8 * (2 * dy) * (8 * (2 * dy)) + (14 * dw2 + u1) * (14 * dw2 + u1)) <=
                                 16 * (10 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dy) * (2 * YZ)) +
                                 2 * (8 * (2 * dy)) * (14 * dw2 + u1) := by
                      rw [h2YZ_u, h2hZ_u, h2hF_u, hR0_u]; let e : Nat -> Nat | 0 => dw2 | 1 => u1 | 2 => u2 | 3 => dr | _ => 2 * dy
                      exact pexpr_le_of_norm e _ _ d1_tr_c1_4_sos_exact
                    have hL_eq : 16 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * (2 * dg) * (2 * YZ)) +
                                 (16 * (4 * (2 * dy) * (2 * YZ)) + (8 * (2 * dy) * (8 * (2 * dy)) + (14 * dw2 + u1) * (14 * dw2 + u1))) =
                                 16 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * (6 * dw2 + u1) * (2 * YZ)) +
                                 (8 * (2 * dy) * (8 * (2 * dy)) + (14 * dw2 + u1) * (14 * dw2 + u1)) := by
                      rw [hu1]; let e : Nat -> Nat | 0 => 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) | 1 => 2 * dg | 2 => 2 * YZ | 3 => 2 * dy | _ => 8 * (2 * dy) * (8 * (2 * dy)) + (14 * dw2 + u1) * (14 * dw2 + u1)
                      exact pexpr_eq_of_norm e (16 * (pv 0 + 4 * pv 1 * pv 2) + (16 * (4 * pv 3 * pv 2) + pv 4)) (16 * (pv 0 + 4 * (pv 3 + pv 1) * pv 2) + pv 4) rfl
                    have hR_eq : 16 * (10 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dy) * (2 * YZ)) + (8 * (2 * dy) * (8 * (2 * dy)) + (14 * dw2 + u1) * (14 * dw2 + u1)) =
                                 16 * (10 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ)) + (16 * (4 * (2 * dy) * (2 * YZ)) + (8 * (2 * dy) * (8 * (2 * dy)) + (14 * dw2 + u1) * (14 * dw2 + u1))) := by
                      let e : Nat -> Nat | 0 => 10 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) | 1 => 4 * (2 * dy) * (2 * YZ) | _ => 8 * (2 * dy) * (8 * (2 * dy)) + (14 * dw2 + u1) * (14 * dw2 + u1)
                      exact pexpr_eq_of_norm e (16 * (pv 0 + pv 1) + pv 2) (16 * pv 0 + (16 * pv 1 + pv 2)) rfl
                    rw [hL_eq, ← hR_eq]; exact Nat.le_trans hmain (add_le_add_left_p _ hsq)
                  cases hD1 with
                  | inr hc2 => exact pieceD1_tr_c2_core hhZ hYZ_F hdg hr2 h2hF_eq h2YZ_u hS_hi hc2
                  | inl hc1 =>
                      have hdB_c1 : hZ * dB <= Delta3 * YZ := Nat.le_trans (mul_le_mul_left_p hZ (le_add_left_p AY dB)) hc1
                      cases hk3 with
                      | inr h4hZ =>
                          cases exists_add_of_le_p h4hZ with
                          | intro dd hdd =>
                              apply le_of_mul_le_mul_left_p hhZ
                              have h1 := add_le_add_left_p (hZ * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)))) (mul_le_mul_left_p (4 * dg) hdB_c1)
                              have hL : hZ * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * dg * dB + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ))) =
                                        hZ * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ))) + 4 * dg * (hZ * dB) := by
                                let e : Nat -> Nat | 0 => hZ | 1 => 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) | 2 => dg | 3 => dB | _ => 6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)
                                exact pexpr_eq_of_norm e (pv 0 * (pv 1 + 4 * pv 2 * pv 3 + pv 4)) (pv 0 * (pv 1 + pv 4) + 4 * pv 2 * (pv 0 * pv 3)) rfl
                              rw [hL]; refine Nat.le_trans h1 ?_; rw [← hdd]
                              have hdd_ge : 4 * dg * (dd * YZ) <= hZ * ((8 * dw2 + 4 * (2 * hF)) * dd) := by
                                have hA : dg <= hZ := by rw [← hdg]; exact le_add_left_p YZ dg
                                have hB : 4 * YZ <= 8 * dw2 + 4 * (2 * hF) := by
                                  have h0 : 2 * YZ <= 2 * hF + (6 * dw2 + r2) := by rw [h2YZ_u]; exact add_le_add_left_p _ (Nat.le_trans (le_add_right_p (2 * dy) (2 * dg)) hS_hi)
                                  have h42 : 4 * YZ = 2 * (2 * YZ) := by let e : Nat -> Nat | _ => YZ; exact pexpr_eq_of_norm e (4 * pv 0) (2 * (2 * pv 0)) rfl
                                  rw [h42]; refine Nat.le_trans (mul_le_mul_left_p 2 h0) ?_
                                  rw [h2hF_eq]; let e : Nat -> Nat | 0 => dw2 | 1 => r2 | _ => dr
                                  exact pexpr_le_of_norm e (2 * ((4 * pv 0 + pv 1 + pv 2) + (6 * pv 0 + pv 1))) (8 * pv 0 + 4 * (4 * pv 0 + pv 1 + pv 2)) rfl
                                have hM := mul_le_mul_right_p (mul_le_mul_p hA hB) dd
                                let e : Nat -> Nat | 0 => dg | 1 => dd | 2 => YZ | 3 => hZ | _ => 8 * dw2 + 4 * (2 * hF)
                                have hL2 : 4 * dg * (dd * YZ) = dg * (4 * YZ) * dd := pexpr_eq_of_norm e (4 * pv 0 * (pv 1 * pv 2)) (pv 0 * (4 * pv 2) * pv 1) rfl
                                have hR2 : hZ * (8 * dw2 + 4 * (2 * hF)) * dd = hZ * ((8 * dw2 + 4 * (2 * hF)) * dd) := by rw [mul_assoc_p]
                                rw [hL2, ← hR2]; exact hM
                              have hadd := add_le_add_p (mul_le_mul_left_p hZ h_at4) hdd_ge
                              let e : Nat -> Nat | 0 => hZ | 1 => 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) | 2 => dw2 | 3 => hF | 4 => dg | 5 => dd | 6 => YZ | _ => R0
                              have hL3 : hZ * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ))) + 4 * dg * ((4 * hZ + dd) * YZ) =
                                         (hZ * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * (2 * dg) * (2 * YZ)) + 4 * dg * (dd * YZ)) + hZ * (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) :=
                                pexpr_eq_of_norm e (pv 0 * (pv 1 + (6 * pv 2 * (2 * pv 0) + 2 * (2 * pv 3) * (2 * pv 0))) + 4 * pv 4 * ((4 * pv 0 + pv 5) * pv 6))
                                  ((pv 0 * (pv 1 + 4 * (2 * pv 4) * (2 * pv 6)) + 4 * pv 4 * (pv 5 * pv 6)) + pv 0 * (6 * pv 2 * (2 * pv 0) + 2 * (2 * pv 3) * (2 * pv 0))) rfl
                              have hR3 : (hZ * (10 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ)) + hZ * ((8 * dw2 + 4 * (2 * hF)) * dd)) + hZ * (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) =
                                         hZ * ((8 * dw2 + 4 * (2 * hF)) * (4 * hZ + dd) + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ)) :=
                                pexpr_eq_of_norm e ((pv 0 * (10 * pv 2 * (2 * pv 0) + (2 * pv 3) * (2 * (2 * pv 3) + 6 * (2 * pv 0)) + pv 7 * (2 * pv 3 + 2 * pv 0)) + pv 0 * ((8 * pv 2 + 4 * (2 * pv 3)) * pv 5)) + pv 0 * (6 * pv 2 * (2 * pv 0) + 2 * (2 * pv 3) * (2 * pv 0)))
                                  (pv 0 * ((8 * pv 2 + 4 * (2 * pv 3)) * (4 * pv 0 + pv 5) + (2 * pv 3) * (2 * (2 * pv 3)) + pv 7 * (2 * pv 3 + 2 * pv 0))) rfl
                              rw [hL3, ← hR3]; exact add_le_add_right_p hadd _
                      | inl hk =>
                          have hdB_k3 : dB + 4 * dg <= Delta3 := by
                            have h1 : dB + 4 * hZ <= 4 * YZ + Delta3 := Nat.le_trans (add_le_add_right_p (le_add_left_p AY dB) (4 * hZ)) hk.2.2
                            apply le_of_add_le_add_left_p (c := 4 * YZ)
                            have hL : 4 * YZ + (dB + 4 * dg) = dB + 4 * hZ := by rw [← hdg]; let e : Nat -> Nat | 0 => YZ | 1 => dB | _ => dg; exact pexpr_eq_of_norm e (4 * pv 0 + (pv 1 + 4 * pv 2)) (pv 1 + 4 * (pv 0 + pv 2)) rfl
                            rw [hL]; exact h1
                          apply le_of_add_le_add_right_p (c := 4 * (2 * dg) * (2 * dg))
                          have h1 : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * dg * dB + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + 4 * (2 * dg) * (2 * dg) <=
                                    4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + 4 * dg * Delta3 := by
                            have hL : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * dg * dB + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + 4 * (2 * dg) * (2 * dg) =
                                      4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + 4 * dg * (dB + 4 * dg) := by
                              let e : Nat -> Nat | 0 => 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) | 1 => dg | 2 => dB | _ => 6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)
                              exact pexpr_eq_of_norm e (pv 0 + 4 * pv 1 * pv 2 + pv 3 + 4 * (2 * pv 1) * (2 * pv 1)) (pv 0 + pv 3 + 4 * pv 1 * (pv 2 + 4 * pv 1)) rfl
                            rw [hL]; exact add_le_add_left_p _ (mul_le_mul_left_p (4 * dg) hdB_k3)
                          refine Nat.le_trans h1 ?_
                          have h_at3 : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 3 * (2 * dg) * (2 * hZ) <=
                                       6 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 4 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg) := by
                            apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 15))
                            apply le_of_add_le_add_right_p (c := 16 * (3 * (2 * dy) * (2 * hZ) + 8 * (6 * dw2 + u1) * (2 * dy)) + (8 * (2 * dy) * (8 * (2 * dy)) + (24 * dw2 + 3 * u1) * (24 * dw2 + 3 * u1)))
                            have hsq := two_mul_le_sq_m1 (8 * (2 * dy)) (24 * dw2 + 3 * u1)
                            have hmain : 16 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 3 * (6 * dw2 + u1) * (2 * hZ) + 8 * (6 * dw2 + u1) * (2 * dy)) +
                                         (8 * (2 * dy) * (8 * (2 * dy)) + (24 * dw2 + 3 * u1) * (24 * dw2 + 3 * u1)) <=
                                         16 * (6 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 4 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) + 3 * (2 * dy) * (2 * hZ) + 4 * ((6 * dw2 + u1) * (6 * dw2 + u1) + (2 * dy) * (2 * dy))) +
                                         2 * (8 * (2 * dy)) * (24 * dw2 + 3 * u1) := by
                              rw [h2YZ_u, h2hZ_u, h2hF_u, hR0_u]; let e : Nat -> Nat | 0 => dw2 | 1 => u1 | 2 => u2 | 3 => dr | _ => 2 * dy
                              exact pexpr_le_of_norm e _ _ d1_tr_k3_3_sos_exact
                            have hL_eq : 16 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 3 * (2 * dg) * (2 * hZ)) +
                                         (16 * (3 * (2 * dy) * (2 * hZ) + 8 * (6 * dw2 + u1) * (2 * dy)) + (8 * (2 * dy) * (8 * (2 * dy)) + (24 * dw2 + 3 * u1) * (24 * dw2 + 3 * u1))) =
                                         16 * (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 3 * (6 * dw2 + u1) * (2 * hZ) + 8 * (6 * dw2 + u1) * (2 * dy)) +
                                         (8 * (2 * dy) * (8 * (2 * dy)) + (24 * dw2 + 3 * u1) * (24 * dw2 + 3 * u1)) := by
                              rw [hu1]; let e : Nat -> Nat | 0 => 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) | 1 => 2 * dg | 2 => 2 * hZ | 3 => 2 * dy | _ => 8 * (2 * dy) * (8 * (2 * dy)) + (24 * dw2 + 3 * u1) * (24 * dw2 + 3 * u1)
                              exact pexpr_eq_of_norm e (16 * (pv 0 + 3 * pv 1 * pv 2) + (16 * (3 * pv 3 * pv 2 + 8 * (pv 3 + pv 1) * pv 3) + pv 4)) (16 * (pv 0 + 3 * (pv 3 + pv 1) * pv 2 + 8 * (pv 3 + pv 1) * pv 3) + pv 4) rfl
                            have hR_eq : 16 * (6 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 4 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) + 3 * (2 * dy) * (2 * hZ) + 4 * ((6 * dw2 + u1) * (6 * dw2 + u1) + (2 * dy) * (2 * dy))) +
                                         (8 * (2 * dy) * (8 * (2 * dy)) + (24 * dw2 + 3 * u1) * (24 * dw2 + 3 * u1)) =
                                         16 * (6 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 4 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg)) +
                                         (16 * (3 * (2 * dy) * (2 * hZ) + 8 * (6 * dw2 + u1) * (2 * dy)) + (8 * (2 * dy) * (8 * (2 * dy)) + (24 * dw2 + 3 * u1) * (24 * dw2 + 3 * u1))) := by
                              rw [hu1]; let e : Nat -> Nat | 0 => 6 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 4 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) | 1 => 2 * dy | 2 => 2 * dg | 3 => 2 * hZ | _ => 8 * (2 * dy) * (8 * (2 * dy)) + (24 * dw2 + 3 * u1) * (24 * dw2 + 3 * u1)
                              exact pexpr_eq_of_norm e (16 * (pv 0 + 3 * pv 1 * pv 3 + 4 * ((pv 1 + pv 2) * (pv 1 + pv 2) + pv 1 * pv 1)) + pv 4)
                                (16 * (pv 0 + 4 * pv 2 * pv 2) + (16 * (3 * pv 1 * pv 3 + 8 * (pv 1 + pv 2) * pv 1) + pv 4)) rfl
                            rw [hL_eq, ← hR_eq]; exact Nat.le_trans hmain (add_le_add_left_p _ hsq)
                          -- Affine interpolation in `Delta3` on `[3*hZ, 4*hZ]` using `h_at3` and `h_at4`!
                          cases exists_add_of_le_p hk.1 with
                          | intro d1 hd1 =>
                            cases exists_add_of_le_p hk.2.1 with
                            | intro d2 hd2 =>
                                have hsum : 3 * hZ + (d1 + d2) = 4 * hZ := by rw [← Nat.add_assoc, hd1, hd2]
                                have h3_end : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + 4 * dg * (3 * hZ) <=
                                              (8 * dw2 + 4 * (2 * hF)) * (3 * hZ) + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg) := by
                                  have hadd := add_le_add_right_p h_at3 (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ))
                                  let e : Nat -> Nat | 0 => 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) | 1 => dg | 2 => hZ | 3 => dw2 | 4 => hF | _ => R0
                                  have hL : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + 4 * dg * (3 * hZ) =
                                            (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 3 * (2 * dg) * (2 * hZ)) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) :=
                                    pexpr_eq_of_norm e (pv 0 + (6 * pv 3 * (2 * pv 2) + 2 * (2 * pv 4) * (2 * pv 2)) + 4 * pv 1 * (3 * pv 2)) ((pv 0 + 3 * (2 * pv 1) * (2 * pv 2)) + (6 * pv 3 * (2 * pv 2) + 2 * (2 * pv 4) * (2 * pv 2))) rfl
                                  have hR : (6 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 4 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg)) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) =
                                            (8 * dw2 + 4 * (2 * hF)) * (3 * hZ) + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg) :=
                                    pexpr_eq_of_norm e ((6 * pv 3 * (2 * pv 2) + (2 * pv 4) * (2 * (2 * pv 4) + 4 * (2 * pv 2)) + pv 5 * (2 * pv 4 + 2 * pv 2) + 4 * (2 * pv 1) * (2 * pv 1)) + (6 * pv 3 * (2 * pv 2) + 2 * (2 * pv 4) * (2 * pv 2)))
                                      ((8 * pv 3 + 4 * (2 * pv 4)) * (3 * pv 2) + (2 * pv 4) * (2 * (2 * pv 4)) + pv 5 * (2 * pv 4 + 2 * pv 2) + 4 * (2 * pv 1) * (2 * pv 1)) rfl
                                  rw [hL, ← hR]; exact hadd
                                have h4_end : (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + 4 * dg * (3 * hZ)) + 4 * dg * (d1 + d2) <=
                                              ((8 * dw2 + 4 * (2 * hF)) * (3 * hZ) + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg)) + (8 * dw2 + 4 * (2 * hF)) * (d1 + d2) := by
                                  have hadd := add_le_add_right_p h_at4 (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ) + 4 * (2 * dg) * (2 * dg))
                                  have hL : (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + 4 * dg * (3 * hZ)) + 4 * dg * (d1 + d2) =
                                            (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + 4 * (2 * dg) * (2 * YZ)) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ) + 4 * (2 * dg) * (2 * dg)) := by
                                    have hdg4 : 4 * dg * (3 * hZ) + 4 * dg * (d1 + d2) = 4 * (2 * dg) * (2 * YZ) + 4 * (2 * dg) * (2 * dg) := by
                                      rw [← Nat.left_distrib, hsum, ← hdg]; let e : Nat -> Nat | 0 => dg | _ => YZ
                                      exact pexpr_eq_of_norm e (4 * pv 0 * (4 * (pv 1 + pv 0))) (4 * (2 * pv 0) * (2 * pv 1) + 4 * (2 * pv 0) * (2 * pv 0)) rfl
                                    let e : Nat -> Nat | 0 => 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) | 1 => 6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ) | 2 => 4 * dg * (3 * hZ) | 3 => 4 * dg * (d1 + d2) | 4 => 4 * (2 * dg) * (2 * YZ) | _ => 4 * (2 * dg) * (2 * dg)
                                    have hA : (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + 4 * dg * (3 * hZ)) + 4 * dg * (d1 + d2) =
                                              4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + (4 * dg * (3 * hZ) + 4 * dg * (d1 + d2)) := by rw [Nat.add_assoc]
                                    rw [hA, hdg4]; exact pexpr_eq_of_norm e (pv 0 + pv 1 + (pv 4 + pv 5)) ((pv 0 + pv 4) + (pv 1 + pv 5)) rfl
                                  have hR : (10 * dw2 * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 6 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ)) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ) + 4 * (2 * dg) * (2 * dg)) =
                                            ((8 * dw2 + 4 * (2 * hF)) * (3 * hZ) + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg)) + (8 * dw2 + 4 * (2 * hF)) * (d1 + d2) := by
                                    have hC4 : (8 * dw2 + 4 * (2 * hF)) * (3 * hZ) + (8 * dw2 + 4 * (2 * hF)) * (d1 + d2) = (8 * dw2 + 4 * (2 * hF)) * (4 * hZ) := by rw [← Nat.left_distrib, hsum]
                                    have hR2 : ((8 * dw2 + 4 * (2 * hF)) * (3 * hZ) + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg)) + (8 * dw2 + 4 * (2 * hF)) * (d1 + d2) =
                                               ((8 * dw2 + 4 * (2 * hF)) * (3 * hZ) + (8 * dw2 + 4 * (2 * hF)) * (d1 + d2)) + ((2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg)) := by
                                      let e : Nat -> Nat | 0 => (8 * dw2 + 4 * (2 * hF)) * (3 * hZ) | 1 => (2 * hF) * (2 * (2 * hF)) | 2 => R0 * (2 * hF + 2 * hZ) | 3 => 4 * (2 * dg) * (2 * dg) | _ => (8 * dw2 + 4 * (2 * hF)) * (d1 + d2)
                                      exact pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2 + pv 3) + pv 4) ((pv 0 + pv 4) + (pv 1 + pv 2 + pv 3)) rfl
                                    rw [hR2, hC4]; let e : Nat -> Nat | 0 => dw2 | 1 => hZ | 2 => hF | 3 => R0 | _ => 4 * (2 * dg) * (2 * dg)
                                    exact pexpr_eq_of_norm e ((10 * pv 0 * (2 * pv 1) + (2 * pv 2) * (2 * (2 * pv 2) + 6 * (2 * pv 1)) + pv 3 * (2 * pv 2 + 2 * pv 1)) + (6 * pv 0 * (2 * pv 1) + 2 * (2 * pv 2) * (2 * pv 1) + pv 4))
                                      ((8 * pv 0 + 4 * (2 * pv 2)) * (4 * pv 1) + ((2 * pv 2) * (2 * (2 * pv 2)) + pv 3 * (2 * pv 2 + 2 * pv 1) + pv 4)) rfl
                                  rw [hL, ← hR]; exact hadd
                                have hmid := affine_le_of_endpoints_p (le_add_right_p d1 d2) h3_end h4_end
                                rw [← hd1]
                                let e : Nat -> Nat | 0 => 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) | 1 => 4 * dg | 2 => 3 * hZ | 3 => d1 | 4 => 8 * dw2 + 4 * (2 * hF) | _ => (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg)
                                have hL : 4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + 4 * dg * (3 * hZ + d1) =
                                          (4 * dw2 * R0 + (2 * (2 * hF) + 2 * dw2) * (2 * hF + 2 * hZ) + (2 * YZ + 2 * hF) * (2 * hF + 2 * dw2) + (6 * dw2 * (2 * hZ) + 2 * (2 * hF) * (2 * hZ)) + 4 * dg * (3 * hZ)) + 4 * dg * d1 :=
                                  pexpr_eq_of_norm e (pv 0 + pv 1 * (pv 2 + pv 3)) ((pv 0 + pv 1 * pv 2) + pv 1 * pv 3) rfl
                                have hR : ((8 * dw2 + 4 * (2 * hF)) * (3 * hZ) + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg)) + (8 * dw2 + 4 * (2 * hF)) * d1 =
                                          (8 * dw2 + 4 * (2 * hF)) * (3 * hZ + d1) + (2 * hF) * (2 * (2 * hF)) + R0 * (2 * hF + 2 * hZ) + 4 * (2 * dg) * (2 * dg) := by
                                  let e2 : Nat -> Nat | 0 => 8 * dw2 + 4 * (2 * hF) | 1 => 3 * hZ | 2 => d1 | 3 => (2 * hF) * (2 * (2 * hF)) | 4 => R0 * (2 * hF + 2 * hZ) | _ => 4 * (2 * dg) * (2 * dg)
                                  exact pexpr_eq_of_norm e2 ((pv 0 * pv 1 + pv 3 + pv 4 + pv 5) + pv 0 * pv 2) (pv 0 * (pv 1 + pv 2) + pv 3 + pv 4 + pv 5) rfl
                                rw [hL, ← hR]; exact hmid

end TrevIuEffectiveQuarterTower
