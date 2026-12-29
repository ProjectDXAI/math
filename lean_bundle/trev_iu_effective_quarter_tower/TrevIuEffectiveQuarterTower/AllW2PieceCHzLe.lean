-- All-w_2 TREV-IU Closure (Section 3) Pillar II (Theorem 9):
-- Piece C Half 1: `hZ <= hF`, `2*hF <= s`, ALL `w_2 >= 0` Closure (`P1_Ab ∨ P1_Ac_ed ∨ P1_B_edm`, ZERO TREV-IU).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceCHzLeP1B

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private theorem pc_hZle_sub1 : polyLe
    (normExpr ((2 * pv 2 + pv 0) * ((2 * (pv 0 + pv 1 + pv 2) + pv 3) + (pv 0 + pv 1 + pv 2) + pv 4) + 3 * pv 2 * (2 * (pv 0 + pv 1)) + (pv 0 + pv 1) * (2 * pv 0)))
    (normExpr (3 * pv 2 * ((2 * (pv 0 + pv 1 + pv 2) + pv 3) + pv 0 + pv 4) + 3 * (pv 0 + pv 1) * ((pv 0 + pv 1 + pv 2) + 3 * pv 0) + (2 * pv 2 + pv 0) * (2 * pv 0) + (pv 0 + pv 1) * ((2 * (pv 0 + pv 1 + pv 2) + pv 3) + (pv 0 + pv 1 + pv 2) + pv 4))) = true := rfl

private theorem pc_hZle_sub2 : polyLe
    (normExpr ((2 * (pv 1 + pv 2) + (pv 0 + pv 1)) * ((2 * (pv 0 + (pv 1 + pv 2)) + pv 3) + (pv 0 + (pv 1 + pv 2)) + pv 4) + 3 * (pv 1 + pv 2) * (2 * pv 0) + pv 0 * (2 * (pv 0 + pv 1))))
    (normExpr (3 * (pv 1 + pv 2) * ((2 * (pv 0 + (pv 1 + pv 2)) + pv 3) + (pv 0 + pv 1) + pv 4) + 3 * pv 0 * ((pv 0 + (pv 1 + pv 2)) + 3 * (pv 0 + pv 1)) + (2 * (pv 1 + pv 2) + (pv 0 + pv 1)) * (2 * (pv 0 + pv 1)) + pv 0 * ((2 * (pv 0 + (pv 1 + pv 2)) + pv 3) + (pv 0 + (pv 1 + pv 2)) + pv 4))) = true := rfl

private theorem pc_hfin_R : polyLe
    (normExpr ((pv 0 + (3 * pv 1 * (pv 2 + pv 3 + pv 4) + 3 * pv 5 * (pv 6 + 3 * pv 3) + pv 7 + 3 * pv 8 * pv 10)) + (3 * pv 5 * (pv 6 + 3 * pv 3) + 3 * pv 5 * pv 9)))
    (normExpr (3 * (pv 1 * (pv 2 + pv 3 + 3 * pv 4) + pv 5 * (2 * pv 6 + 3 * pv 4 + 6 * pv 3 + pv 9) + pv 8 * pv 10) + pv 7 + pv 0)) = true := rfl

private theorem pc_hcomb_L :
    normExpr (pv 0 * (pv 1 * (pv 1 + pv 2 + 2 * pv 3 + 2 * pv 4) + pv 7) + pv 4 * (pv 1 * (pv 5 + 2 * pv 6 + 2 * pv 8 + pv 9) + pv 7)) =
    normExpr ((pv 0 * pv 7 + pv 4 * pv 7) + (pv 1 * (pv 0 * (2 * pv 4 + 2 * pv 3) + pv 4 * (2 * pv 6 + 2 * pv 8 + pv 9)) + (pv 0 * pv 1 * (pv 1 + pv 2) + pv 4 * pv 1 * pv 5))) := rfl

private theorem pc_hcomb_R : polyLe
    (normExpr (pv 0 * pv 1 + (pv 0 * pv 2 + pv 4 * pv 2) + (pv 0 * pv 3 + pv 4 * pv 3) + pv 4 * (pv 5 * (pv 6 + 2 * pv 7))))
    (normExpr (pv 0 * (pv 8 + pv 2 + pv 3 + pv 1) + pv 4 * (pv 8 + pv 2 + pv 3 + pv 5 * (pv 6 + 2 * pv 9 + 2 * pv 7)))) = true := rfl

/-- Theorem 9 (Piece C Half 1: `hZ <= hF`, `2*hF <= s`, ALL `w_2 >= 0`, ZERO TREV-IU):
    Proves `P1_Ab_ok ∨ P1_Ac_ed_ok ∨ P1_B_edm_ok` unconditionally. -/
theorem all_w2_pieceC_hZ_le_hF
    (r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 def_t : Nat)
    (hhF : 1 <= hF) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2 : 2 * hF <= s)
    (hhZ : hZ <= hF) (ht_hi : t <= s) (hx : x + s <= r)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (h3hZ : 3 * hZ <= Delta3)
    (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r) (hdef : def_t <= hZ * dtot) :
    P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t ∨
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t ∨
    P1_B_edm_ok r s hF hZ W wG x t def_t := by
  have hbud : 3 * dtot + 3 * hZ <= r + x := by
    rw [← hD3]; have h1 := add_le_add_right_p h3hZ (3 * dtot)
    exact Nat.le_trans (by let e : Nat -> Nat | 0 => dtot | _ => hZ; exact pexpr_le_of_norm e (3 * pv 0 + 3 * pv 1) (3 * pv 1 + 3 * pv 0) rfl) (Nat.le_trans h1 (le_add_right_p _ c_ef))
  cases Nat.le_total (hF + hZ) (2 * x + t) with
  | inl h2xt => exact Or.inr (Or.inr (pieceC_p1B_hZ_le_hF_2xt_hi r s hF hZ W wG x t dtot def_t hr hhZ hs2 ht_hi hx hbud hdef h2xt))
  | inr h2xt_le =>
      have h2xt_add : 2 * hZ + 2 * x + t <= hF + 3 * hZ := by
        have hA := add_le_add_left_p (2 * hZ) h2xt_le
        let e : Nat -> Nat | 0 => hZ | 1 => x | 2 => t | _ => hF
        have hL : 2 * hZ + (2 * x + t) = 2 * hZ + 2 * x + t := pexpr_eq_of_norm e (2 * pv 0 + (2 * pv 1 + pv 2)) (2 * pv 0 + 2 * pv 1 + pv 2) rfl
        have hR : 2 * hZ + (hF + hZ) = hF + 3 * hZ := pexpr_eq_of_norm e (2 * pv 0 + (pv 3 + pv 0)) (pv 3 + 3 * pv 0) rfl
        rw [hL, hR] at hA; exact hA
      cases Nat.le_total hF w2 with
      | inl hw2_ge =>
          refine Or.inr (Or.inl (p1_Ac_ed_exact_reduction hr hs hz hdz hef hD3 hdef_ef ha ?_))
          have h1 : hF * a <= a * w2 := by rw [Nat.mul_comm a w2]; exact mul_le_mul_right_p hw2_ge a
          have h2 : def_t <= hF * dtot := Nat.le_trans hdef (mul_le_mul_right_p hhZ dtot)
          have h3 : hF * (2 * hZ + 2 * x + t) <= hF * (2 * hF + 2 * Delta3) := mul_le_mul_left_p hF (Nat.le_trans h2xt_add (by
            exact Nat.le_trans (by let e : Nat -> Nat | 0 => hZ | _ => hF; exact pexpr_le_of_norm e (pv 1 + 3 * pv 0) (2 * pv 1 + 2 * (3 * pv 0)) rfl) (add_le_add_left_p (2 * hF) (mul_le_mul_left_p 2 h3hZ))))
          have hsum := add_le_add_p (add_le_add_p h1 h2) h3
          let e : Nat -> Nat | 0 => hF | 1 => a | 2 => hZ | 3 => x | 4 => t | 5 => def_t | 6 => W * (hZ + wG) + x * R0 | 7 => w2 | 8 => W | 9 => dtot | 10 => dz | _ => Delta3
          have hL : hF * (a + 2 * hZ + 2 * x + t) + def_t = (hF * a + def_t) + hF * (2 * hZ + 2 * x + t) :=
            pexpr_eq_of_norm e (pv 0 * (pv 1 + 2 * pv 2 + 2 * pv 3 + pv 4) + pv 5) ((pv 0 * pv 1 + pv 5) + pv 0 * (2 * pv 2 + 2 * pv 3 + pv 4)) rfl
          have hR : (a * w2 + hF * dtot) + hF * (2 * hF + 2 * Delta3) <= W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) :=
            pexpr_le_of_norm e ((pv 1 * pv 7 + pv 0 * pv 9) + pv 0 * (2 * pv 0 + 2 * pv 11)) (pv 6 + pv 1 * pv 7 + pv 0 * (2 * pv 0 + 3 * pv 8 + pv 9 + 2 * pv 10 + 2 * pv 11)) rfl
          rw [hL]; exact Nat.le_trans hsum hR
      | inr hw2_le =>
          cases exists_add_of_le_p hw2_le with
          | intro dw hdw =>
              cases exists_add_of_le_p hs2 with
              | intro ds hds =>
                  have hR0_eq : R0 = dw + ds := by
                    apply add_right_cancel_p (c := hF + w2)
                    have hL : R0 + (hF + w2) = s := by rw [← Nat.add_assoc, hs]
                    have hR : (dw + ds) + (hF + w2) = s := by
                      rw [← hds, ← hdw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | _ => ds
                      exact pexpr_eq_of_norm e ((pv 1 + pv 2) + ((pv 0 + pv 1) + pv 0)) (2 * (pv 0 + pv 1) + pv 2) rfl
                    rw [hL, hR]
                  have hbase : dw * (2 * w2) + w2 * (hF + 3 * hZ) + (2 * dw + hZ) * dtot <=
                               dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + 6 * hZ + dtot) + x * R0 := by
                    cases Nat.le_total (2 * dw + hZ) w2 with
                    | inl hdt_le =>
                        have h1 := mul_le_mul_right_p hdt_le dtot
                        have h2 : dw * (2 * w2) + w2 * (hF + 3 * hZ) <= dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + 6 * hZ) + x * R0 := by
                          rw [← hds, ← hdw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | 2 => ds | 3 => hZ | 4 => W | _ => x * R0
                          exact pexpr_le_of_norm e (pv 1 * (2 * pv 0) + pv 0 * ((pv 0 + pv 1) + 3 * pv 3))
                            (pv 1 * ((2 * (pv 0 + pv 1) + pv 2) + pv 3 + 3 * pv 4) + pv 0 * (2 * (pv 0 + pv 1) + 3 * pv 4 + 6 * pv 3) + pv 5) rfl
                        have hadd := add_le_add_p h2 h1
                        let e : Nat -> Nat | 0 => dw * (s + hZ + 3 * W) | 1 => w2 | 2 => 2 * hF + 3 * W + 6 * hZ | 3 => x * R0 | _ => dtot
                        have hR : (dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + 6 * hZ) + x * R0) + w2 * dtot =
                                  dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + 6 * hZ + dtot) + x * R0 :=
                          pexpr_eq_of_norm e ((pv 0 + pv 1 * pv 2 + pv 3) + pv 1 * pv 4) (pv 0 + pv 1 * (pv 2 + pv 4) + pv 3) rfl
                        rw [← hR]; exact hadd
                    | inr hdt_ge =>
                        cases exists_add_of_le_p hdt_ge with
                        | intro C hC =>
                            apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 2))
                            have h3dt : 3 * dtot + 2 * hZ <= s + hF + W + x := by
                              rw [hr] at hbud; apply le_of_add_le_add_right_p (c := hZ)
                              let e : Nat -> Nat | 0 => dtot | 1 => hZ | 2 => s | 3 => hF | 4 => W | _ => x
                              have hL : (3 * dtot + 2 * hZ) + hZ = 3 * dtot + 3 * hZ := pexpr_eq_of_norm e ((3 * pv 0 + 2 * pv 1) + pv 1) (3 * pv 0 + 3 * pv 1) rfl
                              have hR : (s + hF + W + x) + hZ = s + hF + hZ + W + x := pexpr_eq_of_norm e ((pv 2 + pv 3 + pv 4 + pv 5) + pv 1) (pv 2 + pv 3 + pv 1 + pv 4 + pv 5) rfl
                              rw [hL, hR]; exact hbud
                            have hCbud := mul_le_mul_left_p C h3dt
                            have hx_ok : C * x <= 3 * x * R0 := by
                              have hCx : C <= 3 * R0 := by
                                apply le_of_add_le_add_left_p (c := w2); rw [hC, hR0_eq]
                                apply Nat.le_trans (add_le_add_left_p (2 * dw) hhZ)
                                rw [← hdw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | _ => ds
                                exact pexpr_le_of_norm e (2 * pv 1 + (pv 0 + pv 1)) (pv 0 + 3 * (pv 1 + pv 2)) rfl
                              have h1 := mul_le_mul_right_p hCx x
                              let e : Nat -> Nat | 0 => x | _ => R0
                              have hR : 3 * R0 * x = 3 * x * R0 := pexpr_eq_of_norm e (3 * pv 1 * pv 0) (3 * pv 0 * pv 1) rfl
                              rw [← hR]; exact h1
                            have hconst : C * (s + hF + W) + 3 * dw * (2 * w2) <= 3 * dw * (s + hZ + W) + 3 * w2 * (hF + 3 * hZ) + C * (2 * hZ) := by
                              apply le_of_add_le_add_right_p (c := w2 * (s + hF + W) + w2 * (2 * hZ))
                              have hL : (C * (s + hF + W) + 3 * dw * (2 * w2)) + (w2 * (s + hF + W) + w2 * (2 * hZ)) =
                                        (2 * dw + hZ) * (s + hF + W) + 3 * dw * (2 * w2) + w2 * (2 * hZ) := by
                                rw [← hC]; let e : Nat -> Nat | 0 => w2 | 1 => C | 2 => s + hF + W | 3 => dw | _ => hZ
                                exact pexpr_eq_of_norm e ((pv 1 * pv 2 + 3 * pv 3 * (2 * pv 0)) + (pv 0 * pv 2 + pv 0 * (2 * pv 4))) ((pv 0 + pv 1) * pv 2 + 3 * pv 3 * (2 * pv 0) + pv 0 * (2 * pv 4)) rfl
                              have hR : (3 * dw * (s + hZ + W) + 3 * w2 * (hF + 3 * hZ) + C * (2 * hZ)) + (w2 * (s + hF + W) + w2 * (2 * hZ)) =
                                        3 * dw * (s + hZ + W) + 3 * w2 * (hF + 3 * hZ) + (2 * dw + hZ) * (2 * hZ) + w2 * (s + hF + W) := by
                                rw [← hC]; let e : Nat -> Nat | 0 => w2 | 1 => C | 2 => s + hF + W | 3 => 3 * dw * (s + hZ + W) | 4 => 3 * w2 * (hF + 3 * hZ) | _ => hZ
                                exact pexpr_eq_of_norm e ((pv 3 + pv 4 + pv 1 * (2 * pv 5)) + (pv 0 * pv 2 + pv 0 * (2 * pv 5))) (pv 3 + pv 4 + (pv 0 + pv 1) * (2 * pv 5) + pv 0 * pv 2) rfl
                              rw [hL, hR]
                              cases Nat.le_total hZ w2 with
                              | inl hzw =>
                                  cases exists_add_of_le_p hzw with
                                  | intro r1 hr1 =>
                                      rw [← hds, ← hdw, ← hr1]; let e : Nat -> Nat | 0 => hZ | 1 => r1 | 2 => dw | 3 => ds | _ => W
                                      exact pexpr_le_of_norm e _ _ pc_hZle_sub1
                              | inr hwz =>
                                  cases exists_add_of_le_p hwz with
                                  | intro r1 hr1 =>
                                      have hr1_dw : r1 <= dw := le_of_add_le_add_left_p (c := w2) (by rw [hr1, hdw]; exact hhZ)
                                      cases exists_add_of_le_p hr1_dw with
                                      | intro r2 hr2 =>
                                          rw [← hds, ← hdw, ← hr1, ← hr2]; let e : Nat -> Nat | 0 => w2 | 1 => r1 | 2 => r2 | 3 => ds | _ => W
                                          exact pexpr_le_of_norm e _ _ pc_hZle_sub2
                            have hfin : 3 * (dw * (2 * w2) + w2 * (hF + 3 * hZ) + (2 * dw + hZ) * dtot) + C * (2 * hZ) <=
                                        3 * (dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + 6 * hZ + dtot) + x * R0) + C * (2 * hZ) := by
                              have hadd := add_le_add_p hCbud (add_le_add_p hconst hx_ok)
                              have hL : 3 * (dw * (2 * w2) + w2 * (hF + 3 * hZ) + (2 * dw + hZ) * dtot) + C * (2 * hZ) + C * (s + hF + W + x) =
                                        (C * (3 * dtot + 2 * hZ) + (C * (s + hF + W) + 3 * dw * (2 * w2) + C * x)) + (3 * w2 * (hF + 3 * hZ) + 3 * w2 * dtot) := by
                                rw [← hC]; let e : Nat -> Nat | 0 => dw | 1 => w2 | 2 => hF | 3 => hZ | 4 => C | 5 => dtot | 6 => s + hF + W | _ => x
                                exact pexpr_eq_of_norm e (3 * (pv 0 * (2 * pv 1) + pv 1 * (pv 2 + 3 * pv 3) + (pv 1 + pv 4) * pv 5) + pv 4 * (2 * pv 3) + pv 4 * (pv 6 + pv 7))
                                  ((pv 4 * (3 * pv 5 + 2 * pv 3) + (pv 4 * pv 6 + 3 * pv 0 * (2 * pv 1) + pv 4 * pv 7)) + (3 * pv 1 * (pv 2 + 3 * pv 3) + 3 * pv 1 * pv 5)) rfl
                              have hR : (C * (s + hF + W + x) + (3 * dw * (s + hZ + W) + 3 * w2 * (hF + 3 * hZ) + C * (2 * hZ) + 3 * x * R0)) + (3 * w2 * (hF + 3 * hZ) + 3 * w2 * dtot) <=
                                        3 * (dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + 6 * hZ + dtot) + x * R0) + C * (2 * hZ) + C * (s + hF + W + x) := by
                                let e : Nat -> Nat | 0 => C * (s + hF + W + x) | 1 => dw | 2 => s | 3 => hZ | 4 => W | 5 => w2 | 6 => hF | 7 => C * (2 * hZ) | 8 => x | 9 => dtot | _ => R0
                                exact pexpr_le_of_norm e _ _ pc_hfin_R
                              exact le_of_add_le_add_right_p (c := C * (s + hF + W + x)) (by rw [hL]; exact Nat.le_trans (add_le_add_right_p hadd _) hR)
                            exact le_of_add_le_add_right_p hfin
                  have hcore : dw * (2 * w2 + 2 * dtot) + w2 * (2 * hZ + 2 * x + t) + def_t <=
                               dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + dtot + 2 * Delta3) + x * R0 := by
                    have h1 := add_le_add_p (add_le_add_left_p (dw * (2 * w2 + 2 * dtot)) (mul_le_mul_left_p w2 h2xt_add)) hdef
                    have hM : dw * (2 * w2 + 2 * dtot) + w2 * (hF + 3 * hZ) + hZ * dtot = dw * (2 * w2) + w2 * (hF + 3 * hZ) + (2 * dw + hZ) * dtot := by
                      let e : Nat -> Nat | 0 => dw | 1 => w2 | 2 => dtot | 3 => hF + 3 * hZ | _ => hZ
                      exact pexpr_eq_of_norm e (pv 0 * (2 * pv 1 + 2 * pv 2) + pv 1 * pv 3 + pv 4 * pv 2) (pv 0 * (2 * pv 1) + pv 1 * pv 3 + (2 * pv 0 + pv 4) * pv 2) rfl
                    have hD3_lift : dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + 6 * hZ + dtot) + x * R0 <=
                                    dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + dtot + 2 * Delta3) + x * R0 := by
                      have h6 := mul_le_mul_left_p 2 h3hZ
                      let e : Nat -> Nat | 0 => dw * (s + hZ + 3 * W) | 1 => w2 | 2 => 2 * hF + 3 * W | 3 => dtot | 4 => x * R0 | 5 => hZ | _ => Delta3
                      have hA : dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + 6 * hZ + dtot) + x * R0 = (dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + dtot) + x * R0) + w2 * (2 * (3 * hZ)) :=
                        pexpr_eq_of_norm e (pv 0 + pv 1 * (pv 2 + 6 * pv 5 + pv 3) + pv 4) ((pv 0 + pv 1 * (pv 2 + pv 3) + pv 4) + pv 1 * (2 * (3 * pv 5))) rfl
                      have hB : dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + dtot + 2 * Delta3) + x * R0 = (dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + dtot) + x * R0) + w2 * (2 * Delta3) :=
                        pexpr_eq_of_norm e (pv 0 + pv 1 * (pv 2 + pv 3 + 2 * pv 6) + pv 4) ((pv 0 + pv 1 * (pv 2 + pv 3) + pv 4) + pv 1 * (2 * pv 6)) rfl
                      rw [hA, hB]; exact add_le_add_left_p _ (mul_le_mul_left_p w2 h6)
                    exact Nat.le_trans h1 (by rw [hM]; exact Nat.le_trans hbase hD3_lift)
                  have hcomb : dw * (hF * (hF + r + 2 * dtot + 2 * w2) + def_t) + w2 * (hF * (a + 2 * hZ + 2 * x + t) + def_t) <=
                               dw * (W * (hZ + wG) + x * R0 + a * w2 + 2 * hF * (r + W)) + w2 * (W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) := by
                    have h2 := mul_le_mul_left_p hF hcore
                    have hL : dw * (hF * (hF + r + 2 * dtot + 2 * w2) + def_t) + w2 * (hF * (a + 2 * hZ + 2 * x + t) + def_t) =
                              hF * (dw * (2 * w2 + 2 * dtot) + w2 * (2 * hZ + 2 * x + t) + def_t) + (dw * hF * (hF + r) + w2 * hF * a) := by
                      have hdef_eq : dw * def_t + w2 * def_t = hF * def_t := by rw [← right_distrib_p, Nat.add_comm dw w2, hdw]
                      let e : Nat -> Nat | 0 => dw | 1 => hF | 2 => r | 3 => dtot | 4 => w2 | 5 => a | 6 => hZ | 7 => def_t | 8 => x | _ => t
                      have hX : dw * (hF * (hF + r + 2 * dtot + 2 * w2) + def_t) + w2 * (hF * (a + 2 * hZ + 2 * x + t) + def_t) =
                                (dw * def_t + w2 * def_t) + (hF * (dw * (2 * w2 + 2 * dtot) + w2 * (2 * hZ + 2 * x + t)) + (dw * hF * (hF + r) + w2 * hF * a)) :=
                        pexpr_eq_of_norm e _ _ pc_hcomb_L
                      rw [hX, hdef_eq]; let e2 : Nat -> Nat | 0 => hF | 1 => def_t | 2 => dw * (2 * w2 + 2 * dtot) | 3 => w2 * (2 * hZ + 2 * x + t) | _ => dw * hF * (hF + r) + w2 * hF * a
                      exact pexpr_eq_of_norm e2 (pv 0 * pv 1 + (pv 0 * (pv 2 + pv 3) + pv 4)) (pv 0 * (pv 2 + pv 3 + pv 1) + pv 4) rfl
                    have hR : hF * (dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + dtot + 2 * Delta3) + x * R0) + (dw * hF * (hF + r) + w2 * hF * a) <=
                              dw * (W * (hZ + wG) + x * R0 + a * w2 + 2 * hF * (r + W)) + w2 * (W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) := by
                      have ha_eq : w2 * hF * a = dw * (a * w2) + w2 * (a * w2) := by rw [← hdw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | _ => a; exact pexpr_eq_of_norm e (pv 0 * (pv 0 + pv 1) * pv 2) (pv 1 * (pv 2 * pv 0) + pv 0 * (pv 2 * pv 0)) rfl
                      have hxR : hF * (x * R0) = dw * (x * R0) + w2 * (x * R0) := by rw [← hdw, right_distrib_p, Nat.add_comm]
                      have hr_dw : hF * (dw * (s + hZ + 3 * W)) + dw * hF * (hF + r) = dw * (2 * hF * (r + W)) := by
                        rw [hr]; let e : Nat -> Nat | 0 => hF | 1 => dw | 2 => s | 3 => hZ | _ => W
                        exact pexpr_eq_of_norm e (pv 0 * (pv 1 * (pv 2 + pv 3 + 3 * pv 4)) + pv 1 * pv 0 * (pv 0 + (pv 2 + pv 0 + pv 3 + pv 4))) (pv 1 * (2 * pv 0 * ((pv 2 + pv 0 + pv 3 + pv 4) + pv 4))) rfl
                      let e : Nat -> Nat | 0 => hF | 1 => dw * (s + hZ + 3 * W) | 2 => w2 | 3 => 2 * hF + 3 * W + dtot | 4 => Delta3 | 5 => x * R0 | 6 => dw * hF * (hF + r) | _ => a
                      have hX : hF * (dw * (s + hZ + 3 * W) + w2 * (2 * hF + 3 * W + dtot + 2 * Delta3) + x * R0) + (dw * hF * (hF + r) + w2 * hF * a) =
                                (hF * (dw * (s + hZ + 3 * W)) + dw * hF * (hF + r)) + hF * (x * R0) + w2 * hF * a + w2 * (hF * (2 * hF + 3 * W + dtot + 2 * Delta3)) :=
                        pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2 * (pv 3 + 2 * pv 4) + pv 5) + (pv 6 + pv 2 * pv 0 * pv 7))
                          ((pv 0 * pv 1 + pv 6) + pv 0 * pv 5 + pv 2 * pv 0 * pv 7 + pv 2 * (pv 0 * (pv 3 + 2 * pv 4))) rfl
                      rw [hX, hr_dw, hxR, ha_eq]
                      let e2 : Nat -> Nat | 0 => dw | 1 => 2 * hF * (r + W) | 2 => x * R0 | 3 => a * w2 | 4 => w2 | 5 => hF | 6 => 2 * hF + 3 * W + dtot | 7 => Delta3 | 8 => W * (hZ + wG) | _ => dz
                      exact pexpr_le_of_norm e2 _ _ pc_hcomb_R
                    rw [hL]; exact Nat.le_trans (add_le_add_right_p h2 _) hR
                  cases comb_or_of_weighted_p (by rw [Nat.add_comm dw w2, hdw]; exact hhF) hcomb with
                  | inl hAb => exact Or.inl hAb
                  | inr hAc => exact Or.inr (Or.inl (p1_Ac_ed_exact_reduction hr hs hz hdz hef hD3 hdef_ef ha hAc))

end TrevIuEffectiveQuarterTower
