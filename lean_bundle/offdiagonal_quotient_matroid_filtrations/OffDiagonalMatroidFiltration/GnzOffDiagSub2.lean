-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar I.4b (Theorem 7):
-- Off-Diagonal Branch B Subcase 2 (4*h >= s1) Closure for ALL r >= 1, ALL rU <= u0 <= 2*r.
import OffDiagonalMatroidFiltration.GnzOffDiagSub1

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Theorem 7 (Off-Diagonal Branch B Subcase 2 — 4*h >= s1 Closure for ALL r >= 1, ALL rU <= u0 <= 2*r):
    Covers B_clo (8*t <= rU, 7*s1 <= 5*rU), B_ac (8*t <= rU, 5*rU <= 7*s1), and B_ed (rU <= 8*t). -/
theorem gnz_offdiag_branchB_sub2_4h_ge_s1_all_r
    (s1 h da t dU u0 du_top : Nat)
    (h2h : 2 * h <= s1) (hs4h : s1 <= 4 * h) (hs2a : 2 * (h + da) <= s1) (ht_s1 : t <= s1)
    (hu0_ge : s1 + (h + da) <= u0)
    (hu0_top : u0 + du_top = 2 * ((s1 + (h + da)) + dU)) :
    let ag := h + da; let rU := s1 + ag; let r := rU + dU; let m_hi := u0 + 2 * r - rU
    let b0 := u0 - 2 * s1; let q2 := clampQ2 h b0
    (8 * t <= rU -> 7 * s1 <= 5 * rU ->
      4 * (r * ag + rU * u0) + 2 * h * (m_hi + 2 * s1 + t) <=
      q2 * (2 * b0 - q2) + 4 * da * (u0 - s1 - h) + 2 * h * (3 * u0) + 4 * (rU * (2 * r))) ∧
    (8 * t <= rU -> 5 * rU <= 7 * s1 ->
      let D := rU + (4 * h - s1)
      D * (r * ag + rU * u0) + rU * (h * (2 * m_hi + s1 + rU + t)) <=
      rU * (ag * (u0 - s1) + h * (4 * u0)) + D * (rU * (2 * r))) ∧
    (rU <= 8 * t -> 3 * t + h <= 2 * s1 ->
      2 * (r * ag + rU * u0) + (t + h) * (m_hi + 2 * s1 + t) <=
      (t + h) * (3 * u0) + 2 * da * (u0 - s1 - h) + 2 * (rU * (2 * r))) ∧
    (rU <= 8 * t -> 2 * s1 <= 3 * t + h ->
      let D := 2 * rU + (3 * t + h - 2 * s1)
      D * (r * ag + rU * u0) + rU * ((t + h) * (m_hi + 2 * s1 + t)) <=
      rU * ((t + h) * (3 * u0) + 2 * da * (u0 - s1 - h)) + D * (rU * (2 * r))) := by
  intro ag rU r m_hi b0 q2
  have hdiag := diag_branchB_sub2_base s1 h da t hs4h hs2a ht_s1
  have hlift := gnz_superdiagonal_deltaU_lift_all_five_pieces s1 ag h da t dU rfl
  have hh_s1 : h <= s1 := Nat.le_trans (le_add_right_p h h) (by rw [← Nat.two_mul]; exact h2h)
  have hm_hi : m_hi + du_top = 3 * rU + 4 * dU := by
    have h1 : m_hi + rU = u0 + 2 * r := by
      dsimp only [m_hi]
      cases exists_add_of_le_p (Nat.le_trans hu0_ge (le_add_right_p u0 (2 * r))) with
      | intro q hq => rw [← hq, Nat.add_comm rU q, add_sub_cancel_p, Nat.add_comm]
    exact add_right_cancel_p (c := rU) (by
      rw [Nat.add_assoc, Nat.add_comm du_top rU, ← Nat.add_assoc, h1, Nat.add_assoc, Nat.add_comm (2 * r) du_top, ← Nat.add_assoc, hu0_top]
      let e : Nat -> Nat | 0 => rU | _ => dU
      exact pexpr_eq_of_norm e (2 * (pv 0 + pv 1) + 2 * (pv 0 + pv 1)) ((3 * pv 0 + 4 * pv 1) + pv 0) rfl)
  refine ⟨?_, ?_,
    fun hr8 h3t => (offdiag_Bed_lift_p s1 h da t dU u0 du_top hs2a ht_s1 hu0_ge hu0_top (hdiag.2.2.1 hr8) (hdiag.2.2.2 hr8)).1 h3t,
    fun hr8 h3t => (offdiag_Bed_lift_p s1 h da t dU u0 du_top hs2a ht_s1 hu0_ge hu0_top (hdiag.2.2.1 hr8) (hdiag.2.2.2 hr8)).2 h3t⟩
  · intro h8t h7s
    have hb0_sd : 2 * r - 2 * s1 = 2 * ag + 2 * dU := by
      have hEq : 2 * r = (2 * ag + 2 * dU) + 2 * s1 := by
        let e : Nat -> Nat | 0 => s1 | 1 => ag | _ => dU
        exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2)) ((2 * pv 1 + 2 * pv 2) + 2 * pv 0) rfl
      rw [hEq, add_sub_cancel_p]
    have h2h_b0sd : 2 * h <= 2 * ag + 2 * dU :=
      Nat.le_trans (mul_le_mul_left_p 2 (le_add_right_p h da)) (le_add_right_p (2 * ag) (2 * dU))
    have hq2_sd : 2 * h * (2 * (2 * ag + 2 * dU) - 2 * h) = 4 * h * (2 * ag + 2 * dU - h) := by
      have hsub1 : 2 * (2 * ag + 2 * dU) - 2 * h = 2 * (2 * ag + 2 * dU - h) := by
        have hle : h <= 2 * ag + 2 * dU := Nat.le_trans (le_add_right_p h da) (Nat.le_trans (le_add_right_p ag ag) (by rw [← Nat.two_mul]; exact le_add_right_p _ _))
        cases exists_add_of_le_p hle with
        | intro q hq => rw [← hq, Nat.add_comm h q, add_sub_cancel_p, Nat.left_distrib 2 q h, add_sub_cancel_p]
      rw [hsub1, ← mul_assoc_p (2 * h) 2, Nat.mul_comm (2 * h) 2, ← mul_assoc_p 2 2 h]
    have hsd : 4 * (r * ag) + 2 * h * ((3 * rU + 4 * dU) + 2 * s1 + t) <=
               2 * h * (2 * (2 * ag + 2 * dU) - 2 * h) + 4 * da * (rU + da + 2 * dU) + 2 * h * (3 * (2 * r)) := by
      have h2ag_h : 2 * ag + 2 * dU - h = h + 2 * da + 2 * dU := by
        have hEq : 2 * (h + da) + 2 * dU = (h + 2 * da + 2 * dU) + h := by
          let e : Nat -> Nat | 0 => h | 1 => da | _ => dU
          exact pexpr_eq_of_norm e (2 * (pv 0 + pv 1) + 2 * pv 2) ((pv 0 + 2 * pv 1 + 2 * pv 2) + pv 0) rfl
        rw [hEq, add_sub_cancel_p]
      rw [hq2_sd, h2ag_h]
      have hadd := add_le_add_p (mul_le_mul_left_p 2 (hdiag.1 h8t h7s)) (mul_le_mul_left_p 2 hlift.2.2.2.2.1)
      let e : Nat -> Nat | 0 => s1 | 1 => h | 2 => da | 3 => t | _ => dU
      have hL : 4 * (((s1 + (h + da)) + dU) * (h + da)) + 2 * h * ((3 * (s1 + (h + da)) + 4 * dU) + 2 * s1 + t) =
                2 * (2 * (s1 + (h + da)) * (h + da) + h * ((s1 + (h + da)) + t)) + 2 * (2 * (dU * (h + da))) + 2 * h * (2 * (s1 + (h + da)) + 2 * s1 + 4 * dU) :=
        pexpr_eq_of_norm e (4 * (((pv 0 + (pv 1 + pv 2)) + pv 4) * (pv 1 + pv 2)) + 2 * pv 1 * ((3 * (pv 0 + (pv 1 + pv 2)) + 4 * pv 4) + 2 * pv 0 + pv 3))
          (2 * (2 * (pv 0 + (pv 1 + pv 2)) * (pv 1 + pv 2) + pv 1 * ((pv 0 + (pv 1 + pv 2)) + pv 3)) + 2 * (2 * (pv 4 * (pv 1 + pv 2))) + 2 * pv 1 * (2 * (pv 0 + (pv 1 + pv 2)) + 2 * pv 0 + 4 * pv 4)) rfl
      have hR : 4 * h * (h + 2 * da + 2 * dU) + 4 * da * ((s1 + (h + da)) + da + 2 * dU) + 2 * h * (3 * (2 * ((s1 + (h + da)) + dU))) =
                2 * (2 * (h + da) * ((s1 + (h + da)) + (h + da)) + h * (2 * (h + da))) + 2 * ((4 * (h + da) + 2 * h) * dU) + 2 * h * (2 * (s1 + (h + da)) + 2 * s1 + 4 * dU) :=
        pexpr_eq_of_norm e (4 * pv 1 * (pv 1 + 2 * pv 2 + 2 * pv 4) + 4 * pv 2 * ((pv 0 + (pv 1 + pv 2)) + pv 2 + 2 * pv 4) + 2 * pv 1 * (3 * (2 * ((pv 0 + (pv 1 + pv 2)) + pv 4))))
          (2 * (2 * (pv 1 + pv 2) * ((pv 0 + (pv 1 + pv 2)) + (pv 1 + pv 2)) + pv 1 * (2 * (pv 1 + pv 2))) + 2 * ((4 * (pv 1 + pv 2) + 2 * pv 1) * pv 4) + 2 * pv 1 * (2 * (pv 0 + (pv 1 + pv 2)) + 2 * pv 0 + 4 * pv 4)) rfl
      change 4 * (((s1 + (h + da)) + dU) * (h + da)) + 2 * h * ((3 * (s1 + (h + da)) + 4 * dU) + 2 * s1 + t) <=
             4 * h * (h + 2 * da + 2 * dU) + 4 * da * ((s1 + (h + da)) + da + 2 * dU) + 2 * h * (3 * (2 * ((s1 + (h + da)) + dU)))
      rw [hL, hR]; exact add_le_add_right_p hadd _
    have hb_le1 : b0 <= 2 * ag + 2 * dU := by rw [← hb0_sd]; exact sub_mono_left_p (by rw [← hu0_top]; exact le_add_right_p u0 du_top)
    have hb_le2 : 2 * ag + 2 * dU <= b0 + du_top := by rw [← hb0_sd, ← hu0_top]; exact sub_add_le_p u0 (2 * s1) du_top
    cases exists_add_of_le_p hb_le1 with
    | intro db hdb =>
        have hdb_du : db <= du_top := le_of_add_le_add_left_p (c := b0) (by rw [hdb]; exact hb_le2)
        have hq2_sl := (gnz_q2_clamp_exact_slope_and_u0_reduction_all_branches rU s1 ag h t b0 db du_top rfl hh_s1 (le_add_right_p h da) ht_s1).1
        have hq2_val : clampQ2 h (2 * ag + 2 * dU) = 2 * h := by dsimp [clampQ2]; rw [ble_true_of_le_p h2h_b0sd]
        dsimp only at hq2_sl; rw [hdb, hq2_val] at hq2_sl
        have hq2_du : 2 * h * (2 * (2 * ag + 2 * dU) - 2 * h) <= q2 * (2 * b0 - q2) + 4 * h * du_top :=
          Nat.le_trans hq2_sl (add_le_add_left_p _ (mul_le_mul_left_p (4 * h) hdb_du))
        have hu_sh : (u0 - s1 - h) + du_top = rU + da + 2 * dU := by
          cases exists_add_of_le_p (Nat.le_trans (add_le_add_left_p s1 (le_add_right_p h da)) hu0_ge) with
          | intro q hq =>
              have hsub : u0 - s1 - h = q := by
                have h1 : u0 - s1 = h + q := by rw [← hq, Nat.add_assoc, Nat.add_comm s1 (h + q), add_sub_cancel_p]
                rw [h1, Nat.add_comm h q, add_sub_cancel_p]
              rw [hsub]; exact add_left_cancel_p (c := s1 + h) (by
                rw [← Nat.add_assoc, hq, hu0_top]
                let e : Nat -> Nat | 0 => s1 | 1 => h | 2 => da | _ => dU
                exact pexpr_eq_of_norm e (2 * ((pv 0 + (pv 1 + pv 2)) + pv 3)) ((pv 0 + pv 1) + ((pv 0 + (pv 1 + pv 2)) + pv 2 + 2 * pv 3)) rfl)
        have hagh := mul_le_mul_left_p 4 (gnz_q2_clamp_exact_slope_and_u0_reduction_all_branches rU s1 ag h t b0 db du_top rfl hh_s1 (le_add_right_p h da) ht_s1).2.1
        have hslope : (2 * h * (2 * (2 * ag + 2 * dU) - 2 * h) + 4 * da * (rU + da + 2 * dU) + 2 * h * (3 * (2 * r))) + 2 * h * (m_hi + 2 * s1 + t) <=
                      (q2 * (2 * b0 - q2) + 4 * da * (u0 - s1 - h) + 2 * h * (3 * u0)) + 2 * h * ((3 * rU + 4 * dU) + 2 * s1 + t) + 4 * (rU * du_top) := by
          have hStep := add_le_add_right_p (add_le_add_right_p (add_le_add_right_p hq2_du (4 * da * (rU + da + 2 * dU))) (2 * h * (3 * (2 * r)))) (2 * h * (m_hi + 2 * s1 + t))
          rw [← hu_sh, ← hu0_top] at hStep
          rw [← hu_sh, ← hu0_top, ← hm_hi]
          let e : Nat -> Nat | 0 => q2 * (2 * b0 - q2) | 1 => h | 2 => da | 3 => u0 - s1 - h | 4 => du_top | 5 => u0 | 6 => m_hi | 7 => s1 | _ => t
          have hEq : (q2 * (2 * b0 - q2) + 4 * h * du_top + 4 * da * ((u0 - s1 - h) + du_top) + 2 * h * (3 * (u0 + du_top))) + 2 * h * (m_hi + 2 * s1 + t) =
                     (q2 * (2 * b0 - q2) + 4 * da * (u0 - s1 - h) + 2 * h * (3 * u0)) + 2 * h * ((m_hi + du_top) + 2 * s1 + t) + 4 * ((h + da + h) * du_top) :=
            pexpr_eq_of_norm e ((pv 0 + 4 * pv 1 * pv 4 + 4 * pv 2 * (pv 3 + pv 4) + 2 * pv 1 * (3 * (pv 5 + pv 4))) + 2 * pv 1 * (pv 6 + 2 * pv 7 + pv 8))
              ((pv 0 + 4 * pv 2 * pv 3 + 2 * pv 1 * (3 * pv 5)) + 2 * pv 1 * ((pv 6 + pv 4) + 2 * pv 7 + pv 8) + 4 * ((pv 1 + pv 2 + pv 1) * pv 4)) rfl
          exact Nat.le_trans hStep (by rw [hEq]; exact add_le_add_left_p _ hagh)
        exact u0_slope_combine_p (D := 4) hu0_top hsd hslope
  · intro h8t h5r
    let D := rU + (4 * h - s1)
    have hu_s : (u0 - s1) + du_top = rU + ag + 2 * dU := by
      cases exists_add_of_le_p (Nat.le_trans (le_add_right_p s1 ag) hu0_ge) with
      | intro q hq =>
          have hsub : u0 - s1 = q := by rw [← hq, Nat.add_comm s1 q, add_sub_cancel_p]
          rw [hsub]; exact add_left_cancel_p (c := s1) (by
            rw [← Nat.add_assoc, hq, hu0_top]
            let e : Nat -> Nat | 0 => s1 | 1 => ag | _ => dU
            exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2)) (pv 0 + ((pv 0 + pv 1) + pv 1 + 2 * pv 2)) rfl)
    have hsd : D * (r * ag) + rU * (h * (2 * (3 * rU + 4 * dU) + s1 + rU + t)) <=
               rU * (ag * (rU + ag + 2 * dU) + h * (4 * (2 * r))) := by
      have hadd := add_le_add_p (mul_le_mul_left_p rU (hdiag.2.1 h8t h5r)) (hlift.2.2.2.1 h2h hs4h)
      have hstep := add_le_add_right_p hadd (rU * (h * (2 * (3 * rU + 4 * dU) + s1 + rU)))
      let e : Nat -> Nat | 0 => D | 1 => rU | 2 => ag | 3 => h | 4 => t | 5 => dU | _ => 2 * (3 * rU + 4 * dU) + s1 + rU
      have hL : D * ((rU + dU) * ag) + rU * (h * ((2 * (3 * rU + 4 * dU) + s1 + rU) + t)) =
                rU * (D * ag + h * t) + D * (dU * ag) + rU * (h * (2 * (3 * rU + 4 * dU) + s1 + rU)) :=
        pexpr_eq_of_norm e (pv 0 * ((pv 1 + pv 5) * pv 2) + pv 1 * (pv 3 * (pv 6 + pv 4)))
          (pv 1 * (pv 0 * pv 2 + pv 3 * pv 4) + pv 0 * (pv 5 * pv 2) + pv 1 * (pv 3 * pv 6)) rfl
      have hR : rU * (ag * (rU + ag + 2 * dU) + h * (4 * (2 * r))) =
                rU * (ag * (rU + ag) + h * ag) + rU * (2 * dU * ag) + rU * (h * (2 * (3 * rU + 4 * dU) + s1 + rU)) := by
        rw [hlift.1]; exact pexpr_eq_of_norm e (pv 1 * (pv 2 * (pv 1 + pv 2 + 2 * pv 5) + pv 3 * (pv 6 + pv 2)))
          (pv 1 * (pv 2 * (pv 1 + pv 2) + pv 3 * pv 2) + pv 1 * (2 * pv 5 * pv 2) + pv 1 * (pv 3 * pv 6)) rfl
      rw [hL, hR]; exact hstep
    have h2h_sl := (gnz_q2_clamp_exact_slope_and_u0_reduction_all_branches rU s1 ag h t b0 0 du_top rfl hh_s1 (le_add_right_p h da) ht_s1).2.2.2.1 hs4h
    have hslope : rU * (ag * (rU + ag + 2 * dU) + h * (4 * (2 * r))) + rU * (h * (2 * m_hi + s1 + rU + t)) <=
                  rU * (ag * (u0 - s1) + h * (4 * u0)) + rU * (h * (2 * (3 * rU + 4 * dU) + s1 + rU + t)) + D * (rU * du_top) := by
      rw [← hu_s, ← hu0_top, ← hm_hi]
      let e : Nat -> Nat | 0 => rU | 1 => ag | 2 => u0 - s1 | 3 => du_top | 4 => h | 5 => u0 | 6 => m_hi | 7 => s1 | _ => t
      have hEq : rU * (ag * ((u0 - s1) + du_top) + h * (4 * (u0 + du_top))) + rU * (h * (2 * m_hi + s1 + rU + t)) =
                 rU * (ag * (u0 - s1) + h * (4 * u0)) + rU * (h * (2 * (m_hi + du_top) + s1 + rU + t)) + rU * ((ag + 2 * h) * du_top) :=
        pexpr_eq_of_norm e (pv 0 * (pv 1 * (pv 2 + pv 3) + pv 4 * (4 * (pv 5 + pv 3))) + pv 0 * (pv 4 * (2 * pv 6 + pv 7 + pv 0 + pv 8)))
          (pv 0 * (pv 1 * pv 2 + pv 4 * (4 * pv 5)) + pv 0 * (pv 4 * (2 * (pv 6 + pv 3) + pv 7 + pv 0 + pv 8)) + pv 0 * ((pv 1 + 2 * pv 4) * pv 3)) rfl
      rw [hEq]; exact add_le_add_left_p _ h2h_sl
    exact u0_slope_combine_p (D := D) hu0_top hsd hslope

end OffDiagonalMatroidFiltration
