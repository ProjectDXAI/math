-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar I.4a (Theorem 6):
-- Shared Off-Diagonal B_ed Lifting Helper and Branch B Subcase 1 (4*h <= s1) Closure for ALL r >= 1.
import OffDiagonalMatroidFiltration.GnzOffDiagBranchA

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

namespace Internal

/-- Shared off-diagonal B_ed lifting helper (works for BOTH Subcase 1 and Subcase 2). -/
theorem offdiag_Bed_lift_p (s1 h da t dU u0 du_top : Nat)
    (hs2a : 2 * (h + da) <= s1) (ht_s1 : t <= s1)
    (hu0_ge : s1 + (h + da) <= u0)
    (hu0_top : u0 + du_top = 2 * ((s1 + (h + da)) + dU))
    (hdiag1 : 3 * t + h <= 2 * s1 ->
      2 * (s1 + (h + da)) * (h + da) + (t + h) * t <= (t + h) * ((s1 + (h + da)) + 2 * (h + da)) + 2 * da * ((s1 + (h + da)) + da))
    (hdiag2 : 2 * s1 <= 3 * t + h ->
      (2 * (h + da) + 3 * t + h) * (h + da) + (t + h) * t <= (t + h) * ((s1 + (h + da)) + 2 * (h + da)) + 2 * da * ((s1 + (h + da)) + da)) :
    let ag := h + da; let rU := s1 + ag; let r := rU + dU; let m_hi := u0 + 2 * r - rU
    (3 * t + h <= 2 * s1 ->
      2 * (r * ag + rU * u0) + (t + h) * (m_hi + 2 * s1 + t) <=
      (t + h) * (3 * u0) + 2 * da * (u0 - s1 - h) + 2 * (rU * (2 * r))) ∧
    (2 * s1 <= 3 * t + h ->
      let D := 2 * rU + (3 * t + h - 2 * s1)
      D * (r * ag + rU * u0) + rU * ((t + h) * (m_hi + 2 * s1 + t)) <=
      rU * ((t + h) * (3 * u0) + 2 * da * (u0 - s1 - h)) + D * (rU * (2 * r))) := by
  intro ag rU r m_hi
  have hm_hi : m_hi + du_top = 3 * rU + 4 * dU := by
    have h1 : m_hi + rU = u0 + 2 * r := by
      dsimp only [m_hi]
      cases exists_add_of_le_p (Nat.le_trans hu0_ge (le_add_right_p u0 (2 * r))) with
      | intro q hq => rw [← hq, Nat.add_comm rU q, add_sub_cancel_p, Nat.add_comm]
    exact add_right_cancel_p (c := rU) (by
      rw [Nat.add_assoc, Nat.add_comm du_top rU, ← Nat.add_assoc, h1, Nat.add_assoc, Nat.add_comm (2 * r) du_top, ← Nat.add_assoc, hu0_top]
      let e : Nat -> Nat | 0 => rU | _ => dU
      exact pexpr_eq_of_norm e (2 * (pv 0 + pv 1) + 2 * (pv 0 + pv 1)) ((3 * pv 0 + 4 * pv 1) + pv 0) rfl)
  have hu_sh : (u0 - s1 - h) + du_top = rU + da + 2 * dU := by
    cases exists_add_of_le_p (Nat.le_trans (add_le_add_left_p s1 (le_add_right_p h da)) hu0_ge) with
    | intro q hq =>
        have hsub : u0 - s1 - h = q := by
          have h1 : u0 - s1 = h + q := by rw [← hq, Nat.add_assoc, Nat.add_comm s1 (h + q), add_sub_cancel_p]
          rw [h1, Nat.add_comm h q, add_sub_cancel_p]
        rw [hsub]
        exact add_left_cancel_p (c := s1 + h) (by
          rw [← Nat.add_assoc, hq, hu0_top]
          let e : Nat -> Nat | 0 => s1 | 1 => h | 2 => da | _ => dU
          exact pexpr_eq_of_norm e (2 * ((pv 0 + (pv 1 + pv 2)) + pv 3)) ((pv 0 + pv 1) + ((pv 0 + (pv 1 + pv 2)) + pv 2 + 2 * pv 3)) rfl)
  have hta := (gnz_q2_clamp_exact_slope_and_u0_reduction_all_branches rU s1 ag h t 0 0 du_top rfl
    (Nat.le_trans (le_add_right_p h da) (Nat.le_trans (le_add_right_p ag ag) (by rw [← Nat.two_mul]; exact hs2a)))
    (le_add_right_p h da) ht_s1).2.2.2.2
  have hlift := gnz_superdiagonal_deltaU_lift_all_five_pieces s1 ag h da t dU rfl
  have hslope_core :
      ((t + h) * (3 * (2 * r)) + 2 * da * (rU + da + 2 * dU)) + (t + h) * (m_hi + 2 * s1 + t) =
      ((t + h) * (3 * u0) + 2 * da * (u0 - s1 - h)) + (t + h) * ((3 * rU + 4 * dU) + 2 * s1 + t) + 2 * (t + ag) * du_top := by
    rw [← hu0_top, ← hu_sh, ← hm_hi]
    let e : Nat -> Nat | 0 => t | 1 => h | 2 => da | 3 => u0 | 4 => du_top | 5 => u0 - s1 - h | 6 => m_hi | _ => s1
    exact pexpr_eq_of_norm e
      (((pv 0 + pv 1) * (3 * (pv 3 + pv 4)) + 2 * pv 2 * (pv 5 + pv 4)) + (pv 0 + pv 1) * (pv 6 + 2 * pv 7 + pv 0))
      (((pv 0 + pv 1) * (3 * pv 3) + 2 * pv 2 * pv 5) + (pv 0 + pv 1) * ((pv 6 + pv 4) + 2 * pv 7 + pv 0) + 2 * (pv 0 + (pv 1 + pv 2)) * pv 4) rfl
  apply And.intro
  · intro h3t
    have hsd : 2 * (r * ag) + (t + h) * ((3 * rU + 4 * dU) + 2 * s1 + t) <=
               (t + h) * (3 * (2 * r)) + 2 * da * (rU + da + 2 * dU) := by
      have hadd := add_le_add_p (hdiag1 h3t) hlift.2.2.2.2.2.1
      have hStep : (2 * (r * ag) + (t + h) * ((3 * rU + 4 * dU) + 2 * s1 + t)) + 2 * h * dU <=
                   ((t + h) * (3 * (2 * r)) + 2 * da * (rU + da + 2 * dU)) + 2 * h * dU := by
        let e : Nat -> Nat | 0 => s1 | 1 => h | 2 => da | 3 => t | _ => dU
        have hL : (2 * (((s1 + (h + da)) + dU) * (h + da)) + (t + h) * ((3 * (s1 + (h + da)) + 4 * dU) + 2 * s1 + t)) + 2 * h * dU =
                  (2 * (s1 + (h + da)) * (h + da) + (t + h) * t) + (2 * (dU * (h + da)) + 2 * h * dU) + (t + h) * (3 * (s1 + (h + da)) + 4 * dU + 2 * s1) :=
          pexpr_eq_of_norm e ((2 * (((pv 0 + (pv 1 + pv 2)) + pv 4) * (pv 1 + pv 2)) + (pv 3 + pv 1) * ((3 * (pv 0 + (pv 1 + pv 2)) + 4 * pv 4) + 2 * pv 0 + pv 3)) + 2 * pv 1 * pv 4)
            ((2 * (pv 0 + (pv 1 + pv 2)) * (pv 1 + pv 2) + (pv 3 + pv 1) * pv 3) + (2 * (pv 4 * (pv 1 + pv 2)) + 2 * pv 1 * pv 4) + (pv 3 + pv 1) * (3 * (pv 0 + (pv 1 + pv 2)) + 4 * pv 4 + 2 * pv 0)) rfl
        have hR : ((t + h) * (3 * (2 * ((s1 + (h + da)) + dU))) + 2 * da * ((s1 + (h + da)) + da + 2 * dU)) + 2 * h * dU =
                  ((t + h) * ((s1 + (h + da)) + 2 * (h + da)) + 2 * da * ((s1 + (h + da)) + da)) + (4 * (h + da) + 2 * t) * dU + (t + h) * (3 * (s1 + (h + da)) + 4 * dU + 2 * s1) :=
          pexpr_eq_of_norm e (((pv 3 + pv 1) * (3 * (2 * ((pv 0 + (pv 1 + pv 2)) + pv 4))) + 2 * pv 2 * ((pv 0 + (pv 1 + pv 2)) + pv 2 + 2 * pv 4)) + 2 * pv 1 * pv 4)
            (((pv 3 + pv 1) * ((pv 0 + (pv 1 + pv 2)) + 2 * (pv 1 + pv 2)) + 2 * pv 2 * ((pv 0 + (pv 1 + pv 2)) + pv 2)) + (4 * (pv 1 + pv 2) + 2 * pv 3) * pv 4 + (pv 3 + pv 1) * (3 * (pv 0 + (pv 1 + pv 2)) + 4 * pv 4 + 2 * pv 0)) rfl
        change (2 * (((s1 + (h + da)) + dU) * (h + da)) + (t + h) * ((3 * (s1 + (h + da)) + 4 * dU) + 2 * s1 + t)) + 2 * h * dU <=
               ((t + h) * (3 * (2 * ((s1 + (h + da)) + dU))) + 2 * da * ((s1 + (h + da)) + da + 2 * dU)) + 2 * h * dU
        rw [hL, hR]; exact add_le_add_right_p hadd _
      exact le_of_add_le_add_right_p hStep
    exact u0_slope_combine_p (D := 2) hu0_top hsd (by
      rw [hslope_core]; exact add_le_add_left_p _ (by rw [← mul_assoc_p 2 rU du_top]; exact hta.1))
  · intro h3t
    let D := 2 * rU + (3 * t + h - 2 * s1)
    have hD_eq : D = 2 * ag + 3 * t + h := by
      cases exists_add_of_le_p h3t with
      | intro d hd =>
          have hsub : 3 * t + h - 2 * s1 = d := by rw [← hd, Nat.add_comm (2 * s1) d, add_sub_cancel_p]
          change 2 * (s1 + ag) + (3 * t + h - 2 * s1) = 2 * ag + 3 * t + h
          rw [hsub, Nat.left_distrib 2 s1 ag, Nat.add_comm (2 * s1) (2 * ag), Nat.add_assoc, hd, Nat.add_assoc]
    have hsd : D * (r * ag) + rU * ((t + h) * ((3 * rU + 4 * dU) + 2 * s1 + t)) <=
               rU * ((t + h) * (3 * (2 * r)) + 2 * da * (rU + da + 2 * dU)) := by
      rw [hD_eq]
      have hadd := add_le_add_p (mul_le_mul_left_p rU (hdiag2 h3t)) (hlift.2.2.2.2.2.2 hs2a)
      have hStep : ((2 * ag + 3 * t + h) * (r * ag) + rU * ((t + h) * ((3 * rU + 4 * dU) + 2 * s1 + t))) + rU * (2 * h * dU) <=
                   rU * ((t + h) * (3 * (2 * r)) + 2 * da * (rU + da + 2 * dU)) + rU * (2 * h * dU) := by
        let e : Nat -> Nat | 0 => s1 | 1 => h | 2 => da | 3 => t | _ => dU
        have hL : ((2 * (h + da) + 3 * t + h) * (((s1 + (h + da)) + dU) * (h + da)) + (s1 + (h + da)) * ((t + h) * ((3 * (s1 + (h + da)) + 4 * dU) + 2 * s1 + t))) + (s1 + (h + da)) * (2 * h * dU) =
                  (s1 + (h + da)) * ((2 * (h + da) + 3 * t + h) * (h + da) + (t + h) * t) + ((2 * (h + da) + 3 * t + h) * (dU * (h + da)) + (s1 + (h + da)) * (2 * h * dU)) + (s1 + (h + da)) * ((t + h) * (3 * (s1 + (h + da)) + 4 * dU + 2 * s1)) :=
          pexpr_eq_of_norm e (((2 * (pv 1 + pv 2) + 3 * pv 3 + pv 1) * (((pv 0 + (pv 1 + pv 2)) + pv 4) * (pv 1 + pv 2)) + (pv 0 + (pv 1 + pv 2)) * ((pv 3 + pv 1) * ((3 * (pv 0 + (pv 1 + pv 2)) + 4 * pv 4) + 2 * pv 0 + pv 3))) + (pv 0 + (pv 1 + pv 2)) * (2 * pv 1 * pv 4))
            ((pv 0 + (pv 1 + pv 2)) * ((2 * (pv 1 + pv 2) + 3 * pv 3 + pv 1) * (pv 1 + pv 2) + (pv 3 + pv 1) * pv 3) + ((2 * (pv 1 + pv 2) + 3 * pv 3 + pv 1) * (pv 4 * (pv 1 + pv 2)) + (pv 0 + (pv 1 + pv 2)) * (2 * pv 1 * pv 4)) + (pv 0 + (pv 1 + pv 2)) * ((pv 3 + pv 1) * (3 * (pv 0 + (pv 1 + pv 2)) + 4 * pv 4 + 2 * pv 0))) rfl
        have hR : (s1 + (h + da)) * ((t + h) * (3 * (2 * ((s1 + (h + da)) + dU))) + 2 * da * ((s1 + (h + da)) + da + 2 * dU)) + (s1 + (h + da)) * (2 * h * dU) =
                  (s1 + (h + da)) * ((t + h) * ((s1 + (h + da)) + 2 * (h + da)) + 2 * da * ((s1 + (h + da)) + da)) + (s1 + (h + da)) * ((4 * (h + da) + 2 * t) * dU) + (s1 + (h + da)) * ((t + h) * (3 * (s1 + (h + da)) + 4 * dU + 2 * s1)) :=
          pexpr_eq_of_norm e ((pv 0 + (pv 1 + pv 2)) * ((pv 3 + pv 1) * (3 * (2 * ((pv 0 + (pv 1 + pv 2)) + pv 4))) + 2 * pv 2 * ((pv 0 + (pv 1 + pv 2)) + pv 2 + 2 * pv 4)) + (pv 0 + (pv 1 + pv 2)) * (2 * pv 1 * pv 4))
            ((pv 0 + (pv 1 + pv 2)) * ((pv 3 + pv 1) * ((pv 0 + (pv 1 + pv 2)) + 2 * (pv 1 + pv 2)) + 2 * pv 2 * ((pv 0 + (pv 1 + pv 2)) + pv 2)) + (pv 0 + (pv 1 + pv 2)) * ((4 * (pv 1 + pv 2) + 2 * pv 3) * pv 4) + (pv 0 + (pv 1 + pv 2)) * ((pv 3 + pv 1) * (3 * (pv 0 + (pv 1 + pv 2)) + 4 * pv 4 + 2 * pv 0))) rfl
        change ((2 * (h + da) + 3 * t + h) * (((s1 + (h + da)) + dU) * (h + da)) + (s1 + (h + da)) * ((t + h) * ((3 * (s1 + (h + da)) + 4 * dU) + 2 * s1 + t))) + (s1 + (h + da)) * (2 * h * dU) <=
               (s1 + (h + da)) * ((t + h) * (3 * (2 * ((s1 + (h + da)) + dU))) + 2 * da * ((s1 + (h + da)) + da + 2 * dU)) + (s1 + (h + da)) * (2 * h * dU)
        rw [hL, hR]; exact add_le_add_right_p hadd _
      exact le_of_add_le_add_right_p hStep
    exact u0_slope_combine_p (D := D) hu0_top hsd (by
      have hm := congrArg (fun z => rU * z) hslope_core
      rw [Nat.left_distrib rU ((t + h) * (3 * (2 * r)) + 2 * da * (rU + da + 2 * dU)),
          Nat.left_distrib rU ((t + h) * (3 * u0) + 2 * da * (u0 - s1 - h) + (t + h) * ((3 * rU + 4 * dU) + 2 * s1 + t)),
          Nat.left_distrib rU ((t + h) * (3 * u0) + 2 * da * (u0 - s1 - h))] at hm
      rw [hm]; exact add_le_add_left_p _ hta.2)

end Internal

/-- Theorem 6 (Off-Diagonal Branch B Subcase 1 — 4*h <= s1 Closure for ALL r >= 1, ALL rU <= u0 <= 2*r):
    Covers B_ac (t <= ag) and B_ed (ag <= t, both 3*t+h <= 2*s1 and 2*s1 <= 3*t+h). -/
theorem gnz_offdiag_branchB_sub1_4h_le_s1_all_r
    (s1 h da t dU u0 du_top : Nat)
    (h4h : 4 * h <= s1) (hs2a : 2 * (h + da) <= s1) (ht_s1 : t <= s1)
    (hu0_ge : s1 + (h + da) <= u0)
    (hu0_top : u0 + du_top = 2 * ((s1 + (h + da)) + dU)) :
    let ag := h + da; let rU := s1 + ag; let r := rU + dU; let m_hi := u0 + 2 * r - rU
    (t <= ag -> r * ag + rU * u0 + h * (2 * m_hi + s1 + rU + t) <= ag * (u0 - s1) + h * (4 * u0) + rU * (2 * r)) ∧
    (ag <= t -> 3 * t + h <= 2 * s1 ->
      2 * (r * ag + rU * u0) + (t + h) * (m_hi + 2 * s1 + t) <= (t + h) * (3 * u0) + 2 * da * (u0 - s1 - h) + 2 * (rU * (2 * r))) ∧
    (ag <= t -> 2 * s1 <= 3 * t + h ->
      let D := 2 * rU + (3 * t + h - 2 * s1)
      D * (r * ag + rU * u0) + rU * ((t + h) * (m_hi + 2 * s1 + t)) <=
      rU * ((t + h) * (3 * u0) + 2 * da * (u0 - s1 - h)) + D * (rU * (2 * r))) := by
  intro ag rU r m_hi
  have hdiag := diag_branchB_sub1_base s1 h da t h4h hs2a ht_s1
  refine ⟨?_, fun hat h3t => (offdiag_Bed_lift_p s1 h da t dU u0 du_top hs2a ht_s1 hu0_ge hu0_top (hdiag.2.1 hat) (hdiag.2.2 hat)).1 h3t,
             fun hat h3t => (offdiag_Bed_lift_p s1 h da t dU u0 du_top hs2a ht_s1 hu0_ge hu0_top (hdiag.2.1 hat) (hdiag.2.2 hat)).2 h3t⟩
  · intro hta
    have hm_hi : m_hi + du_top = 3 * rU + 4 * dU := by
      have h1 : m_hi + rU = u0 + 2 * r := by
        dsimp only [m_hi]
        cases exists_add_of_le_p (Nat.le_trans hu0_ge (le_add_right_p u0 (2 * r))) with
        | intro q hq => rw [← hq, Nat.add_comm rU q, add_sub_cancel_p, Nat.add_comm]
      exact add_right_cancel_p (c := rU) (by
        rw [Nat.add_assoc, Nat.add_comm du_top rU, ← Nat.add_assoc, h1, Nat.add_assoc, Nat.add_comm (2 * r) du_top, ← Nat.add_assoc, hu0_top]
        let e : Nat -> Nat | 0 => rU | _ => dU
        exact pexpr_eq_of_norm e (2 * (pv 0 + pv 1) + 2 * (pv 0 + pv 1)) ((3 * pv 0 + 4 * pv 1) + pv 0) rfl)
    have hu_s : (u0 - s1) + du_top = rU + ag + 2 * dU := by
      cases exists_add_of_le_p (Nat.le_trans (le_add_right_p s1 ag) hu0_ge) with
      | intro q hq =>
          have hsub : u0 - s1 = q := by rw [← hq, Nat.add_comm s1 q, add_sub_cancel_p]
          rw [hsub]; exact add_left_cancel_p (c := s1) (by
            rw [← Nat.add_assoc, hq, hu0_top]
            let e : Nat -> Nat | 0 => s1 | 1 => ag | _ => dU
            exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2)) (pv 0 + ((pv 0 + pv 1) + pv 1 + 2 * pv 2)) rfl)
    have hsd : r * ag + h * (2 * (3 * rU + 4 * dU) + s1 + rU + t) <= ag * (rU + ag + 2 * dU) + h * (4 * (2 * r)) := by
      have hKac := (gnz_superdiagonal_deltaU_lift_all_five_pieces s1 ag h da t dU rfl).1
      have h1 := add_le_add_p (hdiag.1 hta) (by let e : Nat -> Nat | 0 => dU | _ => ag; exact pexpr_le_of_norm e (pv 0 * pv 1) (2 * pv 0 * pv 1) rfl)
      have hstep := add_le_add_right_p h1 (h * (2 * (3 * rU + 4 * dU) + s1 + rU))
      let e : Nat -> Nat | 0 => rU | 1 => ag | 2 => h | 3 => t | 4 => dU | _ => 2 * (3 * rU + 4 * dU) + s1 + rU
      have hL : (rU + dU) * ag + h * ((2 * (3 * rU + 4 * dU) + s1 + rU) + t) =
                (rU * ag + h * t) + dU * ag + h * (2 * (3 * rU + 4 * dU) + s1 + rU) :=
        pexpr_eq_of_norm e ((pv 0 + pv 4) * pv 1 + pv 2 * (pv 5 + pv 3)) ((pv 0 * pv 1 + pv 2 * pv 3) + pv 4 * pv 1 + pv 2 * pv 5) rfl
      have hR : ag * (rU + ag + 2 * dU) + h * (4 * (2 * r)) =
                (ag * (rU + ag) + h * ag) + 2 * dU * ag + h * (2 * (3 * rU + 4 * dU) + s1 + rU) := by
        rw [hKac]; exact pexpr_eq_of_norm e (pv 1 * (pv 0 + pv 1 + 2 * pv 4) + pv 2 * (pv 5 + pv 1))
          ((pv 1 * (pv 0 + pv 1) + pv 2 * pv 1) + 2 * pv 4 * pv 1 + pv 2 * pv 5) rfl
      rw [hL, hR]; exact hstep
    have hh_s1 : h <= s1 := Nat.le_trans (le_add_right_p h (3 * h)) (by
      have : h + 3 * h = 4 * h := by let e0 : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e0 (pv 0 + 3 * pv 0) (4 * pv 0) rfl
      rw [this]; exact h4h)
    have h2h := (gnz_q2_clamp_exact_slope_and_u0_reduction_all_branches rU s1 ag h t 0 0 du_top rfl hh_s1 (le_add_right_p h da) ht_s1).2.2.1 h4h
    have hslope : (ag * (rU + ag + 2 * dU) + h * (4 * (2 * r))) + h * (2 * m_hi + s1 + rU + t) <=
                  (ag * (u0 - s1) + h * (4 * u0)) + h * (2 * (3 * rU + 4 * dU) + s1 + rU + t) + 1 * (rU * du_top) := by
      rw [← hu_s, ← hu0_top, ← hm_hi, Nat.one_mul]
      let e : Nat -> Nat | 0 => ag | 1 => u0 - s1 | 2 => du_top | 3 => h | 4 => u0 | 5 => m_hi | 6 => s1 | 7 => rU | _ => t
      have hEq : (ag * ((u0 - s1) + du_top) + h * (4 * (u0 + du_top))) + h * (2 * m_hi + s1 + rU + t) =
                 (ag * (u0 - s1) + h * (4 * u0)) + h * (2 * (m_hi + du_top) + s1 + rU + t) + (ag + 2 * h) * du_top :=
        pexpr_eq_of_norm e ((pv 0 * (pv 1 + pv 2) + pv 3 * (4 * (pv 4 + pv 2))) + pv 3 * (2 * pv 5 + pv 6 + pv 7 + pv 8))
          ((pv 0 * pv 1 + pv 3 * (4 * pv 4)) + pv 3 * (2 * (pv 5 + pv 2) + pv 6 + pv 7 + pv 8) + (pv 0 + 2 * pv 3) * pv 2) rfl
      rw [hEq]; exact add_le_add_left_p _ h2h
    have hcomb := u0_slope_combine_p (D := 1) hu0_top (by rw [Nat.one_mul]; exact hsd) hslope
    rw [Nat.one_mul, Nat.one_mul] at hcomb; exact hcomb

end OffDiagonalMatroidFiltration
