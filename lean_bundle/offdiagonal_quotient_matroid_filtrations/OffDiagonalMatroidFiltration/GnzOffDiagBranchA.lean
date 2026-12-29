-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar I.3 (Theorem 5):
-- Off-Diagonal Branch A — R0 >= (s1 - 2*h)_+ Closure for ALL 1 <= rU <= r, rU <= u0 <= 2*r.
import OffDiagonalMatroidFiltration.GnzOffDiagHelpers

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Theorem 5 (Off-Diagonal Branch A — R0 >= (s1 - 2*h)_+ Closure for ALL 1 <= rU <= r, rU <= u0 <= 2*r):
    Proves Branch A satisfies r*ag + rU*u0 + h*(u0 + rU) <= ag*(u0 - s1) + h*(2*b_hi + 2*s1) + rU*(2*r)
    for EVERY rU = s1 + ag <= r, EVERY u0 in [rU, 2*r], and EVERY h <= min(ag, s1). -/
theorem gnz_offdiag_branchA_all_r
    (s1 ag h dU u0 du_top : Nat)
    (hha : h <= ag) (hhs : h <= s1)
    (hu0_ge : s1 + ag <= u0)
    (hu0_top : u0 + du_top = 2 * ((s1 + ag) + dU)) :
    let rU := s1 + ag; let r := rU + dU
    let b_hi := u0 + (s1 - 2 * h) - 2 * s1
    r * ag + rU * u0 + h * (u0 + rU) <= ag * (u0 - s1) + h * (2 * b_hi + 2 * s1) + rU * (2 * r) := by
  intro rU r b_hi
  have hsd : r * ag + h * (2 * r + rU) <= ag * (2 * r - s1) + h * (2 * (2 * r + (s1 - 2 * h) - 2 * s1) + 2 * s1) := by
    have h2rs : 2 * r - s1 = rU + ag + 2 * dU := by
      have hEq : 2 * r = (rU + ag + 2 * dU) + s1 := by
        let e : Nat -> Nat | 0 => s1 | 1 => ag | _ => dU
        exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2)) (((pv 0 + pv 1) + pv 1 + 2 * pv 2) + pv 0) rfl
      rw [hEq, add_sub_cancel_p]
    rw [h2rs]
    cases exists_add_of_le_p hha with
    | intro da hda =>
        have hlift := (gnz_superdiagonal_deltaU_lift_all_five_pieces s1 ag h da 0 dU hda.symm).2.2.1
        cases Nat.le_total (2 * h) s1 with
        | inl h2h =>
            have hdiag := (diag_branchA_base s1 ag h hha hhs).1 h2h
            have hbhi_sd : 2 * r + (s1 - 2 * h) - 2 * s1 + 2 * h = rU + ag + 2 * dU := by
              cases exists_add_of_le_p h2h with
              | intro ds hds =>
                  have hs1 : s1 - 2 * h = ds := by rw [← hds, Nat.add_comm (2 * h) ds, add_sub_cancel_p]
                  have hEq : 2 * r + ds = (2 * ag + 2 * dU + ds) + 2 * s1 := by
                    let e : Nat -> Nat | 0 => s1 | 1 => ag | 2 => dU | _ => ds
                    exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2) + pv 3) ((2 * pv 1 + 2 * pv 2 + pv 3) + 2 * pv 0) rfl
                  rw [hs1, hEq, add_sub_cancel_p]
                  let e2 : Nat -> Nat | 0 => s1 | 1 => ag | 2 => dU | 3 => h | _ => ds
                  have h1 : 2 * ag + 2 * dU + ds + 2 * h = (2 * h + ds) + 2 * ag + 2 * dU :=
                    pexpr_eq_of_norm e2 (2 * pv 1 + 2 * pv 2 + pv 4 + 2 * pv 3) ((2 * pv 3 + pv 4) + 2 * pv 1 + 2 * pv 2) rfl
                  rw [h1, hds]
                  exact pexpr_eq_of_norm e2 (pv 0 + 2 * pv 1 + 2 * pv 2) ((pv 0 + pv 1) + pv 1 + 2 * pv 2) rfl
            have hadd := add_le_add_p hdiag hlift
            have hstep : (r * ag + h * (2 * r + rU)) + 4 * (h * h) <=
                         (ag * (rU + ag + 2 * dU) + h * (2 * (2 * r + (s1 - 2 * h) - 2 * s1) + 2 * s1)) + 4 * (h * h) := by
              have hEqR : (ag * (rU + ag + 2 * dU) + h * (2 * (2 * r + (s1 - 2 * h) - 2 * s1) + 2 * s1)) + 4 * (h * h) =
                          ag * (rU + ag + 2 * dU) + h * (2 * ((2 * r + (s1 - 2 * h) - 2 * s1) + 2 * h) + 2 * s1) := by
                let e : Nat -> Nat | 0 => ag * (rU + ag + 2 * dU) | 1 => h | 2 => 2 * r + (s1 - 2 * h) - 2 * s1 | _ => s1
                exact pexpr_eq_of_norm e ((pv 0 + pv 1 * (2 * pv 2 + 2 * pv 3)) + 4 * (pv 1 * pv 1))
                  (pv 0 + pv 1 * (2 * (pv 2 + 2 * pv 1) + 2 * pv 3)) rfl
              rw [hEqR, hbhi_sd]
              let e : Nat -> Nat | 0 => rU | 1 => ag | 2 => h | 3 => s1 | _ => dU
              have hL : ((rU + dU) * ag + h * (2 * (rU + dU) + rU)) + 4 * (h * h) =
                        (rU * ag + 4 * (h * h)) + dU * ag + h * (3 * rU + 2 * dU) :=
                pexpr_eq_of_norm e (((pv 0 + pv 4) * pv 1 + pv 2 * (2 * (pv 0 + pv 4) + pv 0)) + 4 * (pv 2 * pv 2))
                  ((pv 0 * pv 1 + 4 * (pv 2 * pv 2)) + pv 4 * pv 1 + pv 2 * (3 * pv 0 + 2 * pv 4)) rfl
              have hR : ag * (rU + ag + 2 * dU) + h * (2 * (rU + ag + 2 * dU) + 2 * s1) =
                        (ag * (rU + ag) + h * rU) + 2 * dU * (ag + h) + h * (3 * rU + 2 * dU) := by
                change ag * ((s1 + ag) + ag + 2 * dU) + h * (2 * ((s1 + ag) + ag + 2 * dU) + 2 * s1) =
                       (ag * ((s1 + ag) + ag) + h * (s1 + ag)) + 2 * dU * (ag + h) + h * (3 * (s1 + ag) + 2 * dU)
                exact pexpr_eq_of_norm e (pv 1 * ((pv 3 + pv 1) + pv 1 + 2 * pv 4) + pv 2 * (2 * ((pv 3 + pv 1) + pv 1 + 2 * pv 4) + 2 * pv 3))
                  ((pv 1 * ((pv 3 + pv 1) + pv 1) + pv 2 * (pv 3 + pv 1)) + 2 * pv 4 * (pv 1 + pv 2) + pv 2 * (3 * (pv 3 + pv 1) + 2 * pv 4)) rfl
              rw [hL, hR]; exact add_le_add_right_p hadd _
            exact le_of_add_le_add_right_p hstep
        | inr h2h =>
            have hdiag := (diag_branchA_base s1 ag h hha hhs).2 h2h
            have hs0 : s1 - 2 * h = 0 := by
              cases exists_add_of_le_p h2h with
              | intro q hq => rw [← hq, sub_self_add_p]
            have hbhi_sd : 2 * r + (s1 - 2 * h) - 2 * s1 = 2 * ag + 2 * dU := by
              rw [hs0, Nat.add_zero]
              have hEq : 2 * r = (2 * ag + 2 * dU) + 2 * s1 := by
                let e : Nat -> Nat | 0 => s1 | 1 => ag | _ => dU
                exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2)) ((2 * pv 1 + 2 * pv 2) + 2 * pv 0) rfl
              rw [hEq, add_sub_cancel_p]
            rw [hbhi_sd]
            have hadd := add_le_add_p hdiag hlift
            let e : Nat -> Nat | 0 => s1 | 1 => ag | 2 => h | _ => dU
            have hL : ((s1 + ag) + dU) * ag + h * (2 * ((s1 + ag) + dU) + (s1 + ag)) =
                      ((s1 + ag) * ag + h * (2 * s1)) + dU * ag + h * (s1 + 3 * ag + 2 * dU) :=
              pexpr_eq_of_norm e (((pv 0 + pv 1) + pv 3) * pv 1 + pv 2 * (2 * ((pv 0 + pv 1) + pv 3) + (pv 0 + pv 1)))
                (((pv 0 + pv 1) * pv 1 + pv 2 * (2 * pv 0)) + pv 3 * pv 1 + pv 2 * (pv 0 + 3 * pv 1 + 2 * pv 3)) rfl
            have hR : ag * ((s1 + ag) + ag + 2 * dU) + h * (2 * (2 * ag + 2 * dU) + 2 * s1) =
                      (ag * ((s1 + ag) + ag) + h * (s1 + ag)) + 2 * dU * (ag + h) + h * (s1 + 3 * ag + 2 * dU) :=
              pexpr_eq_of_norm e (pv 1 * ((pv 0 + pv 1) + pv 1 + 2 * pv 3) + pv 2 * (2 * (2 * pv 1 + 2 * pv 3) + 2 * pv 0))
                ((pv 1 * ((pv 0 + pv 1) + pv 1) + pv 2 * (pv 0 + pv 1)) + 2 * pv 3 * (pv 1 + pv 2) + pv 2 * (pv 0 + 3 * pv 1 + 2 * pv 3)) rfl
            change ((s1 + ag) + dU) * ag + h * (2 * ((s1 + ag) + dU) + (s1 + ag)) <=
                   ag * ((s1 + ag) + ag + 2 * dU) + h * (2 * (2 * ag + 2 * dU) + 2 * s1)
            rw [hL, hR]; exact add_le_add_right_p hadd _
  have hu0_sub : (u0 - s1) + du_top = 2 * r - s1 := by
    have hs_u0 : s1 <= u0 := Nat.le_trans (le_add_right_p s1 ag) hu0_ge
    cases exists_add_of_le_p hs_u0 with
    | intro q hq =>
        rw [← hu0_top, ← hq, Nat.add_assoc, Nat.add_comm s1 (q + du_top), add_sub_cancel_p, Nat.add_comm s1 q, add_sub_cancel_p]
  have hb_le : 2 * r + (s1 - 2 * h) - 2 * s1 <= b_hi + du_top := by
    have hEq : 2 * r + (s1 - 2 * h) = (u0 + (s1 - 2 * h)) + du_top := by
      rw [← hu0_top, Nat.add_assoc, Nat.add_comm du_top (s1 - 2 * h), ← Nat.add_assoc]
    rw [hEq]; exact sub_add_le_p (u0 + (s1 - 2 * h)) (2 * s1) du_top
  have hagh : (ag + h) * du_top <= rU * du_top :=
    (gnz_q2_clamp_exact_slope_and_u0_reduction_all_branches rU s1 ag h 0 0 0 du_top rfl hhs hha (zero_le_p s1)).2.1
  have hslope : (ag * (2 * r - s1) + h * (2 * (2 * r + (s1 - 2 * h) - 2 * s1) + 2 * s1)) + h * (u0 + rU) <=
                (ag * (u0 - s1) + h * (2 * b_hi + 2 * s1)) + h * (2 * r + rU) + 1 * (rU * du_top) := by
    rw [← hu0_sub]
    have hStep : (ag * ((u0 - s1) + du_top) + h * (2 * (2 * r + (s1 - 2 * h) - 2 * s1) + 2 * s1)) + h * (u0 + rU) <=
                 (ag * ((u0 - s1) + du_top) + h * (2 * (b_hi + du_top) + 2 * s1)) + h * (u0 + rU) :=
      add_le_add_right_p (add_le_add_left_p _ (mul_le_mul_left_p h (add_le_add_right_p (mul_le_mul_left_p 2 hb_le) (2 * s1)))) _
    let e : Nat -> Nat | 0 => ag | 1 => u0 - s1 | 2 => du_top | 3 => h | 4 => b_hi | 5 => s1 | 6 => u0 | _ => rU
    have hEq : (ag * ((u0 - s1) + du_top) + h * (2 * (b_hi + du_top) + 2 * s1)) + h * (u0 + rU) =
               (ag * (u0 - s1) + h * (2 * b_hi + 2 * s1)) + h * ((u0 + du_top) + rU) + (ag + h) * du_top :=
      pexpr_eq_of_norm e ((pv 0 * (pv 1 + pv 2) + pv 3 * (2 * (pv 4 + pv 2) + 2 * pv 5)) + pv 3 * (pv 6 + pv 7))
        ((pv 0 * pv 1 + pv 3 * (2 * pv 4 + 2 * pv 5)) + pv 3 * ((pv 6 + pv 2) + pv 7) + (pv 0 + pv 3) * pv 2) rfl
    rw [Nat.one_mul]; exact Nat.le_trans hStep (by rw [hEq, hu0_top]; exact add_le_add_left_p _ hagh)
  have hcomb := u0_slope_combine_p (D := 1) hu0_top (by rw [Nat.one_mul]; exact hsd) hslope
  rw [Nat.one_mul, Nat.one_mul] at hcomb; exact hcomb

end OffDiagonalMatroidFiltration
