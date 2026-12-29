-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar I Internal Helpers:
-- Pure-Nat subtraction monotonicity, u0-slope lifting combiner, and off-diagonal B_nom core.
import OffDiagonalMatroidFiltration.DiagSub2Core
import OffDiagonalMatroidFiltration.GnzSuperDiagLift

namespace OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

theorem ble_true_of_le_p {a b : Nat} (h : a <= b) : Nat.ble a b = true := by
  induction a generalizing b with
  | zero => rfl
  | succ a' ih =>
      cases b with
      | zero => exact absurd h (Nat.not_succ_le_zero a')
      | succ b' => exact ih (Nat.le_of_succ_le_succ h)

theorem zero_sub_p (k : Nat) : 0 - k = 0 := by
  induction k with
  | zero => rfl
  | succ _ ih => show Nat.pred (0 - _) = 0; rw [ih]; rfl

theorem sub_self_add_p (a q : Nat) : a - (a + q) = 0 := by
  induction a with
  | zero => exact zero_sub_p (0 + q)
  | succ n ih => rw [Nat.succ_add, succ_sub_succ_p]; exact ih

theorem sub_add_le_p (a b d : Nat) : (a + d) - b <= (a - b) + d := by
  cases Nat.le_total b a with
  | inl hba =>
      cases exists_add_of_le_p hba with
      | intro q hq =>
          rw [← hq, Nat.add_assoc, Nat.add_comm b (q + d), add_sub_cancel_p, Nat.add_comm b q, add_sub_cancel_p]
          exact Nat.le.refl
  | inr hab =>
      cases Nat.le_total b (a + d) with
      | inl hle =>
          cases exists_add_of_le_p hle with
          | intro q hq =>
              rw [← hq, Nat.add_comm b q, add_sub_cancel_p]
              have hq_d : q <= d := le_of_add_le_add_left_p (c := a) (Nat.le_trans (add_le_add_right_p hab q) (by rw [hq]; exact Nat.le.refl))
              exact Nat.le_trans hq_d (le_add_left_p _ d)
      | inr hge =>
          cases exists_add_of_le_p hge with
          | intro q hq => rw [← hq, sub_self_add_p]; exact zero_le_p _

theorem sub_mono_left_p {a b c : Nat} (h : a <= b) : a - c <= b - c := by
  cases exists_add_of_le_p h with
  | intro d hd =>
      rw [← hd]
      cases Nat.le_total c a with
      | inl hca =>
          cases exists_add_of_le_p hca with
          | intro q hq =>
              rw [← hq, Nat.add_assoc, Nat.add_comm c (q + d), add_sub_cancel_p, Nat.add_comm c q, add_sub_cancel_p]
              exact le_add_right_p q d
      | inr hac =>
          cases exists_add_of_le_p hac with
          | intro q hq => rw [← hq, sub_self_add_p]; exact zero_le_p _

/-- Shared u0-slope lifting helper: turns a super-diagonal bound at (u0_sd, m_sd) plus a u0-slope bound into arbitrary u0 <= 2*r. -/
theorem u0_slope_combine_p {D r ag rU u0 du_top L_u0 R_u0 L_sd R_sd : Nat}
    (hu0_top : u0 + du_top = 2 * r)
    (hsd : D * (r * ag) + L_sd <= R_sd)
    (hslope : R_sd + L_u0 <= R_u0 + L_sd + D * (rU * du_top)) :
    D * (r * ag + rU * u0) + L_u0 <= R_u0 + D * (rU * (2 * r)) := by
  have h1 := add_le_add_p hsd hslope
  have h2 : (D * (r * ag) + L_u0) + (R_sd + L_sd) <= (R_u0 + D * (rU * du_top)) + (R_sd + L_sd) := by
    let e : Nat -> Nat | 0 => D * (r * ag) | 1 => L_sd | 2 => R_sd | 3 => L_u0 | 4 => R_u0 | _ => D * (rU * du_top)
    have hL : (D * (r * ag) + L_u0) + (R_sd + L_sd) = (D * (r * ag) + L_sd) + (R_sd + L_u0) :=
      pexpr_eq_of_norm e ((pv 0 + pv 3) + (pv 2 + pv 1)) ((pv 0 + pv 1) + (pv 2 + pv 3)) rfl
    have hR : R_sd + (R_u0 + L_sd + D * (rU * du_top)) = (R_u0 + D * (rU * du_top)) + (R_sd + L_sd) :=
      pexpr_eq_of_norm e (pv 2 + (pv 4 + pv 1 + pv 5)) ((pv 4 + pv 5) + (pv 2 + pv 1)) rfl
    rw [hL, ← hR]; exact h1
  have h3 := add_le_add_right_p (le_of_add_le_add_right_p h2) (D * (rU * u0))
  have h2r : D * (rU * du_top) + D * (rU * u0) = D * (rU * (2 * r)) := by
    rw [← Nat.left_distrib, ← Nat.left_distrib, Nat.add_comm du_top u0, hu0_top]
  let e2 : Nat -> Nat | 0 => D | 1 => r * ag | 2 => rU * u0 | 3 => L_u0 | 4 => R_u0 | _ => D * (rU * du_top)
  have hL2 : D * (r * ag + rU * u0) + L_u0 = D * (r * ag) + L_u0 + D * (rU * u0) :=
    pexpr_eq_of_norm e2 (pv 0 * (pv 1 + pv 2) + pv 3) (pv 0 * pv 1 + pv 3 + pv 0 * pv 2) rfl
  have hR2 : R_u0 + D * (rU * du_top) + D * (rU * u0) = R_u0 + (D * (rU * du_top) + D * (rU * u0)) :=
    Nat.add_assoc _ _ _
  rw [hL2]; rw [hR2, h2r] at h3; exact h3

theorem offdiag_Bnom_core (s1 h da dU u0 du_top : Nat)
    (hs2a : s1 <= 2 * (h + da)) (h2h : 2 * h <= s1)
    (hu0_ge : s1 + (h + da) <= u0)
    (hu0_top : u0 + du_top = 2 * ((s1 + (h + da)) + dU)) :
    let ag := h + da; let rU := s1 + ag; let r := rU + dU
    let b0 := u0 - 2 * s1
    r * ag + rU * u0 + h * (u0 + rU) <= ag * (u0 - s1) + h * (2 * b0 + 2 * s1) + rU * (2 * r) := by
  intro ag rU r b0
  have hdiag : rU * ag + h * (3 * rU) <= ag * (rU + ag) + h * (4 * ag + 2 * s1) := by
    cases exists_add_of_le_p hs2a with
    | intro d hd =>
        have hadd : (rU * ag + h * (3 * rU)) + h * d <= (ag * (rU + ag) + h * (4 * ag + 2 * s1)) + h * d := by
          have hs_eq : s1 + d = 2 * ag := hd
          let e : Nat -> Nat | 0 => s1 | 1 => h | 2 => da | _ => d
          have hStep : ((s1 + (h + da)) * (h + da) + h * (3 * (s1 + (h + da)))) + h * d =
                       (s1 + (h + da)) * (h + da) + h * (2 * s1 + 3 * (h + da) + (s1 + d)) :=
            pexpr_eq_of_norm e (((pv 0 + (pv 1 + pv 2)) * (pv 1 + pv 2) + pv 1 * (3 * (pv 0 + (pv 1 + pv 2)))) + pv 1 * pv 3)
              ((pv 0 + (pv 1 + pv 2)) * (pv 1 + pv 2) + pv 1 * (2 * pv 0 + 3 * (pv 1 + pv 2) + (pv 0 + pv 3))) rfl
          change ((s1 + (h + da)) * (h + da) + h * (3 * (s1 + (h + da)))) + h * d <=
                 ((h + da) * ((s1 + (h + da)) + (h + da)) + h * (4 * (h + da) + 2 * s1)) + h * d
          rw [hStep, hs_eq]
          exact pexpr_le_of_norm e
            ((pv 0 + (pv 1 + pv 2)) * (pv 1 + pv 2) + pv 1 * (2 * pv 0 + 3 * (pv 1 + pv 2) + 2 * (pv 1 + pv 2)))
            (((pv 1 + pv 2) * ((pv 0 + (pv 1 + pv 2)) + (pv 1 + pv 2)) + pv 1 * (4 * (pv 1 + pv 2) + 2 * pv 0)) + pv 1 * pv 3) rfl
        exact le_of_add_le_add_right_p hadd
  have hsd : r * ag + h * (2 * r + rU) <= ag * (2 * r - s1) + h * (2 * (2 * r - 2 * s1) + 2 * s1) := by
    have h2rs : 2 * r - s1 = rU + ag + 2 * dU := by
      have hEq : 2 * r = (rU + ag + 2 * dU) + s1 := by
        let e : Nat -> Nat | 0 => s1 | 1 => ag | _ => dU
        exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2)) (((pv 0 + pv 1) + pv 1 + 2 * pv 2) + pv 0) rfl
      rw [hEq, add_sub_cancel_p]
    have h2r2s : 2 * r - 2 * s1 = 2 * ag + 2 * dU := by
      have hEq : 2 * r = (2 * ag + 2 * dU) + 2 * s1 := by
        let e : Nat -> Nat | 0 => s1 | 1 => ag | _ => dU
        exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2)) ((2 * pv 1 + 2 * pv 2) + 2 * pv 0) rfl
      rw [hEq, add_sub_cancel_p]
    rw [h2rs, h2r2s]
    have hlift := (gnz_superdiagonal_deltaU_lift_all_five_pieces s1 ag h da 0 dU rfl).2.2.1
    have hadd := add_le_add_p hdiag hlift
    let e : Nat -> Nat | 0 => rU | 1 => ag | 2 => h | 3 => s1 | _ => dU
    have hL : (rU + dU) * ag + h * (2 * (rU + dU) + rU) = ((rU * ag + h * (3 * rU)) + dU * ag) + 2 * dU * h :=
      pexpr_eq_of_norm e ((pv 0 + pv 4) * pv 1 + pv 2 * (2 * (pv 0 + pv 4) + pv 0))
        (((pv 0 * pv 1 + pv 2 * (3 * pv 0)) + pv 4 * pv 1) + 2 * pv 4 * pv 2) rfl
    have hR : ag * (rU + ag + 2 * dU) + h * (2 * (2 * ag + 2 * dU) + 2 * s1) =
              ((ag * (rU + ag) + h * (4 * ag + 2 * s1)) + 2 * dU * (ag + h)) + 2 * dU * h :=
      pexpr_eq_of_norm e (pv 1 * (pv 0 + pv 1 + 2 * pv 4) + pv 2 * (2 * (2 * pv 1 + 2 * pv 4) + 2 * pv 3))
        (((pv 1 * (pv 0 + pv 1) + pv 2 * (4 * pv 1 + 2 * pv 3)) + 2 * pv 4 * (pv 1 + pv 2)) + 2 * pv 4 * pv 2) rfl
    rw [hL, hR]; exact add_le_add_right_p hadd (2 * dU * h)
  have hu0_sub : (u0 - s1) + du_top = 2 * r - s1 := by
    have hs_u0 : s1 <= u0 := Nat.le_trans (le_add_right_p s1 ag) hu0_ge
    cases exists_add_of_le_p hs_u0 with
    | intro q hq =>
        rw [← hu0_top, ← hq, Nat.add_assoc, Nat.add_comm s1 (q + du_top), add_sub_cancel_p, Nat.add_comm s1 q, add_sub_cancel_p]
  have hb_le : 2 * r - 2 * s1 <= b0 + du_top := by rw [← hu0_top]; exact sub_add_le_p u0 (2 * s1) du_top
  have hh_s1 : h <= s1 := Nat.le_trans (le_add_right_p h h) (by rw [← Nat.two_mul]; exact h2h)
  have hagh : (ag + h) * du_top <= rU * du_top :=
    (gnz_q2_clamp_exact_slope_and_u0_reduction_all_branches rU s1 ag h 0 0 0 du_top rfl hh_s1 (le_add_right_p h da) (zero_le_p s1)).2.1
  have hslope : (ag * (2 * r - s1) + h * (2 * (2 * r - 2 * s1) + 2 * s1)) + h * (u0 + rU) <=
                (ag * (u0 - s1) + h * (2 * b0 + 2 * s1)) + h * (2 * r + rU) + 1 * (rU * du_top) := by
    rw [← hu0_sub]
    have hStep : (ag * ((u0 - s1) + du_top) + h * (2 * (2 * r - 2 * s1) + 2 * s1)) + h * (u0 + rU) <=
                 (ag * ((u0 - s1) + du_top) + h * (2 * (b0 + du_top) + 2 * s1)) + h * (u0 + rU) :=
      add_le_add_right_p (add_le_add_left_p _ (mul_le_mul_left_p h (add_le_add_right_p (mul_le_mul_left_p 2 hb_le) (2 * s1)))) _
    let e : Nat -> Nat | 0 => ag | 1 => u0 - s1 | 2 => du_top | 3 => h | 4 => b0 | 5 => s1 | 6 => u0 | _ => rU
    have hEq : (ag * ((u0 - s1) + du_top) + h * (2 * (b0 + du_top) + 2 * s1)) + h * (u0 + rU) =
               (ag * (u0 - s1) + h * (2 * b0 + 2 * s1)) + h * ((u0 + du_top) + rU) + (ag + h) * du_top :=
      pexpr_eq_of_norm e ((pv 0 * (pv 1 + pv 2) + pv 3 * (2 * (pv 4 + pv 2) + 2 * pv 5)) + pv 3 * (pv 6 + pv 7))
        ((pv 0 * pv 1 + pv 3 * (2 * pv 4 + 2 * pv 5)) + pv 3 * ((pv 6 + pv 2) + pv 7) + (pv 0 + pv 3) * pv 2) rfl
    rw [Nat.one_mul]; exact Nat.le_trans hStep (by rw [hEq, hu0_top]; exact add_le_add_left_p _ hagh)
  have hcomb := u0_slope_combine_p (D := 1) hu0_top (by rw [Nat.one_mul]; exact hsd) hslope
  rw [Nat.one_mul, Nat.one_mul] at hcomb; exact hcomb


theorem assemble_with_L_p {r rU rV s1 ag dU du u0 v0 dv sv dsv sE e de D L R : Nat}
    (hrU : rU = s1 + ag) (hr : r = rU + dU) (hu0 : u0 = rU + du)
    (hv0 : v0 = rV + dv) (hr_sv : r = sv + dsv) (hsv_rV : sv <= rV) (hrV_r : rV <= r)
    (hv_2r : v0 <= 2 * r) (he : e = u0 + v0 + de) (hsE : s1 + sv <= sE)
    (hInner : D * (r * ag + rU * u0) + L <= R + D * (rU * (2 * r)) + D * (r * de)) :
    D * (r * (2 * u0 + 2 * v0)) + L <= D * (dv * dsv + dU * du + r * sE + 2 * (r * r) + r * e) + R := by
  have hTail : dU * du + r * ag + r * s1 + r * r + rU * u0 = r * u0 + dU * dU + rU * (2 * r) := by
    rw [hr, hu0, hrU]
    let env : Nat -> Nat | 0 => s1 | 1 => ag | 2 => dU | _ => du
    exact pexpr_eq_of_norm env
      (pv 2 * pv 3 + ((pv 0 + pv 1) + pv 2) * pv 1 + ((pv 0 + pv 1) + pv 2) * pv 0 +
        ((pv 0 + pv 1) + pv 2) * ((pv 0 + pv 1) + pv 2) + (pv 0 + pv 1) * ((pv 0 + pv 1) + pv 3))
      (((pv 0 + pv 1) + pv 2) * ((pv 0 + pv 1) + pv 3) + pv 2 * pv 2 +
        (pv 0 + pv 1) * (2 * ((pv 0 + pv 1) + pv 2))) rfl
  have hU : D * (r * u0) + L <= D * (dU * du + r * s1 + r * r + r * de) + R := by
    have h1 := add_le_add_right_p hInner (D * (dU * du + r * s1 + r * r))
    have h2 : (D * (r * u0) + L) + D * (rU * (2 * r)) <=
              (D * (dU * du + r * s1 + r * r + r * de) + R) + D * (rU * (2 * r)) := by
      have hle := le_add_right_p ((D * (r * u0) + L) + D * (rU * (2 * r))) (D * (dU * dU))
      let e1 : Nat -> Nat | 0 => D | 1 => r * u0 | 2 => L | 3 => rU * (2 * r) | 4 => dU * dU | 5 => dU * du | 6 => r * ag | 7 => r * s1 | 8 => r * r | _ => rU * u0
      have hA : ((D * (r * u0) + L) + D * (rU * (2 * r))) + D * (dU * dU) =
                D * (r * u0 + dU * dU + rU * (2 * r)) + L :=
        pexpr_eq_of_norm e1 (((pv 0 * pv 1 + pv 2) + pv 0 * pv 3) + pv 0 * pv 4) (pv 0 * (pv 1 + pv 4 + pv 3) + pv 2) rfl
      have hB : D * (dU * du + r * ag + r * s1 + r * r + rU * u0) + L =
                (D * (r * ag + rU * u0) + L) + D * (dU * du + r * s1 + r * r) :=
        pexpr_eq_of_norm e1 (pv 0 * (pv 5 + pv 6 + pv 7 + pv 8 + pv 9) + pv 2)
          ((pv 0 * (pv 6 + pv 9) + pv 2) + pv 0 * (pv 5 + pv 7 + pv 8)) rfl
      let e2 : Nat -> Nat | 0 => D | 1 => R | 2 => rU * (2 * r) | 3 => r * de | _ => dU * du + r * s1 + r * r
      have hC : (R + D * (rU * (2 * r)) + D * (r * de)) + D * (dU * du + r * s1 + r * r) =
                (D * (dU * du + r * s1 + r * r + r * de) + R) + D * (rU * (2 * r)) :=
        pexpr_eq_of_norm e2 ((pv 1 + pv 0 * pv 2 + pv 0 * pv 3) + pv 0 * pv 4) ((pv 0 * (pv 4 + pv 3) + pv 1) + pv 0 * pv 2) rfl
      rw [hA, ← hTail, hB] at hle
      exact Nat.le_trans hle (by rw [← hC]; exact h1)
    exact le_of_add_le_add_right_p h2
  have hV := mul_le_mul_left_p D (gnz_v_side_universal r v0 rV dv sv dsv hv0 hr_sv hsv_rV hrV_r hv_2r)
  have hadd := add_le_add_right_p (add_le_add_p hU hV) (D * (r * (u0 + v0)))
  have hsEm := mul_le_mul_left_p D (mul_le_mul_left_p r hsE)
  rw [Nat.left_distrib r s1 sv] at hsEm
  let eL : Nat -> Nat | 0 => D | 1 => r | 2 => u0 | 3 => v0 | _ => L
  have hL : (D * (r * u0) + L) + D * (r * v0) + D * (r * (u0 + v0)) = D * (r * (2 * u0 + 2 * v0)) + L :=
    pexpr_eq_of_norm eL ((pv 0 * (pv 1 * pv 2) + pv 4) + pv 0 * (pv 1 * pv 3) + pv 0 * (pv 1 * (pv 2 + pv 3)))
      (pv 0 * (pv 1 * (2 * pv 2 + 2 * pv 3)) + pv 4) rfl
  let eR : Nat -> Nat | 0 => D | 1 => dv * dsv | 2 => dU * du | 3 => r * s1 | 4 => r * sv | 5 => r * r | 6 => r * de | 7 => r * (u0 + v0) | _ => R
  have hR : (D * (dU * du + r * s1 + r * r + r * de) + R) + D * (dv * dsv + r * sv + r * r) + D * (r * (u0 + v0)) =
            D * (dv * dsv + dU * du + 2 * (r * r) + (r * (u0 + v0) + r * de)) + R + D * (r * s1 + r * sv) :=
    pexpr_eq_of_norm eR ((pv 0 * (pv 2 + pv 3 + pv 5 + pv 6) + pv 8) + pv 0 * (pv 1 + pv 4 + pv 5) + pv 0 * pv 7)
      (pv 0 * (pv 1 + pv 2 + 2 * pv 5 + (pv 7 + pv 6)) + pv 8 + pv 0 * (pv 3 + pv 4)) rfl
  have he_eq : r * (u0 + v0) + r * de = r * e := by rw [he]; exact (Nat.left_distrib r (u0 + v0) de).symm
  rw [hL, hR, he_eq] at hadd
  have hstep := Nat.le_trans hadd (add_le_add_left_p _ hsEm)
  let eF : Nat -> Nat | 0 => D | 1 => dv * dsv | 2 => dU * du | 3 => r * sE | 4 => r * r | 5 => r * e | _ => R
  have hF : D * (dv * dsv + dU * du + 2 * (r * r) + r * e) + R + D * (r * sE) =
            D * (dv * dsv + dU * du + r * sE + 2 * (r * r) + r * e) + R :=
    pexpr_eq_of_norm eF (pv 0 * (pv 1 + pv 2 + 2 * pv 4 + pv 5) + pv 6 + pv 0 * pv 3)
      (pv 0 * (pv 1 + pv 2 + pv 3 + 2 * pv 4 + pv 5) + pv 6) rfl
  rw [hF] at hstep; exact hstep


end OffDiagonalMatroidFiltration.Internal
