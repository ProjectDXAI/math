-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar I.1a (Theorems 1-2):
-- Exact Tail-Deficit Identity & r_U <= r_V Symmetry Reduction, and Universal -r_U/2 m-Slope Law.
import OffDiagonalMatroidFiltration.BlockingCore

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Theorem 1 (Exact Tail-Deficit Identity & r_U <= r_V Symmetry Reduction):
    For rU = s1 + ag, r = rU + dU, u0 = rU + du:
    (a) Exact identity: dU*du + r*ag + r*s1 + r^2 + rU*u0 = r*u0 + dU^2 + rU*(2*r).
    (b) Tail-deficit U-side assembly at arbitrary positive scaling denominator D.
    (c) Full scaled U/V assembly into r*(2*u0 + 2*v0) <= dV + tail + phi + r*sE + 2*r^2 + r*e
        under rU <= rV (with symmetry dichotomy rU <= rV \/ rV <= rU). -/
theorem gnz_exact_tail_deficit_and_rU_symmetry_reduction
    (r rU rV s1 ag dU du u0 v0 dv sv dsv sE e de D phiNum : Nat)
    (hrU : rU = s1 + ag)
    (hr : r = rU + dU)
    (hu0 : u0 = rU + du)
    (hv0 : v0 = rV + dv)
    (hr_sv : r = sv + dsv)
    (hsv_rV : sv <= rV)
    (hrV_r : rV <= r)
    (hv_2r : v0 <= 2 * r)
    (he : e = u0 + v0 + de)
    (hsE : s1 + sv <= sE)
    (hInner : D * (r * ag + rU * u0) <= phiNum + D * (rU * (2 * r)) + D * (r * de)) :
    (dU * du + r * ag + r * s1 + r * r + rU * u0 = r * u0 + dU * dU + rU * (2 * r)) ∧
    (D * (r * u0) <= D * (dU * du + r * s1 + r * r + r * de) + phiNum) ∧
    (D * (r * (2 * u0 + 2 * v0)) <= D * (dv * dsv + dU * du + r * sE + 2 * (r * r) + r * e) + phiNum) ∧
    (rU <= rV ∨ rV <= rU) := by
  have hTail : dU * du + r * ag + r * s1 + r * r + rU * u0 = r * u0 + dU * dU + rU * (2 * r) := by
    rw [hr, hu0, hrU]
    let env : Nat -> Nat | 0 => s1 | 1 => ag | 2 => dU | _ => du
    exact pexpr_eq_of_norm env
      (pv 2 * pv 3 + ((pv 0 + pv 1) + pv 2) * pv 1 + ((pv 0 + pv 1) + pv 2) * pv 0 +
        ((pv 0 + pv 1) + pv 2) * ((pv 0 + pv 1) + pv 2) + (pv 0 + pv 1) * ((pv 0 + pv 1) + pv 3))
      (((pv 0 + pv 1) + pv 2) * ((pv 0 + pv 1) + pv 3) + pv 2 * pv 2 +
        (pv 0 + pv 1) * (2 * ((pv 0 + pv 1) + pv 2))) rfl
  have hU : D * (r * u0) <= D * (dU * du + r * s1 + r * r + r * de) + phiNum := by
    have h1 := add_le_add_right_p hInner (D * (dU * du + r * s1 + r * r))
    have h2 := Nat.le_trans (le_add_right_p (D * (r * u0 + rU * (2 * r))) (D * (dU * dU)))
      (by
        let env : Nat -> Nat | 0 => D | 1 => r * u0 | 2 => rU * (2 * r) | 3 => dU * dU | 4 => dU * du | 5 => r * ag | 6 => r * s1 | 7 => r * r | _ => rU * u0
        have hEq1 : D * (r * u0 + rU * (2 * r)) + D * (dU * dU) = D * (r * u0 + dU * dU + rU * (2 * r)) :=
          pexpr_eq_of_norm env (pv 0 * (pv 1 + pv 2) + pv 0 * pv 3) (pv 0 * (pv 1 + pv 3 + pv 2)) rfl
        have hEq2 : D * (dU * du + r * ag + r * s1 + r * r + rU * u0) =
                    D * (r * ag + rU * u0) + D * (dU * du + r * s1 + r * r) :=
          pexpr_eq_of_norm env (pv 0 * (pv 4 + pv 5 + pv 6 + pv 7 + pv 8)) (pv 0 * (pv 5 + pv 8) + pv 0 * (pv 4 + pv 6 + pv 7)) rfl
        rw [hEq1, ← hTail, hEq2]; exact h1)
    let envR : Nat -> Nat | 0 => D | 1 => phiNum | 2 => rU * (2 * r) | 3 => r * de | 4 => dU * du + r * s1 + r * r | _ => r * u0
    have hL : D * (r * u0 + rU * (2 * r)) = D * (r * u0) + D * (rU * (2 * r)) :=
      pexpr_eq_of_norm envR (pv 0 * (pv 5 + pv 2)) (pv 0 * pv 5 + pv 0 * pv 2) rfl
    have hR : phiNum + D * (rU * (2 * r)) + D * (r * de) + D * (dU * du + r * s1 + r * r) =
              (D * (dU * du + r * s1 + r * r + r * de) + phiNum) + D * (rU * (2 * r)) :=
      pexpr_eq_of_norm envR (pv 1 + pv 0 * pv 2 + pv 0 * pv 3 + pv 0 * pv 4)
        ((pv 0 * (pv 4 + pv 3) + pv 1) + pv 0 * pv 2) rfl
    rw [hL, hR] at h2
    exact le_of_add_le_add_right_p h2
  have hV := mul_le_mul_left_p D (gnz_v_side_universal r v0 rV dv sv dsv hv0 hr_sv hsv_rV hrV_r hv_2r)
  have hUV : D * (r * (2 * u0 + 2 * v0)) <= D * (dv * dsv + dU * du + r * sE + 2 * (r * r) + r * e) + phiNum := by
    have hadd := add_le_add_right_p (add_le_add_p hU hV) (D * (r * (u0 + v0)))
    have hsEm := mul_le_mul_left_p D (mul_le_mul_left_p r hsE)
    rw [Nat.left_distrib r s1 sv] at hsEm
    let eL : Nat -> Nat | 0 => D | 1 => r | 2 => u0 | _ => v0
    have hL : D * (r * u0) + D * (r * v0) + D * (r * (u0 + v0)) = D * (r * (2 * u0 + 2 * v0)) :=
      pexpr_eq_of_norm eL (pv 0 * (pv 1 * pv 2) + pv 0 * (pv 1 * pv 3) + pv 0 * (pv 1 * (pv 2 + pv 3)))
        (pv 0 * (pv 1 * (2 * pv 2 + 2 * pv 3))) rfl
    let eR : Nat -> Nat | 0 => D | 1 => dv * dsv | 2 => dU * du | 3 => r * s1 | 4 => r * sv | 5 => r * r | 6 => r * de | 7 => r * (u0 + v0) | _ => phiNum
    have hR : (D * (dU * du + r * s1 + r * r + r * de) + phiNum) + D * (dv * dsv + r * sv + r * r) + D * (r * (u0 + v0)) =
              D * (dv * dsv + dU * du + 2 * (r * r) + (r * (u0 + v0) + r * de)) + phiNum + D * (r * s1 + r * sv) :=
      pexpr_eq_of_norm eR ((pv 0 * (pv 2 + pv 3 + pv 5 + pv 6) + pv 8) + pv 0 * (pv 1 + pv 4 + pv 5) + pv 0 * pv 7)
        (pv 0 * (pv 1 + pv 2 + 2 * pv 5 + (pv 7 + pv 6)) + pv 8 + pv 0 * (pv 3 + pv 4)) rfl
    have he_eq : r * (u0 + v0) + r * de = r * e := by rw [he]; exact (Nat.left_distrib r (u0 + v0) de).symm
    rw [hL, hR, he_eq] at hadd
    have hstep := Nat.le_trans hadd (add_le_add_left_p _ hsEm)
    let eF : Nat -> Nat | 0 => D | 1 => dv * dsv | 2 => dU * du | 3 => r * sE | 4 => r * r | 5 => r * e | _ => phiNum
    have hF : D * (dv * dsv + dU * du + 2 * (r * r) + r * e) + phiNum + D * (r * sE) =
              D * (dv * dsv + dU * du + r * sE + 2 * (r * r) + r * e) + phiNum :=
      pexpr_eq_of_norm eF (pv 0 * (pv 1 + pv 2 + 2 * pv 4 + pv 5) + pv 6 + pv 0 * pv 3)
        (pv 0 * (pv 1 + pv 2 + pv 3 + 2 * pv 4 + pv 5) + pv 6) rfl
    rw [hF] at hstep; exact hstep
  exact ⟨hTail, hU, hUV, Nat.le_total rU rV⟩

/-- Theorem 2 (Universal Half-rU m-Slope Law & Monotone e/mU Reduction Across All Branch B Pieces):
    For ALL 2*h <= s1 <= rU <= r and t <= s1:
    (a) B_ac slope <= rU/2; (b) B_clo slope <= rU/4; (c) B_ed slope <= rU/2;
    (d) Exact mU upper bound cM * mU <= cM * (u0 + 2*r - rU) + D * (r * de) for any cM <= D*r. -/
theorem gnz_universal_m_slope_half_rU_all_branches
    (r rU rV s1 h t u0 v0 mU de cM D : Nat)
    (h2h : 2 * h <= s1)
    (hs1 : s1 <= rU)
    (hrU_V : rU <= rV)
    (hrV_r : rV <= r)
    (hv_2r : v0 <= 2 * r)
    (hmU : mU + rV = u0 + v0 + de)
    (hcM : cM <= D * r) :
    (4 * h <= s1 -> 4 * h <= rU) ∧
    (s1 <= 4 * h -> 4 * h <= rU + (4 * h - s1)) ∧
    (2 * h <= rU) ∧
    (3 * t + h <= 2 * s1 -> t + h <= rU) ∧
    (2 * s1 <= 3 * t + h -> 2 * (t + h) <= 2 * rU + (3 * t + h - 2 * s1)) ∧
    (cM * mU <= cM * (u0 + 2 * r - rU) + D * (r * de)) := by
  have h1 : 4 * h <= s1 -> 4 * h <= rU := fun h4 => Nat.le_trans h4 hs1
  have h2 : s1 <= 4 * h -> 4 * h <= rU + (4 * h - s1) := by
    intro h4
    cases exists_add_of_le_p h4 with
    | intro d hd =>
        have hsub : 4 * h - s1 = d := by rw [← hd, Nat.add_comm s1 d, add_sub_cancel_p]
        rw [hsub, ← hd]; exact add_le_add_right_p hs1 d
  have h3 : 2 * h <= rU := Nat.le_trans h2h hs1
  have h4 : 3 * t + h <= 2 * s1 -> t + h <= rU := by
    intro h3t
    have h3th : 3 * (t + h) <= 3 * s1 := by
      have hadd := add_le_add_p h3t h2h
      let e0 : Nat -> Nat | 0 => t | 1 => h | _ => s1
      have hL : 3 * (t + h) = (3 * t + h) + 2 * h :=
        pexpr_eq_of_norm e0 (3 * (pv 0 + pv 1)) ((3 * pv 0 + pv 1) + 2 * pv 1) rfl
      have hR : 2 * s1 + s1 = 3 * s1 := pexpr_eq_of_norm e0 (2 * pv 2 + pv 2) (3 * pv 2) rfl
      rw [hL, ← hR]; exact hadd
    exact Nat.le_trans (le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 2)) h3th) hs1
  have h5 : 2 * s1 <= 3 * t + h -> 2 * (t + h) <= 2 * rU + (3 * t + h - 2 * s1) := by
    intro h3t
    have h4h3t : 4 * h <= 3 * t + h := Nat.le_trans (by
      have hm := mul_le_mul_left_p 2 h2h; rw [← mul_assoc_p 2 2 h] at hm; exact hm) h3t
    have h3h3t : 3 * h <= 3 * t := le_of_add_le_add_right_p (c := h) (by
      let e0 : Nat -> Nat | _ => h
      have hEq : 3 * h + h = 4 * h := pexpr_eq_of_norm e0 (3 * pv 0 + pv 0) (4 * pv 0) rfl
      rw [hEq]; exact h4h3t)
    have hht : h <= t := le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 2)) h3h3t
    cases exists_add_of_le_p h3t with
    | intro d hd =>
        have hsub : 3 * t + h - 2 * s1 = d := by rw [← hd, Nat.add_comm (2 * s1) d, add_sub_cancel_p]
        rw [hsub]
        have hstep : 2 * s1 + 2 * (t + h) <= 2 * s1 + (2 * rU + d) := by
          have hadd := add_le_add_p (mul_le_mul_left_p 2 hs1) hht
          let e0 : Nat -> Nat | 0 => s1 | 1 => rU | 2 => t | 3 => h | _ => d
          have hL : 2 * s1 + 2 * (t + h) = (2 * s1 + h) + (2 * t + h) :=
            pexpr_eq_of_norm e0 (2 * pv 0 + 2 * (pv 2 + pv 3)) ((2 * pv 0 + pv 3) + (2 * pv 2 + pv 3)) rfl
          have hR : 2 * s1 + (2 * rU + d) = (2 * rU + t) + (2 * t + h) := by
            rw [Nat.add_comm (2 * rU) d, ← Nat.add_assoc, hd]
            exact pexpr_eq_of_norm e0 ((3 * pv 2 + pv 3) + 2 * pv 1) ((2 * pv 1 + pv 2) + (2 * pv 2 + pv 3)) rfl
          rw [hL, hR]; exact add_le_add_right_p hadd _
        exact le_of_add_le_add_left_p hstep
  have hmU_le : mU <= (u0 + 2 * r - rU) + de := by
    have hrU_2r : rU <= u0 + 2 * r :=
      Nat.le_trans (Nat.le_trans hrU_V hrV_r) (Nat.le_trans (le_add_left_p r r) (by rw [← Nat.two_mul]; exact le_add_left_p u0 (2 * r)))
    have hsub : (u0 + 2 * r - rU) + rU = u0 + 2 * r := by
      cases exists_add_of_le_p hrU_2r with | intro d hd => rw [← hd, Nat.add_comm rU d, add_sub_cancel_p, Nat.add_comm]
    have hadd : mU + rU <= ((u0 + 2 * r - rU) + de) + rU := by
      rw [Nat.add_assoc, Nat.add_comm de rU, ← Nat.add_assoc, hsub]
      exact Nat.le_trans (add_le_add_left_p mU hrU_V) (by rw [hmU]; exact add_le_add_right_p (add_le_add_left_p u0 hv_2r) de)
    exact le_of_add_le_add_right_p hadd
  have h6 : cM * mU <= cM * (u0 + 2 * r - rU) + D * (r * de) := by
    have hmul := mul_le_mul_left_p cM hmU_le
    rw [Nat.left_distrib] at hmul
    have hde := mul_le_mul_right_p hcM de
    rw [mul_assoc_p D r de] at hde
    exact Nat.le_trans hmul (add_le_add_left_p _ hde)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end OffDiagonalMatroidFiltration
