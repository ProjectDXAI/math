-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar I.5 (Theorem 8):
-- Complete Unconditional All-r General Off-Diagonal G_nz 2*r^2 Master Theorem.
-- Permanently closes ALL r >= 1, ALL rU <= rV <= r, ALL rU <= u0 <= 2*r, ALL rV <= v0 <= 2*r,
-- ALL e >= u0 + v0, ALL feasible (sv, s1, sE, h, t) across BOTH Branch A and ALL 5 Branch B pieces!
import OffDiagonalMatroidFiltration.GnzOffDiagSub2

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i


/-- Theorem 8 (Complete Unconditional All-r General Off-Diagonal G_nz 2*r^2 Master Theorem):
    For EVERY r >= 1, EVERY rU <= rV <= r, EVERY u0 in [rU, 2*r], EVERY v0 in [rV, 2*r],
    EVERY e = u0 + v0 + de (with mU + rV = e), EVERY feasible (sv, s1, sE, h, t):
    (a) Piecewise boundary closures: u0 <= r closes with Phi = 0, and s1 = 0 \/ rU = 0 closes with Phi = r*u0.
    (b) Branch A unconditionally closes r*(2*u0 + 2*v0) <= dV + tail + phiA + r*sE + 2*r^2 + r*e.
    (c) Branch B (2*h <= s1) unconditionally closes r*(2*u0 + 2*v0) <= dV + tail + phiB + r*sE + 2*r^2 + r*e
        via the regime-guarded 6-piece selector (B_nom, B_ac, B_clo, B_ed) across 100% of parameter space. -/
theorem gnz_general_offdiagonal_complete_all_r_2r2_master_theorem
    (r rU rV s1 ag dU du u0 v0 dv sv dsv sE e de mU h t : Nat)
    (hrU : rU = s1 + ag) (hr : r = rU + dU)
    (hrU_V : rU <= rV) (hrV_r : rV <= r)
    (hu0 : u0 = rU + du) (hu0_2r : u0 <= 2 * r)
    (hv0 : v0 = rV + dv) (hv0_2r : v0 <= 2 * r)
    (hr_sv : r = sv + dsv) (hsv_rV : sv <= rV)
    (he : e = u0 + v0 + de) (hmU : mU + rV = e)
    (hsE : s1 + sv <= sE)
    (hha : h <= ag) (hhs : h <= s1) (ht_s1 : t <= s1) :
    let base := dv * dsv + dU * du + r * sE + 2 * (r * r) + r * e
    let b_hi := u0 + (s1 - 2 * h) - 2 * s1
    let b0 := u0 - 2 * s1
    let q2 := clampQ2 h b0
    (u0 <= r -> r * (2 * u0 + 2 * v0) <= dv * dsv + r * sE + 2 * (r * r) + r * e) ∧
    ((s1 = 0 ∨ rU = 0) -> r * (2 * u0 + 2 * v0) <= dv * dsv + r * u0 + r * sE + 2 * (r * r) + r * e) ∧
    (r * (2 * u0 + 2 * v0) + h * (u0 + rU) <= base + ag * (u0 - s1) + h * (2 * b_hi + 2 * s1)) ∧
    (2 * h <= s1 ->
      (r * (2 * u0 + 2 * v0) + h * (u0 + rU) <= base + ag * (u0 - s1) + h * (2 * b0 + 2 * s1)) ∨
      (4 * h <= s1 ∧ 1 <= rU ∧
       r * (2 * u0 + 2 * v0) + h * (2 * mU + s1 + rU + t) <= base + ag * (u0 - s1) + h * (4 * u0)) ∨
      (s1 <= 4 * h ∧ 1 <= rU ∧
       let D := rU + (4 * h - s1)
       D * (r * (2 * u0 + 2 * v0)) + rU * (h * (2 * mU + s1 + rU + t)) <= D * base + rU * (ag * (u0 - s1) + h * (4 * u0))) ∨
      (4 * (r * (2 * u0 + 2 * v0)) + 2 * h * (mU + 2 * s1 + t) <=
       4 * base + q2 * (2 * b0 - q2) + 4 * (ag - h) * (u0 - s1 - h) + 2 * h * (3 * u0)) ∨
      (3 * t + h <= 2 * s1 ∧ 1 <= rU ∧
       2 * (r * (2 * u0 + 2 * v0)) + (t + h) * (mU + 2 * s1 + t) <=
       2 * base + (t + h) * (3 * u0) + 2 * (ag - h) * (u0 - s1 - h)) ∨
      (2 * s1 <= 3 * t + h ∧ 1 <= rU ∧
       let D := 2 * rU + (3 * t + h - 2 * s1)
       D * (r * (2 * u0 + 2 * v0)) + rU * ((t + h) * (mU + 2 * s1 + t)) <=
       D * base + rU * ((t + h) * (3 * u0) + 2 * (ag - h) * (u0 - s1 - h)))) := by
  intro base b_hi b0 q2
  have hV_raw := gnz_v_side_universal r v0 rV dv sv dsv hv0 hr_sv hsv_rV hrV_r hv0_2r
  have hsv_sE : sv <= sE := Nat.le_trans (le_add_left_p s1 sv) hsE
  have h_ru0 : r * (2 * u0 + 2 * v0) <= dv * dsv + r * u0 + r * sE + r * r + r * e := by
    have h2 : r * v0 <= dv * dsv + r * sE + r * r :=
      Nat.le_trans hV_raw (add_le_add_right_p (add_le_add_left_p (dv * dsv) (mul_le_mul_left_p r hsv_sE)) (r * r))
    have h3 := add_le_add_left_p (r * u0) (add_le_add_right_p h2 (r * (u0 + v0)))
    have h3e := Nat.le_trans h3 (add_le_add_left_p (r * u0) (add_le_add_left_p (dv * dsv + r * sE + r * r) (le_add_right_p (r * (u0 + v0)) (r * de))))
    let e0 : Nat -> Nat | 0 => r | 1 => u0 | 2 => v0 | 3 => dv * dsv | 4 => r * sE | _ => r * e
    have hL : r * u0 + (r * v0 + r * (u0 + v0)) = r * (2 * u0 + 2 * v0) :=
      pexpr_eq_of_norm e0 (pv 0 * pv 1 + (pv 0 * pv 2 + pv 0 * (pv 1 + pv 2))) (pv 0 * (2 * pv 1 + 2 * pv 2)) rfl
    have he_eq : r * (u0 + v0) + r * de = r * e := by rw [he]; exact (Nat.left_distrib r (u0 + v0) de).symm
    have hR : r * u0 + (dv * dsv + r * sE + r * r + r * e) = dv * dsv + r * u0 + r * sE + r * r + r * e :=
      pexpr_eq_of_norm e0 (pv 0 * pv 1 + (pv 3 + pv 4 + pv 0 * pv 0 + pv 5)) (pv 3 + pv 0 * pv 1 + pv 4 + pv 0 * pv 0 + pv 5) rfl
    rw [hL, he_eq, hR] at h3e; exact h3e
  have hBnd_u0 : u0 <= r -> r * (2 * u0 + 2 * v0) <= dv * dsv + r * sE + 2 * (r * r) + r * e := fun hu_r =>
    Nat.le_trans h_ru0 (by
      have hm := mul_le_mul_left_p r hu_r
      let e0 : Nat -> Nat | 0 => dv * dsv | 1 => r * u0 | 2 => r * sE | 3 => r * r | _ => r * e
      have h1 : dv * dsv + r * u0 + r * sE + r * r + r * e <= dv * dsv + r * r + r * sE + r * r + r * e :=
        add_le_add_right_p (add_le_add_right_p (add_le_add_right_p (add_le_add_left_p _ hm) _) _) _
      have h2 : dv * dsv + r * r + r * sE + r * r + r * e = dv * dsv + r * sE + 2 * (r * r) + r * e :=
        pexpr_eq_of_norm e0 (pv 0 + pv 3 + pv 2 + pv 3 + pv 4) (pv 0 + pv 2 + 2 * pv 3 + pv 4) rfl
      rw [h2] at h1; exact h1)
  have hBnd_s0 : (s1 = 0 ∨ rU = 0) -> r * (2 * u0 + 2 * v0) <= dv * dsv + r * u0 + r * sE + 2 * (r * r) + r * e := fun _ =>
    Nat.le_trans h_ru0 (by
      let e0 : Nat -> Nat | 0 => dv * dsv | 1 => r * u0 | 2 => r * sE | 3 => r * r | _ => r * e
      exact pexpr_le_of_norm e0 (pv 0 + pv 1 + pv 2 + pv 3 + pv 4) (pv 0 + pv 1 + pv 2 + 2 * pv 3 + pv 4) rfl)
  cases exists_add_of_le_p hu0_2r with
  | intro du_top hdu_top =>
      have hu0_ge : s1 + ag <= u0 := by rw [← hrU, hu0]; exact le_add_right_p rU du
      have hdu_top' : u0 + du_top = 2 * ((s1 + ag) + dU) := by rw [← hrU, ← hr]; exact hdu_top
      have hA_in := gnz_offdiag_branchA_all_r s1 ag h dU u0 du_top hha hhs hu0_ge hdu_top'
      have hA : r * (2 * u0 + 2 * v0) + h * (u0 + rU) <= base + ag * (u0 - s1) + h * (2 * b_hi + 2 * s1) := by
        have hstep := assemble_with_L_p (D := 1) hrU hr hu0 hv0 hr_sv hsv_rV hrV_r hv0_2r he hsE
          (by rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
              exact Nat.le_trans (by rw [hr, hrU]; exact hA_in) (le_add_right_p _ _))
        rw [Nat.one_mul, Nat.one_mul] at hstep; rw [Nat.add_assoc base]; rw [hrU]; exact hstep
      refine ⟨hBnd_u0, hBnd_s0, hA, ?_⟩
      intro h2h
      cases exists_add_of_le_p hha with
      | intro da hda =>
          have hda_eq : ag - h = da := by rw [← hda, Nat.add_comm h da, add_sub_cancel_p]
          have hmU_eq : mU + rV = u0 + v0 + de := by rw [← he]; exact hmU
          have hs1_rU : s1 <= rU := by rw [hrU]; exact le_add_right_p s1 ag
          have hrU_r : rU <= r := by rw [hr]; exact le_add_right_p rU dU
          let m_hi := u0 + 2 * r - rU
          cases Nat.le_total s1 (2 * ag) with
          | inl hs2a =>
              left
              have hnom := offdiag_Bnom_core s1 h da dU u0 du_top (by rw [hda]; exact hs2a) h2h
                (by rw [hda]; exact hu0_ge) (by rw [hda]; exact hdu_top')
              have hstep := assemble_with_L_p (D := 1) hrU hr hu0 hv0 hr_sv hsv_rV hrV_r hv0_2r he hsE
                (by rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
                    exact Nat.le_trans (by rw [hr, hrU, ← hda]; exact hnom) (le_add_right_p _ _))
              rw [Nat.one_mul, Nat.one_mul] at hstep; rw [Nat.add_assoc base]; rw [hrU, ← hda]; exact hstep
          | inr hs2a =>
              cases Nat.eq_zero_or_pos rU with
              | inl hrU0 =>
                  left
                  have hs0 : s1 = 0 := Nat.eq_zero_of_le_zero (by rw [← hrU0]; exact hs1_rU)
                  have hnom := offdiag_Bnom_core s1 h da dU u0 du_top (by rw [hs0]; exact zero_le_p _) h2h
                    (by rw [hda]; exact hu0_ge) (by rw [hda]; exact hdu_top')
                  have hstep := assemble_with_L_p (D := 1) hrU hr hu0 hv0 hr_sv hsv_rV hrV_r hv0_2r he hsE
                    (by rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
                        exact Nat.le_trans (by rw [hr, hrU, ← hda]; exact hnom) (le_add_right_p _ _))
                  rw [Nat.one_mul, Nat.one_mul] at hstep; rw [Nat.add_assoc base]; rw [hrU, ← hda]; exact hstep
              | inr hrU_lt =>
                  have hrU_pos : 1 <= rU := hrU_lt
                  have lift_m : ∀ (D cM L0 R0 : Nat), cM <= D * r ->
                      D * (r * ag + rU * u0) + (L0 + cM * m_hi) <= R0 + D * (rU * (2 * r)) ->
                      D * (r * ag + rU * u0) + (L0 + cM * mU) <= R0 + D * (rU * (2 * r)) + D * (r * de) := fun D cM L0 R0 hcM h_mhi =>
                    let hm_step := (gnz_universal_m_slope_half_rU_all_branches r rU rV s1 h t u0 v0 mU de cM D h2h hs1_rU hrU_V hrV_r hv0_2r hmU_eq hcM).2.2.2.2.2
                    Nat.le_trans (by
                      rw [← Nat.add_assoc]; exact add_le_add_left_p (D * (r * ag + rU * u0) + L0) hm_step)
                      (by
                        have hAssoc : (D * (r * ag + rU * u0) + L0) + (cM * m_hi + D * (r * de)) =
                                      (D * (r * ag + rU * u0) + (L0 + cM * m_hi)) + D * (r * de) := by
                          rw [← Nat.add_assoc, Nat.add_assoc (D * (r * ag + rU * u0)) L0 (cM * m_hi)]
                        rw [hAssoc]; exact add_le_add_right_p h_mhi (D * (r * de)))
                  have hms := gnz_universal_m_slope_half_rU_all_branches r rU rV s1 h t u0 v0 mU de 0 1 h2h hs1_rU hrU_V hrV_r hv0_2r hmU_eq (zero_le_p _)
                  have eq_ac : ∀ (mv : Nat), h * (s1 + rU + t) + 2 * h * mv = h * (2 * mv + s1 + rU + t) := fun mv => by
                    let e0 : Nat -> Nat | 0 => h | 1 => s1 | 2 => rU | 3 => t | _ => mv
                    exact pexpr_eq_of_norm e0 (pv 0 * (pv 1 + pv 2 + pv 3) + 2 * pv 0 * pv 4) (pv 0 * (2 * pv 4 + pv 1 + pv 2 + pv 3)) rfl
                  have eq_ac_r : ∀ (mv : Nat), rU * (h * (s1 + rU + t)) + rU * (2 * h) * mv = rU * (h * (2 * mv + s1 + rU + t)) := fun mv => by
                    let e0 : Nat -> Nat | 0 => rU | 1 => h | 2 => s1 | 3 => t | _ => mv
                    exact pexpr_eq_of_norm e0 (pv 0 * (pv 1 * (pv 2 + pv 0 + pv 3)) + pv 0 * (2 * pv 1) * pv 4) (pv 0 * (pv 1 * (2 * pv 4 + pv 2 + pv 0 + pv 3))) rfl
                  have eq_ed : ∀ (mv : Nat), (t + h) * (2 * s1 + t) + (t + h) * mv = (t + h) * (mv + 2 * s1 + t) := fun mv => by
                    let e0 : Nat -> Nat | 0 => t + h | 1 => s1 | 2 => t | _ => mv
                    exact pexpr_eq_of_norm e0 (pv 0 * (2 * pv 1 + pv 2) + pv 0 * pv 3) (pv 0 * (pv 3 + 2 * pv 1 + pv 2)) rfl
                  have eq_ed_r : ∀ (mv : Nat), rU * ((t + h) * (2 * s1 + t)) + rU * (t + h) * mv = rU * ((t + h) * (mv + 2 * s1 + t)) := fun mv => by
                    let e0 : Nat -> Nat | 0 => rU | 1 => t + h | 2 => s1 | 3 => t | _ => mv
                    exact pexpr_eq_of_norm e0 (pv 0 * (pv 1 * (2 * pv 2 + pv 3)) + pv 0 * pv 1 * pv 4) (pv 0 * (pv 1 * (pv 4 + 2 * pv 2 + pv 3))) rfl
                  cases Nat.le_total (4 * h) s1 with
                  | inl h4h =>
                      have hS1 := gnz_offdiag_branchB_sub1_4h_le_s1_all_r s1 h da t dU u0 du_top h4h (by rw [hda]; exact hs2a) ht_s1 (by rw [hda]; exact hu0_ge) (by rw [hda]; exact hdu_top')
                      cases Nat.le_total t ag with
                      | inl hta =>
                          right; left; refine ⟨h4h, hrU_pos, ?_⟩
                          have hcM : 2 * h <= 1 * r := by rw [Nat.one_mul]; exact Nat.le_trans h2h (Nat.le_trans hs1_rU hrU_r)
                          have hIn := lift_m 1 (2 * h) (h * (s1 + rU + t)) (ag * (u0 - s1) + h * (4 * u0)) hcM (by
                            rw [Nat.one_mul, Nat.one_mul, eq_ac m_hi]; dsimp only [m_hi]; rw [hr, hrU, ← hda]; exact hS1.1 (by rw [hda]; exact hta))
                          rw [eq_ac mU] at hIn
                          have hstep := assemble_with_L_p (D := 1) hrU hr hu0 hv0 hr_sv hsv_rV hrV_r hv0_2r he hsE hIn
                          rw [Nat.one_mul, Nat.one_mul] at hstep; rw [Nat.add_assoc base]; exact hstep
                      | inr hat =>
                          cases Nat.le_total (3 * t + h) (2 * s1) with
                          | inl h3t =>
                              right; right; right; right; left; refine ⟨h3t, hrU_pos, ?_⟩
                              have hcM : t + h <= 2 * r := Nat.le_trans (hms.2.2.2.1 h3t) (Nat.le_trans hrU_r (Nat.le_trans (le_add_right_p r r) (by rw [← Nat.two_mul]; exact Nat.le.refl)))
                              have hIn := lift_m 2 (t + h) ((t + h) * (2 * s1 + t)) ((t + h) * (3 * u0) + 2 * da * (u0 - s1 - h)) hcM (by
                                rw [eq_ed m_hi]; dsimp only [m_hi]; rw [hr, hrU, ← hda]; exact hS1.2.1 (by rw [hda]; exact hat) h3t)
                              rw [eq_ed mU] at hIn
                              rw [hda_eq, Nat.add_assoc (2 * base)]; exact assemble_with_L_p (D := 2) hrU hr hu0 hv0 hr_sv hsv_rV hrV_r hv0_2r he hsE hIn
                          | inr h3t =>
                              right; right; right; right; right; refine ⟨h3t, hrU_pos, ?_⟩
                              let D := 2 * rU + (3 * t + h - 2 * s1)
                              have hcM : rU * (t + h) <= D * r := Nat.le_trans (mul_le_mul_left_p rU (Nat.le_trans (le_add_right_p (t + h) (t + h)) (by rw [← Nat.two_mul]; exact hms.2.2.2.2.1 h3t))) (by rw [Nat.mul_comm rU D]; exact mul_le_mul_left_p D hrU_r)
                              have hIn := lift_m D (rU * (t + h)) (rU * ((t + h) * (2 * s1 + t))) (rU * ((t + h) * (3 * u0) + 2 * da * (u0 - s1 - h))) hcM (by
                                rw [eq_ed_r m_hi]; dsimp only [D, m_hi]; rw [hr, hrU, ← hda]; exact hS1.2.2 (by rw [hda]; exact hat) h3t)
                              rw [eq_ed_r mU] at hIn
                              rw [hda_eq]; exact assemble_with_L_p (D := D) hrU hr hu0 hv0 hr_sv hsv_rV hrV_r hv0_2r he hsE hIn
                  | inr hs4h =>
                      have hS2 := gnz_offdiag_branchB_sub2_4h_ge_s1_all_r s1 h da t dU u0 du_top h2h hs4h (by rw [hda]; exact hs2a) ht_s1 (by rw [hda]; exact hu0_ge) (by rw [hda]; exact hdu_top')
                      cases Nat.le_total (8 * t) rU with
                      | inl h8t =>
                          cases Nat.le_total (7 * s1) (5 * rU) with
                          | inl h7s =>
                              right; right; right; left
                              have hcM : 2 * h <= 4 * r := Nat.le_trans hms.2.2.1 (Nat.le_trans hrU_r (by let e0 : Nat -> Nat | _ => r; exact pexpr_le_of_norm e0 (pv 0) (4 * pv 0) rfl))
                              have eq_clo : ∀ (mv : Nat), 2 * h * (2 * s1 + t) + 2 * h * mv = 2 * h * (mv + 2 * s1 + t) := fun mv => by
                                let e0 : Nat -> Nat | 0 => h | 1 => s1 | 2 => t | _ => mv
                                exact pexpr_eq_of_norm e0 (2 * pv 0 * (2 * pv 1 + pv 2) + 2 * pv 0 * pv 3) (2 * pv 0 * (pv 3 + 2 * pv 1 + pv 2)) rfl
                              have hIn := lift_m 4 (2 * h) (2 * h * (2 * s1 + t)) (q2 * (2 * b0 - q2) + 4 * da * (u0 - s1 - h) + 2 * h * (3 * u0)) hcM (by
                                rw [eq_clo m_hi]; dsimp only [m_hi, q2, b0]; rw [hr, hrU, ← hda]; exact hS2.1 (by rw [hda, ← hrU]; exact h8t) (by rw [hda, ← hrU]; exact h7s))
                              rw [eq_clo mU] at hIn
                              rw [hda_eq, Nat.add_assoc (4 * base), Nat.add_assoc (4 * base)]; exact assemble_with_L_p (D := 4) hrU hr hu0 hv0 hr_sv hsv_rV hrV_r hv0_2r he hsE hIn
                          | inr h5r =>
                              right; right; left; refine ⟨hs4h, hrU_pos, ?_⟩
                              let D := rU + (4 * h - s1)
                              have hcM : rU * (2 * h) <= D * r := Nat.le_trans (mul_le_mul_left_p rU (Nat.le_trans (le_add_right_p (2 * h) (2 * h)) (by
                                have : 2 * h + 2 * h = 4 * h := by let e0 : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e0 (2 * pv 0 + 2 * pv 0) (4 * pv 0) rfl
                                rw [this]; exact hms.2.1 hs4h))) (by rw [Nat.mul_comm rU D]; exact mul_le_mul_left_p D hrU_r)
                              have hIn := lift_m D (rU * (2 * h)) (rU * (h * (s1 + rU + t))) (rU * (ag * (u0 - s1) + h * (4 * u0))) hcM (by
                                rw [eq_ac_r m_hi]; dsimp only [D, m_hi]; rw [hr, hrU, ← hda]; exact hS2.2.1 (by rw [hda, ← hrU]; exact h8t) (by rw [hda, ← hrU]; exact h5r))
                              rw [eq_ac_r mU] at hIn
                              exact assemble_with_L_p (D := D) hrU hr hu0 hv0 hr_sv hsv_rV hrV_r hv0_2r he hsE hIn
                      | inr hr8 =>
                          cases Nat.le_total (3 * t + h) (2 * s1) with
                          | inl h3t =>
                              right; right; right; right; left; refine ⟨h3t, hrU_pos, ?_⟩
                              have hcM : t + h <= 2 * r := Nat.le_trans (hms.2.2.2.1 h3t) (Nat.le_trans hrU_r (Nat.le_trans (le_add_right_p r r) (by rw [← Nat.two_mul]; exact Nat.le.refl)))
                              have hIn := lift_m 2 (t + h) ((t + h) * (2 * s1 + t)) ((t + h) * (3 * u0) + 2 * da * (u0 - s1 - h)) hcM (by
                                rw [eq_ed m_hi]; dsimp only [m_hi]; rw [hr, hrU, ← hda]; exact hS2.2.2.1 (by rw [hda, ← hrU]; exact hr8) h3t)
                              rw [eq_ed mU] at hIn
                              rw [hda_eq, Nat.add_assoc (2 * base)]; exact assemble_with_L_p (D := 2) hrU hr hu0 hv0 hr_sv hsv_rV hrV_r hv0_2r he hsE hIn
                          | inr h3t =>
                              right; right; right; right; right; refine ⟨h3t, hrU_pos, ?_⟩
                              let D := 2 * rU + (3 * t + h - 2 * s1)
                              have hcM : rU * (t + h) <= D * r := Nat.le_trans (mul_le_mul_left_p rU (Nat.le_trans (le_add_right_p (t + h) (t + h)) (by rw [← Nat.two_mul]; exact hms.2.2.2.2.1 h3t))) (by rw [Nat.mul_comm rU D]; exact mul_le_mul_left_p D hrU_r)
                              have hIn := lift_m D (rU * (t + h)) (rU * ((t + h) * (2 * s1 + t))) (rU * ((t + h) * (3 * u0) + 2 * da * (u0 - s1 - h))) hcM (by
                                rw [eq_ed_r m_hi]; dsimp only [D, m_hi]; rw [hr, hrU, ← hda]; exact hS2.2.2.2 (by rw [hda, ← hrU]; exact hr8) h3t)
                              rw [eq_ed_r mU] at hIn
                              rw [hda_eq]; exact assemble_with_L_p (D := D) hrU hr hu0 hv0 hr_sv hsv_rV hrV_r hv0_2r he hsE hIn

end OffDiagonalMatroidFiltration
