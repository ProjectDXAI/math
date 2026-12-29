-- End-to-End Real-Matroid Bridge (Section 4) Pillar III.1b (Theorem 12):
-- Complete End-to-End Real-Matroid `G_eq` -> `2*r^2 + dU^2 <= B_0 + Phi_true` Master Theorem.
-- Directly invokes `TrevIuEffectiveQuarterTower.all_w2_geq_complete_master_theorem` (for `Rall >= s`)
-- AND closes `Rall < s` unconditionally via `rall_lt_s_shell_absorption_reduction` + 3-regime discrete `P3`.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2GeqMaster
import TrevIuEffectiveQuarterTower.RealMatroidTypes

namespace TrevIuEffectiveQuarterTower


open TrevIuEffectiveQuarterTower.Internal

/-- Theorem 12 (Complete End-to-End Real-Matroid `G_eq` -> `2*r^2 + dU^2` Theorem):
    (a) For every `Rall >= s` real-matroid instance `I`, directly composes Section 3's Master Theorem
        with Pillars I & II to prove `2*r^2 + dU^2 <= B_0 + (Phi_F + phi1_rev + phi2_rev)` OR
        `2*r^2 + dU^2 <= B_0 + (Phi_F + Phi_filt_upper)`.
    (b) For every `Rall < s` real-matroid instance `J`, proves `2*r^2 + dU^2 <= B_0 + (Phi_s + Phi_filt_upper)`. -/
theorem geq_real_matroid_end_to_end_2r2_theorem :
    (∀ I : RealMatroidGeqGeS,
      2 * I.r * I.r + I.dU * I.dU <= I.B0 + (I.Phi_F + (I.phi1_rev + I.phi2_rev)) ∨
      2 * I.r * I.r + I.dU * I.dU <= I.B0 + (I.Phi_F + I.Phi_filt_upper)) ∧
    (∀ J : RealMatroidGeqLtS,
      2 * J.r * J.r + J.dU * J.dU <= J.B0 + (J.Phi_s + J.Phi_filt_upper)) := by
  constructor
  · intro I
    have hdrv := real_matroid_trev_iu_structural_derivation
      I.r I.s I.dU I.hF I.hZ I.wG I.W I.x I.R0 I.lenA I.lenB I.Np I.u0 I.z I.dtot I.dstar I.dB I.dB_le I.d_gt I.h1 I.h2 I.gam_le I.YZ I.AY I.B_le
      I.z_le I.z_gt I.c_ef I.dL I.Delta3 I.B0 I.phi1_rev I.phi2_rev I.def_t
      I.hW I.hr I.hNp I.hBA I.hhFB I.hu0_le I.hdisj I.hB_split I.hh1 I.hhZ I.hdB I.hdt I.hzle I.hzgt I.hz_parts
      I.hdL_le I.h3z I.hB0 I.hphi1_rev I.hphi2_rev I.hdef_t I.hD3_def I.htrev_lin
    have ha_eq : (2 * I.r - (I.z + I.Np + I.R0)) + I.z + I.Np + I.R0 = 2 * I.r := by
      have hle : I.z + I.Np + I.R0 <= 2 * I.r := Nat.le_trans I.hdisj I.hu0_le
      have hc := sub_add_cancel_p hle
      rw [← Nat.add_assoc, ← Nat.add_assoc] at hc; exact hc
    have h3hZ : 3 * I.hZ <= I.Delta3 := by
      cases hhZ : I.hZ with
      | zero => rw [Nat.mul_zero]; exact zero_le_p _
      | succ k => rw [← hhZ]; exact hdrv.2.2.1.2 (by rw [hhZ]; exact succ_le_succ_p (zero_le_p k))
    have hYZ_hZ : I.YZ <= I.hZ := by
      rw [I.hhZ, I.hh1]; let e : Nat -> Nat | 0 => I.YZ | 1 => I.gam_le | _ => I.h2
      exact pexpr_le_of_norm e (PExpr.v 0) ((PExpr.v 0 + PExpr.v 1) + PExpr.v 2) rfl
    have hdB_le : I.dB <= I.dtot := by rw [I.hdt]; exact le_add_left_p I.dstar I.dB
    have hmaster := all_w2_geq_complete_master_theorem
      I.r I.s I.hF I.hZ I.W I.wG I.x I.u I.w2 I.R0 I.t I.dtot I.z I.z2 I.dz I.c_ef I.ef I.Np I.def_ef
      (2 * I.r - (I.z + I.Np + I.R0)) I.Delta3 I.YZ I.AY I.dB I.H I.def_t
      I.hr I.hs I.hxu hdrv.2.2.1.1 I.hdz I.hef I.hD3_def h3hZ hdrv.1 I.hdef_ef ha_eq hdB_le hYZ_hZ I.hHs I.hHhZ I.ht_s hdrv.2.2.2.2.2 hdrv.2.2.2.1
    have hp12 := all_six_p1_p2_imply_true_abel_2r2 hdrv.2.2.2.2.1 I.hPhi_P1A I.hPhi_P1B I.ht_s I.hYZ_s I.hcs_len I.hcs_nd I.hcs_AY I.hPhi_P2 I.htop_b I.htop_ced I.htop_cedm
    have hfilt_raw := list_nested_filtration_exact_identity I.s I.dU I.hF I.wG I.shs
    dsimp only at hfilt_raw
    rw [I.hsh_H] at hfilt_raw
    have hr_ord : I.r = I.s + I.dU + I.hF + I.hZ + I.wG := by
      rw [I.hr, I.hW]; let e : Nat -> Nat | 0 => I.s | 1 => I.dU | 2 => I.hF | 3 => I.hZ | _ => I.wG
      exact pexpr_eq_of_norm e (PExpr.v 0 + PExpr.v 2 + PExpr.v 3 + (PExpr.v 1 + PExpr.v 4)) (PExpr.v 0 + PExpr.v 1 + PExpr.v 2 + PExpr.v 3 + PExpr.v 4) rfl
    rw [← hr_ord, ← I.hB0, ← I.hfilt_upper] at hfilt_raw
    have hfilt_id : I.B0 + I.Phi_filt_upper + I.r * I.hF + triDeficit I.shs =
                    2 * I.r * I.r + I.dU * I.dU + I.W * (I.hZ + I.wG) + 0 := by
      apply add_right_cancel_p (c := filtNegSum (I.s + I.hF) I.shs + I.wG * (I.s + I.hF + I.hZ))
      rw [Nat.add_zero, I.hW]
      let t4 := filtNegSum (I.s + I.hF) I.shs; let t5 := I.wG * (I.s + I.hF + I.hZ)
      let e : Nat -> Nat | 0 => I.B0 | 1 => I.Phi_filt_upper | 2 => I.r * I.hF | 3 => triDeficit I.shs | 4 => t4 | 5 => t5 | 6 => 2 * I.r * I.r | 7 => I.dU | 8 => I.hZ | _ => I.wG
      have hL : (I.B0 + I.Phi_filt_upper + I.r * I.hF + triDeficit I.shs) + (t4 + t5) =
                I.B0 + (I.Phi_filt_upper + t4 + t5) + triDeficit I.shs + I.r * I.hF :=
        pexpr_eq_of_norm e ((PExpr.v 0 + PExpr.v 1 + PExpr.v 2 + PExpr.v 3) + (PExpr.v 4 + PExpr.v 5)) (PExpr.v 0 + (PExpr.v 1 + PExpr.v 4 + PExpr.v 5) + PExpr.v 3 + PExpr.v 2) rfl
      have hR : (2 * I.r * I.r + I.dU * I.dU + (I.dU + I.wG) * (I.hZ + I.wG)) + (t4 + t5) =
                (2 * I.r * I.r + I.dU * (I.dU + I.hZ + I.wG) + I.wG * (I.hZ + I.wG)) + t4 + t5 :=
        pexpr_eq_of_norm e ((PExpr.v 6 + PExpr.v 7 * PExpr.v 7 + (PExpr.v 7 + PExpr.v 9) * (PExpr.v 8 + PExpr.v 9)) + (PExpr.v 4 + PExpr.v 5))
          ((PExpr.v 6 + PExpr.v 7 * (PExpr.v 7 + PExpr.v 8 + PExpr.v 9) + PExpr.v 9 * (PExpr.v 8 + PExpr.v 9)) + PExpr.v 4 + PExpr.v 5) rfl
      change (I.B0 + I.Phi_filt_upper + I.r * I.hF + triDeficit I.shs) + (t4 + t5) = (2 * I.r * I.r + I.dU * I.dU + (I.dU + I.wG) * (I.hZ + I.wG)) + (t4 + t5)
      rw [hL, hR]; exact hfilt_raw
    have hbud := list_triDeficit_and_shell_budget_hF_cancel I.H I.r I.hF I.hZ I.W I.x I.u I.dtot I.mAB I.M0 I.shs
      I.hsh_le I.hsh_H I.hsh_D I.hxu I.hM0 I.hsh_bud
    have hsp := list_shell_spreading_quadratic_and_mfree_floor I.hs_list I.hs_rest I.H I.m I.wstar (weightedHFrom 1 I.shs)
      I.hhs_le I.hhs_rest_le I.hhs_rest_sum I.hmw I.hhs_w I.hSh_ge
    rw [I.hhs_sum] at hsp
    have hsh := discrete_shell_clamped_sum_all_3_regimes (triDeficit I.shs) I.H I.x I.u I.m I.M0 I.hZ
      (weightedHFrom 1 I.shs) (weightedDFrom 1 I.shs) hbud.1 hbud.2 hsp.1 hsp.2.2
    have hp3 := p3_b_and_p3_cedm_imply_true_abel_2r2 I.hW hfilt_id I.hPhi_P3 I.hHs hsh I.htop_b I.htop_cedm
    unfold AllW2GeqClosed at hmaster
    cases hmaster with
    | inl h => exact Or.inl (hp12.1 h)
    | inr h => cases h with
      | inl h => exact Or.inl (hp12.2.1 h)
      | inr h => cases h with
        | inl h => exact Or.inl (hp12.2.2.1 h)
        | inr h => cases h with
          | inl h => exact Or.inl (hp12.2.2.2.1 h)
          | inr h => cases h with
            | inl h => exact Or.inl (hp12.2.2.2.2.1 h)
            | inr h => cases h with
              | inl h => exact Or.inl (hp12.2.2.2.2.2 h)
              | inr h => cases h with
                | inl h => exact Or.inr (hp3.2 h)
                | inr h => exact Or.inr (hp3.1 h)
  · intro J
    have habs := rall_lt_s_shell_absorption_reduction J.r J.s J.Rall J.s_gap J.hZ_raw J.hZ_p J.W J.x J.u J.z J.dtot_raw J.dtot_p J.mAB J.M0
      (weightedDFrom 1 J.shs_above) (weightedHFrom 1 J.shs_above) J.hs_gap J.hhZ_split J.hr J.hz J.hdt_p J.hxu J.hM0 J.hsh_bud
    have hfilt_raw := list_nested_filtration_exact_identity J.s J.dU 0 J.wG J.shs_above
    dsimp only at hfilt_raw
    rw [J.hsh_H, Nat.add_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero J.s] at hfilt_raw
    have hr_ord : J.r = J.s + J.dU + J.hZ_p + J.wG := by
      rw [habs.1, J.hW]; let e : Nat -> Nat | 0 => J.s | 1 => J.dU | 2 => J.hZ_p | _ => J.wG
      exact pexpr_eq_of_norm e (PExpr.v 0 + 0 + PExpr.v 2 + (PExpr.v 1 + PExpr.v 3)) (PExpr.v 0 + PExpr.v 1 + PExpr.v 2 + PExpr.v 3) rfl
    rw [← hr_ord, ← J.hB0, ← J.hfilt_upper] at hfilt_raw
    have hfilt_id : J.B0 + J.Phi_filt_upper + J.r * 0 + triDeficit J.shs_above =
                    2 * J.r * J.r + J.dU * J.dU + J.W * (J.hZ_p + J.wG) + 0 := by
      apply add_right_cancel_p (c := filtNegSum J.s J.shs_above + J.wG * (J.s + J.hZ_p))
      rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, J.hW]
      let t3 := filtNegSum J.s J.shs_above; let t4 := J.wG * (J.s + J.hZ_p)
      let e : Nat -> Nat | 0 => J.B0 | 1 => J.Phi_filt_upper | 2 => triDeficit J.shs_above | 3 => t3 | 4 => t4 | 5 => 2 * J.r * J.r | 6 => J.dU | 7 => J.hZ_p | _ => J.wG
      have hL : (J.B0 + J.Phi_filt_upper + triDeficit J.shs_above) + (t3 + t4) =
                J.B0 + (J.Phi_filt_upper + t3 + t4) + triDeficit J.shs_above :=
        pexpr_eq_of_norm e ((PExpr.v 0 + PExpr.v 1 + PExpr.v 2) + (PExpr.v 3 + PExpr.v 4)) (PExpr.v 0 + (PExpr.v 1 + PExpr.v 3 + PExpr.v 4) + PExpr.v 2) rfl
      have hR : (2 * J.r * J.r + J.dU * J.dU + (J.dU + J.wG) * (J.hZ_p + J.wG)) + (t3 + t4) =
                (2 * J.r * J.r + J.dU * (J.dU + J.hZ_p + J.wG) + J.wG * (J.hZ_p + J.wG)) + t3 + t4 :=
        pexpr_eq_of_norm e ((PExpr.v 5 + PExpr.v 6 * PExpr.v 6 + (PExpr.v 6 + PExpr.v 8) * (PExpr.v 7 + PExpr.v 8)) + (PExpr.v 3 + PExpr.v 4))
          ((PExpr.v 5 + PExpr.v 6 * (PExpr.v 6 + PExpr.v 7 + PExpr.v 8) + PExpr.v 8 * (PExpr.v 7 + PExpr.v 8)) + PExpr.v 3 + PExpr.v 4) rfl
      change (J.B0 + J.Phi_filt_upper + triDeficit J.shs_above) + (t3 + t4) = (2 * J.r * J.r + J.dU * J.dU + (J.dU + J.wG) * (J.hZ_p + J.wG)) + (t3 + t4)
      rw [hL, hR]; exact hfilt_raw
    have htri : triDeficit J.shs_above <= J.H_p * weightedDFrom 1 J.shs_above := by
      have h0 := Internal.triDeficit_le_H_mul_weightedD_aux 0 J.H_p J.shs_above J.hsh_le
      rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero] at h0; exact h0
    have hsp := list_shell_spreading_quadratic_and_mfree_floor J.hs_list J.hs_rest J.H_p J.m J.wstar (weightedHFrom 1 J.shs_above)
      J.hhs_le J.hhs_rest_le J.hhs_rest_sum J.hmw J.hhs_w J.hSh_ge
    rw [J.hhs_sum] at hsp
    have hsh := discrete_shell_clamped_sum_all_3_regimes (triDeficit J.shs_above) J.H_p J.x J.u J.m J.M0 J.hZ_p
      (weightedHFrom 1 J.shs_above) (weightedDFrom 1 J.shs_above) htri habs.2.2 hsp.1 hsp.2.2
    have hp3 := (p3_b_and_p3_cedm_imply_true_abel_2r2 (hF := 0) (w2 := 0) (t := 0) (dtot := J.dtot_p) (phi_top := 0)
      J.hW hfilt_id (by rw [Nat.add_zero]; exact J.hPhi_P3) J.hHs hsh
      (by rw [Nat.zero_mul]; exact zero_le_p _) (by rw [Nat.zero_mul]; exact zero_le_p _)).1
    exact hp3 (pieceD_p3b_guard J.s 0 J.hZ_p J.W J.wG J.x J.u 0 J.dtot_p J.H_p J.hHs (by rw [Nat.mul_zero, Nat.zero_mul]; exact zero_le_p _))

end TrevIuEffectiveQuarterTower
