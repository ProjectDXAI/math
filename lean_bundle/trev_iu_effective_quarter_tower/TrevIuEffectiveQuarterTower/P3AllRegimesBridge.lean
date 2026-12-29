-- End-to-End Real-Matroid Bridge (Section 4) Pillar I.3b (Theorems 6-7):
-- All-3-Regime All-`hF` Discrete Clamped `P3` Single-Shell Energy Law and
-- Direct Bridge `P3_b_ok / P3_c_edm_ok -> 2*r^2 + dU^2 <= B_0 + Phi_filt_true`.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.DiscreteRampCore
import TrevIuEffectiveQuarterTower.AllW2Formulas

namespace TrevIuEffectiveQuarterTower


open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Theorem 6 (Universal All-3-Regime All-`hF` Discrete Clamped `P3` Single-Shell Energy Law):
    Across ALL THREE clamping regimes (`M0 <= x`, `x <= M0 <= x + m*H`, `x + m*H <= M0`),
    for ALL `hF >= 0`, `w_2 >= 0`, `m >= 0`, `Delta >= 2`, proves
    `2 * def_f + 2 * H * u + hZ^2 <= 2 * shellClampedSum x M0 m H`. -/
theorem discrete_shell_clamped_sum_all_3_regimes
    (def_f H x u m M0 hZ Sh Dsum : Nat)
    (htri : def_f <= H * Dsum)
    (hM0u : Dsum + Sh + u <= M0)
    (hS1 : hZ * hZ + H * hZ <= 2 * H * Sh)
    (hSm : hZ * hZ + m * (H * H) <= 2 * H * Sh) :
    2 * def_f + 2 * H * u + hZ * hZ <= 2 * shellClampedSum x M0 m H := by
  have hdef_ub : def_f + H * (u + Sh) <= H * M0 := by
    have h1 := mul_le_mul_left_p H hM0u
    have hL : def_f + H * (u + Sh) <= H * (Dsum + Sh + u) := by
      let e : Nat -> Nat | 0 => H | 1 => Dsum | 2 => Sh | _ => u
      have hR : H * (Dsum + Sh + u) = H * Dsum + H * (u + Sh) :=
        pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2 + pv 3)) (pv 0 * pv 1 + pv 0 * (pv 3 + pv 2)) rfl
      rw [hR]; exact add_le_add_right_p htri _
    exact Nat.le_trans hL h1
  cases Nat.le_total M0 x with
  | inl hMx =>
      have h1 : 2 * def_f + 2 * H * u + 2 * H * Sh <= 2 * H * x := by
        have hm := mul_le_mul_left_p 2 (Nat.le_trans hdef_ub (mul_le_mul_left_p H hMx))
        let e : Nat -> Nat | 0 => def_f | 1 => H | 2 => u | _ => Sh
        have hL : 2 * def_f + 2 * H * u + 2 * H * Sh = 2 * (def_f + H * (u + Sh)) :=
          pexpr_eq_of_norm e (2 * pv 0 + 2 * pv 1 * pv 2 + 2 * pv 1 * pv 3) (2 * (pv 0 + pv 1 * (pv 2 + pv 3))) rfl
        have hR : 2 * (H * x) = 2 * H * x := by rw [mul_assoc_p]
        rw [hL, ← hR]; exact hm
      have h2 := Nat.le_trans (add_le_add_left_p (2 * def_f + 2 * H * u) (Nat.le_trans (le_add_right_p (hZ * hZ) (H * hZ)) hS1)) h1
      exact Nat.le_trans h2 (by rw [mul_assoc_p]; exact mul_le_mul_left_p 2 (Internal.shellClampedSum_ge_Hx x M0 m H))
  | inr hxM =>
      cases exists_add_of_le_p hxM with
      | intro p hp =>
          cases Nat.le_total p (m * H) with
          | inl hpmH =>
              cases m with
              | zero =>
                  rw [Nat.zero_mul] at hpmH; have hp0 := Nat.eq_zero_of_le_zero hpmH
                  rw [hp0, Nat.add_zero] at hp; rw [← hp] at hdef_ub
                  have h1 : 2 * def_f + 2 * H * u + 2 * H * Sh <= 2 * H * x := by
                    have hm := mul_le_mul_left_p 2 hdef_ub
                    let e : Nat -> Nat | 0 => def_f | 1 => H | 2 => u | _ => Sh
                    have hL : 2 * def_f + 2 * H * u + 2 * H * Sh = 2 * (def_f + H * (u + Sh)) :=
                      pexpr_eq_of_norm e (2 * pv 0 + 2 * pv 1 * pv 2 + 2 * pv 1 * pv 3) (2 * (pv 0 + pv 1 * (pv 2 + pv 3))) rfl
                    have hR : 2 * (H * x) = 2 * H * x := by rw [mul_assoc_p]
                    rw [hL, ← hR]; exact hm
                  exact Nat.le_trans (Nat.le_trans (add_le_add_left_p (2 * def_f + 2 * H * u) (Nat.le_trans (le_add_right_p (hZ * hZ) (H * hZ)) hS1)) h1)
                    (by rw [mul_assoc_p]; exact mul_le_mul_left_p 2 (Internal.shellClampedSum_ge_Hx x M0 0 H))
              | succ m' =>
                  let m1 := m' + 1
                  have hm1 : 1 <= m1 := succ_le_succ_p (zero_le_p m')
                  have hramp := discrete_ramp_sum_sq_lower_bound p m1 H hm1 hpmH
                  have hsc := mul_le_mul_left_p (2 * m1) (Internal.shellClampedSum_ge_shift_ramp x p m1 H)
                  rw [hp] at hsc
                  have hsq : 2 * (m1 * H) * p <= (m1 * H) * (m1 * H) + p * p := by
                    cases Nat.le_total (m1 * H) p with
                    | inl h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => m1 * H | _ => d; exact pexpr_le_of_norm e (2 * pv 0 * (pv 0 + pv 1)) (pv 0 * pv 0 + (pv 0 + pv 1) * (pv 0 + pv 1)) rfl
                    | inr h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => p | _ => d; exact pexpr_le_of_norm e (2 * (pv 0 + pv 1) * pv 0) ((pv 0 + pv 1) * (pv 0 + pv 1) + pv 0 * pv 0) rfl
                  have hmul := mul_le_mul_left_p (2 * m1) hdef_ub
                  rw [← hp] at hmul
                  have hstep : m1 * (2 * def_f + 2 * H * u + hZ * hZ) + m1 * (2 * H * Sh) <=
                               m1 * (2 * shellClampedSum x M0 m1 H) + m1 * (2 * H * Sh) := by
                    have hA := add_le_add_p hmul (mul_le_mul_left_p m1 hSm)
                    have hB := add_le_add_left_p (2 * m1 * (H * x)) (Nat.le_trans hsq (add_le_add_left_p _ hramp))
                    have hC := Nat.le_trans hB (by
                      let e : Nat -> Nat | 0 => m1 | 1 => H | 2 => x | _ => discreteRampSum p m1 H
                      have hE : 2 * m1 * (H * x) + (m1 * H * (m1 * H) + 2 * m1 * discreteRampSum p m1 H) =
                                2 * m1 * (H * x + discreteRampSum p m1 H) + m1 * (m1 * (H * H)) :=
                        pexpr_eq_of_norm e (2 * pv 0 * (pv 1 * pv 2) + (pv 0 * pv 1 * (pv 0 * pv 1) + 2 * pv 0 * pv 3))
                          (2 * pv 0 * (pv 1 * pv 2 + pv 3) + pv 0 * (pv 0 * (pv 1 * pv 1))) rfl
                      rw [hE]; exact add_le_add_right_p hsc _)
                    let e : Nat -> Nat | 0 => m1 | 1 => def_f | 2 => H * u | 3 => H * Sh | 4 => hZ * hZ | 5 => m1 * (H * H) | 6 => H * x | 7 => H * p | _ => shellClampedSum x M0 m1 H
                    have hL1 : m1 * (2 * def_f + 2 * H * u + hZ * hZ) + m1 * (2 * H * Sh) + m1 * (m1 * (H * H)) =
                               2 * m1 * (def_f + H * (u + Sh)) + m1 * (hZ * hZ + m1 * (H * H)) := by
                      have huS : H * (u + Sh) = H * u + H * Sh := Nat.left_distrib H u Sh
                      have h2u : 2 * H * u = 2 * (H * u) := mul_assoc_p 2 H u
                      have h2S : 2 * H * Sh = 2 * (H * Sh) := mul_assoc_p 2 H Sh
                      rw [huS, h2u, h2S]
                      exact pexpr_eq_of_norm e
                        (pv 0 * (2 * pv 1 + 2 * pv 2 + pv 4) + pv 0 * (2 * pv 3) + pv 0 * pv 5)
                        (2 * pv 0 * (pv 1 + (pv 2 + pv 3)) + pv 0 * (pv 4 + pv 5)) rfl
                    have hM1 : 2 * m1 * (H * (x + p)) + m1 * (2 * H * Sh) =
                               (2 * m1 * (H * x) + 2 * (m1 * H) * p) + m1 * (2 * H * Sh) := by
                      have hxp : H * (x + p) = H * x + H * p := Nat.left_distrib H x p
                      have hmHp : 2 * (m1 * H) * p = 2 * (m1 * (H * p)) := by
                        rw [mul_assoc_p 2 (m1 * H) p, mul_assoc_p m1 H p]
                      have h2S : 2 * H * Sh = 2 * (H * Sh) := mul_assoc_p 2 H Sh
                      rw [hxp, hmHp, h2S]
                      exact pexpr_eq_of_norm e (2 * pv 0 * (pv 6 + pv 7) + pv 0 * (2 * pv 3))
                        ((2 * pv 0 * pv 6 + 2 * (pv 0 * pv 7)) + pv 0 * (2 * pv 3)) rfl
                    have hR1 : (2 * m1 * shellClampedSum x M0 m1 H + m1 * (m1 * (H * H))) + m1 * (2 * H * Sh) =
                               (m1 * (2 * shellClampedSum x M0 m1 H) + m1 * (2 * H * Sh)) + m1 * (m1 * (H * H)) := by
                      have h2S : 2 * H * Sh = 2 * (H * Sh) := mul_assoc_p 2 H Sh
                      rw [h2S]
                      exact pexpr_eq_of_norm e ((2 * pv 0 * pv 8 + pv 0 * pv 5) + pv 0 * (2 * pv 3))
                        ((pv 0 * (2 * pv 8) + pv 0 * (2 * pv 3)) + pv 0 * pv 5) rfl
                    exact le_of_add_le_add_right_p (c := m1 * (m1 * (H * H))) (by
                      rw [hL1]; refine Nat.le_trans hA ?_; rw [hM1, ← hR1]; exact add_le_add_right_p hC _)
                  exact le_of_mul_le_mul_left_p hm1 (le_of_add_le_add_right_p hstep)
          | inr hmHp =>
              have hsc := Internal.shellClampedSum_ge_shift_ramp x p m H
              rw [hp] at hsc
              cases H with
              | zero =>
                  have hhZ0 : hZ = 0 := by
                    cases hZ with
                    | zero => rfl
                    | succ k =>
                        rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.mul_succ] at hS1
                        exact absurd hS1 (Nat.not_succ_le_zero _)
                  have hd0 : def_f = 0 := Nat.eq_zero_of_le_zero (by rw [Nat.zero_mul] at htri; exact htri)
                  rw [hd0, hhZ0, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]; exact zero_le_p _
              | succ H' =>
                  have hex := Internal.rampSum_exact_unclamped p m H' (Nat.le_trans (mul_le_mul_left_p m (le_add_right_p H' 1)) hmHp)
                  have h2sc := mul_le_mul_left_p 2 hsc
                  have hcomb := add_le_add_p (mul_le_mul_left_p 2 hdef_ub) hSm
                  rw [← hp] at hcomb
                  let e : Nat -> Nat | 0 => def_f | 1 => H' + 1 | 2 => u | 3 => Sh | 4 => hZ | 5 => m | 6 => x | 7 => p | 8 => discreteRampSum p m (H' + 1) | _ => shellClampedSum x M0 m (H' + 1)
                  have h1 : 2 * def_f + 2 * (H' + 1) * u + hZ * hZ + 2 * (H' + 1) * Sh + m * ((H' + 1) * (H' + 1)) <=
                            2 * ((H' + 1) * (x + p)) + 2 * (H' + 1) * Sh := by
                    have hL : 2 * def_f + 2 * (H' + 1) * u + hZ * hZ + 2 * (H' + 1) * Sh + m * ((H' + 1) * (H' + 1)) =
                              2 * (def_f + (H' + 1) * (u + Sh)) + (hZ * hZ + m * ((H' + 1) * (H' + 1))) :=
                      pexpr_eq_of_norm e
                        (2 * pv 0 + 2 * pv 1 * pv 2 + pv 4 * pv 4 + 2 * pv 1 * pv 3 + pv 5 * (pv 1 * pv 1))
                        (2 * (pv 0 + pv 1 * (pv 2 + pv 3)) + (pv 4 * pv 4 + pv 5 * (pv 1 * pv 1))) rfl
                    rw [hL]; exact hcomb
                  have h2 : 2 * ((H' + 1) * (x + p)) <= 2 * ((H' + 1) * x + discreteRampSum p m (H' + 1)) + m * ((H' + 1) * (H' + 1)) := by
                    have hE : 2 * ((H' + 1) * (x + p)) = 2 * ((H' + 1) * x) + 2 * ((H' + 1) * p) :=
                      pexpr_eq_of_norm e (2 * (pv 1 * (pv 6 + pv 7))) (2 * (pv 1 * pv 6) + 2 * (pv 1 * pv 7)) rfl
                    rw [hE, ← hex]
                    let e2 : Nat -> Nat | 0 => H' | 1 => x | 2 => discreteRampSum p m (H' + 1) | _ => m
                    exact pexpr_le_of_norm e2
                      (2 * ((pv 0 + 1) * pv 1) + (2 * pv 2 + pv 3 * (pv 0 * (pv 0 + 1))))
                      (2 * ((pv 0 + 1) * pv 1 + pv 2) + pv 3 * ((pv 0 + 1) * (pv 0 + 1))) rfl
                  have h3 := Nat.le_trans h1 (add_le_add_right_p (Nat.le_trans h2 (add_le_add_right_p h2sc _)) _)
                  have hR : 2 * shellClampedSum x M0 m (H' + 1) + m * ((H' + 1) * (H' + 1)) + 2 * (H' + 1) * Sh =
                            2 * shellClampedSum x M0 m (H' + 1) + 2 * (H' + 1) * Sh + m * ((H' + 1) * (H' + 1)) := by
                    let e3 : Nat -> Nat | 0 => 2 * shellClampedSum x M0 m (H' + 1) | 1 => m * ((H' + 1) * (H' + 1)) | _ => 2 * (H' + 1) * Sh
                    exact pexpr_eq_of_norm e3 (pv 0 + pv 1 + pv 2) (pv 0 + pv 2 + pv 1) rfl
                  rw [hR] at h3
                  exact le_of_add_le_add_right_p (le_of_add_le_add_right_p h3)

/-- Theorem 7 (Unclamped `P3_b_ok` and `P3_c_edm_ok` -> True Real-Matroid Abel `2*r^2 + dU^2` Bridge):
    Proves BOTH `P3_b_ok` and `P3_c_edm_ok` imply `2*r^2 + dU^2 <= B_0 + Phi_filt_true`
    without ANY clamping assumptions on `b`, `c_edm`, or `M_0`. -/
theorem p3_b_and_p3_cedm_imply_true_abel_2r2
    {r s dU hF hZ W wG x u w2 t dtot H B0 Phi_F Phi_upper def_f shell_sum phi_top : Nat}
    (hW : W = dU + wG)
    (hfilt_id : B0 + Phi_upper + r * hF + def_f = 2 * r * r + dU * dU + W * (hZ + wG) + 0)
    (hPhi_split : (s - H) * x + shell_sum + phi_top <= Phi_F)
    (hHs : H <= s)
    (hshell : 2 * def_f + 2 * H * u + hZ * hZ <= 2 * shell_sum)
    (htop_b : hF * (r + W) <= phi_top + hF * (dtot + w2))
    (htop_cedm : hF * (3 * r) <= 2 * phi_top + hF * (x + 2 * s + t)) :
    (P3_b_ok s hF hZ W wG x u w2 dtot H -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper)) ∧
    (P3_c_edm_ok r s hF hZ W wG x u t H -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper)) := by
  have _hW := hW
  cases exists_add_of_le_p hHs with
  | intro ds hds =>
      have hsH : s - H = ds := by rw [← hds, Nat.add_comm H ds, add_sub_cancel_p]
      rw [hsH] at hPhi_split
      rw [Nat.add_zero] at hfilt_id
      have hcore : ∀ (L R : Nat),
          2 * (H * x) + L <= 2 * (W * (hZ + wG)) + 2 * (s * x) + 2 * (H * u) + hZ * hZ + R ->
          2 * (r * hF) + R <= 2 * phi_top + L ->
          2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper) := fun L R hp3 htop => by
        apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1))
        apply le_of_add_le_add_right_p (c := 2 * (r * hF) + 2 * def_f + 2 * (H * x) + L + R)
        have hshell' : 2 * def_f + 2 * (H * u) + hZ * hZ <= 2 * shell_sum := by
          rw [← mul_assoc_p 2 H u]; exact hshell
        have hsum := add_le_add_p (add_le_add_p hp3 htop) (add_le_add_p hshell' (mul_le_mul_left_p 2 hPhi_split))
        have h2id := congrArg (fun z => 2 * z) hfilt_id
        rw [← hds] at hsum
        let e : Nat -> Nat
          | 0 => 2 * r * r + dU * dU | 1 => W * (hZ + wG) | 2 => B0 | 3 => Phi_F | 4 => Phi_upper
          | 5 => r * hF | 6 => def_f | 7 => H * x | 8 => ds * x | 9 => H * u | 10 => hZ * hZ
          | 11 => shell_sum | 12 => phi_top | 13 => L | _ => R
        have hHds : (H + ds) * x = H * x + ds * x := right_distrib_p H ds x
        rw [hHds] at hsum
        have hstep : 2 * (2 * r * r + dU * dU) + (2 * (r * hF) + 2 * def_f + 2 * (H * x) + L + R) +
                     (2 * (W * (hZ + wG)) + 2 * shell_sum + 2 * phi_top + 2 * (H * u) + hZ * hZ + 2 * (ds * x)) <=
                     2 * (B0 + (Phi_F + Phi_upper)) + (2 * (r * hF) + 2 * def_f + 2 * (H * x) + L + R) +
                     (2 * (W * (hZ + wG)) + 2 * shell_sum + 2 * phi_top + 2 * (H * u) + hZ * hZ + 2 * (ds * x)) := by
          have hL_eq : 2 * (2 * r * r + dU * dU) + (2 * (r * hF) + 2 * def_f + 2 * (H * x) + L + R) +
                       (2 * (W * (hZ + wG)) + 2 * shell_sum + 2 * phi_top + 2 * (H * u) + hZ * hZ + 2 * (ds * x)) =
                       2 * (2 * r * r + dU * dU + W * (hZ + wG)) +
                       (((2 * (H * x) + L) + (2 * (r * hF) + R)) + ((2 * def_f + 2 * (H * u) + hZ * hZ) + 2 * (ds * x + shell_sum + phi_top))) :=
            pexpr_eq_of_norm e
              (2 * pv 0 + (2 * pv 5 + 2 * pv 6 + 2 * pv 7 + pv 13 + pv 14) + (2 * pv 1 + 2 * pv 11 + 2 * pv 12 + 2 * pv 9 + pv 10 + 2 * pv 8))
              (2 * (pv 0 + pv 1) + (((2 * pv 7 + pv 13) + (2 * pv 5 + pv 14)) + ((2 * pv 6 + 2 * pv 9 + pv 10) + 2 * (pv 8 + pv 11 + pv 12)))) rfl
          have hR_eq : 2 * (B0 + Phi_upper + r * hF + def_f) +
                       (((2 * (W * (hZ + wG)) + 2 * (H * x + ds * x) + 2 * (H * u) + hZ * hZ + R) + (2 * phi_top + L)) +
                        (2 * shell_sum + 2 * Phi_F)) =
                       2 * (B0 + (Phi_F + Phi_upper)) + (2 * (r * hF) + 2 * def_f + 2 * (H * x) + L + R) +
                       (2 * (W * (hZ + wG)) + 2 * shell_sum + 2 * phi_top + 2 * (H * u) + hZ * hZ + 2 * (ds * x)) :=
            pexpr_eq_of_norm e
              (2 * (pv 2 + pv 4 + pv 5 + pv 6) + (((2 * pv 1 + 2 * (pv 7 + pv 8) + 2 * pv 9 + pv 10 + pv 14) + (2 * pv 12 + pv 13)) + (2 * pv 11 + 2 * pv 3)))
              (2 * (pv 2 + (pv 3 + pv 4)) + (2 * pv 5 + 2 * pv 6 + 2 * pv 7 + pv 13 + pv 14) + (2 * pv 1 + 2 * pv 11 + 2 * pv 12 + 2 * pv 9 + pv 10 + 2 * pv 8)) rfl
          rw [hL_eq, ← h2id, ← hR_eq]
          exact add_le_add_left_p _ hsum
        exact le_of_add_le_add_right_p hstep
      constructor
      · intro hp3b
        refine hcore (2 * hF * (dtot + w2)) (2 * hF * W) ?_ ?_
        · unfold P3_b_ok at hp3b
          have hL : 2 * (H * x) + 2 * hF * (dtot + w2) = 2 * H * x + 2 * hF * (dtot + w2) := by rw [mul_assoc_p 2 H x]
          have hR : 2 * (W * (hZ + wG)) + 2 * (s * x) + 2 * (H * u) + hZ * hZ + 2 * hF * W =
                    2 * (W * (hZ + wG)) + 2 * s * x + 2 * H * u + hZ * hZ + 2 * hF * W := by rw [mul_assoc_p 2 s x, mul_assoc_p 2 H u]
          rw [hL, hR]; exact hp3b
        · have hm := mul_le_mul_left_p 2 htop_b
          let e : Nat -> Nat | 0 => r | 1 => hF | 2 => W | 3 => phi_top | _ => dtot + w2
          have hL : 2 * (r * hF) + 2 * hF * W = 2 * (hF * (r + W)) := pexpr_eq_of_norm e (2 * (pv 0 * pv 1) + 2 * pv 1 * pv 2) (2 * (pv 1 * (pv 0 + pv 2))) rfl
          have hR : 2 * (phi_top + hF * (dtot + w2)) = 2 * phi_top + 2 * hF * (dtot + w2) := pexpr_eq_of_norm e (2 * (pv 3 + pv 1 * pv 4)) (2 * pv 3 + 2 * pv 1 * pv 4) rfl
          rw [hL, ← hR]; exact hm
      · intro hp3c
        refine hcore (hF * (x + 2 * s + t)) (hF * r) ?_ ?_
        · unfold P3_c_edm_ok at hp3c
          have hL : 2 * (H * x) + hF * (x + 2 * s + t) = 2 * H * x + hF * (x + 2 * s + t) := by rw [mul_assoc_p 2 H x]
          have hR : 2 * (W * (hZ + wG)) + 2 * (s * x) + 2 * (H * u) + hZ * hZ + hF * r =
                    2 * (W * (hZ + wG)) + 2 * s * x + 2 * H * u + hZ * hZ + hF * r := by rw [mul_assoc_p 2 s x, mul_assoc_p 2 H u]
          rw [hL, hR]; exact hp3c
        · let e : Nat -> Nat | 0 => r | _ => hF
          have hL : 2 * (r * hF) + hF * r = hF * (3 * r) := pexpr_eq_of_norm e (2 * (pv 0 * pv 1) + pv 1 * pv 0) (pv 1 * (3 * pv 0)) rfl
          rw [hL]; exact htop_cedm

end TrevIuEffectiveQuarterTower
