-- Effective Prime-Field Quarter-Tower (Section 5) Pillar III.2 (Theorem 10):
-- Boundary Non-Vacuity Witnesses `NV4` (`w_2 > 0` AND `d_L < r`, `x = 0`),
-- `NV5` (Multi-Shell `Delta = 3` List Nested Filtration), and `NV6` (`Rall < s` Real-Matroid
-- Shell-Absorption Boundary Witness), directly discharging `TrevIuEffectiveQuarterTower`'s Grand Capstone.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.GrandAllR14Capstone

namespace TrevIuEffectiveQuarterTower


open TrevIuEffectiveQuarterTower.Internal

/-- `NV4`: Concrete graph-realizable `G_eq` instance with `w_2 = 1 > 0` AND `d_L = 7 < r = 9`
    (`x = 0`, single deleted degree-3 vertex `z = 1` with `e_f = 4`, `A_Y = d_L - e_f = 3`). -/
def nv4_geq_w2_pos_dL_lt_r : RealMatroidGeqGeS where
  r := 9; s := 5; dU := 1; hF := 1; hZ := 1; wG := 1; W := 2
  x := 0; u := 4; w2 := 1; R0 := 3; t := 1; dtot := 0; z := 1; z2 := 0; dz := 1
  c_ef := 4; ef := 4; lenA := 2; lenB := 2; Np := 4; def_ef := 4; u0 := 8; dL := 7; Delta3 := 5
  dstar := 0; dB := 0; dB_le := 0; d_gt := 0; h1 := 1; h2 := 0; gam_le := 0; B_le := 0
  z_le := 1; z_gt := 0; YZ := 1; AY := 3; H := 1; m := 1; wstar := 1; mAB := 1; M0 := 11
  B0 := 136; Phi_F := 30; phi1_rev := 11; phi2_rev := 11; Phi_filt_upper := 22; def_t := 0; phi_top := 10
  shs := [(1, 0)]; hs_list := [1]; hs_rest := []; cs := [6]
  hW := rfl; hr := rfl; hs := rfl; hxu := rfl; hdz := rfl; hef := rfl; hNp := rfl
  hBA := nat_le_of_ble_true rfl; hhFB := nat_le_of_ble_true rfl; hdef_ef := rfl
  hu0_le := nat_le_of_ble_true rfl; hdisj := nat_le_of_ble_true rfl
  hB_split := rfl; hh1 := rfl; hhZ := rfl; hdB := rfl; hdt := rfl
  hzle := rfl; hzgt := rfl; hz_parts := rfl
  hdL_le := nat_le_of_ble_true rfl; h3z := nat_le_of_ble_true rfl; hD3_def := rfl
  hHs := nat_le_of_ble_true rfl; hHhZ := nat_le_of_ble_true rfl
  hYZ_s := nat_le_of_ble_true rfl; ht_s := nat_le_of_ble_true rfl; hB0 := rfl
  htrev_lin := fun k0 _ hk0 => by
    rw [hk0]
    exact ⟨nat_le_of_ble_true rfl, nat_le_of_ble_true rfl⟩
  hphi1_rev := rfl; hphi2_rev := rfl; hdef_t := rfl
  hsh_H := rfl; hsh_D := rfl; hsh_le := ⟨nat_le_of_ble_true rfl, trivial⟩
  hhs_sum := rfl; hhs_w := rfl; hhs_le := ⟨nat_le_of_ble_true rfl, trivial⟩
  hhs_rest_le := trivial; hhs_rest_sum := rfl; hmw := nat_le_of_ble_true rfl
  hSh_ge := nat_le_of_ble_true rfl; hM0 := rfl; hsh_bud := nat_le_of_ble_true rfl
  hfilt_upper := rfl
  hPhi_P1A := nat_le_of_ble_true rfl; hPhi_P1B := nat_le_of_ble_true rfl
  hcs_len := rfl; hcs_nd := ⟨trivial, trivial⟩; hcs_AY := nat_le_of_ble_true rfl
  hPhi_P2 := nat_le_of_ble_true rfl; hPhi_P3 := nat_le_of_ble_true rfl
  htop_b := nat_le_of_ble_true rfl; htop_ced := nat_le_of_ble_true rfl; htop_cedm := nat_le_of_ble_true rfl

/-- `NV5`: Concrete multi-shell (`Delta = 3`, `shs = [(1, 0), (1, 1), (1, 0)]`, `hZ = 3, dtot = 1`) `G_eq` witness. -/
def nv5_geq_multishell_delta3 : RealMatroidGeqGeS where
  r := 12; s := 5; dU := 1; hF := 1; hZ := 3; wG := 2; W := 3
  x := 2; u := 5; w2 := 1; R0 := 3; t := 2; dtot := 1; z := 4; z2 := 0; dz := 4
  c_ef := 1; ef := 1; lenA := 1; lenB := 1; Np := 2; def_ef := 0; u0 := 9; dL := 14; Delta3 := 10
  dstar := 1; dB := 0; dB_le := 0; d_gt := 0; h1 := 2; h2 := 1; gam_le := 1; B_le := 1
  z_le := 3; z_gt := 1; YZ := 1; AY := 1; H := 1; m := 2; wstar := 3; mAB := 1; M0 := 14
  B0 := 217; Phi_F := 51; phi1_rev := 14; phi2_rev := 60; Phi_filt_upper := 73; def_t := 1; phi_top := 13
  shs := [(1, 0), (1, 1), (1, 0)]; hs_list := [1, 1, 1]; hs_rest := [1, 1]; cs := [2]
  hW := rfl; hr := rfl; hs := rfl; hxu := rfl; hdz := rfl; hef := rfl; hNp := rfl
  hBA := nat_le_of_ble_true rfl; hhFB := nat_le_of_ble_true rfl; hdef_ef := rfl
  hu0_le := nat_le_of_ble_true rfl; hdisj := nat_le_of_ble_true rfl
  hB_split := rfl; hh1 := rfl; hhZ := rfl; hdB := rfl; hdt := rfl
  hzle := rfl; hzgt := rfl; hz_parts := rfl
  hdL_le := nat_le_of_ble_true rfl; h3z := nat_le_of_ble_true rfl; hD3_def := rfl
  hHs := nat_le_of_ble_true rfl; hHhZ := nat_le_of_ble_true rfl
  hYZ_s := nat_le_of_ble_true rfl; ht_s := nat_le_of_ble_true rfl; hB0 := rfl
  htrev_lin := fun k0 _ hk0 => by
    rw [hk0]
    exact ⟨nat_le_of_ble_true rfl, nat_le_of_ble_true rfl⟩
  hphi1_rev := rfl; hphi2_rev := rfl; hdef_t := rfl
  hsh_H := rfl; hsh_D := rfl
  hsh_le := ⟨nat_le_of_ble_true rfl, ⟨nat_le_of_ble_true rfl, ⟨nat_le_of_ble_true rfl, trivial⟩⟩⟩
  hhs_sum := rfl; hhs_w := rfl
  hhs_le := ⟨nat_le_of_ble_true rfl, ⟨nat_le_of_ble_true rfl, ⟨nat_le_of_ble_true rfl, trivial⟩⟩⟩
  hhs_rest_le := ⟨nat_le_of_ble_true rfl, ⟨nat_le_of_ble_true rfl, trivial⟩⟩
  hhs_rest_sum := rfl; hmw := nat_le_of_ble_true rfl
  hSh_ge := nat_le_of_ble_true rfl; hM0 := rfl; hsh_bud := nat_le_of_ble_true rfl
  hfilt_upper := rfl
  hPhi_P1A := nat_le_of_ble_true rfl; hPhi_P1B := nat_le_of_ble_true rfl
  hcs_len := rfl; hcs_nd := ⟨trivial, trivial⟩; hcs_AY := nat_le_of_ble_true rfl
  hPhi_P2 := nat_le_of_ble_true rfl; hPhi_P3 := nat_le_of_ble_true rfl
  htop_b := nat_le_of_ble_true rfl; htop_ced := nat_le_of_ble_true rfl; htop_cedm := nat_le_of_ble_true rfl

/-- `NV6`: Concrete `Rall < s` real-matroid shell-absorption boundary witness (`Rall = 3 < s = 4`). -/
def nv6_geq_rall_lt_s : RealMatroidGeqLtS where
  r := 7; s := 4; Rall := 3; s_gap := 1; dU := 1; wG := 1; W := 2
  hZ_raw := 2; hZ_p := 1; x := 1; u := 2; z := 2; dtot_raw := 0; dtot_p := 1
  H_p := 1; m := 1; wstar := 1; mAB := 0; M0 := 8; B0 := 85; Phi_s := 11; Phi_filt_upper := 17
  shs_above := [(1, 1)]; hs_list := [1]; hs_rest := []
  hW := rfl; hs_gap := rfl; hhZ_split := rfl; hr := rfl; hz := rfl; hdt_p := rfl
  hxu := rfl; hM0 := rfl; hB0 := rfl; hHs := nat_le_of_ble_true rfl
  hsh_H := rfl; hsh_D := rfl; hsh_le := ⟨nat_le_of_ble_true rfl, trivial⟩
  hhs_sum := rfl; hhs_w := rfl; hhs_le := ⟨nat_le_of_ble_true rfl, trivial⟩
  hhs_rest_le := trivial; hhs_rest_sum := rfl; hmw := nat_le_of_ble_true rfl
  hSh_ge := nat_le_of_ble_true rfl; hsh_bud := nat_le_of_ble_true rfl
  hfilt_upper := rfl; hPhi_P3 := nat_le_of_ble_true rfl

/-- Theorem 10 (`NV4..NV6` Boundary Non-Vacuity & Capstone Discharge):
    Proves inside all four Lean kernels (`[]` axioms) that `w_2 > 0` with `d_L < r`, multi-shell
    `Delta = 3`, AND `Rall < s` are non-vacuously inhabited and discharge Section 4's Grand Capstone. -/
theorem nv4_nv5_nv6_boundary_nonvacuity_and_capstone_discharge :
    (1 <= nv4_geq_w2_pos_dL_lt_r.w2 ∧ nv4_geq_w2_pos_dL_lt_r.dL + 1 <= nv4_geq_w2_pos_dL_lt_r.r) ∧
    (nv5_geq_multishell_delta3.shs.length = 3) ∧
    (nv6_geq_rall_lt_s.Rall + 1 <= nv6_geq_rall_lt_s.s) ∧
    MatroidEndToEndClosed (MatroidEndToEndInstance.geq_ge_s nv4_geq_w2_pos_dL_lt_r) ∧
    MatroidEndToEndClosed (MatroidEndToEndInstance.geq_ge_s nv5_geq_multishell_delta3) ∧
    MatroidEndToEndClosed (MatroidEndToEndInstance.geq_lt_s nv6_geq_rall_lt_s) := by
  have h4 := grand_unconditional_all_r_quarter_capstone_theorem
    (MatroidEndToEndInstance.geq_ge_s nv4_geq_w2_pos_dL_lt_r) 1048576 3966 3858 64 (nat_le_of_ble_true rfl) (nat_le_of_ble_true rfl)
  have h5 := grand_unconditional_all_r_quarter_capstone_theorem
    (MatroidEndToEndInstance.geq_ge_s nv5_geq_multishell_delta3) 1048576 3966 3858 64 (nat_le_of_ble_true rfl) (nat_le_of_ble_true rfl)
  have h6 := grand_unconditional_all_r_quarter_capstone_theorem
    (MatroidEndToEndInstance.geq_lt_s nv6_geq_rall_lt_s) 1048576 3966 3858 64 (nat_le_of_ble_true rfl) (nat_le_of_ble_true rfl)
  exact ⟨⟨nat_le_of_ble_true rfl, nat_le_of_ble_true rfl⟩, rfl, nat_le_of_ble_true rfl, h4.1, h5.1, h6.1⟩

end TrevIuEffectiveQuarterTower
