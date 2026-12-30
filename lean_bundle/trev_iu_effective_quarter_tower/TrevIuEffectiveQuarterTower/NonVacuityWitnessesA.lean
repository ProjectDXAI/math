-- Effective Prime-Field Quarter-Tower (Section 5) Pillar III.1 (Theorem 9):
-- Direct Transfer of Paper XLII (`constantterm/gln` `Challenge29DAGAndNonVacuityAudit.lean`)
-- Non-Vacuity Audit Methodology to `TrevIuEffectiveQuarterTower`:
-- Constructs explicit bare-kernel witnesses `NV1` (`G_nz`), `NV2` (`Regime 0`), and `NV3` (`G_eq`, `w_2 = 0`)
-- and directly discharges `grand_unconditional_all_r_quarter_capstone_theorem` on all three.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.GrandAllR14Capstone

namespace TrevIuEffectiveQuarterTower


open TrevIuEffectiveQuarterTower.Internal

/-- `NV1`: Concrete inhabited off-diagonal `G_nz` instance (`r = 6, rU = 4, rV = 5, h = 1, t = 1`). -/
def nv1_gnz : RealMatroidGnzInstance where
  r := 6; rU := 4; rV := 5; s1 := 2; ag := 2; dU := 2; du := 2
  u0 := 6; v0 := 6; dv := 1; sv := 4; dsv := 2; sE := 6; e := 12; de := 0; mU := 7; h := 1; t := 1
  hrU := rfl; hr := rfl; hrU_V := nat_le_of_ble_true rfl; hrV_r := nat_le_of_ble_true rfl
  hu0 := rfl; hu0_2r := nat_le_of_ble_true rfl; hv0 := rfl; hv0_2r := nat_le_of_ble_true rfl
  hr_sv := rfl; hsv_rV := nat_le_of_ble_true rfl; he := rfl; hmU := rfl
  hsE := nat_le_of_ble_true rfl; hha := nat_le_of_ble_true rfl
  hhs := nat_le_of_ble_true rfl; ht_s1 := nat_le_of_ble_true rfl

/-- `NV2`: Concrete inhabited `G_eq` Regime 0 instance (`r = 6 <= s + x = 7`). -/
def nv2_regime0 : RealMatroidRegime0Instance where
  r := 6; s := 4; dU := 1; rU := 5; x := 3
  hrU := rfl; hx := nat_le_of_ble_true rfl

/-- `NV3`: Concrete graph-realizable `G_eq` instance (`w_2 = 0, hF = 1, hZ = 1, d_L = 9 = e_f + A_Y = 6 + 3`). -/
def nv3_geq_w2_zero : RealMatroidGeqGeS where
  r := 8; s := 4; dU := 1; hF := 1; hZ := 1; wG := 1; W := 2
  x := 1; u := 3; w2 := 0; R0 := 3; t := 1; dtot := 0; z := 1; z2 := 0; dz := 1
  c_ef := 6; ef := 6; lenA := 3; lenB := 3; Np := 6; def_ef := 6; u0 := 10; dL := 9; Delta3 := 3
  dstar := 0; dB := 0; dB_le := 0; d_gt := 0; h1 := 1; h2 := 0; gam_le := 0; B_le := 0
  z_le := 1; z_gt := 0; YZ := 1; AY := 3; H := 1; m := 1; wstar := 1; mAB := 1; M0 := 10
  B0 := 105; Phi_F := 23; phi1_rev := 10; phi2_rev := 10; Phi_filt_upper := 20; def_t := 0; phi_top := 10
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

/-- Theorem 9 (`NV1..NV3` Non-Vacuity & Direct Capstone Discharge for `G_nz`, `Regime 0`, and `G_eq` `w_2 = 0`):
    Directly invokes `TrevIuEffectiveQuarterTower.grand_unconditional_all_r_quarter_capstone_theorem`
    on `nv1_gnz`, `nv2_regime0`, and `nv3_geq_w2_zero` at concrete finite-`r` tower rung `r = 2^20`. -/
theorem nv1_nv2_nv3_nonvacuity_and_capstone_discharge :
    MatroidEndToEndClosed (MatroidEndToEndInstance.gnz nv1_gnz) ∧
    MatroidEndToEndClosed (MatroidEndToEndInstance.geq_regime0 nv2_regime0) ∧
    MatroidEndToEndClosed (MatroidEndToEndInstance.geq_ge_s nv3_geq_w2_zero) := by
  have h1 := grand_unconditional_all_r_quarter_capstone_theorem
    (MatroidEndToEndInstance.gnz nv1_gnz) 1048576 3966 3858 64 (nat_le_of_ble_true rfl) (nat_le_of_ble_true rfl)
  have h2 := grand_unconditional_all_r_quarter_capstone_theorem
    (MatroidEndToEndInstance.geq_regime0 nv2_regime0) 1048576 3966 3858 64 (nat_le_of_ble_true rfl) (nat_le_of_ble_true rfl)
  have h3 := grand_unconditional_all_r_quarter_capstone_theorem
    (MatroidEndToEndInstance.geq_ge_s nv3_geq_w2_zero) 1048576 3966 3858 64 (nat_le_of_ble_true rfl) (nat_le_of_ble_true rfl)
  exact ⟨h1.1, h2.1, h3.1⟩

end TrevIuEffectiveQuarterTower
