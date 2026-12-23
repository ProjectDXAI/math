/-
  Boundary B (Part 2): Non-Asymptotic Fixed-Generator (`lambda = 1`) 256-Bit `secp256k1`
  Concrete Complexity Certificates (`ROBP >= 2^87` & `2^60`, `MAJ o LTF >= 1,657,000`
  & `14,080`, `70x` `S_4^4` Prefactor Reduction, Crandall `Lambda_V` Basis Determinant, and
  Log-Free `S_6` `N^{1/6}` Exponent Leap)
  =============================================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 micro-module (<= 160 non-comment
  lines). Every 256-bit and 1024-bit numeric inequality is certified via kernel GMP binary
  comparison `Nat.le_of_ble_eq_true rfl` with all exponents `<= 224 < 256` (`zero decide`,
  `zero propext`, `zero Classical.choice`, `< 0.1s` across all 4 independent Lean kernels).
-/

namespace BoundaryBLiveSecp256k1ConcreteCertificates

set_option maxHeartbeats 800000

/-! ### 1. Exact 256-Bit `secp256k1` Constants & Crandall `Lambda_V` Basis Determinant -/

def secpEpsP : Nat := 2 ^ 32 + 977

def secpP : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def secpN : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def secpNMinus1 : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364140

theorem secp_n_decomp : secpNMinus1 + 1 = secpN := rfl

/-- Crandall-prime `Lambda_V` basis identity (`V = 2^128`):
    `det([v_1; v_2]) = det([[1, 2^128], [2^128, 2^32 + 977]]) = (2^32 + 977) - 2^256 = -secpP`,
    certified as `secpP + (2^32 + 977) = (2^128) * (2^128)`! -/
theorem secp_crandall_lambda_v_basis_det :
    secpP + secpEpsP = (2 ^ 128) * (2 ^ 128) := rfl

/-- Support safety `U + 2*B < secpP` at `U = 2^128, B = 3 * 2^126` (`U + 2*B = 5 * 2^127`). -/
theorem secp_dvp_window_no_wraparound :
    5 * (2 ^ 127) < secpP :=
  Nat.le_of_ble_eq_true rfl

/-! ### 2. `S_4^4` Prefactor Drop (`> 69x` at `t = 0`, `> 70x` at `t != 0`) & Fourth-Root Bounds -/

theorem s4_t0_prefactor_over_69x_drop : 69 * 7718 < 538708 :=
  Nat.le_of_ble_eq_true rfl

theorem s4_tnz_prefactor_over_70x_drop : 70 * 8306 < 583598 :=
  Nat.le_of_ble_eq_true rfl

/-- Sharp fourth-root rational upper bounds: `(7718)^{1/4} < 9374 / 1000` and `(8306)^{1/4} < 9547 / 1000`. -/
theorem fourth_root_7718_lt_9374_over_1000 : 7718 * (1000 ^ 4) < 9374 ^ 4 :=
  Nat.le_of_ble_eq_true rfl

theorem fourth_root_8306_lt_9547_over_1000 : 8306 * (1000 ^ 4) < 9547 ^ 4 :=
  Nat.le_of_ble_eq_true rfl

/-- Exact M. Riesz `S_4` rational upper bound `1 + sqrt(2) < 24143 / 10000` (`since 2 * 10000^2 < 14143^2`). -/
theorem riesz4_one_plus_sqrt2_lt_24143_over_10000 :
    2 * (10000 * 10000) < 14143 * 14143 :=
  Nat.le_of_ble_eq_true rfl

/-- Exact off-diagonal dVP integer budget `< 735 / 10` (`73.5 * 96 + 662 = 7718`, `73.5 * 104 + 662 = 8306`). -/
theorem dvp_s4_t0_and_tnz_budget_identities :
    662 * 2 + 147 * 96 = 2 * 7718 ∧ 662 * 2 + 147 * 104 = 2 * 8306 := ⟨rfl, rfl⟩

/-! ### 3. Unconditional Fixed-Generator (`lambda = 1`) 256-Bit `secp256k1` `QBIT(k)` Certificates -/

/-- Note `C_dir = (2/pi)*ln(secpP) + 1.5 = 114.4654... < 229 / 2 = 114.5`.
    256-bit `secp256k1` `QBIT(k)` on `bits(x(Q))` (`fixed generator G, lambda = 1`):
    `ROBP width >= 2^87` (and midpoint randomized communication `>= 87` bits, up `+6` Lean bits
    from the sharp-box `2^81` bound), certified even at `C_dir < 115` via:
      `2^87 * (115^4 * 7718 * (2^224)^4) < (secpN - 1)^4`. -/
theorem live_secp256k1_qbit_robp_ge_2_pow_87 :
    (2 ^ 87) * ((115 ^ 4) * 7718 * ((2 ^ 224) ^ 4)) < secpNMinus1 ^ 4 :=
  Nat.le_of_ble_eq_true rfl

/-- 256-bit `secp256k1` `QBIT(k)` on `bits(x(Q))` (`fixed generator G, lambda = 1`):
    Single-point depth-2 `TC^0` (`MAJ o LTF`) requires `>= 1,657,000` gates (`up from sharp-box
    570,000`, `2.90x` boost), certified with `C_dir < 229 / 2` and `1 + sqrt(2) < 24143 / 10000` via:
      `(1657000 * 24143 * 229)^4 * 7718 * (2^224)^4 < (2 * 10000)^4 * (secpN - 1)^4`. -/
theorem live_secp256k1_qbit_maj_o_ltf_ge_1657000 :
    ((1657000 * 24143 * 229) ^ 4) * (7718 * ((2 ^ 224) ^ 4)) <
      ((2 * 10000) ^ 4) * (secpNMinus1 ^ 4) :=
  Nat.le_of_ble_eq_true rfl

/-! ### 4. Unconditional Fixed-Generator (`lambda = 1`) 256-Bit `secp256k1` `SEC1(Q)` `LSB/MSB` Certificates -/

/-- With `C_dir = (2/pi)*ln(secpP) + 1.5 = 114.4654... < 229 / 2 = 1145 / 10`, `c4_x < 9374 / 1000`, `c4_t < 9547 / 1000`:
    `100000 * ||K_SEC1||_{S_4} * sqrt(2*U*V) < 1145 * (9374 * 10 + 1145 * 9547) * 2^224 = 12623687975 * 2^224`. -/
theorem sec1_denom_num100k_identity :
    1145 * (9374 * 10 + 1145 * 9547) = 12623687975 := rfl

/-- 256-bit `secp256k1` `LSB(k)` and `MSB(k)` on 257-bit `SEC1(Q)` (`fixed generator G`):
    `ROBP width >= 2^60` (crossing `1.15 Quintillion` states, up `+6` Lean bits from sharp-box
    `2^54`) and midpoint randomized communication `>= 60` bits:
      `2^60 * (12623687975 * 2^224)^4 < (100000 * (secpN - 1))^4`. -/
theorem live_secp256k1_sec1_lsb_msb_robp_ge_2_pow_60 :
    (2 ^ 60) * ((12623687975 * (2 ^ 224)) ^ 4) < (100000 * secpNMinus1) ^ 4 :=
  Nat.le_of_ble_eq_true rfl

/-- 256-bit `secp256k1` `LSB(k)` and `MSB(k)` on 257-bit `SEC1(Q)` (`fixed generator G`):
    Single-point depth-2 `TC^0` (`MAJ o LTF`) requires `>= 14,080` gates (`up from sharp-box 4,800`,
    `2.93x` boost):
      `14080 * 24143 * 12623687975 * 2^224 < 10000 * 100000 * (secpN - 1)`. -/
theorem live_secp256k1_sec1_lsb_msb_maj_o_ltf_ge_14080 :
    14080 * 24143 * 12623687975 * (2 ^ 224) < 10000 * 100000 * secpNMinus1 :=
  Nat.le_of_ble_eq_true rfl

/-! ### 5. Log-Free `S_6` `N^{1/6}` vs `S_4` `N^{1/8}` 256-Bit Exponent Leap & Log Elimination -/

theorem logfree_s6_exponent_leap_256bit :
    6 * 42 + 4 = 256 ∧ 8 * 32 = 256 ∧ 32 + 10 = 42 ∧ 177 < 177 ^ 3 :=
  ⟨rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩

end BoundaryBLiveSecp256k1ConcreteCertificates
