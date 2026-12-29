-- End-to-End Real-Matroid Bridge (Section 4) Pillar II.3 (Theorem 11):
-- Direct Unclamped Bridge from ALL SIX `TREV-IU` Predicates (`P1_Ab_ok`, `P1_Ac_ed_ok`,
-- `P1_Ac_edm_ok`, `P1_B_edm_ok`, `P2_bb_ok`, `P2_bc_ed_ok`) to the True Real-Matroid Abel
-- Rank-Drop Inequality `2*r^2 + dU^2 <= B_0 + Phi_rev_true` (zero clamping on `b, c_ed, c_edm`).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.DiscreteConcaveChordBridge
import TrevIuEffectiveQuarterTower.TrevIuRealMatroidBridge

namespace TrevIuEffectiveQuarterTower


open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Helper reducing a scaled lower bound on `Phi_F` + `hrev_id` to `2*r^2 + dU^2 <= B0 + (Phi_F + Phi_upper)`. -/
theorem Internal.rev_abel_lift
    {r dU hF hZ W wG B0 Phi_F Phi_upper def_t k L R : Nat}
    (hk : 1 <= k)
    (hrev_id : B0 + Phi_upper + r * hF + def_t = 2 * r * r + dU * dU + W * (hZ + wG))
    (hpred : k * (r * hF) + k * def_t + L <= k * (W * (hZ + wG)) + R)
    (hphi : R <= k * Phi_F + L) :
    2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper) := by
  apply le_of_mul_le_mul_left_p hk
  apply le_of_add_le_add_right_p (c := k * (r * hF) + k * def_t + k * (W * (hZ + wG)) + L + R)
  have hkid := congrArg (fun z => k * z) hrev_id
  have hsum := add_le_add_p hpred hphi
  let e : Nat -> Nat
    | 0 => k | 1 => 2 * r * r + dU * dU | 2 => W * (hZ + wG) | 3 => B0
    | 4 => Phi_F | 5 => Phi_upper | 6 => r * hF | 7 => def_t | 8 => L | _ => R
  have hL : k * (2 * r * r + dU * dU) + (k * (r * hF) + k * def_t + k * (W * (hZ + wG)) + L + R) =
            k * (2 * r * r + dU * dU + W * (hZ + wG)) + ((k * (r * hF) + k * def_t + L) + R) :=
    pexpr_eq_of_norm e
      (pv 0 * pv 1 + (pv 0 * pv 6 + pv 0 * pv 7 + pv 0 * pv 2 + pv 8 + pv 9))
      (pv 0 * (pv 1 + pv 2) + ((pv 0 * pv 6 + pv 0 * pv 7 + pv 8) + pv 9)) rfl
  have hR : k * (B0 + Phi_upper + r * hF + def_t) + ((k * (W * (hZ + wG)) + R) + (k * Phi_F + L)) =
            k * (B0 + (Phi_F + Phi_upper)) + (k * (r * hF) + k * def_t + k * (W * (hZ + wG)) + L + R) :=
    pexpr_eq_of_norm e
      (pv 0 * (pv 3 + pv 5 + pv 6 + pv 7) + ((pv 0 * pv 2 + pv 9) + (pv 0 * pv 4 + pv 8)))
      (pv 0 * (pv 3 + (pv 4 + pv 5)) + (pv 0 * pv 6 + pv 0 * pv 7 + pv 0 * pv 2 + pv 8 + pv 9)) rfl
  rw [hL, ← hkid, ← hR]; exact add_le_add_left_p _ hsum

/-- Theorem 11 (Complete Unclamped Bridge for ALL SIX `TREV-IU` Predicates `P1_Ab .. P2_bc_ed`):
    Given the exact discrete real-matroid rank-drop floors on `[1, s + hF]` (with signed `b`,
    `c_ed`, `c_edm` represented subtraction-free in pure `Nat`), proves that EVERY ONE of
    `P1_Ab_ok`, `P1_Ac_ed_ok`, `P1_Ac_edm_ok`, `P1_B_edm_ok`, `P2_bb_ok`, and `P2_bc_ed_ok`
    implies `2*r^2 + dU^2 <= B_0 + (Phi_F + Phi_upper)`. -/
theorem all_six_p1_p2_imply_true_abel_2r2
    {r s dU hF hZ W wG x w2 R0 t dtot z def_ef a YZ AY B0 Phi_F Phi_upper def_t : Nat}
    {phi_top : Nat} {cs : List Nat}
    (hrev_id : B0 + Phi_upper + r * hF + def_t = 2 * r * r + dU * dU + W * (hZ + wG))
    -- 1. Real-matroid decomposition of `Phi_F` on `[1, s + hF]` (P1_A, P1_B, P2):
    (hPhi_P1A : x * R0 + a * w2 + sharedBasisClampedSum (r + W) (dtot + w2) hF + phi_top <= Phi_F)
    (hPhi_P1B : 2 * x * (s - t) + (t + hF) * (3 * r) <= 2 * Phi_F + (t + hF) * (x + 2 * s + t))
    (ht_s : t <= s)
    (hYZ_s : YZ <= s)
    (hcs_len : cs.length = YZ)
    (hcs_nd : isNondecN cs)
    (hcs_AY : listSumN cs <= 2 * AY)
    (hPhi_P2 : (s - YZ) * x + discreteYStarClampedSum x (r + W) (dtot + w2) 0 cs + phi_top <= Phi_F)
    -- 2. Unclamped `[s + 1, s + hF]` top-block floors (valid even when `b < 0`, `c_ed < 0`, `c_edm < 0`!):
    (htop_b : hF * (r + W) <= phi_top + hF * (dtot + w2))
    (htop_ced : hF * (2 * r) <= phi_top + hF * (z + s + def_ef + t))
    (htop_cedm : hF * (3 * r) <= 2 * phi_top + hF * (x + 2 * s + t)) :
    (P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper)) ∧
    (P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper)) ∧
    (P1_Ac_edm_ok r s hF hZ W wG x w2 R0 t dtot a def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper)) ∧
    (P1_B_edm_ok r s hF hZ W wG x t def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper)) ∧
    (P2_bb_ok r s hF hZ W wG x w2 dtot YZ AY def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper)) ∧
    (P2_bc_ed_ok r s hF hZ W wG x w2 t dtot z def_ef YZ AY def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper)) := by
  have hsb := discrete_shared_basis_clamped_sum_bound (r + W) (dtot + w2) hF
  have hys := discrete_chebyshev_and_concave_chord_clamped_sum x (r + W) (dtot + w2) AY cs hcs_nd hcs_AY
  rw [hcs_len] at hys
  -- (1) P1_Ab_ok
  have h1 : P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper) := by
    intro hp; unfold P1_Ab_ok at hp
    refine Internal.rev_abel_lift (k := 1) (L := hF * (hF + 2 * dtot + 2 * w2)) (R := x * R0 + a * w2 + 2 * hF * (r + W)) Nat.le.refl hrev_id ?_ ?_
    · rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
      let e : Nat -> Nat | 0 => r | 1 => hF | 2 => def_t | 3 => dtot | _ => w2
      have hL : r * hF + def_t + hF * (hF + 2 * dtot + 2 * w2) = hF * (hF + r + 2 * dtot + 2 * w2) + def_t :=
        pexpr_eq_of_norm e (pv 0 * pv 1 + pv 2 + pv 1 * (pv 1 + 2 * pv 3 + 2 * pv 4)) (pv 1 * (pv 1 + pv 0 + 2 * pv 3 + 2 * pv 4) + pv 2) rfl
      have hR : W * (hZ + wG) + (x * R0 + a * w2 + 2 * hF * (r + W)) =
                W * (hZ + wG) + x * R0 + a * w2 + 2 * hF * (r + W) := by
        rw [← Nat.add_assoc, ← Nat.add_assoc]
      rw [hL, hR]; exact hp
    · rw [Nat.one_mul]
      have hadd := add_le_add_left_p (x * R0 + a * w2) (add_le_add_p hsb htop_b)
      let sb := sharedBasisClampedSum (r + W) (dtot + w2) hF
      let e : Nat -> Nat | 0 => x * R0 + a * w2 | 1 => hF | 2 => r + W | 3 => sb | 4 => dtot | 5 => w2 | _ => phi_top
      have hL : x * R0 + a * w2 + 2 * hF * (r + W) = x * R0 + a * w2 + (hF * (r + W) + hF * (r + W)) :=
        pexpr_eq_of_norm e (pv 0 + 2 * pv 1 * pv 2) (pv 0 + (pv 1 * pv 2 + pv 1 * pv 2)) rfl
      have hR : x * R0 + a * w2 + ((sb + hF * (hF + (dtot + w2))) + (phi_top + hF * (dtot + w2))) =
                (x * R0 + a * w2 + sb + phi_top) + hF * (hF + 2 * dtot + 2 * w2) :=
        pexpr_eq_of_norm e (pv 0 + ((pv 3 + pv 1 * (pv 1 + (pv 4 + pv 5))) + (pv 6 + pv 1 * (pv 4 + pv 5))))
          ((pv 0 + pv 3 + pv 6) + pv 1 * (pv 1 + 2 * pv 4 + 2 * pv 5)) rfl
      rw [hL]; exact Nat.le_trans hadd (by rw [hR]; exact add_le_add_right_p hPhi_P1A _)
  -- (2) P1_Ac_ed_ok
  have h2 : P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper) := by
    intro hp; unfold P1_Ac_ed_ok at hp
    refine Internal.rev_abel_lift (k := 1) (L := hF * (hF + dtot + w2 + z + s + def_ef + t)) (R := x * R0 + a * w2 + hF * (r + W) + hF * (2 * r)) Nat.le.refl hrev_id ?_ ?_
    · rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
      let e : Nat -> Nat | 0 => r | 1 => hF | 2 => def_t | _ => dtot + w2 + z + s + def_ef + t
      have hL : r * hF + def_t + hF * (hF + dtot + w2 + z + s + def_ef + t) = hF * (hF + r + dtot + w2 + z + s + def_ef + t) + def_t := by
        let e2 : Nat -> Nat | 0 => r | 1 => hF | 2 => def_t | 3 => dtot | 4 => w2 | 5 => z | 6 => s | 7 => def_ef | _ => t
        exact pexpr_eq_of_norm e2 (pv 0 * pv 1 + pv 2 + pv 1 * (pv 1 + pv 3 + pv 4 + pv 5 + pv 6 + pv 7 + pv 8)) (pv 1 * (pv 1 + pv 0 + pv 3 + pv 4 + pv 5 + pv 6 + pv 7 + pv 8) + pv 2) rfl
      have hR : W * (hZ + wG) + (x * R0 + a * w2 + hF * (r + W) + hF * (2 * r)) =
                W * (hZ + wG) + x * R0 + a * w2 + hF * (r + W) + hF * (2 * r) := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
      rw [hL, hR]; exact hp
    · rw [Nat.one_mul]
      have hadd := add_le_add_left_p (x * R0 + a * w2) (add_le_add_p hsb htop_ced)
      let sb := sharedBasisClampedSum (r + W) (dtot + w2) hF
      have hL : x * R0 + a * w2 + hF * (r + W) + hF * (2 * r) = x * R0 + a * w2 + (hF * (r + W) + hF * (2 * r)) := by rw [Nat.add_assoc]
      have hR : x * R0 + a * w2 + ((sb + hF * (hF + (dtot + w2))) + (phi_top + hF * (z + s + def_ef + t))) =
                (x * R0 + a * w2 + sb + phi_top) + hF * (hF + dtot + w2 + z + s + def_ef + t) := by
        let e2 : Nat -> Nat | 0 => x * R0 + a * w2 | 1 => hF | 2 => sb | 3 => dtot | 4 => w2 | 5 => phi_top | 6 => z | 7 => s | 8 => def_ef | _ => t
        exact pexpr_eq_of_norm e2 (pv 0 + ((pv 2 + pv 1 * (pv 1 + (pv 3 + pv 4))) + (pv 5 + pv 1 * (pv 6 + pv 7 + pv 8 + pv 9))))
          ((pv 0 + pv 2 + pv 5) + pv 1 * (pv 1 + pv 3 + pv 4 + pv 6 + pv 7 + pv 8 + pv 9)) rfl
      rw [hL]; exact Nat.le_trans hadd (by rw [hR]; exact add_le_add_right_p hPhi_P1A _)
  -- (3) P1_Ac_edm_ok
  have h3 : P1_Ac_edm_ok r s hF hZ W wG x w2 R0 t dtot a def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper) := by
    intro hp; unfold P1_Ac_edm_ok at hp
    refine Internal.rev_abel_lift (k := 2) (L := hF * (2 * hF + 2 * dtot + 2 * w2 + x + 2 * s + t)) (R := 2 * x * R0 + 2 * a * w2 + 2 * hF * (r + W) + hF * (3 * r)) (succ_le_succ_p (zero_le_p 1)) hrev_id ?_ ?_
    · let e : Nat -> Nat | 0 => r | 1 => hF | 2 => def_t | 3 => dtot | 4 => w2 | 5 => x | 6 => s | _ => t
      have hL : 2 * (r * hF) + 2 * def_t + hF * (2 * hF + 2 * dtot + 2 * w2 + x + 2 * s + t) =
                hF * (2 * hF + 2 * r + 2 * dtot + 2 * w2 + x + 2 * s + t) + 2 * def_t :=
        pexpr_eq_of_norm e (2 * (pv 0 * pv 1) + 2 * pv 2 + pv 1 * (2 * pv 1 + 2 * pv 3 + 2 * pv 4 + pv 5 + 2 * pv 6 + pv 7))
          (pv 1 * (2 * pv 1 + 2 * pv 0 + 2 * pv 3 + 2 * pv 4 + pv 5 + 2 * pv 6 + pv 7) + 2 * pv 2) rfl
      have hR : 2 * (W * (hZ + wG)) + (2 * x * R0 + 2 * a * w2 + 2 * hF * (r + W) + hF * (3 * r)) =
                2 * (W * (hZ + wG)) + 2 * x * R0 + 2 * a * w2 + 2 * hF * (r + W) + hF * (3 * r) := by
        let e2 : Nat -> Nat | 0 => 2 * (W * (hZ + wG)) | 1 => 2 * x * R0 | 2 => 2 * a * w2 | 3 => 2 * hF * (r + W) | _ => hF * (3 * r)
        exact pexpr_eq_of_norm e2 (pv 0 + (pv 1 + pv 2 + pv 3 + pv 4)) (pv 0 + pv 1 + pv 2 + pv 3 + pv 4) rfl
      rw [hL, hR]; exact hp
    · have hadd := add_le_add_left_p (2 * x * R0 + 2 * a * w2) (add_le_add_p (mul_le_mul_left_p 2 hsb) htop_cedm)
      let sb := sharedBasisClampedSum (r + W) (dtot + w2) hF
      let e : Nat -> Nat | 0 => x * R0 | 1 => a * w2 | 2 => hF | 3 => r + W | 4 => 3 * r | 5 => sb | 6 => dtot | 7 => w2 | 8 => phi_top | 9 => x | 10 => s | _ => t
      have hL : 2 * x * R0 + 2 * a * w2 + 2 * hF * (r + W) + hF * (3 * r) = (2 * x * R0 + 2 * a * w2) + (2 * (hF * (r + W)) + hF * (3 * r)) := by
        let e2 : Nat -> Nat | 0 => 2 * x * R0 | 1 => 2 * a * w2 | 2 => hF | 3 => r + W | _ => hF * (3 * r)
        exact pexpr_eq_of_norm e2 (pv 0 + pv 1 + 2 * pv 2 * pv 3 + pv 4) ((pv 0 + pv 1) + (2 * (pv 2 * pv 3) + pv 4)) rfl
      have hR : (2 * x * R0 + 2 * a * w2) + (2 * (sb + hF * (hF + (dtot + w2))) + (2 * phi_top + hF * (x + 2 * s + t))) =
                2 * (x * R0 + a * w2 + sb + phi_top) + hF * (2 * hF + 2 * dtot + 2 * w2 + x + 2 * s + t) := by
        rw [mul_assoc_p 2 x R0, mul_assoc_p 2 a w2]
        exact pexpr_eq_of_norm e
          ((2 * pv 0 + 2 * pv 1) + (2 * (pv 5 + pv 2 * (pv 2 + (pv 6 + pv 7))) + (2 * pv 8 + pv 2 * (pv 9 + 2 * pv 10 + pv 11))))
          (2 * (pv 0 + pv 1 + pv 5 + pv 8) + pv 2 * (2 * pv 2 + 2 * pv 6 + 2 * pv 7 + pv 9 + 2 * pv 10 + pv 11)) rfl
      rw [hL]; exact Nat.le_trans hadd (by rw [hR]; exact add_le_add_right_p (mul_le_mul_left_p 2 hPhi_P1A) _)
  -- (4) P1_B_edm_ok
  have h4 : P1_B_edm_ok r s hF hZ W wG x t def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper) := by
    intro hp; unfold P1_B_edm_ok at hp
    cases exists_add_of_le_p ht_s with
    | intro dst hdst =>
        have hst : s - t = dst := by rw [← hdst, Nat.add_comm t dst, add_sub_cancel_p]
        rw [hst] at hPhi_P1B
        refine Internal.rev_abel_lift (k := 2) (L := 2 * x * t + (t + hF) * (x + 2 * s + t)) (R := 2 * x * s + (t + hF) * (3 * r)) (succ_le_succ_p (zero_le_p 1)) hrev_id ?_ ?_
        · let t3 := 2 * x * t; let t4 := (t + hF) * (x + 2 * s + t); let t5 := 2 * (W * (hZ + wG)); let t6 := 2 * x * s; let t7 := (t + hF) * (3 * r)
          let e : Nat -> Nat | 0 => r | 1 => hF | 2 => def_t | 3 => t3 | 4 => t4 | 5 => t5 | 6 => t6 | _ => t7
          have hL : 2 * (r * hF) + 2 * def_t + (t3 + t4) = t3 + t4 + 2 * hF * r + 2 * def_t :=
            pexpr_eq_of_norm e (2 * (pv 0 * pv 1) + 2 * pv 2 + (pv 3 + pv 4)) (pv 3 + pv 4 + 2 * pv 1 * pv 0 + 2 * pv 2) rfl
          have hR : t5 + (t6 + t7) = t5 + t6 + t7 := by rw [Nat.add_assoc]
          change 2 * (r * hF) + 2 * def_t + (t3 + t4) <= t5 + (t6 + t7)
          rw [hL, hR]; exact hp
        · have hadd := add_le_add_right_p hPhi_P1B (2 * x * t)
          let t3 := (t + hF) * (3 * r); let t5 := (t + hF) * (x + 2 * s + t)
          let e : Nat -> Nat | 0 => x | 1 => t | 2 => dst | 3 => t3 | 4 => Phi_F | _ => t5
          have hL : 2 * x * s + t3 = (2 * x * dst + t3) + 2 * x * t := by
            rw [← hdst]; exact pexpr_eq_of_norm e (2 * pv 0 * (pv 1 + pv 2) + pv 3) ((2 * pv 0 * pv 2 + pv 3) + 2 * pv 0 * pv 1) rfl
          have hR : (2 * Phi_F + t5) + 2 * x * t = 2 * Phi_F + (2 * x * t + t5) :=
            pexpr_eq_of_norm e ((2 * pv 4 + pv 5) + 2 * pv 0 * pv 1) (2 * pv 4 + (2 * pv 0 * pv 1 + pv 5)) rfl
          change 2 * x * s + t3 <= 2 * Phi_F + (2 * x * t + t5)
          rw [hL, ← hR]; exact hadd
  -- (5) P2_bb_ok
  have h5 : P2_bb_ok r s hF hZ W wG x w2 dtot YZ AY def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper) := by
    intro hp; unfold P2_bb_ok at hp
    cases exists_add_of_le_p hYZ_s with
    | intro dsy hdsy =>
        have hsY : s - YZ = dsy := by rw [← hdsy, Nat.add_comm YZ dsy, add_sub_cancel_p]
        rw [hsY] at hPhi_P2
        refine Internal.rev_abel_lift (k := 2) (L := 2 * (x * YZ + YZ * AY + (YZ + hF) * (dtot + w2))) (R := 2 * (x * s + (YZ + hF) * (r + W))) (succ_le_succ_p (zero_le_p 1)) hrev_id ?_ ?_
        · have hm := mul_le_mul_left_p 2 hp
          let t3 := x * YZ; let t4 := YZ * AY; let t5 := (YZ + hF) * (dtot + w2); let t6 := W * (hZ + wG); let t7 := x * s; let t8 := (YZ + hF) * (r + W)
          let e : Nat -> Nat | 0 => r | 1 => hF | 2 => def_t | 3 => t3 | 4 => t4 | 5 => t5 | 6 => t6 | 7 => t7 | _ => t8
          have hL : 2 * (r * hF) + 2 * def_t + 2 * (t3 + t4 + t5) = 2 * (t3 + t4 + def_t + hF * r + t5) :=
            pexpr_eq_of_norm e (2 * (pv 0 * pv 1) + 2 * pv 2 + 2 * (pv 3 + pv 4 + pv 5)) (2 * (pv 3 + pv 4 + pv 2 + pv 1 * pv 0 + pv 5)) rfl
          have hR : 2 * t6 + 2 * (t7 + t8) = 2 * (t6 + t7 + t8) :=
            pexpr_eq_of_norm e (2 * pv 6 + 2 * (pv 7 + pv 8)) (2 * (pv 6 + pv 7 + pv 8)) rfl
          change 2 * (r * hF) + 2 * def_t + 2 * (t3 + t4 + t5) <= 2 * t6 + 2 * (t7 + t8)
          rw [hL, hR]; exact hm
        · have hadd := add_le_add_left_p (2 * (dsy * x + x * YZ)) (add_le_add_p hys (mul_le_mul_left_p 2 htop_b))
          let yv := discreteYStarClampedSum x (r + W) (dtot + w2) 0 cs
          let e : Nat -> Nat | 0 => dsy | 1 => x | 2 => YZ | 3 => r + W | 4 => hF | 5 => yv | 6 => AY | 7 => dtot + w2 | _ => phi_top
          have hL : 2 * (x * s + (YZ + hF) * (r + W)) = 2 * (dsy * x + x * YZ) + (2 * YZ * (r + W) + 2 * (hF * (r + W))) := by
            rw [← hdsy]; exact pexpr_eq_of_norm e (2 * (pv 1 * (pv 2 + pv 0) + (pv 2 + pv 4) * pv 3)) (2 * (pv 0 * pv 1 + pv 1 * pv 2) + (2 * pv 2 * pv 3 + 2 * (pv 4 * pv 3))) rfl
          have hR : 2 * (dsy * x + x * YZ) + ((2 * yv + 2 * YZ * (AY + (dtot + w2))) + 2 * (phi_top + hF * (dtot + w2))) =
                    2 * (dsy * x + yv + phi_top) + 2 * (x * YZ + YZ * AY + (YZ + hF) * (dtot + w2)) :=
            pexpr_eq_of_norm e
              (2 * (pv 0 * pv 1 + pv 1 * pv 2) + ((2 * pv 5 + 2 * pv 2 * (pv 6 + pv 7)) + 2 * (pv 8 + pv 4 * pv 7)))
              (2 * (pv 0 * pv 1 + pv 5 + pv 8) + 2 * (pv 1 * pv 2 + pv 2 * pv 6 + (pv 2 + pv 4) * pv 7)) rfl
          rw [hL]; exact Nat.le_trans hadd (by rw [hR]; exact add_le_add_right_p (mul_le_mul_left_p 2 hPhi_P2) _)
  -- (6) P2_bc_ed_ok
  have h6 : P2_bc_ed_ok r s hF hZ W wG x w2 t dtot z def_ef YZ AY def_t -> 2 * r * r + dU * dU <= B0 + (Phi_F + Phi_upper) := by
    intro hp; unfold P2_bc_ed_ok at hp
    cases exists_add_of_le_p hYZ_s with
    | intro dsy hdsy =>
        have hsY : s - YZ = dsy := by rw [← hdsy, Nat.add_comm YZ dsy, add_sub_cancel_p]
        rw [hsY] at hPhi_P2
        refine Internal.rev_abel_lift (k := 2) (L := 2 * (x * YZ + YZ * AY + YZ * (dtot + w2) + hF * (z + s + def_ef + t))) (R := 2 * (x * s + YZ * (r + W) + hF * (2 * r))) (succ_le_succ_p (zero_le_p 1)) hrev_id ?_ ?_
        · have hm := mul_le_mul_left_p 2 hp
          let t3 := x * YZ; let t4 := YZ * AY; let t5 := YZ * (dtot + w2); let t6 := hF * (z + s + def_ef + t); let t7 := W * (hZ + wG); let t8 := x * s; let t9 := YZ * (r + W); let t10 := hF * (2 * r)
          let e : Nat -> Nat | 0 => r | 1 => hF | 2 => def_t | 3 => t3 | 4 => t4 | 5 => t5 | 6 => t6 | 7 => t7 | 8 => t8 | 9 => t9 | _ => t10
          have hL : 2 * (r * hF) + 2 * def_t + 2 * (t3 + t4 + t5 + t6) = 2 * (t3 + t4 + def_t + hF * r + t5 + t6) :=
            pexpr_eq_of_norm e (2 * (pv 0 * pv 1) + 2 * pv 2 + 2 * (pv 3 + pv 4 + pv 5 + pv 6)) (2 * (pv 3 + pv 4 + pv 2 + pv 1 * pv 0 + pv 5 + pv 6)) rfl
          have hR : 2 * t7 + 2 * (t8 + t9 + t10) = 2 * (t7 + t8 + t9 + t10) :=
            pexpr_eq_of_norm e (2 * pv 7 + 2 * (pv 8 + pv 9 + pv 10)) (2 * (pv 7 + pv 8 + pv 9 + pv 10)) rfl
          change 2 * (r * hF) + 2 * def_t + 2 * (t3 + t4 + t5 + t6) <= 2 * t7 + 2 * (t8 + t9 + t10)
          rw [hL, hR]; exact hm
        · have hadd := add_le_add_left_p (2 * (dsy * x + x * YZ)) (add_le_add_p hys (mul_le_mul_left_p 2 htop_ced))
          let t4 := hF * (2 * r); let yv := discreteYStarClampedSum x (r + W) (dtot + w2) 0 cs; let t9 := hF * (z + s + def_ef + t)
          let e : Nat -> Nat | 0 => dsy | 1 => x | 2 => YZ | 3 => r + W | 4 => t4 | 5 => yv | 6 => AY | 7 => dtot + w2 | 8 => phi_top | _ => t9
          have hL : 2 * (x * s + YZ * (r + W) + t4) = 2 * (dsy * x + x * YZ) + (2 * YZ * (r + W) + 2 * t4) := by
            rw [← hdsy]; exact pexpr_eq_of_norm e (2 * (pv 1 * (pv 2 + pv 0) + pv 2 * pv 3 + pv 4)) (2 * (pv 0 * pv 1 + pv 1 * pv 2) + (2 * pv 2 * pv 3 + 2 * pv 4)) rfl
          have hR : 2 * (dsy * x + x * YZ) + ((2 * yv + 2 * YZ * (AY + (dtot + w2))) + 2 * (phi_top + t9)) =
                    2 * (dsy * x + yv + phi_top) + 2 * (x * YZ + YZ * AY + YZ * (dtot + w2) + t9) :=
            pexpr_eq_of_norm e
              (2 * (pv 0 * pv 1 + pv 1 * pv 2) + ((2 * pv 5 + 2 * pv 2 * (pv 6 + pv 7)) + 2 * (pv 8 + pv 9)))
              (2 * (pv 0 * pv 1 + pv 5 + pv 8) + 2 * (pv 1 * pv 2 + pv 2 * pv 6 + pv 2 * pv 7 + pv 9)) rfl
          change 2 * (x * s + YZ * (r + W) + t4) <= 2 * Phi_F + 2 * (x * YZ + YZ * AY + YZ * (dtot + w2) + t9)
          rw [hL]; exact Nat.le_trans hadd (by rw [hR]; exact add_le_add_right_p (mul_le_mul_left_p 2 hPhi_P2) _)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end TrevIuEffectiveQuarterTower
