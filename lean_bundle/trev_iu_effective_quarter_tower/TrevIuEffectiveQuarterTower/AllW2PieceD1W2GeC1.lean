-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Theorems 18-19):
-- Piece D1 Case II (`w_2 >= hF`) + Complete Unified Piece D1 Case II Closure (`ALL w_2 >= 0`).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceD1C1At3
import TrevIuEffectiveQuarterTower.AllW2PieceD1W2Le

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def c1_YZ : PExpr := pv 0 + pv 1
private def c1_hZ : PExpr := c1_YZ + pv 2

private theorem d1_c1_w_eq_hZ_4 : polyLe
    (normExpr (c1_YZ * pv 0 * (3 * c1_hZ + pv 0) + c1_hZ * (2 * c1_YZ * c1_hZ + pv 0 * c1_hZ) + c1_YZ * pv 2 * (4 * c1_YZ)))
    (normExpr (c1_YZ * pv 0 * (2 * pv 0 + 2 * (4 * c1_hZ)) + c1_hZ * (c1_YZ * (4 * c1_hZ) + 2 * pv 0 * c1_YZ))) = true := rfl

private theorem d1_c1_ge_YZ_4_sos : polyLe
    (normExpr (2 * (c1_YZ * pv 0 * (3 * c1_hZ + pv 0) + (c1_YZ + pv 3) * (2 * c1_YZ * c1_hZ + pv 0 * c1_hZ) + c1_YZ * pv 2 * (4 * c1_YZ)) + 4 * pv 0 * c1_YZ * (pv 0 + (c1_YZ + pv 3)) + pv 1 * (pv 2 * pv 2 + pv 1 * pv 1)))
    (normExpr (2 * (c1_YZ * pv 0 * (2 * pv 0 + 2 * (4 * c1_hZ)) + (c1_YZ + pv 3) * (c1_YZ * (4 * c1_hZ) + 2 * pv 0 * c1_YZ)) + pv 1 * (c1_hZ * c1_hZ) + pv 1 * (2 * pv 2 * pv 1))) = true := rfl

private theorem d1_c1_ge_YZ_3_sos : polyLe
    (normExpr (c1_YZ * pv 0 * (3 * c1_hZ + pv 0) + (c1_YZ + pv 3) * (2 * c1_YZ * c1_hZ + pv 0 * c1_hZ) + c1_YZ * pv 2 * (3 * c1_hZ) + c1_YZ * (pv 2 * pv 2 + pv 1 * pv 1)))
    (normExpr (c1_YZ * pv 0 * (2 * pv 0 + 2 * (3 * c1_hZ)) + (c1_YZ + pv 3) * (c1_YZ * (3 * c1_hZ) + 2 * pv 0 * c1_YZ) + 4 * c1_YZ * pv 2 * pv 2 + c1_YZ * (2 * pv 2 * pv 1))) = true := rfl

private theorem am_gm_d1 (a b : Nat) : 2 * a * b <= a * a + b * b := by
  cases Nat.le_total a b with
  | inl h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => a | _ => d; exact pexpr_le_of_norm e (2 * pv 0 * (pv 0 + pv 1)) (pv 0 * pv 0 + (pv 0 + pv 1) * (pv 0 + pv 1)) rfl
  | inr h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => b | _ => d; exact pexpr_le_of_norm e (2 * (pv 0 + pv 1) * pv 0) ((pv 0 + pv 1) * (pv 0 + pv 1) + pv 0 * pv 0) rfl

/-- Generic Case 1 (`hZ*dB <= Delta3*YZ`) & `k0 = 3` (`dB + 4*dg <= Delta3`) elimination for `base + YZ*(dg*dB) <= YZ*hF*(2*hF + 2*Delta3) + w*(YZ*Delta3 + 2*hF*YZ)`. -/
private theorem d1_m2_c1_elim
    {hF hZ w YZ dg AY dB Delta3 base : Nat}
    (hhZ : 1 <= hZ) (hdg : YZ + dg = hZ)
    (hc1 : hZ * (AY + dB) <= Delta3 * YZ)
    (hk3 : (3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ (AY + dB) + 4 * hZ <= 4 * YZ + Delta3) ∨ 4 * hZ <= Delta3)
    (hdd_ok : YZ * dg <= (2 * hF + w) * hZ)
    (h4 : base + YZ * dg * (4 * YZ) <= YZ * hF * (2 * hF + 2 * (4 * hZ)) + w * (YZ * (4 * hZ) + 2 * hF * YZ))
    (h3 : base + YZ * dg * (3 * hZ) <= YZ * hF * (2 * hF + 2 * (3 * hZ)) + w * (YZ * (3 * hZ) + 2 * hF * YZ) + 4 * YZ * dg * dg) :
    base + YZ * (dg * dB) <= YZ * hF * (2 * hF + 2 * Delta3) + w * (YZ * Delta3 + 2 * hF * YZ) := by
  have hdB_c1 : hZ * dB <= Delta3 * YZ := Nat.le_trans (mul_le_mul_left_p hZ (le_add_left_p AY dB)) hc1
  cases hk3 with
  | inr h4hZ =>
      cases exists_add_of_le_p h4hZ with
      | intro dd hdd =>
          apply le_of_mul_le_mul_left_p hhZ
          have h1 : hZ * (base + YZ * (dg * dB)) <= hZ * base + YZ * dg * (Delta3 * YZ) := by
            have hA := add_le_add_left_p (hZ * base) (mul_le_mul_left_p (YZ * dg) hdB_c1)
            let e : Nat -> Nat | 0 => hZ | 1 => base | 2 => YZ | 3 => dg | _ => dB
            have hL : hZ * (base + YZ * (dg * dB)) = hZ * base + YZ * dg * (hZ * dB) := pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2 * (pv 3 * pv 4))) (pv 0 * pv 1 + pv 2 * pv 3 * (pv 0 * pv 4)) rfl
            rw [hL]; exact hA
          refine Nat.le_trans h1 ?_; rw [← hdd]
          have hdd_m : YZ * dg * (dd * YZ) <= hZ * (YZ * (2 * hF + w) * dd) := by
            have hM := mul_le_mul_right_p (mul_le_mul_right_p hdd_ok YZ) dd
            let e : Nat -> Nat | 0 => YZ | 1 => dg | 2 => dd | 3 => hF | 4 => w | _ => hZ
            have hL : YZ * dg * (dd * YZ) = YZ * dg * YZ * dd := pexpr_eq_of_norm e (pv 0 * pv 1 * (pv 2 * pv 0)) (pv 0 * pv 1 * pv 0 * pv 2) rfl
            have hR : (2 * hF + w) * hZ * YZ * dd = hZ * (YZ * (2 * hF + w) * dd) := pexpr_eq_of_norm e ((2 * pv 3 + pv 4) * pv 5 * pv 0 * pv 2) (pv 5 * (pv 0 * (2 * pv 3 + pv 4) * pv 2)) rfl
            rw [hL, ← hR]; exact hM
          have hadd := add_le_add_p (mul_le_mul_left_p hZ h4) hdd_m
          let e : Nat -> Nat | 0 => hZ | 1 => base | 2 => YZ | 3 => dg | 4 => dd | 5 => hF | _ => w
          have hL : hZ * base + YZ * dg * ((4 * hZ + dd) * YZ) = hZ * (base + YZ * dg * (4 * YZ)) + YZ * dg * (dd * YZ) :=
            pexpr_eq_of_norm e (pv 0 * pv 1 + pv 2 * pv 3 * ((4 * pv 0 + pv 4) * pv 2)) (pv 0 * (pv 1 + pv 2 * pv 3 * (4 * pv 2)) + pv 2 * pv 3 * (pv 4 * pv 2)) rfl
          have hR : hZ * (YZ * hF * (2 * hF + 2 * (4 * hZ)) + w * (YZ * (4 * hZ) + 2 * hF * YZ)) + hZ * (YZ * (2 * hF + w) * dd) =
                    hZ * (YZ * hF * (2 * hF + 2 * (4 * hZ + dd)) + w * (YZ * (4 * hZ + dd) + 2 * hF * YZ)) :=
            pexpr_eq_of_norm e (pv 0 * (pv 2 * pv 5 * (2 * pv 5 + 2 * (4 * pv 0)) + pv 6 * (pv 2 * (4 * pv 0) + 2 * pv 5 * pv 2)) + pv 0 * (pv 2 * (2 * pv 5 + pv 6) * pv 4))
              (pv 0 * (pv 2 * pv 5 * (2 * pv 5 + 2 * (4 * pv 0 + pv 4)) + pv 6 * (pv 2 * (4 * pv 0 + pv 4) + 2 * pv 5 * pv 2))) rfl
          rw [hL, ← hR]; exact hadd
  | inl hk =>
      have hdB_k3 : dB + 4 * dg <= Delta3 := by
        have h1 : dB + 4 * hZ <= 4 * YZ + Delta3 := Nat.le_trans (add_le_add_right_p (le_add_left_p AY dB) (4 * hZ)) hk.2.2
        apply le_of_add_le_add_left_p (c := 4 * YZ)
        have hL : 4 * YZ + (dB + 4 * dg) = dB + 4 * hZ := by rw [← hdg]; let e : Nat -> Nat | 0 => YZ | 1 => dB | _ => dg; exact pexpr_eq_of_norm e (4 * pv 0 + (pv 1 + 4 * pv 2)) (pv 1 + 4 * (pv 0 + pv 2)) rfl
        rw [hL]; exact h1
      apply le_of_add_le_add_right_p (c := 4 * YZ * dg * dg)
      have h1 : base + YZ * (dg * dB) + 4 * YZ * dg * dg <= base + YZ * dg * Delta3 := by
        have hL : base + YZ * (dg * dB) + 4 * YZ * dg * dg = base + YZ * dg * (dB + 4 * dg) := by
          let e : Nat -> Nat | 0 => base | 1 => YZ | 2 => dg | _ => dB
          exact pexpr_eq_of_norm e (pv 0 + pv 1 * (pv 2 * pv 3) + 4 * pv 1 * pv 2 * pv 2) (pv 0 + pv 1 * pv 2 * (pv 3 + 4 * pv 2)) rfl
        rw [hL]; exact add_le_add_left_p base (mul_le_mul_left_p (YZ * dg) hdB_k3)
      refine Nat.le_trans h1 ?_
      have h4_k3 : base + YZ * dg * (4 * hZ) <= YZ * hF * (2 * hF + 2 * (4 * hZ)) + w * (YZ * (4 * hZ) + 2 * hF * YZ) + 4 * YZ * dg * dg := by
        have hE : YZ * dg * (4 * hZ) = YZ * dg * (4 * YZ) + 4 * YZ * dg * dg := by rw [← hdg]; let e : Nat -> Nat | 0 => YZ | _ => dg; exact pexpr_eq_of_norm e (pv 0 * pv 1 * (4 * (pv 0 + pv 1))) (pv 0 * pv 1 * (4 * pv 0) + 4 * pv 0 * pv 1 * pv 1) rfl
        rw [hE, ← Nat.add_assoc]; exact add_le_add_right_p h4 (4 * YZ * dg * dg)
      cases exists_add_of_le_p hk.1 with
      | intro d1 hd1 =>
        cases exists_add_of_le_p hk.2.1 with
        | intro d2 hd2 =>
            have hsum : 3 * hZ + (d1 + d2) = 4 * hZ := by rw [← Nat.add_assoc, hd1, hd2]
            have hL : ∀ (u : Nat), base + YZ * dg * (3 * hZ + u) = (base + YZ * dg * (3 * hZ)) + (YZ * dg) * u := fun u => by
              let e : Nat -> Nat | 0 => base | 1 => YZ * dg | 2 => 3 * hZ | _ => u; exact pexpr_eq_of_norm e (pv 0 + pv 1 * (pv 2 + pv 3)) ((pv 0 + pv 1 * pv 2) + pv 1 * pv 3) rfl
            have hR : ∀ (u : Nat), YZ * hF * (2 * hF + 2 * (3 * hZ + u)) + w * (YZ * (3 * hZ + u) + 2 * hF * YZ) + 4 * YZ * dg * dg =
                      (YZ * hF * (2 * hF + 2 * (3 * hZ)) + w * (YZ * (3 * hZ) + 2 * hF * YZ) + 4 * YZ * dg * dg) + (YZ * (2 * hF + w)) * u := fun u => by
              let e : Nat -> Nat | 0 => YZ | 1 => hF | 2 => hZ | 3 => u | 4 => w | _ => 4 * YZ * dg * dg
              exact pexpr_eq_of_norm e (pv 0 * pv 1 * (2 * pv 1 + 2 * (3 * pv 2 + pv 3)) + pv 4 * (pv 0 * (3 * pv 2 + pv 3) + 2 * pv 1 * pv 0) + pv 5)
                ((pv 0 * pv 1 * (2 * pv 1 + 2 * (3 * pv 2)) + pv 4 * (pv 0 * (3 * pv 2) + 2 * pv 1 * pv 0) + pv 5) + (pv 0 * (2 * pv 1 + pv 4)) * pv 3) rfl
            have h4_end : (base + YZ * dg * (3 * hZ)) + (YZ * dg) * (d1 + d2) <= (YZ * hF * (2 * hF + 2 * (3 * hZ)) + w * (YZ * (3 * hZ) + 2 * hF * YZ) + 4 * YZ * dg * dg) + (YZ * (2 * hF + w)) * (d1 + d2) := by
              rw [← hL (d1 + d2), ← hR (d1 + d2), hsum]; exact h4_k3
            rw [← hd1, hL d1, hR d1]; exact affine_le_of_endpoints_p (le_add_right_p d1 d2) h3 h4_end

/-- Theorem 18 (Piece D1 Case II `w_2 >= hF` Complete Closure, with `P3_b` Guard Complement):
    Proves `P1_Ac_ed_ok` unconditionally for ALL `w_2 >= hF`. -/
theorem all_w2_pieceD1_caseII_w2_ge_hF
    (r s hF hZ W wG x w2 dw2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t : Nat)
    (hhF : 1 <= hF) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s)
    (hw : hF + dw2 = w2) (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ) (h3hZ : 3 * hZ <= Delta3)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) (ht : t <= hF + hZ)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdB_le : dB <= dtot) (hdef : def_t <= YZ * dtot + dg * dB)
    (hD1 : (hZ * (AY + dB) <= Delta3 * YZ) ∨ (2 * YZ <= hZ ∧ 4 * hZ <= Delta3 ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ))
    (hk3 : (3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ (AY + dB) + 4 * hZ <= 4 * YZ + Delta3) ∨ 4 * hZ <= Delta3)
    (hside2 : YZ * Delta3 + 2 * hF * YZ + dy * dtot <= YZ * (a + x) + 2 * YZ * hZ + hF * hZ)
    (hcII : dy * dtot <= (YZ + hF) * w2) (hp3b_c : hZ * hZ <= 2 * hF * (dtot + w2)) :
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t := by
  refine p1_Ac_ed_exact_reduction hr hs hz hdz hef hD3 hdef_ef ha ?_
  have hhZ : 1 <= hZ := Nat.le_trans hhF (by rw [← hdg, ← hYZ_F, Nat.add_assoc]; exact le_add_right_p hF (dy + dg))
  have hB := (monster_and_R0_a_2x_identities r s hF hZ W x w2 R0 dtot z z2 dz c_ef ef Np def_ef a Delta3 hr hs hz hdz hef hD3 hdef_ef ha).2
  have h1B : 2 * Delta3 + 3 * dtot <= R0 + a + 2 * x + 3 * hZ := by rw [hB]; let e : Nat -> Nat | 0 => 2 * Delta3 + 3 * dtot | 1 => 2 * dz | _ => def_ef; exact pexpr_le_of_norm e (pv 0) (pv 0 + pv 1 + pv 2) rfl
  have hred_to : (hF * (2 * hZ + 2 * x + t) + def_t <= x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3)) ->
      hF * (a + 2 * hZ + 2 * x + t) + def_t <= W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) := fun h => by
    have h1 := add_le_add_left_p (hF * a) h
    have hL : hF * (a + 2 * hZ + 2 * x + t) + def_t = hF * a + (hF * (2 * hZ + 2 * x + t) + def_t) := by
      let e : Nat -> Nat | 0 => hF | 1 => a | 2 => 2 * hZ | 3 => 2 * x | 4 => t | _ => def_t
      exact pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2 + pv 3 + pv 4) + pv 5) (pv 0 * pv 1 + (pv 0 * (pv 2 + pv 3 + pv 4) + pv 5)) rfl
    have hR : hF * a + (x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3)) <=
              W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) := by
      rw [← hw]; let e : Nat -> Nat | 0 => hF | 1 => a | 2 => x * R0 | 3 => dw2 | 4 => dtot | 5 => Delta3 | 6 => W * (hZ + wG) | 7 => W | _ => dz
      exact pexpr_le_of_norm e (pv 0 * pv 1 + (pv 2 + pv 3 * pv 1 + pv 0 * (2 * pv 0 + pv 4 + 2 * pv 5)))
        (pv 6 + pv 2 + pv 1 * (pv 0 + pv 3) + pv 0 * (2 * pv 0 + 3 * pv 7 + pv 4 + 2 * pv 8 + 2 * pv 5)) rfl
    rw [hL]; exact Nat.le_trans h1 hR
  apply hred_to
  -- Split on `hZ <= dw2` (`w = hZ`) vs `dw2 <= hZ` (`w = dw2`), then `R0 <= 2*hF + w` vs `2*hF + w <= R0`!
  have hP3b : dy * (hZ * hZ) <= 4 * hF * YZ * w2 := pieceD_p3b_compl_D1 hYZ_F hp3b_c hcII
  have hM2_all : ((hZ <= dw2 ∧ 2 * hF + hZ <= R0) ∨ (dw2 <= hZ ∧ 2 * hF + dw2 <= R0)) ->
      hF * (2 * hZ + 2 * x + t) + def_t <= x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3) := fun hR0_min => by
    cases hD1 with
    | inr hc2 =>
        exact pieceD1_m2_case2_core hhF hw hYZ_F hdg ht hdef ⟨hc2.1, hc2.2.2.1, hc2.2.2.2⟩ hside2 hcII hp3b_c hR0_min
    | inl hc1 =>
        cases hR0_min with
        | inl hbig =>
            have hYZ_hZ : YZ <= hZ := by rw [← hdg]; exact le_add_right_p YZ dg
            refine pieceD1_m2_lift_ge hhF hbig.1 hbig.2 hYZ_F ht hdef hside2 hYZ_hZ ?_
            refine d1_m2_c1_elim hhZ hdg hc1 hk3 (mul_le_mul_p (Nat.le_trans hYZ_hZ (le_add_left_p (2 * hF) hZ)) (by rw [← hdg]; exact le_add_left_p YZ dg)) ?_ ?_
            · rw [← hdg, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_le_of_norm e _ _ d1_c1_w_eq_hZ_4
            · apply le_of_add_le_add_right_p (c := YZ * (dg * dg + dy * dy))
              have hstep : YZ * hF * (3 * hZ + hF) + hZ * (2 * YZ * hZ + hF * hZ) + YZ * dg * (3 * hZ) + YZ * (dg * dg + dy * dy) <=
                           YZ * hF * (2 * hF + 2 * (3 * hZ)) + hZ * (YZ * (3 * hZ) + 2 * hF * YZ) + 4 * YZ * dg * dg + YZ * (2 * dg * dy) := by
                rw [← hdg, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dg | _ => dg; exact pexpr_le_of_norm e _ _ d1_c1_ge_YZ_3_sos
              exact Nat.le_trans hstep (add_le_add_left_p _ (mul_le_mul_left_p YZ (am_gm_d1 dg dy)))
        | inr hsm =>
            cases Nat.le_total YZ dw2 with
            | inl hYZ_dw2 =>
                cases exists_add_of_le_p hYZ_dw2 with
                | intro q hq =>
                    refine pieceD1_m2_lift_ge hhF Nat.le.refl hsm.2 hYZ_F ht hdef hside2 hYZ_dw2 ?_
                    refine d1_m2_c1_elim hhZ hdg hc1 hk3 (mul_le_mul_p (Nat.le_trans hYZ_dw2 (le_add_left_p (2 * hF) dw2)) (by rw [← hdg]; exact le_add_left_p YZ dg)) ?_ ?_
                    · apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1))
                      apply le_of_add_le_add_right_p (c := 4 * hF * YZ * w2 + dy * (dg * dg + dy * dy))
                      have hstep : 2 * (YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + YZ * dg * (4 * YZ)) + 4 * hF * YZ * w2 + dy * (dg * dg + dy * dy) <=
                                   2 * (YZ * hF * (2 * hF + 2 * (4 * hZ)) + dw2 * (YZ * (4 * hZ) + 2 * hF * YZ)) + dy * (hZ * hZ) + dy * (2 * dg * dy) := by
                        rw [← hw, ← hq, ← hdg, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dg | _ => q; exact pexpr_le_of_norm e _ _ d1_c1_ge_YZ_4_sos
                      have hadd := add_le_add_p hP3b (mul_le_mul_left_p dy (am_gm_d1 dg dy))
                      rw [← Nat.add_assoc]; refine Nat.le_trans hstep (by rw [Nat.add_assoc]; exact add_le_add_left_p _ hadd)
                    · apply le_of_add_le_add_right_p (c := YZ * (dg * dg + dy * dy))
                      have hstep : YZ * hF * (3 * hZ + hF) + dw2 * (2 * YZ * hZ + hF * hZ) + YZ * dg * (3 * hZ) + YZ * (dg * dg + dy * dy) <=
                                   YZ * hF * (2 * hF + 2 * (3 * hZ)) + dw2 * (YZ * (3 * hZ) + 2 * hF * YZ) + 4 * YZ * dg * dg + YZ * (2 * dg * dy) := by
                        rw [← hq, ← hdg, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dg | _ => q; exact pexpr_le_of_norm e _ _ d1_c1_ge_YZ_3_sos
                      exact Nat.le_trans hstep (add_le_add_left_p _ (mul_le_mul_left_p YZ (am_gm_d1 dg dy)))
            | inr hdw2_YZ =>
                cases exists_add_of_le_p hdw2_YZ with
                | intro q hq =>
                    refine pieceD1_m2_lift_le hhF hq hsm.2 hYZ_F ht hdef hside2 hcII ?_
                    exact d1_m2_c1_elim hhZ hdg hc1 hk3 (pieceD1_c1_dd_nonneg hhF hw hYZ_F hdg hP3b)
                      (pieceD1_c1_le_at4 hhF hw hq hYZ_F hdg hP3b) (pieceD1_c1_le_at3 hhF hw hq hYZ_F hdg hP3b)
  cases Nat.le_total hZ dw2 with
  | inl hhZ_dw2 =>
      cases Nat.le_total R0 (2 * hF + hZ) with
      | inl hR0_le =>
          have hzd : dy + dg <= 3 * hZ := by rw [← hdg, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_le_of_norm e (pv 1 + pv 2) (3 * ((pv 0 + pv 1) + pv 2)) rfl
          exact pieceD_m1_zero_dtot hhZ_dw2 Nat.le.refl hR0_le hYZ_F hdg h3hZ h2xt ht hdB_le hdef h1B hzd
      | inr hR0_ge => exact hM2_all (Or.inl ⟨hhZ_dw2, hR0_ge⟩)
  | inr hdw2_hZ =>
      cases Nat.le_total R0 (2 * hF + dw2) with
      | inl hR0_le => exact pieceD1_miracle1_core hhF hs hs2Z hw hYZ_F hdg h3hZ h2xt ht hdB_le hdef hD1 hk3 hcII h1B hdw2_hZ hR0_le
      | inr hR0_ge => exact hM2_all (Or.inr ⟨hdw2_hZ, hR0_ge⟩)

/-- Theorem 19 (Complete Unified Piece D1 Case II Closure, ALL `w_2 >= 0`). -/
theorem all_w2_pieceD1_caseII_complete
    (r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t : Nat)
    (hhF : 1 <= hF) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s)
    (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ) (h3hZ : 3 * hZ <= Delta3)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) (ht : t <= hF + hZ)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdB_le : dB <= dtot) (hdef : def_t <= YZ * dtot + dg * dB)
    (hD1 : (hZ * (AY + dB) <= Delta3 * YZ) ∨ (2 * YZ <= hZ ∧ 4 * hZ <= Delta3 ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ))
    (hk3 : (3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ (AY + dB) + 4 * hZ <= 4 * YZ + Delta3) ∨ 4 * hZ <= Delta3)
    (hside2 : YZ * Delta3 + 2 * hF * YZ + dy * dtot <= YZ * (a + x) + 2 * YZ * hZ + hF * hZ)
    (hcII : dy * dtot <= (YZ + hF) * w2) (hp3b_c : hZ * hZ <= 2 * hF * (dtot + w2)) :
    P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t ∨
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t := by
  cases Nat.le_total hF w2 with
  | inl hge =>
      cases exists_add_of_le_p hge with
      | intro dw2 hdw2 =>
          exact Or.inr (all_w2_pieceD1_caseII_w2_ge_hF r s hF hZ W wG x w2 dw2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t
            hhF hr hs hs2Z hdw2 hYZ_F hdg h3hZ h2xt ht hz hdz hef hD3 hdef_ef ha hdB_le hdef hD1 hk3 hside2 hcII hp3b_c)
  | inr hle =>
      cases exists_add_of_le_p hle with
      | intro dw hdw =>
          have hD1' : (hZ * (AY + dB) <= Delta3 * YZ) ∨ (2 * YZ <= hZ ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ) := by
            cases hD1 with | inl h => exact Or.inl h | inr h => exact Or.inr ⟨h.1, h.2.2.1, h.2.2.2⟩
          exact all_w2_pieceD1_caseII_w2_le_hF r s hF hZ W wG x w2 dw R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t
            hhF hr hs hs2Z hdw hYZ_F hdg h3hZ h2xt ht hz hdz hef hD3 hdef_ef ha hdB_le hdef hD1' hk3 hcII hp3b_c

end TrevIuEffectiveQuarterTower
