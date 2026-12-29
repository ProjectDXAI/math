-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar II.3b (Theorem 12):
-- Sharp 6*X_Z Low-hF Small-s Closure P2_b + 2*P1_B(t) >= 0 on hF <= XZ <= s <= 2*XZ, 2*hF <= s.
import OffDiagonalMatroidFiltration.Sharp6XZHelpers

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def thm12_lhs (phF pXZ ps pgam pdU pwG pT px : PExpr) : PExpr :=
  let hZ := pXZ + pgam; let r := ps + phF + hZ + pdU + pwG
  18 * px * pXZ + 18 * r * phF + (pT + 3 * phF) * (3 * px + 6 * ps + pT) + 6 * px * pT +
  3 * (phF + 2 * hZ) * (r + px)

private def thm12_rhs (phF pXZ ps pgam pdU pwG pT px : PExpr) : PExpr :=
  let hZ := pXZ + pgam; let r := ps + phF + hZ + pdU + pwG
  9 * (pdU + pwG) * (hZ + pwG + pXZ + phF) + 27 * px * ps + 9 * pXZ * (pXZ + 2 * pgam) +
  18 * (pdU + pwG) * (hZ + pwG) + (pT + 3 * phF) * (9 * r) + 9 * (phF + 2 * hZ) * hZ

private def t12_A_pair (useThi useXhi : Bool) : PExpr × PExpr :=
  let hF := pv 0; let d1 := pv 1; let d2 := pv 2; let gam := pv 3; let dU := pv 4; let wG := pv 5
  let XZ := hF + d1 + d2; let s := XZ + hF + d1
  let pT := if useThi then 3 * hF + 4 * d1 + 2 * d2 else 0
  let px := if useXhi then hF + (XZ + gam) + dU + wG else 0
  (thm12_lhs hF XZ s gam dU wG pT px, thm12_rhs hF XZ s gam dU wG pT px)

private theorem t12_A00_ok : polyLe (normExpr (t12_A_pair false false).1) (normExpr (t12_A_pair false false).2) = true := rfl
private theorem t12_A01_ok : polyLe (normExpr (t12_A_pair false true).1) (normExpr (t12_A_pair false true).2) = true := rfl
private theorem t12_A10_ok : polyLe (normExpr (t12_A_pair true false).1) (normExpr (t12_A_pair true false).2) = true := rfl
private theorem t12_A11_ok : polyLe (normExpr (t12_A_pair true true).1) (normExpr (t12_A_pair true true).2) = true := rfl

private def t12_B_pair (useThi useXhi : Bool) : PExpr × PExpr :=
  let ds := pv 0; let d1 := pv 1; let d2 := pv 2; let gam := pv 3; let dU := pv 4; let wG := pv 5
  let hF := ds + d1; let XZ := ds + 2 * d1 + d2; let s := XZ + ds
  let pT := if useThi then 3 * ds + 3 * d1 + 2 * d2 else 0
  let px := if useXhi then hF + (XZ + gam) + dU + wG else 0
  (thm12_lhs hF XZ s gam dU wG pT px, thm12_rhs hF XZ s gam dU wG pT px)

private theorem t12_B00_ok : polyLe (normExpr (t12_B_pair false false).1) (normExpr (t12_B_pair false false).2) = true := rfl
private theorem t12_B01_ok : polyLe (normExpr (t12_B_pair false true).1) (normExpr (t12_B_pair false true).2) = true := rfl
private theorem t12_B10_ok : polyLe (normExpr (t12_B_pair true false).1) (normExpr (t12_B_pair true false).2) = true := rfl
private theorem t12_B11_ok : polyLe (normExpr (t12_B_pair true true).1) (normExpr (t12_B_pair true true).2) = true := rfl

/-- Theorem 12 (Sharp 6*X_Z Low-hF Small-s Closure P2_b + 2*P1_B(t) >= 0 for ALL gam <= 6*X_Z):
    For ALL hF <= XZ <= s <= 2*XZ with 2*hF <= s, ALL t <= s, ALL x <= r - s, ALL gam <= 6*XZ:
    uses sharp_zero_XZ2_blocking_6XZ to prove P2_b >= 0 \/ 2*P1_B(t) >= 0. -/
theorem sharp_6XZ_zero_XZ2_P2b_plus_2P1B_small_s_low_hF
    (r s t x hF XZ gam B dB dstar Sex Wdiff dU wG dtot hZ D2 b : Nat)
    (hhZ : hZ = XZ + gam) (hB : B = gam + dB) (hdt : dtot = dstar + dB)
    (hD2 : D2 = XZ * dstar + hZ * dB)
    (hr : r = s + hF + hZ + dU + wG)
    (hb : b + dtot = r + dU + wG)
    (hhX : hF <= XZ) (hXs : XZ <= s) (hs2X : s <= 2 * XZ) (h2hF : 2 * hF <= s)
    (ht : t <= s) (hx : x + s <= r)
    (hg6 : gam <= 6 * XZ)
    (hWB : 8 * (B * B * B) <= 9 * XZ * ((B + Wdiff) * (B + Wdiff)))
    (hbud : 3 * dtot + 3 * hZ + Sex + Wdiff <= r + x) :
    (x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r <= (dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) ∨
    (2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * s + t) + 2 * x * t <= 2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r)) := by
  have hbud_base : 3 * dtot + 3 * hZ <= r + x := Nat.le_trans (le_add_right_p (3 * dtot + 3 * hZ) (Sex + Wdiff)) (by rw [← Nat.add_assoc]; exact hbud)
  have hD2_le : D2 <= hZ * dtot := by
    rw [hD2, hdt, Nat.left_distrib hZ dstar dB]; exact add_le_add_right_p (mul_le_mul_right_p (by rw [hhZ]; exact le_add_right_p XZ gam) dstar) (hZ * dB)
  have hhs : hF <= s := Nat.le_trans hhX hXs
  cases Nat.le_total (2 * s) (3 * t + hF) with
  | inl hge => exact Or.inr (universal_all_s_edmonds_P1_B_3t_ge_2s_minus_hF r s t x hF hZ dU wG dtot D2 hr hhs hge ht hx hbud_base hD2_le)
  | inr hle =>
      have hP2_lb := sharp_6XZ_P2b_lb_p r s x hF XZ gam B dB dstar Sex Wdiff dU wG dtot hZ D2 b hhZ hB hdt hD2 hb hg6 hWB hbud
      have h9_ok : 18 * x * XZ + 18 * r * hF + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t) + 3 * (hF + 2 * hZ) * (r + x) <=
                   9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (3 * t + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ := by
        cases exists_add_of_le_p hXs with
        | intro ds hds =>
            cases Nat.le_total hF ds with
            | inl hle_ds =>
                cases exists_add_of_le_p hle_ds with
                | intro d1 hd1 =>
                    have hds_XZ : ds <= XZ := le_of_add_le_add_left_p (c := XZ) (by rw [hds, ← Nat.two_mul]; exact hs2X)
                    cases exists_add_of_le_p hds_XZ with
                    | intro d2 hd2 =>
                        have hXZ_eq : XZ = hF + d1 + d2 := by rw [← hd2, ← hd1]
                        have hs_eq : s = (hF + d1 + d2) + hF + d1 := by rw [← hds, hXZ_eq, ← hd1, ← Nat.add_assoc]
                        let env : Nat -> Nat | 0 => hF | 1 => d1 | 2 => d2 | 3 => gam | 4 => dU | _ => wG
                        exact thm12_interp_2d_p r s t x hF XZ gam dU wG hZ (3 * hF + 4 * d1 + 2 * d2) hr hhs hx hle
                          (by rw [hs_eq]; let e0 : Nat -> Nat | 0 => hF | 1 => d1 | _ => d2; exact pexpr_eq_of_norm e0 ((3 * pv 0 + 4 * pv 1 + 2 * pv 2) + pv 0) (2 * ((pv 0 + pv 1 + pv 2) + pv 0 + pv 1)) rfl)
                          (by rw [hr, hhZ, hs_eq, hXZ_eq]; exact pexpr_le_of_norm env (t12_A_pair false false).1 (t12_A_pair false false).2 t12_A00_ok)
                          (by rw [hr, hhZ, hs_eq, hXZ_eq]; exact pexpr_le_of_norm env (t12_A_pair false true).1 (t12_A_pair false true).2 t12_A01_ok)
                          (by rw [hr, hhZ, hs_eq, hXZ_eq]; exact pexpr_le_of_norm env (t12_A_pair true false).1 (t12_A_pair true false).2 t12_A10_ok)
                          (by rw [hr, hhZ, hs_eq, hXZ_eq]; exact pexpr_le_of_norm env (t12_A_pair true true).1 (t12_A_pair true true).2 t12_A11_ok)
            | inr hge_ds =>
                cases exists_add_of_le_p hge_ds with
                | intro d1 hd1 =>
                    have hXZ_le : ds + 2 * d1 <= XZ := le_of_add_le_add_right_p (c := ds) (by
                      have h1 : (ds + 2 * d1) + ds = 2 * hF := by
                        rw [← hd1]; let e0 : Nat -> Nat | 0 => ds | _ => d1
                        exact pexpr_eq_of_norm e0 ((pv 0 + 2 * pv 1) + pv 0) (2 * (pv 0 + pv 1)) rfl
                      rw [h1, hds]; exact h2hF)
                    cases exists_add_of_le_p hXZ_le with
                    | intro d2 hd2 =>
                        have hhF_eq : hF = ds + d1 := hd1.symm
                        have hXZ_eq : XZ = ds + 2 * d1 + d2 := hd2.symm
                        have hs_eq : s = (ds + 2 * d1 + d2) + ds := by rw [← hds, hXZ_eq]
                        let env : Nat -> Nat | 0 => ds | 1 => d1 | 2 => d2 | 3 => gam | 4 => dU | _ => wG
                        exact thm12_interp_2d_p r s t x hF XZ gam dU wG hZ (3 * ds + 3 * d1 + 2 * d2) hr hhs hx hle
                          (by rw [hs_eq, hhF_eq]; let e0 : Nat -> Nat | 0 => ds | 1 => d1 | _ => d2; exact pexpr_eq_of_norm e0 ((3 * pv 0 + 3 * pv 1 + 2 * pv 2) + (pv 0 + pv 1)) (2 * ((pv 0 + 2 * pv 1 + pv 2) + pv 0)) rfl)
                          (by rw [hr, hhZ, hs_eq, hXZ_eq, hhF_eq]; exact pexpr_le_of_norm env (t12_B_pair false false).1 (t12_B_pair false false).2 t12_B00_ok)
                          (by rw [hr, hhZ, hs_eq, hXZ_eq, hhF_eq]; exact pexpr_le_of_norm env (t12_B_pair false true).1 (t12_B_pair false true).2 t12_B01_ok)
                          (by rw [hr, hhZ, hs_eq, hXZ_eq, hhF_eq]; exact pexpr_le_of_norm env (t12_B_pair true false).1 (t12_B_pair true false).2 t12_B10_ok)
                          (by rw [hr, hhZ, hs_eq, hXZ_eq, hhF_eq]; exact pexpr_le_of_norm env (t12_B_pair true true).1 (t12_B_pair true true).2 t12_B11_ok)
      have hsum_9 : 9 * ((x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r) + (2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * s + t) + 2 * x * t)) <=
                    9 * (((dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) + (2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r))) := by
        have hstep := add_le_add_p (mul_le_mul_left_p 9 hP2_lb)
          (Nat.le_trans (add_le_add_left_p (18 * x * XZ + 18 * r * hF + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t))
            (add_le_add_right_p (add_le_add_left_p (9 * hF * dtot) (mul_le_mul_left_p 18 hD2_le)) (9 * (hF + 2 * hZ) * hZ)))
          (by
            have hbud_m := mul_le_mul_left_p (3 * (hF + 2 * hZ)) hbud_base
            let e0 : Nat -> Nat | 0 => hF | 1 => hZ | 2 => dtot | _ => r + x
            have hEq : 9 * hF * dtot + 18 * (hZ * dtot) + 9 * (hF + 2 * hZ) * hZ = 3 * (hF + 2 * hZ) * (3 * dtot + 3 * hZ) :=
              pexpr_eq_of_norm e0 (9 * pv 0 * pv 2 + 18 * (pv 1 * pv 2) + 9 * (pv 0 + 2 * pv 1) * pv 1) (3 * (pv 0 + 2 * pv 1) * (3 * pv 2 + 3 * pv 1)) rfl
            exact Nat.le_trans (add_le_add_left_p _ (by rw [hEq]; exact hbud_m)) h9_ok :
              18 * x * XZ + 18 * r * hF + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t) + (9 * hF * dtot + 18 * (hZ * dtot) + 9 * (hF + 2 * hZ) * hZ) <=
              9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (3 * t + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ))
        have hL : 9 * ((dU + wG) * (hZ + wG + XZ + hF) + x * s + XZ * (XZ + 2 * gam) + (x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r)) +
                  (18 * x * XZ + 18 * r * hF + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t) + (9 * hF * dtot + 18 * D2 + 9 * (hF + 2 * hZ) * hZ)) =
                  (9 * (x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r) + (18 * r * hF + 18 * D2 + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t))) +
                  (9 * ((dU + wG) * (hZ + wG + XZ + hF) + x * s + XZ * (XZ + 2 * gam)) + (18 * x * XZ + 9 * hF * dtot) + 9 * (hF + 2 * hZ) * hZ) := by
          let eT : Nat -> Nat | 0 => r | 1 => hF | 2 => D2 | 3 => t | 4 => x | 5 => s | 6 => XZ | 7 => dtot | 8 => 9 * (hF + 2 * hZ) * hZ | 9 => (dU + wG) * (hZ + wG + XZ + hF) + x * s + XZ * (XZ + 2 * gam) | _ => x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r
          exact pexpr_eq_of_norm eT (9 * (pv 9 + pv 10) + (18 * pv 4 * pv 6 + 18 * pv 0 * pv 1 + (3 * pv 3 + 3 * pv 1) * (3 * pv 4 + 6 * pv 5 + 3 * pv 3) + 6 * pv 4 * (3 * pv 3) + (9 * pv 1 * pv 7 + 18 * pv 2 + pv 8)))
            ((9 * pv 10 + (18 * pv 0 * pv 1 + 18 * pv 2 + (3 * pv 3 + 3 * pv 1) * (3 * pv 4 + 6 * pv 5 + 3 * pv 3) + 6 * pv 4 * (3 * pv 3))) + (9 * pv 9 + (18 * pv 4 * pv 6 + 9 * pv 1 * pv 7) + pv 8)) rfl
        have hR : 9 * (((dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) + (2 * x * XZ + hF * dtot)) +
                  (9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (3 * t + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ) =
                  (9 * ((dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) + (18 * (dU + wG) * (hZ + wG) + 18 * x * s + (3 * t + 3 * hF) * (9 * r))) +
                  (9 * ((dU + wG) * (hZ + wG + XZ + hF) + x * s + XZ * (XZ + 2 * gam)) + (18 * x * XZ + 9 * hF * dtot) + 9 * (hF + 2 * hZ) * hZ) := by
          let eT : Nat -> Nat | 0 => (dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b | 1 => x | 2 => XZ | 3 => hF | 4 => dtot | 5 => dU + wG | 6 => hZ + wG + XZ + hF | 7 => s | 8 => XZ + 2 * gam | 9 => hZ + wG | 10 => (3 * t + 3 * hF) * (9 * r) | _ => 9 * (hF + 2 * hZ) * hZ
          exact pexpr_eq_of_norm eT (9 * (pv 0 + (2 * pv 1 * pv 2 + pv 3 * pv 4)) + (9 * pv 5 * pv 6 + 27 * pv 1 * pv 7 + 9 * pv 2 * pv 8 + 18 * pv 5 * pv 9 + pv 10 + pv 11))
            ((9 * pv 0 + (18 * pv 5 * pv 9 + 18 * pv 1 * pv 7 + pv 10)) + (9 * (pv 5 * pv 6 + pv 1 * pv 7 + pv 2 * pv 8) + (18 * pv 1 * pv 2 + 9 * pv 3 * pv 4) + pv 11)) rfl
        rw [hL, hR] at hstep
        have hcan := le_of_add_le_add_right_p hstep
        let eF : Nat -> Nat | 0 => x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r | 1 => r | 2 => hF | 3 => D2 | 4 => t | 5 => x | 6 => s | 7 => (dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b | 8 => dU + wG | _ => hZ + wG
        have hF1 : 9 * ((x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r) + (2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * s + t) + 2 * x * t)) =
                   9 * (x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r) + (18 * r * hF + 18 * D2 + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t)) :=
          pexpr_eq_of_norm eF (9 * (pv 0 + (2 * pv 1 * pv 2 + 2 * pv 3 + (pv 4 + pv 2) * (pv 5 + 2 * pv 6 + pv 4) + 2 * pv 5 * pv 4)))
            (9 * pv 0 + (18 * pv 1 * pv 2 + 18 * pv 3 + (3 * pv 4 + 3 * pv 2) * (3 * pv 5 + 6 * pv 6 + 3 * pv 4) + 6 * pv 5 * (3 * pv 4))) rfl
        have hF2 : 9 * (((dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) + (2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r))) =
                   9 * ((dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) + (18 * (dU + wG) * (hZ + wG) + 18 * x * s + (3 * t + 3 * hF) * (9 * r)) :=
          pexpr_eq_of_norm eF (9 * (pv 7 + (2 * pv 8 * pv 9 + 2 * pv 5 * pv 6 + (pv 4 + pv 2) * (3 * pv 1))))
            (9 * pv 7 + (18 * pv 8 * pv 9 + 18 * pv 5 * pv 6 + (3 * pv 4 + 3 * pv 2) * (9 * pv 1))) rfl
        rw [hF1, hF2]; exact hcan
      have hsum := le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 8)) hsum_9
      cases Nat.le_total (x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r) ((dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) with
      | inl h1 => exact Or.inl h1
      | inr h1 => exact Or.inr (le_of_add_le_add_left_p (Nat.le_trans (add_le_add_right_p h1 _) hsum))

end OffDiagonalMatroidFiltration
