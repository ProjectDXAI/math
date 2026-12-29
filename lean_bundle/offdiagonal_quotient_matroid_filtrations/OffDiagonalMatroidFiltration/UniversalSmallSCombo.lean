-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar II.2 (Theorem 11):
-- Universal Zero-AM-GM Closure of 100% of s in [hF, 2*hF] for BOTH low-gamma and high-gamma regimes
-- via s*(2*P1_Ac(t)) + 2*(2*hF - s)*(2*P1_B(t)) >= 0 on t in [0, (2*s - hF)/3] + Thm 9 on [(2*s - hF)/3, s].
import OffDiagonalMatroidFiltration.UniversalEdmondsAllS

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def thm11_lhs (pT px : PExpr) : PExpr :=
  let u := pv 0; let v := pv 1; let hZ := pv 2; let dU := pv 3; let wG := pv 4
  let hF := u + v; let s := 2 * u + v; let r := s + hF + hZ + dU + wG
  9 * s * (3 * px * hF + hF * (2 * s + 2 * hF)) + 3 * s * hF * pT +
  2 * v * (18 * r * hF + (pT + 3 * hF) * (3 * px + 6 * s + pT) + 6 * px * pT) +
  6 * (s * hF + (s + 2 * v) * hZ) * (r + px)

private def thm11_rhs (pT px : PExpr) : PExpr :=
  let u := pv 0; let v := pv 1; let hZ := pv 2; let dU := pv 3; let wG := pv 4
  let hF := u + v; let s := 2 * u + v; let r := s + hF + hZ + dU + wG
  9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * px * s + hF * (3 * r + 2 * (dU + wG))) +
  2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * px * s + (pT + 3 * hF) * (9 * r)) +
  18 * (s * hF + (s + 2 * v) * hZ) * hZ

private def thm11_c1_pair : PExpr × PExpr := (thm11_lhs 0 0, thm11_rhs 0 0)
private theorem thm11_c1_ok : polyLe (normExpr thm11_c1_pair.1) (normExpr thm11_c1_pair.2) = true := rfl

private def thm11_c2_pair : PExpr × PExpr :=
  let px := (pv 0 + pv 1) + pv 2 + pv 3 + pv 4
  (thm11_lhs 0 px, thm11_rhs 0 px)
private theorem thm11_c2_ok : polyLe (normExpr thm11_c2_pair.1) (normExpr thm11_c2_pair.2) = true := rfl

private def thm11_c3_pair : PExpr × PExpr :=
  let pT := 3 * pv 0 + pv 1
  (thm11_lhs pT 0, thm11_rhs pT 0)
private theorem thm11_c3_ok : polyLe (normExpr thm11_c3_pair.1) (normExpr thm11_c3_pair.2) = true := rfl

private def thm11_c4_pair : PExpr × PExpr :=
  let pT := 3 * pv 0 + pv 1; let px := (pv 0 + pv 1) + pv 2 + pv 3 + pv 4
  (thm11_lhs pT px, thm11_rhs pT px)
private theorem thm11_c4_ok : polyLe (normExpr thm11_c4_pair.1) (normExpr thm11_c4_pair.2) = true := rfl

/-- Theorem 11 (Universal Zero-AM-GM Closure of 100% of s in [hF, 2*hF] for BOTH low-gamma and high-gamma regimes):
    For EVERY hF <= s <= 2*hF, EVERY t <= s, EVERY x <= r - s, using ONLY 3*dtot + 3*hZ <= r + x and D2 <= hZ*dtot:
    proves 2*P1_Ac(t) >= 0 \/ 2*P1_B(t) >= 0 (with zero AM-GM and zero cubic). -/
theorem universal_zero_amgm_small_s_P1Ac_P1B_both_halves
    (r s t x hF hZ dU wG dtot D2 b : Nat)
    (hr : r = s + hF + hZ + dU + wG)
    (hhs : hF <= s) (hs2 : s <= 2 * hF)
    (ht : t <= s) (hx : x + s <= r)
    (hbud : 3 * dtot + 3 * hZ <= r + x)
    (hD2 : D2 <= hZ * dtot)
    (hb : b + dtot = r + dU + wG) :
    (3 * x * hF + hF * (2 * s + 2 * hF + t) + 2 * D2 <= 2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (2 * b + r)) ∨
    (2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * s + t) + 2 * x * t <= 2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r)) := by
  cases Nat.le_total (2 * s) (3 * t + hF) with
  | inl hge => exact Or.inr (universal_all_s_edmonds_P1_B_3t_ge_2s_minus_hF r s t x hF hZ dU wG dtot D2 hr hhs hge ht hx hbud hD2)
  | inr hle =>
      cases exists_add_of_le_p hhs with
      | intro u hu =>
          cases exists_add_of_le_p hs2 with
          | intro v hv =>
              have hhF_eq : hF = u + v := add_left_cancel_p (c := hF) (by
                rw [← Nat.add_assoc, hu, hv]; exact (Nat.two_mul hF).symm)
              have hs_eq : s = 2 * u + v := by
                rw [← hu, hhF_eq]; let e0 : Nat -> Nat | 0 => u | _ => v
                exact pexpr_eq_of_norm e0 ((pv 0 + pv 1) + pv 0) (2 * pv 0 + pv 1) rfl
              let M := hF + hZ + dU + wG
              have hxM : x <= M := le_of_add_le_add_right_p (c := s) (by
                have hM : M + s = r := by
                  rw [hr]; let e0 : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | 3 => dU | _ => wG
                  exact pexpr_eq_of_norm e0 ((pv 1 + pv 2 + pv 3 + pv 4) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3 + pv 4) rfl
                rw [hM]; exact hx)
              have eval_x := fun (T : Nat)
                (h0 : 9 * s * (3 * 0 * hF + hF * (2 * s + 2 * hF)) + 3 * s * hF * T + 2 * v * (18 * r * hF + (T + 3 * hF) * (3 * 0 + 6 * s + T) + 6 * 0 * T) + 6 * (s * hF + (s + 2 * v) * hZ) * (r + 0) <=
                      9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * 0 * s + hF * (3 * r + 2 * (dU + wG))) + 2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * 0 * s + (T + 3 * hF) * (9 * r)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ)
                (hM : 9 * s * (3 * M * hF + hF * (2 * s + 2 * hF)) + 3 * s * hF * T + 2 * v * (18 * r * hF + (T + 3 * hF) * (3 * M + 6 * s + T) + 6 * M * T) + 6 * (s * hF + (s + 2 * v) * hZ) * (r + M) <=
                      9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * M * s + hF * (3 * r + 2 * (dU + wG))) + 2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * M * s + (T + 3 * hF) * (9 * r)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ) =>
                let A0 := 9 * s * (hF * (2 * s + 2 * hF)) + 3 * s * hF * T + 2 * v * (18 * r * hF + (T + 3 * hF) * (6 * s + T)) + 6 * (s * hF + (s + 2 * v) * hZ) * r
                let B0 := 9 * s * (2 * (dU + wG) * (hZ + wG) + hF * (3 * r + 2 * (dU + wG))) + 2 * v * (18 * (dU + wG) * (hZ + wG) + (T + 3 * hF) * (9 * r)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ
                let a1 := 27 * s * hF + 2 * v * (3 * (T + 3 * hF) + 6 * T) + 6 * (s * hF + (s + 2 * v) * hZ)
                let b1 := 18 * s * s + 36 * v * s
                have h0' : A0 <= B0 := by
                  let e0 : Nat -> Nat | 0 => s | 1 => hF | 2 => T | 3 => v | 4 => r | 5 => hZ | 6 => dU + wG | _ => hZ + wG
                  have hL0 : A0 = 9 * s * (3 * 0 * hF + hF * (2 * s + 2 * hF)) + 3 * s * hF * T + 2 * v * (18 * r * hF + (T + 3 * hF) * (3 * 0 + 6 * s + T) + 6 * 0 * T) + 6 * (s * hF + (s + 2 * v) * hZ) * (r + 0) :=
                    pexpr_eq_of_norm e0
                      (9 * pv 0 * (pv 1 * (2 * pv 0 + 2 * pv 1)) + 3 * pv 0 * pv 1 * pv 2 + 2 * pv 3 * (18 * pv 4 * pv 1 + (pv 2 + 3 * pv 1) * (6 * pv 0 + pv 2)) + 6 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * pv 4)
                      (9 * pv 0 * (3 * 0 * pv 1 + pv 1 * (2 * pv 0 + 2 * pv 1)) + 3 * pv 0 * pv 1 * pv 2 + 2 * pv 3 * (18 * pv 4 * pv 1 + (pv 2 + 3 * pv 1) * (3 * 0 + 6 * pv 0 + pv 2) + 6 * 0 * pv 2) + 6 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * (pv 4 + 0)) rfl
                  have hR0 : 9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * 0 * s + hF * (3 * r + 2 * (dU + wG))) + 2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * 0 * s + (T + 3 * hF) * (9 * r)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ = B0 :=
                    pexpr_eq_of_norm e0
                      (9 * pv 0 * (2 * pv 6 * pv 7 + 2 * 0 * pv 0 + pv 1 * (3 * pv 4 + 2 * pv 6)) + 2 * pv 3 * (18 * pv 6 * pv 7 + 18 * 0 * pv 0 + (pv 2 + 3 * pv 1) * (9 * pv 4)) + 18 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * pv 5)
                      (9 * pv 0 * (2 * pv 6 * pv 7 + pv 1 * (3 * pv 4 + 2 * pv 6)) + 2 * pv 3 * (18 * pv 6 * pv 7 + (pv 2 + 3 * pv 1) * (9 * pv 4)) + 18 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * pv 5) rfl
                  rw [hL0, ← hR0]; exact h0
                have haff := affine_le_of_endpoints_p (A0 := A0) (B0 := B0) (a1 := a1) (b1 := b1) hxM h0' (by
                  let e : Nat -> Nat | 0 => s | 1 => hF | 2 => T | 3 => v | 4 => r | 5 => hZ | 6 => dU + wG | 7 => hZ + wG | _ => M
                  have hL : A0 + a1 * M = 9 * s * (3 * M * hF + hF * (2 * s + 2 * hF)) + 3 * s * hF * T + 2 * v * (18 * r * hF + (T + 3 * hF) * (3 * M + 6 * s + T) + 6 * M * T) + 6 * (s * hF + (s + 2 * v) * hZ) * (r + M) :=
                    pexpr_eq_of_norm e ((9 * pv 0 * (pv 1 * (2 * pv 0 + 2 * pv 1)) + 3 * pv 0 * pv 1 * pv 2 + 2 * pv 3 * (18 * pv 4 * pv 1 + (pv 2 + 3 * pv 1) * (6 * pv 0 + pv 2)) + 6 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * pv 4) + (27 * pv 0 * pv 1 + 2 * pv 3 * (3 * (pv 2 + 3 * pv 1) + 6 * pv 2) + 6 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5)) * pv 8)
                      (9 * pv 0 * (3 * pv 8 * pv 1 + pv 1 * (2 * pv 0 + 2 * pv 1)) + 3 * pv 0 * pv 1 * pv 2 + 2 * pv 3 * (18 * pv 4 * pv 1 + (pv 2 + 3 * pv 1) * (3 * pv 8 + 6 * pv 0 + pv 2) + 6 * pv 8 * pv 2) + 6 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * (pv 4 + pv 8)) rfl
                  have hR : B0 + b1 * M = 9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * M * s + hF * (3 * r + 2 * (dU + wG))) + 2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * M * s + (T + 3 * hF) * (9 * r)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ :=
                    pexpr_eq_of_norm e ((9 * pv 0 * (2 * pv 6 * pv 7 + pv 1 * (3 * pv 4 + 2 * pv 6)) + 2 * pv 3 * (18 * pv 6 * pv 7 + (pv 2 + 3 * pv 1) * (9 * pv 4)) + 18 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * pv 5) + (18 * pv 0 * pv 0 + 36 * pv 3 * pv 0) * pv 8)
                      (9 * pv 0 * (2 * pv 6 * pv 7 + 2 * pv 8 * pv 0 + pv 1 * (3 * pv 4 + 2 * pv 6)) + 2 * pv 3 * (18 * pv 6 * pv 7 + 18 * pv 8 * pv 0 + (pv 2 + 3 * pv 1) * (9 * pv 4)) + 18 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * pv 5) rfl
                  rw [hL, hR]; exact hM)
                (by
                  let e : Nat -> Nat | 0 => s | 1 => hF | 2 => T | 3 => v | 4 => r | 5 => hZ | 6 => dU + wG | 7 => hZ + wG | _ => x
                  have hL : 9 * s * (3 * x * hF + hF * (2 * s + 2 * hF)) + 3 * s * hF * T + 2 * v * (18 * r * hF + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T) + 6 * (s * hF + (s + 2 * v) * hZ) * (r + x) = A0 + a1 * x :=
                    pexpr_eq_of_norm e (9 * pv 0 * (3 * pv 8 * pv 1 + pv 1 * (2 * pv 0 + 2 * pv 1)) + 3 * pv 0 * pv 1 * pv 2 + 2 * pv 3 * (18 * pv 4 * pv 1 + (pv 2 + 3 * pv 1) * (3 * pv 8 + 6 * pv 0 + pv 2) + 6 * pv 8 * pv 2) + 6 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * (pv 4 + pv 8))
                      ((9 * pv 0 * (pv 1 * (2 * pv 0 + 2 * pv 1)) + 3 * pv 0 * pv 1 * pv 2 + 2 * pv 3 * (18 * pv 4 * pv 1 + (pv 2 + 3 * pv 1) * (6 * pv 0 + pv 2)) + 6 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * pv 4) + (27 * pv 0 * pv 1 + 2 * pv 3 * (3 * (pv 2 + 3 * pv 1) + 6 * pv 2) + 6 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5)) * pv 8) rfl
                  have hR : 9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (3 * r + 2 * (dU + wG))) + 2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * x * s + (T + 3 * hF) * (9 * r)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ = B0 + b1 * x :=
                    pexpr_eq_of_norm e (9 * pv 0 * (2 * pv 6 * pv 7 + 2 * pv 8 * pv 0 + pv 1 * (3 * pv 4 + 2 * pv 6)) + 2 * pv 3 * (18 * pv 6 * pv 7 + 18 * pv 8 * pv 0 + (pv 2 + 3 * pv 1) * (9 * pv 4)) + 18 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * pv 5)
                      ((9 * pv 0 * (2 * pv 6 * pv 7 + pv 1 * (3 * pv 4 + 2 * pv 6)) + 2 * pv 3 * (18 * pv 6 * pv 7 + (pv 2 + 3 * pv 1) * (9 * pv 4)) + 18 * (pv 0 * pv 1 + (pv 0 + 2 * pv 3) * pv 5) * pv 5) + (18 * pv 0 * pv 0 + 36 * pv 3 * pv 0) * pv 8) rfl
                  rw [hL, hR]; exact haff :
                    9 * s * (3 * x * hF + hF * (2 * s + 2 * hF)) + 3 * s * hF * T + 2 * v * (18 * r * hF + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T) + 6 * (s * hF + (s + 2 * v) * hZ) * (r + x) <=
                    9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (3 * r + 2 * (dU + wG))) + 2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * x * s + (T + 3 * hF) * (9 * r)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ)
              let env : Nat -> Nat | 0 => u | 1 => v | 2 => hZ | 3 => dU | _ => wG
              have h_t0 := eval_x 0
                (by rw [hr, hs_eq, hhF_eq]; exact pexpr_le_of_norm env thm11_c1_pair.1 thm11_c1_pair.2 thm11_c1_ok)
                (by dsimp only [M]; rw [hr, hs_eq, hhF_eq]; exact pexpr_le_of_norm env thm11_c2_pair.1 thm11_c2_pair.2 thm11_c2_ok)
              have h_thi := eval_x (3 * u + v)
                (by rw [hr, hs_eq, hhF_eq]; exact pexpr_le_of_norm env thm11_c3_pair.1 thm11_c3_pair.2 thm11_c3_ok)
                (by dsimp only [M]; rw [hr, hs_eq, hhF_eq]; exact pexpr_le_of_norm env thm11_c4_pair.1 thm11_c4_pair.2 thm11_c4_ok)
              have hT_hi : 3 * t <= 3 * u + v := le_of_add_le_add_right_p (c := hF) (by
                have hEq : (3 * u + v) + hF = 2 * s := by
                  rw [hs_eq, hhF_eq]; let e0 : Nat -> Nat | 0 => u | _ => v
                  exact pexpr_eq_of_norm e0 ((3 * pv 0 + pv 1) + (pv 0 + pv 1)) (2 * (2 * pv 0 + pv 1)) rfl
                rw [hEq]; exact hle)
              have hT_mid :
                  9 * s * (3 * x * hF + hF * (2 * s + 2 * hF)) + 3 * s * hF * (3 * t) + 2 * v * (18 * r * hF + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t)) + 6 * (s * hF + (s + 2 * v) * hZ) * (r + x) <=
                  9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (3 * r + 2 * (dU + wG))) + 2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * x * s + (3 * t + 3 * hF) * (9 * r)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ := by
                cases exists_add_of_le_p hT_hi with
                | intro d2 hd2 =>
                    cases hsum : 3 * t + d2 with
                    | zero =>
                        have ht0 : 3 * t = 0 := Nat.eq_zero_of_le_zero (by rw [← hsum]; exact le_add_right_p _ _)
                        rw [ht0]; exact h_t0
                    | succ m =>
                        have hcomb := add_le_add_p (mul_le_mul_left_p d2 h_t0) (mul_le_mul_left_p (3 * t) h_thi)
                        rw [← hd2] at hcomb
                        let A0 := 9 * s * (3 * x * hF + hF * (2 * s + 2 * hF)) + 2 * v * (18 * r * hF + 3 * hF * (3 * x + 6 * s)) + 6 * (s * hF + (s + 2 * v) * hZ) * (r + x)
                        let a1 := 3 * s * hF + 2 * v * (9 * x + 6 * s + 3 * hF)
                        let B0 := 9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (3 * r + 2 * (dU + wG))) + 2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * x * s + 27 * r * hF) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ
                        let b1 := 18 * v * r
                        have hrewL : ∀ (T : Nat),
                            9 * s * (3 * x * hF + hF * (2 * s + 2 * hF)) + 3 * s * hF * T + 2 * v * (18 * r * hF + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T) + 6 * (s * hF + (s + 2 * v) * hZ) * (r + x) = A0 + a1 * T + (2 * v) * (T * T) := fun T => by
                          let e : Nat -> Nat | 0 => s | 1 => x | 2 => hF | 3 => v | 4 => r | 5 => hZ | _ => T
                          exact pexpr_eq_of_norm e
                            (9 * pv 0 * (3 * pv 1 * pv 2 + pv 2 * (2 * pv 0 + 2 * pv 2)) + 3 * pv 0 * pv 2 * pv 6 + 2 * pv 3 * (18 * pv 4 * pv 2 + (pv 6 + 3 * pv 2) * (3 * pv 1 + 6 * pv 0 + pv 6) + 6 * pv 1 * pv 6) + 6 * (pv 0 * pv 2 + (pv 0 + 2 * pv 3) * pv 5) * (pv 4 + pv 1))
                            ((9 * pv 0 * (3 * pv 1 * pv 2 + pv 2 * (2 * pv 0 + 2 * pv 2)) + 2 * pv 3 * (18 * pv 4 * pv 2 + 3 * pv 2 * (3 * pv 1 + 6 * pv 0)) + 6 * (pv 0 * pv 2 + (pv 0 + 2 * pv 3) * pv 5) * (pv 4 + pv 1)) + (3 * pv 0 * pv 2 + 2 * pv 3 * (9 * pv 1 + 6 * pv 0 + 3 * pv 2)) * pv 6 + (2 * pv 3) * (pv 6 * pv 6)) rfl
                        have hrewR : ∀ (T : Nat),
                            9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (3 * r + 2 * (dU + wG))) + 2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * x * s + (T + 3 * hF) * (9 * r)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ = B0 + b1 * T := fun T => by
                          let e : Nat -> Nat | 0 => 9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (3 * r + 2 * (dU + wG))) | 1 => v | 2 => 18 * (dU + wG) * (hZ + wG) + 18 * x * s | 3 => hF | 4 => r | 5 => 18 * (s * hF + (s + 2 * v) * hZ) * hZ | _ => T
                          exact pexpr_eq_of_norm e
                            (pv 0 + 2 * pv 1 * (pv 2 + (pv 6 + 3 * pv 3) * (9 * pv 4)) + pv 5)
                            ((pv 0 + 2 * pv 1 * (pv 2 + 27 * pv 4 * pv 3) + pv 5) + 18 * pv 1 * pv 4 * pv 6) rfl
                        rw [hrewL 0, hrewL (3 * t + d2), hrewR 0, hrewR (3 * t + d2)] at hcomb
                        rw [hrewL (3 * t), hrewR (3 * t)]
                        let eL : Nat -> Nat | 0 => A0 | 1 => a1 | 2 => 2 * v | 3 => 3 * t | _ => d2
                        have hL : (3 * t + d2) * (A0 + a1 * (3 * t) + (2 * v) * ((3 * t) * (3 * t))) <=
                                  d2 * (A0 + a1 * 0 + (2 * v) * (0 * 0)) + (3 * t) * (A0 + a1 * (3 * t + d2) + (2 * v) * ((3 * t + d2) * (3 * t + d2))) :=
                          pexpr_le_of_norm eL ((pv 3 + pv 4) * (pv 0 + pv 1 * pv 3 + pv 2 * (pv 3 * pv 3)))
                            (pv 4 * (pv 0 + pv 1 * 0 + pv 2 * (0 * 0)) + pv 3 * (pv 0 + pv 1 * (pv 3 + pv 4) + pv 2 * ((pv 3 + pv 4) * (pv 3 + pv 4)))) rfl
                        let eR : Nat -> Nat | 0 => B0 | 1 => b1 | 2 => 3 * t | _ => d2
                        have hR : d2 * (B0 + b1 * 0) + (3 * t) * (B0 + b1 * (3 * t + d2)) = (3 * t + d2) * (B0 + b1 * (3 * t)) :=
                          pexpr_eq_of_norm eR (pv 3 * (pv 0 + pv 1 * 0) + pv 2 * (pv 0 + pv 1 * (pv 2 + pv 3)))
                            ((pv 2 + pv 3) * (pv 0 + pv 1 * pv 2)) rfl
                        rw [hR] at hcomb
                        exact le_of_mul_le_mul_left_p (by rw [hsum]; exact succ_le_succ_p (zero_le_p m)) (Nat.le_trans hL hcomb)
              have hcombo : s * (3 * x * hF + hF * (2 * s + 2 * hF + t) + 2 * D2) + 2 * v * (2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * s + t) + 2 * x * t) <=
                            s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (2 * b + r)) + 2 * v * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r)) := by
                have hbud_m := mul_le_mul_left_p (6 * (s * hF + (s + 2 * v) * hZ)) hbud
                have hD2_m := mul_le_mul_left_p (18 * (s + 2 * v)) hD2
                have h9 : 9 * (s * (3 * x * hF + hF * (2 * s + 2 * hF + t) + 2 * D2) + 2 * v * (2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * s + t) + 2 * x * t)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ + 18 * s * hF * dtot <=
                          9 * (s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (2 * b + r)) + 2 * v * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r))) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ + 18 * s * hF * dtot := by
                  have h2b : 2 * b + 2 * dtot = 2 * r + 2 * (dU + wG) := by
                    rw [← Nat.left_distrib, hb]; let e0 : Nat -> Nat | 0 => r | 1 => dU | _ => wG
                    exact pexpr_eq_of_norm e0 (2 * (pv 0 + pv 1 + pv 2)) (2 * pv 0 + 2 * (pv 1 + pv 2)) rfl
                  let e1 : Nat -> Nat | 0 => s | 1 => x | 2 => hF | 3 => t | 4 => D2 | 5 => v | 6 => r | 7 => hZ | _ => dtot
                  have hL1 : 9 * (s * (3 * x * hF + hF * (2 * s + 2 * hF + t) + 2 * D2) + 2 * v * (2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * s + t) + 2 * x * t)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ + 18 * s * hF * dtot =
                             (9 * s * (3 * x * hF + hF * (2 * s + 2 * hF)) + 3 * s * hF * (3 * t) + 2 * v * (18 * r * hF + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t))) + (18 * (s + 2 * v) * D2 + 18 * s * hF * dtot + 18 * (s * hF + (s + 2 * v) * hZ) * hZ) :=
                    pexpr_eq_of_norm e1 (9 * (pv 0 * (3 * pv 1 * pv 2 + pv 2 * (2 * pv 0 + 2 * pv 2 + pv 3) + 2 * pv 4) + 2 * pv 5 * (2 * pv 6 * pv 2 + 2 * pv 4 + (pv 3 + pv 2) * (pv 1 + 2 * pv 0 + pv 3) + 2 * pv 1 * pv 3)) + 18 * (pv 0 * pv 2 + (pv 0 + 2 * pv 5) * pv 7) * pv 7 + 18 * pv 0 * pv 2 * pv 8)
                      ((9 * pv 0 * (3 * pv 1 * pv 2 + pv 2 * (2 * pv 0 + 2 * pv 2)) + 3 * pv 0 * pv 2 * (3 * pv 3) + 2 * pv 5 * (18 * pv 6 * pv 2 + (3 * pv 3 + 3 * pv 2) * (3 * pv 1 + 6 * pv 0 + 3 * pv 3) + 6 * pv 1 * (3 * pv 3))) + (18 * (pv 0 + 2 * pv 5) * pv 4 + 18 * pv 0 * pv 2 * pv 8 + 18 * (pv 0 * pv 2 + (pv 0 + 2 * pv 5) * pv 7) * pv 7)) rfl
                  have hM1 : 18 * (s + 2 * v) * (hZ * dtot) + 18 * s * hF * dtot + 18 * (s * hF + (s + 2 * v) * hZ) * hZ =
                             6 * (s * hF + (s + 2 * v) * hZ) * (3 * dtot + 3 * hZ) :=
                    pexpr_eq_of_norm e1 (18 * (pv 0 + 2 * pv 5) * (pv 7 * pv 8) + 18 * pv 0 * pv 2 * pv 8 + 18 * (pv 0 * pv 2 + (pv 0 + 2 * pv 5) * pv 7) * pv 7)
                      (6 * (pv 0 * pv 2 + (pv 0 + 2 * pv 5) * pv 7) * (3 * pv 8 + 3 * pv 7)) rfl
                  have hR1 : 9 * (s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (2 * b + r)) + 2 * v * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r))) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ + 18 * s * hF * dtot =
                             9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (3 * r + 2 * (dU + wG))) + 2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * x * s + (3 * t + 3 * hF) * (9 * r)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ := by
                    let eR : Nat -> Nat | 0 => s | 1 => dU + wG | 2 => hZ + wG | 3 => x | 4 => hF | 5 => b | 6 => r | 7 => v | 8 => t | 9 => hZ | _ => dtot
                    have hA : 9 * (s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (2 * b + r)) + 2 * v * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r))) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ + 18 * s * hF * dtot =
                              9 * s * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * ((2 * b + 2 * dtot) + r)) + 2 * v * (18 * (dU + wG) * (hZ + wG) + 18 * x * s + (3 * t + 3 * hF) * (9 * r)) + 18 * (s * hF + (s + 2 * v) * hZ) * hZ :=
                      pexpr_eq_of_norm eR (9 * (pv 0 * (2 * pv 1 * pv 2 + 2 * pv 3 * pv 0 + pv 4 * (2 * pv 5 + pv 6)) + 2 * pv 7 * (2 * pv 1 * pv 2 + 2 * pv 3 * pv 0 + (pv 8 + pv 4) * (3 * pv 6))) + 18 * (pv 0 * pv 4 + (pv 0 + 2 * pv 7) * pv 9) * pv 9 + 18 * pv 0 * pv 4 * pv 10)
                        (9 * pv 0 * (2 * pv 1 * pv 2 + 2 * pv 3 * pv 0 + pv 4 * ((2 * pv 5 + 2 * pv 10) + pv 6)) + 2 * pv 7 * (18 * pv 1 * pv 2 + 18 * pv 3 * pv 0 + (3 * pv 8 + 3 * pv 4) * (9 * pv 6)) + 18 * (pv 0 * pv 4 + (pv 0 + 2 * pv 7) * pv 9) * pv 9) rfl
                    rw [hA, h2b]
                    exact pexpr_eq_of_norm eR (9 * pv 0 * (2 * pv 1 * pv 2 + 2 * pv 3 * pv 0 + pv 4 * ((2 * pv 6 + 2 * pv 1) + pv 6)) + 2 * pv 7 * (18 * pv 1 * pv 2 + 18 * pv 3 * pv 0 + (3 * pv 8 + 3 * pv 4) * (9 * pv 6)) + 18 * (pv 0 * pv 4 + (pv 0 + 2 * pv 7) * pv 9) * pv 9)
                      (9 * pv 0 * (2 * pv 1 * pv 2 + 2 * pv 3 * pv 0 + pv 4 * (3 * pv 6 + 2 * pv 1)) + 2 * pv 7 * (18 * pv 1 * pv 2 + 18 * pv 3 * pv 0 + (3 * pv 8 + 3 * pv 4) * (9 * pv 6)) + 18 * (pv 0 * pv 4 + (pv 0 + 2 * pv 7) * pv 9) * pv 9) rfl
                  rw [hL1, hR1]
                  have hmid_step := Nat.le_trans (add_le_add_right_p (add_le_add_right_p hD2_m _) _) (by rw [hM1]; exact hbud_m)
                  exact Nat.le_trans (add_le_add_left_p _ hmid_step) hT_mid
                exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 8)) (le_of_add_le_add_right_p (le_of_add_le_add_right_p h9))
              cases s with
              | zero =>
                  have hhF0 : hF = 0 := Nat.eq_zero_of_le_zero hhs
                  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
                  rw [hhF0, ht0]
                  exact Or.inr (universal_all_s_edmonds_P1_B_3t_ge_2s_minus_hF r 0 0 x 0 hZ dU wG dtot D2
                    (by rw [hhF0] at hr; exact hr) Nat.le.refl Nat.le.refl Nat.le.refl hx hbud hD2)
              | succ s' =>
                  cases Nat.le_total (3 * x * hF + hF * (2 * (s' + 1) + 2 * hF + t) + 2 * D2) (2 * (dU + wG) * (hZ + wG) + 2 * x * (s' + 1) + hF * (2 * b + r)) with
                  | inl h1 => exact Or.inl h1
                  | inr h1 =>
                      cases Nat.le_total (2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * (s' + 1) + t) + 2 * x * t) (2 * (dU + wG) * (hZ + wG) + 2 * x * (s' + 1) + (t + hF) * (3 * r)) with
                      | inl h2 => exact Or.inr h2
                      | inr h2 =>
                          have hL2 := mul_le_mul_left_p (2 * v) h2
                          have hle_eq : (s' + 1) * (3 * x * hF + hF * (2 * (s' + 1) + 2 * hF + t) + 2 * D2) <= (s' + 1) * (2 * (dU + wG) * (hZ + wG) + 2 * x * (s' + 1) + hF * (2 * b + r)) :=
                            le_of_add_le_add_right_p (Nat.le_trans (add_le_add_left_p _ hL2) hcombo)
                          exact Or.inl (le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p s')) hle_eq)

end OffDiagonalMatroidFiltration
