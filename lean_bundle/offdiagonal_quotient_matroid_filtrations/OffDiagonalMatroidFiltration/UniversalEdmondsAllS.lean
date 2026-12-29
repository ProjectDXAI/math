-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar II.1 (Theorems 9-10):
-- Universal All-s Edmonds Closure P1_B(t) >= 0 (3*t >= 2*s - hF, NO s <= 2*hF Cap, Zero AM-GM,
-- Both low-gamma and high-gamma regimes) and Exact Integer Refutation Witness Proving Necessity of P1_Ac on [hF, 2*hF].
import OffDiagonalMatroidFiltration.BlockingCore

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

-- Variables for Thm 9 corners: 0=hF, 1=ds (s = hF + ds), 2=hZ, 3=dU, 4=wG
-- After 3*(2*P1_B) with 6*hZ*dt + 6*hZ^2 <= 2*hZ*(r + x), scaled by 3 (total factor 9), T = 3*t:
-- LHS(T, x) = 18*r*hF + 6*hZ*(r + x) + (T + 3*hF)*(3*x + 6*s + T) + 6*x*T
-- RHS(T, x) = 18*(dU+wG)*(hZ+wG) + 18*hZ^2 + 18*x*s + (T + 3*hF)*(9*r)
private def thm9_tlo_x0_pair : PExpr × PExpr :=
  let hF := pv 0; let ds := pv 1; let hZ := pv 2; let dU := pv 3; let wG := pv 4
  let s := hF + ds; let r := s + hF + hZ + dU + wG; let T := hF + 2 * ds
  (18 * r * hF + 6 * hZ * r + (T + 3 * hF) * (6 * s + T),
   18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + (T + 3 * hF) * (9 * r))

private theorem thm9_tlo_x0_ok : polyLe (normExpr thm9_tlo_x0_pair.1) (normExpr thm9_tlo_x0_pair.2) = true := rfl

private def thm9_tlo_xhi_pair : PExpr × PExpr :=
  let hF := pv 0; let ds := pv 1; let hZ := pv 2; let dU := pv 3; let wG := pv 4
  let s := hF + ds; let r := s + hF + hZ + dU + wG; let x := hF + hZ + dU + wG; let T := hF + 2 * ds
  (18 * r * hF + 6 * hZ * (r + x) + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T,
   18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + (T + 3 * hF) * (9 * r))

private theorem thm9_tlo_xhi_ok : polyLe (normExpr thm9_tlo_xhi_pair.1) (normExpr thm9_tlo_xhi_pair.2) = true := rfl

private def thm9_thi_x0_pair : PExpr × PExpr :=
  let hF := pv 0; let ds := pv 1; let hZ := pv 2; let dU := pv 3; let wG := pv 4
  let s := hF + ds; let r := s + hF + hZ + dU + wG; let T := 3 * s
  (18 * r * hF + 6 * hZ * r + (T + 3 * hF) * (6 * s + T),
   18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + (T + 3 * hF) * (9 * r))

private theorem thm9_thi_x0_ok : polyLe (normExpr thm9_thi_x0_pair.1) (normExpr thm9_thi_x0_pair.2) = true := rfl

private def thm9_thi_xhi_pair : PExpr × PExpr :=
  let hF := pv 0; let ds := pv 1; let hZ := pv 2; let dU := pv 3; let wG := pv 4
  let s := hF + ds; let r := s + hF + hZ + dU + wG; let x := hF + hZ + dU + wG; let T := 3 * s
  (18 * r * hF + 6 * hZ * (r + x) + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T,
   18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + (T + 3 * hF) * (9 * r))

private theorem thm9_thi_xhi_ok : polyLe (normExpr thm9_thi_xhi_pair.1) (normExpr thm9_thi_xhi_pair.2) = true := rfl

/-- Theorem 9 (Universal All-s Edmonds Closure P1_B(t) >= 0 for ALL s >= hF, 3*t >= 2*s - hF):
    Removes prior balanced s <= 2*hF cap completely and requires ZERO AM-GM and ZERO cubic,
    valid simultaneously for BOTH Half 1 and high-gamma regime using only 3*dtot + 3*hZ <= r + x and D2 <= hZ*dtot. -/
theorem universal_all_s_edmonds_P1_B_3t_ge_2s_minus_hF
    (r s t x hF hZ dU wG dtot D2 : Nat)
    (hr : r = s + hF + hZ + dU + wG)
    (hhs : hF <= s)
    (ht_lo : 2 * s <= 3 * t + hF)
    (ht_hi : t <= s)
    (hx : x + s <= r)
    (hbud : 3 * dtot + 3 * hZ <= r + x)
    (hD2 : D2 <= hZ * dtot) :
    2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * s + t) + 2 * x * t <=
    2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r) := by
  cases exists_add_of_le_p hhs with
  | intro ds hds =>
      let M := hF + hZ + dU + wG
      have hxM : x <= M := le_of_add_le_add_right_p (c := s) (by
        have hM : M + s = r := by
          rw [hr]; let e0 : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | 3 => dU | _ => wG
          exact pexpr_eq_of_norm e0 ((pv 1 + pv 2 + pv 3 + pv 4) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3 + pv 4) rfl
        rw [hM]; exact hx)
      have eval_x := fun (T : Nat)
        (h0 : 18 * r * hF + 6 * hZ * r + (T + 3 * hF) * (6 * s + T) <=
              18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + (T + 3 * hF) * (9 * r))
        (hM : 18 * r * hF + 6 * hZ * (r + M) + (T + 3 * hF) * (3 * M + 6 * s + T) + 6 * M * T <=
              18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * M * s + (T + 3 * hF) * (9 * r)) =>
        let A0 := 18 * r * hF + 6 * hZ * r + (T + 3 * hF) * (6 * s + T)
        let B0 := 18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + (T + 3 * hF) * (9 * r)
        let a1 := 6 * hZ + 3 * (T + 3 * hF) + 6 * T
        let b1 := 18 * s
        have haff := affine_le_of_endpoints_p (A0 := A0) (B0 := B0) (a1 := a1) (b1 := b1) hxM h0 (by
          let e : Nat -> Nat | 0 => r | 1 => hF | 2 => hZ | 3 => T | 4 => s | 5 => M | 6 => dU | _ => wG
          have hL : A0 + a1 * M = 18 * r * hF + 6 * hZ * (r + M) + (T + 3 * hF) * (3 * M + 6 * s + T) + 6 * M * T :=
            pexpr_eq_of_norm e ((18 * pv 0 * pv 1 + 6 * pv 2 * pv 0 + (pv 3 + 3 * pv 1) * (6 * pv 4 + pv 3)) + (6 * pv 2 + 3 * (pv 3 + 3 * pv 1) + 6 * pv 3) * pv 5)
              (18 * pv 0 * pv 1 + 6 * pv 2 * (pv 0 + pv 5) + (pv 3 + 3 * pv 1) * (3 * pv 5 + 6 * pv 4 + pv 3) + 6 * pv 5 * pv 3) rfl
          have hR : B0 + b1 * M = 18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * M * s + (T + 3 * hF) * (9 * r) :=
            pexpr_eq_of_norm e ((18 * (pv 6 + pv 7) * (pv 2 + pv 7) + 18 * (pv 2 * pv 2) + (pv 3 + 3 * pv 1) * (9 * pv 0)) + (18 * pv 4) * pv 5)
              (18 * (pv 6 + pv 7) * (pv 2 + pv 7) + 18 * (pv 2 * pv 2) + 18 * pv 5 * pv 4 + (pv 3 + 3 * pv 1) * (9 * pv 0)) rfl
          rw [hL, hR]; exact hM)
        (by
          let e : Nat -> Nat | 0 => r | 1 => hF | 2 => hZ | 3 => T | 4 => s | 5 => x | 6 => dU | _ => wG
          have hL : 18 * r * hF + 6 * hZ * (r + x) + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T = A0 + a1 * x :=
            pexpr_eq_of_norm e (18 * pv 0 * pv 1 + 6 * pv 2 * (pv 0 + pv 5) + (pv 3 + 3 * pv 1) * (3 * pv 5 + 6 * pv 4 + pv 3) + 6 * pv 5 * pv 3)
              ((18 * pv 0 * pv 1 + 6 * pv 2 * pv 0 + (pv 3 + 3 * pv 1) * (6 * pv 4 + pv 3)) + (6 * pv 2 + 3 * (pv 3 + 3 * pv 1) + 6 * pv 3) * pv 5) rfl
          have hR : 18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + (T + 3 * hF) * (9 * r) = B0 + b1 * x :=
            pexpr_eq_of_norm e (18 * (pv 6 + pv 7) * (pv 2 + pv 7) + 18 * (pv 2 * pv 2) + 18 * pv 5 * pv 4 + (pv 3 + 3 * pv 1) * (9 * pv 0))
              ((18 * (pv 6 + pv 7) * (pv 2 + pv 7) + 18 * (pv 2 * pv 2) + (pv 3 + 3 * pv 1) * (9 * pv 0)) + (18 * pv 4) * pv 5) rfl
          rw [hL, hR]; exact haff :
            18 * r * hF + 6 * hZ * (r + x) + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T <=
            18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + (T + 3 * hF) * (9 * r))
      let env : Nat -> Nat | 0 => hF | 1 => ds | 2 => hZ | 3 => dU | _ => wG
      have h_tlo := eval_x (hF + 2 * ds)
        (by rw [hr, ← hds]; exact pexpr_le_of_norm env thm9_tlo_x0_pair.1 thm9_tlo_x0_pair.2 thm9_tlo_x0_ok)
        (by rw [hr, ← hds]; exact pexpr_le_of_norm env thm9_tlo_xhi_pair.1 thm9_tlo_xhi_pair.2 thm9_tlo_xhi_ok)
      have h_thi := eval_x (3 * s)
        (by rw [hr, ← hds]; exact pexpr_le_of_norm env thm9_thi_x0_pair.1 thm9_thi_x0_pair.2 thm9_thi_x0_ok)
        (by rw [hr, ← hds]; exact pexpr_le_of_norm env thm9_thi_xhi_pair.1 thm9_thi_xhi_pair.2 thm9_thi_xhi_ok)
      have hT_lo : hF + 2 * ds <= 3 * t := le_of_add_le_add_right_p (c := hF) (by
        have hEq : (hF + 2 * ds) + hF = 2 * s := by
          rw [← hds]; let e0 : Nat -> Nat | 0 => hF | _ => ds
          exact pexpr_eq_of_norm e0 ((pv 0 + 2 * pv 1) + pv 0) (2 * (pv 0 + pv 1)) rfl
        rw [hEq]; exact ht_lo)
      -- Rewrite as A + T^2 <= B + C*T (note 9*r - (9*x + 6*s + 3*hF) may need moving 9*x+6*s+3*hF to RHS via adding (9*x+6*s+3*hF)*T? Wait: 9*r >= 9*x + 6*s + 3*hF only if 9*(r-x) >= 6*s+3*hF; INSTEAD prove C >= 0? Wait: x <= r - s => 9*x <= 9*r - 9*s => 9*x + 6*s + 3*hF <= 9*r - 3*s + 3*hF <= 9*r!! YES!!)
      have hC_le : 9 * x + 6 * s + 3 * hF <= 9 * r := by
        have h1 := add_le_add_p (mul_le_mul_left_p 9 hx) (mul_le_mul_left_p 3 hhs)
        let e0 : Nat -> Nat | 0 => x | 1 => s | 2 => hF | _ => r
        have hL : (9 * x + 6 * s + 3 * hF) + 3 * s = 9 * (x + s) + 3 * hF :=
          pexpr_eq_of_norm e0 ((9 * pv 0 + 6 * pv 1 + 3 * pv 2) + 3 * pv 1) (9 * (pv 0 + pv 1) + 3 * pv 2) rfl
        have hR : 9 * r + 3 * s = 9 * r + 3 * s := rfl
        exact le_of_add_le_add_right_p (c := 3 * s) (by rw [hL]; exact h1)
      cases exists_add_of_le_p hC_le with
      | intro C hC =>
          have hform : ∀ (T : Nat),
            (18 * r * hF + 6 * hZ * (r + x) + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T <=
             18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + (T + 3 * hF) * (9 * r)) ->
            (18 * r * hF + 6 * hZ * (r + x) + 3 * hF * (3 * x + 6 * s)) + T * T <=
            (18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + 27 * r * hF) + C * T := by
            intro T h
            exact le_of_add_le_add_right_p (c := (9 * x + 6 * s + 3 * hF) * T) (by
              let e : Nat -> Nat | 0 => r | 1 => hF | 2 => hZ | 3 => T | 4 => s | 5 => x | 6 => dU | 7 => wG | _ => C
              have hL : ((18 * r * hF + 6 * hZ * (r + x) + 3 * hF * (3 * x + 6 * s)) + T * T) + (9 * x + 6 * s + 3 * hF) * T =
                        18 * r * hF + 6 * hZ * (r + x) + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T :=
                pexpr_eq_of_norm e (((18 * pv 0 * pv 1 + 6 * pv 2 * (pv 0 + pv 5) + 3 * pv 1 * (3 * pv 5 + 6 * pv 4)) + pv 3 * pv 3) + (9 * pv 5 + 6 * pv 4 + 3 * pv 1) * pv 3)
                  (18 * pv 0 * pv 1 + 6 * pv 2 * (pv 0 + pv 5) + (pv 3 + 3 * pv 1) * (3 * pv 5 + 6 * pv 4 + pv 3) + 6 * pv 5 * pv 3) rfl
              have hR : ((18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + 27 * r * hF) + C * T) + (9 * x + 6 * s + 3 * hF) * T =
                        18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + (T + 3 * hF) * (9 * r) := by
                have h9r : (9 * x + 6 * s + 3 * hF) * T + C * T = 9 * r * T := by rw [← right_distrib_p, hC]
                let e2 : Nat -> Nat | 0 => 18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s | 1 => r | 2 => hF | 3 => C * T | 4 => (9 * x + 6 * s + 3 * hF) * T | _ => T
                have h1 : ((18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + 27 * r * hF) + C * T) + (9 * x + 6 * s + 3 * hF) * T =
                          (18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + 27 * r * hF) + ((9 * x + 6 * s + 3 * hF) * T + C * T) :=
                  pexpr_eq_of_norm e2 (((pv 0 + 27 * pv 1 * pv 2) + pv 3) + pv 4) ((pv 0 + 27 * pv 1 * pv 2) + (pv 4 + pv 3)) rfl
                rw [h1, h9r]
                exact pexpr_eq_of_norm e2 ((pv 0 + 27 * pv 1 * pv 2) + 9 * pv 1 * pv 5) (pv 0 + (pv 5 + 3 * pv 2) * (9 * pv 1)) rfl
              rw [hL, hR]; exact h)
          have hmid := concave_quad_le_of_endpoints_p hT_lo (mul_le_mul_left_p 3 ht_hi) (hform _ h_tlo) (hform _ h_thi)
          have h9_back : 18 * r * hF + 6 * hZ * (r + x) + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t) <=
                         18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + (3 * t + 3 * hF) * (9 * r) := by
            have hadd := add_le_add_right_p hmid ((9 * x + 6 * s + 3 * hF) * (3 * t))
            let e : Nat -> Nat | 0 => r | 1 => hF | 2 => hZ | 3 => 3 * t | 4 => s | 5 => x | 6 => dU | 7 => wG | _ => C
            have hL : ((18 * r * hF + 6 * hZ * (r + x) + 3 * hF * (3 * x + 6 * s)) + (3 * t) * (3 * t)) + (9 * x + 6 * s + 3 * hF) * (3 * t) =
                      18 * r * hF + 6 * hZ * (r + x) + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t) :=
              pexpr_eq_of_norm e (((18 * pv 0 * pv 1 + 6 * pv 2 * (pv 0 + pv 5) + 3 * pv 1 * (3 * pv 5 + 6 * pv 4)) + pv 3 * pv 3) + (9 * pv 5 + 6 * pv 4 + 3 * pv 1) * pv 3)
                (18 * pv 0 * pv 1 + 6 * pv 2 * (pv 0 + pv 5) + (pv 3 + 3 * pv 1) * (3 * pv 5 + 6 * pv 4 + pv 3) + 6 * pv 5 * pv 3) rfl
            have h9r : (9 * x + 6 * s + 3 * hF) * (3 * t) + C * (3 * t) = 9 * r * (3 * t) := by rw [← right_distrib_p, hC]
            let e2 : Nat -> Nat | 0 => 18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s | 1 => r | 2 => hF | 3 => C * (3 * t) | 4 => (9 * x + 6 * s + 3 * hF) * (3 * t) | _ => 3 * t
            have hR : ((18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + 27 * r * hF) + C * (3 * t)) + (9 * x + 6 * s + 3 * hF) * (3 * t) =
                      18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + (3 * t + 3 * hF) * (9 * r) := by
              have h1 : ((18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + 27 * r * hF) + C * (3 * t)) + (9 * x + 6 * s + 3 * hF) * (3 * t) =
                        (18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + 27 * r * hF) + ((9 * x + 6 * s + 3 * hF) * (3 * t) + C * (3 * t)) :=
                pexpr_eq_of_norm e2 (((pv 0 + 27 * pv 1 * pv 2) + pv 3) + pv 4) ((pv 0 + 27 * pv 1 * pv 2) + (pv 4 + pv 3)) rfl
              rw [h1, h9r]
              exact pexpr_eq_of_norm e2 ((pv 0 + 27 * pv 1 * pv 2) + 9 * pv 1 * pv 5) (pv 0 + (pv 5 + 3 * pv 2) * (9 * pv 1)) rfl
            rw [← hL, ← hR]; exact hadd
          have hD2_bud : 18 * D2 + 18 * (hZ * hZ) <= 6 * hZ * (r + x) := by
            have h1 := Nat.le_trans (add_le_add_right_p (mul_le_mul_left_p 18 hD2) (18 * (hZ * hZ)))
              (by
                have h2 := mul_le_mul_left_p (6 * hZ) hbud
                let e0 : Nat -> Nat | 0 => hZ | 1 => dtot | _ => r + x
                have hL : 18 * (hZ * dtot) + 18 * (hZ * hZ) = 6 * hZ * (3 * dtot + 3 * hZ) :=
                  pexpr_eq_of_norm e0 (18 * (pv 0 * pv 1) + 18 * (pv 0 * pv 0)) (6 * pv 0 * (3 * pv 1 + 3 * pv 0)) rfl
                rw [hL]; exact h2)
            exact h1
          have h9 : 9 * (2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * s + t) + 2 * x * t) + 18 * (hZ * hZ) <=
                    9 * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r)) + 18 * (hZ * hZ) := by
            let e : Nat -> Nat | 0 => r | 1 => hF | 2 => D2 | 3 => t | 4 => x | 5 => s | 6 => hZ | 7 => dU | _ => wG
            have hL : 9 * (2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * s + t) + 2 * x * t) + 18 * (hZ * hZ) =
                      (18 * D2 + 18 * (hZ * hZ)) + (18 * r * hF + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t)) :=
              pexpr_eq_of_norm e (9 * (2 * pv 0 * pv 1 + 2 * pv 2 + (pv 3 + pv 1) * (pv 4 + 2 * pv 5 + pv 3) + 2 * pv 4 * pv 3) + 18 * (pv 6 * pv 6))
                ((18 * pv 2 + 18 * (pv 6 * pv 6)) + (18 * pv 0 * pv 1 + (3 * pv 3 + 3 * pv 1) * (3 * pv 4 + 6 * pv 5 + 3 * pv 3) + 6 * pv 4 * (3 * pv 3))) rfl
            have hM : 6 * hZ * (r + x) + (18 * r * hF + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t)) =
                      18 * r * hF + 6 * hZ * (r + x) + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t) :=
              pexpr_eq_of_norm e (6 * pv 6 * (pv 0 + pv 4) + (18 * pv 0 * pv 1 + (3 * pv 3 + 3 * pv 1) * (3 * pv 4 + 6 * pv 5 + 3 * pv 3) + 6 * pv 4 * (3 * pv 3)))
                (18 * pv 0 * pv 1 + 6 * pv 6 * (pv 0 + pv 4) + (3 * pv 3 + 3 * pv 1) * (3 * pv 4 + 6 * pv 5 + 3 * pv 3) + 6 * pv 4 * (3 * pv 3)) rfl
            have hR : 18 * (dU + wG) * (hZ + wG) + 18 * (hZ * hZ) + 18 * x * s + (3 * t + 3 * hF) * (9 * r) =
                      9 * (2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r)) + 18 * (hZ * hZ) :=
              pexpr_eq_of_norm e (18 * (pv 7 + pv 8) * (pv 6 + pv 8) + 18 * (pv 6 * pv 6) + 18 * pv 4 * pv 5 + (3 * pv 3 + 3 * pv 1) * (9 * pv 0))
                (9 * (2 * (pv 7 + pv 8) * (pv 6 + pv 8) + 2 * pv 4 * pv 5 + (pv 3 + pv 1) * (3 * pv 0)) + 18 * (pv 6 * pv 6)) rfl
            rw [hL, ← hR]; exact Nat.le_trans (add_le_add_right_p hD2_bud _) (by rw [hM]; exact h9_back)
          exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 8)) (le_of_add_le_add_right_p h9)

/-- Theorem 10 (Exact Refutation of max(P1_Ab, P1_B(0)) on s in [hF, 2*hF] & Necessity of P1_Ac):
    Witness r = 10000, hF = 4276, s = 5724, x = 620, dtot = 3172, cef = 1104, hZ = 0, b = 6828:
    all Mode 0 constraints hold, yet P1_Ab = -1753360 < 0 and 2*P1_B(0) = -1745008 < 0,
    while 2*P1_Ac(0) = +14777456 > 0, proving P1_Ac is strictly necessary. -/
theorem mode0_P1Ab_P1B0_refutation_witness_necessity_of_P1Ac :
    let r := 10000; let hF := 4276; let s := 5724; let x := 620; let dtot := 3172; let cef := 1104; let b := 6828
    (s + hF = r) ∧ (x + s <= r) ∧ (hF <= s) ∧ (s <= 2 * hF) ∧
    (3 * dtot + cef = r + x) ∧ (hF = dtot + cef) ∧ (b + dtot = r) ∧
    (x * s + hF * (2 * b) + 1753360 = x * hF + hF * (hF + r)) ∧
    (2 * x * s + hF * (3 * r) + 1745008 = 2 * r * hF + hF * (x + 2 * s)) ∧
    (3 * x * hF + hF * (2 * s + 2 * hF) + 14777456 = 2 * x * s + hF * (2 * b + r)) := by
  exact ⟨rfl, nat_le_of_ble_true rfl, nat_le_of_ble_true rfl, nat_le_of_ble_true rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end OffDiagonalMatroidFiltration
