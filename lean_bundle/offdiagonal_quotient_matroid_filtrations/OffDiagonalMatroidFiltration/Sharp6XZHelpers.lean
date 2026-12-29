-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar II.3a (Internal Helpers for Theorem 12):
-- Sharp 6*X_Z P2_b Lower Bound and 2D (x, T) Concave-Quadratic Interpolation Core.
import OffDiagonalMatroidFiltration.UniversalSmallSCombo

namespace OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

theorem sharp_6XZ_P2b_lb_p
    (r s x hF XZ gam B dB dstar Sex Wdiff dU wG dtot hZ D2 b : Nat)
    (hhZ : hZ = XZ + gam) (hB : B = gam + dB) (hdt : dtot = dstar + dB)
    (hD2 : D2 = XZ * dstar + hZ * dB)
    (hb : b + dtot = r + dU + wG)
    (hg6 : gam <= 6 * XZ)
    (hWB : 8 * (B * B * B) <= 9 * XZ * ((B + Wdiff) * (B + Wdiff)))
    (hbud : 3 * dtot + 3 * hZ + Sex + Wdiff <= r + x) :
    (dU + wG) * (hZ + wG + XZ + hF) + x * s + XZ * (XZ + 2 * gam) + (x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r) <=
    ((dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) + (2 * x * XZ + hF * dtot) := by
  have h6 := sharp_zero_XZ2_blocking_6XZ XZ gam B dB Wdiff hB hg6 hWB
  have hstep1 : D2 <= XZ * (dstar + 2 * dB + gam + Wdiff) := by
    rw [hD2, hhZ, right_distrib_p XZ gam dB]
    have h1 := add_le_add_left_p (XZ * dstar) (add_le_add_left_p (XZ * dB) h6)
    let e0 : Nat -> Nat | 0 => XZ | 1 => dstar | 2 => dB | 3 => gam | _ => Wdiff
    have hR : XZ * dstar + (XZ * dB + XZ * (gam + dB + Wdiff)) = XZ * (dstar + 2 * dB + gam + Wdiff) :=
      pexpr_eq_of_norm e0 (pv 0 * pv 1 + (pv 0 * pv 2 + pv 0 * (pv 3 + pv 2 + pv 4))) (pv 0 * (pv 1 + 2 * pv 2 + pv 3 + pv 4)) rfl
    rw [← hR]; exact h1
  cases exists_add_of_le_p hbud with
  | intro bsl hbsl =>
      have hadd : ((dU + wG) * (hZ + wG + XZ + hF) + x * s + XZ * (XZ + 2 * gam) + (x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r)) + (XZ + hF) * dtot <=
                  (((dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) + (2 * x * XZ + hF * dtot)) + (XZ + hF) * dtot := by
        have hrb : (XZ + hF) * b + (XZ + hF) * dtot = (XZ + hF) * (r + (dU + wG)) := by rw [← Nat.left_distrib, hb, Nat.add_assoc]
        have hrx : r + x = 3 * dstar + 3 * dB + 3 * XZ + 3 * gam + Sex + Wdiff + bsl := by
          rw [← hbsl, hdt, hhZ]; let e0 : Nat -> Nat | 0 => dstar | 1 => dB | 2 => XZ | 3 => gam | 4 => Sex | 5 => Wdiff | _ => bsl
          exact pexpr_eq_of_norm e0 (3 * (pv 0 + pv 1) + 3 * (pv 2 + pv 3) + pv 4 + pv 5 + pv 6) (3 * pv 0 + 3 * pv 1 + 3 * pv 2 + 3 * pv 3 + pv 4 + pv 5 + pv 6) rfl
        have hmain : (dU + wG) * (hZ + wG + XZ + hF) + x * s + XZ * (XZ + 2 * gam) + (x * XZ + XZ * (2 * XZ + Sex) + XZ * (dstar + 2 * dB + gam + Wdiff) + hF * r) + (XZ + hF) * dtot <=
                     (dU + wG) * (hZ + wG) + x * s + (XZ + hF) * (r + (dU + wG)) + (2 * x * XZ + hF * dtot) := by
          have hA : (XZ + hF) * (r + (dU + wG)) + 2 * x * XZ = XZ * (r + x) + x * XZ + hF * r + (XZ + hF) * (dU + wG) := by
            let e0 : Nat -> Nat | 0 => XZ | 1 => hF | 2 => r | 3 => dU + wG | _ => x
            exact pexpr_eq_of_norm e0 ((pv 0 + pv 1) * (pv 2 + pv 3) + 2 * pv 4 * pv 0) (pv 0 * (pv 2 + pv 4) + pv 4 * pv 0 + pv 1 * pv 2 + (pv 0 + pv 1) * pv 3) rfl
          let e0 : Nat -> Nat | 0 => dU + wG | 1 => hZ + wG | 2 => XZ | 3 => hF | 4 => x | 5 => s | 6 => gam | 7 => Sex | 8 => dstar | 9 => dB | 10 => Wdiff | 11 => r | _ => bsl
          rw [hdt]
          have hR0 : (dU + wG) * (hZ + wG) + x * s + (XZ + hF) * (r + (dU + wG)) + (2 * x * XZ + hF * (dstar + dB)) =
                     (dU + wG) * (hZ + wG) + x * s + ((XZ + hF) * (r + (dU + wG)) + 2 * x * XZ) + hF * (dstar + dB) :=
            pexpr_eq_of_norm e0 (pv 0 * pv 1 + pv 4 * pv 5 + (pv 2 + pv 3) * (pv 11 + pv 0) + (2 * pv 4 * pv 2 + pv 3 * (pv 8 + pv 9)))
              (pv 0 * pv 1 + pv 4 * pv 5 + ((pv 2 + pv 3) * (pv 11 + pv 0) + 2 * pv 4 * pv 2) + pv 3 * (pv 8 + pv 9)) rfl
          rw [hR0, hA, hrx]
          exact pexpr_le_of_norm e0
            (pv 0 * (pv 1 + pv 2 + pv 3) + pv 4 * pv 5 + pv 2 * (pv 2 + 2 * pv 6) + (pv 4 * pv 2 + pv 2 * (2 * pv 2 + pv 7) + pv 2 * (pv 8 + 2 * pv 9 + pv 6 + pv 10) + pv 3 * pv 11) + (pv 2 + pv 3) * (pv 8 + pv 9))
            (pv 0 * pv 1 + pv 4 * pv 5 + (pv 2 * (3 * pv 8 + 3 * pv 9 + 3 * pv 2 + 3 * pv 6 + pv 7 + pv 10 + pv 12) + pv 4 * pv 2 + pv 3 * pv 11 + (pv 2 + pv 3) * pv 0) + pv 3 * (pv 8 + pv 9)) rfl
        have hEqR : ((dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) + (2 * x * XZ + hF * dtot) + (XZ + hF) * dtot =
                    (dU + wG) * (hZ + wG) + x * s + ((XZ + hF) * b + (XZ + hF) * dtot) + (2 * x * XZ + hF * dtot) := by
          let e0 : Nat -> Nat | 0 => (dU + wG) * (hZ + wG) + x * s | 1 => XZ | 2 => hF | 3 => b | 4 => 2 * x * XZ + hF * dtot | _ => dtot
          exact pexpr_eq_of_norm e0 ((pv 0 + pv 1 * pv 3 + pv 2 * pv 3) + pv 4 + (pv 1 + pv 2) * pv 5) (pv 0 + ((pv 1 + pv 2) * pv 3 + (pv 1 + pv 2) * pv 5) + pv 4) rfl
        rw [hEqR, hrb]
        have hD2_in : (dU + wG) * (hZ + wG + XZ + hF) + x * s + XZ * (XZ + 2 * gam) + (x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r) + (XZ + hF) * dtot <=
                      (dU + wG) * (hZ + wG + XZ + hF) + x * s + XZ * (XZ + 2 * gam) + (x * XZ + XZ * (2 * XZ + Sex) + XZ * (dstar + 2 * dB + gam + Wdiff) + hF * r) + (XZ + hF) * dtot :=
          add_le_add_right_p (add_le_add_left_p _ (add_le_add_right_p (add_le_add_left_p _ hstep1) _)) _
        exact Nat.le_trans hD2_in hmain
      exact le_of_add_le_add_right_p hadd

theorem thm12_interp_2d_p
    (r s t x hF XZ gam dU wG hZ T_hi : Nat)
    (hr : r = s + hF + hZ + dU + wG) (hhs : hF <= s) (hx : x + s <= r)
    (hle : 3 * t + hF <= 2 * s) (hThi_eq : T_hi + hF = 2 * s)
    (h00 : 18 * 0 * XZ + 18 * r * hF + (0 + 3 * hF) * (3 * 0 + 6 * s + 0) + 6 * 0 * 0 + 3 * (hF + 2 * hZ) * (r + 0) <=
           9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * 0 * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (0 + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ)
    (h01 : let M := hF + hZ + dU + wG
           18 * M * XZ + 18 * r * hF + (0 + 3 * hF) * (3 * M + 6 * s + 0) + 6 * M * 0 + 3 * (hF + 2 * hZ) * (r + M) <=
           9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * M * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (0 + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ)
    (h10 : 18 * 0 * XZ + 18 * r * hF + (T_hi + 3 * hF) * (3 * 0 + 6 * s + T_hi) + 6 * 0 * T_hi + 3 * (hF + 2 * hZ) * (r + 0) <=
           9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * 0 * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T_hi + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ)
    (h11 : let M := hF + hZ + dU + wG
           18 * M * XZ + 18 * r * hF + (T_hi + 3 * hF) * (3 * M + 6 * s + T_hi) + 6 * M * T_hi + 3 * (hF + 2 * hZ) * (r + M) <=
           9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * M * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T_hi + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ) :
    18 * x * XZ + 18 * r * hF + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t) + 3 * (hF + 2 * hZ) * (r + x) <=
    9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (3 * t + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ := by
  let M := hF + hZ + dU + wG
  have hxM : x <= M := le_of_add_le_add_right_p (c := s) (by
    have hM : M + s = r := by
      rw [hr]; let e0 : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | 3 => dU | _ => wG
      exact pexpr_eq_of_norm e0 ((pv 1 + pv 2 + pv 3 + pv 4) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3 + pv 4) rfl
    rw [hM]; exact hx)
  have eval_x := fun (T : Nat)
    (h0 : 18 * 0 * XZ + 18 * r * hF + (T + 3 * hF) * (3 * 0 + 6 * s + T) + 6 * 0 * T + 3 * (hF + 2 * hZ) * (r + 0) <=
          9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * 0 * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ)
    (hM : 18 * M * XZ + 18 * r * hF + (T + 3 * hF) * (3 * M + 6 * s + T) + 6 * M * T + 3 * (hF + 2 * hZ) * (r + M) <=
          9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * M * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ) =>
    let A0 := 18 * r * hF + (T + 3 * hF) * (6 * s + T) + 3 * (hF + 2 * hZ) * r
    let B0 := 9 * (dU + wG) * (hZ + wG + XZ + hF) + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ
    let a1 := 18 * XZ + 3 * (T + 3 * hF) + 6 * T + 3 * (hF + 2 * hZ)
    let b1 := 27 * s
    have h0' : A0 <= B0 := by
      let e0 : Nat -> Nat | 0 => r | 1 => hF | 2 => T | 3 => s | 4 => hZ | 5 => XZ | 6 => 9 * (dU + wG) * (hZ + wG + XZ + hF) | 7 => 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ | _ => 0
      have hL0 : A0 = 18 * 0 * XZ + 18 * r * hF + (T + 3 * hF) * (3 * 0 + 6 * s + T) + 6 * 0 * T + 3 * (hF + 2 * hZ) * (r + 0) :=
        pexpr_eq_of_norm e0 (18 * pv 0 * pv 1 + (pv 2 + 3 * pv 1) * (6 * pv 3 + pv 2) + 3 * (pv 1 + 2 * pv 4) * pv 0)
          (18 * 0 * pv 5 + 18 * pv 0 * pv 1 + (pv 2 + 3 * pv 1) * (3 * 0 + 6 * pv 3 + pv 2) + 6 * 0 * pv 2 + 3 * (pv 1 + 2 * pv 4) * (pv 0 + 0)) rfl
      have hR0 : 9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * 0 * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ = B0 := by
        let eR : Nat -> Nat | 0 => 9 * (dU + wG) * (hZ + wG + XZ + hF) | 1 => s | 2 => 9 * XZ * (XZ + 2 * gam) | 3 => 18 * (dU + wG) * (hZ + wG) | 4 => (T + 3 * hF) * (9 * r) | _ => 9 * (hF + 2 * hZ) * hZ
        exact pexpr_eq_of_norm eR (pv 0 + 27 * 0 * pv 1 + pv 2 + pv 3 + pv 4 + pv 5) (pv 0 + pv 2 + pv 3 + pv 4 + pv 5) rfl
      rw [hL0, ← hR0]; exact h0
    have haff := affine_le_of_endpoints_p (A0 := A0) (B0 := B0) (a1 := a1) (b1 := b1) hxM h0' (by
      let e : Nat -> Nat | 0 => r | 1 => hF | 2 => T | 3 => s | 4 => hZ | 5 => XZ | _ => M
      have hL : A0 + a1 * M = 18 * M * XZ + 18 * r * hF + (T + 3 * hF) * (3 * M + 6 * s + T) + 6 * M * T + 3 * (hF + 2 * hZ) * (r + M) :=
        pexpr_eq_of_norm e ((18 * pv 0 * pv 1 + (pv 2 + 3 * pv 1) * (6 * pv 3 + pv 2) + 3 * (pv 1 + 2 * pv 4) * pv 0) + (18 * pv 5 + 3 * (pv 2 + 3 * pv 1) + 6 * pv 2 + 3 * (pv 1 + 2 * pv 4)) * pv 6)
          (18 * pv 6 * pv 5 + 18 * pv 0 * pv 1 + (pv 2 + 3 * pv 1) * (3 * pv 6 + 6 * pv 3 + pv 2) + 6 * pv 6 * pv 2 + 3 * (pv 1 + 2 * pv 4) * (pv 0 + pv 6)) rfl
      have hR : B0 + b1 * M = 9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * M * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ := by
        let e2 : Nat -> Nat | 0 => 9 * (dU + wG) * (hZ + wG + XZ + hF) | 1 => 9 * XZ * (XZ + 2 * gam) | 2 => 18 * (dU + wG) * (hZ + wG) | 3 => (T + 3 * hF) * (9 * r) | 4 => 9 * (hF + 2 * hZ) * hZ | 5 => M | _ => s
        exact pexpr_eq_of_norm e2 ((pv 0 + pv 1 + pv 2 + pv 3 + pv 4) + (27 * pv 6) * pv 5) (pv 0 + 27 * pv 5 * pv 6 + pv 1 + pv 2 + pv 3 + pv 4) rfl
      rw [hL, hR]; exact hM)
    (by
      let e : Nat -> Nat | 0 => r | 1 => hF | 2 => T | 3 => s | 4 => hZ | 5 => XZ | _ => x
      have hL : 18 * x * XZ + 18 * r * hF + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T + 3 * (hF + 2 * hZ) * (r + x) = A0 + a1 * x :=
        pexpr_eq_of_norm e (18 * pv 6 * pv 5 + 18 * pv 0 * pv 1 + (pv 2 + 3 * pv 1) * (3 * pv 6 + 6 * pv 3 + pv 2) + 6 * pv 6 * pv 2 + 3 * (pv 1 + 2 * pv 4) * (pv 0 + pv 6))
          ((18 * pv 0 * pv 1 + (pv 2 + 3 * pv 1) * (6 * pv 3 + pv 2) + 3 * (pv 1 + 2 * pv 4) * pv 0) + (18 * pv 5 + 3 * (pv 2 + 3 * pv 1) + 6 * pv 2 + 3 * (pv 1 + 2 * pv 4)) * pv 6) rfl
      have hR : 9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ = B0 + b1 * x := by
        let e2 : Nat -> Nat | 0 => 9 * (dU + wG) * (hZ + wG + XZ + hF) | 1 => 9 * XZ * (XZ + 2 * gam) | 2 => 18 * (dU + wG) * (hZ + wG) | 3 => (T + 3 * hF) * (9 * r) | 4 => 9 * (hF + 2 * hZ) * hZ | 5 => x | _ => s
        exact pexpr_eq_of_norm e2 (pv 0 + 27 * pv 5 * pv 6 + pv 1 + pv 2 + pv 3 + pv 4) ((pv 0 + pv 1 + pv 2 + pv 3 + pv 4) + (27 * pv 6) * pv 5) rfl
      rw [hL, hR]; exact haff :
        18 * x * XZ + 18 * r * hF + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T + 3 * (hF + 2 * hZ) * (r + x) <=
        9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ)
  have hx0 := eval_x 0 h00 h01
  have hx1 := eval_x T_hi h10 h11
  have hT_hi : 3 * t <= T_hi := le_of_add_le_add_right_p (c := hF) (by rw [hThi_eq]; exact hle)
  have hC_le : 9 * x + 6 * s + 3 * hF <= 9 * r := le_of_add_le_add_right_p (c := 3 * s) (by
    have h1 := add_le_add_p (mul_le_mul_left_p 9 hx) (mul_le_mul_left_p 3 hhs)
    let e0 : Nat -> Nat | 0 => x | 1 => s | _ => hF
    have hL : (9 * x + 6 * s + 3 * hF) + 3 * s = 9 * (x + s) + 3 * hF :=
      pexpr_eq_of_norm e0 ((9 * pv 0 + 6 * pv 1 + 3 * pv 2) + 3 * pv 1) (9 * (pv 0 + pv 1) + 3 * pv 2) rfl
    rw [hL]; exact h1)
  cases exists_add_of_le_p hC_le with
  | intro C hC =>
      have hform : ∀ (T : Nat),
          (18 * x * XZ + 18 * r * hF + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T + 3 * (hF + 2 * hZ) * (r + x) <=
           9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ) ->
          (18 * x * XZ + 18 * r * hF + 3 * (hF + 2 * hZ) * (r + x) + 3 * hF * (3 * x + 6 * s)) + T * T <=
          (9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + 9 * (hF + 2 * hZ) * hZ + 27 * r * hF) + C * T := by
        intro T h
        exact le_of_add_le_add_right_p (c := (9 * x + 6 * s + 3 * hF) * T) (by
          let e : Nat -> Nat | 0 => 18 * x * XZ + 18 * r * hF + 3 * (hF + 2 * hZ) * (r + x) | 1 => hF | 2 => x | 3 => s | _ => T
          have hL : ((18 * x * XZ + 18 * r * hF + 3 * (hF + 2 * hZ) * (r + x) + 3 * hF * (3 * x + 6 * s)) + T * T) + (9 * x + 6 * s + 3 * hF) * T =
                    (18 * x * XZ + 18 * r * hF + 3 * (hF + 2 * hZ) * (r + x)) + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T :=
            pexpr_eq_of_norm e (((pv 0 + 3 * pv 1 * (3 * pv 2 + 6 * pv 3)) + pv 4 * pv 4) + (9 * pv 2 + 6 * pv 3 + 3 * pv 1) * pv 4)
              (pv 0 + (pv 4 + 3 * pv 1) * (3 * pv 2 + 6 * pv 3 + pv 4) + 6 * pv 2 * pv 4) rfl
          have hL' : (18 * x * XZ + 18 * r * hF + 3 * (hF + 2 * hZ) * (r + x)) + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T =
                     18 * x * XZ + 18 * r * hF + (T + 3 * hF) * (3 * x + 6 * s + T) + 6 * x * T + 3 * (hF + 2 * hZ) * (r + x) := by
            let e4 : Nat -> Nat | 0 => 18 * x * XZ + 18 * r * hF | 1 => (T + 3 * hF) * (3 * x + 6 * s + T) | 2 => 6 * x * T | _ => 3 * (hF + 2 * hZ) * (r + x)
            exact pexpr_eq_of_norm e4 ((pv 0 + pv 3) + pv 1 + pv 2) (pv 0 + pv 1 + pv 2 + pv 3) rfl
          have h9r : (9 * x + 6 * s + 3 * hF) * T + C * T = 9 * r * T := by rw [← right_distrib_p, hC]
          let e2 : Nat -> Nat | 0 => 9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + 9 * (hF + 2 * hZ) * hZ | 1 => r | 2 => hF | 3 => C * T | 4 => (9 * x + 6 * s + 3 * hF) * T | _ => T
          have hR : ((9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + 9 * (hF + 2 * hZ) * hZ + 27 * r * hF) + C * T) + (9 * x + 6 * s + 3 * hF) * T =
                    9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (T + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ := by
            have h1 : ((9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + 9 * (hF + 2 * hZ) * hZ + 27 * r * hF) + C * T) + (9 * x + 6 * s + 3 * hF) * T =
                      (9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + 9 * (hF + 2 * hZ) * hZ + 27 * r * hF) + ((9 * x + 6 * s + 3 * hF) * T + C * T) :=
              pexpr_eq_of_norm e2 (((pv 0 + 27 * pv 1 * pv 2) + pv 3) + pv 4) ((pv 0 + 27 * pv 1 * pv 2) + (pv 4 + pv 3)) rfl
            rw [h1, h9r]
            let e3 : Nat -> Nat | 0 => 9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) | 1 => 9 * (hF + 2 * hZ) * hZ | 2 => r | 3 => hF | _ => T
            exact pexpr_eq_of_norm e3 (((pv 0 + pv 1) + 27 * pv 2 * pv 3) + 9 * pv 2 * pv 4) (pv 0 + (pv 4 + 3 * pv 3) * (9 * pv 2) + pv 1) rfl
          rw [hL, hL', hR]; exact h)
      have hmid := concave_quad_le_of_endpoints_p (zero_le_p (3 * t)) hT_hi (hform 0 hx0) (hform T_hi hx1)
      have hback := add_le_add_right_p hmid ((9 * x + 6 * s + 3 * hF) * (3 * t))
      let e : Nat -> Nat | 0 => 18 * x * XZ + 18 * r * hF + 3 * (hF + 2 * hZ) * (r + x) | 1 => hF | 2 => x | 3 => s | _ => 3 * t
      have hL : ((18 * x * XZ + 18 * r * hF + 3 * (hF + 2 * hZ) * (r + x) + 3 * hF * (3 * x + 6 * s)) + (3 * t) * (3 * t)) + (9 * x + 6 * s + 3 * hF) * (3 * t) =
                18 * x * XZ + 18 * r * hF + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t) + 3 * (hF + 2 * hZ) * (r + x) := by
        have h1 : ((18 * x * XZ + 18 * r * hF + 3 * (hF + 2 * hZ) * (r + x) + 3 * hF * (3 * x + 6 * s)) + (3 * t) * (3 * t)) + (9 * x + 6 * s + 3 * hF) * (3 * t) =
                  (18 * x * XZ + 18 * r * hF + 3 * (hF + 2 * hZ) * (r + x)) + (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) + 6 * x * (3 * t) :=
          pexpr_eq_of_norm e (((pv 0 + 3 * pv 1 * (3 * pv 2 + 6 * pv 3)) + pv 4 * pv 4) + (9 * pv 2 + 6 * pv 3 + 3 * pv 1) * pv 4)
            (pv 0 + (pv 4 + 3 * pv 1) * (3 * pv 2 + 6 * pv 3 + pv 4) + 6 * pv 2 * pv 4) rfl
        let e4 : Nat -> Nat | 0 => 18 * x * XZ + 18 * r * hF | 1 => (3 * t + 3 * hF) * (3 * x + 6 * s + 3 * t) | 2 => 6 * x * (3 * t) | _ => 3 * (hF + 2 * hZ) * (r + x)
        exact Eq.trans h1 (pexpr_eq_of_norm e4 ((pv 0 + pv 3) + pv 1 + pv 2) (pv 0 + pv 1 + pv 2 + pv 3) rfl)
      have h9r : (9 * x + 6 * s + 3 * hF) * (3 * t) + C * (3 * t) = 9 * r * (3 * t) := by rw [← right_distrib_p, hC]
      let e2 : Nat -> Nat | 0 => 9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + 9 * (hF + 2 * hZ) * hZ | 1 => r | 2 => hF | 3 => C * (3 * t) | 4 => (9 * x + 6 * s + 3 * hF) * (3 * t) | _ => 3 * t
      have hR : ((9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + 9 * (hF + 2 * hZ) * hZ + 27 * r * hF) + C * (3 * t)) + (9 * x + 6 * s + 3 * hF) * (3 * t) =
                9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + (3 * t + 3 * hF) * (9 * r) + 9 * (hF + 2 * hZ) * hZ := by
        have h1 : ((9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + 9 * (hF + 2 * hZ) * hZ + 27 * r * hF) + C * (3 * t)) + (9 * x + 6 * s + 3 * hF) * (3 * t) =
                  (9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) + 9 * (hF + 2 * hZ) * hZ + 27 * r * hF) + ((9 * x + 6 * s + 3 * hF) * (3 * t) + C * (3 * t)) :=
          pexpr_eq_of_norm e2 (((pv 0 + 27 * pv 1 * pv 2) + pv 3) + pv 4) ((pv 0 + 27 * pv 1 * pv 2) + (pv 4 + pv 3)) rfl
        rw [h1, h9r]
        let e3 : Nat -> Nat | 0 => 9 * (dU + wG) * (hZ + wG + XZ + hF) + 27 * x * s + 9 * XZ * (XZ + 2 * gam) + 18 * (dU + wG) * (hZ + wG) | 1 => 9 * (hF + 2 * hZ) * hZ | 2 => r | 3 => hF | _ => 3 * t
        exact pexpr_eq_of_norm e3 (((pv 0 + pv 1) + 27 * pv 2 * pv 3) + 9 * pv 2 * pv 4) (pv 0 + (pv 4 + 3 * pv 3) * (9 * pv 2) + pv 1) rfl
      rw [← hL, ← hR]; exact hback

end OffDiagonalMatroidFiltration.Internal
