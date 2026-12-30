-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar II.4a (Theorem 13):
-- Sharp 6*XZ Closure 5A (hF >= 2*XZ), Complete 5*XZ Closures 5A & 6A, and Exact gam = 6*XZ Refutation Witness.
import OffDiagonalMatroidFiltration.Sharp6XZLowHFCombo

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def t13a_x0 : PExpr × PExpr :=
  let XZ := pv 0; let dh := pv 1; let ds := pv 2; let gam := pv 3; let dU := pv 4; let wG := pv 5
  let hF := 2 * XZ + dh; let s := 2 * hF + ds; let hZ := XZ + gam; let r := s + hF + hZ + dU + wG
  (3 * hF * hF + 3 * XZ * r + (3 * XZ + 2 * dh) * r,
   3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * hF * r + 3 * XZ * (3 * XZ + 2 * gam) + 3 * (3 * XZ + 2 * dh) * hZ)

private def t13a_x1 : PExpr × PExpr :=
  let XZ := pv 0; let dh := pv 1; let ds := pv 2; let gam := pv 3; let dU := pv 4; let wG := pv 5
  let hF := 2 * XZ + dh; let s := 2 * hF + ds; let hZ := XZ + gam; let r := s + hF + hZ + dU + wG
  let x := hF + hZ + dU + wG
  (3 * x * hF + 3 * hF * hF + 3 * XZ * (r + x) + (3 * XZ + 2 * dh) * (r + x),
   3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * x * s + 3 * hF * r + 3 * XZ * (3 * XZ + 2 * gam) + 3 * (3 * XZ + 2 * dh) * hZ)

private theorem t13a_0_ok : polyLe (normExpr t13a_x0.1) (normExpr t13a_x0.2) = true := rfl
private theorem t13a_1_ok : polyLe (normExpr t13a_x1.1) (normExpr t13a_x1.2) = true := rfl

private def t13b_x0 : PExpr × PExpr :=
  let XZ := pv 0; let dh := pv 1; let ds := pv 2; let gam := pv 3; let dU := pv 4; let wG := pv 5
  let hF := XZ + dh; let s := 2 * hF + ds; let hZ := XZ + gam; let r := s + hF + hZ + dU + wG
  (3 * hF * hF + 3 * XZ * r + (2 * dh) * r,
   3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * hF * r + 3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ)

private def t13b_x1 : PExpr × PExpr :=
  let XZ := pv 0; let dh := pv 1; let ds := pv 2; let gam := pv 3; let dU := pv 4; let wG := pv 5
  let hF := XZ + dh; let s := 2 * hF + ds; let hZ := XZ + gam; let r := s + hF + hZ + dU + wG
  let x := hF + hZ + dU + wG
  (3 * x * hF + 3 * hF * hF + 3 * XZ * (r + x) + (2 * dh) * (r + x),
   3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * x * s + 3 * hF * r + 3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ)

private theorem t13b_0_ok : polyLe (normExpr t13b_x0.1) (normExpr t13b_x0.2) = true := rfl
private theorem t13b_1_ok : polyLe (normExpr t13b_x1.1) (normExpr t13b_x1.2) = true := rfl

/-- Theorem 13 (Sharp 6*XZ Closure 5A for hF >= 2*XZ, Complete 5*XZ Closures 5A & 6A, and Exact gam = 6*XZ Refutation Witness):
    (a) Upgrades Closure 5A (P1_Ab >= 0) to ALL gam <= 6*XZ whenever hF >= 2*XZ, s >= 2*hF.
    (b) Proves complete 5*XZ Closure 5A (P1_Ab >= 0 for hF >= XZ, s >= 2*hF) and Closure 6A (P2_b >= 0 for hF <= XZ, s >= 2*XZ).
    (c) Proves exact sharpness witness at gam = 6*XZ, hF = XZ (XZ = 100, gam = 600, dB = 1850, r = 16634)
        where P1_Ab = -11600 < 0, P2_b = -21600 < 0, 2*P1_B(0) = -4093400 < 0,
        and 2*P1_Ac(0) = -1156600 < 0 simultaneously. -/
theorem sharp_6XZ_closure5A_hF_ge_2XZ_and_5XZ_closures_with_sharpness_witness
    (r s x hF XZ gam B dB dstar Sex Wdiff dU wG dtot hZ D2 b : Nat)
    (hhZ : hZ = XZ + gam) (hB : B = gam + dB) (hdt : dtot = dstar + dB)
    (hD2 : D2 = XZ * dstar + hZ * dB)
    (hr : r = s + hF + hZ + dU + wG)
    (hb : b + dtot = r + dU + wG)
    (hx : x + s <= r)
    (hWB : 8 * (B * B * B) <= 9 * XZ * ((B + Wdiff) * (B + Wdiff)))
    (hbud : 3 * dtot + 3 * hZ + Sex + Wdiff <= r + x) :
    (gam <= 6 * XZ -> 2 * XZ <= hF -> 2 * hF <= s ->
      x * hF + hF * (hF + r) + D2 <= (dU + wG) * (hZ + wG) + x * s + hF * (2 * b)) ∧
    (gam <= 5 * XZ -> XZ <= hF -> 2 * hF <= s ->
      x * hF + hF * (hF + r) + D2 <= (dU + wG) * (hZ + wG) + x * s + hF * (2 * b)) ∧
    (gam <= 5 * XZ -> hF <= XZ -> 2 * XZ <= s ->
      x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r <= (dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) ∧
    (let rw := 16634; let sw := 15834; let hFw := 100; let XZw := 100; let gamw := 600; let dBw := 1850; let Ww := 8984
     let Bw := gamw + dBw; let hZw := XZw + gamw; let bw := rw - dBw; let D2w := hZw * dBw
     8 * (Bw * Bw * Bw) <= 9 * XZw * ((Bw + Ww) * (Bw + Ww)) ∧
     3 * dBw + 3 * hZw + Ww = rw ∧
     hFw * (2 * bw) + 11600 = hFw * (hFw + rw) + D2w ∧
     XZw * bw + hFw * bw + 21600 = XZw * (2 * XZw) + D2w + hFw * rw ∧
     hFw * (3 * rw) + 4093400 = 2 * rw * hFw + 2 * D2w + hFw * (2 * sw) ∧
     hFw * (2 * bw + rw) + 1156600 = hFw * (2 * sw + 2 * hFw) + 2 * D2w) := by
  let M := hF + hZ + dU + wG
  have hxM : x <= M := le_of_add_le_add_right_p (c := s) (by
    have hM : M + s = r := by
      rw [hr]; let e0 : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | 3 => dU | _ => wG
      exact pexpr_eq_of_norm e0 ((pv 1 + pv 2 + pv 3 + pv 4) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3 + pv 4) rfl
    rw [hM]; exact hx)
  have hbud_base : 3 * dtot + 3 * hZ <= r + x := Nat.le_trans (le_add_right_p (3 * dtot + 3 * hZ) (Sex + Wdiff)) (by rw [← Nat.add_assoc]; exact hbud)
  have hbud_W : 3 * dtot + 3 * hZ + Wdiff <= r + x := Nat.le_trans (by
    let e0 : Nat -> Nat | 0 => 3 * dtot + 3 * hZ | 1 => Sex | _ => Wdiff
    exact pexpr_le_of_norm e0 (pv 0 + pv 2) (pv 0 + pv 1 + pv 2) rfl) hbud
  refine ⟨?_, ?_, ?_, ⟨nat_le_of_ble_true rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro hg6 h2X h2hF
    cases exists_add_of_le_p h2X with
    | intro dh hdh =>
        cases exists_add_of_le_p h2hF with
        | intro ds hds =>
            let cD := 3 * XZ + 2 * dh
            let env : Nat -> Nat | 0 => XZ | 1 => dh | 2 => ds | 3 => gam | 4 => dU | _ => wG
            have h0 : 3 * hF * hF + 3 * XZ * r + cD * r <= 3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * hF * r + 3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ := by
              dsimp only [cD]; rw [hr, hhZ, ← hds, ← hdh]; exact pexpr_le_of_norm env t13a_x0.1 t13a_x0.2 t13a_0_ok
            have hM : 3 * M * hF + 3 * hF * hF + 3 * XZ * (r + M) + cD * (r + M) <= 3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * M * s + 3 * hF * r + 3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ := by
              dsimp only [M, cD]; rw [hr, hhZ, ← hds, ← hdh]; exact pexpr_le_of_norm env t13a_x1.1 t13a_x1.2 t13a_1_ok
            have haff := affine_le_of_endpoints_p (A0 := 3 * hF * hF + 3 * XZ * r + cD * r) (B0 := 3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * hF * r + 3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ)
              (a1 := 3 * hF + 3 * XZ + cD) (b1 := 3 * s) hxM h0 (by
                let e : Nat -> Nat | 0 => hF | 1 => XZ | 2 => r | 3 => cD | 4 => M | 5 => 3 * (dU + wG) * (hZ + wG + 2 * hF) | 6 => 3 * XZ * (3 * XZ + 2 * gam) | 7 => 3 * cD * hZ | _ => s
                have hL : (3 * hF * hF + 3 * XZ * r + cD * r) + (3 * hF + 3 * XZ + cD) * M = 3 * M * hF + 3 * hF * hF + 3 * XZ * (r + M) + cD * (r + M) :=
                  pexpr_eq_of_norm e ((3 * pv 0 * pv 0 + 3 * pv 1 * pv 2 + pv 3 * pv 2) + (3 * pv 0 + 3 * pv 1 + pv 3) * pv 4) (3 * pv 4 * pv 0 + 3 * pv 0 * pv 0 + 3 * pv 1 * (pv 2 + pv 4) + pv 3 * (pv 2 + pv 4)) rfl
                have hR : (3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * hF * r + 3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ) + 3 * s * M = 3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * M * s + 3 * hF * r + 3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ :=
                  pexpr_eq_of_norm e ((pv 5 + 3 * pv 0 * pv 2 + pv 6 + pv 7) + 3 * pv 8 * pv 4) (pv 5 + 3 * pv 4 * pv 8 + 3 * pv 0 * pv 2 + pv 6 + pv 7) rfl
                rw [hL, hR]; exact hM)
            have h6 := sharp_zero_XZ2_blocking_6XZ XZ gam B dB Wdiff hB hg6 hWB
            have hD2_u : D2 <= XZ * (2 * dtot + gam + Wdiff) := by
              rw [hD2, hhZ, hdt, right_distrib_p XZ gam dB]
              have h1 := add_le_add_left_p (XZ * dstar) (add_le_add_left_p (XZ * dB) h6)
              let e0 : Nat -> Nat | 0 => XZ | 1 => dstar | 2 => dB | 3 => gam | _ => Wdiff
              exact Nat.le_trans h1 (pexpr_le_of_norm e0 (pv 0 * pv 1 + (pv 0 * pv 2 + pv 0 * (pv 3 + pv 2 + pv 4))) (pv 0 * (2 * (pv 1 + pv 2) + pv 3 + pv 4)) rfl)
            have hbud_all := add_le_add_p (mul_le_mul_left_p (3 * XZ) hbud_W) (mul_le_mul_left_p cD hbud_base)
            have hstep : 3 * (x * hF + hF * (hF + r) + D2) + 6 * hF * dtot + (3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ) <=
                         3 * ((dU + wG) * (hZ + wG) + x * s + hF * (2 * b)) + 6 * hF * dtot + (3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ) := by
              have h2b : 6 * hF * b + 6 * hF * dtot = 6 * hF * r + 6 * hF * (dU + wG) := by
                rw [← Nat.left_distrib, hb]; let e0 : Nat -> Nat | 0 => hF | 1 => r | 2 => dU | _ => wG
                exact pexpr_eq_of_norm e0 (6 * pv 0 * (pv 1 + pv 2 + pv 3)) (6 * pv 0 * pv 1 + 6 * pv 0 * (pv 2 + pv 3)) rfl
              have h2hF_eq : 6 * hF = 3 * XZ + 3 * cD := by
                rw [← hdh]; let e0 : Nat -> Nat | 0 => XZ | _ => dh
                exact pexpr_eq_of_norm e0 (6 * (2 * pv 0 + pv 1)) (3 * pv 0 + 3 * (3 * pv 0 + 2 * pv 1)) rfl
              have hmid : 3 * D2 + 6 * hF * dtot + (3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ) <= 3 * XZ * (r + x) + cD * (r + x) := by
                have h1 := add_le_add_right_p (add_le_add_right_p (mul_le_mul_left_p 3 hD2_u) (6 * hF * dtot)) (3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ)
                have hEq : 3 * (XZ * (2 * dtot + gam + Wdiff)) + 6 * hF * dtot + (3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ) =
                           3 * XZ * (3 * dtot + 3 * (XZ + gam) + Wdiff) + cD * (3 * dtot + 3 * (XZ + gam)) := by
                  rw [hhZ, h2hF_eq]
                  let e0 : Nat -> Nat | 0 => XZ | 1 => dtot | 2 => gam | 3 => Wdiff | _ => cD
                  exact pexpr_eq_of_norm e0 (3 * (pv 0 * (2 * pv 1 + pv 2 + pv 3)) + (3 * pv 0 + 3 * pv 4) * pv 1 + (3 * pv 0 * (3 * pv 0 + 2 * pv 2) + 3 * pv 4 * (pv 0 + pv 2)))
                    (3 * pv 0 * (3 * pv 1 + 3 * (pv 0 + pv 2) + pv 3) + pv 4 * (3 * pv 1 + 3 * (pv 0 + pv 2))) rfl
                rw [hEq, ← hhZ] at h1; exact Nat.le_trans h1 hbud_all
              let eL : Nat -> Nat | 0 => x | 1 => hF | 2 => r | 3 => D2 | 4 => dtot | 5 => 3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ | 6 => XZ | _ => cD
              have hL1 : 3 * (x * hF + hF * (hF + r) + D2) + 6 * hF * dtot + (3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ) =
                         (3 * x * hF + 3 * hF * hF + 3 * hF * r) + (3 * D2 + 6 * hF * dtot + (3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ)) :=
                pexpr_eq_of_norm eL (3 * (pv 0 * pv 1 + pv 1 * (pv 1 + pv 2) + pv 3) + 6 * pv 1 * pv 4 + pv 5) ((3 * pv 0 * pv 1 + 3 * pv 1 * pv 1 + 3 * pv 1 * pv 2) + (3 * pv 3 + 6 * pv 1 * pv 4 + pv 5)) rfl
              have hL2 : (3 * x * hF + 3 * hF * hF + 3 * hF * r) + (3 * XZ * (r + x) + cD * (r + x)) =
                         ((3 * hF * hF + 3 * XZ * r + cD * r) + (3 * hF + 3 * XZ + cD) * x) + 3 * hF * r :=
                pexpr_eq_of_norm eL ((3 * pv 0 * pv 1 + 3 * pv 1 * pv 1 + 3 * pv 1 * pv 2) + (3 * pv 6 * (pv 2 + pv 0) + pv 7 * (pv 2 + pv 0)))
                  (((3 * pv 1 * pv 1 + 3 * pv 6 * pv 2 + pv 7 * pv 2) + (3 * pv 1 + 3 * pv 6 + pv 7) * pv 0) + 3 * pv 1 * pv 2) rfl
              let eR : Nat -> Nat | 0 => dU + wG | 1 => hZ + wG | 2 => x | 3 => s | 4 => hF | 5 => b | 6 => dtot | 7 => 3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ | _ => r
              have hR1 : 3 * ((dU + wG) * (hZ + wG) + x * s + hF * (2 * b)) + 6 * hF * dtot + (3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ) =
                         3 * (dU + wG) * (hZ + wG) + 3 * x * s + (6 * hF * b + 6 * hF * dtot) + (3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ) :=
                pexpr_eq_of_norm eR (3 * (pv 0 * pv 1 + pv 2 * pv 3 + pv 4 * (2 * pv 5)) + 6 * pv 4 * pv 6 + pv 7) (3 * pv 0 * pv 1 + 3 * pv 2 * pv 3 + (6 * pv 4 * pv 5 + 6 * pv 4 * pv 6) + pv 7) rfl
              have hR2 : 3 * (dU + wG) * (hZ + wG) + 3 * x * s + (6 * hF * r + 6 * hF * (dU + wG)) + (3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ) =
                         ((3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * hF * r + 3 * XZ * (3 * XZ + 2 * gam) + 3 * cD * hZ) + 3 * s * x) + 3 * hF * r := by
                let eR2 : Nat -> Nat | 0 => dU + wG | 1 => hZ + wG | 2 => x | 3 => s | 4 => hF | 5 => r | 6 => 3 * XZ * (3 * XZ + 2 * gam) | _ => 3 * cD * hZ
                exact pexpr_eq_of_norm eR2 (3 * pv 0 * pv 1 + 3 * pv 2 * pv 3 + (6 * pv 4 * pv 5 + 6 * pv 4 * pv 0) + (pv 6 + pv 7))
                  (((3 * pv 0 * (pv 1 + 2 * pv 4) + 3 * pv 4 * pv 5 + pv 6 + pv 7) + 3 * pv 3 * pv 2) + 3 * pv 4 * pv 5) rfl
              rw [hL1, hR1, h2b, hR2]
              exact Nat.le_trans (add_le_add_left_p _ hmid) (by rw [hL2]; exact add_le_add_right_p haff _)
            exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 2)) (le_of_add_le_add_right_p (le_of_add_le_add_right_p hstep))
  · intro hg5 hXhF h2hF
    cases exists_add_of_le_p hXhF with
    | intro dh hdh =>
        cases exists_add_of_le_p h2hF with
        | intro ds hds =>
            let env : Nat -> Nat | 0 => XZ | 1 => dh | 2 => ds | 3 => gam | 4 => dU | _ => wG
            have h0 : 3 * hF * hF + 3 * XZ * r + (2 * dh) * r <= 3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * hF * r + 3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ := by
              rw [hr, hhZ, ← hds, ← hdh]; exact pexpr_le_of_norm env t13b_x0.1 t13b_x0.2 t13b_0_ok
            have hM : 3 * M * hF + 3 * hF * hF + 3 * XZ * (r + M) + (2 * dh) * (r + M) <= 3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * M * s + 3 * hF * r + 3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ := by
              dsimp only [M]; rw [hr, hhZ, ← hds, ← hdh]; exact pexpr_le_of_norm env t13b_x1.1 t13b_x1.2 t13b_1_ok
            have haff := affine_le_of_endpoints_p (A0 := 3 * hF * hF + 3 * XZ * r + (2 * dh) * r) (B0 := 3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * hF * r + 3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ)
              (a1 := 3 * hF + 3 * XZ + 2 * dh) (b1 := 3 * s) hxM h0 (by
                let e : Nat -> Nat | 0 => hF | 1 => XZ | 2 => r | 3 => 2 * dh | 4 => M | 5 => 3 * (dU + wG) * (hZ + wG + 2 * hF) | 6 => 3 * XZ * (2 * XZ) | 7 => 3 * (2 * dh) * hZ | _ => s
                have hL : (3 * hF * hF + 3 * XZ * r + (2 * dh) * r) + (3 * hF + 3 * XZ + 2 * dh) * M = 3 * M * hF + 3 * hF * hF + 3 * XZ * (r + M) + (2 * dh) * (r + M) :=
                  pexpr_eq_of_norm e ((3 * pv 0 * pv 0 + 3 * pv 1 * pv 2 + pv 3 * pv 2) + (3 * pv 0 + 3 * pv 1 + pv 3) * pv 4) (3 * pv 4 * pv 0 + 3 * pv 0 * pv 0 + 3 * pv 1 * (pv 2 + pv 4) + pv 3 * (pv 2 + pv 4)) rfl
                have hR : (3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * hF * r + 3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ) + 3 * s * M = 3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * M * s + 3 * hF * r + 3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ :=
                  pexpr_eq_of_norm e ((pv 5 + 3 * pv 0 * pv 2 + pv 6 + pv 7) + 3 * pv 8 * pv 4) (pv 5 + 3 * pv 4 * pv 8 + 3 * pv 0 * pv 2 + pv 6 + pv 7) rfl
                rw [hL, hR]; exact hM)
            have h5 := blocking_cancel_5XZ XZ gam B dB Wdiff hB hg5 hWB
            have hD2_u : D2 <= XZ * (dtot + XZ + 3 * gam + Wdiff) := by
              rw [hD2, hhZ, hdt, right_distrib_p XZ gam dB]
              have h1 := add_le_add_left_p (XZ * dstar) (add_le_add_left_p (XZ * dB) h5)
              let e0 : Nat -> Nat | 0 => XZ | 1 => dstar | 2 => dB | 3 => gam | _ => Wdiff
              exact Nat.le_trans h1 (pexpr_le_of_norm e0 (pv 0 * pv 1 + (pv 0 * pv 2 + pv 0 * (pv 0 + 3 * pv 3 + pv 4))) (pv 0 * ((pv 1 + pv 2) + pv 0 + 3 * pv 3 + pv 4)) rfl)
            have hbud_all := add_le_add_p (mul_le_mul_left_p (3 * XZ) hbud_W) (mul_le_mul_left_p (2 * dh) hbud_base)
            have hstep : 3 * (x * hF + hF * (hF + r) + D2) + 6 * hF * dtot + (3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ) <=
                         3 * ((dU + wG) * (hZ + wG) + x * s + hF * (2 * b)) + 6 * hF * dtot + (3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ) := by
              have h2b : 6 * hF * b + 6 * hF * dtot = 6 * hF * r + 6 * hF * (dU + wG) := by
                rw [← Nat.left_distrib, hb]; let e0 : Nat -> Nat | 0 => hF | 1 => r | 2 => dU | _ => wG
                exact pexpr_eq_of_norm e0 (6 * pv 0 * (pv 1 + pv 2 + pv 3)) (6 * pv 0 * pv 1 + 6 * pv 0 * (pv 2 + pv 3)) rfl
              have hmid : 3 * D2 + 6 * hF * dtot + (3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ) <= 3 * XZ * (r + x) + (2 * dh) * (r + x) := by
                have h1 := add_le_add_right_p (add_le_add_right_p (mul_le_mul_left_p 3 hD2_u) (6 * hF * dtot)) (3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ)
                have hEq : 3 * (XZ * (dtot + XZ + 3 * gam + Wdiff)) + 6 * hF * dtot + (3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ) =
                           3 * XZ * (3 * dtot + 3 * (XZ + gam) + Wdiff) + (2 * dh) * (3 * dtot + 3 * (XZ + gam)) := by
                  rw [hhZ, ← hdh]
                  let e0 : Nat -> Nat | 0 => XZ | 1 => dtot | 2 => gam | 3 => Wdiff | _ => dh
                  exact pexpr_eq_of_norm e0 (3 * (pv 0 * (pv 1 + pv 0 + 3 * pv 2 + pv 3)) + 6 * (pv 0 + pv 4) * pv 1 + (3 * pv 0 * (2 * pv 0) + 3 * (2 * pv 4) * (pv 0 + pv 2)))
                    (3 * pv 0 * (3 * pv 1 + 3 * (pv 0 + pv 2) + pv 3) + (2 * pv 4) * (3 * pv 1 + 3 * (pv 0 + pv 2))) rfl
                rw [hEq, ← hhZ] at h1; exact Nat.le_trans h1 hbud_all
              let eL : Nat -> Nat | 0 => x | 1 => hF | 2 => r | 3 => D2 | 4 => dtot | 5 => 3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ | 6 => XZ | _ => 2 * dh
              have hL1 : 3 * (x * hF + hF * (hF + r) + D2) + 6 * hF * dtot + (3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ) =
                         (3 * x * hF + 3 * hF * hF + 3 * hF * r) + (3 * D2 + 6 * hF * dtot + (3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ)) :=
                pexpr_eq_of_norm eL (3 * (pv 0 * pv 1 + pv 1 * (pv 1 + pv 2) + pv 3) + 6 * pv 1 * pv 4 + pv 5) ((3 * pv 0 * pv 1 + 3 * pv 1 * pv 1 + 3 * pv 1 * pv 2) + (3 * pv 3 + 6 * pv 1 * pv 4 + pv 5)) rfl
              have hL2 : (3 * x * hF + 3 * hF * hF + 3 * hF * r) + (3 * XZ * (r + x) + (2 * dh) * (r + x)) =
                         ((3 * hF * hF + 3 * XZ * r + (2 * dh) * r) + (3 * hF + 3 * XZ + 2 * dh) * x) + 3 * hF * r :=
                pexpr_eq_of_norm eL ((3 * pv 0 * pv 1 + 3 * pv 1 * pv 1 + 3 * pv 1 * pv 2) + (3 * pv 6 * (pv 2 + pv 0) + pv 7 * (pv 2 + pv 0)))
                  (((3 * pv 1 * pv 1 + 3 * pv 6 * pv 2 + pv 7 * pv 2) + (3 * pv 1 + 3 * pv 6 + pv 7) * pv 0) + 3 * pv 1 * pv 2) rfl
              let eR : Nat -> Nat | 0 => dU + wG | 1 => hZ + wG | 2 => x | 3 => s | 4 => hF | 5 => b | 6 => dtot | 7 => 3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ | _ => r
              have hR1 : 3 * ((dU + wG) * (hZ + wG) + x * s + hF * (2 * b)) + 6 * hF * dtot + (3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ) =
                         3 * (dU + wG) * (hZ + wG) + 3 * x * s + (6 * hF * b + 6 * hF * dtot) + (3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ) :=
                pexpr_eq_of_norm eR (3 * (pv 0 * pv 1 + pv 2 * pv 3 + pv 4 * (2 * pv 5)) + 6 * pv 4 * pv 6 + pv 7) (3 * pv 0 * pv 1 + 3 * pv 2 * pv 3 + (6 * pv 4 * pv 5 + 6 * pv 4 * pv 6) + pv 7) rfl
              have hR2 : 3 * (dU + wG) * (hZ + wG) + 3 * x * s + (6 * hF * r + 6 * hF * (dU + wG)) + (3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ) =
                         ((3 * (dU + wG) * (hZ + wG + 2 * hF) + 3 * hF * r + 3 * XZ * (2 * XZ) + 3 * (2 * dh) * hZ) + 3 * s * x) + 3 * hF * r := by
                let eR2 : Nat -> Nat | 0 => dU + wG | 1 => hZ + wG | 2 => x | 3 => s | 4 => hF | 5 => r | 6 => 3 * XZ * (2 * XZ) | _ => 3 * (2 * dh) * hZ
                exact pexpr_eq_of_norm eR2 (3 * pv 0 * pv 1 + 3 * pv 2 * pv 3 + (6 * pv 4 * pv 5 + 6 * pv 4 * pv 0) + (pv 6 + pv 7))
                  (((3 * pv 0 * (pv 1 + 2 * pv 4) + 3 * pv 4 * pv 5 + pv 6 + pv 7) + 3 * pv 3 * pv 2) + 3 * pv 4 * pv 5) rfl
              rw [hL1, hR1, h2b, hR2]
              exact Nat.le_trans (add_le_add_left_p _ hmid) (by rw [hL2]; exact add_le_add_right_p haff _)
            exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 2)) (le_of_add_le_add_right_p (le_of_add_le_add_right_p hstep))
  · intro hg5 hhX h2X
    have h5 := blocking_cancel_5XZ XZ gam B dB Wdiff hB hg5 hWB
    have hD2_u : D2 <= XZ * (dtot + XZ + 3 * gam + Wdiff) := by
      rw [hD2, hhZ, hdt, right_distrib_p XZ gam dB]
      have h1 := add_le_add_left_p (XZ * dstar) (add_le_add_left_p (XZ * dB) h5)
      let e0 : Nat -> Nat | 0 => XZ | 1 => dstar | 2 => dB | 3 => gam | _ => Wdiff
      exact Nat.le_trans h1 (pexpr_le_of_norm e0 (pv 0 * pv 1 + (pv 0 * pv 2 + pv 0 * (pv 0 + 3 * pv 3 + pv 4))) (pv 0 * ((pv 1 + pv 2) + pv 0 + 3 * pv 3 + pv 4)) rfl)
    cases exists_add_of_le_p hhX with
    | intro dX hdX =>
        cases exists_add_of_le_p h2X with
        | intro ds hds =>
            cases exists_add_of_le_p hbud with
            | intro bsl hbsl =>
                have hadd : (x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r) + (XZ + hF) * dtot <=
                            ((dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) + (XZ + hF) * dtot := by
                  have hrb : (XZ + hF) * b + (XZ + hF) * dtot = (XZ + hF) * (r + (dU + wG)) := by rw [← Nat.left_distrib, hb, Nat.add_assoc]
                  have hEqR : ((dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) + (XZ + hF) * dtot =
                              (dU + wG) * (hZ + wG) + x * s + ((XZ + hF) * b + (XZ + hF) * dtot) := by
                    let e0 : Nat -> Nat | 0 => (dU + wG) * (hZ + wG) + x * s | 1 => XZ | 2 => hF | 3 => b | _ => dtot
                    exact pexpr_eq_of_norm e0 ((pv 0 + pv 1 * pv 3 + pv 2 * pv 3) + (pv 1 + pv 2) * pv 4) (pv 0 + ((pv 1 + pv 2) * pv 3 + (pv 1 + pv 2) * pv 4)) rfl
                  rw [hEqR, hrb]
                  have h1 := add_le_add_right_p (add_le_add_right_p (add_le_add_left_p (x * XZ + XZ * (2 * XZ + Sex)) hD2_u) (hF * r)) ((XZ + hF) * dtot)
                  have hrx : r + x = 3 * dtot + 3 * XZ + 3 * gam + Sex + Wdiff + bsl := by
                    rw [← hbsl, hhZ]; let e0 : Nat -> Nat | 0 => dtot | 1 => XZ | 2 => gam | 3 => Sex | 4 => Wdiff | _ => bsl
                    exact pexpr_eq_of_norm e0 (3 * pv 0 + 3 * (pv 1 + pv 2) + pv 3 + pv 4 + pv 5) (3 * pv 0 + 3 * pv 1 + 3 * pv 2 + pv 3 + pv 4 + pv 5) rfl
                  have hmain : x * XZ + XZ * (2 * XZ + Sex) + XZ * (dtot + XZ + 3 * gam + Wdiff) + hF * r + (XZ + hF) * dtot <=
                               (dU + wG) * (hZ + wG) + x * s + (XZ + hF) * (r + (dU + wG)) := by
                    have hA : x * s + (XZ + hF) * (r + (dU + wG)) = XZ * (r + x) + x * (XZ + ds) + hF * r + (XZ + hF) * (dU + wG) := by
                      rw [← hds]; let e0 : Nat -> Nat | 0 => x | 1 => XZ | 2 => ds | 3 => hF | 4 => r | _ => dU + wG
                      exact pexpr_eq_of_norm e0 (pv 0 * (2 * pv 1 + pv 2) + (pv 1 + pv 3) * (pv 4 + pv 5)) (pv 1 * (pv 4 + pv 0) + pv 0 * (pv 1 + pv 2) + pv 3 * pv 4 + (pv 1 + pv 3) * pv 5) rfl
                    rw [Nat.add_assoc ((dU + wG) * (hZ + wG)), hA, hrx, ← hdX]
                    let e0 : Nat -> Nat | 0 => x | 1 => hF | 2 => dX | 3 => Sex | 4 => dtot | 5 => gam | 6 => Wdiff | 7 => r | 8 => bsl | 9 => ds | 10 => dU + wG | _ => hZ + wG
                    exact pexpr_le_of_norm e0
                      (pv 0 * (pv 1 + pv 2) + (pv 1 + pv 2) * (2 * (pv 1 + pv 2) + pv 3) + (pv 1 + pv 2) * (pv 4 + (pv 1 + pv 2) + 3 * pv 5 + pv 6) + pv 1 * pv 7 + ((pv 1 + pv 2) + pv 1) * pv 4)
                      (pv 10 * pv 11 + ((pv 1 + pv 2) * (3 * pv 4 + 3 * (pv 1 + pv 2) + 3 * pv 5 + pv 3 + pv 6 + pv 8) + pv 0 * ((pv 1 + pv 2) + pv 9) + pv 1 * pv 7 + ((pv 1 + pv 2) + pv 1) * pv 10)) rfl
                  exact Nat.le_trans h1 hmain
                exact le_of_add_le_add_right_p hadd

end OffDiagonalMatroidFiltration
