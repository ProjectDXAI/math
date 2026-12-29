-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar III.1 (Theorem 15):
-- High-Gamma Cubic 56-Law (56*B^3 <= 9*hZ*(B + Wdiff)^2) and Exact M_0 - u Budget Lower Bound.
import OffDiagonalMatroidFiltration.BlockingCore

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Theorem 15 (High-Gamma Sharp Cubic 56-Law & M_0 - u Budget Lower Bound):
    For ALL gam >= 6*XZ, hZ = XZ + gam, 8*B^3 <= 9*XZ*(B + Wdiff)^2:
    (a) 7 * XZ <= hZ.
    (b) 56 * B^3 <= 9 * hZ * (B + Wdiff)^2.
    (c) 56 * (hZ * B)^3 <= 9 * (hZ^2)^2 * (B + Wdiff)^2.
    (d) Exact M_0 - u budget lower bound: from M0 + dtot + m = r + dU + wG, u = hF + hZ,
        hF + m <= XZ + dstar + cef, and 3*dtot + 3*hZ + Wdiff + cef <= r,
        proves u + (dstar + 2*dB + XZ + 2*gam + Wdiff) <= M0! -/
theorem half2_cubic_56_hZ_scaling_and_M0_u_budget_lower_bound
    (r M0 u m hF XZ gam B dB dstar dtot hZ Wdiff cef dU wG : Nat)
    (hhZ : hZ = XZ + gam)
    (hdt : dtot = dstar + dB)
    (hg6 : 6 * XZ <= gam)
    (hWB : 8 * (B * B * B) <= 9 * XZ * ((B + Wdiff) * (B + Wdiff)))
    (hM0 : M0 + dtot + m = r + dU + wG)
    (hu : u = hF + hZ)
    (hminAB : hF + m <= XZ + dstar + cef)
    (hbud : 3 * dtot + 3 * hZ + Wdiff + cef <= r) :
    (7 * XZ <= hZ) ∧
    (56 * (B * B * B) <= 9 * hZ * ((B + Wdiff) * (B + Wdiff))) ∧
    (56 * ((hZ * B) * (hZ * B) * (hZ * B)) <= 9 * ((hZ * hZ) * (hZ * hZ)) * ((B + Wdiff) * (B + Wdiff))) ∧
    (u + (dstar + 2 * dB + XZ + 2 * gam + Wdiff) <= M0) := by
  have h7 : 7 * XZ <= hZ := by
    rw [hhZ]
    have h1 := add_le_add_left_p XZ hg6
    let e0 : Nat -> Nat | _ => XZ
    have hL : XZ + 6 * XZ = 7 * XZ := pexpr_eq_of_norm e0 (pv 0 + 6 * pv 0) (7 * pv 0) rfl
    rw [hL] at h1; exact h1
  have h56 : 56 * (B * B * B) <= 9 * hZ * ((B + Wdiff) * (B + Wdiff)) := by
    have h1 := mul_le_mul_left_p 7 hWB
    have h2 := mul_le_mul_right_p (mul_le_mul_left_p 9 h7) ((B + Wdiff) * (B + Wdiff))
    let e : Nat -> Nat | 0 => B | 1 => XZ | _ => (B + Wdiff) * (B + Wdiff)
    have hL : 7 * (8 * (B * B * B)) = 56 * (B * B * B) :=
      pexpr_eq_of_norm e (7 * (8 * (pv 0 * pv 0 * pv 0))) (56 * (pv 0 * pv 0 * pv 0)) rfl
    have hM : 7 * (9 * XZ * ((B + Wdiff) * (B + Wdiff))) = 9 * (7 * XZ) * ((B + Wdiff) * (B + Wdiff)) :=
      pexpr_eq_of_norm e (7 * (9 * pv 1 * pv 2)) (9 * (7 * pv 1) * pv 2) rfl
    rw [hL, hM] at h1; exact Nat.le_trans h1 h2
  have h56_hZ : 56 * ((hZ * B) * (hZ * B) * (hZ * B)) <= 9 * ((hZ * hZ) * (hZ * hZ)) * ((B + Wdiff) * (B + Wdiff)) := by
    have hm := mul_le_mul_left_p (hZ * hZ * hZ) h56
    let e : Nat -> Nat | 0 => hZ | 1 => B | _ => (B + Wdiff) * (B + Wdiff)
    have hL : hZ * hZ * hZ * (56 * (B * B * B)) = 56 * ((hZ * B) * (hZ * B) * (hZ * B)) :=
      pexpr_eq_of_norm e (pv 0 * pv 0 * pv 0 * (56 * (pv 1 * pv 1 * pv 1))) (56 * ((pv 0 * pv 1) * (pv 0 * pv 1) * (pv 0 * pv 1))) rfl
    have hR : hZ * hZ * hZ * (9 * hZ * ((B + Wdiff) * (B + Wdiff))) = 9 * ((hZ * hZ) * (hZ * hZ)) * ((B + Wdiff) * (B + Wdiff)) :=
      pexpr_eq_of_norm e (pv 0 * pv 0 * pv 0 * (9 * pv 0 * pv 2)) (9 * ((pv 0 * pv 0) * (pv 0 * pv 0)) * pv 2) rfl
    rw [hL, hR] at hm; exact hm
  have hM0u : u + (dstar + 2 * dB + XZ + 2 * gam + Wdiff) <= M0 := by
    have hadd : (u + (dstar + 2 * dB + XZ + 2 * gam + Wdiff)) + (dtot + m) <= M0 + (dtot + m) := by
      have h1 : (u + (dstar + 2 * dB + XZ + 2 * gam + Wdiff)) + (dtot + m) <=
                3 * dtot + 3 * hZ + Wdiff + cef := by
        rw [hu, hhZ, hdt]
        have hm := add_le_add_right_p hminAB (2 * dstar + 3 * dB + 2 * XZ + 3 * gam + Wdiff)
        let e : Nat -> Nat | 0 => hF | 1 => XZ | 2 => gam | 3 => dstar | 4 => dB | 5 => Wdiff | 6 => m | _ => cef
        have hL : ((hF + (XZ + gam)) + (dstar + 2 * dB + XZ + 2 * gam + Wdiff)) + ((dstar + dB) + m) =
                  (hF + m) + (2 * dstar + 3 * dB + 2 * XZ + 3 * gam + Wdiff) :=
          pexpr_eq_of_norm e (((pv 0 + (pv 1 + pv 2)) + (pv 3 + 2 * pv 4 + pv 1 + 2 * pv 2 + pv 5)) + ((pv 3 + pv 4) + pv 6))
            ((pv 0 + pv 6) + (2 * pv 3 + 3 * pv 4 + 2 * pv 1 + 3 * pv 2 + pv 5)) rfl
        have hR : (XZ + dstar + cef) + (2 * dstar + 3 * dB + 2 * XZ + 3 * gam + Wdiff) =
                  3 * (dstar + dB) + 3 * (XZ + gam) + Wdiff + cef :=
          pexpr_eq_of_norm e ((pv 1 + pv 3 + pv 7) + (2 * pv 3 + 3 * pv 4 + 2 * pv 1 + 3 * pv 2 + pv 5))
            (3 * (pv 3 + pv 4) + 3 * (pv 1 + pv 2) + pv 5 + pv 7) rfl
        rw [hL, ← hR]; exact hm
      have hM_ge : r <= M0 + (dtot + m) := by
        rw [← Nat.add_assoc, hM0, Nat.add_assoc]; exact le_add_right_p r (dU + wG)
      exact Nat.le_trans h1 (Nat.le_trans hbud hM_ge)
    exact le_of_add_le_add_right_p hadd
  exact ⟨h7, h56, h56_hZ, hM0u⟩

end OffDiagonalMatroidFiltration
