-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar II.4b (Theorem 14):
-- 100% Complete Gap-Free Mode 0 (w2 = 0, gam <= 5*XZ) Master Closure Theorem.
import OffDiagonalMatroidFiltration.Sharp6XZClosures

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Theorem 14 (100% Complete Gap-Free Mode 0 Master Closure at w2 = 0, gam <= 5*XZ):
    Partitions ALL feasible Mode 0 (w2 = 0, gam <= 5*XZ) states exhaustively into 4 regions:
      (1) s <= 2*hF (Thm 11: P1_Ac >= 0 \/ P1_B >= 0),
      (2) 2*hF <= s /\ XZ <= hF (Thm 13b: P1_Ab >= 0),
      (3) 2*hF <= s /\ hF <= XZ /\ 2*XZ <= s (Thm 13c: P2_b >= 0),
      (4) 2*hF <= s /\ hF <= XZ /\ s <= 2*XZ (Thm 12: P2_b >= 0 \/ P1_B >= 0),
    proving P1_Ab >= 0 \/ 2*P1_Ac(t) >= 0 \/ 2*P1_B(t) >= 0 \/ P2_b >= 0 across 100% of parameter space! -/
theorem mode0_w2zero_100pct_complete_master_closure
    (r s t x hF XZ gam B dB dstar Sex Wdiff dU wG dtot hZ D2 b : Nat)
    (hhZ : hZ = XZ + gam) (hB : B = gam + dB) (hdt : dtot = dstar + dB)
    (hD2 : D2 = XZ * dstar + hZ * dB)
    (hr : r = s + hF + hZ + dU + wG)
    (hb : b + dtot = r + dU + wG)
    (hhs : hF <= s) (hXs : XZ <= s) (ht : t <= s) (hx : x + s <= r)
    (hg5 : gam <= 5 * XZ)
    (hWB : 8 * (B * B * B) <= 9 * XZ * ((B + Wdiff) * (B + Wdiff)))
    (hbud : 3 * dtot + 3 * hZ + Sex + Wdiff <= r + x) :
    (x * hF + hF * (hF + r) + D2 <= (dU + wG) * (hZ + wG) + x * s + hF * (2 * b)) ∨
    (3 * x * hF + hF * (2 * s + 2 * hF + t) + 2 * D2 <= 2 * (dU + wG) * (hZ + wG) + 2 * x * s + hF * (2 * b + r)) ∨
    (2 * r * hF + 2 * D2 + (t + hF) * (x + 2 * s + t) + 2 * x * t <= 2 * (dU + wG) * (hZ + wG) + 2 * x * s + (t + hF) * (3 * r)) ∨
    (x * XZ + XZ * (2 * XZ + Sex) + D2 + hF * r <= (dU + wG) * (hZ + wG) + x * s + XZ * b + hF * b) := by
  have hbud_base : 3 * dtot + 3 * hZ <= r + x := Nat.le_trans (le_add_right_p (3 * dtot + 3 * hZ) (Sex + Wdiff)) (by rw [← Nat.add_assoc]; exact hbud)
  have hD2_le : D2 <= hZ * dtot := by
    rw [hD2, hdt, Nat.left_distrib hZ dstar dB]; exact add_le_add_right_p (mul_le_mul_right_p (by rw [hhZ]; exact le_add_right_p XZ gam) dstar) (hZ * dB)
  have h13 := sharp_6XZ_closure5A_hF_ge_2XZ_and_5XZ_closures_with_sharpness_witness
    r s x hF XZ gam B dB dstar Sex Wdiff dU wG dtot hZ D2 b hhZ hB hdt hD2 hr hb hx hWB hbud
  cases Nat.le_total s (2 * hF) with
  | inl hs2h =>
      cases universal_zero_amgm_small_s_P1Ac_P1B_both_halves r s t x hF hZ dU wG dtot D2 b hr hhs hs2h ht hx hbud_base hD2_le hb with
      | inl hAc => exact Or.inr (Or.inl hAc)
      | inr hB1 => exact Or.inr (Or.inr (Or.inl hB1))
  | inr h2hF =>
      cases Nat.le_total XZ hF with
      | inl hXhF => exact Or.inl (h13.2.1 hg5 hXhF h2hF)
      | inr hhX =>
          cases Nat.le_total (2 * XZ) s with
          | inl h2Xs => exact Or.inr (Or.inr (Or.inr (h13.2.2.1 hg5 hhX h2Xs)))
          | inr hs2X =>
              have hg6 : gam <= 6 * XZ := Nat.le_trans hg5 (by let e0 : Nat -> Nat | _ => XZ; exact pexpr_le_of_norm e0 (5 * pv 0) (6 * pv 0) rfl)
              cases sharp_6XZ_zero_XZ2_P2b_plus_2P1B_small_s_low_hF r s t x hF XZ gam B dB dstar Sex Wdiff dU wG dtot hZ D2 b
                  hhZ hB hdt hD2 hr hb hhX hXs hs2X h2hF ht hx hg6 hWB hbud with
              | inl hP2 => exact Or.inr (Or.inr (Or.inr hP2))
              | inr hB1 => exact Or.inr (Or.inr (Or.inl hB1))

end OffDiagonalMatroidFiltration
