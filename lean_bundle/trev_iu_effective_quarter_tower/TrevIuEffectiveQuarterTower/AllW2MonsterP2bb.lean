-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Theorem 13):
-- Piece D `P2_bb` Side 2 Case I Engine + D1 & D2 Closures (ALL `w_2 >= 0`).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2MonsterP2

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Theorem 13 (`P2_bb` Side 2 Case I Engine + D1 & D2 Closures). -/
theorem pieceD_p2bb_caseI_engine
    (r s hF hZ W wG x w2 dtot c_ef Delta3 YZ dy dg AY dB def_t B C : Nat)
    (hs2Z : 2 * hZ <= s) (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef : def_t <= YZ * dtot + dg * dB)
    (hAY : YZ * AY + dg * dB + B <= Delta3 * YZ + C)
    (hcI : (YZ + hF) * w2 + C <= dy * dtot + YZ * c_ef + B) :
    P2_bb_ok r s hF hZ W wG x w2 dtot YZ AY def_t := by
  unfold P2_bb_ok
  have h2YZ_s : 2 * YZ <= s := Nat.le_trans (mul_le_mul_left_p 2 (by rw [← hdg]; exact le_add_right_p YZ dg)) hs2Z
  have htot : (x * YZ + YZ * AY + def_t + hF * r + (YZ + hF) * (dtot + w2)) + (x * YZ + B + C) <=
              (W * (hZ + wG) + x * s + (YZ + hF) * (r + W)) + (x * YZ + B + C) := by
    have h1 := add_le_add_p hAY hcI
    have h2 := add_le_add_p hdef (mul_le_mul_left_p x h2YZ_s)
    have hL : (x * YZ + YZ * AY + def_t + hF * r + (YZ + hF) * (dtot + w2)) + (x * YZ + B + C) <=
              (YZ * AY + dg * dB + B) + ((YZ + hF) * w2 + C) + x * s + (hF * r + (2 * YZ + hF) * dtot) := by
      have hA : (x * YZ + YZ * AY + def_t + hF * r + (YZ + hF) * (dtot + w2)) + (x * YZ + B + C) =
                (def_t + x * (2 * YZ)) + (YZ * AY + B + ((YZ + hF) * w2 + C) + (hF * r + (YZ + hF) * dtot)) := by
        let e : Nat -> Nat | 0 => x | 1 => YZ | 2 => AY | 3 => def_t | 4 => hF | 5 => r | 6 => dtot | 7 => w2 | 8 => B | _ => C
        exact pexpr_eq_of_norm e ((pv 0 * pv 1 + pv 1 * pv 2 + pv 3 + pv 4 * pv 5 + (pv 1 + pv 4) * (pv 6 + pv 7)) + (pv 0 * pv 1 + pv 8 + pv 9))
          ((pv 3 + pv 0 * (2 * pv 1)) + (pv 1 * pv 2 + pv 8 + ((pv 1 + pv 4) * pv 7 + pv 9) + (pv 4 * pv 5 + (pv 1 + pv 4) * pv 6))) rfl
      rw [hA]; refine Nat.le_trans (add_le_add_right_p h2 _) ?_
      let e : Nat -> Nat | 0 => YZ | 1 => dtot | 2 => dg * dB | 3 => x * s | 4 => YZ * AY | 5 => B | 6 => (YZ + hF) * w2 + C | 7 => hF | _ => r
      exact pexpr_le_of_norm e (((pv 0 * pv 1 + pv 2) + pv 3) + (pv 4 + pv 5 + pv 6 + (pv 7 * pv 8 + (pv 0 + pv 7) * pv 1)))
        ((pv 4 + pv 2 + pv 5) + pv 6 + pv 3 + (pv 7 * pv 8 + (2 * pv 0 + pv 7) * pv 1)) rfl
    refine Nat.le_trans hL (Nat.le_trans (add_le_add_right_p (add_le_add_right_p h1 (x * s)) _) ?_)
    have hD3_YZ : YZ * (Delta3 + 3 * dtot + c_ef) = YZ * r + x * YZ := by
      rw [hD3]; let e : Nat -> Nat | 0 => YZ | 1 => r | _ => x
      exact pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2)) (pv 0 * pv 1 + pv 2 * pv 0) rfl
    have hM : (Delta3 * YZ + C) + (dy * dtot + YZ * c_ef + B) + x * s + (hF * r + (2 * YZ + hF) * dtot) =
              YZ * (Delta3 + 3 * dtot + c_ef) + x * s + hF * r + B + C := by
      rw [← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => Delta3 | 3 => dtot | 4 => c_ef | 5 => x * s | 6 => r | 7 => B | _ => C
      exact pexpr_eq_of_norm e ((pv 2 * (pv 0 + pv 1) + pv 8) + (pv 1 * pv 3 + (pv 0 + pv 1) * pv 4 + pv 7) + pv 5 + (pv 0 * pv 6 + (2 * (pv 0 + pv 1) + pv 0) * pv 3))
        ((pv 0 + pv 1) * (pv 2 + 3 * pv 3 + pv 4) + pv 5 + pv 0 * pv 6 + pv 7 + pv 8) rfl
    rw [hM, hD3_YZ]
    let e : Nat -> Nat | 0 => YZ | 1 => r | 2 => x | 3 => s | 4 => hF | 5 => B | 6 => C | 7 => W * (hZ + wG) | _ => W
    exact pexpr_le_of_norm e (pv 0 * pv 1 + pv 2 * pv 0 + pv 2 * pv 3 + pv 4 * pv 1 + pv 5 + pv 6)
      ((pv 7 + pv 2 * pv 3 + (pv 0 + pv 4) * (pv 1 + pv 8)) + (pv 2 * pv 0 + pv 5 + pv 6)) rfl
  exact le_of_add_le_add_right_p htot

theorem all_w2_pieceD_p2bb_caseI_D1
    (r s hF hZ W wG x w2 dtot c_ef Delta3 YZ dy dg AY dB def_t : Nat)
    (hhZ : 1 <= hZ) (hs2Z : 2 * hZ <= s) (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef : def_t <= YZ * dtot + dg * dB)
    (hD1 : (hZ * (AY + dB) <= Delta3 * YZ) ∨ (2 * YZ <= hZ ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ))
    (hcI : (YZ + hF) * w2 <= dy * dtot + YZ * c_ef) :
    P2_bb_ok r s hF hZ W wG x w2 dtot YZ AY def_t :=
  pieceD_p2bb_caseI_engine r s hF hZ W wG x w2 dtot c_ef Delta3 YZ dy dg AY dB def_t 0 0
    hs2Z hYZ_F hdg hD3 hdef (by rw [Nat.add_zero, Nat.add_zero]; exact pieceD1_AY_dB_bound hhZ hdg hD1) (by rw [Nat.add_zero, Nat.add_zero]; exact hcI)

theorem all_w2_pieceD_p2bb_caseI_D2
    (r s hF hZ W wG x w2 dtot c_ef Delta3 YZ dy dg AY dB def_t : Nat)
    (hs2Z : 2 * hZ <= s) (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef : def_t <= YZ * dtot + dg * dB)
    (hsum : hZ * (AY + dB) <= (Delta3 + hZ) * YZ)
    (hcI : (YZ + hF) * w2 + YZ * hZ <= dy * dtot + YZ * c_ef + YZ * dB) :
    P2_bb_ok r s hF hZ W wG x w2 dtot YZ AY def_t :=
  pieceD_p2bb_caseI_engine r s hF hZ W wG x w2 dtot c_ef Delta3 YZ dy dg AY dB def_t (YZ * dB) (YZ * hZ)
    hs2Z hYZ_F hdg hD3 hdef (pieceD2_AY_dB_bound hdg hsum) hcI

end TrevIuEffectiveQuarterTower
