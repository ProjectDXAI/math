-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Piece D1 `w_2 <= hF` Core Helper):
-- Case 1 (`hZ*dB <= Delta3*YZ`) & `k0 = 3` (`dB + 4*dg <= Delta3`) elimination + AM-GM helper for `dy <= w2`.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceDW2LeCore

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

theorem Internal.two_mul_le_sq_w2le (a b : Nat) : 2 * a * b <= a * a + b * b := by
  cases Nat.le_total a b with
  | inl h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => a | _ => d; exact pexpr_le_of_norm e (2 * pv 0 * (pv 0 + pv 1)) (pv 0 * pv 0 + (pv 0 + pv 1) * (pv 0 + pv 1)) rfl
  | inr h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => b | _ => d; exact pexpr_le_of_norm e (2 * (pv 0 + pv 1) * pv 0) ((pv 0 + pv 1) * (pv 0 + pv 1) + pv 0 * pv 0) rfl

/-- Helper: Case 1 (`hZ*dB <= Delta3*YZ`) & `k0 = 3` (`dB + 4*dg <= Delta3`) reduction for `dy <= w2`. -/
theorem Internal.d1_w2le_c1_core
    {hF hZ w2 dw YZ dy dg AY dB Delta3 bon : Nat}
    (hhZ : 1 <= hZ) (hw : w2 + dw = hF) (hYZ : hF + dy = YZ) (hdg : YZ + dg = hZ) (hdy_w2 : dy <= w2)
    (hc1 : hZ * (AY + dB) <= Delta3 * YZ)
    (hk3 : (3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ (AY + dB) + 4 * hZ <= 4 * YZ + Delta3) ∨ 4 * hZ <= Delta3)
    (h4 : dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 + dg * (4 * YZ) <= dw * (4 * hZ) + w2 * (8 * hZ) + bon)
    (h3 : dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 + dg * (3 * hZ) <= dw * (3 * hZ) + w2 * (6 * hZ) + bon + 4 * dg * dg) :
    dw * (hF + 2 * w2) + w2 * (4 * hZ) + ((YZ + hF) * w2 + dg * dB) <= dw * Delta3 + w2 * (2 * Delta3) + bon := by
  have hdB_c1 : hZ * dB <= Delta3 * YZ := Nat.le_trans (mul_le_mul_left_p hZ (le_add_left_p AY dB)) hc1
  cases hk3 with
  | inr h4hZ =>
      cases exists_add_of_le_p h4hZ with
      | intro dd hdd =>
          apply le_of_mul_le_mul_left_p hhZ
          have h1 : hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + ((YZ + hF) * w2 + dg * dB)) <=
                    hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2) + dg * (Delta3 * YZ) := by
            have hA := add_le_add_left_p (hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2)) (mul_le_mul_left_p dg hdB_c1)
            let e : Nat -> Nat | 0 => hZ | 1 => dw * (hF + 2 * w2) + w2 * (4 * hZ) | 2 => (YZ + hF) * w2 | 3 => dg | _ => dB
            have hL : hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + ((YZ + hF) * w2 + dg * dB)) = hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2) + dg * (hZ * dB) :=
              pexpr_eq_of_norm e (pv 0 * (pv 1 + (pv 2 + pv 3 * pv 4))) (pv 0 * (pv 1 + pv 2) + pv 3 * (pv 0 * pv 4)) rfl
            rw [hL]; exact hA
          have hdd_ge : dg * (dd * YZ) <= hZ * (dw * dd + w2 * (2 * dd)) := by
            have hA : dg <= hZ := by rw [← hdg]; exact le_add_left_p YZ dg
            have hB : YZ <= dw + 2 * w2 := by
              rw [← hYZ, ← hw]; cases exists_add_of_le_p hdy_w2 with
              | intro r1 hr1 => rw [← hr1]; let e : Nat -> Nat | 0 => dy | 1 => r1 | _ => dw; exact pexpr_le_of_norm e (((pv 0 + pv 1) + pv 2) + pv 0) (pv 2 + 2 * (pv 0 + pv 1)) rfl
            have hM := mul_le_mul_right_p (mul_le_mul_p hA hB) dd
            let e : Nat -> Nat | 0 => dg | 1 => dd | 2 => YZ | 3 => hZ | 4 => dw | _ => w2
            have hL : dg * (dd * YZ) = dg * YZ * dd := pexpr_eq_of_norm e (pv 0 * (pv 1 * pv 2)) (pv 0 * pv 2 * pv 1) rfl
            have hR : hZ * (dw + 2 * w2) * dd = hZ * (dw * dd + w2 * (2 * dd)) := pexpr_eq_of_norm e (pv 3 * (pv 4 + 2 * pv 5) * pv 1) (pv 3 * (pv 4 * pv 1 + pv 5 * (2 * pv 1))) rfl
            rw [hL, ← hR]; exact hM
          refine Nat.le_trans h1 ?_; rw [← hdd]
          have hadd := add_le_add_p (mul_le_mul_left_p hZ h4) hdd_ge
          let e : Nat -> Nat | 0 => hZ | 1 => dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 | 2 => dg | 3 => YZ | 4 => dd | 5 => dw | 6 => w2 | _ => bon
          have hL : hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2) + dg * ((4 * hZ + dd) * YZ) =
                    hZ * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 + dg * (4 * YZ)) + dg * (dd * YZ) :=
            pexpr_eq_of_norm e (pv 0 * pv 1 + pv 2 * ((4 * pv 0 + pv 4) * pv 3)) (pv 0 * (pv 1 + pv 2 * (4 * pv 3)) + pv 2 * (pv 4 * pv 3)) rfl
          have hR : hZ * (dw * (4 * hZ) + w2 * (8 * hZ) + bon) + hZ * (dw * dd + w2 * (2 * dd)) =
                    hZ * (dw * (4 * hZ + dd) + w2 * (2 * (4 * hZ + dd)) + bon) :=
            pexpr_eq_of_norm e (pv 0 * (pv 5 * (4 * pv 0) + pv 6 * (8 * pv 0) + pv 7) + pv 0 * (pv 5 * pv 4 + pv 6 * (2 * pv 4)))
              (pv 0 * (pv 5 * (4 * pv 0 + pv 4) + pv 6 * (2 * (4 * pv 0 + pv 4)) + pv 7)) rfl
          rw [hL, ← hR]; exact hadd
  | inl hk =>
      have hdB_k3 : dB + 4 * dg <= Delta3 := by
        have h1 : dB + 4 * hZ <= 4 * YZ + Delta3 := Nat.le_trans (add_le_add_right_p (le_add_left_p AY dB) (4 * hZ)) hk.2.2
        apply le_of_add_le_add_left_p (c := 4 * YZ)
        have hL : 4 * YZ + (dB + 4 * dg) = dB + 4 * hZ := by rw [← hdg]; let e : Nat -> Nat | 0 => YZ | 1 => dB | _ => dg; exact pexpr_eq_of_norm e (4 * pv 0 + (pv 1 + 4 * pv 2)) (pv 1 + 4 * (pv 0 + pv 2)) rfl
        rw [hL]; exact h1
      apply le_of_add_le_add_right_p (c := 4 * dg * dg)
      have h1 : dw * (hF + 2 * w2) + w2 * (4 * hZ) + ((YZ + hF) * w2 + dg * dB) + 4 * dg * dg <=
                dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 + dg * Delta3 := by
        have hL : dw * (hF + 2 * w2) + w2 * (4 * hZ) + ((YZ + hF) * w2 + dg * dB) + 4 * dg * dg =
                  dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 + dg * (dB + 4 * dg) := by
          let e : Nat -> Nat | 0 => dw * (hF + 2 * w2) + w2 * (4 * hZ) | 1 => (YZ + hF) * w2 | 2 => dg | _ => dB
          exact pexpr_eq_of_norm e (pv 0 + (pv 1 + pv 2 * pv 3) + 4 * pv 2 * pv 2) (pv 0 + pv 1 + pv 2 * (pv 3 + 4 * pv 2)) rfl
        rw [hL]; exact add_le_add_left_p _ (mul_le_mul_left_p dg hdB_k3)
      refine Nat.le_trans h1 ?_
      have h4_k3 : dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 + dg * (4 * hZ) <= dw * (4 * hZ) + w2 * (8 * hZ) + bon + 4 * dg * dg := by
        have hE : dg * (4 * hZ) = dg * (4 * YZ) + 4 * dg * dg := by rw [← hdg]; let e : Nat -> Nat | 0 => YZ | _ => dg; exact pexpr_eq_of_norm e (pv 1 * (4 * (pv 0 + pv 1))) (pv 1 * (4 * pv 0) + 4 * pv 1 * pv 1) rfl
        rw [hE, ← Nat.add_assoc]; exact add_le_add_right_p h4 (4 * dg * dg)
      cases exists_add_of_le_p hk.1 with
      | intro d1 hd1 =>
        cases exists_add_of_le_p hk.2.1 with
        | intro d2 hd2 =>
            have hsum : 4 * hZ = 3 * hZ + (d1 + d2) := by rw [← hd2, ← hd1, Nat.add_assoc]
            have hL : ∀ (u : Nat), dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 + dg * (3 * hZ + u) =
                      (dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 + dg * (3 * hZ)) + dg * u := fun u => by
              let e : Nat -> Nat | 0 => dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 | 1 => dg | 2 => 3 * hZ | _ => u
              exact pexpr_eq_of_norm e (pv 0 + pv 1 * (pv 2 + pv 3)) ((pv 0 + pv 1 * pv 2) + pv 1 * pv 3) rfl
            have hR : ∀ (u : Nat), dw * (3 * hZ + u) + w2 * (2 * (3 * hZ + u)) + bon + 4 * dg * dg =
                      (dw * (3 * hZ) + w2 * (6 * hZ) + bon + 4 * dg * dg) + (dw + 2 * w2) * u := fun u => by
              let e : Nat -> Nat | 0 => dw | 1 => hZ | 2 => u | 3 => w2 | _ => bon + 4 * dg * dg
              have hA : dw * (3 * hZ + u) + w2 * (2 * (3 * hZ + u)) + bon + 4 * dg * dg = dw * (3 * hZ + u) + w2 * (2 * (3 * hZ + u)) + (bon + 4 * dg * dg) := by rw [Nat.add_assoc]
              have hB : (dw * (3 * hZ) + w2 * (6 * hZ) + bon + 4 * dg * dg) + (dw + 2 * w2) * u = (dw * (3 * hZ) + w2 * (6 * hZ) + (bon + 4 * dg * dg)) + (dw + 2 * w2) * u := by rw [Nat.add_assoc (dw * (3 * hZ) + w2 * (6 * hZ))]
              rw [hA, hB]; exact pexpr_eq_of_norm e (pv 0 * (3 * pv 1 + pv 2) + pv 3 * (2 * (3 * pv 1 + pv 2)) + pv 4) ((pv 0 * (3 * pv 1) + pv 3 * (6 * pv 1) + pv 4) + (pv 0 + 2 * pv 3) * pv 2) rfl
            have h4_end : (dw * (hF + 2 * w2) + w2 * (4 * hZ) + (YZ + hF) * w2 + dg * (3 * hZ)) + dg * (d1 + d2) <=
                          (dw * (3 * hZ) + w2 * (6 * hZ) + bon + 4 * dg * dg) + (dw + 2 * w2) * (d1 + d2) := by
              rw [← hL (d1 + d2), ← hR (d1 + d2), ← hsum]
              have hR8 : dw * (4 * hZ) + w2 * (2 * (4 * hZ)) = dw * (4 * hZ) + w2 * (8 * hZ) := by
                let e : Nat -> Nat | 0 => dw | 1 => hZ | _ => w2
                exact pexpr_eq_of_norm e (pv 0 * (4 * pv 1) + pv 2 * (2 * (4 * pv 1))) (pv 0 * (4 * pv 1) + pv 2 * (8 * pv 1)) rfl
              rw [hR8]; exact h4_k3
            rw [← hd1, hL d1, hR d1]; exact affine_le_of_endpoints_p (le_add_right_p d1 d2) h3 h4_end

end TrevIuEffectiveQuarterTower
