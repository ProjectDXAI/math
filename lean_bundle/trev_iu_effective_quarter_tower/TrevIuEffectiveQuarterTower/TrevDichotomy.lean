-- All-w_2 TREV-IU Closure (Section 3) Core TREV-IU Dichotomy & Small-k0 (`k0 = 3`, `k0 = 4`, `k0 >= 5`) Bounds.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.TrevDivCore

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Constructive TREV-IU cutoff dichotomy and exact `k0 = 3`, `k0 = 4`, `k0 >= 5` breakdown
    for ALL `1 <= hZ`, `3*hZ <= Delta3`, `YZ <= hZ`. -/
theorem trev_iu_dichotomy_and_k0_cases
    (hZ Delta3 YZ AY dB : Nat)
    (hhZ : 1 <= hZ)
    (hD3 : 3 * hZ <= Delta3)
    (hYZ : YZ <= hZ)
    (hmast : let t := trevCutoffTriple Delta3 hZ
             (t.1 + 1) * (AY + dB) + (t.2.1 + 1) * hZ <= (t.1 + 1) * (t.2.1 + 1) * YZ + Delta3) :
    ((hZ * (AY + dB) <= Delta3 * YZ) ∨
     (4 * hZ <= Delta3 ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ)) ∧
    (((3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ (AY + dB) + 4 * hZ <= 4 * YZ + Delta3)) ∨
     ((4 * hZ <= Delta3 ∧ Delta3 <= 5 * hZ ∧ 2 * (AY + dB) + 5 * hZ <= 10 * YZ + Delta3)) ∨
     (5 * hZ <= Delta3)) := by
  have hsp := trevCutoffTriple_spec hhZ hD3
  dsimp at hsp hmast ⊢
  generalize ht : trevCutoffTriple Delta3 hZ = t at hsp hmast ⊢
  cases t with
  | mk m p =>
    cases p with
    | mk k0 rho =>
      dsimp at hsp hmast ⊢
      have hk0 : k0 = m + 3 := hsp.1
      have hkhZ : (k0 + 1) * hZ = Delta3 + rho := hsp.2.1
      have hrho : rho <= hZ := hsp.2.2.1
      have hkle : k0 * hZ <= Delta3 := hsp.2.2.2
      have hred : (m + 1) * (AY + dB) + rho <= (m + 1) * (k0 + 1) * YZ := by
        rw [hkhZ] at hmast
        have hL : ((m + 1) * (AY + dB) + rho) + Delta3 = (m + 1) * (AY + dB) + (Delta3 + rho) := by
          let e : Nat -> Nat | 0 => (m + 1) * (AY + dB) | 1 => rho | _ => Delta3
          exact pexpr_eq_of_norm e ((pv 0 + pv 1) + pv 2) (pv 0 + (pv 2 + pv 1)) rfl
        exact le_of_add_le_add_right_p (by rw [hL]; exact hmast)
      have hdich : (hZ * (AY + dB) <= Delta3 * YZ) ∨
                   (4 * hZ <= Delta3 ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ) := by
        cases le_or_succ_le_p ((m + 1) * YZ) hZ with
        | inl hc1 =>
            refine Or.inl ?_
            have hmul := mul_le_mul_left_p hZ hred
            have hL : hZ * ((m + 1) * (AY + dB) + rho) = (m + 1) * (hZ * (AY + dB)) + rho * hZ := by
              let e : Nat -> Nat | 0 => hZ | 1 => m + 1 | 2 => AY + dB | _ => rho
              exact pexpr_eq_of_norm e (pv 0 * (pv 1 * pv 2 + pv 3)) (pv 1 * (pv 0 * pv 2) + pv 3 * pv 0) rfl
            have hR : hZ * ((m + 1) * (k0 + 1) * YZ) = (m + 1) * (Delta3 * YZ) + rho * ((m + 1) * YZ) := by
              have h1 : hZ * ((m + 1) * (k0 + 1) * YZ) = (m + 1) * YZ * ((k0 + 1) * hZ) := by
                let e : Nat -> Nat | 0 => hZ | 1 => m + 1 | 2 => k0 + 1 | _ => YZ
                exact pexpr_eq_of_norm e (pv 0 * (pv 1 * pv 2 * pv 3)) (pv 1 * pv 3 * (pv 2 * pv 0)) rfl
              rw [h1, hkhZ]
              let e : Nat -> Nat | 0 => m + 1 | 1 => YZ | 2 => Delta3 | _ => rho
              exact pexpr_eq_of_norm e (pv 0 * pv 1 * (pv 2 + pv 3)) (pv 0 * (pv 2 * pv 1) + pv 3 * (pv 0 * pv 1)) rfl
            rw [hL, hR] at hmul
            have hdrop := Nat.le_trans hmul (add_le_add_left_p ((m + 1) * (Delta3 * YZ)) (mul_le_mul_left_p rho hc1))
            exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p m)) (le_of_add_le_add_right_p hdrop)
        | inr hc2 =>
            have hm1 : 1 <= m := by
              cases m with
              | zero =>
                  rw [Nat.zero_add, Nat.one_mul] at hc2
                  have hbad : hZ + 1 <= hZ + 0 := Nat.le_trans hc2 (by rw [Nat.add_zero]; exact hYZ)
                  exact absurd (le_of_add_le_add_left_p hbad) (Nat.not_succ_le_zero 0)
              | succ m' => exact succ_le_succ_p (zero_le_p m')
            have hk4 : 4 <= k0 := by rw [hk0]; exact add_le_add_right_p hm1 3
            have h4hZ : 4 * hZ <= Delta3 := Nat.le_trans (mul_le_mul_right_p hk4 hZ) hkle
            have hc2_le : hZ <= (m + 1) * YZ := Nat.le_trans (le_add_right_p hZ 1) hc2
            have hsq : hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ := by
              have h1 := add_le_add_right_p (mul_le_mul_right_p hc2_le hZ) (2 * hZ * YZ)
              have hM : (m + 1) * YZ * hZ + 2 * hZ * YZ = (k0 * hZ) * YZ := by
                rw [hk0]
                let e : Nat -> Nat | 0 => m | 1 => YZ | _ => hZ
                exact pexpr_eq_of_norm e ((pv 0 + 1) * pv 1 * pv 2 + 2 * pv 2 * pv 1) (((pv 0 + 3) * pv 2) * pv 1) rfl
              rw [hM] at h1
              exact Nat.le_trans h1 (mul_le_mul_right_p hkle YZ)
            have hsum_le : AY + dB <= (k0 + 1) * YZ := by
              have h1 := Nat.le_trans (le_add_right_p ((m + 1) * (AY + dB)) rho) hred
              rw [mul_assoc_p] at h1
              exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p m)) h1
            have hhZ_sum : hZ * (AY + dB) <= (Delta3 + hZ) * YZ := by
              have h1 := mul_le_mul_left_p hZ hsum_le
              have hM : hZ * ((k0 + 1) * YZ) = ((k0 + 1) * hZ) * YZ := by
                let e : Nat -> Nat | 0 => hZ | 1 => k0 + 1 | _ => YZ
                exact pexpr_eq_of_norm e (pv 0 * (pv 1 * pv 2)) ((pv 1 * pv 0) * pv 2) rfl
              rw [hM, hkhZ] at h1
              exact Nat.le_trans h1 (mul_le_mul_right_p (add_le_add_left_p Delta3 hrho) YZ)
            exact Or.inr ⟨h4hZ, hsq, hhZ_sum⟩
      refine ⟨hdich, ?_⟩
      cases m with
      | zero =>
          refine Or.inl ⟨hD3, ?_, ?_⟩
          · rw [hk0] at hkhZ; exact Nat.le_trans (le_add_right_p Delta3 rho) (by rw [← hkhZ]; exact Nat.le.refl)
          · rw [hk0] at hmast
            let e : Nat -> Nat | 0 => AY + dB | 1 => hZ | 2 => YZ | _ => Delta3
            have hL : (AY + dB) + 4 * hZ = (0 + 1) * (AY + dB) + ((0 + 3) + 1) * hZ :=
              pexpr_eq_of_norm e (pv 0 + 4 * pv 1) ((0 + 1) * pv 0 + ((0 + 3) + 1) * pv 1) rfl
            have hR : (0 + 1) * ((0 + 3) + 1) * YZ + Delta3 = 4 * YZ + Delta3 :=
              pexpr_eq_of_norm e ((0 + 1) * ((0 + 3) + 1) * pv 2 + pv 3) (4 * pv 2 + pv 3) rfl
            rw [hL, ← hR]; exact hmast
      | succ m1 =>
          cases m1 with
          | zero =>
              refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
              · rw [hk0] at hkle; exact hkle
              · rw [hk0] at hkhZ; exact Nat.le_trans (le_add_right_p Delta3 rho) (by rw [← hkhZ]; exact Nat.le.refl)
              · rw [hk0] at hmast
                let e : Nat -> Nat | 0 => AY + dB | 1 => hZ | 2 => YZ | _ => Delta3
                have hL : 2 * (AY + dB) + 5 * hZ = ((0 + 1) + 1) * (AY + dB) + (((0 + 1) + 3) + 1) * hZ :=
                  pexpr_eq_of_norm e (2 * pv 0 + 5 * pv 1) (((0 + 1) + 1) * pv 0 + (((0 + 1) + 3) + 1) * pv 1) rfl
                have hR : ((0 + 1) + 1) * (((0 + 1) + 3) + 1) * YZ + Delta3 = 10 * YZ + Delta3 :=
                  pexpr_eq_of_norm e (((0 + 1) + 1) * (((0 + 1) + 3) + 1) * pv 2 + pv 3) (10 * pv 2 + pv 3) rfl
                rw [hL, ← hR]; exact hmast
          | succ m2 =>
              refine Or.inr (Or.inr ?_)
              have h5 : 5 <= k0 := by
                rw [hk0]; let e : Nat -> Nat | _ => m2
                exact pexpr_le_of_norm e 5 (((pv 0 + 1) + 1) + 3) rfl
              exact Nat.le_trans (mul_le_mul_right_p h5 hZ) hkle

end TrevIuEffectiveQuarterTower
