-- End-to-End Real-Matroid Bridge (Section 4) Pillar II.1b (Theorem 9):
-- Exact Pure-`Nat` Discrete 3-Regime Clamped `Y^*` Concave-Chord Sum over Arbitrary Sorted `List Nat`.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.DiscreteConcaveChordCore

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Theorem 9 (Exact Pure-`Nat` Discrete Clamped `Y^*` Concave-Chord Sum over Arbitrary Sorted `cs`):
    For ANY sorted nondecreasing `cs : List Nat` (`length = YZ`, `listSumN cs <= 2 * AY`) and ANY
    signed `b = b_pos - b_neg`, `x : Nat`, proves across ALL 3 clamping regimes:
    `2 * YZ * b_pos <= 2 * discreteYStarClampedSum x b_pos b_neg 0 cs + 2 * YZ * (AY + b_neg)`. -/
theorem discrete_chebyshev_and_concave_chord_clamped_sum
    (x b_pos b_neg AY : Nat) (cs : List Nat)
    (hnd : isNondecN cs) (hAY : listSumN cs <= 2 * AY) :
    2 * cs.length * b_pos <= 2 * discreteYStarClampedSum x b_pos b_neg 0 cs + 2 * cs.length * (AY + b_neg) := by
  let n := cs.length; let S := listSumN cs
  cases Nat.le_total b_pos (b_neg + x) with
  | inl hbx =>
      have h1 := mul_le_mul_left_p 2 (Internal.ystar_ge_len_x x b_pos b_neg 0 cs)
      have h2 := mul_le_mul_left_p (2 * n) hbx
      refine Nat.le_trans h2 ?_
      let e : Nat -> Nat | 0 => n | 1 => b_neg | 2 => x | 3 => AY | _ => discreteYStarClampedSum x b_pos b_neg 0 cs
      have hL : 2 * n * (b_neg + x) = 2 * (n * x) + 2 * n * b_neg := pexpr_eq_of_norm e (2 * pv 0 * (pv 1 + pv 2)) (2 * (pv 0 * pv 2) + 2 * pv 0 * pv 1) rfl
      rw [hL]; refine Nat.le_trans (add_le_add_right_p h1 _) ?_
      exact pexpr_le_of_norm e (2 * pv 4 + 2 * pv 0 * pv 1) (2 * pv 4 + 2 * pv 0 * (pv 3 + pv 1)) rfl
  | inr hxb =>
      cases Nat.le_total (b_neg + x + S) b_pos with
      | inl htop =>
          have h1 := mul_le_mul_left_p 2 (Internal.ystar_unclamped_ge x b_pos b_neg 0 cs)
          have h2 := Internal.discrete_chebyshev_pref cs hnd
          have h3 : n * S <= 2 * n * AY := by
            have hm := mul_le_mul_left_p n hAY
            let e : Nat -> Nat | 0 => n | _ => AY
            have hR : n * (2 * AY) = 2 * n * AY := pexpr_eq_of_norm e (pv 0 * (2 * pv 1)) (2 * pv 0 * pv 1) rfl
            rw [← hR]; exact hm
          let e : Nat -> Nat | 0 => n | 1 => b_pos | 2 => discreteYStarClampedSum x b_pos b_neg 0 cs | 3 => b_neg | 4 => Internal.prefSumSum 0 cs | _ => AY
          have hL : 2 * n * b_pos = 2 * (n * b_pos) := by rw [mul_assoc_p]
          have hM : 2 * (discreteYStarClampedSum x b_pos b_neg 0 cs + n * b_neg + Internal.prefSumSum 0 cs) =
                    2 * discreteYStarClampedSum x b_pos b_neg 0 cs + 2 * n * b_neg + 2 * Internal.prefSumSum 0 cs :=
            pexpr_eq_of_norm e (2 * (pv 2 + pv 0 * pv 3 + pv 4)) (2 * pv 2 + 2 * pv 0 * pv 3 + 2 * pv 4) rfl
          have hR : 2 * discreteYStarClampedSum x b_pos b_neg 0 cs + 2 * n * b_neg + 2 * n * AY =
                    2 * discreteYStarClampedSum x b_pos b_neg 0 cs + 2 * n * (AY + b_neg) :=
            pexpr_eq_of_norm e (2 * pv 2 + 2 * pv 0 * pv 3 + 2 * pv 0 * pv 5) (2 * pv 2 + 2 * pv 0 * (pv 5 + pv 3)) rfl
          rw [hL, ← hR]; exact Nat.le_trans h1 (by rw [hM]; exact add_le_add_left_p _ (Nat.le_trans h2 h3))
      | inr hmid =>
          cases exists_add_of_le_p hxb with
          | intro p hp =>
              have hpS : p <= S := le_of_add_le_add_left_p (c := b_neg + x) (by rw [hp]; exact hmid)
              cases hS : listSumN cs with
              | zero =>
                  have hpS0 : p <= 0 := by rw [← hS]; exact hpS
                  have hp0 := Nat.eq_zero_of_le_zero hpS0
                  rw [hp0, Nat.add_zero] at hp
                  have h1 := mul_le_mul_left_p 2 (Internal.ystar_ge_len_x x b_pos b_neg 0 cs)
                  rw [← hp] at h1 ⊢
                  let e : Nat -> Nat | 0 => n | 1 => b_neg | 2 => x | 3 => AY | _ => discreteYStarClampedSum x (b_neg + x) b_neg 0 cs
                  have hL : 2 * n * (b_neg + x) = 2 * (n * x) + 2 * n * b_neg := pexpr_eq_of_norm e (2 * pv 0 * (pv 1 + pv 2)) (2 * (pv 0 * pv 2) + 2 * pv 0 * pv 1) rfl
                  rw [hL]; refine Nat.le_trans (add_le_add_right_p h1 _) ?_
                  exact pexpr_le_of_norm e (2 * pv 4 + 2 * pv 0 * pv 1) (2 * pv 4 + 2 * pv 0 * (pv 3 + pv 1)) rfl
              | succ S' =>
                  let S1 := S' + 1
                  have hS1 : 1 <= S1 := succ_le_succ_p (zero_le_p S')
                  have hpS1 : p <= S1 := by change p <= S' + 1; rw [← hS]; exact hpS
                  have hAY1 : S1 <= 2 * AY := by change S' + 1 <= 2 * AY; rw [← hS]; exact hAY
                  cases hn : cs.length with
                  | zero => rw [Nat.mul_zero, Nat.zero_mul]; exact zero_le_p _
                  | succ n' =>
                      let n1 := n' + 1
                      have hn1 : 1 <= n1 := succ_le_succ_p (zero_le_p n')
                      have hshift : ∀ pr lst, discreteYStarClampedSum x (b_neg + x + p) b_neg pr lst =
                                              discreteYStarClampedSum x (x + p) 0 pr lst := fun pr lst => by
                        induction lst generalizing pr with
                        | nil => rfl
                        | cons c0 xs0 ih0 =>
                            dsimp [discreteYStarClampedSum]
                            have hsub : b_neg + x + p - (b_neg + pr) = x + p - (0 + pr) := by
                              rw [Nat.zero_add, Nat.add_assoc b_neg x p]
                              have hc : ∀ (a u v : Nat), (a + u) - (a + v) = u - v := fun a u v => by
                                induction a with
                                | zero => rw [Nat.zero_add, Nat.zero_add]
                                | succ a' iha =>
                                    rw [Nat.add_comm (a' + 1) u, ← Nat.add_assoc, Nat.add_comm u a',
                                        Nat.add_comm (a' + 1) v, ← Nat.add_assoc, Nat.add_comm v a', succ_sub_succ_p]
                                    exact iha
                              exact hc b_neg (x + p) pr
                            rw [hsub, ih0 (pr + c0)]
                      have hconc := Internal.concave_prefix_le_chord_aux S1 n1 0 0 cs hnd (by rw [hn]; exact Nat.zero_add n1) (by rw [hS]; exact Nat.zero_add S1) (by rw [Nat.mul_zero, Nat.zero_mul]; exact Nat.le.refl) x p
                      dsimp [discreteRampSum] at hconc
                      rw [hn] at hconc
                      have hramp := discrete_ramp_sum_sq_lower_bound (n1 * p) S1 n1 hS1 (by rw [Nat.mul_comm S1 n1]; exact mul_le_mul_left_p n1 hpS1)
                      have hsq : 2 * (n1 * p) * (n1 * S1) <= (n1 * p) * (n1 * p) + (n1 * S1) * (n1 * S1) := by
                        cases Nat.le_total (n1 * p) (n1 * S1) with
                        | inl h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => n1 * p | _ => d; exact pexpr_le_of_norm e (2 * pv 0 * (pv 0 + pv 1)) (pv 0 * pv 0 + (pv 0 + pv 1) * (pv 0 + pv 1)) rfl
                        | inr h => cases exists_add_of_le_p h with | intro d hd => rw [← hd]; let e : Nat -> Nat | 0 => n1 * S1 | _ => d; exact pexpr_le_of_norm e (2 * (pv 0 + pv 1) * pv 0) ((pv 0 + pv 1) * (pv 0 + pv 1) + pv 0 * pv 0) rfl
                      have h2xp : 2 * n1 * (x + p) <= 2 * discreteYStarClampedSum x (x + p) 0 0 cs + n1 * S1 := by
                        apply le_of_mul_le_mul_left_p (k := n1 * S1) (by have h := mul_le_mul_p hn1 hS1; rw [Nat.one_mul] at h; exact h)
                        have hA := add_le_add_right_p (Nat.le_trans hsq (add_le_add_right_p hramp _)) (2 * S1 * (n1 * (n1 * x)))
                        have hB := mul_le_mul_left_p (2 * S1) hconc
                        let e : Nat -> Nat | 0 => n1 * S1 | 1 => n1 * p | 2 => S1 | 3 => n1 * (n1 * x) | 4 => discreteRampSum (n1 * p) S1 n1 | 5 => n1 | _ => discreteYStarClampedSum x (x + p) 0 0 cs
                        have hL : (n1 * S1) * (2 * n1 * (x + p)) = 2 * (n1 * p) * (n1 * S1) + 2 * S1 * (n1 * (n1 * x)) := by
                          let eL : Nat -> Nat | 0 => n1 | 1 => S1 | 2 => p | _ => x
                          exact pexpr_eq_of_norm eL ((pv 0 * pv 1) * (2 * pv 0 * (pv 3 + pv 2))) (2 * (pv 0 * pv 2) * (pv 0 * pv 1) + 2 * pv 1 * (pv 0 * (pv 0 * pv 3))) rfl
                        have hM : (2 * S1 * discreteRampSum (n1 * p) S1 n1 + (n1 * S1) * (n1 * S1)) + 2 * S1 * (n1 * (n1 * x)) =
                                  2 * S1 * (n1 * (n1 * x) + discreteRampSum (n1 * p) S1 n1) + (n1 * S1) * (n1 * S1) :=
                          pexpr_eq_of_norm e ((2 * pv 2 * pv 4 + pv 0 * pv 0) + 2 * pv 2 * pv 3)
                            (2 * pv 2 * (pv 3 + pv 4) + pv 0 * pv 0) rfl
                        have hR : 2 * S1 * (n1 * discreteYStarClampedSum x (x + p) 0 0 cs) + (n1 * S1) * (n1 * S1) =
                                  (n1 * S1) * (2 * discreteYStarClampedSum x (x + p) 0 0 cs + n1 * S1) := by
                          let eR : Nat -> Nat | 0 => n1 | 1 => S1 | _ => discreteYStarClampedSum x (x + p) 0 0 cs
                          exact pexpr_eq_of_norm eR (2 * pv 1 * (pv 0 * pv 2) + (pv 0 * pv 1) * (pv 0 * pv 1)) ((pv 0 * pv 1) * (2 * pv 2 + pv 0 * pv 1)) rfl
                        rw [hL, ← hR]; exact Nat.le_trans hA (by rw [hM]; exact add_le_add_right_p hB _)
                      rw [← hp, hshift 0 cs]
                      have hS_AY : n1 * S1 <= 2 * n1 * AY := by
                        have hm := mul_le_mul_left_p n1 hAY1
                        let e : Nat -> Nat | 0 => n1 | _ => AY
                        have hE : n1 * (2 * AY) = 2 * n1 * AY := pexpr_eq_of_norm e (pv 0 * (2 * pv 1)) (2 * pv 0 * pv 1) rfl
                        rw [← hE]; exact hm
                      have hfin := add_le_add_right_p (Nat.le_trans h2xp (add_le_add_left_p _ hS_AY)) (2 * n1 * b_neg)
                      let yv := discreteYStarClampedSum x (x + p) 0 0 cs
                      let e : Nat -> Nat | 0 => n1 | 1 => b_neg | 2 => x | 3 => p | 4 => yv | _ => AY
                      have hL : 2 * n1 * (b_neg + x + p) = 2 * n1 * (x + p) + 2 * n1 * b_neg :=
                        pexpr_eq_of_norm e (2 * pv 0 * (pv 1 + pv 2 + pv 3)) (2 * pv 0 * (pv 2 + pv 3) + 2 * pv 0 * pv 1) rfl
                      have hR : (2 * yv + 2 * n1 * AY) + 2 * n1 * b_neg = 2 * yv + 2 * n1 * (AY + b_neg) :=
                        pexpr_eq_of_norm e ((2 * pv 4 + 2 * pv 0 * pv 5) + 2 * pv 0 * pv 1) (2 * pv 4 + 2 * pv 0 * (pv 5 + pv 1)) rfl
                      change 2 * n1 * (b_neg + x + p) <= 2 * yv + 2 * n1 * (AY + b_neg)
                      rw [hL, ← hR]; exact hfin

end TrevIuEffectiveQuarterTower
