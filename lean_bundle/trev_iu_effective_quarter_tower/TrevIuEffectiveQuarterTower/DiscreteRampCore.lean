-- End-to-End Real-Matroid Bridge (Section 4) Pillar I.3a (Theorem 5):
-- Pure-`Nat` Discrete Ramp Sum `p^2 <= 2*m * sum max(0, p - m*j)` and Clamped Shell Sum Helpers.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.ShellSpreadingBridge

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Pure-`Nat` discrete truncated ramp sum `sum_{j = 0}^{H - 1} max(0, p - m*j)`. -/
def discreteRampSum (p m : Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => discreteRampSum p m n + (p - m * n)

/-- Pure-`Nat` discrete clamped single-shell rank-drop sum `sum_{q = 0}^{H - 1} max(x, M0 - m*q)`. -/
def shellClampedSum (x M0 m : Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 =>
      let val := M0 - m * n
      shellClampedSum x M0 m n + (if Nat.ble x val then val else x)

private def ramp_sq_pair : PExpr × PExpr :=
  let pm := pv 0 + (pv 1 + 1)
  let pp := pm * pv 2 + pv 0
  (pp * pp + pm * (pm * (pv 2 * (pv 2 + 1))), pm * (2 * ((pv 2 + 1) * pp)))

private theorem ramp_sq_ok : polyLe (normExpr ramp_sq_pair.1) (normExpr ramp_sq_pair.2) = true := rfl

private def ramp_full_pair : PExpr × PExpr :=
  let pp := pv 0 * (pv 1 + 1)
  (pp * pp + pv 0 * (pv 0 * (pv 1 * (pv 1 + 1))), pv 0 * (2 * ((pv 1 + 1) * pp)))

private theorem ramp_full_ok : polyLe (normExpr ramp_full_pair.1) (normExpr ramp_full_pair.2) = true := rfl

namespace Internal

theorem sub_eq_zero_of_le_dr {a b : Nat} (h : a <= b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a' ih =>
      cases b with
      | zero => cases h
      | succ b' => rw [succ_sub_succ_p]; exact ih (Nat.le_of_succ_le_succ h)

theorem discreteRampSum_succ (p m n : Nat) :
    discreteRampSum p m (n + 1) = discreteRampSum p m n + (p - m * n) := rfl

theorem rampSum_mono (p m : Nat) {n1 n2 : Nat} (h : n1 <= n2) :
    discreteRampSum p m n1 <= discreteRampSum p m n2 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le_trans ih (le_add_right_p _ _)

theorem rampSum_exact_unclamped (p m : Nat) :
    ∀ n, m * n <= p -> 2 * discreteRampSum p m (n + 1) + m * (n * (n + 1)) = 2 * ((n + 1) * p)
  | 0, _ => by dsimp [discreteRampSum]; rw [Nat.zero_add, Nat.one_mul]
  | n + 1, hle => by
      have hprev : m * n <= p := Nat.le_trans (mul_le_mul_left_p m (le_add_right_p n 1)) hle
      have ih := rampSum_exact_unclamped p m n hprev
      rw [discreteRampSum_succ p m (n + 1)]
      have hsub : (p - m * (n + 1)) + m * (n + 1) = p := sub_add_cancel_p hle
      have h2sub : 2 * (p - m * (n + 1)) + 2 * (m * (n + 1)) = 2 * p := by
        rw [← Nat.left_distrib, hsub]
      apply add_right_cancel_p (c := 2 * (m * (n + 1)))
      let e : Nat -> Nat | 0 => discreteRampSum p m (n + 1) | 1 => p - m * (n + 1) | 2 => m | 3 => n | _ => p
      have hL : (2 * (discreteRampSum p m (n + 1) + (p - m * (n + 1))) + m * ((n + 1) * (n + 1 + 1))) + 2 * (m * (n + 1)) =
                (2 * discreteRampSum p m (n + 1) + m * (n * (n + 1))) + (2 * (p - m * (n + 1)) + 2 * (m * (n + 1))) + 2 * (m * (n + 1)) :=
        pexpr_eq_of_norm e
          ((2 * (pv 0 + pv 1) + pv 2 * ((pv 3 + 1) * (pv 3 + 1 + 1))) + 2 * (pv 2 * (pv 3 + 1)))
          ((2 * pv 0 + pv 2 * (pv 3 * (pv 3 + 1))) + (2 * pv 1 + 2 * (pv 2 * (pv 3 + 1))) + 2 * (pv 2 * (pv 3 + 1))) rfl
      rw [hL, ih, h2sub]
      exact pexpr_eq_of_norm e (2 * ((pv 3 + 1) * pv 4) + 2 * pv 4 + 2 * (pv 2 * (pv 3 + 1)))
        (2 * ((pv 3 + 1 + 1) * pv 4) + 2 * (pv 2 * (pv 3 + 1))) rfl

theorem shellClampedSum_ge_Hx (x M0 m H : Nat) :
    H * x <= shellClampedSum x M0 m H := by
  induction H with
  | zero => dsimp [shellClampedSum]; rw [Nat.zero_mul]; exact Nat.le.refl
  | succ n ih =>
      dsimp [shellClampedSum]; rw [Nat.succ_mul]
      cases hble : Nat.ble x (M0 - m * n) with
      | true => exact add_le_add_p ih (nat_le_of_ble_true hble)
      | false => exact add_le_add_right_p ih x

theorem shellClampedSum_ge_shift_ramp (x p m H : Nat) :
    H * x + discreteRampSum p m H <= shellClampedSum x (x + p) m H := by
  induction H with
  | zero => dsimp [discreteRampSum, shellClampedSum]; rw [Nat.zero_mul]; exact Nat.le.refl
  | succ n ih =>
      dsimp [discreteRampSum, shellClampedSum]
      have hterm : x + (p - m * n) <= (if Nat.ble x (x + p - m * n) then x + p - m * n else x) := by
        cases Nat.le_total (m * n) p with
        | inl hle =>
            cases exists_add_of_le_p hle with
            | intro d hd =>
                have hs1 : p - m * n = d := by rw [← hd, Nat.add_comm (m * n) d, add_sub_cancel_p]
                have hs2 : x + p - m * n = x + d := by
                  rw [← hd, ← Nat.add_assoc, Nat.add_comm x (m * n), Nat.add_assoc, Nat.add_comm (m * n) (x + d), add_sub_cancel_p]
                rw [hs1, hs2]
                cases hble : Nat.ble x (x + d) with
                | true => exact Nat.le.refl
                | false =>
                    exfalso
                    have hlt := nat_lt_of_ble_false hble
                    have hbad : x + (d + 1) <= x + 0 := by rw [Nat.add_zero, ← Nat.add_assoc]; exact hlt
                    exact Nat.not_succ_le_zero d (le_of_add_le_add_left_p hbad)
        | inr hge =>
            rw [sub_eq_zero_of_le_dr hge, Nat.add_zero]
            cases hble : Nat.ble x (x + p - m * n) with
            | true => exact nat_le_of_ble_true hble
            | false => exact Nat.le.refl
      have hcomb := add_le_add_p ih hterm
      let e : Nat -> Nat | 0 => n | 1 => x | 2 => discreteRampSum p m n | _ => p - m * n
      have hL : (n + 1) * x + (discreteRampSum p m n + (p - m * n)) = (n * x + discreteRampSum p m n) + (x + (p - m * n)) :=
        pexpr_eq_of_norm e ((pv 0 + 1) * pv 1 + (pv 2 + pv 3)) ((pv 0 * pv 1 + pv 2) + (pv 1 + pv 3)) rfl
      rw [hL]; exact hcomb

end Internal

/-- Theorem 5 (Exact Pure-`Nat` Discrete Ramp Sum Lower Bound, Zero Integrals):
    For every `m >= 1` and `p <= m * H`, proves `p^2 <= 2 * m * discreteRampSum p m H`. -/
theorem discrete_ramp_sum_sq_lower_bound (p m H : Nat) (hm : 1 <= m) (hp : p <= m * H) :
    p * p <= 2 * m * discreteRampSum p m H := by
  cases m with
  | zero => cases hm
  | succ m' =>
      let m1 := m' + 1
      cases Internal.exists_div_mod_f p m' with
      | intro q hq =>
          cases hq with
          | intro rem hrem =>
              have hmq : m1 * q + rem = p := by rw [Nat.mul_comm m1 q]; exact hrem.2
              cases le_or_succ_le_p (q + 1) H with
              | inl hqH =>
                  have hmono := mul_le_mul_left_p (2 * m1) (Internal.rampSum_mono p m1 hqH)
                  have hex := Internal.rampSum_exact_unclamped p m1 q (by rw [← hmq]; exact le_add_right_p (m1 * q) rem)
                  have hm_ex := congrArg (fun z => m1 * z) hex
                  cases exists_add_of_le_p hrem.1 with
                  | intro d hd =>
                      have hm1_eq : m1 = rem + (d + 1) := by
                        show m' + 1 = rem + (d + 1); rw [← Nat.add_assoc, hd]
                      have hsq : p * p + m1 * (m1 * (q * (q + 1))) <= m1 * (2 * ((q + 1) * p)) := by
                        rw [← hmq, hm1_eq]
                        let e : Nat -> Nat | 0 => rem | 1 => d | _ => q
                        exact pexpr_le_of_norm e ramp_sq_pair.1 ramp_sq_pair.2 ramp_sq_ok
                      rw [← hm_ex, Nat.left_distrib m1 (2 * discreteRampSum p m1 (q + 1)) _,
                          ← mul_assoc_p m1 2 (discreteRampSum p m1 (q + 1)),
                          Nat.mul_comm m1 2] at hsq
                      exact Nat.le_trans (le_of_add_le_add_right_p hsq) hmono
              | inr hHq =>
                  cases H with
                  | zero =>
                      rw [Nat.mul_zero] at hp; have hp0 := Nat.eq_zero_of_le_zero hp
                      rw [hp0, Nat.zero_mul]; exact zero_le_p _
                  | succ H' =>
                      have hq_ge : H' + 1 <= q := Nat.le_of_succ_le_succ hHq
                      have h1 : m1 * (H' + 1) + rem <= p := by
                        rw [← hmq]; exact add_le_add_right_p (mul_le_mul_left_p m1 hq_ge) rem
                      have hrem0 : rem = 0 := Nat.eq_zero_of_le_zero (le_of_add_le_add_left_p (c := m1 * (H' + 1)) (by rw [Nat.add_zero]; exact Nat.le_trans h1 hp))
                      have hp_eq : p = m1 * (H' + 1) := le_antisymm_p hp (by rw [hrem0, Nat.add_zero] at h1; exact h1)
                      have hex := Internal.rampSum_exact_unclamped p m1 H' (by rw [hp_eq]; exact mul_le_mul_left_p m1 (le_add_right_p H' 1))
                      have hm_ex := congrArg (fun z => m1 * z) hex
                      have hsq : p * p + m1 * (m1 * (H' * (H' + 1))) <= m1 * (2 * ((H' + 1) * p)) := by
                        rw [hp_eq]
                        let e : Nat -> Nat | 0 => m1 | _ => H'
                        exact pexpr_le_of_norm e ramp_full_pair.1 ramp_full_pair.2 ramp_full_ok
                      rw [← hm_ex, Nat.left_distrib m1 (2 * discreteRampSum p m1 (H' + 1)) _,
                          ← mul_assoc_p m1 2 (discreteRampSum p m1 (H' + 1)), Nat.mul_comm m1 2] at hsq
                      exact le_of_add_le_add_right_p hsq

end TrevIuEffectiveQuarterTower
