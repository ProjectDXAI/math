-- End-to-End Real-Matroid Bridge (Section 4) Pillar II.1a (Theorem 8 + Concave-Chord Core Helpers):
-- Exact Pure-`Nat` Discrete Clamped Shared-Basis Sum (Arbitrary Signed `b in Z`),
-- Discrete Chebyshev Prefix Inequality, and Concave Prefix Chord Lemma over Sorted `List Nat`.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.P3AllRegimesBridge

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Pure-`Nat` discrete clamped shared-basis sum `sum_{q=0}^{hF-1} max(0, (b_pos - b_neg) - 2*q)`. -/
def sharedBasisClampedSum (b_pos b_neg : Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => sharedBasisClampedSum b_pos b_neg n + (b_pos - (b_neg + 2 * n))

/-- Pure-`Nat` discrete clamped `Y^*` concave-chord sum `sum_{q=0}^{YZ-1} max(x, (b_pos - b_neg) - pref_q)`. -/
def discreteYStarClampedSum (x b_pos b_neg pref : Nat) : List Nat -> Nat
  | [] => 0
  | c :: cs =>
      let val := b_pos - (b_neg + pref)
      (if Nat.ble x val then val else x) + discreteYStarClampedSum x b_pos b_neg (pref + c) cs

def allGeN (m0 : Nat) : List Nat -> Prop
  | [] => True
  | x :: xs => m0 <= x ∧ allGeN m0 xs

def isNondecN : List Nat -> Prop
  | [] => True
  | x :: xs => allGeN x xs ∧ isNondecN xs

namespace Internal

def prefSumSum (pref : Nat) : List Nat -> Nat
  | [] => 0
  | c :: cs => pref + prefSumSum (pref + c) cs

theorem sub_add_ge_p (a b : Nat) : a <= (a - b) + b := by
  cases Nat.le_total b a with
  | inl h => rw [sub_add_cancel_p h]; exact Nat.le.refl
  | inr h => exact Nat.le_trans h (le_add_left_p _ _)

theorem allGeN_mul_len (m0 : Nat) (cs : List Nat) (hge : allGeN m0 cs) :
    cs.length * m0 <= listSumN cs := by
  induction cs with
  | nil => dsimp [List.length, listSumN]; rw [Nat.zero_mul]; exact Nat.le.refl
  | cons x xs ih =>
      cases hge with
      | intro hx hxs =>
          dsimp [List.length, listSumN]; rw [Nat.succ_mul, Nat.add_comm (xs.length * m0) m0]
          exact add_le_add_p hx (ih hxs)

theorem prefSumSum_shift (p0 : Nat) (cs : List Nat) :
    prefSumSum p0 cs = cs.length * p0 + prefSumSum 0 cs := by
  induction cs generalizing p0 with
  | nil => dsimp [prefSumSum, List.length]; rw [Nat.zero_mul]
  | cons c xs ih =>
      dsimp [prefSumSum, List.length]
      rw [ih (p0 + c), ih (0 + c), Nat.zero_add c, Nat.zero_add, Nat.succ_mul]
      let e : Nat -> Nat | 0 => p0 | 1 => xs.length | 2 => c | _ => prefSumSum 0 xs
      exact pexpr_eq_of_norm e (pv 0 + (pv 1 * (pv 0 + pv 2) + pv 3)) ((pv 1 * pv 0 + pv 0) + (pv 1 * pv 2 + pv 3)) rfl

theorem discrete_chebyshev_pref (cs : List Nat) (hnd : isNondecN cs) :
    2 * prefSumSum 0 cs <= cs.length * listSumN cs := by
  induction cs with
  | nil => dsimp [prefSumSum, List.length, listSumN]; exact zero_le_p _
  | cons c xs ih =>
      cases hnd with
      | intro hge hnd_xs =>
          dsimp [prefSumSum, List.length, listSumN]
          rw [Nat.zero_add c, Nat.zero_add, prefSumSum_shift c xs]
          have h1 := allGeN_mul_len c xs hge
          have h2 := ih hnd_xs
          have hcomb := add_le_add_p h1 h2
          let e : Nat -> Nat | 0 => xs.length | 1 => c | 2 => prefSumSum 0 xs | _ => listSumN xs
          have hL : 2 * (xs.length * c + prefSumSum 0 xs) = (xs.length * c + 2 * prefSumSum 0 xs) + xs.length * c :=
            pexpr_eq_of_norm e (2 * (pv 0 * pv 1 + pv 2)) ((pv 0 * pv 1 + 2 * pv 2) + pv 0 * pv 1) rfl
          rw [hL]; refine Nat.le_trans (add_le_add_right_p hcomb (xs.length * c)) ?_
          exact pexpr_le_of_norm e ((pv 3 + pv 0 * pv 3) + pv 0 * pv 1) ((pv 0 + 1) * (pv 1 + pv 3)) rfl

theorem ystar_ge_len_x (x b_pos b_neg pref : Nat) (cs : List Nat) :
    cs.length * x <= discreteYStarClampedSum x b_pos b_neg pref cs := by
  induction cs generalizing pref with
  | nil => dsimp [List.length, discreteYStarClampedSum]; rw [Nat.zero_mul]; exact Nat.le.refl
  | cons c xs ih =>
      dsimp [List.length, discreteYStarClampedSum]; rw [Nat.succ_mul, Nat.add_comm (xs.length * x) x]
      cases hble : Nat.ble x (b_pos - (b_neg + pref)) with
      | true => exact add_le_add_p (nat_le_of_ble_true hble) (ih (pref + c))
      | false => exact add_le_add_left_p x (ih (pref + c))

theorem ystar_unclamped_ge (x b_pos b_neg pref : Nat) (cs : List Nat) :
    cs.length * b_pos <= discreteYStarClampedSum x b_pos b_neg pref cs + cs.length * b_neg + prefSumSum pref cs := by
  induction cs generalizing pref with
  | nil => dsimp [List.length, discreteYStarClampedSum, prefSumSum]; rw [Nat.zero_mul]; exact zero_le_p _
  | cons c xs ih =>
      dsimp [List.length, discreteYStarClampedSum, prefSumSum]
      have hterm : b_pos <= (if Nat.ble x (b_pos - (b_neg + pref)) then b_pos - (b_neg + pref) else x) + (b_neg + pref) := by
        cases hble : Nat.ble x (b_pos - (b_neg + pref)) with
        | true => exact sub_add_ge_p b_pos (b_neg + pref)
        | false =>
            have hxgt : b_pos - (b_neg + pref) <= x := Nat.le_trans (le_add_right_p _ 1) (nat_lt_of_ble_false hble)
            exact Nat.le_trans (sub_add_ge_p b_pos (b_neg + pref)) (add_le_add_right_p hxgt (b_neg + pref))
      have hcomb := add_le_add_p hterm (ih (pref + c))
      let v0 := if Nat.ble x (b_pos - (b_neg + pref)) then b_pos - (b_neg + pref) else x
      let v3 := discreteYStarClampedSum x b_pos b_neg (pref + c) xs
      let v5 := prefSumSum (pref + c) xs
      let e : Nat -> Nat | 0 => v0 | 1 => b_neg | 2 => pref | 3 => v3 | 4 => xs.length | 5 => v5 | _ => b_pos
      have hL : (xs.length + 1) * b_pos = b_pos + xs.length * b_pos := pexpr_eq_of_norm e ((pv 4 + 1) * pv 6) (pv 6 + pv 4 * pv 6) rfl
      have hR : (v0 + (b_neg + pref)) + (v3 + xs.length * b_neg + v5) =
                (v0 + v3) + (xs.length + 1) * b_neg + (pref + v5) :=
        pexpr_eq_of_norm e ((pv 0 + (pv 1 + pv 2)) + (pv 3 + pv 4 * pv 1 + pv 5)) ((pv 0 + pv 3) + (pv 4 + 1) * pv 1 + (pv 2 + pv 5)) rfl
      change (xs.length + 1) * b_pos <= (v0 + v3) + (xs.length + 1) * b_neg + (pref + v5)
      rw [hL, ← hR]; exact hcomb

theorem concave_prefix_le_chord_aux (S n : Nat) :
    ∀ (j pref : Nat) (cs : List Nat), isNondecN cs ->
      j + cs.length = n -> pref + listSumN cs = S -> n * pref <= j * S ->
      ∀ (x p : Nat),
      n * (cs.length * x) + (discreteRampSum (n * p) S n - discreteRampSum (n * p) S j) <=
      n * discreteYStarClampedSum x (x + p) 0 pref cs := by
  intro j pref cs hnd hlen hsum hinv x p
  induction cs generalizing j pref with
  | nil =>
      dsimp [List.length, discreteYStarClampedSum] at hlen ⊢
      rw [hlen, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
      have hz : discreteRampSum (n * p) S n - discreteRampSum (n * p) S n = 0 := by
        have := add_sub_cancel_p 0 (discreteRampSum (n * p) S n); rw [Nat.zero_add] at this; exact this
      rw [hz]; exact Nat.le.refl
  | cons c xs ih =>
      cases hnd with
      | intro hge hnd_xs =>
          dsimp [List.length, listSumN, discreteYStarClampedSum] at hlen hsum ⊢
          have hlen' : (j + 1) + xs.length = n := by rw [Nat.add_assoc, Nat.add_comm 1 xs.length, ← Nat.add_assoc]; exact hlen
          have hsum' : (pref + c) + listSumN xs = S := by rw [Nat.add_assoc]; exact hsum
          have hinv' : n * (pref + c) <= (j + 1) * S := by
            have h1 : xs.length * c <= listSumN xs := allGeN_mul_len c xs hge
            apply le_of_mul_le_mul_left_p (k := xs.length + 1) (succ_le_succ_p (zero_le_p _))
            have hB := add_le_add_p (mul_le_mul_left_p xs.length hinv) (mul_le_mul_left_p n h1)
            let e : Nat -> Nat | 0 => xs.length | 1 => n | 2 => pref | 3 => c | 4 => listSumN xs | 5 => j | _ => S
            have hL : (xs.length + 1) * (n * (pref + c)) =
                      xs.length * (n * pref) + n * (xs.length * c) + n * (pref + c) :=
              pexpr_eq_of_norm e ((pv 0 + 1) * (pv 1 * (pv 2 + pv 3))) (pv 0 * (pv 1 * pv 2) + pv 1 * (pv 0 * pv 3) + pv 1 * (pv 2 + pv 3)) rfl
            have hR : (xs.length * (j * S) + n * listSumN xs) + n * (pref + c) =
                      (xs.length + 1) * ((j + 1) * S) := by
              have hS1 : n * listSumN xs + n * (pref + c) = n * S := by rw [← Nat.left_distrib, Nat.add_comm, hsum']
              rw [Nat.add_assoc, hS1, ← hlen']
              exact pexpr_eq_of_norm e (pv 0 * (pv 5 * pv 6) + ((pv 5 + 1) + pv 0) * pv 6) ((pv 0 + 1) * ((pv 5 + 1) * pv 6)) rfl
            rw [hL, ← hR]; exact add_le_add_right_p hB (n * (pref + c))
          have hih := ih (j + 1) (pref + c) hnd_xs hlen' hsum' hinv'
          have hterm : n * x + (n * p - S * j) <= n * (if Nat.ble x (x + p - (0 + pref)) then x + p - (0 + pref) else x) := by
            rw [Nat.zero_add]
            cases Nat.le_total (S * j) (n * p) with
            | inl hSJ =>
                have hpref_p : pref <= p := by
                  cases n with
                  | zero => cases hlen
                  | succ n' =>
                      exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p n')) (Nat.le_trans hinv (by rw [Nat.mul_comm j S]; exact hSJ))
                have hsub_le : n * p - S * j <= n * (p - pref) := by
                  apply le_of_add_le_add_right_p (c := S * j)
                  rw [sub_add_cancel_p hSJ]
                  have h1 : n * (p - pref) + n * pref = n * p := by rw [← Nat.left_distrib, sub_add_cancel_p hpref_p]
                  rw [← h1]; exact add_le_add_left_p _ (by rw [Nat.mul_comm S j]; exact hinv)
                have hxp : x + (p - pref) = x + p - pref := by
                  cases exists_add_of_le_p hpref_p with
                  | intro d hd =>
                      rw [← hd, Nat.add_comm pref d, add_sub_cancel_p, ← Nat.add_assoc, add_sub_cancel_p]
                have hge_x : x <= x + p - pref := by rw [← hxp]; exact le_add_right_p x (p - pref)
                have hval : x + (p - pref) <= (if Nat.ble x (x + p - pref) then x + p - pref else x) := by
                  cases hble : Nat.ble x (x + p - pref) with
                  | true => rw [hxp]; exact Nat.le.refl
                  | false =>
                      exfalso
                      have hbad : x + 1 <= x + 0 := Nat.le_trans (succ_le_succ_p hge_x) (by rw [Nat.add_zero]; exact nat_lt_of_ble_false hble)
                      exact Nat.not_succ_le_zero 0 (le_of_add_le_add_left_p hbad)
                refine Nat.le_trans (add_le_add_left_p (n * x) hsub_le) ?_
                rw [← Nat.left_distrib]; exact mul_le_mul_left_p n hval
            | inr hnpS =>
                rw [sub_eq_zero_of_le_dr hnpS, Nat.add_zero]
                cases hble : Nat.ble x (x + p - pref) with
                | true => exact mul_le_mul_left_p n (nat_le_of_ble_true hble)
                | false => exact Nat.le.refl
          have hcomb := add_le_add_p hterm hih
          have hrm_le : discreteRampSum (n * p) S (j + 1) <= discreteRampSum (n * p) S n :=
            rampSum_mono (n * p) S (by rw [← hlen']; exact le_add_right_p (j + 1) xs.length)
          have hdiff : (n * p - S * j) + (discreteRampSum (n * p) S n - discreteRampSum (n * p) S (j + 1)) =
                       discreteRampSum (n * p) S n - discreteRampSum (n * p) S j := by
            apply add_right_cancel_p (c := discreteRampSum (n * p) S j)
            have h1 : discreteRampSum (n * p) S j <= discreteRampSum (n * p) S n :=
              rampSum_mono (n * p) S (by rw [← hlen]; exact le_add_right_p j (xs.length + 1))
            rw [sub_add_cancel_p h1]
            let a0 := n * p - S * j
            let a1 := discreteRampSum (n * p) S n - discreteRampSum (n * p) S (j + 1)
            let a2 := discreteRampSum (n * p) S j
            let e : Nat -> Nat | 0 => a0 | 1 => a1 | _ => a2
            have hA : (a0 + a1) + a2 = a1 + (a2 + a0) := pexpr_eq_of_norm e ((pv 0 + pv 1) + pv 2) (pv 1 + (pv 2 + pv 0)) rfl
            change (a0 + a1) + a2 = discreteRampSum (n * p) S n
            rw [hA]; exact sub_add_cancel_p hrm_le
          let v5 := if Nat.ble x (x + p - (0 + pref)) then x + p - (0 + pref) else x
          let v6 := discreteYStarClampedSum x (x + p) 0 (pref + c) xs
          let e : Nat -> Nat | 0 => n | 1 => x | 2 => xs.length | 3 => n * p - S * j | 4 => discreteRampSum (n * p) S n - discreteRampSum (n * p) S (j + 1) | 5 => v5 | _ => v6
          have hL : n * ((xs.length + 1) * x) + (discreteRampSum (n * p) S n - discreteRampSum (n * p) S j) =
                    (n * x + (n * p - S * j)) + (n * (xs.length * x) + (discreteRampSum (n * p) S n - discreteRampSum (n * p) S (j + 1))) := by
            rw [← hdiff]
            exact pexpr_eq_of_norm e (pv 0 * ((pv 2 + 1) * pv 1) + (pv 3 + pv 4)) ((pv 0 * pv 1 + pv 3) + (pv 0 * (pv 2 * pv 1) + pv 4)) rfl
          have hR : n * v5 + n * v6 = n * (v5 + v6) := (Nat.left_distrib n v5 v6).symm
          change n * ((xs.length + 1) * x) + (discreteRampSum (n * p) S n - discreteRampSum (n * p) S j) <= n * (v5 + v6)
          rw [hL, ← hR]; exact hcomb

end Internal

/-- Theorem 8 (Exact Discrete Clamped Shared-Basis Sum for Arbitrary Signed `b = b_pos - b_neg`):
    Proves `hF * b_pos <= sharedBasisClampedSum b_pos b_neg hF + hF * (hF + b_neg)` unconditionally
    (even when `b_pos < b_neg`, i.e., `b < 0`, with exact `+hF` discrete bonus). -/
theorem discrete_shared_basis_clamped_sum_bound (b_pos b_neg hF : Nat) :
    hF * b_pos <= sharedBasisClampedSum b_pos b_neg hF + hF * (hF + b_neg) := by
  induction hF with
  | zero => dsimp [sharedBasisClampedSum]; rw [Nat.zero_mul]; exact zero_le_p _
  | succ n ih =>
      dsimp [sharedBasisClampedSum]
      have hterm : b_pos <= (b_pos - (b_neg + 2 * n)) + (b_neg + 2 * n) := Internal.sub_add_ge_p b_pos (b_neg + 2 * n)
      have hcomb := add_le_add_p ih hterm
      rw [Nat.succ_mul]
      refine Nat.le_trans hcomb ?_
      let e : Nat -> Nat | 0 => sharedBasisClampedSum b_pos b_neg n | 1 => b_pos - (b_neg + 2 * n) | 2 => n | _ => b_neg
      exact pexpr_le_of_norm e
        ((pv 0 + pv 2 * (pv 2 + pv 3)) + (pv 1 + (pv 3 + 2 * pv 2)))
        ((pv 0 + pv 1) + (pv 2 + 1) * ((pv 2 + 1) + pv 3)) rfl

end TrevIuEffectiveQuarterTower
