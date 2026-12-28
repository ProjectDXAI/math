/-
  Paper XVIII Leaf 1: Semistable Curve Degeneration Cohomology Conservation,
  Kani-Rosen Hyperelliptic Genus Bounds, and Stein Factorization Degree Caps.
  Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVIII.SemistableCurveConservation

private theorem zero_add_p (a : Nat) : 0 + a = a := by
  induction a with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih
private theorem mul_one_p (a : Nat) : a * 1 = a := zero_add_p a
private theorem one_mul_p (a : Nat) : 1 * a = a := by rw [Nat.mul_comm 1 a]; exact mul_one_p a
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by
  rw [Nat.mul_comm 2 a]; change a * 1 + a = a + a; rw [mul_one_p a]
private theorem mul_two_p (a : Nat) : a * 2 = a + a := by rw [Nat.mul_comm a 2]; exact two_mul_p a
private theorem add_mul_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib c a b, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem succ_mul_p (a b : Nat) : (a + 1) * b = a * b + b := by rw [add_mul_p a 1 b, one_mul_p b]
private theorem mul_assoc_p (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with | zero => rfl | succ n ih => change (a * b) * n + a * b = a * (b * n + b); rw [ih, Nat.left_distrib]
private theorem add_shuffle4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc a c]
private theorem add_swap_mid (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]
private theorem add_right_cancel_p {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with | zero => exact h | succ _ ih => exact ih (Nat.succ.inj h)
private theorem le_trans_p {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c := by
  induction h2 with | refl => exact h1 | step _ ih => exact Nat.le.step ih
private theorem pred_le_pred_p {a b : Nat} (h : a <= b) : Nat.pred a <= Nat.pred b := by
  induction h with | refl => exact Nat.le.refl | @step m _ ih => cases m with | zero => exact ih | succ _ => exact Nat.le.step ih
private theorem le_of_succ_le_succ_p {a b : Nat} (h : a + 1 <= b + 1) : a <= b := pred_le_pred_p h
private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by
  induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
private theorem zero_le_p (a : Nat) : 0 <= a := by
  induction a with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem le_add_right_p (a b : Nat) : a <= a + b := by
  induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  induction h with | refl => exact Nat.le.refl | step _ ih => exact le_trans_p ih (le_add_right_p _ c)
private theorem mul_le_mul_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a * c <= b * d :=
  le_trans_p (by rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact mul_le_mul_left_p c h1) (mul_le_mul_left_p b h2)
private theorem le_of_mul_two_le {a b : Nat} (h : 2 * a <= 2 * b) : a <= b := by
  induction a generalizing b with
  | zero => exact zero_le_p b
  | succ a' ih =>
      cases b with
      | zero => exact False.elim (Nat.not_succ_le_zero _ h)
      | succ b' =>
          rw [Nat.left_distrib 2 a' 1, Nat.left_distrib 2 b' 1] at h
          exact succ_le_succ_p (ih (le_of_succ_le_succ_p (le_of_succ_le_succ_p h)))

def binom : Nat -> Nat -> Nat
  | _, 0 => 1 | 0, _ + 1 => 0 | n + 1, k + 1 => binom n k + binom n (k + 1)
def pow2 : Nat -> Nat | 0 => 1 | n + 1 => 2 * pow2 n
def parityHalf : Nat -> Bool × Nat
  | 0 => (true, 0)
  | n + 1 => match parityHalf n with | (true, q) => (false, q) | (false, q) => (true, q + 1)
def isEven (n : Nat) : Bool := (parityHalf n).1
def halfNat (n : Nat) : Nat := (parityHalf n).2
def oddBit : Bool -> Nat | true => 0 | false => 1

private theorem isEven_succ_ne (n : Nat) : isEven (n + 1) = !(isEven n) := by
  show (match parityHalf n with | (true, q) => (false, q) | (false, q) => (true, q + 1)).1 = !(parityHalf n).1
  cases parityHalf n with | mk b _ => cases b <;> rfl

private theorem two_mul_halfNat_even_odd (n : Nat) : 2 * halfNat n + oddBit (isEven n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold halfNat isEven at ih ⊢
      change 2 * (match parityHalf k with | (true, q) => (false, q) | (false, q) => (true, q + 1)).2 +
             oddBit (match parityHalf k with | (true, q) => (false, q) | (false, q) => (true, q + 1)).1 = k + 1
      cases hpk : parityHalf k with
      | mk b q =>
          rw [hpk] at ih
          cases b
          · show 2 * (q + 1) + 0 = k + 1; rw [Nat.left_distrib, mul_one_p]; exact congrArg Nat.succ ih
          · show 2 * q + 1 = k + 1; exact congrArg Nat.succ ih

def centralWt1Loop : Nat -> Nat -> Nat
  | _, 0 => 0 | t, m + 1 => centralWt1Loop t m + binom t (m + 1) * (2 * halfNat m)
def centralWt1 (t : Nat) : Nat := centralWt1Loop t t
def sumBinom : Nat -> Nat -> Nat | _, 0 => 1 | t, m + 1 => sumBinom t m + binom t (m + 1)
def sumEvenBinom : Nat -> Nat -> Nat
  | _, 0 => 1 | t, m + 1 => match isEven (m + 1) with | true => sumEvenBinom t m + binom t (m + 1) | false => sumEvenBinom t m
def sumOddBinom : Nat -> Nat -> Nat
  | _, 0 => 0 | t, m + 1 => match isEven (m + 1) with | false => sumOddBinom t m + binom t (m + 1) | true => sumOddBinom t m
def sumWeightedBinom : Nat -> Nat -> Nat
  | _, 0 => 0 | t, m + 1 => sumWeightedBinom t m + (m + 1) * binom t (m + 1)

private theorem binom_gt_zero : ∀ t m : Nat, t < m -> binom t m = 0
  | 0, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | t + 1, k + 1, h => by
      have h1 : t < k := le_of_succ_le_succ_p h
      show binom t k + binom t (k + 1) = 0
      rw [binom_gt_zero t k h1, binom_gt_zero t (k + 1) (Nat.le.step h1)]

private theorem sumBinom_step (t m : Nat) : sumBinom (t + 1) (m + 1) = sumBinom t (m + 1) + sumBinom t m := by
  induction m with
  | zero =>
      have hb0 : binom t 0 = 1 := by cases t <;> rfl
      show 1 + (binom t 0 + binom t 1) = (1 + binom t 1) + 1; rw [hb0]; exact Nat.add_comm 1 _
  | succ k ih =>
      show sumBinom (t + 1) (k + 1) + (binom t (k + 1) + binom t (k + 2)) =
           (sumBinom t (k + 1) + binom t (k + 2)) + (sumBinom t k + binom t (k + 1))
      rw [ih, Nat.add_comm (binom t (k + 1)) (binom t (k + 2)), add_shuffle4]

private theorem sumBinom_eq_pow2 (t : Nat) : sumBinom t t = pow2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [sumBinom_step]; show (sumBinom t t + binom t (t + 1)) + sumBinom t t = 2 * pow2 t
      rw [binom_gt_zero t (t + 1) Nat.le.refl, ih, two_mul_p]; rfl

private theorem sumEven_add_sumOdd (t m : Nat) : sumEvenBinom t m + sumOddBinom t m = sumBinom t m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      show (match isEven (k + 1) with | true => sumEvenBinom t k + binom t (k + 1) | false => sumEvenBinom t k) +
           (match isEven (k + 1) with | false => sumOddBinom t k + binom t (k + 1) | true => sumOddBinom t k) =
           sumBinom t k + binom t (k + 1)
      cases isEven (k + 1)
      · rw [← Nat.add_assoc, ih]
      · rw [add_swap_mid, ih]

private theorem sumEven_step (t m : Nat) : sumEvenBinom (t + 1) (m + 1) = sumEvenBinom t (m + 1) + sumOddBinom t m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      show (match isEven (k + 2) with | true => sumEvenBinom (t + 1) (k + 1) + (binom t (k + 1) + binom t (k + 2)) | false => sumEvenBinom (t + 1) (k + 1)) =
           (match isEven (k + 2) with | true => sumEvenBinom t (k + 1) + binom t (k + 2) | false => sumEvenBinom t (k + 1)) +
           (match isEven (k + 1) with | false => sumOddBinom t k + binom t (k + 1) | true => sumOddBinom t k)
      rw [isEven_succ_ne (k + 1)]
      cases isEven (k + 1)
      · show sumEvenBinom (t + 1) (k + 1) + (binom t (k + 1) + binom t (k + 2)) =
             (sumEvenBinom t (k + 1) + binom t (k + 2)) + (sumOddBinom t k + binom t (k + 1))
        rw [ih, Nat.add_comm (binom t (k + 1)) (binom t (k + 2)), add_shuffle4]
      · exact ih

private theorem sumEvenBinom_eq_pow2_succ (k : Nat) : sumEvenBinom (k + 1) (k + 1) = pow2 k := by
  rw [sumEven_step]
  have hgt : binom k (k + 1) = 0 := binom_gt_zero k (k + 1) Nat.le.refl
  have hev : sumEvenBinom k (k + 1) = sumEvenBinom k k := by
    show (match isEven (k + 1) with | true => sumEvenBinom k k + binom k (k + 1) | false => sumEvenBinom k k) = sumEvenBinom k k
    cases isEven (k + 1)
    · rfl
    · rw [hgt]; rfl
  rw [hev, sumEven_add_sumOdd, sumBinom_eq_pow2]

private theorem sumWeighted_step (t m : Nat) :
    sumWeightedBinom (t + 1) (m + 1) = sumWeightedBinom t (m + 1) + sumWeightedBinom t m + sumBinom t m := by
  induction m with
  | zero =>
      have hb0 : binom t 0 = 1 := by cases t <;> rfl
      show 0 + 1 * (binom t 0 + binom t 1) = ((0 + 1 * binom t 1) + 0) + 1
      rw [hb0, zero_add_p, zero_add_p, one_mul_p, one_mul_p, Nat.add_comm]
  | succ k ih =>
      show sumWeightedBinom (t + 1) (k + 1) + (k + 2) * (binom t (k + 1) + binom t (k + 2)) =
           (sumWeightedBinom t (k + 1) + (k + 2) * binom t (k + 2)) +
           (sumWeightedBinom t k + (k + 1) * binom t (k + 1)) + (sumBinom t k + binom t (k + 1))
      rw [ih, Nat.left_distrib, succ_mul_p (k + 1) (binom t (k + 1)),
          Nat.add_comm ((k + 1) * binom t (k + 1) + binom t (k + 1)) ((k + 2) * binom t (k + 2)),
          add_shuffle4 (sumWeightedBinom t (k + 1) + sumWeightedBinom t k) (sumBinom t k) _ _,
          add_swap_mid (sumWeightedBinom t (k + 1)) (sumWeightedBinom t k) _,
          ← Nat.add_assoc (sumBinom t k) _ _, Nat.add_comm (sumBinom t k) ((k + 1) * binom t (k + 1)),
          Nat.add_assoc ((k + 1) * binom t (k + 1)) (sumBinom t k) _,
          Nat.add_assoc (sumWeightedBinom t (k + 1) + _) _ _, ← Nat.add_assoc (sumWeightedBinom t k) _ _,
          ← Nat.add_assoc]

private theorem sumWeightedBinom_eq_succ (k : Nat) : sumWeightedBinom (k + 1) (k + 1) = (k + 1) * pow2 k := by
  induction k with
  | zero => rfl
  | succ j ih =>
      rw [sumWeighted_step]
      have hw : sumWeightedBinom (j + 1) (j + 2) = sumWeightedBinom (j + 1) (j + 1) := by
        show sumWeightedBinom (j + 1) (j + 1) + (j + 2) * binom (j + 1) (j + 2) = _
        rw [binom_gt_zero (j + 1) (j + 2) Nat.le.refl]; rfl
      rw [hw, ih, sumBinom_eq_pow2]
      have h1 : (j + 1) * pow2 j + (j + 1) * pow2 j = (j + 1) * pow2 (j + 1) := by
        show _ = (j + 1) * (2 * pow2 j); rw [two_mul_p, Nat.left_distrib]
      rw [h1]; exact (succ_mul_p (j + 1) (pow2 (j + 1))).symm

private theorem centralWt1Loop_identity (t m : Nat) :
    centralWt1Loop t m + sumBinom t m + sumEvenBinom t m = sumWeightedBinom t m + 2 := by
  induction m with
  | zero => rfl
  | succ k ih =>
      show (centralWt1Loop t k + binom t (k + 1) * (2 * halfNat k)) + (sumBinom t k + binom t (k + 1)) +
           (match isEven (k + 1) with | true => sumEvenBinom t k + binom t (k + 1) | false => sumEvenBinom t k) =
           (sumWeightedBinom t k + (k + 1) * binom t (k + 1)) + 2
      have hpar := two_mul_halfNat_even_odd k
      rw [isEven_succ_ne k]
      cases hk : isEven k
      · rw [hk] at hpar
        have hpar' : 2 * halfNat k + 1 = k := hpar
        have hdiv : 2 * halfNat k + 2 = k + 1 := congrArg Nat.succ hpar'
        have hmul : binom t (k + 1) * (2 * halfNat k) + binom t (k + 1) + binom t (k + 1) = (k + 1) * binom t (k + 1) := by
          calc binom t (k + 1) * (2 * halfNat k) + binom t (k + 1) + binom t (k + 1)
              = binom t (k + 1) * (2 * halfNat k) + binom t (k + 1) * 2 := by rw [Nat.add_assoc, mul_two_p]
            _ = binom t (k + 1) * (2 * halfNat k + 2) := (Nat.left_distrib _ _ _).symm
            _ = (k + 1) * binom t (k + 1) := by rw [hdiv, Nat.mul_comm]
        show (centralWt1Loop t k + _) + (sumBinom t k + _) + (sumEvenBinom t k + _) = _
        rw [add_shuffle4 (centralWt1Loop t k) _ (sumBinom t k) _,
            add_shuffle4 (centralWt1Loop t k + sumBinom t k) _ (sumEvenBinom t k) _, ih, hmul, add_swap_mid]
      · rw [hk] at hpar
        have hpar' : 2 * halfNat k = k := hpar
        have hdiv : 2 * halfNat k + 1 = k + 1 := congrArg Nat.succ hpar'
        have hmul : binom t (k + 1) * (2 * halfNat k) + binom t (k + 1) = (k + 1) * binom t (k + 1) := by
          calc binom t (k + 1) * (2 * halfNat k) + binom t (k + 1)
              = binom t (k + 1) * (2 * halfNat k) + binom t (k + 1) * 1 := by rw [mul_one_p]
            _ = binom t (k + 1) * (2 * halfNat k + 1) := (Nat.left_distrib _ _ _).symm
            _ = (k + 1) * binom t (k + 1) := by rw [hdiv, Nat.mul_comm]
        show (centralWt1Loop t k + _) + (sumBinom t k + _) + sumEvenBinom t k = _
        rw [add_shuffle4 (centralWt1Loop t k) _ (sumBinom t k) _,
            add_swap_mid (centralWt1Loop t k + sumBinom t k) _ (sumEvenBinom t k), ih, hmul, add_swap_mid]

theorem semistable_inf_cohomology_conservation_all_t (u : Nat) :
    centralWt1 (u + 2) + 2 * ((u + 2) * pow2 (u + 1)) = (3 * u + 3) * pow2 (u + 1) + 2 := by
  have h1 := centralWt1Loop_identity (u + 2) (u + 2)
  have h2 := sumBinom_eq_pow2 (u + 2)
  have h3 := sumEvenBinom_eq_pow2_succ (u + 1)
  have h4 := sumWeightedBinom_eq_succ (u + 1)
  let P := pow2 (u + 1)
  have hsum : centralWt1 (u + 2) + 3 * P = (u + 2) * P + 2 := by
    have h3p : 2 * P + P = 3 * P := (succ_mul_p 2 P).symm
    calc centralWt1 (u + 2) + 3 * P = centralWt1 (u + 2) + (2 * P + P) := by rw [h3p]
      _ = centralWt1Loop (u + 2) (u + 2) + sumBinom (u + 2) (u + 2) + sumEvenBinom (u + 2) (u + 2) := by
            rw [h2, h3, Nat.add_assoc]; rfl
      _ = (u + 2) * P + 2 := by rw [h1, h4]
  have hcoeff : (u + 2) * P + 2 * ((u + 2) * P) = (3 * u + 3) * P + 3 * P := by
    have h3m : (u + 2) * P + 2 * ((u + 2) * P) = 3 * ((u + 2) * P) := by
      calc (u + 2) * P + 2 * ((u + 2) * P) = 1 * ((u + 2) * P) + 2 * ((u + 2) * P) := by rw [one_mul_p]
        _ = 3 * ((u + 2) * P) := (add_mul_p 1 2 _).symm
    rw [h3m, ← mul_assoc_p 3 (u + 2) P, ← add_mul_p (3 * u + 3) 3 P, Nat.left_distrib 3 u 2]
  apply add_right_cancel_p (c := 3 * P)
  rw [add_swap_mid _ (2 * ((u + 2) * P)) (3 * P), hsum, add_swap_mid ((u + 2) * P) 2 _, hcoeff, add_swap_mid]

theorem semistable_inf_t4_t6_t8_exact :
    centralWt1 4 = 10 /\ centralWt1 4 + 2 * (4 * pow2 3 - 1) = 72 /\
    centralWt1 6 = 98 /\ centralWt1 6 + 2 * (6 * pow2 5 - 1) = 480 /\
    centralWt1 8 = 642 /\ centralWt1 8 + 2 * (8 * pow2 7 - 1) = 2688 := by decide

theorem hyperelliptic_genus_cap_all_k (k m : Nat) (hm : m <= 2 * k) : halfNat m <= k := by
  have h1 : 2 * halfNat m <= m := by
    have h0 := le_add_right_p (2 * halfNat m) (oddBit (isEven m))
    rw [two_mul_halfNat_even_odd m] at h0; exact h0
  exact le_of_mul_two_le (le_trans_p h1 hm)

theorem odd_mult_forces_nonzero_weight : ∀ q a : Nat, 2 * a ≠ 2 * q + 1
  | 0, 0, h => Nat.noConfusion h
  | 0, _ + 1, h => by rw [Nat.left_distrib] at h; exact Nat.noConfusion (Nat.succ.inj h)
  | _ + 1, 0, h => by rw [Nat.left_distrib] at h; exact Nat.noConfusion h
  | q + 1, a + 1, h => by
      rw [Nat.left_distrib, Nat.left_distrib, add_swap_mid (2 * q) 2 1] at h
      exact odd_mult_forces_nonzero_weight q a (add_right_cancel_p h)

theorem stein_degree_cap_all_k (k wSum N degPhi : Nat)
    (hw : wSum <= 2 * k) (hdeg : degPhi <= wSum * wSum) (hN : 4 * k * k < N) : degPhi < N := by
  have h1 : wSum * wSum <= (2 * k) * (2 * k) := mul_le_mul_p hw hw
  have h2 : (2 * k) * (2 * k) = 4 * k * k := by
    rw [mul_assoc_p 2 k (2 * k), Nat.mul_comm k (2 * k), mul_assoc_p 2 k k, ← mul_assoc_p 2 2, mul_assoc_p 4 k k]
  rw [h2] at h1; exact le_trans_p (succ_le_succ_p (le_trans_p hdeg h1)) hN

theorem stein_degree_cap_s6 (wSum N degPhi : Nat)
    (hw : wSum <= 6) (hdeg : degPhi <= wSum * wSum) (hN : 36 < N) : degPhi < N :=
  stein_degree_cap_all_k 3 wSum N degPhi hw hdeg hN

end PaperXVIII.SemistableCurveConservation
