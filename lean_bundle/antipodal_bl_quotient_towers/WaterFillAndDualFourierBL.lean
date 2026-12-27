/-
Paper XVI Leaf 5: Greedy Water-Filling Adaptive Antipodal Cap and Dual-Fourier Brascamp-Lieb
Zero-Discretization Continuous Envelope Certification.
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVI.WaterFillAndDualFourierBL

private def nMin (a b : Nat) : Nat :=
  match Nat.decLe a b with
  | isTrue _ => a
  | isFalse _ => b

private theorem mul_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_pure (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

private theorem mul_left_comm_pure (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc_pure a b c, Nat.mul_comm a b, mul_assoc_pure b a c]

private theorem mul_two_eq_add (x : Nat) : 2 * x = x + x := by
  rw [Nat.succ_mul 1, Nat.one_mul]

private theorem nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

private theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]; exact nat_add_le_add_left h c

private theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  nat_le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

private theorem nat_le_add_right (a b : Nat) : a ≤ a + b := by
  have h := nat_add_le_add_left (Nat.zero_le b) a; rw [Nat.add_zero] at h; exact h

private theorem nat_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => rw [Nat.mul_succ]; exact nat_le_trans ih (nat_le_add_right _ _)

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact nat_mul_le_mul_left c h

private theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  nat_le_trans (nat_mul_le_mul_right h1 c) (nat_mul_le_mul_left b h2)

private theorem nat_pred_le_pred {a b : Nat} (h : a ≤ b) : Nat.pred a ≤ Nat.pred b := by
  induction h with
  | refl => exact Nat.le.refl
  | step h' ih =>
    rename_i k
    induction k with
    | zero => exact ih
    | succ _ _ => exact Nat.le.step ih

private theorem nat_le_of_succ_le_succ {a b : Nat} (h : Nat.succ a ≤ Nat.succ b) : a ≤ b :=
  nat_pred_le_pred h

private theorem nat_lt_irrefl (n : Nat) (h : n < n) : False := by
  induction n with
  | zero => exact Nat.not_lt_zero 0 h
  | succ k ih => exact ih (nat_le_of_succ_le_succ h)

private theorem nat_lt_of_mul_lt_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := nat_mul_le_mul_right h c
  rw [mul_right_distrib, Nat.one_mul] at h1
  exact nat_le_trans (nat_add_le_add_left hc (a * c)) h1

private theorem nat_le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  match Nat.le_total a b with
  | Or.inl hab => exact hab
  | Or.inr hba =>
    match Nat.eq_or_lt_of_le hba with
    | Or.inl heq => rw [heq]; exact Nat.le.refl
    | Or.inr hlt =>
      exact False.elim (nat_lt_irrefl (a * c) (nat_le_trans (Nat.succ_le_succ h) (nat_lt_of_mul_lt_right hlt hc)))

private theorem nat_le_of_mul_le_mul_left {a b c : Nat} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b] at h
  exact nat_le_of_mul_le_mul_right h hc

private theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ k ih =>
    match a with
    | 0 => exact False.elim (Nat.not_lt_zero k h)
    | m + 1 => rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (ih (nat_le_of_succ_le_succ h))

private theorem nat_add_sub_cancel {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  rw [Nat.add_comm]; exact nat_sub_add_cancel h

private theorem sq_expand (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [mul_right_distrib, Nat.left_distrib, Nat.left_distrib, mul_two_eq_add (a * b),
      Nat.mul_comm b a, ← Nat.add_assoc (a * a + a * b) (a * b) (b * b),
      Nat.add_assoc (a * a) (a * b) (a * b)]

private theorem sq_le_of_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b := nat_mul_le_mul h h

private theorem le_of_sq_le {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  match Nat.le_total a b with
  | Or.inl hab => exact hab
  | Or.inr hba =>
    match Nat.eq_or_lt_of_le hba with
    | Or.inl heq => rw [heq]; exact Nat.le.refl
    | Or.inr hlt =>
      have ha_pos : 0 < a := nat_le_trans (Nat.succ_le_succ (Nat.zero_le b)) hlt
      have h1 : b * a < a * a := nat_lt_of_mul_lt_right hlt ha_pos
      have h2 : b * b ≤ b * a := nat_mul_le_mul_left b hba
      exact False.elim (nat_lt_irrefl (a * a) (nat_le_trans (Nat.succ_le_succ (nat_le_trans h h2)) h1))

private theorem am_gm_nat (A B : Nat) : 4 * (A * B) ≤ (A + B) * (A + B) := by
  have go : ∀ x y, x ≤ y → 4 * (x * y) ≤ (x + y) * (x + y) := fun x y h => by
    have hy : x + (y - x) = y := nat_add_sub_cancel h
    generalize y - x = d at hy; rw [← hy]
    have h1 : x + (x + d) = 2 * x + d := by rw [← Nat.add_assoc, ← mul_two_eq_add]
    rw [h1, sq_expand (2 * x) d]
    have h2 : (2 * x) * (2 * x) = 4 * (x * x) := by rw [mul_assoc_pure, mul_left_comm_pure x 2 x, ← mul_assoc_pure 2 2]
    have h3 : 2 * (2 * x * d) = 4 * (x * d) := by rw [mul_assoc_pure 2 x d, ← mul_assoc_pure 2 2 (x * d)]
    rw [h2, h3, ← Nat.left_distrib 4 (x * x) (x * d), ← Nat.left_distrib x x d]; exact nat_le_add_right _ _
  match Nat.le_total A B with
  | Or.inl h => exact go A B h
  | Or.inr h => rw [Nat.mul_comm A B, Nat.add_comm A B]; exact go B A h

private theorem nMin_le_left (a b : Nat) : nMin a b ≤ a := by
  unfold nMin; cases h : Nat.decLe a b with
  | isTrue _ => exact Nat.le.refl
  | isFalse hnot =>
    match Nat.le_total a b with
    | Or.inl hab => exact False.elim (hnot hab)
    | Or.inr hba => exact hba

private theorem nMin_le_right (a b : Nat) : nMin a b ≤ b := by
  unfold nMin; cases h : Nat.decLe a b with
  | isTrue hab => exact hab
  | isFalse _ => exact Nat.le.refl

private theorem nMin_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) : nMin a1 b1 ≤ nMin a2 b2 := by
  unfold nMin
  cases Nat.decLe a2 b2 with
  | isTrue _ =>
    cases Nat.decLe a1 b1 with
    | isTrue _ => exact ha
    | isFalse hnot =>
      match Nat.le_total a1 b1 with
      | Or.inl h1 => exact False.elim (hnot h1)
      | Or.inr h2 => exact nat_le_trans h2 ha
  | isFalse _ =>
    cases Nat.decLe a1 b1 with
    | isTrue h1 => exact nat_le_trans h1 hb
    | isFalse _ => exact hb

def sumCapSq (W : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => nMin x W * nMin x W + sumCapSq W xs

inductive ListPointwiseLe : List Nat → List Nat → Prop
  | nil : ListPointwiseLe [] []
  | cons {x u : Nat} {xs us : List Nat} : x ≤ u → ListPointwiseLe xs us → ListPointwiseLe (x :: xs) (u :: us)

/-- Theorem 27 (Water-Filling Cap Monotonicity on Per-Coordinate Boxes). -/
theorem waterfill_sumCapSq_mono (W : Nat) {xs us : List Nat} (h : ListPointwiseLe xs us) :
    sumCapSq W xs ≤ sumCapSq W us := by
  induction h with
  | nil => exact Nat.le.refl
  | cons hxu _ ih =>
    unfold sumCapSq
    exact nat_add_le_add (sq_le_of_le (nMin_mono hxu Nat.le.refl)) ih

/-- Theorem 28 (Water-Filling Adaptive Antipodal Coordinate Shrink Guard). -/
theorem waterfill_antipodal_coord_guard (r M W B_tot Z : Nat) (xs us : List Nat)
    (hr : 0 < r) (hbox : ListPointwiseLe xs us) (hcap : sumCapSq W us ≤ B_tot)
    (hB : 4 * (r - 1) * B_tot ≤ (2 * M - 3) * (2 * M - 3) * r)
    (hcs : r * (Z * Z) ≤ (r - 1) * sumCapSq W xs) :
    2 * Z ≤ 2 * M - 3 := by
  have hS := nat_le_trans (waterfill_sumCapSq_mono W hbox) hcap
  have h1 : 4 * (r * (Z * Z)) ≤ 4 * ((r - 1) * B_tot) :=
    nat_mul_le_mul_left 4 (nat_le_trans hcs (nat_mul_le_mul_left (r - 1) hS))
  rw [← mul_assoc_pure 4 (r - 1) B_tot] at h1
  have h2 := nat_le_trans h1 hB
  have h3 : 4 * (r * (Z * Z)) = (2 * Z) * (2 * Z) * r := by
    have h4z : (2 * Z) * (2 * Z) = 4 * (Z * Z) := by rw [mul_assoc_pure, mul_left_comm_pure Z 2 Z, ← mul_assoc_pure 2 2]
    rw [h4z, mul_assoc_pure 4 (Z * Z) r, Nat.mul_comm (Z * Z) r]
  rw [h3] at h2
  exact le_of_sq_le (nat_le_of_mul_le_mul_right h2 hr)

/-- Theorem 29 (Water-Filling Cap Dominates Uniform Equal Split for Every Box). -/
theorem waterfill_dominates_uniform_split (W0 : Nat) :
    ∀ us : List Nat, sumCapSq W0 us ≤ us.length * (W0 * W0)
  | [] => by change 0 ≤ 0 * (W0 * W0); exact Nat.zero_le _
  | u :: us => by
    unfold sumCapSq
    have hhead := sq_le_of_le (nMin_le_right u W0)
    have htail := waterfill_dominates_uniform_split W0 us
    change nMin u W0 * nMin u W0 + sumCapSq W0 us ≤ (us.length + 1) * (W0 * W0)
    rw [Nat.add_comm us.length 1, mul_right_distrib 1 us.length, Nat.one_mul]
    exact nat_add_le_add hhead htail

/-- Theorem 30 (Exact Concave Tangent-Roof Chord-Gap Pad: 4*min(s1*x, s2*(w-x)) <= (s1+s2)*w). -/
theorem concave_chord_gap_pad_exact (s1 s2 w x : Nat) (hx : x ≤ w) :
    4 * nMin (s1 * x) (s2 * (w - x)) ≤ (s1 + s2) * w := by
  have h1 := nMin_le_left (s1 * x) (s2 * (w - x))
  have h2 := nMin_le_right (s1 * x) (s2 * (w - x))
  cases s1 with
  | zero =>
    have h0 : 0 * x = 0 := Nat.zero_mul x
    have hm0 : nMin (0 * x) (s2 * (w - x)) ≤ 0 := by rw [h0] at h1 ⊢; exact h1
    exact nat_le_trans (nat_mul_le_mul_left 4 hm0) (Nat.zero_le _)
  | succ k =>
    have hpos : 0 < (k + 1) + s2 := by
      rw [Nat.add_assoc, Nat.add_comm 1 s2, ← Nat.add_assoc]; exact Nat.zero_lt_succ (k + s2)
    have hmul : ((k + 1) + s2) * nMin ((k + 1) * x) (s2 * (w - x)) ≤ (k + 1) * s2 * w := by
      rw [mul_right_distrib]
      have hsum : (k + 1) * (s2 * (w - x)) + s2 * ((k + 1) * x) = (k + 1) * s2 * w := by
        rw [← mul_assoc_pure (k + 1) s2 (w - x), ← mul_assoc_pure s2 (k + 1) x, Nat.mul_comm s2 (k + 1),
            ← Nat.left_distrib ((k + 1) * s2) (w - x) x, nat_sub_add_cancel hx]
      rw [← hsum]
      exact nat_add_le_add (nat_mul_le_mul_left (k + 1) h2) (nat_mul_le_mul_left s2 h1)
    have h4 : ((k + 1) + s2) * (4 * nMin ((k + 1) * x) (s2 * (w - x))) ≤ ((k + 1) + s2) * (((k + 1) + s2) * w) := by
      rw [mul_left_comm_pure ((k + 1) + s2) 4, ← mul_assoc_pure ((k + 1) + s2) ((k + 1) + s2) w]
      have hmid := nat_mul_le_mul_left 4 hmul
      have hgm : 4 * ((k + 1) * s2 * w) ≤ ((k + 1) + s2) * ((k + 1) + s2) * w := by
        rw [← mul_assoc_pure 4 ((k + 1) * s2) w]; exact nat_mul_le_mul_right (am_gm_nat (k + 1) s2) w
      exact nat_le_trans hmid hgm
    exact nat_le_of_mul_le_mul_left h4 hpos

/-- Theorem 31 (Upper Concave Hull Affine Envelope Continuous Interval Lift). -/
theorem affine_envelope_interval_lift (w t y0 y1 pad L0 L1 : Nat)
    (ht : t ≤ w) (h0 : y0 + pad ≤ L0) (h1 : y1 + pad ≤ L1) :
    (w - t) * y0 + t * y1 + w * pad ≤ (w - t) * L0 + t * L1 := by
  have hwp : w * pad = (w - t) * pad + t * pad := by rw [← mul_right_distrib, nat_sub_add_cancel ht]
  rw [hwp]
  have hre : (w - t) * y0 + t * y1 + ((w - t) * pad + t * pad) = (w - t) * (y0 + pad) + t * (y1 + pad) := by
    rw [Nat.left_distrib (w - t), Nat.left_distrib t, Nat.add_assoc ((w - t) * y0) (t * y1),
        Nat.add_comm (t * y1) ((w - t) * pad + t * pad), Nat.add_assoc ((w - t) * pad) (t * pad) (t * y1),
        Nat.add_comm (t * pad) (t * y1), ← Nat.add_assoc ((w - t) * y0) ((w - t) * pad)]
  rw [hre]
  exact nat_add_le_add (nat_mul_le_mul_left (w - t) h0) (nat_mul_le_mul_left t h1)

/-- Theorem 32 (Dual-Fourier BL Alpha-Monotonicity Ceil-Lookup Soundness). -/
theorem dfbl_alpha_ceil_monotone (a_req a_grid dsq : Nat) (ha : a_req ≤ a_grid) :
    dsq * (a_req * a_req) ≤ dsq * (a_grid * a_grid) :=
  nat_mul_le_mul_left dsq (sq_le_of_le ha)

end PaperXVI.WaterFillAndDualFourierBL
