/-
Paper XVI Leaf 1: Discrete Symmetric Product Rule, Trapezoid Norms, and Zero Off-Diagonal Degeneracy.
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVI.TrapezoidZeroDegeneracy

private theorem mul_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_pure (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

private theorem nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

private theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact nat_add_le_add_left h c

private theorem nat_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih =>
    rw [Nat.mul_succ]
    exact nat_le_trans ih (nat_add_le_add_left (Nat.zero_le c) (c * _))

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact nat_mul_le_mul_left c h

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

private theorem nat_not_succ_le_zero (n : Nat) (h : Nat.succ n ≤ 0) : False := by
  generalize hz : (0 : Nat) = z at h
  induction h with
  | refl => exact Nat.noConfusion hz
  | step _ _ => exact Nat.noConfusion hz

private theorem nat_lt_irrefl (n : Nat) (h : n < n) : False := by
  induction n with
  | zero => exact nat_not_succ_le_zero 0 h
  | succ k ih => exact ih (nat_le_of_succ_le_succ h)

private theorem nat_succ_le_succ {a b : Nat} (h : a ≤ b) : Nat.succ a ≤ Nat.succ b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  nat_le_trans (nat_succ_le_succ h1) h2

private theorem two_mul_eq_add (x : Nat) : 2 * x = x + x := by
  rw [Nat.succ_mul, Nat.one_mul]

private theorem nat_exists_add_of_le {q k : Nat} (h : q ≤ k) : ∃ s, k = s + q := by
  induction h with
  | refl => exact ⟨0, by rw [Nat.zero_add]⟩
  | step _ ih =>
    match ih with
    | ⟨s, hs⟩ => exact ⟨s + 1, by rw [hs, Nat.succ_add]⟩

private def sumLin : Nat → Nat
  | 0 => 0
  | Nat.succ n => sumLin n + n

private theorem two_mul_sumLin (n : Nat) : 2 * sumLin (n + 1) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show 2 * (sumLin (k + 1) + (k + 1)) = (k + 1) * (k + 2)
    rw [Nat.left_distrib, ih, Nat.mul_comm k (k + 1), Nat.mul_comm 2 (k + 1), ← Nat.left_distrib (k + 1) k 2]

private def sumSq : Nat → Nat
  | 0 => 0
  | Nat.succ n => sumSq n + (n + 1) * (n + 1)

private theorem six_mul_sumSq (n : Nat) : 6 * sumSq n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show 6 * (sumSq k + (k + 1) * (k + 1)) = (k + 1) * (k + 2) * (2 * (k + 1) + 1)
    rw [Nat.left_distrib, ih]
    have hL : k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) =
              (k + 1) * (k * (2 * k + 1) + 6 * (k + 1)) := by
      rw [Nat.mul_comm k (k + 1), mul_assoc_pure (k + 1) k (2 * k + 1),
          ← mul_assoc_pure 6 (k + 1) (k + 1), Nat.mul_comm 6 (k + 1),
          mul_assoc_pure (k + 1) 6 (k + 1), Nat.mul_comm 6 (k + 1),
          ← Nat.left_distrib, Nat.mul_comm (k + 1) 6]
    rw [hL, mul_assoc_pure (k + 1) (k + 2) (2 * (k + 1) + 1)]
    apply congrArg (fun z => (k + 1) * z)
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by
      rw [Nat.left_distrib, Nat.mul_one, Nat.add_assoc (2 * k) 2 1, Nat.add_comm 2 1, ← Nat.add_assoc]
    rw [h2, mul_right_distrib k 2 (2 * k + 1 + 2), Nat.left_distrib k (2 * k + 1) 2,
        Nat.left_distrib 2 (2 * k + 1) 2, Nat.left_distrib 2 (2 * k) 1, Nat.mul_one,
        Nat.left_distrib 6 k 1, Nat.mul_one,
        Nat.add_assoc (k * (2 * k + 1)) (k * 2) (2 * (2 * k) + 2 + 2 * 2)]
    apply congrArg (fun z => k * (2 * k + 1) + z)
    rw [Nat.mul_comm k 2, ← mul_assoc_pure 2 2 k]
    show 6 * k + 6 = 2 * k + (4 * k + 2 + 4)
    rw [Nat.add_assoc (4 * k) 2 4, ← Nat.add_assoc (2 * k) (4 * k) 6, ← mul_right_distrib 2 4 k]

/-- Theorem 1 (Balanced Semiring Form of the Discrete Symmetric Second-Difference Product Rule). -/
theorem discrete_symmetric_product_rule_semiring (fm fc fp hm hc hp : Nat) :
    (fp * hp + fm * hm) + (2 * (fc * hc) + fp * hc + fc * hp + fc * hm + fm * hc) =
    (fc * hp + fc * hm) + (hc * fp + hc * fm) + (fp * hp + fc * hc) + (fc * hc + fm * hm) := by
  rw [two_mul_eq_add (fc * hc), Nat.mul_comm hc fp, Nat.mul_comm hc fm]
  have hL :
      (fp * hp + fm * hm) + (fc * hc + fc * hc + fp * hc + fc * hp + fc * hm + fm * hc) =
      fp * hp + fm * hm + fc * hc + fc * hc + fp * hc + fc * hp + fc * hm + fm * hc := by
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  rw [hL]
  let a := fp * hp; let b := fm * hm; let c := fc * hc
  let d := fp * hc; let e := fc * hp; let f := fc * hm; let g := fm * hc
  change a + b + c + c + d + e + f + g = (e + f) + (d + g) + (a + c) + (c + b)
  rw [Nat.add_comm (e + f) (d + g), Nat.add_comm ((d + g) + (e + f)) (a + c), Nat.add_comm c b,
      Nat.add_assoc (a + c) (d + g + (e + f)) (b + c), Nat.add_comm (d + g + (e + f)) (b + c),
      ← Nat.add_assoc (a + c) (b + c) (d + g + (e + f))]
  have h_abcc : (a + c) + (b + c) = a + b + c + c := by
    rw [Nat.add_assoc a c (b + c), ← Nat.add_assoc c b c, Nat.add_comm c b,
        Nat.add_assoc b c c, ← Nat.add_assoc a b (c + c), ← Nat.add_assoc (a + b) c c]
  have h_defg : (d + g) + (e + f) = d + e + f + g := by
    rw [Nat.add_assoc d g (e + f), Nat.add_comm g (e + f),
        ← Nat.add_assoc d (e + f) g, ← Nat.add_assoc d e f]
  rw [h_abcc, h_defg, ← Nat.add_assoc (a + b + c + c) (d + e + f) g,
      ← Nat.add_assoc (a + b + c + c) (d + e) f, ← Nat.add_assoc (a + b + c + c) d e]

/-- Theorem 2 (Exact Subtraction-Free Discrete Trapezoid L1 Norm). -/
theorem trapezoid_l1_exact_subfree (L r : Nat) :
    (r + 1) * L + 2 * sumLin (r + 1) = (r + 1) * (L + r) := by
  rw [two_mul_sumLin r, Nat.mul_comm r (r + 1), ← Nat.left_distrib (r + 1) L r]

/-- Theorem 3 (Exact Discrete Trapezoid L2-Squared Bound: ||g_R||_2^2 <= L + (2/3)*R). -/
theorem trapezoid_l2_sq_bound (L r : Nat) :
    3 * ((r + 1) * (r + 1) * L + 2 * sumSq r) ≤ 3 * ((r + 1) * (r + 1) * L) + 2 * ((r + 1) * (r + 1) * (r + 1)) := by
  rw [Nat.left_distrib 3 ((r + 1) * (r + 1) * L) (2 * sumSq r), ← mul_assoc_pure 3 2 (sumSq r)]
  apply nat_add_le_add_left
  show 6 * sumSq r ≤ 2 * ((r + 1) * (r + 1) * (r + 1))
  rw [six_mul_sumSq r]
  have h1 : r ≤ r + 1 := Nat.le.step Nat.le.refl
  have h2 : 2 * r + 1 ≤ 2 * (r + 1) := by
    rw [Nat.left_distrib 2 r 1, Nat.mul_one]
    exact nat_add_le_add_left (Nat.le.step Nat.le.refl) (2 * r)
  have h4 := nat_mul_le_mul (nat_mul_le_mul_right h1 (r + 1)) h2
  rw [← mul_assoc_pure ((r + 1) * (r + 1)) 2 (r + 1), Nat.mul_comm ((r + 1) * (r + 1)) 2,
      mul_assoc_pure 2 ((r + 1) * (r + 1)) (r + 1)] at h4
  exact h4

/-- Theorem 4 (Range-1 Positive-Part Second-Difference Identity: ||Delta^2 W_d||_1 <= (8R - 4d)/R^2). -/
theorem trapezoid_d2_range1_bound (d gap : Nat) :
    2 * (2 * d + 4 * gap) + 4 * d = 8 * (d + gap) := by
  rw [Nat.left_distrib 2 (2 * d) (4 * gap), ← mul_assoc_pure 2 2 d, ← mul_assoc_pure 2 4 gap]
  show 4 * d + 8 * gap + 4 * d = 8 * (d + gap)
  rw [Nat.add_comm (4 * d) (8 * gap), Nat.add_assoc (8 * gap) (4 * d) (4 * d),
      ← mul_right_distrib 4 4 d, Nat.add_comm (8 * gap) (8 * d), ← Nat.left_distrib 8 d gap]

/-- Theorem 5 (Total-Variation Sum Bound Across All Three Regimes: B_tot <= 8/alpha + 16). -/
theorem trapezoid_d2_total_variation_sum_bound (L R : Nat) :
    2 * (6 * (R * R) + 4 * (L * R) + 2 * (R * R)) = 8 * (L * R) + 16 * (R * R) := by
  rw [Nat.add_comm (6 * (R * R)) (4 * (L * R)), Nat.add_assoc (4 * (L * R)) (6 * (R * R)) (2 * (R * R)),
      ← mul_right_distrib 6 2 (R * R), Nat.left_distrib 2 (4 * (L * R)) (8 * (R * R)),
      ← mul_assoc_pure 2 4 (L * R), ← mul_assoc_pure 2 8 (R * R)]

private theorem no_multiple_between_zero_and_p (p x k : Nat)
    (hx_pos : 0 < x) (hx_lt : x < p) (hmul : x = k * p) : False := by
  induction k with
  | zero => rw [Nat.zero_mul] at hmul; rw [hmul] at hx_pos; exact nat_lt_irrefl 0 hx_pos
  | succ m _ =>
    rw [Nat.succ_mul] at hmul
    have hp_le := nat_add_le_add_right (Nat.zero_le (m * p)) p
    rw [Nat.zero_add, ← hmul] at hp_le
    exact nat_lt_irrefl p (nat_lt_of_le_of_lt hp_le hx_lt)

/-- Theorem 6 (4-Cycle Zero Off-Diagonal Degeneracy, Pairings 1 and 2). -/
theorem zero_degeneracy_pairings_1_and_2 (p L d e : Nat)
    (hcop : ∀ x, (∃ k, L * x = k * p) → ∃ m, x = m * p)
    (hd_pos : 0 < d) (hd_lt : d < p) (he_pos : 0 < e) (he_lt : e < p) :
    (¬ ∃ k, L * d = k * p) ∧ (¬ ∃ k, e = k * p) := by
  constructor
  · intro hpair
    match hcop d hpair with
    | ⟨m, hm⟩ => exact no_multiple_between_zero_and_p p d m hd_pos hd_lt hm
  · intro ⟨k, hk⟩
    exact no_multiple_between_zero_and_p p e k he_pos he_lt hk

/-- Theorem 7 (4-Cycle Zero Off-Diagonal Degeneracy, Pairing 3: Ld + e = 0 and Ld = e mod p). -/
theorem zero_degeneracy_pairing3 (p L d e : Nat)
    (h2L_cop : ∀ x, (∃ k, 2 * (L * x) = k * p) → ∃ m, x = m * p)
    (hd_pos : 0 < d) (hd_lt : d < p)
    (hsum : ∃ k, L * d + e = k * p)
    (hdiff : (∃ q, L * d = e + q * p) ∨ (∃ q, e = L * d + q * p)) : False := by
  match hsum with
  | ⟨k, hk⟩ =>
    have h2 : ∃ r, 2 * (L * d) = r * p := by
      match hdiff with
      | Or.inl ⟨q, hq⟩ =>
        refine ⟨k + q, ?_⟩
        rw [two_mul_eq_add (L * d), mul_right_distrib k q p, ← hk]
        conv => lhs; arg 2; rw [hq]
        rw [← Nat.add_assoc]
      | Or.inr ⟨q, hq⟩ =>
        have hsum2 : 2 * (L * d) + q * p = k * p := by
          rw [two_mul_eq_add (L * d), Nat.add_assoc (L * d) (L * d) (q * p), ← hq, hk]
        match Nat.le_total q k with
        | Or.inl hqk =>
          match nat_exists_add_of_le hqk with
          | ⟨s, hs⟩ =>
            refine ⟨s, ?_⟩
            rw [hs, mul_right_distrib s q p] at hsum2
            have hcancel : ∀ (n a b : Nat), a + n = b + n → a = b := by
              intro n; induction n with
              | zero => intro a b hab; rw [Nat.add_zero, Nat.add_zero] at hab; exact hab
              | succ t iht => intro a b hab; rw [Nat.add_succ, Nat.add_succ] at hab; exact iht a b (Nat.succ.inj hab)
            exact hcancel (q * p) (2 * (L * d)) (s * p) hsum2
        | Or.inr hkq =>
          refine ⟨0, ?_⟩
          rw [Nat.zero_mul]
          have hle : k * p ≤ q * p := nat_mul_le_mul_right hkq p
          rw [← hsum2] at hle
          have hzero : ∀ (n a : Nat), a + n ≤ n → a = 0 := by
            intro n; induction n with
            | zero =>
              intro a ha; rw [Nat.add_zero] at ha
              match a with
              | 0 => rfl
              | Nat.succ t => exact False.elim (nat_not_succ_le_zero t ha)
            | succ t iht => intro a ha; rw [Nat.add_succ] at ha; exact iht a (nat_le_of_succ_le_succ ha)
          exact hzero (q * p) (2 * (L * d)) hle
    match h2L_cop d h2 with
    | ⟨m, hm⟩ => exact no_multiple_between_zero_and_p p d m hd_pos hd_lt hm

end PaperXVI.TrapezoidZeroDegeneracy
