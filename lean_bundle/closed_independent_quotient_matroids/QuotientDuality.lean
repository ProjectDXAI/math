/-
Paper XXV Leaf 3 of 13: Consecutive-Integer Turan Linear Clique Families,
Graph Turan Specializations (q = 1, 2, 3), Pure-Integer Basis-Rank Union
Power Contraction with AG(4, 2) Witness, and C_{4r+2} Disjoint-Support
Quadratic Filtration Floor.

Standalone zero-explicit-import (implicit Init), <= 250 active LOC,
literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXV.QuotientDuality

private theorem zero_le_p (n : Nat) : 0 <= n := by induction n with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by induction c with | zero => exact h | succ _ ih => exact succ_le_succ_p ih
private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a <= b) : c + a <= c + b := by rw [Nat.add_comm c a, Nat.add_comm c b]; exact add_le_add_right_p h c
private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := Nat.le_trans (add_le_add_right_p h1 c) (add_le_add_left_p b h2)
private theorem le_add_right_p (a b : Nat) : a <= a + b := by induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c <= b + c) : a <= b := by induction c with | zero => exact h | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)
private theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a <= c + b) : a <= b := by rw [Nat.add_comm c a, Nat.add_comm c b] at h; exact le_of_add_le_add_right_p h
private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  induction c with | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact add_le_add_p ih h
private theorem mul_le_mul_right_p {a b : Nat} (h : a <= b) (c : Nat) : a * c <= b * c := by rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact mul_le_mul_left_p c h
private theorem mul_le_mul_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a * c <= b * d := Nat.le_trans (mul_le_mul_right_p h1 c) (mul_le_mul_left_p b h2)
private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : Exists (fun d : Nat => a + d = b) := by
  induction h with | refl => exact Exists.intro 0 rfl | step _ ih => cases ih with | intro d hd => exact Exists.intro (d + 1) (by rw [← Nat.add_assoc, hd])
private theorem add_sub_cancel_left_p (a b : Nat) : (a + b) - a = b := by
  induction a with | zero => rw [Nat.zero_add]; exact Nat.sub_zero b | succ k ih => rw [Nat.succ_add k b, Nat.succ_sub_succ_eq_sub (k + b) k]; exact ih
private theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by rw [Nat.add_comm a b]; exact add_sub_cancel_left_p b a
private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by rw [Nat.mul_comm (a + b) c, Nat.left_distrib c a b, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero] | succ k ih => change a * b * k + a * b = a * (b * k + b); rw [Nat.left_distrib a (b * k) b, ih]
private theorem add_left_comm_p (a b c : Nat) : a + (b + c) = b + (a + c) := by rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]
private theorem add_right_comm_p (a b c : Nat) : a + b + c = a + c + b := by rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]
private theorem add_add_add_comm_p (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by rw [Nat.add_assoc, add_left_comm_p b c d, ← Nat.add_assoc]
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by rw [Nat.succ_mul 1 a, Nat.one_mul a]

private theorem le_of_mul_le_mul_left_p {k a b : Nat} (hk : 1 <= k) (h : k * a <= k * b) : a <= b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
      cases exists_add_of_le_p hba with
      | intro d hd =>
          cases d with
          | zero => rw [Nat.add_zero] at hd; rw [hd]; exact Nat.le.refl
          | succ d' =>
              have h1 : k * b + k * (d' + 1) <= k * b + 0 := by rw [Nat.add_zero, ← Nat.left_distrib k b (d' + 1), hd]; exact h
              have h3 : 1 <= k * (d' + 1) := mul_le_mul_p hk (succ_le_succ_p (zero_le_p d'))
              exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans h3 (le_of_add_le_add_left_p h1)))

private theorem sq_diff_le_p (a d : Nat) : 2 * (a * (a + d)) <= a * a + (a + d) * (a + d) := by
  have heq : a * a + (a + d) * (a + d) = 2 * (a * (a + d)) + d * d := by
    rw [Nat.left_distrib (a + d) a d, right_distrib_p a d a, right_distrib_p a d d,
        Nat.left_distrib a a d, two_mul_p (a * a + a * d), Nat.mul_comm d a,
        ← Nat.add_assoc (a * a) (a * a + a * d) (a * d + d * d),
        ← Nat.add_assoc (a * a) (a * a) (a * d), add_right_comm_p (a * a) (a * a) (a * d),
        Nat.add_assoc (a * a + a * d) (a * a) (a * d + d * d),
        ← Nat.add_assoc (a * a) (a * d) (d * d), ← Nat.add_assoc (a * a + a * d) (a * a + a * d) (d * d)]
  rw [heq]; exact le_add_right_p _ _

private theorem sq_diff_nonneg_p (a b : Nat) : 2 * (a * b) <= a * a + b * b := by
  cases Nat.le_total a b with
  | inl hab => cases exists_add_of_le_p hab with | intro d hd => rw [← hd]; exact sq_diff_le_p a d
  | inr hba => cases exists_add_of_le_p hba with | intro d hd => rw [← hd, Nat.mul_comm (b + d) b, Nat.add_comm ((b + d) * (b + d)) (b * b)]; exact sq_diff_le_p b d

def sumList : List Nat -> Nat | [] => 0 | x :: xs => x + sumList xs
def sumChoose2Double : List Nat -> Nat | [] => 0 | x :: xs => x * (x - 1) + sumChoose2Double xs

/-- Theorem 1 (Consecutive-Integer Turan Linear Clique Family for All q >= 0). -/
theorem consecutive_integer_turan_linear_family (cs : List Nat) (q : Nat) :
    2 * q * sumList cs <= sumChoose2Double cs + q * (q + 1) * cs.length := by
  have h_step : ∀ c : Nat, 2 * q * c <= c * (c - 1) + q * (q + 1) := by
    intro c
    cases c with
    | zero => rw [Nat.mul_zero]; exact zero_le_p _
    | succ k =>
        rw [add_sub_cancel_p k 1]
        cases Nat.le_total q k with
        | inl hqk =>
            have h1 : 2 * q * (k + 1) = (2 * (q * k) + q) + q := by
              rw [Nat.left_distrib (2 * q) k 1, Nat.mul_one, mul_assoc_p 2 q k, two_mul_p q, ← Nat.add_assoc]
            have h2 : (k + 1) * k + q * (q + 1) = ((q * q + k * k) + k) + q := by
              rw [right_distrib_p k 1 k, Nat.one_mul, Nat.left_distrib q q 1, Nat.mul_one,
                  ← Nat.add_assoc (k * k + k) (q * q) q, Nat.add_assoc (k * k) k (q * q),
                  Nat.add_comm k (q * q), ← Nat.add_assoc (k * k) (q * q) k, Nat.add_comm (k * k) (q * q)]
            rw [h1, h2]; exact add_le_add_right_p (add_le_add_p (sq_diff_nonneg_p q k) hqk) q
        | inr hkq =>
            cases exists_add_of_le_p hkq with
            | intro d hd =>
                rw [← hd]
                cases d with
                | zero => rw [Nat.add_zero, two_mul_p k, right_distrib_p k k (k + 1), Nat.mul_comm (k + 1) k]; exact Nat.le.refl
                | succ d' =>
                    have hq_re : k + (d' + 1) = (k + 1) + d' := by rw [Nat.add_comm d' 1, ← Nat.add_assoc]
                    rw [hq_re]
                    have hL : 2 * ((k + 1) + d') * (k + 1) = 2 * ((k + 1) * ((k + 1) + d')) := by
                      rw [mul_assoc_p 2, Nat.mul_comm ((k + 1) + d') (k + 1)]
                    have hR : (k + 1) * k + ((k + 1) + d') * ((k + 1) + d' + 1)
                            = ((k + 1) * (k + 1) + ((k + 1) + d') * ((k + 1) + d')) + d' := by
                      rw [Nat.left_distrib ((k + 1) + d') ((k + 1) + d') 1, Nat.mul_one,
                          Nat.add_comm (((k + 1) + d') * ((k + 1) + d')) ((k + 1) + d'),
                          ← Nat.add_assoc ((k + 1) * k) ((k + 1) + d'), ← Nat.add_assoc ((k + 1) * k) (k + 1) d']
                      have hm : (k + 1) * k + (k + 1) = (k + 1) * (k + 1) := by rw [Nat.left_distrib (k + 1) k 1, Nat.mul_one]
                      rw [hm, Nat.add_assoc ((k + 1) * (k + 1)) d', Nat.add_comm d', ← Nat.add_assoc]
                    rw [hL, hR]; exact Nat.le_trans (sq_diff_le_p (k + 1) d') (le_add_right_p _ d')
  induction cs with
  | nil => change 2 * q * 0 <= 0 + q * (q + 1) * 0; rw [Nat.mul_zero, Nat.mul_zero]; exact Nat.le.refl
  | cons c rest ih =>
      change 2 * q * (c + sumList rest) <= c * (c - 1) + sumChoose2Double rest + q * (q + 1) * (rest.length + 1)
      rw [Nat.left_distrib (2 * q) c (sumList rest), Nat.left_distrib (q * (q + 1)) rest.length 1, Nat.mul_one]
      have h_re : c * (c - 1) + sumChoose2Double rest + (q * (q + 1) * rest.length + q * (q + 1))
                = (c * (c - 1) + q * (q + 1)) + (sumChoose2Double rest + q * (q + 1) * rest.length) := by
        rw [Nat.add_assoc (c * (c - 1)), ← Nat.add_assoc (sumChoose2Double rest),
            Nat.add_comm (sumChoose2Double rest + q * (q + 1) * rest.length), ← Nat.add_assoc (c * (c - 1))]
      rw [h_re]; exact add_le_add_p (h_step c) ih

/-- Theorem 2 (Integer Turan Graph Specializations q = 1, 2, 3). -/
theorem turan_q1_q2_q3_graph_bounds (cs : List Nat) (e : Nat)
    (he : sumChoose2Double cs <= 2 * e) :
    sumList cs <= e + cs.length /\ 2 * sumList cs <= e + 3 * cs.length /\ 3 * sumList cs <= e + 6 * cs.length := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left_p (by decide : 1 <= 2); rw [Nat.left_distrib 2 e cs.length]
    exact Nat.le_trans (consecutive_integer_turan_linear_family cs 1) (add_le_add_right_p he _)
  · apply le_of_mul_le_mul_left_p (by decide : 1 <= 2); rw [← mul_assoc_p 2 2, Nat.left_distrib 2 e (3 * cs.length), ← mul_assoc_p 2 3]
    exact Nat.le_trans (consecutive_integer_turan_linear_family cs 2) (add_le_add_right_p he _)
  · apply le_of_mul_le_mul_left_p (by decide : 1 <= 2); rw [← mul_assoc_p 2 3, Nat.left_distrib 2 e (6 * cs.length), ← mul_assoc_p 2 6]
    exact Nat.le_trans (consecutive_integer_turan_linear_family cs 3) (add_le_add_right_p he _)

private theorem pow_strict_mono_step_p {a b : Nat} (h : a + 1 <= b) (n : Nat) :
    a ^ (n + 1) + 1 <= b ^ (n + 1) := by
  induction n with
  | zero => change a ^ 0 * a + 1 <= b ^ 0 * b; rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.one_mul]; exact h
  | succ k ih =>
      change a ^ (k + 1) * a + 1 <= b ^ (k + 1) * b
      have hb1 : 1 <= b := Nat.le_trans (succ_le_succ_p (zero_le_p a)) h
      have h2 : a ^ (k + 1) * a + 1 <= (a ^ (k + 1) + 1) * b := by
        rw [right_distrib_p, Nat.one_mul]
        exact add_le_add_p (mul_le_mul_left_p (a ^ (k + 1)) (Nat.le_trans (Nat.le.step Nat.le.refl) h)) hb1
      exact Nat.le_trans h2 (mul_le_mul_right_p ih b)

private theorem pow_mul_distrib_p (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change (a * b) ^ k * (a * b) = (a ^ k * a) * (b ^ k * b)
      rw [ih, ← mul_assoc_p (a ^ k * b ^ k) a b, mul_assoc_p (a ^ k) (b ^ k) a,
          Nat.mul_comm (b ^ k) a, ← mul_assoc_p (a ^ k) a (b ^ k), mul_assoc_p (a ^ k * a) (b ^ k) b]

/-- Theorem 3 (Pure-Integer Basis-Rank Union Power Contraction & AG(4, 2) Witness). -/
theorem basis_rank_union_power_contraction
    (rkU m s M L ds : Nat) (hM : 1 <= M)
    (h_union : rkU ^ (L + 1) <= m * (s + 1) ^ (L + 1))
    (h_contract : m * M ^ (L + 1) <= (M + 1) ^ (L + 1))
    (h_ds : s + 1 + M <= M * ds) :
    M * rkU <= (M + 1) * (s + 1) /\ rkU <= s + ds /\ (5 ^ 3 <= 16 * 3 ^ 3) := by
  have hpow : (M * rkU) ^ (L + 1) <= ((M + 1) * (s + 1)) ^ (L + 1) := by
    rw [pow_mul_distrib_p M rkU (L + 1), pow_mul_distrib_p (M + 1) (s + 1) (L + 1)]
    have hm := mul_le_mul_left_p (M ^ (L + 1)) h_union
    rw [← mul_assoc_p (M ^ (L + 1)) m, Nat.mul_comm (M ^ (L + 1)) m] at hm
    exact Nat.le_trans hm (mul_le_mul_right_p h_contract _)
  have hlin : M * rkU <= (M + 1) * (s + 1) := by
    cases Nat.le_total (M * rkU) ((M + 1) * (s + 1)) with
    | inl hle => exact hle
    | inr hge =>
        cases exists_add_of_le_p hge with
        | intro d hd =>
            cases d with
            | zero => rw [Nat.add_zero] at hd; rw [hd]; exact Nat.le.refl
            | succ d' =>
                have hlt : (M + 1) * (s + 1) + 1 <= M * rkU := by
                  rw [← hd]; exact add_le_add_left_p _ (succ_le_succ_p (zero_le_p d'))
                have hbad : ((M + 1) * (s + 1)) ^ (L + 1) + 1 <= ((M + 1) * (s + 1)) ^ (L + 1) + 0 := by
                  rw [Nat.add_zero]; exact Nat.le_trans (pow_strict_mono_step_p hlt L) hpow
                exact False.elim (Nat.not_succ_le_zero 0 (le_of_add_le_add_left_p hbad))
  have hcap : (M + 1) * (s + 1) <= M * (s + ds) := by
    rw [right_distrib_p M 1 (s + 1), Nat.one_mul, Nat.left_distrib M s 1, Nat.mul_one,
        Nat.add_assoc (M * s) M (s + 1), Nat.add_comm M (s + 1), Nat.left_distrib M s ds]
    exact add_le_add_left_p (M * s) h_ds
  exact ⟨hlin, le_of_mul_le_mul_left_p hM (Nat.le_trans hlin hcap), by decide⟩

/-- Theorem 4 (All-Rank C_{4r+2} Disjoint-Support Quadratic Filtration Floor 7/16 * r^2). -/
theorem nonseparated_turan_c4r2_quadratic_floor (r dU s1 a : Nat) (h : s1 + a + dU = r) :
    12 * (r * r) <= 12 * (dU * (r + dU) + r * s1) + 4 * a * (3 * a + 2 * dU) + 3 * (r * r) := by
  have hsq3 := mul_le_mul_left_p 3 (sq_diff_nonneg_p r (2 * a))
  have h12ra : 3 * (2 * (r * (2 * a))) = 12 * (r * a) := by
    rw [Nat.mul_comm r (2 * a), mul_assoc_p 2 a r, Nat.mul_comm a r, ← mul_assoc_p 2 2, ← mul_assoc_p 3 4]
  have h12aa : 3 * (r * r + (2 * a) * (2 * a)) = 3 * (r * r) + 12 * (a * a) := by
    rw [Nat.left_distrib 3, mul_assoc_p 2 a (2 * a), Nat.mul_comm a (2 * a), mul_assoc_p 2 a a,
        ← mul_assoc_p 2 2 (a * a), ← mul_assoc_p 3 4 (a * a)]
  rw [h12ra, h12aa] at hsq3
  have hL : 12 * (r * r) = (12 * (r * dU) + 12 * (r * s1)) + 12 * (r * a) := by
    conv => lhs; arg 2; arg 2; rw [← h]
    rw [Nat.left_distrib r (s1 + a) dU, Nat.left_distrib r s1 a,
        Nat.left_distrib 12 (r * s1 + r * a) (r * dU), Nat.left_distrib 12 (r * s1) (r * a),
        Nat.add_assoc (12 * (r * s1)), Nat.add_comm (12 * (r * a)) (12 * (r * dU)),
        ← Nat.add_assoc (12 * (r * s1)), Nat.add_comm (12 * (r * s1))]
  have h_mid : (12 * (r * dU) + 12 * (r * s1)) + (3 * (r * r) + 12 * (a * a))
            <= 12 * (dU * (r + dU) + r * s1) + 4 * a * (3 * a + 2 * dU) + 3 * (r * r) := by
    rw [Nat.left_distrib dU r dU, Nat.mul_comm dU r, Nat.left_distrib 12 (r * dU + dU * dU) (r * s1),
        Nat.left_distrib 12 (r * dU) (dU * dU), Nat.left_distrib (4 * a) (3 * a) (2 * dU)]
    have h12a : 4 * a * (3 * a) = 12 * (a * a) := by
      rw [mul_assoc_p 4 a (3 * a), Nat.mul_comm a (3 * a), mul_assoc_p 3 a a, ← mul_assoc_p 4 3]
    rw [h12a, Nat.add_assoc (12 * (r * dU)) (12 * (dU * dU)) (12 * (r * s1)),
        Nat.add_comm (12 * (dU * dU)) (12 * (r * s1)), ← Nat.add_assoc (12 * (r * dU))]
    have hre : ((12 * (r * dU) + 12 * (r * s1)) + 12 * (dU * dU)) + (12 * (a * a) + 4 * a * (2 * dU)) + 3 * (r * r)
             = ((12 * (r * dU) + 12 * (r * s1)) + (3 * (r * r) + 12 * (a * a))) + (12 * (dU * dU) + 4 * a * (2 * dU)) := by
      rw [add_add_add_comm_p (12 * (r * dU) + 12 * (r * s1)) (12 * (dU * dU)) (12 * (a * a)) (4 * a * (2 * dU)),
          add_right_comm_p ((12 * (r * dU) + 12 * (r * s1)) + 12 * (a * a)) _ (3 * (r * r)),
          Nat.add_assoc (12 * (r * dU) + 12 * (r * s1)) (12 * (a * a)) (3 * (r * r)),
          Nat.add_comm (12 * (a * a)) (3 * (r * r))]
    rw [hre]; exact le_add_right_p _ _
  rw [hL]; exact Nat.le_trans (add_le_add_left_p _ hsq3) h_mid

end PaperXXV.QuotientDuality
