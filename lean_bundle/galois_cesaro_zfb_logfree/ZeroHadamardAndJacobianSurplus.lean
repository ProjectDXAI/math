/-
  Paper XVIII Leaf 10: Zero-Hadamard Affine Bezout Box-Counting Drops, Jacobian
  Rank-Nullity, Eulerian Walk Surplus, One-Element ZFB Deletion Arithmetic,
  and Two-Fifths Linear Closed-Independent Thresholds.
  Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVIII.ZeroHadamardAndJacobianSurplus

private theorem zero_add_p (a : Nat) : 0 + a = a := by
  induction a with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem succ_add_p (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem mul_one_p (a : Nat) : a * 1 = a := zero_add_p a
private theorem one_mul_p (a : Nat) : 1 * a = a := by rw [Nat.mul_comm 1 a]; exact mul_one_p a
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by
  rw [Nat.mul_comm 2 a]; change a * 1 + a = a + a; rw [mul_one_p a]

private theorem add_mul_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib c a b, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_p (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ n ih => change (a * b) * n + (a * b) = a * (b * n + b); rw [Nat.left_distrib a (b * n) b, ← ih]

private theorem succ_sub_succ_p (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with | zero => rfl | succ _ ih => exact congrArg Nat.pred ih

private theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by
  induction b with | zero => rfl | succ n ih => change (a + n + 1) - (n + 1) = a; rw [succ_sub_succ_p (a + n) n]; exact ih

private theorem add_sub_cancel_left_p (a b : Nat) : (a + b) - a = b := by
  rw [Nat.add_comm a b]; exact add_sub_cancel_p b a

private theorem le_trans_p {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c := by
  induction h2 with | refl => exact h1 | step _ ih => exact Nat.le.step ih

private theorem pred_le_pred_p {a b : Nat} (h : a <= b) : Nat.pred a <= Nat.pred b := by
  induction h with
  | refl => exact Nat.le.refl
  | @step m _ ih => cases m with | zero => exact ih | succ _ => exact Nat.le.step ih

private theorem le_of_succ_le_succ_p {a b : Nat} (h : a + 1 <= b + 1) : a <= b := pred_le_pred_p h
private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by
  induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih

private theorem zero_le_p (a : Nat) : 0 <= a := by
  induction a with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih

private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by
  induction c with | zero => exact h | succ _ ih => exact succ_le_succ_p ih

private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a <= b) : c + a <= c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]; exact add_le_add_right_p h c

private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d :=
  le_trans_p (add_le_add_right_p h1 c) (add_le_add_left_p b h2)

private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with | zero => exact h | succ _ ih => exact ih (le_of_succ_le_succ_p h)

private theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a <= c + b) : a <= b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h; exact le_of_add_le_add_right_p h

private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  induction h with
  | refl => exact Nat.le.refl
  | @step m _ ih => change c * a <= c * m + c; exact le_trans_p ih (Nat.le.intro rfl)

private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : Exists (fun d => a + d = b) := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @step _ _ ih => cases ih with | intro d hd => exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem sub_eq_of_add_eq_p {a b d : Nat} (h : b + d = a) : a - b = d := by
  rw [← h]; exact add_sub_cancel_left_p b d

private theorem le_of_mul_two_le_p {a b : Nat} (h : 2 * a <= 2 * b) : a <= b := by
  induction a generalizing b with
  | zero => exact zero_le_p b
  | succ a' ih =>
      cases b with
      | zero =>
          rw [two_mul_p (a' + 1), succ_add_p a' (a' + 1), ← Nat.add_assoc a' a' 1] at h
          exact False.elim (Nat.not_succ_le_zero _ h)
      | succ b' =>
          rw [Nat.left_distrib 2 a' 1, Nat.left_distrib 2 b' 1] at h
          exact succ_le_succ_p (ih (le_of_succ_le_succ_p (le_of_succ_le_succ_p h)))

theorem fiber_grassmannian_split (t_u t_v t_mix : Nat) :
    t_u + t_v + t_mix <= t_u + t_v + 2 * t_mix /\
    (t_u + t_v + 2 * t_mix) + (t_u + t_v) = 2 * (t_u + t_v + t_mix) := by
  constructor
  · apply add_le_add_left_p (t_u + t_v); rw [two_mul_p t_mix]; exact Nat.le.intro rfl
  · rw [two_mul_p t_mix, two_mul_p (t_u + t_v + t_mix), ← Nat.add_assoc (t_u + t_v) t_mix t_mix,
        Nat.add_assoc ((t_u + t_v) + t_mix) t_mix (t_u + t_v), Nat.add_comm t_mix (t_u + t_v)]

theorem zero_hadamard_pure_circuit_half_matroid (r a : Nat) (h : a <= r + 1) :
    2 * (r + 1 - a) = (2 * r + 2) - 2 * a := by
  cases exists_add_of_le_p h with
  | intro d hd =>
      rw [sub_eq_of_add_eq_p hd]
      have hmul : 2 * a + 2 * d = 2 * r + 2 := by rw [← Nat.left_distrib 2 a d, hd, Nat.left_distrib 2 r 1]
      exact (sub_eq_of_add_eq_p hmul).symm

theorem zero_hadamard_mixed_circuit_dominates (r a : Nat)
    (he : 2 * a <= 2 * r + 2) (_ho : 2 * a + 1 <= 2 * r + 2) :
    r + 1 - a <= (2 * r + 2) - 2 * a /\ r + 1 - a <= (2 * r + 2) - (2 * a + 1) := by
  have ha : a <= r + 1 := le_of_mul_two_le_p (by rw [Nat.left_distrib 2 r 1]; exact he)
  cases exists_add_of_le_p ha with
  | intro d hd =>
      have hsub1 : r + 1 - a = d := sub_eq_of_add_eq_p hd
      have h2r : 2 * a + 2 * d = 2 * r + 2 := by rw [← Nat.left_distrib 2 a d, hd, Nat.left_distrib 2 r 1]
      constructor
      · rw [hsub1, sub_eq_of_add_eq_p h2r, two_mul_p d]; exact Nat.le.intro rfl
      · cases d with
        | zero => rw [hsub1]; exact zero_le_p _
        | succ d' =>
            have h2o : (2 * a + 1) + (2 * d' + 1) = 2 * r + 2 := by
              rw [← h2r, two_mul_p (d' + 1), two_mul_p d', succ_add_p d' (d' + 1),
                  ← Nat.add_assoc d' d' 1, Nat.add_assoc (2 * a) 1 _, Nat.add_comm 1 (d' + d' + 1)]
            rw [hsub1, sub_eq_of_add_eq_p h2o, two_mul_p d']; exact succ_le_succ_p (Nat.le.intro rfl)

theorem three_circuit_exact_drop (r : Nat) (hr : 1 <= r) : r <= 2 * r - 1 := by
  cases exists_add_of_le_p hr with
  | intro r' hr' =>
      have h1 : 1 + (r + r') = 2 * r := by
        rw [two_mul_p r, ← hr', Nat.add_comm 1 r', Nat.add_comm 1 ((r' + 1) + r'), Nat.add_assoc (r' + 1) r' 1]
      rw [sub_eq_of_add_eq_p h1]; exact Nat.le.intro rfl

theorem jacobian_rank_nullity_and_eulerian_surplus (dim_PU dim_ker lb_U lb_V r n_u n_v e_odd e_even c : Nat)
    (hU : lb_U <= dim_PU) (hV : lb_V <= dim_ker) (hc : 1 <= c) (hw : e_odd + 2 * e_even <= 4 * r + 2) :
    lb_U + lb_V <= dim_PU + dim_ker /\
    2 * (n_u + n_v + e_even) + e_odd <= 2 * (n_u + n_v) + (4 * r + 2) /\ c - 1 + 1 = c := by
  refine ⟨add_le_add_p hU hV, ?_, ?_⟩
  · rw [Nat.left_distrib 2 (n_u + n_v) e_even, Nat.add_assoc, Nat.add_comm (2 * e_even) e_odd]
    exact add_le_add_left_p (2 * (n_u + n_v)) hw
  · cases exists_add_of_le_p hc with
    | intro c' hc' => rw [← hc', add_sub_cancel_left_p 1 c', Nat.add_comm c' 1]

theorem one_vector_zfb_deletion_preserves_surplus (T dz dz' : Nat)
    (hT : 1 <= T) (hdz : dz <= dz' + 1) (hsur : T <= dz) : T - 1 <= dz' := by
  apply le_of_succ_le_succ_p
  cases exists_add_of_le_p hT with
  | intro t' ht' => rw [← ht', add_sub_cancel_left_p 1 t', Nat.add_comm t' 1, ht']; exact le_trans_p hsur hdz

theorem rank_class_impossibility (r n s : Nat)
    (hsr : s <= r) (hsn : s <= n) (hpar : 2 * (r + 1 - s) <= n - s) : 2 * r + 2 <= n + s := by
  match exists_add_of_le_p hsr, exists_add_of_le_p hsn with
  | ⟨d, hd⟩, ⟨m, hm⟩ =>
      have hs1 : r + 1 - s = d + 1 := sub_eq_of_add_eq_p (by rw [← Nat.add_assoc s d 1, hd])
      rw [hs1, sub_eq_of_add_eq_p hm] at hpar
      have hstep := add_le_add_right_p hpar (2 * s)
      have hl : 2 * (d + 1) + 2 * s = 2 * r + 2 := by
        rw [← Nat.left_distrib 2 (d + 1) s, Nat.add_comm (d + 1) s, ← Nat.add_assoc s d 1, hd, Nat.left_distrib 2 r 1]
      have hr : m + 2 * s = n + s := by rw [two_mul_p s, ← Nat.add_assoc m s s, Nat.add_comm m s, hm]
      rw [hl, hr] at hstep; exact hstep

theorem two_step_linear_size_and_two_fifths_dcl (r n s m k : Nat)
    (hsr : s <= r) (hsn : s <= n) (hm : 2 * m <= n - s) (hks : k <= s) (hstep2 : 2 * (r - s) + 2 <= m + k) :
    4 * r + 4 <= n + 5 * s /\ (n = 2 * r + 1 -> 2 * r + 3 <= 5 * s) := by
  have hmain : 4 * r + 4 <= n + 5 * s := by
    match exists_add_of_le_p hsr, exists_add_of_le_p hsn with
    | ⟨d, hd⟩, ⟨rem, hrem⟩ =>
        rw [sub_eq_of_add_eq_p hd] at hstep2; rw [sub_eq_of_add_eq_p hrem] at hm
        have h2 := mul_le_mul_left_p 2 hstep2
        rw [Nat.left_distrib 2 (2 * d) 2, ← mul_assoc_p 2 2 d, Nat.left_distrib 2 m k] at h2
        have h4 := add_le_add_right_p (le_trans_p h2 (add_le_add_p hm (mul_le_mul_left_p 2 hks))) (4 * s)
        have hl : (4 * d + 4) + 4 * s = 4 * r + 4 := by
          rw [Nat.add_comm (4 * d) 4, Nat.add_assoc 4 (4 * d) (4 * s), Nat.add_comm (4 * d) (4 * s),
              ← Nat.left_distrib 4 s d, hd, Nat.add_comm 4 (4 * r)]
        have hr : (rem + 2 * s) + 4 * s = n + 5 * s := by
          have h6 : 2 * s + 4 * s = s + 5 * s := by rw [← add_mul_p 2 4 s]; change (1 + 5) * s = _; rw [add_mul_p 1 5 s, one_mul_p]
          rw [Nat.add_assoc rem (2 * s) (4 * s), h6, ← Nat.add_assoc rem s (5 * s), Nat.add_comm rem s, hrem]
        rw [hl, hr] at h4; exact h4
  refine ⟨hmain, fun hn => ?_⟩
  rw [hn] at hmain
  have hl : 4 * r + 4 = (2 * r + 1) + (2 * r + 3) := by
    rw [show 4 * r = 2 * r + 2 * r from add_mul_p 2 2 r, Nat.add_assoc (2 * r) (2 * r) 4,
        show 2 * r + 4 = 1 + (2 * r + 3) from Nat.add_comm (2 * r + 3) 1, ← Nat.add_assoc (2 * r) 1]
  rw [hl] at hmain; exact le_of_add_le_add_left_p hmain

end PaperXVIII.ZeroHadamardAndJacobianSurplus
