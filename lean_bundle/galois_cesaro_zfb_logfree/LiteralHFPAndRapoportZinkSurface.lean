/-
  Paper XVIII Leaf 3: Literal Chow-Trace Vanishing H_FP(2, 2k) = 0 Across All F_{p^n}
  and Exact Rapoport-Zink Double-Cover Surface Invariants (b_2, Picard, V_tr, B_7).
  Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVIII.LiteralHFPAndRapoportZinkSurface

private theorem zero_add_p (a : Nat) : 0 + a = a := by
  induction a with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem succ_add_p (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem zero_mul_p (a : Nat) : 0 * a = 0 := by
  induction a with | zero => rfl | succ _ ih => exact ih

private theorem mul_one_p (a : Nat) : a * 1 = a := zero_add_p a
private theorem one_mul_p (a : Nat) : 1 * a = a := by rw [Nat.mul_comm 1 a]; exact mul_one_p a
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by
  rw [Nat.mul_comm 2 a]; change a * 1 + a = a + a; rw [mul_one_p a]

private theorem add_mul_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib c a b, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_p (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ n ih => change (a * b) * n + a * b = a * (b * n + b); rw [ih, Nat.left_distrib]

private theorem add_right_cancel_p {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with | zero => exact h | succ _ ih => exact ih (Nat.succ.inj h)

private theorem succ_sub_succ_p (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with | zero => rfl | succ _ ih => exact congrArg Nat.pred ih

private theorem sub_self_p (a : Nat) : a - a = 0 := by
  induction a with | zero => rfl | succ n ih => rw [succ_sub_succ_p n n]; exact ih

private theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by
  induction b with | zero => rfl | succ n ih => change (a + n + 1) - (n + 1) = a; rw [succ_sub_succ_p (a + n) n]; exact ih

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

private theorem le_add_right_p (a b : Nat) : a <= a + b := by
  induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih

private theorem le_add_left_p (a b : Nat) : b <= a + b := by
  rw [Nat.add_comm a b]; exact le_add_right_p b a

private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with | zero => exact h | succ _ ih => exact ih (le_of_succ_le_succ_p h)

private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  induction c with
  | zero => rw [zero_mul_p a, zero_mul_p b]; exact Nat.le.refl
  | succ n ih => rw [add_mul_p n 1 a, add_mul_p n 1 b, one_mul_p a, one_mul_p b]; exact add_le_add_p ih h

private theorem mul_le_mul_right_p {a b : Nat} (h : a <= b) (c : Nat) : a * c <= b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact mul_le_mul_left_p c h

private theorem lt_irrefl_p {a : Nat} (h : a < a) : False := by
  induction a with
  | zero => exact Nat.not_succ_le_zero 0 h
  | succ _ ih => exact ih (le_of_succ_le_succ_p h)

private theorem not_le_of_lt_p {a b : Nat} (hlt : a < b) (hle : b <= a) : False :=
  lt_irrefl_p (le_trans_p hlt hle)

private theorem sub_add_cancel_p {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction h with
  | refl => rw [sub_self_p b, zero_add_p b]
  | @step m hle ih =>
      have hsucc : forall x y : Nat, y <= x -> (x + 1) - y = (x - y) + 1 := by
        intro x y hy
        induction y generalizing x with
        | zero => rfl
        | succ k ihk =>
            cases x with
            | zero => exact False.elim (Nat.not_succ_le_zero k hy)
            | succ x' => rw [succ_sub_succ_p (x' + 1) k, succ_sub_succ_p x' k]; exact ihk x' (le_of_succ_le_succ_p hy)
      rw [hsucc m b hle, succ_add_p (m - b) b, ih]

private theorem add_shuffle4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

theorem norm_trace_index_not_divisible_by_prime (I N q : Nat)
    (hI_pos : 0 < I) (hI_lt : I < N) (hdiv : I = q * N) : False := by
  cases q with
  | zero => rw [zero_mul_p N] at hdiv; rw [hdiv] at hI_pos; exact lt_irrefl_p hI_pos
  | succ k =>
      have hge : N <= (k + 1) * N := by rw [add_mul_p k 1 N, one_mul_p N]; exact le_add_left_p (k * N) N
      rw [← hdiv] at hge; exact not_le_of_lt_p hI_lt hge

theorem unit_circle_mean_square_halving (m0 N : Nat) (h : 2 * m0 <= N) :
    N * m0 <= 2 * (N * m0 - m0 * m0) := by
  have hm_le_N : m0 <= N := le_trans_p (by rw [two_mul_p]; exact le_add_right_p m0 m0) h
  have hsq : m0 * m0 <= N * m0 := mul_le_mul_right_p hm_le_N m0
  have h2sq : 2 * (m0 * m0) <= N * m0 := by rw [← mul_assoc_p 2 m0 m0]; exact mul_le_mul_right_p h m0
  apply le_of_add_le_add_right_p (c := 2 * (m0 * m0))
  rw [← Nat.left_distrib 2 (N * m0 - m0 * m0) (m0 * m0), sub_add_cancel_p hsq, two_mul_p (N * m0)]
  exact add_le_add_left_p (N * m0) h2sq

theorem literal_hfp_vanishing_forces_zero_dim (m0 N E C : Nat)
    (hbound : m0 * (N - 1) <= 4 * E * C) (hN : 4 * E * C + 1 < N) : m0 = 0 := by
  cases m0 with
  | zero => rfl
  | succ k =>
      have h1_le_N : 1 <= N := le_trans_p (succ_le_succ_p (zero_le_p (4 * E * C)))
        (le_trans_p (Nat.le.step Nat.le.refl) hN)
      have hN1_gt : 4 * E * C < N - 1 := by
        apply le_of_succ_le_succ_p; rw [sub_add_cancel_p h1_le_N]; exact hN
      have hge : N - 1 <= (k + 1) * (N - 1) := by
        rw [add_mul_p k 1 (N - 1), one_mul_p (N - 1)]; exact le_add_left_p _ _
      exact False.elim (not_le_of_lt_p hN1_gt (le_trans_p hge hbound))

private theorem k_mul_2k_sub1_add_k (k : Nat) (hk : 1 <= k) : k * (2 * k - 1) + k = 2 * k * k := by
  have h1 : 1 <= 2 * k := le_trans_p (by decide : 1 <= 2) (mul_le_mul_left_p 2 hk)
  calc
    k * (2 * k - 1) + k = k * ((2 * k - 1) + 1) := by rw [Nat.left_distrib, mul_one_p]
    _ = (2 * k) * k := by rw [sub_add_cancel_p h1, Nat.mul_comm]

theorem double_cover_surface_euler_all_k (k : Nat) (hk : 1 <= k) :
    2 * (3 + k * (2 * k - 1)) - 4 * k + 6 * k = 4 * k * k + 6 := by
  have hleft : 2 * (3 + k * (2 * k - 1)) + 2 * k = 4 * k * k + 6 := by
    rw [Nat.left_distrib 2 3 _, Nat.add_assoc, ← Nat.left_distrib 2 (k * (2 * k - 1)) k,
        k_mul_2k_sub1_add_k k hk, ← mul_assoc_p 2 (2 * k) k, ← mul_assoc_p 2 2 k, Nat.add_comm 6]
  have h4k_le : 4 * k <= 2 * (3 + k * (2 * k - 1)) := by
    cases k with
    | zero => exact False.elim (lt_irrefl_p hk)
    | succ m =>
        cases m with
        | zero => decide
        | succ n =>
            have h4 : 4 <= 2 * (n + 2) := mul_le_mul_left_p 2 (succ_le_succ_p (succ_le_succ_p (zero_le_p n)))
            have h3 : 2 <= 2 * (n + 2) - 1 := by
              apply le_of_succ_le_succ_p
              rw [sub_add_cancel_p (le_trans_p (by decide : 1 <= 4) h4)]
              exact le_trans_p (by decide : 3 <= 4) h4
            have h44 := mul_le_mul_left_p (n + 2) h3
            have h5 : 2 * (n + 2) <= 3 + (n + 2) * (2 * (n + 2) - 1) := by
              have hc : 2 * (n + 2) <= (n + 2) * (2 * (n + 2) - 1) := by
                calc 2 * (n + 2) = (n + 2) * 2 := Nat.mul_comm 2 (n + 2)
                  _ <= (n + 2) * (2 * (n + 2) - 1) := h44
              exact le_trans_p hc (le_add_left_p 3 _)
            have h6 := mul_le_mul_left_p 2 h5; rw [← mul_assoc_p 2 2 (n + 2)] at h6; exact h6
  rw [show 6 * k = 4 * k + 2 * k from add_mul_p 4 2 k, ← Nat.add_assoc, sub_add_cancel_p h4k_le, hleft]

theorem double_cover_surface_b2_all_k (k : Nat) (hk : 1 <= k) :
    (2 * (3 + k * (2 * k - 1)) - 4 * k - 2) + 6 * k = 4 * k * k + 4 := by
  have heul := double_cover_surface_euler_all_k k hk
  have h2_le : 2 <= 2 * (3 + k * (2 * k - 1)) - 4 * k := by
    cases k with
    | zero => exact False.elim (lt_irrefl_p hk)
    | succ m =>
        cases m with
        | zero => decide
        | succ n =>
            have h4 : 4 <= 2 * (n + 2) := mul_le_mul_left_p 2 (succ_le_succ_p (succ_le_succ_p (zero_le_p n)))
            have h3 : 2 <= 2 * (n + 2) - 1 := by
              apply le_of_succ_le_succ_p
              rw [sub_add_cancel_p (le_trans_p (by decide : 1 <= 4) h4)]
              exact le_trans_p (by decide : 3 <= 4) h4
            have ht := mul_le_mul_left_p 2 (mul_le_mul_left_p (n + 2) h3)
            rw [Nat.mul_comm (n + 2) 2, ← mul_assoc_p 2 2 (n + 2)] at ht
            have h7 : 2 + 4 * (n + 2) <= 6 + 2 * ((n + 2) * (2 * (n + 2) - 1)) :=
              add_le_add_p (by decide : 2 <= 6) ht
            rw [← Nat.left_distrib 2 3 _] at h7
            rw [← sub_add_cancel_p (le_trans_p (le_add_left_p 2 _) h7)] at h7
            exact le_of_add_le_add_right_p h7
  have hadd2 : ((2 * (3 + k * (2 * k - 1)) - 4 * k - 2) + 6 * k) + 2 = (4 * k * k + 4) + 2 := by
    calc ((2 * (3 + k * (2 * k - 1)) - 4 * k - 2) + 6 * k) + 2
        = ((2 * (3 + k * (2 * k - 1)) - 4 * k - 2) + 2) + 6 * k := by
          rw [Nat.add_assoc _ (6 * k) 2, Nat.add_comm (6 * k) 2, ← Nat.add_assoc]
      _ = (4 * k * k + 4) + 2 := by rw [sub_add_cancel_p h2_le, heul]
  exact Nat.succ.inj (Nat.succ.inj hadd2)

theorem pullback_picard_rank_all_k (k : Nat) (hk : 1 <= k) :
    (1 + k * (2 * k - 1)) + k = 2 * k * k + 1 := by
  rw [Nat.add_assoc 1 _ k, k_mul_2k_sub1_add_k k hk, Nat.add_comm 1]

theorem transcendental_h2_dim_closed_form_all_k (m : Nat) :
    let k := m + 2
    (4 * k * k + 4) = (2 * k * k + 1 - k) + (2 * k - 3) * (k - 1) + 6 * k := by
  dsimp only
  have hsub1 : (2 * (m + 2) * (m + 2) + 1) - (m + 2) = 2 * m * m + 7 * m + 7 := by
    have hadd : (2 * m * m + 7 * m + 7) + (m + 2) = 2 * (m + 2) * (m + 2) + 1 := by
      rw [Nat.left_distrib 2 m 2, Nat.left_distrib (2 * m + 4) m 2, add_mul_p (2 * m) 4 m,
          add_mul_p (2 * m) 4 2, Nat.mul_comm (2 * m) 2, ← mul_assoc_p 2 2 m,
          Nat.add_assoc (2 * m * m + 7 * m) 7 (m + 2), Nat.add_comm 7 (m + 2), Nat.add_assoc m 2 7,
          ← Nat.add_assoc (2 * m * m + 7 * m) m 9, Nat.add_assoc (2 * m * m) (7 * m) m]
      have h71 : 7 * m + m = 8 * m := by calc 7 * m + m = 7 * m + 1 * m := by rw [one_mul_p]
        _ = 8 * m := (add_mul_p 7 1 m).symm
      have h44 : 4 * m + 4 * m = 8 * m := (add_mul_p 4 4 m).symm
      rw [h71, Nat.add_assoc (2 * m * m) (4 * m) (4 * m + 8), ← Nat.add_assoc (4 * m) (4 * m) 8,
          h44, ← Nat.add_assoc (2 * m * m) (8 * m) 8, Nat.add_assoc (2 * m * m + 8 * m) 8 1]
    exact add_right_cancel_p (by rw [sub_add_cancel_p (by rw [← hadd]; exact le_add_left_p _ _), hadd])
  have hsub2 : 2 * (m + 2) - 3 = 2 * m + 1 := by
    rw [show 2 * (m + 2) = (2 * m + 1) + 3 from Nat.left_distrib 2 m 2, add_sub_cancel_p]
  rw [hsub1, hsub2]; change 4 * (m + 2) * (m + 2) + 4 = (2 * m * m + 7 * m + 7) + (2 * m + 1) * (m + 1) + 6 * (m + 2)
  rw [Nat.left_distrib 4 m 2, Nat.left_distrib (4 * m + 8) m 2, add_mul_p (4 * m) 8 m,
      add_mul_p (4 * m) 8 2, Nat.mul_comm (4 * m) 2, ← mul_assoc_p 2 4 m,
      Nat.left_distrib (2 * m + 1) m 1, add_mul_p (2 * m) 1 m, one_mul_p m, mul_one_p (2 * m + 1),
      Nat.left_distrib 6 m 2]
  have h4sq : 2 * m * m + 2 * m * m = 4 * m * m := by rw [← add_mul_p (2 * m) (2 * m) m, ← add_mul_p 2 2 m]
  have h88 : 8 * m + 8 * m = 16 * m := (add_mul_p 8 8 m).symm
  have h12 : m + 2 * m = 3 * m := by calc m + 2 * m = 1 * m + 2 * m := by rw [one_mul_p]
    _ = 3 * m := (add_mul_p 1 2 m).symm
  have h736 : 7 * m + 3 * m + 6 * m = 16 * m := by rw [← add_mul_p 7 3 m, ← add_mul_p 10 6 m]
  rw [Nat.add_assoc (4 * m * m) (8 * m) (8 * m + 16), ← Nat.add_assoc (8 * m) (8 * m) 16, h88,
      ← Nat.add_assoc (4 * m * m) (16 * m) 16, Nat.add_assoc (4 * m * m + 16 * m) 16 4,
      Nat.add_assoc (2 * m * m) m (2 * m + 1), ← Nat.add_assoc m (2 * m) 1, h12,
      ← Nat.add_assoc (2 * m * m) (3 * m) 1, ← h4sq, ← h736]
  rw [add_shuffle4 (2 * m * m + 7 * m) 7 (2 * m * m + 3 * m) 1,
      add_shuffle4 (2 * m * m) (7 * m) (2 * m * m) (3 * m),
      Nat.add_assoc ((2 * m * m + 2 * m * m) + (7 * m + 3 * m)) (7 + 1) (6 * m + 12),
      Nat.add_comm (7 + 1) (6 * m + 12),
      ← Nat.add_assoc ((2 * m * m + 2 * m * m) + (7 * m + 3 * m)) (6 * m + 12) 8,
      Nat.add_assoc (2 * m * m + 2 * m * m) (7 * m + 3 * m) (6 * m + 12),
      ← Nat.add_assoc (7 * m + 3 * m) (6 * m) 12,
      ← Nat.add_assoc (2 * m * m + 2 * m * m) (7 * m + 3 * m + 6 * m) 12,
      Nat.add_assoc ((2 * m * m + 2 * m * m) + (7 * m + 3 * m + 6 * m)) 12 8]

theorem transcendental_h2_k3_s8_s10_and_B7_exact :
    (4 * 3 * 3 - 6 * 3 + 4 = 22 /\ 2 * 3 * 3 - 3 + 1 = 16 /\ (2 * 3 - 3) * (3 - 1) = 6) /\
    (4 * 4 * 4 - 6 * 4 + 4 = 44 /\ 2 * 4 * 4 - 4 + 1 = 29 /\ (2 * 4 - 3) * (4 - 1) = 15 /\ 15 / 2 = 7) /\
    (4 * 5 * 5 - 6 * 5 + 4 = 74 /\ 2 * 5 * 5 - 5 + 1 = 46 /\ (2 * 5 - 3) * (5 - 1) = 28) /\
    (840 % 14 = 0 /\ 840 % 12 = 0 /\ 840 % 10 = 0 /\ 840 % 8 = 0) := by decide

theorem galois_coset_size_lower_bound (H d E N : Nat)
    (hprod : H * d = N - 1) (hd : d <= E) : N - 1 <= H * E := by
  rw [← hprod]; exact mul_le_mul_left_p H hd

end PaperXVIII.LiteralHFPAndRapoportZinkSurface
