/-
  Paper XVIII Leaf 13: Edge-Matroid Ordering Drop on n = 2r + 2 and Product-Separated
  Log-Free All-r Convergence to p^{1/4 + 1/(2r+1)}.
  Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVIII.EdgeOrderingDropAndProductAllR

private theorem zero_add_p (a : Nat) : 0 + a = a := by
  induction a with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih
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
  induction h with | refl => exact Nat.le.refl | @step m _ ih => cases m with | zero => exact ih | succ _ => exact Nat.le.step ih
private theorem le_of_succ_le_succ_p {a b : Nat} (h : a + 1 <= b + 1) : a <= b := pred_le_pred_p h
private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by
  induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by
  induction c with | zero => exact h | succ _ ih => exact succ_le_succ_p ih
private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a <= b) : c + a <= c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]; exact add_le_add_right_p h c
private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d :=
  le_trans_p (add_le_add_right_p h1 c) (add_le_add_left_p b h2)
private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  induction h with | refl => exact Nat.le.refl | @step m _ ih => change c * a <= c * m + c; exact le_trans_p ih (Nat.le.intro rfl)
private theorem mul_le_mul_right_p {a b : Nat} (h : a <= b) (c : Nat) : a * c <= b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact mul_le_mul_left_p c h
private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : Exists (fun d => a + d = b) := by
  induction h with | refl => exact ⟨0, rfl⟩ | @step _ _ ih => match ih with | ⟨d, hd⟩ => exact ⟨d + 1, congrArg Nat.succ hd⟩
private theorem sub_eq_of_add_eq_p {a b d : Nat} (h : b + d = a) : a - b = d := by
  rw [← h]; exact add_sub_cancel_left_p b d

private theorem core_2u_eq (u k' t d : Nat) (hd1 : (2 * k' + t + 1) + 1 = d) :
    2 * u * (k' + t + 1) = u * d + u * t := by
  rw [← hd1, Nat.left_distrib u (2 * k' + t + 1) 1, mul_one_p u,
      Nat.add_assoc (u * (2 * k' + t + 1)) u (u * t), Nat.add_comm u (u * t),
      ← Nat.add_assoc, ← Nat.left_distrib u (2 * k' + t + 1) t,
      Nat.add_assoc (2 * k' + t) 1 t, Nat.add_comm 1 t, ← Nat.add_assoc (2 * k' + t) t 1,
      Nat.add_assoc (2 * k') t t, ← two_mul_p t]
  change _ = u * (2 * k' + 2 * t + 2)
  rw [show 2 * k' + 2 * t + 2 = 2 * (k' + t + 1) from by
        rw [Nat.left_distrib 2 (k' + t) 1, Nat.left_distrib 2 k' t],
      ← mul_assoc_p u 2, Nat.mul_comm u 2]

private theorem core_sub2_id (r s d d' : Nat) (hr : s + d = r) (hd : d' + 1 = d) :
    r * (2 * d' + 1) + 2 * d = (r + 1 + d) * d + d' * s := by
  have h2 : 2 * d' + 1 = d + d' := by
    rw [two_mul_p d', ← hd, Nat.add_assoc d' d' 1, Nat.add_comm d' 1, ← Nat.add_assoc, Nat.add_comm 1 d']
  have hdd' : d * d' + 2 * d = d * d + d := by
    rw [two_mul_p d, ← Nat.add_assoc, show d * d' + d = d * d from by rw [← hd]; rfl]
  rw [h2, ← hr, add_mul_p s d (d + d'), Nat.left_distrib s d d', Nat.left_distrib d d d',
      add_mul_p (s + d + 1) d d, add_mul_p (s + d) 1 d, add_mul_p s d d, one_mul_p d,
      Nat.add_assoc (s * d + s * d') _ (2 * d), Nat.add_assoc (d * d) (d * d') (2 * d), hdd',
      Nat.mul_comm d' s, Nat.add_assoc (s * d) (s * d'), Nat.add_comm (s * d'),
      ← Nat.add_assoc (s * d), ← Nat.add_assoc (s * d) (d * d), Nat.add_comm (d * d) d,
      ← Nat.add_assoc (s * d + d * d) d (d * d)]

theorem ordering_drop_edge_matroid_n_2r_plus_2 (r s d m k : Nat)
    (hr : s + d = r) (hd1 : 1 <= d) (hk1 : 1 <= k) (hdm : d <= m) (hm : 2 * m <= r + 2 + d) :
    (2 * k <= d -> r * (d - 1) + 2 * d <= (r + 2 + d - m) * d + (k - 1) * s + (m - d) * (d - 2 * k)) /\
    (d + 1 <= 2 * k -> r * (2 * d - 1) + 3 * d <= 2 * ((r + 2 + d - m) * d + (k - 1) * s)) := by
  constructor
  · intro hdk
    match exists_add_of_le_p hk1, exists_add_of_le_p hdk, exists_add_of_le_p hdm, exists_add_of_le_p hm with
    | ⟨k', hk'⟩, ⟨t, ht⟩, ⟨u, hu⟩, ⟨v, hv⟩ =>
        have hk_eq : k' + 1 = k := by rw [Nat.add_comm k' 1]; exact hk'
        have hd1_eq : (2 * k' + t + 1) + 1 = d := by
          rw [← ht, ← hk_eq, Nat.left_distrib 2 k' 1, Nat.add_assoc (2 * k') 2 t, Nat.add_comm 2 t, ← Nat.add_assoc]
        have hs2 : s + 2 = 2 * u + v := by
          have h1 : 2 * d + (2 * u + v) = 2 * d + (s + 2) := by
            rw [← Nat.add_assoc, ← Nat.left_distrib 2 d u, hu, hv, ← hr, Nat.add_assoc s d 2,
                Nat.add_assoc s (d + 2) d, Nat.add_comm (d + 2) d, ← Nat.add_assoc d d 2,
                ← two_mul_p d, Nat.add_comm s (2 * d + 2), Nat.add_assoc (2 * d) 2 s, Nat.add_comm 2 s]
          have h2 := congrArg (fun x => x - 2 * d) h1
          rw [add_sub_cancel_left_p, add_sub_cancel_left_p] at h2; exact h2.symm
        rw [show d - 1 = 2 * k' + t + 1 from by rw [← hd1_eq, add_sub_cancel_p],
            show k - 1 = k' from by rw [← hk_eq, add_sub_cancel_p],
            sub_eq_of_add_eq_p hu, sub_eq_of_add_eq_p ht,
            sub_eq_of_add_eq_p (by rw [← hv, two_mul_p m, Nat.add_assoc] : m + (m + v) = r + 2 + d)]
        have hL : r * (2 * k' + t + 1) + 2 * d = d * d + k' * s + (s * (k' + t + 1) + d) := by
          rw [two_mul_p d, ← Nat.add_assoc (r * _), ← hr, add_mul_p s d,
              Nat.add_assoc (s * _) (d * _) d, show d * (2 * k' + t + 1) + d = d * d from by rw [← hd1_eq]; rfl,
              Nat.add_comm _ (d * d), two_mul_p k', Nat.add_assoc k' k' t, Nat.add_assoc k' (k' + t) 1,
              Nat.left_distrib s k', Nat.mul_comm s k', ← Nat.add_assoc (d * d), Nat.add_assoc (d * d + k' * s)]
        have hR : (m + v) * d + k' * s + u * t = d * d + k' * s + ((u + v) * d + u * t) := by
          rw [← hu, Nat.add_assoc d u v, add_mul_p d (u + v) d, Nat.add_assoc (d * d) _ (k' * s),
              Nat.add_comm ((u + v) * d) (k' * s), ← Nat.add_assoc (d * d), Nat.add_assoc (d * d + k' * s)]
        rw [hL, hR]; apply add_le_add_left_p (d * d + k' * s)
        have hd_2 : d <= 2 * (k' + t + 1) := by
          rw [← hd1_eq, Nat.left_distrib 2 (k' + t) 1, Nat.left_distrib 2 k' t]
          exact succ_le_succ_p (succ_le_succ_p (add_le_add_left_p (2 * k') (by rw [two_mul_p t]; exact Nat.le.intro rfl)))
        apply le_trans_p (by rw [add_mul_p s 2]; exact add_le_add_left_p _ hd_2 : s * (k' + t + 1) + d <= (s + 2) * _)
        rw [hs2, add_mul_p (2 * u) v, add_mul_p u v d, Nat.add_assoc (u * d) (v * d) (u * t),
            Nat.add_comm (v * d) (u * t), ← Nat.add_assoc (u * d), core_2u_eq u k' t d hd1_eq]
        apply add_le_add_left_p (u * d + u * t); apply mul_le_mul_left_p v; rw [← hd1_eq]
        exact Nat.le.step (add_le_add_right_p (add_le_add_right_p (by rw [two_mul_p]; exact Nat.le.intro rfl) t) 1)
  · intro hdk
    match exists_add_of_le_p hd1, exists_add_of_le_p hk1, exists_add_of_le_p hm with
    | ⟨d', hd'⟩, ⟨k', hk'⟩, ⟨v, hv⟩ =>
        have hd_eq : d' + 1 = d := by rw [Nat.add_comm d' 1]; exact hd'
        have hk_eq : k' + 1 = k := by rw [Nat.add_comm k' 1]; exact hk'
        have hd'_2k' : d' <= 2 * k' := by
          rw [← hd_eq, ← hk_eq, Nat.left_distrib 2 k' 1] at hdk
          exact le_of_succ_le_succ_p (le_of_succ_le_succ_p hdk)
        have h2rem : r + 2 + d <= 2 * (m + v) := by
          rw [← hv, Nat.left_distrib 2 m v, two_mul_p v]; exact add_le_add_left_p _ (Nat.le.intro rfl)
        rw [sub_eq_of_add_eq_p (by rw [← hv, two_mul_p m, Nat.add_assoc] : m + (m + v) = r + 2 + d),
            show k - 1 = k' from by rw [← hk_eq, add_sub_cancel_p],
            sub_eq_of_add_eq_p (by rw [← hd_eq, Nat.left_distrib 2 d' 1, Nat.add_comm 1] : 1 + (2 * d' + 1) = 2 * d),
            Nat.left_distrib 2 ((m + v) * d) (k' * s), ← mul_assoc_p 2 (m + v) d, ← mul_assoc_p 2 k' s]
        apply le_trans_p _ (add_le_add_p (mul_le_mul_right_p h2rem d) (mul_le_mul_right_p hd'_2k' s))
        have heq2 : r * (2 * d' + 1) + 3 * d = (r + 2 + d) * d + d' * s := by
          have hr2 : (r + 2 + d) * d = (r + 1 + d) * d + d := by
            have h1 : r + 2 + d = (r + 1 + d) + 1 := by
              rw [Nat.add_assoc r 1 d, Nat.add_comm 1 d, ← Nat.add_assoc r d 1,
                  Nat.add_assoc r 2 d, Nat.add_comm 2 d, ← Nat.add_assoc r d 2]
            rw [h1, add_mul_p _ 1 d, one_mul_p d]
          rw [show 3 * d = 2 * d + d from by change (2 + 1) * d = _; rw [add_mul_p 2 1 d, one_mul_p d],
              hr2, ← Nat.add_assoc, core_sub2_id r s d d' hr hd_eq,
              Nat.add_assoc ((r + 1 + d) * d) (d' * s) d, Nat.add_comm (d' * s) d, ← Nat.add_assoc]
        rw [heq2]; exact Nat.le.refl

theorem product_separated_all_r_convergence (r su sv du dv : Nat)
    (hsu1 : 1 <= su) (hsu : su <= r) (hsv : sv <= r)
    (hdu : r * (r - su - 1) <= du) (hdv : r * (r - sv - 1) <= dv) :
    2 * r * (2 * r + 1) <= r * (su + sv - 1) + (du + dv) + r * (2 * r + 5) /\
    4 * (2 * r + 5) = (8 * r + 4) + 16 := by
  constructor
  · have h_u : r <= su + (r - su - 1) + 1 := by
      match exists_add_of_le_p hsu with
      | ⟨0, hd⟩ => rw [sub_eq_of_add_eq_p hd, ← hd]; exact Nat.le.intro rfl
      | ⟨d' + 1, hd⟩ => rw [sub_eq_of_add_eq_p hd, add_sub_cancel_p d' 1, Nat.add_assoc, hd]; exact Nat.le.refl
    have h_v : r <= sv + (r - sv - 1) + 1 := by
      match exists_add_of_le_p hsv with
      | ⟨0, hd⟩ => rw [sub_eq_of_add_eq_p hd, ← hd]; exact Nat.le.intro rfl
      | ⟨d' + 1, hd⟩ => rw [sub_eq_of_add_eq_p hd, add_sub_cancel_p d' 1, Nat.add_assoc, hd]; exact Nat.le.refl
    have hss : (su + sv - 1) + 1 = su + sv := by
      match exists_add_of_le_p hsu1 with
      | ⟨u', hu'⟩ =>
          have h1 : 1 + (u' + sv) = su + sv := by rw [← Nat.add_assoc 1 u' sv, hu']
          rw [sub_eq_of_add_eq_p h1, Nat.add_comm (u' + sv) 1, h1]
    have h_sum : 2 * r <= (su + sv - 1) + (r - su - 1) + (r - sv - 1) + 3 := by
      have h_add := add_le_add_p h_u h_v; rw [← two_mul_p r] at h_add
      have heqR : (su + (r - su - 1) + 1) + (sv + (r - sv - 1) + 1) =
                  (su + sv - 1) + (r - su - 1) + (r - sv - 1) + 3 := by
        rw [Nat.add_assoc (su + (r - su - 1)) 1 _, Nat.add_comm 1 (sv + (r - sv - 1) + 1),
            ← Nat.add_assoc (su + (r - su - 1)) _ 1, ← Nat.add_assoc (su + (r - su - 1)) _ 1,
            Nat.add_assoc _ 1 1, Nat.add_assoc su (r - su - 1) _,
            ← Nat.add_assoc (r - su - 1) sv _, Nat.add_comm (r - su - 1) sv,
            Nat.add_assoc sv (r - su - 1) _, ← Nat.add_assoc su sv, ← Nat.add_assoc (su + sv)]
        generalize hw : su + sv - 1 = w at hss
        rw [← hss, Nat.add_assoc w 1 (r - su - 1), Nat.add_comm 1 (r - su - 1), ← Nat.add_assoc w,
            Nat.add_assoc (w + _) 1 (r - sv - 1), Nat.add_comm 1 (r - sv - 1), ← Nat.add_assoc (w + _)]
      rw [← heqR]; exact h_add
    have h_add2 : 2 * (2 * r + 1) <= (su + sv - 1) + (r - su - 1) + (r - sv - 1) + (2 * r + 5) := by
      have hstep := add_le_add_right_p h_sum (2 * r + 2)
      rw [show 2 * r + (2 * r + 2) = 2 * (2 * r + 1) from by
            rw [Nat.left_distrib 2 (2 * r) 1, two_mul_p (2 * r), Nat.add_assoc],
          Nat.add_assoc _ 3 (2 * r + 2), Nat.add_comm 3 (2 * r + 2), Nat.add_assoc (2 * r) 2 3] at hstep
      exact hstep
    have hmul := mul_le_mul_left_p r h_add2
    rw [← mul_assoc_p r 2 (2 * r + 1), Nat.mul_comm r 2] at hmul
    apply le_trans_p hmul
    rw [Nat.left_distrib r _ (2 * r + 5), Nat.left_distrib r _ (r - sv - 1),
        Nat.left_distrib r (su + sv - 1) (r - su - 1), Nat.add_assoc (r * (su + sv - 1))]
    exact add_le_add_right_p (add_le_add_left_p _ (add_le_add_p hdu hdv)) _
  · rw [Nat.left_distrib 4 (2 * r) 5, ← mul_assoc_p 4 2 r, Nat.add_assoc (8 * r) 4 16]

/-- Global rank-deficiency dominance when s >= r - delta (delta >= r - s >= 1) and fixed-t=0
    product-separated short-box crossover 2 * den + (2r + 3) * num < (4r + 2) * num <-> 2 * den < (2r - 1) * num. -/
theorem global_deficit_and_sep_fixed_t0_crossover (r s delta : Nat)
    (hs : s + 1 <= r) (hdel : r - s <= delta) :
    r * (r - s - 1) + (r - s) < delta * (r + delta) := by
  match exists_add_of_le_p hs with
  | ⟨g, hg⟩ =>
      have hrs : r - s = g + 1 := sub_eq_of_add_eq_p (by rw [Nat.add_comm g 1, ← Nat.add_assoc s 1 g, hg])
      have hrs1 : r - s - 1 = g := by rw [hrs, add_sub_cancel_p g 1]
      rw [hrs1, hrs]
      rw [hrs] at hdel
      have h1 : (g + 1) * (r + (g + 1)) <= delta * (r + delta) :=
        le_trans_p (mul_le_mul_right_p hdel (r + (g + 1))) (mul_le_mul_left_p delta (add_le_add_left_p r hdel))
      apply le_trans_p _ h1
      rw [add_mul_p g 1 (r + (g + 1)), one_mul_p, Nat.left_distrib g r (g + 1), Nat.mul_comm g r]
      change (r * g + (g + 1)) + 1 <= (r * g + g * (g + 1)) + (r + (g + 1))
      rw [Nat.add_assoc (r * g) (g + 1) 1, Nat.add_assoc (r * g) (g * (g + 1)) (r + (g + 1)),
          Nat.add_comm r (g + 1), ← Nat.add_assoc (g * (g + 1)) (g + 1) r,
          Nat.add_comm (g * (g + 1)) (g + 1), Nat.add_assoc (g + 1) (g * (g + 1)) r]
      apply add_le_add_left_p (r * g)
      apply add_le_add_left_p (g + 1)
      have hr1 : 1 <= r := by
        rw [← hg, Nat.add_assoc s 1 g, Nat.add_comm 1 g, ← Nat.add_assoc s g 1, Nat.add_comm (s + g) 1]
        exact Nat.le.intro rfl
      exact le_trans_p hr1 (by rw [Nat.add_comm (g * (g + 1)) r]; exact Nat.le.intro rfl)

end PaperXVIII.EdgeOrderingDropAndProductAllR
