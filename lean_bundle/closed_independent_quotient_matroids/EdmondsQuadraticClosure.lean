/-
Paper XXV Leaf 5 of 13: Edmonds Matroid-Intersection All-Rank C_{4r+2}
Quadratic Filtration Closures (t = 0 and t = s1 Sum-of-Squares Endpoints,
95*r^2 Crossover Identity, and Master 31/64*r^2 All-RW Interpolation Bound).

Standalone zero-explicit-import (implicit Init), <= 250 active LOC,
literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXV.EdmondsQuadraticClosure

private theorem zero_le_p (n : Nat) : 0 <= n := by induction n with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by induction c with | zero => exact h | succ _ ih => exact succ_le_succ_p ih
private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a <= b) : c + a <= c + b := by rw [Nat.add_comm c a, Nat.add_comm c b]; exact add_le_add_right_p h c
private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := Nat.le_trans (add_le_add_right_p h1 c) (add_le_add_left_p b h2)
private theorem le_add_right_p (a b : Nat) : a <= a + b := by induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c <= b + c) : a <= b := by induction c with | zero => exact h | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)
private theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a <= c + b) : a <= b := by rw [Nat.add_comm c a, Nat.add_comm c b] at h; exact le_of_add_le_add_right_p h
private theorem add_right_cancel_p {a b c : Nat} (h : a + c = b + c) : a = b := by induction c with | zero => rw [Nat.add_zero, Nat.add_zero] at h; exact h | succ _ ih => exact ih (Nat.succ.inj h)
private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  induction c with | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact add_le_add_p ih h
private theorem mul_le_mul_right_p {a b : Nat} (h : a <= b) (c : Nat) : a * c <= b * c := by rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact mul_le_mul_left_p c h
private theorem mul_le_mul_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a * c <= b * d := Nat.le_trans (mul_le_mul_right_p h1 c) (mul_le_mul_left_p b h2)
private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : Exists (fun d : Nat => a + d = b) := by
  induction h with | refl => exact Exists.intro 0 rfl | step _ ih => cases ih with | intro d hd => exact Exists.intro (d + 1) (by rw [← Nat.add_assoc, hd])
private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by rw [Nat.mul_comm (a + b) c, Nat.left_distrib c a b, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero] | succ k ih => change a * b * k + a * b = a * (b * k + b); rw [Nat.left_distrib a (b * k) b, ih]
private theorem add_left_comm_p (a b c : Nat) : a + (b + c) = b + (a + c) := by rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]
private theorem add_right_comm_p (a b c : Nat) : a + b + c = a + c + b := by rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]
private theorem add_add_add_comm_p (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by rw [Nat.add_assoc, add_left_comm_p b c d, ← Nat.add_assoc]
private theorem mul_left_comm_p (a b c : Nat) : a * (b * c) = b * (a * c) := by rw [← mul_assoc_p, Nat.mul_comm a b, mul_assoc_p]
private theorem mul_right_comm_p (a b c : Nat) : a * b * c = a * c * b := by rw [mul_assoc_p, Nat.mul_comm b c, ← mul_assoc_p]
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by rw [Nat.succ_mul 1 a, Nat.one_mul a]
private theorem three_mul_p (a : Nat) : 3 * a = a + 2 * a := by rw [Nat.succ_mul 2 a, Nat.add_comm]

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

private theorem base_plus_ra_p (r dU s1 a : Nat) (h_sum : s1 + dU + a = r) :
    (r * r + r * s1 + dU * (r + dU)) + r * a = 2 * (r * r) + dU * dU := by
  have hrs : r * s1 + r * dU + r * a = r * r := by rw [← Nat.left_distrib r s1 dU, ← Nat.left_distrib r (s1 + dU) a, h_sum]
  rw [Nat.left_distrib dU r dU, Nat.mul_comm dU r, Nat.add_assoc (r * r) (r * s1),
      ← Nat.add_assoc (r * s1) (r * dU) (dU * dU), Nat.add_assoc (r * r) _ (r * a),
      Nat.add_assoc (r * s1 + r * dU) (dU * dU) (r * a), Nat.add_comm (dU * dU) (r * a),
      ← Nat.add_assoc (r * s1 + r * dU) (r * a), hrs, ← Nat.add_assoc (r * r), ← two_mul_p (r * r)]

private theorem concave_interp_p (r dU s1 a RW t : Nat) (h_sum : s1 + dU + a = r) (h_rt : RW + t = s1) :
    s1 * ((a + t) * (3 * a + 2 * dU + RW))
      = RW * (a * (r + 2 * a + dU)) + t * ((s1 + a) * (3 * a + 2 * dU)) + s1 * (t * RW) := by
  have hr : r + 2 * a + dU = 3 * a + 2 * dU + s1 := by
    rw [← h_sum, three_mul_p a, two_mul_p dU, Nat.add_assoc s1 dU a,
        add_right_comm_p (s1 + (dU + a)) (2 * a) dU, Nat.add_assoc s1 (dU + a) dU,
        add_right_comm_p dU a dU, Nat.add_comm (dU + dU) a, Nat.add_comm s1 (a + (dU + dU)),
        Nat.add_assoc (a + (dU + dU)) s1 (2 * a), Nat.add_comm s1 (2 * a),
        ← Nat.add_assoc (a + (dU + dU)) (2 * a) s1, add_right_comm_p a (dU + dU) (2 * a)]
  rw [hr, ← h_rt]; generalize 3 * a + 2 * dU = K
  rw [Nat.left_distrib (a + t) K RW, right_distrib_p a t RW,
      ← Nat.add_assoc ((a + t) * K) (a * RW) (t * RW), Nat.left_distrib (RW + t) _ (t * RW)]
  apply congrArg (fun x => x + (RW + t) * (t * RW))
  rw [Nat.left_distrib (RW + t), right_distrib_p RW t ((a + t) * K), right_distrib_p RW t (a * RW),
      right_distrib_p a t K, Nat.left_distrib RW (a * K) (t * K), Nat.left_distrib a K (RW + t),
      Nat.left_distrib a RW t, Nat.left_distrib RW (a * K) (a * RW + a * t),
      Nat.left_distrib RW (a * RW) (a * t), right_distrib_p (RW + t) a K, right_distrib_p RW t K,
      Nat.left_distrib t (RW * K + t * K) (a * K), Nat.left_distrib t (RW * K) (t * K)]
  have e2 : t * (a * RW) = RW * (a * t) := by
    rw [mul_left_comm_p t a RW, Nat.mul_comm a (t * RW), Nat.mul_comm t RW, mul_assoc_p RW t a, Nat.mul_comm t a]
  rw [Nat.left_distrib t (a * K) (t * K), mul_left_comm_p RW t K, e2,
      add_add_add_comm_p (RW * (a * K)) (t * (RW * K)) (t * (a * K)) (t * (t * K)),
      Nat.add_assoc (RW * (a * K)) (t * (a * K)), Nat.add_comm (t * (a * K)),
      add_right_comm_p (RW * (a * K)) _ (RW * (a * RW) + RW * (a * t))]

/-- Theorem 1 (Edmonds Filtration Regime 1 Endpoint t = 0 Sum-of-Squares for 31*r^2). -/
theorem edmonds_regime1_endpoint_t0_sos (r dU s1 a : Nat) (h_sum : s1 + dU + a = r) :
    31 * (r * r) <= 16 * (r * r + r * s1 + dU * (r + dU)) + 8 * (a * (r + 2 * a + dU)) := by
  have h_sq : 8 * (r * a) <= r * r + 16 * (a * a) := by
    have h0 := sq_diff_nonneg_p r (4 * a)
    rw [mul_left_comm_p r 4 a, ← mul_assoc_p 2 4, ← mul_assoc_p (4 * a) 4 a, mul_right_comm_p 4 a 4, mul_assoc_p 16 a a] at h0
    exact h0
  have h_base16 : 16 * (r * r + r * s1 + dU * (r + dU)) + 16 * (r * a) = 32 * (r * r) + 16 * (dU * dU) := by
    rw [← Nat.left_distrib 16, base_plus_ra_p r dU s1 a h_sum, Nat.left_distrib 16, ← mul_assoc_p 16 2]
  apply le_of_add_le_add_right_p (c := 8 * (r * a))
  have h_step : 31 * (r * r) + 8 * (r * a) <= 32 * (r * r) + 16 * (a * a) := by
    rw [Nat.succ_mul 31 (r * r), Nat.add_assoc]; exact add_le_add_left_p _ h_sq
  have h_id : 16 * (r * r + r * s1 + dU * (r + dU)) + 8 * (a * (r + 2 * a + dU)) + 8 * (r * a)
      = (32 * (r * r) + 16 * (a * a)) + (16 * (dU * dU) + 8 * (a * dU)) := by
    rw [Nat.left_distrib a (r + 2 * a) dU, Nat.left_distrib a r (2 * a),
        Nat.left_distrib 8 (a * r + a * (2 * a)) (a * dU), Nat.left_distrib 8 (a * r) (a * (2 * a)),
        mul_left_comm_p a 2 a, ← mul_assoc_p 8 2 (a * a), Nat.mul_comm a r,
        Nat.add_assoc (8 * (r * a)) (16 * (a * a)) (8 * (a * dU)),
        ← Nat.add_assoc (16 * (r * r + r * s1 + dU * (r + dU))) (8 * (r * a)),
        add_right_comm_p _ (16 * (a * a) + 8 * (a * dU)) (8 * (r * a)),
        Nat.add_assoc (16 * (r * r + r * s1 + dU * (r + dU))) (8 * (r * a)) (8 * (r * a)),
        ← right_distrib_p 8 8 (r * a), h_base16, add_add_add_comm_p]
  rw [h_id]; exact Nat.le_trans h_step (le_add_right_p _ _)

/-- Theorem 2 (Edmonds Filtration Regime 1 Endpoint t = s1 Exact Bound >= 32*r^2). -/
theorem edmonds_regime1_endpoint_ts1_sos (r dU s1 a : Nat) (h_sum : s1 + dU + a = r) :
    32 * (r * r) <= 16 * (r * r + r * s1 + dU * (r + dU)) + 8 * ((s1 + a) * (3 * a + 2 * dU)) := by
  have h_u : (s1 + a) + dU = r := by rw [add_right_comm_p s1 a dU]; exact h_sum
  have h_base16 : 16 * (r * r + r * s1 + dU * (r + dU)) + 16 * (r * a) = 32 * (r * r) + 16 * (dU * dU) := by
    rw [← Nat.left_distrib 16, base_plus_ra_p r dU s1 a h_sum, Nat.left_distrib 16, ← mul_assoc_p 16 2]
  have h_id : 16 * (r * r + r * s1 + dU * (r + dU)) + 8 * ((s1 + a) * (3 * a + 2 * dU)) + 16 * (r * a)
      = 32 * (r * r) + (8 * ((s1 + a) * a) + 16 * (dU * (s1 + dU))) + 16 * (r * a) := by
    rw [add_right_comm_p _ (8 * ((s1 + a) * (3 * a + 2 * dU))) (16 * (r * a)), h_base16,
        Nat.left_distrib (s1 + a) (3 * a) (2 * dU), Nat.left_distrib 8,
        mul_left_comm_p (s1 + a) 3 a, ← mul_assoc_p 8 3, mul_left_comm_p (s1 + a) 2 dU, ← mul_assoc_p 8 2]
    have h24 : 24 * ((s1 + a) * a) = 16 * ((s1 + a) * a) + 8 * ((s1 + a) * a) := by rw [← right_distrib_p 16 8]
    have h16u : 16 * ((s1 + a) * dU) = 16 * (dU * s1) + 16 * (dU * a) := by
      rw [right_distrib_p s1 a dU, Nat.left_distrib 16, Nat.mul_comm s1 dU, Nat.mul_comm a dU]
    have h16ra : 16 * (r * a) = 16 * ((s1 + a) * a) + 16 * (dU * a) := by rw [← h_u, right_distrib_p (s1 + a) dU a, Nat.left_distrib 16]
    have h16dU : 16 * (dU * (s1 + dU)) = 16 * (dU * s1) + 16 * (dU * dU) := by rw [Nat.left_distrib dU s1 dU, Nat.left_distrib 16]
    rw [h24, h16u, h16ra, h16dU, Nat.add_assoc (32 * (r * r)) (16 * (dU * dU)),
        Nat.add_assoc (32 * (r * r)) (8 * ((s1 + a) * a) + (16 * (dU * s1) + 16 * (dU * dU)))]
    apply congrArg (fun x => 32 * (r * r) + x)
    rw [Nat.add_comm (16 * ((s1 + a) * a)) (8 * ((s1 + a) * a)),
        add_add_add_comm_p (8 * ((s1 + a) * a)) (16 * ((s1 + a) * a)),
        ← Nat.add_assoc (16 * (dU * dU)) (8 * ((s1 + a) * a) + 16 * (dU * s1)),
        Nat.add_comm (16 * (dU * dU)) (8 * ((s1 + a) * a) + 16 * (dU * s1)),
        Nat.add_assoc (8 * ((s1 + a) * a)) (16 * (dU * s1)) (16 * (dU * dU))]
  rw [add_right_cancel_p h_id]; exact le_add_right_p _ _

/-- Theorem 3 (Edmonds Filtration Crossover Identity >= 95*r^2 > 3 * 31*r^2). -/
theorem edmonds_crossover_95_r2_sos (r dU s1 a RW : Nat) (h_sum : s1 + dU + a = r) :
    95 * (r * r) <= 48 * (r * r + r * s1 + dU * (r + dU)) + 16 * ((s1 + a) * (3 * a + 2 * dU + RW)) := by
  have h_u : (s1 + a) + dU = r := by rw [add_right_comm_p s1 a dU]; exact h_sum
  have h_sq : 16 * (r * dU) <= r * r + 64 * (dU * dU) := by
    have h0 := sq_diff_nonneg_p r (8 * dU)
    rw [mul_left_comm_p r 8 dU, ← mul_assoc_p 2 8, ← mul_assoc_p (8 * dU) 8 dU, mul_right_comm_p 8 dU 8, mul_assoc_p 64 dU dU] at h0; exact h0
  have h_dropRW : 48 * (r * r + r * s1 + dU * (r + dU)) + 16 * ((s1 + a) * (3 * a + 2 * dU))
      <= 48 * (r * r + r * s1 + dU * (r + dU)) + 16 * ((s1 + a) * (3 * a + 2 * dU + RW)) := by
    rw [Nat.left_distrib (s1 + a) _ RW, Nat.left_distrib 16, ← Nat.add_assoc]; exact le_add_right_p _ _
  have h_base48 : 48 * (r * r + r * s1 + dU * (r + dU)) + 48 * (r * a) = 96 * (r * r) + 48 * (dU * dU) := by
    rw [← Nat.left_distrib 48, base_plus_ra_p r dU s1 a h_sum, Nat.left_distrib 48, ← mul_assoc_p 48 2]
  have h_core_add : 48 * (r * r + r * s1 + dU * (r + dU)) + 16 * ((s1 + a) * (3 * a + 2 * dU)) + 16 * (r * dU) + 48 * (r * a)
      = (96 * (r * r) + 64 * (dU * dU) + 48 * (s1 * dU)) + 48 * (r * a) := by
    rw [add_right_comm_p _ (16 * (r * dU)) (48 * (r * a)), add_right_comm_p _ (16 * ((s1 + a) * (3 * a + 2 * dU))) (48 * (r * a)),
        h_base48, Nat.left_distrib (s1 + a) (3 * a) (2 * dU), Nat.left_distrib 16,
        mul_left_comm_p (s1 + a) 3 a, ← mul_assoc_p 16 3, mul_left_comm_p (s1 + a) 2 dU, ← mul_assoc_p 16 2]
    have h16rdU : 16 * (r * dU) = 16 * ((s1 + a) * dU) + 16 * (dU * dU) := by rw [← h_u, right_distrib_p, Nat.left_distrib 16]
    have h48ra : 48 * (r * a) = 48 * ((s1 + a) * a) + 48 * (dU * a) := by rw [← h_u, right_distrib_p, Nat.left_distrib 48]
    have h48udU : 32 * ((s1 + a) * dU) + 16 * ((s1 + a) * dU) = 48 * (s1 * dU) + 48 * (dU * a) := by
      rw [← right_distrib_p 32 16, right_distrib_p s1 a dU, Nat.left_distrib 48, Nat.mul_comm a dU]
    rw [h16rdU, h48ra, Nat.add_assoc (96 * (r * r)) (48 * (dU * dU)),
        Nat.add_assoc (96 * (r * r)) (48 * (dU * dU) + _), Nat.add_assoc (96 * (r * r)) (64 * (dU * dU)),
        Nat.add_assoc (96 * (r * r)) (64 * (dU * dU) + 48 * (s1 * dU))]
    apply congrArg (fun x => 96 * (r * r) + x)
    rw [Nat.add_assoc (48 * (dU * dU)), Nat.add_assoc (48 * ((s1 + a) * a)),
        ← Nat.add_assoc (32 * ((s1 + a) * dU)) (16 * ((s1 + a) * dU)) (16 * (dU * dU)), h48udU,
        Nat.add_comm (48 * (s1 * dU) + 48 * (dU * a)) (16 * (dU * dU)),
        add_left_comm_p (48 * ((s1 + a) * a)) (16 * (dU * dU)), ← Nat.add_assoc (48 * (dU * dU)) (16 * (dU * dU)),
        ← right_distrib_p 48 16 (dU * dU), add_left_comm_p (48 * ((s1 + a) * a)) (48 * (s1 * dU)),
        Nat.add_assoc (64 * (dU * dU)) (48 * (s1 * dU))]
  have h_step : 95 * (r * r) + 16 * (r * dU) <= 96 * (r * r) + 64 * (dU * dU) := by
    rw [Nat.succ_mul 95 (r * r), Nat.add_assoc]; exact add_le_add_left_p _ h_sq
  have h_noRW : 95 * (r * r) <= 48 * (r * r + r * s1 + dU * (r + dU)) + 16 * ((s1 + a) * (3 * a + 2 * dU)) := by
    apply le_of_add_le_add_right_p (c := 16 * (r * dU))
    rw [add_right_cancel_p h_core_add]; exact Nat.le_trans h_step (le_add_right_p _ _)
  exact Nat.le_trans h_noRW h_dropRW

/-- Theorem 4 (All-Rank Regime 1 Master Bound >= 31*r^2 for All RW + t = s1). -/
theorem edmonds_regime1_all_RW_31_r2
    (r dU s1 a RW t : Nat) (h_sum : s1 + dU + a = r) (h_rt : RW + t = s1) :
    31 * (r * r) <= 16 * (r * r + r * s1 + dU * (r + dU)) + 8 * ((a + t) * (3 * a + 2 * dU + RW)) := by
  cases s1 with
  | zero =>
      have hRW0 : RW = 0 := Nat.eq_zero_of_le_zero (by rw [← h_rt]; exact le_add_right_p RW t)
      have ht0 : t = 0 := by rw [hRW0, Nat.zero_add] at h_rt; exact h_rt
      rw [hRW0, ht0, Nat.add_zero, Nat.add_zero]
      have heq : 3 * a + 2 * dU = r + 2 * a + dU := by
        rw [← h_sum, Nat.zero_add, three_mul_p a, two_mul_p dU, add_right_comm_p a (2 * a) (dU + dU),
            add_right_comm_p a (dU + dU) (2 * a), ← Nat.add_assoc (a + 2 * a) dU dU,
            Nat.add_comm (a + 2 * a) dU, ← Nat.add_assoc dU a (2 * a)]
      rw [heq]; exact edmonds_regime1_endpoint_t0_sos r dU 0 a h_sum
  | succ s1' =>
      have h_e0 := edmonds_regime1_endpoint_t0_sos r dU (s1' + 1) a h_sum
      have h_e1 := Nat.le_trans (mul_le_mul_right_p (by decide : 31 <= 32) (r * r))
                     (edmonds_regime1_endpoint_ts1_sos r dU (s1' + 1) a h_sum)
      have h_comb : (s1' + 1) * (31 * (r * r))
          <= RW * (16 * (r * r + r * (s1' + 1) + dU * (r + dU)) + 8 * (a * (r + 2 * a + dU)))
             + t * (16 * (r * r + r * (s1' + 1) + dU * (r + dU)) + 8 * (((s1' + 1) + a) * (3 * a + 2 * dU))) := by
        have hSm : (s1' + 1) * (31 * (r * r)) = RW * (31 * (r * r)) + t * (31 * (r * r)) := by
          rw [← h_rt, right_distrib_p RW t]
        rw [hSm]; exact add_le_add_p (mul_le_mul_left_p RW h_e0) (mul_le_mul_left_p t h_e1)
      have h_id : (s1' + 1) * (16 * (r * r + r * (s1' + 1) + dU * (r + dU)) + 8 * ((a + t) * (3 * a + 2 * dU + RW)))
          = RW * (16 * (r * r + r * (s1' + 1) + dU * (r + dU)) + 8 * (a * (r + 2 * a + dU)))
            + t * (16 * (r * r + r * (s1' + 1) + dU * (r + dU)) + 8 * (((s1' + 1) + a) * (3 * a + 2 * dU)))
            + 8 * ((s1' + 1) * (t * RW)) := by
        rw [Nat.left_distrib (s1' + 1), mul_left_comm_p (s1' + 1) 8,
            concave_interp_p r dU (s1' + 1) a RW t h_sum h_rt,
            Nat.left_distrib 8 _ ((s1' + 1) * (t * RW)), Nat.left_distrib 8]
        have h_base : (s1' + 1) * (16 * (r * r + r * (s1' + 1) + dU * (r + dU)))
            = RW * (16 * (r * r + r * (s1' + 1) + dU * (r + dU))) + t * (16 * (r * r + r * (s1' + 1) + dU * (r + dU))) := by
          rw [← h_rt, right_distrib_p RW t]
        rw [h_base, Nat.left_distrib RW, Nat.left_distrib t, mul_left_comm_p RW 8, mul_left_comm_p t 8,
            ← Nat.add_assoc (RW * _ + t * _), add_add_add_comm_p]
      apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p s1'))
      rw [h_id]; exact Nat.le_trans h_comb (le_add_right_p _ _)

end PaperXXV.EdmondsQuadraticClosure
