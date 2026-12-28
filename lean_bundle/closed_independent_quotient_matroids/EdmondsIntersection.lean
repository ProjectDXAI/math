/-
Paper XXV Leaf 4 of 13: Degree-<=1 Graph Decomposition, Edmonds Matroid-Intersection
Peeling Against Low-Rank Circuit Conflict Partition Matroids, Two-Line Auxiliary
Variable Elimination, and Zero-Calculus Concave Interpolation Polynomial Identity.

Standalone zero-explicit-import (implicit Init), <= 250 active LOC,
literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXV.EdmondsIntersection

private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by induction c with | zero => exact h | succ _ ih => exact succ_le_succ_p ih
private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a <= b) : c + a <= c + b := by rw [Nat.add_comm c a, Nat.add_comm c b]; exact add_le_add_right_p h c
private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := Nat.le_trans (add_le_add_right_p h1 c) (add_le_add_left_p b h2)
private theorem le_add_right_p (a b : Nat) : a <= a + b := by induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c <= b + c) : a <= b := by induction c with | zero => exact h | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)
private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  induction c with | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact add_le_add_p ih h
private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : Exists (fun d : Nat => a + d = b) := by
  induction h with | refl => exact Exists.intro 0 rfl | step _ ih => cases ih with | intro d hd => exact Exists.intro (d + 1) (by rw [← Nat.add_assoc, hd])
private theorem add_sub_cancel_left_p (a b : Nat) : (a + b) - a = b := by
  induction a with | zero => rw [Nat.zero_add]; exact Nat.sub_zero b | succ k ih => rw [Nat.succ_add k b, Nat.succ_sub_succ_eq_sub (k + b) k]; exact ih
private theorem sub_eq_of_add_eq_p {a b c : Nat} (h : a + b = c) : c - a = b := by rw [← h]; exact add_sub_cancel_left_p a b
private theorem add_sub_of_le_p {a b : Nat} (h : a <= b) : a + (b - a) = b := by cases exists_add_of_le_p h with | intro d hd => rw [sub_eq_of_add_eq_p hd]; exact hd
private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by rw [Nat.mul_comm (a + b) c, Nat.left_distrib c a b, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero] | succ k ih => change a * b * k + a * b = a * (b * k + b); rw [Nat.left_distrib a (b * k) b, ih]
private theorem add_left_comm_p (a b c : Nat) : a + (b + c) = b + (a + c) := by rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]
private theorem add_right_comm_p (a b c : Nat) : a + b + c = a + c + b := by rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]
private theorem add_add_add_comm_p (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by rw [Nat.add_assoc, add_left_comm_p b c d, ← Nat.add_assoc]
private theorem mul_left_comm_p (a b c : Nat) : a * (b * c) = b * (a * c) := by rw [← mul_assoc_p, Nat.mul_comm a b, mul_assoc_p]
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by rw [Nat.succ_mul 1 a, Nat.one_mul a]
private theorem three_mul_p (a : Nat) : 3 * a = a + 2 * a := by rw [Nat.succ_mul 2 a, Nat.add_comm]

/-- Theorem 1 (Degree-<=1 Greedy Deletion Step & Matching Base Case). -/
theorem deg_le_one_greedy_deletion_step
    (z p e_rem deg n0 e : Nat) (h_deg : 2 <= deg) (h_ih : 2 * z + p <= e_rem) (h_pe : p <= e) :
    2 * (z + 1) + p <= e_rem + deg /\ 2 * 0 + p <= e /\ 0 + n0 + 2 * p = n0 + 2 * p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.left_distrib 2 z 1, Nat.mul_one, add_right_comm_p (2 * z) 2 p]; exact add_le_add_p h_ih h_deg
  · rw [Nat.mul_zero, Nat.zero_add]; exact h_pe
  · rw [Nat.zero_add]

/-- Theorem 2 (Edmonds Matroid-Intersection Peeling Quotient-Rank Bound). -/
theorem edmonds_intersection_peeling_rank_bound
    (m d2L N z n0 p Wsz u0 u2 RW b : Nat)
    (hm : m = d2L + N) (hN : N = z + n0 + 2 * p) (hW : Wsz + u0 + 2 * u2 = n0 + 2 * p)
    (hRW : RW <= Wsz) (hb : b + d2L + (Wsz - RW) <= m) :
    b <= z + u0 + 2 * u2 + RW := by
  have h1 : b + d2L + (Wsz - RW) + RW <= m + RW := add_le_add_right_p hb RW
  rw [Nat.add_assoc (b + d2L) (Wsz - RW) RW, Nat.add_comm (Wsz - RW) RW,
      add_sub_of_le_p hRW, Nat.add_assoc b d2L Wsz] at h1
  have h_rhs : m + RW = (z + u0 + 2 * u2 + RW) + (d2L + Wsz) := by
    rw [hm, hN, Nat.add_assoc z n0 (2 * p), ← hW, Nat.add_assoc Wsz u0 (2 * u2),
        add_left_comm_p z Wsz (u0 + 2 * u2), ← Nat.add_assoc d2L Wsz,
        Nat.add_assoc (d2L + Wsz) (z + (u0 + 2 * u2)) RW,
        Nat.add_comm (d2L + Wsz) (z + (u0 + 2 * u2) + RW), ← Nat.add_assoc z u0 (2 * u2)]
  rw [h_rhs] at h1; exact le_of_add_le_add_right_p h1

/-- Theorem 3 (Two-Line Edmonds Auxiliary-Variable Elimination: 2*b + RW <= d2L + 3*seff). -/
theorem edmonds_intersection_two_line_elimination
    (b z p u0 u2 RW d2L seff : Nat)
    (hb : b <= z + u0 + 2 * u2 + RW) (h_ed : RW + u0 + u2 <= seff)
    (h_u2p : u2 <= p) (h_deg1 : 2 * z + p <= d2L) :
    2 * b + RW <= d2L + 3 * seff := by
  have h_add : 2 * b + RW <= 2 * (z + u0 + 2 * u2 + RW) + RW := add_le_add_right_p (mul_le_mul_left_p 2 hb) RW
  have h_id : 2 * (z + u0 + 2 * u2 + RW) + RW = (2 * z + u2) + 2 * (RW + u0 + u2) + (RW + u2) := by
    rw [Nat.left_distrib 2 (z + u0 + 2 * u2) RW, Nat.left_distrib 2 (z + u0) (2 * u2),
        Nat.left_distrib 2 z u0, Nat.left_distrib 2 (RW + u0) u2, Nat.left_distrib 2 RW u0]
    have h4 : 2 * (2 * u2) = 2 * u2 + (u2 + u2) := by rw [two_mul_p (2 * u2), two_mul_p u2]
    rw [h4, Nat.add_assoc (2 * z) (2 * u0), ← Nat.add_assoc (2 * u0) (2 * u2) (u2 + u2),
        Nat.add_assoc (2 * z) _ (2 * RW), add_right_comm_p (2 * u0 + 2 * u2) (u2 + u2) (2 * RW),
        Nat.add_comm (2 * u0 + 2 * u2) (2 * RW), ← Nat.add_assoc (2 * RW) (2 * u0) (2 * u2),
        Nat.add_assoc (2 * z) _ RW, Nat.add_assoc (2 * RW + 2 * u0 + 2 * u2) (u2 + u2) RW,
        Nat.add_comm (u2 + u2) RW, ← Nat.add_assoc RW u2 u2, Nat.add_comm (RW + u2) u2,
        ← Nat.add_assoc (2 * RW + 2 * u0 + 2 * u2) u2 (RW + u2),
        ← Nat.add_assoc (2 * z) _ (RW + u2), ← Nat.add_assoc (2 * z) _ u2,
        add_right_comm_p (2 * z) _ u2]
  have h_t1 : 2 * z + u2 <= d2L := Nat.le_trans (add_le_add_left_p (2 * z) h_u2p) h_deg1
  have h_t3 : RW + u2 <= seff := Nat.le_trans (add_le_add_right_p (le_add_right_p RW u0) u2) h_ed
  have h_sum := add_le_add_p (add_le_add_p h_t1 (mul_le_mul_left_p 2 h_ed)) h_t3
  rw [h_id] at h_add; rw [Nat.add_assoc d2L (2 * seff) seff, ← Nat.succ_mul 2 seff] at h_sum
  exact Nat.le_trans h_add h_sum

/-- Theorem 4 (Zero-Calculus Concave Interpolation Polynomial Identity). -/
theorem edmonds_concave_interpolation_identity
    (r dU s1 a RW t : Nat) (h_sum : s1 + dU + a = r) (h_rt : RW + t = s1) :
    s1 * ((a + t) * (3 * a + 2 * dU + RW))
      = RW * (a * (r + 2 * a + dU)) + t * ((s1 + a) * (3 * a + 2 * dU)) + s1 * (t * RW) := by
  have hr : r + 2 * a + dU = 3 * a + 2 * dU + s1 := by
    rw [← h_sum, three_mul_p a, two_mul_p dU, Nat.add_assoc s1 dU a,
        add_right_comm_p (s1 + (dU + a)) (2 * a) dU, Nat.add_assoc s1 (dU + a) dU,
        add_right_comm_p dU a dU, Nat.add_comm (dU + dU) a, Nat.add_comm s1 (a + (dU + dU)),
        Nat.add_assoc (a + (dU + dU)) s1 (2 * a), Nat.add_comm s1 (2 * a),
        ← Nat.add_assoc (a + (dU + dU)) (2 * a) s1, add_right_comm_p a (dU + dU) (2 * a)]
  rw [hr, ← h_rt]
  generalize 3 * a + 2 * dU = K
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

end PaperXXV.EdmondsIntersection
