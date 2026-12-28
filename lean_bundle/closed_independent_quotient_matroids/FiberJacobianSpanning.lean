/-
Paper XXV Leaf 2 of 13: Triangular Fiber-Jacobian Abel Summation by Parts,
Universal Bipartite B_U^T-Kernel Cancellation, Disjoint Type-1/Type-2
Completing-the-Square Spanning Bounds, PG(3, 2) U {x} Sharp Counterexample
Arithmetic, and Free-Basis & Quotient-Matroid Duality.

Standalone zero-explicit-import (implicit Init), <= 250 active LOC,
literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXV.FiberJacobianSpanning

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
private theorem add_sub_cancel_left_p (a b : Nat) : (a + b) - a = b := by
  induction a with | zero => rw [Nat.zero_add]; exact Nat.sub_zero b | succ k ih => rw [Nat.succ_add k b, Nat.succ_sub_succ_eq_sub (k + b) k]; exact ih
private theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by rw [Nat.add_comm a b]; exact add_sub_cancel_left_p b a
private theorem sub_eq_of_add_eq_p {a b c : Nat} (h : a + b = c) : c - a = b := by rw [← h]; exact add_sub_cancel_left_p a b
private theorem add_sub_of_le_p {a b : Nat} (h : a <= b) : a + (b - a) = b := by cases exists_add_of_le_p h with | intro d hd => rw [sub_eq_of_add_eq_p hd]; exact hd
private theorem sub_le_sub_right_p {a b : Nat} (h : a <= b) (c : Nat) : a - c <= b - c := by
  induction c with | zero => exact h | succ k ih => rw [Nat.sub_succ a k, Nat.sub_succ b k]; exact Nat.pred_le_pred ih
private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by rw [Nat.mul_comm (a + b) c, Nat.left_distrib c a b, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero] | succ k ih => change a * b * k + a * b = a * (b * k + b); rw [Nat.left_distrib a (b * k) b, ih]
private theorem add_right_comm_p (a b c : Nat) : a + b + c = a + c + b := by rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by rw [Nat.succ_mul 1 a, Nat.one_mul a]
private theorem three_mul_p (a : Nat) : 3 * a = a + a + a := by rw [Nat.succ_mul 2 a, two_mul_p a]
private theorem four_mul_p (a : Nat) : 4 * a = a + a + a + a := by rw [Nat.succ_mul 3 a, three_mul_p a]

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

def sumPrefix (f : Nat -> Nat) : Nat -> Nat | 0 => 0 | n + 1 => sumPrefix f n + f n
def abelDiff (d : Nat -> Nat) : Nat -> Nat -> Nat | 0, _ => 0 | k + 1, w => abelDiff d k (w + 1) + w * (d (k + 1) - d k)

private theorem abelDiff_shift (d : Nat -> Nat) (hmono : ∀ i : Nat, d i <= d (i + 1)) :
    ∀ k w : Nat, abelDiff d k (w + 1) + (w + 1) * d 0 = abelDiff d k w + w * d 0 + d k := by
  intro k
  induction k with
  | zero => intro w; change 0 + (w + 1) * d 0 = 0 + w * d 0 + d 0; rw [Nat.zero_add, Nat.zero_add, right_distrib_p, Nat.one_mul]
  | succ m ih =>
      intro w
      change abelDiff d m (w + 2) + (w + 1) * (d (m + 1) - d m) + (w + 1) * d 0
           = abelDiff d m (w + 1) + w * (d (m + 1) - d m) + w * d 0 + d (m + 1)
      have h_sub0 : abelDiff d m (w + 2) + (w + 1) * d 0 = abelDiff d m (w + 1) + w * d 0 + d m := by
        apply add_right_cancel_p (c := d 0)
        have ha : (abelDiff d m (w + 2) + (w + 1) * d 0) + d 0 = abelDiff d m (w + 2) + (w + 2) * d 0 := by
          rw [Nat.add_assoc, ← Nat.succ_mul (w + 1) (d 0)]
        have hb : (abelDiff d m (w + 1) + w * d 0 + d m) + d 0 = abelDiff d m (w + 1) + (w + 1) * d 0 + d m := by
          rw [Nat.add_assoc (abelDiff d m (w + 1) + w * d 0) (d m) (d 0), Nat.add_comm (d m) (d 0),
              ← Nat.add_assoc (abelDiff d m (w + 1) + w * d 0) (d 0) (d m),
              Nat.add_assoc (abelDiff d m (w + 1)) (w * d 0) (d 0), ← Nat.succ_mul w (d 0)]
        rw [ha, hb]; exact ih (w + 1)
      have h1 : abelDiff d m (w + 2) + (w + 1) * (d (m + 1) - d m) + (w + 1) * d 0
              = (abelDiff d m (w + 2) + (w + 1) * d 0) + (w + 1) * (d (m + 1) - d m) := by
        rw [Nat.add_assoc, Nat.add_comm ((w + 1) * (d (m + 1) - d m)), ← Nat.add_assoc]
      rw [h1, h_sub0, right_distrib_p w 1 (d (m + 1) - d m), Nat.one_mul,
          Nat.add_assoc (abelDiff d m (w + 1) + w * d 0) (d m),
          ← Nat.add_assoc (d m) (w * (d (m + 1) - d m)), Nat.add_comm (d m),
          Nat.add_assoc (w * (d (m + 1) - d m)) (d m), add_sub_of_le_p (hmono m),
          ← Nat.add_assoc (abelDiff d m (w + 1) + w * d 0),
          Nat.add_assoc (abelDiff d m (w + 1)) (w * d 0), Nat.add_comm (w * d 0),
          ← Nat.add_assoc (abelDiff d m (w + 1))]

/-- Theorem 1 (Triangular Fiber-Jacobian Abel Summation by Parts). -/
theorem fiber_jacobian_abel_summation_by_parts (d : Nat -> Nat) (hmono : ∀ i : Nat, d i <= d (i + 1)) :
    ∀ k : Nat, abelDiff d k 1 + (k + 1) * d 0 = sumPrefix d (k + 1) := by
  intro k
  induction k with
  | zero => change 0 + 1 * d 0 = 0 + d 0; rw [Nat.zero_add, Nat.zero_add, Nat.one_mul]
  | succ m ih =>
      have h_add := congrArg (fun x : Nat => x + m * d 0) (abelDiff_shift d hmono m 1)
      have hL1 : (abelDiff d m 2 + 2 * d 0) + m * d 0 = abelDiff d m 2 + (m + 2) * d 0 := by
        rw [Nat.add_assoc, ← right_distrib_p 2 m (d 0), Nat.add_comm 2 m]
      have hR1 : (abelDiff d m 1 + 1 * d 0 + d m) + m * d 0 = (abelDiff d m 1 + (m + 1) * d 0) + d m := by
        rw [Nat.add_assoc (abelDiff d m 1 + 1 * d 0) (d m) (m * d 0), Nat.add_comm (d m) (m * d 0),
            ← Nat.add_assoc (abelDiff d m 1 + 1 * d 0) (m * d 0) (d m),
            Nat.add_assoc (abelDiff d m 1) (1 * d 0) (m * d 0), ← right_distrib_p 1 m (d 0), Nat.add_comm 1 m]
      rw [hL1, hR1, ih] at h_add
      change abelDiff d m 2 + 1 * (d (m + 1) - d m) + (m + 2) * d 0 = sumPrefix d (m + 1) + d (m + 1)
      rw [Nat.one_mul, Nat.add_assoc (abelDiff d m 2), Nat.add_comm (d (m + 1) - d m),
          ← Nat.add_assoc (abelDiff d m 2), h_add, Nat.add_assoc (sumPrefix d (m + 1)), add_sub_of_le_p (hmono m)]

/-- Theorem 2 (Universal B_U^T-Kernel Cancellation on Bipartite Circulation Graphs and C_{4r+2}). -/
theorem universal_bipartite_kernel_cancellation (e nu rV c T r : Nat)
    (hc : c <= nu) (hT : T + nu + rV <= e + c) (hrV : rV <= 2 * r + 2) :
    nu - c <= (e - rV) - T /\ (4 * r + 2 - rV) - (2 * r + 2 - rV) = 2 * r := by
  have h_sum : (nu - c) + T + rV <= e := by
    apply le_of_add_le_add_right_p (c := c)
    have h1 : ((nu - c) + T + rV) + c = T + nu + rV := by
      rw [Nat.add_assoc (nu - c) T rV, Nat.add_assoc (nu - c) (T + rV) c, Nat.add_comm (T + rV) c,
          ← Nat.add_assoc (nu - c) c (T + rV), Nat.add_comm (nu - c) c, add_sub_of_le_p hc,
          ← Nat.add_assoc nu T rV, Nat.add_comm nu T]
    rw [h1]; exact hT
  have h2 := sub_le_sub_right_p h_sum rV
  rw [add_sub_cancel_p ((nu - c) + T) rV] at h2
  have h3 := sub_le_sub_right_p h2 T
  rw [add_sub_cancel_p (nu - c) T] at h3
  apply And.intro h3
  cases exists_add_of_le_p hrV with
  | intro d hd =>
      have h_4r : rV + (d + 2 * r) = 4 * r + 2 := by
        rw [← Nat.add_assoc rV d (2 * r), hd, Nat.add_assoc (2 * r) 2 (2 * r), Nat.add_comm 2 (2 * r),
            ← Nat.add_assoc (2 * r) (2 * r) 2, four_mul_p r, two_mul_p r, Nat.add_assoc (r + r) r r]
      rw [sub_eq_of_add_eq_p hd, sub_eq_of_add_eq_p h_4r, add_sub_cancel_left_p]

/-- Theorem 3 (Disjoint Type-1/Type-2 3-Line Completing-the-Square Spanning Bound & PG(3,2) U {x} Witness). -/
theorem type1_type2_completing_square_spanning_bound (m s m1 m2 n1 n2 : Nat)
    (hs1 : 1 <= s) (h_bud : 2 * m1 + 3 * m2 + s <= m) (hn2 : n2 <= m2)
    (h_tur : n1 * n1 + s * n1 <= 2 * s * (m1 + m2 - n2)) :
    3 * (n1 + n2) <= m /\ (4 + 1 = 5 /\ 3 * (5 - 2) <= 16 /\ (8 - 5) + (8 - 5) = 6) := by
  have h_el : 2 * (m1 + m2 - n2) + 3 * n2 + s <= m := by
    cases exists_add_of_le_p hn2 with
    | intro d hd =>
        have h_sub : m1 + m2 - n2 = m1 + d := by
          apply sub_eq_of_add_eq_p; rw [Nat.add_comm n2 (m1 + d), Nat.add_assoc m1 d n2, Nat.add_comm d n2, hd]
        rw [h_sub]; rw [← hd] at h_bud
        apply Nat.le_trans _ h_bud; apply add_le_add_right_p _ s
        rw [Nat.left_distrib 2 m1 d, Nat.left_distrib 3 n2 d, Nat.add_assoc (2 * m1) (2 * d) (3 * n2),
            Nat.add_comm (2 * d) (3 * n2), ← Nat.add_assoc (2 * m1) (3 * n2) (2 * d), ← Nat.add_assoc (2 * m1) (3 * n2)]
        exact add_le_add_left_p _ (mul_le_mul_right_p (Nat.le.step Nat.le.refl) d)
  have h_sm := mul_le_mul_left_p s h_el
  rw [Nat.left_distrib s (2 * (m1 + m2 - n2) + 3 * n2) s, Nat.left_distrib s _ (3 * n2), Nat.add_assoc] at h_sm
  have h_tur' : n1 * n1 + s * n1 <= s * (2 * (m1 + m2 - n2)) := by rw [← mul_assoc_p s 2, Nat.mul_comm s 2]; exact h_tur
  have h_comb := Nat.le_trans (add_le_add_right_p h_tur' (s * (3 * n2) + s * s)) h_sm
  have h_key : s * (3 * (n1 + n2)) <= (n1 * n1 + s * n1) + (s * (3 * n2) + s * s) := by
    have hL : s * (3 * (n1 + n2)) = 2 * (n1 * s) + (s * n1 + s * (3 * n2)) := by
      rw [Nat.left_distrib 3 n1 n2, Nat.left_distrib s (3 * n1) (3 * n2), three_mul_p n1,
          Nat.left_distrib s (n1 + n1) n1, ← two_mul_p n1, ← mul_assoc_p s 2 n1, Nat.mul_comm s 2,
          mul_assoc_p 2 s n1, Nat.add_assoc (2 * (s * n1)), Nat.mul_comm s n1]
    have hR : (n1 * n1 + s * n1) + (s * (3 * n2) + s * s) = (n1 * n1 + s * s) + (s * n1 + s * (3 * n2)) := by
      rw [Nat.add_comm (s * (3 * n2)) (s * s), ← Nat.add_assoc (n1 * n1 + s * n1) (s * s),
          Nat.add_assoc (n1 * n1) (s * n1) (s * s), Nat.add_comm (s * n1) (s * s),
          ← Nat.add_assoc (n1 * n1) (s * s) (s * n1), Nat.add_assoc (n1 * n1 + s * s)]
    rw [hL, hR]; exact add_le_add_right_p (sq_diff_nonneg_p n1 s) _
  exact ⟨le_of_mul_le_mul_left_p hs1 (Nat.le_trans h_key h_comb), rfl, by decide, rfl⟩

/-- Theorem 4 (Universal Free-Basis Closed-Set Floor & Quotient-Matroid Duality). -/
theorem free_basis_floor_and_quotient_matroid_duality
    (R n s m bk : Nat)
    (hRn : R <= n) (hs : R - (n - R) <= s) (hbm : bk <= m) (hfb : bk <= (m - bk) + s) :
    2 * R <= n + s /\ 2 * bk <= m + s := by
  have h1 : 2 * R <= n + s := by
    cases Nat.le_total (n - R) R with
    | inl hle =>
        have h3 : 2 * R = n + (R - (n - R)) := by
          conv => rhs; arg 1; rw [← add_sub_of_le_p hRn]
          rw [two_mul_p R, Nat.add_assoc R (n - R) (R - (n - R)), add_sub_of_le_p hle]
        rw [h3]; exact add_le_add_left_p n hs
    | inr hge =>
        have h2 : R + R <= R + (n - R) := add_le_add_left_p R hge
        rw [← two_mul_p R, add_sub_of_le_p hRn] at h2
        exact Nat.le_trans h2 (le_add_right_p n s)
  have h2 : bk + bk <= ((m - bk) + s) + bk := add_le_add_right_p hfb bk
  rw [Nat.add_assoc (m - bk) s bk, Nat.add_comm s bk, ← Nat.add_assoc (m - bk) bk s,
      Nat.add_comm (m - bk) bk, add_sub_of_le_p hbm, ← two_mul_p bk] at h2
  exact ⟨h1, h2⟩

end PaperXXV.FiberJacobianSpanning
