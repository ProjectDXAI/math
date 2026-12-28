/-
Paper XXV Leaf 1 of 13: Closed-Independent Contraction-Hitting Arithmetic,
Exponential Matroid Ground-Set Doubling, Sparse-Paving Static-vs-Dynamic
Dichotomy, Simple-Contraction Submodularity, and Repaired Inductive All-Rank
Ordering-Drop Arithmetic.

Standalone zero-explicit-import (implicit Init), <= 250 active LOC,
literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXV.MatroidContraction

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
private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : Exists (fun d : Nat => a + d = b) := by
  induction h with | refl => exact Exists.intro 0 rfl | step _ ih => cases ih with | intro d hd => exact Exists.intro (d + 1) (by rw [← Nat.add_assoc, hd])
private theorem add_sub_cancel_left_p (a b : Nat) : (a + b) - a = b := by
  induction a with | zero => rw [Nat.zero_add]; exact Nat.sub_zero b | succ k ih => rw [Nat.succ_add k b, Nat.succ_sub_succ_eq_sub (k + b) k]; exact ih
private theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by rw [Nat.add_comm a b]; exact add_sub_cancel_left_p b a
private theorem sub_eq_of_add_eq_p {a b c : Nat} (h : a + b = c) : c - a = b := by rw [← h]; exact add_sub_cancel_left_p a b
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by rw [Nat.succ_mul 1 a, Nat.one_mul a]
private theorem add_mul_p (a b c : Nat) : (a + b) * c = a * c + b * c := by rw [Nat.mul_comm (a + b) c, Nat.left_distrib c a b, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem add_right_comm_p (a b c : Nat) : a + b + c = a + c + b := by rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]
private theorem add_left_comm_p (a b c : Nat) : a + (b + c) = b + (a + c) := by rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]
private theorem mul_assoc_p (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with | zero => rfl | succ n ih => change (a * b) * n + (a * b) = a * (b * n + b); rw [Nat.left_distrib a (b * n) b, ← ih]

def pow2Nat : Nat -> Nat | 0 => 1 | n + 1 => 2 * pow2Nat n
def sumUpto (f : Nat -> Nat) : Nat -> Nat | 0 => 0 | n + 1 => sumUpto f n + f n

/-- Theorem 1 (Contraction-Hitting Duality): For a closed independent k-set J in si(M / I)
    and a hitting set of size h <= s for F_J, maximality (s - h) + k <= s forces k <= h <= s. -/
theorem contraction_hitting_duality (s h k : Nat)
    (hhs : h <= s) (hmax : (s - h) + k <= s) :
    k <= h /\ k <= s := by
  cases exists_add_of_le_p hhs with
  | intro d hd =>
      rw [sub_eq_of_add_eq_p hd, ← hd, Nat.add_comm h d] at hmax
      have hkh : k <= h := le_of_add_le_add_left_p hmax
      exact And.intro hkh (Nat.le_trans hkh hhs)

/-- Theorem 2 (Universal Hitting-Complement Double Counting for Nonempty Set Families). -/
theorem universal_hitting_complement_bound (s k : Nat) (bar_d : Nat -> Nat)
    (hmin : ∀ i : Nat, i < s -> k - 1 <= bar_d i) :
    s * (k - 1) <= sumUpto bar_d s := by
  induction s with
  | zero => rw [Nat.zero_mul]; exact Nat.le.refl
  | succ s' ih =>
      have hprev : s' * (k - 1) <= sumUpto bar_d s' := ih (fun i hi => hmin i (Nat.le.step hi))
      have hlast : k - 1 <= bar_d s' := hmin s' Nat.le.refl
      change (s' + 1) * (k - 1) <= sumUpto bar_d s' + bar_d s'
      rw [add_mul_p s' 1 (k - 1), Nat.one_mul (k - 1)]
      exact add_le_add_p hprev hlast

/-- Theorem 3 (Line-Closure Exponential Ground-Set Doubling): sz(t+1) >= 2*sz(t) + 1 => sz(t) + 1 >= 2^t. -/
theorem line_closure_exponential_doubling (sz : Nat -> Nat)
    (h1 : 1 <= sz 1)
    (hstep : ∀ t : Nat, 1 <= t -> 2 * sz t + 1 <= sz (t + 1)) :
    ∀ t : Nat, 1 <= t -> pow2Nat t <= sz t + 1 := by
  intro t ht
  induction t with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 ht)
  | succ t' ih =>
      cases t' with
      | zero => change 2 * 1 <= sz 1 + 1; exact succ_le_succ_p h1
      | succ t'' =>
          have hprev : pow2Nat (t'' + 1) <= sz (t'' + 1) + 1 := ih (succ_le_succ_p (zero_le_p t''))
          have hmul : 2 * pow2Nat (t'' + 1) <= 2 * (sz (t'' + 1) + 1) := mul_le_mul_left_p 2 hprev
          have h2 : 2 * (sz (t'' + 1) + 1) = (2 * sz (t'' + 1) + 1) + 1 := Nat.left_distrib 2 (sz (t'' + 1)) 1
          have hnxt := hstep (t'' + 1) (succ_le_succ_p (zero_le_p t''))
          change 2 * pow2Nat (t'' + 1) <= sz (t'' + 2) + 1
          exact Nat.le_trans hmul (by rw [h2]; exact succ_le_succ_p hnxt)

/-- Theorem 4 (Sparse-Paving Static-Basis vs. Dynamic-Prefix Dichotomy at r = 4, 5 and Greedy Floor). -/
theorem sparse_paving_static_vs_dynamic_dichotomy (r q : Nat) (hq : r <= 2 * q + 1) :
    11 * 5 * 4 < 2 * (126 - 11)
    /\ 2 * (35 * 6 * 5) < 5 * (462 - 35)
    /\ 2 * 690 < 2339
    /\ 5 * 2135 < 2 * 9497
    /\ r < 2 * (1 + q) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [Nat.left_distrib 2 1 q]
  change r + 1 <= 2 + 2 * q
  rw [Nat.add_comm 2 (2 * q)]
  exact succ_le_succ_p hq

/-- Theorem 5 (Simple-Contraction Rank Submodularity): Core step for d_cl(si(M / X)) <= d_cl(M). -/
theorem simple_contraction_rank_submodularity
    (rX kJ rUJ rk0 rk1 : Nat)
    (h_ind : rUJ = rX + kJ)
    (h_sub0 : rUJ + rk0 <= rX + kJ)
    (h_sub1 : rUJ + rk1 <= (rX + 1) + kJ) :
    rk0 = 0 /\ rk1 <= 1 := by
  rw [h_ind] at h_sub0 h_sub1
  have hrk0 : rk0 = 0 := by
    have h0 : (rX + kJ) + rk0 <= (rX + kJ) + 0 := by rw [Nat.add_zero]; exact h_sub0
    exact Nat.eq_zero_of_le_zero (le_of_add_le_add_left_p h0)
  have hrk1 : rk1 <= 1 := by
    have hr : (rX + 1) + kJ = (rX + kJ) + 1 := by
      rw [Nat.add_assoc rX 1 kJ, Nat.add_comm 1 kJ, ← Nat.add_assoc rX kJ 1]
    rw [hr] at h_sub1
    exact le_of_add_le_add_left_p h_sub1
  exact ⟨hrk0, hrk1⟩

/-- Theorem 6 (Inductive Ordering Cost Lemma Step): For D' = D - k, 2*m' <= m - k, k <= D,
    nullity halves 2*(m' - D') <= m - D and lifted ordering cost stays <= (2*k + 1)*(m - D). -/
theorem inductive_ordering_cost_step (D m k m' : Nat)
    (hkD : k <= D) (hDm : D <= m) (hD'm' : D - k <= m') (hm' : 2 * m' <= m - k) :
    2 * (m' - (D - k)) <= m - D /\
    (k + 1) * (m - D) + 2 * k * (m' - (D - k)) <= (2 * k + 1) * (m - D) := by
  cases exists_add_of_le_p hkD with
  | intro D' hD' =>
      have hsubD : D - k = D' := sub_eq_of_add_eq_p hD'
      rw [hsubD] at hD'm' ⊢
      cases exists_add_of_le_p hDm with
      | intro nul hnul =>
          have hsub_nul : m - D = nul := sub_eq_of_add_eq_p hnul
          cases exists_add_of_le_p hD'm' with
          | intro nul' hnul' =>
              have hsub_nul' : m' - D' = nul' := sub_eq_of_add_eq_p hnul'
              have hmk : m - k = D' + nul := by
                apply sub_eq_of_add_eq_p
                rw [← Nat.add_assoc k D' nul, hD', hnul]
              rw [hsub_nul, hsub_nul']
              have h2nul' : 2 * nul' <= nul := by
                have h1 : 2 * D' + 2 * nul' <= D' + nul := by
                  rw [← Nat.left_distrib 2 D' nul', hnul', ← hmk]; exact hm'
                have h2 : D' + (D' + 2 * nul') <= D' + nul := by
                  rw [← Nat.add_assoc D' D' (2 * nul'), ← two_mul_p D']; exact h1
                exact Nat.le_trans (le_add_right_p (2 * nul') D' |> fun x => by rw [Nat.add_comm] at x; exact x) (le_of_add_le_add_left_p h2)
              have hcost : (k + 1) * nul + 2 * k * nul' <= (2 * k + 1) * nul := by
                have hmul := mul_le_mul_left_p k h2nul'
                rw [← mul_assoc_p k 2 nul', Nat.mul_comm k 2] at hmul
                have hstep := add_le_add_left_p ((k + 1) * nul) hmul
                have heq : (k + 1) * nul + k * nul = (2 * k + 1) * nul := by
                  rw [← add_mul_p (k + 1) k nul, add_right_comm_p k 1 k, ← two_mul_p k]
                rw [heq] at hstep; exact hstep
              exact ⟨h2nul', hcost⟩

/-- Theorem 7 (Repaired All-Rank Ordering Drop: Full n = 2*r + 1 Target).
    With r = s + d, w <= 2*k, w <= d, 1 <= k, and 2*(m - D) <= s + 2*delta - 1,
    the coupled ordering bound 2*((r + delta)*d + (k - 1)*s) >= 2*(r*(d - 1) + d) + w*(s + 2*delta - 1). -/
theorem ordering_drop_full_2r1_repaired (s d delta k w : Nat)
    (hd1 : 1 <= d) (hk1 : 1 <= k) (hwk : w <= 2 * k) (hwd : w <= d) :
    2 * ((s + d) * (d - 1) + d) + w * (s + 2 * delta) <=
      2 * ((s + d + delta) * d + (k - 1) * s) + w := by
  cases exists_add_of_le_p hd1 with
  | intro d' hd' =>
      have hd_eq : d' + 1 = d := by rw [Nat.add_comm d' 1]; exact hd'
      cases exists_add_of_le_p hk1 with
      | intro k' hk' =>
          have hk_eq : k' + 1 = k := by rw [Nat.add_comm k' 1]; exact hk'
          have hsub_d1 : d - 1 = d' := by rw [← hd_eq]; exact add_sub_cancel_p d' 1
          have hsub_k1 : k - 1 = k' := by rw [← hk_eq]; exact add_sub_cancel_p k' 1
          rw [hsub_d1, hsub_k1]
          have hL2 : 2 * ((s + d) * d' + d) + 2 * s = 2 * ((s + d) * d) := by
            rw [← Nat.left_distrib 2 ((s + d) * d' + d) s, Nat.add_assoc ((s + d) * d') d s, Nat.add_comm d s]
            have hstep : (s + d) * d' + (s + d) = (s + d) * d := by rw [← hd_eq]; rfl
            rw [hstep]
          apply le_of_add_le_add_right_p (c := 2 * s)
          rw [add_right_comm_p _ (w * (s + 2 * delta)) (2 * s), hL2]
          have hR : 2 * ((s + d + delta) * d + k' * s) + w + 2 * s =
                    2 * ((s + d) * d) + (2 * delta * d + 2 * k * s) + w := by
            rw [add_right_comm_p _ w (2 * s), ← Nat.left_distrib 2 _ s,
                add_mul_p (s + d) delta d, Nat.add_assoc ((s + d) * d) (delta * d) (k' * s),
                Nat.add_assoc ((s + d) * d) (delta * d + k' * s) s,
                Nat.add_assoc (delta * d) (k' * s) s]
            have hks : k' * s + s = k * s := by rw [← hk_eq, add_mul_p k' 1 s, Nat.one_mul s]
            rw [hks, Nat.left_distrib 2 ((s + d) * d) (delta * d + k * s),
                Nat.left_distrib 2 (delta * d) (k * s), ← mul_assoc_p 2 delta d, ← mul_assoc_p 2 k s]
          rw [hR]
          have hmid : w * (s + 2 * delta) <= 2 * delta * d + 2 * k * s := by
            rw [Nat.left_distrib w s (2 * delta), Nat.add_comm (w * s) (w * (2 * delta))]
            have h1 : w * (2 * delta) <= 2 * delta * d := by rw [Nat.mul_comm w (2 * delta)]; exact mul_le_mul_left_p (2 * delta) hwd
            have h2 : w * s <= 2 * k * s := mul_le_mul_right_p hwk s
            exact add_le_add_p h1 h2
          exact Nat.le_trans (add_le_add_left_p (2 * ((s + d) * d)) hmid) (le_add_right_p _ w)

/-- Theorem 8 (Repaired All-Rank Ordering Drop: General n in [r+1, 2r+1] Target).
    For 0 <= ell <= s + d, 1 <= d, 1 <= k, w <= 2*k, w <= d, the ordering bound clears 2*ell*(d - 1). -/
theorem ordering_drop_general_n_repaired (s d delta ell k w : Nat)
    (hd1 : 1 <= d) (hk1 : 1 <= k) (hell : ell <= s + d) (hwk : w <= 2 * k) (hwd : w <= d) :
    2 * (ell * (d - 1)) + w * (ell + 2 * delta) <=
      2 * ((ell + delta) * d + (k - 1) * s) + w * (d + 1) := by
  cases exists_add_of_le_p hd1 with
  | intro d' hd' =>
      have hd_eq : d' + 1 = d := by rw [Nat.add_comm d' 1]; exact hd'
      cases exists_add_of_le_p hk1 with
      | intro k' hk' =>
          have hk_eq : k' + 1 = k := by rw [Nat.add_comm k' 1]; exact hk'
          have hsub_d1 : d - 1 = d' := by rw [← hd_eq]; exact add_sub_cancel_p d' 1
          have hsub_k1 : k - 1 = k' := by rw [← hk_eq]; exact add_sub_cancel_p k' 1
          rw [hsub_d1, hsub_k1]
          have hL2 : 2 * (ell * d') + 2 * ell = 2 * (ell * d) := by
            rw [← Nat.left_distrib 2 (ell * d') ell]
            have hstep : ell * d' + ell = ell * d := by rw [← hd_eq]; rfl
            rw [hstep]
          apply le_of_add_le_add_right_p (c := 2 * ell)
          rw [add_right_comm_p _ (w * (ell + 2 * delta)) (2 * ell), hL2]
          have hR : 2 * ((ell + delta) * d + k' * s) + w * (d + 1) + 2 * ell =
                    2 * (ell * d) + (2 * delta * d + 2 * k' * s + w * (d + 1) + 2 * ell) := by
            rw [add_mul_p ell delta d, Nat.left_distrib 2 (ell * d + delta * d) (k' * s),
                Nat.left_distrib 2 (ell * d) (delta * d), ← mul_assoc_p 2 delta d, ← mul_assoc_p 2 k' s,
                Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (2 * delta * d), ← Nat.add_assoc (2 * delta * d + 2 * k' * s)]
          rw [hR]; apply add_le_add_left_p (2 * (ell * d))
          rw [Nat.left_distrib w ell (2 * delta), Nat.add_comm (w * ell) (w * (2 * delta))]
          have hdel : w * (2 * delta) <= 2 * delta * d := by rw [Nat.mul_comm w (2 * delta)]; exact mul_le_mul_left_p (2 * delta) hwd
          cases Nat.le_total w 2 with
          | inl hw2 =>
              have hwe : w * ell <= 2 * ell := mul_le_mul_right_p hw2 ell
              have h1 := add_le_add_p hdel hwe
              have h2 : 2 * delta * d + 2 * ell <= 2 * delta * d + 2 * k' * s + w * (d + 1) + 2 * ell := by
                rw [Nat.add_assoc (2 * delta * d) (2 * k' * s) (w * (d + 1)),
                    add_right_comm_p (2 * delta * d) (2 * k' * s + w * (d + 1)) (2 * ell)]
                exact le_add_right_p _ _
              exact Nat.le_trans h1 h2
          | inr h2w =>
              cases exists_add_of_le_p h2w with
              | intro u hu =>
                  have hwe : w * ell <= 2 * ell + u * (s + d) := by
                    rw [← hu, add_mul_p 2 u ell]; exact add_le_add_left_p (2 * ell) (mul_le_mul_left_p u hell)
                  have hu2k' : u <= 2 * k' := by
                    rw [← hk_eq, Nat.left_distrib 2 k' 1, Nat.mul_one 2, Nat.add_comm (2 * k') 2] at hwk
                    rw [← hu] at hwk; exact le_of_add_le_add_left_p hwk
                  have hus : u * s <= 2 * k' * s := mul_le_mul_right_p hu2k' s
                  have hud : u * d <= w * (d + 1) := by
                    have huw : u <= w := by rw [← hu]; exact Nat.le_trans (le_add_right_p u 2) (by rw [Nat.add_comm]; exact Nat.le.refl)
                    exact Nat.le_trans (mul_le_mul_right_p huw d) (mul_le_mul_left_p w (le_add_right_p d 1))
                  have hmid : w * ell <= 2 * k' * s + w * (d + 1) + 2 * ell := by
                    apply Nat.le_trans hwe
                    rw [Nat.left_distrib u s d, Nat.add_comm (2 * ell) (u * s + u * d)]
                    exact add_le_add_right_p (add_le_add_p hus hud) (2 * ell)
                  have hcomb := add_le_add_p hdel hmid
                  rw [← Nat.add_assoc (2 * delta * d), ← Nat.add_assoc (2 * delta * d)] at hcomb; exact hcomb

end PaperXXV.MatroidContraction
