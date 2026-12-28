/-
Paper XXV Leaf 6 of 13: 2-Core Feedback Vertex Set Bounds, Subtree Splitting,
1D k-Bucket Larger-Side Bipartite Submodular Rank Telescoping, Shared-Basis
Forest Peeling, Excess-Degree Coupled Edmonds Bounds, and Identities A & B.

Standalone zero-explicit-import (implicit Init), <= 250 active LOC,
literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXV.FvsBuckets

private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by
  induction c with
  | zero => exact h
  | succ _ ih => exact succ_le_succ_p ih

private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a <= b) : c + a <= c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]; exact add_le_add_right_p h c

private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d :=
  Nat.le_trans (add_le_add_right_p h1 c) (add_le_add_left_p b h2)

private theorem le_add_right_p (a b : Nat) : a <= a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a <= c + b) : a <= b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h; exact le_of_add_le_add_right_p h

private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  induction c with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl
  | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact add_le_add_p ih h

private theorem mul_le_mul_right_p {a b : Nat} (h : a <= b) (c : Nat) : a * c <= b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact mul_le_mul_left_p c h

private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : Exists (fun d : Nat => a + d = b) := by
  induction h with
  | refl => exact Exists.intro 0 rfl
  | step _ ih => cases ih with | intro d hd => exact Exists.intro (d + 1) (by rw [← Nat.add_assoc, hd])

private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib c a b, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => change a * b * k + a * b = a * (b * k + b); rw [Nat.left_distrib a (b * k) b, ih]

private theorem add_left_comm_p (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

private theorem add_right_comm_p (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

private theorem add_add_add_comm_p (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, add_left_comm_p b c d, ← Nat.add_assoc]

private theorem mul_right_comm_p (a b c : Nat) : a * b * c = a * c * b := by
  rw [mul_assoc_p, Nat.mul_comm b c, ← mul_assoc_p]

private theorem two_mul_p (a : Nat) : 2 * a = a + a := by rw [Nat.succ_mul 1 a, Nat.one_mul a]
private theorem three_mul_p (a : Nat) : 3 * a = a + 2 * a := by rw [Nat.succ_mul 2 a, Nat.add_comm]

/-- Theorem 1 (2-Core Feedback Vertex Set Edge & 3*z <= e Bounds). -/
theorem two_core_fvs_edge_and_three_z_bounds
    (z z3 z2 ef e : Nat)
    (hz : z = z3 + z2) (hdel : 3 * z3 + 2 * z2 + ef <= e) (hcyc : z2 <= ef) :
    2 * z + ef <= e /\ 3 * z <= e := by
  have h2z : 2 * z + ef <= e := by
    rw [hz, Nat.left_distrib 2 z3 z2]
    have h1 : 2 * z3 <= 3 * z3 := mul_le_mul_right_p (Nat.le.step Nat.le.refl) z3
    exact Nat.le_trans (add_le_add_right_p (add_le_add_right_p h1 (2 * z2)) ef) hdel
  have h3z : 3 * z <= e := by
    rw [hz, Nat.left_distrib 3 z3 z2, three_mul_p z2, ← Nat.add_assoc, add_right_comm_p (3 * z3) z2 (2 * z2)]
    exact Nat.le_trans (add_le_add_left_p (3 * z3 + 2 * z2) hcyc) hdel
  exact And.intro h2z h3z

/-- Theorem 2 (Subtree Splitting Vertex Budget & 1D Greedy Bin-Packing Max-Load Bound). -/
theorem subtree_split_and_1d_bin_packing_bounds
    (K z_cent N rem k m_min m_max nA : Nat)
    (hsplit : (K + 1) * z_cent + rem <= N)
    (hmin : k * m_min <= nA)
    (hgap : m_max <= m_min + K) :
    (K + 1) * z_cent <= N /\ k * m_max <= nA + k * K := by
  have h1 := Nat.le_trans (le_add_right_p ((K + 1) * z_cent) rem) hsplit
  have h2 : k * m_max <= k * (m_min + K) := mul_le_mul_left_p k hgap
  rw [Nat.left_distrib k m_min K] at h2
  exact ⟨h1, Nat.le_trans h2 (add_le_add_right_p hmin (k * K))⟩

/-- Theorem 3 (Larger-Side 2-Coloring k-Bucket Weighted Bound: 2*k*|B| + 2*|A| <= (k + 1)*N_p). -/
theorem larger_side_k_bucket_weighted_bound
    (k nA nB Np : Nat) (hk : 1 <= k) (hbig : nB <= nA) (hsum : nA + nB = Np) :
    2 * k * nB + 2 * nA <= (k + 1) * Np := by
  cases exists_add_of_le_p hk with
  | intro d hd =>
      rw [← hsum, Nat.left_distrib (k + 1) nA nB, ← hd]
      have e2 : 1 + d + 1 = d + 2 := by rw [Nat.add_comm 1 d, Nat.add_assoc d 1 1]
      have hl : 2 * (1 + d) * nB + 2 * nA = (d + 2) * nB + d * nB + 2 * nA := by
        have e1 : (1 + d + (1 + d)) * nB = (1 + d + 1) * nB + d * nB := by
          rw [← Nat.add_assoc (1 + d) 1 d, right_distrib_p (1 + d + 1) d nB]
        rw [two_mul_p (1 + d), e1, e2]
      have hr : (1 + d + 1) * nA + (1 + d + 1) * nB = (d + 2) * nB + d * nA + 2 * nA := by
        rw [e2, right_distrib_p d 2 nA, Nat.add_comm ((d * nA) + 2 * nA) ((d + 2) * nB), ← Nat.add_assoc]
      rw [hl, hr]
      exact add_le_add_right_p (add_le_add_left_p ((d + 2) * nB) (mul_le_mul_left_p d hbig)) (2 * nA)

/-- Theorem 4 (4-Line Bipartite Submodular Rank Telescope Pigeonhole Inequality). -/
theorem bipartite_submodular_telescope_pigeonhole
    (k Rall rk_sum rk_min RA s : Nat)
    (hRA : RA <= s) (htel : Rall + rk_sum <= RA + k * s) (hpig : k * rk_min <= rk_sum) :
    Rall + k * rk_min <= (k + 1) * s := by
  have h1 : Rall + k * rk_min <= Rall + rk_sum := add_le_add_left_p Rall hpig
  have h2 : RA + k * s <= (k + 1) * s := by
    rw [right_distrib_p k 1 s, Nat.one_mul s, Nat.add_comm (k * s) s]
    exact add_le_add_right_p hRA (k * s)
  exact Nat.le_trans (Nat.le_trans h1 htel) h2

/-- Theorem 5 (Larger-Side k-Bucket Peeling Quotient-Rank Bound With Explicit Centroid Deletion z_cent). -/
theorem larger_side_k_bucket_peeling_bound
    (k b_sep z z_cent nA nB Np m_max rk_min K : Nat)
    (hk : 1 <= k) (hbig : nB <= nA) (hsum : nA + nB = Np)
    (hpack : k * m_max <= nA + k * K) (hpeel : b_sep <= z + z_cent + nB + m_max + rk_min) :
    2 * k * b_sep <= 2 * k * z + (k + 1) * Np + 2 * k * rk_min + 2 * k * (K + z_cent) := by
  have h1 : 2 * k * b_sep <= 2 * k * (z + nB + (m_max + z_cent) + rk_min) := by
    have hre : z + z_cent + nB + m_max + rk_min = z + nB + (m_max + z_cent) + rk_min := by
      rw [add_right_comm_p z z_cent nB, Nat.add_assoc (z + nB) z_cent m_max, Nat.add_comm z_cent m_max]
    rw [← hre]; exact mul_le_mul_left_p (2 * k) hpeel
  rw [Nat.left_distrib (2 * k) (z + nB + (m_max + z_cent)) rk_min,
      Nat.left_distrib (2 * k) (z + nB) (m_max + z_cent), Nat.left_distrib (2 * k) z nB] at h1
  have hpack' : k * (m_max + z_cent) <= nA + k * (K + z_cent) := by
    rw [Nat.left_distrib k m_max z_cent, Nat.left_distrib k K z_cent, ← Nat.add_assoc nA (k * K) (k * z_cent)]
    exact add_le_add_right_p hpack (k * z_cent)
  have h2 : 2 * k * (m_max + z_cent) <= 2 * nA + 2 * k * (K + z_cent) := by
    have hmul := mul_le_mul_left_p 2 hpack'
    rw [← mul_assoc_p 2 k (m_max + z_cent), Nat.left_distrib 2 nA (k * (K + z_cent)), ← mul_assoc_p 2 k (K + z_cent)] at hmul; exact hmul
  have h3 := larger_side_k_bucket_weighted_bound k nA nB Np hk hbig hsum
  have ha : 2 * k * z + 2 * k * nB + 2 * k * (m_max + z_cent) <= 2 * k * z + (2 * k * nB + 2 * nA) + 2 * k * (K + z_cent) := by
    have h0 := add_le_add_left_p (2 * k * z + 2 * k * nB) h2
    rw [← Nat.add_assoc (2 * k * z + 2 * k * nB) (2 * nA) (2 * k * (K + z_cent)),
        Nat.add_assoc (2 * k * z) (2 * k * nB) (2 * nA)] at h0
    exact h0
  have hc : 2 * k * z + (2 * k * nB + 2 * nA) + 2 * k * (K + z_cent) <= 2 * k * z + (k + 1) * Np + 2 * k * (K + z_cent) :=
    add_le_add_right_p (add_le_add_left_p (2 * k * z) h3) (2 * k * (K + z_cent))
  have hd := add_le_add_right_p (Nat.le_trans ha hc) (2 * k * rk_min)
  rw [add_right_comm_p (2 * k * z + (k + 1) * Np) (2 * k * (K + z_cent)) (2 * k * rk_min)] at hd
  exact Nat.le_trans h1 hd

/-- Theorem 6 (Shared-Basis Forest Peeling & Excess-Degree Coupled Edmonds Bound). -/
theorem shared_basis_and_excess_coupled_edmonds
    (b_V0 b_sh b_ed z zP u0 u2 RW R0 s t ef Np : Nat)
    (hV0 : b_V0 <= z + Np + R0) (hsh : b_sh + R0 <= z + 2 * s)
    (hdeg : zP + Np <= 2 * ef) (hed : RW + u0 + u2 <= s) (ht : RW + t = s)
    (hpeel : b_ed <= z + zP + u0 + 2 * u2 + RW) :
    b_V0 + b_sh <= 2 * z + Np + 2 * s /\ b_ed + Np <= z + s + 2 * ef + t := by
  have h1 := add_le_add_p hV0 hsh
  have hl : b_V0 + (b_sh + R0) = (b_V0 + b_sh) + R0 := by rw [← Nat.add_assoc]
  have hr : (z + Np + R0) + (z + 2 * s) = (2 * z + Np + 2 * s) + R0 := by
    rw [add_right_comm_p (z + Np) R0 (z + 2 * s), ← Nat.add_assoc (z + Np) z (2 * s),
        add_right_comm_p z Np z, ← two_mul_p z]
  rw [hl, hr] at h1
  have hu2 : u2 <= t := le_of_add_le_add_left_p (c := RW) (by
    rw [ht]; exact Nat.le_trans (add_le_add_right_p (le_add_right_p RW u0) u2) hed)
  have h0 := add_le_add_right_p hpeel Np
  have hre2 : z + zP + u0 + 2 * u2 + RW + Np = z + (zP + Np) + (RW + u0 + u2) + u2 := by
    rw [two_mul_p u2, ← Nat.add_assoc (z + zP + u0) u2 u2,
        add_right_comm_p (z + zP + u0 + u2) u2 RW, add_right_comm_p (z + zP + u0 + u2 + RW) u2 Np,
        Nat.add_assoc (z + zP) u0 u2, Nat.add_assoc (z + zP) (u0 + u2) RW,
        add_right_comm_p (z + zP) (u0 + u2 + RW) Np, Nat.add_assoc z zP Np,
        Nat.add_comm (u0 + u2) RW, ← Nat.add_assoc RW u0 u2]
  rw [hre2] at h0
  have hbd : z + (zP + Np) + (RW + u0 + u2) + u2 <= z + 2 * ef + s + t :=
    add_le_add_p (add_le_add_p (add_le_add_left_p z hdeg) hed) hu2
  rw [add_right_comm_p z (2 * ef) s] at hbd
  exact ⟨le_of_add_le_add_right_p h1, Nat.le_trans h0 hbd⟩

/-- Theorem 7 (Identity A: Shared-Basis & Excess-Edmonds Variable Elimination of ef, Np, R0). -/
theorem fvs_identity_A_variable_elimination
    (b_V0 b_sh b_ed z ef Np s t dL : Nat)
    (hfvs : 2 * z + ef <= dL)
    (hsh : b_V0 + b_sh <= 2 * z + Np + 2 * s)
    (hed : b_ed + Np <= z + s + 2 * ef + t) :
    b_V0 + b_sh + b_ed + z <= 2 * dL + 3 * s + t := by
  have h1 := add_le_add_p hsh hed
  have hl : (b_V0 + b_sh) + (b_ed + Np) = (b_V0 + b_sh + b_ed) + Np := by rw [← Nat.add_assoc]
  have hr : (2 * z + Np + 2 * s) + (z + s + 2 * ef + t) = (3 * z + 2 * ef + 3 * s + t) + Np := by
    rw [add_right_comm_p (2 * z) Np (2 * s), add_right_comm_p (2 * z + 2 * s) Np,
        ← Nat.add_assoc (2 * z + 2 * s) (z + s + 2 * ef) t, ← Nat.add_assoc (2 * z + 2 * s) (z + s) (2 * ef),
        add_add_add_comm_p (2 * z) (2 * s) z s, Nat.add_comm (2 * z) z, ← three_mul_p z,
        Nat.add_comm (2 * s) s, ← three_mul_p s, add_right_comm_p (3 * z) (3 * s) (2 * ef)]
  rw [hl, hr] at h1
  have hadd := add_le_add_right_p (le_of_add_le_add_right_p h1) z
  have h4z : 3 * z + 2 * ef + 3 * s + t + z = 4 * z + 2 * ef + 3 * s + t := by
    rw [add_right_comm_p _ t z, add_right_comm_p _ (3 * s) z, add_right_comm_p (3 * z) (2 * ef) z, Nat.succ_mul 3 z]
  rw [h4z] at hadd
  have hm := mul_le_mul_left_p 2 hfvs
  rw [Nat.left_distrib 2 (2 * z) ef, ← mul_assoc_p 2 2 z] at hm
  exact Nat.le_trans hadd (add_le_add_right_p (add_le_add_right_p hm (3 * s)) t)

/-- Theorem 8 (Identity B: k-Bucket Bipartite Submodular Telescope Variable Elimination With Centroid Overhead K_eff = K + z_cent). -/
theorem fvs_identity_B_k_bucket_elimination
    (k b_sep b_ed z ef Np s t dL Rall rk_min h K_eff : Nat)
    (hfvs : 2 * z + ef <= dL) (hgap : s + h <= Rall) (htel : Rall + k * rk_min <= (k + 1) * s)
    (hsep : 2 * k * b_sep <= 2 * k * z + (k + 1) * Np + 2 * k * rk_min + 2 * k * K_eff)
    (hed : b_ed + Np <= z + s + 2 * ef + t) :
    2 * k * b_sep + (k + 1) * b_ed + (k + 3) * z + 2 * h <=
      2 * (k + 1) * dL + (3 * k + 1) * s + (k + 1) * t + 2 * k * K_eff := by
  have hrk : 2 * k * rk_min + 2 * h <= 2 * k * s := by
    have h0 := Nat.le_trans (add_le_add_right_p hgap (k * rk_min)) htel
    have hs1 : s + k * s = (k + 1) * s := by rw [Nat.add_comm s (k * s), right_distrib_p k 1 s, Nat.one_mul s]
    have h2 : k * rk_min + h <= k * s := le_of_add_le_add_left_p (c := s) (by
      rw [Nat.add_comm (k * rk_min) h, ← Nat.add_assoc s h (k * rk_min), hs1]; exact h0)
    have h3 := mul_le_mul_left_p 2 h2
    rw [Nat.left_distrib 2 (k * rk_min) h, ← mul_assoc_p 2 k rk_min, ← mul_assoc_p 2 k s] at h3; exact h3
  have hsep2 : 2 * k * b_sep + 2 * h <= 2 * k * z + (k + 1) * Np + 2 * k * s + 2 * k * K_eff := by
    have h0 := add_le_add_right_p hsep (2 * h)
    rw [add_right_comm_p _ (2 * k * K_eff) (2 * h), Nat.add_assoc (2 * k * z + (k + 1) * Np) (2 * k * rk_min) (2 * h)] at h0
    exact Nat.le_trans h0 (add_le_add_right_p (add_le_add_left_p _ hrk) (2 * k * K_eff))
  have hed2 := mul_le_mul_left_p (k + 1) hed
  rw [Nat.left_distrib (k + 1) b_ed Np, Nat.left_distrib (k + 1) (z + s + 2 * ef) t,
      Nat.left_distrib (k + 1) (z + s) (2 * ef), Nat.left_distrib (k + 1) z s] at hed2
  have hcomb := add_le_add_p hsep2 hed2
  have hl : (2 * k * b_sep + 2 * h) + ((k + 1) * b_ed + (k + 1) * Np) =
            (2 * k * b_sep + (k + 1) * b_ed + 2 * h) + (k + 1) * Np := by
    rw [← Nat.add_assoc (2 * k * b_sep + 2 * h), add_right_comm_p (2 * k * b_sep) (2 * h) ((k + 1) * b_ed)]
  have hr : (2 * k * z + (k + 1) * Np + 2 * k * s + 2 * k * K_eff) +
            ((k + 1) * z + (k + 1) * s + (k + 1) * (2 * ef) + (k + 1) * t) =
            ((3 * k + 1) * z + (k + 1) * (2 * ef) + (3 * k + 1) * s + (k + 1) * t + 2 * k * K_eff) + (k + 1) * Np := by
    have hz_s : 2 * k * z + (k + 1) * z = (3 * k + 1) * z := by
      rw [← right_distrib_p, ← Nat.add_assoc (2 * k) k 1, Nat.add_comm (2 * k) k, ← three_mul_p k]
    have hs_s : 2 * k * s + (k + 1) * s = (3 * k + 1) * s := by
      rw [← right_distrib_p, ← Nat.add_assoc (2 * k) k 1, Nat.add_comm (2 * k) k, ← three_mul_p k]
    rw [add_right_comm_p (2 * k * z) ((k + 1) * Np) (2 * k * s),
        add_right_comm_p (2 * k * z + 2 * k * s) ((k + 1) * Np) (2 * k * K_eff),
        add_right_comm_p (2 * k * z + 2 * k * s + 2 * k * K_eff) ((k + 1) * Np),
        ← Nat.add_assoc (2 * k * z + 2 * k * s + 2 * k * K_eff) _ ((k + 1) * t),
        ← Nat.add_assoc (2 * k * z + 2 * k * s + 2 * k * K_eff) _ ((k + 1) * (2 * ef)),
        add_right_comm_p (2 * k * z + 2 * k * s) (2 * k * K_eff), add_add_add_comm_p (2 * k * z) (2 * k * s),
        hz_s, hs_s, add_right_comm_p _ (2 * k * K_eff) ((k + 1) * (2 * ef)),
        add_right_comm_p _ (2 * k * K_eff) ((k + 1) * t), add_right_comm_p ((3 * k + 1) * z) ((3 * k + 1) * s)]
  rw [hl, hr] at hcomb
  have haddz := add_le_add_right_p (le_of_add_le_add_right_p hcomb) ((k + 3) * z)
  rw [add_right_comm_p (2 * k * b_sep + (k + 1) * b_ed) (2 * h) ((k + 3) * z)] at haddz
  have h4z : (3 * k + 1) * z + (k + 3) * z = 2 * (k + 1) * (2 * z) := by
    rw [← right_distrib_p, add_add_add_comm_p (3 * k) 1 k 3, ← Nat.succ_mul 3 k,
        ← mul_assoc_p (2 * (k + 1)) 2 z, mul_right_comm_p 2 (k + 1) 2, Nat.left_distrib 4 k 1]
  have hef_eq : (k + 1) * (2 * ef) = 2 * (k + 1) * ef := by rw [← mul_assoc_p (k + 1) 2 ef, Nat.mul_comm (k + 1) 2]
  have hrz : (3 * k + 1) * z + (k + 1) * (2 * ef) + (3 * k + 1) * s + (k + 1) * t + 2 * k * K_eff + (k + 3) * z =
             2 * (k + 1) * (2 * z + ef) + (3 * k + 1) * s + (k + 1) * t + 2 * k * K_eff := by
    rw [add_right_comm_p _ (2 * k * K_eff) ((k + 3) * z), add_right_comm_p _ ((k + 1) * t) ((k + 3) * z),
        add_right_comm_p _ ((3 * k + 1) * s) ((k + 3) * z), add_right_comm_p ((3 * k + 1) * z) _ ((k + 3) * z),
        h4z, hef_eq, ← Nat.left_distrib (2 * (k + 1)) (2 * z) ef]
  rw [hrz] at haddz
  exact Nat.le_trans haddz (add_le_add_right_p (add_le_add_right_p (add_le_add_right_p
    (mul_le_mul_left_p (2 * (k + 1)) hfvs) ((3 * k + 1) * s)) ((k + 1) * t)) (2 * k * K_eff))

end PaperXXV.FvsBuckets
