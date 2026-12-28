/-
Paper XXV Leaf 13 of 13: Conditional Master All-r Symbolic r(r - s_eff)
Arithmetic Filtration Assembly for Balanced m = 3*r, R = r Parameters
(Dispatching Branch A, Branch B Nominal Kink s1 <= 2*ag, Subcase 1 4*h <= s1,
Subcase 2 s1 <= 4*h, and Shared Upper Edmonds Segment Into Full 2*r^2 Closure).

Standalone zero-explicit-import (implicit Init), <= 250 active LOC,
literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXV.GnzDiagonalMaster

private theorem zero_le_p (n : Nat) : 0 <= n := by induction n with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
private theorem add_le_add_left_p (k : Nat) {a b : Nat} (h : a <= b) : k + a <= k + b := by induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (k : Nat) : a + k <= b + k := by rw [Nat.add_comm a k, Nat.add_comm b k]; exact add_le_add_left_p k h
private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := Nat.le_trans (add_le_add_right_p h1 c) (add_le_add_left_p b h2)
private theorem le_add_right_p (a b : Nat) : a <= a + b := by induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem le_add_left_p (a b : Nat) : b <= a + b := by rw [Nat.add_comm]; exact le_add_right_p b a
private theorem le_of_add_le_add_right_p : ∀ {a b c : Nat}, a + c <= b + c -> a <= b
  | _, _, 0, h => by rw [Nat.add_zero, Nat.add_zero] at h; exact h | _, _, _ + 1, h => le_of_add_le_add_right_p (Nat.le_of_succ_le_succ h)
private theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a <= c + b) : a <= b := by rw [Nat.add_comm c a, Nat.add_comm c b] at h; exact le_of_add_le_add_right_p h
private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : ∃ d, a + d = b := by
  induction h with | refl => exact ⟨0, Nat.add_zero a⟩ | step _ ih => cases ih with | intro d hd => exact ⟨d + 1, by rw [← Nat.add_assoc, hd]⟩
private theorem mul_le_mul_left_p (k : Nat) {a b : Nat} (h : a <= b) : k * a <= k * b := by
  induction k with | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact add_le_add_p ih h
private theorem mul_le_mul_right_p {a b : Nat} (h : a <= b) (k : Nat) : a * k <= b * k := by rw [Nat.mul_comm a k, Nat.mul_comm b k]; exact mul_le_mul_left_p k h
private theorem mul_le_mul_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a * c <= b * d := Nat.le_trans (mul_le_mul_right_p h1 c) (mul_le_mul_left_p b h2)
private theorem le_of_mul_le_mul_left_p {k a b : Nat} (hk : 1 <= k) (h : k * a <= k * b) : a <= b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
      cases exists_add_of_le_p hba with | intro d hd => cases d with
      | zero => rw [Nat.add_zero] at hd; rw [← hd]; exact Nat.le.refl
      | succ d' =>
          rw [← hd, Nat.left_distrib] at h
          have h2 : k * b + k * (d' + 1) <= k * b + 0 := by rw [Nat.add_zero]; exact h
          have hpos : 1 <= k * (d' + 1) := by have h1 := mul_le_mul_p hk (succ_le_succ_p (zero_le_p d')); rw [Nat.one_mul] at h1; exact h1
          exact absurd (Nat.le_trans hpos (le_of_add_le_add_left_p h2)) (Nat.not_succ_le_zero 0)
private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction a with | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul] | succ _ ih => rw [Nat.succ_mul, right_distrib_p, Nat.succ_mul, ih]
private theorem mul_left_comm_p (a b c : Nat) : a * (b * c) = b * (a * c) := by rw [← mul_assoc_p, Nat.mul_comm a b, mul_assoc_p]
private theorem add_left_comm_p (a b c : Nat) : a + (b + c) = b + (a + c) := by rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by rw [Nat.succ_mul 1 a, Nat.one_mul a]
private theorem succ_sub_succ_p (u v : Nat) : (u + 1) - (v + 1) = u - v := by
  induction v with | zero => rfl | succ _ ih => show Nat.pred ((u + 1) - (_ + 1)) = Nat.pred (u - _); rw [ih]
private theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by
  induction b with | zero => exact Nat.add_zero a | succ _ ih => rw [← Nat.add_assoc, succ_sub_succ_p]; exact ih

/-- Theorem 1 (Nominal Kink Closure s1 <= 2*(h + da) and 4*r^2 Decomposition Identity). -/
theorem balanced_nominal_kink_and_4r2_identity
    (s1 h da phi : Nat) (hs2 : s1 <= 2 * (h + da))
    (hnom : (h + da) * ((s1 + (h + da)) + (h + da)) + h * (h + da) <= phi + h * s1) :
    let ag := h + da; let r := s1 + ag
    r * ag <= phi /\ 4 * (r * r) = r * ag + r * (r + s1) + 2 * (r * r) := by
  intro ag r
  have hh_le_ag : h <= ag := le_add_right_p h da
  have h1 : h * s1 <= h * (2 * ag) := mul_le_mul_left_p h hs2
  have h2 : h * (2 * ag) = h * ag + h * ag := by rw [two_mul_p ag, Nat.left_distrib h ag ag]
  have h3 : h * ag <= ag * ag := mul_le_mul_right_p hh_le_ag ag
  have h4 : r * ag + h * s1 <= ag * (r + ag) + h * ag := by
    have ha : r * ag + h * s1 <= r * ag + (h * ag + h * ag) := by rw [← h2]; exact add_le_add_left_p (r * ag) h1
    have hb : r * ag + (h * ag + h * ag) <= r * ag + (ag * ag + h * ag) :=
      add_le_add_left_p (r * ag) (add_le_add_right_p h3 (h * ag))
    have hc : r * ag + (ag * ag + h * ag) = ag * (r + ag) + h * ag := by
      rw [← Nat.add_assoc (r * ag) (ag * ag) (h * ag), Nat.mul_comm r ag, ← Nat.left_distrib ag r ag]
    rw [← hc]; exact Nat.le_trans ha hb
  have hphi : r * ag <= phi := le_of_add_le_add_right_p (Nat.le_trans h4 hnom)
  have h4r : 4 * (r * r) = r * ag + r * (r + s1) + 2 * (r * r) := by
    have h2rr : r * ag + r * (r + s1) = 2 * (r * r) := by
      rw [Nat.left_distrib r r s1, Nat.add_comm (r * r) (r * s1), ← Nat.add_assoc (r * ag) (r * s1) (r * r),
          ← Nat.left_distrib r ag s1, Nat.add_comm ag s1]
      change r * r + r * r = 2 * (r * r); rw [← two_mul_p (r * r)]
    rw [h2rr]; change 4 * (r * r) = 2 * (r * r) + 2 * (r * r)
    rw [← right_distrib_p 2 2 (r * r)]
  exact ⟨hphi, h4r⟩

/-- Theorem 2 (Conditional Master All-r Symbolic Arithmetic Filtration Assembly).
    Composes the zero-axiom branch obligations proved in Leaves 10, 11, and 12 under the
    exact rational anti-clique and Edmonds envelopes matching GnzElementElimination and Python
    into r * (h + da) <= phi and 4 * r^2 <= phi + r * (r + s1) + 2 * r^2. -/
theorem balanced_filtration_complete_all_r_closure
    (s1 h da t phi : Nat) (_hhs : h <= s1) (ht_s1 : t <= s1)
    (hBranchA_lem :
      (2 * h <= s1 -> (s1 + (h + da)) * (h + da) + 4 * (h * h) <= (h + da) * ((s1 + (h + da)) + (h + da)) + h * (s1 + (h + da))) /\
      (s1 <= 2 * h -> (s1 + (h + da)) * (h + da) + h * (2 * s1) <= (h + da) * ((s1 + (h + da)) + (h + da)) + h * (s1 + (h + da))))
    (hUpper_lem :
      2 * (h + da) <= s1 -> t <= s1 -> 2 * s1 <= 3 * t + h ->
      (2 * (h + da) + 3 * t + h) * (h + da) + (t + h) * t <= (t + h) * ((s1 + (h + da)) + 2 * (h + da)) + 2 * da * ((s1 + (h + da)) + da))
    (hSub1_lem :
      2 * (h + da) <= s1 ->
      (t <= h + da -> (s1 + (h + da)) * (h + da) + h * t <= (h + da) * ((s1 + (h + da)) + (h + da)) + h * (h + da)) /\
      (h + da <= t -> 3 * t + h <= 2 * s1 ->
        2 * (s1 + (h + da)) * (h + da) + (t + h) * t <= (t + h) * ((s1 + (h + da)) + 2 * (h + da)) + 2 * da * ((s1 + (h + da)) + da)))
    (hSub2_lem :
      s1 <= 4 * h -> 2 * (h + da) <= s1 ->
      (8 * t <= s1 + (h + da) -> 7 * s1 <= 5 * (s1 + (h + da)) ->
        2 * (s1 + (h + da)) * (h + da) + h * ((s1 + (h + da)) + t) <= 2 * (h + da) * ((s1 + (h + da)) + (h + da)) + h * (2 * (h + da))) /\
      (8 * t <= s1 + (h + da) -> 5 * (s1 + (h + da)) <= 7 * s1 ->
        ((s1 + (h + da)) + (4 * h - s1)) * (h + da) + h * t <= (h + da) * ((s1 + (h + da)) + (h + da)) + h * (h + da)) /\
      (s1 + (h + da) <= 8 * t -> 3 * t + h <= 2 * s1 ->
        2 * (s1 + (h + da)) * (h + da) + (t + h) * t <= (t + h) * ((s1 + (h + da)) + 2 * (h + da)) + 2 * da * ((s1 + (h + da)) + da)))
    (hBranchA_or_B :
      ((2 * h <= s1 -> (h + da) * ((s1 + (h + da)) + (h + da)) + h * (s1 + (h + da)) <= phi + 4 * (h * h)) /\
       (s1 <= 2 * h -> (h + da) * ((s1 + (h + da)) + (h + da)) + h * (s1 + (h + da)) <= phi + h * (2 * s1))) \/
      (2 * h <= s1 /\
       (s1 <= 2 * (h + da) -> (h + da) * ((s1 + (h + da)) + (h + da)) + h * (h + da) <= phi + h * s1) /\
       (4 * h <= s1 -> (h + da) * ((s1 + (h + da)) + (h + da)) + h * (h + da) <= phi + h * t) /\
       (s1 <= 4 * h -> (s1 + (h + da)) * ((h + da) * ((s1 + (h + da)) + (h + da)) + h * (h + da)) <=
                       ((s1 + (h + da)) + (4 * h - s1)) * phi + (s1 + (h + da)) * (h * t)) /\
       (2 * (h + da) * ((s1 + (h + da)) + (h + da)) + h * (2 * (h + da)) <= 2 * phi + h * ((s1 + (h + da)) + t)) /\
       (3 * t + h <= 2 * s1 -> (t + h) * ((s1 + (h + da)) + 2 * (h + da)) + 2 * da * ((s1 + (h + da)) + da) <= 2 * phi + (t + h) * t) /\
       (2 * s1 <= 3 * t + h -> (s1 + (h + da)) * ((t + h) * ((s1 + (h + da)) + 2 * (h + da)) + 2 * da * ((s1 + (h + da)) + da)) <=
                               (2 * (s1 + (h + da)) + (3 * t + h - 2 * s1)) * phi + (s1 + (h + da)) * ((t + h) * t)))) :
    let ag := h + da; let r := s1 + ag
    (r * ag <= phi) /\ (4 * (r * r) <= phi + r * (r + s1) + 2 * (r * r)) := by
  intro ag r
  have hphi : r * ag <= phi := by
    cases hBranchA_or_B with
    | inl hA =>
        cases Nat.le_total (2 * h) s1 with
        | inl h2h => exact le_of_add_le_add_right_p (Nat.le_trans (hBranchA_lem.1 h2h) (hA.1 h2h))
        | inr h2h => exact le_of_add_le_add_right_p (Nat.le_trans (hBranchA_lem.2 h2h) (hA.2 h2h))
    | inr hB =>
        rcases hB with ⟨_, hnom, hac1, hac2, hclo, hed1, hed2⟩
        cases Nat.le_total s1 (2 * ag) with
        | inl hs2 => exact (balanced_nominal_kink_and_4r2_identity s1 h da phi hs2 (hnom hs2)).1
        | inr hs2 =>
            have finish_ed2 : 2 * s1 <= 3 * t + h -> r * ag <= phi := by
              intro h3t
              have hcore := hUpper_lem hs2 ht_s1 h3t
              cases hr : r with
              | zero => rw [Nat.zero_mul]; exact zero_le_p phi
              | succ r' =>
                  have hden : 2 * r + (3 * t + h - 2 * s1) = 2 * ag + 3 * t + h := by
                    cases exists_add_of_le_p h3t with | intro d hd =>
                      rw [← hd, Nat.add_comm (2 * s1) d, add_sub_cancel_p, (Nat.left_distrib 2 s1 ag : 2 * r = 2 * s1 + 2 * ag),
                          Nat.add_assoc (2 * s1) (2 * ag) d, add_left_comm_p (2 * s1) (2 * ag) d,
                          hd, Nat.add_assoc (2 * ag) (3 * t) h]
                  have hmul := Nat.le_trans (mul_le_mul_left_p r hcore) (hed2 h3t)
                  rw [Nat.left_distrib, hden] at hmul
                  have hcan := le_of_add_le_add_right_p hmul
                  have hpos : 1 <= 2 * ag + 3 * t + h :=
                    Nat.le_trans (by rw [hr]; exact succ_le_succ_p (zero_le_p r'))
                      (Nat.le_trans (le_add_left_p r r) (by rw [← two_mul_p r, ← hden]; exact le_add_right_p _ _))
                  rw [mul_left_comm_p r (2 * ag + 3 * t + h) ag] at hcan
                  rw [← hr]; exact le_of_mul_le_mul_left_p hpos hcan
            cases Nat.le_total (4 * h) s1 with
            | inl h4h =>
                have h7 := hSub1_lem hs2
                cases Nat.le_total t ag with
                | inl hta => exact le_of_add_le_add_right_p (Nat.le_trans (h7.1 hta) (hac1 h4h))
                | inr hat =>
                    cases Nat.le_total (3 * t + h) (2 * s1) with
                    | inl h3t =>
                        have h2 := le_of_add_le_add_right_p (Nat.le_trans (h7.2 hat h3t) (hed1 h3t))
                        rw [mul_assoc_p 2 r ag] at h2; exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1)) h2
                    | inr h3t => exact finish_ed2 h3t
            | inr hs4h =>
                have h8 := hSub2_lem hs4h hs2
                cases Nat.le_total (8 * t) r with
                | inl h8t =>
                    cases Nat.le_total (7 * s1) (5 * r) with
                    | inl h7s =>
                        have h2 := le_of_add_le_add_right_p (Nat.le_trans (h8.1 h8t h7s) hclo)
                        rw [mul_assoc_p 2 r ag] at h2; exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1)) h2
                    | inr h5r =>
                        have hmul := Nat.le_trans (mul_le_mul_left_p r (h8.2.1 h8t h5r)) (hac2 hs4h)
                        rw [Nat.left_distrib] at hmul
                        have hcan := le_of_add_le_add_right_p hmul
                        cases hd : r + (4 * h - s1) with
                        | zero =>
                            have hr0 : r = 0 := Nat.eq_zero_of_le_zero (by rw [← hd]; exact le_add_right_p r _)
                            rw [hr0, Nat.zero_mul]; exact zero_le_p phi
                        | succ m =>
                            rw [mul_left_comm_p r (r + (4 * h - s1)) ag] at hcan
                            exact le_of_mul_le_mul_left_p (by rw [hd]; exact succ_le_succ_p (zero_le_p m)) hcan
                | inr hr8t =>
                    cases Nat.le_total (3 * t + h) (2 * s1) with
                    | inl h3t =>
                        have h2 := le_of_add_le_add_right_p (Nat.le_trans (h8.2.2 hr8t h3t) (hed1 h3t))
                        rw [mul_assoc_p 2 r ag] at h2; exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1)) h2
                    | inr h3t => exact finish_ed2 h3t
  have h4r : 4 * (r * r) = r * ag + r * (r + s1) + 2 * (r * r) := by
    have h2rr : r * ag + r * (r + s1) = 2 * (r * r) := by
      rw [Nat.left_distrib r r s1, Nat.add_comm (r * r) (r * s1), ← Nat.add_assoc (r * ag) (r * s1) (r * r),
          ← Nat.left_distrib r ag s1, Nat.add_comm ag s1]
      change r * r + r * r = 2 * (r * r); rw [← two_mul_p (r * r)]
    rw [h2rr]; change 4 * (r * r) = 2 * (r * r) + 2 * (r * r)
    rw [← right_distrib_p 2 2 (r * r)]
  refine ⟨hphi, ?_⟩
  rw [h4r]; exact add_le_add_right_p (add_le_add_right_p hphi _) _

end PaperXXV.GnzDiagonalMaster
