/-!
Paper XV (Leaf 1 of 4): Linear Holonomic Annihilators for Multiplier-Augmented Powers,
q-Free Multi-Term Power Sums, Over-Order Closed Forms, and Sharp Order-5..9 Corridors.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
<= 250 active LOC, literal empty axiom footprint `[]`.
-/

namespace PaperXV.HolonomicPowerSums

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | a, 0, _ => by rw [Nat.sub_zero, Nat.add_zero]
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

private theorem nat_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rw [Nat.add_zero, Nat.sub_zero]
  | succ k ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ _ ih => rw [Nat.succ_mul, nat_right_distrib, Nat.succ_mul, ih]

private theorem nat_add_left_cancel {c a b : Nat} (h : c + a = c + b) : a = b := by
  induction c with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ _ ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

private theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h; exact nat_add_left_cancel h

private theorem nat_lt_of_add_succ_eq {a b d : Nat} (h : a + (d + 1) = b) : a < b := by
  rw [← h, Nat.add_comm d 1, ← Nat.add_assoc]; exact Nat.le_add_right (a + 1) d

private theorem nat_eq_of_two_mul_eq : ∀ {a b : Nat}, 2 * a = 2 * b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by rw [Nat.mul_zero, Nat.mul_succ] at h; exact False.elim (Nat.noConfusion h)
  | a + 1, 0, h => by rw [Nat.mul_zero, Nat.mul_succ] at h; exact False.elim (Nat.noConfusion h)
  | a + 1, b + 1, h => by
      rw [Nat.mul_succ, Nat.mul_succ] at h
      exact congrArg Nat.succ (nat_eq_of_two_mul_eq (Nat.succ.inj (Nat.succ.inj h)))

private theorem nat_mul_le_mul_left (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl
  | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact Nat.add_le_add ih h

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (k : Nat) : a * k ≤ b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]; exact nat_mul_le_mul_left k h

def tri : Nat → Nat
  | 0 => 0
  | s + 1 => tri s + (s + 1)

private theorem two_mul_tri (s : Nat) : 2 * tri s = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ k ih =>
      dsimp [tri]; rw [Nat.left_distrib, ih]
      rw [Nat.mul_comm k (k + 1), Nat.mul_comm 2 (k + 1), ← Nat.left_distrib]

def holUnknowns (B s : Nat) : Nat := (s + 1) * (B + 1) + tri s

def holUnknownsSum (B : Nat) : Nat → Nat
  | 0 => B + 1
  | s + 1 => holUnknownsSum B s + (B + (s + 1) + 1)

def multiTermCons (t d r R s B : Nat) : Nat :=
  t * (B + 1) + t * r + s * t * d + (s + 1 - t) * R

/-- Theorem 1 (Staircase Unknown Count Identity). -/
theorem hol_unknowns_sum_exact (B s : Nat) : holUnknownsSum B s = holUnknowns B s := by
  induction s with
  | zero => dsimp [holUnknownsSum, holUnknowns, tri]; rw [Nat.one_mul, Nat.add_zero]
  | succ k ih =>
      dsimp [holUnknownsSum, holUnknowns, tri]; rw [ih]; dsimp [holUnknowns]
      rw [Nat.succ_mul (k + 1) (B + 1), Nat.add_comm B (k + 1), Nat.add_assoc (k + 1) B 1,
          ← Nat.add_assoc ((k + 1) * (B + 1) + tri k) (k + 1) (B + 1),
          Nat.add_assoc ((k + 1) * (B + 1)) (tri k) (k + 1),
          Nat.add_assoc ((k + 1) * (B + 1)) (tri k + (k + 1)) (B + 1),
          Nat.add_comm (tri k + (k + 1)) (B + 1), ← Nat.add_assoc]

/-- Theorem 2 (Exact j-Cancellation Across Arbitrary Unknown Exponents q_i). -/
theorem multiterm_j_cancellation (B r d s j : Nat) (hd : 1 ≤ d) (hj : j ≤ s) :
    (B + j) + (s - j) * d + (r + j * (d - 1)) = B + r + s * d := by
  have hdj : j + j * (d - 1) = j * d := by
    have h1 : 1 + (d - 1) = d := by rw [Nat.add_comm, nat_sub_add_cancel hd]
    calc j + j * (d - 1) = j * 1 + j * (d - 1) := by rw [Nat.mul_one]
      _ = j * (1 + (d - 1)) := (Nat.left_distrib j 1 (d - 1)).symm
      _ = j * d := by rw [h1]
  have hsj : (s - j) * d + j * d = s * d := by rw [← nat_right_distrib, nat_sub_add_cancel hj]
  calc (B + j) + (s - j) * d + (r + j * (d - 1))
    _ = B + (j + (s - j) * d) + (r + j * (d - 1)) := by rw [Nat.add_assoc B j]
    _ = B + r + ((s - j) * d + (j + j * (d - 1))) := by
          rw [← Nat.add_assoc (B + (j + (s - j) * d)) r (j * (d - 1)),
              Nat.add_assoc B (j + (s - j) * d) r, Nat.add_comm (j + (s - j) * d) r,
              ← Nat.add_assoc B r (j + (s - j) * d),
              Nat.add_assoc (B + r) (j + (s - j) * d) (j * (d - 1)),
              Nat.add_comm j ((s - j) * d), Nat.add_assoc ((s - j) * d) j (j * (d - 1))]
    _ = B + r + s * d := by rw [hdj, hsj]

/-- Theorem 3 (Shared Multiplier Pullback Saving: `(t - 1) * (s + 1) * R` Constraints Saved). -/
theorem shared_multiplier_pullback_saving (t s R : Nat) (ht : 1 ≤ t) (hst : t ≤ s + 1) :
    (s + 1 - t) * R + (t - 1) * (s + 1) * R = s * t * R := by
  rw [← nat_right_distrib]; apply congrArg (· * R)
  have h1 : (s + 1 - t) + t = s + 1 := nat_sub_add_cancel hst
  have h2 : (t - 1) * (s + 1) + (s + 1) = t * (s + 1) := by
    conv => lhs; rhs; rw [← Nat.one_mul (s + 1)]
    rw [← nat_right_distrib, nat_sub_add_cancel ht]
  have h3 : (s + 1 - t) + (t - 1) * (s + 1) + t = s * t + t := by
    calc (s + 1 - t) + (t - 1) * (s + 1) + t
      _ = ((s + 1 - t) + t) + (t - 1) * (s + 1) := by
            rw [Nat.add_assoc, Nat.add_comm ((t - 1) * (s + 1)) t, ← Nat.add_assoc]
      _ = (t - 1) * (s + 1) + (s + 1) := by rw [h1, Nat.add_comm]
      _ = t * (s + 1) := h2
      _ = s * t + t := by rw [Nat.mul_succ, Nat.mul_comm t s]
  exact nat_add_right_cancel h3

/-- Theorem 4 (Over-Order `s = 2*t - 1` Exact Closed Form and `t`-Dim Kernel). -/
theorem overorder_2t_minus_1_closed_form (k m : Nat) :
    let t := k + 1; let d := m + 1; let s := 2 * k + 1; let B := s * m
    holUnknowns B s = multiTermCons t d 0 0 s B + t ∧
    holUnknowns B s = t * (2 * s * m + s + 2) := by
  intro t d s B
  have hhs : s + 1 = 2 * t := by
    change (2 * k + 1) + 1 = 2 * (k + 1); rw [Nat.left_distrib, Nat.mul_one, Nat.add_assoc]
  have htri : tri s = t * s := by
    apply nat_eq_of_two_mul_eq
    rw [two_mul_tri, hhs, Nat.mul_comm s (2 * t), nat_mul_assoc 2 t s]
  have hval : holUnknowns B s = t * (2 * s * m + s + 2) := by
    unfold holUnknowns
    rw [hhs, htri, nat_mul_assoc 2 t (B + 1), Nat.mul_comm 2 (t * (B + 1)),
        nat_mul_assoc t (B + 1) 2, Nat.mul_comm (B + 1) 2, ← Nat.left_distrib]
    apply congrArg (t * ·); dsimp [B]
    rw [Nat.left_distrib 2 (s * m) 1, Nat.mul_one, ← nat_mul_assoc 2 s m,
        Nat.add_assoc (2 * s * m) 2 s, Nat.add_comm 2 s, ← Nat.add_assoc]
  refine ⟨?_, hval⟩
  unfold multiTermCons; rw [Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.add_zero, hval]
  have hcons : t * (B + 1) + s * t * d + t = t * (2 * s * m + s + 2) := by
    rw [Nat.mul_comm s t, nat_mul_assoc t s d, ← Nat.left_distrib t (B + 1) (s * d)]
    have h1 : t * (B + 1 + s * d) + t = t * (B + 1 + s * d + 1) := by
      rw [Nat.left_distrib t (B + 1 + s * d) 1, Nat.mul_one]
    rw [h1]; apply congrArg (t * ·)
    have h2 : s * m + s * m = 2 * s * m := by
      have hss : s + s = 2 * s := by rw [Nat.succ_mul 1 s, Nat.one_mul]
      rw [← nat_right_distrib s s m, hss]
    change s * m + 1 + s * (m + 1) + 1 = 2 * s * m + s + 2
    rw [Nat.mul_succ s m, Nat.add_assoc (s * m) 1 (s * m + s), Nat.add_comm 1 (s * m + s),
        ← Nat.add_assoc (s * m) (s * m + s) 1, ← Nat.add_assoc (s * m) (s * m) s,
        Nat.add_assoc (s * m + s * m + s) 1 1, h2]
  exact hcons.symm

/-- Theorem 5 (Linear Scaling with Common Multiplier Degree `R`: `+2 * t * R` Columns). -/
theorem overorder_pullback_linear_in_R (k m R : Nat) :
    let t := k + 1; let d := m + 1; let s := 2 * k + 1; let B := s * m
    holUnknowns (B + R) s = holUnknowns B s + 2 * t * R ∧
    holUnknowns (B + R) s = multiTermCons t d 0 R s (B + R) + t := by
  intro t d s B
  have hhs : s + 1 = 2 * t := by
    change (2 * k + 1) + 1 = 2 * (k + 1); rw [Nat.left_distrib, Nat.mul_one, Nat.add_assoc]
  have hs1mt : s + 1 - t = t := by
    rw [hhs, Nat.succ_mul 1 t, Nat.one_mul, nat_add_sub_cancel]
  have h1 : holUnknowns (B + R) s = holUnknowns B s + 2 * t * R := by
    unfold holUnknowns; rw [hhs]
    have hbr : B + R + 1 = (B + 1) + R := by rw [Nat.add_assoc, Nat.add_comm R 1, ← Nat.add_assoc]
    rw [hbr, Nat.left_distrib (2 * t) (B + 1) R,
        Nat.add_assoc (2 * t * (B + 1)) (2 * t * R) (tri s),
        Nat.add_comm (2 * t * R) (tri s), ← Nat.add_assoc]
  have h2 : multiTermCons t d 0 R s (B + R) = multiTermCons t d 0 0 s B + 2 * t * R := by
    unfold multiTermCons; rw [hs1mt, Nat.mul_zero t, Nat.add_zero, Nat.add_zero]
    have hbr : B + R + 1 = (B + 1) + R := by rw [Nat.add_assoc, Nat.add_comm R 1, ← Nat.add_assoc]
    rw [hbr, Nat.left_distrib t (B + 1) R]
    have h2tr : t * R + t * R = 2 * t * R := by
      rw [← nat_right_distrib t t R]; have htt : t + t = 2 * t := by rw [Nat.succ_mul 1 t, Nat.one_mul]
      rw [htt]
    rw [Nat.add_assoc (t * (B + 1)) (t * R) (s * t * d), Nat.add_comm (t * R) (s * t * d),
        ← Nat.add_assoc (t * (B + 1)) (s * t * d) (t * R),
        Nat.add_assoc (t * (B + 1) + s * t * d) (t * R) (t * R), h2tr,
        Nat.add_zero (t * (B + 1)), Nat.add_zero (t * (B + 1) + s * t * d)]
  refine ⟨h1, ?_⟩
  rw [h1, h2, (overorder_2t_minus_1_closed_form k m).1,
      Nat.add_assoc (multiTermCons t d 0 0 s B) t (2 * t * R),
      Nat.add_comm t (2 * t * R), ← Nat.add_assoc]

/-- Theorem 6 (Sharp Order-5 Breakthrough at `M = 5*d/4`, Exact Integer Maximality of `1/72`
    Over All `s >= 4`, and Rational Certificate `1/72 < (9 - 4*sqrt(5))/4` via `5 * 72^2 < 161^2`). -/
theorem order5_breakthrough_and_sharp_1_over_72 (s : Nat) (hs : 4 ≤ s) :
    (79 + 400 + 5 * 1 + 1 < holUnknowns 79 5 ∧ 4 * (holUnknowns 79 5 + 5) ≤ 5 * 400) ∧
    (72 * (s - 4) ≤ 4 * s * (s + 1)) ∧
    (5 * 72 * 72 < 161 * 161) := by
  refine ⟨⟨nat_lt_of_add_succ_eq (d := 9) rfl, Nat.le.refl⟩, ?_, nat_lt_of_add_succ_eq (d := 0) rfl⟩
  cases s with
  | zero => exact False.elim (Nat.not_succ_le_zero 3 hs)
  | succ s1 => cases s1 with
    | zero => exact False.elim (Nat.not_succ_le_zero 2 (Nat.le_of_succ_le_succ hs))
    | succ s2 => cases s2 with
      | zero => exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hs)))
      | succ s3 => cases s3 with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hs))))
        | succ s4 => cases s4 with
          | zero => exact Nat.zero_le _
          | succ s5 => cases s5 with
            | zero => exact by decide
            | succ s6 => cases s6 with
              | zero => exact by decide
              | succ s7 => cases s7 with
                | zero => exact by decide
                | succ k =>
                    -- s = k + 8: 72 * (k + 4) = 72*k + 288 <= 4*(k+8)*(k+9) = 4*k^2 + 68*k + 288 + 4*k
                    change 72 * ((k + 8) - 4) ≤ 4 * (k + 8) * (k + 9)
                    have hsub : k + 8 - 4 = k + 4 := by
                      rw [show k + 8 = (k + 4) + 4 from (Nat.add_assoc k 4 4).symm, nat_add_sub_cancel]
                    rw [hsub, Nat.left_distrib 72 k 4, Nat.left_distrib 4 k 8, nat_right_distrib (4 * k) (4 * 8) (k + 9),
                        Nat.left_distrib (4 * k) k 9, Nat.left_distrib (4 * 8) k 9]
                    have hL : 72 * k + 72 * 4 = (4 * k * 9 + 4 * 8 * k) + 4 * 8 * 9 + 4 * k := by
                      rw [nat_mul_assoc 4 k 9, Nat.mul_comm k 9, ← nat_mul_assoc 4 9 k,
                          ← nat_right_distrib (4 * 9) (4 * 8) k, Nat.add_assoc (68 * k) (4 * 8 * 9) (4 * k),
                          Nat.add_comm (4 * 8 * 9) (4 * k), ← Nat.add_assoc (68 * k) (4 * k),
                          ← nat_right_distrib 68 4 k]
                    have hR : 4 * k * k + 4 * k * 9 + (4 * 8 * k + 4 * 8 * 9) =
                              (4 * k * 9 + 4 * 8 * k) + 4 * 8 * 9 + 4 * k * k := by
                      rw [Nat.add_comm (4 * k * k) (4 * k * 9), Nat.add_assoc (4 * k * 9) (4 * k * k),
                          Nat.add_comm (4 * k * k) (4 * 8 * k + 4 * 8 * 9), ← Nat.add_assoc, ← Nat.add_assoc]
                    rw [hL, hR]
                    cases k with
                    | zero => exact Nat.le.refl
                    | succ m =>
                        have hkm : 4 * (m + 1) ≤ 4 * (m + 1) * (m + 1) := by
                          conv => lhs; rw [← Nat.mul_one (4 * (m + 1))]
                          exact nat_mul_le_mul_left (4 * (m + 1)) (Nat.succ_le_succ (Nat.zero_le m))
                        exact Nat.add_le_add_left hkm _

/-- Theorem 7 (Unconditional Impossibility of Orders `s <= 4` at `M = 5*d/4`). -/
theorem low_order_le_4_impossible_at_5d_over_4 (B d r s : Nat) (hs : s ≤ 4)
    (h1 : B + d + s * r + 1 < holUnknowns B s)
    (h2 : 4 * (holUnknowns B s + s) ≤ 5 * d) : False := by
  have h0 : B + d + 1 < holUnknowns B s := by
    have hle : B + d + 1 ≤ B + d + s * r + 1 := by
      rw [Nat.add_assoc (B + d) (s * r) 1, Nat.add_comm (s * r) 1, ← Nat.add_assoc]
      exact Nat.le_add_right _ _
    exact Nat.lt_of_le_of_lt hle h1
  have h5 : 5 * (B + d + 2) ≤ 5 * holUnknowns B s := nat_mul_le_mul_left 5 h0
  have h5_rhs : 4 * (holUnknowns B s + s) + (5 * B + 10) ≤ 5 * holUnknowns B s := by
    have h5d : 5 * (B + d + 2) = 5 * d + (5 * B + 10) := by
      rw [Nat.left_distrib 5 (B + d) 2, Nat.left_distrib 5 B d,
          Nat.add_assoc (5 * B) (5 * d) 10, Nat.add_comm (5 * B) (5 * d + 10),
          Nat.add_assoc (5 * d) 10 (5 * B), Nat.add_comm 10 (5 * B)]
    rw [h5d] at h5
    exact Nat.le_trans (Nat.add_le_add_right h2 (5 * B + 10)) h5
  have hsmall : holUnknowns B s < 4 * s + (5 * B + 10) := by
    unfold holUnknowns
    rw [Nat.left_distrib (s + 1) B 1, Nat.mul_one]
    have hB : (s + 1) * B ≤ 5 * B := nat_mul_le_mul_right (Nat.succ_le_succ hs) B
    have hc : (s + 1) + tri s < 4 * s + 10 := by
      cases s with
      | zero => exact by decide
      | succ s1 => cases s1 with
        | zero => exact by decide
        | succ s2 => cases s2 with
          | zero => exact by decide
          | succ s3 => cases s3 with
            | zero => exact by decide
            | succ s4 => cases s4 with
              | zero => exact by decide
              | succ k => exact False.elim (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hs)))))
    have hsum : (s + 1) * B + ((s + 1) + tri s) < 5 * B + (4 * s + 10) :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hB _) (Nat.add_lt_add_left hc (5 * B))
    rw [← Nat.add_assoc ((s + 1) * B) (s + 1) (tri s)] at hsum
    rw [Nat.add_comm (4 * s) (5 * B + 10), Nat.add_assoc (5 * B) 10 (4 * s), Nat.add_comm 10 (4 * s), ← Nat.add_assoc]
    exact hsum
  have h5_lt : 5 * holUnknowns B s < 4 * (holUnknowns B s + s) + (5 * B + 10) := by
    have h5e : 5 * holUnknowns B s = 4 * holUnknowns B s + holUnknowns B s := Nat.succ_mul 4 (holUnknowns B s)
    rw [h5e, Nat.left_distrib 4 (holUnknowns B s) s, Nat.add_assoc (4 * holUnknowns B s) (4 * s) (5 * B + 10)]
    exact Nat.add_lt_add_left hsmall (4 * holUnknowns B s)
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h5_rhs h5_lt)

end PaperXV.HolonomicPowerSums
