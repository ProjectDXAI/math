-- Off-Diagonal Quotient-Matroid Filtration Suite Internal Core: Zero-Import, Literal-[]-Axiom Nat Arithmetic & Interpolation Helpers.
-- Uses only Lean 4 prelude (`Init.Prelude`), zero external imports, zero axioms.

namespace OffDiagonalMatroidFiltration.Internal

theorem zero_le_p (n : Nat) : 0 <= n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

theorem add_le_add_left_p (k : Nat) {a b : Nat} (h : a <= b) : k + a <= k + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

theorem add_le_add_right_p {a b : Nat} (h : a <= b) (k : Nat) : a + k <= b + k := by
  rw [Nat.add_comm a k, Nat.add_comm b k]
  exact add_le_add_left_p k h

theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d :=
  Nat.le_trans (add_le_add_right_p h1 c) (add_le_add_left_p b h2)

theorem le_add_right_p (a b : Nat) : a <= a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

theorem le_add_left_p (a b : Nat) : b <= a + b := by
  rw [Nat.add_comm]; exact le_add_right_p b a

theorem le_of_add_le_add_right_p : ∀ {a b c : Nat}, a + c <= b + c -> a <= b
  | _, _, 0, h => by rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | _, _, _ + 1, h => le_of_add_le_add_right_p (Nat.le_of_succ_le_succ h)

theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a <= c + b) : a <= b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact le_of_add_le_add_right_p h

theorem add_right_cancel_p : ∀ {a b c : Nat}, a + c = b + c -> a = b
  | _, _, 0, h => by rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | _, _, _ + 1, h => add_right_cancel_p (Nat.succ.inj h)

theorem add_left_cancel_p {a b c : Nat} (h : c + a = c + b) : a = b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact add_right_cancel_p h

theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : ∃ d, a + d = b := by
  induction h with
  | refl => exact Exists.intro 0 (Nat.add_zero a)
  | step _ ih =>
      cases ih with
      | intro d hd => exact Exists.intro (d + 1) (by rw [← Nat.add_assoc, hd])

theorem mul_le_mul_left_p (k : Nat) {a b : Nat} (h : a <= b) : k * a <= k * b := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl
  | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact add_le_add_p ih h

theorem mul_le_mul_right_p {a b : Nat} (h : a <= b) (k : Nat) : a * k <= b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact mul_le_mul_left_p k h

theorem mul_le_mul_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a * c <= b * d :=
  Nat.le_trans (mul_le_mul_right_p h1 c) (mul_le_mul_left_p b h2)

theorem le_of_mul_le_mul_left_p {k a b : Nat} (hk : 1 <= k) (h : k * a <= k * b) : a <= b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
      cases exists_add_of_le_p hba with
      | intro d hd =>
          cases d with
          | zero => rw [Nat.add_zero] at hd; rw [← hd]; exact Nat.le.refl
          | succ d' =>
              rw [← hd, Nat.left_distrib] at h
              have h2 : k * b + k * (d' + 1) <= k * b + 0 := by rw [Nat.add_zero]; exact h
              have hpos : 1 <= k * (d' + 1) := by
                have h1 := mul_le_mul_p hk (succ_le_succ_p (zero_le_p d'))
                rw [Nat.one_mul] at h1; exact h1
              exact absurd (Nat.le_trans hpos (le_of_add_le_add_left_p h2)) (Nat.not_succ_le_zero 0)

theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ _ ih => rw [Nat.succ_mul, right_distrib_p, Nat.succ_mul, ih]

theorem mul_left_comm_p (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc_p, Nat.mul_comm a b, mul_assoc_p]

theorem le_of_sq_le_sq_p {a b : Nat} (h : a * a <= b * b) : a <= b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
      cases exists_add_of_le_p hba with
      | intro d hd =>
          cases d with
          | zero => rw [Nat.add_zero] at hd; rw [← hd]; exact Nat.le.refl
          | succ d' =>
              rw [← hd] at h
              have h1 : (b + (d' + 1)) * (b + (d' + 1)) = b * b + ((d' + 1) * b + (b + (d' + 1)) * (d' + 1)) := by
                rw [Nat.left_distrib (b + (d' + 1)) b (d' + 1), right_distrib_p b (d' + 1) b, Nat.add_assoc]
              rw [h1] at h
              have h2 : (d' + 1) * b + (b + (d' + 1)) * (d' + 1) <= 0 :=
                le_of_add_le_add_left_p (c := b * b) (by rw [Nat.add_zero]; exact h)
              have h3 : 1 <= (b + (d' + 1)) * (d' + 1) := by
                have h0 := mul_le_mul_p (Nat.le_trans (succ_le_succ_p (zero_le_p d')) (le_add_left_p b (d' + 1)))
                             (succ_le_succ_p (zero_le_p d'))
                rw [Nat.one_mul] at h0; exact h0
              exact absurd (Nat.le_trans (Nat.le_trans h3 (le_add_left_p _ _)) h2) (Nat.not_succ_le_zero 0)

theorem le_of_cube_le_cube_p {a b : Nat} (h : a * a * a <= b * b * b) : a <= b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
      cases exists_add_of_le_p hba with
      | intro d hd =>
          cases d with
          | zero => rw [Nat.add_zero] at hd; rw [← hd]; exact Nat.le.refl
          | succ d' =>
              have hsq : b * b + (d' + 1) <= (b + (d' + 1)) * (b + (d' + 1)) := by
                rw [Nat.left_distrib (b + (d' + 1)) b (d' + 1), right_distrib_p b (d' + 1) b, Nat.add_assoc]
                have hd1 : d' + 1 <= (b + (d' + 1)) * (d' + 1) := by
                  have h0 := mul_le_mul_left_p (d' + 1) (Nat.le_trans (succ_le_succ_p (zero_le_p d')) (le_add_left_p b (d' + 1)))
                  rw [Nat.mul_one, Nat.mul_comm] at h0; exact h0
                exact add_le_add_left_p (b * b) (Nat.le_trans hd1 (le_add_left_p _ _))
              rw [← hd] at h
              have hlt := Nat.le_trans (mul_le_mul_right_p hsq (b + (d' + 1))) h
              rw [right_distrib_p, Nat.left_distrib (b * b) b (d' + 1), Nat.add_assoc] at hlt
              have h0 : b * b * (d' + 1) + (d' + 1) * (b + (d' + 1)) <= 0 :=
                le_of_add_le_add_left_p (c := b * b * b) (by rw [Nat.add_zero]; exact hlt)
              have hpos : 1 <= (d' + 1) * (b + (d' + 1)) := by
                have h1 := mul_le_mul_p (succ_le_succ_p (zero_le_p d'))
                             (Nat.le_trans (succ_le_succ_p (zero_le_p d')) (le_add_left_p b (d' + 1)))
                rw [Nat.one_mul] at h1; exact h1
              exact absurd (Nat.le_trans (Nat.le_trans hpos (le_add_left_p _ _)) h0) (Nat.not_succ_le_zero 0)

theorem nat_eq_of_beq_true : ∀ {a b : Nat}, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq_true h)

theorem nat_le_of_ble_true : ∀ {a b : Nat}, Nat.ble a b = true -> a <= b
  | 0, b, _ => zero_le_p b
  | _ + 1, 0, h => by cases h
  | _ + 1, _ + 1, h => succ_le_succ_p (nat_le_of_ble_true h)

theorem succ_sub_succ_p (u v : Nat) : (u + 1) - (v + 1) = u - v := by
  induction v with
  | zero => rfl
  | succ _ ih => show Nat.pred ((u + 1) - (_ + 1)) = Nat.pred (u - _); rw [ih]

theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => exact Nat.add_zero a
  | succ _ ih => rw [← Nat.add_assoc, succ_sub_succ_p]; exact ih

theorem affine_le_of_endpoints_p {A0 B0 a1 b1 x M : Nat}
    (hx : x <= M) (h0 : A0 <= B0) (hM : A0 + a1 * M <= B0 + b1 * M) :
    A0 + a1 * x <= B0 + b1 * x := by
  cases M with
  | zero =>
      have hx0 : x = 0 := Nat.eq_zero_of_le_zero hx
      rw [hx0, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exact h0
  | succ M' =>
      let M1 := M' + 1
      cases exists_add_of_le_p (hx : x <= M1) with
      | intro y hy =>
          have hcomb := add_le_add_p (mul_le_mul_left_p y h0) (mul_le_mul_left_p x hM)
          have hl : y * A0 + x * (A0 + a1 * M1) = M1 * (A0 + a1 * x) := by
            rw [Nat.left_distrib x A0 (a1 * M1), ← Nat.add_assoc, ← right_distrib_p y x A0,
                Nat.add_comm y x, hy, Nat.left_distrib M1 A0 (a1 * x),
                ← mul_assoc_p x a1 M1, Nat.mul_comm x a1, mul_assoc_p a1 x M1,
                Nat.mul_comm x M1, ← mul_assoc_p a1 M1 x, Nat.mul_comm a1 M1, mul_assoc_p M1 a1 x]
          have hr : y * B0 + x * (B0 + b1 * M1) = M1 * (B0 + b1 * x) := by
            rw [Nat.left_distrib x B0 (b1 * M1), ← Nat.add_assoc, ← right_distrib_p y x B0,
                Nat.add_comm y x, hy, Nat.left_distrib M1 B0 (b1 * x),
                ← mul_assoc_p x b1 M1, Nat.mul_comm x b1, mul_assoc_p b1 x M1,
                Nat.mul_comm x M1, ← mul_assoc_p b1 M1 x, Nat.mul_comm b1 M1, mul_assoc_p M1 b1 x]
          rw [hl, hr] at hcomb
          exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p M')) hcomb

end OffDiagonalMatroidFiltration.Internal
