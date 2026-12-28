/-
  Paper XXV Leaf 1: PluckerInvarianceAndStirlingCore.lean
  Zero-import, literal empty-axiom ([]) Lean 4.37.1 formalization of:
    1. Primitive Plucker-height invariance under zero-column adjunction,
       column repetition, and nonzero rational/integral basis-change scaling.
    2. Structural properties of Stirling numbers of the second kind S(n, k):
       diagonal unitriangularity, vanishing above diagonal, and closed form
       for k = 2 (rank-1 resonance flats W_{1,1}(n) = 2^n - 1).
-/

namespace ResonanceWhitney.PluckerCore

private theorem zero_le_p (n : Nat) : 0 ≤ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

private theorem succ_le_succ_p {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem add_le_add_right_p {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  induction c with
  | zero => exact h
  | succ _ ih => exact succ_le_succ_p ih

private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a ≤ b) : c + a ≤ c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact add_le_add_right_p h c

private theorem add_le_add_p {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (add_le_add_right_p h1 c) (add_le_add_left_p b h2)

private theorem mul_le_mul_left_p (n : Nat) {a b : Nat} (h : a ≤ b) : n * a ≤ n * b := by
  induction n with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl
  | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact add_le_add_p ih h

private theorem mul_le_mul_p {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  have hr : a * c ≤ b * c := by rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact mul_le_mul_left_p c h1
  exact Nat.le_trans hr (mul_le_mul_left_p b h2)

private theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem exists_add_of_le_p {a b : Nat} (h : a ≤ b) : ∃ d : Nat, a + d = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => cases ih with | intro d hd => exact ⟨d + 1, by rw [← Nat.add_assoc, hd]⟩

private theorem mul_left_cancel_p {k a b : Nat} (hk : 1 ≤ k) (h : k * a = k * b) : a = b := by
  have hle : ∀ {x y : Nat}, k * x ≤ k * y → x ≤ y := by
    intro x y hxy
    cases Nat.le_total x y with
    | inl h1 => exact h1
    | inr h2 =>
      cases exists_add_of_le_p h2 with
      | intro d hd =>
        cases d with
        | zero => rw [Nat.add_zero] at hd; rw [← hd]; exact Nat.le.refl
        | succ m =>
          rw [← hd, Nat.left_distrib] at hxy
          have h0 : k * y + k * (m + 1) ≤ k * y + 0 := by rw [Nat.add_zero]; exact hxy
          have h1 : 1 ≤ k * (m + 1) := mul_le_mul_p hk (succ_le_succ_p (zero_le_p m))
          exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans h1 (le_of_add_le_add_left_p h0)))
  exact Nat.le_antisymm (hle (by rw [h]; exact Nat.le.refl)) (hle (by rw [h]; exact Nat.le.refl))

private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ _ ih => change a * b * _ + a * b = a * (b * _ + b); rw [Nat.left_distrib, ih]

/-- Binary maximum on Nat defined structurally via Nat.ble. -/
def maxNat (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

private theorem ble_eq_true_of_le (a b : Nat) (h : a ≤ b) : Nat.ble a b = true := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a h)
    | succ b => exact ih b (Nat.le_of_succ_le_succ h)

private theorem le_of_ble_eq_false (a b : Nat) (h : Nat.ble a b = false) : b ≤ a := by
  induction a generalizing b with
  | zero => exact Bool.noConfusion h
  | succ a ih =>
    cases b with
    | zero => exact zero_le_p (a + 1)
    | succ b => exact succ_le_succ_p (ih b h)

theorem maxNat_zero_left (a : Nat) : maxNat 0 a = a := rfl

theorem maxNat_self (a : Nat) : maxNat a a = a := by
  unfold maxNat
  rw [ble_eq_true_of_le a a Nat.le.refl]
  rfl

theorem maxNat_idem_left (a b : Nat) : maxNat a (maxNat a b) = maxNat a b := by
  cases h : Nat.ble a b with
  | true =>
    have h1 : maxNat a b = b := by unfold maxNat; rw [h]; rfl
    rw [h1]; unfold maxNat; rw [h]; rfl
  | false =>
    have h1 : maxNat a b = a := by unfold maxNat; rw [h]; rfl
    rw [h1]; exact maxNat_self a

theorem maxNat_mul_left (k a b : Nat) : maxNat (k * a) (k * b) = k * maxNat a b := by
  have hble_gt : ∀ u q : Nat, Nat.ble (u + (q + 1)) u = false := by
    intro u
    induction u with
    | zero => intro _; rfl
    | succ u ih =>
      intro q
      have hrw : (u + 1) + (q + 1) = (u + (q + 1)) + 1 := by
        rw [Nat.add_assoc u 1 (q + 1), Nat.add_comm 1 (q + 1), ← Nat.add_assoc]
      rw [hrw]; exact ih q
  cases k with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]; rfl
  | succ m =>
    cases h : Nat.ble a b with
    | true =>
      have hab : a ≤ b := by
        cases Nat.le_total a b with
        | inl h1 => exact h1
        | inr h2 =>
          cases exists_add_of_le_p h2 with
          | intro d hd =>
            cases d with
            | zero => rw [Nat.add_zero] at hd; rw [hd]; exact Nat.le.refl
            | succ r => rw [← hd, hble_gt b r] at h; exact Bool.noConfusion h
      have h1 : maxNat a b = b := by unfold maxNat; rw [h]; rfl
      rw [h1]; unfold maxNat
      rw [ble_eq_true_of_le _ _ (mul_le_mul_left_p (m + 1) hab)]; rfl
    | false =>
      have hba : b ≤ a := le_of_ble_eq_false a b h
      have h1 : maxNat a b = a := by unfold maxNat; rw [h]; rfl
      rw [h1]
      cases exists_add_of_le_p hba with
      | intro d hd =>
        cases d with
        | zero => rw [Nat.add_zero] at hd; rw [← hd]; exact maxNat_self ((m + 1) * b)
        | succ r =>
          have hpos : 1 ≤ (m + 1) * (r + 1) :=
            mul_le_mul_p (succ_le_succ_p (zero_le_p m)) (succ_le_succ_p (zero_le_p r))
          cases exists_add_of_le_p hpos with
          | intro q hq =>
            unfold maxNat
            rw [← hd, Nat.left_distrib, ← hq, Nat.add_comm 1 q, hble_gt ((m + 1) * b) q]; rfl

/-- Maximum minor magnitude and scaled minor list. -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => maxNat x (listMax xs)

def scaleList (k : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (k * x) :: scaleList k xs

def dvdNat (d x : Nat) : Prop := ∃ q : Nat, x = d * q

def allDvd (d : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => dvdNat d x ∧ allDvd d xs

/-- Invariance of Plucker minor max and common divisors under zero-column adjunction
    and duplicate-column repetition. -/
theorem plucker_zero_and_duplicate_invariance (d x : Nat) (xs : List Nat) :
    listMax (0 :: xs) = listMax xs ∧
    listMax (x :: x :: xs) = listMax (x :: xs) ∧
    (allDvd d xs → allDvd d (0 :: xs)) ∧
    (allDvd d (x :: xs) → allDvd d (x :: x :: xs)) := by
  refine ⟨maxNat_zero_left (listMax xs), maxNat_idem_left x (listMax xs), ?_, ?_⟩
  · intro h; exact ⟨⟨0, (Nat.mul_zero d).symm⟩, h⟩
  · intro h; exact ⟨h.1, h⟩

/-- Basis-change scaling invariance: multiplying every minor by torsion index g >= 1
    scales listMax by g and bijectively scales all common divisors by g. -/
theorem plucker_basis_scaling_invariance (g d : Nat) (hg : 1 ≤ g) (xs : List Nat) :
    listMax (scaleList g xs) = g * listMax xs ∧
    (allDvd d xs → allDvd (g * d) (scaleList g xs)) ∧
    (allDvd (g * d) (scaleList g xs) → allDvd d xs) := by
  induction xs with
  | nil =>
    refine ⟨(Nat.mul_zero g).symm, fun _ => True.intro, fun _ => True.intro⟩
  | cons x xt ih =>
    dsimp [listMax, scaleList, allDvd]
    refine ⟨by rw [ih.1, maxNat_mul_left], ?_, ?_⟩
    · intro h; cases h.1 with | intro q hq => exact ⟨⟨q, by rw [hq, mul_assoc_p g d q]⟩, ih.2.1 h.2⟩
    · intro h; cases h.1 with | intro q hq =>
        rw [mul_assoc_p g d q] at hq
        exact ⟨⟨q, mul_left_cancel_p hg hq⟩, ih.2.2 h.2⟩

/-- Stirling numbers of the second kind S(n, k) and integer powers. -/
def stirlingS2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirlingS2 n (k + 1) + stirlingS2 n k

def powNat (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => powNat a n * a

theorem stirlingS2_gt : ∀ n k : Nat, n < k → stirlingS2 n k = 0
  | 0, 0, h => False.elim (Nat.not_succ_le_zero 0 h)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | n + 1, k + 1, h => by
    dsimp [stirlingS2]
    have h1 : n < k := Nat.le_of_succ_le_succ h
    rw [stirlingS2_gt n (k + 1) (Nat.le.step h1), stirlingS2_gt n k h1, Nat.mul_zero]

theorem stirlingS2_diag : ∀ k : Nat, stirlingS2 k k = 1
  | 0 => rfl
  | k + 1 => by
    dsimp [stirlingS2]
    rw [stirlingS2_gt k (k + 1) Nat.le.refl, stirlingS2_diag k, Nat.mul_zero, Nat.zero_add]

/-- Exact closed form for rank-1 resonance Whitney number W_{1,1}(n) = S(n+1, 2) = 2^n - 1. -/
theorem whitney1_stirlingS2_two_closed_form : ∀ n : Nat,
    stirlingS2 (n + 1) 2 + 1 = powNat 2 n
  | 0 => rfl
  | n + 1 => by
    change (2 * stirlingS2 (n + 1) 2 + stirlingS2 (n + 1) 1) + 1 = powNat 2 n * 2
    have hs1 : ∀ m : Nat, stirlingS2 (m + 1) 1 = 1 := by
      intro m; induction m with | zero => rfl | succ m ih => change 1 * stirlingS2 (m + 1) 1 + 0 = 1; rw [ih, Nat.one_mul]
    rw [hs1 n, Nat.add_assoc]
    change 2 * stirlingS2 (n + 1) 2 + 2 * 1 = powNat 2 n * 2
    rw [← Nat.left_distrib 2 (stirlingS2 (n + 1) 2) 1, whitney1_stirlingS2_two_closed_form n, Nat.mul_comm]

end ResonanceWhitney.PluckerCore
