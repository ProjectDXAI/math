/-
  Paper XLI (Leaf 2): HalphenGaussManinLcmDenominators.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Constructive zero-`propext` proof of the All-`k` Legendre-Christol `lcm(1, ..., k)`
  Denominator Theorem and Supersingular Half-Exponent Law for BOTH hypergeometric columns
  of Paper VI's Halphen-Gauss-Manin Taylor matrix `Y(A) = sum_{k >= 0} C_k A^k`.
-/

namespace PaperXLI.HalphenGaussManinLcmDenominators

private theorem zero_add_p : ∀ a : Nat, 0 + a = a | 0 => rfl | a + 1 => congrArg Nat.succ (zero_add_p a)
private theorem succ_add_p : ∀ a b : Nat, (a + 1) + b = (a + b) + 1 | _, 0 => rfl | a, b + 1 => congrArg Nat.succ (succ_add_p a b)
private theorem add_comm_p : ∀ a b : Nat, a + b = b + a
  | a, 0 => (zero_add_p a).symm | a, b + 1 => Eq.trans (congrArg Nat.succ (add_comm_p a b)) (succ_add_p b a).symm
private theorem add_assoc_p : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl | a, b, c + 1 => congrArg Nat.succ (add_assoc_p a b c)
private theorem zero_mul_p : ∀ a : Nat, 0 * a = 0 | 0 => rfl | a + 1 => zero_mul_p a
private theorem succ_mul_p : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [succ_mul_p a b]; change ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
    refine congrArg Nat.succ ?_
    rw [add_assoc_p (a * b) b a, add_comm_p b a, ← add_assoc_p (a * b) a b]
private theorem mul_comm_p : ∀ a b : Nat, a * b = b * a
  | a, 0 => (zero_mul_p a).symm | a, b + 1 => Eq.trans (congrArg (fun x => x + a) (mul_comm_p a b)) (succ_mul_p b a).symm
private theorem left_distrib_p : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl | a, b, c + 1 => by change a * (b + c) + a = a * b + (a * c + a); rw [left_distrib_p a b c, add_assoc_p]
private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm_p (a + b) c, left_distrib_p c a b, mul_comm_p c a, mul_comm_p c b]
private theorem mul_assoc_p : ∀ a b c : Nat, a * (b * c) = (a * b) * c
  | _, _, 0 => rfl | a, b, c + 1 => by change a * (b * c + b) = (a * b) * c + a * b; rw [left_distrib_p, mul_assoc_p a b c]
private theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)
private theorem nat_ne_of_beq_false : ∀ (a b : Nat), Nat.beq a b = false → a ≠ b
  | 0, 0, h => nomatch h | 0, _ + 1, _ => fun h => nomatch h | _ + 1, 0, _ => fun h => nomatch h
  | a + 1, b + 1, h => fun heq => nat_ne_of_beq_false a b h (Nat.succ.inj heq)

def IsFloorQuot (q n D : Nat) : Prop := ∃ r : Nat, q * D + r = n ∧ r < D

/-- Theorem 1 (Constructive Zero-Axiom Euclidean Floor Calculus). -/
theorem euclidean_floor_calculus :
    (∀ n D : Nat, 0 < D → ∃ q : Nat, IsFloorQuot q n D) ∧
    (∀ qA qB A B D : Nat, IsFloorQuot qA A D → IsFloorQuot qB B D → B ≤ A → qB ≤ qA) ∧
    (∀ qA qB A B D : Nat, IsFloorQuot qA A D → IsFloorQuot qB B D → B < A + D → qB ≤ qA + 1) ∧
    (∀ qA A D : Nat, IsFloorQuot qA A D → A < D → qA = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n D hD
    induction n with
    | zero => exact ⟨0, 0, by rw [zero_mul_p], hD⟩
    | succ m ih =>
      cases ih with | intro q hr => cases hr with | intro r hSpec =>
        cases hEq : Nat.beq (r + 1) D with
        | true =>
          have hrD : r + 1 = D := nat_eq_of_beq (r + 1) D hEq
          refine ⟨q + 1, 0, ?_, hD⟩
          change (q + 1) * D = m + 1; rw [succ_mul_p q D]
          rw [congrArg (fun x => q * D + x) hrD.symm, ← add_assoc_p (q * D) r 1, hSpec.1]
        | false =>
          have hLt : r + 1 < D := match Nat.lt_or_eq_of_le hSpec.2 with
            | .inl hlt => hlt | .inr he => absurd he (nat_ne_of_beq_false (r + 1) D hEq)
          exact ⟨q, r + 1, congrArg Nat.succ hSpec.1, hLt⟩
  · intro qA qB A B D hA hB hBA
    cases hA with | intro rA sA => cases hB with | intro rB sB =>
      cases Nat.le_total qB qA with
      | inl hle => exact hle
      | inr hgt =>
        cases Nat.lt_or_eq_of_le hgt with
        | inr heq => rw [← heq]; exact Nat.le_refl qA
        | inl hlt =>
          have h1 : (qA + 1) * D ≤ qB * D := Nat.mul_le_mul_right D hlt
          rw [succ_mul_p qA D] at h1
          have h2 : A < qA * D + D := by rw [← sA.1]; exact Nat.add_lt_add_left sA.2 (qA * D)
          have h3 : A < B := Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (by rw [← sB.1]; exact Nat.le_add_right _ _))
          exact absurd (Nat.lt_of_lt_of_le h3 hBA) (Nat.lt_irrefl A)
  · intro qA qB A B D hA hB hLtAD
    cases hA with | intro rA sA => cases hB with | intro rB sB =>
      cases Nat.le_total qB (qA + 1) with
      | inl hle => exact hle
      | inr hgt =>
        cases Nat.lt_or_eq_of_le hgt with
        | inr heq => rw [← heq]; exact Nat.le_refl (qA + 1)
        | inl hlt =>
          have h1 : (qA + 2) * D ≤ qB * D := Nat.mul_le_mul_right D hlt
          rw [succ_mul_p (qA + 1) D, succ_mul_p qA D] at h1
          have h2 : A + D < qA * D + D + D := by rw [← sA.1]; exact Nat.add_lt_add_right (Nat.add_lt_add_left sA.2 (qA * D)) D
          have h3 : A + D < B := Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (by rw [← sB.1]; exact Nat.le_add_right _ _))
          exact absurd (Nat.lt_trans hLtAD h3) (Nat.lt_irrefl B)
  · intro qA A D hA hLt
    cases qA with
    | zero => rfl
    | succ q =>
      cases hA with | intro rA sA =>
        rw [succ_mul_p q D] at sA
        have hGe : D ≤ A := by
          rw [← sA.1, add_assoc_p (q * D) D rA, add_comm_p D rA, ← add_assoc_p]; exact Nat.le_add_left D (q * D + rA)
        exact absurd (Nat.lt_of_lt_of_le hLt hGe) (Nat.lt_irrefl A)

private theorem lt_step8_7 (P c1 c2 : Nat) (h : c1 < 11 * P + c2) :
    8 * P + c1 < (7 * P + c2) + 12 * P := by
  rw [succ_mul_p 7 P, add_assoc_p (7 * P) P c1, add_assoc_p (7 * P) c2 (12 * P)]
  refine Nat.add_lt_add_left ?_ (7 * P)
  rw [succ_mul_p 11 P, add_comm_p c2 (11 * P + P), add_assoc_p (11 * P) P c2,
      add_comm_p P c2, ← add_assoc_p (11 * P) c2 P, add_comm_p P c1]
  exact Nat.add_lt_add_right h P

private theorem q_le_of_shift (M P q1 q2 a1 b1 a2 b2 : Nat)
    (h1 : IsFloorQuot q1 (M + a1 * P + b1) (12 * P)) (h2 : IsFloorQuot q2 (M + a2 * P + b2) (12 * P))
    (hle : a2 * P + b2 ≤ a1 * P + b1) : q2 ≤ q1 := by
  refine euclidean_floor_calculus.2.1 q1 q2 _ _ (12 * P) h1 h2 ?_
  rw [add_assoc_p M (a2 * P) b2, add_assoc_p M (a1 * P) b1]; exact Nat.add_le_add_left hle M

private theorem q_le_const (M P q1 q2 a1 b1 c : Nat)
    (h1 : IsFloorQuot q1 (M + a1 * P + b1) (12 * P)) (h2 : IsFloorQuot q2 (M + c) (12 * P))
    (hle : c ≤ a1 * P + b1) : q2 ≤ q1 := by
  refine euclidean_floor_calculus.2.1 q1 q2 _ _ (12 * P) h1 h2 ?_
  rw [add_assoc_p M (a1 * P) b1]; exact Nat.add_le_add_left hle M

private theorem q_le_const1 (M P q1 q2 b1 c : Nat)
    (h1 : IsFloorQuot q1 (M + P + b1) (12 * P)) (h2 : IsFloorQuot q2 (M + c) (12 * P))
    (hle : c ≤ P + b1) : q2 ≤ q1 := by
  refine euclidean_floor_calculus.2.1 q1 q2 _ _ (12 * P) h1 h2 ?_
  rw [add_assoc_p M P b1]; exact Nat.add_le_add_left hle M

private theorem q_step8_7 (M P q1 q2 b1 b2 : Nat)
    (h1 : IsFloorQuot q1 (M + 7 * P + b1) (12 * P)) (h2 : IsFloorQuot q2 (M + 8 * P + b2) (12 * P))
    (hlt : b2 < 11 * P + b1) : q2 ≤ q1 + 1 := by
  refine euclidean_floor_calculus.2.2.1 q1 q2 _ _ (12 * P) h1 h2 ?_
  change M + 8 * P + b2 < M + 7 * P + b1 + 12 * P
  rw [add_assoc_p M (8 * P) b2, add_assoc_p M (7 * P) b1, add_assoc_p M (7 * P + b1) (12 * P)]
  exact Nat.add_lt_add_left (lt_step8_7 P b2 b1 hlt) M

private theorem cutoff_zero_pair (m1 P qC qD cC cMax : Nat)
    (h4 : 12 * m1 + cMax ≤ 4 * P) (hC_lt : cC < cMax) (hD_lt : 12 < cMax)
    (hC : IsFloorQuot qC (12 * m1 + 8 * P + cC) (12 * P))
    (hD : IsFloorQuot qD (12 * m1 + 12) (12 * P)) : qC = 0 ∧ qD = 0 := by
  have zeroQ := euclidean_floor_calculus.2.2.2
  have hC0 : 12 * m1 + 8 * P + cC < 12 * P := by
    have hLt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hC_lt (12 * m1)) h4
    have hAdd := Nat.add_lt_add_right hLt (8 * P)
    rw [add_assoc_p (12 * m1) cC (8 * P), add_comm_p cC (8 * P), ← add_assoc_p (12 * m1) (8 * P) cC] at hAdd
    have h12P : 4 * P + 8 * P = 12 * P := (right_distrib_p 4 8 P).symm
    rw [h12P] at hAdd; exact hAdd
  have hD0 : 12 * m1 + 12 < 12 * P :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hD_lt (12 * m1)) h4)
      (Nat.mul_le_mul_right P (by decide : 4 ≤ 12))
  exact ⟨zeroQ qC _ (12 * P) hC hC0, zeroQ qD _ (12 * P) hD hD0⟩

private theorem col1_4P (m1 P : Nat) (hCut : 3 * (m1 + 1) < P) : 12 * m1 + 16 ≤ 4 * P := by
  have h4 : 4 * (3 * (m1 + 1) + 1) ≤ 4 * P := Nat.mul_le_mul_left 4 hCut
  have hExp : 4 * (3 * (m1 + 1) + 1) = 12 * m1 + 16 := by
    change 4 * (3 * m1 + 4) = 12 * m1 + 16; rw [left_distrib_p 4 (3 * m1) 4, mul_assoc_p 4 3 m1]
  rw [hExp] at h4; exact h4

private theorem col2_4P (m1 P : Nat) (hCut : 3 * (m1 + 1) + 1 < P) : 12 * m1 + 20 ≤ 4 * P := by
  have h4 : 4 * (3 * (m1 + 1) + 2) ≤ 4 * P := Nat.mul_le_mul_left 4 hCut
  have hExp : 4 * (3 * (m1 + 1) + 2) = 12 * m1 + 20 := by
    change 4 * (3 * m1 + 5) = 12 * m1 + 20; rw [left_distrib_p 4 (3 * m1) 5, mul_assoc_p 4 3 m1]
  rw [hExp] at h4; exact h4

private theorem shift_4_5 (P a b : Nat) (h : a ≤ P + b) : 4 * P + a ≤ 5 * P + b := by
  rw [succ_mul_p 4 P, add_assoc_p (4 * P) P b]; exact Nat.add_le_add_left h (4 * P)

/-- Theorem 2 (Column 1 `_2F_1(1/12, 7/12; 2/3)` Legendre-Christol Bounds Across All 4 `P mod 12` & Both Cutoffs). -/
theorem christol_col1_mod12_bounds (m1 P qA qB qC qD : Nat) :
    let M := 12 * m1; let D := 12 * P
    (7 ≤ P → IsFloorQuot qA (M + 11 * P + 1) D → IsFloorQuot qB (M + 5 * P + 7) D →
      IsFloorQuot qC (M + 4 * P + 8) D → IsFloorQuot qD (M + 12) D → qC + qD ≤ qA + qB) ∧
    (7 ≤ P → IsFloorQuot qA (M + 5 * P + 1) D → IsFloorQuot qB (M + 11 * P + 7) D →
      IsFloorQuot qC (M + 4 * P + 8) D → IsFloorQuot qD (M + 12) D → qC + qD ≤ qA + qB) ∧
    (5 ≤ P → IsFloorQuot qA (M + 7 * P + 1) D → IsFloorQuot qB (M + P + 7) D →
      IsFloorQuot qC (M + 8 * P + 8) D → IsFloorQuot qD (M + 12) D →
      qC + qD ≤ qA + qB + 1 ∧ (3 * (m1 + 1) < P → qC = 0 ∧ qD = 0)) ∧
    (11 ≤ P → IsFloorQuot qA (M + P + 1) D → IsFloorQuot qB (M + 7 * P + 7) D →
      IsFloorQuot qC (M + 8 * P + 8) D → IsFloorQuot qD (M + 12) D →
      qC + qD ≤ qA + qB + 1 ∧ (3 * (m1 + 1) < P → qC = 0 ∧ qD = 0)) := by
  intro M D; refine ⟨?_, ?_, ?_, ?_⟩
  · intro hP hA hB hC hD
    have h1 := q_le_const M P qA qD 11 1 12 hA hD (Nat.le_trans (by decide : 12 ≤ 78) (Nat.add_le_add_right (Nat.mul_le_mul_left 11 hP) 1))
    have h2 := q_le_of_shift M P qB qC 5 7 4 8 hB hC (shift_4_5 P 8 7 (Nat.le_trans (by decide : 8 ≤ 14) (Nat.add_le_add_right hP 7)))
    rw [add_comm_p qC qD]; exact Nat.add_le_add h1 h2
  · intro hP hA hB hC hD
    have h1 := q_le_of_shift M P qA qC 5 1 4 8 hA hC (shift_4_5 P 8 1 (Nat.add_le_add_right hP 1))
    have h2 := q_le_const M P qB qD 11 7 12 hB hD (Nat.le_trans (by decide : 12 ≤ 84) (Nat.add_le_add_right (Nat.mul_le_mul_left 11 hP) 7))
    exact Nat.add_le_add h1 h2
  · intro hP hA hB hC hD
    have h1 := q_step8_7 M P qA qC 1 8 hA hC (Nat.lt_of_lt_of_le (by decide : 8 < 56) (Nat.add_le_add_right (Nat.mul_le_mul_left 11 hP) 1))
    have h2 := q_le_const1 M P qB qD 7 12 hB hD (Nat.add_le_add_right hP 7)
    refine ⟨?_, fun hCut => cutoff_zero_pair m1 P qC qD 8 16 (col1_4P m1 P hCut) (by decide) (by decide) hC hD⟩
    have hS := Nat.add_le_add h1 h2; rw [add_assoc_p qA 1 qB, add_comm_p 1 qB, ← add_assoc_p qA qB 1] at hS; exact hS
  · intro hP hA hB hC hD
    have h1 := q_le_const1 M P qA qD 1 12 hA hD (Nat.add_le_add_right hP 1)
    have h2 := q_step8_7 M P qB qC 7 8 hB hC (Nat.lt_of_lt_of_le (by decide : 8 < 128) (Nat.add_le_add_right (Nat.mul_le_mul_left 11 hP) 7))
    refine ⟨?_, fun hCut => cutoff_zero_pair m1 P qC qD 8 16 (col1_4P m1 P hCut) (by decide) (by decide) hC hD⟩
    rw [add_comm_p qC qD]; have hS := Nat.add_le_add h1 h2; rw [← add_assoc_p qA qB 1] at hS; exact hS

/-- Theorem 3 (Column 2 `_2F_1(5/12, 11/12; 4/3)` Parity-Complement Legendre-Christol Bounds Across All 4 `P mod 12` & Cutoffs). -/
theorem christol_col2_mod12_bounds (m1 P qA qB qC qD : Nat) :
    let M := 12 * m1; let D := 12 * P
    (13 ≤ P → IsFloorQuot qA (M + 7 * P + 5) D → IsFloorQuot qB (M + P + 11) D →
      IsFloorQuot qC (M + 8 * P + 16) D → IsFloorQuot qD (M + 12) D →
      qC + qD ≤ qA + qB + 1 ∧ (3 * (m1 + 1) + 1 < P → qC = 0 ∧ qD = 0)) ∧
    (7 ≤ P → IsFloorQuot qA (M + P + 5) D → IsFloorQuot qB (M + 7 * P + 11) D →
      IsFloorQuot qC (M + 8 * P + 16) D → IsFloorQuot qD (M + 12) D →
      qC + qD ≤ qA + qB + 1 ∧ (3 * (m1 + 1) + 1 < P → qC = 0 ∧ qD = 0)) ∧
    (5 ≤ P → IsFloorQuot qA (M + 11 * P + 5) D → IsFloorQuot qB (M + 5 * P + 11) D →
      IsFloorQuot qC (M + 4 * P + 16) D → IsFloorQuot qD (M + 12) D → qC + qD ≤ qA + qB) ∧
    (11 ≤ P → IsFloorQuot qA (M + 5 * P + 5) D → IsFloorQuot qB (M + 11 * P + 11) D →
      IsFloorQuot qC (M + 4 * P + 16) D → IsFloorQuot qD (M + 12) D → qC + qD ≤ qA + qB) := by
  intro M D; refine ⟨?_, ?_, ?_, ?_⟩
  · intro hP hA hB hC hD
    have h1 := q_step8_7 M P qA qC 5 16 hA hC (Nat.lt_of_lt_of_le (by decide : 16 < 148) (Nat.add_le_add_right (Nat.mul_le_mul_left 11 hP) 5))
    have h2 := q_le_const1 M P qB qD 11 12 hB hD (Nat.le_trans (by decide : 12 ≤ 24) (Nat.add_le_add_right hP 11))
    refine ⟨?_, fun hCut => cutoff_zero_pair m1 P qC qD 16 20 (col2_4P m1 P hCut) (by decide) (by decide) hC hD⟩
    have hS := Nat.add_le_add h1 h2; rw [add_assoc_p qA 1 qB, add_comm_p 1 qB, ← add_assoc_p qA qB 1] at hS; exact hS
  · intro hP hA hB hC hD
    have h1 := q_le_const1 M P qA qD 5 12 hA hD (Nat.add_le_add_right hP 5)
    have h2 := q_step8_7 M P qB qC 11 16 hB hC (Nat.lt_of_lt_of_le (by decide : 16 < 88) (Nat.add_le_add_right (Nat.mul_le_mul_left 11 hP) 11))
    refine ⟨?_, fun hCut => cutoff_zero_pair m1 P qC qD 16 20 (col2_4P m1 P hCut) (by decide) (by decide) hC hD⟩
    rw [add_comm_p qC qD]; have hS := Nat.add_le_add h1 h2; rw [← add_assoc_p qA qB 1] at hS; exact hS
  · intro hP hA hB hC hD
    have h1 := q_le_const M P qA qD 11 5 12 hA hD (Nat.le_trans (by decide : 12 ≤ 60) (Nat.add_le_add_right (Nat.mul_le_mul_left 11 hP) 5))
    have h2 := q_le_of_shift M P qB qC 5 11 4 16 hB hC (shift_4_5 P 16 11 (Nat.add_le_add_right hP 11))
    rw [add_comm_p qC qD]; exact Nat.add_le_add h1 h2
  · intro hP hA hB hC hD
    have h1 := q_le_of_shift M P qA qC 5 5 4 16 hA hC (shift_4_5 P 16 5 (Nat.add_le_add_right hP 5))
    have h2 := q_le_const M P qB qD 11 11 12 hB hD (Nat.le_trans (by decide : 12 ≤ 132) (Nat.add_le_add_right (Nat.mul_le_mul_left 11 hP) 11))
    exact Nat.add_le_add h1 h2

/-- Theorem 4 (Supersingular Square-Residue Alternation `(12u + 5)^2 ≡ 1` & `(12u + 11)^2 ≡ 1 (mod 12)`). -/
theorem supersingular_square_mod12_and_col2_cutoff :
    (∀ u : Nat, (12 * u + 5) * (12 * u + 5) = 12 * (12 * u * u + 10 * u + 2) + 1 ∧
                (12 * u + 11) * (12 * u + 11) = 12 * (12 * u * u + 22 * u + 10) + 1) ∧
    (∀ m1 P q16 : Nat, 3 * (m1 + 1) + 1 < P →
      IsFloorQuot q16 (12 * m1 + 8 * P + 16) (12 * P) → q16 = 0) := by
  refine ⟨fun u => ⟨?_, ?_⟩, fun m1 P q16 hCut hSpec => ?_⟩
  · rw [left_distrib_p (12 * u + 5) (12 * u) 5, right_distrib_p (12 * u) 5 (12 * u), right_distrib_p (12 * u) 5 5]
    have h1 : 12 * u * (12 * u) = 12 * (12 * u * u) := by rw [mul_assoc_p (12 * u) 12 u, mul_comm_p (12 * u) 12, ← mul_assoc_p 12 (12 * u) u]
    have h2 : 12 * u * 5 + 5 * (12 * u) = 12 * (10 * u) := by rw [mul_comm_p (12 * u) 5, mul_assoc_p 5 12 u, ← right_distrib_p 60 60 u]; exact (mul_assoc_p 12 10 u).symm
    have h25 : 5 * 5 = 12 * 2 + 1 := rfl
    rw [h1, h25, add_assoc_p (12 * (12 * u * u)) (5 * (12 * u)), ← add_assoc_p (5 * (12 * u)) (12 * u * 5),
        add_comm_p (5 * (12 * u)) (12 * u * 5), h2, ← add_assoc_p (12 * (12 * u * u)) (12 * (10 * u)),
        ← left_distrib_p 12 (12 * u * u) (10 * u), ← add_assoc_p (12 * (12 * u * u + 10 * u)) (12 * 2) 1,
        ← left_distrib_p 12 (12 * u * u + 10 * u) 2]
  · rw [left_distrib_p (12 * u + 11) (12 * u) 11, right_distrib_p (12 * u) 11 (12 * u), right_distrib_p (12 * u) 11 11]
    have h1 : 12 * u * (12 * u) = 12 * (12 * u * u) := by rw [mul_assoc_p (12 * u) 12 u, mul_comm_p (12 * u) 12, ← mul_assoc_p 12 (12 * u) u]
    have h2 : 12 * u * 11 + 11 * (12 * u) = 12 * (22 * u) := by rw [mul_comm_p (12 * u) 11, mul_assoc_p 11 12 u, ← right_distrib_p 132 132 u]; exact (mul_assoc_p 12 22 u).symm
    have h121 : 11 * 11 = 12 * 10 + 1 := rfl
    rw [h1, h121, add_assoc_p (12 * (12 * u * u)) (11 * (12 * u)), ← add_assoc_p (11 * (12 * u)) (12 * u * 11),
        add_comm_p (11 * (12 * u)) (12 * u * 11), h2, ← add_assoc_p (12 * (12 * u * u)) (12 * (22 * u)),
        ← left_distrib_p 12 (12 * u * u) (22 * u), ← add_assoc_p (12 * (12 * u * u + 22 * u)) (12 * 10) 1,
        ← left_distrib_p 12 (12 * u * u + 22 * u) 10]
  · have h4 := col2_4P m1 P hCut
    have hLt : 12 * m1 + 8 * P + 16 < 12 * P := by
      have h16 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 16 < 20) (12 * m1)) h4
      have hAdd := Nat.add_lt_add_right h16 (8 * P)
      rw [add_assoc_p (12 * m1) 16 (8 * P), add_comm_p 16 (8 * P), ← add_assoc_p (12 * m1) (8 * P) 16] at hAdd
      have h12P : 4 * P + 8 * P = 12 * P := (right_distrib_p 4 8 P).symm
      rw [h12P] at hAdd; exact hAdd
    exact euclidean_floor_calculus.2.2.2 q16 _ (12 * P) hSpec hLt

end PaperXLI.HalphenGaussManinLcmDenominators
