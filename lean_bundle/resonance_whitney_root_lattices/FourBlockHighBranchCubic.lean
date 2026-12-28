/-
  Paper XXV Leaf 6: FourBlockHighBranchCubic.lean
  Zero-import, literal empty-axiom ([]) Lean 4.37.1 formalization of Core Theorem 3 (Part II):
    Universal high-branch (M = u + v + 2 >= 2, S = M + u in [M, 2M - 2]) cleared-denominator
    sharp 4-block discrete cubic inequality:
      4 * (M + u + 3) * (M + u + 2) * (M + u + 1) <= 9 * M^2 * (M + u + 2) + 16 * (u + 3) * (u + 2) * (u + 1),
    with exact equality at (u, v) = (0, 0) ((M, S) = (2, 2)) and strict inequality whenever u + v >= 1.
-/

namespace ResonanceWhitney.FourBlockHigh

private theorem zero_le_p (a : Nat) : 0 ≤ a := by
  induction a with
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

private theorem mul_le_mul_right_p {a b : Nat} (h : a ≤ b) (n : Nat) : a * n ≤ b * n := by
  rw [Nat.mul_comm a n, Nat.mul_comm b n]; exact mul_le_mul_left_p n h

private theorem le_add_right_p (a b : Nat) : a ≤ a + b := by
  have h := add_le_add_p (Nat.le.refl : a ≤ a) (zero_le_p b)
  rw [Nat.add_zero] at h; exact h

private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ _ ih => change a * b * _ + a * b = a * (b * _ + b); rw [Nat.left_distrib, ih]

private theorem le_sq_p : ∀ n : Nat, n ≤ n * n
  | 0 => Nat.le.refl
  | n + 1 => by
    have h := mul_le_mul_left_p (n + 1) (succ_le_succ_p (zero_le_p n))
    rw [Nat.mul_one] at h; exact h

private theorem two_mul_le_sq_add_sq_p : ∀ u v : Nat, 2 * (u * v) ≤ u * u + v * v
  | 0, _ => by rw [Nat.zero_mul, Nat.mul_zero]; exact zero_le_p _
  | _ + 1, 0 => by rw [Nat.mul_zero, Nat.mul_zero]; exact zero_le_p _
  | u + 1, v + 1 => by
    have ih := two_mul_le_sq_add_sq_p u v
    have hl : 2 * ((u + 1) * (v + 1)) = 2 * (u * v) + (2 * u + 2 * v + 2) := by
      have hs : (u + 1) * (v + 1) = u * v + (u + v + 1) := by
        rw [Nat.succ_mul u (v + 1), Nat.mul_succ u v, Nat.add_assoc (u * v), Nat.add_assoc u v 1]
      rw [hs, Nat.left_distrib 2, Nat.left_distrib 2, Nat.left_distrib 2]
    have hr : (u + 1) * (u + 1) + (v + 1) * (v + 1) = (u * u + v * v) + (2 * u + 2 * v + 2) := by
      have hsq : ∀ x : Nat, (x + 1) * (x + 1) = x * x + (2 * x + 1) := by
        intro x
        rw [Nat.succ_mul x (x + 1), Nat.mul_succ x x, Nat.add_assoc (x * x)]
        have h2x : 2 * x = x + x := by rw [Nat.succ_mul 1 x, Nat.one_mul]
        rw [← Nat.add_assoc x x 1, ← h2x]
      rw [hsq u, hsq v, Nat.add_assoc (u * u), Nat.add_comm (2 * u + 1)]
      rw [Nat.add_assoc (v * v), ← Nat.add_assoc (u * u) (v * v)]
      apply congrArg (fun t => (u * u + v * v) + t)
      rw [Nat.add_comm (2 * v + 1) (2 * u + 1), Nat.add_assoc (2 * u) 1]
      rw [Nat.add_comm 1 (2 * v + 1), Nat.add_assoc (2 * v) 1 1, ← Nat.add_assoc (2 * u)]
    rw [hl, hr]; exact add_le_add_p ih Nat.le.refl

private structure C6 where
  (c20 c11 c02 c10 c01 c00 : Nat)

private structure C10 where
  (c30 c21 c12 c03 c20 c11 c02 c10 c01 c00 : Nat)

private def eval6 (u v : Nat) (p : C6) : Nat :=
  p.c20 * (u * u) + p.c11 * (u * v) + p.c02 * (v * v) + p.c10 * u + p.c01 * v + p.c00
private def eval10 (u v : Nat) (p : C10) : Nat :=
  p.c30 * (u * u * u) + p.c21 * (u * u * v) + p.c12 * (u * (v * v)) + p.c03 * (v * v * v) +
  p.c20 * (u * u) + p.c11 * (u * v) + p.c02 * (v * v) + p.c10 * u + p.c01 * v + p.c00
private def add10 (p q : C10) : C10 :=
  ⟨p.c30 + q.c30, p.c21 + q.c21, p.c12 + q.c12, p.c03 + q.c03, p.c20 + q.c20, p.c11 + q.c11, p.c02 + q.c02, p.c10 + q.c10, p.c01 + q.c01, p.c00 + q.c00⟩
private def scale10 (k : Nat) (p : C10) : C10 :=
  ⟨k * p.c30, k * p.c21, k * p.c12, k * p.c03, k * p.c20, k * p.c11, k * p.c02, k * p.c10, k * p.c01, k * p.c00⟩
private def mulLin1 (a1 b1 c1 a2 b2 c2 : Nat) : C6 :=
  ⟨a1 * a2, a1 * b2 + b1 * a2, b1 * b2, a1 * c2 + c1 * a2, b1 * c2 + c1 * b2, c1 * c2⟩
private def mulLin2 (q : C6) (a b c : Nat) : C10 :=
  ⟨q.c20 * a, q.c20 * b + q.c11 * a, q.c11 * b + q.c02 * a, q.c02 * b, q.c20 * c + q.c10 * a, q.c11 * c + q.c10 * b + q.c01 * a, q.c02 * c + q.c01 * b, q.c10 * c + q.c00 * a, q.c01 * c + q.c00 * b, q.c00 * c⟩

private theorem add_swap4_c (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c]
  rw [Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

private theorem eval10_add (u v : Nat) (p q : C10) :
    eval10 u v p + eval10 u v q = eval10 u v (add10 p q) := by
  unfold eval10 add10
  repeat rw [right_distrib_p]
  rw [add_swap4_c]; apply congrArg (fun x => x + (p.c00 + q.c00))
  rw [add_swap4_c]; apply congrArg (fun x => x + (p.c01 * v + q.c01 * v))
  rw [add_swap4_c]; apply congrArg (fun x => x + (p.c10 * u + q.c10 * u))
  rw [add_swap4_c]; apply congrArg (fun x => x + (p.c02 * (v * v) + q.c02 * (v * v)))
  rw [add_swap4_c]; apply congrArg (fun x => x + (p.c11 * (u * v) + q.c11 * (u * v)))
  rw [add_swap4_c]; apply congrArg (fun x => x + (p.c20 * (u * u) + q.c20 * (u * u)))
  rw [add_swap4_c]; apply congrArg (fun x => x + (p.c03 * (v * v * v) + q.c03 * (v * v * v)))
  rw [add_swap4_c]; apply congrArg (fun x => x + (p.c12 * (u * (v * v)) + q.c12 * (u * (v * v))))
  exact add_swap4_c _ _ _ _

private theorem eval10_scale (u v k : Nat) (p : C10) :
    k * eval10 u v p = eval10 u v (scale10 k p) := by
  unfold eval10 scale10
  repeat rw [Nat.left_distrib k]
  repeat rw [← mul_assoc_p k]

private theorem eval6_mulLin1 (u v a1 b1 c1 a2 b2 c2 : Nat) :
    (a1 * u + b1 * v + c1) * (a2 * u + b2 * v + c2) = eval6 u v (mulLin1 a1 b1 c1 a2 b2 c2) := by
  unfold eval6 mulLin1
  rw [right_distrib_p, right_distrib_p, Nat.left_distrib, Nat.left_distrib, Nat.left_distrib]
  rw [Nat.left_distrib, Nat.left_distrib, Nat.left_distrib]
  have t1 : (a1 * u) * (a2 * u) = (a1 * a2) * (u * u) := by
    rw [mul_assoc_p a1 u (a2 * u), ← mul_assoc_p u a2 u, Nat.mul_comm u a2, mul_assoc_p a2 u u, ← mul_assoc_p a1 a2]
  have t2 : (a1 * u) * (b2 * v) = (a1 * b2) * (u * v) := by
    rw [mul_assoc_p a1 u (b2 * v), ← mul_assoc_p u b2 v, Nat.mul_comm u b2, mul_assoc_p b2 u v, ← mul_assoc_p a1 b2]
  have t3 : (a1 * u) * c2 = (a1 * c2) * u := by rw [mul_assoc_p a1 u c2, Nat.mul_comm u c2, ← mul_assoc_p a1 c2 u]
  have t4 : (b1 * v) * (a2 * u) = (b1 * a2) * (u * v) := by
    rw [mul_assoc_p b1 v (a2 * u), ← mul_assoc_p v a2 u, Nat.mul_comm v a2, mul_assoc_p a2 v u, Nat.mul_comm v u, ← mul_assoc_p b1 a2]
  have t5 : (b1 * v) * (b2 * v) = (b1 * b2) * (v * v) := by
    rw [mul_assoc_p b1 v (b2 * v), ← mul_assoc_p v b2 v, Nat.mul_comm v b2, mul_assoc_p b2 v v, ← mul_assoc_p b1 b2]
  have t6 : (b1 * v) * c2 = (b1 * c2) * v := by rw [mul_assoc_p b1 v c2, Nat.mul_comm v c2, ← mul_assoc_p b1 c2 v]
  rw [t1, t2, t3, t4, t5, t6, ← mul_assoc_p c1 a2 u, ← mul_assoc_p c1 b2 v]
  rw [right_distrib_p (a1 * b2), right_distrib_p (a1 * c2), right_distrib_p (b1 * c2)]
  let X1 := a1 * a2 * (u * u); let X2 := a1 * b2 * (u * v); let X3 := a1 * c2 * u
  let Y1 := b1 * a2 * (u * v); let Y2 := b1 * b2 * (v * v); let Y3 := b1 * c2 * v
  let Z1 := c1 * a2 * u; let Z2 := c1 * b2 * v; let Z3 := c1 * c2
  change ((X1 + X2 + X3) + (Y1 + Y2 + Y3)) + (Z1 + Z2 + Z3) = X1 + (X2 + Y1) + Y2 + (X3 + Z1) + (Y3 + Z2) + Z3
  have h1 : (X1 + X2 + X3) + (Y1 + Y2 + Y3) = (X1 + (X2 + Y1) + Y2) + (X3 + Y3) := by
    rw [add_swap4_c (X1 + X2) X3 (Y1 + Y2) Y3]; apply congrArg (fun t => t + (X3 + Y3))
    rw [Nat.add_assoc X1 X2 (Y1 + Y2), ← Nat.add_assoc X2 Y1 Y2, ← Nat.add_assoc X1 (X2 + Y1) Y2]
  have h2 : (X3 + Y3) + (Z1 + Z2 + Z3) = (X3 + Z1) + (Y3 + Z2) + Z3 := by
    rw [← Nat.add_assoc (X3 + Y3) (Z1 + Z2) Z3, add_swap4_c X3 Y3 Z1 Z2]
  rw [h1, Nat.add_assoc (X1 + (X2 + Y1) + Y2) (X3 + Y3) (Z1 + Z2 + Z3), h2]
  rw [← Nat.add_assoc (X1 + (X2 + Y1) + Y2) ((X3 + Z1) + (Y3 + Z2)) Z3]
  rw [← Nat.add_assoc (X1 + (X2 + Y1) + Y2) (X3 + Z1) (Y3 + Z2)]

private theorem eval10_mulLin2 (u v a b c : Nat) (q : C6) :
    eval6 u v q * (a * u + b * v + c) = eval10 u v (mulLin2 q a b c) := by
  have hu : ∀ p : C6, eval6 u v p * (a * u) = eval10 u v ⟨p.c20 * a, p.c11 * a, p.c02 * a, 0, p.c10 * a, p.c01 * a, 0, p.c00 * a, 0, 0⟩ := by
    intro p; unfold eval6 eval10; dsimp only []; (repeat rw [Nat.zero_mul]); (repeat rw [Nat.add_zero]); (repeat rw [Nat.zero_add]); (repeat rw [right_distrib_p])
    have r1 : p.c20 * (u * u) * (a * u) = p.c20 * a * (u * u * u) := by rw [mul_assoc_p p.c20 (u * u), ← mul_assoc_p (u * u) a u, Nat.mul_comm (u * u) a, mul_assoc_p a (u * u) u, ← mul_assoc_p p.c20 a]
    have r2 : p.c11 * (u * v) * (a * u) = p.c11 * a * (u * u * v) := by rw [mul_assoc_p p.c11 (u * v), ← mul_assoc_p (u * v) a u, Nat.mul_comm (u * v) a, mul_assoc_p a (u * v) u, mul_assoc_p u v u, Nat.mul_comm v u, ← mul_assoc_p u u v, ← mul_assoc_p p.c11 a]
    have r3 : p.c02 * (v * v) * (a * u) = p.c02 * a * (u * (v * v)) := by rw [mul_assoc_p p.c02 (v * v), ← mul_assoc_p (v * v) a u, Nat.mul_comm (v * v) a, mul_assoc_p a (v * v) u, Nat.mul_comm (v * v) u, ← mul_assoc_p p.c02 a]
    have r4 : p.c10 * u * (a * u) = p.c10 * a * (u * u) := by rw [mul_assoc_p p.c10 u, ← mul_assoc_p u a u, Nat.mul_comm u a, mul_assoc_p a u u, ← mul_assoc_p p.c10 a]
    have r5 : p.c01 * v * (a * u) = p.c01 * a * (u * v) := by rw [mul_assoc_p p.c01 v, ← mul_assoc_p v a u, Nat.mul_comm v a, mul_assoc_p a v u, Nat.mul_comm v u, ← mul_assoc_p p.c01 a]
    rw [r1, r2, r3, r4, r5, ← mul_assoc_p p.c00 a u]
  have hv : ∀ p : C6, eval6 u v p * (b * v) = eval10 u v ⟨0, p.c20 * b, p.c11 * b, p.c02 * b, 0, p.c10 * b, p.c01 * b, 0, p.c00 * b, 0⟩ := by
    intro p; unfold eval6 eval10; dsimp only []; (repeat rw [Nat.zero_mul]); (repeat rw [Nat.add_zero]); (repeat rw [Nat.zero_add]); (repeat rw [right_distrib_p])
    have r1 : p.c20 * (u * u) * (b * v) = p.c20 * b * (u * u * v) := by rw [mul_assoc_p p.c20 (u * u), ← mul_assoc_p (u * u) b v, Nat.mul_comm (u * u) b, mul_assoc_p b (u * u) v, ← mul_assoc_p p.c20 b]
    have r2 : p.c11 * (u * v) * (b * v) = p.c11 * b * (u * (v * v)) := by rw [mul_assoc_p p.c11 (u * v), ← mul_assoc_p (u * v) b v, Nat.mul_comm (u * v) b, mul_assoc_p b (u * v) v, mul_assoc_p u v v, ← mul_assoc_p p.c11 b]
    have r3 : p.c02 * (v * v) * (b * v) = p.c02 * b * (v * v * v) := by rw [mul_assoc_p p.c02 (v * v), ← mul_assoc_p (v * v) b v, Nat.mul_comm (v * v) b, mul_assoc_p b (v * v) v, ← mul_assoc_p p.c02 b]
    have r4 : p.c10 * u * (b * v) = p.c10 * b * (u * v) := by rw [mul_assoc_p p.c10 u, ← mul_assoc_p u b v, Nat.mul_comm u b, mul_assoc_p b u v, ← mul_assoc_p p.c10 b]
    have r5 : p.c01 * v * (b * v) = p.c01 * b * (v * v) := by rw [mul_assoc_p p.c01 v, ← mul_assoc_p v b v, Nat.mul_comm v b, mul_assoc_p b v v, ← mul_assoc_p p.c01 b]
    rw [r1, r2, r3, r4, r5, ← mul_assoc_p p.c00 b v]
  have hc : ∀ p : C6, eval6 u v p * c = eval10 u v ⟨0, 0, 0, 0, p.c20 * c, p.c11 * c, p.c02 * c, p.c10 * c, p.c01 * c, p.c00 * c⟩ := by
    intro p; unfold eval6 eval10; dsimp only []; (repeat rw [Nat.zero_mul]); (repeat rw [Nat.add_zero]); (repeat rw [Nat.zero_add]); (repeat rw [right_distrib_p])
    have r1 : p.c20 * (u * u) * c = p.c20 * c * (u * u) := by rw [mul_assoc_p p.c20, Nat.mul_comm (u * u) c, ← mul_assoc_p p.c20 c]
    have r2 : p.c11 * (u * v) * c = p.c11 * c * (u * v) := by rw [mul_assoc_p p.c11, Nat.mul_comm (u * v) c, ← mul_assoc_p p.c11 c]
    have r3 : p.c02 * (v * v) * c = p.c02 * c * (v * v) := by rw [mul_assoc_p p.c02, Nat.mul_comm (v * v) c, ← mul_assoc_p p.c02 c]
    have r4 : p.c10 * u * c = p.c10 * c * u := by rw [mul_assoc_p p.c10, Nat.mul_comm u c, ← mul_assoc_p p.c10 c]
    have r5 : p.c01 * v * c = p.c01 * c * v := by rw [mul_assoc_p p.c01, Nat.mul_comm v c, ← mul_assoc_p p.c01 c]
    rw [r1, r2, r3, r4, r5]
  rw [Nat.left_distrib (eval6 u v q), Nat.left_distrib (eval6 u v q), hu q, hv q, hc q, eval10_add, eval10_add]
  unfold add10 mulLin2; dsimp only []; (repeat rw [Nat.add_zero]); (repeat rw [Nat.zero_add])
  rw [Nat.add_comm (q.c11 * a) (q.c20 * b), Nat.add_comm (q.c02 * a) (q.c11 * b)]
  rw [Nat.add_comm (q.c10 * a) (q.c20 * c), Nat.add_comm (q.c01 * b) (q.c02 * c)]
  rw [Nat.add_comm (q.c00 * a) (q.c10 * c), Nat.add_comm (q.c00 * b) (q.c01 * c)]
  rw [Nat.add_comm (q.c01 * a + q.c10 * b) (q.c11 * c), Nat.add_comm (q.c01 * a) (q.c10 * b), ← Nat.add_assoc (q.c11 * c)]

/-- Universal high-branch (M = u + v + 2, S = M + u <= 2M - 2) sharp 4-block cubic 3/4 bound,
    exact equality at (u, v) = (0, 0), and strict inequality whenever u + v >= 1. -/
theorem four_block_cubic_high_branch_and_uniqueness (u v : Nat) :
    let M := u + v + 2
    4 * (M + u + 3) * (M + u + 2) * (M + u + 1) ≤
      9 * (M * M) * (M + u + 2) + 16 * (u + 3) * (u + 2) * (u + 1) ∧
    (1 ≤ u + v →
      4 * (M + u + 3) * (M + u + 2) * (M + u + 1) <
        9 * (M * M) * (M + u + 2) + 16 * (u + 3) * (u + 2) * (u + 1)) ∧
    4 * (2 + 0 + 3) * (2 + 0 + 2) * (2 + 0 + 1) =
      9 * (2 * 2) * (2 + 0 + 2) + 16 * (0 + 3) * (0 + 2) * (0 + 1) := by
  have h1 : 3 * (u * u * v) ≤ 2 * (u * u * u) + 2 * (u * (v * v)) := by
    have h4 := mul_le_mul_left_p 2 (mul_le_mul_left_p u (two_mul_le_sq_add_sq_p u v))
    have h34 : 3 * (u * u * v) ≤ 4 * (u * u * v) := mul_le_mul_right_p (Nat.le.step Nat.le.refl) _
    have hl : 4 * (u * u * v) = 2 * (u * (2 * (u * v))) := by
      rw [Nat.mul_comm u (2 * (u * v)), ← mul_assoc_p 2 (2 * (u * v)) u, ← mul_assoc_p 2 2 (u * v)]
      rw [mul_assoc_p 4 (u * v) u, Nat.mul_comm (u * v) u, ← mul_assoc_p u u v]
    have hr : 2 * (u * (u * u + v * v)) = 2 * (u * u * u) + 2 * (u * (v * v)) := by
      rw [Nat.left_distrib u (u * u) (v * v), Nat.left_distrib 2, ← mul_assoc_p u u u]
    rw [hl] at h34; rw [hr] at h4; exact Nat.le_trans h34 h4
  have h2 : 12 * (u * v) ≤ 6 * (u * u) + 6 * (v * v) := by
    have h6 := mul_le_mul_left_p 6 (two_mul_le_sq_add_sq_p u v)
    rw [← mul_assoc_p 6 2, Nat.left_distrib 6] at h6; exact h6
  have h3 : 8 * v ≤ 8 * (v * v) := mul_le_mul_left_p 8 (le_sq_p v)
  let neg := 3 * (u * u * v) + 12 * (u * v) + 8 * v
  let pos := 2 * (u * u * u) + 2 * (u * (v * v)) + 6 * (u * u) + 6 * (v * v) + 8 * (v * v)
  have h_np : neg ≤ pos := by
    have h123 := add_le_add_p (add_le_add_p h1 h2) h3
    rw [← Nat.add_assoc (2 * (u * u * u) + 2 * (u * (v * v))) (6 * (u * u)) (6 * (v * v))] at h123
    exact h123
  let rem := 10 * (u * (v * v)) + 6 * (u * u) + 10 * (v * v) + 16 * u + 5 * (v * v * v)
  let M := u + v + 2
  have hpr : pos + rem = eval10 u v ⟨2, 0, 12, 5, 12, 0, 24, 16, 0, 0⟩ := by
    dsimp only [pos, rem]
    have hp10 : 2 * (u * u * u) + 2 * (u * (v * v)) + 6 * (u * u) + 6 * (v * v) + 8 * (v * v) =
                eval10 u v ⟨2, 0, 2, 0, 6, 0, 14, 0, 0, 0⟩ := by
      unfold eval10; dsimp only []; (repeat rw [Nat.zero_mul]); (repeat rw [Nat.add_zero]); (repeat rw [Nat.zero_add])
      rw [Nat.add_assoc (2 * (u * u * u) + 2 * (u * (v * v)) + 6 * (u * u)), ← right_distrib_p 6 8]
    have hr10 : 10 * (u * (v * v)) + 6 * (u * u) + 10 * (v * v) + 16 * u + 5 * (v * v * v) =
                eval10 u v ⟨0, 0, 10, 5, 6, 0, 10, 16, 0, 0⟩ := by
      unfold eval10; dsimp only []; (repeat rw [Nat.zero_mul]); (repeat rw [Nat.add_zero]); (repeat rw [Nat.zero_add])
      have hrc : ∀ a b c : Nat, a + b + c = a + c + b := by
        intro a b c; rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]
      rw [hrc (10 * (u * (v * v)) + 6 * (u * u) + 10 * (v * v)) (16 * u) (5 * (v * v * v))]
      rw [hrc (10 * (u * (v * v)) + 6 * (u * u)) (10 * (v * v)) (5 * (v * v * v))]
      rw [hrc (10 * (u * (v * v))) (6 * (u * u)) (5 * (v * v * v))]
    rw [hp10, hr10, eval10_add]; rfl
  have hneg10 : neg = eval10 u v ⟨0, 3, 0, 0, 0, 12, 0, 0, 8, 0⟩ := by
    dsimp only [neg]; unfold eval10; dsimp only []; (repeat rw [Nat.zero_mul]); (repeat rw [Nat.add_zero]); (repeat rw [Nat.zero_add])
  have hlin : ∀ k : Nat, M + u + k = 2 * u + 1 * v + (2 + k) := by
    intro k; dsimp only [M]; rw [Nat.one_mul, Nat.succ_mul 1 u, Nat.one_mul]
    rw [Nat.add_assoc (u + v) 2 u, Nat.add_comm 2 u, ← Nat.add_assoc (u + v) u 2]
    rw [Nat.add_assoc u v u, Nat.add_comm v u, ← Nat.add_assoc u u v, Nat.add_assoc (u + u + v) 2 k]
  have hM1 : M = 1 * u + 1 * v + 2 := by dsimp only [M]; rw [Nat.one_mul, Nat.one_mul]
  have huk : ∀ k : Nat, u + k = 1 * u + 0 * v + k := by intro k; rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  have hid : 4 * (M + u + 3) * (M + u + 2) * (M + u + 1) + (pos + rem) =
             (9 * (M * M) * (M + u + 2) + 16 * (u + 3) * (u + 2) * (u + 1)) + neg := by
    rw [mul_assoc_p 4 (M + u + 3) (M + u + 2), mul_assoc_p 4 ((M + u + 3) * (M + u + 2)) (M + u + 1)]
    rw [mul_assoc_p 9 (M * M) (M + u + 2), mul_assoc_p 16 (u + 3) (u + 2), mul_assoc_p 16 ((u + 3) * (u + 2)) (u + 1)]
    rw [hlin 3, hlin 2, hlin 1, hM1, huk 3, huk 2, huk 1]
    rw [eval6_mulLin1, eval10_mulLin2, eval10_scale, eval6_mulLin1, eval10_mulLin2, eval10_scale, eval6_mulLin1, eval10_mulLin2, eval10_scale]
    rw [hpr, hneg10, eval10_add, eval10_add, eval10_add]; rfl
  refine ⟨?_, ?_, rfl⟩
  · have hle1 := add_le_add_left_p (4 * (M + u + 3) * (M + u + 2) * (M + u + 1)) (Nat.le_trans h_np (le_add_right_p pos rem))
    rw [hid] at hle1; exact le_of_add_le_add_right_p hle1
  · intro huv
    have hrem1 : 1 ≤ rem := by
      dsimp only [rem]
      have hu16 : u ≤ 16 * u := by
        have h := mul_le_mul_right_p (succ_le_succ_p (zero_le_p 15)) u; rw [Nat.one_mul] at h; exact h
      have hv10 : v ≤ 10 * (v * v) := by
        have h := mul_le_mul_right_p (succ_le_succ_p (zero_le_p 9)) v; rw [Nat.one_mul] at h
        exact Nat.le_trans h (mul_le_mul_left_p 10 (le_sq_p v))
      have hsub : 16 * u + 10 * (v * v) ≤ 10 * (u * (v * v)) + 6 * (u * u) + 10 * (v * v) + 16 * u + 5 * (v * v * v) := by
        rw [Nat.add_comm (16 * u) (10 * (v * v))]
        have hl : 10 * (v * v) ≤ 10 * (u * (v * v)) + 6 * (u * u) + 10 * (v * v) := by
          rw [Nat.add_comm (10 * (u * (v * v)) + 6 * (u * u)) (10 * (v * v))]; exact le_add_right_p _ _
        exact Nat.le_trans (add_le_add_right_p hl (16 * u)) (le_add_right_p _ (5 * (v * v * v)))
      exact Nat.le_trans huv (Nat.le_trans (add_le_add_p hu16 hv10) hsub)
    have hlt1 := add_le_add_left_p (4 * (M + u + 3) * (M + u + 2) * (M + u + 1)) (add_le_add_p h_np hrem1)
    rw [hid, ← Nat.add_assoc (4 * (M + u + 3) * (M + u + 2) * (M + u + 1)) neg 1] at hlt1
    rw [Nat.add_assoc (4 * (M + u + 3) * (M + u + 2) * (M + u + 1)) neg 1, Nat.add_comm neg 1,
        ← Nat.add_assoc (4 * (M + u + 3) * (M + u + 2) * (M + u + 1)) 1 neg] at hlt1
    exact le_of_add_le_add_right_p hlt1

end ResonanceWhitney.FourBlockHigh
