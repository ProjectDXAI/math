-- Discrete scaffolding for 1-integrated span-tent majorization, two-piece
-- midpoint convexity, exact odd/even Popoviciu identities (including r = 37),
-- and the inscribed-ball inequality for the span body K_span.
-- Zero external imports, literal [] axioms.

namespace CubeNativeProphetLaplace.SpanTentAndPopoviciu

namespace Internal

theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add a (b * k) b, ih]

theorem nTwoMulSq (x : Nat) : (2 * x) * (2 * x) = 4 * (x * x) := by
  rw [nMulAssoc 2 x (2 * x), Nat.mul_comm x (2 * x), nMulAssoc 2 x x, ← nMulAssoc 2 2 (x * x)]

theorem nSub_anti_right {a b c : Nat} (h : b <= c) : a - c <= a - b := by
  induction h with
  | refl => exact Nat.le_refl (a - b)
  | @step m _ ih => exact Nat.le_trans (Nat.pred_le (a - m)) ih

theorem nSub_add_cancel {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m =>
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, ih (Nat.le_of_succ_le_succ h)]

theorem nExistsAdd {a b : Nat} (h : a <= b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @step m _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, by rw [hd]; rfl⟩

theorem nSq_ge_four_prod_le (a d : Nat) : 4 * (a * (a + d)) <= (a + (a + d)) * (a + (a + d)) := by
  have hlhs : 4 * (a * (a + d)) = 4 * (a * a) + 4 * (a * d) := by
    rw [Nat.mul_add a a d, Nat.mul_add 4 (a * a) (a * d)]
  have hrhs : (a + (a + d)) * (a + (a + d)) = 4 * (a * a) + 4 * (a * d) + d * d := by
    have h1 : a + (a + d) = 2 * a + d := by rw [← Nat.add_assoc, Nat.two_mul]
    rw [h1, Nat.mul_add (2 * a + d) (2 * a) d, nAddMul (2 * a) d (2 * a), nAddMul (2 * a) d d]
    have h3 : d * (2 * a) = 2 * (a * d) := by rw [Nat.mul_comm d (2 * a), nMulAssoc 2 a d]
    have h4 : (2 * a) * d = 2 * (a * d) := nMulAssoc 2 a d
    rw [nTwoMulSq a, h3, h4, Nat.add_assoc (4 * (a * a)), ← Nat.add_assoc (2 * (a * d)) (2 * (a * d))]
    have h5 : 2 * (a * d) + 2 * (a * d) = 4 * (a * d) := by rw [← nAddMul 2 2 (a * d)]
    rw [h5, ← Nat.add_assoc]
  rw [hlhs, hrhs]
  exact Nat.le_add_right _ (d * d)

theorem nTwoSq_ge_sq_sum_le (a d : Nat) :
    (a + (a + d)) * (a + (a + d)) <= 2 * (a * a + (a + d) * (a + d)) := by
  have hlhs : (a + (a + d)) * (a + (a + d)) = 4 * (a * a) + 4 * (a * d) + d * d := by
    have h1 : a + (a + d) = 2 * a + d := by rw [← Nat.add_assoc, Nat.two_mul]
    rw [h1, Nat.mul_add (2 * a + d) (2 * a) d, nAddMul (2 * a) d (2 * a), nAddMul (2 * a) d d]
    have h3 : d * (2 * a) = 2 * (a * d) := by rw [Nat.mul_comm d (2 * a), nMulAssoc 2 a d]
    have h4 : (2 * a) * d = 2 * (a * d) := nMulAssoc 2 a d
    rw [nTwoMulSq a, h3, h4, Nat.add_assoc (4 * (a * a)), ← Nat.add_assoc (2 * (a * d)) (2 * (a * d))]
    have h5 : 2 * (a * d) + 2 * (a * d) = 4 * (a * d) := by rw [← nAddMul 2 2 (a * d)]
    rw [h5, ← Nat.add_assoc]
  have hrhs : 2 * (a * a + (a + d) * (a + d)) = 4 * (a * a) + 4 * (a * d) + 2 * (d * d) := by
    have hsq : (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
      rw [Nat.mul_add (a + d) a d, nAddMul a d a, nAddMul a d d]
      rw [Nat.mul_comm d a, Nat.add_assoc (a * a), ← Nat.add_assoc (a * d) (a * d)]
      rw [← Nat.two_mul (a * d), ← Nat.add_assoc]
    rw [hsq, Nat.mul_add 2 (a * a), Nat.mul_add 2 (a * a + 2 * (a * d)), Nat.mul_add 2 (a * a)]
    rw [← Nat.add_assoc (2 * (a * a)) (2 * (a * a) + 2 * (2 * (a * d)))]
    rw [← Nat.add_assoc (2 * (a * a)) (2 * (a * a))]
    have ha2 : 2 * (a * a) + 2 * (a * a) = 4 * (a * a) := by rw [← nAddMul 2 2 (a * a)]
    have had : 2 * (2 * (a * d)) = 4 * (a * d) := by rw [← nMulAssoc 2 2 (a * d)]
    rw [ha2, had]
  rw [hlhs, hrhs]
  have hd : d * d <= 2 * (d * d) := by rw [Nat.two_mul]; exact Nat.le_add_right (d * d) (d * d)
  exact Nat.add_le_add_left hd (4 * (a * a) + 4 * (a * d))

def listGet : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGet xs n

def listSum : List Nat -> Nat
  | [] => 0
  | x :: xs => x + listSum xs

end Internal

open Internal

/-- Shifted span-tent triangle majorization: span(y + z) <= span(y) + delta implies
    (M - span(y)) <= (M + delta) - span(y + z). -/
theorem shifted_span_tent_majorant (M span_y span_yz delta : Nat)
    (htri : span_yz <= span_y + delta) :
    M - span_y <= (M + delta) - span_yz := by
  have h1 : (M + delta) - (span_y + delta) <= (M + delta) - span_yz := nSub_anti_right htri
  have h2 : (M + delta) - (span_y + delta) = M - span_y := by
    clear h1 htri span_yz
    induction delta with
    | zero => rfl
    | succ k ih =>
      change ((M + k) + 1) - ((span_y + k) + 1) = M - span_y
      rw [Nat.succ_sub_succ]
      exact ih
  rw [h2] at h1
  exact h1

/-- Pointwise list monotonicity for summed shifted span-tent bounds. -/
theorem span_tent_sum_bound : ∀ (xs ys : List Nat),
    xs.length = ys.length ->
    (∀ i, listGet xs i <= listGet ys i) ->
    listSum xs <= listSum ys
  | [], [], _, _ => Nat.le_refl 0
  | _ :: xs, _ :: ys, hlen, hpw =>
    Nat.add_le_add (hpw 0) (span_tent_sum_bound xs ys (Nat.succ.inj hlen) (fun i => hpw (i + 1)))
  | [], _ :: _, hlen, _ => False.elim (Nat.noConfusion hlen)
  | _ :: _, [], hlen, _ => False.elim (Nat.noConfusion hlen)

/-- Midpoint convexity across a two-piece slope knot (sL <= sR). -/
theorem knot_midpoint_convex (f0 sL sR h : Nat)
    (hsl : sL <= sR) (hdom : sL * h <= f0) :
    2 * f0 <= (f0 - sL * h) + (f0 + sR * h) := by
  have hle : sL * h <= sR * h := Nat.mul_le_mul_right h hsl
  have h1 : (f0 - sL * h) + sL * h = f0 := nSub_add_cancel hdom
  have h2 : f0 + f0 = 2 * f0 := by rw [Nat.succ_mul, Nat.one_mul]
  have h3 : (f0 - sL * h) + (f0 + sL * h) = 2 * f0 := by
    rw [Nat.add_comm f0 (sL * h), ← Nat.add_assoc, h1, h2]
  rw [← h3]
  exact Nat.add_le_add_left (Nat.add_le_add_left hle f0) (f0 - sL * h)

/-- Exact even Popoviciu identity: 4 * k^2 = (2k)^2. -/
theorem popoviciu_even_exact (k : Nat) : 4 * (k * k) = (2 * k) * (2 * k) :=
  (nTwoMulSq k).symm

/-- Exact odd Popoviciu identity: 4 * k * (k + 1) + 1 = (2k + 1)^2. -/
theorem popoviciu_odd_exact (k : Nat) :
    4 * (k * (k + 1)) + 1 = (2 * k + 1) * (2 * k + 1) := by
  rw [Nat.mul_add (2 * k + 1) (2 * k) 1, nAddMul (2 * k) 1 (2 * k), Nat.mul_one, Nat.one_mul]
  rw [← popoviciu_even_exact k, Nat.mul_add k k 1, Nat.mul_one, Nat.mul_add 4 (k * k) k]
  have h4k : 4 * k = 2 * k + 2 * k := by rw [← nAddMul 2 2 k]
  rw [h4k, ← Nat.add_assoc (4 * (k * k)) (2 * k) (2 * k), Nat.add_assoc (4 * (k * k) + 2 * k) (2 * k) 1]

/-- Universal binary-partition Popoviciu numerator bound: 4 * a * b <= (a + b)^2. -/
theorem popoviciu_partition_bound (a b : Nat) : 4 * (a * b) <= (a + b) * (a + b) := by
  cases Nat.le_total a b with
  | inl hab => obtain ⟨d, rfl⟩ := nExistsAdd hab; exact nSq_ge_four_prod_le a d
  | inr hba =>
    obtain ⟨d, rfl⟩ := nExistsAdd hba
    rw [Nat.mul_comm (b + d) b, Nat.add_comm (b + d) b]
    exact nSq_ge_four_prod_le b d

/-- Exact odd Popoviciu specialization at r = 37 (4 * 18 * 19 + 1 = 37^2). -/
theorem popoviciu_r37_exact : 4 * (18 * 19) + 1 = 37 * 37 :=
  popoviciu_odd_exact 18

/-- Inscribed-ball inequality for the span body K_span: (a + b)^2 <= 2 * (a^2 + b^2 + rest). -/
theorem span_sq_le_two_l2_sq (a b rest_sq : Nat) :
    (a + b) * (a + b) <= 2 * (a * a + b * b + rest_sq) := by
  have h1 : (a + b) * (a + b) <= 2 * (a * a + b * b) := by
    cases Nat.le_total a b with
    | inl hab => obtain ⟨d, rfl⟩ := nExistsAdd hab; exact nTwoSq_ge_sq_sum_le a d
    | inr hba =>
      obtain ⟨d, rfl⟩ := nExistsAdd hba
      rw [Nat.add_comm (b + d) b, Nat.add_comm ((b + d) * (b + d)) (b * b)]
      exact nTwoSq_ge_sq_sum_le b d
  exact Nat.le_trans h1 (Nat.mul_le_mul_left 2 (Nat.le_add_right _ rest_sq))

end CubeNativeProphetLaplace.SpanTentAndPopoviciu
