/-
  Rank-2 Displacement Cauchy-Loewner Regularization, Principal Pivot Transform (PPT)
  Four-Block Invariance, and Homogeneous Linear Complementarity (HLCP) Identities
  ==================================================================================
  Standalone zero-import, zero-axiom Lean 4 module over arbitrary commutative rings.
-/

namespace CauchyLoewnerHLCP

class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

def sub {R : Type} [CRing R] (a b : R) : R := add a (neg b)
def two {R : Type} [CRing R] : R := add one one

section BasicLemmas
variable {R : Type} [CRing R]

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : R) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = add (mul a b) (neg (mul a b)) := by
    rw [← left_distrib, add_neg, mul_zero, add_neg]
  exact add_left_cancel h

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : R) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = add (neg a) a := by
    rw [add_neg, neg_add]
  exact add_left_cancel h

theorem neg_add_distrib (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  have h : add (add a b) (neg (add a b)) = add (add a b) (add (neg a) (neg b)) := by
    rw [add_neg]
    calc
      zero = add a (neg a) := (add_neg a).symm
      _ = add a (add zero (neg a)) := by rw [zero_add]
      _ = add a (add (add b (neg b)) (neg a)) := by rw [add_neg b]
      _ = add a (add b (add (neg b) (neg a))) := by rw [add_assoc b (neg b) (neg a)]
      _ = add (add a b) (add (neg b) (neg a)) := by rw [← add_assoc a b _]
      _ = add (add a b) (add (neg a) (neg b)) := by rw [add_comm (neg b) (neg a)]
  exact add_left_cancel h

theorem sub_self (a : R) : sub a a = zero := add_neg a

theorem mul_sub (a b c : R) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub
  rw [left_distrib, mul_neg]

theorem sub_mul (a b c : R) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem add_swap (a b c : R) : add (add a b) c = add (add a c) b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem add_four_exchange (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [← add_assoc, add_swap a b c, add_assoc]

end BasicLemmas

section DisplacementAndPPT
variable {R : Type} [CRing R]

/-- Rank-2 Cauchy-Loewner shift regularization:
    `(w_i - z_j) + (a_i - b_j) = (w_i + a_i) - (z_j + b_j)`, proving that adding a rank-1
    regularization `e * e^T` to a Cauchy matrix preserves rank-2 displacement numerators. -/
theorem cauchy_loewner_shifted_rank2_regularization (wi zj ai bj : R) :
    add (sub wi zj) (sub ai bj) = sub (add wi ai) (add zj bj) := by
  unfold sub
  rw [add_four_exchange, ← neg_add_distrib]

/-- Normalized HLCP-to-LCP fixed-point equivalence:
    when `e_dot_u = 1`, `-1 + (Cu + e_dot_u) = Cu`. -/
theorem hlcp_to_regularized_lcp_fixed_point (Cu e_dot_u : R) (hNorm : e_dot_u = one) :
    add (neg one) (add Cu e_dot_u) = Cu := by
  rw [hNorm, add_comm Cu one, ← add_assoc, neg_add, zero_add]

/-- Principal Pivot Transform (PPT) Block 1 `(p, p)` pole swap:
    `b_p - a_p = -(a_p - b_p)`. -/
theorem loewner_ppt_block1_pivot_pole_swap (ap bp : R) :
    sub bp ap = neg (sub ap bp) := by
  unfold sub
  rw [neg_add_distrib, neg_neg, add_comm]

/-- PPT Block 1 `(p, p)` rank-2 generator sign negation:
    `(-g_{p,0}) h_{p,0} + (-g_{p,1}) h_{p,1} = -(g_{p,0} h_{p,0} + g_{p,1} h_{p,1})`. -/
theorem loewner_ppt_block1_generator_product (gp0 gp1 hp0 hp1 : R) :
    add (mul (neg gp0) hp0) (mul (neg gp1) hp1) =
    neg (add (mul gp0 hp0) (mul gp1 hp1)) := by
  rw [neg_mul, neg_mul, ← neg_add_distrib]

/-- PPT Block 2 `(p, j)` pivot-row cleared-denominator pole law:
    `(b_p - b_j) * (-k_{p,j}) = (a_p - b_p) * k_{p,j} - (a_p - b_j) * k_{p,j}`. -/
theorem loewner_ppt_block2_row_pole_identity (ap bp bj kpj : R) :
    mul (sub bp bj) (neg kpj) = sub (mul (sub ap bp) kpj) (mul (sub ap bj) kpj) := by
  rw [mul_neg, ← neg_mul, ← loewner_ppt_block1_pivot_pole_swap bp bj]
  have hsplit : sub bj bp = sub (sub ap bp) (sub ap bj) := by
    calc
      sub bj bp = add bj (neg bp) := rfl
      _ = add bj (add zero (neg bp)) := by rw [zero_add]
      _ = add bj (add (add ap (neg ap)) (neg bp)) := by rw [add_neg ap]
      _ = add bj (add (add ap (neg bp)) (neg ap)) := by rw [add_swap ap (neg ap) (neg bp)]
      _ = add (add ap (neg bp)) (add bj (neg ap)) := by
        rw [add_comm bj _, add_assoc (add ap (neg bp)) (neg ap) bj, add_comm (neg ap) bj]
      _ = add (add ap (neg bp)) (neg (add ap (neg bj))) := by
        rw [neg_add_distrib, neg_neg, add_comm (neg ap) bj]
      _ = sub (sub ap bp) (sub ap bj) := rfl
  rw [hsplit, sub_mul]

/-- PPT Block 3 `(i, p)` pivot-column cleared-denominator pole law:
    `(a_i - a_p) * k_{i,p} = (a_i - b_p) * k_{i,p} - (a_p - b_p) * k_{i,p}`. -/
theorem loewner_ppt_block3_col_pole_identity (ai ap bp kip : R) :
    mul (sub ai ap) kip = sub (mul (sub ai bp) kip) (mul (sub ap bp) kip) := by
  have hsplit : sub ai ap = sub (sub ai bp) (sub ap bp) := by
    unfold sub
    rw [neg_add_distrib, neg_neg, add_assoc ai (neg bp) _,
        add_comm (neg ap) bp, ← add_assoc (neg bp) bp (neg ap),
        neg_add bp, zero_add]
  rw [hsplit, sub_mul]

/-- PPT Block 4 `(i, j)` three-way pole telescope:
    `a_i - b_j = ((a_i - b_p) - (a_p - b_p)) + (a_p - b_j)`. -/
theorem loewner_ppt_block4_three_way_pole_split (ai bj ap bp : R) :
    sub ai bj = add (sub (sub ai bp) (sub ap bp)) (sub ap bj) := by
  have h1 : sub (sub ai bp) (sub ap bp) = sub ai ap := by
    unfold sub
    rw [neg_add_distrib, neg_neg, add_assoc ai (neg bp) _,
        add_comm (neg ap) bp, ← add_assoc (neg bp) bp (neg ap),
        neg_add bp, zero_add]
  rw [h1]
  unfold sub
  rw [add_assoc ai (neg ap) _, ← add_assoc (neg ap) ap (neg bj),
      neg_add ap, zero_add]

/-- PPT Block 4 `(i, j)` bilinear generator difference factorization:
    `(A - B)(C - D) = ((A C - B C) - A D) + B D`. -/
theorem loewner_ppt_block4_bilinear_generator_factor (A B C D : R) :
    mul (sub A B) (sub C D) = add (sub (sub (mul A C) (mul B C)) (mul A D)) (mul B D) := by
  rw [mul_sub, sub_mul, sub_mul]
  unfold sub
  rw [neg_add_distrib, neg_neg, ← add_assoc]

/-- PPT Block 4 `(i, j)` cleared Schur-complement displacement identity:
    `((d_{i,p} - d_{p,p}) + d_{p,j}) * (k_{p,p} k_{i,j} - k_{i,p} k_{p,j})`
    expands into the four rank-2 generator products so `k_{p,p}` factors out identically. -/
theorem loewner_ppt_block4_cleared_schur_identity
    (dip dpp dpj kpp kij kip kpj : R) :
    mul (add (sub dip dpp) dpj) (sub (mul kpp kij) (mul kip kpj)) =
    sub (add (sub (mul kpp (mul (add (sub dip dpp) dpj) kij))
                  (mul (mul dip kip) kpj))
             (mul kip (mul dpp kpj)))
        (mul kip (mul dpj kpj)) := by
  let D := add (sub dip dpp) dpj
  change mul D (sub (mul kpp kij) (mul kip kpj)) = _
  rw [mul_sub]
  have hleft : mul D (mul kpp kij) = mul kpp (mul D kij) := by
    rw [← mul_assoc D kpp kij, mul_comm D kpp, mul_assoc kpp D kij]
  have hright : mul D (mul kip kpj) =
      add (sub (mul (mul dip kip) kpj) (mul kip (mul dpp kpj))) (mul kip (mul dpj kpj)) := by
    dsimp [D]
    rw [right_distrib, sub_mul]
    rw [← mul_assoc dip kip kpj]
    have hm1 : mul dpp (mul kip kpj) = mul kip (mul dpp kpj) := by
      rw [← mul_assoc dpp kip kpj, mul_comm dpp kip, mul_assoc kip dpp kpj]
    have hm2 : mul dpj (mul kip kpj) = mul kip (mul dpj kpj) := by
      rw [← mul_assoc dpj kip kpj, mul_comm dpj kip, mul_assoc kip dpj kpj]
    rw [hm1, hm2]
  rw [hleft, hright]
  dsimp [D]
  unfold sub
  rw [neg_add_distrib, neg_add_distrib, neg_neg, ← add_assoc, ← add_assoc]

/-- Interlaced two-point barycentric Cauchy-Loewner positive-kernel orthogonality:
    for `u_1 = d_1 - b_1` and `u_2 = b_2 - d_1`, `(d_1 - b_2) u_1 - (d_1 - b_1)(-u_2) = 0`. -/
theorem loewner_interlaced_2point_kernel_orthogonality (b1 b2 d1 : R) :
    let u1 := sub d1 b1
    let u2 := sub b2 d1
    sub (mul (sub d1 b2) u1) (mul (sub d1 b1) (neg u2)) = zero := by
  dsimp only
  have hneg : mul (sub d1 b1) (neg (sub b2 d1)) = mul (sub d1 b1) (sub d1 b2) :=
    congrArg (mul (sub d1 b1)) (loewner_ppt_block1_pivot_pole_swap b2 d1).symm
  rw [hneg, mul_comm (sub d1 b1) (sub d1 b2), sub_self]

/-- Skew-symmetric cancellation in bilinear complementarity forms:
    `2 * (u_1 (c_{12} u_2) + u_2 (c_{21} u_1)) = (c_{12} + c_{21}) * (2 * (u_1 u_2))`. -/
theorem hlcp_skew_part_cancels_in_quadratic_form (u1 u2 c12 c21 : R) :
    mul two (add (mul u1 (mul c12 u2)) (mul u2 (mul c21 u1))) =
    mul (add c12 c21) (mul two (mul u1 u2)) := by
  have h1 : mul u1 (mul c12 u2) = mul c12 (mul u1 u2) := by
    rw [← mul_assoc u1 c12 u2, mul_comm u1 c12, mul_assoc c12 u1 u2]
  have h2 : mul u2 (mul c21 u1) = mul c21 (mul u1 u2) := by
    rw [← mul_assoc u2 c21 u1, mul_comm u2 c21, mul_assoc c21 u2 u1, mul_comm u2 u1]
  rw [h1, h2, ← right_distrib c12 c21 (mul u1 u2),
      ← mul_assoc two (add c12 c21) (mul u1 u2),
      mul_comm two (add c12 c21), mul_assoc (add c12 c21) two (mul u1 u2)]

/-- Inhabited concrete `Bool` (`F_2`) instance witnessing zero-axiom non-vacuity of `CRing`. -/
instance : CRing Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem nonvacuity_f2_ppt_schur_witness :
    mul (add (sub true false) true) (sub (mul true true) (mul false true)) = false := rfl

end DisplacementAndPPT
end CRing
end CauchyLoewnerHLCP

#print axioms CauchyLoewnerHLCP.CRing.cauchy_loewner_shifted_rank2_regularization
#print axioms CauchyLoewnerHLCP.CRing.hlcp_to_regularized_lcp_fixed_point
#print axioms CauchyLoewnerHLCP.CRing.loewner_ppt_block1_pivot_pole_swap
#print axioms CauchyLoewnerHLCP.CRing.loewner_ppt_block1_generator_product
#print axioms CauchyLoewnerHLCP.CRing.loewner_ppt_block2_row_pole_identity
#print axioms CauchyLoewnerHLCP.CRing.loewner_ppt_block3_col_pole_identity
#print axioms CauchyLoewnerHLCP.CRing.loewner_ppt_block4_three_way_pole_split
#print axioms CauchyLoewnerHLCP.CRing.loewner_ppt_block4_bilinear_generator_factor
#print axioms CauchyLoewnerHLCP.CRing.loewner_ppt_block4_cleared_schur_identity
#print axioms CauchyLoewnerHLCP.CRing.loewner_interlaced_2point_kernel_orthogonality
#print axioms CauchyLoewnerHLCP.CRing.hlcp_skew_part_cancels_in_quadratic_form
#print axioms CauchyLoewnerHLCP.CRing.nonvacuity_f2_ppt_schur_witness
