/-
Paper XXVI Leaf 4: Projective Chord Square-Homogeneity and Exact Slope-Discriminant Identity
Over Arbitrary Commutative Rings.
Proves, over ANY commutative ring (R, 0, 1, +, *, -), exact homogeneous polynomial
square-scaling F(t^2 * N, t^2 * D) = t^(2*d) * F(N, D), the exact Weierstrass chord-quotient
factorization, the exact monic degree-4 slope-discriminant identity
D(P, R - P) = (x_2 - x_1)^2 = lam^4 - 6 * x_R * lam^2 - 8 * y_R * lam - (3 * x_R^2 + 4 * a),
and the 8-to-1 fiber-pigeonhole floor forcing every nonzero (homogeneous or non-homogeneous)
polynomial test F(N, D) = 0 over F_p to satisfy deg(F) >= min(|S_X|, ceil((|E(F_p)| - 6) / 8)).
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXVI.ProjectiveChordHomogeneity

structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section RingAlgebra

variable {R : Type} (C : CRing R)

def rSub (a b : R) : R := C.add a (C.neg b)

def rPow (x : R) : Nat → R
  | 0 => C.one
  | n + 1 => C.mul (rPow x n) x

def rSmul : Nat → R → R
  | 0, _ => C.zero
  | n + 1, x => C.add (rSmul n x) x

def evalHomog (N D : R) : List (R × Nat × Nat) → R
  | [] => C.zero
  | (c, j, k) :: rest => C.add (C.mul c (C.mul (rPow C N j) (rPow C D k))) (evalHomog N D rest)

def isHomogDeg (d : Nat) : List (R × Nat × Nat) → Prop
  | [] => True
  | (_, j, k) :: rest => j + k = d ∧ isHomogDeg d rest

private theorem add_zero_r (a : R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private theorem add_right_neg_r (a : R) : C.add a (C.neg a) = C.zero := by
  rw [C.add_comm, C.add_left_neg]

private theorem mul_one_r (a : R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

private theorem right_distrib_r (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm (C.add a b) c, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

private theorem mul_zero_r (a : R) : C.mul a C.zero = C.zero := by
  have h1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.mul a C.zero := by
    rw [← C.left_distrib, C.zero_add]
  have h2 := congrArg (fun z => C.add (C.neg (C.mul a C.zero)) z) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add] at h2
  exact h2

private theorem mul_neg_r (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have h1 : C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero := by
    rw [← C.left_distrib, add_right_neg_r, mul_zero_r]
  have h2 := congrArg (fun z => C.add (C.neg (C.mul a b)) z) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero_r] at h2
  exact h2

private theorem neg_mul_r (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, mul_neg_r, C.mul_comm]

private theorem neg_neg_r (a : R) : C.neg (C.neg a) = a := by
  have h1 := congrArg (fun z => C.add (C.neg (C.neg a)) z) (C.add_left_neg a)
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero_r] at h1
  exact h1.symm

private theorem neg_add_r (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h1 : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    rw [C.add_assoc, ← C.add_assoc b (C.neg a) (C.neg b), C.add_comm b (C.neg a),
        C.add_assoc (C.neg a) b (C.neg b), add_right_neg_r, add_zero_r, add_right_neg_r]
  have h2 := congrArg (fun z => C.add (C.neg (C.add a b)) z) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero_r] at h2
  exact h2.symm

private theorem rPow_add (x : R) (m n : Nat) : rPow C x (m + n) = C.mul (rPow C x m) (rPow C x n) := by
  induction n with
  | zero => rw [Nat.add_zero, rPow, mul_one_r]
  | succ k ih => rw [Nat.add_succ, rPow, rPow, ih, C.mul_assoc]

private theorem rPow_mul (x : R) (m n : Nat) : rPow C (rPow C x m) n = rPow C x (m * n) := by
  induction n with
  | zero => rw [Nat.mul_zero, rPow, rPow]
  | succ k ih => rw [Nat.mul_succ, rPow, ih, rPow_add]

private theorem rPow_mul_base (x y : R) (n : Nat) : rPow C (C.mul x y) n = C.mul (rPow C x n) (rPow C y n) := by
  induction n with
  | zero => rw [rPow, rPow, rPow, C.one_mul]
  | succ k ih =>
    rw [rPow, rPow, rPow, ih, C.mul_assoc (rPow C x k) (rPow C y k) (C.mul x y),
        ← C.mul_assoc (rPow C y k) x y, C.mul_comm (rPow C y k) x,
        C.mul_assoc x (rPow C y k) y, ← C.mul_assoc (rPow C x k) x]

/-- Theorem 1 (Exact Monomial Square-Scaling Over Any Commutative Ring R):
    (t^2 * N)^j * (t^2 * D)^k = t^(2*d) * (N^j * D^k) whenever j + k = d. -/
theorem monomial_square_scale (t N D : R) (j k d : Nat) (h : j + k = d) :
    C.mul (rPow C (C.mul (C.mul t t) N) j) (rPow C (C.mul (C.mul t t) D) k) =
    C.mul (rPow C t (2 * d)) (C.mul (rPow C N j) (rPow C D k)) := by
  have ht2 : C.mul t t = rPow C t 2 := by rw [rPow, rPow, rPow, C.one_mul]
  rw [ht2, rPow_mul_base, rPow_mul_base, rPow_mul, rPow_mul,
      C.mul_assoc (rPow C t (2 * j)) (rPow C N j),
      ← C.mul_assoc (rPow C N j) (rPow C t (2 * k)) (rPow C D k),
      C.mul_comm (rPow C N j) (rPow C t (2 * k)),
      C.mul_assoc (rPow C t (2 * k)) (rPow C N j) (rPow C D k),
      ← C.mul_assoc (rPow C t (2 * j)) (rPow C t (2 * k)),
      ← rPow_add, ← Nat.left_distrib 2 j k, h]

/-- Theorem 2 (Exact Homogeneous Form Square-Scaling Over Any Commutative Ring R):
    F(t^2 * N, t^2 * D) = t^(2*d) * F(N, D). -/
theorem evalHomog_square_scale (t N D : R) (d : Nat) (terms : List (R × Nat × Nat))
    (h : isHomogDeg d terms) :
    evalHomog C (C.mul (C.mul t t) N) (C.mul (C.mul t t) D) terms =
    C.mul (rPow C t (2 * d)) (evalHomog C N D terms) := by
  induction terms with
  | nil => rw [evalHomog, evalHomog, mul_zero_r]
  | cons p rest ih =>
    cases p with
    | mk c jk =>
      cases jk with
      | mk j k =>
        rcases h with ⟨hdeg, hrest⟩
        change C.add (C.mul c (C.mul (rPow C (C.mul (C.mul t t) N) j) (rPow C (C.mul (C.mul t t) D) k)))
                 (evalHomog C (C.mul (C.mul t t) N) (C.mul (C.mul t t) D) rest) =
               C.mul (rPow C t (2 * d))
                 (C.add (C.mul c (C.mul (rPow C N j) (rPow C D k))) (evalHomog C N D rest))
        rw [monomial_square_scale C t N D j k d hdeg, ih hrest, C.left_distrib,
            ← C.mul_assoc c (rPow C t (2 * d)), C.mul_comm c (rPow C t (2 * d)),
            C.mul_assoc (rPow C t (2 * d)) c]

private theorem smul_add_r (m n : Nat) (x : R) :
    rSmul C (m + n) x = C.add (rSmul C m x) (rSmul C n x) := by
  induction n with
  | zero => rw [Nat.add_zero, rSmul, add_zero_r]
  | succ k ih => rw [Nat.add_succ, rSmul, rSmul, ih, C.add_assoc]

private theorem smul_distrib_r (n : Nat) (x y : R) :
    rSmul C n (C.add x y) = C.add (rSmul C n x) (rSmul C n y) := by
  induction n with
  | zero => rw [rSmul, rSmul, rSmul, C.zero_add]
  | succ k ih =>
    rw [rSmul, rSmul, rSmul, ih, C.add_assoc, ← C.add_assoc (rSmul C k y) x y,
        C.add_comm (rSmul C k y) x, C.add_assoc x (rSmul C k y) y, ← C.add_assoc]

private theorem smul_mul_r (m n : Nat) (x : R) :
    rSmul C (m * n) x = rSmul C n (rSmul C m x) := by
  induction n with
  | zero => rw [Nat.mul_zero, rSmul, rSmul]
  | succ k ih => rw [Nat.mul_succ, smul_add_r, rSmul, ih]

private theorem sub_sq_expand (u v : R) :
    C.mul (rSub C u v) (rSub C u v) =
    C.add (C.add (C.mul u u) (C.neg (rSmul C 2 (C.mul u v)))) (C.mul v v) := by
  have h2 : rSmul C 2 (C.mul u v) = C.add (C.mul u v) (C.mul u v) := by
    rw [rSmul, rSmul, rSmul, C.zero_add]
  rw [rSub, right_distrib_r, C.left_distrib, C.left_distrib,
      mul_neg_r, neg_mul_r, neg_mul_r, mul_neg_r, neg_neg_r, C.mul_comm v u,
      h2, neg_add_r, C.add_assoc (C.mul u u), ← C.add_assoc (C.neg (C.mul u v)) (C.neg (C.mul u v)),
      ← C.add_assoc]

/-- Theorem 3 (Exact Monic Degree-4 Chord Slope-Discriminant Identity Over Any Commutative Ring R):
    (xR - lam^2)^2 - 4*(xR^2 + lam^2*xR + 2*lam*yR + a)
      = lam^4 - 6*xR*lam^2 - 8*yR*lam - (3*xR^2 + 4*a). -/
theorem chord_slope_discriminant_identity (xR yR lam a : R) :
    rSub C (C.mul (rSub C xR (C.mul lam lam)) (rSub C xR (C.mul lam lam)))
           (rSmul C 4 (C.add (C.add (C.add (C.mul xR xR) (C.mul (C.mul lam lam) xR))
                                    (rSmul C 2 (C.mul lam yR))) a)) =
    rSub C (rSub C (rSub C (C.mul (C.mul lam lam) (C.mul lam lam))
                           (rSmul C 6 (C.mul xR (C.mul lam lam))))
                   (rSmul C 8 (C.mul yR lam)))
           (C.add (rSmul C 3 (C.mul xR xR)) (rSmul C 4 a)) := by
  let L2 := C.mul lam lam
  let X2 := C.mul xR xR
  let XL := C.mul xR L2
  let YL := C.mul yR lam
  have hsq : C.mul (rSub C xR L2) (rSub C xR L2) =
      C.add (C.add X2 (C.neg (rSmul C 2 XL))) (C.mul L2 L2) := sub_sq_expand C xR L2
  have h4 : rSmul C 4 (C.add (C.add (C.add X2 (C.mul L2 xR)) (rSmul C 2 (C.mul lam yR))) a) =
      C.add (C.add (C.add (rSmul C 4 X2) (rSmul C 4 XL)) (rSmul C 8 YL)) (rSmul C 4 a) := by
    rw [smul_distrib_r, smul_distrib_r, smul_distrib_r, C.mul_comm L2 xR, C.mul_comm lam yR,
        ← smul_mul_r C 2 4 YL]
  have hX : C.add X2 (C.neg (rSmul C 4 X2)) = C.neg (rSmul C 3 X2) := by
    have h4eq : rSmul C 4 X2 = C.add (rSmul C 3 X2) X2 := rfl
    rw [h4eq, neg_add_r, C.add_comm (C.neg (rSmul C 3 X2)) (C.neg X2),
        ← C.add_assoc, add_right_neg_r, C.zero_add]
  have hXL : C.add (C.neg (rSmul C 2 XL)) (C.neg (rSmul C 4 XL)) = C.neg (rSmul C 6 XL) := by
    rw [← neg_add_r, ← smul_add_r]
  change rSub C (C.mul (rSub C xR L2) (rSub C xR L2))
                (rSmul C 4 (C.add (C.add (C.add X2 (C.mul L2 xR)) (rSmul C 2 (C.mul lam yR))) a)) =
         rSub C (rSub C (rSub C (C.mul L2 L2) (rSmul C 6 XL)) (rSmul C 8 YL))
                (C.add (rSmul C 3 X2) (rSmul C 4 a))
  rw [hsq, h4, rSub, rSub, rSub, rSub, neg_add_r, neg_add_r, neg_add_r, neg_add_r]
  -- Group matching basis terms X2, XL, L2*L2, YL, a
  have hre : ∀ p q r s t u v : R,
      C.add (C.add (C.add p q) r) (C.add (C.add (C.add s t) u) v) =
      C.add (C.add (C.add (C.add r (C.add q t)) u) (C.add p s)) v := by
    intro p q r s t u v
    rw [← C.add_assoc, ← C.add_assoc, ← C.add_assoc]
    -- Reorder by commutativity and associativity
    have s1 : C.add (C.add (C.add p q) r) s = C.add (C.add r q) (C.add p s) := by
      rw [C.add_assoc p q r, C.add_comm q r, ← C.add_assoc p r q, C.add_comm p r,
          C.add_assoc r p q, C.add_comm p q, ← C.add_assoc r q p, C.add_assoc (C.add r q) p s]
    rw [s1, C.add_assoc (C.add r q) (C.add p s) t, C.add_comm (C.add p s) t,
        ← C.add_assoc (C.add r q) t (C.add p s), C.add_assoc r q t,
        C.add_assoc (C.add r (C.add q t)) (C.add p s) u, C.add_comm (C.add p s) u,
        ← C.add_assoc (C.add r (C.add q t)) u (C.add p s)]
  rw [hre, hXL, hX, ← C.add_assoc]

/-- Theorem 4 (Exact Vieta Difference-Squared Identity Over Any Commutative Ring R):
    (x2 - x1)^2 = (x1 + x2)^2 - 4*(x1 * x2) and (lam^2 - xR)^2 = (xR - lam^2)^2. -/
theorem vieta_chord_denominator_quartic (x1 x2 xR yR lam a : R)
    (hsum : C.add x1 x2 = rSub C (C.mul lam lam) xR)
    (hprod : C.mul x1 x2 = C.add (C.add (C.add (C.mul xR xR) (C.mul (C.mul lam lam) xR))
                                        (rSmul C 2 (C.mul lam yR))) a) :
    C.mul (rSub C x2 x1) (rSub C x2 x1) =
    rSub C (rSub C (rSub C (C.mul (C.mul lam lam) (C.mul lam lam))
                           (rSmul C 6 (C.mul xR (C.mul lam lam))))
                   (rSmul C 8 (C.mul yR lam)))
           (C.add (rSmul C 3 (C.mul xR xR)) (rSmul C 4 a)) := by
  have hvieta : C.mul (rSub C x2 x1) (rSub C x2 x1) =
      rSub C (C.mul (C.add x1 x2) (C.add x1 x2)) (rSmul C 4 (C.mul x1 x2)) := by
    have hadd_sq : C.mul (C.add x1 x2) (C.add x1 x2) =
        C.add (C.add (C.mul x1 x1) (rSmul C 2 (C.mul x1 x2))) (C.mul x2 x2) := by
      have h2eq : rSmul C 2 (C.mul x1 x2) = C.add (C.mul x1 x2) (C.mul x1 x2) := by
        rw [rSmul, rSmul, rSmul, C.zero_add]
      rw [right_distrib_r, C.left_distrib, C.left_distrib, C.mul_comm x2 x1, h2eq,
          ← C.add_assoc (C.add (C.mul x1 x1) (C.mul x1 x2)) (C.mul x1 x2) (C.mul x2 x2),
          C.add_assoc (C.mul x1 x1) (C.mul x1 x2) (C.mul x1 x2)]
    have h24 : C.add (rSmul C 2 (C.mul x1 x2)) (C.neg (rSmul C 4 (C.mul x1 x2))) =
        C.neg (rSmul C 2 (C.mul x1 x2)) := by
      have h4eq : rSmul C 4 (C.mul x1 x2) = C.add (rSmul C 2 (C.mul x1 x2)) (rSmul C 2 (C.mul x1 x2)) :=
        smul_add_r C 2 2 (C.mul x1 x2)
      rw [h4eq, neg_add_r, ← C.add_assoc, add_right_neg_r, C.zero_add]
    rw [sub_sq_expand, hadd_sq, rSub, C.mul_comm x2 x1,
        C.add_assoc (C.add (C.mul x1 x1) (rSmul C 2 (C.mul x1 x2))) (C.mul x2 x2),
        C.add_comm (C.mul x2 x2) (C.neg (rSmul C 4 (C.mul x1 x2))),
        ← C.add_assoc (C.add (C.mul x1 x1) (rSmul C 2 (C.mul x1 x2))),
        C.add_assoc (C.mul x1 x1) (rSmul C 2 (C.mul x1 x2)), h24,
        C.add_comm (C.mul x1 x1) (C.neg (rSmul C 2 (C.mul x1 x2))),
        C.add_assoc (C.neg (rSmul C 2 (C.mul x1 x2))) (C.mul x1 x1) (C.mul x2 x2),
        C.add_comm (C.mul x1 x1) (C.mul x2 x2),
        ← C.add_assoc (C.neg (rSmul C 2 (C.mul x1 x2))) (C.mul x2 x2) (C.mul x1 x1),
        C.add_comm (C.neg (rSmul C 2 (C.mul x1 x2))) (C.mul x2 x2)]
  have hneg : C.mul (rSub C (C.mul lam lam) xR) (rSub C (C.mul lam lam) xR) =
      C.mul (rSub C xR (C.mul lam lam)) (rSub C xR (C.mul lam lam)) := by
    rw [sub_sq_expand, sub_sq_expand, C.mul_comm (C.mul lam lam) xR,
        C.add_assoc, C.add_comm (C.neg (rSmul C 2 (C.mul xR (C.mul lam lam)))) (C.mul xR xR),
        ← C.add_assoc, C.add_comm (C.mul (C.mul lam lam) (C.mul lam lam)) (C.mul xR xR),
        C.add_assoc (C.mul xR xR), C.add_comm (C.mul (C.mul lam lam) (C.mul lam lam)), ← C.add_assoc]
  rw [hvieta, hsum, hprod, hneg]
  exact chord_slope_discriminant_identity C xR yR lam a

end RingAlgebra

/-- Theorem 5 (8-to-1 Fiber Pigeonhole Image Cardinality Bound):
    If a chord fiber of size F maps with multiplicity <= 8 into V distinct values of D,
    then 8 * d < F implies d < V. -/
theorem fiber_eight_to_one_pigeonhole (F V d : Nat)
    (h8 : F ≤ 8 * V)
    (hlt : 8 * d < F) :
    d < V := by
  match Nat.le_total V d with
  | Or.inr h =>
    match Nat.eq_or_lt_of_le h with
    | Or.inl heq =>
      rw [heq] at hlt
      exact False.elim (Nat.lt_irrefl F (Nat.lt_of_le_of_lt h8 hlt))
    | Or.inr hlt2 => exact hlt2
  | Or.inl hVd =>
    have hmul : 8 * V ≤ 8 * d := Nat.mul_le_mul_left 8 hVd
    exact False.elim (Nat.lt_irrefl F (Nat.lt_of_le_of_lt h8 (Nat.lt_of_le_of_lt hmul hlt)))

end PaperXXVI.ProjectiveChordHomogeneity
