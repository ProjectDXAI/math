/-
Paper XXXIV — Leaf 1: Equicharacteristic Gauss-Manin Tangency & Closure vs.
Mixed-Characteristic Buium-Witt Lifting & mu_6 Orthogonal Eigenspace Splitting.
Zero explicit imports, literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXXIV.GaussManinAndBuiumWittDichotomy

structure CR (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section Helpers
variable {R : Type} {C : CR R}

def sub (C : CR R) (a b : R) : R := C.add a (C.neg b)
def smul (C : CR R) : Nat → R → R
  | 0, _ => C.zero
  | n + 1, a => C.add (smul C n a) a

private theorem add_zero (a : R) : C.add a C.zero = a := by rw [C.add_comm, C.zero_add]
private theorem add_right_neg (a : R) : C.add a (C.neg a) = C.zero := by rw [C.add_comm, C.add_left_neg]
private theorem add_left_comm (a b c : R) : C.add a (C.add b c) = C.add b (C.add a c) := by
  rw [← C.add_assoc, C.add_comm a b, C.add_assoc]
private theorem add_swap_mid (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc a b, add_left_comm b c d, ← C.add_assoc a c]
private theorem mul_left_comm (a b c : R) : C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]
private theorem right_distrib (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
private theorem mul_zero (a : R) : C.mul a C.zero = C.zero := by
  have h1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.mul a C.zero := by
    rw [← C.left_distrib, C.zero_add]
  have h2 := congrArg (C.add (C.neg (C.mul a C.zero))) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add] at h2; exact h2
private theorem zero_mul (a : R) : C.mul C.zero a = C.zero := by rw [C.mul_comm, mul_zero]
private theorem mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have h1 : C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero := by
    rw [← C.left_distrib, add_right_neg, mul_zero]
  have h2 := congrArg (C.add (C.neg (C.mul a b))) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero] at h2; exact h2
private theorem neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, mul_neg, C.mul_comm]
private theorem neg_add (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h1 : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    rw [add_swap_mid, add_right_neg, add_right_neg, C.zero_add]
  have h2 := congrArg (C.add (C.neg (C.add a b))) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero] at h2; exact h2.symm
private theorem neg_neg (a : R) : C.neg (C.neg a) = a := by
  have h : C.add (C.neg a) (C.neg (C.neg a)) = C.add (C.neg a) a := by rw [add_right_neg, C.add_left_neg]
  have h2 := congrArg (C.add a) h
  rw [← C.add_assoc, ← C.add_assoc, add_right_neg, C.zero_add, C.zero_add] at h2; exact h2
private theorem smul_add (n : Nat) (a b : R) :
    smul C n (C.add a b) = C.add (smul C n a) (smul C n b) := by
  induction n with
  | zero => exact (C.zero_add C.zero).symm
  | succ k ih => unfold smul; rw [ih, add_swap_mid]
private theorem smul_mul_left (n : Nat) (a b : R) : C.mul (smul C n a) b = smul C n (C.mul a b) := by
  induction n with | zero => exact zero_mul b | succ k ih => unfold smul; rw [right_distrib, ih]
private theorem smul_mul_right (n : Nat) (a b : R) : C.mul a (smul C n b) = smul C n (C.mul a b) := by
  rw [C.mul_comm, smul_mul_left, C.mul_comm]
private theorem smul_add_nat (m n : Nat) (a : R) :
    smul C (m + n) a = C.add (smul C m a) (smul C n a) := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ k ih => change C.add (smul C (m + k) a) a = C.add (smul C m a) (C.add (smul C k a) a); rw [ih, C.add_assoc]
private theorem smul_mul_nat (m n : Nat) (a : R) : smul C (m * n) a = smul C n (smul C m a) := by
  induction n with
  | zero => rfl
  | succ k ih => change smul C (m * k + m) a = C.add (smul C k (smul C m a)) (smul C m a); rw [smul_add_nat, ih]
private theorem smul_two (a : R) : smul C 2 a = C.add a a := by
  change C.add (C.add C.zero a) a = C.add a a; rw [C.zero_add]
end Helpers

section Theorems
variable {R : Type} (C : CR R)

/-- Theorem 1 (Universal Gauss-Manin Curve Tangency over Any Commutative Ring):
    On `E_{b,eps}: y^2 = x^3 + eps*x + b` with `Delta_eps = 4*eps^3 + 27*b^2`,
    the cleared-denominator Gauss-Manin vector field satisfies
      `y * dy2_cl = (3*x^2 + eps) * dx_cl + Delta_eps * x`
    identically over every commutative unital ring `R`. -/
theorem gauss_manin_curve_tangency (b eps x y z : R)
    (hcurve : C.mul y y = C.add (C.add (C.mul (C.mul x x) x) (C.mul eps x)) b) :
    let x2 := C.mul x x; let e2 := C.mul eps eps; let f' := C.add (smul C 3 x2) eps
    let delta := C.add (smul C 4 (C.mul e2 eps)) (smul C 27 (C.mul b b))
    let dx_cl := C.add (C.add (smul C 9 (C.mul b (C.add (C.mul y z) x2))) (smul C 6 (C.mul b eps))) (smul C 2 (C.mul e2 x))
    let dy2_cl := C.add (smul C 9 (C.mul b (C.mul f' z))) (C.mul (C.add (smul C 27 (C.mul b x)) (smul C 6 e2)) y)
    C.mul y dy2_cl = C.add (C.mul f' dx_cl) (C.mul delta x) := by
  intro x2 e2 f' delta dx_cl dy2_cl
  have hyz : C.mul y (smul C 9 (C.mul b (C.mul f' z))) =
             C.mul f' (smul C 9 (C.mul b (C.mul y z))) := by
    rw [smul_mul_right, smul_mul_right]; apply congrArg (smul C 9)
    rw [mul_left_comm y b, mul_left_comm y f', mul_left_comm f' b]
  have hLHS : C.mul y dy2_cl =
      C.add (C.mul f' (smul C 9 (C.mul b (C.mul y z))))
            (C.mul (C.add (smul C 27 (C.mul b x)) (smul C 6 e2)) (C.mul y y)) := by
    dsimp only [dy2_cl]; rw [C.left_distrib, hyz, C.mul_comm y (C.mul _ y), C.mul_assoc]
  have hRHS : C.mul f' dx_cl =
      C.add (C.mul f' (smul C 9 (C.mul b (C.mul y z))))
            (C.mul f' (C.add (C.add (smul C 9 (C.mul b x2)) (smul C 6 (C.mul b eps)))
                             (smul C 2 (C.mul e2 x)))) := by
    dsimp only [dx_cl]
    rw [C.left_distrib b (C.mul y z) x2, smul_add,
        C.add_assoc (smul C 9 (C.mul b (C.mul y z))),
        C.add_assoc (smul C 9 (C.mul b (C.mul y z))), C.left_distrib]
  rw [hLHS, hRHS, C.add_assoc]
  apply congrArg (C.add (C.mul f' (smul C 9 (C.mul b (C.mul y z)))))
  rw [hcurve]
  have ht1 : C.mul (smul C 27 (C.mul b x)) (C.mul x2 x) =
             C.mul (smul C 3 x2) (smul C 9 (C.mul b x2)) := by
    rw [smul_mul_left, smul_mul_left, smul_mul_right, ← smul_mul_nat (C := C) 9 3]
    apply congrArg (smul C 27)
    rw [C.mul_assoc b x (C.mul x2 x), mul_left_comm x x2 x, mul_left_comm x2 b x2]
  have ht2 : C.mul (smul C 27 (C.mul b x)) (C.mul eps x) =
             C.add (C.mul (smul C 3 x2) (smul C 6 (C.mul b eps)))
                   (C.mul eps (smul C 9 (C.mul b x2))) := by
    have hA : C.mul (smul C 3 x2) (smul C 6 (C.mul b eps)) = smul C 18 (C.mul b (C.mul eps x2)) := by
      rw [smul_mul_left, smul_mul_right, ← smul_mul_nat (C := C) 6 3]; apply congrArg (smul C 18)
      rw [C.mul_comm x2 (C.mul b eps), C.mul_assoc b eps x2]
    have hB : C.mul eps (smul C 9 (C.mul b x2)) = smul C 9 (C.mul b (C.mul eps x2)) := by
      rw [smul_mul_right]; apply congrArg (smul C 9); rw [mul_left_comm eps b x2]
    have hC : C.mul (smul C 27 (C.mul b x)) (C.mul eps x) = smul C 27 (C.mul b (C.mul eps x2)) := by
      rw [smul_mul_left]; apply congrArg (smul C 27)
      rw [C.mul_assoc b x (C.mul eps x), mul_left_comm x eps x]
    rw [hA, hB, hC, ← smul_add_nat (C := C) 18 9]
  have ht3 : C.mul (smul C 27 (C.mul b x)) b = C.mul (smul C 27 (C.mul b b)) x := by
    rw [smul_mul_left, smul_mul_left]; apply congrArg (smul C 27)
    rw [C.mul_assoc b x b, C.mul_comm x b, ← C.mul_assoc b b x]
  have ht4 : C.mul (smul C 6 e2) (C.mul x2 x) = C.mul (smul C 3 x2) (smul C 2 (C.mul e2 x)) := by
    rw [smul_mul_left, smul_mul_left, smul_mul_right, ← smul_mul_nat (C := C) 2 3]
    apply congrArg (smul C 6); rw [mul_left_comm e2 x2 x]
  have ht5 : C.mul (smul C 6 e2) (C.mul eps x) =
             C.add (C.mul eps (smul C 2 (C.mul e2 x))) (C.mul (smul C 4 (C.mul e2 eps)) x) := by
    have hA : C.mul eps (smul C 2 (C.mul e2 x)) = smul C 2 (C.mul (C.mul e2 eps) x) := by
      rw [smul_mul_right]; apply congrArg (smul C 2); rw [← C.mul_assoc eps e2 x, C.mul_comm eps e2]
    have hB : C.mul (smul C 4 (C.mul e2 eps)) x = smul C 4 (C.mul (C.mul e2 eps) x) := smul_mul_left 4 _ x
    have hC : C.mul (smul C 6 e2) (C.mul eps x) = smul C 6 (C.mul (C.mul e2 eps) x) := by
      rw [smul_mul_left, ← C.mul_assoc e2 eps x]
    rw [hA, hB, hC, ← smul_add_nat (C := C) 2 4]
  have ht6 : C.mul (smul C 6 e2) b = C.mul eps (smul C 6 (C.mul b eps)) := by
    rw [smul_mul_left, smul_mul_right]; apply congrArg (smul C 6)
    rw [mul_left_comm eps b eps, C.mul_comm e2 b]
  dsimp only [f', delta]
  rw [right_distrib, C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib,
      right_distrib, right_distrib, C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib]
  change C.add (C.add (C.add (C.mul (smul C 27 (C.mul b x)) (C.mul x2 x)) _) _)
               (C.add (C.add (C.mul (smul C 6 e2) (C.mul x2 x)) _) _) = _
  rw [ht1, ht2, ht3, ht4, ht5, ht6]
  let T1 := C.mul (smul C 3 x2) (smul C 9 (C.mul b x2)); let T2 := C.mul (smul C 3 x2) (smul C 6 (C.mul b eps))
  let T3 := C.mul eps (smul C 9 (C.mul b x2)); let T4 := C.mul (smul C 27 (C.mul b b)) x
  let T5 := C.mul (smul C 3 x2) (smul C 2 (C.mul e2 x)); let T6 := C.mul eps (smul C 2 (C.mul e2 x))
  let T7 := C.mul (smul C 4 (C.mul e2 eps)) x; let T8 := C.mul eps (smul C 6 (C.mul b eps))
  change C.add (C.add (C.add T1 (C.add T2 T3)) T4) (C.add (C.add T5 (C.add T6 T7)) T8) =
         C.add (C.add (C.add (C.add T1 T2) T5) (C.add (C.add T3 T8) T6)) (C.add T7 T4)
  rw [← C.add_assoc T1 T2 T3, C.add_assoc (C.add T1 T2) T3 T4, C.add_comm T3 T4, ← C.add_assoc (C.add T1 T2) T4 T3,
      C.add_comm T6 T7, ← C.add_assoc T5 T7 T6, C.add_assoc (C.add T5 T7) T6 T8, C.add_comm T6 T8,
      add_swap_mid (C.add (C.add T1 T2) T4) T3 (C.add T5 T7) (C.add T8 T6),
      add_swap_mid (C.add T1 T2) T4 T5 T7, C.add_comm T4 T7, ← C.add_assoc T3 T8 T6,
      C.add_assoc (C.add (C.add T1 T2) T5), C.add_comm (C.add T7 T4) (C.add (C.add T3 T8) T6), ← C.add_assoc]

/-- Theorem 2 (Exact mu_6 Orthogonal Eigenspace Separation & 3-Fold Trace Vanishing):
    When `w^2 + w + 1 = 0`, any `w`-eigenvector `u` and `w^2`-eigenvector `v` satisfy
    `u + w*u + w^2*u = 0` and separate cleanly under `tau - w^2` and `tau - w`. -/
theorem mu6_orthogonal_eigenspace_split (w u v tau_u tau_v : R)
    (hw : C.add (C.add (C.mul w w) w) C.one = C.zero)
    (hu : tau_u = C.mul w u) (hv : tau_v = C.mul (C.mul w w) v) :
    C.add (C.add (C.mul (C.mul w w) u) (C.mul w u)) u = C.zero ∧
    sub C (C.add tau_u tau_v) (C.mul (C.mul w w) (C.add u v)) = C.mul (sub C w (C.mul w w)) u ∧
    sub C (C.add tau_u tau_v) (C.mul w (C.add u v)) = C.mul (sub C (C.mul w w) w) v := by
  refine ⟨?_, ?_, ?_⟩
  · have h : C.add (C.add (C.mul (C.mul w w) u) (C.mul w u)) u =
             C.mul (C.add (C.add (C.mul w w) w) C.one) u := by
      rw [right_distrib, right_distrib, C.one_mul]
    rw [h, hw, zero_mul]
  · rw [hu, hv]; unfold sub
    rw [C.left_distrib, neg_add, add_swap_mid, add_right_neg, add_zero, right_distrib, neg_mul]
  · rw [hu, hv]; unfold sub
    rw [C.left_distrib, neg_add, add_swap_mid, add_right_neg, C.zero_add, right_distrib, neg_mul]

/-- Theorem 3 (Exact Witt-Carry Curve Lifting Linearization mod q^2):
    In any commutative ring `R`, expanding `(ty + q*g1)^2 - (tx + q*b1)^3 - b_can`
    when `tx^3 + b_can - ty^2 = q*w1` yields `q*(2*ty*g1 - 3*tx^2*b1 - w1) + q^2*(...)`. -/
theorem witt_carry_curve_linearization (q tx ty b1 g1 b_can w1 : R)
    (hwitt : sub C (C.add (C.mul (C.mul tx tx) tx) b_can) (C.mul ty ty) = C.mul q w1) :
    let q2 := C.mul q q
    let lhs := sub C (C.mul (C.add ty (C.mul q g1)) (C.add ty (C.mul q g1)))
                     (C.add (C.mul (C.mul (C.add tx (C.mul q b1)) (C.add tx (C.mul q b1)))
                                   (C.add tx (C.mul q b1))) b_can)
    let lin := sub C (sub C (smul C 2 (C.mul ty g1)) (smul C 3 (C.mul (C.mul tx tx) b1))) w1
    let rem := sub C (C.mul g1 g1)
                     (C.add (smul C 3 (C.mul tx (C.mul b1 b1))) (C.mul q (C.mul (C.mul b1 b1) b1)))
    lhs = C.add (C.mul q lin) (C.mul q2 rem) := by
  intro q2 lhs lin rem
  have hsq : C.mul (C.add ty (C.mul q g1)) (C.add ty (C.mul q g1)) =
      C.add (C.add (C.mul ty ty) (C.mul q (smul C 2 (C.mul ty g1)))) (C.mul q2 (C.mul g1 g1)) := by
    rw [right_distrib, C.left_distrib, C.left_distrib, smul_mul_right, smul_two,
        mul_left_comm ty q g1, C.mul_assoc q g1 ty, C.mul_comm g1 ty,
        C.mul_assoc q g1 (C.mul q g1), mul_left_comm g1 q g1, ← C.mul_assoc q q,
        C.add_assoc (C.mul ty ty), ← C.add_assoc (C.mul q (C.mul ty g1)), ← C.add_assoc]
  have hcub : C.mul (C.mul (C.add tx (C.mul q b1)) (C.add tx (C.mul q b1))) (C.add tx (C.mul q b1)) =
      C.add (C.add (C.mul (C.mul tx tx) tx) (C.mul q (smul C 3 (C.mul (C.mul tx tx) b1))))
            (C.mul q2 (C.add (smul C 3 (C.mul tx (C.mul b1 b1))) (C.mul q (C.mul (C.mul b1 b1) b1)))) := by
    have hsqx : C.mul (C.add tx (C.mul q b1)) (C.add tx (C.mul q b1)) =
        C.add (C.add (C.mul tx tx) (smul C 2 (C.mul q (C.mul tx b1)))) (C.mul q2 (C.mul b1 b1)) := by
      rw [right_distrib, C.left_distrib, C.left_distrib, smul_two,
          mul_left_comm tx q b1, C.mul_assoc q b1 tx, C.mul_comm b1 tx,
          C.mul_assoc q b1 (C.mul q b1), mul_left_comm b1 q b1, ← C.mul_assoc q q,
          C.add_assoc (C.mul tx tx), ← C.add_assoc (C.mul q (C.mul tx b1)), ← C.add_assoc]
    rw [hsqx, C.left_distrib, right_distrib, right_distrib, right_distrib, right_distrib]
    have c1 : C.add (C.mul (smul C 2 (C.mul q (C.mul tx b1))) tx) (C.mul (C.mul tx tx) (C.mul q b1)) =
              C.mul q (smul C 3 (C.mul (C.mul tx tx) b1)) := by
      rw [smul_mul_left, smul_mul_right, C.mul_assoc q, C.mul_assoc tx b1 tx,
          C.mul_comm b1 tx, ← C.mul_assoc tx tx b1, mul_left_comm (C.mul tx tx) q b1]; rfl
    have c2 : C.add (C.mul (C.mul q2 (C.mul b1 b1)) tx)
                    (C.mul (smul C 2 (C.mul q (C.mul tx b1))) (C.mul q b1)) =
              C.mul q2 (smul C 3 (C.mul tx (C.mul b1 b1))) := by
      rw [smul_mul_left, smul_mul_right, C.mul_assoc q (C.mul tx b1) (C.mul q b1),
          mul_left_comm (C.mul tx b1) q b1, ← C.mul_assoc q q, C.mul_assoc tx b1 b1,
          C.mul_assoc q2, C.mul_comm (C.mul b1 b1) tx, C.add_comm]; rfl
    have c3 : C.mul (C.mul q2 (C.mul b1 b1)) (C.mul q b1) =
              C.mul q2 (C.mul q (C.mul (C.mul b1 b1) b1)) := by
      rw [C.mul_assoc q2, mul_left_comm (C.mul b1 b1) q b1]
    rw [C.left_distrib q2, ← c1, ← c2, ← c3]
    let U0 := C.mul (C.mul tx tx) tx; let U1 := C.mul (smul C 2 (C.mul q (C.mul tx b1))) tx
    let U2 := C.mul (C.mul q2 (C.mul b1 b1)) tx; let U3 := C.mul (C.mul tx tx) (C.mul q b1)
    let U4 := C.mul (smul C 2 (C.mul q (C.mul tx b1))) (C.mul q b1); let U5 := C.mul (C.mul q2 (C.mul b1 b1)) (C.mul q b1)
    change C.add (C.add (C.add U0 U1) U2) (C.add (C.add U3 U4) U5) =
           C.add (C.add U0 (C.add U1 U3)) (C.add (C.add U2 U4) U5)
    rw [C.add_assoc U0 U1 U2, C.add_assoc U0, C.add_assoc U0 (C.add U1 U3), C.add_assoc U3 U4 U5]
    apply congrArg (C.add U0)
    rw [add_swap_mid U1 U2 U3 (C.add U4 U5), ← C.add_assoc U2 U4 U5]
  dsimp only [lhs, lin, rem]; unfold sub at *
  rw [hsq, hcub, C.left_distrib q, C.left_distrib q, C.left_distrib q2 (C.mul g1 g1),
      mul_neg, mul_neg, mul_neg, ← hwitt, neg_add, neg_add, neg_add, neg_add, neg_add, neg_neg]
  let A0 := C.mul ty ty; let A1 := C.mul q (smul C 2 (C.mul ty g1)); let A2 := C.mul q2 (C.mul g1 g1)
  let X3 := C.neg (C.mul (C.mul tx tx) tx); let Bc := C.neg b_can
  let B1 := C.neg (C.mul q (smul C 3 (C.mul (C.mul tx tx) b1)))
  let B2 := C.neg (C.mul q2 (C.add (smul C 3 (C.mul tx (C.mul b1 b1))) (C.mul q (C.mul (C.mul b1 b1) b1))))
  change C.add (C.add (C.add A0 A1) A2) (C.add (C.add (C.add X3 B1) B2) Bc) =
         C.add (C.add (C.add A1 B1) (C.add (C.add X3 Bc) A0)) (C.add A2 B2)
  rw [C.add_comm A0 A1, C.add_assoc (C.add X3 B1) B2 Bc, C.add_comm B2 Bc,
      ← C.add_assoc (C.add X3 B1) Bc B2, C.add_comm X3 B1, C.add_assoc B1 X3 Bc,
      add_swap_mid (C.add A1 A0) A2 (C.add B1 (C.add X3 Bc)) B2,
      add_swap_mid A1 A0 B1 (C.add X3 Bc), C.add_comm A0 (C.add X3 Bc)]

/-- Theorem 4 (Exact Non-Canonical q-Adic Tangent Split into Orthogonal Eigenspaces):
    `beta_nc([w]P) - w^2 * beta_nc(P) = (w - w^2) * beta_can(P)` isolates the canonical
    Buium jet purely from any non-canonical lift with `w^2`-perturbation `delta`. -/
theorem noncanonical_tangent_eigenspace_isolation (w beta_can delta beta_nc_w : R)
    (hact : beta_nc_w = C.add (C.mul w beta_can) (C.mul (C.mul w w) delta)) :
    sub C beta_nc_w (C.mul (C.mul w w) (C.add beta_can delta)) =
    C.mul (sub C w (C.mul w w)) beta_can := by
  rw [hact]; unfold sub
  rw [C.left_distrib, neg_add, add_swap_mid, add_right_neg, add_zero, right_distrib, neg_mul]

end Theorems

end PaperXXXIV.GaussManinAndBuiumWittDichotomy
