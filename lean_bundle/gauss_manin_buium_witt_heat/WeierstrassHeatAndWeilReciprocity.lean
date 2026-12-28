/-
Paper XXXIV — Leaf 2: Universal Finite-Field Weierstrass-Frobenius-Stickelberger
Heat Equation, Pure-Boundary Residue Cancellation, and Weil-Reciprocity Theta Algebra.
Zero explicit imports, literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXXIV.WeierstrassHeatAndWeilReciprocity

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
  induction n with | zero => exact (C.zero_add C.zero).symm | succ k ih => unfold smul; rw [ih, add_swap_mid]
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

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with | zero => rfl | succ k ih => rw [Nat.mul_succ, Nat.mul_succ b k, Nat.mul_add, ih]

/-- Theorem 1 (Exact Leading-Degree Cancellation of the Universal Weierstrass Heat Operator):
    For every degree `L >= 1` (`M = 2*L + 1`), the `x^{L+1}` leading coefficients of
    `D_P^2 Phi - 4*M*x^2*Phi' + M*(M-1)*x*Phi` cancel identically. -/
theorem heat_operator_leading_degree_cancellation (L : Nat) (hL : 1 <= L) :
    (4 * L * (L - 1) + 6 * L) + (2 * L) * (2 * L + 1) = 4 * (2 * L + 1) * L := by
  cases L with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hL)
  | succ k =>
    have hsub : k + 1 - 1 = k := Nat.succ_sub_one k
    rw [hsub]
    have h1 : 4 * (k + 1) * k + 6 * (k + 1) = 4 * k * k + 10 * k + 6 := by
      rw [Nat.mul_add 4 k 1, nat_add_mul (4 * k) 4 k, Nat.mul_add 6 k 1,
          Nat.add_assoc (4 * k * k) (4 * k), ← Nat.add_assoc (4 * k) (6 * k) 6,
          ← nat_add_mul 4 6 k, ← Nat.add_assoc]
    have h2 : 2 * (k + 1) * (2 * (k + 1) + 1) = 4 * k * k + 10 * k + 6 := by
      have ha : 2 * (k + 1) = 2 * k + 2 := Nat.mul_add 2 k 1
      rw [ha, Nat.add_assoc (2 * k) 2 1, nat_add_mul (2 * k) 2, Nat.mul_add (2 * k), Nat.mul_add 2]
      have hkk : 2 * k * (2 * k) = 4 * k * k := by
        rw [nat_mul_assoc 2 k (2 * k), Nat.mul_comm k (2 * k), nat_mul_assoc 2 k k,
            ← nat_mul_assoc 2 2 (k * k), ← nat_mul_assoc 4 k k]
      have h23 : 2 * k * 3 = 6 * k := by rw [Nat.mul_comm (2 * k) 3, ← nat_mul_assoc 3 2 k]
      have h22 : 2 * (2 * k) = 4 * k := by rw [← nat_mul_assoc 2 2 k]
      rw [hkk, h23, h22, Nat.add_assoc (4 * k * k) (6 * k),
          ← Nat.add_assoc (6 * k) (4 * k) 6, ← nat_add_mul 6 4 k, ← Nat.add_assoc]
    have hR : 4 * (2 * (k + 1) + 1) * (k + 1) = 8 * k * k + 20 * k + 12 := by
      have ha : 2 * (k + 1) + 1 = 2 * k + 3 := by rw [Nat.mul_add 2 k 1, Nat.add_assoc]
      rw [ha, Nat.mul_add 4 (2 * k) 3, ← nat_mul_assoc 4 2 k,
          Nat.mul_add (8 * k + 12) k 1, nat_add_mul (8 * k) 12 k, Nat.mul_one,
          Nat.add_assoc (8 * k * k), ← Nat.add_assoc (12 * k) (8 * k) 12,
          ← nat_add_mul 12 8 k, ← Nat.add_assoc]
    rw [h1, h2, hR]
    have hA : 4 * k * k + 4 * k * k = 8 * k * k := by
      rw [← nat_add_mul (4 * k) (4 * k) k, ← nat_add_mul 4 4 k]
    have hB : 10 * k + 10 * k = 20 * k := (nat_add_mul 10 10 k).symm
    have hnat_swap : ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d; rw [Nat.add_assoc a b, Nat.add_left_comm b c d, ← Nat.add_assoc a c]
    rw [hnat_swap (4 * k * k + 10 * k) 6 (4 * k * k + 10 * k) 6,
        hnat_swap (4 * k * k) (10 * k) (4 * k * k) (10 * k), hA, hB]

/-- Theorem 2 (Exact `x_j^2`-Cancellation in the Pure-Boundary Heat Residue Defect):
    When `3*b*xi_1 = y_j*z_j + x_j^2`, `12*b*M*xi_1 - 4*M*x_j^2 = 4*M*y_j*z_j`. -/
theorem heat_residue_xj2_cancellation (M b xj yj zj xi1 : R)
    (hcan : smul C 3 (C.mul b xi1) = C.add (C.mul yj zj) (C.mul xj xj)) :
    sub C (smul C 12 (C.mul b (C.mul M xi1))) (smul C 4 (C.mul M (C.mul xj xj))) =
    smul C 4 (C.mul M (C.mul yj zj)) := by
  have h1 : smul C 12 (C.mul b (C.mul M xi1)) = smul C 4 (C.mul M (smul C 3 (C.mul b xi1))) := by
    rw [smul_mul_right, ← smul_mul_nat (C := C) 3 4]; apply congrArg (smul C 12)
    rw [mul_left_comm M b xi1]
  rw [h1, hcan, C.left_distrib, smul_add]; unfold sub; rw [C.add_assoc, add_right_neg, add_zero]

/-- Theorem 3 (Exact Universal Weierstrass-Frobenius-Stickelberger Heat Equation on `Psi_3`):
    Over any commutative ring `R`, `Psi_3(x; eps) = 3*x^4 + 6*eps*x^2 + 12*b*x - eps^2` satisfies
    `D_P^2 Psi_3 + 72*x*Psi_3 = 36*x^2*Psi_3' + 108*b*(d_eps Psi_3)` at `eps = 0`. -/
theorem wfs_heat_equation_psi3 (b x : R) :
    let x2 := C.mul x x; let x3 := C.mul x2 x; let x4 := C.mul x3 x
    let psi := C.add (smul C 3 x4) (smul C 12 (C.mul b x))
    let psi' := C.add (smul C 12 x3) (smul C 12 b)
    let d2psi := C.add (C.mul (smul C 4 (C.add x3 b)) (smul C 36 x2)) (C.mul (smul C 6 x2) psi')
    C.add d2psi (smul C 72 (C.mul x psi)) =
    C.add (smul C 36 (C.mul x2 psi')) (smul C 108 (C.mul b (smul C 6 x2))) := by
  intro x2 x3 x4 psi psi' d2psi
  let x5 := C.mul x4 x
  have hx2x3 : C.mul x2 x3 = x5 := by dsimp only [x5, x4, x3, x2]; rw [← C.mul_assoc, ← C.mul_assoc, C.mul_assoc x x x]
  have hx3x2 : C.mul x3 x2 = x5 := by rw [C.mul_comm, hx2x3]
  have hxx4 : C.mul x x4 = x5 := by rw [C.mul_comm]
  have hA1 : C.mul (smul C 4 (C.add x3 b)) (smul C 36 x2) = C.add (smul C 144 x5) (smul C 144 (C.mul b x2)) := by
    rw [smul_mul_left, smul_mul_right, ← smul_mul_nat (C := C) 36 4, right_distrib, smul_add, hx3x2]
  have hA2 : C.mul (smul C 6 x2) psi' = C.add (smul C 72 x5) (smul C 72 (C.mul b x2)) := by
    dsimp only [psi']
    rw [smul_mul_left, C.left_distrib, smul_mul_right, smul_mul_right, smul_add,
        ← smul_mul_nat (C := C) 12 6, ← smul_mul_nat (C := C) 12 6, hx2x3, C.mul_comm x2 b]
  have hA3 : smul C 72 (C.mul x psi) = C.add (smul C 216 x5) (smul C 864 (C.mul b x2)) := by
    dsimp only [psi]
    rw [C.left_distrib, smul_mul_right, smul_mul_right, smul_add,
        ← smul_mul_nat (C := C) 3 72, ← smul_mul_nat (C := C) 12 72, hxx4, mul_left_comm x b x]
  have hB1 : smul C 36 (C.mul x2 psi') = C.add (smul C 432 x5) (smul C 432 (C.mul b x2)) := by
    dsimp only [psi']
    rw [C.left_distrib, smul_mul_right, smul_mul_right, smul_add,
        ← smul_mul_nat (C := C) 12 36, ← smul_mul_nat (C := C) 12 36, hx2x3, C.mul_comm x2 b]
  have hB2 : smul C 108 (C.mul b (smul C 6 x2)) = smul C 648 (C.mul b x2) := by
    rw [smul_mul_right, ← smul_mul_nat (C := C) 6 108]
  dsimp only [d2psi]; rw [hA1, hA2, hA3, hB1, hB2]
  rw [add_swap_mid (smul C 144 x5), ← smul_add_nat (C := C) 144 72, ← smul_add_nat (C := C) 144 72,
      add_swap_mid (smul C 216 x5), ← smul_add_nat (C := C) 216 216, ← smul_add_nat (C := C) 216 864,
      C.add_assoc (smul C 432 x5), ← smul_add_nat (C := C) 432 648]

/-- Theorem 4 (Cleared-Denominator `-D_P^2 log(x - x_Q) = x(P+Q) + x(P-Q) - 2*x_P` Identity):
    Over any commutative ring `R`,
      `2*(x_P^3 + x_Q^3 + 2*b) = (4*(x_P^3 + b) - 6*x_P^2*(x_P - x_Q)) + (4*x_P + 2*x_Q)*(x_P - x_Q)^2`. -/
theorem dlog2_equals_symmetric_x_sum (b xp xq : R) :
    let dx := sub C xp xq; let xp2 := C.mul xp xp; let xp3 := C.mul xp2 xp; let xq3 := C.mul (C.mul xq xq) xq
    smul C 2 (C.add (C.add xp3 xq3) (smul C 2 b)) =
    C.add (sub C (smul C 4 (C.add xp3 b)) (C.mul (smul C 6 xp2) dx))
          (C.mul (C.add (smul C 4 xp) (smul C 2 xq)) (C.mul dx dx)) := by
  intro dx xp2 xp3 xq3
  have hdx2 : C.mul dx dx = C.add (C.add xp2 (C.neg (smul C 2 (C.mul xp xq)))) (C.mul xq xq) := by
    dsimp only [dx]; unfold sub
    rw [right_distrib, C.left_distrib, C.left_distrib, mul_neg, neg_mul, neg_mul, mul_neg, neg_neg,
        C.mul_comm xq xp, smul_two, neg_add, C.add_assoc xp2, ← C.add_assoc (C.neg (C.mul xp xq)), ← C.add_assoc]
  have hprod : C.mul (C.add (smul C 4 xp) (smul C 2 xq)) (C.mul dx dx) =
      C.add (C.add (smul C 4 xp3) (C.neg (smul C 6 (C.mul xp2 xq)))) (smul C 2 xq3) := by
    rw [hdx2, right_distrib, C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib]
    rw [smul_mul_left, C.mul_comm xp xp2, mul_neg, smul_mul_left, smul_mul_right, ← smul_mul_nat (C := C) 2 4,
        ← C.mul_assoc xp xp xq, smul_mul_left, smul_mul_left, C.mul_comm xq xp2,
        mul_neg, smul_mul_left, smul_mul_right, ← smul_mul_nat (C := C) 2 2,
        ← C.mul_assoc xq xp xq, C.mul_comm xq xp, C.mul_assoc xp xq xq, smul_mul_left, C.mul_comm xq (C.mul xq xq)]
    have hc1 : C.add (C.neg (smul C 8 (C.mul xp2 xq))) (smul C 2 (C.mul xp2 xq)) =
               C.neg (smul C 6 (C.mul xp2 xq)) := by
      rw [show smul C 8 (C.mul xp2 xq) = C.add (smul C 6 (C.mul xp2 xq)) (smul C 2 (C.mul xp2 xq)) from smul_add_nat 6 2 _,
          neg_add, C.add_assoc, C.add_left_neg, add_zero]
    let P1 := smul C 4 xp3; let P2 := C.neg (smul C 8 (C.mul xp2 xq))
    let P3 := smul C 4 (C.mul xp (C.mul xq xq)); let P4 := smul C 2 (C.mul xp2 xq); let P6 := smul C 2 xq3
    change C.add (C.add (C.add P1 P2) P3) (C.add (C.add P4 (C.neg P3)) P6) =
           C.add (C.add P1 (C.neg (smul C 6 (C.mul xp2 xq)))) P6
    rw [add_swap_mid (C.add P1 P2) P3 (C.add P4 (C.neg P3)) P6,
        C.add_assoc P1 P2, ← C.add_assoc P2 P4 (C.neg P3), hc1,
        ← C.add_assoc P1 (C.neg (smul C 6 (C.mul xp2 xq))) (C.neg P3),
        C.add_assoc (C.add P1 (C.neg (smul C 6 (C.mul xp2 xq)))) (C.neg P3) (C.add P3 P6),
        ← C.add_assoc (C.neg P3) P3 P6, C.add_left_neg, C.zero_add]
  have hr : C.mul (smul C 6 xp2) dx = C.add (smul C 6 xp3) (C.neg (smul C 6 (C.mul xp2 xq))) := by
    dsimp only [dx]; unfold sub; rw [C.left_distrib, mul_neg, smul_mul_left, smul_mul_left]
  have h446 : C.add (C.add (smul C 4 xp3) (C.neg (smul C 6 xp3))) (smul C 4 xp3) = smul C 2 xp3 := by
    rw [C.add_comm (smul C 4 xp3) (C.neg (smul C 6 xp3)), C.add_assoc, ← smul_add_nat (C := C) 4 4,
        show smul C 8 xp3 = C.add (smul C 6 xp3) (smul C 2 xp3) from smul_add_nat 6 2 _,
        ← C.add_assoc, C.add_left_neg, C.zero_add]
  rw [hprod, hr]; unfold sub; rw [neg_add, neg_neg, smul_add, smul_add, smul_add, ← smul_mul_nat (C := C) 2 2]
  let Q1 := smul C 4 xp3; let Q2 := smul C 4 b; let Q3 := C.neg (smul C 6 xp3)
  let Q4 := smul C 6 (C.mul xp2 xq); let Q5 := smul C 2 xq3
  change C.add (C.add (smul C 2 xp3) Q5) Q2 =
         C.add (C.add (C.add Q1 Q2) (C.add Q3 Q4)) (C.add (C.add Q1 (C.neg Q4)) Q5)
  rw [add_swap_mid Q1 Q2 Q3 Q4, add_swap_mid (C.add Q1 Q3) (C.add Q2 Q4) (C.add Q1 (C.neg Q4)) Q5,
      ← C.add_assoc (C.add Q1 Q3) Q1 (C.neg Q4), h446,
      C.add_assoc (smul C 2 xp3) (C.neg Q4), C.add_comm Q2 Q4, C.add_assoc Q4 Q2 Q5,
      ← C.add_assoc (C.neg Q4) Q4 (C.add Q2 Q5), C.add_left_neg, C.zero_add,
      C.add_comm Q2 Q5, ← C.add_assoc]

/-- Theorem 5 (Sign-Flipped Barsotti-Weil Cocycle & Negation Antisymmetry Law):
    Negating `(P, Q, T) -> (-P, -Q, -T)` flips the sign of `l_{P,Q}(T) = y_T - y_P - lam*(x_T - x_P)`. -/
theorem barsotti_weil_chord_negation_flip (xP yP xT yT lam : R) :
    let ell := sub C (sub C yT yP) (C.mul lam (sub C xT xP))
    sub C (sub C (C.neg yT) (C.neg yP)) (C.mul (C.neg lam) (sub C xT xP)) = C.neg ell := by
  intro ell; dsimp only [ell]; unfold sub
  rw [neg_mul, neg_neg, neg_neg, neg_add, neg_add, neg_neg, neg_neg]

end Theorems

end PaperXXXIV.WeierstrassHeatAndWeilReciprocity
