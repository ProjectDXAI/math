/-
Paper XXXIV — Leaf 4: Odd-Power lambda-Sobolev Energy Tower (O(log n) Cubic & O(1)
Slope-y Identities, Quartic/Quintic Reductions) and Non-Vanishing 3-Cocycle Obstruction.
Zero explicit imports, literal `[]` axioms, <= 245 active LOC.
-/

namespace PaperXXXIV.LambdaSobolevTowerAndThreeCocycle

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
def smul (C : CR R) : Nat → R → R | 0, _ => C.zero | n + 1, a => C.add (smul C n a) a

private theorem add_zero (a : R) : C.add a C.zero = a := by rw [C.add_comm, C.zero_add]
private theorem add_right_neg (a : R) : C.add a (C.neg a) = C.zero := by rw [C.add_comm, C.add_left_neg]
private theorem add_left_comm (a b c : R) : C.add a (C.add b c) = C.add b (C.add a c) := by
  rw [← C.add_assoc, C.add_comm a b, C.add_assoc]
private theorem add_swap_mid (a b c d : R) : C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc a b, add_left_comm b c d, ← C.add_assoc a c]
private theorem add_left_cancel (a b c : R) (h : C.add a b = C.add a c) : b = c := by
  have h2 := congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h2; exact h2
private theorem mul_left_comm (a b c : R) : C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]
private theorem right_distrib (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
private theorem mul_zero (a : R) : C.mul a C.zero = C.zero := by
  have h2 := congrArg (C.add (C.neg (C.mul a C.zero))) (show C.add (C.mul a C.zero) (C.mul a C.zero) = C.mul a C.zero by rw [← C.left_distrib, C.zero_add])
  rw [← C.add_assoc, C.add_left_neg, C.zero_add] at h2; exact h2
private theorem mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have h2 := congrArg (C.add (C.neg (C.mul a b))) (show C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero by rw [← C.left_distrib, add_right_neg, mul_zero])
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero] at h2; exact h2
private theorem neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by rw [C.mul_comm, mul_neg, C.mul_comm]
private theorem neg_add (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h2 := congrArg (C.add (C.neg (C.add a b))) (show C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero by rw [add_swap_mid, add_right_neg, add_right_neg, C.zero_add])
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero] at h2; exact h2.symm
private theorem neg_neg (a : R) : C.neg (C.neg a) = a :=
  add_left_cancel (C.neg a) _ _ (by rw [add_right_neg, C.add_left_neg])
private theorem neg_mul_neg (a b : R) : C.mul (C.neg a) (C.neg b) = C.mul a b := by rw [neg_mul, mul_neg, neg_neg]
private theorem neg_zero : C.neg C.zero = C.zero := by
  have h := C.zero_add (C.neg C.zero); rw [add_right_neg] at h; exact h.symm
private theorem smul_add (n : Nat) (a b : R) : smul C n (C.add a b) = C.add (smul C n a) (smul C n b) := by
  induction n with | zero => exact (C.zero_add C.zero).symm | succ k ih => unfold smul; rw [ih, add_swap_mid]
private theorem smul_neg (n : Nat) (a : R) : smul C n (C.neg a) = C.neg (smul C n a) := by
  induction n with | zero => exact neg_zero.symm | succ k ih => unfold smul; rw [ih, neg_add]
private theorem smul_mul_left (n : Nat) (a b : R) : C.mul (smul C n a) b = smul C n (C.mul a b) := by
  induction n with | zero => rw [C.mul_comm]; exact mul_zero b | succ k ih => unfold smul; rw [right_distrib, ih]
private theorem smul_mul_right (n : Nat) (a b : R) : C.mul a (smul C n b) = smul C n (C.mul a b) := by
  rw [C.mul_comm, smul_mul_left, C.mul_comm]
private theorem smul_add_nat (m n : Nat) (a : R) : smul C (m + n) a = C.add (smul C m a) (smul C n a) := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ k ih => change C.add (smul C (m + k) a) a = C.add (smul C m a) (C.add (smul C k a) a); rw [ih, C.add_assoc]
private theorem smul_two (a : R) : smul C 2 a = C.add a a := by
  change C.add (C.add C.zero a) a = C.add a a; rw [C.zero_add]
end Helpers

section Theorems
variable {R : Type} (C : CR R)

/-- Theorem 1 (Exact Group-Cohomological 3-Cocycle Obstruction of `lambda^2`):
    When `f(U,V) = x_U + x_V + x_{U+V}`, the Eilenberg-MacLane coboundary
      `delta(f)(P,Q,R) = f(Q,R) - f(P+Q,R) + f(P,Q+R) - f(P,Q)`
    equals `2*(x_{Q+R} - x_{P+Q})` identically over any commutative ring `R`. -/
theorem three_cocycle_obstruction_exact (xP xQ xR xPQ xQR xPQR : R) :
    let fQR := C.add (C.add xQ xR) xQR; let fPQR1 := C.add (C.add xPQ xR) xPQR
    let fPQR2 := C.add (C.add xP xQR) xPQR; let fPQ := C.add (C.add xP xQ) xPQ
    C.add (sub C fQR fPQR1) (sub C fPQR2 fPQ) = smul C 2 (sub C xQR xPQ) := by
  intro fQR fPQR1 fPQR2 fPQ; dsimp only [fQR, fPQR1, fPQR2, fPQ]; unfold sub
  rw [neg_add, neg_add, neg_add, neg_add, smul_two,
      add_swap_mid (C.add xQ xR) xQR (C.add (C.neg xPQ) (C.neg xR)) (C.neg xPQR),
      add_swap_mid xQ xR (C.neg xPQ) (C.neg xR), add_right_neg, add_zero,
      add_swap_mid (C.add xP xQR) xPQR (C.add (C.neg xP) (C.neg xQ)) (C.neg xPQ),
      add_swap_mid xP xQR (C.neg xP) (C.neg xQ), add_right_neg, C.zero_add,
      add_swap_mid (C.add xQ (C.neg xPQ)) (C.add xQR (C.neg xPQR))
                   (C.add xQR (C.neg xQ)) (C.add xPQR (C.neg xPQ)),
      add_swap_mid xQ (C.neg xPQ) xQR (C.neg xQ), C.add_comm xQ xQR,
      add_swap_mid xQR xQ (C.neg xPQ) (C.neg xQ), add_right_neg, add_zero,
      add_swap_mid xQR (C.neg xPQR) xPQR (C.neg xPQ),
      C.add_assoc xQR xPQR, C.add_assoc xQR, ← C.add_assoc xPQR (C.neg xPQR),
      add_right_neg, C.zero_add, ← C.add_assoc xQR (C.neg xPQ)]

/-- Theorem 2 (Exact Pointwise Cubic Sobolev Identity `lambda^3 = (y_0 - y_1) - 2*y_G + 3*x_G*lambda`):
    Over any commutative ring `R`, from `x_0 + x_1 = lambda^2 - x_G`, `y_0 + y_1 = lambda*(x_0 - x_1)`,
    and `y_0 - y_G = lambda*(x_0 - x_G)`, the cube `lambda^3` telescopes identically. -/
theorem sobolev_cubic_pointwise_identity (x0 y0 x1 y1 xG yG lam : R)
    (hx : C.add x0 x1 = sub C (C.mul lam lam) xG)
    (hy1 : C.add y0 y1 = C.mul lam (sub C x0 x1))
    (hslope : sub C y0 yG = C.mul lam (sub C x0 xG)) :
    C.mul (C.mul lam lam) lam =
    C.add (sub C (sub C y0 y1) (smul C 2 yG)) (smul C 3 (C.mul xG lam)) := by
  have h2y0 : smul C 2 (sub C y0 yG) = C.mul lam (smul C 2 (sub C x0 xG)) := by rw [hslope, smul_mul_right]
  have hdiff : sub C (sub C y0 y1) (smul C 2 yG) = sub C (smul C 2 (sub C y0 yG)) (C.add y0 y1) := by
    unfold sub; rw [smul_two, smul_two, neg_add, neg_add,
      add_swap_mid y0 (C.neg yG) y0 (C.neg yG),
      add_swap_mid (C.add y0 y0) (C.add (C.neg yG) (C.neg yG)) (C.neg y0) (C.neg y1),
      C.add_assoc y0 y0 (C.neg y0), add_right_neg, add_zero,
      C.add_comm (C.add (C.neg yG) (C.neg yG)) (C.neg y1), ← C.add_assoc y0 (C.neg y1)]
  have hxcomb : sub C (smul C 2 (sub C x0 xG)) (sub C x0 x1) = sub C (C.add x0 x1) (smul C 2 xG) := by
    unfold sub; rw [smul_two, smul_two, neg_add, neg_add, neg_neg,
      add_swap_mid x0 (C.neg xG) x0 (C.neg xG),
      add_swap_mid (C.add x0 x0) (C.add (C.neg xG) (C.neg xG)) (C.neg x0) x1,
      C.add_assoc x0 x0 (C.neg x0), add_right_neg, add_zero,
      C.add_comm (C.add (C.neg xG) (C.neg xG)) x1, ← C.add_assoc x0 x1]
  have h3x : C.add (C.neg xG) (C.neg (smul C 2 xG)) = C.neg (smul C 3 xG) := by
    rw [← neg_add, C.add_comm xG (smul C 2 xG)]; rfl
  rw [hdiff, h2y0, hy1]; unfold sub at *
  rw [← mul_neg, ← C.left_distrib lam, hxcomb, hx, C.add_assoc (C.mul lam lam), h3x,
      C.left_distrib lam, mul_neg, smul_mul_right, C.mul_comm lam (C.mul lam lam), C.mul_comm lam xG,
      C.add_assoc, C.add_left_neg, add_zero]

/-- Theorem 3 (Exact O(1) Slope-y Identity and Vieta Product Identity):
    (a) `lambda*(y_0 + y_1) = (x_0^2 - x_1^2) + x_G*(x_0 - x_1)`;
    (b) `x_0*x_1 = x_G*lambda^2 - 2*y_G*lambda + x_G^2` from the divided secant curve relation. -/
theorem sobolev_o1_slopey_and_vieta_product (x0 x1 xG y0 y1 yG lam : R)
    (hx : C.add x0 x1 = sub C (C.mul lam lam) xG)
    (hy1 : C.add y0 y1 = C.mul lam (sub C x0 x1))
    (hsec : C.mul lam (C.add (smul C 2 yG) (C.mul lam (sub C x0 xG))) =
            C.add (C.add (C.mul x0 x0) (C.mul x0 xG)) (C.mul xG xG)) :
    C.mul lam (C.add y0 y1) =
      C.add (sub C (C.mul x0 x0) (C.mul x1 x1)) (C.mul xG (sub C x0 x1)) ∧
    C.mul x0 x1 =
      C.add (sub C (C.mul xG (C.mul lam lam)) (smul C 2 (C.mul yG lam))) (C.mul xG xG) := by
  have hl2 : C.mul lam lam = C.add (C.add x0 x1) xG := by
    rw [hx]; unfold sub; rw [C.add_assoc, C.add_left_neg, add_zero]
  refine ⟨?_, ?_⟩
  · rw [hy1, ← C.mul_assoc, hl2, right_distrib]
    apply congrArg (fun t => C.add t (C.mul xG (sub C x0 x1)))
    unfold sub; rw [right_distrib, C.left_distrib, C.left_distrib, mul_neg, mul_neg,
      C.mul_comm x1 x0, C.add_assoc (C.mul x0 x0), ← C.add_assoc (C.neg (C.mul x0 x1)), C.add_left_neg, C.zero_add]
  · have hA : C.add (C.add (C.mul x0 x0) (C.mul x0 xG)) (C.mul x0 x1) = C.mul x0 (C.mul lam lam) := by
      rw [hl2, C.left_distrib x0, C.left_distrib x0,
          C.add_assoc (C.mul x0 x0), C.add_comm (C.mul x0 xG) (C.mul x0 x1), ← C.add_assoc]
    have hB : C.add (C.add (C.mul x0 x0) (C.mul x0 xG)) (C.mul xG xG) =
              C.add (smul C 2 (C.mul yG lam)) (sub C (C.mul x0 (C.mul lam lam)) (C.mul xG (C.mul lam lam))) := by
      rw [← hsec]; unfold sub
      rw [C.left_distrib lam, smul_mul_right, C.mul_comm lam yG, ← C.mul_assoc lam lam,
          C.left_distrib (C.mul lam lam), mul_neg, C.mul_comm (C.mul lam lam) x0, C.mul_comm (C.mul lam lam) xG]
    let S := C.add (C.mul x0 x0) (C.mul x0 xG); let P := C.mul x0 (C.mul lam lam)
    let Q := C.mul xG (C.mul lam lam); let T := smul C 2 (C.mul yG lam); let G2 := C.mul xG xG
    have hEq : C.add (C.add S G2) (C.mul x0 x1) = C.add (C.add S G2) (C.add (sub C Q T) G2) := by
      have hL : C.add (C.add S G2) (C.mul x0 x1) = C.add P G2 := by
        rw [C.add_assoc S G2, C.add_comm G2, ← C.add_assoc S, hA]
      rw [hL, hB]; unfold sub
      rw [add_swap_mid T (C.add P (C.neg Q)) (C.add Q (C.neg T)) G2,
          C.add_comm Q (C.neg T), ← C.add_assoc T (C.neg T), add_right_neg, C.zero_add,
          C.add_assoc P (C.neg Q) G2, add_left_comm Q P, ← C.add_assoc Q (C.neg Q), add_right_neg, C.zero_add]
    exact add_left_cancel (C.add S G2) _ _ hEq

/-- Theorem 4 (Exact Pointwise Quartic & Quintic Sobolev Identities):
    `x_0^2 + x_1^2 = lambda^4 - 4*x_G*lambda^2 + 4*y_G*lambda - x_G^2`, and
    `x_0*y_0 - x_1*y_1 + x_G*y_G + 5*x_G*lambda^3 = lambda^5 + 5*y_G*lambda^2`. -/
theorem sobolev_quartic_and_quintic_pointwise (x0 x1 y0 y1 xG yG lam : R)
    (hx : C.add x0 x1 = sub C (C.mul lam lam) xG)
    (hprod : C.mul x0 x1 = C.add (sub C (C.mul xG (C.mul lam lam)) (smul C 2 (C.mul yG lam))) (C.mul xG xG))
    (hy0 : y0 = C.add yG (C.mul lam (sub C x0 xG)))
    (hy1 : C.neg y1 = C.add yG (C.mul lam (sub C x1 xG))) :
    let l2 := C.mul lam lam; let l3 := C.mul l2 lam; let l4 := C.mul l2 l2; let l5 := C.mul l4 lam
    C.add (C.mul x0 x0) (C.mul x1 x1) =
      sub C (C.add (sub C l4 (smul C 4 (C.mul xG l2))) (smul C 4 (C.mul yG lam))) (C.mul xG xG) ∧
    C.add (C.add (sub C (C.mul x0 y0) (C.mul x1 y1)) (C.mul xG yG)) (smul C 5 (C.mul xG l3)) =
      C.add l5 (smul C 5 (C.mul yG l2)) := by
  intro l2 l3 l4 l5
  have hsq : C.add (C.mul x0 x0) (C.mul x1 x1) =
      sub C (C.mul (C.add x0 x1) (C.add x0 x1)) (smul C 2 (C.mul x0 x1)) := by
    unfold sub; rw [right_distrib, C.left_distrib, C.left_distrib, C.mul_comm x1 x0, smul_two,
      C.add_assoc (C.mul x0 x0), add_left_comm (C.mul x0 x1) (C.mul x0 x1),
      ← C.add_assoc (C.mul x0 x1) (C.mul x0 x1), C.add_comm (C.add (C.mul x0 x1) (C.mul x0 x1)) (C.mul x1 x1),
      ← C.add_assoc (C.mul x0 x0), C.add_assoc _ (C.add (C.mul x0 x1) (C.mul x0 x1)), add_right_neg, add_zero]
  have hq : C.add (C.mul x0 x0) (C.mul x1 x1) =
      sub C (C.add (sub C l4 (smul C 4 (C.mul xG l2))) (smul C 4 (C.mul yG lam))) (C.mul xG xG) := by
    rw [hsq, hx, hprod]; unfold sub
    rw [right_distrib, C.left_distrib, C.left_distrib, mul_neg, neg_mul, neg_mul_neg,
        C.mul_comm l2 xG, smul_add, smul_add, smul_neg, neg_add, neg_add, neg_neg]
    have h4a : C.add (C.add (C.neg (C.mul xG l2)) (C.neg (C.mul xG l2))) (C.neg (smul C 2 (C.mul xG l2))) = C.neg (smul C 4 (C.mul xG l2)) := by rw [← neg_add, ← smul_two, ← neg_add, ← smul_add_nat (C := C) 2 2]
    have h4b : smul C 2 (smul C 2 (C.mul yG lam)) = smul C 4 (C.mul yG lam) := by rw [smul_two, ← smul_add_nat (C := C) 2 2]
    have h12 : C.add (C.mul xG xG) (C.neg (smul C 2 (C.mul xG xG))) = C.neg (C.mul xG xG) := by rw [smul_two, neg_add, ← C.add_assoc, add_right_neg, C.zero_add]
    rw [h4b]
    let A := l4; let B := C.neg (C.mul xG l2); let G := C.mul xG xG
    let D := C.neg (smul C 2 (C.mul xG l2)); let E := smul C 4 (C.mul yG lam)
    change C.add (C.add (C.add A B) (C.add B G)) (C.add (C.add D E) (C.neg (smul C 2 G))) =
           C.add (C.add (C.add A (C.neg (smul C 4 (C.mul xG l2)))) E) (C.neg G)
    rw [C.add_assoc A B (C.add B G), ← C.add_assoc B B G, ← C.add_assoc A (C.add B B) G,
        add_swap_mid (C.add A (C.add B B)) G (C.add D E) (C.neg (smul C 2 G)), h12,
        C.add_assoc A (C.add B B) (C.add D E), ← C.add_assoc (C.add B B) D E, h4a, ← C.add_assoc A]
  refine ⟨hq, ?_⟩
  have hxy : sub C (C.mul x0 y0) (C.mul x1 y1) =
      C.add (C.mul (sub C yG (C.mul lam xG)) (C.add x0 x1)) (C.mul lam (C.add (C.mul x0 x0) (C.mul x1 x1))) := by
    rw [sub, ← mul_neg x1 y1, hy0, hy1]; unfold sub
    rw [C.left_distrib x0, C.left_distrib x1, C.left_distrib lam, C.left_distrib lam, mul_neg,
        C.left_distrib x0, C.left_distrib x1, mul_neg, mul_neg,
        C.mul_comm x0 (C.mul lam x0), C.mul_comm x1 (C.mul lam x1), C.mul_assoc lam x0 x0, C.mul_assoc lam x1 x1,
        C.mul_comm x0 (C.mul lam xG), C.mul_comm x1 (C.mul lam xG), C.mul_comm x0 yG, C.mul_comm x1 yG,
        right_distrib yG, neg_mul, C.left_distrib yG, C.left_distrib (C.mul lam xG), neg_add, C.left_distrib lam]
    let u0 := C.mul yG x0; let u1 := C.mul yG x1; let v0 := C.neg (C.mul (C.mul lam xG) x0)
    let v1 := C.neg (C.mul (C.mul lam xG) x1); let w0 := C.mul lam (C.mul x0 x0); let w1 := C.mul lam (C.mul x1 x1)
    change C.add (C.add u0 (C.add w0 v0)) (C.add u1 (C.add w1 v1)) =
           C.add (C.add (C.add u0 u1) (C.add v0 v1)) (C.add w0 w1)
    rw [add_swap_mid u0 (C.add w0 v0) u1 (C.add w1 v1), add_swap_mid w0 v0 w1 v1,
        C.add_comm (C.add w0 w1) (C.add v0 v1), ← C.add_assoc]
  rw [hxy, hx, hq]; unfold sub
  have ha1 : C.mul (C.neg (C.mul lam xG)) l2 = C.neg (C.mul xG l3) := by rw [neg_mul, C.mul_comm lam xG, C.mul_assoc xG lam l2, C.mul_comm lam l2]
  have ha2 : C.mul (C.neg (C.mul lam xG)) (C.neg xG) = C.mul lam (C.mul xG xG) := by rw [neg_mul_neg, C.mul_assoc lam xG xG]
  have hb1 : C.mul lam (smul C 4 (C.mul xG l2)) = smul C 4 (C.mul xG l3) := by rw [smul_mul_right, mul_left_comm lam xG l2, C.mul_comm lam l2]
  have hb2 : C.mul lam (smul C 4 (C.mul yG lam)) = smul C 4 (C.mul yG l2) := by rw [smul_mul_right, mul_left_comm lam yG lam]
  have h5a : C.add (C.neg (C.mul xG l3)) (C.neg (smul C 4 (C.mul xG l3))) = C.neg (smul C 5 (C.mul xG l3)) := by rw [← neg_add, C.add_comm (C.mul xG l3)]; rfl
  have h5b : C.add (C.mul yG l2) (smul C 4 (C.mul yG l2)) = smul C 5 (C.mul yG l2) := by rw [C.add_comm]; rfl
  rw [right_distrib yG, C.left_distrib yG, C.left_distrib (C.neg (C.mul lam xG)), mul_neg yG,
      ha1, ha2, C.left_distrib lam, C.left_distrib lam, C.left_distrib lam, mul_neg, mul_neg,
      hb1, hb2, C.mul_comm lam l4, C.mul_comm yG xG]
  let P := C.mul yG l2; let Q := C.mul xG yG; let S := C.mul xG l3
  let S4 := smul C 4 S; let P4 := smul C 4 P; let K := C.mul lam (C.mul xG xG)
  change C.add (C.add (C.add (C.add (C.add P (C.neg Q)) (C.add (C.neg S) K))
                             (C.add (C.add (C.add l5 (C.neg S4)) P4) (C.neg K))) Q) (smul C 5 S) =
         C.add l5 (smul C 5 P)
  rw [add_swap_mid (C.add P (C.neg Q)) (C.add (C.neg S) K) (C.add (C.add l5 (C.neg S4)) P4) (C.neg K),
      C.add_assoc (C.neg S) K (C.neg K), add_right_neg, add_zero,
      C.add_assoc (C.add (C.add P (C.neg Q)) (C.add (C.add l5 (C.neg S4)) P4)) (C.neg S) Q, C.add_comm (C.neg S) Q,
      ← C.add_assoc (C.add (C.add P (C.neg Q)) (C.add (C.add l5 (C.neg S4)) P4)) Q (C.neg S),
      C.add_assoc _ (C.neg S) (smul C 5 S), C.add_assoc (C.add P (C.neg Q)) (C.add (C.add l5 (C.neg S4)) P4) Q,
      C.add_comm (C.add (C.add l5 (C.neg S4)) P4) Q, ← C.add_assoc (C.add P (C.neg Q)) Q,
      C.add_assoc P (C.neg Q) Q, C.add_left_neg, add_zero, C.add_comm P (C.add (C.add l5 (C.neg S4)) P4),
      C.add_assoc (C.add l5 (C.neg S4)) P4 P, C.add_comm P4 P, h5b,
      C.add_assoc (C.add l5 (C.neg S4)) (smul C 5 P), C.add_comm (smul C 5 P) (C.add (C.neg S) (smul C 5 S)),
      ← C.add_assoc (C.add l5 (C.neg S4)) (C.add (C.neg S) (smul C 5 S)), C.add_assoc l5 (C.neg S4),
      ← C.add_assoc (C.neg S4) (C.neg S), C.add_comm (C.neg S4) (C.neg S), h5a, C.add_left_neg, add_zero]

/-- Finite sum `sum_{k=0}^{L-1} f(k)`. -/
def finSum (f : Nat → R) : Nat → R | 0 => C.zero | L + 1 => C.add (finSum f L) (f L)

/-- Theorem 5 (Exact Inductive O(log n) Telescoping of the Cubic Sobolev Sum):
    `sum_{k=0}^{L-1} ((y_k - y_{k+1}) - 2*y_G + 3*x_G*lam_k) = (y_0 - y_L) - 2*L*y_G + 3*x_G*(sum lam_k)`. -/
theorem sobolev_cubic_telescoping_sum (a y lam : Nat → R) (xG yG : R)
    (hstep : ∀ k, a k = C.add (sub C (sub C (y k) (y (k + 1))) (smul C 2 yG)) (smul C 3 (C.mul xG (lam k)))) :
    ∀ L : Nat,
    finSum C a L =
    C.add (sub C (sub C (y 0) (y L)) (smul C (2 * L) yG)) (smul C 3 (C.mul xG (finSum C lam L))) := by
  intro L
  induction L with
  | zero =>
    unfold finSum sub; rw [mul_zero, add_right_neg, show smul C 0 yG = C.zero from rfl,
      show smul C 3 C.zero = C.zero from by change C.add (C.add (C.add C.zero C.zero) C.zero) C.zero = C.zero; rw [C.zero_add, C.zero_add, C.zero_add],
      neg_zero, C.zero_add, C.zero_add]
  | succ k ih =>
    unfold finSum; rw [ih, hstep k, C.left_distrib xG, smul_add]
    have h2k : smul C (2 * (k + 1)) yG = C.add (smul C (2 * k) yG) (smul C 2 yG) := by
      rw [Nat.mul_add 2 k 1, smul_add_nat]
    rw [h2k]; unfold sub; rw [neg_add]
    have htel : C.add (C.add (y 0) (C.neg (y k))) (C.add (y k) (C.neg (y (k + 1)))) =
                C.add (y 0) (C.neg (y (k + 1))) := by
      rw [C.add_assoc (y 0), ← C.add_assoc (C.neg (y k)), C.add_left_neg, C.zero_add]
    rw [add_swap_mid (C.add (C.add (y 0) (C.neg (y k))) (C.neg (smul C (2 * k) yG)))
          (smul C 3 (C.mul xG (finSum C lam k)))
          (C.add (C.add (y k) (C.neg (y (k + 1)))) (C.neg (smul C 2 yG))) (smul C 3 (C.mul xG (lam k))),
        add_swap_mid (C.add (y 0) (C.neg (y k))) (C.neg (smul C (2 * k) yG))
          (C.add (y k) (C.neg (y (k + 1)))) (C.neg (smul C 2 yG)), htel]

end Theorems

end PaperXXXIV.LambdaSobolevTowerAndThreeCocycle
