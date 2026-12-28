/-
Paper XXXIV — Leaf 6: Blind Odd-Moment Pole-Laurent Rank-2 Hankel Prony Generator Recovery,
Exact Leading Odd-Weierstrass Gamma Diagonal (2m+2), Collinear-Triangle Bilinear Identity,
and Stride-2 x(G) Algebraic Elimination.
Zero explicit imports, literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXXIV.PoleLaurentHankelAndAdjacentTower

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
private theorem mul_left_comm (a b c : R) : C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]
private theorem right_distrib (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
private theorem mul_zero (a : R) : C.mul a C.zero = C.zero := by
  have h2 := congrArg (C.add (C.neg (C.mul a C.zero))) (show C.add (C.mul a C.zero) (C.mul a C.zero) = C.mul a C.zero by rw [← C.left_distrib, C.zero_add])
  rw [← C.add_assoc, C.add_left_neg, C.zero_add] at h2; exact h2
private theorem zero_mul (a : R) : C.mul C.zero a = C.zero := by rw [C.mul_comm, mul_zero]
private theorem mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have h2 := congrArg (C.add (C.neg (C.mul a b))) (show C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero by rw [← C.left_distrib, add_right_neg, mul_zero])
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero] at h2; exact h2
private theorem neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by rw [C.mul_comm, mul_neg, C.mul_comm]
private theorem neg_add (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h2 := congrArg (C.add (C.neg (C.add a b))) (show C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero by rw [add_swap_mid, add_right_neg, add_right_neg, C.zero_add])
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero] at h2; exact h2.symm
private theorem neg_neg (a : R) : C.neg (C.neg a) = a := by
  have h : C.add (C.neg a) (C.neg (C.neg a)) = C.add (C.neg a) a := by rw [add_right_neg, C.add_left_neg]
  have h2 := congrArg (C.add a) h
  rw [← C.add_assoc, ← C.add_assoc, add_right_neg, C.zero_add, C.zero_add] at h2; exact h2
private theorem neg_mul_neg (a b : R) : C.mul (C.neg a) (C.neg b) = C.mul a b := by rw [neg_mul, mul_neg, neg_neg]
private theorem smul_two (a : R) : smul C 2 a = C.add a a := by
  change C.add (C.add C.zero a) a = C.add a a; rw [C.zero_add]
private theorem smul_three (a : R) : smul C 3 a = C.add (C.add a a) a := by
  change C.add (smul C 2 a) a = C.add (C.add a a) a; rw [smul_two]
end Helpers

section Theorems
variable {R : Type} (C : CR R)

/-- Theorem 1 (Exact Rank-2 Hankel Determinant, Prony Recurrence, & 3x3 Hankel Vanishing):
    For any 2-term exponential moment sequence `m_s = w1*r1^s + w2*r2^s` over `CR R`:
    (a) `m0*m2 - m1^2 = w1*w2*(r2 - r1)^2`;
    (b) `m_{s+2} = (r1 + r2)*m_{s+1} - (r1*r2)*m_s` for `s = 0, 1, 2`;
    (c) the 3x3 Hankel determinant `det H_3(m0, m1, m2, m3, m4) = 0` identically. -/
theorem hankel_2term_det_and_prony_recovery (w1 w2 r1 r2 : R) :
    let m0 := C.add w1 w2; let m1 := C.add (C.mul w1 r1) (C.mul w2 r2)
    let m2 := C.add (C.mul w1 (C.mul r1 r1)) (C.mul w2 (C.mul r2 r2))
    let m3 := C.add (C.mul w1 (C.mul (C.mul r1 r1) r1)) (C.mul w2 (C.mul (C.mul r2 r2) r2))
    let m4 := C.add (C.mul w1 (C.mul (C.mul (C.mul r1 r1) r1) r1)) (C.mul w2 (C.mul (C.mul (C.mul r2 r2) r2) r2))
    let e1 := C.add r1 r2; let e2 := C.mul r1 r2
    sub C (C.mul m0 m2) (C.mul m1 m1) = C.mul (C.mul w1 w2) (C.mul (sub C r2 r1) (sub C r2 r1)) ∧
    m2 = sub C (C.mul e1 m1) (C.mul e2 m0) ∧ m3 = sub C (C.mul e1 m2) (C.mul e2 m1) ∧
    m4 = sub C (C.mul e1 m3) (C.mul e2 m2) ∧
    C.add (sub C (C.mul m0 (sub C (C.mul m2 m4) (C.mul m3 m3)))
                 (C.mul m1 (sub C (C.mul m1 m4) (C.mul m2 m3))))
          (C.mul m2 (sub C (C.mul m1 m3) (C.mul m2 m2))) = C.zero := by
  intro m0 m1 m2 m3 m4 e1 e2
  have hrec : ∀ a b : R,
      C.add (C.mul a (C.mul r1 r1)) (C.mul b (C.mul r2 r2)) =
      sub C (C.mul e1 (C.add (C.mul a r1) (C.mul b r2))) (C.mul e2 (C.add a b)) := by
    intro a b; dsimp only [e1, e2]; unfold sub
    rw [C.left_distrib, right_distrib r1 r2, right_distrib r1 r2, C.left_distrib (C.mul r1 r2), neg_add,
        mul_left_comm r1 a r1, mul_left_comm r2 a r1, C.mul_comm r2 r1, C.mul_comm (C.mul r1 r2) a,
        mul_left_comm r1 b r2, C.mul_comm (C.mul r1 r2) b, mul_left_comm r2 b r2]
    let A := C.mul a (C.mul r1 r1); let B := C.mul b (C.mul r2 r2)
    let X := C.mul a (C.mul r1 r2); let Y := C.mul b (C.mul r1 r2)
    change C.add A B = C.add (C.add (C.add A X) (C.add Y B)) (C.add (C.neg X) (C.neg Y))
    rw [C.add_comm Y B, add_swap_mid A X B Y, C.add_assoc (C.add A B),
        add_swap_mid X Y (C.neg X) (C.neg Y), add_right_neg, add_right_neg, C.zero_add, add_zero]
  have hm2 : m2 = sub C (C.mul e1 m1) (C.mul e2 m0) := hrec w1 w2
  have hm3 : m3 = sub C (C.mul e1 m2) (C.mul e2 m1) := by
    have h := hrec (C.mul w1 r1) (C.mul w2 r2); dsimp only [m3, m2, m1] at *
    rw [C.mul_assoc w1 r1 (C.mul r1 r1), C.mul_comm r1 (C.mul r1 r1), C.mul_assoc w2 r2 (C.mul r2 r2),
        C.mul_comm r2 (C.mul r2 r2), C.mul_assoc w1 r1 r1, C.mul_assoc w2 r2 r2] at h; exact h
  have hm4 : m4 = sub C (C.mul e1 m3) (C.mul e2 m2) := by
    have h := hrec (C.mul w1 (C.mul r1 r1)) (C.mul w2 (C.mul r2 r2)); dsimp only [m4, m3, m2] at *
    rw [C.mul_assoc w1 (C.mul r1 r1) (C.mul r1 r1), ← C.mul_assoc (C.mul r1 r1) r1 r1,
        C.mul_assoc w2 (C.mul r2 r2) (C.mul r2 r2), ← C.mul_assoc (C.mul r2 r2) r2 r2,
        C.mul_assoc w1 (C.mul r1 r1) r1, C.mul_assoc w2 (C.mul r2 r2) r2] at h; exact h
  have hdet2 : sub C (C.mul m0 m2) (C.mul m1 m1) = C.mul (C.mul w1 w2) (C.mul (sub C r2 r1) (sub C r2 r1)) := by
    dsimp only [m0, m1, m2]; unfold sub
    rw [right_distrib w1 w2, C.left_distrib w1, C.left_distrib w2,
        right_distrib (C.mul w1 r1), C.left_distrib (C.mul w1 r1), C.left_distrib (C.mul w2 r2),
        neg_add, neg_add, neg_add, right_distrib r2 (C.neg r1), C.left_distrib r2, C.left_distrib (C.neg r1),
        mul_neg, neg_mul, neg_mul_neg, C.mul_comm r1 r2,
        C.left_distrib (C.mul w1 w2), C.left_distrib (C.mul w1 w2), C.left_distrib (C.mul w1 w2), mul_neg]
    have t1 : C.mul w1 (C.mul w1 (C.mul r1 r1)) = C.mul (C.mul w1 r1) (C.mul w1 r1) := by rw [← C.mul_assoc w1 w1, C.mul_assoc w1 r1 (C.mul w1 r1), mul_left_comm r1 w1 r1, ← C.mul_assoc w1 w1]
    have t2 : C.mul w2 (C.mul w2 (C.mul r2 r2)) = C.mul (C.mul w2 r2) (C.mul w2 r2) := by rw [← C.mul_assoc w2 w2, C.mul_assoc w2 r2 (C.mul w2 r2), mul_left_comm r2 w2 r2, ← C.mul_assoc w2 w2]
    have t5 : C.mul (C.mul w1 r1) (C.mul w2 r2) = C.mul (C.mul w1 w2) (C.mul r2 r1) := by rw [C.mul_assoc w1 r1, mul_left_comm r1 w2 r2, ← C.mul_assoc w1 w2, C.mul_comm r1 r2]
    have t6 : C.mul (C.mul w2 r2) (C.mul w1 r1) = C.mul (C.mul w1 w2) (C.mul r2 r1) := by rw [C.mul_comm, t5]
    rw [t1, t2, ← C.mul_assoc w1 w2 (C.mul r2 r2), ← C.mul_assoc w2 w1 (C.mul r1 r1), C.mul_comm w2 w1, t5, t6]
    let P1 := C.mul (C.mul w1 r1) (C.mul w1 r1); let P2 := C.mul (C.mul w2 r2) (C.mul w2 r2)
    let Q1 := C.mul (C.mul w1 w2) (C.mul r2 r2); let Q2 := C.mul (C.mul w1 w2) (C.mul r1 r1)
    let X := C.neg (C.mul (C.mul w1 w2) (C.mul r2 r1))
    change C.add (C.add (C.add P1 Q1) (C.add Q2 P2)) (C.add (C.add (C.neg P1) X) (C.add X (C.neg P2))) =
           C.add (C.add Q1 X) (C.add X Q2)
    rw [add_swap_mid (C.add P1 Q1) (C.add Q2 P2) (C.add (C.neg P1) X) (C.add X (C.neg P2)),
        add_swap_mid P1 Q1 (C.neg P1) X, add_right_neg, C.zero_add,
        add_swap_mid Q2 P2 X (C.neg P2), add_right_neg, add_zero, C.add_comm Q2 X]
  have hdet3_gen : ∀ a0 a1 a2 a3 a4 : R,
      a2 = sub C (C.mul e1 a1) (C.mul e2 a0) → a3 = sub C (C.mul e1 a2) (C.mul e2 a1) →
      a4 = sub C (C.mul e1 a3) (C.mul e2 a2) →
      C.add (sub C (C.mul a0 (sub C (C.mul a2 a4) (C.mul a3 a3)))
                   (C.mul a1 (sub C (C.mul a1 a4) (C.mul a2 a3))))
            (C.mul a2 (sub C (C.mul a1 a3) (C.mul a2 a2))) = C.zero := by
    intro a0 a1 a2 a3 a4 ha2 ha3 ha4; let D := sub C (C.mul a1 a3) (C.mul a2 a2)
    have hM1 : sub C (C.mul a2 a4) (C.mul a3 a3) = C.mul e2 D := by
      dsimp only [D]; rw [ha4, show C.mul a3 a3 = C.mul a3 (sub C (C.mul e1 a2) (C.mul e2 a1)) from congrArg (C.mul a3) ha3]
      unfold sub; rw [C.left_distrib a2, C.left_distrib a3, C.left_distrib e2, mul_neg, mul_neg, mul_neg, neg_add, neg_neg,
        mul_left_comm a2 e1 a3, mul_left_comm a3 e1 a2, C.mul_comm a3 a2,
        mul_left_comm a2 e2 a2, mul_left_comm a3 e2 a1, C.mul_comm a3 a1,
        add_swap_mid (C.mul e1 (C.mul a2 a3)) (C.neg (C.mul e2 (C.mul a2 a2)))
                     (C.neg (C.mul e1 (C.mul a2 a3))) (C.mul e2 (C.mul a1 a3)), add_right_neg, C.zero_add, C.add_comm]
    have hM2 : sub C (C.mul a1 a4) (C.mul a2 a3) = C.mul e1 D := by
      dsimp only [D]; rw [ha4, show C.mul a2 a3 = C.mul a2 (sub C (C.mul e1 a2) (C.mul e2 a1)) from congrArg (C.mul a2) ha3]
      unfold sub; rw [C.left_distrib a1, C.left_distrib a2, C.left_distrib e1, mul_neg, mul_neg, mul_neg, neg_add, neg_neg,
        mul_left_comm a1 e1 a3, mul_left_comm a2 e1 a2, mul_left_comm a1 e2 a2, mul_left_comm a2 e2 a1, C.mul_comm a2 a1,
        add_swap_mid (C.mul e1 (C.mul a1 a3)) (C.neg (C.mul e2 (C.mul a1 a2)))
                     (C.neg (C.mul e1 (C.mul a2 a2))) (C.mul e2 (C.mul a1 a2)), C.add_left_neg, add_zero]
    rw [hM1, hM2]; change C.add (sub C (C.mul a0 (C.mul e2 D)) (C.mul a1 (C.mul e1 D))) (C.mul a2 D) = C.zero
    unfold sub; rw [← C.mul_assoc a0 e2 D, ← C.mul_assoc a1 e1 D, C.mul_comm a0 e2, C.mul_comm a1 e1,
      ← neg_mul, ← right_distrib, ← right_distrib, ha2]; unfold sub
    rw [C.add_comm (C.mul e2 a0) (C.neg (C.mul e1 a1)),
        add_swap_mid (C.neg (C.mul e1 a1)) (C.mul e2 a0) (C.mul e1 a1) (C.neg (C.mul e2 a0)),
        C.add_left_neg, add_right_neg, C.zero_add, zero_mul]
  exact ⟨hdet2, hm2, hm3, hm4, hdet3_gen m0 m1 m2 m3 m4 hm2 hm3 hm4⟩

/-- Constructive factorial and odd-Weierstrass leading pole-Laurent derivative coefficient. -/
def fact : Nat → Nat | 0 => 1 | n + 1 => (n + 1) * fact n
def gammaLead : Nat → Nat | 0 => 2 | m + 1 => (2 * m + 4) * (2 * m + 3) * gammaLead m

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with | zero => rfl | succ k ih => rw [Nat.mul_succ, Nat.mul_succ b k, Nat.mul_add, ih]

/-- Theorem 2 (Exact Lower-Triangular Odd-Moment Extraction Diagonal `Gamma_{m,m} = 2*m + 2`). -/
theorem odd_weierstrass_gamma_diagonal (m : Nat) :
    gammaLead m = (2 * m + 2) * fact (2 * m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold gammaLead; rw [ih]
    have h1 : 2 * (k + 1) + 2 = 2 * k + 4 := by rw [Nat.mul_add 2 k 1, Nat.add_assoc]
    have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by rw [Nat.mul_add 2 k 1, Nat.add_assoc]
    rw [h1, h2]; exact nat_mul_assoc (2 * k + 4) (2 * k + 3) ((2 * k + 2) * fact (2 * k + 1))

/-- Theorem 3 (Exact Cleared Adjacent-2-Pole Chord Identity & Collinear-Triangle Zeta Cancellation):
    (a) On `y^2 = x^3 + b`, `(x_A - x_1)^2*(x_B - x_1) = 3*x_1^2*(x_A - x_1) - 2*y_1*(y_A - y_1)`;
    (b) `lam(A, D1) + lam(B', D3) - lam(A, -D2) = lam(D1, D2)` identically via zeta coboundaries. -/
theorem collinear_triangle_bilinear_and_zeta_cancel
    (b xA yA x1 y1 xB lam : R)
    (hcA : C.mul yA yA = C.add (C.mul (C.mul xA xA) xA) b)
    (hc1 : C.mul y1 y1 = C.add (C.mul (C.mul x1 x1) x1) b)
    (hlam : C.mul lam (sub C xA x1) = sub C yA y1)
    (hxB : xB = sub C (sub C (C.mul lam lam) xA) x1)
    (zA zB' zD1 zD2 zD3 zAD2 : R) :
    let dx := sub C xA x1; let dy := sub C yA y1
    let lAD1 := sub C (sub C zB' zA) zD1; let lB'D3 := sub C (sub C zAD2 zB') zD3
    let lAnD2 := sub C (sub C zAD2 zA) (C.neg zD2); let lD1D2 := sub C (sub C (C.neg zD3) zD1) zD2
    C.mul (C.mul dx dx) (sub C xB x1) =
      sub C (C.mul (smul C 3 (C.mul x1 x1)) dx) (C.mul (smul C 2 y1) dy) ∧
    sub C (C.add lAD1 lB'D3) lAnD2 = lD1D2 := by
  intro dx dy lAD1 lB'D3 lAnD2 lD1D2
  refine ⟨?_, ?_⟩
  · have hdy2 : C.mul dy dy = sub C (sub C (C.mul yA yA) (C.mul y1 y1)) (C.mul (smul C 2 y1) dy) := by
      dsimp only [dy]; unfold sub
      rw [right_distrib, C.left_distrib, C.left_distrib, mul_neg, neg_mul, neg_mul_neg,
          smul_two, right_distrib y1 y1, C.left_distrib y1, mul_neg, neg_add, neg_add, neg_neg, C.mul_comm y1 yA]
      let A := C.mul yA yA; let B := C.neg (C.mul yA y1); let Y := C.mul y1 y1
      change C.add (C.add A B) (C.add B Y) = C.add (C.add A (C.neg Y)) (C.add (C.add B Y) (C.add B Y))
      rw [add_swap_mid A (C.neg Y) (C.add B Y) (C.add B Y), C.add_comm (C.neg Y) (C.add B Y),
          C.add_assoc B Y (C.neg Y), add_right_neg, add_zero,
          C.add_assoc A B (C.add B Y), C.add_comm B (C.add B Y), ← C.add_assoc A]
    have hdiffy : sub C (C.mul yA yA) (C.mul y1 y1) =
        C.mul dx (C.add (C.add (C.mul xA xA) (C.mul xA x1)) (C.mul x1 x1)) := by
      rw [hcA, hc1]; dsimp only [dx]; unfold sub
      rw [neg_add, C.add_assoc (C.mul (C.mul xA xA) xA) b, add_left_comm b (C.neg (C.mul (C.mul x1 x1) x1)),
          add_right_neg, add_zero, right_distrib xA, C.left_distrib xA, C.left_distrib xA,
          neg_mul, C.left_distrib x1, C.left_distrib x1, neg_add, neg_add,
          C.mul_comm xA (C.mul xA xA), ← C.mul_assoc xA xA x1, C.mul_comm xA (C.mul x1 x1),
          C.mul_comm x1 (C.mul xA xA), C.mul_comm x1 (C.mul xA x1), C.mul_assoc xA x1 x1,
          C.mul_comm xA (C.mul x1 x1), C.mul_comm x1 (C.mul x1 x1)]
      let U := C.mul (C.mul xA xA) xA; let V := C.mul (C.mul xA xA) x1
      let W := C.mul (C.mul x1 x1) xA; let Z := C.mul (C.mul x1 x1) x1
      change C.add U (C.neg Z) = C.add (C.add (C.add U V) W) (C.add (C.add (C.neg V) (C.neg W)) (C.neg Z))
      rw [add_swap_mid (C.add U V) W (C.add (C.neg V) (C.neg W)) (C.neg Z),
          add_swap_mid U V (C.neg V) (C.neg W), C.add_assoc U (C.neg V), ← C.add_assoc (C.neg V) V (C.neg W),
          C.add_left_neg, C.zero_add, C.add_assoc U (C.neg W), ← C.add_assoc (C.neg W) W (C.neg Z),
          C.add_left_neg, C.zero_add]
    have hlam2 : C.mul (C.mul dx dx) (C.mul lam lam) = C.mul dy dy := by
      rw [← (show C.mul (C.mul lam dx) (C.mul lam dx) = C.mul (C.mul dx dx) (C.mul lam lam) by
        rw [C.mul_assoc lam dx, mul_left_comm dx lam dx, ← C.mul_assoc lam lam, C.mul_comm (C.mul lam lam)]), hlam]
    have hxB2 : sub C xB x1 = sub C (C.mul lam lam) (C.add xA (smul C 2 x1)) := by rw [hxB]; unfold sub; rw [smul_two, neg_add, neg_add, C.add_assoc, C.add_assoc]
    rw [hxB2]; unfold sub at *; rw [C.left_distrib (C.mul dx dx), mul_neg, hlam2, hdy2, hdiffy]
    have hsub3 : C.add (C.mul dx (C.add (C.add (C.mul xA xA) (C.mul xA x1)) (C.mul x1 x1)))
                       (C.neg (C.mul (C.mul dx dx) (C.add xA (smul C 2 x1)))) =
                 C.mul (smul C 3 (C.mul x1 x1)) dx := by
      rw [C.mul_assoc dx dx, ← mul_neg dx, ← C.left_distrib dx, C.mul_comm (smul C 3 (C.mul x1 x1)) dx]
      apply congrArg (C.mul dx); dsimp only [dx]; unfold sub
      rw [smul_two, smul_three, right_distrib xA (C.neg x1), C.left_distrib xA, C.left_distrib xA,
          neg_mul, C.left_distrib x1, C.left_distrib x1, neg_add, neg_add, neg_add, neg_add, neg_add,
          neg_neg, neg_neg, C.mul_comm x1 xA]
      let A2 := C.mul xA xA; let AX := C.mul xA x1; let X2 := C.mul x1 x1
      change C.add (C.add (C.add A2 AX) X2)
                   (C.add (C.add (C.neg A2) (C.add (C.neg AX) (C.neg AX))) (C.add AX (C.add X2 X2))) =
             C.add (C.add X2 X2) X2
      rw [add_swap_mid (C.add A2 AX) X2 (C.add (C.neg A2) (C.add (C.neg AX) (C.neg AX))) (C.add AX (C.add X2 X2)),
          add_swap_mid A2 AX (C.neg A2) (C.add (C.neg AX) (C.neg AX)), add_right_neg, C.zero_add,
          ← C.add_assoc AX (C.neg AX), add_right_neg, C.zero_add,
          add_left_comm X2 AX, ← C.add_assoc (C.neg AX) AX, C.add_left_neg,
          C.zero_add, C.add_comm X2 (C.add X2 X2)]
    rw [C.add_assoc, C.add_comm (C.neg (C.mul (smul C 2 y1) dy)), ← C.add_assoc, hsub3]
  · dsimp only [lAD1, lB'D3, lAnD2, lD1D2]; unfold sub
    rw [neg_add, neg_add, neg_neg, neg_neg,
        add_swap_mid (C.add zB' (C.neg zA)) (C.neg zD1) (C.add zAD2 (C.neg zB')) (C.neg zD3),
        add_swap_mid zB' (C.neg zA) zAD2 (C.neg zB'), C.add_comm zB' zAD2,
        add_swap_mid zAD2 zB' (C.neg zA) (C.neg zB'), add_right_neg, add_zero,
        add_swap_mid (C.add zAD2 (C.neg zA)) (C.add (C.neg zD1) (C.neg zD3))
                     (C.add (C.neg zAD2) zA) (C.neg zD2),
        add_swap_mid zAD2 (C.neg zA) (C.neg zAD2) zA, add_right_neg, C.add_left_neg,
        C.zero_add, C.zero_add, C.add_comm (C.neg zD1) (C.neg zD3)]

/-- Theorem 4 (Exact Stride-2 `x(G)` Algebraic Elimination Identity):
    `(2*Sx2 - Sx^2) * (Sx + xG) = Sy^2` whenever `(x1 - x2)^2 * (x1 + x2 + xG) = (y1 + y2)^2`. -/
theorem stride2_xG_elimination_identity (x1 x2 y1 y2 xG : R)
    (hchord : C.mul (C.mul (sub C x1 x2) (sub C x1 x2)) (C.add (C.add x1 x2) xG) =
              C.mul (C.add y1 y2) (C.add y1 y2)) :
    let Sx := C.add x1 x2; let Sx2 := C.add (C.mul x1 x1) (C.mul x2 x2); let Sy := C.add y1 y2
    C.mul (sub C (smul C 2 Sx2) (C.mul Sx Sx)) (C.add Sx xG) = C.mul Sy Sy := by
  intro Sx Sx2 Sy
  have hsq : sub C (smul C 2 Sx2) (C.mul Sx Sx) = C.mul (sub C x1 x2) (sub C x1 x2) := by
    dsimp only [Sx, Sx2]; unfold sub
    rw [smul_two, right_distrib x1 x2, C.left_distrib x1, C.left_distrib x2,
        right_distrib x1 (C.neg x2), C.left_distrib x1, C.left_distrib (C.neg x2),
        mul_neg, neg_mul, neg_mul_neg, C.mul_comm x2 x1, neg_add, neg_add, neg_add]
    let A := C.mul x1 x1; let B := C.mul x2 x2; let M := C.neg (C.mul x1 x2)
    change C.add (C.add (C.add A B) (C.add A B)) (C.add (C.add (C.neg A) M) (C.add M (C.neg B))) =
           C.add (C.add A M) (C.add M B)
    rw [add_swap_mid (C.add A B) (C.add A B) (C.add (C.neg A) M) (C.add M (C.neg B)),
        add_swap_mid A B (C.neg A) M, add_right_neg, C.zero_add,
        add_swap_mid A B M (C.neg B), add_right_neg, add_zero, C.add_comm B M,
        add_swap_mid M B A M, C.add_comm M A, C.add_comm B M]
  rw [hsq]; exact hchord

end Theorems

end PaperXXXIV.PoleLaurentHankelAndAdjacentTower
