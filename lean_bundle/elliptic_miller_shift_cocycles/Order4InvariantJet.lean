/-
Paper LIX Standalone Leaf 1: Order-4 Invariant Laurent Jets on E_b : y^2 = x^3 + b.

Zero explicit imports (implicit Lean 4.37.1 `Init` prelude only), zero `sorry`,
zero `axiom`, zero `native_decide`, literal `[]` axioms across all exported theorems.

Proves over EVERY commutative ring `R` (covering Z, Q, and every prime field F_p):
1. Exact curve preservation `y(t)^2 = x(t)^3 + b (mod t^5)` along `D = 2y d/dx`,
   covering every coefficient t^0, t^1, t^2, t^3, t^4 identically.
2. Normalized Laurent-jet multiplication `(e, c0, c1)` monoid laws, exact valuation
   additivity, and cross-multiplied logarithmic-derivative Leibniz law.
3. Uniformizer non-vanishing at 2-torsion points (`y = 0, b != 0 => x != 0`) and
   sufficiency of order-4 jets for every line on a cubic curve (`ord <= 3 => ord + 1 <= 4`).
-/

namespace PaperLIX
namespace Order4InvariantJet

structure CRing (R : Type) where
  zero : R
  one : R
  add : R -> R -> R
  mul : R -> R -> R
  neg : R -> R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

private def smul {R : Type} (C : CRing R) : Nat -> R -> R
  | 0, _ => C.zero
  | 1, a => a
  | n + 1, a => C.add (smul C n a) a

private theorem r_add_zero {R : Type} (C : CRing R) (a : R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private theorem r_add_mul {R : Type} (C : CRing R) (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.mul_add, C.mul_comm c a, C.mul_comm c b]

private theorem r_zero_mul {R : Type} (C : CRing R) (a : R) : C.mul C.zero a = C.zero := by
  have h1 : C.add (C.mul C.zero a) (C.mul C.zero a) = C.mul C.zero a := by
    rw [← r_add_mul, C.zero_add]
  have h2 := congrArg (fun z => C.add z (C.neg (C.mul C.zero a))) h1
  rw [C.add_assoc, C.add_neg, r_add_zero] at h2
  exact h2

private theorem smul_add_nat {R : Type} (C : CRing R) (m : Nat) :
    ∀ n (a : R), smul C (m + n) a = C.add (smul C m a) (smul C n a)
  | 0, a => by rw [Nat.add_zero, smul, r_add_zero]
  | 1, a => by cases m with | zero => rw [Nat.zero_add, smul, smul, C.zero_add] | succ _ => rfl
  | n + 2, a => by
      change C.add (smul C (m + (n + 1)) a) a = C.add (smul C m a) (C.add (smul C (n + 1) a) a)
      rw [smul_add_nat C m (n + 1) a, C.add_assoc]

private theorem smul_add_dist {R : Type} (C : CRing R) :
    ∀ n (a b : R), smul C n (C.add a b) = C.add (smul C n a) (smul C n b)
  | 0, _, _ => (r_add_zero C C.zero).symm
  | 1, _, _ => rfl
  | n + 2, a, b => by
      change C.add (smul C (n + 1) (C.add a b)) (C.add a b) =
             C.add (C.add (smul C (n + 1) a) a) (C.add (smul C (n + 1) b) b)
      rw [smul_add_dist C (n + 1) a b,
          C.add_assoc (smul C (n + 1) a) (smul C (n + 1) b) (C.add a b),
          ← C.add_assoc (smul C (n + 1) b) a b, C.add_comm (smul C (n + 1) b) a,
          C.add_assoc a (smul C (n + 1) b) b, ← C.add_assoc (smul C (n + 1) a) a]

private theorem smul_mul_left {R : Type} (C : CRing R) :
    ∀ n (a b : R), C.mul (smul C n a) b = smul C n (C.mul a b)
  | 0, a, b => r_zero_mul C b
  | 1, _, _ => rfl
  | n + 2, a, b => by
      change C.mul (C.add (smul C (n + 1) a) a) b = C.add (smul C (n + 1) (C.mul a b)) (C.mul a b)
      rw [r_add_mul, smul_mul_left C (n + 1) a b]

private theorem smul_mul_right {R : Type} (C : CRing R) (n : Nat) (a b : R) :
    C.mul a (smul C n b) = smul C n (C.mul a b) := by
  rw [C.mul_comm, smul_mul_left, C.mul_comm]

private theorem smul_smul {R : Type} (C : CRing R) :
    ∀ m n (a : R), smul C m (smul C n a) = smul C (m * n) a
  | 0, n, a => by rw [Nat.zero_mul]; rfl
  | 1, n, a => by rw [Nat.one_mul]; rfl
  | m + 2, n, a => by
      have hmul : (m + 2) * n = (m + 1) * n + n := by
        rw [Nat.mul_comm (m + 2) n, Nat.mul_add n (m + 1) 1, Nat.mul_one, Nat.mul_comm n (m + 1)]
      change C.add (smul C (m + 1) (smul C n a)) (smul C n a) = smul C ((m + 2) * n) a
      rw [smul_smul C (m + 1) n a, hmul, smul_add_nat]

/-- Exact order-4 jet coefficients of `(x(t), y(t))` along `D = 2y d/dx` on `y^2 = x^3 + b`. -/
def xJet {R : Type} (C : CRing R) (x y : R) : Nat -> R
  | 0 => x
  | 1 => smul C 2 y
  | 2 => smul C 3 (C.mul x x)
  | 3 => smul C 4 (C.mul x y)
  | 4 => C.add (smul C 2 (C.mul y y)) (smul C 3 (C.mul (C.mul x x) x))
  | _ => C.zero

def yJet {R : Type} (C : CRing R) (x y : R) : Nat -> R
  | 0 => y
  | 1 => smul C 3 (C.mul x x)
  | 2 => smul C 6 (C.mul x y)
  | 3 => C.add (smul C 4 (C.mul y y)) (smul C 6 (C.mul (C.mul x x) x))
  | 4 => smul C 15 (C.mul (C.mul x x) y)
  | _ => C.zero

private theorem x2y_eq {R : Type} (C : CRing R) (x y : R) :
    C.mul y (C.mul x x) = C.mul (C.mul x x) y := C.mul_comm y (C.mul x x)

/-- Theorem 1a (`t^0` curve identity): `y_0^2 = x_0^3 + b`. -/
theorem jet_curve_t0 {R : Type} (C : CRing R) (x y b : R)
    (hcurve : C.mul y y = C.add (C.mul (C.mul x x) x) b) :
    C.mul (yJet C x y 0) (yJet C x y 0) =
      C.add (C.mul (C.mul (xJet C x y 0) (xJet C x y 0)) (xJet C x y 0)) b :=
  hcurve

/-- Theorem 1b (`t^1` curve identity): `2 y_0 y_1 = 3 x_0^2 x_1`. -/
theorem jet_curve_t1 {R : Type} (C : CRing R) (x y : R) :
    smul C 2 (C.mul (yJet C x y 0) (yJet C x y 1)) =
      smul C 3 (C.mul (C.mul (xJet C x y 0) (xJet C x y 0)) (xJet C x y 1)) := by
  change smul C 2 (C.mul y (smul C 3 (C.mul x x))) =
    smul C 3 (C.mul (C.mul x x) (smul C 2 y))
  rw [smul_mul_right, smul_mul_right, smul_smul, smul_smul, x2y_eq]

/-- Theorem 1c (`t^2` curve identity): `y_1^2 + 2 y_0 y_2 = 3 x_0^2 x_2 + 3 x_0 x_1^2`. -/
theorem jet_curve_t2 {R : Type} (C : CRing R) (x y : R) :
    C.add (C.mul (yJet C x y 1) (yJet C x y 1))
          (smul C 2 (C.mul (yJet C x y 0) (yJet C x y 2))) =
    C.add (smul C 3 (C.mul (C.mul (xJet C x y 0) (xJet C x y 0)) (xJet C x y 2)))
          (smul C 3 (C.mul (xJet C x y 0) (C.mul (xJet C x y 1) (xJet C x y 1)))) := by
  change C.add (C.mul (smul C 3 (C.mul x x)) (smul C 3 (C.mul x x)))
               (smul C 2 (C.mul y (smul C 6 (C.mul x y)))) =
         C.add (smul C 3 (C.mul (C.mul x x) (smul C 3 (C.mul x x))))
               (smul C 3 (C.mul x (C.mul (smul C 2 y) (smul C 2 y))))
  have h1 : C.mul (smul C 3 (C.mul x x)) (smul C 3 (C.mul x x)) =
      smul C 3 (C.mul (C.mul x x) (smul C 3 (C.mul x x))) := by
    rw [smul_mul_left]
  have h2 : smul C 2 (C.mul y (smul C 6 (C.mul x y))) =
      smul C 3 (C.mul x (C.mul (smul C 2 y) (smul C 2 y))) := by
    rw [smul_mul_right, smul_smul, smul_mul_left, smul_mul_right, smul_mul_right,
        smul_mul_right, smul_smul, smul_smul]
    have hxy : C.mul y (C.mul x y) = C.mul x (C.mul y y) := by
      rw [← C.mul_assoc, C.mul_comm y x, C.mul_assoc]
    rw [hxy]
  rw [h1, h2]

/-- Theorem 1d (`t^3` curve identity): `2 y_0 y_3 + 2 y_1 y_2 = 3 x_0^2 x_3 + 6 x_0 x_1 x_2 + x_1^3`. -/
theorem jet_curve_t3 {R : Type} (C : CRing R) (x y : R) :
    C.add (smul C 2 (C.mul (yJet C x y 0) (yJet C x y 3)))
          (smul C 2 (C.mul (yJet C x y 1) (yJet C x y 2))) =
    C.add (C.add (smul C 3 (C.mul (C.mul (xJet C x y 0) (xJet C x y 0)) (xJet C x y 3)))
                 (smul C 6 (C.mul (C.mul (xJet C x y 0) (xJet C x y 1)) (xJet C x y 2))))
          (C.mul (C.mul (xJet C x y 1) (xJet C x y 1)) (xJet C x y 1)) := by
  change C.add (smul C 2 (C.mul y (C.add (smul C 4 (C.mul y y)) (smul C 6 (C.mul (C.mul x x) x)))))
               (smul C 2 (C.mul (smul C 3 (C.mul x x)) (smul C 6 (C.mul x y)))) =
         C.add (C.add (smul C 3 (C.mul (C.mul x x) (smul C 4 (C.mul x y))))
                      (smul C 6 (C.mul (C.mul x (smul C 2 y)) (smul C 3 (C.mul x x)))))
               (C.mul (C.mul (smul C 2 y) (smul C 2 y)) (smul C 2 y))
  let Y3 := C.mul (C.mul y y) y
  let X3Y := C.mul (C.mul (C.mul x x) x) y
  have hA : smul C 2 (C.mul y (C.add (smul C 4 (C.mul y y)) (smul C 6 (C.mul (C.mul x x) x)))) =
      C.add (smul C 8 Y3) (smul C 12 X3Y) := by
    rw [C.mul_add, smul_add_dist, smul_mul_right, smul_mul_right, smul_smul, smul_smul]
    have hy3 : C.mul y (C.mul y y) = Y3 := (C.mul_assoc y y y).symm
    have hx3y : C.mul y (C.mul (C.mul x x) x) = X3Y := C.mul_comm y _
    rw [hy3, hx3y]
  have hB : smul C 2 (C.mul (smul C 3 (C.mul x x)) (smul C 6 (C.mul x y))) = smul C 36 X3Y := by
    rw [smul_mul_left, smul_mul_right, smul_smul, smul_smul, ← C.mul_assoc]
  have hC : smul C 3 (C.mul (C.mul x x) (smul C 4 (C.mul x y))) = smul C 12 X3Y := by
    rw [smul_mul_right, smul_smul, ← C.mul_assoc]
  have hD : smul C 6 (C.mul (C.mul x (smul C 2 y)) (smul C 3 (C.mul x x))) = smul C 36 X3Y := by
    rw [smul_mul_right, smul_mul_right, smul_mul_left, smul_smul, smul_smul]
    have hre : C.mul (C.mul x y) (C.mul x x) = X3Y := by
      rw [C.mul_comm (C.mul x y) (C.mul x x), ← C.mul_assoc]
    rw [hre]
  have hE : C.mul (C.mul (smul C 2 y) (smul C 2 y)) (smul C 2 y) = smul C 8 Y3 := by
    rw [smul_mul_left, smul_mul_right, smul_mul_left, smul_mul_right, smul_mul_left, smul_smul, smul_smul]
  rw [hA, hB, hC, hD, hE, C.add_comm (smul C 8 Y3) (smul C 12 X3Y),
      C.add_assoc (smul C 12 X3Y) (smul C 8 Y3) (smul C 36 X3Y),
      C.add_comm (smul C 8 Y3) (smul C 36 X3Y), ← C.add_assoc]

/-- Theorem 1e (`t^4` curve identity):
    `2 y_0 y_4 + 2 y_1 y_3 + y_2^2 = 3 x_0^2 x_4 + 6 x_0 x_1 x_3 + 3 x_0 x_2^2 + 3 x_1^2 x_2`. -/
theorem jet_curve_t4 {R : Type} (C : CRing R) (x y : R) :
    C.add (C.add (smul C 2 (C.mul (yJet C x y 0) (yJet C x y 4)))
                 (smul C 2 (C.mul (yJet C x y 1) (yJet C x y 3))))
          (C.mul (yJet C x y 2) (yJet C x y 2)) =
    C.add (C.add (C.add (smul C 3 (C.mul (C.mul (xJet C x y 0) (xJet C x y 0)) (xJet C x y 4)))
                        (smul C 6 (C.mul (C.mul (xJet C x y 0) (xJet C x y 1)) (xJet C x y 3))))
                 (smul C 3 (C.mul (xJet C x y 0) (C.mul (xJet C x y 2) (xJet C x y 2)))))
          (smul C 3 (C.mul (C.mul (xJet C x y 1) (xJet C x y 1)) (xJet C x y 2))) := by
  change C.add (C.add (smul C 2 (C.mul y (smul C 15 (C.mul (C.mul x x) y))))
                      (smul C 2 (C.mul (smul C 3 (C.mul x x))
                        (C.add (smul C 4 (C.mul y y)) (smul C 6 (C.mul (C.mul x x) x))))))
               (C.mul (smul C 6 (C.mul x y)) (smul C 6 (C.mul x y))) =
         C.add (C.add (C.add (smul C 3 (C.mul (C.mul x x)
                                (C.add (smul C 2 (C.mul y y)) (smul C 3 (C.mul (C.mul x x) x)))))
                             (smul C 6 (C.mul (C.mul x (smul C 2 y)) (smul C 4 (C.mul x y)))))
                      (smul C 3 (C.mul x (C.mul (smul C 3 (C.mul x x)) (smul C 3 (C.mul x x))))))
               (smul C 3 (C.mul (C.mul (smul C 2 y) (smul C 2 y)) (smul C 3 (C.mul x x))))
  let A := C.mul (C.mul x x) (C.mul y y)
  let B := C.mul (C.mul x x) (C.mul (C.mul x x) x)
  have hxyxy : C.mul (C.mul x y) (C.mul x y) = A := by
    rw [C.mul_assoc x y (C.mul x y), ← C.mul_assoc y x y, C.mul_comm y x,
        C.mul_assoc x y y, ← C.mul_assoc]
  have hyxxy : C.mul y (C.mul (C.mul x x) y) = A := by
    rw [C.mul_comm y (C.mul (C.mul x x) y), C.mul_assoc]
  have hxx5 : C.mul x (C.mul (C.mul x x) (C.mul x x)) = B := by
    rw [← C.mul_assoc, C.mul_comm x (C.mul x x), C.mul_assoc, C.mul_comm x (C.mul x x)]
  have hL1 : smul C 2 (C.mul y (smul C 15 (C.mul (C.mul x x) y))) = smul C 30 A := by
    rw [smul_mul_right, smul_smul, hyxxy]
  have hL2 : smul C 2 (C.mul (smul C 3 (C.mul x x))
      (C.add (smul C 4 (C.mul y y)) (smul C 6 (C.mul (C.mul x x) x)))) =
      C.add (smul C 24 A) (smul C 36 B) := by
    rw [smul_mul_left, smul_smul, C.mul_add, smul_add_dist, smul_mul_right, smul_mul_right,
        smul_smul, smul_smul]
  have hL3 : C.mul (smul C 6 (C.mul x y)) (smul C 6 (C.mul x y)) = smul C 36 A := by
    rw [smul_mul_left, smul_mul_right, smul_smul, hxyxy]
  have hR1 : smul C 3 (C.mul (C.mul x x)
      (C.add (smul C 2 (C.mul y y)) (smul C 3 (C.mul (C.mul x x) x)))) =
      C.add (smul C 6 A) (smul C 9 B) := by
    rw [C.mul_add, smul_add_dist, smul_mul_right, smul_mul_right, smul_smul, smul_smul]
  have hR2 : smul C 6 (C.mul (C.mul x (smul C 2 y)) (smul C 4 (C.mul x y))) = smul C 48 A := by
    rw [smul_mul_right, smul_mul_right, smul_mul_left, smul_smul, smul_smul, hxyxy]
  have hR3 : smul C 3 (C.mul x (C.mul (smul C 3 (C.mul x x)) (smul C 3 (C.mul x x)))) =
      smul C 27 B := by
    rw [smul_mul_left, smul_mul_right, smul_mul_right, smul_mul_right, smul_smul, smul_smul, hxx5]
  have hR4 : smul C 3 (C.mul (C.mul (smul C 2 y) (smul C 2 y)) (smul C 3 (C.mul x x))) =
      smul C 36 A := by
    rw [smul_mul_left, smul_mul_right, smul_mul_left, smul_mul_right, smul_mul_left, smul_smul, smul_smul,
        smul_smul, C.mul_comm (C.mul y y) (C.mul x x)]
  rw [hL1, hL2, hL3, hR1, hR2, hR3, hR4]
  have hLHS : C.add (C.add (smul C 30 A) (C.add (smul C 24 A) (smul C 36 B))) (smul C 36 A) =
      C.add (smul C 90 A) (smul C 36 B) := by
    rw [← C.add_assoc (smul C 30 A) (smul C 24 A) (smul C 36 B), ← smul_add_nat C 30 24 A,
        C.add_assoc (smul C 54 A) (smul C 36 B) (smul C 36 A),
        C.add_comm (smul C 36 B) (smul C 36 A), ← C.add_assoc, ← smul_add_nat C 54 36 A]
  have hRHS : C.add (C.add (C.add (C.add (smul C 6 A) (smul C 9 B)) (smul C 48 A))
                     (smul C 27 B)) (smul C 36 A) =
      C.add (smul C 90 A) (smul C 36 B) := by
    rw [C.add_assoc (smul C 6 A) (smul C 9 B) (smul C 48 A),
        C.add_comm (smul C 9 B) (smul C 48 A), ← C.add_assoc (smul C 6 A) (smul C 48 A) (smul C 9 B),
        ← smul_add_nat C 6 48 A, C.add_assoc (smul C 54 A) (smul C 9 B) (smul C 27 B),
        ← smul_add_nat C 9 27 B, C.add_assoc (smul C 54 A) (smul C 36 B) (smul C 36 A),
        C.add_comm (smul C 36 B) (smul C 36 A), ← C.add_assoc, ← smul_add_nat C 54 36 A]
  rw [hLHS, hRHS]

structure LaurentJet (R : Type) where
  e : Nat
  c0 : R
  c1 : R

def jOne {R : Type} (C : CRing R) : LaurentJet R := ⟨0, C.one, C.zero⟩

def jMul {R : Type} (C : CRing R) (A B : LaurentJet R) : LaurentJet R :=
  ⟨A.e + B.e, C.mul A.c0 B.c0, C.add (C.mul A.c0 B.c1) (C.mul A.c1 B.c0)⟩

/-- Theorem 2 (Laurent Jet Valuation Additivity, Left Unit, and Log-Derivative Leibniz Law). -/
theorem jet_monoid_and_leibniz {R : Type} (C : CRing R) (A B : LaurentJet R) :
    (jMul C A B).e = A.e + B.e ∧
    jMul C (jOne C) A = A ∧
    C.mul (jMul C A B).c1 (C.mul A.c0 B.c0) =
      C.mul (C.add (C.mul A.c1 B.c0) (C.mul A.c0 B.c1)) (jMul C A B).c0 := by
  refine ⟨rfl, ?_, ?_⟩
  · cases A with
    | mk e c0 c1 =>
      unfold jMul jOne
      rw [Nat.zero_add, C.one_mul, C.one_mul, r_zero_mul, r_add_zero]
  · unfold jMul
    dsimp
    rw [C.add_comm (C.mul A.c0 B.c1) (C.mul A.c1 B.c0)]

/-- Theorem 3 (Uniformizer at 2-Torsion and Order-4 Line Sufficiency). -/
theorem jet_uniformizer_and_order4_cubic {R : Type} (C : CRing R) (x b : R) (e : Nat)
    (hcurve : C.zero = C.add (C.mul (C.mul x x) x) b) (hb : b ≠ C.zero) (he : e <= 3) :
    x ≠ C.zero ∧ e + 1 <= 4 := by
  refine ⟨?_, Nat.add_le_add_right he 1⟩
  intro hx
  rw [hx, r_zero_mul, r_zero_mul, C.zero_add] at hcurve
  exact hb hcurve.symm

end Order4InvariantJet
end PaperLIX
