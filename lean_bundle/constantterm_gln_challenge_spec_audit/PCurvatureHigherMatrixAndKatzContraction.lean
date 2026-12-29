/-
  Paper XLII (Leaf 4): PCurvatureHigherMatrixAndKatzContraction.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes the algebraic core of Pillar VI (`Results.p_curvature_theorem`,
  `Challenge.lean` lines 35,722..36,051 and 37,725):
    1. Constant-coefficient specialization of `PCurvatureTheory.higher` (`L35722`) and
       `GrothendieckKatz.higherMatrix` (`L36045`): when `q = 1` (`q' = 0`) and `A' = 0`,
       `H_{m+1} = q * H_m' - m * q' * H_m + H_m * A` collapses identically to `H_m = A^m`
       (so for `y' = y`, `H_p = 1 ≠ 0 mod p` at every prime `p ≥ 2`, excluding `exp(X)`).
    2. Fuchsian Euler falling-factorial law for `v * X * y' = u * y` (`q * Y' = A * Y` at L35747
       with `q = v * X`, `q' = v`, `A = u` constant): `H_m` is constant in `X` (`H_m' = 0`) and satisfies
       `H_{m+1} = H_m * (u - m * v)`, yielding `H_p = prod_{k=0}^{p-1} (u - k * v)`.
       Whenever `v` is invertible modulo `p` (`v * vInv = 1`), the factor at `k_* = u * vInv`
       vanishes identically (`u - (u * vInv) * v = 0`), certifying `ZeroCurvature` for all
       algebraic radical solutions `y = X^{u/v}` at every prime `p ∤ v`.
    3. Dual-number tangent Lie algebra linearization (`GrothendieckKatz.AlgebraicGroup.lieAlgebra`,
       `L35947`): `(I + ε N_1)(I + ε N_2) = I + ε (N_1 + N_2)` and `(I + ε N)(I - ε N) = I`
       modulo `ε^2 = 0` over any commutative ring.
-/

namespace PaperXLII.PCurvatureHigherMatrixAndKatzContraction

/-- Minimal commutative ring with zero `propext` reliance. -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  neg : R → R
  mul : R → R → R
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  sub_eq : ∀ a b, sub a b = add a (neg b)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Natural-number cast `natCast C m = 1 + ... + 1` into `R`. -/
def natCast {R : Type} (C : CRing R) : Nat → R
  | 0 => C.zero
  | m + 1 => C.add (natCast C m) C.one

/-- Ring power `rPow C a m = a^m`. -/
def rPow {R : Type} (C : CRing R) (a : R) : Nat → R
  | 0 => C.one
  | m + 1 => C.mul (rPow C a m) a

/-- Scalar specialization of `PCurvatureTheory.higher` (`Challenge.lean` L35722-35724) on
    constant-in-`X` iterates (`H_m' = 0`) given constant `q' = dq` and constant `A = a`:
    `H_0 = 1`, `H_{m+1} = q * 0 - (m * dq) * H_m + H_m * a`. -/
def higherConstIter {R : Type} (C : CRing R) (q dq a : R) : Nat → R
  | 0 => C.one
  | m + 1 =>
    C.add (C.sub (C.mul q C.zero) (C.mul (C.mul (natCast C m) dq) (higherConstIter C q dq a m)))
      (C.mul (higherConstIter C q dq a m) a)

/-- Falling-factorial Fuchsian product `prod_{k=0}^{m-1} (u - k * v)` over `R`. -/
def fuchsianProd {R : Type} (C : CRing R) (u v : R) : Nat → R
  | 0 => C.one
  | m + 1 => C.mul (fuchsianProd C u v m) (C.sub u (C.mul (natCast C m) v))

private theorem neg_zero_eq {R : Type} (C : CRing R) : C.neg C.zero = C.zero := by
  have h := C.add_neg C.zero
  rw [C.zero_add] at h
  exact h

/-- Theorem 1 (Constant-Coefficient Collapse of `PCurvatureTheory.higher` and Exponential Non-Vanishing,
    `Challenge.lean` L35722, L35742):
    When `dq = 0` (`q = 1`), `higherConstIter C 1 0 a m = a^m` for all `m`; in particular at `a = 1`
    (`y' = y`, solution `exp(X)`), `H_m = 1` for every `m` (never zero in any nonzero ring `1 ≠ 0`). -/
theorem higher_constant_coeff_power_and_exp_obstruction
    {R : Type} (C : CRing R) (a : R) :
    (∀ m : Nat, higherConstIter C C.one C.zero a m = rPow C a m) ∧
    (∀ m : Nat, higherConstIter C C.one C.zero C.one m = C.one) := by
  have hPowAll : ∀ (b : R) (m : Nat), higherConstIter C C.one C.zero b m = rPow C b m := by
    intro b m
    induction m with
    | zero => rfl
    | succ k ih =>
      unfold higherConstIter rPow
      rw [ih, C.mul_zero, C.mul_zero, C.zero_mul, C.sub_eq, neg_zero_eq C, C.add_zero, C.zero_add]
  refine ⟨hPowAll a, ?_⟩
  intro m
  rw [hPowAll C.one m]
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold rPow
    rw [ih, C.mul_one]

/-- Theorem 2 (Fuchsian Euler Falling-Factorial Law & Algebraic Radical `ZeroCurvature` Witness,
    `Challenge.lean` L35722-35748):
    1. For `v * X * y' = u * y` (`dq = v`, `a = u`), `higherConstIter C q v u m = fuchsianProd C u v m`.
    2. Whenever `v * vInv = 1` in `R` (e.g. `R = ℤ/pℤ` with `p ∤ v`) and `natCast C kStar = u * vInv`
       for some `kStar < p`, the `kStar`-th factor `u - (natCast C kStar) * v` equals `0` and
       annihilates the entire `p`-curvature operator `higherConstIter C q v u p = 0`. -/
theorem fuchsian_falling_factorial_and_radical_zero_p_curvature
    {R : Type} (C : CRing R) (q u v : R) :
    (∀ m : Nat, higherConstIter C q v u m = fuchsianProd C u v m) ∧
    (∀ (vInv : R) (kStar rest : Nat),
      C.mul vInv v = C.one →
      natCast C kStar = C.mul u vInv →
      higherConstIter C q v u (kStar + 1 + rest) = C.zero) := by
  have hEq : ∀ m : Nat, higherConstIter C q v u m = fuchsianProd C u v m := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      unfold higherConstIter fuchsianProd
      rw [ih]
      let P := fuchsianProd C u v k
      let kv := C.mul (natCast C k) v
      show C.add (C.sub (C.mul q C.zero) (C.mul kv P)) (C.mul P u) = C.mul P (C.sub u kv)
      rw [C.mul_zero, C.sub_eq C.zero (C.mul kv P), C.zero_add]
      rw [C.mul_comm kv P]
      have hNegMul : C.neg (C.mul P kv) = C.mul P (C.neg kv) := by
        have hCancel : C.add (C.mul P kv) (C.mul P (C.neg kv)) = C.zero := by
          rw [← C.left_distrib P kv (C.neg kv), C.add_neg kv, C.mul_zero]
        have hUniq : C.add (C.neg (C.mul P kv)) (C.add (C.mul P kv) (C.mul P (C.neg kv))) =
            C.add (C.neg (C.mul P kv)) C.zero := congrArg (C.add (C.neg (C.mul P kv))) hCancel
        rw [← C.add_assoc, C.add_comm (C.neg (C.mul P kv)) (C.mul P kv), C.add_neg, C.zero_add, C.add_zero] at hUniq
        exact hUniq.symm
      rw [hNegMul, C.add_comm (C.mul P (C.neg kv)) (C.mul P u)]
      rw [← C.left_distrib P u (C.neg kv), ← C.sub_eq u kv]
  refine ⟨hEq, ?_⟩
  intro vInv kStar rest hInv hCast
  rw [hEq (kStar + 1 + rest)]
  have hBaseZero : fuchsianProd C u v (kStar + 1) = C.zero := by
    unfold fuchsianProd
    rw [hCast, C.mul_assoc u vInv v, hInv, C.mul_one, C.sub_eq u u, C.add_neg u, C.mul_zero]
  induction rest with
  | zero => exact hBaseZero
  | succ r ih =>
    show fuchsianProd C u v ((kStar + 1 + r) + 1) = C.zero
    unfold fuchsianProd
    rw [ih, C.zero_mul]

/-- Dual number `a + ε * b` (`ε^2 = 0`) over `R`, modeling `DualNumber L` in `Challenge.lean` L35948. -/
structure DualElem (R : Type) where
  re : R
  du : R

def dualMul {R : Type} (C : CRing R) (x y : DualElem R) : DualElem R :=
  ⟨C.mul x.re y.re, C.add (C.mul x.re y.du) (C.mul x.du y.re)⟩

/-- Theorem 3 (Dual-Number Tangent Linearization for `AlgebraicGroup.lieAlgebra`, L35947-35949):
    In `R[ε]/(ε^2)`, `(1 + ε n_1) * (1 + ε n_2) = 1 + ε (n_1 + n_2)` and
    `(1 + ε n_1) * (1 - ε n_1) = 1 + ε * 0`. -/
theorem dual_number_tangent_lie_linearization
    {R : Type} (C : CRing R) (n1 n2 : R) :
    dualMul C ⟨C.one, n1⟩ ⟨C.one, n2⟩ = ⟨C.one, C.add n2 n1⟩ ∧
    dualMul C ⟨C.one, n1⟩ ⟨C.one, C.neg n1⟩ = ⟨C.one, C.zero⟩ := by
  refine ⟨?_, ?_⟩
  · unfold dualMul
    rw [C.one_mul, C.one_mul, C.mul_one]
  · unfold dualMul
    rw [C.one_mul, C.one_mul, C.mul_one, C.add_comm (C.neg n1) n1, C.add_neg]

end PaperXLII.PCurvatureHigherMatrixAndKatzContraction
