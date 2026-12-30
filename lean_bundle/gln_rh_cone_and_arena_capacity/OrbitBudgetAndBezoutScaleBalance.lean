/-
  Paper XLV (Leaf 2): OrbitBudgetAndBezoutScaleBalance.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes the two core steps in `GaussianModel/Foundations/Orbits/{Bezout,Integrals,WeilInequality}.lean`
  where the exponent `1/2` in `constantterm/gln`'s proof of `RiemannHypothesis` originates:
    1. Finite restricted-support orbit loss summation (`OrbitBudget`): once `Orbits/WeilInequality.lean`
       restricts to orbits intersecting the compact bump support (`total mass <= maxMass`), local
       loss estimates `raw_i <= charged_i + scale(mass_i)` sum without blowup to
       `total raw <= (main + loss) + scale(maxMass)`.
    2. Exact `h = X^{-1/2}` Bezout two-scale balance law over any commutative semiring `CommSemiringOps R`:
       intersecting the reference profile `ψ` and shifted profile `φ(σ) = h ψ(σ z^{-1})` at scale
       `X = E(z)` produces two competing error scales proportional to `h` and `1 / (h X)` (`p / q` and
       `q / (p X)` for `h = p / q`). Cleared of denominators, `((v + d) + v)^2 = 4 (v + d) v + d^2`
       (`v = q^2`, `v + d = p^2 * X`), attaining zero imbalance (`d^2 = 0`) at `p^2 * X = q^2` (`h = X^{-1/2}`).
       Substituting `X = s^2` and `h = 1 / s` (`p = 1, q = s`) into the cleared Bezout upper bound
       `(s + 1) * s * mu2 + s^2 * D + s^2 * ((s + 1) * mu2 + D)` yields
       `s * (mu2 * s^2 + 2 * (mu2 + D) * s + mu2)`.
-/

namespace PaperXLV.OrbitBudgetAndBezoutScaleBalance

/-- Ordered additive monoid rules for the restricted-support orbit summation step. -/
structure OrderedSumRules (R : Type) where
  zero : R
  add : R → R → R
  le : R → R → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  mono : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  zeroRight : ∀ a, add a zero = a
  exchange : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)

/-- Finite list sum over `OrderedSumRules`. -/
def listTotal {R I : Type} (r : OrderedSumRules R) (f : I → R) : List I → R
  | [] => r.zero
  | i :: t => r.add (f i) (listTotal r f t)

/-- Monotone additive loss scale operator (representing `u ↦ C * u / sqrt(X)`). -/
structure LossScale {R : Type} (r : OrderedSumRules R) where
  act : R → R
  mono : ∀ {a b}, r.le a b → r.le (act a) (act b)
  zero : act r.zero = r.zero
  add : ∀ a b, act (r.add a b) = r.add (act a) (act b)

/-- Theorem 1 (Restricted-Support Orbit Loss Split):
    Pointwise bounds `raw_i <= charged_i + scale(mass_i)` sum to
    `∑ raw_i <= ∑ charged_i + scale(∑ mass_i)`. -/
theorem orbit_loss_split {R I : Type} (r : OrderedSumRules R) (s : LossScale r)
    (raw charged mass : I → R) (terms : List I)
    (localBound : ∀ i, r.le (raw i) (r.add (charged i) (s.act (mass i)))) :
    r.le (listTotal r raw terms)
      (r.add (listTotal r charged terms) (s.act (listTotal r mass terms))) := by
  induction terms with
  | nil =>
    change r.le r.zero (r.add r.zero (s.act r.zero))
    rw [s.zero, r.zeroRight]
    exact r.refl _
  | cons i t ih =>
    have h := r.mono (localBound i) ih
    rw [r.exchange, ← s.add] at h
    exact h

/-- Theorem 2 (Orbit Loss Absorption under Compact-Translate Mass Cap). -/
theorem orbit_loss_absorb {R I : Type} (r : OrderedSumRules R) (s : LossScale r)
    (raw charged mass : I → R) (terms : List I) (main loss maxMass : R)
    (localBound : ∀ i, r.le (raw i) (r.add (charged i) (s.act (mass i))))
    (crossing : r.le (listTotal r charged terms) (r.add main loss))
    (volume : r.le (listTotal r mass terms) maxMass) :
    r.le (listTotal r raw terms) (r.add (r.add main loss) (s.act maxMass)) :=
  r.trans (orbit_loss_split r s raw charged mass terms localBound)
    (r.mono crossing (s.mono volume))

/-- Commutative semiring interface (instantiated over `ℝ`, `ℚ`, or `ℕ`) with zero axiom dependencies. -/
structure CommSemiringOps (R : Type) where
  add : R → R → R
  mul : R → R → R
  one : R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

def dbl {R : Type} (C : CommSemiringOps R) (x : R) : R := C.add x x
def quad {R : Type} (C : CommSemiringOps R) (x : R) : R := dbl C (dbl C x)

private theorem dbl_mul {R : Type} (C : CommSemiringOps R) (a b : R) :
    C.mul (dbl C a) b = dbl C (C.mul a b) :=
  C.add_mul a a b

private theorem mul_dbl {R : Type} (C : CommSemiringOps R) (a b : R) :
    C.mul a (dbl C b) = dbl C (C.mul a b) :=
  C.mul_add a b b

private theorem dbl_add {R : Type} (C : CommSemiringOps R) (a b : R) :
    dbl C (C.add a b) = C.add (dbl C a) (dbl C b) := by
  unfold dbl
  rw [← C.add_assoc (C.add a b) a b, C.add_assoc a b a, C.add_comm b a,
      ← C.add_assoc a a b, C.add_assoc (C.add a a) b b]

/-- Theorem 3 (Universal Two-Scale AM-GM Balance Identity `((v + d) + v)^2 = 4 (v + d) v + d^2`):
    Over any commutative semiring `R` (including `ℝ`), writing `v = q^2` and `v + d = p^2 * X`,
    `((v + d) + v)^2 = quad((v + d) * v) + d^2`, attaining minimal excess `d^2 = 0` at `h = X^{-1/2}`. -/
theorem two_scale_balance_square_identity {R : Type} (C : CommSemiringOps R) (v d : R) :
    C.mul (C.add (C.add v d) v) (C.add (C.add v d) v) =
      C.add (quad C (C.mul (C.add v d) v)) (C.mul d d) := by
  have h1 : C.add (C.add v d) v = C.add (dbl C v) d := by
    unfold dbl
    rw [C.add_assoc v d v, C.add_comm d v, ← C.add_assoc v v d]
  rw [h1, C.add_mul (dbl C v) d (C.add (dbl C v) d),
      C.mul_add (dbl C v) (dbl C v) d, C.mul_add d (dbl C v) d]
  have h2 : C.mul (dbl C v) (dbl C v) = quad C (C.mul v v) := by
    rw [dbl_mul C v (dbl C v), mul_dbl C v v]
    rfl
  have h3 : C.add (C.mul (dbl C v) d) (C.mul d (dbl C v)) = quad C (C.mul d v) := by
    rw [C.mul_comm d (dbl C v), dbl_mul C v d, C.mul_comm v d]
    rfl
  have h4 : quad C (C.mul (C.add v d) v) = C.add (quad C (C.mul v v)) (quad C (C.mul d v)) := by
    rw [C.add_mul v d v]
    unfold quad
    rw [dbl_add C (C.mul v v) (C.mul d v), dbl_add C (dbl C (C.mul v v)) (dbl C (C.mul d v))]
  rw [h2, ← C.add_assoc (C.add (quad C (C.mul v v)) (C.mul (dbl C v) d)) (C.mul d (dbl C v)) (C.mul d d),
      C.add_assoc (quad C (C.mul v v)) (C.mul (dbl C v) d) (C.mul d (dbl C v)), h3, ← h4]

/-- Theorem 4 (`Orbits/Bezout.lean` Specialization at `X = s^2`, `h = 1 / s`):
    Over any commutative semiring `R`, at `X = s * s` and `q = s, p = 1`, the cleared Bezout
    upper bound `(s + 1) * s * mu2 + s^2 * D + s^2 * ((s + 1) * mu2 + D)` factors cleanly as
    `s * (mu2 * s^2 + 2 * (mu2 + D) * s + mu2)`. -/
theorem bezout_upper_bound_at_sqrt_scale {R : Type} (C : CommSemiringOps R) (s mu2 D : R) :
    C.add (C.add (C.mul (C.mul (C.add s C.one) s) mu2) (C.mul (C.mul s s) D))
          (C.mul (C.mul s s) (C.add (C.mul (C.add s C.one) mu2) D)) =
    C.mul s (C.add (C.add (C.mul mu2 (C.mul s s)) (C.mul (dbl C (C.add mu2 D)) s)) mu2) := by
  have hA : C.mul (C.mul (C.add s C.one) s) mu2 = C.mul s (C.add (C.mul mu2 s) mu2) := by
    rw [C.add_mul s C.one s, C.one_mul s, C.add_mul (C.mul s s) s mu2, C.mul_assoc s s mu2]
    have hA1 : C.mul s (C.mul s mu2) = C.mul s (C.mul mu2 s) :=
      congrArg (fun z => C.mul s z) (C.mul_comm s mu2)
    rw [hA1, ← C.mul_add s (C.mul mu2 s) mu2]
  have hB : C.mul (C.mul s s) D = C.mul s (C.mul D s) := by
    rw [C.mul_assoc s s D, C.mul_comm s D]
  have hC : C.mul (C.mul s s) (C.add (C.mul (C.add s C.one) mu2) D) =
      C.mul s (C.add (C.add (C.mul mu2 (C.mul s s)) (C.mul mu2 s)) (C.mul D s)) := by
    rw [C.add_mul s C.one mu2, C.one_mul mu2, C.mul_assoc s s (C.add (C.add (C.mul s mu2) mu2) D),
        C.mul_add s (C.add (C.mul s mu2) mu2) D, C.mul_add s (C.mul s mu2) mu2,
        ← C.mul_assoc s s mu2, C.mul_comm (C.mul s s) mu2,
        C.mul_comm s mu2, C.mul_comm s D]
  rw [hA, hB, hC,
      ← C.mul_add s (C.add (C.mul mu2 s) mu2) (C.mul D s),
      ← C.mul_add s (C.add (C.add (C.mul mu2 s) mu2) (C.mul D s))
          (C.add (C.add (C.mul mu2 (C.mul s s)) (C.mul mu2 s)) (C.mul D s))]
  refine congrArg (fun z => C.mul s z) ?_
  have hMid : C.mul (dbl C (C.add mu2 D)) s =
      C.add (C.add (C.add (C.mul mu2 s) (C.mul D s)) (C.mul mu2 s)) (C.mul D s) := by
    unfold dbl
    rw [C.add_mul (C.add mu2 D) (C.add mu2 D) s, C.add_mul mu2 D s,
        C.add_assoc (C.add (C.mul mu2 s) (C.mul D s)) (C.mul mu2 s) (C.mul D s)]
  rw [hMid]
  let X0 := C.mul mu2 (C.mul s s)
  let M  := C.mul mu2 s
  let N  := C.mul D s
  change C.add (C.add (C.add M mu2) N) (C.add (C.add X0 M) N) =
         C.add (C.add X0 (C.add (C.add (C.add M N) M) N)) mu2
  rw [C.add_assoc M mu2 N, C.add_comm mu2 N, ← C.add_assoc M N mu2,
      C.add_assoc (C.add M N) mu2 (C.add (C.add X0 M) N),
      C.add_comm mu2 (C.add (C.add X0 M) N),
      ← C.add_assoc (C.add M N) (C.add (C.add X0 M) N) mu2]
  refine congrArg (fun z => C.add z mu2) ?_
  rw [C.add_comm (C.add M N) (C.add (C.add X0 M) N),
      C.add_assoc (C.add X0 M) N (C.add M N),
      ← C.add_assoc N M N, C.add_comm (C.add N M) N, C.add_comm N M,
      C.add_assoc X0 M (C.add N (C.add M N)),
      ← C.add_assoc M N (C.add M N),
      ← C.add_assoc (C.add M N) M N]

end PaperXLV.OrbitBudgetAndBezoutScaleBalance
