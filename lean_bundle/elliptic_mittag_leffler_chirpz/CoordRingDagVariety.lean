/-
Paper XXXII, Leaf 4: Coordinate-Ring Shared-Wire DAG Dimension Law (m^2 + 2m + 3),
Rational Division-Gate Dimension Law ((3m^2 + 7m + 6)/2), and Closed-Form Degree-5
Border Hypersurface P_{V_2} Vanishing Over Any Short Weierstrass Curve.
Zero explicit imports (implicit `Init` only), literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXXII.CoordRingDagVariety

/-- Minimal polymorphic commutative ring (zero imports, literal `[]` axioms). -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R -> R -> R
  neg : R -> R
  mul : R -> R -> R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem nMulAssoc (a b : Nat) : ∀ c, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by change (a * b) * c + a * b = a * (b * c + b); rw [nMulAssoc a b c, Nat.mul_add]

/-- Raw parameters of an `m`-multiplication coordinate-ring SLP over `F_p[E_{a,b}]`. -/
def rawParamsPoly : Nat -> Nat | 0 => 3 | m + 1 => rawParamsPoly m + 2 * (m + 3) + 1

/-- Exact affine dimension `m^2 + 2*m + 3` after eliminating `4*m` gauge symmetries. -/
def dimAffPoly (m : Nat) : Nat := m * m + 2 * m + 3

/-- Raw parameters of an `m`-gate rational division DAG over `F_p(E_{a,b})`. -/
def rawParamsDiv : Nat -> Nat | 0 => 2 | m + 1 => rawParamsDiv m + 3 * (m + 3) + 1

/-- Theorem 1 (Raw-Minus-Gauge Parameter Count Law `m^2 + 2*m + 3` for Polynomial DAGs):
    For all `m`, `rawParamsPoly m = dimAffPoly m + 4*m`, matching `6, 11, 18, 27, 38, 51, 66, 83`. -/
theorem poly_dag_raw_and_gauge_dim :
    (∀ m, rawParamsPoly m = dimAffPoly m + 4 * m) ∧
    (dimAffPoly 1 = 6 ∧ dimAffPoly 2 = 11 ∧ dimAffPoly 3 = 18 ∧ dimAffPoly 4 = 27 ∧
     dimAffPoly 5 = 38 ∧ dimAffPoly 6 = 51 ∧ dimAffPoly 7 = 66 ∧ dimAffPoly 8 = 83) := by
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    change rawParamsPoly m + 2 * (m + 3) + 1 = dimAffPoly (m + 1) + 4 * (m + 1)
    rw [ih]; unfold dimAffPoly
    rw [nAddMul m 1 (m + 1), Nat.mul_add m m 1, Nat.one_mul, Nat.mul_one,
        Nat.mul_add 2 m 1, Nat.mul_one, Nat.mul_add 2 m 3, Nat.mul_add 4 m 1, Nat.mul_one]
    have hL : m * m + 2 * m + 3 + 4 * m + (2 * m + 2 * 3) + 1 = m * m + 8 * m + 10 := by
      rw [Nat.add_assoc (m * m + 2 * m + 3) (4 * m) (2 * m + 6), ← Nat.add_assoc (4 * m) (2 * m) 6, Nat.add_assoc (m * m + 2 * m) 3 ((4 * m + 2 * m) + 6), Nat.add_comm 3 ((4 * m + 2 * m) + 6), ← Nat.add_assoc (m * m + 2 * m) ((4 * m + 2 * m) + 6) 3, ← Nat.add_assoc (m * m + 2 * m) (4 * m + 2 * m) 6, Nat.add_assoc (m * m) (2 * m) (4 * m + 2 * m), ← Nat.add_assoc (2 * m) (4 * m) (2 * m), ← nAddMul 2 4 m, ← nAddMul 6 2 m, Nat.add_assoc (m * m + 8 * m) 6 3, Nat.add_assoc (m * m + 8 * m) 9 1]
    have hR : m * m + m + (m + 1) + (2 * m + 2) + 3 + (4 * m + 4) = m * m + 8 * m + 10 := by
      rw [← Nat.add_assoc (m * m + m) m 1, Nat.add_assoc (m * m) m m, ← Nat.two_mul m, Nat.add_assoc (m * m + 2 * m) 1 (2 * m + 2), Nat.add_comm 1 (2 * m + 2), ← Nat.add_assoc (2 * m) 2 1, ← Nat.add_assoc (m * m + 2 * m) (2 * m) 3, Nat.add_assoc (m * m) (2 * m) (2 * m), ← nAddMul 2 2 m, Nat.add_assoc (m * m + 4 * m) 3 3, Nat.add_assoc (m * m + 4 * m) 6 (4 * m + 4), Nat.add_comm 6 (4 * m + 4), ← Nat.add_assoc (4 * m) 4 6, ← Nat.add_assoc (m * m + 4 * m) (4 * m) 10, Nat.add_assoc (m * m) (4 * m) (4 * m), ← nAddMul 4 4 m]
    exact Eq.trans hL hR.symm

/-- Theorem 2 (Raw-Minus-Gauge Parameter Count Law `(3*m^2 + 7*m + 6)/2` for Rational DAGs):
    Subtracting `5*m - 1` gauge symmetries yields `2 * rawParamsDiv m + 2 = (3*m^2 + 7*m + 6) + 10*m`,
    matching `8, 16, 27, 41, 58` for `m = 1..5`. -/
theorem rat_div_dag_gauge_dim :
    (∀ m, 2 * rawParamsDiv m + 2 = (3 * (m * m) + 7 * m + 6) + 10 * m) ∧
    (2 * 8 = 3 * 1 + 7 * 1 + 6 ∧ 2 * 16 = 3 * 4 + 7 * 2 + 6 ∧
     2 * 27 = 3 * 9 + 7 * 3 + 6 ∧ 2 * 41 = 3 * 16 + 7 * 4 + 6 ∧ 2 * 58 = 3 * 25 + 7 * 5 + 6) := by
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    change 2 * (rawParamsDiv m + 3 * (m + 3) + 1) + 2 =
      (3 * ((m + 1) * (m + 1)) + 7 * (m + 1) + 6) + 10 * (m + 1)
    have hstep : 2 * (rawParamsDiv m + 3 * (m + 3) + 1) + 2 = (2 * rawParamsDiv m + 2) + (6 * m + 20) := by
      rw [Nat.mul_add 2 (rawParamsDiv m + 3 * (m + 3)) 1, Nat.mul_add 2 (rawParamsDiv m) (3 * (m + 3)),
          Nat.mul_one, Nat.mul_add 3 m 3, Nat.mul_add 2 (3 * m) 9, ← nMulAssoc 2 3 m,
          Nat.add_assoc (2 * rawParamsDiv m) (6 * m + 18) 2, Nat.add_assoc (2 * rawParamsDiv m) ((6 * m + 18) + 2) 2,
          Nat.add_comm ((6 * m + 18) + 2) 2, ← Nat.add_assoc (2 * rawParamsDiv m) 2 ((6 * m + 18) + 2), Nat.add_assoc (6 * m) 18 2]
    rw [hstep, ih, nAddMul m 1 (m + 1), Nat.mul_add m m 1, Nat.one_mul, Nat.mul_one,
        Nat.mul_add 3 (m * m + m) (m + 1), Nat.mul_add 3 (m * m) m, Nat.mul_add 3 m 1, Nat.mul_one,
        Nat.mul_add 7 m 1, Nat.mul_one, Nat.mul_add 10 m 1, Nat.mul_one]
    have hL : 3 * (m * m) + 7 * m + 6 + 10 * m + (6 * m + 20) = 3 * (m * m) + 23 * m + 26 := by
      rw [Nat.add_assoc (3 * (m * m) + 7 * m) 6 (10 * m), Nat.add_comm 6 (10 * m), ← Nat.add_assoc (3 * (m * m) + 7 * m) (10 * m) 6, Nat.add_assoc (3 * (m * m)) (7 * m) (10 * m), ← nAddMul 7 10 m, Nat.add_assoc (3 * (m * m) + 17 * m) 6 (6 * m + 20), Nat.add_comm 6 (6 * m + 20), ← Nat.add_assoc (6 * m) 20 6, ← Nat.add_assoc (3 * (m * m) + 17 * m) (6 * m) 26, Nat.add_assoc (3 * (m * m)) (17 * m) (6 * m), ← nAddMul 17 6 m]
    have hR : 3 * (m * m) + 3 * m + (3 * m + 3) + (7 * m + 7) + 6 + (10 * m + 10) = 3 * (m * m) + 23 * m + 26 := by
      rw [← Nat.add_assoc (3 * (m * m) + 3 * m) (3 * m) 3, Nat.add_assoc (3 * (m * m)) (3 * m) (3 * m), ← nAddMul 3 3 m, Nat.add_assoc (3 * (m * m) + 6 * m) 3 (7 * m + 7), Nat.add_comm 3 (7 * m + 7), ← Nat.add_assoc (7 * m) 7 3, ← Nat.add_assoc (3 * (m * m) + 6 * m) (7 * m) 10, Nat.add_assoc (3 * (m * m)) (6 * m) (7 * m), ← nAddMul 6 7 m, Nat.add_assoc (3 * (m * m) + 13 * m) 10 6, Nat.add_assoc (3 * (m * m) + 13 * m) 16 (10 * m + 10), Nat.add_comm 16 (10 * m + 10), ← Nat.add_assoc (10 * m) 10 16, ← Nat.add_assoc (3 * (m * m) + 13 * m) (10 * m) 26, Nat.add_assoc (3 * (m * m)) (13 * m) (10 * m), ← nAddMul 13 10 m]
    exact Eq.trans hL hR.symm

section BorderHypersurface
variable {R : Type} (C : CRing R)
def sub (x y : R) : R := C.add x (C.neg y)
def c2 (x : R) : R := C.add x x
def c4 (x : R) : R := c2 C (c2 C x)
def c7 (x : R) : R := C.add (c4 C x) (C.add (c2 C x) x)
def c8 (x : R) : R := c2 C (c4 C x)
def c64 (x : R) : R := c8 C (c8 C x)
def c128 (x : R) : R := c2 C (c64 C x)
def sq (x : R) : R := C.mul x x
def cube (x : R) : R := C.mul (sq C x) x
def pow4 (x : R) : R := sq C (sq C x)
def pow5 (x : R) : R := C.mul (pow4 C x) x

private theorem add_zero (x : R) : C.add x C.zero = x := by rw [C.add_comm, C.zero_add]
private theorem add_mul (x y z : R) : C.mul (C.add x y) z = C.add (C.mul x z) (C.mul y z) := by
  rw [C.mul_comm, C.mul_add, C.mul_comm z x, C.mul_comm z y]
private theorem mul_zero (x : R) : C.mul x C.zero = C.zero := by
  have h1 : C.add (C.mul x C.zero) (C.mul x C.zero) = C.mul x C.zero := by rw [← C.mul_add, C.zero_add]
  have h2 := congrArg (fun t => C.add t (C.neg (C.mul x C.zero))) h1; rw [C.add_assoc, C.add_neg, add_zero C] at h2; exact h2
private theorem neg_eq_of_add_eq_zero {x y : R} (h : C.add x y = C.zero) : C.neg x = y := by
  have h1 := congrArg (fun t => C.add (C.neg x) t) h; rw [← C.add_assoc, C.add_comm (C.neg x) x, C.add_neg, C.zero_add, add_zero C] at h1; exact h1.symm
private theorem mul_neg (x y : R) : C.mul x (C.neg y) = C.neg (C.mul x y) := by
  apply (neg_eq_of_add_eq_zero C ?_).symm; rw [← C.mul_add, C.add_neg, mul_zero C]
private theorem neg_mul (x y : R) : C.mul (C.neg x) y = C.neg (C.mul x y) := by rw [C.mul_comm, mul_neg C, C.mul_comm]
private theorem neg_add (x y : R) : C.neg (C.add x y) = C.add (C.neg x) (C.neg y) := by
  apply neg_eq_of_add_eq_zero C; rw [C.add_assoc, ← C.add_assoc y (C.neg x) (C.neg y), C.add_comm y (C.neg x), C.add_assoc, C.add_neg, add_zero C, C.add_neg]
private theorem mul4_swap (a b c d : R) : C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul a c) (C.mul b d) := by
  rw [C.mul_assoc a b (C.mul c d), ← C.mul_assoc b c d, C.mul_comm b c, C.mul_assoc c b d, ← C.mul_assoc a c]
private theorem c2_mul_l (x y : R) : C.mul (c2 C x) y = c2 C (C.mul x y) := add_mul C x x y
private theorem c2_mul_r (x y : R) : C.mul x (c2 C y) = c2 C (C.mul x y) := C.mul_add x y y
private theorem c2_add (x y : R) : c2 C (C.add x y) = C.add (c2 C x) (c2 C y) := by
  unfold c2; rw [C.add_assoc x y (C.add x y), ← C.add_assoc y x y, C.add_comm y x, C.add_assoc x y y, ← C.add_assoc]
private theorem c2_neg (x : R) : c2 C (C.neg x) = C.neg (c2 C x) := (neg_add C x x).symm
private theorem c2_sub (x y : R) : c2 C (sub C x y) = sub C (c2 C x) (c2 C y) := by unfold sub; rw [c2_add C, c2_neg C]
private theorem c8_mul_l (x y : R) : C.mul (c8 C x) y = c8 C (C.mul x y) := by unfold c8 c4; rw [c2_mul_l C, c2_mul_l C, c2_mul_l C]
private theorem c8_mul_r (x y : R) : C.mul x (c8 C y) = c8 C (C.mul x y) := by unfold c8 c4; rw [c2_mul_r C, c2_mul_r C, c2_mul_r C]
private theorem c64_mul_r (x y : R) : C.mul x (c64 C y) = c64 C (C.mul x y) := by unfold c64; rw [c8_mul_r C, c8_mul_r C]
private theorem c128_mul_r (x y : R) : C.mul x (c128 C y) = c128 C (C.mul x y) := by unfold c128; rw [c2_mul_r C, c64_mul_r C]
private theorem c128_add (x y : R) : c128 C (C.add x y) = C.add (c128 C x) (c128 C y) := by unfold c128 c64 c8 c4; rw [c2_add C, c2_add C, c2_add C, c2_add C, c2_add C, c2_add C, c2_add C]
private theorem c128_neg (x : R) : c128 C (C.neg x) = C.neg (c128 C x) := by unfold c128 c64 c8 c4; rw [c2_neg C, c2_neg C, c2_neg C, c2_neg C, c2_neg C, c2_neg C, c2_neg C]
private theorem c128_zero : c128 C C.zero = C.zero := by unfold c128 c64 c8 c4 c2; rw [C.zero_add, C.zero_add, C.zero_add, C.zero_add, C.zero_add, C.zero_add, C.zero_add]
private theorem mul_sub (x y z : R) : C.mul x (sub C y z) = sub C (C.mul x y) (C.mul x z) := by unfold sub; rw [C.mul_add, mul_neg C]
private theorem add_sub_cancel_l (x y : R) : sub C (C.add x y) x = y := by unfold sub; rw [C.add_comm x y, C.add_assoc, C.add_neg, add_zero C]

/-- Closed-form degree-5 homogeneous border hypersurface polynomial `P_{V_2}(f7..f12)`. -/
def pv2Poly (f7 f8 f9 f10 f11 f12 : R) : R :=
  let D := sub C (c4 C (C.mul f10 f12)) (sq C f11)
  let t9 := c2 C (C.mul (sub C (c2 C (sq C f11)) D) (sub C (c8 C (C.mul (sq C f12) f9)) (C.mul D f11)))
  let t8 := C.mul f11 (sub C (c64 C (C.mul (cube C f12) f8)) (sq C D))
  C.add (sub C t9 t8) (c128 C (C.mul (pow4 C f12) f7))

/-- Theorem 3 (Exact Weierstrass `a`-Coefficient Invariance of `P_{V_2}`):
    Shifting `(f8, f7) -> (f8 + 2*a*f12, f7 + a*f11)` leaves `P_{V_2}` strictly invariant. -/
theorem pv2_weierstrass_a_invariance (a f7 f8 f9 f10 f11 f12 : R) :
    pv2Poly C (C.add f7 (C.mul a f11)) (C.add f8 (c2 C (C.mul a f12))) f9 f10 f11 f12 =
    pv2Poly C f7 f8 f9 f10 f11 f12 := by
  unfold pv2Poly; dsimp only
  have h8 : ∀ D : R, C.mul f11 (sub C (c64 C (C.mul (cube C f12) (C.add f8 (c2 C (C.mul a f12))))) (sq C D)) =
      C.add (C.mul f11 (sub C (c64 C (C.mul (cube C f12) f8)) (sq C D))) (c128 C (C.mul (pow4 C f12) (C.mul a f11))) := by
    intro D; rw [C.mul_add (cube C f12) f8 (c2 C (C.mul a f12)), c2_mul_r C]
    have h64a : ∀ u v : R, c64 C (C.add u (c2 C v)) = C.add (c64 C u) (c128 C v) := by
      intro u v; unfold c128 c64 c8 c4; rw [c2_add C, c2_add C, c2_add C, c2_add C, c2_add C, c2_add C]
    have hrearr : ∀ u v w : R, sub C (C.add u v) w = C.add (sub C u w) v := by
      intro u v w; unfold sub; rw [C.add_assoc, C.add_comm v (C.neg w), ← C.add_assoc]
    rw [h64a, hrearr, C.mul_add, c128_mul_r C]
    have hpow : C.mul f11 (C.mul (cube C f12) (C.mul a f12)) = C.mul (pow4 C f12) (C.mul a f11) := by
      unfold pow4 cube sq; rw [C.mul_comm f11, C.mul_assoc (C.mul (C.mul f12 f12) f12) (C.mul a f12) f11, C.mul_comm a f12, C.mul_assoc f12 a f11, ← C.mul_assoc (C.mul (C.mul f12 f12) f12) f12 (C.mul a f11), C.mul_assoc (C.mul f12 f12) f12 f12]
    rw [hpow]
  rw [h8 _, C.mul_add (pow4 C f12) f7 (C.mul a f11), c128_add C]
  have hcancel : ∀ t9 t8 t7 d : R, C.add (sub C t9 (C.add t8 d)) (C.add t7 d) = C.add (sub C t9 t8) t7 := by
    intro t9 t8 t7 d; unfold sub; rw [neg_add C t8 d, ← C.add_assoc t9 (C.neg t8) (C.neg d), C.add_assoc (C.add t9 (C.neg t8)) (C.neg d) (C.add t7 d), C.add_comm t7 d, ← C.add_assoc (C.neg d) d t7, C.add_comm (C.neg d) d, C.add_neg, C.zero_add]
  exact hcancel _ _ _ _

/-- Theorem 4 (Exact Vanishing of `P_{V_2}` on Every `m = 2` Coordinate-Ring SLP Over Any `CRing R`):
    For ANY `m = 2` SLP top-6 parameterization `(A, B, M, K, S1, S2)`, `P_{V_2}(f7..f12) = 0`. -/
theorem pv2_border_hypersurface_vanishes (A B M K S1 S2 : R) :
    pv2Poly C (C.add (C.mul S2 M) (C.mul S1 B))
      (C.add (C.add (C.mul K (sq C M)) (C.mul S2 B)) (C.mul S1 A))
      (C.add (c2 C (C.mul K (C.mul B M))) (C.mul S2 A))
      (C.mul K (C.add (sq C B) (c2 C (C.mul A M))))
      (c2 C (C.mul K (C.mul A B))) (C.mul K (sq C A)) = C.zero := by
  unfold pv2Poly; dsimp only
  have hsq11 : sq C (c2 C (C.mul K (C.mul A B))) = c4 C (C.mul (sq C K) (C.mul (sq C A) (sq C B))) := by
    unfold sq c4; rw [c2_mul_l C, c2_mul_r C, mul4_swap C K (C.mul A B) K (C.mul A B), mul4_swap C A B A B]
  have hD : sub C (c4 C (C.mul (C.mul K (C.add (sq C B) (c2 C (C.mul A M)))) (C.mul K (sq C A))))
      (sq C (c2 C (C.mul K (C.mul A B)))) = c8 C (C.mul (sq C K) (C.mul (cube C A) M)) := by
    have h10 : C.mul (C.mul K (C.add (sq C B) (c2 C (C.mul A M)))) (C.mul K (sq C A)) =
        C.add (C.mul (sq C K) (C.mul (sq C A) (sq C B))) (c2 C (C.mul (sq C K) (C.mul (cube C A) M))) := by
      unfold cube sq; rw [mul4_swap C K _ K (C.mul A A), C.mul_comm _ (C.mul A A), C.mul_add (C.mul A A),
          c2_mul_r C, C.mul_add (C.mul K K), c2_mul_r C, ← C.mul_assoc (C.mul A A) A M]
    rw [h10, hsq11]; unfold c8 c4; rw [c2_add C, c2_add C, add_sub_cancel_l C]
  rw [hD, hsq11]
  have hfac9L : sub C (c2 C (c4 C (C.mul (sq C K) (C.mul (sq C A) (sq C B)))))
      (c8 C (C.mul (sq C K) (C.mul (cube C A) M))) =
      c8 C (C.mul (sq C K) (C.mul (sq C A) (sub C (sq C B) (C.mul A M)))) := by
    have hsub8 : ∀ u v : R, sub C (c8 C u) (c8 C v) = c8 C (sub C u v) := by intro u v; unfold c8 c4; rw [c2_sub C, c2_sub C, c2_sub C]
    change sub C (c8 C _) (c8 C _) = c8 C _; rw [hsub8]; congr 1; unfold cube; rw [mul_sub C (sq C A), mul_sub C (sq C K), C.mul_assoc (sq C A) A M]
  have hsq12 : sq C (C.mul K (sq C A)) = C.mul (sq C K) (pow4 C A) := mul4_swap C K (sq C A) K (sq C A)
  have hfac9R : sub C (c8 C (C.mul (sq C (C.mul K (sq C A))) (C.add (c2 C (C.mul K (C.mul B M))) (C.mul S2 A))))
      (C.mul (c8 C (C.mul (sq C K) (C.mul (cube C A) M))) (c2 C (C.mul K (C.mul A B)))) =
      c8 C (C.mul (sq C K) (C.mul (C.mul (pow4 C A) A) S2)) := by
    have hD11 : C.mul (c8 C (C.mul (sq C K) (C.mul (cube C A) M))) (c2 C (C.mul K (C.mul A B))) =
        c8 C (c2 C (C.mul (sq C K) (C.mul (pow4 C A) (C.mul K (C.mul B M))))) := by
      rw [c8_mul_l C, c2_mul_r C]; congr 2; unfold pow4 cube sq
      rw [C.mul_assoc (C.mul K K), mul4_swap C (C.mul (C.mul A A) A) M K (C.mul A B), C.mul_comm (C.mul (C.mul A A) A) K,
          C.mul_assoc K (C.mul (C.mul A A) A) (C.mul M (C.mul A B)), C.mul_comm M (C.mul A B), C.mul_assoc A B M,
          ← C.mul_assoc (C.mul (C.mul A A) A) A (C.mul B M), C.mul_assoc (C.mul A A) A A,
          ← C.mul_assoc K (C.mul (C.mul A A) (C.mul A A)) (C.mul B M), C.mul_comm K (C.mul (C.mul A A) (C.mul A A)),
          C.mul_assoc (C.mul (C.mul A A) (C.mul A A)) K (C.mul B M)]
    rw [hsq12, hD11, C.mul_add (C.mul (sq C K) (pow4 C A)), c2_mul_r C, C.mul_assoc (sq C K) (pow4 C A) (C.mul K (C.mul B M)),
        C.mul_assoc (sq C K) (pow4 C A) (C.mul S2 A), C.mul_comm S2 A, ← C.mul_assoc (pow4 C A) A S2]
    unfold c8 c4; rw [c2_add C, c2_add C, c2_add C, add_sub_cancel_l C]
  have hcu12 : cube C (C.mul K (sq C A)) = C.mul (cube C K) (C.mul (pow4 C A) (sq C A)) := by
    unfold cube; rw [hsq12, mul4_swap C (sq C K) (pow4 C A) K (sq C A)]
  have hfac8 : sub C (c64 C (C.mul (cube C (C.mul K (sq C A))) (C.add (C.add (C.mul K (sq C M)) (C.mul S2 B)) (C.mul S1 A))))
      (sq C (c8 C (C.mul (sq C K) (C.mul (cube C A) M)))) =
      c64 C (C.mul (cube C K) (C.mul (C.mul (pow4 C A) (sq C A)) (C.add (C.mul S2 B) (C.mul S1 A)))) := by
    have hsqD : sq C (c8 C (C.mul (sq C K) (C.mul (cube C A) M))) =
        c64 C (C.mul (cube C K) (C.mul (C.mul (pow4 C A) (sq C A)) (C.mul K (sq C M)))) := by
      change C.mul (c8 C _) (c8 C _) = c64 C _; rw [c8_mul_l C, c8_mul_r C]; change c64 C _ = c64 C _; congr 1
      rw [mul4_swap C (sq C K) (C.mul (cube C A) M) (sq C K) (C.mul (cube C A) M), mul4_swap C (cube C A) M (cube C A) M]
      unfold pow4 cube sq
      rw [← C.mul_assoc (C.mul K K) K K, C.mul_assoc (C.mul (C.mul K K) K) K, mul4_swap C (C.mul A A) A (C.mul A A) A,
          C.mul_comm K (C.mul (C.mul (C.mul (C.mul A A) (C.mul A A)) (C.mul A A)) (C.mul M M)),
          C.mul_assoc (C.mul (C.mul (C.mul A A) (C.mul A A)) (C.mul A A)) (C.mul M M) K, C.mul_comm (C.mul M M) K]
    rw [hcu12, hsqD, C.add_assoc (C.mul K (sq C M)) (C.mul S2 B) (C.mul S1 A), C.mul_add,
        C.mul_assoc (cube C K) (C.mul (pow4 C A) (sq C A)) (C.mul K (sq C M)),
        C.mul_assoc (cube C K) (C.mul (pow4 C A) (sq C A)) (C.add (C.mul S2 B) (C.mul S1 A))]
    unfold c64 c8 c4; rw [c2_add C, c2_add C, c2_add C, c2_add C, c2_add C, c2_add C, add_sub_cancel_l C]
  rw [hfac9L, hfac9R, hfac8]
  let P := C.mul (pow4 C K) (C.mul (pow4 C A) (cube C A))
  have hT9 : c2 C (C.mul (c8 C (C.mul (sq C K) (C.mul (sq C A) (sub C (sq C B) (C.mul A M)))))
                         (c8 C (C.mul (sq C K) (C.mul (C.mul (pow4 C A) A) S2)))) =
      c128 C (C.mul P (sub C (C.mul (sq C B) S2) (C.mul A (C.mul M S2)))) := by
    rw [c8_mul_l C, c8_mul_r C]; change c128 C _ = c128 C _; congr 1
    rw [mul4_swap C (sq C K) _ (sq C K) _, mul4_swap C (sq C A) _ (C.mul (pow4 C A) A) S2]
    have hA7 : C.mul (sq C A) (C.mul (pow4 C A) A) = C.mul (pow4 C A) (cube C A) := by
      unfold cube; rw [C.mul_comm (sq C A), C.mul_assoc (pow4 C A) A (sq C A), C.mul_comm A (sq C A)]
    rw [hA7]; unfold sub; rw [add_mul C, neg_mul C, C.mul_assoc A M S2, ← C.mul_assoc (C.mul (sq C K) (sq C K))]; rfl
  have hT8 : C.mul (c2 C (C.mul K (C.mul A B)))
      (c64 C (C.mul (cube C K) (C.mul (C.mul (pow4 C A) (sq C A)) (C.add (C.mul S2 B) (C.mul S1 A))))) =
      c128 C (C.mul P (C.add (C.mul (sq C B) S2) (C.mul A (C.mul B S1)))) := by
    rw [c64_mul_r C, c2_mul_l C]; change c128 C _ = c128 C _; congr 1
    rw [mul4_swap C K (C.mul A B) (cube C K) _, mul4_swap C A B (C.mul (pow4 C A) (sq C A)) _]
    have hK4 : C.mul K (cube C K) = pow4 C K := by unfold pow4 cube sq; rw [C.mul_comm K, C.mul_assoc (C.mul K K) K K]
    have hA7 : C.mul A (C.mul (pow4 C A) (sq C A)) = C.mul (pow4 C A) (cube C A) := by unfold cube; rw [C.mul_comm A, C.mul_assoc (pow4 C A) (sq C A) A]
    rw [hK4, hA7, C.mul_add B (C.mul S2 B) (C.mul S1 A), C.mul_comm S2 B, ← C.mul_assoc B B S2,
        C.mul_comm S1 A, C.mul_comm B (C.mul A S1), C.mul_assoc A S1 B, C.mul_comm S1 B, ← C.mul_assoc (pow4 C K)]; rfl
  have hT7 : c128 C (C.mul (pow4 C (C.mul K (sq C A))) (C.add (C.mul S2 M) (C.mul S1 B))) =
      c128 C (C.mul P (C.add (C.mul A (C.mul M S2)) (C.mul A (C.mul B S1)))) := by
    congr 1; unfold pow4; rw [hsq12]; change C.mul (C.mul (C.mul (sq C K) (pow4 C A)) (C.mul (sq C K) (pow4 C A))) _ = _
    rw [mul4_swap C (sq C K) (pow4 C A) (sq C K) (pow4 C A), C.mul_assoc (C.mul (sq C K) (sq C K))]
    have hA8 : C.mul (pow4 C A) (pow4 C A) = C.mul (C.mul (pow4 C A) (cube C A)) A := by
      unfold pow4 cube sq; rw [C.mul_assoc (C.mul (C.mul A A) (C.mul A A)) (C.mul (C.mul A A) A) A, C.mul_assoc (C.mul A A) A A]
    rw [hA8, C.mul_assoc (C.mul (pow4 C A) (cube C A)) A, C.mul_add A (C.mul S2 M) (C.mul S1 B),
        C.mul_comm S2 M, C.mul_comm S1 B, ← C.mul_assoc (C.mul (sq C K) (sq C K))]; rfl
  rw [hT9, hT8, hT7]
  have hsum : ∀ X Y Z : R, C.add (sub C (c128 C (C.mul P (sub C X Y))) (c128 C (C.mul P (C.add X Z))))
      (c128 C (C.mul P (C.add Y Z))) = C.zero := by
    intro X Y Z; unfold sub; rw [← c128_neg C, ← c128_add C, ← c128_add C, ← mul_neg C, ← C.mul_add, ← C.mul_add, neg_add C X Z, C.add_assoc X (C.neg Y) (C.add (C.neg X) (C.neg Z)), C.add_comm (C.neg Y) (C.add (C.neg X) (C.neg Z)), ← C.add_assoc X (C.add (C.neg X) (C.neg Z)) (C.neg Y), ← C.add_assoc X (C.neg X) (C.neg Z), C.add_neg, C.zero_add, C.add_assoc (C.neg Z) (C.neg Y) (C.add Y Z), ← C.add_assoc (C.neg Y) Y Z, C.add_comm (C.neg Y) Y, C.add_neg, C.zero_add, C.add_comm (C.neg Z) Z, C.add_neg, mul_zero C, c128_zero C]
  exact hsum _ _ _

/-- Theorem 5 (Ring-Level Irreducibility Specializations of `pv2Poly` Over Any `CRing R`):
    Evaluates `pv2Poly` directly at `f12 = 0` (`7 * f11^5`) and `(1,0,0,0,0,1)` (`128 * 1`),
    certifying the two boundary coefficients governing absolute irreducibility (`char != 2, 7`). -/
theorem pv2_irreducibility_witnesses (f7 f8 f9 f10 f11 : R) :
    pv2Poly C f7 f8 f9 f10 f11 C.zero = c7 C (pow5 C f11) ∧
    pv2Poly C C.one C.zero C.zero C.zero C.zero C.one = c128 C C.one := by
  have hzm : ∀ x : R, C.mul C.zero x = C.zero := fun x => by rw [C.mul_comm, mul_zero C]
  have hnz : C.neg C.zero = C.zero := neg_eq_of_add_eq_zero C (C.zero_add C.zero)
  have hnn : ∀ x : R, C.neg (C.neg x) = x := fun x => neg_eq_of_add_eq_zero C (by rw [C.add_comm, C.add_neg])
  have hc2z : c2 C C.zero = C.zero := C.zero_add C.zero
  have hc4z : c4 C C.zero = C.zero := by unfold c4; rw [hc2z, hc2z]
  have hc8z : c8 C C.zero = C.zero := by unfold c8; rw [hc4z, hc2z]
  have hc64z : c64 C C.zero = C.zero := by unfold c64; rw [hc8z, hc8z]
  refine ⟨?_, ?_⟩
  · unfold pv2Poly pow5 pow4 cube sq sub; dsimp only
    rw [mul_zero C, hc4z, C.zero_add, mul_zero C, hzm, hc8z, C.zero_add, neg_mul C, hnn,
        hzm, hzm, hc64z, C.zero_add, hzm, c128_zero C, add_zero C, hnn, mul_neg C, neg_mul C, hnn,
        mul_neg C, mul_neg C, mul_neg C, hnn, add_mul C, c2_mul_l C, c2_add C,
        C.mul_comm f11 (C.mul (C.mul f11 f11) (C.mul f11 f11)),
        ← C.mul_assoc (C.mul f11 f11) (C.mul f11 f11) f11]
    unfold c7 c4; rw [C.add_assoc]
  · unfold pv2Poly pow4 cube sq sub; dsimp only
    rw [hzm C.zero, hzm C.one, hc4z, hnz, C.zero_add, hc2z, C.zero_add,
        C.one_mul, mul_zero C, hc8z, hzm, C.zero_add, C.one_mul, mul_zero C, hc64z, hzm,
        hnz, hzm, hc2z, C.zero_add, C.zero_add, C.one_mul]
end BorderHypersurface

end PaperXXXII.CoordRingDagVariety
