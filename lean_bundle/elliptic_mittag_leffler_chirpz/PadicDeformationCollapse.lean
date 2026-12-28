/-
Paper XXXII, Leaf 5: Non-Canonical p-Adic Curve Deformation Rank-3 Collapse,
First-Order Dual-Number Deformation Closure, and Canonical CM Frobenius Rigidity.
Zero explicit imports (implicit `Init` only), literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXXII.PadicDeformationCollapse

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

section DualDeform
variable {R : Type} (C : CRing R)

private theorem add_zero (x : R) : C.add x C.zero = x := by rw [C.add_comm, C.zero_add]
private theorem mul_one (x : R) : C.mul x C.one = x := by rw [C.mul_comm, C.one_mul]
private theorem add_mul (x y z : R) : C.mul (C.add x y) z = C.add (C.mul x z) (C.mul y z) := by
  rw [C.mul_comm, C.mul_add, C.mul_comm z x, C.mul_comm z y]
private theorem mul_zero (x : R) : C.mul x C.zero = C.zero := by
  have h1 : C.add (C.mul x C.zero) (C.mul x C.zero) = C.mul x C.zero := by rw [← C.mul_add, C.zero_add]
  have h2 := congrArg (fun t => C.add t (C.neg (C.mul x C.zero))) h1
  rw [C.add_assoc, C.add_neg, add_zero C] at h2; exact h2
private theorem zero_mul (x : R) : C.mul C.zero x = C.zero := by rw [C.mul_comm, mul_zero C]
private theorem neg_eq_of_add_eq_zero {x y : R} (h : C.add x y = C.zero) : C.neg x = y := by
  have h1 := congrArg (fun t => C.add (C.neg x) t) h
  rw [← C.add_assoc, C.add_comm (C.neg x) x, C.add_neg, C.zero_add, add_zero C] at h1; exact h1.symm
private theorem mul_neg (x y : R) : C.mul x (C.neg y) = C.neg (C.mul x y) := by
  apply (neg_eq_of_add_eq_zero C ?_).symm; rw [← C.mul_add, C.add_neg, mul_zero C]
private theorem neg_mul (x y : R) : C.mul (C.neg x) y = C.neg (C.mul x y) := by
  rw [C.mul_comm, mul_neg C, C.mul_comm]
private theorem add4_swap (w1 w2 z1 z2 : R) :
    C.add (C.add w1 w2) (C.add z1 z2) = C.add (C.add w1 z1) (C.add w2 z2) := by
  rw [C.add_assoc w1 w2 (C.add z1 z2), ← C.add_assoc w2 z1 z2, C.add_comm w2 z1,
      C.add_assoc z1 w2 z2, ← C.add_assoc w1 z1 (C.add w2 z2)]

/-- First-order 2-parameter `Z / p^2 Z` deformation jet `u0 + p * (u1 + a1 * ua + b1 * ub)`. -/
structure DefJet (R : Type) where
  u0 : R
  u1 : R
  ua : R
  ub : R

/-- First-order truncation evaluator modulo `p^2` (where `p^2 = 0` in the dual fiber). -/
def evalModP2 (p a1 b1 : R) (x : DefJet R) : R :=
  C.add x.u0 (C.mul p (C.add (C.add x.u1 (C.mul a1 x.ua)) (C.mul b1 x.ub)))

def jetAdd (x y : DefJet R) : DefJet R :=
  ⟨C.add x.u0 y.u0, C.add x.u1 y.u1, C.add x.ua y.ua, C.add x.ub y.ub⟩

def jetNeg (x : DefJet R) : DefJet R :=
  ⟨C.neg x.u0, C.neg x.u1, C.neg x.ua, C.neg x.ub⟩

def jetMul (x y : DefJet R) : DefJet R :=
  ⟨C.mul x.u0 y.u0,
   C.add (C.mul x.u0 y.u1) (C.mul x.u1 y.u0),
   C.add (C.mul x.u0 y.ua) (C.mul x.ua y.u0),
   C.add (C.mul x.u0 y.ub) (C.mul x.ub y.u0)⟩

def jetInv (inv0 : R) (x : DefJet R) : DefJet R :=
  let s := C.neg (C.mul inv0 inv0)
  ⟨inv0, C.mul s x.u1, C.mul s x.ua, C.mul s x.ub⟩

/-- Theorem 1 (Exact Additive Closure of First-Order `(a1, b1)` Deformation Jets):
    Adding two affine-linear `Z/p^2Z` jets yields an affine-linear jet evaluated identically. -/
theorem jet_add_hom (p a1 b1 : R) (x y : DefJet R) :
    evalModP2 C p a1 b1 (jetAdd C x y) =
      C.add (evalModP2 C p a1 b1 x) (evalModP2 C p a1 b1 y) := by
  unfold evalModP2 jetAdd; dsimp only
  rw [C.mul_add a1 x.ua y.ua, C.mul_add b1 x.ub y.ub,
      add4_swap C x.u1 y.u1 (C.mul a1 x.ua) (C.mul a1 y.ua),
      add4_swap C _ _ (C.mul b1 x.ub) (C.mul b1 y.ub),
      C.mul_add p, add4_swap C x.u0 y.u0]

/-- Theorem 2 (Exact Multiplicative Closure Modulo `p^2 = 0` — Affine Linearity Preservation):
    Whenever `p * p = 0` (the first-order `Z / p^2 Z` deformation ring), multiplying any two
    affine-linear jets kills all quadratic `(a1^2, a1*b1, b1^2)` cross-terms identically. -/
theorem jet_mul_hom (p a1 b1 : R) (hp2 : C.mul p p = C.zero) (x y : DefJet R) :
    evalModP2 C p a1 b1 (jetMul C x y) =
      C.mul (evalModP2 C p a1 b1 x) (evalModP2 C p a1 b1 y) := by
  unfold evalModP2 jetMul; dsimp only
  have hR : ∀ dx dy : R,
      C.mul (C.add x.u0 (C.mul p dx)) (C.add y.u0 (C.mul p dy)) =
      C.add (C.mul x.u0 y.u0) (C.mul p (C.add (C.mul x.u0 dy) (C.mul dx y.u0))) := by
    intro dx dy
    rw [add_mul C, C.mul_add x.u0 y.u0 (C.mul p dy), C.mul_add (C.mul p dx) y.u0 (C.mul p dy)]
    have hkill : C.mul (C.mul p dx) (C.mul p dy) = C.zero := by
      rw [C.mul_assoc p dx (C.mul p dy), ← C.mul_assoc dx p dy, C.mul_comm dx p,
          C.mul_assoc p dx dy, ← C.mul_assoc p p (C.mul dx dy), hp2, zero_mul C]
    rw [hkill, add_zero C, C.add_assoc, ← C.mul_assoc x.u0 p dy, C.mul_comm x.u0 p,
        C.mul_assoc p x.u0 dy, C.mul_assoc p dx y.u0, ← C.mul_add p]
  rw [hR _ _]; congr 2
  have hlin : C.add (C.mul x.u0 (C.add (C.add y.u1 (C.mul a1 y.ua)) (C.mul b1 y.ub)))
      (C.mul (C.add (C.add x.u1 (C.mul a1 x.ua)) (C.mul b1 x.ub)) y.u0) =
      C.add (C.add (C.add (C.mul x.u0 y.u1) (C.mul x.u1 y.u0))
                   (C.mul a1 (C.add (C.mul x.u0 y.ua) (C.mul x.ua y.u0))))
            (C.mul b1 (C.add (C.mul x.u0 y.ub) (C.mul x.ub y.u0))) := by
    rw [C.mul_add x.u0, C.mul_add x.u0, add_mul C, add_mul C, C.mul_add a1, C.mul_add b1,
        ← C.mul_assoc x.u0 a1 y.ua, C.mul_comm x.u0 a1, C.mul_assoc a1 x.u0 y.ua,
        ← C.mul_assoc x.u0 b1 y.ub, C.mul_comm x.u0 b1, C.mul_assoc b1 x.u0 y.ub,
        C.mul_assoc a1 x.ua y.u0, C.mul_assoc b1 x.ub y.u0,
        add4_swap C _ (C.mul b1 (C.mul x.u0 y.ub)),
        add4_swap C (C.mul x.u0 y.u1) (C.mul a1 (C.mul x.u0 y.ua))]
  exact hlin.symm

/-- Theorem 3 (Exact Unit-Inversion Closure Modulo `p^2 = 0`):
    If `inv0 * x.u0 = 1` and `p * p = 0`, then `jetInv inv0 x` is the exact multiplicative inverse
    of `x` in the first-order deformation ring, preserving strict affine-linearity in `(a1, b1)`. -/
theorem jet_inv_exact (p a1 b1 inv0 : R) (hp2 : C.mul p p = C.zero) (x : DefJet R)
    (hinv : C.mul inv0 x.u0 = C.one) :
    C.mul (evalModP2 C p a1 b1 (jetInv C inv0 x)) (evalModP2 C p a1 b1 x) = C.one := by
  rw [← jet_mul_hom C p a1 b1 hp2 (jetInv C inv0 x) x]
  unfold evalModP2 jetMul jetInv; dsimp only
  have hcancel : ∀ v : R, C.add (C.mul inv0 v) (C.mul (C.mul (C.neg (C.mul inv0 inv0)) v) x.u0) = C.zero := by
    intro v
    rw [neg_mul C, neg_mul C, C.mul_assoc (C.mul inv0 inv0) v x.u0, C.mul_comm v x.u0,
        ← C.mul_assoc (C.mul inv0 inv0) x.u0 v, C.mul_assoc inv0 inv0 x.u0, hinv, mul_one C, C.add_neg]
  rw [hinv, hcancel x.u1, hcancel x.ua, hcancel x.ub,
      mul_zero C, mul_zero C, C.zero_add, C.zero_add, mul_zero C, add_zero C]

/-- Theorem 4 (Rank-3 Matrix Factorization of All `W x M` Non-Canonical Curve Deformations):
    For any `W` points `i` and any `M` curve lifts `(a1 j, b1 j)`, every first-order logarithm
    entry `L i j = L0 i + a1 j * Ka i + b1 j * Kb i` factors as a rank-<=3 outer product. -/
theorem padic_deformation_rank3_factorization
    (L0 Ka Kb a1 b1 : Nat -> R) (i j : Nat) :
    C.add (C.add (L0 i) (C.mul (a1 j) (Ka i))) (C.mul (b1 j) (Kb i)) =
      C.add (C.add (C.mul (L0 i) C.one) (C.mul (Ka i) (a1 j))) (C.mul (Kb i) (b1 j)) := by
  rw [mul_one C, C.mul_comm (Ka i) (a1 j), C.mul_comm (Kb i) (b1 j)]

/-- Theorem 5 (Signed CM Frobenius Norm-Trace Discriminant Identity `4*p - t^2 = 3*b^2`):
    Over ANY commutative ring `CRing R` (covering negative `b_pi` such as on `secp256k1`),
    `p = a^2 - a*b + b^2` and `t = 2*a - b` satisfy `t^2 + 3*b^2 = 4*p`. -/
theorem cm_frobenius_discriminant (a b : R) :
    let c2 := fun x => C.add x x
    let c3 := fun x => C.add (c2 x) x
    let c4 := fun x => c2 (c2 x)
    let sub := fun x y => C.add x (C.neg y)
    let t := sub (c2 a) b
    let p := C.add (sub (C.mul a a) (C.mul a b)) (C.mul b b)
    C.add (C.mul t t) (c3 (C.mul b b)) = c4 p := by
  dsimp only
  have hc2a : ∀ x y : R, C.add (C.add x y) (C.add x y) = C.add (C.add x x) (C.add y y) :=
    fun x y => add4_swap C x y x y
  have hnn : ∀ x : R, C.neg (C.neg x) = x := fun x => neg_eq_of_add_eq_zero C (by rw [C.add_comm, C.add_neg])
  have hna : ∀ x y : R, C.neg (C.add x y) = C.add (C.neg x) (C.neg y) := fun x y =>
    neg_eq_of_add_eq_zero C (by rw [C.add_assoc, ← C.add_assoc y (C.neg x), C.add_comm y (C.neg x), C.add_assoc, C.add_neg, add_zero C, C.add_neg])
  have ht2 : C.mul (C.add (C.add a a) (C.neg b)) (C.add (C.add a a) (C.neg b)) =
      C.add (C.add (C.add (C.add (C.mul a a) (C.mul a a)) (C.add (C.mul a a) (C.mul a a)))
                   (C.neg (C.add (C.add (C.mul a b) (C.mul a b)) (C.add (C.mul a b) (C.mul a b)))))
            (C.mul b b) := by
    rw [add_mul C, C.mul_add (C.add a a), C.mul_add (C.neg b), add_mul C, C.mul_add a a a,
        mul_neg C, neg_mul C, neg_mul C, mul_neg C, hnn, add_mul C, C.mul_add b a a, C.mul_comm b a,
        C.add_assoc (C.add (C.add (C.mul a a) (C.mul a a)) (C.add (C.mul a a) (C.mul a a))),
        ← C.add_assoc (C.neg (C.add (C.mul a b) (C.mul a b))),
        ← hna (C.add (C.mul a b) (C.mul a b)) (C.add (C.mul a b) (C.mul a b)),
        ← C.add_assoc]
  rw [ht2, C.add_assoc, C.add_comm (C.mul b b),
      C.add_assoc (C.add (C.mul b b) (C.mul b b)) (C.mul b b) (C.mul b b),
      hna, hna, ← hc2a (C.add (C.mul a a) (C.mul a a)), ← hc2a (C.mul a a),
      ← hc2a (C.add (C.add (C.mul a a) (C.neg (C.mul a b))) (C.add (C.mul a a) (C.neg (C.mul a b)))),
      ← hc2a (C.add (C.mul a a) (C.neg (C.mul a b)))]

end DualDeform

end PaperXXXII.PadicDeformationCollapse
