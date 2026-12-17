/-
  DXRG_Flagship_ZeroAxiom_Core.lean
  =================================
  Zero-import, 100% empty-axiom (`[]`) Lean 4.37.0 kernel verification companion for the
  DX Research Group flagship paper on elliptic doubling towers, summation tensor ranks,
  and formal verification operating-layer controls.

  Every single theorem in this module has literal empty axiom footprint `[]`
  ("does not depend on any axioms": zero `propext`, zero `Classical.choice`,
  zero `Quot.sound`, zero `sorryAx`).

  Verify directly with zero dependencies:
    ~/.elan/bin/lean DXRG_Flagship_ZeroAxiom_Core.lean
-/

namespace DXRGFlagshipCore

/-- Minimal commutative unital ring built with zero external imports. -/
class CRing (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  add_assoc    : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b : R, add a b = add b a
  zero_add     : ∀ a : R, add zero a = a
  add_neg      : ∀ a : R, add a (neg a) = zero
  mul_assoc    : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b : R, mul a b = mul b a
  one_mul      : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type} [CRing R]

infixl:65 " ⊞ " => CRing.add
infixl:70 " ⊠ " => CRing.mul

def sub (a b : R) : R := a ⊞ neg b
infixl:65 " ⊟ " => CRing.sub

def sq (a : R) : R := a ⊠ a
def cube (a : R) : R := (a ⊠ a) ⊠ a

def ofNat : Nat → R
  | 0 => zero
  | n + 1 => ofNat n ⊞ one

theorem add_zero (a : R) : a ⊞ zero = a := by rw [add_comm, zero_add]
theorem mul_one (a : R) : a ⊠ one = a := by rw [mul_comm, one_mul]
theorem neg_add (a : R) : neg a ⊞ a = zero := by rw [add_comm, add_neg]

theorem right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : neg a ⊞ (a ⊞ b) = neg a ⊞ (a ⊞ c) := congrArg (fun t => neg a ⊞ t) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a ⊠ zero = zero := by
  have h : (a ⊠ zero) ⊞ (a ⊠ zero) = (a ⊠ zero) ⊞ zero := by
  { rw [← left_distrib, add_zero, add_zero] }
  exact add_left_cancel h

theorem zero_mul (a : R) : zero ⊠ a = zero := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : a ⊠ neg b = neg (a ⊠ b) := by
  have h : (a ⊠ b) ⊞ (a ⊠ neg b) = (a ⊠ b) ⊞ neg (a ⊠ b) := by
    rw [← left_distrib, add_neg, mul_zero, add_neg]
  exact add_left_cancel h

theorem neg_mul (a b : R) : neg a ⊠ b = neg (a ⊠ b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : R) : neg (neg a) = a := by
  have h : neg a ⊞ neg (neg a) = neg a ⊞ a := by rw [add_neg, neg_add]
  exact add_left_cancel h

theorem neg_add_rev (a b : R) : neg (a ⊞ b) = neg a ⊞ neg b := by
  have h : (a ⊞ b) ⊞ neg (a ⊞ b) = (a ⊞ b) ⊞ (neg a ⊞ neg b) := by
    rw [add_neg, add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
        add_assoc (neg a) b (neg b), add_neg, add_zero, add_neg]
  exact add_left_cancel h

/-- Cyclotomic factorization `(beta - 1) * (beta^2 + beta + 1) = beta^3 - 1` over any CRing. -/
theorem cube_minus_one_factor (beta : R) :
    (beta ⊟ one) ⊠ ((sq beta ⊞ beta) ⊞ one) = cube beta ⊟ one := by
  unfold sub sq cube
  rw [right_distrib, left_distrib beta, left_distrib beta,
      left_distrib (neg one), left_distrib (neg one),
      neg_mul, neg_mul, neg_mul, one_mul, one_mul, one_mul, mul_one]
  have h1 : (((beta ⊠ (beta ⊠ beta)) ⊞ (beta ⊠ beta)) ⊞ beta) ⊞
            (((neg (beta ⊠ beta)) ⊞ neg beta) ⊞ neg one)
          = ((beta ⊠ beta) ⊠ beta) ⊞
            ((((beta ⊠ beta) ⊞ beta) ⊞ (neg (beta ⊠ beta) ⊞ neg beta)) ⊞ neg one) := by
    rw [mul_comm beta (beta ⊠ beta),
        add_assoc ((beta ⊠ beta) ⊠ beta) (beta ⊠ beta) beta,
        add_assoc (((beta ⊠ beta) ⊠ beta)) ((beta ⊠ beta) ⊞ beta)
          (((neg (beta ⊠ beta)) ⊞ neg beta) ⊞ neg one),
        ← add_assoc ((beta ⊠ beta) ⊞ beta) (neg (beta ⊠ beta) ⊞ neg beta) (neg one)]
  rw [h1, ← neg_add_rev (beta ⊠ beta) beta, add_neg, zero_add]

theorem beta_cubed_eq_one_of_cyclotomic (beta : R)
    (hBeta : (sq beta ⊞ beta) ⊞ one = zero) :
    cube beta = one := by
  have h1 := cube_minus_one_factor beta
  rw [hBeta, mul_zero] at h1
  unfold sub at h1
  have h2 : (cube beta ⊞ neg one) ⊞ one = zero ⊞ one := congrArg (fun t => t ⊞ one) h1.symm
  rw [add_assoc, neg_add, add_zero, zero_add] at h2
  exact h2

/-- Repaired, genuinely non-vacuous universal CRing proof of mu_3-twist invariance of the
    j = 0 Aronhold form `J(xA, yA, xB, yB, xC, yC) = yA*yB + yB*yC + yC*yA - 3*xA*xB*xC - 3*b`
    (replacing the vacuous `beta : Int` quantification flagged by our operating-layer audit). -/
def aronholdJ (b xA yA xB yB xC yC : R) : R :=
  (((yA ⊠ yB) ⊞ (yB ⊠ yC)) ⊞ (yC ⊠ yA))
  ⊟ (ofNat 3 ⊠ ((xA ⊠ xB) ⊠ xC))
  ⊟ (ofNat 3 ⊠ b)

theorem aronhold_mu3_twist_invariance_cring (beta b xA yA xB yB xC yC : R)
    (hBeta : (sq beta ⊞ beta) ⊞ one = zero) :
    aronholdJ b (beta ⊠ xA) yA (sq beta ⊠ xB) yB xC yC =
      aronholdJ b xA yA xB yB xC yC := by
  have hc : cube beta = one := beta_cubed_eq_one_of_cyclotomic beta hBeta
  have hprod : ((beta ⊠ xA) ⊠ (sq beta ⊠ xB)) ⊠ xC = (xA ⊠ xB) ⊠ xC := by
    unfold sq
    rw [mul_assoc beta xA ((beta ⊠ beta) ⊠ xB),
        ← mul_assoc xA (beta ⊠ beta) xB,
        mul_comm xA (beta ⊠ beta),
        mul_assoc (beta ⊠ beta) xA xB,
        ← mul_assoc beta (beta ⊠ beta) (xA ⊠ xB),
        mul_comm beta (beta ⊠ beta)]
    change (cube beta ⊠ (xA ⊠ xB)) ⊠ xC = (xA ⊠ xB) ⊠ xC
    rw [hc, one_mul]
  unfold aronholdJ
  rw [hprod]

end CRing

/-- Constructive 7-element commutative ring `F7` (Z/7Z) as an inductive type (`[]` axioms). -/
inductive F7 where
  | f0 | f1 | f2 | f3 | f4 | f5 | f6

def f7ToNat : F7 → Nat
  | .f0 => 0 | .f1 => 1 | .f2 => 2 | .f3 => 3 | .f4 => 4 | .f5 => 5 | .f6 => 6

def f7OfNat (n : Nat) : F7 :=
  match n % 7 with
  | 0 => .f0 | 1 => .f1 | 2 => .f2 | 3 => .f3 | 4 => .f4 | 5 => .f5 | _ => .f6

def f7Add (a b : F7) : F7 := f7OfNat (f7ToNat a + f7ToNat b)
def f7Neg (a : F7) : F7 := f7OfNat (7 - f7ToNat a)
def f7Mul (a b : F7) : F7 := f7OfNat (f7ToNat a * f7ToNat b)

instance : CRing F7 where
  zero := .f0
  one  := .f1
  add  := f7Add
  neg  := f7Neg
  mul  := f7Mul
  add_assoc    := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm     := fun a b   => by cases a <;> cases b <;> rfl
  zero_add     := fun a     => by cases a <;> rfl
  add_neg      := fun a     => by cases a <;> rfl
  mul_assoc    := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm     := fun a b   => by cases a <;> cases b <;> rfl
  one_mul      := fun a     => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

/-- Machine-checked proof (`[]` axioms) that the `CRing` cyclotomic hypothesis is NON-VACUOUS:
    on `F7`, `beta = f2` satisfies `beta ≠ 1` and `beta^2 + beta + 1 = 0`. -/
theorem aronhold_cyclotomic_hypothesis_nonvacuous :
    ∃ (beta : F7), beta ≠ CRing.one ∧
      CRing.add (CRing.add (CRing.sq beta) beta) CRing.one = CRing.zero :=
  ⟨.f2, fun h => F7.noConfusion h, rfl⟩

/-- Pure structural `Nat` recursion helpers (`[]` axioms, avoiding `propext`-dependent std lemmas). -/
theorem nat_mul_comm_3_4 : ∀ x : Nat, 3 * (4 * x) = 4 * (3 * x)
  | 0 => rfl
  | x + 1 => congrArg (fun t => t + 12) (nat_mul_comm_3_4 x)

theorem nat_mul_comm_5_16 : ∀ x : Nat, 5 * (16 * x) = 16 * (5 * x)
  | 0 => rfl
  | x + 1 => congrArg (fun t => t + 80) (nat_mul_comm_5_16 x)

theorem nat_mul4_mul4 : ∀ x : Nat, 16 * x = 4 * (4 * x)
  | 0 => rfl
  | x + 1 => congrArg (fun t => t + 16) (nat_mul4_mul4 x)

theorem nat_mul16_add1 : ∀ x : Nat, 16 * (x + 1) = (16 * x + 1) + 15
  | 0 => rfl
  | x + 1 => congrArg (fun t => t + 16) (nat_mul16_add1 x)

theorem nat_add15_cancel {a b : Nat} (h : a + 15 = b + 15) : a = b :=
  have h1 : ∀ {u v : Nat}, Nat.succ u = Nat.succ v → u = v := fun hp => Nat.noConfusion hp id
  h1 (h1 (h1 (h1 (h1 (h1 (h1 (h1 (h1 (h1 (h1 (h1 (h1 (h1 (h1 h))))))))))))))

theorem nat_five_mul_16_sub3 : ∀ y : Nat, 5 * (16 * (y + 1) - 3) + 15 = 16 * (5 * (y + 1))
  | 0 => rfl
  | y + 1 => congrArg (fun t => t + 80) (nat_five_mul_16_sub3 y)

def pow4 : Nat → Nat
  | 0 => 1
  | n + 1 => 4 * pow4 n

/-- Pole-degree spectrum endpoint algebraic recurrences (`[]` axioms):
    `poleMax w` satisfies `3 * poleMax w + 1 = 4^w`,
    `poleMinEven k` satisfies `5 * poleMinEven k + 1 = 4^(2k)`, and
    `poleMinOdd k` satisfies `5 * poleMinOdd k = 4^(2k+1) + 1`. -/
def poleMax : Nat → Nat
  | 0 => 0
  | w + 1 => 4 * poleMax w + 1

def poleMinEven : Nat → Nat
  | 0 => 0
  | k + 1 => 16 * poleMinEven k + 3

def poleMinOdd : Nat → Nat
  | 0 => 1
  | k + 1 => 16 * poleMinOdd k - 3

theorem pole_max_closed_form : ∀ w : Nat, 3 * poleMax w + 1 = pow4 w
  | 0 => rfl
  | w + 1 =>
    have ih := pole_max_closed_form w
    have h1 : 3 * (4 * poleMax w + 1) + 1 = 4 * (3 * poleMax w + 1) :=
      congrArg (fun t => t + 4) (nat_mul_comm_3_4 (poleMax w))
    h1.trans (congrArg (fun t => 4 * t) ih)

theorem pow4_double_succ : ∀ k : Nat, 16 * pow4 (2 * k) = pow4 (2 * (k + 1))
  | k => nat_mul4_mul4 (pow4 (2 * k))

theorem pole_min_even_closed_form : ∀ k : Nat, 5 * poleMinEven k + 1 = pow4 (2 * k)
  | 0 => rfl
  | k + 1 =>
    have ih := pole_min_even_closed_form k
    have h1 : 5 * (16 * poleMinEven k + 3) + 1 = 16 * (5 * poleMinEven k + 1) :=
      congrArg (fun t => t + 16) (nat_mul_comm_5_16 (poleMinEven k))
    h1.trans ((congrArg (fun t => 16 * t) ih).trans (pow4_double_succ k))

theorem poleMinOdd_eq_succ : ∀ k : Nat, ∃ y : Nat, poleMinOdd k = y + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 =>
    match poleMinOdd_eq_succ k with
    | ⟨y, hy⟩ =>
      ⟨16 * y + 12, by
        show 16 * poleMinOdd k - 3 = (16 * y + 12) + 1
        rw [hy]
        have hstep : ∀ z : Nat, 16 * (z + 1) - 3 = (16 * z + 12) + 1
          | 0 => rfl
          | z + 1 => rfl
        exact hstep y⟩

theorem pole_min_odd_step_add (k : Nat) :
    5 * (16 * poleMinOdd k - 3) + 15 = 16 * (5 * poleMinOdd k) := by
  match poleMinOdd_eq_succ k with
  | ⟨y, hy⟩ =>
    rw [hy]
    exact nat_five_mul_16_sub3 y

theorem pow4_odd_succ : ∀ k : Nat, 16 * pow4 (2 * k + 1) = pow4 (2 * (k + 1) + 1)
  | k => nat_mul4_mul4 (pow4 (2 * k + 1))

theorem pole_min_odd_closed_form : ∀ k : Nat, 5 * poleMinOdd k = pow4 (2 * k + 1) + 1
  | 0 => rfl
  | k + 1 =>
    have ih := pole_min_odd_closed_form k
    have h1 : 5 * poleMinOdd (k + 1) + 15 = 16 * (5 * poleMinOdd k) :=
      pole_min_odd_step_add k
    have h2 : 16 * (5 * poleMinOdd k) = 16 * (pow4 (2 * k + 1) + 1) :=
      congrArg (fun t => 16 * t) ih
    have h3 : 16 * (pow4 (2 * k + 1) + 1) = (16 * pow4 (2 * k + 1) + 1) + 15 :=
      nat_mul16_add1 (pow4 (2 * k + 1))
    have h4 : (16 * pow4 (2 * k + 1) + 1) + 15 = (pow4 (2 * (k + 1) + 1) + 1) + 15 :=
      congrArg (fun t => (t + 1) + 15) (pow4_odd_succ k)
    nat_add15_cancel (h1.trans (h2.trans (h3.trans h4)))

end DXRGFlagshipCore

#print axioms DXRGFlagshipCore.CRing.aronhold_mu3_twist_invariance_cring
#print axioms DXRGFlagshipCore.aronhold_cyclotomic_hypothesis_nonvacuous
#print axioms DXRGFlagshipCore.pole_max_closed_form
#print axioms DXRGFlagshipCore.pole_min_even_closed_form
#print axioms DXRGFlagshipCore.pole_min_odd_closed_form
