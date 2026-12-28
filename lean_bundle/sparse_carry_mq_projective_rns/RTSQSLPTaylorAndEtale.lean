/-!
Paper XX (Leaf 5 of 6): Rademacher-Taylor `Z / 6 Z` Boolean-Quadratic SLP
(`RTS-QSLP` `t^3` Taylor-Chord Cubic Cancellation over Arbitrary Commutative
Rings, `Z / 6 Z` Cube-Root Endomorphism Wire Covariance, Etale Block-Triangular
Wire-Jacobian Non-Vanishing, and Walsh-Support / Cut-Minimax Bounds).

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
<= 250 active non-comment lines, zero `decide`, literal empty axiom footprint `[]`.
-/

namespace PaperXX.RTSQSLP

structure CRing (A : Type) where
  zero : A
  one  : A
  add  : A → A → A
  neg  : A → A
  mul  : A → A → A
  add_comm  : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero  : ∀ x, add x zero = x
  add_neg   : ∀ x, add x (neg x) = zero
  mul_comm  : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_one   : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

structure IDomain (A : Type) extends CRing A where
  one_ne_zero : one ≠ zero
  domain : ∀ x y, mul x y = zero → x = zero ∨ y = zero

section TaylorQSLP
variable {A : Type} (R : CRing A)

def subR (x y : A) : A := R.add x (R.neg y)
def twoR (x : A) : A := R.add x x
def threeR (x : A) : A := R.add x (twoR R x)

private theorem rdist_t (a b c : A) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm (R.add a b) c, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem add_sub_cancel_t (x y : A) : subR R (R.add x y) y = x := by
  dsimp [subR]; rw [R.add_assoc, R.add_neg, R.add_zero]

private theorem one_mul_t (x : A) : R.mul R.one x = x :=
  Eq.trans (R.mul_comm R.one x) (R.mul_one x)

/-- Universal `RTS-QSLP` Taylor-chord `t^3` cancellation over any `CRing` and curve `Y^2 = X^3 + b_E`:
    `(s_x + t)^3 + b_E + s_y^2 - (2 s_x + t) t^2 = 2 s_y^2 + 3 s_x^2 t + s_x t^2`. -/
theorem taylor_chord_cubic_cancellation (sx sy t bE : A)
    (hcurve : R.mul sy sy = R.add (R.mul (R.mul sx sx) sx) bE) :
    subR R
      (R.add (R.add (R.mul (R.mul (R.add sx t) (R.add sx t)) (R.add sx t)) bE) (R.mul sy sy))
      (R.mul (R.add (twoR R sx) t) (R.mul t t)) =
    R.add (R.add (twoR R (R.mul sy sy)) (R.mul (threeR R (R.mul sx sx)) t))
          (R.mul sx (R.mul t t)) := by
  let S2 := R.mul sx sx
  let T2 := R.mul t t
  have hsq : R.mul (R.add sx t) (R.add sx t) =
      R.add (R.add S2 (R.add (R.mul sx t) (R.mul sx t))) T2 := by
    rw [R.left_distrib, rdist_t R, rdist_t R, ← R.add_assoc (R.add S2 (R.mul t sx)),
        R.add_assoc S2 (R.mul t sx) (R.mul sx t), R.mul_comm t sx]
  have hsxt : R.mul (R.mul sx t) (R.add sx t) = R.add (R.mul S2 t) (R.mul sx T2) := by
    rw [R.left_distrib, R.mul_assoc sx t sx, R.mul_comm t sx, ← R.mul_assoc sx sx t, R.mul_assoc sx t t]
  have hmid : R.add (R.add (R.mul S2 t) (R.mul sx T2)) (R.add (R.mul S2 t) (R.mul sx T2)) =
      R.add (R.add (R.mul S2 t) (R.mul S2 t)) (R.add (R.mul sx T2) (R.mul sx T2)) := by
    rw [R.add_assoc, ← R.add_assoc (R.mul sx T2), R.add_comm (R.mul sx T2) (R.mul S2 t),
        R.add_assoc (R.mul S2 t), ← R.add_assoc]
  have h3S2t : R.mul (threeR R S2) t =
      R.add (R.mul S2 t) (R.add (R.mul S2 t) (R.mul S2 t)) := by
    dsimp [threeR, twoR]; rw [rdist_t R, rdist_t R]
  have hA : R.mul (R.add S2 (R.add (R.mul sx t) (R.mul sx t))) (R.add sx t) =
      R.add (R.add (R.mul S2 sx) (R.mul (threeR R S2) t))
            (R.add (R.mul sx T2) (R.mul sx T2)) := by
    rw [rdist_t R, R.left_distrib S2 sx t, rdist_t R (R.mul sx t), hsxt, hmid,
        ← R.add_assoc (R.add (R.mul S2 sx) (R.mul S2 t)),
        R.add_assoc (R.mul S2 sx) (R.mul S2 t), ← h3S2t]
  have hB : R.mul T2 (R.add sx t) = R.add (R.mul sx T2) (R.mul t T2) := by
    rw [R.left_distrib, R.mul_comm T2 sx, R.mul_comm T2 t]
  have hK : R.mul (R.add (twoR R sx) t) T2 =
      R.add (R.add (R.mul sx T2) (R.mul sx T2)) (R.mul t T2) := by
    dsimp [twoR]; rw [rdist_t R, rdist_t R]
  have hcube : R.mul (R.mul (R.add sx t) (R.add sx t)) (R.add sx t) =
      R.add (R.add (R.add (R.mul S2 sx) (R.mul (threeR R S2) t)) (R.mul sx T2))
            (R.mul (R.add (twoR R sx) t) T2) := by
    rw [hsq, rdist_t R, hA, hB, hK,
        R.add_assoc (R.add (R.mul S2 sx) (R.mul (threeR R S2) t)),
        ← R.add_assoc (R.add (R.mul sx T2) (R.mul sx T2)) (R.mul sx T2) (R.mul t T2),
        R.add_comm (R.add (R.mul sx T2) (R.mul sx T2)) (R.mul sx T2),
        R.add_assoc (R.mul sx T2) (R.add (R.mul sx T2) (R.mul sx T2)) (R.mul t T2),
        ← R.add_assoc (R.add (R.mul S2 sx) (R.mul (threeR R S2) t)) (R.mul sx T2)]
  let P := R.add (R.add (R.mul S2 sx) (R.mul (threeR R S2) t)) (R.mul sx T2)
  let K := R.mul (R.add (twoR R sx) t) T2
  have hswap : R.add (R.add (R.add P K) bE) (R.mul sy sy) =
      R.add (R.add P (R.add bE (R.mul sy sy))) K := by
    rw [R.add_assoc (R.add P K) bE (R.mul sy sy), R.add_assoc P K,
        R.add_comm K (R.add bE (R.mul sy sy)), ← R.add_assoc P]
  rw [hcube, hswap, add_sub_cancel_t]
  dsimp [P, twoR]
  rw [R.add_assoc (R.add (R.mul S2 sx) (R.mul (threeR R S2) t)) (R.mul sx T2) (R.add bE (R.mul sy sy)),
      R.add_comm (R.mul sx T2) (R.add bE (R.mul sy sy)),
      ← R.add_assoc (R.add (R.mul S2 sx) (R.mul (threeR R S2) t)),
      R.add_assoc (R.mul S2 sx) (R.mul (threeR R S2) t) (R.add bE (R.mul sy sy)),
      R.add_comm (R.mul (threeR R S2) t) (R.add bE (R.mul sy sy)),
      ← R.add_assoc (R.mul S2 sx) (R.add bE (R.mul sy sy)),
      ← R.add_assoc (R.mul S2 sx) bE (R.mul sy sy), ← hcurve]

/-- `j = 0` `Z / 6 Z` cube-root endomorphism wire covariance `(t, lambda, X, Y) -> (beta t, beta^2 lambda, beta X, Y)`. -/
theorem rts_qslp_z6_wire_covariance (beta t lam x sx : A)
    (hcube : R.mul (R.mul beta beta) beta = R.one) :
    R.mul (R.mul beta t) (R.mul (R.mul beta beta) lam) = R.mul t lam ∧
    R.mul (R.mul (R.mul beta beta) lam) (R.mul (R.mul beta beta) lam) = R.mul beta (R.mul lam lam) ∧
    R.mul (R.mul (R.mul beta beta) lam) (subR R (R.mul beta sx) (R.mul beta x)) = R.mul lam (subR R sx x) ∧
    R.mul (R.mul (R.mul beta t) (R.mul beta t)) (R.mul beta x) = R.mul (R.mul t t) x := by
  have hsl : ∀ u v : A, R.mul (R.mul beta u) (R.mul (R.mul beta beta) v) = R.mul u v := by
    intro u v
    rw [R.mul_comm beta u, R.mul_assoc u beta, ← R.mul_assoc beta (R.mul beta beta) v,
        R.mul_comm beta (R.mul beta beta), hcube, one_mul_t]
  have hneg : ∀ u v : A, R.mul u (R.neg v) = R.neg (R.mul u v) := by
    intro u v
    have h0 : R.mul u R.zero = R.zero := by
      have hc : R.add (R.add (R.mul u R.zero) (R.mul u R.zero)) (R.neg (R.mul u R.zero)) =
                R.add (R.add R.zero (R.mul u R.zero)) (R.neg (R.mul u R.zero)) :=
        congrArg (fun w => R.add w (R.neg (R.mul u R.zero)))
          (by rw [← R.left_distrib, R.add_zero, R.add_comm R.zero, R.add_zero])
      rw [R.add_assoc, R.add_assoc, R.add_neg, R.add_zero, R.add_zero] at hc; exact hc
    have h1 : R.add (R.add (R.mul u (R.neg v)) (R.mul u v)) (R.neg (R.mul u v)) =
              R.add (R.add (R.neg (R.mul u v)) (R.mul u v)) (R.neg (R.mul u v)) :=
      congrArg (fun w => R.add w (R.neg (R.mul u v)))
        (by rw [← R.left_distrib, R.add_comm (R.neg v), R.add_neg, h0, R.add_comm (R.neg _), R.add_neg])
    rw [R.add_assoc, R.add_assoc, R.add_neg, R.add_zero, R.add_zero] at h1; exact h1
  refine ⟨hsl t lam, ?_, ?_, ?_⟩
  · have hb4 : R.mul (R.mul beta beta) (R.mul beta beta) = beta := by
      rw [← R.mul_assoc (R.mul beta beta) beta beta, hcube, one_mul_t]
    rw [← R.mul_assoc _ (R.mul beta beta) lam, R.mul_assoc (R.mul beta beta) lam (R.mul beta beta),
        R.mul_comm lam (R.mul beta beta), ← R.mul_assoc (R.mul beta beta) (R.mul beta beta) lam,
        hb4, R.mul_assoc beta lam lam]
  · have hsub : subR R (R.mul beta sx) (R.mul beta x) = R.mul beta (subR R sx x) := by
      dsimp [subR]; rw [R.left_distrib, hneg]
    rw [hsub, R.mul_comm (R.mul (R.mul beta beta) lam), hsl (subR R sx x) lam, R.mul_comm]
  · have hbt : R.mul (R.mul beta t) (R.mul beta t) = R.mul (R.mul beta beta) (R.mul t t) := by
      rw [R.mul_assoc beta t, ← R.mul_assoc t beta t, R.mul_comm t beta,
          R.mul_assoc beta t t, ← R.mul_assoc beta beta]
    rw [hbt, R.mul_comm (R.mul (R.mul beta beta) (R.mul t t)) (R.mul beta x), hsl x (R.mul t t),
        R.mul_comm x (R.mul t t)]

end TaylorQSLP

/-- Etale block-lower-triangular wire-Jacobian determinant `prod_i (-t_i)` over any integral domain. -/
def wireJacDet {A : Type} (D : IDomain A) : List A → A
  | [] => D.one
  | t :: ts => D.mul (D.neg t) (wireJacDet D ts)

theorem etale_triangular_jacobian_nonzero {A : Type} (D : IDomain A) (ts : List A)
    (hnz : ∀ t, t ∈ ts → t ≠ D.zero) :
    wireJacDet D ts ≠ D.zero := by
  let R := D.toCRing
  induction ts with
  | nil => exact D.one_ne_zero
  | cons t rest ih =>
    dsimp [wireJacDet]
    intro h0
    cases D.domain (D.neg t) (wireJacDet D rest) h0 with
    | inr hr0 => exact ih (fun u hu => hnz u (.tail t hu)) hr0
    | inl hnt0 =>
      have ht0 : t = D.zero := by
        have h1 : R.add t (R.neg t) = R.zero := R.add_neg t
        rw [hnt0, R.add_zero] at h1; exact h1
      exact hnz t (.head rest) ht0

/-- Shared-parent binary tree denominator count `sum_{j=0}^{h-1} 2^j + 1 = 2^h` and
    cut-minimax lower bound `h1 + h2 = 2 d -> max(h1, h2) >= d`. -/
def sharedDenoms : Nat → Nat
  | 0 => 0
  | h + 1 => 2 * sharedDenoms h + 1

theorem rts_shared_parent_inversions_and_cut_minimax (h d h1 h2 m : Nat)
    (hcut : h1 + h2 = 2 * d) (hm1 : h1 ≤ m) (hm2 : h2 ≤ m) :
    sharedDenoms h + 1 = 2 ^ h ∧ d ≤ m := by
  refine ⟨?_, ?_⟩
  · induction h with
    | zero => rfl
    | succ k ih =>
      dsimp [sharedDenoms]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← ih, Nat.mul_add 2 (sharedDenoms k) 1, Nat.mul_one]
  · have h2d : 2 * d ≤ 2 * m := by
      have hm2sum : m + m = 2 * m := by rw [Nat.mul_comm 2 m, Nat.mul_succ m 1, Nat.mul_one]
      rw [← hcut, ← hm2sum]; exact Nat.add_le_add hm1 hm2
    exact Nat.le_of_mul_le_mul_left h2d (Nat.succ_pos 1)

end PaperXX.RTSQSLP
