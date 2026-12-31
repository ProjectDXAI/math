/- Algebraic step of the cyclic trace comparison. The analytic
   Riesz representation is an input. The cyclic subspace separates
   vectors by pairing with translates of its generating vector.
   The inner product is linear in the second variable. -/
set_option autoImplicit false
namespace TraceCriterion

structure Action (A V K : Type) where
  prod : A → A → A
  star : A → A
  unit : A
  bar : K → K
  mul : K → K → K
  one : K
  zero : K
  distinct : zero ≠ one
  vecZero : V
  scale : K → V → V
  op : A → V → V
  ip : V → V → K
  compose : ∀ a b x, op (prod a b) x = op a (op b x)
  actsOne : ∀ x, op unit x = x
  adj : ∀ a x y, ip (op a x) y = ip x (op (star a) y)
  scalar : ∀ c x y, ip (scale c x) y = mul (bar c) (ip x y)
  rightScalar : ∀ c x y, ip x (scale c y) = mul c (ip x y)
  normOne : ∀ c, mul c one = c
  zeroLeft : ∀ y, ip vecZero y = zero
  zeroRight : ∀ x, ip x vecZero = zero

variable {A V K : Type} (D : Action A V K) (χ : A → K)

structure Character : Prop where
  unit : χ D.unit = D.one
  mul : ∀ a b, χ (D.prod a b) = D.mul (χ a) (χ b)
  star : ∀ a, χ (D.star a) = D.bar (χ a)

def Eigen (v : V) : Prop :=
  v ≠ D.vecZero ∧ ∀ a, D.op a v = D.scale (χ a) v

def Cyclic (u : V) : Prop :=
  ∀ x y, (∀ b, D.ip x (D.op b u) = D.ip y (D.op b u)) → x = y

def Coefficient (u v : V) : Prop := ∀ b, D.ip v (D.op b u) = χ b

theorem nonzero (h : Character D χ) {u v : V} (c : Coefficient D χ u v) :
    v ≠ D.vecZero := by
  intro eq
  have identity := c D.unit
  rw [eq,D.zeroLeft,h.unit] at identity
  exact D.distinct identity

theorem coefficient_yields_eigenvector (h : Character D χ) {u v : V}
    (cyclic : Cyclic D u) (c : Coefficient D χ u v) : Eigen D χ v := by
  refine ⟨nonzero D χ h c,?_⟩
  intro a
  apply cyclic
  intro b
  calc
    _ = D.ip v (D.op (D.star a) (D.op b u)) := D.adj .. 
    _ = D.ip v (D.op (D.prod (D.star a) b) u) := congrArg (D.ip v) (D.compose ..).symm
    _ = χ (D.prod (D.star a) b) := c _
    _ = D.mul (χ (D.star a)) (χ b) := h.mul .. 
    _ = D.ip (D.scale (χ a) v) (D.op b u) := by rw [h.star,D.scalar,c b]

theorem unit_eigenvector_yields_coefficient {v : V} (e : Eigen D χ v)
    (norm : D.ip v v = D.one) : Coefficient D χ v v := by
  intro b
  rw [e.2 b,D.rightScalar,norm,D.normOne]

theorem coefficient_unique {u v w : V} (cyclic : Cyclic D u)
    (c : Coefficient D χ u v) (d : Coefficient D χ u w) : v = w :=
  cyclic v w (fun b => (c b).trans (d b).symm)

-- If a polynomial annihilates the detector but has nonzero value at
-- the proposed point, even the coefficient identity is impossible.
theorem missing_direction {u : V} (a : A) (zero : D.op a u = D.vecZero)
    (seen : χ a ≠ D.zero) : ¬ ∃ v, Coefficient D χ u v := by
  rintro ⟨v,c⟩
  apply seen
  exact (c a).symm.trans ((congrArg (D.ip v) zero).trans (D.zeroRight v))

-- Partial results on separate detectors cannot be substituted for this
-- single detector. The data on both sides are indexed by the same b.
theorem transfer {W : Type} (S : Action A W K) (h : Character D χ)
    (u : V) (cyclic : Cyclic D u) (w : W)
    (source : Eigen S χ w) (norm : S.ip w w = S.one)
    (comparison : ∃ v, ∀ b, D.ip v (D.op b u) = S.ip w (S.op b w)) :
    ∃ v, Eigen D χ v := by
  obtain ⟨v,agree⟩ := comparison
  have c := unit_eigenvector_yields_coefficient S χ source norm
  exact ⟨v,coefficient_yields_eigenvector D χ h cyclic (fun b => (agree b).trans (c b))⟩

end TraceCriterion
