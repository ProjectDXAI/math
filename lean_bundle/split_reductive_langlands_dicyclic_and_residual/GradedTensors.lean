/- The successive E8, E7, E6 and F4 forms. Only the functorial
   identities are formalized here. The concrete structure constants,
   polarizations, dimensions and ranks are tested separately. -/
set_option autoImplicit false
namespace GradedTensors

variable {L K : Type}

-- Projection means coefficient at the highest root. The vector lo
-- is the opposite root vector. The E7 action fixes both extremities.
structure Grading (L K : Type) where
  br : L → L → L
  lo : L
  top : L → K
  add : K → K → K

variable (D : Grading L K) (f : L → L)

structure Preserves : Prop where
  bracket : ∀ x y, D.br (f x) (f y) = f (D.br x y)
  low : f D.lo = D.lo
  coeff : ∀ x, D.top (f x) = D.top x

def omega (x y : L) := D.top (D.br x y)

def four (w x y z : L) :=
  D.top (D.br w (D.br x (D.br y (D.br z D.lo))))

theorem omega_law (p : Preserves D f) (x y : L) :
    omega D (f x) (f y) = omega D x y := by
  unfold omega
  rw [p.bracket,p.coeff]

theorem four_law (p : Preserves D f) (w x y z : L) :
    four D (f w) (f x) (f y) (f z) = four D w x y z := by
  have t : D.br (f z) D.lo = f (D.br z D.lo) := by
    have e := p.bracket z D.lo
    rw [p.low] at e
    exact e
  unfold four
  rw [t,p.bracket,p.bracket,p.bracket,p.coeff]

-- Coefficient of t in the quartic on x+t*a. This definition
-- takes all four ordered placements before diagonal evaluation.
def cubic (a x y z : L) :=
  D.add (D.add (four D a x y z) (four D x a y z))
        (D.add (four D x y a z) (four D x y z a))

theorem cubic_law (p : Preserves D f) (a : L) (fixed : f a = a)
    (x y z : L) : cubic D a (f x) (f y) (f z) = cubic D a x y z := by
  have t : cubic D (f a) (f x) (f y) (f z) = cubic D a x y z := by
    unfold cubic
    rw [four_law D f p,four_law D f p,four_law D f p,four_law D f p]
  rw [fixed] at t
  exact t

-- Trace and mixed Hessian of the cubic at a fixed unit e. Constant
-- normalization factors are allowed in the supplied scalar operations.
def trace (c : L → L → L → K) (e x : L) :=
  D.add (D.add (c x e e) (c e x e)) (c e e x)

def hessian (c : L → L → L → K) (e x y : L) :=
  D.add (D.add (c x y e) (c y x e))
    (D.add (D.add (c x e y) (c y e x)) (D.add (c e x y) (c e y x)))

variable (c : L → L → L → K) (e : L)

theorem trace_law (p : ∀ x y z, c (f x) (f y) (f z) = c x y z) (unit : f e = e)
    (x : L) : trace D c e (f x) = trace D c e x := by
  have t : trace D c (f e) (f x) = trace D c e x := by
    unfold trace
    rw [p,p,p]
  rw [unit] at t
  exact t

theorem trace_free (p : ∀ x y z, c (f x) (f y) (f z) = c x y z) (unit : f e = e)
    (x : L) (zero : K) : trace D c e (f x) = zero ↔ trace D c e x = zero := by
  rw [trace_law D f c e p unit]

theorem hessian_law (p : ∀ x y z, c (f x) (f y) (f z) = c x y z) (unit : f e = e)
    (x y : L) : hessian D c e (f x) (f y) = hessian D c e x y := by
  have t : hessian D c (f e) (f x) (f y) = hessian D c e x y := by
    unfold hessian
    rw [p,p,p,p,p,p]
  rw [unit] at t
  exact t

def albert (mul sub : K → K → K) (x y : L) :=
  sub (mul (trace D c e x) (trace D c e y)) (hessian D c e x y)

theorem albert_law (p : ∀ x y z, c (f x) (f y) (f z) = c x y z) (unit : f e = e)
    (mul sub : K → K → K) (x y : L) :
    albert D c e mul sub (f x) (f y) = albert D c e mul sub x y := by
  unfold albert
  rw [trace_law D f c e p unit, trace_law D f c e p unit,hessian_law D f c e p unit]

end GradedTensors
