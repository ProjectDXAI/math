/- Two characters determine the G2 semisimple class. On the SL3 torus
   let u be the sum of the three coordinates and v the sum of their
   inverses. The seven has trace 1 + u + v. Its exterior square has
   trace 2(u+v) + uv. Swapping u and v is the Weyl inversion. -/
set_option autoImplicit false
namespace Seven

structure RingData (K : Type) where
  zero : K
  one : K
  plus : K → K → K
  sub : K → K → K
  mul : K → K → K
  restore : ∀ a b, plus b (sub a b) = a
  assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c)
  comm : ∀ a b, plus a b = plus b a
  commMul : ∀ a b, mul a b = mul b a
  cancel : ∀ a x y, plus a x = plus a y → x = y
  diff : ∀ a b, sub a b = zero ↔ a = b
  zeroProd : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  dist : ∀ a b c, mul a (plus b c) = plus (mul a b) (mul a c)
  minus : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)

variable {K : Type} (R : RingData K)

def first (x y : K) := R.plus R.one (R.plus x y)
def second (x y : K) :=
  R.plus (R.plus (R.plus x y) (R.plus x y)) (R.mul x y)

theorem trace_pair (x y u v : K)
    (h : first R x y = first R u v) (k : second R x y = second R u v) :
    R.plus x y = R.plus u v ∧ R.mul x y = R.mul u v := by
  have sum := R.cancel R.one _ _ h
  unfold second at k
  rw [sum] at k
  exact ⟨sum,R.cancel _ _ _ k⟩

private theorem sub_balance (a b c d : K)
    (eq : R.plus a d = R.plus c b) : R.sub a b = R.sub c d := by
  apply R.cancel (R.plus d b)
  calc
    R.plus (R.plus d b) (R.sub a b) = R.plus a d := by
      rw [R.assoc, R.restore, R.comm]
    _ = R.plus c b := eq
    _ = R.plus (R.plus d b) (R.sub c d) := by
      rw [R.comm d b, R.assoc, R.restore, R.comm]

-- Compare x(x+y) and x(u+v), then cancel xu. This avoids division
-- and works when one or both roots vanish or coincide.
theorem alternatives (x y u v : K)
    (h : R.plus x y = R.plus u v) (k : R.mul x y = R.mul u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have s := congrArg (R.mul x) h
  rw [R.dist, R.dist, k] at s
  -- Derive (x-u)(x-v)=0 by cancellation in the additive group.
  have eq : R.plus (R.mul x x) (R.mul u v) =
      R.plus (R.mul x u) (R.mul x v) := s
  have prod : R.mul (R.sub x u) (R.sub x v) = R.zero := by
    rw [R.minus, R.commMul _ x, R.commMul _ v, R.minus, R.minus,
        R.commMul v x, R.commMul v u]
    apply (R.diff _ _).mpr
    exact sub_balance R _ _ _ _ (eq.trans (R.comm _ _))
  cases R.zeroProd _ _ prod with
  | inl a =>
    have f := (R.diff _ _).mp a
    rw [f] at h
    exact .inl ⟨f,R.cancel _ _ _ h⟩
  | inr b =>
    have f := (R.diff _ _).mp b
    rw [f, R.comm u v] at h
    exact .inr ⟨f,R.cancel _ _ _ h⟩

theorem recover (x y u v : K)
    (h : first R x y = first R u v) (k : second R x y = second R u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have z := trace_pair R _ _ _ _ h k
  exact alternatives R x y u v z.1 z.2

-- These seven exponents of the principal PGL2 occur in SL3 pairs
-- (1,2,-3),(-1,-2,3) and 0. The determinant of a scalar on the
-- seven differs from that scalar by the sixth power.
variable {F : Type}
structure Products (F : Type) where
  one : F
  op : F → F → F
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  left : ∀ x, op one x = x

def cube (m : Products F) (x : F) := m.op x (m.op x x)

def seven (m : Products F) (x : F) :=
  m.op x (m.op x (m.op x (m.op x (m.op x (m.op x x)))))

theorem scalar_det (m : Products F) (x : F) (h : cube m x = m.one) :
    seven m x = x := by
  calc
    seven m x = m.op (cube m x) (m.op (cube m x) x) := by
      unfold seven cube
      rw [m.assoc, m.assoc, m.assoc, m.assoc]
    _ = x := by rw [h, m.left, m.left]

theorem determinant_one (m : Products F) (x : F)
    (form : cube m x = m.one) (det : seven m x = m.one) :
    x = m.one :=
  (scalar_det m x form).symm.trans det

end Seven
