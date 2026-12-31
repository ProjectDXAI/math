/- Necessity of the central sign. Finite tests of increasing precision
   model a separating topology. Chebotarev supplies the sequence of
   Frobenius elements, and continuity supplies the eventual equalities.
   The norm factor disappears in both possible residue degrees. -/
set_option autoImplicit false
namespace ArithmeticSign

variable {K Z V F : Type}

def Tail (P : Nat → Prop) : Prop := ∃ a, ∀ n, a ≤ n → P n

theorem meet {P Q : Nat → Prop} (p : Tail P) (q : Tail Q) :
    Tail (fun n => P n ∧ Q n) := by
  obtain ⟨a,h⟩ := p
  obtain ⟨b,k⟩ := q
  exact ⟨a+b,fun n t =>
    ⟨h n (Nat.le_trans (Nat.le_add_right a b) t),
     k n (Nat.le_trans (Nat.le_add_left b a) t)⟩⟩

structure Tests (V F : Type) where
  read : Nat → V → F
  separate : ∀ x y, (∀ j, read j x = read j y) → x = y

def Tends (m : Tests V F) (x : Nat → V) (y : V) : Prop :=
  ∀ j, Tail (fun n => m.read j (x n) = m.read j y)

theorem limits (m : Tests V F) {x y : Nat → V} {a b : V}
    (left : Tends m x a) (right : Tends m y b) (matchTail : Tail (fun i => x i = y i)) :
    a = b := by
  apply m.separate
  intro j
  obtain ⟨n,h⟩ := meet (meet (left j) (right j)) matchTail
  obtain ⟨⟨u,v⟩,e⟩ := h n (Nat.le_refl _)
  exact u.symm.trans ((congrArg (m.read j) e).trans v)

inductive Degree where | one | two

-- At a degree-one place take the square. At a degree-two place
-- sqrt(p²) is already p in the specified algebraic normalization.
def power (sq : K → K) : Degree → K → K
  | .one,x => sq x
  | .two,x => x

def root (p t : K) : Degree → K
  | .one => t
  | .two => p

theorem remove_root (sq : K → K) (p t : K) (ok : sq t = p) (d : Degree) :
    power sq d (root p t d) = p := by
  cases d
  · exact ok
  · rfl

-- x is the trace on the restriction of squared rational Frobenius.
-- fin is the finite character, already raised to the degree adjustment.
theorem sign_test (m : Tests V F) (identity : V) (sq : K → K)
    (x : Nat → V) (finite : Nat → Z) (one : Z) (minus : K)
    (evaluate : Z → K → V) (p t : Nat → K) (d : Nat → Degree)
    (roots : ∀ i, sq (t i) = p i)
    (fromContinuity : Tends m x identity)
    (cyclotomic : Tends m (fun i => evaluate one (p i)) (evaluate one minus))
    (kernel : Tail (fun i => finite i = one))
    (agree : Tail (fun i =>
      x i = evaluate (finite i) (power sq (d i) (root (p i) (t i) (d i))))) :
    identity = evaluate one minus := by
  apply limits m fromContinuity cyclotomic
  obtain ⟨n,h⟩ := meet kernel agree
  refine ⟨n,fun i hi => ?_⟩
  obtain ⟨a,b⟩ := h i hi
  rw [b, remove_root sq (p i) (t i) (roots i) (d i), a]

-- Descent of an expression on the two-element fibers of squaring.
structure SquareFiber (K : Type) where
  sq : K → K
  neg : K → K
  chooseRoot : K → K
  ok : ∀ x, sq (chooseRoot x) = x
  neg_sq : ∀ x, sq (neg x) = sq x
  fibers : ∀ x y, sq x = sq y → x = y ∨ x = neg y

theorem square_descent (s : SquareFiber K) (g : K → V) :
    (∃ f : K → V, ∀ t, f (s.sq t) = g t) ↔ ∀ t, g (s.neg t) = g t := by
  constructor
  · rintro ⟨f,h⟩ t
    exact (h _).symm.trans ((congrArg f (s.neg_sq t)).trans (h t))
  · intro good
    refine ⟨fun x => g (s.chooseRoot x),fun t => ?_⟩
    cases s.fibers _ t (s.ok (s.sq t)) with
    | inl h => exact congrArg g h
    | inr h => exact (congrArg g h).trans (good t)

theorem multiplicative (s : SquareFiber K) (a : K → K → K) (b : V → V → V)
    (sq_mul : ∀ t u, s.sq (a t u) = a (s.sq t) (s.sq u))
    (f g : K → V) (lift : ∀ t, f (s.sq t) = g t)
    (mul : ∀ t u, g (a t u) = b (g t) (g u)) (x y : K) :
    f (a x y) = b (f x) (f y) := by
  have h (t u : K) : f (a (s.sq t) (s.sq u)) = b (f (s.sq t)) (f (s.sq u)) := by
    rw [← sq_mul, lift, mul, lift, lift]
  have ht := h (s.chooseRoot x) (s.chooseRoot y)
  rw [s.ok, s.ok] at ht
  exact ht

end ArithmeticSign
