/- The two-leg trace is independent of the dual frame. The scalar
   summation proof uses finite lists, with no quotient construction.
   For applications take K a field, L the Lie algebra, E = End(V). -/
set_option autoImplicit false
namespace TwoLeg

structure Scalars (K : Type) where
  z : K
  add : K → K → K
  mul : K → K → K
  zl : ∀ x, add z x = x
  zr : ∀ x, add x z = x
  exchange : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)

variable {I J K L E : Type}

def total (s : Scalars K) (v : I → K) : List I → K
  | [] => s.z
  | i :: is => s.add (v i) (total s v is)

theorem total_ext (s : Scalars K) (t : List I) {f g : I → K}
    (h : ∀ i, f i = g i) : total s f t = total s g t := by
  induction t with
  | nil => rfl
  | cons i is ih => exact (congrArg (fun x => s.add x (total s f is)) (h i)).trans (congrArg (s.add (g i)) ih)

theorem total_add (s : Scalars K) (t : List I) (f g : I → K) :
    total s (fun i => s.add (f i) (g i)) t = s.add (total s f t) (total s g t) := by
  induction t with
  | nil => exact (s.zl _).symm
  | cons i is ih =>
    exact (congrArg (s.add (s.add (f i) (g i))) ih).trans (s.exchange ..)

theorem total_zero (s : Scalars K) (t : List I) :
    total s (fun _ => s.z) t = s.z := by
  induction t with
  | nil => rfl
  | cons _ _ ih => exact (s.zl _).trans ih

theorem swap_sums (s : Scalars K) (t : List I) (u : List J) (m : I → J → K) :
    total s (fun i => total s (m i) u) t =
    total s (fun j => total s (fun i => m i j) t) u := by
  induction t with
  | nil => exact (total_zero s u).symm
  | cons i is ih =>
    exact (congrArg (s.add (total s (m i) u)) ih).trans
      (total_add s u (m i) (fun j => total s (fun v => m v j) is)).symm

-- The expansion laws are the two dual-basis identities for linear tests.
structure Dual (s : Scalars K) (pair : L → L → K) (lin : (L → K) → Prop) (I : Type) where
  indices : List I
  b : I → L
  d : I → L
  left : ∀ f, lin f → ∀ x,
    f x = total s (fun i => s.mul (pair x (d i)) (f (b i))) indices
  right : ∀ f, lin f → ∀ x,
    f x = total s (fun i => s.mul (pair (b i) x) (f (d i))) indices

variable {s : Scalars K} {pair : L → L → K} {lin : (L → K) → Prop}

def contract (B : Dual s pair lin I) (f : L → L → K) : K :=
  total s (fun i => f (B.b i) (B.d i)) B.indices

-- An isometry U moves the second frame to a dual frame in the firs
-- space. The two expansions below give the same double sum.
theorem contract_transport (B : Dual s pair lin I) (C : Dual s pair lin J)
    (f g : L → L → K) (U V : L → L)
    (adj : ∀ x y, pair x (V y) = pair (U x) y)
    (onto : ∀ y, U (V y) = y)
    (left : ∀ y, lin (fun x => f x y))
    (right : ∀ x, lin (fun y => f x (U y)))
    (same : ∀ x y, f (U x) (U y) = g x y) :
    contract B f = contract C g := by
  let m := fun i j => s.mul (pair (U (C.b j)) (B.d i)) (f (B.b i) (U (C.d j)))
  refine Eq.trans (b := total s (fun i => total s (m i) C.indices) B.indices)
    (total_ext _ _ ?_) ((swap_sums s _ _ m).trans (total_ext _ _ ?_))
  · intro i
    have pull := C.right _ (right (B.b i)) (V (B.d i))
    rw [onto] at pull
    refine pull.trans (total_ext _ _ ?_)
    intro j
    exact congrArg (fun a => s.mul a (f (B.b i) (U (C.d j)))) (adj _ _)
  · intro j
    exact (B.left _ (left (U (C.d j))) (U (C.b j))).symm.trans (same _ _)

structure Matrices (E K : Type) where
  one : E
  mul : E → E → E
  tr : E → K
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left : ∀ a, mul one a = a
  right : ∀ a, mul a one = a
  cyclic : ∀ a b, tr (mul a b) = tr (mul b a)

variable (M : Matrices E K)

def Crosses (z a b : E) : Prop := M.mul z a = M.mul b z

theorem crosses_product {z a b c d : E} (p : Crosses M z a b) (q : Crosses M z c d) :
    Crosses M z (M.mul a c) (M.mul b d) := by
  unfold Crosses at *
  rw [← M.assoc, p, M.assoc, q, ← M.assoc]

theorem crossed_trace {z w a b : E} (zw : M.mul z w = M.one) (wz : M.mul w z = M.one)
    (p : Crosses M z a b) : M.tr b = M.tr a := by
  unfold Crosses at p
  calc
    M.tr b = M.tr (M.mul (M.mul z a) w) := by rw [p, M.assoc, zw, M.right]
    _ = M.tr (M.mul w (M.mul z a)) := M.cyclic ..
    _ = M.tr a := by rw [← M.assoc, wz, M.left]

-- A is the adjoint action of the first argument, t the action of
-- the second argument. D is the differential on the marked module.
def kernel (D : L → E) (A : L → L) (t : E) (x y : L) : K :=
  M.tr (M.mul (D y) (M.mul (D (A x)) t))

theorem excursion_invariant (B : Dual s pair lin I) (C : Dual s pair lin J)
    (D : L → E) (A A' U V : L → L) (t t' z w : E)
    (adj : ∀ x y, pair x (V y) = pair (U x) y)
    (onto : ∀ y, U (V y) = y)
    (left : ∀ y, lin (fun x => kernel M D A' t' x y))
    (right : ∀ x, lin (fun y => kernel M D A' t' x (U y)))
    (zw : M.mul z w = M.one) (wz : M.mul w z = M.one)
    (action : ∀ x, Crosses M z (D x) (D (U x)))
    (legOne : ∀ x, A' (U x) = U (A x)) (legTwo : Crosses M z t t') :
    contract B (kernel M D A' t') = contract C (kernel M D A t) := by
  apply contract_transport B C _ _ U V adj onto left right
  intro x y
  unfold kernel
  rw [legOne]
  exact crossed_trace M zw wz
    (crosses_product M (action y) (crosses_product M (action (A x)) legTwo))

end TwoLeg
