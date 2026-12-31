/- One coefficient of the normalized right-kernel equation. K is the
   scalar field, V the equation space, H the n coordinates (h,z).
   solve is -L⁻¹. The split inputs are the lower coefficients at the
   nonempty proper ordered splits of the current set. -/
namespace Lift

structure Chart (K V H : Type) where
  sourceZero : V
  stateZero : H
  plus : V → V → V
  add : H → H → H
  scale : K → V → V
  act : K → H → H
  neg : H → H
  base : H → V
  normal : H → V
  direction : V
  height : H → K
  solve : V → H
  assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c)
  preservesAdd : ∀ a b, solve (plus a b) = add (solve a) (solve b)
  preservesScale : ∀ a b, solve (scale a b) = act a (solve b)
  zero : solve sourceZero = stateZero
  injective : ∀ a b, solve a = solve b → a = b
  inverse : ∀ s, solve (plus (base s) (scale (height s) direction)) = neg s
  cancel : ∀ a b, add (neg a) b = stateZero ↔ a = b

variable {K V H : Type} (r : Chart K V H)

def drive : List V → V
  | [] => r.sourceZero
  | v::vs => r.plus v (drive vs)

def load : List (K × H) → V
  | [] => r.sourceZero
  | (z,h)::xs => r.plus (r.scale z (r.normal h)) (load xs)

def singles : List V → H
  | [] => r.stateZero
  | v::vs => r.add (r.solve v) (singles vs)

def pairs : List (K × H) → H
  | [] => r.stateZero
  | (z,h)::xs => r.add (r.act z (r.solve (r.normal h))) (pairs xs)

def residual (s : H) (free : List V) (terms : List (K × H)) : V :=
  r.plus (r.base s) (r.plus (r.scale (r.height s) r.direction)
    (r.plus (drive r free) (load r terms)))

def expansion (free : List V) (terms : List (K × H)) : H :=
  r.add (singles r free) (pairs r terms)

theorem unary (free : List V) : r.solve (drive r free) = singles r free := by
  induction free with
  | nil => exact r.zero
  | cons v vs ih => rw [drive, singles, r.preservesAdd, ih]

theorem binary (terms : List (K × H)) : r.solve (load r terms) = pairs r terms := by
  induction terms with
  | nil => exact r.zero
  | cons u xs ih =>
    obtain ⟨z,h⟩ := u
    rw [load, pairs, r.preservesAdd, r.preservesScale, ih]

theorem kernelStep (s : H) (free : List V) (terms : List (K × H)) :
    residual r s free terms = r.sourceZero ↔ s = expansion r free terms := by
  have key : r.solve (residual r s free terms) = r.add (r.neg s) (expansion r free terms) := by
    unfold residual expansion
    rw [← r.assoc, r.preservesAdd, r.inverse, r.preservesAdd, unary, binary]
  constructor
  · intro h
    apply (r.cancel _ _).mp
    exact key.symm.trans ((congrArg r.solve h).trans r.zero)
  · intro h
    exact r.injective _ _ (key.trans (((r.cancel _ _).mpr h).trans r.zero.symm))

theorem unique (s t : H) (free : List V) (terms : List (K × H))
    (hs : residual r s free terms = r.sourceZero)
    (ht : residual r t free terms = r.sourceZero) : s = t :=
  ((kernelStep r s free terms).mp hs).trans ((kernelStep r t free terms).mp ht).symm

#print axioms unary
#print axioms binary
#print axioms kernelStep
#print axioms unique
end Lift

/- Adjoint identities for both choices of the larger child. A scalar
   height is given by the linear functional h. -/
namespace Duality

structure Ops (K : Type) where
  z : K
  plus : K → K → K
  times : K → K → K
  left : ∀ x, plus z x = x
  mulZero : ∀ x, times x z = z
  commute : ∀ x y, times x y = times y x
  assoc : ∀ a b c, times (times a b) c = times a (times b c)
  dist : ∀ a b c, times a (plus b c) = plus (times a b) (times a c)
  sh : ∀ a b c d, plus (plus a b) (plus c d) = plus (plus a c) (plus b d)

variable {K : Type} (r : Ops K) (n : Nat)
abbrev Vector (K : Type) := Nat → K
abbrev Matrix (K : Type) := Nat → Nat → K

def sum (f : Vector K) : Nat → K
  | 0 => r.z
  | k+1 => r.plus (sum f k) (f k)

def dot (u v : Vector K) := sum r (fun j => r.times (u j) (v j)) n
def scale (c : K) (u : Vector K) : Vector K := fun i => r.times c (u i)
def push (A : Matrix K) (v : Vector K) : Vector K := fun i => dot r n (A i) v
def pull (A : Matrix K) (u : Vector K) : Vector K := fun j => dot r n u (fun i => A i j)

private theorem linear (a : K) (f : Vector K) :
    r.times a (sum r f n) = sum r (fun j => r.times a (f j)) n := by
  induction n with
  | zero => exact r.mulZero _
  | succ k ih =>
    change r.times a (r.plus (sum r f k) (f k)) =
      r.plus (sum r (fun j => r.times a (f j)) k) (r.times a (f k))
    rw [r.dist, ih]

private theorem zeroSum : sum r (fun _ => r.z) n = r.z := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sum, ih, r.left]

private theorem addSum (f g : Vector K) :
    sum r (fun j => r.plus (f j) (g j)) n = r.plus (sum r f n) (sum r g n) := by
  induction n with
  | zero => exact (r.left _).symm
  | succ k ih =>
    change r.plus (sum r (fun j => r.plus (f j) (g j)) k) (r.plus (f k) (g k)) =
      r.plus (r.plus (sum r f k) (f k)) (r.plus (sum r g k) (g k))
    rw [ih, r.sh]

private theorem atSum (f g : Vector K) (e : ∀ j, f j = g j) :
    sum r f n = sum r g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change r.plus (sum r f k) (f k) = r.plus (sum r g k) (g k)
    rw [ih, e k]

private theorem swap (m : Nat) (f : Matrix K) :
    sum r (fun i => sum r (f i) n) m =
    sum r (fun j => sum r (fun i => f i j) m) n := by
  induction m with
  | zero => exact (zeroSum r n).symm
  | succ k ih =>
    change r.plus (sum r (fun i => sum r (f i) n) k) (sum r (f k) n) =
      sum r (fun j => r.plus (sum r (fun i => f i j) k) (f k j)) n
    rw [ih, addSum]

theorem adjoint (u v : Vector K) (A : Matrix K) :
    dot r n u (push r n A v) = dot r n (pull r n A u) v := by
  let f := fun i j => r.times (r.times (u i) (A i j)) (v j)
  apply Eq.trans _ ((swap r n n f).trans _)
  · apply atSum
    intro i
    unfold push dot
    rw [linear]
    apply atSum
    intro j
    exact (r.assoc _ _ _).symm
  · apply atSum
    intro j
    unfold pull dot
    rw [r.commute _ (v j), linear]
    apply atSum
    intro i
    exact r.commute _ _

private theorem outer (c : K) (u v : Vector K) :
    dot r n (scale r c u) v = r.times c (dot r n u v) := by
  unfold dot
  rw [linear]
  apply atSum
  intro j
  exact r.assoc _ _ _

theorem both (u h x y : Vector K) (B : Matrix K) :
    dot r n u (scale r (dot r n h x) (push r n B y)) =
      dot r n (scale r (dot r n u (push r n B y)) h) x ∧
    dot r n u (scale r (dot r n h x) (push r n B y)) =
      dot r n (scale r (dot r n h x) (pull r n B u)) y := by
  have eq : dot r n u (scale r (dot r n h x) (push r n B y)) =
      r.times (dot r n h x) (dot r n u (push r n B y)) := by
    let c := dot r n h x
    let v := push r n B y
    change dot r n u (scale r c v) = r.times c (dot r n u v)
    rw [← outer]
    apply atSum
    intro i
    change r.times (u i) (r.times c (v i)) = r.times (r.times c (u i)) (v i)
    rw [← r.assoc, r.commute (u i) c]
  constructor
  · rw [eq, outer, r.commute]
  · rw [eq, outer, adjoint]

#print axioms adjoint
#print axioms both
end Duality
