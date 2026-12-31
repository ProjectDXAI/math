/- The two order-four classes in the dicyclic example are assigned
   the same conjugacy class. Equal powers identify a single Lie ideal.
   On this ideal one order-four candidate acts as the identity. -/
set_option autoImplicit false
namespace SharedSquare

variable {V : Type}

def twice (b : V → V) (x : V) := b (b x)
def thrice (a : V → V) (x : V) := a (a (a x))

-- S may be the image of a polynomial in the fixed-subalgebra
-- Casimir. It must be intrinsic to the endomorphism z.
structure Rule (V : Type) where
  inside : (V → V) → V → Prop
  same : ∀ {p q}, (∀ x, p x = q x) → ∀ y, inside p y → inside q y

def Rotation (R : Rule V) (a : V → V) : Prop :=
  (∀ x, R.inside (thrice a) x → R.inside (thrice a) (a x)) ∧
  ∃ x, R.inside (thrice a) x ∧ twice a x ≠ x

def Idle (R : Rule V) (b : V → V) : Prop :=
  ∀ x, R.inside (twice b) x → b x = x

theorem obstruction (R : Rule V) (a b : V → V)
    (shared : ∀ x, thrice a x = twice b x)
    (relation : ∀ x, a (b (a x)) = b x)
    (rot : Rotation R a) (idle : Idle R b) : False := by
  obtain ⟨x,h,moved⟩ := rot.2
  have i := idle x (R.same shared x h)
  have j := idle (a x) (R.same shared _ (rot.1 x h))
  have k := relation x
  rw [j,i] at k
  exact moved k

-- The two frames are allowed to be different. Once both classes
-- are realized in the target, the two powers are literally equal.
structure Frame (V : Type) where
  f : V → V
  back : V → V
  left : ∀ x, back (f x) = x
  right : ∀ x, f (back x) = x

def Matched (T : Frame V) (a b : V → V) : Prop :=
  ∀ x, b (T.f x) = T.f (a x)

theorem twice_matched {T : Frame V} {a b : V → V} (h : Matched T a b) :
    Matched T (twice a) (twice b) := by
  intro x
  unfold twice
  rw [h,h]

theorem thrice_matched {T : Frame V} {a b : V → V} (h : Matched T a b) :
    Matched T (thrice a) (thrice b) := by
  intro x
  unfold thrice
  rw [h,h,h]

def Natural (R : Rule V) (T : Frame V) : Prop :=
  ∀ p q, Matched T p q → ∀ x, R.inside p x ↔ R.inside q (T.f x)

theorem rotate_frame {T : Frame V} {a b : V → V} {R : Rule V}
    (n : Natural R T) (h : Matched T a b) (rot : Rotation R a) : Rotation R b := by
  have atCube := n _ _ (thrice_matched h)
  constructor
  · intro x hx
    have k := atCube (T.back x)
    rw [T.right] at k
    have z := (atCube _).mp (rot.1 _ (k.mpr hx))
    rw [← h,T.right] at z
    exact z
  · obtain ⟨x,hx,m⟩ := rot.2
    refine ⟨T.f x,(atCube x).mp hx,?_⟩
    intro eq
    have z := congrArg T.back ((twice_matched h x).symm.trans eq)
    rw [T.left,T.left] at z
    exact m z

theorem idle_frame {T : Frame V} {a b : V → V} {R : Rule V}
    (n : Natural R T) (h : Matched T a b) (idle : Idle R a) : Idle R b := by
  intro x hx
  have k := n _ _ (twice_matched h) (T.back x)
  rw [T.right] at k
  have z := h (T.back x)
  rw [T.right,idle _ (k.mpr hx),T.right] at z
  exact z

theorem no_realization (R : Rule V) (a b : V → V)
    (rot : Rotation R a) (idle : Idle R b) :
    ¬ ∃ p q : V → V, (∀ x, thrice p x = twice q x) ∧
        (∀ x, p (q (p x)) = q x) ∧
        (∃ T, Natural R T ∧ Matched T a p) ∧ (∃ J, Natural R J ∧ Matched J b q) := by
  rintro ⟨p,q,h,r,⟨T,n,t⟩,⟨J,j,k⟩⟩
  exact obstruction R p q h r (rotate_frame n t rot) (idle_frame j k idle)

-- The complementary case is constructive. The nontrivial Weyl action
-- in the isolated A1, together with the common square, suffices.
theorem realizes (a b : V → V) (one : ∀ x, thrice a (thrice a x) = x)
    (same : ∀ x, twice b x = thrice a x)
    (flip : ∀ x, b (a x) = a (a (a (a (a (b x)))))) :
    (∀ x, twice b (twice b x) = x) ∧ (∀ x, a (b (a x)) = b x) := by
  constructor
  · intro x
    rw [same,same,one]
  · intro x
    rw [flip]
    exact one _

end SharedSquare
