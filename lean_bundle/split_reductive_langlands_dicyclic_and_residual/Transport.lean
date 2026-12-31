/- A single change of frame, with the tensor equations imposed jointly.
   Pointwise laws avoid extensionality principles. A mark can have any
   slot type. Pairings turn vector outputs into scalar marks. -/
set_option autoImplicit false

namespace MarkedFrame

structure Frame (V : Type) where
  f : V → V
  inv : V → V
  left : ∀ x, inv (f x) = x
  right : ∀ x, f (inv x) = x

variable {V Γ I S : Type} {Slots : I → Type}

def chain (A C : Frame V) : Frame V where
  f x := A.f (C.f x)
  inv x := C.inv (A.inv x)
  left x := (congrArg C.inv (A.left (C.f x))).trans (C.left x)
  right x := (congrArg A.f (C.right (A.inv x))).trans (A.right x)

def reverse (A : Frame V) : Frame V := ⟨A.inv, A.f, A.right, A.left⟩

def Intertwines (A : Frame V) (ρ σ : Γ → V → V) : Prop :=
  ∀ g x, A.f (ρ g x) = σ g (A.f x)

-- t is evaluated on a whole tuple of arguments.
def Fixes (A : Frame V) (t : ∀ i, (Slots i → V) → S) : Prop :=
  ∀ i x, t i (fun j => A.f (x j)) = t i x

theorem inverse_law {A : Frame V} {ρ σ : Γ → V → V}
    (h : Intertwines A ρ σ) : Intertwines (reverse A) σ ρ := by
  intro g x
  change A.inv (σ g x) = ρ g (A.inv x)
  calc
    _ = A.inv (σ g (A.f (A.inv x))) :=
      congrArg (fun y => A.inv (σ g y)) (A.right x).symm
    _ = A.inv (A.f (ρ g (A.inv x))) := congrArg A.inv (h g (A.inv x)).symm
    _ = _ := A.left _

theorem compose_law {A C : Frame V} {ρ σ τ : Γ → V → V}
    (h : Intertwines A σ τ) (k : Intertwines C ρ σ) :
    Intertwines (chain A C) ρ τ :=
  fun g x => (congrArg A.f (k g x)).trans (h g (C.f x))

-- Marks need only respect pointwise equality of their tuples.
def Extensional (t : ∀ i, (Slots i → V) → S) : Prop :=
  ∀ i x y, (∀ j, x j = y j) → t i x = t i y

theorem centralizer_test {ρ σ : Γ → V → V} {A : Frame V}
    (h : Intertwines A ρ σ) {t : ∀ i, (Slots i → V) → S} (e : Extensional t) :
    (∃ X, Intertwines X ρ σ ∧ Fixes X t) ↔
    (∃ C, Intertwines C ρ ρ ∧ Fixes (chain A C) t) := by
  constructor
  · rintro ⟨X,hX,fX⟩
    refine ⟨chain (reverse A) X, compose_law (inverse_law h) hX, ?_⟩
    intro i x
    exact (e i _ (fun j => X.f (x j)) (fun j => A.right (X.f (x j)))).trans (fX i x)
  · rintro ⟨C,hC,fC⟩
    exact ⟨chain A C, compose_law h hC, fC⟩

-- This criterion makes explicit where exactness of the tensor stabilizer
-- enters, and in which direction each inclusion is needed.
theorem conjugacy_test {ρ σ : Γ → V → V} {A : Frame V}
    (h : Intertwines A ρ σ) {t : ∀ i, (Slots i → V) → S} (e : Extensional t)
    (inside : Frame V → Prop) (exactGroup : ∀ X, inside X ↔ Fixes X t) :
    (∃ X, inside X ∧ Intertwines X ρ σ) ↔
    (∃ C, Intertwines C ρ ρ ∧ Fixes (chain A C) t) := by
  constructor
  · rintro ⟨X,g,k⟩
    exact (centralizer_test h e).mp ⟨X,k,(exactGroup X).mp g⟩
  · intro p
    obtain ⟨X,k,f⟩ := (centralizer_test h e).mpr p
    exact ⟨X,(exactGroup X).mpr f,k⟩

-- For a nondegenerate pairing, a bracket can be marked by a trilinear
-- form. This is an equivalence, including for a nonsemisimple source.
theorem lowered_bracket (A : Frame V) (pair : V → V → S) (br : V → V → V)
    (nd : ∀ u v, (∀ z, pair u z = pair v z) → u = v)
    (iso : ∀ x y, pair (A.f x) (A.f y) = pair x y) :
    (∀ x y, A.f (br x y) = br (A.f x) (A.f y)) ↔
    (∀ x y z, pair (br (A.f x) (A.f y)) (A.f z) = pair (br x y) z) := by
  constructor
  · intro h x y z
    exact (congrArg (fun w => pair w (A.f z)) (h x y).symm).trans (iso _ z)
  · intro h x y
    apply nd
    intro z
    have u := (iso (br x y) (A.inv z)).trans (h x y (A.inv z)).symm
    rw [A.right z] at u
    exact u

-- On the adjoint fixed space, the image of each bracket is preserved.
def Fixed (ρ : Γ → V → V) (x : V) := ∀ g, ρ g x = x

theorem transports_fixed {ρ σ : Γ → V → V} {A : Frame V}
    (h : Intertwines A ρ σ) (x : V) : Fixed ρ x ↔ Fixed σ (A.f x) := by
  constructor
  · exact fun t g => (h g x).symm.trans (congrArg A.f (t g))
  · intro t g
    exact (A.left _).symm.trans
      ((congrArg A.inv ((h g x).trans (t g))).trans (A.left x))

theorem transports_brackets {ρ σ : Γ → V → V} {A : Frame V}
    (h : Intertwines A ρ σ) (br : V → V → V)
    (law : ∀ x y, A.f (br x y) = br (A.f x) (A.f y)) (z : V) :
    (∃ x y, Fixed ρ x ∧ Fixed ρ y ∧ br x y = z) ↔
    (∃ x y, Fixed σ x ∧ Fixed σ y ∧ br x y = A.f z) := by
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    exact ⟨_,_,(transports_fixed h x).mp hx,(transports_fixed h y).mp hy,
      (law x y).symm.trans (congrArg A.f e)⟩
  · rintro ⟨x,y,hx,hy,e⟩
    refine ⟨A.inv x,A.inv y,(transports_fixed (inverse_law h) x).mp hx,
      (transports_fixed (inverse_law h) y).mp hy,?_⟩
    have h' := law (A.inv x) (A.inv y)
    rw [A.right x,A.right y,e] at h'
    exact (A.left _).symm.trans ((congrArg A.inv h').trans (A.left z))

end MarkedFrame
