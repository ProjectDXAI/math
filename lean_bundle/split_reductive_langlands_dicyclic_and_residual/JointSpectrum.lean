/- A finite-coset model for the simultaneous, exact Hecke equations.
   A single invariant probability and a single L2-unit function are
   chosen before all finite lists. The underlying measure space and
   norm predicate must be supplied by the analytic realization. -/
set_option autoImplicit false
namespace SingleForm

structure Scalars (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  zero_mul : ∀ x, mul zero x = zero
  one_mul : ∀ x, mul one x = x
  dist : ∀ a b x, mul (add a b) x = add (mul a x) (mul b x)

variable {A X M K P D : Type}

def sum (s : Scalars K) (f : A → K) : List A → K
  | [] => s.zero
  | a :: r => s.add (f a) (sum s f r)

-- moves are indexed by the coset representatives in the Hecke sum,
-- with inversion included in move as in the Koopman convention.
structure Model (A X M K P D : Type) where
  s : Scalars K
  move : A → X → X
  measurableSet : (X → Prop) → Prop
  mass : M → (X → Prop) → K
  unitL2 : M → (X → K) → Prop
  integral : P → A → Prop
  reps : P → D → List A
  good : P → Prop

variable (G : Model A X M K P D)

def Probability (m : M) : Prop :=
  G.mass m (fun _ => True) = G.s.one ∧
  ∀ a U, G.measurableSet U → G.mass m (fun x => U (G.move a x)) = G.mass m U

def At (φ : X → K) (v : P) (localValue : D → K) : Prop :=
  (∀ a, G.integral v a → ∀ x, φ (G.move a x) = φ x) ∧
  ∀ h x, sum G.s (fun a => φ (G.move a x)) (G.reps v h) = G.s.mul (localValue h) (φ x)

def GlobalJointInSpectrum (eigen : P → D → K) : Prop :=
  ∃ m φ, Probability G m ∧ G.unitL2 m φ ∧
    ∀ places : List P, ∀ v, v ∈ places → G.good v → At G φ v (eigen v)

theorem same_vector (eigen : P → D → K) :
    GlobalJointInSpectrum G eigen ↔
    ∃ m φ, Probability G m ∧ G.unitL2 m φ ∧ ∀ v, G.good v → At G φ v (eigen v) := by
  constructor
  · rintro ⟨m,φ,h,n,f⟩
    exact ⟨m,φ,h,n,fun v => f [v] v (.head _)⟩
  · rintro ⟨m,φ,h,n,f⟩
    exact ⟨m,φ,h,n,fun _ v _ => f v⟩

theorem factor (s : Scalars K) (f g : A → K) (x : K) (t : List A)
    (law : ∀ a, a ∈ t → f a = s.mul (g a) x) :
    sum s f t = s.mul (sum s g t) x := by
  induction t with
  | nil => exact (s.zero_mul x).symm
  | cons a t ih =>
    have rest := ih (fun b h => law b (.tail _ h))
    change s.add (f a) (sum s f t) = s.mul (s.add (g a) (sum s g t)) x
    rw [law a (.head _), rest, s.dist]

theorem character (m : M) (pm : Probability G m) (φ : X → K) (n : G.unitL2 m φ)
    (c : P → A → K)
    (atLevel : ∀ v, G.good v → ∀ a, G.integral v a → ∀ x, φ (G.move a x) = φ x)
    (transform : ∀ v, G.good v → ∀ h a, a ∈ G.reps v h →
      ∀ x, φ (G.move a x) = G.s.mul (c v a) (φ x)) :
    GlobalJointInSpectrum G (fun v h => sum G.s (c v) (G.reps v h)) := by
  refine (same_vector G _).mpr ⟨m,φ,pm,n,fun v hv => ⟨atLevel v hv,?_⟩⟩
  intro h x
  exact factor G.s (fun a => φ (G.move a x)) (c v) (φ x) (G.reps v h)
    (fun a ha => transform v hv h a ha x)

theorem constant_form (m : M) (pm : Probability G m) (unit : G.unitL2 m (fun _ => G.s.one)) :
    GlobalJointInSpectrum G (fun v h => sum G.s (fun _ => G.s.one) (G.reps v h)) :=
  character G m pm _ unit (fun _ _ => G.s.one)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => (G.s.one_mul _).symm)

-- The operator form permits a nonzero, unnormalized image. Every
-- unramified level projection can be included as a test of eigenvalue 1.
variable {U V I : Type}

def Common (zero : U) (smul : K → U → U) (T : I → U → U) (z : I → K) (x : U) :=
  x ≠ zero ∧ ∀ i, T i x = smul (z i) x

theorem descent (q : U) (r : V) (a : K → U → U) (b : K → V → V)
    (T : I → U → U) (S : I → V → V) (z : I → K) (φ : U)
    (h : Common q a T z φ) (tower : U → V)
    (nonvanishing : tower φ ≠ r)
    (compat : ∀ i, S i (tower φ) = tower (T i φ))
    (scalar : ∀ t, tower (a t φ) = b t (tower φ)) :
    Common r b S z (tower φ) :=
  ⟨nonvanishing,fun i => (compat i).trans
    ((congrArg tower (h.2 i)).trans (scalar (z i)))⟩

end SingleForm
