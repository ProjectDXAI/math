/- A cyclic decomposition subgroup has a single transport on
   its entire image, even when no global transport exists. -/
set_option autoImplicit false
namespace CyclicLocal

variable {G V H : Type}

def onPowers (q : G → G → G) (e g : G) : Nat → G
  | 0 => e
  | n+1 => q g (onPowers q e g n)

structure Act (G V : Type) (q : G → G → G) (e : G) where
  op : G → V → V
  unit : ∀ x, op e x = x
  multiply : ∀ g h x, op (q g h) x = op g (op h x)

variable {q : G → G → G} {e : G} (ρ σ : Act G V q e)

def At (f : V → V) (g : G) : Prop :=
  ∀ x, f (ρ.op g x) = σ.op g (f x)

theorem powers {f : V → V} {g : G} (h : At ρ σ f g) (n : Nat) :
    At ρ σ f (onPowers q e g n) := by
  induction n with
  | zero =>
    intro x
    change f (ρ.op e x) = σ.op e (f x)
    rw [ρ.unit,σ.unit]
  | succ k ih =>
    intro x
    change f (ρ.op (q g _) x) = σ.op (q g _) (f x)
    rw [ρ.multiply,σ.multiply,h,ih]

-- The predicate "allowed" imposes the tensor marks on the frame.
theorem local_transport (allowed : (V → V) → Prop)
    (pointwise : ∀ g, ∃ f, allowed f ∧ At ρ σ f g)
    (D : H → G) (cyclic : ∃ g, ∀ x, ∃ n, D x = onPowers q e g n) :
    ∃ f, allowed f ∧ ∀ x, At ρ σ f (D x) := by
  obtain ⟨g,gen⟩ := cyclic
  obtain ⟨f,a,h⟩ := pointwise g
  refine ⟨f,a,?_⟩
  intro x
  obtain ⟨n,p⟩ := gen x
  rw [p]
  exact powers ρ σ h n

theorem pullback_iff (allowed : (V → V) → Prop)
    (D : H → G) (onto : ∀ g, ∃ u, D u = g) :
    (∃ f, allowed f ∧ ∀ u, At ρ σ f (D u)) ↔
    (∃ f, allowed f ∧ ∀ g, At ρ σ f g) := by
  constructor
  · rintro ⟨f,a,h⟩
    refine ⟨f,a,?_⟩
    intro g
    obtain ⟨u,rfl⟩ := onto g
    exact h u
  · rintro ⟨f,a,h⟩
    exact ⟨f,a,fun u => h (D u)⟩

-- Small exponentiation chains avoid depending on theorems about powers.
def pow2 (n : Nat) := n*n
def pow17 (n : Nat) := n * pow2 (pow2 (pow2 (pow2 n)))
def pair (n : Nat) : Nat × Nat := (pow2 n % 13, pow17 n % 103)

theorem split_at_conductors :
    pow2 103 % 13 = 1 ∧ pow17 13 % 103 = 1 := ⟨rfl,rfl⟩

theorem frobenius_generators :
    pair 167 = (4,1) ∧ pair 53 = (1,57) := ⟨rfl,rfl⟩

-- Six different values, in the same exponent order as the two characters.
def cycle (x p : Nat) : List Nat :=
  [1,x%p,(x*x)%p,(x*x*x)%p,(x*x*x*x)%p,(x*x*x*x*x)%p,(x*x*x*x*x*x)%p]

theorem sixth_roots :
    cycle 4 13 = [1,4,3,12,9,10,1] ∧
    cycle 57 103 = [1,57,56,102,46,47,1] := ⟨rfl,rfl⟩

def pow57 (x : Nat) :=
  let a := pow2 (pow2 (pow2 x))
  let b := pow2 a
  x*a*b*pow2 b

theorem cubic_discriminant :
    4 * 4 * 4 * 4 - 27 = 229 ∧
    (29 * 29 * 29 + 1) % 229 = (4*29)%229 ∧
    (3 * 29 * 29)%229 = 4 := ⟨rfl,rfl,rfl⟩

theorem fourth_power_classes :
    pow57 2 % 229 = 122 ∧ (122*122)%229 = 228 ∧
    pow57 5 % 229 = 228 ∧ pow57 3 % 229 = 1 := ⟨rfl,rfl,rfl,rfl⟩

end CyclicLocal
