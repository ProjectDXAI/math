/- Two mechanisms that recover Lie actions from small multiplicities.
   All linear algebra inputs are explicit. Map predicates can include
   linearity, the equivariance equations and their domain restrictions. -/
set_option autoImplicit false
namespace Recognition

variable {A B C X Y U : Type}

-- The infinitesimal action on an invariant tensor t is a module
-- morphism b -> U. On A it must be zero. On the other simple
-- summand a nonzero map has trivial kernel.
structure Split (A X B : Type) where
  left : A → B
  right : X → B
  combine : B → B → B
  total : ∀ b, ∃ a x, b = combine (left a) (right x)
  z : X
  unit : ∀ b, combine b (right z) = b

variable (S : Split A X B)

structure Test (B U : Type) where
  eval : B → U
  zero : U

def NullAt (D : Test B U) (b : B) := D.eval b = D.zero

theorem mark_annihilated (D : Test B U)
    (hom : (A → U) → Prop)
    (equivariance : hom (fun a => D.eval (S.left a)))
    (vanishing : ∀ f, hom f → ∀ a, f a = D.zero) :
    ∀ a, NullAt D (S.left a) :=
  vanishing _ equivariance

theorem mark_kernel (D : Test B U)
    (left : ∀ a, NullAt D (S.left a))
    (add : ∀ b c, NullAt D b → D.eval (S.combine b c) = D.eval c)
    (simple : (∀ x, NullAt D (S.right x)) ∨
              (∀ x, NullAt D (S.right x) → x = S.z))
    (proper : ∃ b, ¬ NullAt D b) (b : B) :
    NullAt D b ↔ ∃ a, b = S.left a := by
  have reduce (a x) := add (S.left a) (S.right x) (left a)
  have injective : ∀ x, NullAt D (S.right x) → x = S.z := by
    cases simple with
    | inr h => exact h
    | inl h =>
      obtain ⟨c,n⟩ := proper
      obtain ⟨a,x,rfl⟩ := S.total c
      exact False.elim (n ((reduce a x).trans (h x)))
  constructor
  · intro z
    obtain ⟨a,x,rfl⟩ := S.total b
    have eq := injective x ((reduce a x).symm.trans z)
    exact ⟨a,(congrArg (fun u => S.combine (S.left a) (S.right u)) eq).trans (S.unit _)⟩
  · rintro ⟨a,rfl⟩
    exact left a

-- For the exterior square of A, there is an adjoint summand
-- and an irreducible complement too large to map into End(V).
-- A unique copy of A in End(V) pins down the commutator image.
theorem bracket_lands (embedding : A → C) (eval : B → C) (zero : C)
    (right : ∀ x, eval (S.right x) = zero)
    (linear : ∀ b c, eval c = zero → eval (S.combine b c) = eval b)
    (unique : ∀ a, ∃ y, eval (S.left a) = embedding y) :
    ∀ b, ∃ y, eval b = embedding y := by
  intro b
  obtain ⟨a,x,rfl⟩ := S.total b
  obtain ⟨y,p⟩ := unique a
  exact ⟨y,(linear _ _ (right x)).trans p⟩

-- Injectivity of the embedding reflects Jacobi from matrices.
theorem jacobi_from_matrices (j : A → C) (inj : ∀ a b, j a = j b → a = b)
    (br : A → A → A) (comm : C → C → C)
    (respects : ∀ x y, j (br x y) = comm (j x) (j y))
    (sum : A → A → A) (add : C → C → C)
    (linear : ∀ x y, j (sum x y) = add (j x) (j y))
    (law : ∀ x y z, comm x (comm y z) = add (comm (comm x y) z) (comm y (comm x z)))
    (a b c : A) :
    br a (br b c) = sum (br (br a b) c) (br b (br a c)) := by
  apply inj
  rw [linear,respects,respects,respects,respects,respects,respects,law]

-- A quadratic character in A^5 would pair a simple constituent of
-- A^2 with a twist of the same size in A^3. If each shared size is
-- unique, this gives a self-twist and hence a character in A^4.
-- The same argument then descends through the unique size of A.
variable {I : Type}

def UniqueSize (d : I → Nat) (S : I → Prop) (x : I) : Prop :=
  ∀ y, S y → d x = d y → x = y

theorem one_step (d : I → Nat) (L R : I → Prop) (twist : I → I)
    (preserve : ∀ x, d x = d (twist x))
    (unique : ∀ x, L x → UniqueSize d R x)
    (appears : ∃ x, L x ∧ R (twist x)) :
    ∃ x, L x ∧ x = twist x := by
  obtain ⟨x,h,k⟩ := appears
  exact ⟨x,h,unique x h _ k (preserve x)⟩

theorem no_outer (d : I → Nat) (A : I) (sq cube : I → Prop) (tw : I → I)
    (preserve : ∀ x, d x = d (tw x))
    (sizes : ∀ x, sq x → UniqueSize d cube x)
    (single : UniqueSize d cube A)
    (contract : ∀ x, sq x → x = tw x → cube (tw A))
    (excluded : A ≠ tw A) :
    ¬ ∃ x, sq x ∧ cube (tw x) := by
  intro h
  obtain ⟨x,m,n⟩ := one_step d sq cube tw preserve sizes h
  exact excluded (single _ (contract x m n) (preserve A))

end Recognition
