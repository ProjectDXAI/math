/- Propositional shape of the eliminations in Results.Main.
   The unrelated clauses are packed in the tail parameters. No
   number-field theorem is assumed by this file. -/
set_option autoImplicit false
namespace SharedData

variable {Art Eps Rec : Type}

def LLC (all localData : Prop) (good : Art → Eps → Rec → Prop) (tail : Prop) :=
  all ∧ localData ∧ (∃ a e r, good a e r) ∧ tail

def Words (first all localData : Prop)
    (good : Art → Eps → Rec → Prop) (uniqueness rest : Prop) :=
  first ∧ LLC all localData good uniqueness ∧ rest

variable {first all localData uniqueness rest : Prop} {good : Art → Eps → Rec → Prop}

theorem extract (words : Words first all localData good uniqueness rest) :
    ∃ a e r, good a e r :=
  words.2.1.2.2.1

-- One witness covers all fields and all ranks on both sides.
-- Each clause can itself quantify over the family of places.
theorem specialize (words : Words first all localData good uniqueness rest)
    {F : Type} (toGL fromGL : Art → Eps → Rec → F → Prop)
    (forth : ∀ a e r, good a e r → ∀ K, toGL a e r K)
    (back : ∀ a e r, good a e r → ∀ K, fromGL a e r K) :
    ∃ a e r, good a e r ∧ ∀ K, toGL a e r K ∧ fromGL a e r K := by
  obtain ⟨a,e,r,h⟩ := extract words
  exact ⟨a,e,r,h,fun K => ⟨forth a e r h K, back a e r h K⟩⟩

theorem remove_premise (words : Words first all localData good uniqueness rest)
    {P : Prop} (h : ∀ a e r, good a e r → P) : P := by
  obtain ⟨a,e,r,k⟩ := extract words
  exact h a e r k

-- Split dual product. With trivial action a section is determined
-- by a single homomorphism on the left. Operations are kept explicit.
variable {Γ H K : Type}

def Hom (m : Γ → Γ → Γ) (n : H → H → H) (f : Γ → H) : Prop :=
  ∀ x y, f (m x y) = n (f x) (f y)

def product (m : Γ → Γ → Γ) (n : H → H → H) (x y : H × Γ) : H × Γ :=
  (n x.1 y.1, m x.2 y.2)

def sectionOf (f : Γ → H) (x : Γ) : H × Γ := (f x,x)

def Admissible (m : Γ → Γ → Γ) (n : H → H → H) (z : Γ → H × Γ) : Prop :=
  Hom m (product m n) z ∧ ∀ x, (z x).2 = x

theorem section_law (m : Γ → Γ → Γ) (n : H → H → H) (f : Γ → H) :
    Admissible m n (sectionOf f) ↔ Hom m n f := by
  constructor
  · intro h x y
    exact congrArg Prod.fst (h.1 x y)
  · intro h
    exact ⟨fun x y => congrArg (fun a => (a,m x y)) (h x y),fun _ => rfl⟩

theorem left_component (m : Γ → Γ → Γ) (n : H → H → H)
    (z : Γ → H × Γ) (h : Admissible m n z) :
    Hom m n (fun g => (z g).1) ∧ ∀ g, sectionOf (fun x => (z x).1) g = z g := by
  refine ⟨fun x y => congrArg Prod.fst (h.1 x y),?_⟩
  intro g
  exact congrArg (fun y => ((z g).1,y)) (h.2 g).symm

theorem transfer (m : Γ → Γ → Γ) (n : H → H → H) (o : K → K → K)
    (f : Γ → H) (r : H → K) (p : Hom m n f) (q : Hom n o r) :
    Admissible m o (sectionOf (fun g => r (f g))) :=
  (section_law m o _).mpr fun x y => (congrArg r (p x y)).trans (q _ _)

-- A specified intertwiner is preserved by pullback for every g.
-- No choice of a separate frame for each g enters this assertion.
theorem preserve_map {V W : Type} (f : Γ → H)
    (u : H → V → V) (v : H → W → W) (t : V → W)
    (law : ∀ h x, t (u h x) = v h (t x)) :
    ∀ g x, t (u (f g) x) = v (f g) (t x) :=
  fun g => law (f g)

end SharedData
