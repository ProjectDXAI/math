/- The graph here has *blocks* as vertices, so constructors, recursors and
their inductive family are inseparable. Edges go from users to dependencies. -/
namespace ConeMap
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

inductive Path (E : X → X → Prop) (x : X) : X → Prop where
  | here : Path E x x
  | next {a b} : Path E x a → E a b → Path E x b

structure Exact (E : X → X → Prop) (F : Y → Y → Prop) (f : X → Y) : Prop where
  inject : ∀ {x y}, f x = f y → x = y
  forth : ∀ {x y}, E x y → F (f x) (f y)
  back : ∀ {x y}, F (f x) y → ∃ z, E x z ∧ f z = y

variable {E : X → X → Prop} {F : Y → Y → Prop} {G : Z → Z → Prop}
variable {f : X → Y} {g : Y → Z}

theorem compose (h : Exact E F f) (k : Exact F G g) :
    Exact E G (fun x => g (f x)) where
  inject q := h.inject (k.inject q)
  forth e := k.forth (h.forth e)
  back e := by
    obtain ⟨y, a, b⟩ := k.back e
    obtain ⟨x, c, d⟩ := h.back a
    exact ⟨x, c, (congrArg g d).trans b⟩

theorem push (h : Exact E F f) {x y : X} (p : Path E x y) :
    Path F (f x) (f y) := by
  induction p with
  | here => exact .here
  | next _ e ih => exact .next ih (h.forth e)

theorem lift (h : Exact E F f) {x : X} {y : Y} (p : Path F (f x) y) :
    ∃ z, Path E x z ∧ f z = y := by
  induction p with
  | here => exact ⟨x, .here, rfl⟩
  | next _ e ih =>
    obtain ⟨a, q, rfl⟩ := ih
    obtain ⟨b, t, u⟩ := h.back e
    exact ⟨b, .next q t, u⟩

theorem cone_iff (h : Exact E F f) (x y : X) :
    Path F (f x) (f y) ↔ Path E x y := by
  constructor
  · intro p
    obtain ⟨a, q, b⟩ := lift h p
    cases h.inject b
    exact q
  · exact push h

theorem no_foreign (h : Exact E F f) {y : Y} (outside : ∀ x, f x ≠ y)
    (x : X) : ¬ Path F (f x) y := by
  intro p
  obtain ⟨a, _, e⟩ := lift h p
  exact outside a e

theorem preserve_closed (h : Exact E F f) (S : X → Prop)
    (closed : ∀ x y, S x → E x y → S y) {x : X} (hx : S x)
    {y : Y} (p : Path F (f x) y) : ∃ z, S z ∧ f z = y := by
  obtain ⟨z,q,rfl⟩ := lift h p
  refine ⟨z, ?_, rfl⟩
  clear p
  induction q with
  | here => exact hx
  | next _ e ih => exact closed _ _ ih e

/- Typed namespace components. Private keys are pairs, so a string spelling
the chosen prefix in an old source must be rejected before serialization. -/
inductive Key (A : Type u) (B : Type v) where
  | shared (name : A)
  | localKey (tag : B) (name : A)

def encode (tag : Y) : (X ⊕ X) → Key X Y
  | .inl a => .shared a
  | .inr a => .localKey tag a

def forget : Key X Y → X ⊕ X
  | .shared n => .inl n
  | .localKey _ n => .inr n

theorem decode (i : Y) (a : X ⊕ X) : forget (encode i a) = a := by
  cases a <;> rfl

theorem encode_injective (tag : Y) {a b : X ⊕ X} (h : encode tag a = encode tag b) :
    a = b := by
  exact (decode tag a).symm.trans ((congrArg forget h).trans (decode tag b))

theorem private_apart {i j : Y} (e : i ≠ j) (a b : X) :
    encode i (.inr a) ≠ encode j (.inr b) := by
  intro q
  cases q
  exact e rfl

theorem overlap {i j : Y} (e : i ≠ j) {a b : X ⊕ X} (h : encode i a = encode j b) :
    ∃ n, a = .inl n ∧ b = .inl n := by
  have eq : a = b := (decode i a).symm.trans ((congrArg forget h).trans (decode j b))
  cases eq
  cases a with
  | inl x => exact ⟨x, rfl, rfl⟩
  | inr x => exact False.elim (private_apart e x x h)

def Merge (EA : X → X → Prop) (EB : Y → Y → Prop) (a : X → Z) (b : Y → Z)
    (i j : Z) : Prop :=
  (∃ x y, EA x y ∧ a x = i ∧ a y = j) ∨
  (∃ x y, EB x y ∧ b x = i ∧ b y = j)

def Compatible (EA : X → X → Prop) (EB : Y → Y → Prop) (a : X → Z) (b : Y → Z) :=
  ∀ x y y', a x = b y → EB y y' → ∃ x', EA x x' ∧ a x' = b y'

theorem exact_merge {a : X → Z} {b : Y → Z}
    (inj : ∀ {x y}, a x = a y → x = y) (ok : Compatible E F a b) :
    Exact E (Merge E F a b) a where
  inject := inj
  forth {x y} p := .inl ⟨x, y, p, rfl, rfl⟩
  back {x z} p := by
    cases p with
    | inl own =>
      obtain ⟨m,n,q,r,t⟩ := own
      cases inj r
      exact ⟨n,q,t⟩
    | inr other =>
      obtain ⟨m,n,q,r,t⟩ := other
      obtain ⟨s,h,k⟩ := ok x m n r.symm q
      exact ⟨s,h,k.trans t⟩

theorem exact_merge_right {a : X → Z} {b : Y → Z}
    (inj : ∀ {x y}, b x = b y → x = y) (ok : Compatible F E b a) :
    Exact F (Merge E F a b) b where
  inject := inj
  forth {x y} p := .inr ⟨x, y, p, rfl, rfl⟩
  back {x z} p := by
    cases p with
    | inr own =>
      obtain ⟨m,n,q,r,t⟩ := own
      cases inj r
      exact ⟨n,q,t⟩
    | inl other =>
      obtain ⟨m,n,q,r,t⟩ := other
      obtain ⟨s,h,k⟩ := ok x m n r.symm q
      exact ⟨s,h,k.trans t⟩

theorem merged_rank {a : X → Z} {b : Y → Z} (r : Z → Nat)
    (left : ∀ x y, E x y → r (a y) < r (a x))
    (right : ∀ x y, F x y → r (b y) < r (b x))
    {u v : Z} (h : Merge E F a b u v) : r v < r u := by
  cases h with
  | inl p =>
    obtain ⟨x,y,q,rfl,rfl⟩ := p
    exact left x y q
  | inr p =>
    obtain ⟨x,y,q,rfl,rfl⟩ := p
    exact right x y q

end ConeMap
