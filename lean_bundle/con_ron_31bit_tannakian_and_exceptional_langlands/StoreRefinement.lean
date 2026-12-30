/- Abstract persistent hash-consing. A row carries both a constructor and
   an index. The admissible predicate selects a constructor's legal rows.
   Freshness and equality tests are explicit inputs. -/
namespace StoreRefinement

structure Codec (Slot Word : Type) where
  pack : Slot → Word
  decode : Word → Option Slot
  unpack : ∀ s, decode (pack s) = some s

variable {Slot Word Value : Type}

abbrev Table (S V : Type) := S → Option V

def lookup (c : Codec Slot Word) (t : Table Slot Value) (w : Word) : Option Value :=
  Option.bind (c.decode w) t

theorem readPack (c : Codec Slot Word) (t : Table Slot Value) (k : Slot) :
    lookup c t (c.pack k) = t k := by
  unfold lookup
  rw [c.unpack]
  rfl

theorem invalidWord (c : Codec Slot Word) (t : Table Slot Value) (w : Word)
    (bad : c.decode w = none) : lookup c t w = none := by
  unfold lookup
  rw [bad]
  rfl

def getOr {A : Type} (a : A) : Option A → A
  | some x => x
  | none => a

def live {A : Type} : Option A → Prop
  | some _ => True
  | none => False

theorem inside {A : Type} {a b : A} (h : some a = some b) : a = b :=
  congrArg (getOr a) h

theorem packInj (c : Codec Slot Word) (i j : Slot)
    (e : c.pack i = c.pack j) : i = j :=
  inside ((c.unpack i).symm.trans ((congrArg c.decode e).trans (c.unpack j)))

def Held (s : Table Slot Value) (x : Value) : Prop := ∃ k, s k = some x
def Full (s : Table Slot Value) (legal : Slot → Prop) : Prop :=
  ∀ k, legal k → s k ≠ none
def Extends (s t : Table Slot Value) : Prop :=
  ∀ k x, s k = some x → t k = some x
def Unique (s : Table Slot Value) : Prop :=
  ∀ i j x, s i = some x → s j = some x → i = j

structure Write (s t : Table Slot Value) (k : Slot) (x : Value) : Prop where
  free : s k = none
  here : t k = some x
  others : ∀ j, j ≠ k → t j = s j

inductive Intern (c : Codec Slot Word) (legal : Slot → Prop)
    (s : Table Slot Value) (x : Value) : Option Word → Table Slot Value → Prop
  | hit (k) (h : s k = some x) : Intern c legal s x (some (c.pack k)) s
  | add (k t) (miss : ¬ Held s x) (ok : legal k) (update : Write s t k x) :
      Intern c legal s x (some (c.pack k)) t
  | exhausted (miss : ¬ Held s x) (full : Full s legal) : Intern c legal s x none s

variable {c : Codec Slot Word} {legal : Slot → Prop}
variable {s t u : Table Slot Value} {x : Value} {w : Word} {answer : Option Word}

theorem noSomeNone {A : Type} {a : A} (h : some a = none) : False :=
  Eq.mp (congrArg live h) True.intro

theorem writePreserves {k : Slot} (update : Write s t k x) : Extends s t := by
  intro j y old
  have different : j ≠ k := by
    intro eq
    exact noSomeNone (old.symm.trans ((congrArg s eq).trans update.free))
  exact (update.others j different).trans old

theorem noLoss (h : Intern c legal s x answer t) : Extends s t := by
  cases h with
  | hit => exact fun _ _ e => e
  | add _ _ _ _ update => exact writePreserves update
  | exhausted => exact fun _ _ e => e

theorem readBackIf (h : Intern c legal s x answer t) (hw : answer = some w) :
    lookup c t w = some x := by
  cases h with
  | hit k e =>
    rw [← inside hw]
    exact (readPack c s k).trans e
  | add k t _ _ update =>
    rw [← inside hw]
    exact (readPack c t k).trans update.here
  | exhausted => exact False.elim (noSomeNone hw.symm)

theorem readBack (h : Intern c legal s x (some w) t) : lookup c t w = some x :=
  readBackIf h rfl

theorem refusal (h : Intern c legal s x answer t) (r : answer = none) :
    (¬ Held s x) ∧ Full s legal ∧ t = s := by
  cases h with
  | hit => exact False.elim (noSomeNone r)
  | add => exact False.elim (noSomeNone r)
  | exhausted miss full => exact ⟨miss, full, rfl⟩

theorem missAtCapacity : Intern c legal s x none t ↔
    (¬ Held s x) ∧ Full s legal ∧ t = s := by
  constructor
  · exact fun h => refusal h rfl
  · rintro ⟨miss, full, rfl⟩
    exact .exhausted miss full

theorem hitAtCapacity (present : Held s x) (h : Intern c legal s x answer t) :
    t = s ∧ ∃ k, s k = some x ∧ answer = some (c.pack k) := by
  cases h with
  | hit k e => exact ⟨rfl,k,e,rfl⟩
  | add _ _ miss => exact False.elim (miss present)
  | exhausted miss => exact False.elim (miss present)

theorem extendRead (h : Extends s t) (e : lookup c s w = some x) :
    lookup c t w = some x := by
  unfold lookup at e ⊢
  cases q : c.decode w with
  | none =>
    rw [q] at e
    exact False.elim (noSomeNone e.symm)
  | some k =>
    rw [q] at e
    exact h k x e

theorem splitNew {k j : Slot} {y : Value}
    (eq : ∀ i p : Slot, Decidable (i = p)) (update : Write s t k x)
    (seen : t j = some y) : (j = k ∧ x = y) ∨ s j = some y :=
  match eq j k with
  | .isTrue h => Or.inl ⟨h, inside
      (update.here.symm.trans ((congrArg t h.symm).trans seen))⟩
  | .isFalse h => Or.inr ((update.others j h).symm.trans seen)

theorem noDuplicates (eq : ∀ i j : Slot, Decidable (i = j))
    (old : Unique s) (h : Intern c legal s x answer t) : Unique t := by
  cases h with
  | hit => exact old
  | exhausted => exact old
  | add k t miss _ u =>
    intro i j y hi hj
    rcases splitNew eq u hi with ⟨a,b⟩ | a
    · rcases splitNew eq u hj with ⟨d,_⟩ | d
      · exact a.trans d.symm
      · exact False.elim (miss ⟨j, d.trans (congrArg some b.symm)⟩)
    · rcases splitNew eq u hj with ⟨_,b⟩ | d
      · exact False.elim (miss ⟨i, a.trans (congrArg some b.symm)⟩)
      · exact old i j y a d

inductive Steps (c : Codec Slot Word) (s : Table Slot Value) : Table Slot Value → Prop
  | start : Steps c s s
  | more {t u legal x result} : Steps c s t → Intern c legal t x result u → Steps c s u

theorem chainExtends (steps : Steps c s t) : Extends s t := by
  induction steps with
  | start => exact fun _ _ h => h
  | more _ step ih => exact fun k y e => noLoss step k y (ih k y e)

theorem stable (first : Intern c legal s x (some w) t) (more : Steps c t u) :
    lookup c u w = some x :=
  extendRead (chainExtends more) (readBack first)

theorem wrongPayload (first : Intern c legal s x (some w) t) (more : Steps c t u)
    {y : Value} (different : x ≠ y) : lookup c u w ≠ some y :=
  fun h => different (inside ((stable first more).symm.trans h))


end StoreRefinement
