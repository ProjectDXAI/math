/- An address consists of a high nibble, the next three bits and a low 24-bit row.
   Nibbles and triples enumerate in increasing order. A tail block numbered b3
   through bf contributes eight application pages each. In b2 the top four
   triples belong to application and the bottom four to universal abstraction.
   Only the invalid page between the small region and b1 decodes to none. -/
namespace PersistentRanges
inductive Triple where
  | t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7
inductive Nibble where
  | b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8 | b9 | ba | bb | bc | bd | be | bf
inductive Tail where
  | b3 | b4 | b5 | b6 | b7 | b8 | b9 | ba | bb | bc | bd | be | bf
inductive PairBits where
  | p0 | p1 | p2 | p3
structure Low where
  a : Triple
  b : Triple
  c : Triple
  d : Triple
  e : Triple
  f : Triple
  g : Triple
  h : Triple
inductive AppPage where
  | first (i : PairBits)
  | later (n : Tail) (i : Triple)
inductive Page where
  | bvar | fvar | sort | const | letE | lit | proj
  | lam (i : Triple)
  | forallE (i : PairBits)
  | app (i : AppPage)
structure Cell where
  high : Nibble
  mid : Triple
structure Address where
  cell : Cell
  low : Low
inductive Word where
  | pers (a : Address)
  | scratch (a : Address)

def put : Page → Cell
  | .bvar => ⟨.b0, .t0⟩
  | .fvar => ⟨.b0, .t1⟩
  | .sort => ⟨.b0, .t2⟩
  | .const => ⟨.b0, .t3⟩
  | .letE => ⟨.b0, .t4⟩
  | .lit => ⟨.b0, .t5⟩
  | .proj => ⟨.b0, .t6⟩
  | .lam i => ⟨.b1, i⟩
  | .forallE .p0 => ⟨.b2, .t0⟩
  | .forallE .p1 => ⟨.b2, .t1⟩
  | .forallE .p2 => ⟨.b2, .t2⟩
  | .forallE .p3 => ⟨.b2, .t3⟩
  | .app (.first .p0) => ⟨.b2, .t4⟩
  | .app (.first .p1) => ⟨.b2, .t5⟩
  | .app (.first .p2) => ⟨.b2, .t6⟩
  | .app (.first .p3) => ⟨.b2, .t7⟩
  | .app (.later .b3 i) => ⟨.b3, i⟩
  | .app (.later .b4 i) => ⟨.b4, i⟩
  | .app (.later .b5 i) => ⟨.b5, i⟩
  | .app (.later .b6 i) => ⟨.b6, i⟩
  | .app (.later .b7 i) => ⟨.b7, i⟩
  | .app (.later .b8 i) => ⟨.b8, i⟩
  | .app (.later .b9 i) => ⟨.b9, i⟩
  | .app (.later .ba i) => ⟨.ba, i⟩
  | .app (.later .bb i) => ⟨.bb, i⟩
  | .app (.later .bc i) => ⟨.bc, i⟩
  | .app (.later .bd i) => ⟨.bd, i⟩
  | .app (.later .be i) => ⟨.be, i⟩
  | .app (.later .bf i) => ⟨.bf, i⟩

def get : Cell → Option Page
  | ⟨.b0, .t0⟩ => some (.bvar)
  | ⟨.b0, .t1⟩ => some (.fvar)
  | ⟨.b0, .t2⟩ => some (.sort)
  | ⟨.b0, .t3⟩ => some (.const)
  | ⟨.b0, .t4⟩ => some (.letE)
  | ⟨.b0, .t5⟩ => some (.lit)
  | ⟨.b0, .t6⟩ => some (.proj)
  | ⟨.b0, .t7⟩ => none
  | ⟨.b1, i⟩ => some (.lam i)
  | ⟨.b2, .t0⟩ => some (.forallE .p0)
  | ⟨.b2, .t1⟩ => some (.forallE .p1)
  | ⟨.b2, .t2⟩ => some (.forallE .p2)
  | ⟨.b2, .t3⟩ => some (.forallE .p3)
  | ⟨.b2, .t4⟩ => some (.app (.first .p0))
  | ⟨.b2, .t5⟩ => some (.app (.first .p1))
  | ⟨.b2, .t6⟩ => some (.app (.first .p2))
  | ⟨.b2, .t7⟩ => some (.app (.first .p3))
  | ⟨.b3, i⟩ => some (.app (.later .b3 i))
  | ⟨.b4, i⟩ => some (.app (.later .b4 i))
  | ⟨.b5, i⟩ => some (.app (.later .b5 i))
  | ⟨.b6, i⟩ => some (.app (.later .b6 i))
  | ⟨.b7, i⟩ => some (.app (.later .b7 i))
  | ⟨.b8, i⟩ => some (.app (.later .b8 i))
  | ⟨.b9, i⟩ => some (.app (.later .b9 i))
  | ⟨.ba, i⟩ => some (.app (.later .ba i))
  | ⟨.bb, i⟩ => some (.app (.later .bb i))
  | ⟨.bc, i⟩ => some (.app (.later .bc i))
  | ⟨.bd, i⟩ => some (.app (.later .bd i))
  | ⟨.be, i⟩ => some (.app (.later .be i))
  | ⟨.bf, i⟩ => some (.app (.later .bf i))

def pack (p : Page) (r : Low) : Word := .pers ⟨put p, r⟩

def decode : Word → Option (Page × Low)
  | .pers a => (get a.cell).map (fun p => (p, a.low))
  | .scratch _ => none

theorem getPut (p : Page) : get (put p) = some p := by
  cases p with
  | forallE i => cases i <;> rfl
  | app k =>
    cases k with
    | first i => cases i <;> rfl
    | later n _ => cases n <;> rfl
  | _ => rfl

theorem putGet (c : Cell) :
    (get c).map put = some c ∨ c = ⟨.b0, .t7⟩ := by
  cases c with
  | mk h m =>
    cases h with
    | b0 => cases m <;> first | exact Or.inl rfl | exact Or.inr rfl
    | b2 => cases m <;> exact Or.inl rfl
    | _ => exact Or.inl rfl

theorem reserved (r : Low) : decode (.pers ⟨⟨.b0, .t7⟩, r⟩) = none := rfl

theorem noScratch (a : Address) : decode (.scratch a) = none := rfl

theorem roundtrip (p : Page) (r : Low) : decode (pack p r) = some (p, r) :=
  congrArg (fun o : Option Page => o.map (fun q => (q, r))) (getPut p)

def pageOr (fallback : Page) : Option (Page × Low) → Page
  | none => fallback
  | some pair => pair.1

def lowOr (fallback : Low) : Option (Page × Low) → Low
  | none => fallback
  | some pair => pair.2

theorem unique (p q : Page) (r s : Low) (h : pack p r = pack q s) : p = q ∧ r = s := by
  have t : some (p, r) = some (q, s) :=
    (roundtrip p r).symm.trans ((congrArg decode h).trans (roundtrip q s))
  exact ⟨congrArg (pageOr p) t, congrArg (lowOr r) t⟩

def existsAt : Option (Page × Low) → Prop
  | some _ => True
  | none => False

theorem occupied (p : Page) (r : Low) : existsAt (decode (pack p r)) :=
  Eq.mpr (congrArg existsAt (roundtrip p r)) True.intro

theorem disjointScratch (p : Page) (r : Low) (a : Address) :
    pack p r ≠ Word.scratch a :=
  fun h => Eq.mp (congrArg (fun w => existsAt (decode w)) h) (occupied p r)

theorem disjointReserved (p : Page) (r s : Low) :
    pack p r ≠ Word.pers ⟨⟨.b0, .t7⟩, s⟩ :=
  fun h => Eq.mp (congrArg (fun w => existsAt (decode w)) h) (occupied p r)

end PersistentRanges
