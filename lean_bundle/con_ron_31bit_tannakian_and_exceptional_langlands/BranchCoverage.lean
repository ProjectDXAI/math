/- The graph verifier propagates one bit per direct dependency to lower ranks.
   A seed is a direct dependency. A bit is present exactly at its seed and
   the seed's prerequisites. This is a local proof about that recurrence. -/
namespace BranchCoverage

universe u v
variable {Node : Type u} {Branch : Type v}

inductive Walk (edge : Node → Node → Prop) (start : Node) : Node → Prop
  | here : Walk edge start start
  | step {x y} : Walk edge start x → edge x y → Walk edge start y

inductive FiniteAbove (edge : Node → Node → Prop) : Node → Prop
  | done {x} : (∀ p, edge p x → FiniteAbove edge p) → FiniteAbove edge x

def Via (edge : Node → Node → Prop) (seed : Branch → Node → Prop)
    (b : Branch) (x : Node) : Prop :=
  ∃ s, seed b s ∧ Walk edge s x

def Local (edge : Node → Node → Prop) (seed bits : Branch → Node → Prop) : Prop :=
  ∀ b x, bits b x ↔ seed b x ∨ ∃ p, edge p x ∧ bits b p

def Covers (edge : Node → Node → Prop) (seed bits : Branch → Node → Prop) : Prop :=
  (∀ b x, seed b x → bits b x) ∧
  (∀ b x y, bits b x → edge x y → bits b y)

variable {edge : Node → Node → Prop} {seed bits other : Branch → Node → Prop}

theorem viaSeed (b : Branch) (x : Node) (s : seed b x) : Via edge seed b x :=
  ⟨x,s,.here⟩

theorem viaEdge (b : Branch) (x y : Node)
    (v : Via edge seed b x) (e : edge x y) : Via edge seed b y := by
  obtain ⟨s,h,p⟩ := v
  exact ⟨s,h,.step p e⟩

theorem coversVia : Covers edge seed (Via edge seed) := ⟨viaSeed,viaEdge⟩

theorem least (h : Covers edge seed bits) (b : Branch) (x : Node)
    (v : Via edge seed b x) : bits b x := by
  obtain ⟨s,z,p⟩ := v
  exact Walk.rec (motive := fun y _ => bits b y)
    (h.1 b s z) (fun _ e ih => h.2 b _ _ ih e) p

theorem viaLocal : Local edge seed (Via edge seed) := by
  intro b x
  constructor
  · rintro ⟨s,h,w⟩
    cases w with
    | here => exact .inl h
    | step path e => exact .inr ⟨_,e,s,h,path⟩
  · intro z
    rcases z with h | ⟨p,e,bp⟩
    · exact viaSeed b x h
    · exact viaEdge b p x bp e

theorem localCovers (h : Local edge seed bits) : Covers edge seed bits :=
  ⟨fun b x s => (h b x).mpr (.inl s),
   fun b x y t e => (h b y).mpr (.inr ⟨x,e,t⟩)⟩

theorem noExtraBit (law : Local edge seed bits) (b : Branch) (x : Node)
    (well : FiniteAbove edge x) : bits b x → Via edge seed b x := by
  refine FiniteAbove.rec (motive := fun w _ => bits b w → Via edge seed b w) ?_ well
  intro y _ ih present
  rcases (law b y).mp present with s | ⟨p,e,prior⟩
  · exact viaSeed b y s
  · exact viaEdge b p y (ih p e prior) e

theorem exactMask (law : Local edge seed bits) (b : Branch) (x : Node)
    (well : FiniteAbove edge x) : bits b x ↔ Via edge seed b x :=
  ⟨noExtraBit law b x well,least (localCovers law) b x⟩

theorem uniqueMask (left : Local edge seed bits) (right : Local edge seed other)
    (b : Branch) (x : Node) (well : FiniteAbove edge x) : bits b x ↔ other b x :=
  ⟨fun h => (exactMask right b x well).mpr ((exactMask left b x well).mp h),
   fun h => (exactMask left b x well).mpr ((exactMask right b x well).mp h)⟩

def Selected (bits : Branch → Node → Prop) (pick : Branch → Prop) (x : Node) : Prop :=
  ∃ b, pick b ∧ bits b x

theorem closedSelection (law : Local edge seed bits) (pick : Branch → Prop)
    (x y : Node) (keep : Selected bits pick x) (e : edge x y) : Selected bits pick y := by
  obtain ⟨b,s,h⟩ := keep
  exact ⟨b,s,(localCovers law).2 b x y h e⟩

theorem selectionUnion (l r : Branch → Prop) (x : Node) :
    Selected bits (fun b => l b ∨ r b) x ↔ Selected bits l x ∨ Selected bits r x := by
  constructor
  · rintro ⟨b,q,h⟩
    exact Or.elim q (fun p => .inl ⟨b,p,h⟩) (fun p => .inr ⟨b,p,h⟩)
  · rintro (⟨b,p,h⟩ | ⟨b,p,h⟩)
    · exact ⟨b,.inl p,h⟩
    · exact ⟨b,.inr p,h⟩

def Exclusive (bits : Branch → Node → Prop) (b : Branch) (x : Node) : Prop :=
  bits b x ∧ ∀ c, c ≠ b → ¬ bits c x

theorem uniqueContribution (law : Local edge seed bits) (b : Branch) (x : Node)
    (well : FiniteAbove edge x) :
    Exclusive bits b x ↔ Via edge seed b x ∧
      ¬ Selected (Via edge seed) (fun c => c ≠ b) x := by
  constructor
  · rintro ⟨h,only⟩
    refine ⟨(exactMask law b x well).mp h,?_⟩
    rintro ⟨c,ne,path⟩
    exact only c ne ((exactMask law c x well).mpr path)
  · rintro ⟨path,no⟩
    exact ⟨(exactMask law b x well).mpr path,
      fun c ne h => no ⟨c,ne,(exactMask law c x well).mp h⟩⟩

theorem lostReference (b : Branch) (x y : Node)
    (h : bits b x) (e : edge x y) (missing : ¬ bits b y) :
    ¬ Local edge seed bits :=
  fun law => missing ((localCovers law).2 b x y h e)

theorem noSpuriousPath (b : Branch) (x : Node)
    (well : FiniteAbove edge x) (extra : bits b x) (no : ¬ Via edge seed b x) :
    ¬ Local edge seed bits :=
  fun law => no (noExtraBit law b x well extra)

end BranchCoverage
