/- A cone certificate transports a well-founded local rule.
   These theorems take the semantic rule as a premise. They do not assert the
   correctness of an NDJSON parser or infer soundness from name coverage. -/
namespace DagRestriction

inductive Earlier : Nat → Nat → Prop
  | next {n} : Earlier n (Nat.succ n)
  | later {i n} : Earlier i n → Earlier i (Nat.succ n)

local infix:50 " ≺ " => Earlier

theorem chain {a b c : Nat} (ab : a ≺ b) (bc : b ≺ c) : a ≺ c :=
  Earlier.rec (motive := fun j _ => a ≺ j)
    (.later ab) (fun _ ih => .later ih) bc

def prev (k : Nat) : Nat :=
  Nat.rec Nat.zero (fun n _ => n) k

def hasPrev (k : Nat) : Prop :=
  Nat.rec (motive := fun _ => Prop) False (fun _ _ => True) k

theorem fromZero (i : Nat) : ¬ (i ≺ Nat.zero) :=
  fun h => Earlier.rec (motive := fun k _ => hasPrev k)
    True.intro (fun _ _ => True.intro) h

theorem stepBack {i j n : Nat} (h : i ≺ j) (k : j ≺ Nat.succ n) : i ≺ n :=
  Earlier.rec (motive := fun m _ => i ≺ prev m)
    h (fun p _ => chain h p) k

theorem never (i : Nat) : ¬ (i ≺ i) :=
  Nat.rec (motive := fun m => ¬ (m ≺ m)) (fromZero Nat.zero)
    (fun _ ih h => ih (stepBack .next h)) i

def Closed (edge : Nat → Nat → Prop) (keep : Nat → Prop) : Prop :=
  ∀ i j, keep i → edge i j → keep j

def Ordered (edge : Nat → Nat → Prop) : Prop :=
  ∀ i j, edge i j → j ≺ i

def Checks (edge : Nat → Nat → Prop) (keep good : Nat → Prop) : Prop :=
  ∀ i, keep i → (∀ j, edge i j → good j) → good i

theorem below {edge : Nat → Nat → Prop} {keep good : Nat → Prop}
    (ord : Ordered edge) (closed : Closed edge keep) (check : Checks edge keep good)
    (n : Nat) : ∀ i, i ≺ n → keep i → good i := by
  refine Nat.rec (motive := fun m => ∀ i, i ≺ m → keep i → good i) ?_ ?_ n
  · exact fun i hi _ => False.elim (fromZero i hi)
  · intro m ih i hi kept
    apply check i kept
    intro j e
    exact ih j (stepBack (ord i j e) hi) (closed i j kept e)

theorem root {edge : Nat → Nat → Prop} {keep good : Nat → Prop}
    (ord : Ordered edge) (closed : Closed edge keep) (check : Checks edge keep good)
    (i : Nat) (kept : keep i) : good i :=
  below ord closed check (Nat.succ i) i .next kept

theorem union {edge : Nat → Nat → Prop} {left right : Nat → Prop}
    (l : Closed edge left) (r : Closed edge right) :
    Closed edge (fun i => left i ∨ right i) := by
  intro i j saved h
  exact Or.elim saved (fun hi => Or.inl (l i j hi h)) (fun hi => Or.inr (r i j hi h))

theorem noMissingChild {edge : Nat → Nat → Prop} {keep : Nat → Prop}
    (i j : Nat) (ki : keep i) (e : edge i j) (nj : ¬ keep j) :
    ¬ Closed edge keep :=
  fun h => nj (h i j ki e)

theorem noSelfLoop {edge : Nat → Nat → Prop} (i : Nat) (e : edge i i) :
    ¬ Ordered edge :=
  fun h => never i (h i i e)

theorem rankInjective (keep : Nat → Prop) (rename invert : Nat → Nat)
    (undo : ∀ i, keep i → invert (rename i) = i)
    (i j : Nat) (h : keep i) (k : keep j) (same : rename i = rename j) : i = j :=
  (undo i h).symm.trans ((congrArg invert same).trans (undo j k))

theorem relabel {edge small : Nat → Nat → Prop} {keep : Nat → Prop}
    (rename : Nat → Nat) (ord : Ordered edge) (closed : Closed edge keep)
    (edges : ∀ i q, keep i → small (rename i) q → ∃ j, edge i j ∧ rename j = q)
    (property : Nat → Prop)
    (localRule : ∀ i, keep i → (∀ q, small (rename i) q → property q) → property (rename i))
    (i : Nat) (ki : keep i) : property (rename i) := by
  apply root (good := fun j => property (rename j)) ord closed _ i ki
  intro u hu ih
  apply localRule u hu
  intro v hv
  obtain ⟨j, e, eqn⟩ := edges u v hu hv
  exact eqn ▸ ih j e

theorem prefixStable {edge : Nat → Nat → Prop} (ord : Ordered edge) (cut : Nat) :
    Closed edge (fun i => i ≺ cut) :=
  fun i j h e => chain (ord i j e) h

theorem unchangedRecord {α : Type} (first extended : Nat → α) (cut : Nat)
    (prefixEq : ∀ i, i ≺ cut → first i = extended i)
    (valid : α → Prop) (i : Nat) (small : i ≺ cut) (h : valid (first i)) :
    valid (extended i) :=
  prefixEq i small ▸ h

end DagRestriction
