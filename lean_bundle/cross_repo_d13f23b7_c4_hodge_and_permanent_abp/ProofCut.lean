/- Syntax of the proof parameter insertion used by the two-part checker.
The supplied classification distinguishes the chosen proof, unchanged
constants and constants now depending on that proof. -/
namespace ProofCut
universe u v

inductive Slot where
  | root
  | next (i : Slot)

inductive Inside : Slot → Slot → Prop where
  | first {k} : Inside .root (.next k)
  | under {i k} : Inside i k → Inside (.next i) (.next k)

def same : Slot → Slot → Bool
  | .root, .root => true
  | .next i, .next k => same i k
  | .root, .next _ => false
  | .next _, .root => false

theorem same_self (k : Slot) : same k k = true := by
  induction k with
  | root => rfl
  | next _ ih => exact ih

theorem inner {i k} (h : Inside i k) : same i k = false := by
  induction h with
  | first => rfl
  | under _ ih => exact ih

theorem fresh (k : Slot) : Inside k (.next k) := by
  induction k with
  | root => exact .first
  | next _ h => exact .under h

theorem weaken {i k} (h : Inside i k) : Inside i (.next k) := by
  induction h with
  | first => exact .first
  | under _ ih => exact .under ih

inductive Term (N : Type u) where
  | var (i : Slot)
  | fixed (x : N)
  | proof
  | affected (x : N)
  | app (f x : Term N)
  | proj (field : N) (x : Term N)
  | bind (kind : N) (domain body : Term N)
  | letE (type value body : Term N)

variable {N : Type u}

def Scoped (k : Slot) : Term N → Prop
  | .var i => Inside i k
  | .fixed _ | .proof | .affected _ => True
  | .app f x => Scoped k f ∧ Scoped k x
  | .proj _ x => Scoped k x
  | .bind _ a b => Scoped k a ∧ Scoped (.next k) b
  | .letE a b c => Scoped k a ∧ Scoped k b ∧ Scoped (.next k) c

def liftProof (k : Slot) : Term N → Term N
  | .var i => .var i
  | .fixed n => .fixed n
  | .proof => .var k
  | .affected n => .app (.fixed n) (.var k)
  | .app f x => .app (liftProof k f) (liftProof k x)
  | .proj n x => .proj n (liftProof k x)
  | .bind n a b => .bind n (liftProof k a) (liftProof (.next k) b)
  | .letE a b c => .letE (liftProof k a) (liftProof k b) (liftProof (.next k) c)

def replace (k : Slot) : Term N → Term N
  | .var i => match same i k with
    | true => .proof
    | false => .var i
  | .fixed n => .fixed n
  | .proof => .proof
  | .affected n => .affected n
  | .app f x => .app (replace k f) (replace k x)
  | .proj n x => .proj n (replace k x)
  | .bind n a b => .bind n (replace k a) (replace (.next k) b)
  | .letE a b c => .letE (replace k a) (replace k b) (replace (.next k) c)

def reapply : Term N → Term N
  | .var i => .var i
  | .fixed n => .fixed n
  | .proof => .proof
  | .affected n => .app (.fixed n) .proof
  | .app f x => .app (reapply f) (reapply x)
  | .proj n x => .proj n (reapply x)
  | .bind n a b => .bind n (reapply a) (reapply b)
  | .letE a b c => .letE (reapply a) (reapply b) (reapply c)

theorem lifted_scoped {k} (x : Term N) (h : Scoped k x) :
    Scoped (.next k) (liftProof k x) := by
  induction x generalizing k with
  | var _ => exact weaken h
  | fixed _ => exact True.intro
  | proof => exact fresh k
  | affected _ => exact ⟨True.intro,fresh k⟩
  | app _ _ l r => exact ⟨l h.1,r h.2⟩
  | proj _ _ ih => exact ih h
  | bind _ _ _ l r => exact ⟨l h.1,r h.2⟩
  | letE _ _ _ a b c => exact ⟨a h.1,b h.2.1,c h.2.2⟩

theorem substitute_here (k : Slot) :
    replace (N := N) k (.var k) = .proof := by
  rw [replace,same_self]

theorem substitute_inner {i k} (h : Inside i k) :
    replace (N := N) k (.var i) = .var i := by
  rw [replace,inner h]

theorem specialize {k} (x : Term N) (h : Scoped k x) :
    replace k (liftProof k x) = reapply x := by
  induction x generalizing k with
  | var _ => exact substitute_inner h
  | fixed _ => rfl
  | proof => exact substitute_here k
  | affected n => exact congrArg (Term.app (.fixed n)) (substitute_here k)
  | app _ _ l r =>
    have e := congr (congrArg Term.app (l h.1)) (r h.2)
    exact e
  | proj n _ ih => exact congrArg (Term.proj n) (ih h)
  | bind n _ _ l r =>
    have e := congr (congrArg (Term.bind n) (l h.1)) (r h.2)
    exact e
  | letE _ _ _ a b c =>
    have e := congr (congr (congrArg Term.letE (a h.1)) (b h.2.1)) (c h.2.2)
    exact e

theorem closed_body (x : Term N) (h : Scoped .root x) (p : Term N) (hp : Scoped .root p)
    (lambda : N) : Scoped .root (.bind lambda p (liftProof .root x)) ∧
    replace .root (liftProof .root x) = reapply x :=
  ⟨⟨hp,lifted_scoped x h⟩,specialize x h⟩

variable {P T U : Prop}
theorem discharge (first : P) (rest : (P → T) ∧ U) : T ∧ U :=
  ⟨rest.1 first,rest.2⟩

theorem dependent_discharge (A : P → Sort u) (B : (p : P) → A p → Prop)
    (f : (p : P) → A p) (g : (p : P) → B p (f p)) (p : P) : B p (f p) :=
  g p

theorem agree (p q : P) (F : P → Sort u) (f : (a : P) → F a) :
    (show F p from f q) = f p := rfl

end ProofCut
