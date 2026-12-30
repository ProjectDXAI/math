/- Terms have de Bruijn data in P. N identifies constants, including the
structure name of a projection. L carries display names and binder info.
The binder kind and the nondependency flag stay in P. -/
namespace TermTransport

universe u v w
variable {N M J : Type u} {L K I : Type v} {P : Type w}

inductive Tree (N : Type u) (L : Type v) (P : Type w) where
  | datum (payload : P)
  | ref (n : N) (universes : P)
  | app (f x : Tree N L P)
  | proj (n : N) (field : P) (x : Tree N L P)
  | binder (kind : P) (label : L) (type body : Tree N L P)
  | letE (flag : P) (label : L) (type value body : Tree N L P)

def relabel (f : N → M) (g : L → K) : Tree N L P → Tree M K P
  | .datum a => .datum a
  | .ref n p => .ref (f n) p
  | .app r s => .app (relabel f g r) (relabel f g s)
  | .proj n p a => .proj (f n) p (relabel f g a)
  | .binder p n a b => .binder p (g n) (relabel f g a) (relabel f g b)
  | .letE p n a b c => .letE p (g n) (relabel f g a) (relabel f g b) (relabel f g c)

theorem relabel_comp (f : N → M) (g : L → K) (a : M → J) (b : K → I)
    (x : Tree N L P) :
    relabel a b (relabel f g x) = relabel (fun n => a (f n)) (fun n => b (g n)) x := by
  induction x with
  | datum | ref => rfl
  | app _ _ ha hb => exact congr (congrArg Tree.app ha) hb
  | proj _ _ _ h => exact congrArg (Tree.proj _ _) h
  | binder _ _ _ _ ha hb => exact congr (congrArg (Tree.binder _ _) ha) hb
  | letE _ _ _ _ _ ha hb hc => exact congr (congr (congrArg (Tree.letE _ _) ha) hb) hc

theorem transport_back (f : N → M) (a : M → N) (ret : ∀ n, a (f n) = n)
    (x : Tree N L P) : relabel a id (relabel f id x) = x := by
  induction x with
  | datum => rfl
  | ref n p => exact congrArg (fun m => Tree.ref m p) (ret n)
  | app _ _ ha hb => exact congr (congrArg Tree.app ha) hb
  | proj n p _ h => exact congr (congrArg (fun m => Tree.proj m p) (ret n)) h
  | binder _ _ _ _ ha hb => exact congr (congrArg (Tree.binder _ _) ha) hb
  | letE _ _ _ _ _ ha hb hc => exact congr (congr (congrArg (Tree.letE _ _) ha) hb) hc

theorem faithful (f : N → M) (a : M → N) (ret : ∀ n, a (f n) = n)
    {x y : Tree N L P} (h : relabel f id x = relabel f id y) : x = y :=
  (transport_back f a ret x).symm.trans
    ((congrArg (relabel a id) h).trans (transport_back f a ret y))

def uses (s : N → Prop) : Tree N L P → Prop
  | .datum _ => False
  | .ref n _ => s n
  | .app r t => uses s r ∨ uses s t
  | .proj n _ a => s n ∨ uses s a
  | .binder _ _ a b => uses s a ∨ uses s b
  | .letE _ _ a b c => uses s a ∨ uses s b ∨ uses s c

theorem disjunction {p q r s : Prop} (h : p ↔ q) (k : r ↔ s) :
    (p ∨ r) ↔ (q ∨ s) :=
  ⟨fun z => z.elim (fun x => .inl (h.mp x)) (fun x => .inr (k.mp x)),
   fun z => z.elim (fun x => .inl (h.mpr x)) (fun x => .inr (k.mpr x))⟩

theorem uses_relabel (f : N → M) (g : L → K) (s : M → Prop) (x : Tree N L P) :
    uses s (relabel f g x) ↔ uses (fun n => s (f n)) x := by
  induction x with
  | datum | ref => exact Iff.rfl
  | app _ _ ha hb => exact disjunction ha hb
  | proj _ _ _ h => exact disjunction Iff.rfl h
  | binder _ _ _ _ ha hb => exact disjunction ha hb
  | letE _ _ _ _ _ ha hb hc => exact disjunction ha (disjunction hb hc)

theorem same_references (f : N → J) (g : L → I) (a : M → J) (b : K → I)
    {x : Tree N L P} {y : Tree M K P} (h : relabel f g x = relabel a b y) (s : J → Prop) :
    uses (fun n => s (f n)) x ↔ uses (fun n => s (a n)) y := by
  apply (uses_relabel f g s x).symm.trans
  rw [h]
  exact uses_relabel a b s y

/- Every algebra on this syntax that ignores annotations factors through
the erasure. The reference interpreter is contravariant in name changes. -/
structure Algebra (N : Type u) (P : Type w) (V : Type) where
  datum : P → V
  ref : N → P → V
  app : V → V → V
  proj : N → P → V → V
  binder : P → V → V → V
  letE : P → V → V → V → V

variable {V : Type}

def pull (f : N → M) (A : Algebra M P V) : Algebra N P V :=
  ⟨A.datum,fun n => A.ref (f n),A.app,fun n => A.proj (f n),A.binder,A.letE⟩

def eval (A : Algebra N P V) : Tree N L P → V
  | .datum p => A.datum p
  | .ref n p => A.ref n p
  | .app x y => A.app (eval A x) (eval A y)
  | .proj n p a => A.proj n p (eval A a)
  | .binder p _ a b => A.binder p (eval A a) (eval A b)
  | .letE p _ a b c => A.letE p (eval A a) (eval A b) (eval A c)

theorem evaluation (f : N → M) (g : L → K) (A : Algebra M P V) (x : Tree N L P) :
    eval A (relabel f g x) = eval (pull f A) x := by
  induction x with
  | datum | ref => rfl
  | app _ _ ha hb => exact congr (congrArg A.app ha) hb
  | proj n p _ h => exact congrArg (A.proj (f n) p) h
  | binder p _ _ _ ha hb => exact congr (congrArg (A.binder p) ha) hb
  | letE p _ _ _ _ ha hb hc => exact congr (congr (congrArg (A.letE p) ha) hb) hc

theorem share (f : N → J) (g : L → I) (a : M → J) (b : K → I)
    {x : Tree N L P} {y : Tree M K P} (h : relabel f g x = relabel a b y)
    (A : Algebra J P V) : eval (pull f A) x = eval (pull a A) y :=
  (evaluation f g A x).symm.trans ((congrArg (eval A) h).trans (evaluation a b A y))

inductive Field : Prop → Prop → Type where
  | leaf {p} : Field p p
  | left {p q r} : Field p r → Field (p ∧ q) r
  | right {p q r} : Field q r → Field (p ∧ q) r

theorem select {p q} (t : Field p q) : p → q := by
  induction t with
  | leaf => exact id
  | left _ h => exact fun v => h v.left
  | right _ h => exact fun v => h v.right

theorem extract {p q} (t : Field p q) (hp : p) : q := select t hp

theorem selected_component {a b c d e f : Prop} (h : a ∧ b ∧ c ∧ d ∧ e ∧ f) :
    select (.right (.right (.right (.right (.left .leaf))))) h = h.2.2.2.2.1 := rfl

theorem opaque_proof {p : Prop} (x y : p) {T : Sort u} (use : p → T) :
    use x = use y := rfl

end TermTransport
