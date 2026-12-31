/- The degree-two orbit map on the fixed Lie algebra and its transpose.
   U is grade zero, P is grade two and M is grade minus two.
   L and N are the two perfect pairings. The transpose of the inverse
   on U is supplied by finite-dimensional duality. -/
set_option autoImplicit false
namespace FixedGrading

structure Dual (U V K : Type) where
  ev : U → V → K
  separate : ∀ a b, (∀ x, ev x a = ev x b) → a = b

variable {U M P K : Type}

structure Data (U P M K : Type) where
  L : Dual U U K
  N : Dual P M K
  h : U
  act : U → P → P
  opposite : U → M → M
  bracket : P → M → U
  invariant : ∀ x e f, N.ev (act x e) f = L.ev x (bracket e f)
  twice : P → P
  negTwice : M → M
  positive : ∀ e, act h e = twice e
  negative : ∀ f, opposite h f = negTwice f

variable (D : Data U P M K)

structure OpenMap (e : P) where
  inv : P → U
  left : ∀ x, inv (D.act x e) = x
  right : ∀ y, D.act (inv y) e = y
  transpose : U → M
  duality : ∀ x y, D.N.ev y (transpose x) = D.L.ev (inv y) x

variable (e : P) (o : OpenMap D e)

theorem transpose_right (x : U) :
    D.bracket e (o.transpose x) = x := by
  apply D.L.separate
  intro y
  rw [← D.invariant, o.duality, o.left]

theorem transpose_left (f : M) :
    o.transpose (D.bracket e f) = f := by
  apply D.N.separate
  intro y
  rw [o.duality, ← D.invariant, o.right]

structure Triple (e : P) (f : M) : Prop where
  ef : D.bracket e f = D.h
  he : D.act D.h e = D.twice e
  hf : D.opposite D.h f = D.negTwice f

theorem construct (o : OpenMap D e) : Triple D e (o.transpose D.h) :=
  ⟨transpose_right D e o D.h, D.positive e, D.negative _⟩

theorem determined (o : OpenMap D e) (f : M) (h : Triple D e f) :
    f = o.transpose D.h :=
  (transpose_left D e o f).symm.trans (congrArg o.transpose h.ef)

theorem no_fixed (o : OpenMap D e) (zero x : U) (h : D.act x e = D.act zero e) :
    x = zero :=
  (o.left x).symm.trans ((congrArg o.inv h).trans (o.left zero))

-- An invariant root string of highest weight m contributes one copy
-- of its parity to each nonnegative weight between 0 and m.
def even : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n+2 => even n

def two : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n+2 => even n

def trivial : Nat → Nat
  | 0 => 1
  | _+1 => 0

def total (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | j :: r => f j + total f r

theorem one_string (j : Nat) : even j = two j + trivial j := by
  cases j with
  | zero => rfl
  | succ k => cases k <;> rfl

theorem all_strings (r : List Nat) :
    total even r = total two r + total trivial r := by
  induction r with
  | nil => rfl
  | cons j r h =>
    change even j + total even r = (two j + total two r) + (trivial j + total trivial r)
    rw [one_string, h, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (trivial j),
        Nat.add_comm (trivial j) (total two r), Nat.add_assoc]

private theorem cancel {x y z : Nat} (h : x + y = x + z) : y = z := by
  induction x with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem distinguished (r : List Nat) :
    total even r = total two r ↔ total trivial r = 0 := by
  constructor
  · intro h
    exact cancel ((all_strings r).symm.trans h)
  · intro h
    exact (all_strings r).trans (congrArg (fun x => total two r + x) h)

-- Any extra scalar block is visible in grade zero even when the
-- underlying small module did not distinguish the two actions.
theorem separates_two (n m : Nat) (bad : m = n+2) : m ≠ n := by
  intro h
  have e : n+2 = n := bad.symm.trans h
  have f : 2 = 0 := cancel e
  exact Nat.noConfusion f

end FixedGrading
