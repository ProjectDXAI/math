/- Eight gluing bits for the E8 sign frame.
   The four generator supports are 225, 210, 180, 120, low bit first.
   Coordinates 0..3 have one occurrence each. Coordinates 4..7 each
   occur three times, ordered as BCD, CDA, DAB, ABC respectively.
   A change of frame toggles all occurrences of a coordinate at once. -/
set_option autoImplicit false
namespace SignDecoder

inductive Four where | A | B | C | D
open Four
abbrev Pair := Bool × Bool
structure Path where
  x : Bool
  y : Bool
  z : Bool

def adjacent (p : Path) : Pair := (xor p.x p.y, xor p.y p.z)
def flip (b : Bool) (p : Path) : Path := ⟨xor b p.x, xor b p.y, xor b p.z⟩
def sectionOf (u : Pair) : Path := ⟨false,u.1,xor u.1 u.2⟩

theorem every_pair (u : Pair) : adjacent (sectionOf u) = u := by
  obtain ⟨a,b⟩ := u
  cases a <;> cases b <;> rfl

theorem unchanged (b : Bool) (p : Path) : adjacent (flip b p) = adjacent p := by
  obtain ⟨x,y,z⟩ := p
  cases b <;> cases x <;> cases y <;> cases z <;> rfl

theorem normalize (p : Path) : sectionOf (adjacent p) = flip p.x p := by
  obtain ⟨x,y,z⟩ := p
  cases x <;> cases y <;> cases z <;> rfl

theorem compose (a b : Bool) (p : Path) : flip a (flip b p) = flip (xor a b) p := by
  obtain ⟨x,y,z⟩ := p
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> rfl

theorem cancel (b : Bool) (p : Path) : flip b (flip b p) = p := by
  obtain ⟨x,y,z⟩ := p
  cases b <;> cases x <;> cases y <;> cases z <;> rfl

theorem glue_path (p q : Path) (h : adjacent p = adjacent q) :
    q = flip (xor q.x p.x) p := by
  have e := congrArg sectionOf h
  rw [normalize, normalize] at e
  exact ((cancel q.x q).symm.trans
    (congrArg (flip q.x) e.symm)).trans (compose _ _ _)

structure Labels where
  single : Four → Bool
  triple : Four → Path

def commonFrame (s t : Labels) : Prop :=
  ∃ a b : Four → Bool, ∀ i, t.single i = xor (a i) (s.single i) ∧
    t.triple i = flip (b i) (s.triple i)

def cut (s : Labels) (i : Four) := adjacent (s.triple i)

theorem frame_iff (s t : Labels) :
    commonFrame s t ↔ ∀ i, cut s i = cut t i := by
  constructor
  · intro h
    obtain ⟨a,b,h⟩ := h
    intro i
    unfold cut
    rw [(h i).2, unchanged]
  · intro h
    refine ⟨fun i => xor (t.single i) (s.single i),
      fun i => xor (t.triple i).x (s.triple i).x, ?_⟩
    intro i
    refine ⟨?_,glue_path _ _ (h i)⟩
    have triv : ∀ x y : Bool, x = xor (xor x y) y := by
      intro x y
      cases x <;> cases y <;> rfl
    exact triv _ _

-- Edges AB, BC, CD, DA, with bit coordinates (6,7), (4,7),
-- (4,5), (5,6). The first path A is coordinate 4.
def wire (p : Four → Pair) : Four → Pair
  | A => ((p C).2,(p D).1)
  | B => ((p A).1,(p D).2)
  | C => ((p A).2,(p B).1)
  | D => ((p B).2,(p C).1)

def unwire (q : Four → Pair) : Four → Pair
  | A => ((q B).1,(q C).1)
  | B => ((q C).2,(q D).1)
  | C => ((q D).2,(q A).1)
  | D => ((q A).2,(q B).2)

theorem left_inverse (p : Four → Pair) (i : Four) : unwire (wire p) i = p i := by
  cases i <;> rfl

theorem right_inverse (p : Four → Pair) (i : Four) : wire (unwire p) i = p i := by
  cases i <;> rfl

theorem wire_ext (p q : Four → Pair) (h : ∀ i, p i = q i) (i : Four) :
    wire p i = wire q i := by
  unfold wire
  rw [h A,h B,h C,h D]

theorem unwire_ext (p q : Four → Pair) (h : ∀ i, p i = q i) (i : Four) :
    unwire p i = unwire q i := by
  unfold unwire
  rw [h A,h B,h C,h D]

-- The four coefficients are the common term and three root sums
-- in the Chevalley bracket computation, for sixth-root phases.
def coeffs : Four → Int × Int × Int × Int
  | A => (-6,1,-2,8)
  | B => (0,-4,-8,-2)
  | C => (-6,-8,2,1)
  | D => (0,4,-2,8)

def signed (a : Bool) (x : Int) := bif a then -x else x
def value (i : Four) (p : Pair) : Int :=
  let (d,x,y,z) := coeffs i
  d + signed p.1 x + signed p.2 y + signed (xor p.1 p.2) z

def same : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | .negSucc _, .ofNat _ => false
  | .ofNat _, .negSucc _ => false

def decode (i : Four) (n : Int) : Pair :=
  bif same n (value i (false,false)) then (false,false)
  else bif same n (value i (true,false)) then (true,false)
  else bif same n (value i (false,true)) then (false,true)
  else (true,true)

theorem decode_value (i : Four) (u : Pair) : decode i (value i u) = u := by
  obtain ⟨a,b⟩ := u
  cases i <;> cases a <;> cases b <;> rfl

def observe (s : Labels) (i : Four) : Int := value i (wire (cut s) i)

theorem four_traces (s t : Labels) :
    (∀ i, observe s i = observe t i) ↔ commonFrame s t := by
  constructor
  · intro e
    apply (frame_iff s t).mpr
    have h : ∀ i, wire (cut s) i = wire (cut t) i := by
      intro i
      have d := congrArg (decode i) (e i)
      unfold observe at d
      rw [decode_value,decode_value] at d
      exact d
    intro i
    exact (left_inverse (cut s) i).symm.trans
      ((unwire_ext _ _ h i).trans (left_inverse (cut t) i))
  · intro h i
    exact congrArg (value i) (wire_ext _ _ ((frame_iff s t).mp h) i)

theorem all_signatures (p : Four → Pair) :
    ∃ s : Labels, ∀ i, observe s i = value i (p i) := by
  let s : Labels := ⟨fun _ => false,fun i => sectionOf (unwire p i)⟩
  refine ⟨s, ?_⟩
  intro i
  have h : ∀ j, cut s j = unwire p j := fun j => every_pair (unwire p j)
  exact congrArg (value i) ((wire_ext _ _ h i).trans (right_inverse p i))

-- Setting all four torus inputs to one collapses the last three rows.
def raw (p : Pair) : Int :=
  signed p.1 (-64) + signed p.2 (-64) + signed (xor p.1 p.2) (-64)

theorem lost_orientations : raw (true,false) = raw (false,true) ∧
    raw (true,false) = raw (true,true) ∧ raw (false,false) = -192 ∧
    raw (true,true) = 64 := ⟨rfl,rfl,rfl,rfl⟩
end SignDecoder
