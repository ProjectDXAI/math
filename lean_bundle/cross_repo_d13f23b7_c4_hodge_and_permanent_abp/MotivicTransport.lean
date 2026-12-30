/- An elementary calculus of projector summands, comparison data and fixed
classes. No choice of basis or existence of a cycle is implicit. -/
namespace MotivicTransport

universe u v w t s
variable {G : Type u} {V : Type v} {W : Type w} {A : Type t} {B : Type s}

structure Summand (G : Type u) (V : Type v) where
  p : V → V
  idem : ∀ x, p (p x) = p x
  act : G → V → V

def Fixed (M : Summand G V) (x : V) := M.p x = x ∧ ∀ g, M.act g x = x

structure Realizes (M : Summand G V) (ρ : G → A → A) (ι : A → V) : Prop where
  inject : ∀ {x y}, ι x = ι y → x = y
  range : ∀ x, M.p x = x ↔ ∃ y, ι y = x
  inter : ∀ g x, ι (ρ g x) = M.act g (ι x)

variable {M : Summand G V} {N : Summand G W}
  {ρ : G → A → A} {ι : A → V}

theorem fixed_iff (h : Realizes M ρ ι) (y : A) :
    Fixed M (ι y) ↔ ∀ g, ρ g y = y := by
  constructor
  · intro q g
    exact h.inject ((h.inter g y).trans (q.2 g))
  · intro q
    exact ⟨(h.range _).mpr ⟨y,rfl⟩, fun g => (h.inter g y).symm.trans (congrArg ι (q g))⟩

theorem fixed_range (h : Realizes M ρ ι) (x : V) :
    Fixed M x ↔ ∃ y, (∀ g, ρ g y = y) ∧ ι y = x := by
  constructor
  · intro q
    obtain ⟨y,rfl⟩ := (h.range x).mp q.1
    exact ⟨y,(fixed_iff h y).mp q,rfl⟩
  · rintro ⟨y,q,rfl⟩
    exact (fixed_iff h y).mpr q

theorem unique_class (h : Realizes M ρ ι) (x : V) (hx : Fixed M x) :
    ∃ y, (∀ g, ρ g y = y) ∧ ι y = x ∧ ∀ z, ι z = x → z = y := by
  obtain ⟨y,q,r⟩ := (fixed_range h x).mp hx
  exact ⟨y,q,r,fun _ t => h.inject (t.trans r.symm)⟩

structure Arrow (M : Summand G V) (N : Summand G W) where
  run : V → W
  cut : ∀ x, N.p (run (M.p x)) = run x
  commute : ∀ g x, M.p x = x → run (M.act g x) = N.act g (run x)

theorem source_cut (f : Arrow M N) (x : V) : f.run (M.p x) = f.run x :=
  (f.cut (M.p x)).symm.trans ((congrArg (fun z => N.p (f.run z)) (M.idem x)).trans (f.cut x))

theorem target_cut (f : Arrow M N) (x : V) : N.p (f.run x) = f.run x :=
  (congrArg N.p (source_cut f x)).symm.trans (f.cut x)

theorem sends_fixed (f : Arrow M N) {x : V} (hx : Fixed M x) :
    Fixed N (f.run x) :=
  ⟨target_cut f x,fun g => (f.commute g x hx.1).symm.trans (congrArg f.run (hx.2 g))⟩

theorem transfer_class {σ : G → B → B} {j : B → W}
    (f : Arrow M N) (a : Realizes M ρ ι) (b : Realizes N σ j)
    (x : A) (q : ∀ g, ρ g x = x) :
    ∃ y, (∀ g, σ g y = y) ∧ j y = f.run (ι x) ∧ ∀ z, j z = f.run (ι x) → z = y :=
  unique_class b _ (sends_fixed f ((fixed_iff a x).mpr q))

theorem bijection (f : Arrow M N) (t : Arrow N M)
    (left : ∀ x, t.run (f.run x) = M.p x)
    (right : ∀ y, f.run (t.run y) = N.p y) {y : W} (hy : Fixed N y) :
    ∃ x, Fixed M x ∧ f.run x = y ∧ ∀ z, Fixed M z → f.run z = y → z = x := by
  refine ⟨t.run y,sends_fixed t hy,(right y).trans hy.1,?_⟩
  intro z hz eq
  exact hz.1.symm.trans ((left z).symm.trans (congrArg t.run eq))

theorem recover_composite (f : Arrow M N) (t : Arrow N M)
    (b : A → V) (gen : ∀ x, ∃ i, b i = M.p x)
    (inv : ∀ i, t.run (f.run (b i)) = b i) (x : V) : t.run (f.run x) = M.p x := by
  obtain ⟨i,h⟩ := gen x
  have e := inv i
  rw [h,source_cut] at e
  exact e

/- Naturality of the inverse follows from the forward map. -/
variable (a : G → V → V) (b : G → W → W) (L : V → W) (D : W → V)

theorem inverse_natural
    (left : ∀ x, D (L x) = x) (right : ∀ y, L (D y) = y)
    (nat : ∀ g x, L (a g x) = b g (L x)) (g : G) (y : W) :
    D (b g y) = a g (D y) := by
  exact (congrArg (fun z => D (b g z)) (right y).symm).trans
    ((congrArg D (nat g (D y)).symm).trans (left _))

theorem inverse_class
    (left : ∀ x, D (L x) = x) (right : ∀ y, L (D y) = y)
    (nat : ∀ g x, L (a g x) = b g (L x))
    (hdg alg : A → Prop) (cl : A → W → V)
    (realize : ∀ f : W → V, (∀ g y, f (b g y) = a g (f y)) →
      ∃ z, hdg z ∧ ∀ y, cl z y = f y)
    (cycle : ∀ z, hdg z → alg z) :
    ∃ z, alg z ∧ (∀ x, cl z (L x) = x) ∧ (∀ y, L (cl z y) = y) := by
  obtain ⟨z,h,e⟩ := realize D (inverse_natural a b L D left right nat)
  exact ⟨z,cycle z h,fun x => (e _).trans (left x),fun y => (congrArg L (e y)).trans (right y)⟩

theorem unique_inverse (left : ∀ x, D (L x) = x) (other : W → V)
    (h : ∀ y, L (other y) = y) (y : W) : other y = D y :=
  (left (other y)).symm.trans (congrArg D (h y))

/- Complementary basis indices and reciprocal scalars. -/
def flip {I K : Type} (r : I → I) (s : I → K → K) (x : I × K) := (r x.1, s x.1 x.2)

theorem flip_twice {I K : Type} (r : I → I) (s : I → K → K)
    (rev : ∀ i, r (r i) = i) (recip : ∀ i a, s (r i) (s i a) = a)
    (x : I × K) : flip r s (flip r s x) = x := by
  cases x with
  | mk i v => exact congr (congrArg Prod.mk (rev i)) (recip i v)

theorem self_dual (q : V → V → Prop) (star : V → V)
    (inv : ∀ x, star (star x) = x)
    (adj : ∀ x y, q (star x) y ↔ q x (star y)) (x y : V) :
    q (star x) (star y) ↔ q x y := by
  apply (adj x (star y)).trans
  rw [inv]

end MotivicTransport
