/-!
# OrbitSplitting.lean  (zero imports, zero axioms, no numerals)

The abstract mechanism behind element-conjugate but globally non-conjugate homomorphisms
into SO_{2n}:  G = O_{2n} acts by conjugation on X (elements, or families of elements),
H = SO_{2n} is the kernel of the sign character sgn = det.  Everything below is stated for an
abstract group `G` acting on a type `X`, with an abstract sign character `sgn : G → Bool`.

Main results
* `twist_in_HOrbit_iff`   : for odd g, g·x lies in the H-orbit of x  ⟺  Stab_G(x) contains an odd
                             element  (the O/SO orbit-splitting dichotomy).
* `orbit_two_pieces`      : every G-orbit is the union of the H-orbit of x and that of g·x.
* `SemiInvariant.not_conj`: a semi-invariant value f x ≠ -f x (polarised Pfaffian) certifies that
                             x and g·x are NOT H-conjugate.
* `global_iff_common_odd_stabiliser`, `local_iff_pointwise_odd_stabilisers`:
   for a family φ : I → X (a homomorphism Γ → G is such a family) the global twist-conjugacy is
   "∃ odd s, ∀ i, s fixes φ i" while local (element-)conjugacy is "∀ i, ∃ odd s fixing φ i".
   The local/global gap is exactly this quantifier exchange.
-/
namespace GCodes

structure Group (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul : ∀ a, mul (inv a) a = one

namespace Group
variable {G : Type} (S : Group G)

theorem mul_inv (a : G) : S.mul a (S.inv a) = S.one := by
  have h : S.mul (S.inv (S.mul a (S.inv a))) (S.mul (S.mul a (S.inv a)) (S.mul a (S.inv a)))
      = S.mul a (S.inv a) := by
    rw [← S.assoc, S.inv_mul, S.one_mul]
  have h2 : S.mul (S.mul a (S.inv a)) (S.mul a (S.inv a)) = S.mul a (S.inv a) := by
    rw [S.assoc, ← S.assoc (S.inv a), S.inv_mul, S.one_mul]
  rw [h2, S.inv_mul] at h
  exact h.symm

theorem mul_one (a : G) : S.mul a S.one = a := by
  rw [← S.inv_mul a, ← S.assoc, S.mul_inv, S.one_mul]

theorem inv_inv (a : G) : S.inv (S.inv a) = a := by
  have h := S.mul_inv (S.inv a)
  calc S.inv (S.inv a) = S.mul S.one (S.inv (S.inv a)) := (S.one_mul _).symm
    _ = S.mul (S.mul a (S.inv a)) (S.inv (S.inv a)) := by rw [S.mul_inv]
    _ = S.mul a (S.mul (S.inv a) (S.inv (S.inv a))) := S.assoc _ _ _
    _ = S.mul a S.one := by rw [h]
    _ = a := S.mul_one a

theorem inv_mul_rev (a b : G) : S.inv (S.mul a b) = S.mul (S.inv b) (S.inv a) := by
  have h : S.mul (S.mul (S.inv b) (S.inv a)) (S.mul a b) = S.one := by
    rw [S.assoc, ← S.assoc (S.inv a), S.inv_mul, S.one_mul, S.inv_mul]
  calc S.inv (S.mul a b) = S.mul S.one (S.inv (S.mul a b)) := (S.one_mul _).symm
    _ = S.mul (S.mul (S.mul (S.inv b) (S.inv a)) (S.mul a b)) (S.inv (S.mul a b)) := by rw [h]
    _ = S.mul (S.mul (S.inv b) (S.inv a)) (S.mul (S.mul a b) (S.inv (S.mul a b))) := S.assoc _ _ _
    _ = S.mul (S.inv b) (S.inv a) := by rw [S.mul_inv, S.mul_one]
end Group

/-- Boolean xor, written out so that no numeral or library lemma is needed. -/
def xorB : Bool → Bool → Bool
  | true, b => !b
  | false, b => b

theorem xorB_self (a : Bool) : xorB a a = false := by cases a <;> rfl
theorem xorB_eq_false {a b : Bool} (h : xorB a b = false) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- A left action of the group `S` on `X`. -/
structure Action {G : Type} (S : Group G) (X : Type) where
  act : G → X → X
  one_act : ∀ x, act S.one x = x
  mul_act : ∀ g h x, act (S.mul g h) x = act g (act h x)

/-- A sign character (homomorphism onto the two-element group); its kernel H has index two. -/
structure Sign {G : Type} (S : Group G) where
  sgn : G → Bool
  map_mul : ∀ a b, sgn (S.mul a b) = xorB (sgn a) (sgn b)

namespace Sign
variable {G : Type} {S : Group G} (χ : Sign S)

theorem sgn_one : χ.sgn S.one = false := by
  have h := χ.map_mul S.one S.one
  rw [S.one_mul, xorB_self] at h
  exact h

theorem sgn_inv (g : G) : χ.sgn (S.inv g) = χ.sgn g := by
  have h := χ.map_mul (S.inv g) g
  rw [S.inv_mul, χ.sgn_one] at h
  exact xorB_eq_false h.symm
end Sign

section Splitting
variable {G X : Type} {S : Group G} (A : Action S X) (χ : Sign S)

/-- `y` lies in the H-orbit of `x`, H = kernel of the sign character. -/
def HOrbit (x y : X) : Prop := ∃ h, χ.sgn h = false ∧ A.act h x = y

/-- Orbit splitting: for odd `g`, the twist `g·x` is H-conjugate to `x` iff some odd element
stabilises `x`  (for O_{2n} ⊃ SO_{2n}: iff Z_O(x) ⊄ SO_{2n}). -/
theorem twist_in_HOrbit_iff (x : X) (g : G) (hg : χ.sgn g = true) :
    HOrbit A χ x (A.act g x) ↔ ∃ s, A.act s x = x ∧ χ.sgn s = true := by
  constructor
  · intro ⟨h, hh, hx⟩
    refine ⟨S.mul (S.inv g) h, ?_, ?_⟩
    · rw [A.mul_act, hx, ← A.mul_act, S.inv_mul, A.one_act]
    · rw [χ.map_mul, χ.sgn_inv, hg, hh]; rfl
  · intro ⟨s, hs, hso⟩
    refine ⟨S.mul g s, ?_, ?_⟩
    · rw [χ.map_mul, hg, hso]; rfl
    · rw [A.mul_act, hs]

/-- Every point `u·x` of the G-orbit lies in the H-orbit of `x` or in the H-orbit of `g·x`:
a G-orbit is the union of at most two H-orbits. -/
theorem orbit_two_pieces (x : X) (g : G) (hg : χ.sgn g = true) (u : G) :
    HOrbit A χ x (A.act u x) ∨ HOrbit A χ (A.act g x) (A.act u x) := by
  cases hu : χ.sgn u with
  | false => exact Or.inl ⟨u, hu, rfl⟩
  | true =>
    refine Or.inr ⟨S.mul u (S.inv g), ?_, ?_⟩
    · rw [χ.map_mul, χ.sgn_inv, hu, hg]; rfl
    · rw [← A.mul_act, S.assoc, S.inv_mul, S.mul_one]

/-- If the stabiliser of `x` is contained in H (no odd element fixes `x`), the two pieces are
disjoint: the G-orbit splits into exactly two H-orbits. -/
theorem pieces_disjoint (x : X) (g : G) (hg : χ.sgn g = true)
    (hstab : ∀ s, A.act s x = x → χ.sgn s = false) (y : X) :
    HOrbit A χ x y → HOrbit A χ (A.act g x) y → False := by
  intro ⟨h, hh, hy⟩ ⟨h', hh', hy'⟩
  -- s := h⁻¹ h' g  stabilises x and is odd.
  have hs : A.act (S.mul (S.inv h) (S.mul h' g)) x = x := by
    rw [A.mul_act, A.mul_act, hy', ← hy, ← A.mul_act, S.inv_mul, A.one_act]
  have := hstab _ hs
  rw [χ.map_mul, χ.map_mul, χ.sgn_inv, hh, hh', hg] at this
  exact absurd this (by decide)

/-- Semi-invariants: constant on H-orbits, negated by odd elements (polarised Pfaffians for
O_{2n} ⊃ SO_{2n}). `neg` is an arbitrary self-map of the value type `R`. -/
structure SemiInvariant (R : Type) (neg : R → R) where
  f : X → R
  even_inv : ∀ h x, χ.sgn h = false → f (A.act h x) = f x
  odd_neg : ∀ g x, χ.sgn g = true → f (A.act g x) = neg (f x)

theorem SemiInvariant.certificate {R : Type} {neg : R → R} (F : SemiInvariant A χ R neg)
    (x : X) (g : G) (hg : χ.sgn g = true) (hc : HOrbit A χ x (A.act g x)) :
    F.f x = neg (F.f x) := by
  have ⟨h, hh, hx⟩ := hc
  have e1 : F.f x = F.f (A.act h x) := (F.even_inv h x hh).symm
  have e2 : F.f (A.act h x) = F.f (A.act g x) := by rw [hx]
  exact e1.trans (e2.trans (F.odd_neg g x hg))

/-- A nonzero semi-invariant value (f x ≠ -f x) certifies non-conjugacy of x and its twist. -/
theorem SemiInvariant.not_conj {R : Type} {neg : R → R} (F : SemiInvariant A χ R neg)
    (x : X) (g : G) (hg : χ.sgn g = true) (hne : F.f x ≠ neg (F.f x)) :
    ¬ HOrbit A χ x (A.act g x) :=
  fun hc => hne (SemiInvariant.certificate A χ F x g hg hc)

/-- Families φ : I → X (e.g. a homomorphism Γ → G as the family of its values).
Global twist-conjugacy: one even element moves every φ i to g·φ i. -/
def GlobalTwistConj {I : Type} (φ : I → X) (g : G) : Prop :=
  ∃ h, χ.sgn h = false ∧ ∀ i, A.act h (φ i) = A.act g (φ i)

/-- Local (element-)twist-conjugacy: each φ i separately is H-conjugate to g·φ i. -/
def LocalTwistConj {I : Type} (φ : I → X) (g : G) : Prop :=
  ∀ i, HOrbit A χ (φ i) (A.act g (φ i))

theorem global_imp_local {I : Type} (φ : I → X) (g : G) :
    GlobalTwistConj A χ φ g → LocalTwistConj A χ φ g :=
  fun ⟨h, hh, hφ⟩ i => ⟨h, hh, hφ i⟩

theorem global_iff_common_odd_stabiliser {I : Type} (φ : I → X) (g : G) (hg : χ.sgn g = true) :
    GlobalTwistConj A χ φ g ↔ ∃ s, χ.sgn s = true ∧ ∀ i, A.act s (φ i) = φ i := by
  constructor
  · intro ⟨h, hh, hφ⟩
    refine ⟨S.mul (S.inv g) h, ?_, fun i => ?_⟩
    · rw [χ.map_mul, χ.sgn_inv, hg, hh]; rfl
    · rw [A.mul_act, hφ i, ← A.mul_act, S.inv_mul, A.one_act]
  · intro ⟨s, hso, hs⟩
    refine ⟨S.mul g s, ?_, fun i => ?_⟩
    · rw [χ.map_mul, hg, hso]; rfl
    · rw [A.mul_act, hs i]

theorem local_iff_pointwise_odd_stabilisers {I : Type} (φ : I → X) (g : G) (hg : χ.sgn g = true) :
    LocalTwistConj A χ φ g ↔ ∀ i, ∃ s, χ.sgn s = true ∧ A.act s (φ i) = φ i := by
  constructor
  · intro hl i
    have ⟨s, hs, hso⟩ := (twist_in_HOrbit_iff A χ (φ i) g hg).mp (hl i)
    exact ⟨s, hso, hs⟩
  · intro hp i
    have ⟨s, hso, hs⟩ := hp i
    exact (twist_in_HOrbit_iff A χ (φ i) g hg).mpr ⟨s, hs, hso⟩

/-- Two-piece decomposition for families: a G-conjugate of φ is H-conjugate to φ or to g·φ. -/
theorem family_two_pieces {I : Type} (φ : I → X) (g : G) (hg : χ.sgn g = true) (u : G) :
    (∃ h, χ.sgn h = false ∧ ∀ i, A.act h (φ i) = A.act u (φ i)) ∨
    (∃ h, χ.sgn h = false ∧ ∀ i, A.act h (A.act g (φ i)) = A.act u (φ i)) := by
  cases hu : χ.sgn u with
  | false => exact Or.inl ⟨u, hu, fun _ => rfl⟩
  | true =>
    refine Or.inr ⟨S.mul u (S.inv g), ?_, fun i => ?_⟩
    · rw [χ.map_mul, χ.sgn_inv, hu, hg]; rfl
    · rw [← A.mul_act, S.assoc, S.inv_mul, S.mul_one]
end Splitting

end GCodes
