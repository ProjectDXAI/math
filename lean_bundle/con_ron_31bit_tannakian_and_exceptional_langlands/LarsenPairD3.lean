/-!
# The (ℤ/4ℤ)² → SO₆ Larsen pair in the torus / Weyl-group model (zero-import, axiom-free)

Setting (see REPORT.md, Part II).  `T ⊂ SO₆(ℂ)` is the diagonal maximal torus in a hyperbolic
basis `e₁,f₁,e₂,f₂,e₃,f₃`; its cocharacter lattice is `ℤ³` and its 4-torsion `T[4] ≅ (ℤ/4)³`.
The Weyl group `W(D₃) = S₃ ⋉ (even sign changes)` has 24 elements.  Two homomorphisms
`ρ, ρ' : Γ → T` are `SO₆`-conjugate iff they differ by an element of `W` restricted to the
image, provided no root vanishes on the image (then `C_G(ρ(Γ))° = T` and `N_G(ρ(Γ)) ⊆ N_G(T)`),
and `ρ(γ), ρ'(γ)` are `SO₆`-conjugate iff they are `W`-conjugate in `T`.

The pair:  `S a b = (a, b, a + b)` is the image of `(ℤ/4)² → T[4]`, i.e. the characters
`(u, v, uv)` on the three hyperbolic planes, and `C` negates the first coordinate
(`u ↦ u⁻¹`, the reflection swapping `e₁ ↔ f₁`, an element of `O₆ ∖ SO₆`).

* `pointwise`  : for every `y ∈ S` some `w ∈ W` has `w y = C y`  (element-conjugacy).
* `not_global` : no single `w ∈ W` has `w y = C y` for all `y ∈ S` (no global conjugacy).
* `regular`    : every root `±eᵢ ± eⱼ` of `D₃` is non-trivial on `S` (so the W-criterion applies).
* `C_not_in_W` : `C` itself is not a Weyl group element (it is an odd sign change).

All arithmetic is on an explicit 4-element inductive type, so every proof is `decide` /
`rfl`, uses no `Nat` division, and depends on no axioms.
-/
namespace LarsenD3

inductive Z4 | z0 | z1 | z2 | z3
  deriving DecidableEq

def Z4.add : Z4 → Z4 → Z4
  | .z0, b => b
  | .z1, .z0 => .z1 | .z1, .z1 => .z2 | .z1, .z2 => .z3 | .z1, .z3 => .z0
  | .z2, .z0 => .z2 | .z2, .z1 => .z3 | .z2, .z2 => .z0 | .z2, .z3 => .z1
  | .z3, .z0 => .z3 | .z3, .z1 => .z0 | .z3, .z2 => .z1 | .z3, .z3 => .z2

def Z4.neg : Z4 → Z4
  | .z0 => .z0 | .z1 => .z3 | .z2 => .z2 | .z3 => .z1

def Z4.all : List Z4 := [.z0, .z1, .z2, .z3]

/-- Hand-written decision procedure for `∀ a : Z4, p a` (no `Fintype`, no axioms). -/
instance Z4.decidableForall (p : Z4 → Prop) [DecidablePred p] : Decidable (∀ a, p a) :=
  if h : p .z0 ∧ p .z1 ∧ p .z2 ∧ p .z3 then
    isTrue fun a => match a with
      | .z0 => h.1 | .z1 => h.2.1 | .z2 => h.2.2.1 | .z3 => h.2.2.2
  else isFalse fun h' => h ⟨h' .z0, h' .z1, h' .z2, h' .z3⟩

/-- Hand-written decision procedure for `∃ a : Z4, p a`. -/
instance Z4.decidableExists (p : Z4 → Prop) [DecidablePred p] : Decidable (∃ a, p a) :=
  if h : p .z0 ∨ p .z1 ∨ p .z2 ∨ p .z3 then
    isTrue (match h with
      | .inl h => ⟨.z0, h⟩ | .inr (.inl h) => ⟨.z1, h⟩
      | .inr (.inr (.inl h)) => ⟨.z2, h⟩ | .inr (.inr (.inr h)) => ⟨.z3, h⟩)
  else isFalse fun ⟨a, ha⟩ => h (match a, ha with
      | .z0, ha => .inl ha | .z1, ha => .inr (.inl ha)
      | .z2, ha => .inr (.inr (.inl ha)) | .z3, ha => .inr (.inr (.inr ha)))

theorem Z4.forall_of_all {p : Z4 → Prop} (h0 : p .z0) (h1 : p .z1) (h2 : p .z2) (h3 : p .z3) :
    ∀ a, p a
  | .z0 => h0 | .z1 => h1 | .z2 => h2 | .z3 => h3

theorem Z4.add_comm : ∀ a b : Z4, a.add b = b.add a := by decide
theorem Z4.add_assoc : ∀ a b c : Z4, (a.add b).add c = a.add (b.add c) := by decide
theorem Z4.add_neg : ∀ a : Z4, a.add a.neg = .z0 := by decide

/-- A point of the 4-torsion `T[4] ≅ (ℤ/4)³` of the torus of `SO₆`, in cocharacter coordinates. -/
abbrev V := Z4 × Z4 × Z4

/-- The image of `(a, b) ∈ (ℤ/4)²`: characters `(u, v, uv)` on the three hyperbolic planes. -/
def S (a b : Z4) : V := (a, b, a.add b)

/-- The odd sign change `(y₁, y₂, y₃) ↦ (-y₁, y₂, y₃)`: conjugation by the reflection `e₁ ↔ f₁`. -/
def C (y : V) : V := (y.1.neg, y.2.1, y.2.2)

/-- The six coordinate permutations (the `S₃` part of `W(D₃)`). -/
def perms : List (V → V) :=
  [ fun y => (y.1, y.2.1, y.2.2), fun y => (y.1, y.2.2, y.2.1),
    fun y => (y.2.1, y.1, y.2.2), fun y => (y.2.1, y.2.2, y.1),
    fun y => (y.2.2, y.1, y.2.1), fun y => (y.2.2, y.2.1, y.1) ]

/-- The four even sign changes (the `(ℤ/2)²` part of `W(D₃)`). -/
def evenSigns : List (V → V) :=
  [ fun y => y,
    fun y => (y.1.neg, y.2.1.neg, y.2.2),
    fun y => (y.1.neg, y.2.1, y.2.2.neg),
    fun y => (y.1, y.2.1.neg, y.2.2.neg) ]

/-- The Weyl group `W(D₃)` acting on `T[4]`, as an explicit list of 24 maps. -/
def W : List (V → V) := perms.flatMap fun p => evenSigns.map fun s => fun y => s (p y)

theorem W_length : W.length = 24 := by decide

/-- Element-conjugacy: every `y = S a b` is moved to `C y` by some Weyl element. -/
theorem pointwise : ∀ a b : Z4, ∃ w ∈ W, w (S a b) = C (S a b) := by decide

/-- Bool form of `pointwise`, checked by one kernel evaluation. -/
theorem pointwise_bool :
    (Z4.all.all fun a => Z4.all.all fun b => W.any fun w => w (S a b) == C (S a b)) = true := by
  decide

/-- No global conjugacy: every Weyl element fails on some `y ∈ S`. -/
theorem not_global : ∀ w ∈ W, ∃ a b : Z4, w (S a b) ≠ C (S a b) := by decide

/-- Bool form of `not_global`. -/
theorem not_global_bool :
    (W.all fun w => Z4.all.any fun a => Z4.all.any fun b => !(w (S a b) == C (S a b))) = true := by
  decide

/-- The twelve roots `±eᵢ ± eⱼ` of `D₃`, as functionals `T[4] → ℤ/4`. -/
def roots : List (V → Z4) :=
  [ fun y => y.1.add y.2.1,          fun y => y.1.add y.2.1.neg,
    fun y => y.1.neg.add y.2.1,      fun y => y.1.neg.add y.2.1.neg,
    fun y => y.1.add y.2.2,          fun y => y.1.add y.2.2.neg,
    fun y => y.1.neg.add y.2.2,      fun y => y.1.neg.add y.2.2.neg,
    fun y => y.2.1.add y.2.2,        fun y => y.2.1.add y.2.2.neg,
    fun y => y.2.1.neg.add y.2.2,    fun y => y.2.1.neg.add y.2.2.neg ]

theorem roots_length : roots.length = 12 := by decide

/-- Regularity: no root of `D₃` vanishes identically on `S`, hence `C_{SO₆}(S)° = T`. -/
theorem regular : ∀ r ∈ roots, ∃ a b : Z4, r (S a b) ≠ .z0 := by decide

/-- `C` is not itself a Weyl element (it is an odd sign change). -/
theorem C_not_in_W : ∀ w ∈ W, ∃ a b c : Z4, w (a, b, c) ≠ C (a, b, c) := by decide

/-- Witness for the failure: the all-odd direction is absent from `S`, which is why the
pointwise conjugators exist. Every `S a b` has a coordinate in `{0, 2}`. -/
theorem some_coordinate_in_two_torsion :
    ∀ a b : Z4, (S a b).1.add (S a b).1 = .z0 ∨ (S a b).2.1.add (S a b).2.1 = .z0 ∨
      (S a b).2.2.add (S a b).2.2 = .z0 := by decide

/-- Conversely, in full `T[4]` the odd sign change is detected: the all-odd vector `(1,1,1)`
has no Weyl conjugate equal to `C (1,1,1) = (3,1,1)`. -/
theorem all_odd_obstruction : ¬ ∃ w ∈ W, w (.z1, .z1, .z1) = C (.z1, .z1, .z1) := by decide

end LarsenD3
