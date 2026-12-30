/-!
# CoveringAndTwoSubgroups.lean  (zero imports, zero axioms, no numerals)

Why the smallest abelian Larsen pair in an even orthogonal group lives in SO_6 with Γ = (Z/4)²:
for φ : A → SO_{2n} with V = ⊕_j (χ_j ⊕ χ_j⁻¹) the twist pair (φ, cφc) is element-conjugate iff
A = ⋃_j ker(χ_j²)  (every element has an eigenvalue ±1), and is non-conjugate iff no χ_j² = 1.

* `two_subgroups_miss`, `cover_two_implies` : a group is never the union of two proper subgroups
   (so n = 2, i.e. SO_4, admits no abelian Larsen pair of this kind).
* `flip_flip_of_selfneg` : constructive half of the eigenvalue criterion in the sign-flip (Weyl)
   model: if 2x_j = 0 then the odd twist flip_{i₀} x is reached from x by the EVEN element
   flip_j ∘ flip_{i₀}.
* `three_kernels_cover`, `two_kernels_fail_*`, `chars_not_order_two`, `pointwise_twist_realised` :
   exhaustive verification for (Z/4)² with χ₁ = a, χ₂ = b, χ₃ = a + b (hand-built Z/4, no numerals,
   no `noConfusion`: constructor disequalities come from a Prop-valued equality table).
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
end Group

structure Subgroup {G : Type} (S : Group G) where
  mem : G → Prop
  mul_mem : ∀ a b, mem a → mem b → mem (S.mul a b)
  inv_mem : ∀ a, mem a → mem (S.inv a)

namespace Subgroup
variable {G : Type} {S : Group G} (H : Subgroup S)

theorem mem_of_mul_mem_left {a b : G} (ha : H.mem a) (hab : H.mem (S.mul a b)) : H.mem b := by
  have h := H.mul_mem _ _ (H.inv_mem a ha) hab
  rw [← S.assoc, S.inv_mul, S.one_mul] at h
  exact h

theorem mem_of_mul_mem_right {a b : G} (hb : H.mem b) (hab : H.mem (S.mul a b)) : H.mem a := by
  have h := H.mul_mem _ _ hab (H.inv_mem b hb)
  rw [S.assoc, S.mul_inv, S.mul_one] at h
  exact h
end Subgroup

/-- Given a ∈ H₁ \ H₂ and b ∈ H₂ \ H₁, the product ab lies in neither subgroup. -/
theorem two_subgroups_miss {G : Type} {S : Group G} (H₁ H₂ : Subgroup S) {a b : G}
    (ha1 : H₁.mem a) (ha2 : ¬ H₂.mem a) (hb2 : H₂.mem b) (hb1 : ¬ H₁.mem b) :
    ¬ H₁.mem (S.mul a b) ∧ ¬ H₂.mem (S.mul a b) :=
  ⟨fun h => hb1 (H₁.mem_of_mul_mem_left ha1 h), fun h => ha2 (H₂.mem_of_mul_mem_right hb2 h)⟩

/-- Covering form: if every element lies in H₁ or H₂ then for a ∈ H₁, b ∈ H₂ we get a ∈ H₂ or
b ∈ H₁ (so one subgroup contains the other: no group is a union of two proper subgroups). -/
theorem cover_two_implies {G : Type} {S : Group G} (H₁ H₂ : Subgroup S)
    (hcov : ∀ g, H₁.mem g ∨ H₂.mem g) {a b : G} (ha : H₁.mem a) (hb : H₂.mem b) :
    H₂.mem a ∨ H₁.mem b :=
  match hcov (S.mul a b) with
  | Or.inl h => Or.inr (H₁.mem_of_mul_mem_left ha h)
  | Or.inr h => Or.inl (H₂.mem_of_mul_mem_right hb h)

section Flip
variable {I Z : Type} [DecidableEq I] (neg : Z → Z)

/-- Sign flip of the j-th coordinate (a reflection in O_{2n} acting on the torus coordinates). -/
def flip (j : I) (x : I → Z) : I → Z := fun i => if i = j then neg (x i) else x i

/-- If 2x_j = 0 (x_j = -x_j), then flip_j ∘ flip_{i₀} agrees with flip_{i₀} on x pointwise:
the odd twist of x is realised by an even signed permutation. -/
theorem flip_flip_of_selfneg (i₀ j : I) (x : I → Z) (hj : neg (x j) = x j) (i : I) :
    flip neg j (flip neg i₀ x) i = flip neg i₀ x i := by
  unfold flip
  cases Decidable.em (i = j) with
  | inl h =>
    rw [ite_eq_left h]
    subst h
    cases Decidable.em (i = i₀) with
    | inl h0 => rw [ite_eq_left h0, hj, hj]
    | inr h0 => rw [ite_eq_right h0, hj]
  | inr h => rw [ite_eq_right h]
end Flip

/-- Z/4 built by hand. -/
inductive Z4 | z0 | z1 | z2 | z3

namespace Z4
def succ : Z4 → Z4
  | z0 => z1 | z1 => z2 | z2 => z3 | z3 => z0
def add : Z4 → Z4 → Z4
  | z0, b => b | z1, b => succ b | z2, b => succ (succ b) | z3, b => succ (succ (succ b))
def neg : Z4 → Z4
  | z0 => z0 | z1 => z3 | z2 => z2 | z3 => z1
/-- Prop-valued equality table (True on the diagonal), replacing `noConfusion`. -/
def eqP : Z4 → Z4 → Prop
  | z0, z0 => True | z0, z1 => False | z0, z2 => False | z0, z3 => False
  | z1, z0 => False | z1, z1 => True | z1, z2 => False | z1, z3 => False
  | z2, z0 => False | z2, z1 => False | z2, z2 => True | z2, z3 => False
  | z3, z0 => False | z3, z1 => False | z3, z2 => False | z3, z3 => True
theorem eqP_refl : ∀ a : Z4, eqP a a := by intro a; cases a <;> exact True.intro
theorem eqP_of_eq {a b : Z4} (h : a = b) : eqP a b := Eq.subst (motive := fun x => eqP a x) h (eqP_refl a)
instance decEq : DecidableEq Z4 := fun a b =>
  match a, b with
  | z0, z0 => isTrue rfl | z1, z1 => isTrue rfl | z2, z2 => isTrue rfl | z3, z3 => isTrue rfl
  | z0, z1 => isFalse (fun h => eqP_of_eq h) | z0, z2 => isFalse (fun h => eqP_of_eq h)
  | z0, z3 => isFalse (fun h => eqP_of_eq h) | z1, z0 => isFalse (fun h => eqP_of_eq h)
  | z1, z2 => isFalse (fun h => eqP_of_eq h) | z1, z3 => isFalse (fun h => eqP_of_eq h)
  | z2, z0 => isFalse (fun h => eqP_of_eq h) | z2, z1 => isFalse (fun h => eqP_of_eq h)
  | z2, z3 => isFalse (fun h => eqP_of_eq h) | z3, z0 => isFalse (fun h => eqP_of_eq h)
  | z3, z1 => isFalse (fun h => eqP_of_eq h) | z3, z2 => isFalse (fun h => eqP_of_eq h)
theorem add_neg : ∀ a : Z4, add a (neg a) = z0 := by intro a; cases a <;> rfl
theorem selfneg_iff_dbl : ∀ a : Z4, (neg a = a ↔ add a a = z0) := by intro a; cases a <;> decide
end Z4

/-- The three characters χ₁ = a, χ₂ = b, χ₃ = a + b of (Z/4)², and doubling. -/
def χ₁ (a _b : Z4) : Z4 := a
def χ₂ (_a b : Z4) : Z4 := b
def χ₃ (a b : Z4) : Z4 := Z4.add a b
def dbl (a : Z4) : Z4 := Z4.add a a

/-- (Z/4)² = ker χ₁² ∪ ker χ₂² ∪ ker χ₃²  (every element of φ((Z/4)²) ⊂ SO_6 has an eigenvalue ±1). -/
theorem three_kernels_cover :
    ∀ a b : Z4, dbl (χ₁ a b) = Z4.z0 ∨ dbl (χ₂ a b) = Z4.z0 ∨ dbl (χ₃ a b) = Z4.z0 := by
  intro a b; cases a <;> cases b <;> decide

theorem two_kernels_fail_12 : ¬ ∀ a b : Z4, dbl (χ₁ a b) = Z4.z0 ∨ dbl (χ₂ a b) = Z4.z0 :=
  fun h => absurd (h Z4.z1 Z4.z1) (by decide)
theorem two_kernels_fail_13 : ¬ ∀ a b : Z4, dbl (χ₁ a b) = Z4.z0 ∨ dbl (χ₃ a b) = Z4.z0 :=
  fun h => absurd (h Z4.z1 Z4.z2) (by decide)
theorem two_kernels_fail_23 : ¬ ∀ a b : Z4, dbl (χ₂ a b) = Z4.z0 ∨ dbl (χ₃ a b) = Z4.z0 :=
  fun h => absurd (h Z4.z2 Z4.z1) (by decide)

/-- No χ_j has order ≤ 2 (no real character: Z_{O_6}(φ) ⊂ SO_6, the twist pair is non-conjugate). -/
theorem chars_not_order_two :
    dbl (χ₁ Z4.z1 Z4.z0) ≠ Z4.z0 ∧ dbl (χ₂ Z4.z0 Z4.z1) ≠ Z4.z0 ∧ dbl (χ₃ Z4.z1 Z4.z0) ≠ Z4.z0 := by
  decide

/-- Coordinates of the torus T(SO_6) = SO_2³. -/
inductive Idx | i1 | i2 | i3

namespace Idx
def eqP : Idx → Idx → Prop
  | i1, i1 => True | i1, i2 => False | i1, i3 => False
  | i2, i1 => False | i2, i2 => True | i2, i3 => False
  | i3, i1 => False | i3, i2 => False | i3, i3 => True
theorem eqP_refl : ∀ a : Idx, eqP a a := by intro a; cases a <;> exact True.intro
theorem eqP_of_eq {a b : Idx} (h : a = b) : eqP a b := Eq.subst (motive := fun x => eqP a x) h (eqP_refl a)
instance decEq : DecidableEq Idx := fun a b =>
  match a, b with
  | i1, i1 => isTrue rfl | i2, i2 => isTrue rfl | i3, i3 => isTrue rfl
  | i1, i2 => isFalse (fun h => eqP_of_eq h) | i1, i3 => isFalse (fun h => eqP_of_eq h)
  | i2, i1 => isFalse (fun h => eqP_of_eq h) | i2, i3 => isFalse (fun h => eqP_of_eq h)
  | i3, i1 => isFalse (fun h => eqP_of_eq h) | i3, i2 => isFalse (fun h => eqP_of_eq h)
end Idx

/-- The torus element φ(a,b) ∈ T[4] = (Z/4)³ as a function on coordinates. -/
def xvec (a b : Z4) : Idx → Z4
  | .i1 => χ₁ a b | .i2 => χ₂ a b | .i3 => χ₃ a b

/-- Pointwise twist-conjugacy: for every (a,b) the odd twist flip_{i1}(φ(a,b)) is reached from
φ(a,b) by an even signed permutation flip_j ∘ flip_{i1}  (Weyl-group form of check A2). -/
theorem pointwise_twist_realised (a b : Z4) :
    ∃ j : Idx, ∀ i, flip Z4.neg j (flip Z4.neg Idx.i1 (xvec a b)) i = flip Z4.neg Idx.i1 (xvec a b) i := by
  match three_kernels_cover a b with
  | Or.inl h =>
    exact ⟨Idx.i1, flip_flip_of_selfneg Z4.neg Idx.i1 Idx.i1 (xvec a b) ((Z4.selfneg_iff_dbl _).mpr h)⟩
  | Or.inr (Or.inl h) =>
    exact ⟨Idx.i2, flip_flip_of_selfneg Z4.neg Idx.i1 Idx.i2 (xvec a b) ((Z4.selfneg_iff_dbl _).mpr h)⟩
  | Or.inr (Or.inr h) =>
    exact ⟨Idx.i3, flip_flip_of_selfneg Z4.neg Idx.i1 Idx.i3 (xvec a b) ((Z4.selfneg_iff_dbl _).mpr h)⟩

end GCodes
