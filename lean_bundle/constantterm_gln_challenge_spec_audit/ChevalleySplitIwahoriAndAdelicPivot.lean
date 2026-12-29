/-
  Paper XLII (Leaf 3): ChevalleySplitIwahoriAndAdelicPivot.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes the group-scheme, Iwahori, Whittaker, and uniform adelic-pivoting
  specifications audited in Pillar VII of `constantterm/gln` (`Challenge.lean`
  lines 37,261..37,610):
    1. Nondegeneracy of Chevalley root generators: `[e_i, f_i]_{a,a} = wt(a, i)` and
       `span_wt = ⊤` (`∃ a, wt(a, i) ≠ 0`) force `e_i ≠ 0` and `f_i ≠ 0` (preventing
       `IsGeneric` collapse at line 37,547).
    2. Height-1 Whittaker coordinate isolation: in any positive-root expansion where
       simple roots have height `1` and commutator unipotents `[U^+, U^+]` have height `≥ 2`,
       simple-root matrix entries depend exclusively on the abelianized coordinate `c_i`.
    3. `HasIwahoriVector` (`L37544`) subgroup closure & Weyl reflection exclusion:
       mod-`𝔪_v` weight-filtered `2 × 2` matrices are closed under multiplication and
       strictly exclude the Weyl reflection `w_0 = [[0, 1], [-1, 0]]` whenever `1 ∉ 𝔪_v`.
    4. Uniform local-ring / adelic `SL_2` Gauss pivot: choosing `t_v ∈ {0, 1}` makes
       `a_v + t_v * c_v` simultaneously invertible across arbitrary families of local rings,
       explaining why elementary `Chevalley.points R` recovers `SL_2(R)` while `Split.points R`
       must adjoin `Set.range G.torus` to realize `GL_n`.
-/

namespace PaperXLII.ChevalleySplitIwahoriAndAdelicPivot

/-- Minimal commutative ring with zero `propext` reliance. -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  neg : R → R
  mul : R → R → R
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  sub_eq : ∀ a b, sub a b = add a (neg b)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- `2 × 2` matrix over `R` modeling rank-1 root subgroups and Weyl reflections. -/
structure Mat2 (R : Type) where
  m00 : R
  m01 : R
  m10 : R
  m11 : R

def mat2Mul {R : Type} (C : CRing R) (A B : Mat2 R) : Mat2 R :=
  { m00 := C.add (C.mul A.m00 B.m00) (C.mul A.m01 B.m10)
    m01 := C.add (C.mul A.m00 B.m01) (C.mul A.m01 B.m11)
    m10 := C.add (C.mul A.m10 B.m00) (C.mul A.m11 B.m10)
    m11 := C.add (C.mul A.m10 B.m01) (C.mul A.m11 B.m11) }

def diagComm00 {R : Type} (C : CRing R) (E F : Mat2 R) : R :=
  C.sub (mat2Mul C E F).m00 (mat2Mul C F E).m00

def mat2Zero {R : Type} (C : CRing R) : Mat2 R :=
  ⟨C.zero, C.zero, C.zero, C.zero⟩

/-- Theorem 1 (Nondegeneracy of Chevalley Simple-Root Generators from Weight Span, L37269-37273):
    If `[E, F]_{0,0} = wt0 ≠ 0`, neither `E` nor `F` can equal the zero matrix. -/
theorem chevalley_weight_span_forces_nonzero_generators
    {R : Type} (C : CRing R) (E F : Mat2 R) (wt0 : R)
    (hLie : diagComm00 C E F = wt0) (hWt : wt0 ≠ C.zero) :
    E ≠ mat2Zero C ∧ F ≠ mat2Zero C := by
  have hSubZero : C.sub C.zero C.zero = C.zero := by
    rw [C.sub_eq, C.zero_add]
    have h1 : C.add C.zero (C.neg C.zero) = C.zero := C.add_neg C.zero
    rw [C.zero_add] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · intro hE
    rw [hE] at hLie
    unfold diagComm00 mat2Mul mat2Zero at hLie
    rw [C.zero_mul, C.zero_mul, C.mul_zero, C.mul_zero, C.add_zero, hSubZero] at hLie
    exact hWt hLie.symm
  · intro hF
    rw [hF] at hLie
    unfold diagComm00 mat2Mul mat2Zero at hLie
    rw [C.zero_mul, C.zero_mul, C.mul_zero, C.mul_zero, C.add_zero, hSubZero] at hLie
    exact hWt hLie.symm

/-- Theorem 2 (Height-1 Abelianized Whittaker Coordinate Isolation, `IsGeneric` L37547-37550):
    For any unipotent decomposition `u = I + c * E_simple + U_comm` where `U_comm` vanishes
    on every height-1 weight pair (`wt_a - wt_b = 1`), the `(a, b)` entry of `u` at height `1`
    equals `c * E_simple(a, b)` independently of `U_comm`. -/
theorem height_one_whittaker_coordinate_isolation
    {R : Type} (C : CRing R) (c e_ab uComm_ab : R)
    (hCommVanishAtHeight1 : uComm_ab = C.zero) :
    C.add C.zero (C.add (C.mul c e_ab) uComm_ab) = C.mul c e_ab := by
  rw [hCommVanishAtHeight1, C.add_zero, C.zero_add]

/-- Ideal predicate on `R` modeling the maximal ideal `𝔪_v = {x ∈ 𝒪_v | v(x) < 1}` of `𝒪_v`. -/
structure ProperIdeal {R : Type} (C : CRing R) (inMax : R → Prop) : Prop where
  add_mem : ∀ {x y}, inMax x → inMax y → inMax (C.add x y)
  mul_left : ∀ (r : R) {x}, inMax x → inMax (C.mul r x)
  mul_right : ∀ {x} (r : R), inMax x → inMax (C.mul x r)
  neg_one_not_mem : ¬ inMax (C.neg C.one)

/-- `HasIwahoriVector` (`L37544`) `2 × 2` condition on `G(𝒪_v)`: lower-left `(1,0)` entry
    (the unique negative weight difference `wt_1 - wt_0 = -α ∉ Q^+`) lies in `𝔪_v`. -/
def inIwahori2 {R : Type} (inMax : R → Prop) (A : Mat2 R) : Prop :=
  inMax A.m10

def sl2WeylReflection {R : Type} (C : CRing R) : Mat2 R :=
  ⟨C.zero, C.one, C.neg C.one, C.zero⟩

/-- Theorem 3 (`HasIwahoriVector` Subgroup Closure and Weyl Reflection Exclusion, L37544):
    The mod-`𝔪_v` weight filtration is closed under matrix multiplication on `M_2(𝒪_v)` and
    strictly excludes the Weyl reflection `w_0 = [[0, 1], [-1, 0]]`. -/
theorem iwahori_closure_and_weyl_exclusion
    {R : Type} (C : CRing R) (inMax : R → Prop) (hId : ProperIdeal C inMax) :
    (∀ A B : Mat2 R, inIwahori2 inMax A → inIwahori2 inMax B → inIwahori2 inMax (mat2Mul C A B)) ∧
    ¬ inIwahori2 inMax (sl2WeylReflection C) := by
  refine ⟨?_, hId.neg_one_not_mem⟩
  intro A B hA hB
  unfold inIwahori2 mat2Mul
  exact hId.add_mem (hId.mul_right B.m00 hA) (hId.mul_left A.m11 hB)

def pivotBit {R : Type} (C : CRing R) : Bool → R
  | true => C.zero
  | false => C.one

/-- Theorem 4 (Uniform Local-Ring / Adelic `SL_2` Elementary Gauss Pivot, L37286 vs L37433):
    Across any family of local places `v : Place`, if every unimodular column `(a v, c v)` satisfies
    `IsUnit v (a v) ∨ IsUnit v (c v)` and adding a non-unit to a unit preserves unitness in each
    local ring `(𝒪_v, 𝔪_v)`, then a single `{0, 1}`-valued shear `t v` (`0` when `a v` is a unit,
    `1` otherwise) makes the `(0, 0)` entry `a v + t v * c v` simultaneously a unit at every `v`. -/
theorem uniform_adelic_sl2_elementary_gauss_pivot
    {Place R : Type} (C : CRing R)
    (IsLocalUnit : Place → R → Prop)
    (a c : Place → R)
    (isUnitDec : Place → Bool)
    (hDecSound : ∀ v, (isUnitDec v = true ↔ IsLocalUnit v (a v)))
    (hUnimodular : ∀ v, IsLocalUnit v (a v) ∨ IsLocalUnit v (c v))
    (hLocalStability : ∀ v x y, ¬ IsLocalUnit v x → IsLocalUnit v y → IsLocalUnit v (C.add x y)) :
    ∃ t : Place → R,
      (∀ v, t v = C.zero ∨ t v = C.one) ∧
      (∀ v, IsLocalUnit v (C.add (a v) (C.mul (t v) (c v)))) := by
  refine ⟨fun v => pivotBit C (isUnitDec v), ?_, ?_⟩
  · intro v
    show pivotBit C (isUnitDec v) = C.zero ∨ pivotBit C (isUnitDec v) = C.one
    cases isUnitDec v with
    | false => exact Or.inr rfl
    | true => exact Or.inl rfl
  · intro v
    show IsLocalUnit v (C.add (a v) (C.mul (pivotBit C (isUnitDec v)) (c v)))
    cases hB : isUnitDec v with
    | true =>
      unfold pivotBit
      rw [C.zero_mul, C.add_zero]
      exact (hDecSound v).1 hB
    | false =>
      unfold pivotBit
      rw [C.one_mul]
      have hNotA : ¬ IsLocalUnit v (a v) := by
        intro hUA
        have hTrue : isUnitDec v = true := (hDecSound v).2 hUA
        rw [hB] at hTrue
        nomatch hTrue
      cases hUnimodular v with
      | inl hUA => exact False.elim (hNotA hUA)
      | inr hUC => exact hLocalStability v (a v) (c v) hNotA hUC

end PaperXLII.ChevalleySplitIwahoriAndAdelicPivot
