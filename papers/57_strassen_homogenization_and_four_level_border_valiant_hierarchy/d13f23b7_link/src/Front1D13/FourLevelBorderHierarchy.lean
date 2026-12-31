import OAI.Hierarchy.Inclusions
import OAI.Hierarchy.GraphWitnessSeparation
import OAI.Hierarchy.GridSeparation

/-!
# The 4-level degree-component border Valiant hierarchy on `OAI.Hierarchy`

Over every field `F`, we define the four degree-component Zariski border classes
`BorderVF F`, `BorderVBP F`, `BorderVP F`, `BorderVNP F` on `OAI.Hierarchy.PolynomialFamily F`,
establish exact-to-border inclusions, all three monotone border inclusions, and prove the
strict 4-level border separation
  `BorderVF F ⊂ BorderVBP F ∧ BorderVBP F ⊂ BorderVP F ∧ BorderVP F ⊂ BorderVNP F`
together with the exact-vs-border cross-separations directly from
`OAI.Hierarchy.LowDegreeGraphTheorem F` and `AllHomogeneousFlats`.
-/

namespace Front1D13

open OAI.Computability.VPVNP OAI.Hierarchy MvPolynomial
open scoped BigOperators

section FourLevelBorder

/-- Exact VNP verifier model of budget `s`: at most `s` Boolean witness bits and a
verifier circuit of size at most `s`. -/
def HasVNP {σ : Type} {K : Type*} [Field K] (s : ℕ) (p : MvPolynomial σ K) : Prop :=
  ∃ (k : ℕ), k ≤ s ∧ ∃ g : MvPolynomial (σ ⊕ Fin k) K,
    circuitSize g ≤ s ∧ p = ∑ y : Fin k → Bool, witnessValue y g

/-- Degree-component Zariski border formula class `overline{VF}(F)`. -/
def BorderVF (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | PFamily p.polynomials ∧ ∀ d : ℕ → ℕ, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, DegreeBorderAtMost HasFormula (d n) (s n) (p.polynomials n)}

/-- Degree-component Zariski border algebraic branching program class `overline{VBP}(F)`. -/
def BorderVBP (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | PFamily p.polynomials ∧ ∀ d : ℕ → ℕ, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, DegreeBorderAtMost HasABP (d n) (s n) (p.polynomials n)}

/-- Degree-component Zariski border circuit class `overline{VP}(F)`. -/
def BorderVP (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | PFamily p.polynomials ∧ ∀ d : ℕ → ℕ, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, DegreeBorderAtMost (fun t q => circuitSize q ≤ t) (d n) (s n) (p.polynomials n)}

/-- Degree-component Zariski border VNP class `overline{VNP}(F)`. -/
def BorderVNP (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | PFamily p.polynomials ∧ ∀ d : ℕ → ℕ, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, DegreeBorderAtMost HasVNP (d n) (s n) (p.polynomials n)}

variable (F : Type*) [Field F]

private theorem witnessValue_map {X W : Type} {K : Type*} [Field K] (f : F →+* K)
    (y : W → Bool) (g : MvPolynomial (X ⊕ W) F) :
    MvPolynomial.map f (witnessValue y g) = witnessValue y (MvPolynomial.map f g) := by
  have h : (MvPolynomial.map (σ := X) f).comp (witnessValue (F := F) (X := X) y) =
      (witnessValue (F := K) (X := X) y).comp (MvPolynomial.map (σ := X ⊕ W) f) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [witnessValue]
    · rintro (x | w) <;> simp [witnessValue]
  exact congrArg (fun φ => φ g) h

private def witnessReindexProj (K : Type*) {X W₁ W₂ : Type} (e : W₁ ≃ W₂) :
    Projection K (X ⊕ W₁) (X ⊕ W₂) :=
  fun u => Sum.inl (u.map id e)

private theorem witnessValue_equiv {X W₁ W₂ : Type} {K : Type*} [Field K]
    (e : W₁ ≃ W₂) (y : W₂ → Bool) (g : MvPolynomial (X ⊕ W₁) K) :
    witnessValue (y ∘ e) g = witnessValue y ((witnessReindexProj K e).hom g) := by
  have h : witnessValue (F := K) (X := X) (y ∘ e) =
      (witnessValue (F := K) (X := X) y).comp (witnessReindexProj K e).hom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [witnessValue, Projection.hom]
    · rintro (x | w) <;> simp [witnessReindexProj, witnessValue, Projection.hom]
  exact congrArg (fun φ => φ g) h

theorem exact_subset_border :
    VF F ⊆ BorderVF F ∧ VBP F ⊆ BorderVBP F ∧ VP F ⊆ BorderVP F ∧ VNP F ⊆ BorderVNP F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨hp.1, fun d => isVF_hasPolynomialBorder hp d⟩
  · intro p hp
    exact ⟨hp.1, fun d => isVBP_hasPolynomialBorder hp d⟩
  · intro p hp
    refine ⟨hp.1, fun d => ⟨fun n => circuitSize (p.polynomials n), hp.2, fun n => ?_⟩⟩
    exact degreeBorderAtMost_of_exact_map
      (circuitSize_map_le (algebraMap F (AlgebraicClosure F)) (p.polynomials n))
  · intro p hp
    obtain ⟨hpf, W, instW, g, hWbd, hgVP, hsum⟩ := hp
    refine ⟨hpf, fun d => ?_⟩
    let s : ℕ → ℕ := fun n => @Fintype.card (W n) (instW n) + circuitSize (g n)
    have hs : PolynomiallyBounded s := hWbd.add hgVP.2
    refine ⟨s, hs, fun n => degreeBorderAtMost_of_exact_map ?_⟩
    let : Fintype (W n) := instW n
    let k := Fintype.card (W n)
    let e : W n ≃ Fin k := Fintype.equivFin (W n)
    let φ : Projection (AlgebraicClosure F) (p.varsAt n ⊕ W n) (p.varsAt n ⊕ Fin k) :=
      witnessReindexProj (AlgebraicClosure F) e
    let gK : MvPolynomial (p.varsAt n ⊕ Fin k) (AlgebraicClosure F) :=
      φ.hom (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (g n))
    refine ⟨k, Nat.le_add_right _ _, gK, ?_, ?_⟩
    · calc circuitSize gK ≤ circuitSize (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (g n)) :=
            circuitSize_projection_le φ _
        _ ≤ circuitSize (g n) := circuitSize_map_le _ _
        _ ≤ s n := Nat.le_add_left _ _
    · rw [hsum n, map_sum]
      classical
      symm
      refine Finset.sum_bij (fun (y : Fin k → Bool) _ => y ∘ e)
        (fun _ _ => Finset.mem_univ _)
        (fun y₁ _ y₂ _ h => funext fun i => by simpa using congrFun h (e.symm i))
        (fun z _ => ⟨z ∘ e.symm, Finset.mem_univ _, funext fun w => by simp⟩)
        (fun y _ => ?_)
      rw [witnessValue_map]
      exact (witnessValue_equiv e y _).symm

theorem border_inclusions :
    BorderVF F ⊆ BorderVBP F ∧ BorderVBP F ⊆ BorderVP F ∧ BorderVP F ⊆ BorderVNP F := by
  refine ⟨?_, ?_, ?_⟩
  · intro p ⟨hpf, hbd⟩
    refine ⟨hpf, fun d => ?_⟩
    obtain ⟨s, hs, hdeg⟩ := hbd d
    refine ⟨fun n => 5 * s n + 3,
      ((PolynomiallyBounded.const 5).mul hs).add (PolynomiallyBounded.const 3), fun n => ?_⟩
    refine (hdeg n).mono fun q ⟨f, hf, hcost⟩ => ?_
    obtain ⟨g, hg, hsz⟩ := f.exists_abp
    exact ⟨g, hg.trans hf, by dsimp only; omega⟩
  · intro p ⟨hpf, hbd⟩
    refine ⟨hpf, fun d => ?_⟩
    obtain ⟨s, hs, hdeg⟩ := hbd d
    refine ⟨fun n => s n * (2 * Fintype.card (p.varsAt n) + 3),
      hs.mul (((PolynomiallyBounded.const 2).mul hpf.1).add (PolynomiallyBounded.const 3)), fun n => ?_⟩
    refine (hdeg n).mono fun q ⟨g, hg, hsz⟩ => ?_
    rw [← hg]
    exact g.circuitSize_le.trans (Nat.mul_le_mul_right _ hsz)
  · intro p ⟨hpf, hbd⟩
    refine ⟨hpf, fun d => ?_⟩
    obtain ⟨s, hs, hdeg⟩ := hbd d
    refine ⟨s, hs, fun n => (hdeg n).mono fun q hq => ?_⟩
    let φ : Projection (AlgebraicClosure F) (p.varsAt n) (p.varsAt n ⊕ Fin 0) :=
      fun i => Sum.inl (Sum.inl i)
    refine ⟨0, Nat.zero_le _, φ.hom q, (circuitSize_projection_le φ q).trans hq, ?_⟩
    have h1 (y : Fin 0 → Bool) : witnessValue y (φ.hom q) = q := by
      have hid : (witnessValue (F := AlgebraicClosure F) y).comp φ.hom = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [witnessValue, Projection.hom]
        · intro i; simp [φ, witnessValue, Projection.hom]
      exact congrArg (fun ψ => ψ q) hid
    simp [h1]

/-- Full 4-level degree-component border Valiant hierarchy and exact-vs-border
cross-separations over every field `F`, from the exact hypotheses of
`OAI.Hierarchy.GraphWitnessSeparation` and `OAI.Hierarchy.GridSeparation`. -/
theorem four_level_border_hierarchy_of_graph_classification
    (graph : LowDegreeGraphTheorem F)
    (flats : AllHomogeneousFlats (AlgebraicClosure (⊥ : Subfield F))) :
    BorderVF F ⊂ BorderVBP F ∧ BorderVBP F ⊂ BorderVP F ∧ BorderVP F ⊂ BorderVNP F ∧
      ¬ (VBP F ⊆ BorderVF F) ∧ ¬ (VP F ⊆ BorderVBP F) ∧ ¬ (VNP F ⊆ BorderVP F) := by
  obtain ⟨hvf_vbp, hvbp_vp, hvp_vnp⟩ := border_inclusions F
  obtain ⟨_, hvbp_b, hvp_b, hvnp_b⟩ := exact_subset_border F
  obtain ⟨⟨hPathVBP, _, hPathNotBF⟩, ⟨hTreeVP, _, hTreeNotBABP⟩⟩ :=
    graph_witness_separations F graph flats
  obtain ⟨hGridVNP, _, hGridNotBC⟩ := grid_witness_separation F (graph flats).2
  let pathFam := PolynomialFamily.ofFamily (contractionFamily F IncidenceGraph.path)
  let treeFam := PolynomialFamily.ofFamily (contractionFamily F completeBinaryTrees)
  let gridFam := PolynomialFamily.ofFamily (contractionFamily F SquareGrid.graph)
  have hPathNot : pathFam ∉ BorderVF F := fun h =>
    hPathNotBF (h.2 fun n => Fintype.card (IncidenceGraph.path n).V)
  have hTreeNot : treeFam ∉ BorderVBP F := fun h =>
    hTreeNotBABP (h.2 fun n => Fintype.card (completeBinaryTrees n).V)
  have hGridNot : gridFam ∉ BorderVP F := fun h =>
    hGridNotBC (h.2 fun n => Fintype.card (SquareGrid.graph n).V)
  refine ⟨Set.ssubset_iff_exists.mpr ⟨hvf_vbp, pathFam, hvbp_b hPathVBP, hPathNot⟩,
    Set.ssubset_iff_exists.mpr ⟨hvbp_vp, treeFam, hvp_b hTreeVP, hTreeNot⟩,
    Set.ssubset_iff_exists.mpr ⟨hvp_vnp, gridFam, hvnp_b hGridVNP, hGridNot⟩,
    fun h => hPathNot (h hPathVBP),
    fun h => hTreeNot (h hTreeVP),
    fun h => hGridNot (h hGridVNP)⟩

end FourLevelBorder

end Front1D13
