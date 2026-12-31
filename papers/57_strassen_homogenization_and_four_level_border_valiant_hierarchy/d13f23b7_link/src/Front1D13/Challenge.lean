import OAI.Hierarchy.Inclusions
import OAI.Hierarchy.GraphWitnessSeparation
import OAI.Hierarchy.GridSeparation
import OAI.Hierarchy.DegreeBorderProjection
import OAI.Computability.VPVNP.CompletePolynomials

/-!
# Locked `d13f23b7` Challenge against `OAI.Computability` and `OAI.Hierarchy`
-/

namespace Front1D13

open OAI.Computability.VPVNP OAI.Computability.BorderVNP OAI.Hierarchy MvPolynomial
open scoped BigOperators

def HasVNP {σ : Type} {K : Type*} [Field K] (s : ℕ) (p : MvPolynomial σ K) : Prop :=
  ∃ (k : ℕ), k ≤ s ∧ ∃ g : MvPolynomial (σ ⊕ Fin k) K,
    circuitSize g ≤ s ∧ p = ∑ y : Fin k → Bool, witnessValue y g

def BorderVF (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | PFamily p.polynomials ∧ ∀ d : ℕ → ℕ, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, DegreeBorderAtMost HasFormula (d n) (s n) (p.polynomials n)}

def BorderVBP (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | PFamily p.polynomials ∧ ∀ d : ℕ → ℕ, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, DegreeBorderAtMost HasABP (d n) (s n) (p.polynomials n)}

def BorderVP (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | PFamily p.polynomials ∧ ∀ d : ℕ → ℕ, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, DegreeBorderAtMost (fun t q => circuitSize q ≤ t) (d n) (s n) (p.polynomials n)}

def BorderVNP (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | PFamily p.polynomials ∧ ∀ d : ℕ → ℕ, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, DegreeBorderAtMost HasVNP (d n) (s n) (p.polynomials n)}

theorem strassen_circuitSize_homogeneousComponent {R σ : Type*} [CommRing R]
    (p : MvPolynomial σ R) (d : ℕ) :
    circuitSize (MvPolynomial.homogeneousComponent d p) ≤ circuitSize p * (d + 1) ^ 2 := by
  sorry

theorem oai_borderApprox_of_inhomogeneous_projection {F : Type*} [Field F] {σ τ : Type*} [Finite σ]
    {d_g d_h s : ℕ} (φ : Projection F σ τ) {g : MvPolynomial σ F}
    (hg : g.IsHomogeneous d_g) (hborder : BorderApprox d_g s g) :
    BorderApprox d_h (s * (d_g + 1) ^ 2) (φ.hom g) := by
  sorry

theorem oai_hamiltonian_borderSize_of_pProjects {F : Type*} [Field F] {ι : ℕ → Type} (d : ℕ → ℕ)
    (hard : Family F ι) (hProj : PProjects hard (hamiltonianCyclePolynomial F))
    (hHard : EventuallySuperpolynomial (fun n => borderSize (d n) (hard n))) (C : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, m ^ C < borderSize m (hamiltonianCyclePolynomial F m) := by
  sorry

theorem oai_permanent_borderSize_of_pProjects {F : Type*} [Field F] {ι : ℕ → Type} (d : ℕ → ℕ)
    (hard : Family F ι) (hProj : PProjects hard (permanentPolynomial F))
    (hHard : EventuallySuperpolynomial (fun n => borderSize (d n) (hard n))) (C : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, m ^ C < borderSize m (permanentPolynomial F m) := by
  sorry

theorem four_level_border_hierarchy_of_graph_classification (F : Type*) [Field F]
    (graph : LowDegreeGraphTheorem F)
    (flats : AllHomogeneousFlats (AlgebraicClosure (⊥ : Subfield F))) :
    BorderVF F ⊂ BorderVBP F ∧ BorderVBP F ⊂ BorderVP F ∧ BorderVP F ⊂ BorderVNP F ∧
      ¬ (VBP F ⊆ BorderVF F) ∧ ¬ (VP F ⊆ BorderVBP F) ∧ ¬ (VNP F ⊆ BorderVP F) := by
  sorry

end Front1D13
