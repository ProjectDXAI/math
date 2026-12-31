module

public import BorderVP.Strassen
public import BorderVP.ProjectionTransfer
public import BorderVP.EuclideanBorder
public import BorderVP.LaurentBorder
public import BorderVP.PaddingTransfer
public import BorderVP.BilinearLowerBound

public section

namespace BorderVP

open Filter MvPolynomial
open scoped Topology BigOperators

/-- Theorem 1: Gate-level Strassen homogenization over every commutative ring (all characteristics). -/
theorem strassen_gate_homogenization {R σ : Type*} [CommRing R] {s : ℕ}
    {p : MvPolynomial σ R} (h : Computes s p) (d : ℕ) :
    Computes (s * (d + 1) ^ 2) (MvPolynomial.homogeneousComponent d p) ∧
      (MvPolynomial.homogeneousComponent d p).IsHomogeneous d ∧
      coeffVector d (MvPolynomial.homogeneousComponent d p) = coeffVector d p :=
  strassen_gate_homogenization_proof h d

/-- Theorem 2: Inhomogeneous affine projection transfer for unrestricted-degree Zariski border circuits. -/
theorem borderApprox_of_inhomogeneous_projection {F σ τ : Type*} [Field F] [Finite σ]
    {d_g d_h s : ℕ} (φ : Projection F σ τ) {g : MvPolynomial σ F} {h : MvPolynomial τ F}
    (hg : g.IsHomogeneous d_g) (hφ : φ.hom g = h) (hborder : BorderApprox d_g s g) :
    BorderApprox d_h (s * (d_g + 1) ^ 2) (MvPolynomial.homogeneousComponent d_h h) ∧
      BorderApprox d_h (s * (d_g + 1) ^ 2) h :=
  borderApprox_of_inhomogeneous_projection_proof φ hg hφ hborder

/-- Theorem 3: Coefficientwise Euclidean border circuits over `ℂ` imply degree-component Zariski border approximation. -/
theorem borderApprox_of_euclidean_border_circuit {σ : Type*} {s : ℕ}
    {p : MvPolynomial σ ℂ} (h : HasBorderCircuit s p) (d : ℕ) :
    GeometricBorderApprox ℂ d s p ∧ BorderApprox d s p :=
  borderApprox_of_euclidean_border_circuit_proof h d

/-- Theorem 4: Formal Laurent-series border approximation implies degree-component Zariski border approximation over every field. -/
theorem borderApprox_of_laurent_approximates {F σ : Type*} [Field F] {s : ℕ}
    {p : MvPolynomial σ F} (h : LaurentApproximates s p) (d : ℕ) :
    BorderApprox d s p :=
  borderApprox_of_laurent_approximates_proof h d

/-- Theorem 5: Unconditional permanent/Hamiltonian-cycle border transfer and flattening-rank lower bound. -/
theorem unconditional_permanent_and_hc_border_transfer_and_low_level_separation :
    (∀ (F : Type) [Field F] {ι : ℕ → Type} (d : ℕ → ℕ) (hard : ∀ n, MvPolynomial (ι n) F),
      PProjects hard (hamiltonianCyclePolynomial F) → EventuallySuperpolyBorder d hard →
      ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M,
        ¬ BorderApprox m (m ^ C) (hamiltonianCyclePolynomial F m) ∧
        ¬ LaurentApproximates (m ^ C) (hamiltonianCyclePolynomial F m)) ∧
    (∀ (F : Type) [Field F] {ι : ℕ → Type} (d : ℕ → ℕ) (hard : ∀ n, MvPolynomial (ι n) F),
      PProjects hard (permanentPolynomial F) → EventuallySuperpolyBorder d hard →
      ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M,
        ¬ BorderApprox m (m ^ C) (permanentPolynomial F m) ∧
        ¬ LaurentApproximates (m ^ C) (permanentPolynomial F m)) ∧
    (∀ {ι : ℕ → Type} (d : ℕ → ℕ) (hard : ∀ n, MvPolynomial (ι n) ℂ),
      (PProjects hard (hamiltonianCyclePolynomial ℂ) → EventuallySuperpolyBorder d hard →
        ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M, ¬ HasBorderCircuit (m ^ C) (hamiltonianCyclePolynomial ℂ m)) ∧
      (PProjects hard (permanentPolynomial ℂ) → EventuallySuperpolyBorder d hard →
        ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M, ¬ HasBorderCircuit (m ^ C) (permanentPolynomial ℂ m))) ∧
    (∀ (F : Type) [Field F] (s : ℕ),
      ¬ BorderApprox 2 s (bilinearForm F (2 * s + 1)) ∧
      ¬ LaurentApproximates s (bilinearForm F (2 * s + 1))) ∧
    (∀ s : ℕ, ¬ HasBorderCircuit s (bilinearForm ℂ (2 * s + 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ d hard hproj hhard C
    obtain ⟨M, hM⟩ := hamiltonian_border_transfer d hard hproj hhard C
    exact ⟨M, fun m hm => ⟨hM m hm, fun hL => hM m hm (borderApprox_of_laurent_approximates_proof hL m)⟩⟩
  · intro F _ _ d hard hproj hhard C
    obtain ⟨M, hM⟩ := permanent_border_transfer d hard hproj hhard C
    exact ⟨M, fun m hm => ⟨hM m hm, fun hL => hM m hm (borderApprox_of_laurent_approximates_proof hL m)⟩⟩
  · intro _ d hard
    refine ⟨fun hproj hhard C => ?_, fun hproj hhard C => ?_⟩
    · obtain ⟨M, hM⟩ := hamiltonian_border_transfer d hard hproj hhard C
      exact ⟨M, fun m hm hE => hM m hm (borderApprox_of_euclidean_border_circuit_proof hE m).2⟩
    · obtain ⟨M, hM⟩ := permanent_border_transfer d hard hproj hhard C
      exact ⟨M, fun m hm hE => hM m hm (borderApprox_of_euclidean_border_circuit_proof hE m).2⟩
  · intro F _ s
    have hnb := not_borderApprox_bilinearForm F s
    exact ⟨hnb, fun hL => hnb (borderApprox_of_laurent_approximates_proof hL 2)⟩
  · intro s hE
    exact not_borderApprox_bilinearForm ℂ s (borderApprox_of_euclidean_border_circuit_proof hE 2).2

end BorderVP

end
