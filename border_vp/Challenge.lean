module

public import Mathlib

@[expose] public section

namespace BorderVP

open Filter MvPolynomial
open scoped Topology BigOperators

/-- Binary arithmetic gate operations (addition, subtraction, multiplication). -/
inductive BinOp where
  | add | sub | mul

/-- Interpret a binary gate operation in any ring. -/
def BinOp.apply {A : Type*} [Ring A] : BinOp → A → A → A
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Operand reference available after `n` binary gates have been computed. -/
inductive Ref (R σ : Type*) (n : ℕ) where
  | var : σ → Ref R σ n
  | const : R → Ref R σ n
  | gate : Fin n → Ref R σ n

/-- Topologically ordered straight-line program of `n` binary gates. -/
inductive Program (R σ : Type*) : ℕ → Type _ where
  | nil : Program R σ 0
  | snoc {n : ℕ} (prev : Program R σ n) (op : BinOp) (a b : Ref R σ n) : Program R σ (n + 1)

/-- Arithmetic circuit of size `n` (counting binary operations) with designated output. -/
structure Circuit (R σ : Type*) (n : ℕ) where
  program : Program R σ n
  output : Ref R σ n

/-- Resolve an operand reference against scalar, variable, and wire interpretations. -/
def Ref.read {R σ A : Type*} {n : ℕ} (scalar : R → A) (input : σ → A) (wires : Fin n → A) :
    Ref R σ n → A
  | .const r => scalar r
  | .var i => input i
  | .gate i => wires i

/-- Evaluate every gate wire of a straight-line program in topological order. -/
def Program.run {R σ A : Type*} [Ring A] (scalar : R → A) (input : σ → A) :
    {n : ℕ} → Program R σ n → Fin n → A
  | _, .nil => Fin.elim0
  | _, .snoc p op a b =>
    let wires := p.run scalar input
    Fin.lastCases (op.apply (a.read scalar input wires) (b.read scalar input wires)) wires

/-- Evaluate a circuit with supplied scalar and variable interpretations. -/
def Circuit.eval {R σ A : Type*} [Ring A] {n : ℕ} (c : Circuit R σ n)
    (scalar : R → A) (input : σ → A) : A :=
  c.output.read scalar input (c.program.run scalar input)

/-- Formal multivariate polynomial computed by a circuit. -/
noncomputable def Circuit.polynomial {R σ : Type*} [CommRing R] {n : ℕ}
    (c : Circuit R σ n) : MvPolynomial σ R :=
  c.eval MvPolynomial.C MvPolynomial.X

/-- `p` is computed exactly by an arithmetic circuit of size at most `s`. -/
def Computes {R σ : Type*} [CommRing R] (s : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∃ m ≤ s, ∃ c : Circuit R σ m, c.polynomial = p

/-- Affine variable projection: each variable maps to a target variable or scalar constant. -/
abbrev Projection (R σ τ : Type*) := σ → τ ⊕ R

/-- Ring homomorphism induced by an affine projection (possibly inhomogeneous). -/
noncomputable def Projection.hom {R σ τ : Type*} [CommSemiring R] (φ : Projection R σ τ) :
    MvPolynomial σ R →+* MvPolynomial τ R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => (φ i).elim MvPolynomial.X MvPolynomial.C)

/-- Exponent vectors of total degree `d`. -/
def DegreeMonomial (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.degree = d}

/-- Degree-`d` coefficient vector of an arbitrary-degree polynomial. -/
def coeffVector {σ K : Type*} [CommSemiring K] (d : ℕ) (p : MvPolynomial σ K) :
    DegreeMonomial σ d → K := fun i => p.coeff i.val

/-- Affine Zariski closure defined by all polynomial equations vanishing on `S`. -/
def imageClosure {ι K : Type*} [Field K] (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ q : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y q = 0) → MvPolynomial.eval x q = 0}

/-- Degree-`d` coefficient vectors attained by unrestricted-degree circuits of size at most `s`. -/
def circuitImage (K σ : Type*) [Field K] (d s : ℕ) : Set (DegreeMonomial σ d → K) :=
  {v | ∃ p : MvPolynomial σ K, Computes s p ∧ coeffVector d p = v}

/-- Degree-`d` Zariski border approximation directly over ambient field `K`. -/
def GeometricBorderApprox (K : Type*) {σ : Type*} [Field K] (d s : ℕ)
    (p : MvPolynomial σ K) : Prop :=
  coeffVector d p ∈ imageClosure (circuitImage K σ d s)

/-- Degree-`d` Zariski border approximation over `AlgebraicClosure F`. -/
def BorderApprox {F σ : Type*} [Field F] (d s : ℕ) (p : MvPolynomial σ F) : Prop :=
  GeometricBorderApprox (AlgebraicClosure F) d s
    (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p)

/-- Coefficientwise Euclidean border circuit approximation over `ℂ` (unrestricted degree). -/
def HasBorderCircuit {σ : Type*} (s : ℕ) (p : MvPolynomial σ ℂ) : Prop :=
  ∃ P : ℕ → MvPolynomial σ ℂ, (∀ k, Computes s (P k)) ∧
    ∀ μ : σ →₀ ℕ, Tendsto (fun k => (P k).coeff μ) atTop (𝓝 (p.coeff μ))

/-- Formal Laurent-series border approximation over any field `F` (all characteristics). -/
def LaurentApproximates {F σ : Type*} [Field F] (s : ℕ) (p : MvPolynomial σ F) : Prop :=
  ∃ Q : MvPolynomial σ (LaurentSeries F), Computes s Q ∧
    ∀ (μ : σ →₀ ℕ) (i : ℤ), i ≤ 0 →
      (Q.coeff μ).coeff i = if i = 0 then p.coeff μ else 0

/-- Polynomial growth bound on a natural-number sequence. -/
def PolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

/-- Polynomial-size affine projection (`p`-projection) between polynomial families. -/
def PProjects {F : Type*} [CommRing F] {σ τ : ℕ → Type}
    (target : ∀ n, MvPolynomial (τ n) F) (source : ∀ n, MvPolynomial (σ n) F) : Prop :=
  ∃ r : ℕ → ℕ, PolynomiallyBounded r ∧
    ∀ n, ∃ φ : Projection F (σ (r n)) (τ n), φ.hom (source (r n)) = target n

/-- Generic `m × m` permanent polynomial. -/
noncomputable def permanentPolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  ∑ π : Equiv.Perm (Fin m), ∏ i : Fin m, MvPolynomial.X (i, π i)

/-- Single directed spanning cycles on `Fin m`. -/
noncomputable def spanningCycles (m : ℕ) : Finset (Equiv.Perm (Fin m)) := by
  classical
  exact Finset.univ.filter (fun π => 0 < m ∧ π.IsCycleOn Set.univ)

/-- Directed Hamiltonian-cycle polynomial on `m` vertices. -/
noncomputable def hamiltonianCyclePolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  ∑ π ∈ spanningCycles m, ∏ i : Fin m, MvPolynomial.X (i, π i)

/-- Eventual superpolynomial degree-component border lower bound along degrees `d n`. -/
def EventuallySuperpolyBorder {F : Type*} [Field F] {ι : ℕ → Type}
    (d : ℕ → ℕ) (hard : ∀ n, MvPolynomial (ι n) F) : Prop :=
  ∀ E : ℕ, ∃ N : ℕ, ∀ n ≥ N, ¬ BorderApprox (d n) (n ^ E) (hard n)

/-- Canonical degree-2 bilinear inner-product polynomial of rank `r`. -/
noncomputable def bilinearForm (R : Type*) [CommSemiring R] (r : ℕ) :
    MvPolynomial (Fin r ⊕ Fin r) R :=
  ∑ i : Fin r, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)

/-- Theorem 1: Gate-level Strassen homogenization over every commutative ring (all characteristics). -/
theorem strassen_gate_homogenization {R σ : Type*} [CommRing R] {s : ℕ}
    {p : MvPolynomial σ R} (h : Computes s p) (d : ℕ) :
    Computes (s * (d + 1) ^ 2) (MvPolynomial.homogeneousComponent d p) ∧
      (MvPolynomial.homogeneousComponent d p).IsHomogeneous d ∧
      coeffVector d (MvPolynomial.homogeneousComponent d p) = coeffVector d p := by
  sorry

/-- Theorem 2: Inhomogeneous affine projection transfer for unrestricted-degree Zariski border circuits. -/
theorem borderApprox_of_inhomogeneous_projection {F σ τ : Type*} [Field F] [Finite σ]
    {d_g d_h s : ℕ} (φ : Projection F σ τ) {g : MvPolynomial σ F} {h : MvPolynomial τ F}
    (hg : g.IsHomogeneous d_g) (hφ : φ.hom g = h) (hborder : BorderApprox d_g s g) :
    BorderApprox d_h (s * (d_g + 1) ^ 2) (MvPolynomial.homogeneousComponent d_h h) ∧
      BorderApprox d_h (s * (d_g + 1) ^ 2) h := by
  sorry

/-- Theorem 3: Coefficientwise Euclidean border circuits over `ℂ` imply degree-component Zariski border approximation. -/
theorem borderApprox_of_euclidean_border_circuit {σ : Type*} {s : ℕ}
    {p : MvPolynomial σ ℂ} (h : HasBorderCircuit s p) (d : ℕ) :
    GeometricBorderApprox ℂ d s p ∧ BorderApprox d s p := by
  sorry

/-- Theorem 4: Formal Laurent-series border approximation implies degree-component Zariski border approximation over every field. -/
theorem borderApprox_of_laurent_approximates {F σ : Type*} [Field F] {s : ℕ}
    {p : MvPolynomial σ F} (h : LaurentApproximates s p) (d : ℕ) :
    BorderApprox d s p := by
  sorry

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
  sorry

end BorderVP

end
