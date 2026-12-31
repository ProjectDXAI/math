module

public import BorderVP.Strassen

public section

namespace BorderVP

open MvPolynomial
open scoped BigOperators

section ZariskiBasic

variable {ι κ K : Type*} [Field K]

theorem subset_imageClosure (S : Set (ι → K)) : S ⊆ imageClosure S :=
  fun _ hx _ hq => hq _ hx

theorem imageClosure_mono {S T : Set (ι → K)} (h : S ⊆ T) :
    imageClosure S ⊆ imageClosure T :=
  fun _ hx q hq => hx q fun y hy => hq y (h hy)

theorem imageClosure_polynomial {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ imageClosure S) (f : κ → MvPolynomial ι K) :
    (fun i => eval x (f i)) ∈ imageClosure ((fun y i => eval y (f i)) '' S) := by
  intro q hq
  have pullback (y : ι → K) : eval y (eval₂ C f q) = eval (fun i => eval y (f i)) q := by
    rw [eval_eval₂]
    have hid : (eval y).comp C = RingHom.id K := by ext; simp
    rw [hid, eval₂_id]
  rw [← pullback]
  exact hx _ fun y hy => (pullback y).trans (hq _ ⟨y, hy, rfl⟩)

theorem coeffVector_homogeneousComponent {σ R : Type*} [CommSemiring R] (d : ℕ)
    (p : MvPolynomial σ R) : coeffVector d (homogeneousComponent d p) = coeffVector d p := by
  funext i
  simp [coeffVector, coeff_homogeneousComponent, i.property]

theorem geometricBorderApprox_mono {σ : Type*} {d s t : ℕ} {p : MvPolynomial σ K}
    (h : GeometricBorderApprox K d s p) (hst : s ≤ t) : GeometricBorderApprox K d t p := by
  apply imageClosure_mono _ h
  rintro v ⟨q, hq, rfl⟩
  exact ⟨q, hq.mono hst, rfl⟩

theorem borderApprox_mono {F σ : Type*} [Field F] {d s t : ℕ} {p : MvPolynomial σ F}
    (h : BorderApprox d s p) (hst : s ≤ t) : BorderApprox d t p :=
  geometricBorderApprox_mono h hst

theorem borderApprox_of_computes {F σ : Type*} [Field F] {d s : ℕ} {p : MvPolynomial σ F}
    (h : Computes s p) : BorderApprox d s p :=
  subset_imageClosure _ ⟨_, h.map (algebraMap F (AlgebraicClosure F)), rfl⟩

end ZariskiBasic

section ProjectionTransfer

variable {F K σ τ : Type*} [Field F] [Field K]

private instance degreeMonomial_finite [Finite σ] (d : ℕ) : Finite (DegreeMonomial σ d) :=
  Finsupp.finite_of_degree_eq d

private theorem component_expansion (d : ℕ) [Fintype (DegreeMonomial σ d)]
    (p : MvPolynomial σ K) :
    homogeneousComponent d p = ∑ m : DegreeMonomial σ d, C (p.coeff m.1) * monomial m.1 1 := by
  classical
  ext1 v
  simp only [coeff_homogeneousComponent, coeff_sum, C_mul_monomial, mul_one, coeff_monomial]
  by_cases h : v.degree = d
  · let t : DegreeMonomial σ d := ⟨v, h⟩
    rw [ite_eq_left h, Finset.sum_eq_single t]
    · simp [t]
    · intro m _ hm
      simp [show v ≠ m.1 from fun e => hm (Subtype.ext e.symm)]
    · simp
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro m _
    simp [show v ≠ m.val from fun e => h (e ▸ m.property)]

private noncomputable def projectionEquation (D d : ℕ) [Fintype (DegreeMonomial σ D)]
    (φ : Projection K σ τ) (t : DegreeMonomial τ d) : MvPolynomial (DegreeMonomial σ D) K :=
  ∑ m : DegreeMonomial σ D, X m * C ((φ.hom (monomial m.1 (1 : K))).coeff t.1)

private theorem projectionEquation_eval (D d : ℕ) [Fintype (DegreeMonomial σ D)]
    (φ : Projection K σ τ) (p : MvPolynomial σ K) (t : DegreeMonomial τ d) :
    eval (coeffVector D p) (projectionEquation D d φ t) =
      coeffVector d (φ.hom (homogeneousComponent D p)) t := by
  rw [component_expansion]
  simp [projectionEquation, coeffVector, coeff_C_mul, Projection.hom, map_sum]

theorem borderApprox_of_inhomogeneous_projection_proof [Finite σ]
    {d_g d_h s : ℕ} (φ : Projection F σ τ) {g : MvPolynomial σ F} {h : MvPolynomial τ F}
    (hg : g.IsHomogeneous d_g) (hφ : φ.hom g = h) (hborder : BorderApprox d_g s g) :
    BorderApprox d_h (s * (d_g + 1) ^ 2) (MvPolynomial.homogeneousComponent d_h h) ∧
      BorderApprox d_h (s * (d_g + 1) ^ 2) h := by
  classical
  let K := AlgebraicClosure F
  let α : F →+* K := algebraMap F K
  let φK : Projection K σ τ := φ.mapScalars α
  let : Fintype (DegreeMonomial σ d_g) := Fintype.ofFinite (DegreeMonomial σ d_g)
  let coords := projectionEquation d_g d_h φK
  have transform (q : MvPolynomial σ K) :
      (fun i => eval (coeffVector d_g q) (coords i)) =
        coeffVector d_h (φK.hom (homogeneousComponent d_g q)) :=
    funext (projectionEquation_eval d_g d_h φK q)
  have hcomp : homogeneousComponent d_g (MvPolynomial.map α g) = MvPolynomial.map α g := by
    ext1 m
    have hc := congrArg (fun p : MvPolynomial σ F => α (p.coeff m))
      (homogeneousComponent_eq_self hg)
    simpa only [coeff_homogeneousComponent, coeff_map, apply_ite α, map_zero] using hc
  have hmain : BorderApprox d_h (s * (d_g + 1) ^ 2) h := by
    change coeffVector d_h (MvPolynomial.map α h) ∈ imageClosure (circuitImage K τ d_h _)
    rw [← hφ, Projection.map_hom, ← hcomp, ← transform]
    apply imageClosure_mono _ (imageClosure_polynomial hborder coords)
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨φK.hom (homogeneousComponent d_g q), ?_, (transform q).symm⟩
    exact (strassen_gate_homogenization_proof hq d_g).1.project φK
  refine ⟨?_, hmain⟩
  have heq : coeffVector d_h (MvPolynomial.map α (homogeneousComponent d_h h)) =
      coeffVector d_h (MvPolynomial.map α h) := by
    funext i
    simp [coeffVector, coeff_map, coeff_homogeneousComponent, i.property]
  rw [BorderApprox, GeometricBorderApprox, heq]
  exact hmain

end ProjectionTransfer

end BorderVP

end
