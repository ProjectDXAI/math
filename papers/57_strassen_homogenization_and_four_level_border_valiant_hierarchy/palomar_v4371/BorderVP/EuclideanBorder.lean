module

public import BorderVP.CircuitAlgebra

public section

namespace BorderVP

open Filter MvPolynomial
open scoped Topology

private theorem continuous_eval_poly {ι K : Type*} [CommSemiring K] [TopologicalSpace K]
    [IsTopologicalSemiring K] (q : MvPolynomial ι K) :
    Continuous (fun x : ι → K => MvPolynomial.eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have h : (fun x : ι → K => eval x (C a)) = fun _ => a := by funext x; simp
    rw [h]; exact continuous_const
  | add p₁ p₂ hp₁ hp₂ =>
    have h : (fun x : ι → K => eval x (p₁ + p₂)) = fun x => eval x p₁ + eval x p₂ := by
      funext x; exact map_add (eval x) p₁ p₂
    rw [h]; exact hp₁.add hp₂
  | mul_X p i hp =>
    have h : (fun x : ι → K => eval x (p * X i)) = fun x => eval x p * x i := by
      funext x; simp [map_mul]
    rw [h]; exact hp.mul (continuous_apply i)

private theorem map_eval_ringEquiv {ι K L : Type*} [CommRing K] [CommRing L]
    (e : K ≃+* L) (q : MvPolynomial ι L) (v : ι → K) :
    e (eval v (MvPolynomial.map e.symm.toRingHom q)) = eval (e ∘ v) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add, map_add, map_add, hp₁, hp₂]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, map_X, eval_X, eval_X, Function.comp_apply]

private theorem complex_algebraMap_surjective :
    Function.Surjective (algebraMap ℂ (AlgebraicClosure ℂ)) := by
  intro x
  have hmin : Irreducible (minpoly ℂ x) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral x)
  have hdeg : (minpoly ℂ x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible (k := ℂ) hmin
  have hnat : (minpoly ℂ x).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hmon : (minpoly ℂ x).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral x)
  let a : ℂ := -(minpoly ℂ x).coeff 0
  have hpoly : minpoly ℂ x = Polynomial.X - Polynomial.C a := by
    ext n
    rcases n with _ | _ | n
    · simp [a]
    · have hlc : (minpoly ℂ x).coeff 1 = 1 := by
        rw [← hnat]; exact hmon.leadingCoeff
      simp [hlc]
    · have hgt : (minpoly ℂ x).natDegree < n + 2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp [Polynomial.coeff_X]
  have hae : Polynomial.aeval x (minpoly ℂ x) = 0 := minpoly.aeval ℂ x
  rw [hpoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hae
  exact ⟨a, hae.symm⟩

private noncomputable def complexEquivAlgClosure : ℂ ≃+* AlgebraicClosure ℂ :=
  RingEquiv.ofBijective (algebraMap ℂ (AlgebraicClosure ℂ))
    ⟨(algebraMap ℂ (AlgebraicClosure ℂ)).injective, complex_algebraMap_surjective⟩

theorem borderApprox_of_euclidean_border_circuit_proof {σ : Type*} {s : ℕ}
    {p : MvPolynomial σ ℂ} (h : HasBorderCircuit s p) (d : ℕ) :
    GeometricBorderApprox ℂ d s p ∧ BorderApprox d s p := by
  obtain ⟨P, hP, hlim⟩ := h
  have hgeom : GeometricBorderApprox ℂ d s p := by
    intro q hq
    have hpi : Tendsto (fun k => coeffVector d (P k)) atTop (𝓝 (coeffVector d p)) :=
      tendsto_pi_nhds.mpr fun i => hlim i.val
    have hev : Tendsto (fun k => eval (coeffVector d (P k)) q) atTop (𝓝 (eval (coeffVector d p) q)) :=
      (continuous_eval_poly q).continuousAt.tendsto.comp hpi
    have hzero : (fun k => eval (coeffVector d (P k)) q) = fun _ => (0 : ℂ) := by
      funext k
      exact hq _ ⟨P k, hP k, rfl⟩
    rw [hzero] at hev
    exact tendsto_nhds_unique hev tendsto_const_nhds
  refine ⟨hgeom, ?_⟩
  intro q hq
  let e := complexEquivAlgClosure
  let qC : MvPolynomial (DegreeMonomial σ d) ℂ := MvPolynomial.map e.symm.toRingHom q
  have hvan : ∀ y ∈ circuitImage ℂ σ d s, eval y qC = 0 := by
    rintro y ⟨g, hg, rfl⟩
    apply e.injective
    rw [map_zero, map_eval_ringEquiv]
    have hcomp : e ∘ coeffVector d g = coeffVector d (MvPolynomial.map e.toRingHom g) := by
      funext i; simp [coeffVector, coeff_map]
    rw [hcomp]
    exact hq _ ⟨MvPolynomial.map e.toRingHom g, hg.map e.toRingHom, rfl⟩
  have h0 : eval (coeffVector d p) qC = 0 := hgeom qC hvan
  have hpcomp : coeffVector d (MvPolynomial.map (algebraMap ℂ (AlgebraicClosure ℂ)) p) =
      e ∘ coeffVector d p := by
    funext i; exact coeff_map (algebraMap ℂ (AlgebraicClosure ℂ)) p i.val
  rw [hpcomp, ← map_eval_ringEquiv e q (coeffVector d p), h0, map_zero]

end BorderVP

end
