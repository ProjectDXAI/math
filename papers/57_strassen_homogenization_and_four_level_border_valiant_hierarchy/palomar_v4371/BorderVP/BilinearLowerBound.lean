module

public import BorderVP.CrossMatrix

public section

namespace BorderVP

open MvPolynomial
open scoped BigOperators

section FlatteningRank

noncomputable section

private theorem program_crossMatrix_span {K : Type*} [CommRing K] {r : ℕ} :
    ∀ {m : ℕ} (p : Program K (Fin r ⊕ Fin r) m),
      ∃ (u v : Fin (2 * m) → Fin r → K), ∀ t : Fin m,
        crossMatrix (p.run MvPolynomial.C MvPolynomial.X t) ∈
          Submodule.span K (Set.range (fun a : Fin (2 * m) => Matrix.vecMulVec (u a) (v a)))
  | _, .nil => ⟨Fin.elim0, Fin.elim0, fun t => t.elim0⟩
  | k + 1, .snoc prev op a b => by
    obtain ⟨u, v, ih⟩ := program_crossMatrix_span prev
    let wires := prev.run MvPolynomial.C MvPolynomial.X
    let pa := a.read MvPolynomial.C MvPolynomial.X wires
    let pb := b.read MvPolynomial.C MvPolynomial.X wires
    let u₁ : Fin r → K := fun i => pa.coeff (Finsupp.single (Sum.inl i) 1)
    let v₁ : Fin r → K := fun j => pb.coeff (Finsupp.single (Sum.inr j) 1)
    let u₂ : Fin r → K := fun i => pb.coeff (Finsupp.single (Sum.inl i) 1)
    let v₂ : Fin r → K := fun j => pa.coeff (Finsupp.single (Sum.inr j) 1)
    let u' : Fin (2 * (k + 1)) → Fin r → K := fun idx =>
      if h : idx.val < 2 * k then u ⟨idx.val, h⟩
      else if idx.val = 2 * k then u₁ else u₂
    let v' : Fin (2 * (k + 1)) → Fin r → K := fun idx =>
      if h : idx.val < 2 * k then v ⟨idx.val, h⟩
      else if idx.val = 2 * k then v₁ else v₂
    have hsub : Submodule.span K (Set.range (fun c : Fin (2 * k) => Matrix.vecMulVec (u c) (v c))) ≤
        Submodule.span K (Set.range (fun c : Fin (2 * (k + 1)) => Matrix.vecMulVec (u' c) (v' c))) := by
      apply Submodule.span_mono
      rintro _ ⟨c, rfl⟩
      refine ⟨⟨c.val, by omega⟩, ?_⟩
      simp [u', v', c.isLt]
    have hmemRef : ∀ (rf : Ref K (Fin r ⊕ Fin r) k),
        crossMatrix (rf.read MvPolynomial.C MvPolynomial.X wires) ∈
          Submodule.span K (Set.range (fun c : Fin (2 * (k + 1)) => Matrix.vecMulVec (u' c) (v' c))) := by
      intro rf
      cases rf with
      | const c => simp [Ref.read, crossMatrix_C]
      | var x => simp [Ref.read, crossMatrix_X]
      | gate t => exact hsub (ih t)
    have h1 : Matrix.vecMulVec u₁ v₁ ∈
        Submodule.span K (Set.range (fun c : Fin (2 * (k + 1)) => Matrix.vecMulVec (u' c) (v' c))) := by
      apply Submodule.subset_span
      refine ⟨⟨2 * k, by omega⟩, ?_⟩
      simp [u', v']
    have h2 : Matrix.vecMulVec u₂ v₂ ∈
        Submodule.span K (Set.range (fun c : Fin (2 * (k + 1)) => Matrix.vecMulVec (u' c) (v' c))) := by
      apply Submodule.subset_span
      refine ⟨⟨2 * k + 1, by omega⟩, ?_⟩
      simp [u', v']
    refine ⟨u', v', fun t => ?_⟩
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · simp only [Program.run, Fin.lastCases_last]
      cases op with
      | add =>
        simpa [BinOp.apply, crossMatrix_add] using Submodule.add_mem _ (hmemRef a) (hmemRef b)
      | sub =>
        simpa [BinOp.apply, crossMatrix_sub] using Submodule.sub_mem _ (hmemRef a) (hmemRef b)
      | mul =>
        rw [BinOp.apply, crossMatrix_mul]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (hmemRef b))
            (Submodule.smul_mem _ _ (hmemRef a))) h1) h2
    · simp only [Program.run, Fin.lastCases_castSucc]
      exact hsub (ih t')

private theorem det_crossMatrix_eq_zero {F : Type*} [Field F] {r s : ℕ}
    (hrs : 2 * s < r) {p : MvPolynomial (Fin r ⊕ Fin r) F} (hp : Computes s p) :
    (crossMatrix p).det = 0 := by
  obtain ⟨m, hm, c, rfl⟩ := hp
  obtain ⟨u, v, hspan⟩ := program_crossMatrix_span c.program
  have hmem : crossMatrix c.polynomial ∈
      Submodule.span F (Set.range (fun a : Fin (2 * m) => Matrix.vecMulVec (u a) (v a))) := by
    cases h : c.output with
    | const a => simp [Circuit.polynomial, Circuit.eval, h, Ref.read, crossMatrix_C]
    | var x => simp [Circuit.polynomial, Circuit.eval, h, Ref.read, crossMatrix_X]
    | gate t => simpa [Circuit.polynomial, Circuit.eval, h, Ref.read] using hspan t
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨w, hw⟩ := hmem
  let U : Matrix (Fin r) (Fin (2 * m)) F := fun i a => w a * u a i
  let V : Matrix (Fin (2 * m)) (Fin r) F := fun a j => v a j
  have hfac : crossMatrix c.polynomial = U * V := by
    rw [← hw]
    ext i j
    rw [Matrix.mul_apply]
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, U, V, mul_assoc]
  have hlt : Module.finrank F (Fin (2 * m) → F) < Module.finrank F (Fin r → F) := by
    simp only [Module.finrank_fin_fun]; omega
  have hnotinj : ¬ Function.Injective V.mulVecLin := fun hinj =>
    (LinearMap.finrank_le_finrank_of_injective hinj).not_gt hlt
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨x, hVx, hx0⟩ := hnotinj
  have hMx : (crossMatrix c.polynomial).mulVec x = 0 := by
    rw [hfac, ← Matrix.mulVec_mulVec]
    change U.mulVec (V.mulVecLin x) = 0
    rw [hVx, Matrix.mulVec_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx0, hMx⟩

private theorem crossMatrix_bilinearForm {K : Type*} [CommRing K] {r : ℕ} :
    crossMatrix (bilinearForm K r) = 1 := by
  classical
  ext i j
  simp only [crossMatrix, bilinearForm, MvPolynomial.coeff_sum, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp only [crossExp, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, coeff_monomial]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (Finsupp.single (Sum.inr j : Fin r ⊕ Fin r) 1) ≠
          Finsupp.single (Sum.inr i : Fin r ⊕ Fin r) 1 := by
        intro h; have := congrArg (fun f => f (Sum.inr j)) h; simp [hij] at this
      simp [hij, hne]
  · intro k _ hki
    simp only [crossExp, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, coeff_monomial]
    have hne : Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 ≠
        Finsupp.single (Sum.inl k) 1 + Finsupp.single (Sum.inr k) 1 := by
      intro h; have := congrArg (fun f => f (Sum.inl k)) h; simp [hki.symm] at this
    simp [hne]
  · simp

theorem not_borderApprox_bilinearForm (F : Type*) [Field F] (s : ℕ) :
    ¬ BorderApprox 2 s (bilinearForm F (2 * s + 1)) := by
  intro hborder
  let K := AlgebraicClosure F
  let r := 2 * s + 1
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (DegreeMonomial (Fin r ⊕ Fin r) 2) K) :=
    Matrix.of fun i j : Fin r => MvPolynomial.X (crossMonomial i j)
  let qDet : MvPolynomial (DegreeMonomial (Fin r ⊕ Fin r) 2) K := M.det
  have heval (p : MvPolynomial (Fin r ⊕ Fin r) K) :
      MvPolynomial.eval (coeffVector 2 p) qDet = (crossMatrix p).det := by
    rw [show MvPolynomial.eval (coeffVector 2 p) M.det = (M.map (MvPolynomial.eval (coeffVector 2 p))).det
      from RingHom.map_det (MvPolynomial.eval (coeffVector 2 p)) M]
    congr 1
    ext i j
    exact MvPolynomial.eval_X (crossMonomial i j)
  have hvan : ∀ y ∈ circuitImage K (Fin r ⊕ Fin r) 2 s, MvPolynomial.eval y qDet = 0 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [heval]
    exact det_crossMatrix_eq_zero (by omega) hp
  have h0 := hborder qDet hvan
  rw [heval] at h0
  have hmap : MvPolynomial.map (algebraMap F K) (bilinearForm F r) = bilinearForm K r := by
    simp [bilinearForm, map_sum]
  rw [hmap, crossMatrix_bilinearForm, Matrix.det_one] at h0
  exact one_ne_zero h0

end

end FlatteningRank

end BorderVP

end
