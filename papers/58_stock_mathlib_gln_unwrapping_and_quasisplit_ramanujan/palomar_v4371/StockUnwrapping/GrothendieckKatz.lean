module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.FiniteType

public section

open scoped Matrix Polynomial nonZeroDivisors

namespace StockLanglands.GrothendieckKatzBridge

noncomputable def extendDerivationOfFormallyEtale
    (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallyEtale S T] (D₀ : Derivation R S S) : Derivation R T T :=
  KaehlerDifferential.linearMapEquivDerivation R T <|
    (((Algebra.linearMap S T).comp D₀.liftKaehlerDifferential).liftBaseChange T).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap

theorem extendDerivationOfFormallyEtale_algebraMap
    (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallyEtale S T] (D₀ : Derivation R S S) (s : S) :
    extendDerivationOfFormallyEtale R S T D₀ (algebraMap S T s) = algebraMap S T (D₀ s) := by
  change ((((Algebra.linearMap S T).comp D₀.liftKaehlerDifferential).liftBaseChange T).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap)
      (KaehlerDifferential.D R T (algebraMap S T s)) = algebraMap S T (D₀ s)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp

theorem ratFunc_essFiniteType (k : Type) [Field k] :
    Algebra.EssFiniteType k (RatFunc k) := by
  have : Algebra.EssFiniteType k[X] (RatFunc k) :=
    Algebra.EssFiniteType.of_isLocalization (S := RatFunc k) k[X]⁰
  exact Algebra.EssFiniteType.comp k k[X] (RatFunc k)

theorem ratFunc_isAlgebraic_over_polynomial (k : Type) [Field k] :
    Algebra.IsAlgebraic k[X] (RatFunc k) := by
  refine ⟨fun f => ?_⟩
  refine ⟨Polynomial.C (RatFunc.denom f) * Polynomial.X - Polynomial.C (RatFunc.num f), ?_, ?_⟩
  · intro h
    have hc := congrArg (fun p : k[X][X] => p.coeff 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc
    exact RatFunc.denom_ne_zero f hc
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    have hd : algebraMap k[X] (RatFunc k) (RatFunc.denom f) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
    have hfn : algebraMap k[X] (RatFunc k) (RatFunc.denom f) * f =
        algebraMap k[X] (RatFunc k) (RatFunc.num f) := by
      rw [mul_comm, ← eq_div_iff hd, RatFunc.num_div_denom]
    rw [hfn, sub_self]

theorem ratFunc_X_isTranscendenceBasis (k : Type) [Field k] :
    IsTranscendenceBasis k (fun _ : Fin 1 => (RatFunc.X : RatFunc k)) := by
  have hpoly : IsTranscendenceBasis k (fun _ : Fin 1 => (Polynomial.X : k[X])) :=
    IsTranscendenceBasis.polynomial (ι := Fin 1) (R := k)
  have : Algebra.IsAlgebraic k[X] (RatFunc k) := ratFunc_isAlgebraic_over_polynomial k
  simpa [Function.comp_def] using
    hpoly.algebraMap_comp (S := k[X]) (A := RatFunc k)

noncomputable def ratFuncDeriv (k : Type) [Field k] :
    Derivation k (RatFunc k) (RatFunc k) :=
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization k[X]⁰
  extendDerivationOfFormallyEtale k k[X] (RatFunc k) Polynomial.derivative'

theorem ratFuncDeriv_X (k : Type) [Field k] :
    ratFuncDeriv k RatFunc.X = 1 := by
  have : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization k[X]⁰
  change extendDerivationOfFormallyEtale k k[X] (RatFunc k) Polynomial.derivative'
    (algebraMap k[X] (RatFunc k) Polynomial.X) = 1
  rw [extendDerivationOfFormallyEtale_algebraMap]
  change algebraMap k[X] (RatFunc k) (Polynomial.derivative Polynomial.X) = 1
  simp

theorem exists_fundamental_matrix_of_span_horizontal
    (k : Type) [Field k] [CharZero k] (n : ℕ) (A : Matrix (Fin n) (Fin n) (RatFunc k))
    (M : Type) [Field M] [Algebra k M] [Algebra (RatFunc k) M]
    [IsScalarTower k (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    (hspan : Submodule.span M {v : Fin n → M | ∀ a,
      KaehlerDifferential.D k M (v a) +
        ∑ _l : Fin 1, ((A.map (algebraMap (RatFunc k) M) *ᵥ v) a) •
          KaehlerDifferential.D k M (algebraMap (RatFunc k) M RatFunc.X) = 0} = ⊤) :
    ∃ (D_M : Derivation k M M) (g : Matrix.GeneralLinearGroup (Fin n) M),
      (∀ f : RatFunc k, D_M (algebraMap (RatFunc k) M f) = algebraMap (RatFunc k) M (ratFuncDeriv k f)) ∧
      D_M (algebraMap (RatFunc k) M RatFunc.X) = 1 ∧
      g.val.map D_M + A.map (algebraMap (RatFunc k) M) * g.val = 0 := by
  have : CharZero (RatFunc k) := charZero_of_injective_algebraMap (RatFunc.C_injective (K := k))
  have : Algebra.IsSeparable (RatFunc k) M := inferInstance
  have : Algebra.FormallyEtale (RatFunc k) M := Algebra.FormallyEtale.of_isSeparable (RatFunc k) M
  let D_M : Derivation k M M := extendDerivationOfFormallyEtale k (RatFunc k) M (ratFuncDeriv k)
  have hcomp : ∀ f : RatFunc k,
      D_M (algebraMap (RatFunc k) M f) = algebraMap (RatFunc k) M (ratFuncDeriv k f) :=
    extendDerivationOfFormallyEtale_algebraMap k (RatFunc k) M (ratFuncDeriv k)
  have hX : D_M (algebraMap (RatFunc k) M RatFunc.X) = 1 := by
    rw [hcomp, ratFuncDeriv_X, map_one]
  set S : Set (Fin n → M) := {v : Fin n → M | ∀ a,
    KaehlerDifferential.D k M (v a) +
      ∑ _l : Fin 1, ((A.map (algebraMap (RatFunc k) M) *ᵥ v) a) •
        KaehlerDifferential.D k M (algebraMap (RatFunc k) M RatFunc.X) = 0}
  have hS_ode : ∀ v ∈ S, ∀ a : Fin n,
      D_M (v a) + (A.map (algebraMap (RatFunc k) M) *ᵥ v) a = 0 := by
    intro v hv a
    have h0 := congrArg D_M.liftKaehlerDifferential (hv a)
    simp only [Fin.sum_univ_one, map_add, map_smul, Derivation.liftKaehlerDifferential_comp_D,
      map_zero, hX, smul_eq_mul, mul_one] at h0
    exact h0
  obtain ⟨s, hsS, hsspan, hlin⟩ := exists_linearIndependent M S
  have htop : Submodule.span M s = ⊤ := hsspan.trans hspan
  let b₀ : Module.Basis s M (Fin n → M) :=
    Module.Basis.mk hlin (by rw [Subtype.range_coe, htop])
  have : Finite s := Module.Finite.finite_basis b₀
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis b₀, Module.finrank_fin_fun, Fintype.card_fin]
  let e : s ≃ Fin n := Fintype.equivOfCardEq hcard
  let b : Module.Basis (Fin n) M (Fin n → M) := b₀.reindex e
  let e₀ : Module.Basis (Fin n) M (Fin n → M) := Pi.basisFun M (Fin n)
  let g : Matrix.GeneralLinearGroup (Fin n) M :=
    ⟨e₀.toMatrix b, b.toMatrix e₀, e₀.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip e₀⟩
  refine ⟨D_M, g, hcomp, hX, ?_⟩
  ext a j
  have hbj : b j ∈ S := by
    dsimp [b]
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    exact hsS (e.symm j).2
  have hgj : ∀ c : Fin n, g.val c j = b j c := fun c => by
    dsimp [g, e₀]
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.zero_apply, hgj]
  simpa [Matrix.mulVec, dotProduct] using hS_ode (b j) hbj a

private theorem zeroModP_alg_congr (L : Type) [Field L] (alg₁ alg₂ : Algebra ℤ L) (c : ℕ → L) :
    (∃ (R : @Subalgebra ℤ L _ _ alg₁) (p₀ : ℕ),
      @Subalgebra.FG ℤ L _ _ alg₁ R ∧ ∀ p ≥ p₀, p.Prime → ∃ r ∈ R, c p = p * r) →
    (∃ (R : @Subalgebra ℤ L _ _ alg₂) (p₀ : ℕ),
      @Subalgebra.FG ℤ L _ _ alg₂ R ∧ ∀ p ≥ p₀, p.Prime → ∃ r ∈ R, c p = p * r) := by
  obtain rfl : alg₁ = alg₂ := Subsingleton.elim _ _
  exact id

theorem univariate_ratfunc_grothendieck_katz_of_inCoordinates_proof :
    (∀ (k : Type) [Field k] [CharZero k],
      Algebra.EssFiniteType k (RatFunc k) ∧
      AlgebraicIndependent k (fun _ : Fin 1 => (RatFunc.X : RatFunc k)) ∧
      Algebra.IsAlgebraic
        (Algebra.adjoin k (Set.range (fun _ : Fin 1 => (RatFunc.X : RatFunc k)))) (RatFunc k) ∧
      IsTranscendenceBasis k (fun _ : Fin 1 => (RatFunc.X : RatFunc k))) ∧
    ((∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
        (n d : ℕ) (x : Fin d → L) (D : Fin d → Derivation k L L) (A : Fin d → Matrix (Fin n) (Fin n) L),
        IsTranscendenceBasis k x → (∀ i j, D i (x j) = if i = j then 1 else 0) →
        (∀ i j, (A j).map (D i) + A i * A j = (A i).map (D j) + A j * A i) →
        (∀ i a b, ∃ (R : Subalgebra ℤ L) (p₀ : ℕ), R.FG ∧ ∀ p ≥ p₀, p.Prime →
          ∃ r ∈ R, (fun (v : Fin n → L) c => D i (v c) + (A i *ᵥ v) c)^[p] (Pi.single b 1) a = p * r) →
        ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra L M),
          IsScalarTower k L M ∧ FiniteDimensional L M ∧
          Submodule.span M {v : Fin n → M | ∀ a, KaehlerDifferential.D k M (v a) +
            ∑ l : Fin d, ((A l).map (algebraMap L M) *ᵥ v) a •
              KaehlerDifferential.D k M (algebraMap L M (x l)) = 0} = ⊤) →
      ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (A : Matrix (Fin n) (Fin n) (RatFunc k)),
        ∃ D₀ : Derivation k (RatFunc k) (RatFunc k), D₀ RatFunc.X = 1 ∧
          ((∀ a b : Fin n, ∃ (R : Subalgebra ℤ (RatFunc k)) (p₀ : ℕ), R.FG ∧ ∀ p ≥ p₀, p.Prime →
              ∃ r ∈ R, (fun (v : Fin n → RatFunc k) c => D₀ (v c) + (A *ᵥ v) c)^[p]
                (Pi.single b 1) a = p * r) →
            ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra (RatFunc k) M),
              IsScalarTower k (RatFunc k) M ∧ FiniteDimensional (RatFunc k) M ∧
              ∃ (D_M : Derivation k M M) (g : Matrix.GeneralLinearGroup (Fin n) M),
                (∀ f : RatFunc k, D_M (algebraMap (RatFunc k) M f) = algebraMap (RatFunc k) M (D₀ f)) ∧
                D_M (algebraMap (RatFunc k) M RatFunc.X) = 1 ∧
                g.val.map D_M + A.map (algebraMap (RatFunc k) M) * g.val = 0)) := by
  refine ⟨fun k _ _ => ?_, fun hInCoord k _ _ n A => ?_⟩
  · have htb := ratFunc_X_isTranscendenceBasis k
    exact ⟨ratFunc_essFiniteType k, htb.1, htb.isAlgebraic, htb⟩
  · refine ⟨ratFuncDeriv k, ratFuncDeriv_X k, fun hZeroModP => ?_⟩
    have : Algebra.EssFiniteType k (RatFunc k) := ratFunc_essFiniteType k
    obtain ⟨M, hFM, hAlgk, hAlgL, hTower, hFin, hSpan⟩ :=
      hInCoord k (RatFunc k) n 1 (fun _ => RatFunc.X) (fun _ => ratFuncDeriv k) (fun _ => A)
        (ratFunc_X_isTranscendenceBasis k)
        (fun i j => by simp [Subsingleton.elim i j, ratFuncDeriv_X])
        (fun _ _ => rfl)
        (fun _ a b => zeroModP_alg_congr (RatFunc k) _ _ _ (hZeroModP a b))
    let _ := hFM; let _ := hAlgk; let _ := hAlgL
    refine ⟨M, hFM, hAlgk, hAlgL, hTower, hFin, ?_⟩
    exact exists_fundamental_matrix_of_span_horizontal k n A M hSpan

end StockLanglands.GrothendieckKatzBridge

end
