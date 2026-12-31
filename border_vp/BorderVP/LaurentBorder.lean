module

public import BorderVP.CircuitAlgebra

public section

namespace BorderVP

open MvPolynomial

section LaurentMap

private def laurentMap {F K : Type*} [Field F] [Field K] (f : F →+* K) :
    LaurentSeries F →+* LaurentSeries K where
  toFun x := HahnSeries.map x f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

private theorem laurentMap_coeff {F K : Type*} [Field F] [Field K] (f : F →+* K)
    (x : LaurentSeries F) (i : ℤ) : (laurentMap f x).coeff i = f (x.coeff i) := rfl

end LaurentMap

section SymbolicAbstraction

variable {A B K σ : Type*} [Zero A] [CommRing K]

private def refConst {n : ℕ} : Ref A σ n → A
  | .const a => a
  | .var _ => 0
  | .gate _ => 0

private noncomputable def Ref.abstract {n : ℕ} (slot : ℕ) :
    Ref A σ n → Ref (MvPolynomial ℕ K) σ n
  | .var i => .var i
  | .gate i => .gate i
  | .const _ => .const (MvPolynomial.X slot)

private noncomputable def Program.abstract :
    {m : ℕ} → Program A σ m → Program (MvPolynomial ℕ K) σ m
  | _, .nil => .nil
  | k + 1, .snoc prev op a b =>
    .snoc prev.abstract op (a.abstract (2 * k + 1)) (b.abstract (2 * k + 2))

private def Program.vals : {m : ℕ} → Program A σ m → ℕ → A
  | _, .nil => fun _ => 0
  | k + 1, .snoc prev _ a b => fun idx =>
    if idx = 2 * k + 1 then refConst a
    else if idx = 2 * k + 2 then refConst b
    else prev.vals idx

private noncomputable def Circuit.abstract {m : ℕ} (c : Circuit A σ m) :
    Circuit (MvPolynomial ℕ K) σ m :=
  ⟨c.program.abstract, c.output.abstract 0⟩

private def Circuit.vals {m : ℕ} (c : Circuit A σ m) (idx : ℕ) : A :=
  if idx = 0 then refConst c.output else c.program.vals idx

private theorem Program.vals_eq_of_lt {m : ℕ} (p : Program A σ m) (idx : ℕ)
    (h : 2 * m < idx) : p.vals idx = 0 := by
  induction p with
  | nil => rfl
  | @snoc k prev _ a b ih =>
    have h1 : idx ≠ 2 * k + 1 := by omega
    have h2 : idx ≠ 2 * k + 2 := by omega
    simp only [Program.vals, h1, h2, ite_false]
    exact ih (by omega)

private theorem Ref.subst_abstract {n : ℕ} (slot : ℕ) (r : Ref A σ n)
    (ev : MvPolynomial ℕ K → B) (f : A → B)
    (hslot : ev (MvPolynomial.X slot) = f (refConst r)) :
    (r.abstract (K := K) slot).subst Sum.inl ev = r.subst Sum.inl f := by
  cases r with
  | var _ | gate _ => rfl
  | const a => simp [Ref.abstract, Ref.subst, refConst] at hslot ⊢; exact hslot

private theorem Program.subst_abstract {m : ℕ} (p : Program A σ m)
    (ev : MvPolynomial ℕ K → B) (f : A → B)
    (hvals : ∀ idx, 1 ≤ idx → idx ≤ 2 * m → ev (MvPolynomial.X idx) = f (p.vals idx)) :
    (p.abstract (K := K)).subst Sum.inl ev = p.subst Sum.inl f := by
  induction p with
  | nil => rfl
  | @snoc k prev op a b ih =>
    simp only [Program.abstract, Program.subst]
    congr 1
    · apply ih
      intro idx h1 h2
      have := hvals idx h1 (by omega)
      have hne1 : idx ≠ 2 * k + 1 := by omega
      have hne2 : idx ≠ 2 * k + 2 := by omega
      simpa [Program.vals, hne1, hne2] using this
    · apply Ref.subst_abstract
      have := hvals (2 * k + 1) (by omega) (by omega)
      simpa [Program.vals] using this
    · apply Ref.subst_abstract
      have := hvals (2 * k + 2) (by omega) (by omega)
      have hne : 2 * k + 2 ≠ 2 * k + 1 := by omega
      simpa [Program.vals, hne] using this

private theorem Circuit.mapConstants_abstract {m : ℕ} (c : Circuit A σ m)
    (ev : MvPolynomial ℕ K → B) (f : A → B)
    (hvals : ∀ idx, ev (MvPolynomial.X idx) = f (c.vals idx)) :
    (c.abstract (K := K)).mapConstants ev = c.mapConstants f := by
  simp only [Circuit.mapConstants, Circuit.abstract, Circuit.subst]
  congr 1
  · apply Program.subst_abstract
    intro idx h1 _
    have h0 : idx ≠ 0 := by omega
    simpa [Circuit.vals, h0] using hvals idx
  · apply Ref.subst_abstract
    simpa [Circuit.vals] using hvals 0

end SymbolicAbstraction

section LaurentToZariski

private theorem eval₂_eval₂_comp {ι κ K R : Type*} [CommRing K] [CommRing R]
    (φ : K →+* R) (v : κ → R) (g : ι → MvPolynomial κ K) (f : MvPolynomial ι K) :
    eval₂ φ v (eval₂ MvPolynomial.C g f) = eval₂ φ (fun i => eval₂ φ v (g i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | mul_X p i hp => simp [hp]

private theorem hom_eval₂_general {ι K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    (c : K →+* R) (h : R →+* S) (v : ι → R) (f : MvPolynomial ι K) :
    h (eval₂ c v f) = eval₂ (h.comp c) (h ∘ v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | mul_X p i hp => simp [hp]

theorem borderApprox_of_laurent_approximates_proof {F σ : Type*} [Field F] {s : ℕ}
    {p : MvPolynomial σ F} (h : LaurentApproximates s p) (d : ℕ) :
    BorderApprox d s p := by
  obtain ⟨Q, ⟨m, hm, c, hQ⟩, happrox⟩ := h
  let K := AlgebraicClosure F
  let α : F →+* K := algebraMap F K
  let αL : LaurentSeries F →+* LaurentSeries K := laurentMap α
  let cSym : Circuit (MvPolynomial ℕ K) σ m := c.abstract
  let Psym : MvPolynomial σ (MvPolynomial ℕ K) := cSym.polynomial
  intro f hf
  let Fcomp : MvPolynomial ℕ K := eval₂ MvPolynomial.C (fun μ : DegreeMonomial σ d => Psym.coeff μ.val) f
  have hFvan : ∀ v : ℕ → K, eval v Fcomp = 0 := by
    intro v
    have hcomp : eval v Fcomp = eval (fun μ : DegreeMonomial σ d => eval v (Psym.coeff μ.val)) f :=
      eval₂_eval₂_comp (RingHom.id K) v _ f
    rw [hcomp]
    have hvec : (fun μ : DegreeMonomial σ d => eval v (Psym.coeff μ.val)) =
        coeffVector d (cSym.mapConstants (eval v)).polynomial := by
      funext μ
      rw [cSym.map_polynomial (eval v), coeffVector, coeff_map]
    rw [hvec]
    exact hf _ ⟨(cSym.mapConstants (eval v)).polynomial, ⟨m, hm, cSym.mapConstants (eval v), rfl⟩, rfl⟩
  have hFzero : Fcomp = 0 :=
    MvPolynomial.funext fun v => by rw [hFvan v, map_zero]
  let evL : MvPolynomial ℕ K →+* LaurentSeries K :=
    MvPolynomial.eval₂Hom HahnSeries.C (fun idx => αL (c.vals idx))
  have hmapSym : MvPolynomial.map evL Psym = MvPolynomial.map αL Q := by
    rw [← cSym.map_polynomial evL, ← hQ, ← c.map_polynomial αL]
    congr 1
    exact c.mapConstants_abstract (K := K) evL αL (fun idx => by simp [evL])
  have hLzero : eval₂ HahnSeries.C
      (fun μ : DegreeMonomial σ d => (MvPolynomial.map αL Q).coeff μ.val) f = 0 := by
    have h0 : evL Fcomp = 0 := by rw [hFzero, map_zero]
    have hev := eval₂_eval₂_comp HahnSeries.C (fun idx => αL (c.vals idx))
      (fun μ : DegreeMonomial σ d => Psym.coeff μ.val) f
    change eval₂ HahnSeries.C (fun idx => αL (c.vals idx)) Fcomp = 0 at h0
    rw [hev] at h0
    convert h0 using 2
    funext μ
    rw [← hmapSym, coeff_map]
    rfl
  let yPS : DegreeMonomial σ d → PowerSeries K := fun μ =>
    PowerSeries.mk fun n : ℕ => ((MvPolynomial.map αL Q).coeff μ.val).coeff (n : ℤ)
  have hyLift : ∀ μ : DegreeMonomial σ d,
      HahnSeries.ofPowerSeries ℤ K (yPS μ) = (MvPolynomial.map αL Q).coeff μ.val := by
    intro μ
    ext i
    cases i with
    | ofNat n =>
      change ((HahnSeries.ofPowerSeries ℤ K) (yPS μ)).coeff (n : ℤ) =
        (((MvPolynomial.map αL) Q).coeff μ.val).coeff (n : ℤ)
      rw [HahnSeries.ofPowerSeries_apply_coeff]
      simp [yPS]
    | negSucc n =>
      have hneg : Int.negSucc n ≤ 0 := by omega
      have hne : Int.negSucc n ≠ 0 := by omega
      have hlhs : (HahnSeries.ofPowerSeries ℤ K (yPS μ)).coeff (Int.negSucc n) = 0 := by
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
        rintro ⟨k, _, hk⟩
        exact Int.noConfusion hk
      rw [hlhs, coeff_map]
      change (0 : K) = (laurentMap α (Q.coeff μ.val)).coeff (Int.negSucc n)
      rw [laurentMap_coeff, happrox μ.val (Int.negSucc n) hneg, ite_eq_right hne, map_zero]
  have hPSzero : eval₂ PowerSeries.C yPS f = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [map_zero, hom_eval₂_general PowerSeries.C (HahnSeries.ofPowerSeries ℤ K) yPS f]
    have hcompC : (HahnSeries.ofPowerSeries ℤ K).comp PowerSeries.C = HahnSeries.C :=
      RingHom.ext fun r => HahnSeries.ofPowerSeries_C (Γ := ℤ) r
    rw [hcompC]
    have hcompY : (HahnSeries.ofPowerSeries ℤ K) ∘ yPS =
        fun μ : DegreeMonomial σ d => (MvPolynomial.map αL Q).coeff μ.val :=
      funext hyLift
    rw [hcompY]
    exact hLzero
  have hconst := congrArg PowerSeries.constantCoeff hPSzero
  rw [map_zero, hom_eval₂_general PowerSeries.C PowerSeries.constantCoeff yPS f] at hconst
  have hcompId : PowerSeries.constantCoeff.comp PowerSeries.C = RingHom.id K := by
    ext r; simp
  rw [hcompId] at hconst
  have hconstY : PowerSeries.constantCoeff ∘ yPS = coeffVector d (MvPolynomial.map α p) := by
    funext μ
    change ((MvPolynomial.map αL Q).coeff μ.val).coeff 0 = (MvPolynomial.map α p).coeff μ.val
    rw [coeff_map, coeff_map]
    change (laurentMap α (Q.coeff μ.val)).coeff 0 = α (p.coeff μ.val)
    rw [laurentMap_coeff, happrox μ.val 0 le_rfl, ite_eq_left rfl]
  rw [hconstY] at hconst
  exact hconst

end LaurentToZariski

end BorderVP

end
