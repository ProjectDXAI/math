import GaussianModel.ArthurParameters.BaseChange.Main
import GaussianModel.ArthurParameters.Spectrum.Reductive.Main
import Results.AllFields.SplitGroups.AdelicQuotientTopology
import Results.AllFields.SplitGroups.FreeActionBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArthurParameters.SplitReductiveGlobal

open NumberField IsDedekindDomain MeasureTheory Filter Topology Matrix Chevalley
open GaussianFoundations.Ideles (Place arch)
open GaussianFoundations.Ideles renaming ev → evAt
open scoped AdeleRing Pointwise InnerProductSpace ENNReal NNReal

section MultiPlaceFreeAction

variable {ι n E : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  [Field E] [NumberField E] {C : Cartan ι} (G : Chevalley C n)

/-- Any finite-adele element `a ∈ G(𝔸_E)` with trivial archimedean projection (`arch a = 1`)
acts freely on the automorphic quotient `G.Space E = G(𝔸_E) / G(E)`. -/
theorem free_action_of_trivial_arch {a : G.points 𝔸[E]}
    (harch : GeneralLinearGroup.map arch a.1 = 1) {ω : G.Space E}
    (hfix : a • ω = ω) : a = 1 := by
  induction ω using QuotientGroup.induction_on with | _ g =>
  obtain ⟨γ, -, e⟩ := QuotientGroup.eq.1 hfix.symm
  obtain rfl : γ = 1 := Chevalley.map_injective' (f := arch.comp (algebraMap E 𝔸[E]))
    (RingHom.injective _) <|
    (congrArg (GeneralLinearGroup.map arch) e).trans (by simp [harch])
  have h1 : g⁻¹ * (a * g) = 1 := Subtype.ext (e.symm.trans (map_one _))
  have h2 : a * g = 1 * g := (inv_mul_eq_one.mp h1).symm.trans (one_mul g).symm
  exact mul_right_cancel h2

/-- Recursive product embedding `(i : Fin k) → G(E_{v_i}) → G(𝔸_E)` along `k` finite places. -/
def placesProdAux : (k : ℕ) → (v : Fin k → Place E) →
    ((i : Fin k) → G.points ((v i).adicCompletion E)) → G.points 𝔸[E]
  | 0, _, _ => 1
  | k + 1, v, x =>
      G.place (v 0) (x 0) * placesProdAux k (fun j => v j.succ) (fun j => x j.succ)

theorem placesProdAux_zero (v : Fin 0 → Place E)
    (x : (i : Fin 0) → G.points ((v i).adicCompletion E)) :
    placesProdAux G 0 v x = 1 := rfl

theorem placesProdAux_succ (k : ℕ) (v : Fin (k + 1) → Place E)
    (x : (i : Fin (k + 1)) → G.points ((v i).adicCompletion E)) :
    placesProdAux G (k + 1) v x =
      G.place (v 0) (x 0) * placesProdAux G k (fun j => v j.succ) (fun j => x j.succ) := rfl

theorem component_place_ne_local {u w : Place E} (hne : u ≠ w)
    (z : G.points (w.adicCompletion E)) :
    G.component u (G.place w z) = 1 :=
  Subtype.ext (Arithmetic.ev_matrixAt_ne hne z.1)

theorem component_placesProdAux_of_ne : ∀ (k : ℕ) (v : Fin k → Place E)
    (u : Place E) (_ : ∀ i, v i ≠ u)
    (x : (i : Fin k) → G.points ((v i).adicCompletion E)),
    G.component u (placesProdAux G k v x) = 1
  | 0, v, u, _, x => by
    rw [placesProdAux_zero, map_one]
  | k + 1, v, u, hne, x => by
    rw [placesProdAux_succ, map_mul]
    have h0 : G.component u (G.place (v 0) (x 0)) = 1 :=
      component_place_ne_local G (hne 0).symm (x 0)
    rw [h0, one_mul]
    exact component_placesProdAux_of_ne k (fun j => v j.succ) u
      (fun j => hne j.succ) (fun j => x j.succ)

theorem placesProdAux_one : ∀ (k : ℕ) (v : Fin k → Place E),
    placesProdAux G k v 1 = 1
  | 0, v => placesProdAux_zero G v 1
  | k + 1, v => by
    rw [placesProdAux_succ]
    have h0 : (1 : (i : Fin (k + 1)) → G.points ((v i).adicCompletion E)) 0 = 1 := rfl
    have htail : (fun j : Fin k =>
        (1 : (i : Fin (k + 1)) → G.points ((v i).adicCompletion E)) j.succ) = 1 := rfl
    rw [h0, htail, map_one, one_mul, placesProdAux_one k (fun j => v j.succ)]

theorem placesProdAux_mul : ∀ (k : ℕ) (v : Fin k → Place E) (_ : Function.Injective v)
    (x y : (i : Fin k) → G.points ((v i).adicCompletion E)),
    placesProdAux G k v (x * y) = placesProdAux G k v x * placesProdAux G k v y
  | 0, v, _, x, y => by
    rw [placesProdAux_zero, placesProdAux_zero, placesProdAux_zero, mul_one]
  | k + 1, v, hv, x, y => by
    rw [placesProdAux_succ, placesProdAux_succ, placesProdAux_succ]
    have hv' : Function.Injective (fun j : Fin k => v j.succ) :=
      fun a b h => Fin.succ_injective k (hv h)
    have h0 : (x * y) 0 = x 0 * y 0 := rfl
    have htail : (fun j : Fin k => (x * y) j.succ) =
        (fun j : Fin k => x j.succ) * (fun j : Fin k => y j.succ) := rfl
    rw [h0, htail, map_mul,
      placesProdAux_mul k (fun j => v j.succ) hv' (fun j => x j.succ) (fun j => y j.succ)]
    have hcomp : G.component (v 0)
        (placesProdAux G k (fun j => v j.succ) (fun j => x j.succ)) = 1 :=
      component_placesProdAux_of_ne G k (fun j => v j.succ) (v 0)
        (fun j h => Fin.succ_ne_zero j (hv h)) (fun j => x j.succ)
    have hcomm : Commute
        (placesProdAux G k (fun j => v j.succ) (fun j => x j.succ))
        (G.place (v 0) (y 0)) :=
      G.commute_place (v 0) hcomp (y 0)
    rw [mul_assoc (G.place (v 0) (x 0)), mul_assoc (G.place (v 0) (x 0)),
      ← mul_assoc (G.place (v 0) (y 0)), ← hcomm.eq, mul_assoc]

/-- Multi-place group homomorphism `∏_{i : Fin k} G(E_{v_i}) →* G(𝔸_E)` for any `k` distinct
finite places `v : Fin k → Place E`. -/
def placesProd {k : ℕ} (v : Fin k → Place E) (hv : Function.Injective v) :
    ((i : Fin k) → G.points ((v i).adicCompletion E)) →* G.points 𝔸[E] where
  toFun := placesProdAux G k v
  map_one' := placesProdAux_one G k v
  map_mul' := placesProdAux_mul G k v hv

theorem placesProd_apply {k : ℕ} (v : Fin k → Place E) (hv : Function.Injective v)
    (x : (i : Fin k) → G.points ((v i).adicCompletion E)) :
    placesProd G v hv x = placesProdAux G k v x := rfl

theorem arch_placesProdAux : ∀ (k : ℕ) (v : Fin k → Place E)
    (x : (i : Fin k) → G.points ((v i).adicCompletion E)),
    GeneralLinearGroup.map arch (placesProdAux G k v x).1 = 1
  | 0, v, x => by
    rw [placesProdAux_zero, Subgroup.coe_one, map_one]
  | k + 1, v, x => by
    rw [placesProdAux_succ, Subgroup.coe_mul, map_mul]
    have h0 : GeneralLinearGroup.map arch (G.place (v 0) (x 0)).1 = 1 :=
      Arithmetic.arch_matrixAt (x 0).1
    rw [h0, one_mul]
    exact arch_placesProdAux k (fun j => v j.succ) (fun j => x j.succ)

theorem arch_placesProd {k : ℕ} (v : Fin k → Place E) (hv : Function.Injective v)
    (x : (i : Fin k) → G.points ((v i).adicCompletion E)) :
    GeneralLinearGroup.map arch (placesProd G v hv x).1 = 1 := by
  rw [placesProd_apply]
  exact arch_placesProdAux G k v x

theorem component_placesProdAux : ∀ (k : ℕ) (v : Fin k → Place E) (_ : Function.Injective v)
    (x : (i : Fin k) → G.points ((v i).adicCompletion E)) (i : Fin k),
    G.component (v i) (placesProdAux G k v x) = x i
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, v, hv, x, i => by
    have hv' : Function.Injective (fun j : Fin k => v j.succ) :=
      fun a b h => Fin.succ_injective k (hv h)
    refine Fin.cases ?_ ?_ i
    · rw [placesProdAux_succ, map_mul, G.component_place]
      have hrest : G.component (v 0)
          (placesProdAux G k (fun j => v j.succ) (fun j => x j.succ)) = 1 :=
        component_placesProdAux_of_ne G k (fun j => v j.succ) (v 0)
          (fun j h => Fin.succ_ne_zero j (hv h)) (fun j => x j.succ)
      rw [hrest, mul_one]
    · intro j
      rw [placesProdAux_succ, map_mul]
      have h0 : G.component (v j.succ) (G.place (v 0) (x 0)) = 1 :=
        component_place_ne_local G (fun h => Fin.succ_ne_zero j (hv h)) (x 0)
      rw [h0, one_mul]
      exact component_placesProdAux k (fun l => v l.succ) hv' (fun l => x l.succ) j

theorem component_placesProd {k : ℕ} (v : Fin k → Place E) (hv : Function.Injective v)
    (x : (i : Fin k) → G.points ((v i).adicCompletion E)) (i : Fin k) :
    G.component (v i) (placesProd G v hv x) = x i := by
  rw [placesProd_apply]
  exact component_placesProdAux G k v hv x i

/-- Exact multi-place free action theorem: for any `k` distinct finite places `v : Fin k → Place E`,
`∏_{i : Fin k} G(E_{v_i})` acts freely on the adelic automorphic quotient `G.Space E = G(𝔸_E) / G(E)`. -/
theorem placesProd_smul_eq {k : ℕ} (v : Fin k → Place E) (hv : Function.Injective v)
    (x : (i : Fin k) → G.points ((v i).adicCompletion E)) (ω : G.Space E) :
    placesProd G v hv x • ω = ω ↔ x = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_one, one_smul]⟩
  have h1 : placesProd G v hv x = 1 :=
    free_action_of_trivial_arch G (arch_placesProd G v hv x) h
  funext i
  have hc := congrArg (G.component (v i)) h1
  simpa [component_placesProd] using hc

theorem continuous_placesProdAux : ∀ (k : ℕ) (v : Fin k → Place E),
    Continuous (placesProdAux G k v)
  | 0, v => by
    have heq : placesProdAux G 0 v = fun _ => (1 : G.points 𝔸[E]) :=
      funext (placesProdAux_zero G v)
    rw [heq]
    exact continuous_const
  | k + 1, v => by
    have heq : placesProdAux G (k + 1) v =
        fun x => G.place (v 0) (x 0) * placesProdAux G k (fun j => v j.succ) (fun j => x j.succ) :=
      funext (placesProdAux_succ G k v)
    rw [heq]
    have hc0 : Continuous (fun x : (i : Fin (k + 1)) → G.points ((v i).adicCompletion E) =>
        G.place (v 0) (x 0)) :=
      (G.continuous_place (v 0)).comp (continuous_apply 0)
    have hproj : Continuous (fun (x : (i : Fin (k + 1)) → G.points ((v i).adicCompletion E))
        (j : Fin k) => x j.succ) :=
      continuous_pi fun j => continuous_apply j.succ
    have hcrest : Continuous (fun x : (i : Fin (k + 1)) → G.points ((v i).adicCompletion E) =>
        placesProdAux G k (fun j => v j.succ) (fun j => x j.succ)) :=
      (continuous_placesProdAux k (fun j => v j.succ)).comp hproj
    exact hc0.mul hcrest

theorem continuous_placesProd {k : ℕ} (v : Fin k → Place E) (hv : Function.Injective v) :
    Continuous (placesProd G v hv) := by
  have heq : (placesProd G v hv : _ → G.points 𝔸[E]) = placesProdAux G k v := rfl
  rw [heq]
  exact continuous_placesProdAux G k v

/-- Multi-place Rokhlin slice theorem across any `k` distinct finite places (`Tier-2`
weak-containment vacuity mechanism): given a bi-invariant Haar measure `ν` on
`A = ∏_{i : Fin k} G(E_{v_i})`, for any compact subset `Z ⊆ A`, `G.Space E` admits a
positive-measure `∏_{i : Fin k} G(𝒪_{v_i})`-invariant measurable slice `W` whose `Z`-translates
overlap only modulo `∏_{i : Fin k} G(𝒪_{v_i})`. -/
theorem multiplace_rokhlin_slice {k : ℕ} (v : Fin k → Place E) (hv : Function.Injective v)
    (ν : Measure ((i : Fin k) → G.points ((v i).adicCompletion E)))
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {Z : Set ((i : Fin k) → G.points ((v i).adicCompletion E))} (hZ : IsCompact Z) :
    let J : Subgroup ((i : Fin k) → G.points ((v i).adicCompletion E)) :=
      Subgroup.pi Set.univ fun i => G.integral (v i)
    ∃ W : Set (G.Space E),
      MeasurableSet W ∧ G.measure E W ≠ 0 ∧ G.measure E W ≠ ⊤ ∧
      (∀ u ∈ J, ∀ ω ∈ W, placesProd G v hv u • ω ∈ W) ∧
      ∀ a ∈ Z, ∀ b ∈ Z, ∀ ω : G.Space E,
        placesProd G v hv a • ω ∈ W → placesProd G v hv b • ω ∈ W → a * b⁻¹ ∈ J := by
  intro J
  let A := (i : Fin k) → G.points ((v i).adicCompletion E)
  have hJ_eq : (J : Set A) = Set.pi Set.univ fun i => (G.integral (v i) : Set _) :=
    Set.ext fun _ => Iff.rfl
  have hJ_compact : IsCompact (J : Set A) := by
    rw [hJ_eq]; exact isCompact_univ_pi fun i => G.isCompact_integral (v i)
  have hJ_open : IsOpen (J : Set A) := by
    rw [hJ_eq]; exact isOpen_set_pi Set.finite_univ fun i _ => G.isOpen_integral (v i)
  have hcont : Continuous (fun p : A × G.Space E => placesProd G v hv p.1 • p.2) :=
    ((continuous_placesProd G v hv).comp continuous_fst).smul continuous_snd
  have hm_ne : G.measure E ≠ 0 := IsProbabilityMeasure.ne_zero (G.measure E)
  exact SectionsAndComplements.Close.SplitReductiveGroups.Free.exists_slice
    (π := placesProd G v hv) (m := G.measure E) (J := J)
    hcont ν hJ_compact hJ_open
    (fun a ω h => (placesProd_smul_eq G v hv a ω).1 h) hm_ne hZ

end MultiPlaceFreeAction

section GlobalSmoothSpectrum

variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  {C : Cartan ι} (G : Chevalley C n)

/-- Sharp non-vacuous global multi-place automorphic spectral predicate for a split Chevalley
group `G` over a number field `E` outside a finite set `S` of ramified places. -/
def GlobalSmoothDiscreteInSpectrum
    (E : Type) [Field E] [NumberField E]
    (S : Finset (Place E))
    (g : (v : Place E) → v ∉ S → ι → ℂˣ) : Prop :=
  ∃ φ : ℕ → Lp ℂ 2 (G.measure E),
    Change.IsSmooth (Change.automorphic G E) φ ∧ ¬Change.IsNull φ ∧
    ∀ (v : Place E) (hv : v ∉ S),
      Change.IsEigen G (Change.Tame.whole v) ((Change.automorphic G E).comp (G.place v)) (g v hv) φ

/-- Every global smooth discrete packet occurs (`Change.Occurs`) at every unramified place `v ∉ S`. -/
theorem globalSmoothDiscrete_occurs {E : Type} [Field E] [NumberField E]
    {S : Finset (Place E)} {g : (v : Place E) → v ∉ S → ι → ℂˣ}
    (h : GlobalSmoothDiscreteInSpectrum G E S g) (v : Place E) (hv : v ∉ S) :
    Change.Occurs G (Change.Tame.whole v) (g v hv) := by
  rcases h with ⟨φ, hsmooth, _, heigen⟩
  exact ⟨φ, hsmooth, heigen v hv⟩

/-- Discrete countability of the global smooth discrete spectrum at every unramified place `v`. -/
theorem globalSmoothDiscrete_countable_thin (E : Type) [Field E] [NumberField E] (v : Place E) :
    ∃ D : Set ℂ, D.Countable ∧
      ∀ (S : Finset (Place E)) (g : (w : Place E) → w ∉ S → ι → ℂˣ) (hv : v ∉ S),
        GlobalSmoothDiscreteInSpectrum G E S g → Change.Thin C D (g v hv) := by
  obtain ⟨D, hcount, hthin⟩ := Change.exists_thin G (E := E) (Change.Tame.whole v)
  exact ⟨D, hcount, fun S g hv hglob => hthin (g v hv) (globalSmoothDiscrete_occurs G hglob v hv)⟩

/-- Explicit non-vacuity of `GlobalSmoothDiscreteInSpectrum`: the constant automorphic `L²`
function `1 ∈ L²(G(𝔸_E)/G(E))` witnesses `GlobalSmoothDiscreteInSpectrum G E S` with Satake
parameters `g_triv(v)_i = |𝒪_E / v|` across every number field `E` and finite set `S`. -/
theorem globalSmoothDiscrete_trivial_nonvacuous
    (E : Type) [Field E] [NumberField E] (S : Finset (Place E)) :
    ∃ g : (v : Place E) → v ∉ S → ι → ℂˣ,
      (∀ (v : Place E) (hv : v ∉ S) (i : ι), ((g v hv i : ℂˣ) : ℂ) = (v.asIdeal.absNorm : ℂ)) ∧
      GlobalSmoothDiscreteInSpectrum G E S g := by
  have hnorm_ne (v : Place E) : (v.asIdeal.absNorm : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne_bot
  let g : (v : Place E) → v ∉ S → ι → ℂˣ :=
    fun v _ _ => Units.mk0 (v.asIdeal.absNorm : ℂ) (hnorm_ne v)
  refine ⟨g, fun _ _ _ => rfl, ?_⟩
  let c1 : Lp ℂ 2 (G.measure E) := Lp.const 2 (G.measure E) (1 : ℂ)
  have hfix : ∀ γ : G.points 𝔸[E], Change.automorphic G E γ c1 = c1 :=
    fun γ => Change.regular_const (G.measure E) (1 : ℂ) γ
  have hc1_norm : ‖c1‖ = 1 := by
    simp [c1, Lp.norm_const']
  refine ⟨fun _ => c1, ?_, ?_, ?_⟩
  · intro ε hε
    refine Filter.Eventually.of_forall fun γ _ => ?_
    rw [hfix γ, sub_self, norm_zero]
    exact hε.le
  · intro hnull
    have hself : Tendsto (fun _ : ℕ => ⟪c1, c1⟫_ℂ) atTop (𝓝 (0 : ℂ)) := hnull c1
    have hinner : ⟪c1, c1⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hc1_norm]
      norm_num
    rw [hinner] at hself
    have h1 : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 (1 : ℂ)) := tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h1 hself)
  · intro v hv
    refine ⟨fun _ => hc1_norm, fun μ _ => ?_⟩
    have hproj : ∀ x : G.points (v.adicCompletion E),
        Change.coset ((Change.automorphic G E).comp (G.place v))
          (Change.iwahori G (Change.Tame.whole v)) x c1 = c1 := by
      intro x
      have hmem : c1 ∈ Change.fixed ((Change.automorphic G E).comp (G.place v))
          (Change.iwahori G (Change.Tame.whole v)) :=
        fun k _ => hfix (G.place v k)
      rw [Change.coset_apply, Change.proj_eq_self.2 hmem]
      change Change.proj _ _ (Change.automorphic G E (G.place v x) c1) = c1
      rw [hfix (G.place v x), Change.proj_eq_self.2 hmem]
    have hshift : Change.shift G (Change.Tame.whole v)
        ((Change.automorphic G E).comp (G.place v)) μ c1 =
        (Chevalley.char μ (g v hv)).1 • c1 := by
      unfold Change.shift
      rw [_root_.smul_apply, hproj]
      congr 1
      have hne : (v.asIdeal.absNorm : ℂ) ≠ 0 := hnorm_ne v
      have hchar_eq : ∀ s : Finset ι,
          (v.asIdeal.absNorm : ℂ) ^ (∑ i ∈ s, μ i) =
            ((∏ i ∈ s, (g v hv i) ^ μ i : ℂˣ) : ℂ) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, zpow_add₀ hne, Finset.prod_insert hi, Units.val_mul, ih]
          simp [g, Units.val_zpow_eq_zpow_val]
      simpa [Change.Tame.whole, Chevalley.char] using hchar_eq Finset.univ
    simp only [hshift, sub_self, tendsto_const_nhds]

/-- Multi-place prime-degree cyclic Galois base-change transfer for `GlobalSmoothDiscreteInSpectrum`. -/
theorem globalSmoothDiscrete_prime_cyclic_base_change :
    ∀ᶠ N in atTop, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
      (S : Finset (Place E)) (g : (u : Place E) → u ∉ S → ι → ℂˣ)
      (_ : GlobalSmoothDiscreteInSpectrum G E S g)
      (v : Place E) (hv : v ∉ S) (w : Place F) (c : Change.Convenient v w),
      Module.finrank E F = N →
      (∀ θ : Gal(F/E), θ ≠ 1 → Change.Descends G θ) ∧
      (c.tame = Change.Tame.whole v → Change.Dominant (g v hv) → G.InSpectrum w (g v hv)) := by
  filter_upwards [Change.eventually_transfers G] with N hN
  intro E F _ _ _ _ _ S g hglob v hv w c hfin
  obtain ⟨hdesc, hspec⟩ := hN E F v w c hfin
  refine ⟨hdesc, fun htame hdom => hspec (g v hv) hdom ?_⟩
  rw [htame]
  exact globalSmoothDiscrete_occurs G hglob v hv

end GlobalSmoothSpectrum

section GeneralSplitIsogenyTransfer

variable {ι κ n m E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Field E] [NumberField E] {C : Cartan ι} {D : Datum C κ}

/-- Multi-place central-character unitarity and Chevalley-cover transfer for general split
reductive groups `G : Split D n` (covering arbitrary isogeny types `SO_{2r}`, `Spin_8`,
`PSO_{2r}`, `E_6^ad`, `E_7^ad`, `F_4`, `E_8`) outside a finite set `S` of places. -/
theorem split_multiplace_central_and_cover_transfer
    (G : Split D n) (F : Chevalley C m)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (g : (v : HeightOneSpectrum (𝓞 E)) → v ∉ S → κ → ℂˣ)
    (hspec : ∀ (v : HeightOneSpectrum (𝓞 E)) (hv : v ∉ S), G.InSpectrum v (g v hv)) :
    (∀ (v : HeightOneSpectrum (𝓞 E)) (hv : v ∉ S) (ν : κ → ℤ),
      (∀ i, D.root i ⬝ᵥ ν = 0) → ‖∏ k, ((g v hv k : ℂˣ) : ℂ) ^ ν k‖ = 1) ∧
    (∀ (v : HeightOneSpectrum (𝓞 E)) (hv : v ∉ S),
      (G.cover F).InSpectrum v (fun i => ∏ k, (g v hv k) ^ D.coroot i k)) :=
  ⟨fun v hv ν hzero => (hspec v hv).central ν hzero,
   fun v hv => (hspec v hv).cover F⟩

end GeneralSplitIsogenyTransfer

end ArthurParameters.SplitReductiveGlobal
