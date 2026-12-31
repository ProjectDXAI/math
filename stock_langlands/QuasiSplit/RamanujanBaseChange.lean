module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import QuasiSplit.TwistedLGroupHilbert90

public section

namespace StockLanglands.TwistedLGroup

theorem twisted_lgroup_semidirect_norm_and_steinberg_orbit_proof :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (θ : Equiv.Perm ι),
      (∃ (φ : Multiplicative ℤ →* MulAut (ι → ℂˣ)),
        (∀ (t t' : ι → ℂˣ) (k l : ℤ),
          (⟨t, Multiplicative.ofAdd k⟩ * ⟨t', Multiplicative.ofAdd l⟩ : SemidirectProduct (ι → ℂˣ) (Multiplicative ℤ) φ) =
            ⟨fun i => t i * t' ((θ ^ k) i), Multiplicative.ofAdd (k + l)⟩) ∧
        (∀ (s t : ι → ℂˣ),
          (⟨s, 1⟩ * ⟨t, Multiplicative.ofAdd 1⟩ * (⟨s, 1⟩ : SemidirectProduct (ι → ℂˣ) (Multiplicative ℤ) φ)⁻¹) =
            ⟨fun i => s i * t i * (s (θ i))⁻¹, Multiplicative.ofAdd 1⟩) ∧
        ∀ (t : ι → ℂˣ) (r : ℕ),
          ((⟨t, Multiplicative.ofAdd 1⟩ : SemidirectProduct (ι → ℂˣ) (Multiplicative ℤ) φ) ^ r) =
            ⟨fun i => ∏ k ∈ Finset.range r, t ((θ^[k]) i), Multiplicative.ofAdd (r : ℤ)⟩) ∧
      (∀ (r : ℕ), θ^[r] = id →
        (∀ (t : ι → ℂˣ) (i : ι), ∏ k ∈ Finset.range r, t ((θ^[k]) (θ i)) = ∏ k ∈ Finset.range r, t ((θ^[k]) i)) ∧
        (∀ (s : ι → ℂˣ) (i : ι), ∏ k ∈ Finset.range r, (s ((θ^[k]) i) * (s (θ ((θ^[k]) i)))⁻¹) = 1)) ∧
      (MulAction.IsPretransitive (Subgroup.zpowers θ) ι → ∀ t : ι → ℂˣ,
        (∀ i : ι, ∏ k ∈ Finset.range (Fintype.card ι), t ((θ^[k]) i) = 1) ↔ ∃ s : ι → ℂˣ, ∀ i : ι, t i = s i * (s (θ i))⁻¹) ∧
      ∀ [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ) ι)],
        Function.Surjective (fun (t : ι → ℂˣ) (O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι)) =>
          ∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), t j) ∧
        ∀ t₁ t₂ : ι → ℂˣ,
          ((fun O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) => ∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), t₁ j) =
            (fun O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) => ∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), t₂ j)) ↔
            ∃ s : ι → ℂˣ, ∀ i : ι, t₁ i = s i * t₂ i * (s (θ i))⁻¹ := by
  intro ι _ _ θ
  refine ⟨?_, fun r hr => ⟨norm_theta_invariant θ hr, norm_coboundary_eq_one θ hr⟩, ?_, ?_⟩
  · refine ⟨torusAutHom θ, fun t t' k l => ?_, fun s t => ?_, fun t r => ?_⟩
    · refine SemidirectProduct.ext (funext fun i => rfl) ?_
      simp [ofAdd_add]
    · refine SemidirectProduct.ext (funext fun i => ?_) (by simp)
      change (s i * (torusAutHom θ 1 t) i) *
        (torusAutHom θ ((1 * Multiplicative.ofAdd 1) * 1⁻¹) (torusAutHom θ 1⁻¹ s⁻¹)) i =
        s i * t i * (s (θ i))⁻¹
      dsimp [torusAutHom]
      simp [mul_assoc]
    · induction r with
      | zero =>
        refine SemidirectProduct.ext (funext fun i => ?_) (by simp)
        simp
      | succ r ih =>
        rw [pow_succ, ih]
        refine SemidirectProduct.ext (funext fun i => ?_) ?_
        · change (∏ k ∈ Finset.range r, t ((θ^[k]) i)) * t ((θ ^ (r : ℤ)) i) =
            ∏ k ∈ Finset.range (r + 1), t ((θ^[k]) i)
          rw [zpow_natCast, Equiv.Perm.coe_pow, Finset.prod_range_succ]
        · simp [← ofAdd_add]
  · intro htrans t
    classical
    rcases isEmpty_or_nonempty ι with hempty | hne
    · exact ⟨fun _ => ⟨1, fun i => hempty.elim i⟩, fun _ i => hempty.elim i⟩
    · have hsub : Subsingleton (Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι)) := by
        refine ⟨fun a b => ?_⟩
        rw [← Quotient.out_eq a, ← Quotient.out_eq b]
        apply Quotient.sound
        exact htrans.exists_smul_eq b.out a.out
      have hall : ∀ O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι),
          Finset.univ.filter (fun j => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) j = O) =
            Finset.univ := fun O => by
        ext j; simp [Subsingleton.elim (Quotient.mk _ j) O]
      have hm : ∀ O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι),
          Function.minimalPeriod θ O.out = Fintype.card ι := fun O => by
        rw [← orbit_card_eq_minimalPeriod θ O, hall O, Finset.card_univ]
      have hiff := orbit_prod_eq_iff_twisted_conj θ t 1
      simp only [Pi.one_apply, Finset.prod_const_one, mul_one] at hiff
      rw [← hiff]
      constructor
      · intro h
        funext O
        rw [orbit_prod_eq_range_minimalPeriod θ O t, hm O]
        exact h O.out
      · intro h i
        let O₀ : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) := Quotient.mk _ i
        have hper : θ^[Fintype.card ι] = id := by
          ext x
          have hxO : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) x = O₀ :=
            Subsingleton.elim _ _
          have hmem : x ∈ Finset.univ.filter (fun j =>
              Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) j = O₀) := by simp [hxO]
          rw [orbitFinset_eq_image_minimalPeriod] at hmem
          rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
          rw [← hm O₀, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
            Function.iterate_minimalPeriod, id_eq]
        have horb_eq : ∀ x y : ι,
            ∏ k ∈ Finset.range (Fintype.card ι), t ((θ^[k]) x) =
              ∏ k ∈ Finset.range (Fintype.card ι), t ((θ^[k]) y) := by
          intro x y
          rcases htrans.exists_smul_eq x y with ⟨⟨g, hg⟩, rfl⟩
          rcases Subgroup.mem_zpowers_iff.mp hg with ⟨z, rfl⟩
          let r : ℕ := (z % (Fintype.card ι : ℤ)).toNat
          have hpos : (0 : ℤ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
          have hz_eq : (θ ^ z) x = (θ^[r]) x := by
            have hdiv := (Int.mul_ediv_add_emod z (Fintype.card ι : ℤ)).symm
            have hrZ : (r : ℤ) = z % (Fintype.card ι : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne')
            rw [← hrZ] at hdiv
            conv_lhs => rw [hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_natCast,
              Equiv.Perm.coe_pow]
            have hcard1 : θ ^ Fintype.card ι = 1 := by
              ext w; rw [Equiv.Perm.coe_pow, congrFun hper w]; rfl
            rw [zpow_mul, zpow_natCast, hcard1, one_zpow]; rfl
          change ∏ k ∈ Finset.range (Fintype.card ι), t ((θ^[k]) x) =
            ∏ k ∈ Finset.range (Fintype.card ι), t ((θ^[k]) ((θ ^ z) x))
          rw [hz_eq]
          induction r with
          | zero => rfl
          | succ r ihr =>
            rw [Function.iterate_succ_apply', norm_theta_invariant θ hper t ((θ^[r]) x), ihr]
        rw [horb_eq i O₀.out, ← hm O₀, ← orbit_prod_eq_range_minimalPeriod θ O₀ t]
        exact congrFun h O₀
  · intro _
    exact ⟨orbit_prod_surjective θ, orbit_prod_eq_iff_twisted_conj θ⟩

theorem period_mul_range_prod {ι : Type} (τ : Equiv.Perm ι) (t : ι → ℂˣ) (x : ι)
    {m : ℕ} (hper : (τ^[m]) x = x) (q : ℕ) :
    ∏ k ∈ Finset.range (m * q), t ((τ^[k]) x) =
      (∏ k ∈ Finset.range m, t ((τ^[k]) x)) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : (τ^[m * q]) x = x := by
      clear ih
      induction q with
      | zero => rfl
      | succ q ihq =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hper]
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [add_comm, Function.iterate_add_apply, hmul]

theorem quasisplit_outer_twisted_ramanujan_from_split_base_change_proof :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (_v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
      (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (θ : Equiv.Perm ι)
      (k : ℤ) (d_v : ℕ) [DecidableRel (MulAction.orbitRel (Subgroup.zpowers (θ ^ k)) ι)],
      M.IsFiniteCartan → (∀ i j, M (θ i) (θ j) = M i j) → 0 < d_v → ((θ ^ k)^[d_v]) = id →
      ∀ c_v : ι → ℂˣ, (∀ i : ι, ‖((∏ m ∈ Finset.range d_v, c_v (((θ ^ k)^[m]) i) : ℂˣ) : ℂ)‖ = 1) →
        (∀ (O : Quotient (MulAction.orbitRel (Subgroup.zpowers (θ ^ k)) ι)) (s : ι → ℂˣ),
          (∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), (s j * c_v j * (s ((θ ^ k) j))⁻¹)) =
            (∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), c_v j) ∧
          ‖((∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), c_v j : ℂˣ) : ℂ)‖ = 1) ∧
        ∃ (c'_v s : ι → ℂˣ), (∀ i : ι, c'_v i = s i * c_v i * (s ((θ ^ k) i))⁻¹) ∧
          (∀ i : ι, c'_v ((θ ^ k) i) = c'_v i) ∧ (∀ i : ι, ‖(c'_v i : ℂ)‖ = 1) := by
  intro F E _ _ _ _ _ _v ι _ _ _M θ k d_v _ _hM _hθ hd_pos hd_id c_v hnorm
  let τ : Equiv.Perm ι := θ ^ k
  have horb_norm : ∀ O : Quotient (MulAction.orbitRel (Subgroup.zpowers τ) ι),
      ‖((∏ j ∈ Finset.univ.filter (fun j => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) ι) j = O), c_v j : ℂˣ) : ℂ)‖ = 1 := by
    intro O
    let m := Function.minimalPeriod τ O.out
    have hper_dv : Function.IsPeriodicPt τ d_v O.out := congrFun hd_id O.out
    rcases hper_dv.minimalPeriod_dvd with ⟨q, hdv_eq⟩
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp at hdv_eq; omega
      · exact hq
    have hpow := period_mul_range_prod τ c_v O.out Function.iterate_minimalPeriod q
    rw [← hdv_eq, ← orbit_prod_eq_range_minimalPeriod τ O c_v] at hpow
    have hn1 := hnorm O.out
    change ‖((∏ m ∈ Finset.range d_v, c_v ((τ^[m]) O.out) : ℂˣ) : ℂ)‖ = 1 at hn1
    rw [hpow, Units.val_pow_eq_pow_val, norm_pow] at hn1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq_pos.ne').mp hn1
  have hgauge : ∀ (O : Quotient (MulAction.orbitRel (Subgroup.zpowers τ) ι)) (s : ι → ℂˣ),
      (∏ j ∈ Finset.univ.filter (fun j => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) ι) j = O),
        (s j * c_v j * (s (τ j))⁻¹)) =
      (∏ j ∈ Finset.univ.filter (fun j => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) ι) j = O), c_v j) := by
    intro O s
    have hiff := (orbit_prod_eq_iff_twisted_conj τ (fun j => s j * c_v j * (s (τ j))⁻¹) c_v).mpr
      ⟨s, fun _ => rfl⟩
    exact congrFun hiff O
  refine ⟨fun O s => ⟨hgauge O s, horb_norm O⟩, ?_⟩
  let z : Quotient (MulAction.orbitRel (Subgroup.zpowers τ) ι) → ℂˣ := fun O =>
    complexUnitNthRoot
      (∏ j ∈ Finset.univ.filter (fun j => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) ι) j = O), c_v j)
      (Function.minimalPeriod τ O.out)
  let c'_v : ι → ℂˣ := fun i => z (Quotient.mk _ i)
  have hphi_eq : (fun O : Quotient (MulAction.orbitRel (Subgroup.zpowers τ) ι) =>
      ∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), c'_v j) =
      (fun O : Quotient (MulAction.orbitRel (Subgroup.zpowers τ) ι) =>
      ∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), c_v j) := by
    funext O
    have hconst : ∀ j ∈ Finset.univ.filter (fun j => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) ι) j = O),
        c'_v j = z O := fun j hj => by dsimp [c'_v]; rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, orbit_card_eq_minimalPeriod τ O]
    exact complexUnitNthRoot_pow _ (minimalPeriod_pos_perm τ O.out)
  obtain ⟨s, hs⟩ := (orbit_prod_eq_iff_twisted_conj τ c'_v c_v).mp hphi_eq
  refine ⟨c'_v, s, hs, fun i => ?_, fun i => ?_⟩
  · dsimp [c'_v]; congr 1; apply Quotient.sound; exact ⟨⟨τ, Subgroup.mem_zpowers τ⟩, rfl⟩
  · let O : Quotient (MulAction.orbitRel (Subgroup.zpowers τ) ι) := Quotient.mk _ i
    have hm_pos : 0 < Function.minimalPeriod τ O.out := minimalPeriod_pos_perm τ O.out
    have hpow : (c'_v i) ^ (Function.minimalPeriod τ O.out) =
        ∏ j ∈ Finset.univ.filter (fun j => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) ι) j = O), c_v j :=
      complexUnitNthRoot_pow _ hm_pos
    have hn : ‖(c'_v i : ℂ)‖ ^ (Function.minimalPeriod τ O.out) = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, hpow]; exact horb_norm O
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm_pos.ne').mp hn

end StockLanglands.TwistedLGroup

end
