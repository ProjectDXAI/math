module

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SemidirectProduct

public section

namespace StockLanglands.TwistedLGroup

@[expose] def torusAutHom {ι : Type} (θ : Equiv.Perm ι) :
    Multiplicative ℤ →* MulAut (ι → ℂˣ) where
  toFun k :=
    { toFun := fun t i => t ((θ ^ Multiplicative.toAdd k) i)
      invFun := fun t i => t ((θ ^ (-Multiplicative.toAdd k)) i)
      left_inv := fun t => funext fun i => by
        dsimp; rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
      right_inv := fun t => funext fun i => by
        dsimp; rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
      map_mul' := fun _ _ => rfl }
  map_one' := by ext t i; simp
  map_mul' k l := by
    ext t i; dsimp
    rw [add_comm, zpow_add, Equiv.Perm.mul_apply]

@[expose] def semidirectEquiv {ι : Type} (θ : Equiv.Perm ι) :
    ((ι → ℂˣ) × ℤ) ≃ SemidirectProduct (ι → ℂˣ) (Multiplicative ℤ) (torusAutHom θ) where
  toFun p := ⟨p.1, Multiplicative.ofAdd p.2⟩
  invFun s := (s.left, Multiplicative.toAdd s.right)
  left_inv _ := rfl
  right_inv _ := rfl

@[expose, instance_reducible] def semidirectGroup {ι : Type} (θ : Equiv.Perm ι) :
    Group ((ι → ℂˣ) × ℤ) :=
  (semidirectEquiv θ).group

theorem norm_theta_invariant {ι : Type} (θ : Equiv.Perm ι) {r : ℕ} (hr : θ^[r] = id)
    (t : ι → ℂˣ) (i : ι) :
    ∏ k ∈ Finset.range r, t ((θ^[k]) (θ i)) = ∏ k ∈ Finset.range r, t ((θ^[k]) i) := by
  apply mul_right_cancel (b := t i)
  have h1 : (∏ k ∈ Finset.range r, t ((θ^[k]) (θ i))) * t i =
      ∏ k ∈ Finset.range (r + 1), t ((θ^[k]) i) := by
    rw [Finset.prod_range_succ']; simp [Function.iterate_succ_apply]
  have h2 : (∏ k ∈ Finset.range r, t ((θ^[k]) i)) * t i =
      ∏ k ∈ Finset.range (r + 1), t ((θ^[k]) i) := by
    rw [Finset.prod_range_succ, congrFun hr i]; rfl
  exact h1.trans h2.symm

theorem coboundary_partial_prod {ι : Type} (θ : Equiv.Perm ι) (s : ι → ℂˣ) (i : ι) (n : ℕ) :
    ∏ k ∈ Finset.range n, (s ((θ^[k]) i) * (s (θ ((θ^[k]) i)))⁻¹) =
      s i * (s ((θ^[n]) i))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Function.iterate_succ_apply', mul_assoc, inv_mul_cancel_left]

theorem norm_coboundary_eq_one {ι : Type} (θ : Equiv.Perm ι) {r : ℕ} (hr : θ^[r] = id)
    (s : ι → ℂˣ) (i : ι) :
    ∏ k ∈ Finset.range r, (s ((θ^[k]) i) * (s (θ ((θ^[k]) i)))⁻¹) = 1 := by
  rw [coboundary_partial_prod, congrFun hr i, id_eq, mul_inv_cancel]

theorem minimalPeriod_pos_perm {ι : Type} [Fintype ι] (θ : Equiv.Perm ι) (x : ι) :
    0 < Function.minimalPeriod θ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf θ, orderOf_pos θ, by
    change ((θ ^ orderOf θ) x) = x; rw [pow_orderOf_eq_one]; rfl⟩

theorem orbitFinset_eq_image_minimalPeriod {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : Equiv.Perm ι) [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ) ι)]
    (O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι)) :
    Finset.univ.filter (fun j => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) j = O) =
      (Finset.range (Function.minimalPeriod θ O.out)).image (fun k => (θ^[k]) O.out) := by
  let m := Function.minimalPeriod θ O.out
  have hm : 0 < m := minimalPeriod_pos_perm θ O.out
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hj
    rcases Quotient.exact (hj.trans (Quotient.out_eq O).symm) with ⟨⟨g, hg⟩, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨z, rfl⟩
    let r : ℕ := (z % (m : ℤ)).toNat
    have hmZ : (0 : ℤ) < m := Nat.cast_pos.mpr hm
    refine ⟨r, by have := Int.emod_nonneg z hmZ.ne'; have := Int.emod_lt_of_pos z hmZ; omega, ?_⟩
    have hmod : z = (m : ℤ) * (z / (m : ℤ)) + (r : ℤ) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg z hmZ.ne')]
      exact (Int.mul_ediv_add_emod z (m : ℤ)).symm
    change (θ^[r]) O.out = (θ ^ z) O.out
    rw [hmod, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow]
    congr 1
    have hfix : (θ ^ m) O.out = O.out := by
      rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
    have hfixZ : ∀ q : ℤ, ((θ ^ (m : ℤ)) ^ q) O.out = O.out := by
      intro q
      induction q using Int.induction_on with
      | zero => rfl
      | succ n ihn =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ihn, zpow_natCast, hfix]
      | pred n ihn =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, Equiv.Perm.mul_apply, ihn]
        have hfixZ0 : (θ ^ (m : ℤ)) O.out = O.out := by rw [zpow_natCast, hfix]
        conv_lhs => rw [← hfixZ0]
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [zpow_mul]; exact (hfixZ (z / (m : ℤ))).symm
  · rintro ⟨k, _, rfl⟩
    conv_rhs => rw [← Quotient.out_eq O]
    apply Quotient.sound
    refine ⟨⟨θ ^ k, Subgroup.pow_mem _ (Subgroup.mem_zpowers θ) k⟩, ?_⟩
    change (θ ^ k) O.out = (θ^[k]) O.out
    rw [Equiv.Perm.coe_pow]

theorem injOn_range_minimalPeriod {ι : Type} (θ : Equiv.Perm ι) (x : ι) :
    Set.InjOn (fun k : ℕ => (θ^[k]) x) (Finset.range (Function.minimalPeriod θ x)) := by
  intro a ha b hb hab
  dsimp at hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have hper : Function.IsPeriodicPt θ (b - a) x := by
      change (θ^[b - a]) x = x
      have h1 : (θ^[b]) x = (θ^[a]) ((θ^[b - a]) x) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
      exact (θ.injective.iterate a) (by rw [← h1, hab])
    have := hper.minimalPeriod_le (Nat.sub_pos_of_lt hlt); omega
  · rfl
  · exfalso
    have hper : Function.IsPeriodicPt θ (a - b) x := by
      change (θ^[a - b]) x = x
      have h1 : (θ^[a]) x = (θ^[b]) ((θ^[a - b]) x) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]
      exact (θ.injective.iterate b) (by rw [← h1, hab])
    have := hper.minimalPeriod_le (Nat.sub_pos_of_lt hgt); omega

theorem orbit_prod_eq_range_minimalPeriod {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : Equiv.Perm ι) [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ) ι)]
    (O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι)) (f : ι → ℂˣ) :
    (∏ j ∈ Finset.univ.filter (fun j => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) j = O), f j) =
      ∏ k ∈ Finset.range (Function.minimalPeriod θ O.out), f ((θ^[k]) O.out) := by
  rw [orbitFinset_eq_image_minimalPeriod θ O, Finset.prod_image (injOn_range_minimalPeriod θ O.out)]

theorem orbit_card_eq_minimalPeriod {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : Equiv.Perm ι) [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ) ι)]
    (O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι)) :
    (Finset.univ.filter (fun j => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) j = O)).card =
      Function.minimalPeriod θ O.out := by
  rw [orbitFinset_eq_image_minimalPeriod θ O,
    Finset.card_image_of_injOn (injOn_range_minimalPeriod θ O.out), Finset.card_range]

@[expose] noncomputable def complexUnitNthRoot (u : ℂˣ) (m : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (Complex.log (u : ℂ) / (m : ℂ))) (Complex.exp_ne_zero _)

theorem complexUnitNthRoot_pow (u : ℂˣ) {m : ℕ} (hm : 0 < m) :
    (complexUnitNthRoot u m) ^ m = u := by
  ext
  rw [Units.val_pow_eq_pow_val, complexUnitNthRoot, Units.val_mk0,
    ← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
    Complex.exp_log u.ne_zero]

theorem orbit_prod_surjective {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : Equiv.Perm ι) [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ) ι)] :
    Function.Surjective (fun (t : ι → ℂˣ) (O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι)) =>
      ∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), t j) := by
  intro u
  let z : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) → ℂˣ := fun O =>
    complexUnitNthRoot (u O) (Function.minimalPeriod θ O.out)
  refine ⟨fun i => z (Quotient.mk _ i), ?_⟩
  funext O
  dsimp only
  have hconst : ∀ j ∈ Finset.univ.filter (fun j => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) j = O),
      z (Quotient.mk _ j) = z O := fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, orbit_card_eq_minimalPeriod θ O]
  exact complexUnitNthRoot_pow (u O) (minimalPeriod_pos_perm θ O.out)

theorem orbit_prod_eq_iff_twisted_conj {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : Equiv.Perm ι) [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ) ι)]
    (t₁ t₂ : ι → ℂˣ) :
    ((fun O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) =>
        ∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), t₁ j) =
      (fun O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) =>
        ∏ j ∈ Finset.univ.filter (Quotient.mk _ · = O), t₂ j)) ↔
      ∃ s : ι → ℂˣ, ∀ i : ι, t₁ i = s i * t₂ i * (s (θ i))⁻¹ := by
  constructor
  · intro heq
    let w : ι → ℂˣ := fun i => t₁ i * (t₂ i)⁻¹
    have hw_orb : ∀ O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι),
        ∏ k ∈ Finset.range (Function.minimalPeriod θ O.out), w ((θ^[k]) O.out) = 1 := fun O => by
      rw [← orbit_prod_eq_range_minimalPeriod θ O w]
      dsimp [w]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, congrFun heq O, mul_inv_cancel]
    have hex_k : ∀ i : ι, ∃ k < Function.minimalPeriod θ (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) i).out,
        (θ^[k]) (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) i).out = i := fun i => by
      have hmem : i ∈ Finset.univ.filter (fun j =>
          Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) j = Quotient.mk _ i) := by simp
      rw [orbitFinset_eq_image_minimalPeriod] at hmem; simpa using hmem
    choose kOf hk_lt hk_eq using hex_k
    let s : ι → ℂˣ := fun i =>
      (∏ r ∈ Finset.range (kOf i),
        w ((θ^[r]) (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) i).out))⁻¹
    refine ⟨s, fun i => ?_⟩
    let O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) := Quotient.mk _ i
    have hO_next : (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers θ) ι) (θ i)) = O :=
      Quotient.sound ⟨⟨θ, Subgroup.mem_zpowers θ⟩, rfl⟩
    let m := Function.minimalPeriod θ O.out
    have hstep_eq : (θ^[kOf (θ i)]) O.out = (θ^[kOf i + 1]) O.out := by
      have h1 := hk_eq (θ i); rw [hO_next] at h1
      rw [h1, Function.iterate_succ_apply', hk_eq i]
    have hws : w i = s i * (s (θ i))⁻¹ := by
      by_cases hlast : kOf i + 1 < m
      · have hkn : kOf (θ i) = kOf i + 1 := injOn_range_minimalPeriod θ O.out
          (Finset.mem_range.mpr (by simpa [hO_next, m] using hk_lt (θ i)))
          (Finset.mem_range.mpr hlast) hstep_eq
        dsimp [s]
        simp only [hO_next, O, hkn, inv_inv, Finset.prod_range_succ, ← mul_assoc,
          inv_mul_cancel, one_mul, hk_eq i]
      · have hkm : kOf i + 1 = m := by have := hk_lt i; dsimp [O, m] at *; omega
        have hstep0 : (θ^[kOf (θ i)]) O.out = (θ^[0]) O.out := by
          rw [hstep_eq, hkm, Function.iterate_minimalPeriod, Function.iterate_zero_apply]
        have hk0 : kOf (θ i) = 0 := injOn_range_minimalPeriod θ O.out
          (Finset.mem_range.mpr (by simpa [hO_next, m] using hk_lt (θ i)))
          (Finset.mem_range.mpr (minimalPeriod_pos_perm θ O.out)) hstep0
        dsimp [s]
        simp only [hO_next, O, hk0, Finset.range_zero, Finset.prod_empty, inv_one, mul_one]
        have hprod1 := hw_orb O
        change ∏ r ∈ Finset.range m, w ((θ^[r]) O.out) = 1 at hprod1
        rw [← hkm, Finset.prod_range_succ, hk_eq i] at hprod1
        exact eq_inv_of_mul_eq_one_right hprod1
    dsimp [w] at hws
    calc t₁ i = (t₁ i * (t₂ i)⁻¹) * t₂ i := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = s i * (s (θ i))⁻¹ * t₂ i := by rw [hws]
      _ = s i * t₂ i * (s (θ i))⁻¹ := by rw [mul_assoc, mul_comm (s (θ i))⁻¹ (t₂ i), ← mul_assoc]
  · rintro ⟨s, hs⟩
    ext O
    rw [orbit_prod_eq_range_minimalPeriod θ O t₁, orbit_prod_eq_range_minimalPeriod θ O t₂]
    have hcongr : ∀ k ∈ Finset.range (Function.minimalPeriod θ O.out),
        t₁ ((θ^[k]) O.out) = t₂ ((θ^[k]) O.out) *
          (s ((θ^[k]) O.out) * (s (θ ((θ^[k]) O.out)))⁻¹) := fun k _ => by
      rw [hs, mul_comm (s _) (t₂ _), mul_assoc]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, coboundary_partial_prod,
      Function.iterate_minimalPeriod, mul_inv_cancel, mul_one]

end StockLanglands.TwistedLGroup

end
