module

public import Mathlib

public section

namespace LiuV3Spine.Prop9_8

/-- `Proposition 9.8` Step 4 (`liuxiv:2612.0205v3`, p. 122): in characteristic 2,
`x_u = 1 + ϖ_u^r` (`r ≥ 1`) satisfies `x_u^2 = 1 + ϖ_u^{2r} ≠ 1` in `R⟦X⟧`. -/
theorem char2_wild_inertia_square_ne_one (R : Type) [CommRing R] [CharP R 2] [Nontrivial R]
    (r : ℕ) (hr : 1 ≤ r) :
    ((1 + PowerSeries.X ^ r : PowerSeries R) ^ 2) = 1 + PowerSeries.X ^ (2 * r) ∧
    ((1 + PowerSeries.X ^ r : PowerSeries R) ^ 2) ≠ 1 := by
  have htwo_R : (2 : R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
  have htwo_PS : (2 : PowerSeries R) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := R)) 2, htwo_R, map_zero]
  have hsq : ((1 + PowerSeries.X ^ r : PowerSeries R) ^ 2) = 1 + PowerSeries.X ^ (2 * r) := by
    calc ((1 + PowerSeries.X ^ r : PowerSeries R) ^ 2)
        = 1 + 2 * PowerSeries.X ^ r + (PowerSeries.X ^ r) ^ 2 := by ring
      _ = 1 + PowerSeries.X ^ (2 * r) := by
          rw [htwo_PS, zero_mul, add_zero, ← pow_mul, mul_comm]
  refine ⟨hsq, ?_⟩
  rw [hsq]
  intro heq
  have hcoeff := congrArg (PowerSeries.coeff (R := R) (2 * r)) heq
  have h2r : 2 * r ≠ 0 := by omega
  simp [PowerSeries.coeff_one, h2r] at hcoeff

/-- `Proposition 9.8` Step 6 (`liuxiv:2612.0205v3`, p. 123): the `S^1` intertwining-operator
pole-counting inequality `n + 1 ≤ 2g + 2` for `n = 2(d_1 + ... + d_k) + m` holds if and only if
`k = g`, every `d_i = 1`, and `m ≤ 1`. -/
theorem inert_pole_inequality_iff (n k m g : ℕ) (d : Fin k → ℕ)
    (hd : ∀ i, 1 ≤ d i)
    (hn : n = 2 * (∑ i, d i) + m)
    (hg : g ≤ (Finset.univ.filter (fun i : Fin k => d i = 1)).card) :
    n + 1 ≤ 2 * g + 2 ↔ (k = g ∧ (∀ i, d i = 1) ∧ m ≤ 1) := by
  classical
  let S1 := Finset.univ.filter (fun i : Fin k => d i = 1)
  let S2 := Finset.univ.filter (fun i : Fin k => ¬(d i = 1))
  have hcard_split : S1.card + S2.card = k := by
    have h := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun i : Fin k => d i = 1)
      (f := fun _ => (1 : ℕ))
    simpa [S1, S2] using h
  have hsum_split : (∑ i : Fin k, d i) = (∑ i ∈ S1, d i) + (∑ i ∈ S2, d i) := by
    simpa [S1, S2] using (Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun i : Fin k => d i = 1) (f := d)).symm
  have hsum1 : (∑ i ∈ S1, d i) = S1.card := by
    calc (∑ i ∈ S1, d i) = ∑ _i ∈ S1, 1 := by
          refine Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      _ = S1.card := by simp
  have hsum2 : 2 * S2.card ≤ ∑ i ∈ S2, d i := by
    calc 2 * S2.card = ∑ _i ∈ S2, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ S2, d i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hne : d i ≠ 1 := (Finset.mem_filter.mp hi).2
          have hge1 : 1 ≤ d i := hd i
          omega
  constructor
  · intro hineq
    have hgS1 : g ≤ S1.card := hg
    have htot : S1.card + 2 * S2.card ≤ ∑ i : Fin k, d i := by omega
    have hS2_zero : S2.card = 0 := by omega
    have hg_eq : S1.card = g := by omega
    have hm_le : m ≤ 1 := by omega
    have hk_eq : k = g := by omega
    have hall1 : ∀ i : Fin k, d i = 1 := by
      intro i
      by_contra hne
      have hiS2 : i ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      have hpos : 0 < S2.card := Finset.card_pos.mpr ⟨i, hiS2⟩
      omega
    exact ⟨hk_eq, hall1, hm_le⟩
  · rintro ⟨rfl, hall1, hm_le⟩
    have hsum_eq : (∑ i : Fin k, d i) = k := by
      calc (∑ i : Fin k, d i) = ∑ _i : Fin k, 1 := Finset.sum_congr rfl fun i _ => hall1 i
        _ = k := by simp
    omega

/-- `Proposition 9.8` Step 6 (`liuxiv:2612.0205v3`, p. 123): finite-field Hilbert Theorem 90
`u^{q+1} = 1 ↔ ∃ a ∈ Eˣ, u = a * (a^q)⁻¹` for `|E| = q^2`, forcing `ζ₀(u) = 1` whenever
`Ω(a) = ζ₀(a / a^q) = 1`. -/
theorem finite_field_hilbert90_and_central_triviality (E : Type) [Field E] [Fintype E] (q : ℕ)
    (hq1 : 1 ≤ q) (hcardE : Fintype.card E = q ^ 2) :
    (∀ u : Eˣ, u ^ (q + 1) = 1 ↔ ∃ a : Eˣ, u = a * (a ^ q)⁻¹) ∧
    ∀ (ζ₀ Ω : Eˣ →* ℂˣ),
      (∀ a : Eˣ, Ω a = ζ₀ (a * (a ^ q)⁻¹)) →
      (∀ a : Eˣ, Ω a = 1) →
      ∀ u : Eˣ, u ^ (q + 1) = 1 → ζ₀ u = 1 := by
  classical
  have hcard_gt1 : 1 < Fintype.card E := Fintype.one_lt_card
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq_eq1 : q = 1 := by omega
    rw [hq_eq1] at hcardE
    omega
  have hcardU : Fintype.card Eˣ = (q - 1) * (q + 1) := by
    have hqsq : 1 ≤ q ^ 2 := by nlinarith
    rw [Fintype.card_units, hcardE]
    zify [hq1, hqsq]
    ring
  have hhilb : ∀ u : Eˣ, u ^ (q + 1) = 1 ↔ ∃ a : Eˣ, u = a * (a ^ q)⁻¹ := by
    intro u
    constructor
    · intro hu
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
      have hord : orderOf g = (q - 1) * (q + 1) := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
      have hu_mem : u ∈ Subgroup.zpowers g := hg u
      have hu_nat : ∃ m : ℕ, g ^ m = u := by
        let a := (finEquivZPowers (isOfFinOrder_of_finite g)).symm ⟨u, hu_mem⟩
        refine ⟨a.val, ?_⟩
        have h := congrArg Subtype.val ((finEquivZPowers (isOfFinOrder_of_finite g)).apply_symm_apply ⟨u, hu_mem⟩)
        rwa [finEquivZPowers_apply] at h
      rcases hu_nat with ⟨m, rfl⟩
      have hdvd_prod : (q - 1) * (q + 1) ∣ m * (q + 1) := by
        rw [← hord]
        exact orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul]; exact hu)
      have hdvd_m : (q - 1) ∣ m := (Nat.mul_dvd_mul_iff_right (by omega : 0 < q + 1)).mp hdvd_prod
      rcases hdvd_m with ⟨t, rfl⟩
      let b : Eˣ := g ^ t
      refine ⟨b⁻¹, ?_⟩
      have hmt : (q - 1) * t + t = q * t := by
        calc (q - 1) * t + t = ((q - 1) + 1) * t := by ring
          _ = q * t := by rw [Nat.sub_add_cancel hq1]
      apply mul_left_cancel (a := b)
      calc b * g ^ ((q - 1) * t)
          = g ^ ((q - 1) * t) * g ^ t := by simp [b, mul_comm]
        _ = g ^ ((q - 1) * t + t) := (pow_add g _ _).symm
        _ = g ^ (q * t) := by rw [hmt]
        _ = b ^ q := by simp [b, ← pow_mul, mul_comm]
        _ = b * (b⁻¹ * ((b⁻¹) ^ q)⁻¹) := by
            rw [inv_pow, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    · rintro ⟨a, rfl⟩
      have ha_card : a ^ ((q - 1) * (q + 1)) = 1 := by
        rw [← hcardU]; exact pow_card_eq_one
      have ha_q : (a ^ q) ^ (q + 1) = a ^ (q + 1) := by
        calc (a ^ q) ^ (q + 1)
            = a ^ (q * (q + 1)) := (pow_mul a q (q + 1)).symm
          _ = a ^ ((q - 1) * (q + 1) + (q + 1)) := by
              congr 1
              calc q * (q + 1) = ((q - 1) + 1) * (q + 1) := by rw [Nat.sub_add_cancel hq1]
                _ = (q - 1) * (q + 1) + (q + 1) := by ring
          _ = a ^ ((q - 1) * (q + 1)) * a ^ (q + 1) := pow_add a _ _
          _ = a ^ (q + 1) := by rw [ha_card, one_mul]
      rw [mul_pow, inv_pow, ha_q, mul_inv_cancel]
  refine ⟨hhilb, fun ζ₀ Ω hcompat htriv u hu => ?_⟩
  rcases (hhilb u).mp hu with ⟨a, rfl⟩
  rw [← hcompat a, htriv a]

theorem prop9_8_lomeli_free_unitary_and_hilbert90_proof :
    (∀ (R : Type) [CommRing R] [CharP R 2] [Nontrivial R] (r : ℕ), 1 ≤ r →
      ((1 + PowerSeries.X ^ r : PowerSeries R) ^ 2) = 1 + PowerSeries.X ^ (2 * r) ∧
      ((1 + PowerSeries.X ^ r : PowerSeries R) ^ 2) ≠ 1) ∧
    (∀ (n k m g : ℕ) (d : Fin k → ℕ),
      (∀ i, 1 ≤ d i) →
      n = 2 * (∑ i, d i) + m →
      g ≤ (Finset.univ.filter (fun i : Fin k => d i = 1)).card →
      (n + 1 ≤ 2 * g + 2 ↔ (k = g ∧ (∀ i, d i = 1) ∧ m ≤ 1))) ∧
    (∀ (E : Type) [Field E] [Fintype E] (q : ℕ),
      1 ≤ q → Fintype.card E = q ^ 2 →
      (∀ u : Eˣ, u ^ (q + 1) = 1 ↔ ∃ a : Eˣ, u = a * (a ^ q)⁻¹) ∧
      ∀ (ζ₀ Ω : Eˣ →* ℂˣ),
        (∀ a : Eˣ, Ω a = ζ₀ (a * (a ^ q)⁻¹)) →
        (∀ a : Eˣ, Ω a = 1) →
        ∀ u : Eˣ, u ^ (q + 1) = 1 → ζ₀ u = 1) :=
  ⟨char2_wild_inertia_square_ne_one, inert_pole_inequality_iff,
    finite_field_hilbert90_and_central_triviality⟩

end LiuV3Spine.Prop9_8

end
