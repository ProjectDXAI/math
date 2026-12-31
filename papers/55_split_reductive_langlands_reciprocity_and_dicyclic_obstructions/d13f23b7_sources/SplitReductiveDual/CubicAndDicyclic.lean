import Mathlib

/-!
# Cubic `X^3 - 4 X + 1` Irreducibility and `Dic₃` Local-Global Proofs

Helper lemmas proving:
  1. Absence of rational roots and `ℚ[X]`-irreducibility of `X^3 - 4 X + 1`, with prime
     discriminant `229`.
  2. Nonnegative character-multiplicity transfer for `Dic₃` and the global centralizer-ideal
     conjugacy obstruction across arbitrary local `GL(V)` frames.
-/

namespace SplitReductiveDual

open scoped BigOperators Matrix Polynomial

/-- No integer satisfies `n^3 - 4 n + 1 = 0`. -/
lemma cubic229_int_ne_zero (n : ℤ) : n ^ 3 - 4 * n + 1 ≠ 0 := by
  intro h
  by_cases h1 : 2 ≤ n
  · have hpos : 0 < (n - 2) * (n ^ 2 + 2 * n) + 1 := by nlinarith
    linarith
  · by_cases h2 : n ≤ -3
    · have hsq : 0 < 4 * (n ^ 2 - 3 * n + 5) := by
        have : 0 ≤ (2 * n - 3) ^ 2 := sq_nonneg (2 * n - 3)
        linarith
      have hneg : (n + 3) * (n ^ 2 - 3 * n + 5) - 14 < 0 := by nlinarith
      linarith
    · have h3 : -2 ≤ n := by omega
      have h4 : n ≤ 1 := by omega
      interval_cases n <;> omega

/-- The polynomial `X^3 - 4 X + 1 ∈ ℚ[X]` has no rational root. -/
lemma cubic229_eval_ne_zero (r : ℚ) :
    (Polynomial.X ^ 3 - 4 * Polynomial.X + 1 : ℚ[X]).eval r ≠ 0 := by
  intro hr
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at hr
  set n : ℤ := r.num
  set d : ℕ := r.den
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hrd : r = (n : ℚ) / (d : ℚ) := (Rat.num_div_den r).symm
  have hclear : (n : ℚ) ^ 3 - 4 * (n : ℚ) * (d : ℚ) ^ 2 + (d : ℚ) ^ 3 = 0 := by
    have hmul : (r ^ 3 - 4 * r + 1) * (d : ℚ) ^ 3 = 0 := by rw [hr, zero_mul]
    rw [hrd] at hmul
    field_simp at hmul
    linarith
  have hint : n ^ 3 - 4 * n * (d : ℤ) ^ 2 + (d : ℤ) ^ 3 = 0 := by exact_mod_cast hclear
  have hdvd_int : (d : ℤ) ∣ n ^ 3 := ⟨4 * n * (d : ℤ) - (d : ℤ) ^ 2, by linarith⟩
  have hdvd_nat : d ∣ n.natAbs ^ 3 := by
    rw [← Int.natAbs_pow]
    exact Int.ofNat_dvd_left.mp hdvd_int
  have hcop : d.Coprime (n.natAbs ^ 3) := (r.reduced.pow_left 3).symm
  have hd1 : d = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  rw [hd1] at hint
  norm_num at hint
  exact cubic229_int_ne_zero n hint

/-- Any degree-1 polynomial in `ℚ[X]` admits a rational root. -/
lemma exists_root_of_natDegree_eq_one {q : ℚ[X]} (hq : q.natDegree = 1) :
    ∃ r : ℚ, q.eval r = 0 := by
  set a : ℚ := q.coeff 1
  set b : ℚ := q.coeff 0
  have hq_eq : q = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    ext k
    rcases k with _ | _ | k
    · simp [b]
    · simp [a]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k + 2)]
  have ha : a ≠ 0 := by
    intro h0
    rw [hq_eq, h0, map_zero, zero_mul, zero_add, Polynomial.natDegree_C] at hq
    omega
  refine ⟨-b / a, ?_⟩
  rw [hq_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  field_simp [ha]
  ring

/-- `X^3 - 4 X + 1` has `natDegree = 3` over `ℚ`. -/
lemma cubic229_natDegree :
    (Polynomial.X ^ 3 - 4 * Polynomial.X + 1 : ℚ[X]).natDegree = 3 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro k hk
    have hk1 : 1 ≠ k := by omega
    have hk0 : k ≠ 0 := by omega
    have hk3 : k ≠ 3 := by omega
    simp [Polynomial.coeff_one, Polynomial.coeff_X, hk0, hk1, hk3]
  · norm_num [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Irreducibility of `X^3 - 4 X + 1` in `ℚ[X]`. -/
lemma cubic229_irreducible_aux :
    Irreducible (Polynomial.X ^ 3 - 4 * Polynomial.X + 1 : ℚ[X]) := by
  set p : ℚ[X] := Polynomial.X ^ 3 - 4 * Polynomial.X + 1
  have hdeg : p.natDegree = 3 := cubic229_natDegree
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hp0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hp0 (by rw [hab, h, mul_zero])
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha_deg : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg] at ha0 ⊢
      have hca : a.coeff 0 ≠ 0 := fun h => ha0 (by simp [h])
      exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hca)
    · by_cases hb_deg : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg] at hb0 ⊢
        have hcb : b.coeff 0 ≠ 0 := fun h => hb0 (by simp [h])
        exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hcb)
      · exfalso
        have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases h1 with ha1 | hb1
        · obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one ha1
          apply cubic229_eval_ne_zero r
          change p.eval r = 0
          rw [hab, Polynomial.eval_mul, hr, zero_mul]
        · obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one hb1
          apply cubic229_eval_ne_zero r
          change p.eval r = 0
          rw [hab, Polynomial.eval_mul, hr, mul_zero]

/-- Part (1) of `dicyclic12_local_gl_transfer_and_global_obstruction`. -/
lemma dicyclic12_char_positivity_aux
    (m₀ m₁ m₂ k₃ : ℕ) (t : ℤ)
    (hpar : ((m₀ : ℤ) - t) % 2 = 0) (hbnd : |t| ≤ (m₀ : ℤ)) :
    ∃ (c₀ c₁ c₂ c₃ w₁ w₂ : ℕ),
      c₀ + c₁ + c₂ + c₃ + 2 * w₁ + 2 * w₂ = m₀ + 2 * m₁ + 2 * m₂ + 2 * k₃ ∧
      (c₀ : ℤ) - c₁ = t ∧
      (c₀ : ℤ) + c₁ - c₂ - c₃ + 2 * w₂ - 2 * w₁ = (m₀ : ℤ) - 2 * m₁ + 2 * m₂ - 2 * k₃ := by
  have habs := abs_le.mp hbnd
  refine ⟨((m₀ : ℤ) + t).toNat / 2, ((m₀ : ℤ) - t).toNat / 2, k₃, k₃, m₁, m₂, ?_, ?_, ?_⟩ <;>
    omega

/-- Part (2) of `dicyclic12_local_gl_transfer_and_global_obstruction`. -/
lemma dicyclic12_centralizer_obstruction_aux
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (J : Module.End ℂ V → Submodule ℂ V)
    (hJ : ∀ (g : V ≃ₗ[ℂ] V) (u : Module.End ℂ V),
      J (g.toLinearMap ∘ₗ u ∘ₗ g.symm.toLinearMap) = (J u).map g.toLinearMap)
    (A B : V ≃ₗ[ℂ] V)
    (hA_inv : ∀ v ∈ J (A.toLinearMap ^ 3), A v ∈ J (A.toLinearMap ^ 3))
    (hA_nontriv : ∃ v ∈ J (A.toLinearMap ^ 3), (A * A) v ≠ v)
    (hB_idle : ∀ v ∈ J (B.toLinearMap ^ 2), B v = v) :
    ¬ ∃ (p q gA gB : V ≃ₗ[ℂ] V),
        p ^ 3 = q ^ 2 ∧
        q * p * q⁻¹ = p⁻¹ ∧
        p = gA * A * gA⁻¹ ∧
        q = gB * B * gB⁻¹ := by
  rintro ⟨p, q, gA, gB, hpq, hrel, hp, hq⟩
  have hp3 : p.toLinearMap ^ 3 = gA.toLinearMap ∘ₗ (A.toLinearMap ^ 3) ∘ₗ gA.symm.toLinearMap := by
    ext x
    simp [hp, pow_succ, pow_zero, Module.End.mul_apply]
  have hq2 : q.toLinearMap ^ 2 = gB.toLinearMap ∘ₗ (B.toLinearMap ^ 2) ∘ₗ gB.symm.toLinearMap := by
    ext x
    simp [hq, pow_succ, pow_zero, Module.End.mul_apply]
  have hpq_end : p.toLinearMap ^ 3 = q.toLinearMap ^ 2 := by
    ext x
    have hx := congrArg (fun e : V ≃ₗ[ℂ] V => e x) hpq
    simpa [pow_succ, pow_zero, LinearEquiv.mul_apply, Module.End.mul_apply] using hx
  have hJA : J (p.toLinearMap ^ 3) = (J (A.toLinearMap ^ 3)).map gA.toLinearMap := by
    rw [hp3, hJ]
  have hJB : J (p.toLinearMap ^ 3) = (J (B.toLinearMap ^ 2)).map gB.toLinearMap := by
    rw [hpq_end, hq2, hJ]
  have hq_idle : ∀ w ∈ J (p.toLinearMap ^ 3), q w = w := by
    intro w hw
    rw [hJB] at hw
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    simp [hq, LinearEquiv.mul_apply, hB_idle u hu]
  obtain ⟨v, hv, hne⟩ := hA_nontriv
  have hx_mem : gA v ∈ J (p.toLinearMap ^ 3) := by
    rw [hJA]
    exact Submodule.mem_map_of_mem hv
  have hpx_eq : p (gA v) = gA (A v) := by
    simp [hp, LinearEquiv.mul_apply]
  have hpx_mem : p (gA v) ∈ J (p.toLinearMap ^ 3) := by
    rw [hpx_eq, hJA]
    exact Submodule.mem_map_of_mem (hA_inv v hv)
  have hrel_eval : p (q (p (gA v))) = q (gA v) := by
    have hgrp : p * q * p = q := by
      calc p * q * p = p * (q * p * q⁻¹) * q := by group
        _ = p * p⁻¹ * q := by rw [hrel]
        _ = q := by group
    simpa [LinearEquiv.mul_apply] using congrArg (fun e : V ≃ₗ[ℂ] V => e (gA v)) hgrp
  rw [hq_idle _ hpx_mem, hq_idle _ hx_mem] at hrel_eval
  have hp2x : p (p (gA v)) = gA ((A * A) v) := by
    simp [hp, LinearEquiv.mul_apply]
  rw [hp2x] at hrel_eval
  exact hne (gA.injective hrel_eval)

end SplitReductiveDual
