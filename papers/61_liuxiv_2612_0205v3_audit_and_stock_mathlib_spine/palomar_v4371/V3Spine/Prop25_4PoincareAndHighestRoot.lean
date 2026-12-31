module

public import Mathlib

public section

open scoped Matrix

namespace LiuV3Spine.Prop25_4

/-- `Proposition 25.4` Step 2 (`liuxiv:2612.0205v3`, p. 522): `B_H(k) ∩ N_H^-(k) = {1}`
for upper-triangular Borel matrices and opposite strictly lower-unipotent matrices. -/
theorem borel_inter_opposite_unipotent_eq_one (R : Type) [Semiring R] (m : ℕ)
    (γ : Matrix (Fin m) (Fin m) R)
    (hB : ∀ i j : Fin m, j < i → γ i j = 0)
    (hdiag : ∀ i : Fin m, γ i i = 1)
    (hN : ∀ i j : Fin m, i < j → γ i j = 0) :
    γ = 1 := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hN i j hij, Matrix.one_apply_ne hij.ne]
  · rw [hdiag i, Matrix.one_apply_eq]
  · rw [hB i j hji, Matrix.one_apply_ne hji.ne']

/-- Primitive `M`-th root of unity in `ℂˣ` (`M ≥ 1`) has exact multiplicative order `M`. -/
theorem exists_complex_unit_of_order (M : ℕ) (hM : 0 < M) :
    ∃ ζ : ℂˣ, orderOf ζ = M := by
  let θ : ℂ := 2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)
  let ζ : ℂˣ := Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ)
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hpowM : ζ ^ M = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, ζ, Units.val_mk0,
      ← Complex.exp_natCast_mul]
    have hmul : (M : ℂ) * θ = 2 * (Real.pi : ℂ) * Complex.I := by
      dsimp [θ]; rw [mul_div_cancel₀ _ hM_ne]
    rw [hmul, Complex.exp_two_pi_mul_I]
  refine ⟨ζ, orderOf_eq_of_pow_and_pow_div_prime hpowM ?_⟩
  intro p hp hdvd hpow_div
  have hval := congrArg Units.val hpow_div
  simp only [Units.val_pow_eq_pow_val, Units.val_one, ζ, Units.val_mk0,
    ← Complex.exp_natCast_mul] at hval
  rw [Complex.exp_eq_one_iff] at hval
  rcases hval with ⟨n, hn⟩
  have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrat : ((M / p : ℕ) : ℂ) / (M : ℂ) = (n : ℂ) := by
    apply mul_right_cancel₀ hpi
    calc (((M / p : ℕ) : ℂ) / (M : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
        = ((M / p : ℕ) : ℂ) * θ := by dsimp [θ]; ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
  have hcastC : ((M / p : ℕ) : ℂ) = (n : ℂ) * (M : ℂ) := (div_eq_iff hM_ne).mp hrat
  have hcastZ : ((M / p : ℕ) : ℤ) = n * (M : ℤ) :=
    Int.cast_injective (α := ℂ) (by push_cast; exact hcastC)
  have hposZ : (0 : ℤ) < ((M / p : ℕ) : ℤ) :=
    Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hM hdvd) hp.pos)
  have hltZ : ((M / p : ℕ) : ℤ) < (M : ℤ) :=
    Nat.cast_lt.mpr (Nat.div_lt_self hM hp.one_lt)
  rcases le_or_gt n 0 with hn0 | hn1
  · have hle : n * (M : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 (Nat.cast_nonneg M)
    linarith
  · have hge : (1 : ℤ) * (M : ℤ) ≤ n * (M : ℤ) :=
      mul_le_mul_of_nonneg_right hn1 (Nat.cast_nonneg M)
    linarith

/-- Every finite field `k` admits an injective multiplicative character `μ : kˣ →* ℂˣ`. -/
theorem exists_injective_char (k : Type) [Field k] [Fintype k] :
    ∃ μ : kˣ →* ℂˣ, Function.Injective μ := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  let M : ℕ := orderOf g
  have hM : 0 < M := orderOf_pos g
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  obtain ⟨ζ, hζ⟩ := exists_complex_unit_of_order M hM
  have hζM : ζ ^ M = 1 := hζ ▸ pow_orderOf_eq_one ζ
  have hgM : g ^ M = 1 := pow_orderOf_eq_one g
  let idx : kˣ → Fin M := fun x => (finEquivZPowers hfin).symm ⟨x, hg x⟩
  have hidx_spec : ∀ x : kˣ, g ^ (idx x : ℕ) = x := fun x => by
    have h := congrArg Subtype.val ((finEquivZPowers hfin).apply_symm_apply ⟨x, hg x⟩)
    dsimp only [idx]
    rwa [finEquivZPowers_apply] at h
  have hidx_unique : ∀ (r : ℕ) (hr : r < M) (x : kˣ), g ^ r = x → (idx x : ℕ) = r := by
    intro r hr x hgr
    have hfe : finEquivZPowers hfin ⟨r, hr⟩ = ⟨x, hg x⟩ := by
      apply Subtype.ext
      rw [finEquivZPowers_apply]
      exact hgr
    dsimp [idx]
    rw [← hfe, (finEquivZPowers hfin).symm_apply_apply]
  have hpow_mod : ∀ n : ℕ, g ^ (n % M) = g ^ n ∧ ζ ^ (n % M) = ζ ^ n := fun n =>
    ⟨by conv_rhs => rw [← Nat.div_add_mod n M]; rw [pow_add, pow_mul, hgM, one_pow, one_mul],
     by conv_rhs => rw [← Nat.div_add_mod n M]; rw [pow_add, pow_mul, hζM, one_pow, one_mul]⟩
  let μ : kˣ →* ℂˣ :=
    { toFun := fun x => ζ ^ (idx x : ℕ)
      map_one' := by rw [hidx_unique 0 hM 1 (pow_zero g), pow_zero]
      map_mul' := fun x y => by
        let n := (idx x : ℕ) + (idx y : ℕ)
        have hgr : g ^ (n % M) = x * y := by
          rw [(hpow_mod n).1, pow_add, hidx_spec x, hidx_spec y]
        rw [hidx_unique (n % M) (Nat.mod_lt n hM) (x * y) hgr, (hpow_mod n).2, pow_add] }
  refine ⟨μ, fun x y hxy => ?_⟩
  dsimp [μ] at hxy
  have hidx_eq : (idx x : ℕ) = (idx y : ℕ) := by
    by_contra hne
    have hsub : ∀ {a b : ℕ}, a < b → b < M → ζ ^ a = ζ ^ b → False := by
      intro a b hab hb heq
      have hd_lt : b - a < orderOf ζ := by
        rw [hζ]; exact lt_of_le_of_lt (Nat.sub_le b a) hb
      have hpow1 : ζ ^ (b - a) = 1 := by
        apply mul_right_cancel (b := ζ ^ a)
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hab), one_mul, heq]
      exact pow_ne_one_of_lt_orderOf (by omega) hd_lt hpow1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsub hlt (idx y).isLt hxy
    · exact hsub hgt (idx x).isLt hxy.symm
  rw [← hidx_spec x, ← hidx_spec y, hidx_eq]

/-- Character orthogonality on `kˣ` (`|k| > 5`) for negative small exponents `-d` (`1 ≤ d ≤ 4`). -/
theorem char_sum_neg_small_eq_zero (k : Type) [Field k] [Fintype k] [DecidableEq k]
    (hk : 5 < Fintype.card k) (μ : kˣ →* ℂˣ) (hμ : Function.Injective μ)
    (d : ℕ) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    (∑ z : kˣ, ((μ z : ℂˣ) : ℂ) ^ (-(d : ℤ))) = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hcard : 4 < Fintype.card kˣ := by rw [Fintype.card_units]; omega
  have hord_g : orderOf g = Fintype.card kˣ :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
  have hord_μg : orderOf (μ g) = Fintype.card kˣ := by
    rw [orderOf_injective μ hμ g, hord_g]
  have hpow_ne1 : (μ g) ^ d ≠ 1 :=
    pow_ne_one_of_lt_orderOf (by omega) (by rw [hord_μg]; omega)
  have hc_ne1 : ((μ g : ℂˣ) : ℂ) ^ (-(d : ℤ)) ≠ 1 := by
    intro heq
    apply hpow_ne1
    ext
    have hinv : (((μ g : ℂˣ) : ℂ) ^ d)⁻¹ = 1 := by
      simpa [zpow_neg, zpow_natCast] using heq
    simpa using inv_eq_one.mp hinv
  let S : ℂ := ∑ z : kˣ, ((μ z : ℂˣ) : ℂ) ^ (-(d : ℤ))
  have hshift : (((μ g : ℂˣ) : ℂ) ^ (-(d : ℤ))) * S = S := by
    dsimp [S]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun z => ?_
    change (((μ g : ℂˣ) : ℂ) ^ (-(d : ℤ))) * (((μ z : ℂˣ) : ℂ) ^ (-(d : ℤ))) =
      (((μ (g * z) : ℂˣ) : ℂ) ^ (-(d : ℤ)))
    rw [map_mul, Units.val_mul, mul_zpow]
  have hzero : ((((μ g : ℂˣ) : ℂ) ^ (-(d : ℤ))) - 1) * S = 0 := by
    rw [sub_mul, hshift, one_mul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc_ne1)

theorem prop25_4_p1_poincare_and_highest_root_fourier_proof :
    (∀ (R : Type) [Semiring R] (m : ℕ) (γ : Matrix (Fin m) (Fin m) R),
      (∀ i j : Fin m, j < i → γ i j = 0) →
      (∀ i : Fin m, γ i i = 1) →
      (∀ i j : Fin m, i < j → γ i j = 0) →
      γ = 1) ∧
    (∀ (k : Type) [Field k] [Fintype k] [DecidableEq k], 5 < Fintype.card k →
      (∃ μ : kˣ →* ℂˣ, Function.Injective μ) ∧
      ∀ (μ : kˣ →* ℂˣ), Function.Injective μ →
        (∑ z : kˣ, ((μ z : ℂˣ) : ℂ) ^ (-2 : ℤ)) = 0 ∧
        ∀ (W : Type) [Fintype W] [DecidableEq W] (w_neg w_pos : W)
          (pairing : W → ℤ) (L_frob1 : W → ℂ),
          w_neg ≠ w_pos →
          pairing w_neg = -2 →
          pairing w_pos = 2 →
          (∀ w : W, w ≠ w_neg → w ≠ w_pos →
            pairing w = -1 ∨ pairing w = 0 ∨ pairing w = 1) →
          (∑ z : kˣ, ((μ z : ℂˣ) : ℂ) ^ (-2 : ℤ) *
              (∑ w : W, L_frob1 w * ((μ z : ℂˣ) : ℂ) ^ (-pairing w))) =
            ((Fintype.card k - 1 : ℕ) : ℂ) * L_frob1 w_neg ∧
          (L_frob1 w_neg ≠ 0 →
            ¬ ∃ c : ℂ, ∀ z : kˣ,
              (∑ w : W, L_frob1 w * ((μ z : ℂˣ) : ℂ) ^ (-pairing w)) = c)) ∧
    (∀ (μ : (ZMod 5)ˣ →* ℂˣ) (z : (ZMod 5)ˣ),
      ((μ z : ℂˣ) : ℂ) ^ (-2 : ℤ) * ((μ z : ℂˣ) : ℂ) ^ (-(2 : ℤ)) = 1) ∧
    (∀ (ℓ : ℕ), Nat.Prime ℓ → (1 : ℚ) / ((ℓ : ℚ) - 1) ≤ 1 ∧ (1 : ℚ) < 2) := by
  refine ⟨borel_inter_opposite_unipotent_eq_one, ?_, ?_, ?_⟩
  · intro k _ _ _ hk
    refine ⟨exists_injective_char k, fun μ hμ => ?_⟩
    have hsum_m2 : (∑ z : kˣ, ((μ z : ℂˣ) : ℂ) ^ (-2 : ℤ)) = 0 :=
      char_sum_neg_small_eq_zero k hk μ hμ 2 (by decide) (by decide)
    refine ⟨hsum_m2, ?_⟩
    intro W _ _ w_neg w_pos pairing L_frob1 _hne hneg hpos hother
    have hmain : (∑ z : kˣ, ((μ z : ℂˣ) : ℂ) ^ (-2 : ℤ) *
          (∑ w : W, L_frob1 w * ((μ z : ℂˣ) : ℂ) ^ (-pairing w))) =
        ((Fintype.card k - 1 : ℕ) : ℂ) * L_frob1 w_neg := by
      calc (∑ z : kˣ, ((μ z : ℂˣ) : ℂ) ^ (-2 : ℤ) *
              (∑ w : W, L_frob1 w * ((μ z : ℂˣ) : ℂ) ^ (-pairing w)))
          = ∑ w : W, L_frob1 w *
              (∑ z : kˣ, ((μ z : ℂˣ) : ℂ) ^ ((-2 : ℤ) + (-pairing w))) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [zpow_add₀ (Units.ne_zero (μ z))]
              ring
        _ = L_frob1 w_neg * (∑ _z : kˣ, (1 : ℂ)) := by
              rw [Finset.sum_eq_single w_neg]
              · simp [hneg]
              · intro w _ hwn
                suffices hzs : (∑ z : kˣ, ((μ z : ℂˣ) : ℂ) ^ ((-2 : ℤ) + (-pairing w))) = 0 by
                  rw [hzs, mul_zero]
                by_cases hwp : w = w_pos
                · subst hwp; rw [hpos]
                  simpa using char_sum_neg_small_eq_zero k hk μ hμ 4 (by decide) (by decide)
                · rcases hother w hwn hwp with hm1 | h0 | hp1
                  · rw [hm1]; simpa using char_sum_neg_small_eq_zero k hk μ hμ 1 (by decide) (by decide)
                  · rw [h0]; simpa using char_sum_neg_small_eq_zero k hk μ hμ 2 (by decide) (by decide)
                  · rw [hp1]; simpa using char_sum_neg_small_eq_zero k hk μ hμ 3 (by decide) (by decide)
              · intro habs; exact absurd (Finset.mem_univ w_neg) habs
        _ = ((Fintype.card k - 1 : ℕ) : ℂ) * L_frob1 w_neg := by
              simp [Fintype.card_units, mul_comm]
    refine ⟨hmain, fun hL_ne ⟨c, hc⟩ => ?_⟩
    have hzero_lhs : (∑ z : kˣ, ((μ z : ℂˣ) : ℂ) ^ (-2 : ℤ) *
        (∑ w : W, L_frob1 w * ((μ z : ℂˣ) : ℂ) ^ (-pairing w))) = 0 := by
      simp_rw [hc, ← Finset.sum_mul, hsum_m2, zero_mul]
    rw [hmain] at hzero_lhs
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hL_ne hzero_lhs
  · intro μ z
    have hcard5 : Fintype.card (ZMod 5)ˣ = 4 := by decide
    have hz4 : z ^ 4 = 1 := by rw [← hcard5]; exact pow_card_eq_one
    have hμ4 : ((μ z : ℂˣ) : ℂ) ^ (4 : ℕ) = 1 := by
      have hu := congrArg (fun u : ℂˣ => (u : ℂ)) (by rw [← map_pow, hz4, map_one] : (μ z) ^ 4 = 1)
      simpa using hu
    rw [← zpow_add₀ (Units.ne_zero (μ z))]
    change ((μ z : ℂˣ) : ℂ) ^ (-((4 : ℕ) : ℤ)) = 1
    rw [zpow_neg, zpow_natCast, hμ4, inv_one]
  · intro ℓ hℓ
    have h2 : (2 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ.two_le
    exact ⟨(div_le_iff₀ (by linarith)).mpr (by linarith), by norm_num⟩

end LiuV3Spine.Prop25_4

end
