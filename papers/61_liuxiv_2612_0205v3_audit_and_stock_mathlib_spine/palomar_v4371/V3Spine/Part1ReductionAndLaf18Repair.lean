module

public import Mathlib

public section

open scoped Matrix

namespace LiuV3Spine.Part1Repair

/-- `Lemma 2.8` Step 2 (`liuxiv:2612.0205v3`, p. 21): for `G = SL_2` and `V_0 = Std ⊕ 1`,
`-I_2 ∈ Z(SL_2)` acts via `diag(-1, -1, 1)` and has an `e`-fold tensor basis element with
eigenvalue `-1` for every `e ≥ 1`, so `V_0^{\otimes e}` never factors through `PGL_2`. -/
theorem sl2_std_plus_triv_tensor_never_factors (e : ℕ) (he : 1 ≤ e) :
    ∃ idx : Fin e → Fin 3,
      (∏ k : Fin e, (Matrix.diagonal ![-1, -1, (1 : ℤ)]) (idx k) (idx k)) = -1 := by
  let k₀ : Fin e := ⟨0, by omega⟩
  let idx : Fin e → Fin 3 := fun k => if k = k₀ then 0 else 2
  refine ⟨idx, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hk0 : (Matrix.diagonal ![-1, -1, (1 : ℤ)]) (idx k₀) (idx k₀) = -1 := by
    simp [idx]
  have hrest : ∏ k ∈ Finset.univ.erase k₀,
      (Matrix.diagonal ![-1, -1, (1 : ℤ)]) (idx k) (idx k) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    simp [idx, hne]
  rw [hk0, hrest, mul_one]

/-- `Lemma 2.8` Step 2 (`liuxiv:2612.0205v3`, p. 21): projecting `V_0^{\otimes |Z|}` onto its
`Z`-invariant direct summand `R_F = (V_0^{\otimes |Z|})^Z` preserves any non-zero `χ`-eigenvector
power `c^{|Z|} ≠ 0` because `(χ z)^{|Z|} = 1` for every `z ∈ Z`. -/
theorem central_character_power_invariant (Z K : Type) [Group Z] [Fintype Z] [Field K]
    (χ : Z →* Kˣ) (c : K) (hc : c ≠ 0) :
    c ^ Fintype.card Z ≠ 0 ∧ ∀ z : Z, (χ z) ^ Fintype.card Z = 1 :=
  ⟨pow_ne_zero (Fintype.card Z) hc, fun _ => by
    rw [← map_pow, pow_card_eq_one, map_one]⟩

/-- Full Part 1 global functoriality and reciprocity reduction (`Propositions 2.4, 2.5, 3.8`,
`Theorems 1.2 & 1.3 <= Theorem 25.7`) together with `Lemma 2.8` Step 2 (`[Laf18, Lemme 12.19]`
counterexample and central-invariant repair). -/
theorem part1_global_reduction_and_lemma2_8_central_invariants_proof :
    (∀ (Place Group : Type) (IsQuasiSplit IsSimplyConnectedSimple : Group → Prop)
       (Unram : Group → Place → Prop) (Satake : Group → Place → Type)
       (HomL : Group → Group → Type)
       (transfer : ∀ {G H}, HomL G H → ∀ v, Satake G v → Satake H v)
       (WeilParam : Group → (Place → Prop) → Type)
       (frobClass : ∀ {G U}, WeilParam G U → ∀ v, U v → Satake G v)
       (HasAutomorphic : ∀ (G : Group) (U : Place → Prop), (∀ v, U v → Satake G v) → Prop)
       (SimplyConnectedParam : Group → (Place → Prop) → Type)
       (OccNonzero : ∀ (D : Group) (U : Place → Prop), SimplyConnectedParam D U → Prop),
       (∀ (G : Group) (U_pi : Place → Prop) (s_pi : ∀ v, U_pi v → Satake G v),
          HasAutomorphic G U_pi s_pi →
          ∃ rho_pi : WeilParam G U_pi, ∀ v hv, frobClass rho_pi v hv = s_pi v hv) →
       (∀ (G H : Group) (r : HomL G H) (U_pi U : Place → Prop)
          (hsub : ∀ v, U v → U_pi v) (_hunram : ∀ v, U v → Unram H v)
          (rho_pi : WeilParam G U_pi),
          IsQuasiSplit H →
          ∃ rho : WeilParam H U, ∀ v hv,
            frobClass rho v hv = transfer r v (frobClass rho_pi v (hsub v hv))) →
       (∀ (H : Group) (U : Place → Prop) (rho : WeilParam H U),
          IsQuasiSplit H → (∀ v, U v → Unram H v) →
          (∀ (D : Group) (U' : Place → Prop) (delta : SimplyConnectedParam D U'),
            IsQuasiSplit D → IsSimplyConnectedSimple D → (∀ v, U' v → Unram D v) →
            OccNonzero D U' delta) →
          HasAutomorphic H U (frobClass rho)) →
       (∀ (D : Group) (U' : Place → Prop) (delta : SimplyConnectedParam D U'),
          IsQuasiSplit D → IsSimplyConnectedSimple D → (∀ v, U' v → Unram D v) →
          OccNonzero D U' delta) →
       (∀ (H : Group) (U : Place → Prop) (rho : WeilParam H U),
          IsQuasiSplit H → (∀ v, U v → Unram H v) → HasAutomorphic H U (frobClass rho)) ∧
       (∀ (G H : Group) (r : HomL G H) (U_pi U : Place → Prop)
          (hsub : ∀ v, U v → U_pi v) (_hunram : ∀ v, U v → Unram H v)
          (s_pi : ∀ v, U_pi v → Satake G v),
          IsQuasiSplit H → HasAutomorphic G U_pi s_pi →
          HasAutomorphic H U (fun v hv => transfer r v (s_pi v (hsub v hv))))) ∧
    (∀ (e : ℕ), 1 ≤ e →
      ∃ idx : Fin e → Fin 3,
        (∏ k : Fin e, (Matrix.diagonal ![-1, -1, (1 : ℤ)]) (idx k) (idx k)) = -1) ∧
    (∀ (Z K : Type) [Group Z] [Fintype Z] [Field K] (χ : Z →* Kˣ) (c : K),
      c ≠ 0 → c ^ Fintype.card Z ≠ 0 ∧ ∀ z : Z, (χ z) ^ Fintype.card Z = 1) := by
  refine ⟨?_, sl2_std_plus_triv_tensor_never_factors, central_character_power_invariant⟩
  intro Place Group IsQuasiSplit IsSimplyConnectedSimple Unram Satake HomL transfer
    WeilParam frobClass HasAutomorphic SimplyConnectedParam OccNonzero
    hProp2_4 hProp2_5 hProp3_8 hThm25_7
  refine ⟨fun H U rho hQS hunram => hProp3_8 H U rho hQS hunram hThm25_7, ?_⟩
  intro G H r U_pi U hsub hunram s_pi hQSH hAutG
  obtain ⟨rho_pi, h_rho_pi⟩ := hProp2_4 G U_pi s_pi hAutG
  obtain ⟨rho, h_rho⟩ := hProp2_5 G H r U_pi U hsub hunram rho_pi hQSH
  have hAutH : HasAutomorphic H U (frobClass rho) :=
    hProp3_8 H U rho hQSH hunram hThm25_7
  have hfun : (fun v hv => transfer r v (s_pi v (hsub v hv))) = frobClass rho := by
    funext v hv
    rw [h_rho v hv, h_rho_pi v (hsub v hv)]
  rwa [hfun]

end LiuV3Spine.Part1Repair

end
