module

public import Mathlib

public section

namespace LiuV3Spine.Sec15AndProp25_2

/-- `Proposition 14.14` Step 5 (`liuxiv:2612.0205v3`, p. 234): if a `Q`-module `M` over a
finite-dimensional `K`-algebra `Q` satisfies `finrank K M = finrank K Q` and is generated over `Q`
by a single element `w₀` (from Nakayama's lemma when `dim M/mM = 1`), then `q ↦ q • w₀` is a
`Q`-linear bijection `Q →ₗ[Q] M`. -/
theorem artinian_nakayama_rank1_bijective
    (K Q M : Type) [Field K] [CommRing Q] [Algebra K Q] [FiniteDimensional K Q]
    [AddCommGroup M] [Module K M] [Module Q M] [IsScalarTower K Q M]
    (w₀ : M)
    (hrank : Module.finrank K M = Module.finrank K Q)
    (hspan : Submodule.span Q ({w₀} : Set M) = ⊤) :
    Function.Bijective (LinearMap.toSpanSingleton Q M w₀) := by
  let φQ : Q →ₗ[Q] M := LinearMap.toSpanSingleton Q M w₀
  have hsurj : Function.Surjective φQ := by
    intro m
    have hm : m ∈ Submodule.span Q ({w₀} : Set M) := by rw [hspan]; trivial
    rcases Submodule.mem_span_singleton.mp hm with ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  let φK : Q →ₗ[K] M := φQ.restrictScalars K
  have hsurjK : Function.Surjective φK := hsurj
  have : FiniteDimensional K M :=
    Module.Finite.of_surjective φK hsurjK
  have hinj : Function.Injective φK :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank.symm).mpr hsurjK
  exact ⟨hinj, hsurj⟩

/-- `Proposition 25.2` Step 7 (`liuxiv:2612.0205v3`, p. 516): the weighted groupoid inner product
`∑_{[y]} |ι(f(y))|² / #Aut(y)(F_q)` is strictly positive for any non-zero trace function `f`. -/
theorem groupoid_trace_norm_sq_pos (Y : Type) [Fintype Y] (autCard : Y → ℕ) (f : Y → ℂ)
    (haut : ∀ y : Y, 0 < autCard y) (hf : ∃ y : Y, f y ≠ 0) :
    0 < ∑ y : Y, Complex.normSq (f y) / (autCard y : ℝ) := by
  classical
  rcases hf with ⟨y₀, hy₀⟩
  refine Finset.sum_pos' (fun y _ => ?_) ⟨y₀, Finset.mem_univ y₀, ?_⟩
  · exact div_nonneg (Complex.normSq_nonneg (f y)) (Nat.cast_nonneg (autCard y))
  · exact div_pos (Complex.normSq_pos.mpr hy₀) (Nat.cast_pos.mpr (haut y₀))

/-- `Proposition 25.2` Step 7 (`liuxiv:2612.0205v3`, p. 516): if `L(S_op v) = ν(op) L(v)`, then `L`
vanishes identically on any subspace `W` where `S_op - ν(op)` is surjective (killing all
generalized eigenspaces `V_ν` with `ν ≠ ν_δ`). -/
theorem trace_form_vanishes_on_wrong_eigenspace
    (K V Op : Type) [Field K] [AddCommGroup V] [Module K V]
    (L : V →ₗ[K] K) (S : Op → Module.End K V) (ν : Op → K)
    (W : Submodule K V) (op : Op)
    (hL : ∀ v : V, L (S op v) = ν op * L v)
    (hsurj : ∀ w ∈ W, ∃ w' ∈ W, S op w' - ν op • w' = w) :
    ∀ w ∈ W, L w = 0 := by
  intro w hw
  rcases hsurj w hw with ⟨w', _, rfl⟩
  rw [map_sub, hL w', map_smul, smul_eq_mul, sub_self]

/-- Every nilpotent endomorphism on a non-trivial vector space has a non-zero kernel vector. -/
theorem exists_ker_ne_zero_of_isNilpotent {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (f : Module.End K V) (hnil : IsNilpotent f) :
    ∃ v : V, v ≠ 0 ∧ f v = 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hex : ∃ k : ℕ, (f ^ k) v₀ = 0 := by
    rcases hnil with ⟨k, hk⟩
    exact ⟨k, by simp [hk]⟩
  let k := Nat.find hex
  have hk_zero : (f ^ k) v₀ = 0 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk_zero
    exact hv₀ hk_zero
  have hprev_ne : (f ^ (k - 1)) v₀ ≠ 0 := Nat.find_min hex (by omega)
  refine ⟨(f ^ (k - 1)) v₀, hprev_ne, ?_⟩
  have hpow : f * (f ^ (k - 1)) = f ^ k := by
    conv_rhs => rw [← Nat.succ_pred_eq_of_pos hk_pos, pow_succ']
    rfl
  calc f ((f ^ (k - 1)) v₀) = (f * (f ^ (k - 1))) v₀ := rfl
    _ = (f ^ k) v₀ := by rw [hpow]
    _ = 0 := hk_zero

/-- `Proposition 25.2` Step 7 (`liuxiv:2612.0205v3`, p. 516): any finite family of pairwise
commuting nilpotent operators `S_i - ν_δ(S_i)` on a non-trivial finite-dimensional vector space `V`
has a common non-zero kernel vector. -/
theorem commuting_nilpotent_joint_kernel
    (K : Type) [Field K] :
    ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
      (N : Fin m → Module.End K V),
      (∀ i j : Fin m, Commute (N i) (N j)) →
      (∀ i : Fin m, IsNilpotent (N i)) →
      ∃ v : V, v ≠ 0 ∧ ∀ i : Fin m, N i v = 0 := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ _ N _ _
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro V _ _ _ _ N hcomm hnil
    let W : Submodule K V := LinearMap.ker (N 0)
    obtain ⟨w₀, hw₀_ne, hw₀_ker⟩ := exists_ker_ne_zero_of_isNilpotent (N 0) (hnil 0)
    have : Nontrivial W := ⟨⟨⟨w₀, hw₀_ker⟩, 0, fun h => hw₀_ne (congrArg Subtype.val h)⟩⟩
    have hinv : ∀ j : Fin m, ∀ x ∈ W, N j.succ x ∈ W := by
      intro j x hx
      change N 0 (N j.succ x) = 0
      have hc : (N 0 * N j.succ) x = (N j.succ * N 0) x := by
        rw [(hcomm 0 j.succ).eq]
      calc N 0 (N j.succ x) = (N 0 * N j.succ) x := rfl
        _ = (N j.succ * N 0) x := hc
        _ = N j.succ (N 0 x) := rfl
        _ = 0 := by rw [hx, map_zero]
    let NW : Fin m → Module.End K W := fun j => (N j.succ).restrict (hinv j)
    have hcommW : ∀ i j : Fin m, Commute (NW i) (NW j) := by
      intro i j
      ext ⟨x, hx⟩
      change N i.succ (N j.succ x) = N j.succ (N i.succ x)
      exact congrFun (congrArg DFunLike.coe (hcomm i.succ j.succ).eq) x
    have hnilW : ∀ i : Fin m, IsNilpotent (NW i) := by
      intro i
      rcases hnil i.succ with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      ext ⟨x, hx⟩
      have hpow : ∀ t : ℕ, ∀ y : W, ((NW i ^ t) y).val = ((N i.succ ^ t) y.val) := by
        intro t
        induction t with
        | zero => intro y; rfl
        | succ t iht =>
          intro y
          rw [pow_succ', pow_succ']
          change N i.succ (((NW i ^ t) y).val) = N i.succ ((N i.succ ^ t) y.val)
          rw [iht y]
      change ((NW i ^ k) ⟨x, hx⟩).val = 0
      rw [hpow k ⟨x, hx⟩, hk]; rfl
    obtain ⟨⟨v, hvW⟩, hv_ne, hv_ker⟩ := ih W NW hcommW hnilW
    refine ⟨v, fun h => hv_ne (Subtype.ext h), ?_⟩
    intro i
    refine Fin.cases hvW (fun j => ?_) i
    exact congrArg Subtype.val (hv_ker j)

theorem prop14_14_nakayama_and_prop25_2_excursion_kernel_proof :
    (∀ (K Q M : Type) [Field K] [CommRing Q] [Algebra K Q] [FiniteDimensional K Q]
       [AddCommGroup M] [Module K M] [Module Q M] [IsScalarTower K Q M]
       (w₀ : M),
       Module.finrank K M = Module.finrank K Q →
       Submodule.span Q ({w₀} : Set M) = ⊤ →
       Function.Bijective (LinearMap.toSpanSingleton Q M w₀)) ∧
    (∀ (Y : Type) [Fintype Y] (autCard : Y → ℕ) (f : Y → ℂ),
       (∀ y : Y, 0 < autCard y) → (∃ y : Y, f y ≠ 0) →
       0 < ∑ y : Y, Complex.normSq (f y) / (autCard y : ℝ)) ∧
    (∀ (K V Op : Type) [Field K] [AddCommGroup V] [Module K V]
       (L : V →ₗ[K] K) (S : Op → Module.End K V) (ν : Op → K)
       (W : Submodule K V) (op : Op),
       (∀ v : V, L (S op v) = ν op * L v) →
       (∀ w ∈ W, ∃ w' ∈ W, S op w' - ν op • w' = w) →
       ∀ w ∈ W, L w = 0) ∧
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
       [FiniteDimensional K V] [Nontrivial V]
       (m : ℕ) (N : Fin m → Module.End K V),
       (∀ i j : Fin m, Commute (N i) (N j)) →
       (∀ i : Fin m, IsNilpotent (N i)) →
       ∃ v : V, v ≠ 0 ∧ ∀ i : Fin m, N i v = 0) :=
  ⟨artinian_nakayama_rank1_bijective, groupoid_trace_norm_sq_pos,
    trace_form_vanishes_on_wrong_eigenspace, fun K V _ _ _ _ _ m N hc hn =>
      commuting_nilpotent_joint_kernel K m V N hc hn⟩

end LiuV3Spine.Sec15AndProp25_2

end
