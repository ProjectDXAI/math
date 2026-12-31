module

public import Mathlib
public import V3Spine.Part1ReductionAndLaf18Repair
public import V3Spine.Prop9_8UnitaryAndHilbert90
public import V3Spine.Prop25_4PoincareAndHighestRoot
public import V3Spine.Sec15NakayamaAndProp25_2Trace
public import V3Spine.Thm25_7DynkinAndS3Dispatch

public section

open scoped Matrix

namespace LiuV3Spine

theorem part1_global_reduction_and_lemma2_8_central_invariants :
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
      c ≠ 0 → c ^ Fintype.card Z ≠ 0 ∧ ∀ z : Z, (χ z) ^ Fintype.card Z = 1) :=
  Part1Repair.part1_global_reduction_and_lemma2_8_central_invariants_proof

theorem prop9_8_lomeli_free_unitary_and_hilbert90 :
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
  Prop9_8.prop9_8_lomeli_free_unitary_and_hilbert90_proof

theorem prop25_4_p1_poincare_and_highest_root_fourier :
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
    (∀ (ℓ : ℕ), Nat.Prime ℓ → (1 : ℚ) / ((ℓ : ℚ) - 1) ≤ 1 ∧ (1 : ℚ) < 2) :=
  Prop25_4.prop25_4_p1_poincare_and_highest_root_fourier_proof

theorem prop14_14_nakayama_and_prop25_2_excursion_kernel :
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
  Sec15AndProp25_2.prop14_14_nakayama_and_prop25_2_excursion_kernel_proof

theorem thm25_7_quasisplit_simply_connected_dispatch :
    Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
    (∀ (H₁ H₂ : Subgroup (Equiv.Perm (Fin 3))),
      Nat.card H₁ = 2 → Nat.card H₂ = 2 →
      ∃ g : Equiv.Perm (Fin 3), H₂ = H₁.map (MulAut.conj g).toMonoidHom) ∧
    Nat.card {θ : Equiv.Perm (Fin 1) // ∀ i j, CartanMatrix.A 1 (θ i) (θ j) = CartanMatrix.A 1 i j} = 1 ∧
    Nat.card {θ : Equiv.Perm (Fin 4) // ∀ i j, CartanMatrix.D 4 (θ i) (θ j) = CartanMatrix.D 4 i j} = 6 ∧
    Nat.card {θ : Equiv.Perm (Fin 6) // ∀ i j, CartanMatrix.E 6 (θ i) (θ j) = CartanMatrix.E 6 i j} = 2 ∧
    Nat.card {θ : Equiv.Perm (Fin 7) // ∀ i j, CartanMatrix.E 7 (θ i) (θ j) = CartanMatrix.E 7 i j} = 1 ∧
    Nat.card {θ : Equiv.Perm (Fin 8) // ∀ i j, CartanMatrix.E 8 (θ i) (θ j) = CartanMatrix.E 8 i j} = 1 ∧
    Nat.card {θ : Equiv.Perm (Fin 4) // ∀ i j, CartanMatrix.F₄ (θ i) (θ j) = CartanMatrix.F₄ i j} = 1 ∧
    Nat.card {θ : Equiv.Perm (Fin 2) // ∀ i j, CartanMatrix.G₂ (θ i) (θ j) = CartanMatrix.G₂ i j} = 1 ∧
    CartanMatrix.B 1 = CartanMatrix.A 1 ∧
    CartanMatrix.C 1 = CartanMatrix.A 1 ∧
    (∃ σ₂ : Equiv.Perm (Fin 2), (CartanMatrix.B 2).submatrix σ₂ σ₂ = CartanMatrix.C 2) ∧
    (∃ σ₃ : Equiv.Perm (Fin 3), (CartanMatrix.D 3).submatrix σ₃ σ₃ = CartanMatrix.A 3) ∧
    (∀ (Occ : Fin 9 → ℕ → ℕ → Prop),
      (∀ n, 2 ≤ n → Occ 0 (n - 1) 1) →
      (∀ n, 3 ≤ n → Occ 0 (n - 1) 2) →
      (∀ n, 2 ≤ n → Occ 1 n 1) →
      (∀ n, 3 ≤ n → Occ 2 n 1) →
      (∀ n, 4 ≤ n → Occ 3 n 1) →
      (∀ n, 4 ≤ n → Occ 3 n 2) →
      (Occ 3 4 3 ∧ Occ 3 4 6) →
      (Occ 4 6 1 ∧ Occ 4 6 2 ∧ Occ 5 7 1 ∧ Occ 6 8 1 ∧ Occ 7 4 1 ∧ Occ 8 2 1) →
      ∀ (fam : Fin 9) (r d : ℕ),
        ((fam = 0 ∧ ((2 ≤ r + 1 ∧ d = 1) ∨ (3 ≤ r + 1 ∧ d = 2))) ∨
         (fam = 1 ∧ 2 ≤ r ∧ d = 1) ∨
         (fam = 2 ∧ 3 ≤ r ∧ d = 1) ∨
         (fam = 3 ∧ ((4 ≤ r ∧ (d = 1 ∨ d = 2)) ∨ (r = 4 ∧ (d = 3 ∨ d = 6)))) ∨
         (fam = 4 ∧ r = 6 ∧ (d = 1 ∨ d = 2)) ∨
         (fam = 5 ∧ r = 7 ∧ d = 1) ∨
         (fam = 6 ∧ r = 8 ∧ d = 1) ∨
         (fam = 7 ∧ r = 4 ∧ d = 1) ∨
         (fam = 8 ∧ r = 2 ∧ d = 1)) →
        Occ fam r d) :=
  Thm25_7Dispatch.thm25_7_quasisplit_simply_connected_dispatch_proof

end LiuV3Spine

end
