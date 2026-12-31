module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

public section

open scoped Matrix

namespace StockLanglands.FoldedCartan

theorem foldedCartan_isFiniteCartan
    (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (θ : Equiv.Perm ι)
    [DecidableRel (MulAction.orbitRel (Subgroup.zpowers θ) ι)]
    (hM : M.IsFiniteCartan) (hθ : ∀ i j, M (θ i) (θ j) = M i j)
    (hs : ∀ O : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι),
      0 < (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O), M O.out y) ∧
      (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O), M O.out y) ∣ 2) :
    (Matrix.of fun O₁ O₂ : Quotient (MulAction.orbitRel (Subgroup.zpowers θ) ι) =>
      (2 * ∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₂), M O₁.out y) /
      (∑ y ∈ Finset.univ.filter (Quotient.mk _ · = O₁), M O₁.out y)).IsFiniteCartan := by
  let H := Subgroup.zpowers θ
  let Q := Quotient (MulAction.orbitRel H ι)
  let orb : Q → Finset ι := fun O =>
    Finset.univ.filter (fun y => Quotient.mk (MulAction.orbitRel H ι) y = O)
  have hM_iter : ∀ (k : ℕ) (i j : ι), M ((θ^[k]) i) ((θ^[k]) j) = M i j := by
    intro k; induction k with
    | zero => intros; rfl
    | succ k ih => intros; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hθ, ih]
  have hM_inv : ∀ i j : ι, M (θ⁻¹ i) (θ⁻¹ j) = M i j := fun i j => by
    change M (θ.symm i) (θ.symm j) = M i j
    conv_rhs => rw [← θ.apply_symm_apply i, ← θ.apply_symm_apply j]
    exact (hθ _ _).symm
  have hM_zpow : ∀ (z : ℤ) (i j : ι), M ((θ ^ z) i) ((θ ^ z) j) = M i j := by
    intro z; induction z using Int.induction_on with
    | zero => intros; rfl
    | succ n ih =>
      intro i j
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hθ, ih]
    | pred n ih =>
      intro i j
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hM_inv, ih]
  have hsum_zpow : ∀ (z : ℤ) (x : ι) (O₂ : Q),
      ∑ y ∈ orb O₂, M ((θ ^ z) x) y = ∑ y ∈ orb O₂, M x y := by
    intro z x O₂; symm
    refine Finset.sum_bijective (⇑(θ ^ z)) (θ ^ z).bijective
      (fun y => ?_) (fun y _ => (hM_zpow z x y).symm)
    simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmk : Quotient.mk (MulAction.orbitRel H ι) ((θ ^ z) y) = Quotient.mk _ y :=
      Quotient.sound ⟨⟨θ ^ z, Subgroup.zpow_mem_zpowers θ z⟩, rfl⟩
    rw [hmk]
  have hsum_orb : ∀ (O₁ O₂ : Q), ∀ x ∈ orb O₁, ∑ y ∈ orb O₂, M x y = ∑ y ∈ orb O₂, M O₁.out y := by
    intro O₁ O₂ x hx
    have hqx : Quotient.mk (MulAction.orbitRel H ι) x = Quotient.mk _ O₁.out :=
      (Finset.mem_filter.mp hx).2.trans (Quotient.out_eq O₁).symm
    rcases Quotient.exact hqx with ⟨⟨g, hg⟩, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨z, rfl⟩
    exact hsum_zpow z O₁.out O₂
  obtain ⟨d₀, hd₀_pos, hd₀_pd⟩ := hM.exists_posDef
  have hd₀_symm : ∀ i j, d₀ i * M i j = d₀ j * M j i := fun i j => by
    simpa [Matrix.diagonal_mul] using hd₀_pd.isHermitian.apply j i
  have hd₀_quad : ∀ z : ι → ℤ, z ≠ 0 → 0 < z ⬝ᵥ (Matrix.diagonal d₀ * M) *ᵥ z := fun z hz => by
    simpa using hd₀_pd.dotProduct_mulVec_pos hz
  let r := orderOf θ
  have hr_pos : 0 < r := orderOf_pos θ
  let d : ι → ℤ := fun i => ∑ k ∈ Finset.range r, d₀ ((θ^[k]) i)
  have hd_pos : ∀ i, 0 < d i := fun _ =>
    Finset.sum_pos (fun _ _ => hd₀_pos _) (Finset.nonempty_range_iff.mpr hr_pos.ne')
  have hd_θ : ∀ i, d (θ i) = d i := fun i => by
    apply add_right_cancel (b := d₀ i)
    have h1 : d (θ i) + d₀ i = ∑ k ∈ Finset.range (r + 1), d₀ ((θ^[k]) i) := by
      rw [Finset.sum_range_succ']; simp [d, Function.iterate_succ_apply]
    have h2 : d i + d₀ i = ∑ k ∈ Finset.range (r + 1), d₀ ((θ^[k]) i) := by
      have hr1 : (θ^[r]) i = i := by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
      rw [Finset.sum_range_succ, hr1]
    exact h1.trans h2.symm
  have hd_zpow : ∀ (z : ℤ) (i : ι), d ((θ ^ z) i) = d i := by
    intro z; induction z using Int.induction_on with
    | zero => intros; rfl
    | succ n ih => intro i; rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hd_θ, ih]
    | pred n ih =>
      intro i
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, Equiv.Perm.mul_apply]
      have hinv : d (θ⁻¹ ((θ ^ (-(n : ℤ))) i)) = d ((θ ^ (-(n : ℤ))) i) := by
        change d (θ.symm _) = _; rw [← hd_θ (θ.symm _), θ.apply_symm_apply]
      rw [hinv, ih]
  have hd_orb : ∀ (O : Q), ∀ x ∈ orb O, d x = d O.out := fun O x hx => by
    have hqx : Quotient.mk (MulAction.orbitRel H ι) x = Quotient.mk _ O.out :=
      (Finset.mem_filter.mp hx).2.trans (Quotient.out_eq O).symm
    rcases Quotient.exact hqx with ⟨⟨g, hg⟩, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨z, rfl⟩
    exact hd_zpow z O.out
  have hd_symm : ∀ i j, d i * M i j = d j * M j i := fun i j => by
    dsimp [d]; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hM_iter k i j, hd₀_symm, hM_iter k j i]
  have hdiag : ∀ (v : ι → ℤ) (a b : ι), (Matrix.diagonal v * M) a b = v a * M a b :=
    fun v a b => by simp [Matrix.diagonal_mul]
  have hd_quad : ∀ z : ι → ℤ, z ≠ 0 → 0 < z ⬝ᵥ (Matrix.diagonal d * M) *ᵥ z := by
    intro z hz
    have hsplit : z ⬝ᵥ (Matrix.diagonal d * M) *ᵥ z =
        ∑ k ∈ Finset.range r,
          (z ∘ ⇑(θ ^ k).symm) ⬝ᵥ (Matrix.diagonal d₀ * M) *ᵥ (z ∘ ⇑(θ ^ k).symm) := by
      have hterm : ∀ k : ℕ,
          (z ∘ ⇑(θ ^ k).symm) ⬝ᵥ (Matrix.diagonal d₀ * M) *ᵥ (z ∘ ⇑(θ ^ k).symm) =
            ∑ i : ι, ∑ j : ι, z i * (d₀ ((θ^[k]) i) * M i j * z j) := fun k => by
        simp only [dotProduct, Matrix.mulVec, hdiag, Function.comp_apply, Finset.mul_sum]
        rw [← Equiv.sum_comp (θ ^ k)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp (θ ^ k)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hi_eq : (θ ^ k).symm ((θ ^ k) i) = i := (θ ^ k).symm_apply_apply i
        have hj_eq : (θ ^ k).symm ((θ ^ k) j) = j := (θ ^ k).symm_apply_apply j
        have hpow_i : (θ ^ k) i = (θ^[k]) i := by rw [Equiv.Perm.coe_pow]
        have hpow_j : (θ ^ k) j = (θ^[k]) j := by rw [Equiv.Perm.coe_pow]
        have hM_eq : M ((θ ^ k) i) ((θ ^ k) j) = M i j :=
          (congrArg₂ M hpow_i hpow_j).trans (hM_iter k i j)
        exact congrArg₂ (· * ·) (by rw [hi_eq])
          (congrArg₂ (· * ·) (congrArg₂ (· * ·) (by rw [hpow_i]) hM_eq) (by rw [hj_eq]))
      simp_rw [hterm]; rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.range r)]
      simp only [dotProduct, Matrix.mulVec, hdiag, d, Finset.sum_mul, Finset.mul_sum]
    rw [hsplit]
    refine Finset.sum_pos (fun k _ => hd₀_quad _ fun h0 => hz ?_)
      (Finset.nonempty_range_iff.mpr hr_pos.ne')
    ext i; simpa using congrFun h0 ((θ ^ k) i)
  let s : Q → ℤ := fun O => ∑ y ∈ orb O, M O.out y
  let M_f : Matrix Q Q ℤ := Matrix.of fun O₁ O₂ => (2 * ∑ y ∈ orb O₂, M O₁.out y) / s O₁
  have hs_eq : ∀ O₁ O₂ : Q, s O₁ * M_f O₁ O₂ = 2 * ∑ y ∈ orb O₂, M O₁.out y := fun O₁ O₂ =>
    Int.mul_ediv_cancel' (dvd_mul_of_dvd_left (hs O₁).2 _)
  let D_f : Q → ℤ := fun O => ((orb O).card : ℤ) * d O.out * s O
  have hDf_pos : ∀ O : Q, 0 < D_f O := fun O => by
    have hmem : O.out ∈ orb O := by simp [orb, Quotient.out_eq]
    have hcard : (0 : ℤ) < (orb O).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨O.out, hmem⟩)
    exact mul_pos (mul_pos hcard (hd_pos O.out)) (hs O).1
  have hDM_f : ∀ O₁ O₂ : Q, D_f O₁ * M_f O₁ O₂ = 2 * ∑ x ∈ orb O₁, ∑ y ∈ orb O₂, d x * M x y := by
    intro O₁ O₂
    have hconst : ∀ x ∈ orb O₁, ∑ y ∈ orb O₂, d x * M x y = d O₁.out * ∑ y ∈ orb O₂, M O₁.out y := by
      intro x hx; rw [hd_orb O₁ x hx, ← Finset.mul_sum, hsum_orb O₁ O₂ x hx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    calc D_f O₁ * M_f O₁ O₂ = ((orb O₁).card : ℤ) * d O₁.out * (s O₁ * M_f O₁ O₂) := by dsimp [D_f]; ring
      _ = 2 * (((orb O₁).card : ℤ) * (d O₁.out * ∑ y ∈ orb O₂, M O₁.out y)) := by rw [hs_eq]; ring
  have hDf_symm : ∀ O₁ O₂ : Q, D_f O₁ * M_f O₁ O₂ = D_f O₂ * M_f O₂ O₁ := fun O₁ O₂ => by
    rw [hDM_f, hDM_f, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hd_symm x y
  change M_f.IsFiniteCartan
  refine {
    diag := fun O => mul_left_cancel₀ (hs O).1.ne' (by
      have h0 := hs_eq O O
      change s O * M_f O O = 2 * s O at h0
      linarith)
    offDiag_nonpos := fun O₁ O₂ hne => by
      have hle : ∑ y ∈ orb O₂, M O₁.out y ≤ 0 := Finset.sum_nonpos fun y hy =>
        hM.offDiag_nonpos O₁.out y fun heq => hne (by
          rw [← Quotient.out_eq O₁, heq, (Finset.mem_filter.mp hy).2])
      exact nonpos_of_mul_nonpos_right (by rw [hs_eq]; linarith) (hs O₁).1
    zero_comm := fun O₁ O₂ => by
      have h1 := hDf_symm O₁ O₂
      exact ⟨fun h => (mul_eq_zero.mp (by rw [← h1, h, mul_zero])).resolve_left (hDf_pos O₂).ne',
        fun h => (mul_eq_zero.mp (by rw [h1, h, mul_zero])).resolve_left (hDf_pos O₁).ne'⟩
    exists_posDef' := ⟨D_f, hDf_pos, fun w hw => ?_⟩ }
  let z : ι → ℤ := fun x => w (Quotient.mk _ x)
  have hz_ne : z ≠ 0 := fun h0 => hw (funext fun O => by
    simpa [z, Quotient.out_eq] using congrFun h0 O.out)
  have hpart : ∀ f : ι → ℤ, ∑ x : ι, f x = ∑ O : Q, ∑ x ∈ orb O, f x := fun f => by
    have huniv : (Finset.univ : Finset ι) = Finset.univ.biUnion orb := by ext x; simp [orb]
    conv_lhs => rw [huniv]
    refine Finset.sum_biUnion fun O₁ _ O₂ _ hne => Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hdiag_f : ∀ (a b : Q), (Matrix.diagonal D_f * M_f) a b = D_f a * M_f a b :=
    fun a b => by simp [Matrix.diagonal_mul]
  have hquad_eq : w ⬝ᵥ (Matrix.diagonal D_f * M_f) *ᵥ w =
      2 * (z ⬝ᵥ (Matrix.diagonal d * M) *ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, hdiag_f, hdiag, hDM_f]
    rw [Finset.mul_sum, hpart]
    refine Finset.sum_congr rfl fun O₁ _ => ?_
    have hlhs : w O₁ * ∑ O₂ : Q, (2 * ∑ x ∈ orb O₁, ∑ y ∈ orb O₂, d x * M x y) * w O₂ =
        ∑ x ∈ orb O₁, 2 * (w O₁ * ∑ O₂ : Q, ∑ y ∈ orb O₂, (d x * M x y) * w O₂) := by
      simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun O₂ _ => ?_
      refine Finset.sum_congr rfl fun y _ => by ring
    refine hlhs.trans (Finset.sum_congr rfl fun x hx => ?_)
    have hwx : w O₁ = z x := by dsimp [z]; rw [(Finset.mem_filter.mp hx).2]
    have hinner : ∑ O₂ : Q, ∑ y ∈ orb O₂, (d x * M x y) * w O₂ = ∑ y : ι, (d x * M x y) * z y := by
      rw [hpart]; refine Finset.sum_congr rfl fun O₂ _ => Finset.sum_congr rfl fun y hy => ?_
      dsimp [z]; rw [(Finset.mem_filter.mp hy).2]
    exact congrArg (2 * ·) (congrArg₂ (· * ·) hwx hinner)
  rw [hquad_eq]; linarith [hd_quad z hz_ne]

end StockLanglands.FoldedCartan

end
