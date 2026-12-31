module

public import BorderVP.ProjectionTransfer
public import BorderVP.HamiltonianPad

public section

namespace BorderVP

open Equiv MvPolynomial
open scoped BigOperators

section PermanentPadding

def permanentPadding (R : Type*) [CommRing R] (m : ℕ) :
    Projection R (Fin (m + 1) × Fin (m + 1)) (Fin m × Fin m) := fun (i, j) =>
  Fin.cases (Fin.cases (.inr 1) (fun _ => .inr 0) j)
    (fun i => Fin.cases (.inr 0) (fun j => .inl (i, j)) j) i

theorem permanentPadding_polynomial (R : Type*) [CommRing R] (m : ℕ) :
    (permanentPadding R m).hom (permanentPolynomial R (m + 1)) = permanentPolynomial R m := by
  classical
  rw [permanentPolynomial, permanentPolynomial, map_sum,
    Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [Equiv.toEmbedding_apply, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp [Projection.hom, permanentPadding]

end PermanentPadding

section HomogeneityAndSmall

private theorem prod_X_isHomogeneous {R : Type*} [CommSemiring R] {m : ℕ}
    (π : Perm (Fin m)) :
    (∏ i : Fin m, (MvPolynomial.X (i, π i) : MvPolynomial (Fin m × Fin m) R)).IsHomogeneous m := by
  have h := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin m))
    (fun i => (MvPolynomial.X (i, π i) : MvPolynomial (Fin m × Fin m) R))
    (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X R (i, π i))
  simpa using h

theorem permanentPolynomial_isHomogeneous (R : Type*) [CommSemiring R] (m : ℕ) :
    (permanentPolynomial R m).IsHomogeneous m :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ => prod_X_isHomogeneous π

theorem hamiltonianCyclePolynomial_isHomogeneous (R : Type*) [CommSemiring R] (m : ℕ) :
    (hamiltonianCyclePolynomial R m).IsHomogeneous m :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ => prod_X_isHomogeneous π

theorem permanentPolynomial_small_computes (R : Type*) [CommRing R] :
    Computes 0 (permanentPolynomial R 0) ∧ Computes 0 (permanentPolynomial R 1) := by
  constructor
  · have h0 : permanentPolynomial R 0 = MvPolynomial.C 1 := by
      simp [permanentPolynomial]
    rw [h0]; exact Computes.const 1
  · have h1 : permanentPolynomial R 1 = MvPolynomial.X (0, 0) := by
      simp [permanentPolynomial]
    rw [h1]; exact Computes.var (0, 0)

theorem hamiltonianCyclePolynomial_small_computes (R : Type*) [CommRing R] :
    Computes 0 (hamiltonianCyclePolynomial R 0) ∧ Computes 0 (hamiltonianCyclePolynomial R 1) := by
  constructor
  · have h0 : hamiltonianCyclePolynomial R 0 = MvPolynomial.C 0 := by
      simp [hamiltonianCyclePolynomial, spanningCycles]
    rw [h0]; exact Computes.const 0
  · have h1 : hamiltonianCyclePolynomial R 1 = MvPolynomial.X (0, 0) := by
      have hsc : spanningCycles 1 = {1} := by
        classical
        ext π
        simp only [spanningCycles, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Nat.zero_lt_one]
        constructor
        · intro _; exact Subsingleton.elim _ _
        · rintro rfl
          refine ⟨(1 : Equiv.Perm (Fin 1)).bijective.bijOn_univ, fun x _ y _ => ?_⟩
          rw [Subsingleton.elim x y]
      simp [hamiltonianCyclePolynomial, hsc]
    rw [h1]; exact Computes.var (0, 0)

end HomogeneityAndSmall

section BorderTransfer

variable {F : Type*} [Field F]

private theorem iterated_padding
    (source : ∀ m, MvPolynomial (Fin m × Fin m) F)
    (hstep : ∀ m ≥ 2, ∃ ψ : Projection F (Fin (m + 1) × Fin (m + 1)) (Fin m × Fin m),
      ψ.hom (source (m + 1)) = source m)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∃ Ψ : Projection F (Fin b × Fin b) (Fin a × Fin a), Ψ.hom (source b) = source a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero =>
    let idP : Projection F (Fin a × Fin a) (Fin a × Fin a) := Sum.inl
    refine ⟨idP, ?_⟩
    have hid : idP.hom = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext <;> simp [idP, Projection.hom]
    exact congrArg (fun f => f (source a)) hid
  | succ k ih =>
    obtain ⟨Ψ₁, hΨ₁⟩ := ih
    obtain ⟨ψ, hψ⟩ := hstep (a + k) (by omega)
    refine ⟨Ψ₁.comp ψ, ?_⟩
    rw [Projection.comp_hom]
    exact (congrArg Ψ₁.hom hψ).trans hΨ₁

theorem matrixFamily_border_transfer {ι : ℕ → Type}
    (source : ∀ m, MvPolynomial (Fin m × Fin m) F)
    (hHom : ∀ m, (source m).IsHomogeneous m)
    (hSmall : Computes 0 (source 0) ∧ Computes 0 (source 1))
    (hStep : ∀ m ≥ 2, ∃ ψ : Projection F (Fin (m + 1) × Fin (m + 1)) (Fin m × Fin m),
      ψ.hom (source (m + 1)) = source m)
    (d : ℕ → ℕ) (hard : ∀ n, MvPolynomial (ι n) F)
    (hProj : PProjects hard source) (hHard : EventuallySuperpolyBorder d hard) :
    ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M, ¬ BorderApprox m (m ^ C) (source m) := by
  obtain ⟨r, ⟨A, b, N₀, hr⟩, hφ⟩ := hProj
  let A' := A + 1
  let b' := b + 1
  have hA' : 0 < A' := Nat.succ_pos A
  have hb' : 0 < b' := Nat.succ_pos b
  have hr' : ∀ n ≥ max N₀ 1, r n ≤ A' * n ^ b' := by
    intro n hn
    have h1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    calc r n ≤ A * n ^ b := hr n h2
      _ ≤ A' * n ^ b' := Nat.mul_le_mul (Nat.le_succ A) (Nat.pow_le_pow_right h1 (Nat.le_succ b))
  obtain ⟨N₁, hN₁⟩ := hHard 0
  have hr_ge_two : ∀ n ≥ N₁, 2 ≤ r n := by
    intro n hn
    by_contra hlt
    obtain ⟨φ, hφn⟩ := hφ n
    have hc0 : Computes 0 (hard n) := by
      rw [← hφn]
      generalize hk : r n = k at φ hlt
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl
      · exact hSmall.1.project φ
      · exact hSmall.2.project φ
    have hb0 : BorderApprox (d n) (n ^ 0) (hard n) :=
      borderApprox_mono (borderApprox_of_computes hc0) (by simp)
    exact hN₁ n hn hb0
  intro C
  let E := b' * (C + 2) + 2
  obtain ⟨N₂, hN₂⟩ := hHard E
  let K := A' * 2 ^ b'
  let T := max (max (max N₀ 1) N₁) (max N₂ (max 2 ((K + 1) ^ (C + 2))))
  refine ⟨A' * T ^ b', fun m hm hborder => ?_⟩
  let n := Nat.nthRoot b' (m / A')
  have hn : T ≤ n := (Nat.le_nthRoot_iff hb'.ne').mpr <|
    (Nat.le_div_iff_mul_le hA').mpr (by simpa [Nat.mul_comm] using hm)
  have hn₀ : max N₀ 1 ≤ n := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hn
  have hn₁ : N₁ ≤ n := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hn
  have hn₂ : N₂ ≤ n := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hn_two : 2 ≤ n := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hn
  have hnK : (K + 1) ^ (C + 2) ≤ n :=
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hn
  have hr2 : 2 ≤ r n := hr_ge_two n hn₁
  have hrm : r n ≤ m := (hr' n hn₀).trans <| by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hA').mp (Nat.pow_nthRoot_le (.inl hb'.ne'))
  have hm_upper : m ≤ K * n ^ b' := calc
    m ≤ (n + 1) ^ b' * A' := ((Nat.div_lt_iff_lt_mul hA').mp
      (Nat.lt_pow_nthRoot_add_one hb'.ne' (m / A'))).le
    _ ≤ (2 * n) ^ b' * A' := Nat.mul_le_mul_right A' (Nat.pow_le_pow_left (by omega) b')
    _ = K * n ^ b' := by simp [K, mul_pow, Nat.mul_comm, Nat.mul_left_comm]
  have hnb_pos : 1 ≤ n ^ b' := Nat.one_le_pow b' n (by omega)
  have hm1_upper : m + 1 ≤ (K + 1) * n ^ b' := by
    calc m + 1 ≤ K * n ^ b' + n ^ b' := Nat.add_le_add hm_upper hnb_pos
      _ = (K + 1) * n ^ b' := by ring
  have hsize_le : m ^ C * (m + 1) ^ 2 ≤ n ^ E := calc
    m ^ C * (m + 1) ^ 2 ≤ (m + 1) ^ C * (m + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) C)
    _ = (m + 1) ^ (C + 2) := (pow_add (m + 1) C 2).symm
    _ ≤ ((K + 1) * n ^ b') ^ (C + 2) := Nat.pow_le_pow_left hm1_upper (C + 2)
    _ = (K + 1) ^ (C + 2) * n ^ (b' * (C + 2)) := by rw [mul_pow, pow_mul]
    _ ≤ n * n ^ (b' * (C + 2)) := Nat.mul_le_mul_right _ hnK
    _ = n ^ (b' * (C + 2) + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ n ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Ψ, hΨ⟩ := iterated_padding source hStep hr2 hrm
  obtain ⟨φ, hφn⟩ := hφ n
  have hcomp : (φ.comp Ψ).hom (source m) = hard n := by
    rw [Projection.comp_hom, hΨ, hφn]
  have hbd_hard : BorderApprox (d n) (m ^ C * (m + 1) ^ 2) (hard n) :=
    (borderApprox_of_inhomogeneous_projection_proof (φ.comp Ψ) (hHom m) hcomp hborder).2
  exact hN₂ n hn₂ (borderApprox_mono hbd_hard hsize_le)

theorem hamiltonian_border_transfer {ι : ℕ → Type} (d : ℕ → ℕ)
    (hard : ∀ n, MvPolynomial (ι n) F)
    (hProj : PProjects hard (hamiltonianCyclePolynomial F))
    (hHard : EventuallySuperpolyBorder d hard) :
    ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M, ¬ BorderApprox m (m ^ C) (hamiltonianCyclePolynomial F m) :=
  matrixFamily_border_transfer (hamiltonianCyclePolynomial F)
    (hamiltonianCyclePolynomial_isHomogeneous F)
    (hamiltonianCyclePolynomial_small_computes F)
    (fun m hm => ⟨cyclePaddingProjection F ⟨0, by omega⟩,
      hamiltonianCyclePolynomial_pad hm ⟨0, by omega⟩⟩)
    d hard hProj hHard

theorem permanent_border_transfer {ι : ℕ → Type} (d : ℕ → ℕ)
    (hard : ∀ n, MvPolynomial (ι n) F)
    (hProj : PProjects hard (permanentPolynomial F))
    (hHard : EventuallySuperpolyBorder d hard) :
    ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M, ¬ BorderApprox m (m ^ C) (permanentPolynomial F m) :=
  matrixFamily_border_transfer (permanentPolynomial F)
    (permanentPolynomial_isHomogeneous F)
    (permanentPolynomial_small_computes F)
    (fun m _ => ⟨permanentPadding F m, permanentPadding_polynomial F m⟩)
    d hard hProj hHard

end BorderTransfer

end BorderVP

end
