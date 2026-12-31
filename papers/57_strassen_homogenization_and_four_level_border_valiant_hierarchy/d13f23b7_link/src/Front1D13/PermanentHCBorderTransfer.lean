import Front1D13.StrassenOAI
import OAI.Hierarchy.DegreeBorderProjection
import OAI.Computability.VPVNP.CompletePolynomials

/-!
# Inhomogeneous projection transfer and permanent/Hamiltonian-cycle border lower bounds on `OAI`
-/

namespace Front1D13

open OAI.Computability.VPVNP OAI.Computability.BorderVNP OAI.Hierarchy MvPolynomial
open scoped BigOperators

section ProjectionAndTransfer

variable {F : Type*} [Field F]

/-- Equivalence between `OAI.Computability.BorderVNP.BorderApprox` and
`OAI.Hierarchy.DegreeBorderAtMost` for exact circuits. -/
theorem borderApprox_iff_degreeBorderAtMost {σ : Type*} (d s : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d s p ↔
      DegreeBorderAtMost (fun t q => circuitSize q ≤ t) d s p := by
  have hset : circuitImage (AlgebraicClosure F) σ d s =
      coeffVector d '' {q : MvPolynomial σ (AlgebraicClosure F) | circuitSize q ≤ s} := by
    ext v
    constructor
    · rintro ⟨m, hm, c, rfl⟩
      exact ⟨c.polynomial, circuitSize_le_iff.mpr ⟨m, hm, c, rfl⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨m, hm, c, rfl⟩ := circuitSize_le_iff.mp hq
      exact ⟨m, hm, c, rfl⟩
  simp only [BorderApprox, geometricApprox, DegreeBorderAtMost, degreeModelClosure, hset]

/-- Inhomogeneous affine projection transfer on `OAI.Computability.BorderVNP.BorderApprox`. -/
theorem oai_borderApprox_of_inhomogeneous_projection {σ τ : Type*} [Finite σ]
    {d_g d_h s : ℕ} (φ : Projection F σ τ) {g : MvPolynomial σ F}
    (hg : g.IsHomogeneous d_g) (hborder : BorderApprox d_g s g) :
    BorderApprox d_h (s * (d_g + 1) ^ 2) (φ.hom g) := by
  rw [borderApprox_iff_degreeBorderAtMost] at hborder ⊢
  refine hborder.projection φ hg fun q hq => ?_
  calc
    circuitSize ((castProjection (algebraMap F (AlgebraicClosure F)) φ).hom
        (homogeneousComponent d_g q))
      ≤ circuitSize (homogeneousComponent d_g q) := circuitSize_projection_le _ _
    _ ≤ circuitSize q * (d_g + 1) ^ 2 := strassen_circuitSize_homogeneousComponent q d_g
    _ ≤ s * (d_g + 1) ^ 2 := Nat.mul_le_mul_right _ hq

private def projComp {R σ τ υ : Type*} (ψ : Projection R τ υ) (φ : Projection R σ τ) :
    Projection R σ υ :=
  fun i => (φ i).elim ψ Sum.inr

private theorem projComp_hom {R σ τ υ : Type*} [CommSemiring R]
    (ψ : Projection R τ υ) (φ : Projection R σ τ) (p : MvPolynomial σ R) :
    (projComp ψ φ).hom p = ψ.hom (φ.hom p) := by
  have h : (projComp ψ φ).hom = ψ.hom.comp φ.hom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [Projection.hom]
    · intro i; cases hφ : φ i <;> simp [projComp, Projection.hom, hφ]
  exact congrArg (fun f => f p) h

private theorem prod_X_isHomogeneous {R : Type*} [CommSemiring R] {m : ℕ}
    (π : Equiv.Perm (Fin m)) :
    (∏ i : Fin m, (MvPolynomial.X (i, π i) : MvPolynomial (Fin m × Fin m) R)).IsHomogeneous m := by
  have h := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin m))
    (fun i => (MvPolynomial.X (i, π i) : MvPolynomial (Fin m × Fin m) R))
    (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X R (i, π i))
  simpa using h

private theorem permanent_isHomogeneous (m : ℕ) : (permanentPolynomial F m).IsHomogeneous m := by
  rw [permanentPolynomial_eq_sum]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ => prod_X_isHomogeneous π

private theorem hamiltonian_isHomogeneous (m : ℕ) :
    (hamiltonianCyclePolynomial F m).IsHomogeneous m :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ => prod_X_isHomogeneous π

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
    refine ⟨projComp Ψ₁ ψ, ?_⟩
    rw [projComp_hom]
    exact (congrArg Ψ₁.hom hψ).trans hΨ₁

private theorem matrixFamily_borderSize_transfer {ι : ℕ → Type}
    (source : Family F (fun m => Fin m × Fin m))
    (hHom : ∀ m, (source m).IsHomogeneous m)
    (hStep : ∀ m ≥ 2, ∃ ψ : Projection F (Fin (m + 1) × Fin (m + 1)) (Fin m × Fin m),
      ψ.hom (source (m + 1)) = source m)
    (d : ℕ → ℕ) (hard : Family F ι)
    (hProj : PProjects hard source)
    (hHard : EventuallySuperpolynomial (fun n => borderSize (d n) (hard n)))
    (C : ℕ) : ∃ M : ℕ, ∀ m ≥ M, m ^ C < borderSize m (source m) := by
  obtain ⟨r, ⟨A, b, N₀, hr⟩, hφ⟩ := hProj
  let A' := A + 1
  let b' := b + 1
  have hA' : 0 < A' := Nat.succ_pos A
  have hb' : 0 < b' := Nat.succ_pos b
  let S := max (circuitSize (source 0)) (circuitSize (source 1))
  obtain ⟨N₁, hN₁⟩ := hHard 1 le_rfl
  have hr_ge_two : ∀ n ≥ max N₁ S, 2 ≤ r n := by
    intro n hn
    by_contra hlt
    obtain ⟨φ, hφn⟩ := hφ n
    have hcs : circuitSize (hard n) ≤ S := by
      rw [← hφn]
      have h1 : circuitSize (φ.hom (source (r n))) ≤ circuitSize (source (r n)) :=
        circuitSize_projection_le φ (source (r n))
      have hcases : r n = 0 ∨ r n = 1 := by omega
      rcases hcases with h0 | h1'
      · exact h1.trans (h0 ▸ le_max_left _ _)
      · exact h1.trans (h1' ▸ le_max_right _ _)
    have hbd : borderSize (d n) (hard n) ≤ S := (borderSize_le_circuitSize (d n) (hard n)).trans hcs
    have hgt : n ^ 1 < borderSize (d n) (hard n) := hN₁ n ((le_max_left _ _).trans hn)
    have hns : S ≤ n := (le_max_right _ _).trans hn
    simp only [pow_one] at hgt
    omega
  let E := b' * (C + 2) + 2
  obtain ⟨N₂, hN₂⟩ := hHard E (by omega)
  let K := A' * 2 ^ b'
  let T := max (max (max N₀ 1) (max N₁ S)) (max N₂ (max 2 ((K + 1) ^ (C + 2))))
  refine ⟨A' * T ^ b', fun m hm => ?_⟩
  by_contra hle
  push_neg at hle
  have hborder : BorderApprox m (m ^ C) (source m) := borderSize_le_iff.mp hle
  let n := Nat.nthRoot b' (m / A')
  have hn : T ≤ n := (Nat.le_nthRoot_iff hb'.ne').mpr <|
    (Nat.le_div_iff_mul_le hA').mpr (by simpa [Nat.mul_comm] using hm)
  have hn₀ : max N₀ 1 ≤ n := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hn
  have hn₁ : max N₁ S ≤ n := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hn
  have hn₂ : N₂ ≤ n := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hn_two : 2 ≤ n := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hn
  have hnK : (K + 1) ^ (C + 2) ≤ n :=
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hn
  have hr2 : 2 ≤ r n := hr_ge_two n hn₁
  have hrn : r n ≤ A' * n ^ b' := calc
    r n ≤ A * n ^ b := hr n ((le_max_left _ _).trans hn₀)
    _ ≤ A' * n ^ b' := Nat.mul_le_mul (Nat.le_succ A)
      (Nat.pow_le_pow_right ((le_max_right _ _).trans hn₀) (Nat.le_succ b))
  have hrm : r n ≤ m := hrn.trans <| by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hA').mp (Nat.pow_nthRoot_le (.inl hb'.ne'))
  have hm_upper : m ≤ K * n ^ b' := calc
    m ≤ (n + 1) ^ b' * A' := ((Nat.div_lt_iff_lt_mul hA').mp
      (Nat.lt_pow_nthRoot_add_one hb'.ne' (m / A'))).le
    _ ≤ (2 * n) ^ b' * A' := Nat.mul_le_mul_right A' (Nat.pow_le_pow_left (by omega) b')
    _ = K * n ^ b' := by simp [K, mul_pow, Nat.mul_comm, Nat.mul_left_comm]
  have hnb_pos : 1 ≤ n ^ b' := Nat.one_le_pow b' n (by omega)
  have hm1_upper : m + 1 ≤ (K + 1) * n ^ b' := calc
    m + 1 ≤ K * n ^ b' + n ^ b' := Nat.add_le_add hm_upper hnb_pos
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
  have hcomp : (projComp φ Ψ).hom (source m) = hard n := by rw [projComp_hom, hΨ, hφn]
  have hbd_hard : BorderApprox (d n) (m ^ C * (m + 1) ^ 2) (hard n) := by
    rw [← hcomp]
    exact oai_borderApprox_of_inhomogeneous_projection (projComp φ Ψ) (hHom m) hborder
  have hle_hard : borderSize (d n) (hard n) ≤ n ^ E :=
    (borderSize_le_iff.mpr hbd_hard).trans hsize_le
  exact (hN₂ n hn₂).not_ge hle_hard

theorem oai_hamiltonian_borderSize_of_pProjects {ι : ℕ → Type} (d : ℕ → ℕ)
    (hard : Family F ι) (hProj : PProjects hard (hamiltonianCyclePolynomial F))
    (hHard : EventuallySuperpolynomial (fun n => borderSize (d n) (hard n))) (C : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, m ^ C < borderSize m (hamiltonianCyclePolynomial F m) :=
  matrixFamily_borderSize_transfer (hamiltonianCyclePolynomial F) hamiltonian_isHomogeneous
    (fun m hm => ⟨cyclePaddingProjection F ⟨0, by omega⟩, by
      simpa [Projection.hom] using hamiltonianCyclePolynomial_pad (R := F) hm ⟨0, by omega⟩⟩)
    d hard hProj hHard C

theorem oai_permanent_borderSize_of_pProjects {ι : ℕ → Type} (d : ℕ → ℕ)
    (hard : Family F ι) (hProj : PProjects hard (permanentPolynomial F))
    (hHard : EventuallySuperpolynomial (fun n => borderSize (d n) (hard n))) (C : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, m ^ C < borderSize m (permanentPolynomial F m) :=
  matrixFamily_borderSize_transfer (permanentPolynomial F) permanent_isHomogeneous
    (fun m _ => ⟨permanentPadding F m, permanentPadding_polynomial F m⟩)
    d hard hProj hHard C

end ProjectionAndTransfer

end Front1D13
