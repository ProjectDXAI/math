import Mathlib
import SplitReductiveDualSolution

/-!
# Concrete Non-Vacuity Witnesses for `Dic₃` and `Spin_8, PSO_8, E_6, E_7, E_8`

1. Explicit linear automorphisms `witnessA, witnessB` on `ℂ³` (`Fin 3 → ℂ`) with
   `A^6 = 1`, `B^4 = 1`, `A^3 = B^2`, `tr B = 1`, `|tr B| ≤ m₀`, and `GL₃(ℂ)`-equivariant
   centralizer subspace `witnessJ u = ker (u - id)` satisfying `_hJ, _hA_inv, _hA_nontriv, _hB_idle`,
   instantiating both halves of `dicyclic12_local_gl_transfer_and_global_obstruction`.
2. Explicit root-datum / Cartan matrices for `Spin_8`, `PSO_8`, `E_6`, `E_7`, and `E_8`,
   instantiating `universal_marked_presentation_unimodular_equivalence`.
-/

namespace SplitReductiveDual.ExceptionalWitnesses

open scoped BigOperators Matrix
open SplitReductiveDual

/-- Primitive cube root of unity `ω = (-1 + i √3) / 2 ∈ ℂ` and its inverse `ω⁻¹`. -/
noncomputable def omega3 : ℂ := (-1 + Complex.I * ↑(Real.sqrt 3)) / 2
noncomputable def omega3Inv : ℂ := (-1 - Complex.I * ↑(Real.sqrt 3)) / 2

lemma sq_sqrt3_complex : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

lemma omega3_mul_inv : omega3 * omega3Inv = 1 := by
  unfold omega3 omega3Inv; ring_nf; rw [Complex.I_sq, sq_sqrt3_complex]; norm_num

lemma omega3_cubed : omega3 ^ 3 = 1 := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hs3 : (↑(Real.sqrt 3) : ℂ) ^ 3 = 3 * ↑(Real.sqrt 3) := by
    calc (↑(Real.sqrt 3) : ℂ) ^ 3 = (↑(Real.sqrt 3) : ℂ) ^ 2 * ↑(Real.sqrt 3) := by ring
      _ = 3 * ↑(Real.sqrt 3) := by rw [sq_sqrt3_complex]
  unfold omega3; ring_nf; rw [hI3, Complex.I_sq, hs3, sq_sqrt3_complex]; ring

lemma omega3_sq_ne_one : omega3 ^ 2 ≠ 1 := by
  have hsq : omega3 ^ 2 = omega3Inv := by
    calc omega3 ^ 2 = omega3 ^ 2 * (omega3 * omega3Inv) := by rw [omega3_mul_inv, mul_one]
      _ = omega3 ^ 3 * omega3Inv := by ring
      _ = omega3Inv := by rw [omega3_cubed, one_mul]
  intro h1; rw [hsq] at h1
  have hre := congrArg Complex.re h1
  unfold omega3Inv at hre; simp at hre; norm_num at hre

/-- Diagonal `ℂ`-linear equivalence on `ℂ³ = (Fin 3 → ℂ)`. -/
def diagEquiv3 (a b : Fin 3 → ℂ) (hab : ∀ i, a i * b i = 1) :
    (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v i := a i * v i
  map_add' u v := by ext i; simp only [Pi.add_apply]; ring
  map_smul' c v := by ext i; simp [mul_left_comm]
  invFun v i := b i * v i
  left_inv v := by ext i; calc b i * (a i * v i) = (a i * b i) * v i := by ring
    _ = v i := by rw [hab i, one_mul]
  right_inv v := by ext i; calc a i * (b i * v i) = (a i * b i) * v i := by ring
    _ = v i := by rw [hab i, one_mul]

lemma diagEquiv3_pow_apply (a b : Fin 3 → ℂ) (hab : ∀ i, a i * b i = 1)
    (n : ℕ) (v : Fin 3 → ℂ) (i : Fin 3) :
    ((diagEquiv3 a b hab) ^ n) v i = (a i) ^ n * v i := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply]
    change a i * (((diagEquiv3 a b hab) ^ n) v i) = (a i) ^ (n + 1) * v i
    rw [ih]; ring

lemma diagEquiv3_end_pow_apply (a b : Fin 3 → ℂ) (hab : ∀ i, a i * b i = 1)
    (n : ℕ) (v : Fin 3 → ℂ) (i : Fin 3) :
    (((diagEquiv3 a b hab).toLinearMap) ^ n) v i = (a i) ^ n * v i := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change a i * ((((diagEquiv3 a b hab).toLinearMap) ^ n) v i) = (a i) ^ (n + 1) * v i
    rw [ih]; ring

/-- Explicit order-6 operator `A = diag(ω, -1, -1)` on `ℂ³`. -/
noncomputable def witnessA : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  diagEquiv3 ![omega3, -1, -1] ![omega3Inv, -1, -1]
    (fun i => by fin_cases i; exact omega3_mul_inv; norm_num; norm_num)

/-- Explicit order-4 operator `B = diag(1, i, -i)` on `ℂ³`. -/
noncomputable def witnessB : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  diagEquiv3 ![1, Complex.I, -Complex.I] ![1, -Complex.I, Complex.I]
    (fun i => by fin_cases i <;> simp)

/-- `GL₃(ℂ)`-equivariant intrinsic fixed-point subspace `J(u) = ker(u - id)`. -/
def witnessJ (u : Module.End ℂ (Fin 3 → ℂ)) : Submodule ℂ (Fin 3 → ℂ) :=
  LinearMap.ker (u - LinearMap.id)

theorem witnessA_pow6 : witnessA ^ 6 = 1 := by
  ext v i; rw [witnessA, diagEquiv3_pow_apply]
  change ![omega3, -1, -1] i ^ 6 * v i = v i
  have h6 : omega3 ^ 6 = 1 := by
    calc omega3 ^ 6 = (omega3 ^ 3) ^ 2 := by ring
      _ = 1 := by rw [omega3_cubed]; norm_num
  fin_cases i; simp [h6]; norm_num; norm_num

theorem witnessB_pow4 : witnessB ^ 4 = 1 := by
  ext v i; rw [witnessB, diagEquiv3_pow_apply]
  change ![1, Complex.I, -Complex.I] i ^ 4 * v i = v i
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hmI4 : (-Complex.I) ^ 4 = 1 := by
    calc (-Complex.I) ^ 4 = Complex.I ^ 4 := by ring
      _ = 1 := hI4
  fin_cases i; norm_num; simp [hI4]; simp [hmI4]

theorem witnessA_cube_eq_witnessB_sq : witnessA ^ 3 = witnessB ^ 2 := by
  ext v i; rw [witnessA, witnessB, diagEquiv3_pow_apply, diagEquiv3_pow_apply]
  fin_cases i; simp [omega3_cubed]; (simp [Complex.I_sq]; ring); (simp [Complex.I_sq]; ring)

/-- Trace of `witnessB` on `ℂ³` equals `1`, satisfying `|tr B| ≤ m₀` for `m₀ = 1`. -/
theorem witnessB_trace_and_bound :
    LinearMap.trace ℂ (Fin 3 → ℂ) witnessB.toLinearMap = (1 : ℂ) ∧
    |(1 : ℤ)| ≤ (1 : ℤ) ∧
    ∃ (c₀ c₁ c₂ c₃ w₁ w₂ : ℕ),
      c₀ + c₁ + c₂ + c₃ + 2 * w₁ + 2 * w₂ = 1 + 2 * 0 + 2 * 1 + 2 * 0 ∧
      (c₀ : ℤ) - c₁ = 1 ∧
      (c₀ : ℤ) + c₁ - c₂ - c₃ + 2 * w₂ - 2 * w₁ = (1 : ℤ) - 2 * 0 + 2 * 1 - 2 * 0 := by
  refine ⟨?_, by norm_num, ?_⟩
  · rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 3)), Matrix.trace]
    simp [Fin.sum_univ_three, witnessB, diagEquiv3]
  · exact dicyclic12_local_gl_transfer_and_global_obstruction.1 1 0 1 0 1 (by norm_num) (by norm_num)

theorem witnessJ_equivariant (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (u : Module.End ℂ (Fin 3 → ℂ)) :
    witnessJ (g.toLinearMap ∘ₗ u ∘ₗ g.symm.toLinearMap) = (witnessJ u).map g.toLinearMap := by
  ext w
  simp only [witnessJ, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hw
    refine ⟨g.symm w, ?_, g.apply_symm_apply w⟩
    exact sub_eq_zero.mpr (g.injective (by rw [sub_eq_zero.mp hw, g.apply_symm_apply]))
  · rintro ⟨v, hv, rfl⟩; simp [sub_eq_zero.mp hv]

theorem witness_satisfies_centralizer_hypotheses :
    (∀ v ∈ witnessJ (witnessA.toLinearMap ^ 3), witnessA v ∈ witnessJ (witnessA.toLinearMap ^ 3)) ∧
    (∃ v ∈ witnessJ (witnessA.toLinearMap ^ 3), (witnessA * witnessA) v ≠ v) ∧
    (∀ v ∈ witnessJ (witnessB.toLinearMap ^ 2), witnessB v = v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [witnessJ, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero] at hv ⊢
    calc (witnessA.toLinearMap ^ 3) (witnessA v)
        = (witnessA.toLinearMap ^ 4) v := by simp [pow_succ, Module.End.mul_apply]
      _ = witnessA ((witnessA.toLinearMap ^ 3) v) := by
          simp [pow_succ, pow_zero, Module.End.mul_apply]
      _ = witnessA v := by rw [hv]
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · simp only [witnessJ, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
      ext i; rw [Pi.sub_apply, Pi.zero_apply, witnessA, diagEquiv3_end_pow_apply]
      fin_cases i; simp [omega3_cubed]; norm_num; norm_num
    · intro h
      have h0 := congrFun h 0
      simp [witnessA, diagEquiv3, LinearEquiv.mul_apply] at h0
      exact omega3_sq_ne_one (by simpa [sq] using h0)
  · intro v hv
    simp only [witnessJ, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero] at hv
    have hv1 : v 1 = 0 := by
      have h1 := congrFun hv 1
      rw [witnessB, diagEquiv3_end_pow_apply] at h1; simp [Complex.I_sq] at h1
      linear_combination -h1 / 2
    have hv2 : v 2 = 0 := by
      have h2 := congrFun hv 2
      rw [witnessB, diagEquiv3_end_pow_apply] at h2; simp [Complex.I_sq] at h2
      linear_combination -h2 / 2
    ext i; fin_cases i <;> simp [witnessB, diagEquiv3, hv1, hv2]

/-- Concrete instantiation of `dicyclic12_local_gl_transfer_and_global_obstruction.2` on `ℂ³`. -/
theorem witness_dicyclic_global_obstruction :
    ¬ ∃ (p q gA gB : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)),
        p ^ 3 = q ^ 2 ∧ q * p * q⁻¹ = p⁻¹ ∧
        p = gA * witnessA * gA⁻¹ ∧ q = gB * witnessB * gB⁻¹ := by
  obtain ⟨hA_inv, hA_nontriv, hB_idle⟩ := witness_satisfies_centralizer_hypotheses
  exact dicyclic12_local_gl_transfer_and_global_obstruction.2
    (Fin 3 → ℂ) witnessJ witnessJ_equivariant witnessA witnessB hA_inv hA_nontriv hB_idle

/-! ## Cartan and Root-Datum Witnesses for `Spin_8`, `PSO_8`, `E_6`, `E_7`, and `E_8` -/

abbrev MarkedUnimodularEquiv (r l : ℕ) (R : Matrix (Fin l) (Fin r) ℤ) (N : ℤ) (d : Fin r → ℤ) :
    Prop :=
  let B : Matrix (Fin (r + 1)) (Fin r) ℤ :=
    Matrix.of fun i j => Fin.cases (-N) (fun i' => if i' = j then 1 else 0) i
  let c : Fin (r + 1) → ℤ := fun i => (Fin.cases (1 : ℤ) (fun _ => 0) i) - (B *ᵥ d) i
  let M_red : Matrix (Fin (l + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of fun a j => Fin.cases (c j) (fun a' => (R * B.transpose) a' j) a
  let M_diag : Matrix (Fin (l + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of fun a j => Fin.cases (Fin.cases (1 : ℤ) (fun _ => 0) j)
      (fun a' => Fin.cases (0 : ℤ) (fun j' => R a' j') j) a
  ∃ U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ, U.det = 1 ∧ M_red * U = M_diag

def cartanSpin8 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2]

def cartanPSO8 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -2, 2, -1; 0, 1, -2, 1; 0, 0, 1, -1; 0, 0, 1, 0]

def d4RootLatticeBasis : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 1; 0, 0, 0, 2]

theorem pso8_gram_eq_cartanSpin8 :
    (cartanPSO8 * d4RootLatticeBasis) * (cartanPSO8 * d4RootLatticeBasis).transpose =
      cartanSpin8 := by decide

def cartanE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 2,  0, -1,  0,  0,  0;  0,  2,  0, -1,  0,  0; -1,  0,  2, -1,  0,  0;
      0, -1, -1,  2, -1,  0;  0,  0,  0, -1,  2, -1;  0,  0,  0,  0, -1,  2]

def cartanE7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0;  0,  2,  0, -1,  0,  0,  0; -1,  0,  2, -1,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0;  0,  0,  0, -1,  2, -1,  0;  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0, -1,  2]

def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0,  0;  0,  2,  0, -1,  0,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0,  0;  0, -1, -1,  2, -1,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0;  0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  2, -1;  0,  0,  0,  0,  0,  0, -1,  2]

theorem spin8_unimodular_witness : MarkedUnimodularEquiv 4 4 cartanSpin8 2 ![6, 10, 6, 6] :=
  universal_marked_presentation_unimodular_equivalence 4 4 cartanSpin8 2 ![6, 10, 6, 6]

theorem pso8_unimodular_witness : MarkedUnimodularEquiv 4 4 cartanPSO8 2 ![3, 4, 2, -1] :=
  universal_marked_presentation_unimodular_equivalence 4 4 cartanPSO8 2 ![3, 4, 2, -1]

theorem e6_unimodular_witness : MarkedUnimodularEquiv 6 6 cartanE6 2 ![16, 22, 30, 42, 30, 16] :=
  universal_marked_presentation_unimodular_equivalence 6 6 cartanE6 2 ![16, 22, 30, 42, 30, 16]

theorem e7_unimodular_witness :
    MarkedUnimodularEquiv 7 7 cartanE7 2 ![34, 49, 66, 96, 75, 52, 27] :=
  universal_marked_presentation_unimodular_equivalence 7 7 cartanE7 2 ![34, 49, 66, 96, 75, 52, 27]

theorem e8_unimodular_witness :
    MarkedUnimodularEquiv 8 8 cartanE8 2 ![92, 136, 182, 270, 220, 168, 114, 58] :=
  universal_marked_presentation_unimodular_equivalence 8 8 cartanE8 2
    ![92, 136, 182, 270, 220, 168, 114, 58]

end SplitReductiveDual.ExceptionalWitnesses
