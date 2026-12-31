module

public import BorderVP.ProjectionTransfer

@[expose] public section

namespace BorderVP

open MvPolynomial
open scoped BigOperators

section CrossMatrix

noncomputable section

variable {K : Type*} [CommRing K]

def crossExp {r : ℕ} (i j : Fin r) : (Fin r ⊕ Fin r) →₀ ℕ :=
  Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1

theorem crossExp_degree {r : ℕ} (i j : Fin r) : (crossExp i j).degree = 2 := by
  simp [crossExp, map_add, Finsupp.degree_single]

def crossMonomial {r : ℕ} (i j : Fin r) : DegreeMonomial (Fin r ⊕ Fin r) 2 :=
  ⟨crossExp i j, crossExp_degree i j⟩

def crossMatrix {r : ℕ} (p : MvPolynomial (Fin r ⊕ Fin r) K) :
    Matrix (Fin r) (Fin r) K :=
  fun i j => p.coeff (crossExp i j)

theorem crossExp_ne_zero {r : ℕ} (i j : Fin r) : crossExp i j ≠ 0 := by
  intro h
  have := congrArg (fun f : (Fin r ⊕ Fin r) →₀ ℕ => f (Sum.inl i)) h
  simp [crossExp] at this

theorem crossExp_ne_single {r : ℕ} (i j : Fin r) (v : Fin r ⊕ Fin r) :
    crossExp i j ≠ Finsupp.single v 1 := by
  intro h
  have hd := congrArg Finsupp.degree h
  rw [crossExp_degree, Finsupp.degree_single] at hd
  omega

theorem crossMatrix_C {r : ℕ} (a : K) :
    crossMatrix (r := r) (MvPolynomial.C a) = 0 := by
  ext i j
  simp [crossMatrix, coeff_C, crossExp_ne_zero i j]

theorem crossMatrix_X {r : ℕ} (v : Fin r ⊕ Fin r) :
    crossMatrix (r := r) (MvPolynomial.X v : MvPolynomial _ K) = 0 := by
  classical
  ext i j
  simp [crossMatrix, MvPolynomial.X, coeff_monomial, crossExp_ne_single i j v]

theorem crossMatrix_add {r : ℕ} (p q : MvPolynomial (Fin r ⊕ Fin r) K) :
    crossMatrix (p + q) = crossMatrix p + crossMatrix q := by
  ext i j; simp [crossMatrix]

theorem crossMatrix_sub {r : ℕ} (p q : MvPolynomial (Fin r ⊕ Fin r) K) :
    crossMatrix (p - q) = crossMatrix p - crossMatrix q := by
  ext i j; simp [crossMatrix]

theorem antidiagonal_crossExp {r : ℕ} (i j : Fin r) :
    Finset.HasAntidiagonal.antidiagonal (crossExp i j) =
      {(0, crossExp i j), (crossExp i j, 0),
        (Finsupp.single (Sum.inl i) 1, Finsupp.single (Sum.inr j) 1),
        (Finsupp.single (Sum.inr j) 1, Finsupp.single (Sum.inl i) 1)} := by
  classical
  ext ⟨a, b⟩
  simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro hab
    have hval : ∀ v, a v + b v = (crossExp i j) v := fun v => congrArg (fun f => f v) hab
    have hother : ∀ v, v ≠ Sum.inl i → v ≠ Sum.inr j → a v = 0 ∧ b v = 0 := by
      intro v h1 h2; have hv := hval v; simp [crossExp, h1.symm, h2.symm] at hv; omega
    have ha1 : a (Sum.inl i) = 0 ∨ a (Sum.inl i) = 1 := by
      have := hval (Sum.inl i); simp [crossExp] at this; omega
    have ha2 : a (Sum.inr j) = 0 ∨ a (Sum.inr j) = 1 := by
      have := hval (Sum.inr j); simp [crossExp] at this; omega
    have mk_b : ∀ t, a = t → a + b = crossExp i j →
        ∀ v, b v = (crossExp i j) v - t v := fun t ht _ v => by have := hval v; rw [ht] at this; omega
    rcases ha1 with ha1 | ha1 <;> rcases ha2 with ha2 | ha2
    · left
      have ha : a = 0 := Finsupp.ext fun v => by
        by_cases h1 : v = Sum.inl i
        · subst h1; exact ha1
        · by_cases h2 : v = Sum.inr j
          · subst h2; exact ha2
          · exact (hother v h1 h2).1
      exact ⟨ha, by simpa [ha] using hab⟩
    · right; right; right
      have ha : a = Finsupp.single (Sum.inr j) 1 := Finsupp.ext fun v => by
        by_cases h1 : v = Sum.inl i
        · subst h1; simp [ha1]
        · by_cases h2 : v = Sum.inr j
          · subst h2; simp [ha2]
          · simp [Ne.symm h2, (hother v h1 h2).1]
      refine ⟨ha, Finsupp.ext fun v => ?_⟩
      rw [mk_b _ ha hab v]
      by_cases h1 : v = Sum.inl i
      · subst h1; simp [crossExp]
      · by_cases h2 : v = Sum.inr j
        · subst h2; simp [crossExp]
        · simp [crossExp, Ne.symm h1, Ne.symm h2]
    · right; right; left
      have ha : a = Finsupp.single (Sum.inl i) 1 := Finsupp.ext fun v => by
        by_cases h1 : v = Sum.inl i
        · subst h1; simp [ha1]
        · by_cases h2 : v = Sum.inr j
          · subst h2; simp [ha2]
          · simp [Ne.symm h1, (hother v h1 h2).1]
      refine ⟨ha, Finsupp.ext fun v => ?_⟩
      rw [mk_b _ ha hab v]
      by_cases h1 : v = Sum.inl i
      · subst h1; simp [crossExp]
      · by_cases h2 : v = Sum.inr j
        · subst h2; simp [crossExp]
        · simp [crossExp, Ne.symm h1, Ne.symm h2]
    · right; left
      have ha : a = crossExp i j := Finsupp.ext fun v => by
        by_cases h1 : v = Sum.inl i
        · subst h1; simp [crossExp, ha1]
        · by_cases h2 : v = Sum.inr j
          · subst h2; simp [crossExp, ha2]
          · simp [crossExp, Ne.symm h1, Ne.symm h2, (hother v h1 h2).1]
      exact ⟨ha, by rw [ha] at hab; exact add_left_cancel (hab.trans (add_zero _).symm)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [crossExp, add_comm]

theorem crossMatrix_mul {r : ℕ} (f g : MvPolynomial (Fin r ⊕ Fin r) K) :
    crossMatrix (f * g) =
      (f.coeff 0) • crossMatrix g + (g.coeff 0) • crossMatrix f +
      Matrix.vecMulVec (fun i => f.coeff (Finsupp.single (Sum.inl i) 1))
        (fun j => g.coeff (Finsupp.single (Sum.inr j) 1)) +
      Matrix.vecMulVec (fun i => g.coeff (Finsupp.single (Sum.inl i) 1))
        (fun j => f.coeff (Finsupp.single (Sum.inr j) 1)) := by
  classical
  ext i j
  simp only [crossMatrix, MvPolynomial.coeff_mul, antidiagonal_crossExp, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  have h01 : (0 : (Fin r ⊕ Fin r) →₀ ℕ) ≠ crossExp i j := (crossExp_ne_zero i j).symm
  have h02 : (0 : (Fin r ⊕ Fin r) →₀ ℕ) ≠ Finsupp.single (Sum.inl i) 1 := by
    intro h; have := congrArg (fun t => t (Sum.inl i)) h; simp at this
  have h03 : (0 : (Fin r ⊕ Fin r) →₀ ℕ) ≠ Finsupp.single (Sum.inr j) 1 := by
    intro h; have := congrArg (fun t => t (Sum.inr j)) h; simp at this
  have h12 : crossExp i j ≠ Finsupp.single (Sum.inl i) 1 := crossExp_ne_single i j _
  have h13 : crossExp i j ≠ Finsupp.single (Sum.inr j) 1 := crossExp_ne_single i j _
  have h23 : Finsupp.single (Sum.inl i) 1 ≠ Finsupp.single (Sum.inr j) 1 := by
    intro h; have := congrArg (fun t => t (Sum.inl i)) h; simp at this
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [h23]
  · simp [h12, h13]
  · simp [h01, h02, h03]

end

end CrossMatrix

end BorderVP

end
