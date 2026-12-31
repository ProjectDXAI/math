module

public import BorderVP.StrassenLayers

public section

namespace BorderVP

open MvPolynomial
open scoped BigOperators

section StrassenHomogenization

variable {R σ : Type*} [CommRing R]

private theorem homogeneousComponent_mul_range (j : ℕ) (f g : MvPolynomial σ R) :
    homogeneousComponent j (f * g) =
      ∑ u ∈ Finset.range (j + 1), homogeneousComponent u f * homogeneousComponent (j - u) g := by
  classical
  ext m
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
  trans ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
      ∑ u ∈ Finset.range (j + 1),
        (homogeneousComponent u f).coeff x.1 * (homogeneousComponent (j - u) g).coeff x.2
  · by_cases hm : m.degree = j
    · rw [ite_eq_left hm]
      apply Finset.sum_congr rfl
      intro x hx
      have hdeg : x.1.degree + x.2.degree = j := by
        rw [← hm, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]; simp [Finsupp.degree]
      have hmem : x.1.degree ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
      symm
      rw [Finset.sum_eq_single x.1.degree]
      · simp [coeff_homogeneousComponent, show x.2.degree = j - x.1.degree by omega]
      · intro u _ hne
        simp [coeff_homogeneousComponent, Ne.symm hne]
      · intro hnot; exact (hnot hmem).elim
    · rw [ite_eq_right hm]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      have hdeg : x.1.degree + x.2.degree = m.degree := by
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]; simp [Finsupp.degree]
      apply Finset.sum_eq_zero
      intro u hu
      have huj : u ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      simp only [coeff_homogeneousComponent]
      by_cases h1 : x.1.degree = u
      · have h2 : x.2.degree ≠ j - u := by omega
        simp [h1, h2]
      · simp [h1]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    exact (MvPolynomial.coeff_mul (homogeneousComponent u f) (homogeneousComponent (j - u) g) m).symm

private def homRef {k N : ℕ} (table : Fin k → ℕ → Ref R σ N) (r : Ref R σ k) (j : ℕ) :
    Ref R σ N :=
  match r with
  | .const a => if j = 0 then .const a else .const 0
  | .var v => if j = 1 then .var v else .const 0
  | .gate i => table i j

private theorem evalRef_homRef {k : ℕ} (b : Builder R σ) (wires : Fin k → MvPolynomial σ R)
    (table : Fin k → ℕ → Ref R σ b.size) (d : ℕ)
    (htab : ∀ (i : Fin k) (j : ℕ), j ≤ d → b.evalRef (table i j) = homogeneousComponent j (wires i))
    (r : Ref R σ k) (j : ℕ) (hj : j ≤ d) :
    b.evalRef (homRef table r j) =
      homogeneousComponent j (r.read MvPolynomial.C MvPolynomial.X wires) := by
  classical
  cases r with
  | const a =>
    ext m
    rw [coeff_homogeneousComponent]
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hm : m = 0
      · subst hm; simp [homRef, Builder.evalRef, Ref.read]
      · simp [homRef, Builder.evalRef, Ref.read, coeff_C, hm]
    · by_cases hm : m = 0
      · subst hm; simp [homRef, hj0, Builder.evalRef, Ref.read, Ne.symm hj0]
      · simp [homRef, hj0, Builder.evalRef, Ref.read, coeff_C, hm]
  | var v =>
    ext m
    rw [coeff_homogeneousComponent]
    by_cases hj1 : j = 1
    · subst hj1
      by_cases hm : m = Finsupp.single v 1
      · subst hm; simp [homRef, Builder.evalRef, Ref.read, MvPolynomial.X]
      · simp [homRef, Builder.evalRef, Ref.read, MvPolynomial.X, coeff_monomial, hm]
    · by_cases hm : m = Finsupp.single v 1
      · subst hm; simp [homRef, hj1, Builder.evalRef, Ref.read, Ne.symm hj1]
      · simp [homRef, hj1, Builder.evalRef, Ref.read, MvPolynomial.X, coeff_monomial, hm]
  | gate i => exact htab i j hj

private theorem homogenizeProgram (d : ℕ) : ∀ {k : ℕ} (p : Program R σ k),
    ∃ (b : Builder R σ) (table : Fin k → ℕ → Ref R σ b.size),
      b.size ≤ k * (d + 1) ^ 2 ∧
      ∀ (i : Fin k) (j : ℕ), j ≤ d →
        b.evalRef (table i j) = homogeneousComponent j (p.run MvPolynomial.C MvPolynomial.X i)
  | _, .nil => ⟨⟨0, .nil⟩, Fin.elim0, by simp, fun i => i.elim0⟩
  | _, .snoc prev op a b => by
    obtain ⟨bd, tab, hsz, htab⟩ := homogenizeProgram d prev
    let A := homRef tab a
    let B := homRef tab b
    let wires := prev.run MvPolynomial.C MvPolynomial.X
    have hA : ∀ j ≤ d, bd.evalRef (A j) = homogeneousComponent j (a.read C X wires) :=
      fun j hj => evalRef_homRef bd wires tab d htab a j hj
    have hB : ∀ j ≤ d, bd.evalRef (B j) = homogeneousComponent j (b.read C X wires) :=
      fun j hj => evalRef_homRef bd wires tab d htab b j hj
    cases op with
    | add =>
      obtain ⟨bd', slots, hext, hsz', hspec⟩ := buildLinLayer bd .add A B (d + 1)
      refine ⟨bd', Fin.lastCases slots (fun i j => (tab i j).lift hext.le), ?_, ?_⟩
      · have hle : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
        nlinarith
      · intro i j hj
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.lastCases_last, Program.run, BinOp.apply, map_add]
          rw [hspec j (Nat.lt_succ_of_le hj), BinOp.apply, hA j hj, hB j hj]
        · simp only [Fin.lastCases_castSucc, Program.run]
          rw [hext.evalRef, htab i' j hj]
    | sub =>
      obtain ⟨bd', slots, hext, hsz', hspec⟩ := buildLinLayer bd .sub A B (d + 1)
      refine ⟨bd', Fin.lastCases slots (fun i j => (tab i j).lift hext.le), ?_, ?_⟩
      · have hle : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
        nlinarith
      · intro i j hj
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.lastCases_last, Program.run, BinOp.apply, map_sub]
          rw [hspec j (Nat.lt_succ_of_le hj), BinOp.apply, hA j hj, hB j hj]
        · simp only [Fin.lastCases_castSucc, Program.run]
          rw [hext.evalRef, htab i' j hj]
    | mul =>
      obtain ⟨bd', slots, hext, hsz', hspec⟩ := buildMulLayer bd A B (d + 1)
      refine ⟨bd', Fin.lastCases slots (fun i j => (tab i j).lift hext.le), ?_, ?_⟩
      · nlinarith
      · intro i j hj
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.lastCases_last, Program.run, BinOp.apply, homogeneousComponent_mul_range]
          rw [hspec j (Nat.lt_succ_of_le hj)]
          apply Finset.sum_congr rfl
          intro u hu
          have huj : u ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          rw [hA u (huj.trans hj), hB (j - u) ((Nat.sub_le j u).trans hj)]
        · simp only [Fin.lastCases_castSucc, Program.run]
          rw [hext.evalRef, htab i' j hj]

theorem strassen_gate_homogenization_proof {s : ℕ} {p : MvPolynomial σ R}
    (h : Computes s p) (d : ℕ) :
    Computes (s * (d + 1) ^ 2) (MvPolynomial.homogeneousComponent d p) ∧
      (MvPolynomial.homogeneousComponent d p).IsHomogeneous d ∧
      coeffVector d (MvPolynomial.homogeneousComponent d p) = coeffVector d p := by
  refine ⟨?_, MvPolynomial.homogeneousComponent_isHomogeneous d p, ?_⟩
  · obtain ⟨m, hm, c, rfl⟩ := h
    obtain ⟨bd, tab, hsz, htab⟩ := homogenizeProgram d c.program
    refine ⟨bd.size, hsz.trans (Nat.mul_le_mul_right _ hm), ⟨bd.prog, homRef tab c.output d⟩, ?_⟩
    exact evalRef_homRef bd (c.program.run C X) tab d htab c.output d le_rfl
  · funext i
    simp [coeffVector, coeff_homogeneousComponent, i.property]

end StrassenHomogenization

end BorderVP

end
