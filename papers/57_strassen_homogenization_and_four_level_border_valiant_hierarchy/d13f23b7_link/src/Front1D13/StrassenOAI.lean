import OAI.Computability.VPVNP.CircuitSize
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Gate-level Strassen homogenization on `OAI.Computability.VPVNP.Circuit`
-/

namespace Front1D13

open OAI.Computability.VPVNP MvPolynomial
open scoped BigOperators

section Layers

variable {R σ : Type*} [CommRing R]

private def refLift {n m : ℕ} (h : n ≤ m) : Ref R σ n → Ref R σ m
  | .var i => .var i
  | .const r => .const r
  | .gate i => .gate ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

private structure Builder (R σ : Type*) where
  size : ℕ
  prog : Program R σ size

private noncomputable def Builder.evalRef (b : Builder R σ) (r : Ref R σ b.size) :
    MvPolynomial σ R :=
  r.read MvPolynomial.C MvPolynomial.X (b.prog.run MvPolynomial.C MvPolynomial.X)

private structure Builder.Extends (b₁ b₂ : Builder R σ) : Prop where
  le : b₁.size ≤ b₂.size
  agree : ∀ i : Fin b₁.size,
    b₂.prog.run MvPolynomial.C MvPolynomial.X ⟨i.val, Nat.lt_of_lt_of_le i.isLt le⟩ =
      b₁.prog.run MvPolynomial.C MvPolynomial.X i

private theorem Builder.Extends.refl (b : Builder R σ) : b.Extends b :=
  ⟨le_rfl, fun _ => Eq.refl _⟩

private theorem Builder.Extends.trans {b₁ b₂ b₃ : Builder R σ}
    (h₁ : b₁.Extends b₂) (h₂ : b₂.Extends b₃) : b₁.Extends b₃ :=
  ⟨h₁.le.trans h₂.le, fun i =>
    (h₂.agree ⟨i.val, Nat.lt_of_lt_of_le i.isLt h₁.le⟩).trans (h₁.agree i)⟩

private theorem Builder.Extends.evalRef {b₁ b₂ : Builder R σ} (h : b₁.Extends b₂)
    (r : Ref R σ b₁.size) : b₂.evalRef (refLift h.le r) = b₁.evalRef r := by
  cases r with
  | var _ | const _ => rfl
  | gate i => exact h.agree i

private def Builder.push (b : Builder R σ) (op : BinOp) (x y : Ref R σ b.size) : Builder R σ :=
  ⟨b.size + 1, .snoc b.prog op x y⟩

private theorem Builder.push_extends (b : Builder R σ) (op : BinOp) (x y : Ref R σ b.size) :
    b.Extends (b.push op x y) := by
  refine ⟨Nat.le_succ _, fun i => ?_⟩
  dsimp only [Builder.push, Program.run]
  exact Fin.lastCases_castSucc i

private theorem Builder.evalRef_push_last (b : Builder R σ) (op : BinOp)
    (x y : Ref R σ b.size) :
    (b.push op x y).evalRef (.gate (Fin.last b.size)) = op.apply (b.evalRef x) (b.evalRef y) := by
  dsimp only [Builder.push, Builder.evalRef, Ref.read, Program.run]
  exact Fin.lastCases_last

private theorem buildConv (b : Builder R σ) (A B : ℕ → Ref R σ b.size) (j k : ℕ) :
    ∃ (b' : Builder R σ) (out : Ref R σ b'.size),
      b.Extends b' ∧ b'.size = b.size + (2 * k + 1) ∧
      b'.evalRef out = ∑ u ∈ Finset.range (k + 1), b.evalRef (A u) * b.evalRef (B (j - u)) := by
  induction k with
  | zero =>
    refine ⟨b.push .mul (A 0) (B j), .gate (Fin.last b.size), b.push_extends _ _ _, rfl, ?_⟩
    simpa [BinOp.apply] using b.evalRef_push_last .mul (A 0) (B j)
  | succ k ih =>
    obtain ⟨b1, acc, hext1, hsize1, heval1⟩ := ih
    let b2 := b1.push .mul (refLift hext1.le (A (k + 1))) (refLift hext1.le (B (j - (k + 1))))
    have h12 : b1.Extends b2 := b1.push_extends _ _ _
    let b3 := b2.push .add (refLift h12.le acc) (.gate (Fin.last b1.size))
    have h23 : b2.Extends b3 := b2.push_extends _ _ _
    refine ⟨b3, .gate (Fin.last b2.size), hext1.trans (h12.trans h23), ?_, ?_⟩
    · change b1.size + 1 + 1 = b.size + (2 * (k + 1) + 1); omega
    · rw [b2.evalRef_push_last, h12.evalRef, heval1, b1.evalRef_push_last,
        hext1.evalRef, hext1.evalRef]
      simp only [BinOp.apply, Finset.sum_range_succ]

private theorem buildMulLayer (b : Builder R σ) (A B : ℕ → Ref R σ b.size) (m : ℕ) :
    ∃ (b' : Builder R σ) (slots : ℕ → Ref R σ b'.size),
      b.Extends b' ∧ b'.size = b.size + m * m ∧
      ∀ j < m, b'.evalRef (slots j) =
        ∑ u ∈ Finset.range (j + 1), b.evalRef (A u) * b.evalRef (B (j - u)) := by
  induction m with
  | zero =>
    exact ⟨b, fun _ => .const 0, Builder.Extends.refl b, by simp,
      fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ m ih =>
    obtain ⟨b1, slots1, hext1, hsize1, hspec1⟩ := ih
    obtain ⟨b2, outm, hext2, hsize2, hspec2⟩ :=
      buildConv b1 (fun u => refLift hext1.le (A u)) (fun u => refLift hext1.le (B u)) m m
    refine ⟨b2, fun j => if j = m then outm else refLift hext2.le (slots1 j),
      hext1.trans hext2, ?_, ?_⟩
    · rw [hsize2, hsize1]; ring
    · intro j hj
      by_cases hjm : j = m
      · subst hjm; simp only [ite_true, hspec2, hext1.evalRef]
      · simp only [hjm, ite_false, hext2.evalRef]
        exact hspec1 j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm)

private theorem buildLinLayer (b : Builder R σ) (op : BinOp)
    (A B : ℕ → Ref R σ b.size) (m : ℕ) :
    ∃ (b' : Builder R σ) (slots : ℕ → Ref R σ b'.size),
      b.Extends b' ∧ b'.size = b.size + m ∧
      ∀ j < m, b'.evalRef (slots j) = op.apply (b.evalRef (A j)) (b.evalRef (B j)) := by
  induction m with
  | zero =>
    exact ⟨b, fun _ => .const 0, Builder.Extends.refl b, by simp,
      fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ m ih =>
    obtain ⟨b1, slots1, hext1, hsize1, hspec1⟩ := ih
    let b2 := b1.push op (refLift hext1.le (A m)) (refLift hext1.le (B m))
    have hext2 : b1.Extends b2 := b1.push_extends _ _ _
    refine ⟨b2, fun j => if j = m then .gate (Fin.last b1.size) else refLift hext2.le (slots1 j),
      hext1.trans hext2, ?_, ?_⟩
    · change b1.size + 1 = b.size + (m + 1); omega
    · intro j hj
      by_cases hjm : j = m
      · subst hjm; simp only [ite_true, b2, b1.evalRef_push_last, hext1.evalRef]
      · simp only [hjm, ite_false, hext2.evalRef]
        exact hspec1 j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm)

private theorem homogeneousComponent_mul_range (j : ℕ) (f g : MvPolynomial σ R) :
    homogeneousComponent j (f * g) =
      ∑ u ∈ Finset.range (j + 1), homogeneousComponent u f * homogeneousComponent (j - u) g := by
  classical
  ext m
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
  trans ∑ x ∈ Finset.antidiagonal m,
      ∑ u ∈ Finset.range (j + 1),
        (homogeneousComponent u f).coeff x.1 * (homogeneousComponent (j - u) g).coeff x.2
  · by_cases hm : m.degree = j
    · rw [ite_eq_left hm]
      apply Finset.sum_congr rfl
      intro x hx
      have hdeg : x.1.degree + x.2.degree = j := by
        rw [← hm, ← Finset.mem_antidiagonal.mp hx]; simp [Finsupp.degree]
      have hmem : x.1.degree ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
      symm
      rw [Finset.sum_eq_single x.1.degree]
      · simp [coeff_homogeneousComponent, show x.2.degree = j - x.1.degree by omega]
      · intro u _ hne; simp [coeff_homogeneousComponent, Ne.symm hne]
      · intro hnot; exact (hnot hmem).elim
    · rw [ite_eq_right hm]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      have hdeg : x.1.degree + x.2.degree = m.degree := by
        rw [← Finset.mem_antidiagonal.mp hx]; simp [Finsupp.degree]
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
      · simp [homRef, Builder.evalRef, Ref.read, coeff_C, Ne.symm hm]
    · by_cases hm : m = 0
      · subst hm; simp [homRef, hj0, Builder.evalRef, Ref.read, Ne.symm hj0]
      · simp [homRef, hj0, Builder.evalRef, Ref.read, coeff_C, Ne.symm hm]
  | var v =>
    ext m
    rw [coeff_homogeneousComponent]
    by_cases hj1 : j = 1
    · subst hj1
      by_cases hm : m = Finsupp.single v 1
      · subst hm; simp [homRef, Builder.evalRef, Ref.read, MvPolynomial.X]
      · simp [homRef, Builder.evalRef, Ref.read, MvPolynomial.X, coeff_monomial, Ne.symm hm]
    · by_cases hm : m = Finsupp.single v 1
      · subst hm; simp [homRef, hj1, Builder.evalRef, Ref.read, Ne.symm hj1]
      · simp [homRef, hj1, Builder.evalRef, Ref.read, MvPolynomial.X, coeff_monomial, Ne.symm hm]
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
      refine ⟨bd', Fin.lastCases slots (fun i j => refLift hext.le (tab i j)), ?_, ?_⟩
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
      refine ⟨bd', Fin.lastCases slots (fun i j => refLift hext.le (tab i j)), ?_, ?_⟩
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
      refine ⟨bd', Fin.lastCases slots (fun i j => refLift hext.le (tab i j)), ?_, ?_⟩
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

/-- Gate-level Strassen homogenization directly on `OAI.Computability.VPVNP.circuitSize`. -/
theorem strassen_circuitSize_homogeneousComponent (p : MvPolynomial σ R) (d : ℕ) :
    circuitSize (MvPolynomial.homogeneousComponent d p) ≤ circuitSize p * (d + 1) ^ 2 := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  obtain ⟨bd, tab, hsz, htab⟩ := homogenizeProgram d c.program
  apply circuitSize_le_iff.mpr
  refine ⟨bd.size, hsz, ⟨bd.prog, homRef tab c.output d⟩, ?_⟩
  exact (evalRef_homRef bd (c.program.run C X) tab d htab c.output d le_rfl).trans
    (congrArg (homogeneousComponent d) hc)

end Layers

end Front1D13
