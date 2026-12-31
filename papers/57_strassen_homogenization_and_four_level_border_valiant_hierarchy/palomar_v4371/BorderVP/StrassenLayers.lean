module

public import BorderVP.CircuitAlgebra

@[expose] public section

namespace BorderVP

open MvPolynomial
open scoped BigOperators

section StrassenLayers

variable {R σ : Type*} [CommRing R]

def Ref.lift {n m : ℕ} (h : n ≤ m) : Ref R σ n → Ref R σ m
  | .var i => .var i
  | .const r => .const r
  | .gate i => .gate ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

structure Builder (R σ : Type*) where
  size : ℕ
  prog : Program R σ size

noncomputable def Builder.evalRef (b : Builder R σ) (r : Ref R σ b.size) :
    MvPolynomial σ R :=
  r.read MvPolynomial.C MvPolynomial.X (b.prog.run MvPolynomial.C MvPolynomial.X)

structure Builder.Extends (b₁ b₂ : Builder R σ) : Prop where
  le : b₁.size ≤ b₂.size
  agree : ∀ i : Fin b₁.size,
    b₂.prog.run MvPolynomial.C MvPolynomial.X ⟨i.val, Nat.lt_of_lt_of_le i.isLt le⟩ =
      b₁.prog.run MvPolynomial.C MvPolynomial.X i

theorem Builder.Extends.refl (b : Builder R σ) : b.Extends b :=
  ⟨le_rfl, fun _ => Eq.refl _⟩

theorem Builder.Extends.trans {b₁ b₂ b₃ : Builder R σ}
    (h₁ : b₁.Extends b₂) (h₂ : b₂.Extends b₃) : b₁.Extends b₃ :=
  ⟨h₁.le.trans h₂.le, fun i =>
    (h₂.agree ⟨i.val, Nat.lt_of_lt_of_le i.isLt h₁.le⟩).trans (h₁.agree i)⟩

theorem Builder.Extends.evalRef {b₁ b₂ : Builder R σ} (h : b₁.Extends b₂)
    (r : Ref R σ b₁.size) : b₂.evalRef (r.lift h.le) = b₁.evalRef r := by
  cases r with
  | var _ | const _ => rfl
  | gate i => exact h.agree i

def Builder.push (b : Builder R σ) (op : BinOp) (x y : Ref R σ b.size) : Builder R σ :=
  ⟨b.size + 1, .snoc b.prog op x y⟩

theorem Builder.push_extends (b : Builder R σ) (op : BinOp) (x y : Ref R σ b.size) :
    b.Extends (b.push op x y) := by
  refine ⟨Nat.le_succ _, fun i => ?_⟩
  dsimp only [Builder.push, Program.run]
  exact Fin.lastCases_castSucc i

theorem Builder.evalRef_push_last (b : Builder R σ) (op : BinOp)
    (x y : Ref R σ b.size) :
    (b.push op x y).evalRef (.gate (Fin.last b.size)) = op.apply (b.evalRef x) (b.evalRef y) := by
  dsimp only [Builder.push, Builder.evalRef, Ref.read, Program.run]
  exact Fin.lastCases_last

theorem buildConv (b : Builder R σ) (A B : ℕ → Ref R σ b.size) (j k : ℕ) :
    ∃ (b' : Builder R σ) (out : Ref R σ b'.size),
      b.Extends b' ∧ b'.size = b.size + (2 * k + 1) ∧
      b'.evalRef out = ∑ u ∈ Finset.range (k + 1), b.evalRef (A u) * b.evalRef (B (j - u)) := by
  induction k with
  | zero =>
    refine ⟨b.push .mul (A 0) (B j), .gate (Fin.last b.size), b.push_extends _ _ _, rfl, ?_⟩
    simpa [BinOp.apply] using b.evalRef_push_last .mul (A 0) (B j)
  | succ k ih =>
    obtain ⟨b1, acc, hext1, hsize1, heval1⟩ := ih
    let b2 := b1.push .mul ((A (k + 1)).lift hext1.le) ((B (j - (k + 1))).lift hext1.le)
    let prodRef : Ref R σ b2.size := .gate (Fin.last b1.size)
    have h12 : b1.Extends b2 := b1.push_extends _ _ _
    let b3 := b2.push .add (acc.lift h12.le) prodRef
    have h23 : b2.Extends b3 := b2.push_extends _ _ _
    refine ⟨b3, .gate (Fin.last b2.size), hext1.trans (h12.trans h23), ?_, ?_⟩
    · change b1.size + 1 + 1 = b.size + (2 * (k + 1) + 1); omega
    · rw [b2.evalRef_push_last, h12.evalRef, heval1, b1.evalRef_push_last,
        hext1.evalRef, hext1.evalRef]
      simp only [BinOp.apply, Finset.sum_range_succ]

theorem buildMulLayer (b : Builder R σ) (A B : ℕ → Ref R σ b.size) (m : ℕ) :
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
      buildConv b1 (fun u => (A u).lift hext1.le) (fun u => (B u).lift hext1.le) m m
    refine ⟨b2, fun j => if j = m then outm else (slots1 j).lift hext2.le,
      hext1.trans hext2, ?_, ?_⟩
    · rw [hsize2, hsize1]; ring
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        simp only [ite_true, hspec2, hext1.evalRef]
      · simp only [hjm, ite_false, hext2.evalRef]
        exact hspec1 j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm)

theorem buildLinLayer (b : Builder R σ) (op : BinOp)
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
    let b2 := b1.push op ((A m).lift hext1.le) ((B m).lift hext1.le)
    have hext2 : b1.Extends b2 := b1.push_extends _ _ _
    refine ⟨b2, fun j => if j = m then .gate (Fin.last b1.size) else (slots1 j).lift hext2.le,
      hext1.trans hext2, ?_, ?_⟩
    · change b1.size + 1 = b.size + (m + 1); omega
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        simp only [ite_true, b2, b1.evalRef_push_last, hext1.evalRef]
      · simp only [hjm, ite_false, hext2.evalRef]
        exact hspec1 j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm)

end StrassenLayers

end BorderVP

end
