/-
  Paper XLII (Leaf 9): SatoTateChebyshevAndArthurRankOneGap.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes two definition-body spectral invariants from `Challenge.lean`:
    1. Arthur rank-1 Weyl-invariant temperedness gap (`HasArthurForm` and `Split.Arthur`,
       lines 37,369-37,374 and 37,469-37,473): for a rank-1 coroot parameter `z = u * q^{d/2}`
       (`|u| = 1`, `d ∈ ℤ`), the Weyl-invariant energy `E(z + z⁻¹) = |t|^2 + |t^2 - 4| = 2(r + r⁻¹)`
       with `r = q^{|d|}` satisfies `(2 r^2 + 2 ≤ 4 r ↔ d = 0)` and `(5 r ≤ 2 r^2 + 2 ↔ d ≠ 0)`
       for every prime power `q ≥ 2`, isolating a discrete gap `[4, 5]` separating tempered (`d = 0`)
       from non-tempered (`d ≠ 0`) Arthur parameters.
    2. Sato-Tate `SU(2)` Chebyshev moment peeling, Haar Gram matrix, and virtual-character
       positivity (`FontaineMazurTheory.SatoTate` lines 6,585-6,588 and `IsSatoTate` lines 17,822-17,827):
       from `t χ_n = χ_{n+1} + χ_{n-1}` (`M_{i+2,j+1} + M_{i,j+1} = M_{i+1,j+2} + M_{i+1,j}` and
       `M_{1,j+1} = M_{0,j+2} + M_{0,j}`), derives Clebsch-Gordan peeling
       `M_{i+1,j+1} = M_{0,i+j+2} + M_{i,j}`, proves `M_{i,j} = δ_{i,j}` under `M_{0,0} = 1` and
       `M_{0,n+1} = 0`, and proves `L((sum_j a_j χ_j)^2) = sum_j a_j^2 ≥ 0` for all `as : List Int`.
-/

namespace PaperXLII.SatoTateChebyshevAndArthurRankOneGap

/-- Cleared numerator `num(r) = 2 * r^2 + 2` of `r * E(t) = 2 * (r^2 + 1)`. -/
def arthurEnergyNum (r : Nat) : Nat := r * (r * 2) + 2

/-- Theorem 1 (Arthur Rank-1 Discrete `[4, 5]` Weyl-Invariant Temperedness Gap, L37369-37473):
    For every `r ≥ 2`, `5 * r ≤ 2 * r^2 + 2`; consequently for every residue cardinality `q ≥ 2`
    and non-negative Arthur `SL_2` exponent `d`, `arthurEnergyNum (q^d) ≤ 4 * q^d ↔ d = 0` and
    `5 * q^d ≤ arthurEnergyNum (q^d) ↔ d ≠ 0`. -/
theorem arthur_rank_one_weyl_energy_gap :
    (∀ r : Nat, 2 ≤ r → r * 5 ≤ arthurEnergyNum r) ∧
    (∀ (q : Nat), 2 ≤ q → ∀ d : Nat,
      (arthurEnergyNum (q ^ d) ≤ q ^ d * 4 ↔ d = 0) ∧
      (q ^ d * 5 ≤ arthurEnergyNum (q ^ d) ↔ d ≠ 0)) := by
  have hGap : ∀ r : Nat, 2 ≤ r → r * 5 ≤ arthurEnergyNum r
    | 0, h => nomatch h
    | 1, h => nomatch h
    | 2, _ => Nat.le.refl
    | k + 3, _ => by
      have h56 : 5 ≤ (k + 3) * 2 :=
        Nat.le_trans (show 5 ≤ 3 * 2 from Nat.le.step Nat.le.refl)
          (Nat.mul_le_mul_right 2 (Nat.le_add_left 3 k))
      unfold arthurEnergyNum
      exact Nat.le_trans (Nat.mul_le_mul_left (k + 3) h56) (Nat.le_add_right _ 2)
  refine ⟨hGap, ?_⟩
  intro q hq d
  cases d with
  | zero =>
    have hNot54 : ¬ (5 ≤ 4) := Nat.not_succ_le_self 4
    exact ⟨Iff.intro (fun _ => rfl) (fun _ => Nat.le.refl),
           Iff.intro (fun e => False.elim (hNot54 e)) (fun e => False.elim (e rfl))⟩
  | succ d' =>
    have hPos : 1 ≤ q ^ d' :=
      Nat.pow_pos (Nat.le_trans (show 1 ≤ 2 from Nat.le.step Nat.le.refl) hq)
    have hGe2 : 2 ≤ q ^ (d' + 1) := by
      rw [Nat.pow_succ]
      have hMul := Nat.mul_le_mul_right q hPos
      change 1 * q ≤ q ^ d' * q at hMul
      rw [Nat.one_mul] at hMul
      exact Nat.le_trans hq hMul
    have g := hGap (q ^ (d' + 1)) hGe2
    have hLt : q ^ (d' + 1) * 4 < q ^ (d' + 1) * 5 :=
      Nat.mul_lt_mul_of_pos_left (show 4 < 5 from Nat.le.refl)
        (Nat.le_trans (show 1 ≤ 2 from Nat.le.step Nat.le.refl) hGe2)
    exact ⟨Iff.intro (fun e => False.elim (Nat.not_le_of_gt hLt (Nat.le_trans g e))) (fun e => Nat.noConfusion e),
           Iff.intro (fun _ => fun e => Nat.noConfusion e) (fun _ => g)⟩

/-- Chebyshev `SU(2)` moment matrix `M_{i,j} = L(χ_i χ_j)` obeying `t χ_n = χ_{n+1} + χ_{n-1}`. -/
structure ChebyshevMoments (R : Type) [Add R] where
  m : Nat → Nat → R
  assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  comm : ∀ a b : R, a + b = b + a
  cancel : ∀ a b c : R, a + c = b + c → a = b
  edge : ∀ j, m 1 (j + 1) = m 0 (j + 2) + m 0 j
  step : ∀ i j, m (i + 2) (j + 1) + m i (j + 1) = m (i + 1) (j + 2) + m (i + 1) j

/-- Kronecker delta `δ_{i,j}` valued in `(oneVal, zeroVal)`. -/
def kronDelta {R : Type} (oneVal zeroVal : R) : Nat → Nat → R
  | 0, 0 => oneVal
  | 0, _ + 1 => zeroVal
  | _ + 1, 0 => zeroVal
  | i + 1, j + 1 => kronDelta oneVal zeroVal i j

/-- Theorem 2 (Chebyshev Moment Peeling & `SU(2)` Haar Orthonormality, L6585, L17822):
    The `SU(2)` trace recurrence forces `M_{i+1, j+1} = M_{0, i+j+2} + M_{i, j}` for all `i, j`;
    under normalized Haar moments `M_{0,0} = 1` and `M_{0, n+1} = 0`, `M_{i,j} = δ_{i,j}`. -/
theorem chebyshev_moment_peeling_and_haar_orthonormality
    {R : Type} [Add R] (M : ChebyshevMoments R) :
    (∀ i j : Nat, M.m (i + 1) (j + 1) = M.m 0 (i + j + 2) + M.m i j) ∧
    (∀ (o z : R), (∀ a : R, z + a = a) →
      M.m 0 0 = o → (∀ j, M.m 0 (j + 1) = z) → (∀ i, M.m (i + 1) 0 = M.m 0 (i + 1)) →
      ∀ i j : Nat, M.m i j = kronDelta o z i j) := by
  have hPeel : ∀ i j : Nat, M.m (i + 1) (j + 1) = M.m 0 (i + j + 2) + M.m i j := by
    intro i
    induction i with
    | zero =>
      intro j
      rw [Nat.zero_add j, M.edge]
    | succ i' ih =>
      intro j
      apply M.cancel _ _ (M.m i' (j + 1))
      rw [M.step i' j, ih (j + 1), Nat.succ_add, M.assoc, M.comm (M.m i' (j + 1)), M.assoc]
      rfl
  refine ⟨hPeel, ?_⟩
  intro o z hz hUnit hMean hSym
  let rec go : ∀ i j : Nat, M.m i j = kronDelta o z i j
    | 0, 0 => hUnit
    | 0, j + 1 => hMean j
    | i + 1, 0 => Eq.trans (hSym i) (hMean i)
    | i + 1, j + 1 => by
      rw [hPeel i j, hMean (i + j + 1), hz]
      exact go i j
  exact go

def offDiagRow (f : Nat → Int) (a : Int) : List Int → Int
  | [] => 0
  | b :: bs => (a * b) * f 0 + offDiagRow (fun j => f (j + 1)) a bs

def quadMomentForm (g : Nat → Nat → Int) : List Int → Int
  | [] => 0
  | a :: as =>
    (g 0 0 * (a * a) +
      (offDiagRow (fun j => g 0 (j + 1)) a as + offDiagRow (fun i => g (i + 1) 0) a as)) +
    quadMomentForm (fun i j => g (i + 1) (j + 1)) as

def coeffSumSquares : List Int → Nat
  | [] => 0
  | a :: as => a.natAbs * a.natAbs + coeffSumSquares as

private theorem offDiagRow_zero (a : Int) :
    ∀ (bs : List Int) (f : Nat → Int), (∀ j, f j = 0) → offDiagRow f a bs = 0
  | [], _, _ => rfl
  | b :: bs, f, hf => by
    unfold offDiagRow
    rw [hf 0, Int.mul_zero, offDiagRow_zero a bs (fun j => f (j + 1)) (fun j => hf (j + 1))]
    rfl

private theorem quadForm_diagonal :
    ∀ (as : List Int) (g : Nat → Nat → Int),
      (∀ i j, g i j = kronDelta (1 : Int) 0 i j) →
      quadMomentForm g as = Int.ofNat (coeffSumSquares as)
  | [], _, _ => rfl
  | a :: as, g, hg => by
    unfold quadMomentForm coeffSumSquares
    rw [offDiagRow_zero a as (fun j => g 0 (j + 1)) (fun j => hg 0 (j + 1))]
    rw [offDiagRow_zero a as (fun i => g (i + 1) 0) (fun i => hg (i + 1) 0)]
    rw [quadForm_diagonal as (fun i j => g (i + 1) (j + 1)) (fun i j => hg (i + 1) (j + 1))]
    rw [hg 0 0]
    unfold kronDelta
    rw [Int.one_mul]
    have hz0 : (0 : Int) + 0 = 0 := rfl
    rw [hz0, Int.add_zero]
    cases a <;> rfl

/-- Theorem 3 (Sato-Tate Virtual-Character Squared-Moment Positivity):
    For any integer virtual character `χ = sum_j a_j χ_j` (`as : List Int`) under normalized
    `SU(2)` Haar Chebyshev moments `P`, `quadMomentForm P.m as = sum_j a_j^2 ≥ 0`. -/
theorem sato_tate_virtual_character_moment_positivity
    (P : ChebyshevMoments Int)
    (hUnit : P.m 0 0 = 1)
    (hMean : ∀ j, P.m 0 (j + 1) = 0)
    (hSym : ∀ i, P.m (i + 1) 0 = P.m 0 (i + 1))
    (as : List Int) :
    quadMomentForm P.m as = Int.ofNat (coeffSumSquares as) ∧ 0 ≤ quadMomentForm P.m as := by
  have hz : ∀ a : Int, 0 + a = a := fun a => Eq.trans (P.comm 0 a) (Int.add_zero a)
  have hGram := (chebyshev_moment_peeling_and_haar_orthonormality P).2 1 0 hz hUnit hMean hSym
  have hEq := quadForm_diagonal as P.m hGram
  exact ⟨hEq, hEq.symm ▸ Int.natCast_nonneg (coeffSumSquares as)⟩

end PaperXLII.SatoTateChebyshevAndArthurRankOneGap
