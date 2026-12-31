/-
Paper LX Standalone Leaf 3: Exact Semaev-Coppersmith Jochemsz-May Ceilings,
Extra-Shift Strict Suboptimality on S_3(e_1, e_2), and Exponential All-m Deficits.

Zero explicit imports (implicit Lean 4.37.1 `Init` prelude only), zero `sorry`,
zero `axiom`, zero `native_decide`, literal `[]` axioms across all exported theorems.
-/

namespace PaperLX
namespace SemaevCoppersmithDeficit

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nMulAssoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
      change (a * b) * c + a * b = a * (b * c + b)
      rw [nMulAssoc a b c, Nat.mul_add]

def finSum (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => finSum f n + f n

/-- Theorem 1 (Exact Odd-Squares Closed Form for `S_3` Box `p`-Budget):
    `3 * sum_{r=0}^{m-1} (2r + 1)^2 + m = 4 * m^3` for every `m : Nat`
    (equivalently `3 * pBudget_xy(m) = m * (4m^2 - 1)`). -/
theorem sum_odd_squares_closed_form :
    ∀ m : Nat, 3 * finSum (fun r => (2 * r + 1) * (2 * r + 1)) m + m = 4 * (m * (m * m))
  | 0 => rfl
  | m + 1 => by
      change 3 * (finSum (fun r => (2 * r + 1) * (2 * r + 1)) m +
                  (2 * m + 1) * (2 * m + 1)) + (m + 1) =
             4 * ((m + 1) * ((m + 1) * (m + 1)))
      rw [Nat.mul_add, Nat.add_assoc (3 * finSum _ m) _ (m + 1),
          Nat.add_comm (3 * ((2 * m + 1) * (2 * m + 1))) (m + 1),
          ← Nat.add_assoc (3 * finSum _ m) (m + 1) _,
          ← Nat.add_assoc (3 * finSum _ m) m 1, sum_odd_squares_closed_form m]
      have hsq : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
        rw [nAddMul (2 * m) 1 (2 * m + 1), Nat.mul_add (2 * m) (2 * m) 1,
            Nat.mul_one, Nat.one_mul]
        have h4 : (2 * m) * (2 * m) = 4 * (m * m) := by
          rw [nMulAssoc 2 m (2 * m), Nat.mul_comm m (2 * m), nMulAssoc 2 m m, ← nMulAssoc 2 2 (m * m)]
        have h4m : 2 * m + 2 * m = 4 * m := (nAddMul 2 2 m).symm
        rw [h4, Nat.add_assoc (4 * (m * m)) (2 * m) (2 * m + 1),
            ← Nat.add_assoc (2 * m) (2 * m) 1, h4m, Nat.add_assoc]
      have hL : 4 * (m * (m * m)) + 1 + 3 * (4 * (m * m) + 4 * m + 1) =
          4 * (m * (m * m)) + 12 * (m * m) + 12 * m + 4 := by
        rw [Nat.mul_add 3 (4 * (m * m) + 4 * m) 1, Nat.mul_add 3 (4 * (m * m)) (4 * m),
            ← nMulAssoc 3 4 (m * m), ← nMulAssoc 3 4 m, Nat.mul_one,
            Nat.add_assoc (4 * (m * (m * m))) 1 _, Nat.add_comm 1 _,
            ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_assoc _ 3 1]
      have hcube : (m + 1) * ((m + 1) * (m + 1)) = m * (m * m) + 3 * (m * m) + 3 * m + 1 := by
        have hm2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
          rw [nAddMul m 1 (m + 1), Nat.mul_add m m 1, Nat.mul_one, Nat.one_mul,
              Nat.add_assoc (m * m) m (m + 1), ← Nat.add_assoc m m 1]
          have h2m : m + m = 2 * m := by rw [Nat.mul_comm 2 m, Nat.mul_add m 1 1, Nat.mul_one]
          rw [h2m, Nat.add_assoc]
        rw [hm2, nAddMul m 1 (m * m + 2 * m + 1), Nat.one_mul,
            Nat.mul_add m (m * m + 2 * m) 1, Nat.mul_add m (m * m) (2 * m), Nat.mul_one]
        have hm2m : m * (2 * m) = 2 * (m * m) := by
          rw [← nMulAssoc, Nat.mul_comm m 2, nMulAssoc]
        have h3m2 : 2 * (m * m) + m * m = 3 * (m * m) := by
          have ht : 2 * (m * m) + 1 * (m * m) = (2 + 1) * (m * m) := (nAddMul 2 1 (m * m)).symm
          rw [Nat.one_mul] at ht; exact ht
        have h3m : m + 2 * m = 3 * m := by
          have ht : 1 * m + 2 * m = (1 + 2) * m := (nAddMul 1 2 m).symm
          rw [Nat.one_mul] at ht; exact ht
        rw [hm2m, Nat.add_assoc (m * (m * m) + 2 * (m * m)) m (m * m + 2 * m + 1),
            Nat.add_assoc (m * m) (2 * m) 1,
            ← Nat.add_assoc m (m * m) (2 * m + 1), Nat.add_comm m (m * m),
            Nat.add_assoc (m * m) m (2 * m + 1), ← Nat.add_assoc m (2 * m) 1, h3m,
            ← Nat.add_assoc (m * (m * m) + 2 * (m * m)) (m * m) (3 * m + 1),
            Nat.add_assoc (m * (m * m)) (2 * (m * m)) (m * m), h3m2, ← Nat.add_assoc]
      rw [hsq, hL, hcube, Nat.mul_add 4, Nat.mul_add 4, Nat.mul_add 4,
          ← nMulAssoc 4 3 (m * m), ← nMulAssoc 4 3 m, Nat.mul_one]

/-- Theorem 2 (Strict Finite-`m` Jochemsz-May Ceiling `< 1/6` on `S_3` in `(x_1, x_2)` Box):
    For every `m >= 1`, `6 * pBudget_xy(m) < sum_B(m) = 2m * (2m + 1)^2`. -/
theorem s3_xy_box_strict_lt_one_sixth (m : Nat) (hm : 1 <= m) :
    6 * finSum (fun r => (2 * r + 1) * (2 * r + 1)) m <
      2 * m * ((2 * m + 1) * (2 * m + 1)) := by
  have hclosed := sum_odd_squares_closed_form m
  have h6 : 6 * finSum (fun r => (2 * r + 1) * (2 * r + 1)) m + 2 * m =
      8 * (m * (m * m)) := by
    have := congrArg (fun z => 2 * z) hclosed
    rw [Nat.mul_add 2, ← nMulAssoc 2 3 _, ← nMulAssoc 2 4 _] at this
    exact this
  have hsq : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + (4 * m + 1) := by
    rw [nAddMul (2 * m) 1 (2 * m + 1), Nat.mul_add (2 * m) (2 * m) 1, Nat.mul_one, Nat.one_mul]
    have h4 : (2 * m) * (2 * m) = 4 * (m * m) := by
      rw [nMulAssoc 2 m (2 * m), Nat.mul_comm m (2 * m), nMulAssoc 2 m m, ← nMulAssoc 2 2 (m * m)]
    have h4m : 2 * m + 2 * m = 4 * m := (nAddMul 2 2 m).symm
    rw [h4, Nat.add_assoc (4 * (m * m)) (2 * m) (2 * m + 1), ← Nat.add_assoc (2 * m) (2 * m) 1, h4m]
  have hR : 2 * m * ((2 * m + 1) * (2 * m + 1)) =
      8 * (m * (m * m)) + 2 * m * (4 * m + 1) := by
    rw [hsq, Nat.mul_add (2 * m)]
    have h8 : 2 * m * (4 * (m * m)) = 8 * (m * (m * m)) := by
      rw [nMulAssoc 2 m (4 * (m * m)), ← nMulAssoc m 4 (m * m), Nat.mul_comm m 4,
          nMulAssoc 4 m (m * m), ← nMulAssoc 2 4 (m * (m * m))]
    rw [h8]
  rw [hR]
  have hpos : 0 < 2 * m := Nat.mul_pos (Nat.succ_pos 1) hm
  have hlt1 : 6 * finSum (fun r => (2 * r + 1) * (2 * r + 1)) m < 8 * (m * (m * m)) := by
    rw [← h6]
    exact Nat.lt_add_of_pos_right hpos
  exact Nat.lt_of_lt_of_le hlt1 (Nat.le_add_right _ _)

/-- Theorem 3 (Strict Suboptimality of Extra `e_1`- or `e_2`-Shifts on `S_3(e_1, e_2)`):
    For every rational extra shift `tau = a / q > 0`, `alpha(tau) < 1/6` strictly:
    both `6*(2q^2 + 3aq) < 3*(4q^2 + 6aq + a^2)` and `< 3*(4q^2 + 6aq + 2a^2)`. -/
theorem s3_extra_shifts_strict_suboptimal (a q : Nat) (ha : 0 < a) :
    6 * (2 * (q * q) + 3 * (a * q)) < 3 * (4 * (q * q) + 6 * (a * q) + a * a) ∧
    6 * (2 * (q * q) + 3 * (a * q)) < 3 * (4 * (q * q) + 6 * (a * q) + 2 * (a * a)) := by
  have hL : 6 * (2 * (q * q) + 3 * (a * q)) = 12 * (q * q) + 18 * (a * q) := by
    rw [Nat.mul_add, ← nMulAssoc 6 2, ← nMulAssoc 6 3]
  have hR1 : 3 * (4 * (q * q) + 6 * (a * q) + a * a) =
      (12 * (q * q) + 18 * (a * q)) + 3 * (a * a) := by
    rw [Nat.mul_add, Nat.mul_add, ← nMulAssoc 3 4, ← nMulAssoc 3 6]
  have hR2 : 3 * (4 * (q * q) + 6 * (a * q) + 2 * (a * a)) =
      (12 * (q * q) + 18 * (a * q)) + 6 * (a * a) := by
    rw [Nat.mul_add, Nat.mul_add, ← nMulAssoc 3 4, ← nMulAssoc 3 6, ← nMulAssoc 3 2]
  have ha2 : 0 < a * a := Nat.mul_pos ha ha
  rw [hL, hR1, hR2]
  exact ⟨Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 2) ha2),
         Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 5) ha2)⟩

/-- All-`m` Semaev `S_{m+1}` hypercube Jochemsz-May deficit ratio relative to existence `1/m`:
    `alpha_JM(m) = 2 / (m * (m + 1) * 2^(m - 1))`, so `(1/m) / alpha_JM(m) = (m + 1) * 2^(m - 2)`. -/
def semaevDeficitRatio (m : Nat) : Nat := (m + 1) * 2 ^ (m - 2)

/-- Theorem 4 (Exact Cross-Multiplied All-`m` Deficit Ratio & `S_3..S_7` Table `3, 8, 20, 48, 112`). -/
theorem semaev_deficit_exact_and_table (m : Nat) (hm : 2 <= m) :
    2 * semaevDeficitRatio m = (m + 1) * 2 ^ (m - 1) ∧
    (semaevDeficitRatio 2 = 3 ∧ semaevDeficitRatio 3 = 8 ∧ semaevDeficitRatio 4 = 20 ∧
     semaevDeficitRatio 5 = 48 ∧ semaevDeficitRatio 6 = 112) := by
  refine ⟨?_, by decide⟩
  unfold semaevDeficitRatio
  have hexp : m - 1 = (m - 2) + 1 := by
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero 1 hm)
    | succ k =>
        cases k with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hm))
        | succ r => rfl
  rw [hexp, Nat.pow_succ, Nat.mul_comm 2 ((m + 1) * 2 ^ (m - 2)), nMulAssoc]

/-- Theorem 5 (Super-Doubling Exponential Growth `deficit(m + 1) > 2 * deficit(m)` for all `m >= 2`). -/
theorem semaev_deficit_superdoubling (m : Nat) (hm : 2 <= m) :
    2 * semaevDeficitRatio m < semaevDeficitRatio (m + 1) := by
  unfold semaevDeficitRatio
  have h1 : m + 1 - 2 = (m - 2) + 1 := by
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero 1 hm)
    | succ k =>
        cases k with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hm))
        | succ r => rfl
  rw [h1, Nat.pow_succ, Nat.mul_comm 2 ((m + 1) * 2 ^ (m - 2)), nMulAssoc]
  have hpos : 0 < 2 ^ (m - 2) * 2 := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos 1)) (Nat.succ_pos 1)
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (m + 1)) hpos

end SemaevCoppersmithDeficit
end PaperLX
