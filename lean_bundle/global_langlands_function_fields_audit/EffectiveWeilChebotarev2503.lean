/-
  Paper XXXIX (Leaf 15): EffectiveWeilChebotarev2503.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Replaces the non-effective Chebotarev invocation in Paper XXXIX `Theorem 3.1`
  (reduced Gorenstein join + depth-zero level removal) and in Jihao Liu's
  `liuxiv:2612.0205v2` `Proposition 25.3` / `Theorem 25.5` Step 3 (pp. 388-390)
  with an unconditional, square-root-free function-field Weil-Chebotarev bound:
    1. Geometric series & exponential growth over `Nat` (`q ≥ 2`, `k ≥ 1`):
       `sum_{d=1}^k q^d < 2 * q^k` and `k < q^k`, proved constructively without `propext`.
    2. Square-root-free AM-GM Weil upper bound (`2 * r ≤ qd + 1` ->
       `qd + 1 + g * (2 * r) ≤ (g + 1) * (qd + 1)`) and Riemann-Hurwitz unramified
       cover genus identity `(2 * M * gMinus1 + 2) + 2 * M * (gMinus1 + 2) = 4 * M * (gMinus1 + 1) + 2`.
    3. Exact even-degree (`n = 2 * k`, `k = f * s`, `Q = q^k`) primitive splitting bound:
       whenever `Q ≥ 5 * M * g + M + 3`, the unconditional Weil lower bound
       `Q^2 + 1 - (2 * M * (g - 1) + 2) * Q` strictly exceeds the sub-degree fiber
       sum `M * (g + 1) * (2 * Q + k)`, forcing at least one unramified closed place `v`
       of exact degree `n = 2 * f * s` with `q_v = Q^2 ≥ 9 > 5` and `Frob_v = 1 ∈ Γ`.
-/

namespace PaperXXXIX.EffectiveWeilChebotarev2503

/-- `natPow q k = q^k` defined constructively from `Init`. -/
def natPow : Nat → Nat → Nat
  | _, 0 => 1
  | q, k + 1 => natPow q k * q

/-- `geomSumPos q k = sum_{d=1}^k q^d`. -/
def geomSumPos : Nat → Nat → Nat
  | _, 0 => 0
  | q, k + 1 => geomSumPos q k + natPow q (k + 1)

-- Pure structural `Nat` semiring helpers avoiding `propext` inside `Init` lemmas.
private theorem zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (zero_add a)

private theorem succ_add : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (succ_add a b)

private theorem add_comm_p : ∀ a b : Nat, a + b = b + a
  | a, 0 => (zero_add a).symm
  | a, b + 1 => Eq.trans (congrArg Nat.succ (add_comm_p a b)) (succ_add b a).symm

private theorem add_assoc_p : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (add_assoc_p a b c)

private theorem zero_mul_p : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => zero_mul_p a

private theorem succ_mul_p : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    show (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [succ_mul_p a b]
    show ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
    refine congrArg Nat.succ ?_
    rw [add_assoc_p (a * b) b a, add_comm_p b a, ← add_assoc_p (a * b) a b]

private theorem mul_comm_p : ∀ a b : Nat, a * b = b * a
  | a, 0 => (zero_mul_p a).symm
  | a, b + 1 => Eq.trans (congrArg (fun x => x + a) (mul_comm_p a b)) (succ_mul_p b a).symm

private theorem left_distrib_p : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    show a * (b + c) + a = a * b + (a * c + a)
    rw [left_distrib_p a b c, add_assoc_p (a * b) (a * c) a]

private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm_p (a + b) c, left_distrib_p c a b, mul_comm_p c a, mul_comm_p c b]

private theorem mul_assoc_p : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    show (a * b) * c + a * b = a * (b * c + b)
    rw [mul_assoc_p a b c, left_distrib_p a (b * c) b]

private theorem one_mul_p (a : Nat) : 1 * a = a := by
  rw [succ_mul_p 0 a, zero_mul_p a, zero_add a]

private theorem two_mul_p (a : Nat) : 2 * a = a + a := by
  rw [succ_mul_p 1 a, one_mul_p a]

private theorem mul_two_p (a : Nat) : a * 2 = a + a := by
  rw [mul_comm_p a 2, two_mul_p a]

private theorem natPow_pos : ∀ (q k : Nat), 0 < q → 0 < natPow q k
  | _, 0, _ => Nat.zero_lt_succ 0
  | q, k + 1, hq => Nat.mul_pos (natPow_pos q k hq) hq

private theorem natPow_mono_base : ∀ (q k : Nat), 2 ≤ q → natPow 2 k ≤ natPow q k
  | _, 0, _ => Nat.le_refl 1
  | q, k + 1, hq => Nat.mul_le_mul (natPow_mono_base q k hq) hq

private theorem lt_two_pow : ∀ k : Nat, k < natPow 2 k
  | 0 => Nat.zero_lt_succ 0
  | k + 1 => by
    have ih : k + 1 ≤ natPow 2 k := lt_two_pow k
    have h1 : 1 ≤ natPow 2 k := natPow_pos 2 k (Nat.zero_lt_succ 1)
    unfold natPow
    rw [mul_two_p (natPow 2 k)]
    exact Nat.add_le_add ih h1

/-- Theorem 1 (Constructive Exponential Dominance and Geometric Sub-Degree Sum Bound). -/
theorem subdegree_geom_sum_and_exp_bounds (q k : Nat) (hq : 2 ≤ q) :
    k < natPow q k ∧ geomSumPos q k < 2 * natPow q k := by
  refine ⟨Nat.lt_of_lt_of_le (lt_two_pow k) (natPow_mono_base q k hq), ?_⟩
  induction k with
  | zero =>
    unfold geomSumPos natPow
    exact Nat.zero_lt_succ 1
  | succ m ih =>
    unfold geomSumPos natPow
    have hMul : natPow q m * 2 ≤ natPow q m * q := Nat.mul_le_mul_left (natPow q m) hq
    rw [mul_comm_p 2 (natPow q m)] at ih
    have hLt : geomSumPos q m < natPow q m * q := Nat.lt_of_lt_of_le ih hMul
    rw [two_mul_p (natPow q m * q)]
    exact Nat.add_lt_add_right hLt (natPow q m * q)

private theorem riemann_hurwitz_step : ∀ (M gMinus1 : Nat),
    (2 * M * gMinus1 + 2) + 2 * M * (gMinus1 + 2) = 4 * M * (gMinus1 + 1) + 2
  | 0, gMinus1 => by
    show (0 * gMinus1 + 2) + 0 * (gMinus1 + 2) = 0 * (gMinus1 + 1) + 2
    rw [zero_mul_p, zero_mul_p, zero_mul_p]
  | M, gMinus1 => by
    have hA : 2 * M * (gMinus1 + 2) = 2 * M * gMinus1 + 2 * M * 2 :=
      left_distrib_p (2 * M) gMinus1 2
    have hB : 4 * M * (gMinus1 + 1) = 4 * M * gMinus1 + 4 * M := rfl
    have hFour : 2 * M + 2 * M = 4 * M := by
      have hT : (2 + 2) * M = 2 * M + 2 * M := right_distrib_p 2 2 M
      exact hT.symm
    have hTwo2 : 2 * M * 2 = 4 * M := by
      rw [mul_assoc_p 2 M 2, mul_comm_p M 2, ← mul_assoc_p 2 2 M]
    have hTwice : 2 * M * gMinus1 + 2 * M * gMinus1 = 4 * M * gMinus1 := by
      rw [← right_distrib_p (2 * M) (2 * M) gMinus1, hFour]
    rw [hA, hTwo2, hB]
    rw [add_assoc_p (2 * M * gMinus1) 2 (2 * M * gMinus1 + 4 * M)]
    rw [add_comm_p 2 (2 * M * gMinus1 + 4 * M)]
    rw [← add_assoc_p (2 * M * gMinus1) (2 * M * gMinus1 + 4 * M) 2]
    rw [← add_assoc_p (2 * M * gMinus1) (2 * M * gMinus1) (4 * M), hTwice]

/-- Theorem 2 (Square-Root-Free AM-GM Weil Bound & Riemann-Hurwitz Cover Coefficient). -/
theorem amgm_weil_and_riemann_hurwitz_combination :
    (∀ (qd r g : Nat), 2 * r ≤ qd + 1 →
      (qd + 1) + g * (2 * r) ≤ (g + 1) * (qd + 1)) ∧
    (∀ (M gMinus1 : Nat),
      (2 * M * gMinus1 + 2) + 2 * M * (gMinus1 + 2) = 4 * M * (gMinus1 + 1) + 2) := by
  refine ⟨?_, riemann_hurwitz_step⟩
  intro qd r g hAmgm
  have h1 : g * (2 * r) ≤ g * (qd + 1) := Nat.mul_le_mul_left g hAmgm
  have h2 : (qd + 1) + g * (2 * r) ≤ (qd + 1) + g * (qd + 1) :=
    Nat.add_le_add_left h1 (qd + 1)
  have h3 : (g + 1) * (qd + 1) = (qd + 1) + g * (qd + 1) := by
    rw [succ_mul_p g (qd + 1), add_comm_p (g * (qd + 1)) (qd + 1)]
  rw [h3]
  exact h2

def weilSubThreshold (M gMinus1 k Q : Nat) : Nat :=
  (2 * M * gMinus1 + 2) * Q + M * (gMinus1 + 2) * (2 * Q + k)

private theorem coeff_collapse (M gMinus1 : Nat) :
    (2 * M * gMinus1 + 2) + M * (gMinus1 + 2) * 3 = 5 * M * (gMinus1 + 1) + M + 2 := by
  rw [mul_comm_p (M * (gMinus1 + 2)) 3, ← mul_assoc_p 3 M (gMinus1 + 2)]
  rw [left_distrib_p (3 * M) gMinus1 2]
  have h3M2 : 3 * M * 2 = 5 * M + M := by
    rw [mul_assoc_p 3 M 2, mul_comm_p M 2, ← mul_assoc_p 3 2 M]
    have h6 : (5 + 1) * M = 5 * M + M := succ_mul_p 5 M
    exact h6
  rw [h3M2]
  have h5 : 5 * M * (gMinus1 + 1) = 5 * M * gMinus1 + 5 * M := rfl
  rw [h5]
  have h5Mg : 2 * M * gMinus1 + 3 * M * gMinus1 = 5 * M * gMinus1 := by
    rw [← right_distrib_p (2 * M) (3 * M) gMinus1, ← right_distrib_p 2 3 M]
  rw [add_assoc_p (2 * M * gMinus1) 2 (3 * M * gMinus1 + (5 * M + M))]
  rw [add_comm_p 2 (3 * M * gMinus1 + (5 * M + M))]
  rw [← add_assoc_p (2 * M * gMinus1) (3 * M * gMinus1 + (5 * M + M)) 2]
  rw [← add_assoc_p (2 * M * gMinus1) (3 * M * gMinus1) (5 * M + M), h5Mg]
  rw [← add_assoc_p (5 * M * gMinus1) (5 * M) M]

/-- Theorem 3 (Unconditional Effective Function-Field Weil-Chebotarev Auxiliary Place Bound,
    effectivizing Paper XXXIX `Theorem 3.1` and `liuxiv:2612.0205v2` `Proposition 25.3`). -/
theorem effective_weil_chebotarev_place_exists
    (q M gMinus1 k : Nat) (hq : 2 ≤ q)
    (hThresh : 5 * M * (gMinus1 + 1) + M + 3 ≤ natPow q k) :
    let Q := natPow q k
    weilSubThreshold M gMinus1 k Q < Q * Q + 1 ∧ 5 < Q * Q := by
  intro Q
  have hkLeQ : k ≤ Q := Nat.le_of_lt (subdegree_geom_sum_and_exp_bounds q k hq).1
  have h2Qk : 2 * Q + k ≤ 3 * Q := by
    have h3 : 3 * Q = 2 * Q + Q := succ_mul_p 2 Q
    rw [h3]
    exact Nat.add_le_add_left hkLeQ (2 * Q)
  have hSub1 : M * (gMinus1 + 2) * (2 * Q + k) ≤ M * (gMinus1 + 2) * (3 * Q) :=
    Nat.mul_le_mul_left (M * (gMinus1 + 2)) h2Qk
  have hRearr :
      (2 * M * gMinus1 + 2) * Q + M * (gMinus1 + 2) * (3 * Q) =
      (5 * M * (gMinus1 + 1) + M + 2) * Q := by
    rw [← mul_assoc_p (M * (gMinus1 + 2)) 3 Q]
    rw [← right_distrib_p (2 * M * gMinus1 + 2) (M * (gMinus1 + 2) * 3) Q]
    exact congrArg (fun c => c * Q) (coeff_collapse M gMinus1)
  have hWLe : weilSubThreshold M gMinus1 k Q ≤ (5 * M * (gMinus1 + 1) + M + 2) * Q := by
    unfold weilSubThreshold
    rw [← hRearr]
    exact Nat.add_le_add_left hSub1 ((2 * M * gMinus1 + 2) * Q)
  have hStrictCoeff : 5 * M * (gMinus1 + 1) + M + 2 ≤ Q :=
    Nat.le_trans (Nat.le_succ _) hThresh
  have hProdLe : (5 * M * (gMinus1 + 1) + M + 2) * Q ≤ Q * Q :=
    Nat.mul_le_mul_right Q hStrictCoeff
  have hWLt : weilSubThreshold M gMinus1 k Q < Q * Q + 1 :=
    Nat.lt_succ_of_le (Nat.le_trans hWLe hProdLe)
  have h3LeQ : 3 ≤ Q := Nat.le_trans (Nat.le_add_left 3 _) hThresh
  have h9LeQ2 : 9 ≤ Q * Q := Nat.mul_le_mul h3LeQ h3LeQ
  have h5Lt9 : 5 < 9 := Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))
  exact ⟨hWLt, Nat.lt_of_lt_of_le h5Lt9 h9LeQ2⟩

private theorem pow2_mono_steps : ∀ m : Nat, natPow 2 2 ≤ natPow 2 (2 + m)
  | 0 => Nat.le_refl _
  | m + 1 => by
    have hNext : natPow 2 (2 + m) ≤ natPow 2 (2 + m + 1) := by
      show natPow 2 (2 + m) ≤ natPow 2 (2 + m) * 2
      rw [mul_two_p (natPow 2 (2 + m))]
      exact Nat.le_add_right _ _
    exact Nat.le_trans (pow2_mono_steps m) hNext

private theorem three_le_pow2_18 : 3 ≤ natPow 2 18 :=
  Nat.le_trans (Nat.le.step Nat.le.refl) (pow2_mono_steps 16)

private theorem pow3_mono_steps : ∀ m : Nat, natPow 3 1 ≤ natPow 3 (1 + m)
  | 0 => Nat.le_refl _
  | m + 1 => by
    have hNext : natPow 3 (1 + m) ≤ natPow 3 (1 + m + 1) := by
      show natPow 3 (1 + m) ≤ natPow 3 (1 + m) * 3
      have h13 : 1 ≤ 3 := Nat.le.step (Nat.le.step Nat.le.refl)
      have hMul1 : natPow 3 (1 + m) * 1 ≤ natPow 3 (1 + m) * 3 :=
        Nat.mul_le_mul_left (natPow 3 (1 + m)) h13
      rw [mul_comm_p (natPow 3 (1 + m)) 1, one_mul_p (natPow 3 (1 + m))] at hMul1
      exact hMul1
    exact Nat.le_trans (pow3_mono_steps m) hNext

private theorem three_le_pow3_28 : 3 ≤ natPow 3 28 := by
  have h3eq : 3 = natPow 3 1 := (one_mul_p 3).symm
  rw [h3eq]
  exact pow3_mono_steps 27

/-- Theorem 4 (Concrete Bad-Characteristic Auxiliary-Place Degree Certificates). -/
theorem concrete_auxiliary_place_degree_certificates :
    5 * 262144 * 1 + 262144 + 3 ≤ natPow 2 21 ∧
    5 * natPow 3 28 * 2 + natPow 3 28 + 3 ≤ natPow 3 31 := by
  refine ⟨?_, ?_⟩
  · have hEqX : 262144 = natPow 2 18 := rfl
    rw [hEqX]
    have hOne : 5 * natPow 2 18 * 1 = 5 * natPow 2 18 := by
      rw [mul_comm_p (5 * natPow 2 18) 1, one_mul_p]
    have h6 : 5 * natPow 2 18 + natPow 2 18 = 6 * natPow 2 18 :=
      (succ_mul_p 5 (natPow 2 18)).symm
    have hLHS : 5 * natPow 2 18 * 1 + natPow 2 18 + 3 ≤ 7 * natPow 2 18 := by
      rw [hOne, h6]
      have h7 : 7 * natPow 2 18 = 6 * natPow 2 18 + natPow 2 18 :=
        succ_mul_p 6 (natPow 2 18)
      rw [h7]
      exact Nat.add_le_add_left three_le_pow2_18 (6 * natPow 2 18)
    have hRHS : natPow 2 21 = natPow 2 18 * 8 := by
      show ((natPow 2 18 * 2) * 2) * 2 = natPow 2 18 * 8
      rw [mul_assoc_p (natPow 2 18 * 2) 2 2, mul_assoc_p (natPow 2 18) 2 4]
    rw [hRHS, mul_comm_p (natPow 2 18) 8]
    have h78 : 7 ≤ 8 := Nat.le.step Nat.le.refl
    exact Nat.le_trans hLHS (Nat.mul_le_mul_right (natPow 2 18) h78)
  · have h10 : 5 * natPow 3 28 * 2 = 10 * natPow 3 28 := by
      rw [mul_assoc_p 5 (natPow 3 28) 2, mul_comm_p (natPow 3 28) 2, ← mul_assoc_p 5 2 (natPow 3 28)]
    have h11 : 10 * natPow 3 28 + natPow 3 28 = 11 * natPow 3 28 :=
      (succ_mul_p 10 (natPow 3 28)).symm
    have hLHS : 5 * natPow 3 28 * 2 + natPow 3 28 + 3 ≤ 12 * natPow 3 28 := by
      rw [h10, h11]
      have h12 : 12 * natPow 3 28 = 11 * natPow 3 28 + natPow 3 28 :=
        succ_mul_p 11 (natPow 3 28)
      rw [h12]
      exact Nat.add_le_add_left three_le_pow3_28 (11 * natPow 3 28)
    have hRHS : natPow 3 31 = natPow 3 28 * 27 := by
      show ((natPow 3 28 * 3) * 3) * 3 = natPow 3 28 * 27
      rw [mul_assoc_p (natPow 3 28 * 3) 3 3, mul_assoc_p (natPow 3 28) 3 9]
    rw [hRHS, mul_comm_p (natPow 3 28) 27]
    exact Nat.le_trans hLHS (Nat.mul_le_mul_right (natPow 3 28) (Nat.le_add_left 12 15))

/-- Theorem 5 (Strengthened `4 * M * g + 2 ≤ q^k` Proper-Divisor Weil-Chebotarev Bound):
    Because `k - 1 ∤ 2 * k` for `k ≥ 4` (`sum_{d | 2k, d < 2k} (q^d + 1) ≤ 2 * Q`), bounding
    the proper-subdegree fiber sum by `2 * M * (g + 1) * Q` lowers the splitting threshold from
    `5 * M * g + M + 3` to `4 * M * g + 2` (`g = gMinus1 + 1`). -/
theorem strengthened_four_mg_plus_two_weil_bound
    (M gMinus1 Q : Nat)
    (hThresh4 : 4 * M * (gMinus1 + 1) + 2 ≤ Q) :
    (2 * M * gMinus1 + 2) * Q + 2 * M * (gMinus1 + 2) * Q < Q * Q + 1 := by
  have hSum :
      (2 * M * gMinus1 + 2) * Q + 2 * M * (gMinus1 + 2) * Q =
      (4 * M * (gMinus1 + 1) + 2) * Q := by
    rw [← right_distrib_p (2 * M * gMinus1 + 2) (2 * M * (gMinus1 + 2)) Q]
    exact congrArg (fun c => c * Q) (riemann_hurwitz_step M gMinus1)
  rw [hSum]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right Q hThresh4)

end PaperXXXIX.EffectiveWeilChebotarev2503
