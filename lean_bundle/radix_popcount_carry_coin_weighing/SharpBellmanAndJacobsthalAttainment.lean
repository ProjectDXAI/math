/-
Paper LXI Standalone Leaf 4: Universal Piecewise-Linear Bellman Upper Bound
for Modular Popcount Variance and Exact Jacobsthal Shift Attainment.

Zero explicit imports (Lean 4.37.1 Init prelude only), zero sorry, zero axiom,
literal [] axiom footprint across all 5 checkers.
-/

namespace PaperLXI
namespace SharpBellmanAndJacobsthalAttainment

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nMulAssoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
      change (a * b) * c + a * b = a * (b * c + b)
      rw [nMulAssoc a b c, Nat.mul_add]

private theorem nSubAddCancel : ∀ {a b : Nat}, b <= a -> (a - b) + b = a
  | a, 0, _ => Nat.add_zero a
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, nSubAddCancel (Nat.le_of_succ_le_succ h)]

private theorem nAddSubCancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => exact Nat.sub_zero a
  | succ k ih => rw [← Nat.add_assoc, Nat.succ_sub_succ]; exact ih

private theorem nAddSubAddLeft : ∀ (c a b : Nat), (c + a) - (c + b) = a - b
  | 0, a, b => by rw [Nat.zero_add, Nat.zero_add]
  | c + 1, a, b => by
      rw [Nat.add_comm (c + 1) a, ← Nat.add_assoc a c 1, Nat.add_comm a c,
          Nat.add_comm (c + 1) b, ← Nat.add_assoc b c 1, Nat.add_comm b c,
          Nat.succ_sub_succ]
      exact nAddSubAddLeft c a b

private theorem nTwoMul (n : Nat) : 2 * n = n + n := by
  rw [Nat.mul_comm 2 n, Nat.mul_add n 1 1, Nat.mul_one]

private theorem ble_true_of_le : ∀ {a b : Nat}, a <= b -> Nat.ble a b = true
  | 0, _, _ => rfl
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | a + 1, b + 1, h => @ble_true_of_le a b (Nat.le_of_succ_le_succ h)

private theorem le_of_ble_true : ∀ {a b : Nat}, Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (@le_of_ble_true a b h)

private theorem gt_of_ble_false : ∀ {a b : Nat}, Nat.ble a b = false -> b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (@gt_of_ble_false a b h)

def lenL {α : Type} : List α -> Nat
  | [] => 0
  | _ :: xs => lenL xs + 1

def walkMoment : List Bool -> Nat -> Nat -> Nat
  | [], _, _ => 0
  | b :: rest, P, S =>
      2 ^ (lenL rest + 1) * cond b (S - P) P +
        walkMoment rest (P + cond b S 0) (2 * S)

def natMin (a b : Nat) : Nat := cond (Nat.ble a b) a b

private theorem natMin_eq_left {a b : Nat} (h : a <= b) : natMin a b = a := by
  unfold natMin; rw [ble_true_of_le h]; rfl

private theorem natMin_eq_right {a b : Nat} (h : b <= a) : natMin a b = b := by
  unfold natMin
  cases h1 : Nat.ble a b with
  | true => exact Nat.le_antisymm (le_of_ble_true h1) h
  | false => rfl

def bellmanG : Nat -> Nat
  | 0 => 0
  | n + 1 => 3 * 2 ^ (n + 1) - bellmanG n

def bellmanB : Nat -> Nat
  | 0 => 0
  | n + 1 => 2 * bellmanB n + 3 * bellmanG (n + 1)

private theorem bellmanG_le : ∀ n : Nat, bellmanG n <= 3 * 2 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => Nat.sub_le (3 * 2 ^ (n + 1)) (bellmanG n)

private theorem bellmanG_sum (n : Nat) : bellmanG (n + 1) + bellmanG n = 3 * 2 ^ (n + 1) := by
  change (3 * 2 ^ (n + 1) - bellmanG n) + bellmanG n = 3 * 2 ^ (n + 1)
  have hle : bellmanG n <= 3 * 2 ^ (n + 1) := by
    rw [Nat.pow_succ 2 n, ← nMulAssoc 3 (2 ^ n) 2, Nat.mul_comm (3 * 2 ^ n) 2, nTwoMul]
    exact Nat.le_trans (bellmanG_le n) (Nat.le_add_right _ _)
  exact nSubAddCancel hle

private theorem nine_pow_split (n X : Nat) :
    9 * (2 ^ (n + 1) * X) = 3 * bellmanG (n + 1) * X + 3 * bellmanG n * X := by
  have hg := bellmanG_sum n
  have h1 : 9 * (2 ^ (n + 1) * X) = (3 * (3 * 2 ^ (n + 1))) * X := by
    rw [← nMulAssoc 9 (2 ^ (n + 1)) X, ← nMulAssoc 3 3 (2 ^ (n + 1))]
  rw [h1, ← hg, Nat.mul_add 3, nAddMul]

/-- Theorem 1 (Universal Piecewise-Linear Bellman Optimal-Control Inequality). -/
theorem walkMoment_bellman_upper : ∀ (ws : List Bool) (P S : Nat),
    P <= S ->
    9 * walkMoment ws P S + 3 * bellmanG (lenL ws) * natMin P (S - P) <= bellmanB (lenL ws) * S
  | [], P, S, _ => by
      change 9 * 0 + 0 * natMin P (S - P) <= 0 * S
      rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | b :: rest, P, S, hPS => by
      let n := lenL rest
      have hB : bellmanB (n + 1) * S = 2 * (bellmanB n * S) + 3 * bellmanG (n + 1) * S := by
        change (2 * bellmanB n + 3 * bellmanG (n + 1)) * S = _
        rw [nAddMul, nMulAssoc 2 (bellmanB n) S]
      cases b with
      | true =>
          have hPS2 : P + S <= 2 * S := by rw [nTwoMul S]; exact Nat.add_le_add_right hPS S
          have ih := walkMoment_bellman_upper rest (P + S) (2 * S) hPS2
          have hsub : 2 * S - (P + S) = S - P := by
            rw [nTwoMul S, Nat.add_comm P S]; exact nAddSubAddLeft S S P
          have hle_min : S - P <= P + S :=
            Nat.le_trans (Nat.sub_le S P) (Nat.le_add_left S P)
          rw [hsub, natMin_eq_right hle_min, ← nMulAssoc (bellmanB n) 2 S,
              Nat.mul_comm (bellmanB n) 2, nMulAssoc 2 (bellmanB n) S] at ih
          have hmin_le : (S - P) + natMin P (S - P) <= S := by
            unfold natMin
            cases h : Nat.ble P (S - P) with
            | true => change (S - P) + P <= S; rw [nSubAddCancel hPS]; exact Nat.le_refl S
            | false =>
                change (S - P) + (S - P) <= S
                have hgt : S - P <= P := Nat.le_of_lt (gt_of_ble_false h)
                have hadd := Nat.add_le_add_left hgt (S - P)
                rw [nSubAddCancel hPS] at hadd; exact hadd
          change 9 * (2 ^ (n + 1) * (S - P) + walkMoment rest (P + S) (2 * S)) +
                 3 * bellmanG (n + 1) * natMin P (S - P) <= bellmanB (n + 1) * S
          rw [Nat.mul_add 9, nine_pow_split n (S - P), hB]
          let G1 := 3 * bellmanG (n + 1)
          let G0 := 3 * bellmanG n
          let W := 9 * walkMoment rest (P + S) (2 * S)
          change ((G1 * (S - P) + G0 * (S - P)) + W) + G1 * natMin P (S - P) <=
                 2 * (bellmanB n * S) + G1 * S
          rw [Nat.add_assoc (G1 * (S - P)) (G0 * (S - P)) W, Nat.add_comm (G0 * (S - P)) W,
              Nat.add_assoc (G1 * (S - P)) (W + G0 * (S - P)) _,
              Nat.add_comm (W + G0 * (S - P)) (G1 * natMin P (S - P)),
              ← Nat.add_assoc (G1 * (S - P)) (G1 * natMin P (S - P)) _,
              ← Nat.mul_add G1 (S - P) (natMin P (S - P)), Nat.add_comm]
          exact Nat.add_le_add ih (Nat.mul_le_mul_left G1 hmin_le)
      | false =>
          have hPS2 : P <= 2 * S := by
            rw [nTwoMul S]; exact Nat.le_trans hPS (Nat.le_add_right S S)
          have ih := walkMoment_bellman_upper rest P (2 * S) hPS2
          have hle_min : P <= 2 * S - P := by
            have h1 : P + P <= S + S := Nat.add_le_add hPS hPS
            rw [← nTwoMul S] at h1
            have h2 := Nat.sub_le_sub_right h1 P
            rw [nAddSubCancel P P] at h2; exact h2
          rw [natMin_eq_left hle_min, ← nMulAssoc (bellmanB n) 2 S,
              Nat.mul_comm (bellmanB n) 2, nMulAssoc 2 (bellmanB n) S] at ih
          have hmin_le : P + natMin P (S - P) <= S := by
            unfold natMin
            cases h : Nat.ble P (S - P) with
            | true =>
                change P + P <= S
                have hadd := Nat.add_le_add_right (le_of_ble_true h) P
                rw [nSubAddCancel hPS] at hadd; exact hadd
            | false =>
                change P + (S - P) <= S
                rw [Nat.add_comm P (S - P), nSubAddCancel hPS]; exact Nat.le_refl S
          change 9 * (2 ^ (n + 1) * P + walkMoment rest P (2 * S)) +
                 3 * bellmanG (n + 1) * natMin P (S - P) <= bellmanB (n + 1) * S
          rw [Nat.mul_add 9, nine_pow_split n P, hB]
          let G1 := 3 * bellmanG (n + 1)
          let G0 := 3 * bellmanG n
          let W := 9 * walkMoment rest P (2 * S)
          change ((G1 * P + G0 * P) + W) + G1 * natMin P (S - P) <=
                 2 * (bellmanB n * S) + G1 * S
          rw [Nat.add_assoc (G1 * P) (G0 * P) W, Nat.add_comm (G0 * P) W,
              Nat.add_assoc (G1 * P) (W + G0 * P) _,
              Nat.add_comm (W + G0 * P) (G1 * natMin P (S - P)),
              ← Nat.add_assoc (G1 * P) (G1 * natMin P (S - P)) _,
              ← Nat.mul_add G1 P (natMin P (S - P)), Nat.add_comm]
          exact Nat.add_le_add ih (Nat.mul_le_mul_left G1 hmin_le)

/-- Theorem 2 (Sharp Universal Walk-Moment Upper Bound 9 * walkMoment(ws, 0, 1) <= B_d). -/
theorem sharp_walkMoment_variance_bound (ws : List Bool) :
    9 * walkMoment ws 0 1 <= bellmanB (lenL ws) := by
  have h := walkMoment_bellman_upper ws 0 1 (Nat.zero_le 1)
  rw [show natMin 0 (1 - 0) = 0 from rfl, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h
  exact h

def jacobsthalAltLSB : Bool -> Nat -> List Bool
  | _, 0 => []
  | b, n + 1 => b :: jacobsthalAltLSB (!b) n

private theorem jacobsthal_len : ∀ (b : Bool) (n : Nat), lenL (jacobsthalAltLSB b n) = n
  | _, 0 => rfl
  | b, n + 1 => congrArg (· + 1) (jacobsthal_len (!b) n)

private theorem walkMoment_jacobsthal_exact : ∀ (n : Nat) (b : Bool) (P S : Nat),
    P <= S ->
    (match b with | true => 2 * P <= S | false => S <= 2 * P) ->
    9 * walkMoment (jacobsthalAltLSB b n) P S + 3 * bellmanG n * natMin P (S - P) = bellmanB n * S
  | 0, _, P, S, _, _ => by
      change 9 * 0 + 0 * natMin P (S - P) = 0 * S
      rw [Nat.zero_mul, Nat.zero_mul]
  | n + 1, b, P, S, hPS, hhalf => by
      have hB : bellmanB (n + 1) * S = 2 * (bellmanB n * S) + 3 * bellmanG (n + 1) * S := by
        change (2 * bellmanB n + 3 * bellmanG (n + 1)) * S = _
        rw [nAddMul, nMulAssoc 2 (bellmanB n) S]
      cases b with
      | true =>
          have hPS2 : P + S <= 2 * S := by rw [nTwoMul S]; exact Nat.add_le_add_right hPS S
          have hh2 : 2 * S <= 2 * (P + S) := by
            rw [Nat.mul_add 2 P S]; exact Nat.le_add_left (2 * S) (2 * P)
          have ih := walkMoment_jacobsthal_exact n false (P + S) (2 * S) hPS2 hh2
          have hsub : 2 * S - (P + S) = S - P := by
            rw [nTwoMul S, Nat.add_comm P S]; exact nAddSubAddLeft S S P
          have hle_min : S - P <= P + S :=
            Nat.le_trans (Nat.sub_le S P) (Nat.le_add_left S P)
          rw [hsub, natMin_eq_right hle_min, ← nMulAssoc (bellmanB n) 2 S,
              Nat.mul_comm (bellmanB n) 2, nMulAssoc 2 (bellmanB n) S] at ih
          have hcur : P <= S - P := by
            have h1 : P + P <= S := by rw [← nTwoMul P]; exact hhalf
            have h2 := Nat.sub_le_sub_right h1 P
            rw [nAddSubCancel P P] at h2; exact h2
          change 9 * (2 ^ (lenL (jacobsthalAltLSB false n) + 1) * (S - P) +
                      walkMoment (jacobsthalAltLSB false n) (P + S) (2 * S)) +
                 3 * bellmanG (n + 1) * natMin P (S - P) = bellmanB (n + 1) * S
          rw [jacobsthal_len, natMin_eq_left hcur, Nat.mul_add 9, nine_pow_split n (S - P), hB]
          let G1 := 3 * bellmanG (n + 1)
          let G0 := 3 * bellmanG n
          let W := 9 * walkMoment (jacobsthalAltLSB false n) (P + S) (2 * S)
          change ((G1 * (S - P) + G0 * (S - P)) + W) + G1 * P = 2 * (bellmanB n * S) + G1 * S
          rw [Nat.add_assoc (G1 * (S - P)) (G0 * (S - P)) W, Nat.add_comm (G0 * (S - P)) W,
              Nat.add_assoc (G1 * (S - P)) (W + G0 * (S - P)) (G1 * P),
              Nat.add_comm (W + G0 * (S - P)) (G1 * P),
              ← Nat.add_assoc (G1 * (S - P)) (G1 * P) _, ← Nat.mul_add G1 (S - P) P,
              nSubAddCancel hPS, Nat.add_comm, ih]
      | false =>
          have hPS2 : P <= 2 * S := by
            rw [nTwoMul S]; exact Nat.le_trans hPS (Nat.le_add_right S S)
          have hh2 : 2 * P <= 2 * S := Nat.mul_le_mul_left 2 hPS
          have ih := walkMoment_jacobsthal_exact n true P (2 * S) hPS2 hh2
          have hle_min : P <= 2 * S - P := by
            have h1 : P + P <= S + S := Nat.add_le_add hPS hPS
            rw [← nTwoMul S] at h1
            have h2 := Nat.sub_le_sub_right h1 P
            rw [nAddSubCancel P P] at h2; exact h2
          rw [natMin_eq_left hle_min, ← nMulAssoc (bellmanB n) 2 S,
              Nat.mul_comm (bellmanB n) 2, nMulAssoc 2 (bellmanB n) S] at ih
          have hcur : S - P <= P := by
            rw [nTwoMul P] at hhalf
            have h2 := Nat.sub_le_sub_right hhalf P
            rw [nAddSubCancel P P] at h2; exact h2
          change 9 * (2 ^ (lenL (jacobsthalAltLSB true n) + 1) * P +
                      walkMoment (jacobsthalAltLSB true n) P (2 * S)) +
                 3 * bellmanG (n + 1) * natMin P (S - P) = bellmanB (n + 1) * S
          rw [jacobsthal_len, natMin_eq_right hcur, Nat.mul_add 9, nine_pow_split n P, hB]
          let G1 := 3 * bellmanG (n + 1)
          let G0 := 3 * bellmanG n
          let W := 9 * walkMoment (jacobsthalAltLSB true n) P (2 * S)
          change ((G1 * P + G0 * P) + W) + G1 * (S - P) = 2 * (bellmanB n * S) + G1 * S
          rw [Nat.add_assoc (G1 * P) (G0 * P) W, Nat.add_comm (G0 * P) W,
              Nat.add_assoc (G1 * P) (W + G0 * P) (G1 * (S - P)),
              Nat.add_comm (W + G0 * P) (G1 * (S - P)),
              ← Nat.add_assoc (G1 * P) (G1 * (S - P)) _, ← Nat.mul_add G1 P (S - P),
              Nat.add_comm P (S - P), nSubAddCancel hPS, Nat.add_comm, ih]

/-- Theorem 3 (Exact Attainment 9 * walkMoment(w*_d, 0, 1) = B_d by Jacobsthal Shift). -/
theorem jacobsthal_attains_bellmanB (d : Nat) :
    lenL (jacobsthalAltLSB true d) = d ∧
    9 * walkMoment (jacobsthalAltLSB true d) 0 1 = bellmanB d := by
  refine ⟨jacobsthal_len true d, ?_⟩
  have h := walkMoment_jacobsthal_exact d true 0 1 (Nat.zero_le 1) (Nat.zero_le 1)
  rw [show natMin 0 (1 - 0) = 0 from rfl, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h
  exact h

end SharpBellmanAndJacobsthalAttainment
end PaperLXI
