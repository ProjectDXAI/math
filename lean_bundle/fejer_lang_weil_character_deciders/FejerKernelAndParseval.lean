/-
Paper LX Standalone Leaf 1: Discrete Fejer Triangle Kernel, Mass Conservation,
and Zero-log-N Parseval Arc Transfer.

Zero explicit imports (implicit Lean 4.37.1 `Init` prelude only), zero `sorry`,
zero `axiom`, zero `native_decide`, literal `[]` axioms across all exported theorems.
-/

namespace PaperLX
namespace FejerKernelAndParseval

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nSubAddCancel : ∀ {a b : Nat}, b <= a -> (a - b) + b = a
  | a, 0, _ => Nat.add_zero a
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, ← Nat.add_assoc, nSubAddCancel (Nat.le_of_succ_le_succ h)]

private theorem nAddSubCancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => exact Nat.sub_zero a
  | succ k ih => rw [← Nat.add_assoc, Nat.succ_sub_succ]; exact ih

private theorem nTwoMul (n : Nat) : 2 * n = n + n := by
  rw [Nat.mul_comm 2 n, Nat.mul_add n 1 1, Nat.mul_one]

/-- Fejer triangle kernel weight `w_M(k) = (1_{[0,M)} * 1_{[0,M)})(k)` for `M >= 1`. -/
def fejerWeight (M k : Nat) : Nat :=
  if Nat.blt k M then k + 1
  else if Nat.blt k (2 * M - 1) then 2 * M - 1 - k
  else 0

def triSum : Nat -> Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

def finSum (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => finSum f n + f n

private theorem ble_true_of_le : ∀ {a b : Nat}, a <= b -> Nat.ble a b = true
  | 0, _, _ => rfl
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | a + 1, b + 1, h => @ble_true_of_le a b (Nat.le_of_succ_le_succ h)

private theorem ble_false_of_gt : ∀ {a b : Nat}, b < a -> Nat.ble a b = false
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => @ble_false_of_gt a b (Nat.lt_of_succ_lt_succ h)

private theorem le_of_ble_true : ∀ {a b : Nat}, Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (@le_of_ble_true a b h)

private theorem gt_of_ble_false : ∀ {a b : Nat}, Nat.ble a b = false -> b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (@gt_of_ble_false a b h)

private theorem finSum_congr {f g : Nat -> Nat} :
    ∀ n : Nat, (∀ k : Nat, k < n -> f k = g k) -> finSum f n = finSum g n
  | 0, _ => rfl
  | n + 1, h => by
      change finSum f n + f n = finSum g n + g n
      rw [finSum_congr n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem two_mul_triSum : ∀ n : Nat, 2 * triSum n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
      change 2 * (triSum n + (n + 1)) = (n + 1) * (n + 2)
      rw [Nat.mul_add, two_mul_triSum n, ← nAddMul n 2 (n + 1), Nat.mul_comm]

/-- Theorem 1 (Uniform Peak Bound `w_M(k) <= M`). -/
theorem fejerWeight_le_M (M k : Nat) : fejerWeight M k <= M := by
  unfold fejerWeight
  cases h1 : Nat.blt k M with
  | true => exact le_of_ble_true h1
  | false =>
      have hkM : M <= k := Nat.le_of_succ_le_succ (gt_of_ble_false h1)
      cases h2 : Nat.blt k (2 * M - 1) with
      | true =>
          change 2 * M - 1 - k <= M
          have hsub : 2 * M - 1 <= M + k := by
            have hle : M + M <= M + k := Nat.add_le_add_left hkM M
            rw [← nTwoMul M] at hle
            exact Nat.le_trans (Nat.sub_le (2 * M) 1) hle
          have h3 := Nat.sub_le_sub_right hsub k
          rw [nAddSubCancel M k] at h3
          exact h3
      | false => exact Nat.zero_le M

/-- Theorem 2 (Exact Support Containment Inside `[0, 2M - 2]`). -/
theorem fejerWeight_support_zero (M k : Nat) (hM : 1 <= M) (hk : 2 * M - 1 <= k) :
    fejerWeight M k = 0 := by
  unfold fejerWeight
  have hMle : M <= 2 * M - 1 := by
    have h2M : 2 * M = M + M := nTwoMul M
    have hge : M + 1 <= M + M := Nat.add_le_add_left hM M
    have hs := Nat.sub_le_sub_right hge 1
    rw [nAddSubCancel M 1, ← h2M] at hs
    exact hs
  have h1 : Nat.blt k M = false := ble_false_of_gt (Nat.lt_succ_of_le (Nat.le_trans hMle hk))
  have h2 : Nat.blt k (2 * M - 1) = false := ble_false_of_gt (Nat.lt_succ_of_le hk)
  rw [h1, h2]
  rfl

private theorem finSum_fejer_prefix (M : Nat) : finSum (fejerWeight M) M = triSum M := by
  have hc : finSum (fejerWeight M) M = finSum (fun k => k + 1) M := by
    apply finSum_congr
    intro k hk
    unfold fejerWeight Nat.blt
    rw [ble_true_of_le hk]
    rfl
  rw [hc]
  clear hc
  induction M with
  | zero => rfl
  | succ m ih =>
      change finSum (fun k => k + 1) m + (m + 1) = triSum m + (m + 1)
      rw [ih]

private theorem finSum_desc : ∀ n : Nat, finSum (fun i => n - i) n = triSum n
  | 0 => rfl
  | n + 1 => by
      have hstep : ∀ m : Nat, m <= n ->
          finSum (fun i => (n + 1) - i) m = finSum (fun i => n - i) m + m := by
        intro m
        induction m with
        | zero => intro _; exact (Nat.add_zero 0).symm
        | succ j ih =>
            intro hj
            change finSum (fun i => (n + 1) - i) j + ((n + 1) - j) =
                   (finSum (fun i => n - i) j + (n - j)) + (j + 1)
            have hjle : j <= n := Nat.le_of_succ_le hj
            have hsub : (n + 1) - j = (n - j) + 1 := by
              have h1 : (n - j) + j = n := nSubAddCancel hjle
              have h2 : ((n - j) + 1) + j = n + 1 := by
                rw [Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc, h1]
              rw [← h2, nAddSubCancel ((n - j) + 1) j]
            rw [ih hjle, hsub, Nat.add_assoc (finSum (fun i => n - i) j) j ((n - j) + 1),
                Nat.add_comm j ((n - j) + 1), Nat.add_assoc (n - j) 1 j,
                Nat.add_comm 1 j, ← Nat.add_assoc (finSum (fun i => n - i) j) (n - j) (j + 1)]
      change finSum (fun i => (n + 1) - i) n + ((n + 1) - n) = triSum n + (n + 1)
      have h1 : (n + 1) - n = 1 := by rw [Nat.add_comm n 1, nAddSubCancel 1 n]
      rw [hstep n (Nat.le_refl n), finSum_desc n, h1, Nat.add_assoc]

private theorem finSum_split (f : Nat -> Nat) (a : Nat) :
    ∀ b : Nat, finSum f (a + b) = finSum f a + finSum (fun i => f (a + i)) b
  | 0 => (Nat.add_zero _).symm
  | b + 1 => by
      change finSum f (a + b) + f (a + b) = finSum f a + (finSum (fun i => f (a + i)) b + f (a + b))
      rw [finSum_split f a b, Nat.add_assoc]

private theorem nAddSubAddRight (a b : Nat) : ∀ c : Nat, (a + c) - (b + c) = a - b
  | 0 => by rw [Nat.add_zero, Nat.add_zero]
  | c + 1 => by
      rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.succ_sub_succ]
      exact nAddSubAddRight a b c

/-- Theorem 3 (Exact Total Fejer Kernel Mass `sum_{k=0}^{2M-2} w_M(k) = M^2`). -/
theorem fejerWeight_total_mass (M : Nat) (hM : 1 <= M) :
    finSum (fejerWeight M) (2 * M - 1) = M * M := by
  have hM1 : (M - 1) + 1 = M := nSubAddCancel hM
  have hsplit : 2 * M - 1 = M + (M - 1) := by
    have h1 : 2 * M = M + (M - 1) + 1 := by
      rw [nTwoMul M, Nat.add_assoc, hM1]
    rw [h1, nAddSubCancel (M + (M - 1)) 1]
  rw [hsplit, finSum_split (fejerWeight M) M (M - 1), finSum_fejer_prefix M]
  have htail : finSum (fun i => fejerWeight M (M + i)) (M - 1) =
      finSum (fun i => (M - 1) - i) (M - 1) := by
    apply finSum_congr
    intro i hi
    unfold fejerWeight
    have h1 : Nat.blt (M + i) M = false := ble_false_of_gt (Nat.lt_succ_of_le (Nat.le_add_right M i))
    have h2 : Nat.blt (M + i) (2 * M - 1) = true := by
      rw [hsplit]
      exact ble_true_of_le (Nat.add_le_add_left hi M)
    rw [h1, h2]
    change (2 * M - 1) - (M + i) = (M - 1) - i
    rw [hsplit, Nat.add_comm M (M - 1), Nat.add_comm M i]
    exact nAddSubAddRight (M - 1) i M
  rw [htail, finSum_desc (M - 1)]
  have ht1 := two_mul_triSum M
  have ht2 := two_mul_triSum (M - 1)
  rw [hM1] at ht2
  have h2sum : 2 * (triSum M + triSum (M - 1)) = 2 * (M * M) := by
    rw [Nat.mul_add, ht1, ht2]
    have hA : M * (M + 1) = M * M + M := by rw [Nat.mul_add M M 1, Nat.mul_one]
    have hB : (M - 1) * M + M = M * M := by
      have htmp : (M - 1) * M + 1 * M = ((M - 1) + 1) * M := (nAddMul (M - 1) 1 M).symm
      rw [Nat.one_mul, hM1] at htmp
      exact htmp
    rw [hA, Nat.add_assoc (M * M) M ((M - 1) * M), Nat.add_comm M ((M - 1) * M), hB, ← nTwoMul (M * M)]
  have h2pos : 0 < 2 := Nat.succ_pos 1
  exact Nat.le_antisymm
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h2sum) h2pos)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h2sum.symm) h2pos)

/-- Theorem 4 (Zero-log-N Parseval Cancellation of Group Order `N`). -/
theorem fejer_parseval_zero_logN_cancel (N M S B : Nat) (hN : 0 < N)
    (hparseval : N * S <= (N * M) * B) :
    S <= M * B := by
  have hassoc : ∀ k : Nat, (N * M) * k = N * (M * k) := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih =>
        change (N * M) * r + N * M = N * (M * r + M)
        rw [ih, Nat.mul_add]
  rw [hassoc B] at hparseval
  exact Nat.le_of_mul_le_mul_left hparseval hN

/-- Theorem 5 (Exact Cyclotomic-Cover Obstruction Bound `M <= B + zA`). -/
theorem fejer_cover_obstruction_bound (M B zA : Nat) (hM : 0 < M)
    (hbound : M * M <= zA * M + M * B) :
    M <= B + zA := by
  have h1 : zA * M + M * B = M * (B + zA) := by
    rw [Nat.mul_comm zA M, Nat.add_comm, ← Nat.mul_add]
  rw [h1] at hbound
  exact Nat.le_of_mul_le_mul_left hbound hM

end FejerKernelAndParseval
end PaperLX
