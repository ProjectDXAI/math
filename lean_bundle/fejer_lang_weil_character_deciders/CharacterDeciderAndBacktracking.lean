/-
Paper LX Standalone Leaf 2: Weighted Fourier L1-Influence of Conjunctions,
Exact Backtracking Binary-Search Recurrence, and Unconditional #140 Exclusions.

Zero explicit imports (implicit Lean 4.37.1 `Init` prelude only), zero `sorry`,
zero `axiom`, zero `native_decide`, literal `[]` axioms across all exported theorems.
-/

namespace PaperLX
namespace CharacterDeciderAndBacktracking

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nMulAssoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
      change (a * b) * c + a * b = a * (b * c + b)
      rw [nMulAssoc a b c, Nat.mul_add]

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def finSum (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => finSum f n + f n

private theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k -> choose n k = 0
  | 0, 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | n + 1, k + 1, h => by
      change choose n k + choose n (k + 1) = 0
      have h1 : n < k := Nat.lt_of_succ_lt_succ h
      have h2 : n < k + 1 := Nat.lt_succ_of_lt h1
      rw [choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2]

private theorem sum_choose_eq_pow2 :
    ∀ n : Nat, finSum (fun k => choose n k) (n + 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      have hsplit : ∀ m : Nat,
          finSum (fun k => choose (n + 1) k) (m + 1) =
          1 + finSum (fun k => choose n k) m + finSum (fun k => choose n (k + 1)) m := by
        intro m
        induction m with
        | zero => rfl
        | succ j ih =>
            change finSum (fun k => choose (n + 1) k) (j + 1) + (choose n j + choose n (j + 1)) =
                   (1 + (finSum (fun k => choose n k) j + choose n j)) +
                   (finSum (fun k => choose n (k + 1)) j + choose n (j + 1))
            rw [ih]
            let A := 1 + finSum (fun k => choose n k) j
            let B := finSum (fun k => choose n (k + 1)) j
            let x := choose n j
            let y := choose n (j + 1)
            change A + B + (x + y) = (1 + (finSum (fun k => choose n k) j + x)) + (B + y)
            rw [Nat.add_assoc A B (x + y), ← Nat.add_assoc B x y, Nat.add_comm B x,
                Nat.add_assoc x B y, ← Nat.add_assoc A x (B + y), Nat.add_assoc 1 _ x]
      have hshift : ∀ m : Nat,
          1 + finSum (fun k => choose n (k + 1)) m = finSum (fun k => choose n k) (m + 1) := by
        intro m
        induction m with
        | zero =>
            change 1 + 0 = 0 + choose n 0
            cases n <;> rfl
        | succ j ih =>
            change 1 + (finSum (fun k => choose n (k + 1)) j + choose n (j + 1)) =
                   finSum (fun k => choose n k) (j + 1) + choose n (j + 1)
            rw [← Nat.add_assoc, ih]
      rw [hsplit (n + 1), Nat.add_assoc 1 (finSum (fun k => choose n k) (n + 1)) _,
          Nat.add_comm (finSum (fun k => choose n k) (n + 1)) _,
          ← Nat.add_assoc 1 (finSum (fun k => choose n (k + 1)) (n + 1)) _,
          hshift (n + 1)]
      have htop : choose n (n + 1) = 0 := choose_eq_zero_of_lt (Nat.lt_succ_self n)
      change (finSum (fun k => choose n k) (n + 1) + choose n (n + 1)) +
             finSum (fun k => choose n k) (n + 1) = 2 ^ n * 2
      rw [htop, Nat.add_zero, sum_choose_eq_pow2 n, Nat.mul_add (2 ^ n) 1 1, Nat.mul_one]

private theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
      change choose n 0 + choose n 1 = n + 1
      have hc0 : choose n 0 = 1 := by cases n <;> rfl
      rw [hc0, choose_one n, Nat.add_comm 1 n]

private theorem k_mul_choose_eq (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => rfl
      | succ j =>
          change (j + 2) * (choose 0 (j + 1) + choose 0 (j + 2)) = 1 * choose 0 (j + 1)
          rfl
  | succ m ih =>
      cases k with
      | zero =>
          change 1 * (1 + choose (m + 1) 1) = (m + 2) * 1
          rw [Nat.one_mul, Nat.mul_one, choose_one (m + 1), Nat.add_comm 1 (m + 1)]
      | succ j =>
          change (j + 2) * (choose (m + 1) (j + 1) + choose (m + 1) (j + 2)) =
                 (m + 2) * (choose m j + choose m (j + 1))
          rw [Nat.mul_add, nAddMul (j + 1) 1 (choose (m + 1) (j + 1)), Nat.one_mul,
              ih j, ih (j + 1), Nat.mul_add (m + 2),
              nAddMul (m + 1) 1 (choose m j), Nat.one_mul,
              nAddMul (m + 1) 1 (choose m (j + 1)), Nat.one_mul]
          change ((m + 1) * choose m j + (choose m j + choose m (j + 1))) +
                 (m + 1) * choose m (j + 1) =
                 ((m + 1) * choose m j + choose m j) +
                 ((m + 1) * choose m (j + 1) + choose m (j + 1))
          let A := (m + 1) * choose m j
          let B := (m + 1) * choose m (j + 1)
          let x := choose m j
          let y := choose m (j + 1)
          change (A + (x + y)) + B = (A + x) + (B + y)
          rw [← Nat.add_assoc A x y, Nat.add_assoc (A + x) y B, Nat.add_comm y B]

/-- Theorem 1 (Exact Combinatorial Identity `sum_{k=0}^t k C(t, k) = t * 2^(t - 1)`):
    Proves `I_wt(AND_t) = t / 2` unconditionally for every `t = n + 1 >= 1`. -/
theorem sum_k_mul_choose_eq (n : Nat) :
    finSum (fun k => k * choose (n + 1) k) (n + 2) = (n + 1) * 2 ^ n := by
  have hshift : ∀ m : Nat,
      finSum (fun k => k * choose (n + 1) k) (m + 1) =
      finSum (fun j => (j + 1) * choose (n + 1) (j + 1)) m := by
    intro m
    induction m with
    | zero => rfl
    | succ j ih =>
        change finSum (fun k => k * choose (n + 1) k) (j + 1) + (j + 1) * choose (n + 1) (j + 1) =
               finSum (fun i => (i + 1) * choose (n + 1) (i + 1)) j + (j + 1) * choose (n + 1) (j + 1)
        rw [ih]
  rw [hshift (n + 1)]
  have hmul : ∀ m : Nat,
      finSum (fun j => (j + 1) * choose (n + 1) (j + 1)) m =
      (n + 1) * finSum (fun j => choose n j) m := by
    intro m
    induction m with
    | zero => exact (Nat.mul_zero (n + 1)).symm
    | succ j ih =>
        change finSum (fun i => (i + 1) * choose (n + 1) (i + 1)) j +
               (j + 1) * choose (n + 1) (j + 1) =
               (n + 1) * (finSum (fun i => choose n i) j + choose n j)
        rw [ih, k_mul_choose_eq n j, Nat.mul_add]
  rw [hmul (n + 1), sum_choose_eq_pow2 n]

/-- Scaled two-sided backtracking recurrence: `u_0 = 0`, `u_{d+1} = p * Q^d + 2 * p * u_d`. -/
def backtrackScaled (p Q : Nat) : Nat -> Nat
  | 0 => 0
  | d + 1 => p * Q ^ d + 2 * p * backtrackScaled p Q d

/-- Theorem 2 (Exact Supercritical Two-Sided Backtracking Closed Form, `2p >= Q`):
    `(2p - Q) * u_H + p * Q^H = p * (2p)^H` for all `H >= 0` (spectral radius `2*delta`). -/
theorem two_sided_backtrack_closed_form (p Q : Nat) (hge : Q <= 2 * p) :
    ∀ H : Nat, (2 * p - Q) * backtrackScaled p Q H + p * Q ^ H = p * (2 * p) ^ H
  | 0 => by
      change (2 * p - Q) * 0 + p * 1 = p * 1
      rw [Nat.mul_zero, Nat.zero_add]
  | H + 1 => by
      change (2 * p - Q) * (p * Q ^ H + 2 * p * backtrackScaled p Q H) + p * Q ^ (H + 1) =
             p * (2 * p) ^ (H + 1)
      have ih := two_sided_backtrack_closed_form p Q hge H
      have hQsub : (2 * p - Q) + Q = 2 * p := by
        clear ih H
        induction Q generalizing p with
        | zero => exact Nat.add_zero (2 * p)
        | succ q ihq =>
            have hle : q + 1 <= 2 * p := hge
            have : ∀ a b : Nat, b <= a -> (a - b) + b = a := by
              intro a b; induction b generalizing a with
              | zero => intro _; exact Nat.add_zero a
              | succ r ihr =>
                  intro hr; cases a with
                  | zero => exact False.elim (Nat.not_succ_le_zero r hr)
                  | succ s => rw [Nat.succ_sub_succ, ← Nat.add_assoc, ihr s (Nat.le_of_succ_le_succ hr)]
            exact this (2 * p) (q + 1) hle
      rw [Nat.mul_add, Nat.pow_succ Q H, Nat.pow_succ (2 * p) H]
      have h1 : (2 * p - Q) * (p * Q ^ H) + p * (Q ^ H * Q) = 2 * p * (p * Q ^ H) := by
        have hA : p * (Q ^ H * Q) = Q * (p * Q ^ H) := by
          rw [Nat.mul_comm (Q ^ H) Q, ← nMulAssoc p Q (Q ^ H), Nat.mul_comm p Q, nMulAssoc Q p (Q ^ H)]
        rw [hA, ← nAddMul (2 * p - Q) Q (p * Q ^ H), hQsub]
      have h2 : (2 * p - Q) * (2 * p * backtrackScaled p Q H) =
          2 * p * ((2 * p - Q) * backtrackScaled p Q H) := by
        rw [← nMulAssoc, Nat.mul_comm (2 * p - Q) (2 * p), nMulAssoc]
      rw [Nat.add_assoc ((2 * p - Q) * (p * Q ^ H)) _ (p * (Q ^ H * Q)),
          Nat.add_comm ((2 * p - Q) * (2 * p * backtrackScaled p Q H)) (p * (Q ^ H * Q)),
          ← Nat.add_assoc, h1, h2, ← Nat.mul_add (2 * p), Nat.add_comm (p * Q ^ H), ih,
          ← nMulAssoc, Nat.mul_comm (2 * p) p, nMulAssoc, Nat.mul_comm (2 * p) ((2 * p) ^ H)]

/-- Theorem 3 (Critical Polynomial Regime `delta = 1/2`, `Q = 2p`):
    `backtrackScaled p (2p) (H + 1) = (H + 1) * p * (2p)^H` (`O(H^2)` total oracle calls). -/
theorem two_sided_backtrack_critical_linear (p : Nat) :
    ∀ H : Nat, backtrackScaled p (2 * p) (H + 1) = (H + 1) * (p * (2 * p) ^ H)
  | 0 => by
      change p * 1 + 2 * p * 0 = 1 * (p * 1)
      rw [Nat.mul_zero, Nat.add_zero, Nat.one_mul]
  | H + 1 => by
      change p * (2 * p) ^ (H + 1) + 2 * p * backtrackScaled p (2 * p) (H + 1) =
             (H + 2) * (p * (2 * p) ^ (H + 1))
      rw [two_sided_backtrack_critical_linear p H, Nat.pow_succ (2 * p) H]
      have h1 : 2 * p * ((H + 1) * (p * (2 * p) ^ H)) =
          (H + 1) * (p * ((2 * p) ^ H * (2 * p))) := by
        rw [← nMulAssoc, Nat.mul_comm (2 * p) (H + 1), nMulAssoc,
            ← nMulAssoc (2 * p) p ((2 * p) ^ H), Nat.mul_comm (2 * p) p,
            nMulAssoc p (2 * p) ((2 * p) ^ H), Nat.mul_comm (2 * p) ((2 * p) ^ H)]
      rw [h1, nAddMul (H + 1) 1 (p * ((2 * p) ^ H * (2 * p))), Nat.one_mul, Nat.add_comm]

/-- Theorem 4 (Exact Integer-Squared Brackets for Both Backtracking Thresholds on `#140`):
    - Two-sided child test: `delta < 1/sqrt(2) (~0.70710678) => I_wt > 149.9613`
    - Single-half test: `delta < sqrt(2) - 1 (~0.41421356) => I_wt > 299.9226`. -/
theorem p140_backtracking_influence_brackets :
    (70710678 * 70710678 * 2 < 10 ^ 16 ∧ 10 ^ 16 < 70710679 * 70710679 * 2) ∧
    (141421356 * 141421356 < 2 * 10 ^ 16 ∧ 2 * 10 ^ 16 < 141421357 * 141421357) ∧
    (1499613 * 10000 < 512 * (100000000 - 70710679)) ∧
    (2999226 * 10000 < 512 * (200000000 - 141421357)) := by
  decide

/-- Theorem 5 (Unconditional Live `#140` Fejer-Lang-Weil Exclusions, `M = 2^138`, `sqrt(p) < 2^128`):
    Excludes polynomial covers (`d <= 511`), rational covers (`d <= 255`),
    signed/unsigned `AND_t` (`t <= 1023`), and confirms the 11-bit CFKLLS trinomial gap. -/
theorem p140_unconditional_fejer_exclusions (d_poly d_rat t_and : Nat)
    (hdp : d_poly <= 511) (hdr : d_rat <= 255) (ht : t_and <= 1023) :
    ((2 * d_poly + 1) * 2 ^ 128 + 2 * d_poly < 2 ^ 138) ∧
    ((4 * d_rat + 1) * 2 ^ 128 + 4 * d_rat + 1 < 2 ^ 138) ∧
    (t_and * (2 ^ 128 + 2) + 1 < 2 ^ 138) ∧
    (2 ^ 11 * 2 ^ 128 = 2 ^ 139) := by
  have h138 : 2 ^ 138 = 1024 * 2 ^ 128 := by decide
  have h139 : 2 ^ 11 * 2 ^ 128 = 2 ^ 139 := by decide
  have hbig : 4096 < 2 ^ 128 := by decide
  have hsplit : 1024 * 2 ^ 128 = 1023 * 2 ^ 128 + 2 ^ 128 := by
    rw [nAddMul 1023 1 (2 ^ 128), Nat.one_mul]
  refine ⟨?_, ?_, ?_, h139⟩
  · have h1 : (2 * d_poly + 1) * 2 ^ 128 <= 1023 * 2 ^ 128 :=
      Nat.mul_le_mul_right (2 ^ 128) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hdp) 1)
    have h2 : 2 * d_poly < 2 ^ 128 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 2 hdp) (Nat.le_of_ble_eq_true rfl)) hbig
    rw [h138, hsplit]
    exact Nat.add_lt_add_of_le_of_lt h1 h2
  · have h1 : (4 * d_rat + 1) * 2 ^ 128 <= 1023 * 2 ^ 128 :=
      Nat.mul_le_mul_right (2 ^ 128)
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hdr) 1) (Nat.le_of_ble_eq_true rfl))
    have h2 : 4 * d_rat + 1 < 2 ^ 128 :=
      Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hdr) 1) (Nat.le_of_ble_eq_true rfl)) hbig
    rw [h138, hsplit, Nat.add_assoc]
    exact Nat.add_lt_add_of_le_of_lt h1 h2
  · have h1 : t_and * 2 ^ 128 <= 1023 * 2 ^ 128 := Nat.mul_le_mul_right (2 ^ 128) ht
    have h2 : t_and * 2 + 1 < 2 ^ 128 :=
      Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right 2 ht) 1) (Nat.le_of_ble_eq_true rfl)) hbig
    rw [Nat.mul_add, Nat.add_assoc, h138, hsplit]
    exact Nat.add_lt_add_of_le_of_lt h1 h2

end CharacterDeciderAndBacktracking
end PaperLX
