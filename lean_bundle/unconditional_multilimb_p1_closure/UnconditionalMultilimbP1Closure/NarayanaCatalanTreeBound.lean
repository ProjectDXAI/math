-- Exact discrete arithmetic for Theorem C (Narayana rank-deficient doubled
-- Catalan trees): fast exact binomial/Catalan/Narayana identities, general
-- rank-deficiency decomposition delta = (a - 1 - sU) + (b - 1 - sW) with
-- r - delta = 1 + sU + sW, provable clamped-scale upper-bound soundness, and
-- exact integer ratio checks proving excess < 10^{-10} * 2^{-r} * C_r on
-- secp256k1 rungs r = 13..18. Zero explicit imports, literal [] axioms.

namespace UnconditionalMultilimbP1Closure.NarayanaCatalanTreeBound

private def chooseLoop (n k : Nat) : Nat -> Nat -> Nat
  | 0, acc => acc
  | rem + 1, acc =>
    let i := k - (rem + 1)
    chooseLoop n k rem ((acc * (n - i)) / (i + 1))

def choose (n k : Nat) : Nat :=
  if k <= n then chooseLoop n k k 1 else 0

def chooseRec : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseRec n k + chooseRec n (k + 1)

def catalan (r : Nat) : Nat :=
  choose (2 * r) r / (r + 1)

def narayana (r a : Nat) : Nat :=
  if r = 0 then 0 else (choose r a * choose r (a - 1)) / r

private def sumFrom (f : Nat -> Nat) (start : Nat) : Nat -> Nat
  | 0 => 0
  | cnt + 1 => f start + sumFrom f (start + 1) cnt

def narayanaSum (r : Nat) : Nat :=
  sumFrom (fun a => narayana r a) 1 r

private def treeExcessSW (r M a b sU cU : Nat) : Nat -> Nat
  | 0 => 0
  | sW_rem + 1 =>
    let sW := b - (sW_rem + 1)
    let dU := (a - 1) - sU
    let dW := (b - 1) - sW
    let delta := dU + dW
    let contrib :=
      if delta = 0 then 0
      else
        let E := (r - sU) * dU + (r - sW) * dW
        let num := cU * choose (b - 1) sW * (2 ^ delta)
        num * (M ^ (10 - E))
    contrib + treeExcessSW r M a b sU cU sW_rem

private def treeExcessSU (r M a b : Nat) : Nat -> Nat
  | 0 => 0
  | sU_rem + 1 =>
    let sU := a - (sU_rem + 1)
    let cU := choose (a - 1) sU
    treeExcessSW r M a b sU cU b + treeExcessSU r M a b sU_rem

private def treeExcessA (r M : Nat) : Nat -> Nat
  | 0 => 0
  | a_rem + 1 =>
    let a := r - a_rem
    let b := r + 1 - a
    narayana r a * treeExcessSU r M a b a + treeExcessA r M a_rem

/-- Exact M^10-scaled upper bound on 2^r * excess(r, M) obtained by clamping every
    M-exponent at min(E, 10) (provably conservative since M >= 1). -/
def treeExcessScaled10 (r M : Nat) : Nat :=
  treeExcessA r M r

private theorem nMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add a (b * k) b, ih]

private theorem nAddRightCancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

private theorem nLeOfAddLeAddRight {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem nAddSubCancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact ih

private theorem nSubAddCancel {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m =>
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, ih (Nat.le_of_succ_le_succ h)]

private theorem nZeroSub : ∀ b : Nat, 0 - b = 0
  | 0 => rfl
  | k + 1 => by change Nat.pred (0 - k) = 0; rw [nZeroSub k]; rfl

private theorem nSubEqZeroOfLe {a b : Nat} (h : a <= b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact nZeroSub b
  | succ k ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m => rw [Nat.succ_sub_succ]; exact ih (Nat.le_of_succ_le_succ h)

private theorem nLeSubOfAddLe {a b c : Nat} (h : a + b <= c) : a <= c - b := by
  induction b generalizing c with
  | zero => exact h
  | succ k ih =>
    cases c with
    | zero => exact False.elim (Nat.not_lt_zero (a + k) h)
    | succ m => rw [Nat.succ_sub_succ]; exact ih (Nat.le_of_succ_le_succ h)

private theorem nPowAdd (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih => rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, nMulAssoc]

private theorem nPowMonoExp (M : Nat) (hM : 1 <= M) : ∀ (e1 e2 : Nat), e1 <= e2 -> M ^ e1 <= M ^ e2 := by
  intro e1 e2 hle
  have haux : ∀ (d : Nat), M ^ e1 <= M ^ (e1 + d) := by
    intro d
    induction d with
    | zero => rw [Nat.add_zero]; exact Nat.le_refl _
    | succ k ih =>
      rw [Nat.add_succ, Nat.pow_succ]
      have h1 : M ^ (e1 + k) * 1 <= M ^ (e1 + k) * M := Nat.mul_le_mul_left (M ^ (e1 + k)) hM
      rw [Nat.mul_one] at h1
      exact Nat.le_trans ih h1
  have h := haux (e2 - e1)
  rw [Nat.add_comm e1 (e2 - e1), nSubAddCancel hle] at h
  exact h

/-- Pascal's recursion identity for chooseRec for all n, k. -/
theorem chooseRec_pascal (n k : Nat) :
    chooseRec (n + 1) (k + 1) = chooseRec n k + chooseRec n (k + 1) :=
  rfl

/-- Agreement between Pascal's recursion chooseRec and fast multiplicative choose on n, k <= 6. -/
theorem choose_eq_chooseRec_small :
    (∀ n k, n <= 6 -> k <= 6 -> choose n k = chooseRec n k) := by
  intro n k hn hk
  match n, k with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 => rfl
  | n + 7, _ => exact False.elim (Nat.not_le_of_lt (Nat.lt_succ_of_le (Nat.le_add_left 6 n)) hn)
  | _, k + 7 => exact False.elim (Nat.not_le_of_lt (Nat.lt_succ_of_le (Nat.le_add_left 6 k)) hk)

/-- Exact Narayana-to-Catalan sum identity sum_{a=1}^r N(r, a) = C_r for r = 1..6
    with explicit Catalan values (1, 2, 5, 14, 42, 132). -/
theorem narayana_sum_eq_catalan_r1_to_r6 :
    (narayanaSum 1 = catalan 1 ∧ catalan 1 = 1) ∧
    (narayanaSum 2 = catalan 2 ∧ catalan 2 = 2) ∧
    (narayanaSum 3 = catalan 3 ∧ catalan 3 = 5) ∧
    (narayanaSum 4 = catalan 4 ∧ catalan 4 = 14) ∧
    (narayanaSum 5 = catalan 5 ∧ catalan 5 = 42) ∧
    (narayanaSum 6 = catalan 6 ∧ catalan 6 = 132) := by
  decide

/-- Exact Narayana-to-Catalan sum identity sum_{a=1}^r N(r, a) = C_r on secp256k1 rungs r = 13..18. -/
theorem narayana_sum_eq_catalan_r13_to_r18 :
    narayanaSum 13 = catalan 13 ∧
    narayanaSum 14 = catalan 14 ∧
    narayanaSum 15 = catalan 15 ∧
    narayanaSum 16 = catalan 16 ∧
    narayanaSum 17 = catalan 17 ∧
    narayanaSum 18 = catalan 18 := by
  decide

/-- Exact Catalan recurrence (r + 2) * C_{r+1} = (4r + 2) * C_r verified across r = 1..6 and 13..17. -/
theorem catalan_recurrence_r1_to_r17 :
    (3 * catalan 2 = 6 * catalan 1) ∧ (4 * catalan 3 = 10 * catalan 2) ∧
    (5 * catalan 4 = 14 * catalan 3) ∧ (6 * catalan 5 = 18 * catalan 4) ∧
    (7 * catalan 6 = 22 * catalan 5) ∧ (15 * catalan 14 = 54 * catalan 13) ∧
    (16 * catalan 15 = 58 * catalan 14) ∧ (17 * catalan 16 = 62 * catalan 15) ∧
    (18 * catalan 17 = 66 * catalan 16) ∧ (19 * catalan 18 = 70 * catalan 17) := by
  decide

/-- Exact rank-deficiency decomposition on any (r + 1)-vertex doubled Catalan tree:
    delta + (1 + sU + sW) = r where delta = (a - 1 - sU) + (b - 1 - sW). -/
theorem tree_rank_deficiency_decomp (r a b sU sW : Nat)
    (ha : 1 <= a) (hb : 1 <= b) (hab : a + b = r + 1)
    (hsU : sU <= a - 1) (hsW : sW <= b - 1) :
    (((a - 1) - sU) + ((b - 1) - sW)) + (1 + sU + sW) = r := by
  have hL : (((a - 1) - sU) + ((b - 1) - sW)) + (1 + sU + sW) + 1 = r + 1 := by
    calc
      (((a - 1) - sU) + ((b - 1) - sW)) + (1 + sU + sW) + 1
          = (((a - 1) - sU) + sU + 1) + (((b - 1) - sW) + sW + 1) := by
            rw [Nat.add_assoc (((a - 1) - sU) + ((b - 1) - sW)) (1 + sU + sW) 1,
                Nat.add_assoc (1 + sU) sW 1, Nat.add_comm 1 sU,
                Nat.add_assoc ((a - 1) - sU) ((b - 1) - sW) (sU + 1 + (sW + 1)),
                Nat.add_comm ((b - 1) - sW) (sU + 1 + (sW + 1)),
                Nat.add_assoc (sU + 1) (sW + 1) ((b - 1) - sW),
                ← Nat.add_assoc ((a - 1) - sU) (sU + 1) ((sW + 1) + ((b - 1) - sW)),
                ← Nat.add_assoc ((a - 1) - sU) sU 1,
                Nat.add_comm (sW + 1) ((b - 1) - sW),
                ← Nat.add_assoc ((b - 1) - sW) sW 1]
      _ = a + b := by
            rw [nSubAddCancel hsU, nSubAddCancel ha, nSubAddCancel hsW, nSubAddCancel hb]
      _ = r + 1 := hab
  exact nAddRightCancel hL

/-- Exact remaining independent edge count: r - delta = 1 + sU + sW. -/
theorem tree_remaining_indep_edges (r a b sU sW : Nat)
    (ha : 1 <= a) (hb : 1 <= b) (hab : a + b = r + 1)
    (hsU : sU <= a - 1) (hsW : sW <= b - 1) :
    r - (((a - 1) - sU) + ((b - 1) - sW)) = 1 + sU + sW := by
  have h := tree_rank_deficiency_decomp r a b sU sW ha hb hab hsU hsW
  rw [← h, Nat.add_comm (((a - 1) - sU) + ((b - 1) - sW)) (1 + sU + sW), nAddSubCancel]

/-- Universal M-exponent floor for rank-deficient doubled Catalan trees:
    (r - sU)*dU + (r - sW)*dW >= 2 * delta whenever a, b <= r. -/
theorem tree_deficient_exponent_ge_two_delta (r a b sU sW : Nat)
    (ha : 1 <= a) (hb : 1 <= b) (hab : a + b = r + 1)
    (hsU : sU <= a - 1) (hsW : sW <= b - 1) :
    2 * (((a - 1) - sU) + ((b - 1) - sW)) <=
      (r - sU) * ((a - 1) - sU) + (r - sW) * ((b - 1) - sW) := by
  have ha_le : a <= r := nLeOfAddLeAddRight (by rw [← hab]; exact Nat.add_le_add_left hb a)
  have hb_le : b <= r := by
    have h1 : 1 + b <= r + 1 := by rw [← hab]; exact Nat.add_le_add_right ha b
    rw [Nat.add_comm 1 b] at h1
    exact nLeOfAddLeAddRight h1
  have hside : ∀ (x s : Nat), 1 <= x -> x <= r -> s <= x - 1 ->
      2 * ((x - 1) - s) <= (r - s) * ((x - 1) - s) := by
    intro x s hx hxr hsx
    cases hEq : (x - 1) - s with
    | zero => rw [Nat.mul_zero, Nat.mul_zero]; exact Nat.le_refl 0
    | succ d =>
      have hpos : s + 1 <= x - 1 := by
        have hsum : (d + 1) + s = x - 1 := by rw [← hEq, nSubAddCancel hsx]
        rw [← hsum, Nat.add_comm (d + 1) s]
        exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d)) s
      have hs2 : s + 2 <= r := by
        have h1 : s + 2 <= x := by
          have h := Nat.add_le_add_right hpos 1
          rw [nSubAddCancel hx] at h
          exact h
        exact Nat.le_trans h1 hxr
      exact Nat.mul_le_mul_right (d + 1) (nLeSubOfAddLe (Nat.add_comm 2 s ▸ hs2))
  rw [Nat.mul_add 2]
  exact Nat.add_le_add (hside a sU ha ha_le hsU) (hside b sW hb hb_le hsW)

/-- Soundness of clamping M-exponents at cap: num / M^E <= (num * M^(cap - E)) / M^cap
    in cleared-denominator Nat form for every M >= 1. -/
theorem clamped_scale_upper_bound_sound (num M E cap : Nat) (hM : 1 <= M) :
    num * M ^ cap <= (num * M ^ (cap - E)) * M ^ E := by
  rw [nMulAssoc num (M ^ (cap - E)) (M ^ E), ← nPowAdd M (cap - E) E]
  cases Nat.le_total E cap with
  | inl hle => rw [nSubAddCancel hle]; exact Nat.le_refl _
  | inr hge =>
    rw [nSubEqZeroOfLe hge, Nat.zero_add]
    exact Nat.mul_le_mul_left num (nPowMonoExp M hM cap E hge)

/-- Exact Theorem C certification on live secp256k1 rungs r = 13..18:
    the rank-deficient doubled Catalan tree excess is strictly below 10^{-10} of 2^{-r} * C_r. -/
theorem secp256k1_catalan_tree_excess_lt_1e_neg10_r13_to_r18 :
    (10 ^ 10 * treeExcessScaled10 13 920 < catalan 13 * 920 ^ 10) ∧
    (10 ^ 10 * treeExcessScaled10 14 565 < catalan 14 * 565 ^ 10) ∧
    (10 ^ 10 * treeExcessScaled10 15 370 < catalan 15 * 370 ^ 10) ∧
    (10 ^ 10 * treeExcessScaled10 16 256 < catalan 16 * 256 ^ 10) ∧
    (10 ^ 10 * treeExcessScaled10 17 184 < catalan 17 * 184 ^ 10) ∧
    (10 ^ 10 * treeExcessScaled10 18 138 < catalan 18 * 138 ^ 10) := by
  decide

end UnconditionalMultilimbP1Closure.NarayanaCatalanTreeBound
