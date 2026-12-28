/-!
# Paper XIX (Leaf 3 of 7): Constructive Binary Hamming Weight and Universal Odd-Part Locking

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
`<= 250` active non-comment lines, literal empty axiom footprint `[]`.
Formalizes constructive LSB-first binary integers `Bin` and bit-count `Bin.wt` (`s_2`),
sub-additivity, sub-multiplicativity, the top-ones Hamming lower bound
`A + B + 1 = 2^K => K <= s_2(A) + s_2(B)`, and the universal odd-part doubling-run
bound `T <= 2^(L_before + L_after) + L_after`.
-/

namespace PaperXIX.BinaryHammingLocking

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ _ ih => rw [Nat.succ_mul, nat_right_distrib, Nat.succ_mul, ih]

private theorem nat_pow_add (a b : Nat) : ∀ c : Nat, a ^ (b + c) = a ^ b * a ^ c
  | 0 => (Nat.mul_one (a ^ b)).symm
  | c + 1 => by change a ^ (b + c) * a = a ^ b * (a ^ c * a); rw [nat_pow_add a b c, nat_mul_assoc]

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a * c ≤ b * c
  | 0 => Nat.le.refl
  | c + 1 => Nat.add_le_add (nat_mul_le_mul_right h c) h

private theorem nat_mul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact nat_mul_le_mul_right h c

private theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (nat_mul_le_mul_right h1 c) (nat_mul_le_mul_left h2 b)

private theorem nat_add_le_cancel_left {a b : Nat} : ∀ {c : Nat}, c + a ≤ c + b → a ≤ b
  | 0, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | _ + 1, h => by
      rw [Nat.succ_add, Nat.succ_add] at h
      exact nat_add_le_cancel_left (Nat.le_of_succ_le_succ h)

private theorem nat_mul_two_inj : ∀ {a b : Nat}, 2 * a = 2 * b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | Nat.succ a, Nat.succ b, h => by
      have h1 : Nat.succ (Nat.succ (2 * a)) = Nat.succ (Nat.succ (2 * b)) := h
      exact congrArg Nat.succ (nat_mul_two_inj (Nat.succ.inj (Nat.succ.inj h1)))

private theorem nat_even_ne_odd : ∀ a b : Nat, 2 * a = 2 * b + 1 → False
  | 0, _, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion (Nat.succ.inj h)
  | Nat.succ a, Nat.succ b, h => nat_even_ne_odd a b (Nat.succ.inj (Nat.succ.inj h))

/-- Structural LSB-first binary natural numbers. -/
inductive Bin : Type
  | z : Bin
  | b0 : Bin → Bin
  | b1 : Bin → Bin

namespace Bin

def val : Bin → Nat
  | z => 0
  | b0 x => 2 * val x
  | b1 x => 2 * val x + 1

def wt : Bin → Nat
  | z => 0
  | b0 x => wt x
  | b1 x => wt x + 1

def succ : Bin → Bin
  | z => b1 z
  | b0 x => b1 x
  | b1 x => b0 (succ x)

def add : Bin → Bin → Bin
  | z, y => y
  | x, z => x
  | b0 x, b0 y => b0 (add x y)
  | b0 x, b1 y => b1 (add x y)
  | b1 x, b0 y => b1 (add x y)
  | b1 x, b1 y => b0 (succ (add x y))

def mul : Bin → Bin → Bin
  | z, _ => z
  | b0 x, y => b0 (mul x y)
  | b1 x, y => add (b0 (mul x y)) y

theorem val_succ : ∀ x : Bin, (succ x).val = x.val + 1
  | z => rfl
  | b0 _ => rfl
  | b1 x => by change 2 * (succ x).val = (2 * x.val + 1) + 1; rw [val_succ x, Nat.left_distrib]

theorem wt_succ_le : ∀ x : Bin, (succ x).wt ≤ x.wt + 1
  | z => Nat.le.refl
  | b0 _ => Nat.le.refl
  | b1 x => Nat.le_trans (wt_succ_le x) (Nat.le.step Nat.le.refl)

theorem val_add : ∀ x y : Bin, (add x y).val = x.val + y.val
  | z, y => (Nat.zero_add y.val).symm
  | b0 _, z => rfl
  | b1 _, z => rfl
  | b0 x, b0 y =>
      calc 2 * (add x y).val = 2 * (x.val + y.val) := congrArg (2 * ·) (val_add x y)
        _ = 2 * x.val + 2 * y.val := Nat.left_distrib 2 x.val y.val
  | b0 x, b1 y =>
      calc 2 * (add x y).val + 1 = 2 * (x.val + y.val) + 1 := congrArg (fun t => 2 * t + 1) (val_add x y)
        _ = (2 * x.val + 2 * y.val) + 1 := congrArg (· + 1) (Nat.left_distrib 2 x.val y.val)
        _ = 2 * x.val + (2 * y.val + 1) := Nat.add_assoc _ _ _
  | b1 x, b0 y =>
      calc 2 * (add x y).val + 1 = 2 * (x.val + y.val) + 1 := congrArg (fun t => 2 * t + 1) (val_add x y)
        _ = (2 * x.val + 2 * y.val) + 1 := congrArg (· + 1) (Nat.left_distrib 2 x.val y.val)
        _ = 2 * x.val + (1 + 2 * y.val) := by rw [Nat.add_assoc, Nat.add_comm (2 * y.val) 1]
        _ = (2 * x.val + 1) + 2 * y.val := (Nat.add_assoc _ _ _).symm
  | b1 x, b1 y =>
      calc 2 * (succ (add x y)).val = 2 * ((add x y).val + 1) := congrArg (2 * ·) (val_succ (add x y))
        _ = 2 * (x.val + y.val + 1) := congrArg (fun t => 2 * (t + 1)) (val_add x y)
        _ = 2 * (x.val + y.val) + 2 := Nat.left_distrib 2 (x.val + y.val) 1
        _ = ((2 * x.val + 2 * y.val) + 1) + 1 := congrArg (· + 2) (Nat.left_distrib 2 x.val y.val)
        _ = (2 * x.val + (1 + 2 * y.val)) + 1 := by
            rw [Nat.add_assoc (2 * x.val) (2 * y.val) 1, Nat.add_comm (2 * y.val) 1]
        _ = (2 * x.val + 1) + (2 * y.val + 1) := by
            rw [← Nat.add_assoc (2 * x.val) 1 (2 * y.val), Nat.add_assoc (2 * x.val + 1) (2 * y.val) 1]

/-- Sub-additivity of binary Hamming weight: `s_2(x + y) <= s_2(x) + s_2(y)`. -/
theorem wt_add_le : ∀ x y : Bin, (add x y).wt ≤ x.wt + y.wt
  | z, y => by change y.wt ≤ 0 + y.wt; rw [Nat.zero_add]; exact Nat.le.refl
  | b0 _, z => Nat.le.refl
  | b1 _, z => Nat.le.refl
  | b0 x, b0 y => wt_add_le x y
  | b0 x, b1 y => Nat.succ_le_succ (wt_add_le x y)
  | b1 x, b0 y => by
      change (add x y).wt + 1 ≤ (x.wt + 1) + y.wt
      rw [Nat.add_assoc x.wt 1 y.wt, Nat.add_comm 1 y.wt, ← Nat.add_assoc]
      exact Nat.succ_le_succ (wt_add_le x y)
  | b1 x, b1 y => by
      change (succ (add x y)).wt ≤ (x.wt + 1) + (y.wt + 1)
      have h1 := Nat.le_trans (wt_succ_le (add x y)) (Nat.succ_le_succ (wt_add_le x y))
      have h2 : (x.wt + y.wt) + 1 ≤ (x.wt + 1) + (y.wt + 1) := by
        rw [Nat.add_assoc x.wt 1 (y.wt + 1), Nat.add_comm 1 (y.wt + 1),
            ← Nat.add_assoc x.wt (y.wt + 1) 1, ← Nat.add_assoc x.wt y.wt 1]
        exact Nat.le.step Nat.le.refl
      exact Nat.le_trans h1 h2

theorem val_mul : ∀ x y : Bin, (mul x y).val = x.val * y.val
  | z, y => (Nat.zero_mul y.val).symm
  | b0 x, y => by change 2 * (mul x y).val = (2 * x.val) * y.val; rw [val_mul x y, nat_mul_assoc]
  | b1 x, y => by
      change (add (b0 (mul x y)) y).val = (2 * x.val + 1) * y.val
      rw [val_add, nat_right_distrib, Nat.one_mul]; change 2 * (mul x y).val + y.val = _
      rw [val_mul x y, nat_mul_assoc]

/-- Sub-multiplicativity of binary Hamming weight: `s_2(x * y) <= s_2(x) * s_2(y)`. -/
theorem wt_mul_le : ∀ x y : Bin, (mul x y).wt ≤ x.wt * y.wt
  | z, y => by change 0 ≤ 0 * y.wt; rw [Nat.zero_mul]; exact Nat.le.refl
  | b0 x, y => wt_mul_le x y
  | b1 x, y => by
      change (add (b0 (mul x y)) y).wt ≤ (x.wt + 1) * y.wt
      rw [nat_right_distrib, Nat.one_mul]
      exact Nat.le_trans (wt_add_le (b0 (mul x y)) y) (Nat.add_le_add_right (wt_mul_le x y) y.wt)

/-- Any binary representation of `2^K - 1` has Hamming weight `>= K`. -/
theorem val_eq_ones_implies_wt_ge : ∀ (K : Nat) (x : Bin), x.val + 1 = 2 ^ K → K ≤ x.wt
  | 0, x, _ => Nat.zero_le x.wt
  | k + 1, z, h => by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.mul_comm (2 ^ k) 2
      rw [h2] at h; exact False.elim (nat_even_ne_odd (2 ^ k) 0 h.symm)
  | k + 1, b0 y, h => by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.mul_comm (2 ^ k) 2
      rw [h2] at h; exact False.elim (nat_even_ne_odd (2 ^ k) y.val h.symm)
  | k + 1, b1 y, h => by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.mul_comm (2 ^ k) 2
      have hlhs : (2 * y.val + 1) + 1 = 2 * (y.val + 1) := by rw [Nat.left_distrib]
      exact Nat.succ_le_succ (val_eq_ones_implies_wt_ge k y (nat_mul_two_inj (hlhs.symm.trans (h.trans h2))))

end Bin

/-- Top-Ones Hamming Lower Bound: `A + B + 1 = 2^K => K <= s_2(A) + s_2(B)`. -/
theorem top_ones_hamming_lower_bound (A B : Bin) (K : Nat)
    (hsum : A.val + B.val + 1 = 2 ^ K) : K ≤ A.wt + B.wt := by
  have h1 : (A.add B).val + 1 = 2 ^ K := by rw [Bin.val_add]; exact hsum
  exact Nat.le_trans (Bin.val_eq_ones_implies_wt_ge K (A.add B) h1) (Bin.wt_add_le A B)

/-- Universal Binary Hamming-Weight Odd-Part Locking Theorem:
    any pure doubling run from an odd base `u >= 3` satisfies `T <= 2^(L_before + L_after) + L_after`. -/
theorem universal_odd_part_locking (N u B : Bin) (K r T L_before L_after : Nat)
    (heq : N.val * u.val + B.val + 1 = 2 ^ K) (hN : N.wt ≤ 2 ^ L_after)
    (hu : u.wt ≤ 2 ^ L_before) (hB : B.wt ≤ r) (hrT : r + T = K + L_after) :
    T ≤ 2 ^ (L_before + L_after) + L_after := by
  have hmul : (N.mul u).val + B.val + 1 = 2 ^ K := by rw [Bin.val_mul]; exact heq
  have hK := top_ones_hamming_lower_bound (N.mul u) B K hmul
  have hpw : (N.mul u).wt ≤ 2 ^ (L_before + L_after) := by
    have h2 := nat_mul_le_mul hN hu
    rw [Nat.mul_comm (2 ^ L_after) (2 ^ L_before), ← nat_pow_add 2 L_before L_after] at h2
    exact Nat.le_trans (Bin.wt_mul_le N u) h2
  have hKr : K ≤ 2 ^ (L_before + L_after) + r := Nat.le_trans hK (Nat.add_le_add hpw hB)
  have hrT_le : r + T ≤ (2 ^ (L_before + L_after) + r) + L_after := by
    rw [hrT]; exact Nat.add_le_add_right hKr L_after
  have hrT_le2 : r + T ≤ r + (2 ^ (L_before + L_after) + L_after) := by
    rw [Nat.add_comm (2 ^ (L_before + L_after)) r, Nat.add_assoc r] at hrT_le; exact hrT_le
  exact nat_add_le_cancel_left hrT_le2

private theorem odd_div_two_mul (q M N : Nat) (h : N * (2 * q + 1) = 2 * M) :
    ∃ N' : Nat, N' * (2 * q + 1) = M := by
  have hpar : ∀ n : Nat, (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
    intro n; induction n with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ _ ih =>
        match ih with
        | Or.inl ⟨k, hk⟩ => exact Or.inr ⟨k, congrArg Nat.succ hk⟩
        | Or.inr ⟨k, hk⟩ => exact Or.inl ⟨k + 1, by rw [hk]; rfl⟩
  match hpar N with
  | Or.inl ⟨k, hk⟩ => rw [hk, nat_mul_assoc 2 k (2 * q + 1)] at h; exact ⟨k, nat_mul_two_inj h⟩
  | Or.inr ⟨k, hk⟩ =>
      rw [hk, nat_right_distrib, Nat.one_mul, nat_mul_assoc 2 k (2 * q + 1),
          ← Nat.add_assoc, ← Nat.left_distrib 2 (k * (2 * q + 1)) q] at h
      exact False.elim (nat_even_ne_odd M (k * (2 * q + 1) + q) h.symm)

/-- Constructive zero-remainder impossibility: no odd `2*q + 1 >= 3` divides `2^K`. -/
theorem odd_ge3_ndiv_two_pow : ∀ (K N q : Nat), 1 ≤ q → N * (2 * q + 1) = 2 ^ K → False
  | 0, 0, _, _, h => by rw [Nat.zero_mul] at h; exact nomatch h
  | 0, N + 1, q, hq, h => by
      have hmul : 3 ≤ (N + 1) * (2 * q + 1) := by
        have h1 := nat_mul_le_mul (Nat.succ_le_succ (Nat.zero_le N)) (Nat.succ_le_succ (nat_mul_le_mul_left hq 2))
        rw [Nat.one_mul] at h1; exact h1
      rw [h] at hmul; cases Nat.le_of_succ_le_succ hmul
  | k + 1, N, q, hq, h => by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.mul_comm (2 ^ k) 2
      rw [h2] at h
      match odd_div_two_mul q (2 ^ k) N h with
      | ⟨N', hN'⟩ => exact odd_ge3_ndiv_two_pow k N' q hq hN'

end PaperXIX.BinaryHammingLocking
