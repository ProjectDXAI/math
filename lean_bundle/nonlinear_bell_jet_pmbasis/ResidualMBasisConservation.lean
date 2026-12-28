/-!
Paper XVII (Leaf 1 of 6): Residual M-Basis Shifted-Degree Conservation,
Nullity-Excess Identity, Quadratic-vs-Cubic Complexity Separation, and Multi-Term Progression Tuples.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
strictly <= 250 active lines, literal empty axiom footprint `[]`.
-/

namespace PaperXVII.ResidualMBasisConservation

private theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ _ ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

private theorem nat_pow_add (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ _ ih => rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, nat_mul_assoc]

private theorem nat_pow_mul (a m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, Nat.pow_zero, Nat.pow_zero]
  | succ _ ih => rw [Nat.mul_succ, nat_pow_add, Nat.pow_succ, ih]

private theorem nat_le_of_add_eq {a b d : Nat} (h : a + d = b) : a ≤ b := by
  rw [← h]; exact Nat.le_add_right a d

private theorem nat_lt_of_add_succ_eq {a b d : Nat} (h : a + Nat.succ d = b) : a < b := by
  change Nat.succ a ≤ b
  rw [← h, Nat.add_succ, ← Nat.succ_add]; exact Nat.le_add_right (Nat.succ a) d

private theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_sub_self (a : Nat) : a - a = 0 := by
  induction a with
  | zero => rfl
  | succ _ ih => rw [Nat.succ_sub_succ, ih]

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | _, 0, _ => rfl
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | _ + 1, _ + 1, h => by
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

private theorem nat_le_total : ∀ (a b : Nat), a ≤ b ∨ b ≤ a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 => match nat_le_total a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction h with
  | refl => exact nat_sub_self a
  | @step m _ ih => change Nat.pred (a - m) = 0; rw [ih]; rfl

def tri : Nat → Nat
  | 0 => 0
  | s + 1 => tri s + (s + 1)

private theorem two_mul_tri (s : Nat) : 2 * tri s = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ k ih =>
      rw [tri, Nat.left_distrib 2 (tri k) (k + 1), ih, Nat.mul_succ (k + 1) (k + 1), Nat.succ_mul k (k + 1)]
      have h2 : 2 * (k + 1) = (k + 1) + (k + 1) := by rw [Nat.succ_mul 1 (k + 1), Nat.one_mul]
      rw [h2, ← Nat.add_assoc]

def holUnknowns (B s : Nat) : Nat := (s + 1) * (B + 1) + tri s

def initShiftSum : Nat → Nat
  | 0 => 0
  | s + 1 => initShiftSum s + (s + 1)

theorem mbasis_initial_shift_sum (s : Nat) : initShiftSum s = tri s := by
  induction s with
  | zero => rfl
  | succ _ ih => rw [initShiftSum, tri, ih]

theorem mbasis_full_rank_threshold_identity (B s N_eq : Nat)
    (h_full : (s + 1) * (B + s + 1) ≤ tri s + N_eq) :
    holUnknowns B s ≤ N_eq := by
  have h1 : (s + 1) * (B + s + 1) = holUnknowns B s + tri s := by
    unfold holUnknowns
    have hre : B + s + 1 = (B + 1) + s := by rw [Nat.add_assoc B s 1, Nat.add_comm s 1, ← Nat.add_assoc]
    rw [hre, Nat.left_distrib (s + 1) (B + 1) s, Nat.mul_comm (s + 1) s, ← two_mul_tri s]
    have h2t : 2 * tri s = tri s + tri s := by rw [Nat.succ_mul 1 (tri s), Nat.one_mul]
    rw [h2t, ← Nat.add_assoc]
  rw [h1, Nat.add_comm (tri s) N_eq] at h_full
  exact nat_le_of_add_le_add_right h_full

def listSum : List Nat → Nat
  | [] => 0
  | u :: us => u + listSum us

def listNullity (T : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => (T - u) + listNullity T us

def listExcess (T : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => (u - T) + listExcess T us

private theorem single_balance (T u : Nat) : T + (u - T) = u + (T - u) := by
  cases nat_le_total T u with
  | inl h => rw [nat_sub_eq_zero_of_le h, Nat.add_zero, Nat.add_comm, nat_sub_add_cancel h]
  | inr h => rw [nat_sub_eq_zero_of_le h, Nat.add_zero, Nat.add_comm u (T - u), nat_sub_add_cancel h]

theorem mbasis_nullity_conservation (T : Nat) (us : List Nat) :
    us.length * T + listExcess T us = listSum us + listNullity T us := by
  induction us with
  | nil => rw [List.length, listExcess, listSum, listNullity, Nat.zero_mul]
  | cons u tl ih =>
      change (tl.length + 1) * T + ((u - T) + listExcess T tl) = (u + listSum tl) + ((T - u) + listNullity T tl)
      rw [Nat.succ_mul tl.length T]
      have hL : tl.length * T + T + (u - T + listExcess T tl) = (T + (u - T)) + (tl.length * T + listExcess T tl) := by
        rw [Nat.add_assoc (tl.length * T) T (u - T + listExcess T tl),
            ← Nat.add_assoc T (u - T) (listExcess T tl),
            Nat.add_comm (tl.length * T) ((T + (u - T)) + listExcess T tl),
            Nat.add_assoc (T + (u - T)) (listExcess T tl) (tl.length * T),
            Nat.add_comm (listExcess T tl) (tl.length * T)]
      have hR : u + listSum tl + (T - u + listNullity T tl) = (u + (T - u)) + (listSum tl + listNullity T tl) := by
        rw [Nat.add_assoc u (listSum tl) (T - u + listNullity T tl),
            ← Nat.add_assoc (listSum tl) (T - u) (listNullity T tl),
            Nat.add_comm (listSum tl) (T - u),
            Nat.add_assoc (T - u) (listSum tl) (listNullity T tl),
            ← Nat.add_assoc u (T - u) (listSum tl + listNullity T tl)]
      rw [hL, hR, single_balance T u, ih]

theorem mbasis_quadratic_vs_cubic_complexity :
    3 * 2000 * (6 * 40960 * 40960) < 39481 * 39481 * 39481 :=
  nat_lt_of_add_succ_eq (d := 1143005921640) rfl

def ValidAuxTuple (d r M s B : Nat) : Prop :=
  B + d + s * r + 1 < holUnknowns B s ∧ holUnknowns B s + s ≤ M

def multiTermCons (t d r R s B : Nat) : Nat :=
  t * (B + 1) + t * r + s * t * d + (s + 1 - t) * R

def ValidMultiTermTuple (t d r R M s B : Nat) : Prop :=
  multiTermCons t d r R s B < holUnknowns B s ∧ holUnknowns B s + s ≤ M

theorem elliptic_progression_aux_r32_to_r256_valid :
    ValidAuxTuple 4096 32 5120 12 366 ∧
    ValidAuxTuple 8192 64 10240 12 750 ∧
    ValidAuxTuple 16384 128 20480 12 1510 ∧
    ValidAuxTuple 32768 256 40960 12 3030 ∧
    (∀ a b : Nat, (2 ^ a) ^ b = 2 ^ (a * b)) ∧
    15 * 256 = 3840 ∧ holUnknowns 3030 12 < 2 ^ 16 :=
  ⟨⟨nat_lt_of_add_succ_eq (d := 1) rfl, nat_le_of_add_eq (d := 259) rfl⟩,
   ⟨nat_lt_of_add_succ_eq (d := 129) rfl, nat_le_of_add_eq (d := 387) rfl⟩,
   ⟨nat_lt_of_add_succ_eq (d := 289) rfl, nat_le_of_add_eq (d := 747) rfl⟩,
   ⟨nat_lt_of_add_succ_eq (d := 609) rfl, nat_le_of_add_eq (d := 1467) rfl⟩,
   fun a b => (nat_pow_mul 2 a b).symm, rfl, nat_lt_of_add_succ_eq (d := 26054) rfl⟩

theorem elliptic_progression_qfree_multiterm_to_t32_valid :
    ValidMultiTermTuple 16 4 0 0 3600 31 93 ∧
    ValidMultiTermTuple 2 2720 0 0 32768 3 8157 ∧
    ValidMultiTermTuple 8 136 0 0 32768 15 2025 ∧
    ValidMultiTermTuple 16 33 0 0 32768 31 992 ∧
    ValidMultiTermTuple 32 8 0 0 32768 63 441 ∧
    holUnknowns 441 63 = 30304 ∧ 8 * 30304 < 262177 ∧
    647 * (30304 * 30304 * 30304) < 262177 * 262177 * 262177 :=
  ⟨⟨nat_lt_of_add_succ_eq (d := 15) rfl, nat_le_of_add_eq (d := 65) rfl⟩,
   ⟨nat_lt_of_add_succ_eq (d := 1) rfl, nat_le_of_add_eq (d := 127) rfl⟩,
   ⟨nat_lt_of_add_succ_eq (d := 7) rfl, nat_le_of_add_eq (d := 217) rfl⟩,
   ⟨nat_lt_of_add_succ_eq (d := 15) rfl, nat_le_of_add_eq (d := 465) rfl⟩,
   ⟨nat_lt_of_add_succ_eq (d := 31) rfl, nat_le_of_add_eq (d := 2401) rfl⟩,
   rfl, nat_lt_of_add_succ_eq (d := 19744) rfl, nat_lt_of_add_succ_eq (d := 15745433341024) rfl⟩

end PaperXVII.ResidualMBasisConservation
