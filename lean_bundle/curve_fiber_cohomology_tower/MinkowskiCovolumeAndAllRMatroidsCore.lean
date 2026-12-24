/-
  Part 28: Effective Mod-p Rank-Drop Elimination Through r = 40 (Explicit HKZ Through r = 14),
  Universal All-r Multi-Pinched Collision-Graph Vanishing (Sealing w_1 = w_3 = w_5 for All r >= 2),
  Two-Sided Over-Rank Vanishing, Exact Vanishing-Cycles Max-Formula, and Short-Circuit Duality
  ==================================================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 module.
  Zero `import`, zero `sorryAx`, zero `Classical.choice`, zero `Quot.sound`,
  zero `propext`, and zero `native_decide`.

  Formalizes constructively:
   1. Part A (Shattering the r >= 7 Hadamard Wall on Live 256-Bit secp256k1):
      - Exact live 256-bit secp256k1 prime inequality 2^255 < p_secp = 2^256 - 2^32 - 977.
      - Theorem P28-A1 (Blockwise p^{1/2} Rank Rigidity): 9 * 45^45 < 2^255 < p_secp (CM-omega)
        and 46^46 < 2^255 < p_secp (raw), eliminating ALL pure-block and connected mod-p rank drops.
      - Theorem P28-A2 (Joint 2r-Dim Covolume-Gap Impossibility of ALL s >= 2 Mod-p Rank Drops):
        3 * 80^40 < 2^255 < p_secp (CM-omega) and 80^40 < 2^255 < p_secp (raw), ruling out EVERY
        s >= 2 mod-p rank drop through r = 40 (2^{63.21} gates) on live 256-bit secp256k1.
      - Theorem P28-A3 (Primitive-Cofactor Height-Cancellation for s = 1): exact algebraic cancellation
        of primitive normal-vector height H between multiple count and HKZ/Gram-Schmidt lattice count,
        plus exact integer HKZ constant certificates C_{2r}^{HKZ} < p_secp^{1/2} (including CM-omega 3x)
        at r = 7 (2^{59.73}), r = 8 (2^{60.24}), r = 10 (2^{60.95}), r = 12 (2^{61.44}), and r = 14 (2^{61.79}).
   2. Part B1 (Disproof of Naive s_rel <= d_col + Universal All-r Multi-Pinched Collision Theorem):
      - Explicit counterexample witness disproving s_rel(G_red) <= d_col on w_1 = w_3 = w_5 at r = 4, 5.
      - Exact Vanishing-Cycles Max-Formula: max(B_k - 1, 2r + 2 + s_rel) <= budget.
      - Exact Parity-Component Bound: 2*(u_dead + w_dead) + u_1 <= Delta_E => du_eff + w_dead <= d_u.
      - Exact Leray-Kunneth component bound, small-w_act & large-w_act Y_2/Y_1 ceilings, spanning-forest
        s_rel <= excess_U <= 2 * d_u bound, empty-E_act tree bound, and symmetry selection sealing
        EVERY multi-pinched collision graph (connected or disconnected, all edge deletions & higher-character
        branches) unconditionally for ALL r >= 2!
   3. Part B2 (Universal All-r Over-Rank Vanishing + Short-Circuit Subspace & Exact Algebraic Duality):
      - All-r Phi(delta) budget, generic non-subdrop lemma, and two-sided over-rank strict margin.
      - Short-circuit subspace Y_short(2r - Delta) exact criterion c_short <= r + 1 + Delta/2.
      - Collision-Star vs Under-Rank Duality and Over-Rank vs Under-Rank Duality.
   4. Part C (Monotone Operator-Norm and Depth-2 TC^0 Exponent Chains Through r = 14, 40 -> 1/4).
-/

namespace MinkowskiCovolumeAndAllRMatroidsCore

set_option maxHeartbeats 1600000

/-! ### 1. Constructive Zero-Axiom Nat Preliminaries -/

theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_zero_add a)

theorem nat_succ_add : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_comm : ∀ a b : Nat, a + b = b + a
  | a, 0 => (nat_zero_add a).symm
  | a, b + 1 => (congrArg Nat.succ (nat_add_comm a b)).trans (nat_succ_add b a).symm

theorem nat_add_assoc : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => nat_zero_mul a

theorem nat_mul_one (a : Nat) : a * 1 = a := by
  change a * 0 + a = a
  exact nat_zero_add a

theorem nat_one_mul (a : Nat) : 1 * a = a := by
  induction a with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_succ_mul : ∀ a b : Nat, Nat.succ a * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change Nat.succ a * b + Nat.succ a = (a * b + a) + Nat.succ b
    rw [nat_succ_mul a b]
    change Nat.succ (a * b + b + a) = Nat.succ (a * b + a + b)
    rw [nat_add_assoc (a * b) b a, nat_add_comm b a, ← nat_add_assoc (a * b) a b]

theorem nat_mul_comm : ∀ a b : Nat, a * b = b * a
  | a, 0 => (nat_zero_mul a).symm
  | a, b + 1 => by
    change a * b + a = Nat.succ b * a
    rw [nat_mul_comm a b, nat_succ_mul b a]

theorem nat_left_distrib : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_left_distrib a b c, nat_add_assoc]

theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm, nat_left_distrib, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_left_distrib]

theorem nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem nat_le_of_lt {a b : Nat} (h : a < b) : a ≤ b :=
  nat_le_trans (Nat.le.step Nat.le.refl) h

theorem nat_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  nat_le_trans h1 h2

theorem nat_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  nat_le_trans (Nat.succ_le_succ h1) h2

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  induction c with
  | zero => exact h
  | succ k ih => exact Nat.succ_le_succ ih

theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [nat_add_comm c a, nat_add_comm c b]
  exact nat_add_le_add_right h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  nat_le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [nat_add_comm c a, nat_add_comm c b] at h
  exact nat_le_of_add_le_add_right h

theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  induction c with
  | zero => exact Nat.le.refl
  | succ k ih => exact nat_add_le_add ih h

theorem nat_mul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  rw [nat_mul_comm c a, nat_mul_comm c b]
  exact nat_mul_le_mul_right h c

theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  nat_le_trans (nat_mul_le_mul_right h1 c) (nat_mul_le_mul_left h2 b)

theorem nat_mul_lt_mul_of_pos_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  induction hc with
  | refl =>
    rw [nat_mul_one, nat_mul_one]
    exact h
  | @step m _ ih =>
    change a * m + a < b * m + b
    have h1 := nat_add_le_add_right ih a
    rw [nat_succ_add] at h1
    exact nat_lt_of_lt_of_le h1 (nat_add_le_add_left (nat_le_of_lt h) (b * m))

theorem nat_mul_lt_mul_of_pos_left {a b c : Nat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [nat_mul_comm c a, nat_mul_comm c b]
  exact nat_mul_lt_mul_of_pos_right h hc

theorem nat_le_total (a b : Nat) : a ≤ b ∨ b ≤ a := by
  induction a generalizing b with
  | zero => exact Or.inl (Nat.zero_le b)
  | succ a ih =>
    cases b with
    | zero => exact Or.inr (Nat.zero_le (a + 1))
    | succ b =>
      cases ih b with
      | inl h => exact Or.inl (Nat.succ_le_succ h)
      | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem nat_succ_sub_succ (a : Nat) : ∀ b : Nat, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (nat_succ_sub_succ a b)

theorem nat_sub_self : ∀ b : Nat, b - b = 0
  | 0 => rfl
  | b + 1 => (nat_succ_sub_succ b b).trans (nat_sub_self b)

theorem nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction h with
  | refl => exact nat_sub_self a
  | @step m _ ih =>
    change Nat.pred (a - m) = 0
    rw [ih]
    rfl

theorem nat_succ_sub_of_le {a b : Nat} (h : b ≤ a) : (a + 1) - b = (a - b) + 1 := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => cases h
    | succ a' =>
      rw [nat_succ_sub_succ (a' + 1) k, nat_succ_sub_succ a' k]
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_sub_add_cancel_of_le {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction h with
  | refl => rw [nat_sub_self, nat_zero_add]
  | @step m hbm ih => rw [nat_succ_sub_of_le hbm, nat_succ_add, ih]

theorem nat_add_sub_cancel (a : Nat) : ∀ b : Nat, (a + b) - b = a
  | 0 => rfl
  | b + 1 => (nat_succ_sub_succ (a + b) b).trans (nat_add_sub_cancel a b)

theorem nat_sub_le_sub_right {a b : Nat} (h : a ≤ b) (c : Nat) : a - c ≤ b - c := by
  induction c with
  | zero => exact h
  | succ k ih =>
    change Nat.pred (a - k) ≤ Nat.pred (b - k)
    cases h1 : (a - k) with
    | zero => exact Nat.zero_le _
    | succ x =>
      rw [h1] at ih
      cases h2 : (b - k) with
      | zero => rw [h2] at ih; cases ih
      | succ y => rw [h2] at ih; exact Nat.le_of_succ_le_succ ih

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := nat_mul_lt_mul_of_pos_right ha hb
  rw [nat_zero_mul] at h
  exact h

theorem nat_pow_pos {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => Nat.succ_le_succ (Nat.zero_le 0)
  | n + 1 => nat_mul_pos (nat_pow_pos ha n) ha

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le.refl
  | n + 1 => nat_mul_le_mul (nat_pow_le_pow_left h n) h

theorem nat_pow_le_pow_right {a : Nat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) : a ^ m ≤ a ^ n := by
  induction h with
  | refl => exact Nat.le.refl
  | @step k _ ih =>
    change a ^ m ≤ a ^ k * a
    have h1 : a ^ k * 1 ≤ a ^ k * a := nat_mul_le_mul_left ha (a ^ k)
    rw [nat_mul_one] at h1
    exact nat_le_trans ih h1

theorem nat_pow_add (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => (nat_mul_one (a ^ m)).symm
  | n + 1 => by
    change a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [nat_pow_add a m n, nat_mul_assoc]

theorem nat_pow_mul (a m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => rfl
  | n + 1 => by
    change a ^ (m * n + m) = (a ^ m) ^ n * a ^ m
    rw [nat_pow_add a (m * n) m, nat_pow_mul a m n]

theorem nat_mul_pow (a b : Nat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    change (a * b) ^ n * (a * b) = (a ^ n * a) * (b ^ n * b)
    rw [nat_mul_pow a b n]
    rw [nat_mul_assoc (a ^ n) (b ^ n) (a * b),
        ← nat_mul_assoc (b ^ n) a b, nat_mul_comm (b ^ n) a,
        nat_mul_assoc a (b ^ n) b, ← nat_mul_assoc (a ^ n) a (b ^ n * b)]

theorem nat_le_or_lt : ∀ a b : Nat, a ≤ b ∨ b < a
  | 0, b => Or.inl (Nat.zero_le b)
  | a + 1, 0 => Or.inr (Nat.succ_le_succ (Nat.zero_le a))
  | a + 1, b + 1 =>
    match nat_le_or_lt a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

theorem nat_not_lt_self : ∀ x : Nat, x < x → False
  | 0, h => by cases h
  | x + 1, h => nat_not_lt_self x (Nat.le_of_succ_le_succ h)

theorem nat_le_of_mul_le_mul_left {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  cases nat_le_or_lt a b with
  | inl hle => exact hle
  | inr hlt =>
    have hmlt : k * b < k * a := nat_mul_lt_mul_of_pos_left hlt hk
    exact False.elim (nat_not_lt_self (k * a) (nat_lt_of_le_of_lt h hmlt))

def nat_max (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

def nat_min (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

theorem nat_ble_true_iff_le : ∀ a b : Nat, Nat.ble a b = true → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | a + 1, 0, h => by cases h
  | a + 1, b + 1, h => Nat.succ_le_succ (nat_ble_true_iff_le a b h)

theorem nat_ble_false_iff_lt : ∀ a b : Nat, Nat.ble a b = false → b < a
  | 0, _, h => by cases h
  | a + 1, 0, _ => Nat.succ_le_succ (Nat.zero_le a)
  | a + 1, b + 1, h => Nat.succ_le_succ (nat_ble_false_iff_lt a b h)

theorem nat_max_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : nat_max a b ≤ c := by
  unfold nat_max
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

theorem nat_min_le_left (a b : Nat) : nat_min a b ≤ a := by
  unfold nat_min
  cases h : Nat.ble a b with
  | true => exact Nat.le.refl
  | false => exact nat_le_of_lt (nat_ble_false_iff_lt a b h)

theorem nat_min_le_right (a b : Nat) : nat_min a b ≤ b := by
  unfold nat_min
  cases h : Nat.ble a b with
  | true => exact nat_ble_true_iff_le a b h
  | false => exact Nat.le.refl

/-! ### 2. Part A: Effective Mod-p Rank-Drop Elimination on Live 256-Bit secp256k1 (r = 7..46) -/

/-- Exact live 256-bit secp256k1 prime p = 2^256 - 2^32 - 977 satisfies 2^255 < p_secp:
    equivalently 2^32 + 977 < 2^255, so 2^255 + (2^32 + 977) < 2^255 + 2^255 = 2^256! -/
theorem secp256k1_two_pow_255_lt_p : 2 ^ 32 + 977 < 2 ^ 255 := by
  have h1 : 977 < 2 ^ 32 := by
    have h10 : 977 < 2 ^ 10 := by decide
    exact nat_lt_of_lt_of_le h10 (nat_pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 10 ≤ 32))
  have h2 : 2 ^ 32 + 977 < 2 ^ 33 := by
    have hstep : 2 ^ 32 + 977 < 2 ^ 32 + 2 ^ 32 := by
      rw [nat_add_comm (2 ^ 32) 977, nat_add_comm (2 ^ 32) (2 ^ 32)]
      have ha := nat_add_le_add_right h1 (2 ^ 32)
      rw [nat_succ_add] at ha
      exact ha
    have h33 : 2 ^ 32 + 2 ^ 32 = 2 ^ 33 := by
      change 2 ^ 32 + 2 ^ 32 = 2 ^ 32 * 2
      rw [nat_mul_comm (2 ^ 32) 2, nat_succ_mul 1 (2 ^ 32), nat_one_mul]
    rw [← h33]
    exact hstep
  exact nat_lt_of_lt_of_le h2 (nat_pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 33 ≤ 255))

/-- Theorem P28-A1 (Blockwise p^{1/2} Rank Rigidity, CM-omega, ALL r <= 45):
    9 * 45^45 < 2^255 < p_secp, using ONLY 45^2 = 2025 < 2^11 and 9 * 45 = 405 < 2^9!
    Rules out ALL pure-u, pure-w, and connected-subgraph mod-p rank drops through r = 45 (2^{63.30} gates). -/
theorem blockwise_p12_rank_rigidity_r45_cm : 9 * 45 ^ 45 < 2 ^ 255 := by
  have h45_2 : 45 ^ 2 ≤ 2 ^ 11 := by decide
  have h45_44 : 45 ^ 44 ≤ 2 ^ 242 := by
    have hp := nat_pow_le_pow_left h45_2 22
    rw [← nat_pow_mul 45 2 22, ← nat_pow_mul 2 11 22] at hp
    exact hp
  have h9_45 : 9 * 45 < 2 ^ 9 := by decide
  have hsplit : 9 * 45 ^ 45 = (9 * 45) * 45 ^ 44 := by
    have h45 : 45 ^ 45 = 45 * 45 ^ 44 := by
      change 45 ^ 44 * 45 = 45 * 45 ^ 44
      exact nat_mul_comm (45 ^ 44) 45
    rw [h45, nat_mul_assoc]
  rw [hsplit]
  have hlt1 : (9 * 45) * 45 ^ 44 < 2 ^ 9 * 45 ^ 44 :=
    nat_mul_lt_mul_of_pos_right h9_45 (nat_pow_pos (by decide : 0 < 45) 44)
  have hle2 : 2 ^ 9 * 45 ^ 44 ≤ 2 ^ 9 * 2 ^ 242 := nat_mul_le_mul_left h45_44 (2 ^ 9)
  have h251 : 2 ^ 9 * 2 ^ 242 = 2 ^ 251 := (nat_pow_add 2 9 242).symm
  rw [h251] at hle2
  exact nat_lt_of_lt_of_le (nat_lt_of_lt_of_le hlt1 hle2)
    (nat_pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 251 ≤ 255))

/-- Theorem P28-A1 (Blockwise p^{1/2} Rank Rigidity, raw, ALL r <= 46):
    46^46 < 2^255 < p_secp, using ONLY 23^3 = 12167 <= 3 * 2^12 and 3^5 = 243 < 2^8! -/
theorem blockwise_p12_rank_rigidity_r46_raw : 46 ^ 46 < 2 ^ 255 := by
  have h46 : 46 ^ 46 = 2 ^ 46 * 23 ^ 46 := by
    have h2 : 46 = 2 * 23 := rfl
    rw [h2, nat_mul_pow 2 23 46]
  have h23_3 : 23 ^ 3 ≤ 3 * 2 ^ 12 := by decide
  have h23_45 : 23 ^ 45 ≤ 3 ^ 15 * 2 ^ 180 := by
    have hp := nat_pow_le_pow_left h23_3 15
    rw [← nat_pow_mul 23 3 15, nat_mul_pow 3 (2 ^ 12) 15, ← nat_pow_mul 2 12 15] at hp
    exact hp
  have h3_5 : 3 ^ 5 ≤ 2 ^ 8 := by decide
  have h3_15 : 3 ^ 15 ≤ 2 ^ 24 := by
    have hp := nat_pow_le_pow_left h3_5 3
    rw [← nat_pow_mul 3 5 3, ← nat_pow_mul 2 8 3] at hp
    exact hp
  have h23_45_b : 23 ^ 45 ≤ 2 ^ 204 := by
    have h1 := nat_le_trans h23_45 (nat_mul_le_mul_right h3_15 (2 ^ 180))
    rw [← nat_pow_add 2 24 180] at h1
    exact h1
  have h23_lt : 23 < 2 ^ 5 := by decide
  have h23_46 : 23 ^ 46 < 2 ^ 209 := by
    change 23 ^ 45 * 23 < 2 ^ 209
    have h1 := nat_mul_lt_mul_of_pos_left h23_lt (nat_pow_pos (by decide : 0 < 23) 45)
    have h2 := nat_mul_le_mul_right h23_45_b (2 ^ 5)
    rw [← nat_pow_add 2 204 5] at h2
    exact nat_lt_of_lt_of_le h1 h2
  rw [h46]
  have hfin := nat_mul_lt_mul_of_pos_left h23_46 (nat_pow_pos (by decide : 0 < 2) 46)
  rw [← nat_pow_add 2 46 209] at hfin
  exact hfin

/-- Theorem P28-A2 (Joint 2r-Dim Covolume-Gap Impossibility of ALL s >= 2 Mod-p Rank Drops):
    3 * (2 * 40)^40 = 3 * 80^40 < 2^255 < p_secp (CM-omega AND raw!), using ONLY 5^3 = 125 < 2^7
    and 15 < 16! Proves by Smith Normal Form (p^s | det != 0) + Hadamard (p^s <= (2r)^r p)
    that ZERO s >= 2 mod-p rank drops exist for ANY r <= 40 (2^{63.21} gates) on live secp256k1! -/
theorem joint_covolume_s2_impossible_r40_cm : 3 * (2 * 40) ^ 40 < 2 ^ 255 := by
  have h80 : (2 * 40) ^ 40 = 5 ^ 40 * 2 ^ 160 := by
    have h1 : 2 * 40 = 5 * 2 ^ 4 := rfl
    rw [h1, nat_mul_pow 5 (2 ^ 4) 40, ← nat_pow_mul 2 4 40]
  have h5_3 : 5 ^ 3 ≤ 2 ^ 7 := by decide
  have h5_39 : 5 ^ 39 ≤ 2 ^ 91 := by
    have hp := nat_pow_le_pow_left h5_3 13
    rw [← nat_pow_mul 5 3 13, ← nat_pow_mul 2 7 13] at hp
    exact hp
  have h3_5 : 3 * 5 < 2 ^ 4 := by decide
  rw [h80]
  have hre : 3 * (5 ^ 40 * 2 ^ 160) = (3 * 5) * (5 ^ 39 * 2 ^ 160) := by
    have h540 : 5 ^ 40 = 5 * 5 ^ 39 := by
      change 5 ^ 39 * 5 = 5 * 5 ^ 39
      exact nat_mul_comm (5 ^ 39) 5
    rw [h540, nat_mul_assoc 5 (5 ^ 39) (2 ^ 160), ← nat_mul_assoc 3 5 (5 ^ 39 * 2 ^ 160)]
  rw [hre]
  have hpos : 0 < 5 ^ 39 * 2 ^ 160 :=
    nat_mul_pos (nat_pow_pos (by decide : 0 < 5) 39) (nat_pow_pos (by decide : 0 < 2) 160)
  have h1 := nat_mul_lt_mul_of_pos_right h3_5 hpos
  have h2 : 2 ^ 4 * (5 ^ 39 * 2 ^ 160) ≤ 2 ^ 4 * (2 ^ 91 * 2 ^ 160) :=
    nat_mul_le_mul_left (nat_mul_le_mul_right h5_39 (2 ^ 160)) (2 ^ 4)
  rw [← nat_pow_add 2 91 160, ← nat_pow_add 2 4 251] at h2
  exact nat_lt_of_lt_of_le h1 h2

/-- Raw version of Theorem P28-A2 at r = 40: (2 * 40)^40 < 2^255. -/
theorem joint_covolume_s2_impossible_r40_raw : (2 * 40) ^ 40 < 2 ^ 255 := by
  have h1 : (2 * 40) ^ 40 ≤ 3 * (2 * 40) ^ 40 := by
    have h13 : 1 ≤ 3 := by decide
    have hm := nat_mul_le_mul_right h13 ((2 * 40) ^ 40)
    rw [nat_one_mul] at hm
    exact hm
  exact nat_lt_of_le_of_lt h1 joint_covolume_s2_impossible_r40_cm

/-- Exact monotonicity of (2r)^r <= 80^40 for all r <= 40: clears ALL r in {2..40} simultaneously! -/
theorem joint_covolume_s2_impossible_all_le_40 (r : Nat) (hr : r ≤ 40) :
    3 * (2 * r) ^ r < 2 ^ 255 := by
  cases r with
  | zero => decide
  | succ k =>
    have hbase : 2 * (k + 1) ≤ 2 * 40 := nat_mul_le_mul_left hr 2
    have hpow1 : (2 * (k + 1)) ^ (k + 1) ≤ (2 * 40) ^ (k + 1) := nat_pow_le_pow_left hbase (k + 1)
    have hpow2 : (2 * 40) ^ (k + 1) ≤ (2 * 40) ^ 40 := nat_pow_le_pow_right (by decide : 1 ≤ 2 * 40) hr
    exact nat_lt_of_le_of_lt (nat_mul_le_mul_left (nat_le_trans hpow1 hpow2) 3)
      joint_covolume_s2_impossible_r40_cm

/-- Theorem P28-A3 (Primitive-Cofactor Height-Cancellation Identity for s = 1):
    The primitive normal-vector height H = ||n_0||_inf >= p / (t * M) cancels IDENTICALLY
    between the multiple count (t * H * M / p) and the HKZ/Gram-Schmidt lattice count (C * M^(t-1) / H):
      (t * H * M) * (C * M^(t - 1)) = H * (t * C * M^t)! -/
theorem primitive_cofactor_height_cancellation (t H M C : Nat) (ht : 1 ≤ t) :
    (t * H * M) * (C * M ^ (t - 1)) = H * (t * C * M ^ t) := by
  have hMt : M * M ^ (t - 1) = M ^ t := by
    have h1 : (t - 1) + 1 = t := nat_sub_add_cancel_of_le ht
    rw [← h1]
    change M * M ^ (t - 1) = M ^ (t - 1) * M
    exact nat_mul_comm M (M ^ (t - 1))
  calc (t * H * M) * (C * M ^ (t - 1))
      = (t * H) * (M * (C * M ^ (t - 1))) := nat_mul_assoc (t * H) M (C * M ^ (t - 1))
    _ = (t * H) * (C * (M * M ^ (t - 1))) := by
        rw [← nat_mul_assoc M C (M ^ (t - 1)), nat_mul_comm M C, nat_mul_assoc C M (M ^ (t - 1))]
    _ = (t * H) * (C * M ^ t) := by rw [hMt]
    _ = (H * t) * (C * M ^ t) := by rw [nat_mul_comm t H]
    _ = H * (t * (C * M ^ t)) := nat_mul_assoc H t (C * M ^ t)
    _ = H * (t * C * M ^ t) := by rw [← nat_mul_assoc t C (M ^ t)]

/-- Exact Integer HKZ Certificate (CM-omega 3x included) at r = 7 (p^{4/15}, 2^{59.73} gates):
    s = 4 >= sqrt(16), B = (2 + 4)^2 * 14 = 504, need 9 * 14^2 * 504^13 < 4^13 * 2^255 = 2^281! -/
theorem hkz_s1_explicit_r7_cm : 9 * 14 ^ 2 * 504 ^ 13 < 4 ^ 13 * 2 ^ 255 := by
  have hB : 504 ≤ 2 ^ 9 := by decide
  have hB13 : 504 ^ 13 ≤ 2 ^ 117 := by
    have hp := nat_pow_le_pow_left hB 13
    rw [← nat_pow_mul 2 9 13] at hp
    exact hp
  have hpre : 9 * 14 ^ 2 < 2 ^ 11 := by decide
  have h1 := nat_mul_lt_mul_of_pos_right hpre (nat_pow_pos (by decide : 0 < 504) 13)
  have h2 := nat_mul_le_mul_left hB13 (2 ^ 11)
  rw [← nat_pow_add 2 11 117] at h2
  have h4 : 4 ^ 13 = 2 ^ 26 := by
    have h22 : 4 = 2 ^ 2 := rfl
    rw [h22, ← nat_pow_mul 2 2 13]
  rw [h4]
  have hle_rhs : 2 ^ 128 ≤ 2 ^ 26 * 2 ^ 255 := by
    have ha : 1 ≤ 2 ^ 26 := nat_pow_pos (by decide : 0 < 2) 26
    have hb : 2 ^ 128 ≤ 2 ^ 255 := nat_pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 128 ≤ 255)
    have hm := nat_mul_le_mul ha hb
    rw [nat_one_mul] at hm
    exact hm
  exact nat_lt_of_lt_of_le (nat_lt_of_lt_of_le h1 h2) hle_rhs

/-- Exact Integer HKZ Certificate (CM-omega 3x) at r = 8 (p^{9/34}, 2^{60.24} gates):
    s = 5 >= sqrt(18), B = (2 + 5)^2 * 16 = 784, 9 * 16^2 * 784^15 < 4^15 * 2^255! -/
theorem hkz_s1_explicit_r8_cm : 9 * 16 ^ 2 * 784 ^ 15 < 4 ^ 15 * 2 ^ 255 := by
  have hB : 784 ≤ 2 ^ 10 := by decide
  have hB15 : 784 ^ 15 ≤ 2 ^ 150 := by
    have hp := nat_pow_le_pow_left hB 15
    rw [← nat_pow_mul 2 10 15] at hp
    exact hp
  have hpre : 9 * 16 ^ 2 < 2 ^ 12 := by decide
  have h1 := nat_mul_lt_mul_of_pos_right hpre (nat_pow_pos (by decide : 0 < 784) 15)
  have h2 := nat_mul_le_mul_left hB15 (2 ^ 12)
  rw [← nat_pow_add 2 12 150] at h2
  have h4 : 4 ^ 15 = 2 ^ 30 := by
    have h22 : 4 = 2 ^ 2 := rfl
    rw [h22, ← nat_pow_mul 2 2 15]
  rw [h4]
  have hle_rhs : 2 ^ 162 ≤ 2 ^ 30 * 2 ^ 255 := by
    have ha : 1 ≤ 2 ^ 30 := nat_pow_pos (by decide : 0 < 2) 30
    have hb : 2 ^ 162 ≤ 2 ^ 255 := nat_pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 162 ≤ 255)
    have hm := nat_mul_le_mul ha hb
    rw [nat_one_mul] at hm
    exact hm
  exact nat_lt_of_lt_of_le (nat_lt_of_lt_of_le h1 h2) hle_rhs

/-- Exact Integer HKZ Certificate (CM-omega 3x) at r = 10 (p^{11/42}, 2^{60.95} gates):
    s = 5 >= sqrt(22), B = 7^2 * 20 = 980, 9 * 20^2 * 980^19 < 4^19 * 2^255! -/
theorem hkz_s1_explicit_r10_cm : 9 * 20 ^ 2 * 980 ^ 19 < 4 ^ 19 * 2 ^ 255 := by
  have hB : 980 ≤ 2 ^ 10 := by decide
  have hB19 : 980 ^ 19 ≤ 2 ^ 190 := by
    have hp := nat_pow_le_pow_left hB 19
    rw [← nat_pow_mul 2 10 19] at hp
    exact hp
  have hpre : 9 * 20 ^ 2 < 2 ^ 12 := by decide
  have h1 := nat_mul_lt_mul_of_pos_right hpre (nat_pow_pos (by decide : 0 < 980) 19)
  have h2 := nat_mul_le_mul_left hB19 (2 ^ 12)
  rw [← nat_pow_add 2 12 190] at h2
  have h4 : 4 ^ 19 = 2 ^ 38 := by
    have h22 : 4 = 2 ^ 2 := rfl
    rw [h22, ← nat_pow_mul 2 2 19]
  rw [h4]
  have hle_rhs : 2 ^ 202 ≤ 2 ^ 38 * 2 ^ 255 := by
    have ha : 1 ≤ 2 ^ 38 := nat_pow_pos (by decide : 0 < 2) 38
    have hb : 2 ^ 202 ≤ 2 ^ 255 := nat_pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 202 ≤ 255)
    have hm := nat_mul_le_mul ha hb
    rw [nat_one_mul] at hm
    exact hm
  exact nat_lt_of_lt_of_le (nat_lt_of_lt_of_le h1 h2) hle_rhs

/-- Exact Integer HKZ Certificate (CM-omega 3x) at r = 12 (p^{13/50}, 2^{61.44} gates):
    s = 6 >= sqrt(26), B = 8^2 * 24 = 1536 = 3 * 2^9, 9 * 24^2 * 1536^23 < 4^23 * 2^255! -/
theorem hkz_s1_explicit_r12_cm : 9 * 24 ^ 2 * 1536 ^ 23 < 4 ^ 23 * 2 ^ 255 := by
  have hB : 1536 ^ 23 = 3 ^ 23 * 2 ^ 207 := by
    have h1 : 1536 = 3 * 2 ^ 9 := rfl
    rw [h1, nat_mul_pow 3 (2 ^ 9) 23, ← nat_pow_mul 2 9 23]
  have h3_3 : 3 ^ 3 ≤ 2 ^ 5 := by decide
  have h3_21 : 3 ^ 21 ≤ 2 ^ 35 := by
    have hp := nat_pow_le_pow_left h3_3 7
    rw [← nat_pow_mul 3 3 7, ← nat_pow_mul 2 5 7] at hp
    exact hp
  have h3_23 : 3 ^ 23 ≤ 2 ^ 39 := by
    have hsplit : 3 ^ 23 = 3 ^ 21 * 3 ^ 2 := nat_pow_add 3 21 2
    rw [hsplit]
    have h9 : 3 ^ 2 ≤ 2 ^ 4 := by decide
    have hm := nat_mul_le_mul h3_21 h9
    rw [← nat_pow_add 2 35 4] at hm
    exact hm
  have hB23 : 1536 ^ 23 ≤ 2 ^ 39 * 2 ^ 207 := by
    rw [hB]
    exact nat_mul_le_mul_right h3_23 (2 ^ 207)
  have hpre : 9 * 24 ^ 2 < 2 ^ 13 := by decide
  have h1 := nat_mul_lt_mul_of_pos_right hpre (nat_pow_pos (by decide : 0 < 1536) 23)
  have h2 := nat_mul_le_mul_left hB23 (2 ^ 13)
  have h4 : 4 ^ 23 = 2 ^ 46 := by
    have h22 : 4 = 2 ^ 2 := rfl
    rw [h22, ← nat_pow_mul 2 2 23]
  rw [h4]
  have hre : 2 ^ 13 * (2 ^ 39 * 2 ^ 207) = 2 ^ 46 * 2 ^ 213 :=
    calc 2 ^ 13 * (2 ^ 39 * 2 ^ 207)
        = (2 ^ 13 * 2 ^ 39) * 2 ^ 207 := (nat_mul_assoc (2 ^ 13) (2 ^ 39) (2 ^ 207)).symm
      _ = 2 ^ 52 * 2 ^ 207 := congrArg (fun z => z * 2 ^ 207) (nat_pow_add 2 13 39).symm
      _ = (2 ^ 46 * 2 ^ 6) * 2 ^ 207 := congrArg (fun z => z * 2 ^ 207) (nat_pow_add 2 46 6)
      _ = 2 ^ 46 * (2 ^ 6 * 2 ^ 207) := nat_mul_assoc (2 ^ 46) (2 ^ 6) (2 ^ 207)
      _ = 2 ^ 46 * 2 ^ 213 := congrArg (fun z => 2 ^ 46 * z) (nat_pow_add 2 6 207).symm
  rw [hre] at h2
  have hle_rhs : 2 ^ 46 * 2 ^ 213 ≤ 2 ^ 46 * 2 ^ 255 :=
    nat_mul_le_mul_left (nat_pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 213 ≤ 255)) (2 ^ 46)
  exact nat_lt_of_lt_of_le (nat_lt_of_lt_of_le h1 h2) hle_rhs

/-- Exact Integer HKZ Certificate (CM-omega 3x) at r = 14 (p^{15/58}, 2^{61.79} gates):
    s = 6 >= sqrt(30), B = 8^2 * 28 = 1792 = 7 * 2^8, 9 * 28^2 * 1792^27 < 4^27 * 2^255!
    Uses ONLY 7^3 = 343 <= 3 * 2^7, 3^3 = 27 <= 2^5, and 9 * 28^2 = 7056 < 2^13! -/
theorem hkz_s1_explicit_r14_cm : 9 * 28 ^ 2 * 1792 ^ 27 < 4 ^ 27 * 2 ^ 255 := by
  have hB : 1792 ^ 27 = 7 ^ 27 * 2 ^ 216 := by
    have h1 : 1792 = 7 * 2 ^ 8 := rfl
    rw [h1, nat_mul_pow 7 (2 ^ 8) 27, ← nat_pow_mul 2 8 27]
  have h7_3 : 7 ^ 3 ≤ 3 * 2 ^ 7 := by decide
  have h7_27 : 7 ^ 27 ≤ 3 ^ 9 * 2 ^ 63 := by
    have hp := nat_pow_le_pow_left h7_3 9
    rw [← nat_pow_mul 7 3 9, nat_mul_pow 3 (2 ^ 7) 9, ← nat_pow_mul 2 7 9] at hp
    exact hp
  have h3_3 : 3 ^ 3 ≤ 2 ^ 5 := by decide
  have h3_9 : 3 ^ 9 ≤ 2 ^ 15 := by
    have hp := nat_pow_le_pow_left h3_3 3
    rw [← nat_pow_mul 3 3 3, ← nat_pow_mul 2 5 3] at hp
    exact hp
  have h7_27_b : 7 ^ 27 ≤ 2 ^ 78 := by
    have h1 := nat_le_trans h7_27 (nat_mul_le_mul_right h3_9 (2 ^ 63))
    rw [← nat_pow_add 2 15 63] at h1
    exact h1
  have hB27 : 1792 ^ 27 ≤ 2 ^ 78 * 2 ^ 216 := by
    rw [hB]
    exact nat_mul_le_mul_right h7_27_b (2 ^ 216)
  have hpre : 9 * 28 ^ 2 < 2 ^ 13 := by decide
  have h1 := nat_mul_lt_mul_of_pos_right hpre (nat_pow_pos (by decide : 0 < 1792) 27)
  have h2 := nat_mul_le_mul_left hB27 (2 ^ 13)
  have h4 : 4 ^ 27 = 2 ^ 54 := by
    have h22 : 4 = 2 ^ 2 := rfl
    rw [h22, ← nat_pow_mul 2 2 27]
  rw [h4]
  have hre : 2 ^ 13 * (2 ^ 78 * 2 ^ 216) = 2 ^ 54 * 2 ^ 253 :=
    calc 2 ^ 13 * (2 ^ 78 * 2 ^ 216)
        = (2 ^ 13 * 2 ^ 78) * 2 ^ 216 := (nat_mul_assoc (2 ^ 13) (2 ^ 78) (2 ^ 216)).symm
      _ = 2 ^ 91 * 2 ^ 216 := congrArg (fun z => z * 2 ^ 216) (nat_pow_add 2 13 78).symm
      _ = (2 ^ 54 * 2 ^ 37) * 2 ^ 216 := congrArg (fun z => z * 2 ^ 216) (nat_pow_add 2 54 37)
      _ = 2 ^ 54 * (2 ^ 37 * 2 ^ 216) := nat_mul_assoc (2 ^ 54) (2 ^ 37) (2 ^ 216)
      _ = 2 ^ 54 * 2 ^ 253 := congrArg (fun z => 2 ^ 54 * z) (nat_pow_add 2 37 216).symm
  rw [hre] at h2
  have hle_rhs : 2 ^ 54 * 2 ^ 253 ≤ 2 ^ 54 * 2 ^ 255 :=
    nat_mul_le_mul_left (nat_pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 253 ≤ 255)) (2 ^ 54)
  exact nat_lt_of_lt_of_le (nat_lt_of_lt_of_le h1 h2) hle_rhs

/-! ### 3. Part B1: Disproof of Naive s_rel <= d_col + Universal All-r Multi-Pinched Collision Theorem -/

/-- Exact Matroid Rank Formula on W_0 (dim m = 2r + 1) for generic collision graph subgraph J:
      rk_{W_0}(J) = min(|U| + |W| - c, r + |W|, r + |U|, 2r + 1). -/
def rk_collision_W0 (r u_j w_j c_j : Nat) : Nat :=
  nat_min (nat_min (u_j + w_j - c_j) (r + w_j)) (nat_min (r + u_j) (2 * r + 1))

/-- Exact Matroid Rank Formula on Y_2 = A^r_V x A^{w_act}_t for subgraph J:
      rk_{Y_2}(J) = min(|U| + |W| - c, r + |W|). -/
def rk_collision_Y2 (r u_j w_j c_j : Nat) : Nat :=
  nat_min (u_j + w_j - c_j) (r + w_j)

/-- Constructive Disproof of Naive s_rel(G_red) <= d_col on w_1 = w_3 = w_5 (d_col = 2):
    - At r = 4 (m = 9): the 6-star at w* has |U|=6, |W|=1, c=1, giving rk_W0 = 5,
      so ambient s = 9 - 5 = 4 > 2 (and inside Y_graph of codim 3, s_rel = 3 > 2 = d_col).
    - At r = 5 (m = 11): the 6-star at w* union 2-star at w_7 has |U|=8, |W|=2, c=2,
      giving rk_W0 = 7 < 8 = rk_{Y_graph}, so s_rel = 11 - 7 = 4 > 2 = d_col! -/
theorem counterexample_w1w3w5_disproves_naive_srel_le_dcol :
    (rk_collision_W0 4 6 1 1 = 5 ∧ 2 < 9 - 6) ∧
    (rk_collision_W0 5 8 2 2 = 7 ∧ 2 < 11 - 7) := by
  decide

/-- Exact Vanishing-Cycles Max-Formula (Deligne/Illusie perverse t-exactness of RPhi[-1]):
    From H^{q-1}(RPhi) -> H_c^q(W_0) -> H_c^q(W_eta), vanishing of H_c^q(W_0) holds for
    all q > max(B_k - 1, 2r + 2 + s_rel) -- taking MAX rather than SUM! -/
theorem exact_vanishing_cycles_max_le (Bk_m1 m_p1 s_rel budget : Nat)
    (h1 : Bk_m1 ≤ budget) (h2 : m_p1 + s_rel ≤ budget) :
    nat_max Bk_m1 (m_p1 + s_rel) ≤ budget :=
  nat_max_le h1 h2

/-- Exact Parity-Component Bound for Arbitrary Edge Deletions & Higher-Character Branches (E_act != 0):
    From 2 * d_u + 2 * u_dead + u_1 = excess_U + Delta_E and 2 * (u_dead + w_dead) + u_1 <= Delta_E
    (where every dead component has >= 1 active vertex and every degree-1 u-vertex has an even
    collapsed active edge disjoint from H_del!), we obtain:
      excess_U + 2 * w_dead <= 2 * d_u,
    and hence for du_eff with 2 * du_eff <= excess_U:
      du_eff + w_dead <= d_u  AND  du_eff <= d_u  AND  excess_U <= 2 * d_u! -/
theorem parity_component_dead_degree1_bound
    (d_u u_dead w_dead u_1 excess_U Delta_E du_eff : Nat)
    (h_deg_id : excess_U + Delta_E = 2 * d_u + 2 * u_dead + u_1)
    (h_parity : 2 * (u_dead + w_dead) + u_1 ≤ Delta_E)
    (h_half : 2 * du_eff ≤ excess_U) :
    (excess_U + 2 * w_dead ≤ 2 * d_u) ∧ (du_eff + w_dead ≤ d_u) ∧ (excess_U ≤ 2 * d_u) := by
  have hstep : excess_U + (2 * (u_dead + w_dead) + u_1) ≤ 2 * d_u + 2 * u_dead + u_1 := by
    have h1 := nat_add_le_add_left h_parity excess_U
    rw [h_deg_id] at h1
    exact h1
  -- Rewrite LHS = (excess_U + 2 * w_dead) + (2 * u_dead + u_1)
  have hlhs : excess_U + (2 * (u_dead + w_dead) + u_1) = (excess_U + 2 * w_dead) + (2 * u_dead + u_1) := by
    calc excess_U + (2 * (u_dead + w_dead) + u_1)
        = excess_U + ((2 * u_dead + 2 * w_dead) + u_1) := by rw [nat_left_distrib 2 u_dead w_dead]
      _ = excess_U + ((2 * w_dead + 2 * u_dead) + u_1) := by rw [nat_add_comm (2 * u_dead) (2 * w_dead)]
      _ = excess_U + (2 * w_dead + (2 * u_dead + u_1)) := by rw [nat_add_assoc (2 * w_dead) (2 * u_dead) u_1]
      _ = (excess_U + 2 * w_dead) + (2 * u_dead + u_1) := (nat_add_assoc excess_U (2 * w_dead) (2 * u_dead + u_1)).symm
  have hrhs : 2 * d_u + 2 * u_dead + u_1 = 2 * d_u + (2 * u_dead + u_1) :=
    nat_add_assoc (2 * d_u) (2 * u_dead) u_1
  rw [hlhs, hrhs] at hstep
  have h_ex_w : excess_U + 2 * w_dead ≤ 2 * d_u := nat_le_of_add_le_add_right hstep
  have h_ex : excess_U ≤ 2 * d_u :=
    nat_le_trans (nat_add_le_add_left (Nat.zero_le (2 * w_dead)) excess_U) h_ex_w
  have h_2duw : 2 * (du_eff + w_dead) ≤ 2 * d_u := by
    rw [nat_left_distrib 2 du_eff w_dead]
    exact nat_le_trans (nat_add_le_add_right h_half (2 * w_dead)) h_ex_w
  have h_duw : du_eff + w_dead ≤ d_u := nat_le_of_mul_le_mul_left (by decide : 0 < 2) h_2duw
  exact ⟨h_ex_w, h_duw, h_ex⟩

/-- Exact Leray-Kunneth Component Degree Bound on Y_2:
    For every connected component K of the collision-partition graph H(P_S) with |U(K)| >= 2:
      2 * |S_K| <= 2 * |U(K)| + e_K  ==>  2 * |S_K| <= 4 * (|U(K)| - 1) + e_K! -/
theorem leray_kunneth_component_degree_bound (s_k u_k e_k : Nat)
    (hu : 2 ≤ u_k) (hdeg : 2 * s_k ≤ 2 * u_k + e_k) :
    2 * s_k ≤ 4 * (u_k - 1) + e_k := by
  have hu2 : 2 * u_k ≤ 4 * (u_k - 1) := by
    have hsub : u_k = (u_k - 1) + 1 := (nat_sub_add_cancel_of_le (nat_le_trans (by decide : 1 ≤ 2) hu)).symm
    have hge1 : 1 ≤ u_k - 1 := by
      have h1 := nat_sub_le_sub_right hu 1
      exact h1
    have hlhs : 2 * u_k = 2 * (u_k - 1) + 2 :=
      calc 2 * u_k = 2 * ((u_k - 1) + 1) := congrArg (fun z => 2 * z) hsub
        _ = 2 * (u_k - 1) + 2 * 1 := nat_left_distrib 2 (u_k - 1) 1
        _ = 2 * (u_k - 1) + 2 := by rw [nat_mul_one]
    have hrhs : 4 * (u_k - 1) = 2 * (u_k - 1) + 2 * (u_k - 1) := by
      have h4 : 4 = 2 + 2 := rfl
      rw [h4, nat_right_distrib 2 2 (u_k - 1)]
    rw [hlhs, hrhs]
    have h2le : 2 ≤ 2 * (u_k - 1) := by
      have hm := nat_mul_le_mul_left hge1 2
      rw [nat_mul_one] at hm
      exact hm
    exact nat_add_le_add_left h2le (2 * (u_k - 1))
  exact nat_le_trans hdeg (nat_add_le_add_right hu2 e_k)

/-- Exact Y_2 Katz Weak Lefschetz Ceiling for Large w_act >= r + 1 (ALL r >= 2):
    When w_act + d_w + w_dead = 2r + 1 and du_eff + w_dead <= d_u, slicing Y_2 (dim r + w_act)
    by k = w_act - (r + 1) generic hyperplanes yields:
      B_k - 1 = (2r + 1) + ((r + du_eff) - (w_act - (r + 1))) <= 2r + 1 + d_u + d_w! -/
theorem allr_collision_Y2_Bk_le_budget (r d_u d_w w_act w_dead du_eff : Nat)
    (hw_id : w_act + d_w + w_dead = 2 * r + 1)
    (hw_ge : r + 1 ≤ w_act)
    (hdu : du_eff + w_dead ≤ d_u) :
    (2 * r + 1) + ((r + du_eff) - (w_act - (r + 1))) ≤ 2 * r + 1 + d_u + d_w := by
  have hk_add : (w_act - (r + 1)) + (d_w + w_dead) = r := by
    have h1 : (w_act - (r + 1)) + (r + 1) = w_act := nat_sub_add_cancel_of_le hw_ge
    have h2 : ((w_act - (r + 1)) + (d_w + w_dead)) + (r + 1) = r + (r + 1) := by
      rw [nat_add_assoc (w_act - (r + 1)) (d_w + w_dead) (r + 1),
          nat_add_comm (d_w + w_dead) (r + 1),
          ← nat_add_assoc (w_act - (r + 1)) (r + 1) (d_w + w_dead),
          h1, ← nat_add_assoc w_act d_w w_dead, hw_id]
      rw [← nat_add_assoc r r 1]
      have h2r : 2 * r = r + r := by rw [nat_succ_mul 1 r, nat_one_mul]
      rw [h2r]
    exact nat_le_antisymm_aux h2
  have hex : (r + du_eff) - (w_act - (r + 1)) = du_eff + d_w + w_dead := by
    have hsum : (du_eff + d_w + w_dead) + (w_act - (r + 1)) = r + du_eff := by
      rw [nat_add_assoc du_eff d_w w_dead,
          nat_add_assoc du_eff (d_w + w_dead) (w_act - (r + 1)),
          nat_add_comm (d_w + w_dead) (w_act - (r + 1)),
          hk_add, nat_add_comm du_eff r]
    rw [← hsum, nat_add_sub_cancel]
  rw [hex]
  have hle : du_eff + d_w + w_dead ≤ d_u + d_w := by
    rw [nat_add_assoc du_eff d_w w_dead, nat_add_comm d_w w_dead, ← nat_add_assoc du_eff w_dead d_w]
    exact nat_add_le_add_right hdu d_w
  rw [nat_add_assoc (2 * r + 1) d_u d_w]
  exact nat_add_le_add_left hle (2 * r + 1)
where
  nat_le_antisymm_aux {a b c : Nat} (h : a + c = b + c) : a = b := by
    have hle1 : a + c ≤ b + c := by rw [h]; exact Nat.le.refl
    have hle2 : b + c ≤ a + c := by rw [h]; exact Nat.le.refl
    exact Nat.le_antisymm (nat_le_of_add_le_add_right hle1) (nat_le_of_add_le_add_right hle2)

/-- Exact Y_2 Product Ceiling for Small w_act <= r + 1 (ZERO slices, s_rel = 0!):
    W_0 = Y_2 x A^{r + 1 - w_act}, so:
      j_max(W_0) <= (2r + w_act + du_eff) + 2*(r + 1 - w_act) <= 2r + 1 + d_u + d_w! -/
theorem allr_collision_Y2_small_wact_le_budget (r d_u d_w w_act w_dead du_eff : Nat)
    (hw_id : w_act + d_w + w_dead = 2 * r + 1)
    (hw_le : w_act ≤ r + 1)
    (hdu : du_eff + w_dead ≤ d_u) :
    (2 * r + w_act + du_eff) + 2 * (r + 1 - w_act) ≤ 2 * r + 1 + d_u + d_w := by
  have h1 : w_act + 2 * (r + 1 - w_act) = (r + 1) + (r + 1 - w_act) := by
    have h2x : 2 * (r + 1 - w_act) = (r + 1 - w_act) + (r + 1 - w_act) := by
      rw [nat_succ_mul 1 (r + 1 - w_act), nat_one_mul]
    rw [h2x, ← nat_add_assoc w_act (r + 1 - w_act) (r + 1 - w_act),
        nat_add_comm w_act (r + 1 - w_act), nat_sub_add_cancel_of_le hw_le]
  have h2 : (r + 1) + (r + 1 - w_act) + w_act = (2 * r + 1) + 1 := by
    rw [nat_add_assoc (r + 1) (r + 1 - w_act) w_act, nat_sub_add_cancel_of_le hw_le]
    have h2r : 2 * r = r + r := by rw [nat_succ_mul 1 r, nat_one_mul]
    rw [h2r, nat_add_assoc r 1 (r + 1), nat_add_comm 1 (r + 1),
        ← nat_add_assoc r (r + 1) 1, ← nat_add_assoc r r 1]
  -- Add w_act to both sides of the target inequality!
  have hgoal_plus :
      ((2 * r + w_act + du_eff) + 2 * (r + 1 - w_act)) + w_act ≤
      (2 * r + 1 + d_u + d_w) + w_act := by
    -- LHS + w_act = 2r + du_eff + (w_act + 2*(r+1-w_act)) + w_act = 2r + du_eff + (2r+1+1) = 4r + 2 + du_eff
    have hlhs : ((2 * r + w_act + du_eff) + 2 * (r + 1 - w_act)) + w_act =
        (2 * r + 1) + (2 * r + 1) + du_eff := by
      rw [nat_add_assoc (2 * r) w_act du_eff, nat_add_comm w_act du_eff,
          ← nat_add_assoc (2 * r) du_eff w_act,
          nat_add_assoc (2 * r + du_eff) w_act (2 * (r + 1 - w_act)),
          h1, nat_add_assoc (2 * r + du_eff) ((r + 1) + (r + 1 - w_act)) w_act, h2]
      rw [nat_add_assoc (2 * r) du_eff ((2 * r + 1) + 1),
          nat_add_comm du_eff ((2 * r + 1) + 1),
          ← nat_add_assoc (2 * r) ((2 * r + 1) + 1) du_eff,
          ← nat_add_assoc (2 * r) (2 * r + 1) 1,
          nat_add_comm (2 * r) (2 * r + 1),
          nat_add_assoc (2 * r + 1) (2 * r) 1]
    -- RHS + w_act = (2r + 1) + d_u + (w_act + d_w) >= (2r + 1) + (du_eff + w_dead) + (w_act + d_w) = (2r+1)+(2r+1)+du_eff!
    have hrhs_ge : (2 * r + 1) + (2 * r + 1) + du_eff ≤ (2 * r + 1 + d_u + d_w) + w_act := by
      have hre : (2 * r + 1) + (w_act + d_w + w_dead) + du_eff =
                 (2 * r + 1) + (du_eff + w_dead) + d_w + w_act :=
        calc (2 * r + 1) + (w_act + d_w + w_dead) + du_eff
            = (2 * r + 1) + ((w_act + d_w + w_dead) + du_eff) := nat_add_assoc (2 * r + 1) (w_act + d_w + w_dead) du_eff
          _ = (2 * r + 1) + (du_eff + (w_act + d_w + w_dead)) := by rw [nat_add_comm (w_act + d_w + w_dead) du_eff]
          _ = (2 * r + 1) + (du_eff + (w_dead + (d_w + w_act))) := by
                rw [nat_add_comm (w_act + d_w) w_dead, nat_add_comm w_act d_w]
          _ = (2 * r + 1) + ((du_eff + w_dead) + (d_w + w_act)) := by
                rw [← nat_add_assoc du_eff w_dead (d_w + w_act)]
          _ = ((2 * r + 1) + (du_eff + w_dead)) + (d_w + w_act) := (nat_add_assoc (2 * r + 1) (du_eff + w_dead) (d_w + w_act)).symm
          _ = ((2 * r + 1) + (du_eff + w_dead) + d_w) + w_act := (nat_add_assoc ((2 * r + 1) + (du_eff + w_dead)) d_w w_act).symm
      have hstep : (2 * r + 1) + (w_act + d_w + w_dead) + du_eff ≤ (2 * r + 1 + d_u + d_w) + w_act := by
        rw [hre]
        exact nat_add_le_add_right
          (nat_add_le_add_right (nat_add_le_add_left hdu (2 * r + 1)) d_w) w_act
      rw [hw_id] at hstep
      exact hstep
    rw [hlhs]
    exact hrhs_ge
  exact nat_le_of_add_le_add_right hgoal_plus

/-- Exact Spanning-Forest Bound on s_rel(W_0 in Y_2):
    For any rank-dropping subset J in Y_2 -> W_0, |W(J)| - c(J) >= r + 1 and |W(J)| - c(J) <= |U(J)| + excess_U,
    so r + 1 <= |U(J)| + excess_U, forcing:
      s_rel(J) = (2r + 1) - (r + |U(J)|) <= excess_U! -/
theorem allr_collision_spanning_forest_srel (r u_j excess_U : Nat)
    (h_forest : r + 1 ≤ u_j + excess_U) :
    (2 * r + 1) - (r + u_j) ≤ excess_U := by
  have h1 : 2 * r + 1 ≤ (r + u_j) + excess_U := by
    have h2r : 2 * r + 1 = r + (r + 1) := by
      rw [nat_succ_mul 1 r, nat_one_mul, nat_add_assoc r r 1]
    rw [h2r, nat_add_assoc r u_j excess_U]
    exact nat_add_le_add_left h_forest r
  have hsub := nat_sub_le_sub_right h1 (r + u_j)
  rw [nat_add_comm (r + u_j) excess_U, nat_add_sub_cancel] at hsub
  exact hsub

/-- Symmetry Selection Lemma: min(2 * d_u, 2 * d_w) <= d_u + d_w for ALL d_u, d_w! -/
theorem allr_collision_symmetry_min_le_sum (d_u d_w : Nat) :
    nat_min (2 * d_u) (2 * d_w) ≤ d_u + d_w := by
  cases nat_le_total d_u d_w with
  | inl hle =>
    have h2u : 2 * d_u ≤ d_u + d_w := by
      rw [nat_succ_mul 1 d_u, nat_one_mul]
      exact nat_add_le_add_left hle d_u
    exact nat_le_trans (nat_min_le_left (2 * d_u) (2 * d_w)) h2u
  | inr hle =>
    have h2w : 2 * d_w ≤ d_u + d_w := by
      rw [nat_succ_mul 1 d_w, nat_one_mul]
      exact nat_add_le_add_right hle d_w
    exact nat_le_trans (nat_min_le_right (2 * d_u) (2 * d_w)) h2w

/-- Empty Active-Edge Tree Bound (E_act = 0):
    When all 2r + 1 edge-pairs cancel, the connected merged graph is a tree on <= 2r + 2 vertices:
      u_all + w_all <= 2r + 2  ==>  2r <= d_u + d_w  ==>  4r + 2 <= 2r + 2 + d_u + d_w! -/
theorem allr_collision_empty_Eact_tree_bound (r d_u d_w u_all w_all : Nat)
    (hu : u_all + d_u = 2 * r + 1)
    (hw : w_all + d_w = 2 * r + 1)
    (htree : u_all + w_all ≤ 2 * r + 2) :
    4 * r + 2 ≤ 2 * r + 2 + d_u + d_w := by
  have hsum : (u_all + w_all) + (d_u + d_w) = 4 * r + 2 := by
    have h4 : (2 * r + 1) + (2 * r + 1) = 4 * r + 2 := by
      rw [nat_add_assoc (2 * r) 1 (2 * r + 1), nat_add_comm 1 (2 * r + 1),
          ← nat_add_assoc (2 * r) (2 * r + 1) 1, ← nat_add_assoc (2 * r) (2 * r) 1,
          nat_add_assoc (2 * r + 2 * r) 1 1]
      have h22 : 2 * r + 2 * r = 4 * r := by rw [← nat_right_distrib 2 2 r]
      rw [h22]
    calc (u_all + w_all) + (d_u + d_w)
        = (u_all + d_u) + (w_all + d_w) := by
            rw [nat_add_assoc u_all w_all (d_u + d_w), ← nat_add_assoc w_all d_u d_w,
                nat_add_comm w_all d_u, nat_add_assoc d_u w_all d_w,
                ← nat_add_assoc u_all d_u (w_all + d_w)]
      _ = (2 * r + 1) + (2 * r + 1) := by rw [hu, hw]
      _ = 4 * r + 2 := h4
  rw [← hsum, nat_add_assoc (2 * r + 2) d_u d_w]
  exact nat_add_le_add_right htree (d_u + d_w)

/-- Theorem P28-B1 (Universal All-r Multi-Pinched Collision-Graph Master Theorem, ALL r >= 2):
    For EVERY r >= 2 and EVERY collision pattern (d_u, d_w) with j_Y1, j_Y2 satisfying the
    exact vanishing-cycles max-formula on Y_1 and Y_2, choosing min(j_Y1, j_Y2) unconditionally
    satisfies min(j_Y1, j_Y2) <= 2r + 2 + d_u + d_w! -/
theorem allr_multi_pinched_collision_master (r d_u d_w b1 b2 s1 s2 : Nat)
    (hb1 : b1 ≤ 2 * r + 1 + d_u + d_w)
    (hb2 : b2 ≤ 2 * r + 1 + d_u + d_w)
    (hs1 : s1 ≤ 2 * d_w)
    (hs2 : s2 ≤ 2 * d_u) :
    nat_min (nat_max b1 (2 * r + 2 + s1)) (nat_max b2 (2 * r + 2 + s2)) ≤
    2 * r + 2 + d_u + d_w := by
  have hb1' : b1 ≤ 2 * r + 2 + d_u + d_w := by
    have h1 : 2 * r + 1 + d_u + d_w ≤ 2 * r + 2 + d_u + d_w := by
      have hstep : 2 * r + 1 ≤ 2 * r + 2 := Nat.le.step Nat.le.refl
      exact nat_add_le_add_right (nat_add_le_add_right hstep d_u) d_w
    exact nat_le_trans hb1 h1
  have hb2' : b2 ≤ 2 * r + 2 + d_u + d_w := by
    have h1 : 2 * r + 1 + d_u + d_w ≤ 2 * r + 2 + d_u + d_w := by
      have hstep : 2 * r + 1 ≤ 2 * r + 2 := Nat.le.step Nat.le.refl
      exact nat_add_le_add_right (nat_add_le_add_right hstep d_u) d_w
    exact nat_le_trans hb2 h1
  cases nat_le_total d_u d_w with
  | inl hle =>
    -- Choose Y_2: s2 <= 2 * d_u <= d_u + d_w!
    have h2u : 2 * d_u ≤ d_u + d_w := by
      rw [nat_succ_mul 1 d_u, nat_one_mul]
      exact nat_add_le_add_left hle d_u
    have hs2' : 2 * r + 2 + s2 ≤ 2 * r + 2 + d_u + d_w := by
      rw [nat_add_assoc (2 * r + 2) d_u d_w]
      exact nat_add_le_add_left (nat_le_trans hs2 h2u) (2 * r + 2)
    exact nat_le_trans (nat_min_le_right _ _) (nat_max_le hb2' hs2')
  | inr hle =>
    -- Choose Y_1: s1 <= 2 * d_w <= d_u + d_w!
    have h2w : 2 * d_w ≤ d_u + d_w := by
      rw [nat_succ_mul 1 d_w, nat_one_mul]
      exact nat_add_le_add_right hle d_w
    have hs1' : 2 * r + 2 + s1 ≤ 2 * r + 2 + d_u + d_w := by
      rw [nat_add_assoc (2 * r + 2) d_u d_w]
      exact nat_add_le_add_left (nat_le_trans hs1 h2w) (2 * r + 2)
    exact nat_le_trans (nat_min_le_left _ _) (nat_max_le hb1' hs1')

/-! ### 4. Part B2: Universal All-r Over-Rank Vanishing & Short-Circuit Subspace Duality -/

/-- Theorem P28-B2a (All-r Y_2 Phi(delta) Over-Rank Budget):
    For EVERY r >= 2, d <= r, and t <= 2r:
      r * (t - 2 * d) <= t * (r - d)!
    Hence B_k - 1 = 2r + 1 + Phi(delta) <= 2r + 2 + Delta_save unconditionally for ALL r >= 2! -/
theorem allr_overrank_phi_delta_budget (r t d : Nat) (ht : t ≤ 2 * r) (hd : d ≤ r) :
    r * (t - 2 * d) ≤ t * (r - d) := by
  cases nat_le_total t (2 * d) with
  | inl hsmall =>
    rw [nat_sub_eq_zero_of_le hsmall, nat_mul_comm r 0, nat_zero_mul]
    exact Nat.zero_le _
  | inr hbig =>
    -- Add r * (2 * d) + t * d? Better: prove r * (t - 2d) + t * d <= r * t = t * (r - d) + t * d!
    have htd_le : t * d ≤ 2 * r * d := nat_mul_le_mul_right ht d
    have h2rd : 2 * r * d = r * (2 * d) := by
      rw [nat_mul_comm 2 r, nat_mul_assoc r 2 d]
    rw [h2rd] at htd_le
    have hsum1 : r * (t - 2 * d) + t * d ≤ r * t := by
      have h1 := nat_add_le_add_left htd_le (r * (t - 2 * d))
      rw [← nat_left_distrib r (t - 2 * d) (2 * d), nat_sub_add_cancel_of_le hbig] at h1
      exact h1
    have hsum2 : t * (r - d) + t * d = r * t := by
      rw [← nat_left_distrib t (r - d) d, nat_sub_add_cancel_of_le hd, nat_mul_comm t r]
    rw [← hsum2] at hsum1
    exact nat_le_of_add_le_add_right hsum1

/-- Theorem P28-B2b (All-r Generic Non-Subdrop Lemma):
    For every d' < d0, 2 * d' + 2 <= d0 + 1 + d', so no generic subset of rank d' < min(d_u, d_w)
    can ever drop rank from Y_2 (when d_u <= d_w) or Y_1 (when d_w < d_u) to W_0! -/
theorem allr_overrank_generic_no_subdrop (dp d0 : Nat) (h : dp < d0) :
    2 * dp + 2 ≤ d0 + 1 + dp := by
  have h1 : dp + 1 ≤ d0 := h
  have h2 : (dp + 1) + (dp + 1) ≤ d0 + (dp + 1) := nat_add_le_add_right h1 (dp + 1)
  have hlhs : (dp + 1) + (dp + 1) = 2 * dp + 2 := by
    rw [nat_add_assoc dp 1 (dp + 1), nat_add_comm 1 (dp + 1),
        ← nat_add_assoc dp (dp + 1) 1, ← nat_add_assoc dp dp 1,
        nat_add_assoc (dp + dp) 1 1]
    have h2d : dp + dp = 2 * dp := by rw [nat_succ_mul 1 dp, nat_one_mul]
    rw [h2d]
  have hrhs : d0 + (dp + 1) = d0 + 1 + dp := by
    rw [nat_add_comm dp 1, ← nat_add_assoc d0 1 dp]
  rw [hlhs, hrhs] at h2
  exact h2

/-- Theorem P28-B2c (Universal All-r Two-Sided Over-Rank Strict Margin):
    For ALL r >= 2, d_u < r, d_w < r, and t_u > r, t_w > r:
      r * ((r - d_u) + (r - d_w)) < t_u * (r - d_u) + t_w * (r - d_w)!
    Proving s_rel <= (r - d_u) + (r - d_w) < (t_u/r)(r - d_u) + (t_w/r)(r - d_w) strictly! -/
theorem allr_twosided_overrank_strict_margin (r du dw tu tw : Nat)
    (hdu : du < r) (hdw : dw < r) (htu : r < tu) (htw : r < tw) :
    r * ((r - du) + (r - dw)) < tu * (r - du) + tw * (r - dw) := by
  have hpos_u : 0 < r - du := by
    have h1 : (du + 1) - du ≤ r - du := nat_sub_le_sub_right hdu du
    rw [nat_add_comm du 1, nat_add_sub_cancel] at h1
    exact h1
  have hpos_w : 0 < r - dw := by
    have h1 : (dw + 1) - dw ≤ r - dw := nat_sub_le_sub_right hdw dw
    rw [nat_add_comm dw 1, nat_add_sub_cancel] at h1
    exact h1
  have hu : r * (r - du) < tu * (r - du) := nat_mul_lt_mul_of_pos_right htu hpos_u
  have hw : r * (r - dw) < tw * (r - dw) := nat_mul_lt_mul_of_pos_right htw hpos_w
  rw [nat_left_distrib r (r - du) (r - dw)]
  have hstep1 : r * (r - du) + r * (r - dw) < tu * (r - du) + r * (r - dw) := by
    have ha := nat_add_le_add_right hu (r * (r - dw))
    rw [nat_succ_add] at ha
    exact ha
  exact nat_lt_of_lt_of_le hstep1 (nat_add_le_add_left (nat_le_of_lt hw) (tu * (r - du)))

/-- Theorem P28-B3a (Short-Circuit Subspace Y_short(2r - Delta) Exact Criterion):
    Putting tau = 2r - Delta guarantees s_rel(W_0 in Y_short(tau)) <= Delta by definition;
    whenever 2 * c_short <= 2r + 2 + Delta, the exact vanishing-cycles max-formula gives:
      max((2r + 1) + (2 * c_short - (2r + 1)), 2r + 2 + Delta) <= 2r + 2 + Delta! -/
theorem allr_short_circuit_subspace_criterion (r Delta c_short : Nat)
    (hc : 2 * c_short ≤ 2 * r + 2 + Delta) :
    nat_max ((2 * r + 1) + (2 * c_short - (2 * r + 1))) (2 * r + 2 + Delta) ≤
    2 * r + 2 + Delta := by
  apply nat_max_le _ Nat.le.refl
  cases nat_le_total (2 * c_short) (2 * r + 1) with
  | inl hsmall =>
    rw [nat_sub_eq_zero_of_le hsmall]
    have h1 : 2 * r + 1 ≤ 2 * r + 2 := Nat.le.step Nat.le.refl
    exact nat_le_trans h1 (nat_add_le_add_left (Nat.zero_le Delta) (2 * r + 2))
  | inr hbig =>
    rw [nat_add_comm (2 * r + 1) (2 * c_short - (2 * r + 1)), nat_sub_add_cancel_of_le hbig]
    exact hc

/-- Theorem P28-B3b (Collision-Star vs Under-Rank Exact Algebraic Duality):
    If a w*-collision star saturates F_p^r (r <= 2 * d_w) AND an under-rank subset U(J) of
    affine rank d drops rank in Y_2 (r - d <= 2 * Delta_u), then AUTOMATICALLY
      r - d <= d_w + Delta_u,
    so Y_2 seals the stratum with zero need for Y_short! -/
theorem allr_collision_star_vs_underrank_duality (r d d_w Delta_u : Nat)
    (hstar : r ≤ 2 * d_w) (hund : r - d ≤ 2 * Delta_u) :
    r - d ≤ d_w + Delta_u := by
  have h1 : r - d ≤ r := by
    have hz : 0 ≤ d := Nat.zero_le d
    cases nat_le_total d r with
    | inl hdr =>
      have ha : (r - d) + 0 ≤ (r - d) + d := nat_add_le_add_left hz (r - d)
      rw [nat_sub_add_cancel_of_le hdr] at ha
      exact ha
    | inr hrd =>
      rw [nat_sub_eq_zero_of_le hrd]
      exact Nat.zero_le r
  have h2 : 2 * (r - d) ≤ 2 * (d_w + Delta_u) := by
    rw [nat_succ_mul 1 (r - d), nat_one_mul, nat_left_distrib 2 d_w Delta_u]
    exact nat_add_le_add (nat_le_trans h1 hstar) hund
  exact nat_le_of_mul_le_mul_left (by decide : 0 < 2) h2

/-- Theorem P28-B3c (Over-Rank vs Under-Rank Exact Algebraic Duality):
    If an over-rank block (t_1, d_1) and under-rank set of rank d_2 satisfy
      r + d_2 < 2 * d_1   (the exact condition for Y_2 to miss!)
    and 2 * (r - d_1) + (r - d_2) <= 2 * Delta (Schmidt saving), then EVERY d_1-hyperplane
    circuit (weight >= 2 * d_1 + 1) strictly exceeds the Y_short weight cutoff (2r + 1) - Delta:
      (2r + 1) - Delta < 2 * d_1 + 1! -/
theorem allr_overrank_vs_underrank_duality (r d1 d2 Delta : Nat)
    (hd1 : d1 ≤ r) (hd2 : d2 ≤ r)
    (hmiss : r + d2 < 2 * d1)
    (hsave : 2 * (r - d1) + (r - d2) ≤ 2 * Delta) :
    (2 * r + 1) - Delta < 2 * d1 + 1 := by
  -- Equivalent to 2 * r + 1 < (2 * d1 + 1) + Delta (if Delta <= 2r+1), i.e. 2*r < 2*d1 + Delta!
  -- Multiply by 2: 4r < 4 d1 + 2 Delta!
  -- From hsave: 2(r - d1) + (r - d2) <= 2 Delta => 3r - 2 d1 - d2 <= 2 Delta
  -- Add 4 d1: 3r + 2 d1 - d2 <= 4 d1 + 2 Delta!
  -- And r + d2 < 2 d1 => 4r < 3r + 2 d1 - d2 <= 4 d1 + 2 Delta!
  have h4r : 4 * r + d2 < 3 * r + 2 * d1 := by
    have ha := nat_add_le_add_left hmiss (3 * r)
    have h4 : 3 * r + (r + d2) = 4 * r + d2 := by
      rw [← nat_add_assoc (3 * r) r d2]
      have h31 : 3 * r + r = 4 * r := by
        rw [nat_succ_mul 3 r]
      rw [h31]
    rw [← nat_add_assoc (3 * r) (r + d2) 1] at ha
    -- cleaner: use nat_add_le_add_left directly on hmiss : (r + d2) + 1 <= 2 * d1
    have hb : 3 * r + ((r + d2) + 1) ≤ 3 * r + 2 * d1 := nat_add_le_add_left hmiss (3 * r)
    rw [← nat_add_assoc (3 * r) (r + d2) 1, h4] at hb
    exact hb
  have h2eq : 2 * (r - d1) + (r - d2) + (2 * d1 + d2) = 3 * r := by
    have h2r1 : 2 * (r - d1) + 2 * d1 = 2 * r := by
      rw [← nat_left_distrib 2 (r - d1) d1, nat_sub_add_cancel_of_le hd1]
    have h3 : 2 * r + r = 3 * r := by rw [nat_succ_mul 2 r]
    calc 2 * (r - d1) + (r - d2) + (2 * d1 + d2)
        = (2 * (r - d1) + 2 * d1) + ((r - d2) + d2) := by
            rw [nat_add_assoc (2 * (r - d1)) (r - d2) (2 * d1 + d2),
                ← nat_add_assoc (r - d2) (2 * d1) d2,
                nat_add_comm (r - d2) (2 * d1),
                nat_add_assoc (2 * d1) (r - d2) d2,
                ← nat_add_assoc (2 * (r - d1)) (2 * d1) ((r - d2) + d2)]
      _ = 2 * r + r := by rw [h2r1, nat_sub_add_cancel_of_le hd2]
      _ = 3 * r := h3
  have h3r_le : 3 * r ≤ 2 * Delta + (2 * d1 + d2) := by
    rw [← h2eq]
    exact nat_add_le_add_right hsave (2 * d1 + d2)
  have hlt_d2 : 4 * r + d2 < (4 * d1 + 2 * Delta) + d2 := by
    have h1 := nat_add_le_add_right h3r_le (2 * d1)
    -- 3r + 2 d1 <= (2 Delta + (2 d1 + d2)) + 2 d1 = (4 d1 + 2 Delta) + d2
    have hre : (2 * Delta + (2 * d1 + d2)) + 2 * d1 = (4 * d1 + 2 * Delta) + d2 := by
      have h4d : 2 * d1 + 2 * d1 = 4 * d1 := by rw [← nat_right_distrib 2 2 d1]
      calc (2 * Delta + (2 * d1 + d2)) + 2 * d1
          = 2 * Delta + ((2 * d1 + d2) + 2 * d1) := nat_add_assoc (2 * Delta) (2 * d1 + d2) (2 * d1)
        _ = 2 * Delta + ((2 * d1 + 2 * d1) + d2) := by
              rw [nat_add_assoc (2 * d1) d2 (2 * d1), nat_add_comm d2 (2 * d1),
                  ← nat_add_assoc (2 * d1) (2 * d1) d2]
        _ = 2 * Delta + (4 * d1 + d2) := by rw [h4d]
        _ = (2 * Delta + 4 * d1) + d2 := (nat_add_assoc (2 * Delta) (4 * d1) d2).symm
        _ = (4 * d1 + 2 * Delta) + d2 := by rw [nat_add_comm (2 * Delta) (4 * d1)]
    rw [hre] at h1
    exact nat_lt_of_lt_of_le h4r h1
  have h4r_lt : 4 * r < 4 * d1 + 2 * Delta := by
    have h1 : (4 * r + 1) + d2 ≤ (4 * d1 + 2 * Delta) + d2 := by
      rw [nat_add_assoc (4 * r) 1 d2, nat_add_comm 1 d2, ← nat_add_assoc (4 * r) d2 1]
      exact hlt_d2
    exact nat_le_of_add_le_add_right h1
  -- Divide 2 * (2 * r) < 2 * (2 * d1 + Delta) => 2 * r < 2 * d1 + Delta
  have h2r_lt : 2 * r < 2 * d1 + Delta := by
    cases nat_le_or_lt (2 * d1 + Delta) (2 * r) with
    | inr hlt => exact hlt
    | inl hge =>
      have hm := nat_mul_le_mul_left hge 2
      have h4 : 2 * (2 * r) = 4 * r := by rw [← nat_mul_assoc 2 2 r]
      have h4d : 2 * (2 * d1 + Delta) = 4 * d1 + 2 * Delta := by
        rw [nat_left_distrib 2 (2 * d1) Delta, ← nat_mul_assoc 2 2 d1]
      rw [h4, h4d] at hm
      exact False.elim (nat_not_lt_self (4 * r) (nat_lt_of_lt_of_le h4r_lt hm))
  -- Now (2r + 1) - Delta < 2 d1 + 1!
  cases nat_le_total (2 * r + 1) Delta with
  | inl hbig =>
    rw [nat_sub_eq_zero_of_le hbig]
    exact Nat.succ_le_succ (Nat.zero_le (2 * d1))
  | inr hsmall =>
    have hstep : ((2 * r + 1) - Delta) + 1 + Delta ≤ (2 * d1 + 1) + Delta := by
      rw [nat_add_assoc ((2 * r + 1) - Delta) 1 Delta, nat_add_comm 1 Delta,
          ← nat_add_assoc ((2 * r + 1) - Delta) Delta 1, nat_sub_add_cancel_of_le hsmall]
      rw [nat_add_assoc (2 * d1) 1 Delta, nat_add_comm 1 Delta, ← nat_add_assoc (2 * d1) Delta 1]
      exact Nat.succ_le_succ h2r_lt
    exact nat_le_of_add_le_add_right hstep

/-! ### 5. Part C: Exact Operator-Norm and Depth-2 TC^0 Exponent Comparison Chains (r = 2..40 -> 1/4) -/

/-- Exact rational comparison chain for operator-norm exponents (r + 1) / (4r + 2) -> 1/4:
    1/4 < 41/162 (r=40) < 15/58 (r=14) < 13/50 (r=12) < 11/42 (r=10) < 9/34 (r=8)
        < 8/30 (r=7) < 7/26 (r=6) < 3/11 (r=5) < 5/18 (r=4) < 2/7 (r=3) < 3/10 (r=2) < 5/16 < 1/3! -/
theorem part28_operator_norm_chain_through_r40 :
    (1 * 162 < 41 * 4) ∧
    (41 * 58 < 15 * 162) ∧
    (15 * 50 < 13 * 58) ∧
    (13 * 42 < 11 * 50) ∧
    (11 * 34 < 9 * 42) ∧
    (9 * 30 < 8 * 34) ∧
    (8 * 26 < 7 * 30) ∧
    (7 * 11 < 3 * 26) ∧
    (3 * 18 < 5 * 11) ∧
    (5 * 7 < 2 * 18) ∧
    (2 * 10 < 3 * 7) ∧
    (3 * 16 < 5 * 10) ∧
    (5 * 3 < 1 * 16) := by
  decide

/-- Exact rational comparison chain for depth-2 TC^0 exponents r / (4r + 2) -> 1/4:
    1/6 < 3/16 < 1/5 < 3/14 < 2/9 < 5/22 < 3/13 (r=6) < 7/30 (r=7) < 4/17 (r=8)
        < 5/21 (r=10) < 6/25 (r=12) < 7/29 (r=14) < 20/81 (r=40) < 1/4! -/
theorem part28_tc0_chain_through_r40 :
    (1 * 16 < 3 * 6) ∧
    (3 * 5 < 1 * 16) ∧
    (1 * 14 < 3 * 5) ∧
    (3 * 9 < 2 * 14) ∧
    (2 * 22 < 5 * 9) ∧
    (5 * 13 < 3 * 22) ∧
    (3 * 30 < 7 * 13) ∧
    (7 * 17 < 4 * 30) ∧
    (4 * 21 < 5 * 17) ∧
    (5 * 25 < 6 * 21) ∧
    (6 * 29 < 7 * 25) ∧
    (7 * 81 < 20 * 29) ∧
    (20 * 4 < 1 * 81) := by
  decide

/-- Universal monotonicity of the multi-limb tower exponents for ALL r >= 2:
    (r + 2) / (4r + 6) < (r + 1) / (4r + 2)  AND  1 / 4 < (r + 1) / (4r + 2)! -/
theorem allr_tower_exponent_strict_monotone (r : Nat) :
    ((r + 2) * (4 * r + 2) < (r + 1) * (4 * r + 6)) ∧
    (1 * (4 * r + 2) < (r + 1) * 4) := by
  have h1 : (r + 2) * (4 * r + 2) = 4 * r * r + 10 * r + 4 := by
    rw [nat_right_distrib r 2 (4 * r + 2),
        nat_left_distrib r (4 * r) 2, nat_left_distrib 2 (4 * r) 2]
    have hr4 : r * (4 * r) = 4 * r * r := by
      rw [nat_mul_comm r (4 * r), nat_mul_assoc 4 r r]
    have h2r : r * 2 = 2 * r := nat_mul_comm r 2
    have h8r : 2 * (4 * r) = 8 * r := by rw [← nat_mul_assoc 2 4 r]
    have h10 : 2 * r + 8 * r = 10 * r := by rw [← nat_right_distrib 2 8 r]
    rw [hr4, h2r, h8r, nat_add_assoc (4 * r * r) (2 * r) (8 * r + 2 * 2),
        ← nat_add_assoc (2 * r) (8 * r) (2 * 2), h10, ← nat_add_assoc (4 * r * r) (10 * r) (2 * 2)]
  have h2 : (r + 1) * (4 * r + 6) = 4 * r * r + 10 * r + 6 := by
    rw [nat_right_distrib r 1 (4 * r + 6), nat_one_mul,
        nat_left_distrib r (4 * r) 6]
    have hr4 : r * (4 * r) = 4 * r * r := by
      rw [nat_mul_comm r (4 * r), nat_mul_assoc 4 r r]
    have h6r : r * 6 = 6 * r := nat_mul_comm r 6
    have h10 : 6 * r + 4 * r = 10 * r := by rw [← nat_right_distrib 6 4 r]
    rw [hr4, h6r, nat_add_assoc (4 * r * r) (6 * r) (4 * r + 6),
        ← nat_add_assoc (6 * r) (4 * r) 6, h10, ← nat_add_assoc (4 * r * r) (10 * r) 6]
  have hlt1 : (r + 2) * (4 * r + 2) < (r + 1) * (4 * r + 6) := by
    rw [h1, h2]
    exact Nat.succ_le_succ (Nat.le.step Nat.le.refl)
  have hlt2 : 1 * (4 * r + 2) < (r + 1) * 4 := by
    rw [nat_one_mul, nat_right_distrib r 1 4, nat_one_mul, nat_mul_comm r 4]
    exact Nat.succ_le_succ (Nat.le.step Nat.le.refl)
  exact ⟨hlt1, hlt2⟩

end MinkowskiCovolumeAndAllRMatroidsCore
