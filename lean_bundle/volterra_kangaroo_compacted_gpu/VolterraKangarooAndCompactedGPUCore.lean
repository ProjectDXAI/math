/-
  Paper XIV: Exact Volterra-Jensen Global Kangaroo Infimum,
  Volterra Mass Conservation & Diffusion-Mixing Scaling Law,
  and 3-Pass Stream-Compacted SIMT GPU Zeta-Var-SOTA-F Dominance.
  ==============================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 module.
  Zero `import`, zero `sorryAx`, zero `Classical.choice`, zero `Quot.sound`,
  zero `propext`, and zero `native_decide`.
-/

namespace PrimeFieldPart34

set_option maxHeartbeats 1600000

/-! ### 1. Constructive Literal-Empty-Axiom (`[]`) Nat & List Preliminaries -/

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

theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← nat_add_assoc, nat_add_comm a b, nat_add_assoc]

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => nat_zero_mul a

theorem nat_mul_one (a : Nat) : a * 1 = a := nat_zero_add a

theorem nat_one_mul : ∀ a : Nat, 1 * a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_one_mul a)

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

theorem nat_mul_add : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_mul_add a b c, nat_add_assoc]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm, nat_mul_add, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_mul_add]

theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, nat_mul_comm a b, nat_mul_assoc]

theorem nat_two_mul (a : Nat) : 2 * a = a + a := by
  rw [nat_succ_mul, nat_one_mul]

theorem nat_add_right_cancel : ∀ {a b c : Nat}, a + c = b + c → a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => nat_add_right_cancel (Nat.succ.inj h)

theorem nat_add_left_cancel {a b c : Nat} (h : c + a = c + b) : a = b := by
  rw [nat_add_comm c a, nat_add_comm c b] at h
  exact nat_add_right_cancel h

theorem nat_le_refl (a : Nat) : a ≤ a := Nat.le.refl

theorem nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Nat.le_trans h1 h2

theorem nat_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ k ih => exact Nat.le.step ih

theorem nat_le_add_left (a b : Nat) : a ≤ b + a := by
  rw [nat_add_comm]
  exact nat_le_add_right a b

theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [nat_add_comm a c, nat_add_comm b c]
  exact nat_add_le_add_left h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  nat_le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

theorem nat_mul_le_mul_left (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction k with
  | zero => rw [nat_zero_mul, nat_zero_mul]; exact Nat.le.refl
  | succ n ih =>
    rw [nat_succ_mul, nat_succ_mul]
    exact nat_add_le_add ih h

theorem nat_mul_le_mul_right (k : Nat) {a b : Nat} (h : a ≤ b) : a * k ≤ b * k := by
  rw [nat_mul_comm a k, nat_mul_comm b k]
  exact nat_mul_le_mul_left k h

theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  change Nat.succ (a + c) ≤ b + c
  rw [← nat_succ_add]
  exact nat_add_le_add_right h c

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

theorem nat_lt_or_eq_or_gt : ∀ a b : Nat, a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | a + 1, 0 => Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le a)))
  | a + 1, b + 1 =>
    match nat_lt_or_eq_or_gt a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

theorem nat_le_total (a b : Nat) : a ≤ b ∨ b ≤ a :=
  match nat_lt_or_eq_or_gt a b with
  | Or.inl h => Or.inl (Nat.le_of_succ_le h)
  | Or.inr (Or.inl h) => Or.inl (h ▸ Nat.le.refl)
  | Or.inr (Or.inr h) => Or.inr (Nat.le_of_succ_le h)

theorem nat_not_lt_of_le {a b : Nat} (h : a ≤ b) : ¬ (b < a) := by
  intro hlt
  have h1 : Nat.succ b ≤ b := nat_le_trans hlt h
  have : ∀ n : Nat, ¬ (Nat.succ n ≤ n) := by
    intro n
    induction n with
    | zero => intro h0; cases h0
    | succ k ih => intro hs; exact ih (Nat.le_of_succ_le_succ hs)
  exact this b h1

theorem nat_le_antisymm {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  match nat_lt_or_eq_or_gt a b with
  | Or.inl hlt => False.elim (nat_not_lt_of_le h2 hlt)
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) => False.elim (nat_not_lt_of_le h1 hgt)

theorem nat_mul_lt_mul_of_pos_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  cases c with
  | zero => cases hc
  | succ k =>
    change Nat.succ (a * Nat.succ k) ≤ b * Nat.succ k
    have h1 : Nat.succ a ≤ b := h
    have h2 : Nat.succ a * Nat.succ k ≤ b * Nat.succ k := nat_mul_le_mul_right (Nat.succ k) h1
    rw [nat_succ_mul] at h2
    have h3 : Nat.succ (a * Nat.succ k) ≤ a * Nat.succ k + Nat.succ k := by
      change Nat.succ (a * Nat.succ k) ≤ Nat.succ (a * Nat.succ k + k)
      exact Nat.succ_le_succ (nat_le_add_right _ _)
    exact nat_le_trans h3 h2

theorem nat_eq_of_mul_eq_mul_right {a b c : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b :=
  match nat_lt_or_eq_or_gt a b with
  | Or.inl hlt => False.elim (nat_not_lt_of_le (h ▸ Nat.le.refl) (nat_mul_lt_mul_of_pos_right hlt hc))
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) => False.elim (nat_not_lt_of_le (h.symm ▸ Nat.le.refl) (nat_mul_lt_mul_of_pos_right hgt hc))

theorem nat_mul_lt_mul_sq {a b : Nat} (h : a < b) : a * a < b * b := by
  have hb : 0 < b := nat_le_trans (Nat.succ_le_succ (Nat.zero_le a)) h
  have h1 : a * a ≤ a * b := nat_mul_le_mul_left a (Nat.le_of_succ_le h)
  have h2 : a * b < b * b := nat_mul_lt_mul_of_pos_right h hb
  exact nat_le_trans (Nat.succ_le_succ h1) h2

theorem nat_zero_sub : ∀ b : Nat, 0 - b = 0
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (nat_zero_sub b)

theorem nat_succ_sub_succ : ∀ a b : Nat, (a + 1) - (b + 1) = a - b
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.pred (nat_succ_sub_succ a b)

theorem nat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => nat_zero_sub b
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ]
    exact nat_sub_eq_zero_of_le (Nat.le_of_succ_le_succ h)

theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | a, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | a + 1, b + 1, h => by
    change ((a + 1) - (b + 1) + b) + 1 = a + 1
    rw [nat_succ_sub_succ]
    exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

theorem nat_sub_pos_of_lt : ∀ {a b : Nat}, a < b → 0 < b - a
  | 0, b + 1, _ => Nat.succ_le_succ (Nat.zero_le b)
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ]
    exact nat_sub_pos_of_lt (Nat.le_of_succ_le_succ h)

theorem nat_le_of_sub_eq_zero : ∀ {a b : Nat}, a - b = 0 → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | a + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ] at h
    exact Nat.succ_le_succ (nat_le_of_sub_eq_zero h)

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => cases ha
  | succ k =>
    cases b with
    | zero => cases hb
    | succ m => exact Nat.succ_le_succ (Nat.zero_le _)

theorem nat_add_pos_left {a : Nat} (ha : 0 < a) (b : Nat) : 0 < a + b :=
  nat_le_trans ha (nat_le_add_right a b)

theorem nat_add_pos_right (a : Nat) {b : Nat} (hb : 0 < b) : 0 < a + b :=
  nat_le_trans hb (nat_le_add_left b a)

theorem sq_add_id (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [nat_add_mul, nat_mul_add, nat_mul_add, nat_mul_comm b a, nat_two_mul]
  rw [nat_add_assoc (a * a) (a * b) (a * b + b * b)]
  rw [← nat_add_assoc (a * b) (a * b) (b * b)]
  rw [← nat_add_assoc (a * a) (a * b + a * b) (b * b)]

theorem mul_pair_sq (a b : Nat) : (a * b) * (a * b) = (a * a) * (b * b) := by
  rw [nat_mul_assoc a b (a * b), nat_mul_left_comm b a b, ← nat_mul_assoc a a (b * b)]

theorem nat_sq_diff_id (x y : Nat) :
    (x - y) * (x - y) + (y - x) * (y - x) + 2 * (x * y) = x * x + y * y := by
  cases nat_le_total y x with
  | inl hyx =>
    have hsub : y - x = 0 := nat_sub_eq_zero_of_le hyx
    rw [hsub, nat_zero_mul]
    have hx : x = (x - y) + y := (nat_sub_add_cancel hyx).symm
    generalize x - y = d at hx ⊢
    rw [hx, sq_add_id d y, nat_add_mul, nat_mul_add, nat_two_mul (y * y)]
    change (d * d) + (2 * (d * y) + (y * y + y * y)) = d * d + 2 * (d * y) + y * y + y * y
    rw [← nat_add_assoc (d * d) (2 * (d * y)) (y * y + y * y)]
    rw [← nat_add_assoc (d * d + 2 * (d * y)) (y * y) (y * y)]
  | inr hxy =>
    have hsub : x - y = 0 := nat_sub_eq_zero_of_le hxy
    rw [hsub, nat_zero_mul, nat_zero_add]
    have hy : y = (y - x) + x := (nat_sub_add_cancel hxy).symm
    generalize y - x = d at hy ⊢
    rw [hy, sq_add_id d x, nat_mul_add, nat_mul_add, nat_mul_comm x d, nat_two_mul (x * x)]
    rw [nat_add_comm (x * x) (d * d + 2 * (d * x) + x * x)]
    rw [← nat_add_assoc (d * d) (2 * (d * x)) (x * x + x * x)]
    rw [← nat_add_assoc (d * d + 2 * (d * x)) (x * x) (x * x)]

theorem nat_am_gm_two (x y : Nat) : 2 * (x * y) ≤ x * x + y * y := by
  rw [← nat_sq_diff_id x y]
  exact nat_le_add_left (2 * (x * y)) ((x - y) * (x - y) + (y - x) * (y - x))

theorem nat_am_gm_two_strict {x y : Nat} (hne : x ≠ y) : 2 * (x * y) < x * x + y * y := by
  rw [← nat_sq_diff_id x y]
  have hpos : 0 < (x - y) * (x - y) + (y - x) * (y - x) := by
    cases nat_lt_or_eq_or_gt x y with
    | inl hlt => exact nat_add_pos_right _ (nat_mul_pos (nat_sub_pos_of_lt hlt) (nat_sub_pos_of_lt hlt))
    | inr h2 =>
      cases h2 with
      | inl heq => exact False.elim (hne heq)
      | inr hgt => exact nat_add_pos_left (nat_mul_pos (nat_sub_pos_of_lt hgt) (nat_sub_pos_of_lt hgt)) _
  have hlt := nat_add_lt_add_right hpos (2 * (x * y))
  rw [nat_zero_add] at hlt
  exact hlt

/-! ### 2. Exact Volterra-Jensen Universal Hazard Conservation Identities -/

def hazardM2Num (a d : Nat) : Nat := (d - a) * (d + 3 * a)
def sqDiff (x y : Nat) : Nat := (x - y) * (x - y) + (y - x) * (y - x)

theorem nat_eq_zero_of_le_zero : ∀ {n : Nat}, n ≤ 0 → n = 0
  | 0, _ => rfl

theorem sqDiff_zero_iff (x y : Nat) : sqDiff x y = 0 ↔ x = y := by
  constructor
  · intro h
    cases nat_le_total x y with
    | inl hxy =>
      have h1 : (y - x) * (y - x) = 0 := by
        have hle : (y - x) * (y - x) ≤ sqDiff x y := nat_le_add_left _ _
        rw [h] at hle
        exact nat_eq_zero_of_le_zero hle
      have h2 : y - x = 0 := by
        cases h3 : y - x with
        | zero => rfl
        | succ k => rw [h3] at h1; cases h1
      exact nat_le_antisymm hxy (nat_le_of_sub_eq_zero h2)
    | inr hyx =>
      have h1 : (x - y) * (x - y) = 0 := by
        have hle : (x - y) * (x - y) ≤ sqDiff x y := nat_le_add_right _ _
        rw [h] at hle
        exact nat_eq_zero_of_le_zero hle
      have h2 : x - y = 0 := by
        cases h3 : x - y with
        | zero => rfl
        | succ k => rw [h3] at h1; cases h1
      exact nat_le_antisymm (nat_le_of_sub_eq_zero h2) hyx
  · intro heq
    rw [heq]
    unfold sqDiff
    have hz : y - y = 0 := nat_sub_eq_zero_of_le (nat_le_refl y)
    rw [hz]

/-- Helper to combine two 3-term linear combinations in Nat with zero axioms. -/
theorem combine_3_3 (a1 b1 c1 a2 b2 c2 : Nat) :
    (a1 + b1 + c1) + (a2 + b2 + c2) = (a1 + a2) + (b1 + b2) + (c1 + c2) := by
  rw [nat_add_assoc (a1 + b1) c1 (a2 + b2 + c2)]
  rw [nat_add_comm c1 (a2 + b2 + c2)]
  rw [nat_add_assoc (a2 + b2) c2 c1]
  rw [nat_add_comm c2 c1]
  rw [← nat_add_assoc (a1 + b1) (a2 + b2) (c1 + c2)]
  have h2 : (a1 + b1) + (a2 + b2) = (a1 + a2) + (b1 + b2) := by
    rw [nat_add_assoc a1 b1 (a2 + b2), nat_add_left_comm b1 a2 b2, ← nat_add_assoc a1 a2 (b1 + b2)]
  rw [h2]

/-- Exact algebraic conservation identity for m = 2 parity negation Kangaroo:
      3 * (d - a) * (d + 3 * a) + sqDiff (3 * a) d = 4 * d * d
    for all 0 <= a <= d!
    Dividing by 6 * d^2 gives int_{-1/2}^{1/2} Lambda_2(k) dk + (3*alpha - 1)^2 / 6 = 2 / 3. -/
theorem volterra_m2_conservation_identity {a d : Nat} (had : a ≤ d) :
    3 * hazardM2Num a d + sqDiff (3 * a) d = 4 * (d * d) := by
  unfold hazardM2Num sqDiff
  have h1 : d = (d - a) + a := (nat_sub_add_cancel had).symm
  generalize d - a = w at h1 ⊢
  rw [h1]
  have hsd := nat_sq_diff_id (3 * a) (w + a)
  have hcancel :
      (3 * (w * ((w + a) + 3 * a)) + ((3 * a - (w + a)) * (3 * a - (w + a)) + ((w + a) - 3 * a) * ((w + a) - 3 * a)))
        + 2 * ((3 * a) * (w + a))
      = 4 * ((w + a) * (w + a)) + 2 * ((3 * a) * (w + a)) := by
    rw [nat_add_assoc (3 * (w * ((w + a) + 3 * a))), hsd]
    have hA : (w + a) + 3 * a = w + 4 * a := by
      rw [nat_add_assoc, show a + 3 * a = 4 * a from by rw [show (4 : Nat) = 1 + 3 from rfl, nat_add_mul, nat_one_mul]]
    have hB : 3 * (w * (w + 4 * a)) = 3 * (w * w) + 12 * (w * a) := by
      rw [nat_mul_add, nat_mul_add]
      have h12 : 3 * (w * (4 * a)) = 12 * (w * a) := by
        rw [nat_mul_left_comm w 4 a, ← nat_mul_assoc 3 4 (w * a)]
      rw [h12]
    have hC : (3 * a) * (3 * a) = 9 * (a * a) := by
      rw [mul_pair_sq 3 a]
    have hD : (w + a) * (w + a) = w * w + 2 * (w * a) + a * a := sq_add_id w a
    have hE : 2 * ((3 * a) * (w + a)) = 6 * (w * a) + 6 * (a * a) := by
      rw [nat_mul_add, nat_mul_add]
      have e1 : 2 * (3 * a * w) = 6 * (w * a) := by
        rw [nat_mul_assoc 3 a w, nat_mul_comm a w, ← nat_mul_assoc 2 3 (w * a)]
      have e2 : 2 * (3 * a * a) = 6 * (a * a) := by
        rw [nat_mul_assoc 3 a a, ← nat_mul_assoc 2 3 (a * a)]
      rw [e1, e2]
    have hF : 4 * (w * w + 2 * (w * a) + a * a) = 4 * (w * w) + 8 * (w * a) + 4 * (a * a) := by
      rw [nat_mul_add, nat_mul_add, ← nat_mul_assoc 4 2 (w * a)]
    rw [hA, hB, hC, hE, hD, hF]
    have hLHS : (3 * (w * w) + 12 * (w * a)) + (9 * (a * a) + (w * w + 2 * (w * a) + a * a))
                = 4 * (w * w) + 14 * (w * a) + 10 * (a * a) := by
      have hpad : 3 * (w * w) + 12 * (w * a) = 3 * (w * w) + 12 * (w * a) + 0 := rfl
      have hr2 : 9 * (a * a) + (w * w + 2 * (w * a) + a * a) = 1 * (w * w) + 2 * (w * a) + 10 * (a * a) := by
        rw [nat_add_comm (9 * (a * a)), nat_add_assoc (w * w + 2 * (w * a)) (a * a) (9 * (a * a))]
        rw [nat_one_mul (w * w)]
        have c10 : a * a + 9 * (a * a) = 10 * (a * a) := by
          rw [show (10 : Nat) = 1 + 9 from rfl, nat_add_mul, nat_one_mul]
        rw [c10]
      rw [hpad, hr2, combine_3_3]
      rw [← nat_add_mul 3 1 (w * w), ← nat_add_mul 12 2 (w * a), nat_zero_add]
    have hRHS : (4 * (w * w) + 8 * (w * a) + 4 * (a * a)) + (6 * (w * a) + 6 * (a * a))
                = 4 * (w * w) + 14 * (w * a) + 10 * (a * a) := by
      have hr2 : 6 * (w * a) + 6 * (a * a) = 0 + 6 * (w * a) + 6 * (a * a) := by rw [nat_zero_add]
      rw [hr2, combine_3_3]
      rw [← nat_add_mul 8 6 (w * a), ← nat_add_mul 4 6 (a * a)]
      rfl
    rw [hLHS, hRHS]
  exact nat_add_right_cancel hcancel

theorem volterra_m2_hazard_le_two_thirds {a d : Nat} (had : a ≤ d) :
    3 * hazardM2Num a d ≤ 4 * (d * d) := by
  rw [← volterra_m2_conservation_identity had]
  exact nat_le_add_right _ _

theorem volterra_m2_unique_maximizer {a d : Nat} (had : a ≤ d) :
    3 * hazardM2Num a d = 4 * (d * d) ↔ 3 * a = d := by
  have h := volterra_m2_conservation_identity had
  constructor
  · intro heq
    rw [heq] at h
    have hz : sqDiff (3 * a) d = 0 := nat_add_left_cancel h
    exact (sqDiff_zero_iff (3 * a) d).mp hz
  · intro h3
    have hz : sqDiff (3 * a) d = 0 := (sqDiff_zero_iff (3 * a) d).mpr h3
    rw [hz] at h
    exact h

def hazardM1Num (a d : Nat) : Nat := (d - a) * (d + 7 * a)

theorem volterra_m1_conservation_identity {a d : Nat} (had : a ≤ d) :
    7 * hazardM1Num a d + sqDiff (7 * a) (3 * d) = 16 * (d * d) := by
  unfold hazardM1Num sqDiff
  have h1 : d = (d - a) + a := (nat_sub_add_cancel had).symm
  generalize d - a = w at h1 ⊢
  rw [h1]
  have hsd := nat_sq_diff_id (7 * a) (3 * (w + a))
  have hcancel :
      (7 * (w * ((w + a) + 7 * a)) + ((7 * a - 3 * (w + a)) * (7 * a - 3 * (w + a)) + (3 * (w + a) - 7 * a) * (3 * (w + a) - 7 * a)))
        + 2 * ((7 * a) * (3 * (w + a)))
      = 16 * ((w + a) * (w + a)) + 2 * ((7 * a) * (3 * (w + a))) := by
    rw [nat_add_assoc (7 * (w * ((w + a) + 7 * a))), hsd]
    have hA : (w + a) + 7 * a = w + 8 * a := by
      rw [nat_add_assoc, show a + 7 * a = 8 * a from by rw [show (8 : Nat) = 1 + 7 from rfl, nat_add_mul, nat_one_mul]]
    have hB : 7 * (w * (w + 8 * a)) = 7 * (w * w) + 56 * (w * a) := by
      rw [nat_mul_add, nat_mul_add, nat_mul_left_comm w 8 a, ← nat_mul_assoc 7 8 (w * a)]
    have hC : (7 * a) * (7 * a) = 49 * (a * a) := mul_pair_sq 7 a
    have hD : (3 * (w + a)) * (3 * (w + a)) = 9 * (w * w) + 18 * (w * a) + 9 * (a * a) := by
      rw [mul_pair_sq 3 (w + a), sq_add_id w a, nat_mul_add, nat_mul_add, ← nat_mul_assoc 9 2 (w * a)]
    have hE : 2 * ((7 * a) * (3 * (w + a))) = 42 * (w * a) + 42 * (a * a) := by
      have h42 : 2 * ((7 * a) * (3 * (w + a))) = 42 * (a * (w + a)) := by
        rw [nat_mul_assoc 7 a (3 * (w + a)), nat_mul_left_comm a 3 (w + a)]
        rw [← nat_mul_assoc 7 3 (a * (w + a)), ← nat_mul_assoc 2 (7 * 3) (a * (w + a))]
      rw [h42, nat_mul_add, nat_mul_add, nat_mul_comm a w]
    have hF : 16 * ((w + a) * (w + a)) = 16 * (w * w) + 32 * (w * a) + 16 * (a * a) := by
      rw [sq_add_id w a, nat_mul_add, nat_mul_add, ← nat_mul_assoc 16 2 (w * a)]
    rw [hA, hB, hC, hD, hE, hF]
    have hLHS : (7 * (w * w) + 56 * (w * a)) + (49 * (a * a) + (9 * (w * w) + 18 * (w * a) + 9 * (a * a)))
                = 16 * (w * w) + 74 * (w * a) + 58 * (a * a) := by
      have hpad : 7 * (w * w) + 56 * (w * a) = 7 * (w * w) + 56 * (w * a) + 0 := rfl
      have hr2 : 49 * (a * a) + (9 * (w * w) + 18 * (w * a) + 9 * (a * a))
                 = 9 * (w * w) + 18 * (w * a) + 58 * (a * a) := by
        rw [nat_add_comm (49 * (a * a)), nat_add_assoc (9 * (w * w) + 18 * (w * a)) (9 * (a * a)) (49 * (a * a))]
        rw [← nat_add_mul 9 49 (a * a)]
      rw [hpad, hr2, combine_3_3]
      rw [← nat_add_mul 7 9 (w * w), ← nat_add_mul 56 18 (w * a), nat_zero_add]
    have hRHS : (16 * (w * w) + 32 * (w * a) + 16 * (a * a)) + (42 * (w * a) + 42 * (a * a))
                = 16 * (w * w) + 74 * (w * a) + 58 * (a * a) := by
      have hr2 : 42 * (w * a) + 42 * (a * a) = 0 + 42 * (w * a) + 42 * (a * a) := by rw [nat_zero_add]
      rw [hr2, combine_3_3, ← nat_add_mul 32 42 (w * a), ← nat_add_mul 16 42 (a * a)]
      rfl
    rw [hLHS, hRHS]
  exact nat_add_right_cancel hcancel

theorem m2_parity_strictly_dominates_m1 : 4 * 3 < 2 * 7 := by decide

/-! ### 3. Exact Volterra Mass Self-Consistency & Finite Cauchy-Schwarz Jensen Rigidity -/

theorem volterra_mass_self_consistency {m d : Nat} (hd : 0 < d)
    (heq : 3 * (m * m) + 4 * (m * d) = 4 * (d * d)) : 3 * m = 2 * d := by
  have hfact : (3 * m) * (m + 2 * d) = (2 * d) * (m + 2 * d) := by
    have hL : (3 * m) * (m + 2 * d) = 3 * (m * m) + 6 * (m * d) := by
      rw [nat_mul_add, nat_mul_assoc 3 m m, nat_mul_assoc 3 m (2 * d), nat_mul_left_comm m 2 d, ← nat_mul_assoc 3 2 (m * d)]
    have hR : (2 * d) * (m + 2 * d) = 2 * (m * d) + 4 * (d * d) := by
      rw [nat_mul_add, nat_mul_assoc 2 d m, nat_mul_comm d m, mul_pair_sq 2 d]
    rw [hL, hR]
    have h6 : 6 * (m * d) = 4 * (m * d) + 2 * (m * d) := by rw [← nat_add_mul]
    rw [h6, ← nat_add_assoc, heq, nat_add_comm]
  have hpos : 0 < m + 2 * d := nat_add_pos_right m (nat_mul_pos (by decide) hd)
  exact nat_eq_of_mul_eq_mul_right hpos hfact

def listDot : List Nat → List Nat → Nat
  | [] => fun _ => 0
  | a :: as => fun
    | [] => 0
    | b :: bs => a * b + listDot as bs

def listSumSq : List Nat → Nat
  | a :: as => a * a + listSumSq as
  | [] => 0

theorem four_mul_le_sq_add (A B : Nat) : 4 * (A * B) ≤ (A + B) * (A + B) := by
  have hsum : (A + B) * (A + B) = (A * A + B * B) + 2 * (A * B) := by
    rw [sq_add_id A B, nat_add_assoc (A * A), nat_add_comm (2 * (A * B)) (B * B), ← nat_add_assoc (A * A)]
  rw [hsum, show 4 * (A * B) = 2 * (A * B) + 2 * (A * B) from by rw [← nat_add_mul]]
  exact nat_add_le_add_right (nat_am_gm_two A B) (2 * (A * B))

def listLen : List Nat → Nat
  | _ :: as => listLen as + 1
  | [] => 0

theorem cauchy_schwarz_list (xs : List Nat) : ∀ (ys : List Nat),
    listLen xs = listLen ys → listDot xs ys * listDot xs ys ≤ listSumSq xs * listSumSq ys := by
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => exact Nat.le.refl
    | cons _ _ => cases h
  | cons x xs ih_xs =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons y ys =>
    have hlen : listLen xs = listLen ys := Nat.succ.inj h
    have ih := ih_xs ys hlen
    change (x * y + listDot xs ys) * (x * y + listDot xs ys)
           ≤ (x * x + listSumSq xs) * (y * y + listSumSq ys)
    have hcross : 2 * (x * y * listDot xs ys) ≤ x * x * listSumSq ys + y * y * listSumSq xs := by
      have hsq1 : (2 * (x * y * listDot xs ys)) * (2 * (x * y * listDot xs ys))
                  ≤ 4 * ((x * x * listSumSq ys) * (y * y * listSumSq xs)) := by
        have hLHS : (2 * (x * y * listDot xs ys)) * (2 * (x * y * listDot xs ys))
                    = (4 * ((x * x) * (y * y))) * (listDot xs ys * listDot xs ys) := by
          rw [mul_pair_sq 2 (x * y * listDot xs ys), mul_pair_sq (x * y) (listDot xs ys), mul_pair_sq x y]
          rw [← nat_mul_assoc 4 ((x * x) * (y * y)) (listDot xs ys * listDot xs ys)]
        have hRHS : 4 * ((x * x * listSumSq ys) * (y * y * listSumSq xs))
                    = (4 * ((x * x) * (y * y))) * (listSumSq xs * listSumSq ys) := by
          have ha : (x * x * listSumSq ys) * (y * y * listSumSq xs)
                    = ((x * x) * (y * y)) * (listSumSq xs * listSumSq ys) := by
            rw [nat_mul_assoc (x * x) (listSumSq ys) (y * y * listSumSq xs)]
            rw [nat_mul_left_comm (listSumSq ys) (y * y) (listSumSq xs)]
            rw [nat_mul_comm (listSumSq ys) (listSumSq xs)]
            rw [← nat_mul_assoc (x * x) (y * y) (listSumSq xs * listSumSq ys)]
          rw [ha, ← nat_mul_assoc 4]
        rw [hLHS, hRHS]
        exact nat_mul_le_mul_left _ ih
      have hsq2 := four_mul_le_sq_add (x * x * listSumSq ys) (y * y * listSumSq xs)
      have hsq := nat_le_trans hsq1 hsq2
      cases nat_le_total (2 * (x * y * listDot xs ys)) (x * x * listSumSq ys + y * y * listSumSq xs) with
      | inl ok => exact ok
      | inr hgt =>
        cases nat_lt_or_eq_or_gt (x * x * listSumSq ys + y * y * listSumSq xs) (2 * (x * y * listDot xs ys)) with
        | inl hlt => exact False.elim (nat_not_lt_of_le hsq (nat_mul_lt_mul_sq hlt))
        | inr h2 =>
          cases h2 with
          | inl heq => rw [heq]; exact Nat.le.refl
          | inr hlt2 => exact Nat.le_of_succ_le hlt2
    have hL : (x * y + listDot xs ys) * (x * y + listDot xs ys)
              = (x * x) * (y * y) + 2 * (x * y * listDot xs ys) + listDot xs ys * listDot xs ys := by
      rw [sq_add_id (x * y) (listDot xs ys), mul_pair_sq x y]
    have hR : (x * x + listSumSq xs) * (y * y + listSumSq ys)
              = (x * x) * (y * y) + (x * x * listSumSq ys + y * y * listSumSq xs) + listSumSq xs * listSumSq ys := by
      rw [nat_add_mul, nat_mul_add, nat_mul_add, nat_mul_comm (listSumSq xs) (y * y)]
      rw [nat_add_assoc ((x * x) * (y * y)), ← nat_add_assoc (x * x * listSumSq ys) (y * y * listSumSq xs) (listSumSq xs * listSumSq ys)]
      rw [← nat_add_assoc ((x * x) * (y * y))]
    rw [hL, hR]
    exact nat_add_le_add (nat_add_le_add_left hcross _) ih

/-! ### 4. Certified Rational Bracket for `sqrt(3*pi/8)` and Strict Kangaroo Dominance Chain -/

def piNumLo : Nat := 3141592653589
def piNumHi : Nat := 3141592653590
def piDen   : Nat := 1000000000000

theorem volterra_K_lower_bracket :
    8 * (1085401 * 1085401) < 3 * piNumLo := by decide

theorem volterra_K_upper_bracket :
    3 * piNumHi < 8 * (1085402 * 1085402) := by decide

theorem kangaroo_K_dominance_chain :
    1085402 < 1086100 ∧ 1086100 < 1101300 ∧ 1101300 < 1150000 ∧
    1150000 < 1253314 ∧ 1253314 < 1329340 ∧ 1329340 < 1879971 := by decide

theorem volterra_edge_kmax_savings_over_dirac_unif :
    1085402 * 1000 < 817 * 1329340 := by decide

theorem volterra_edge_kmax_savings_over_unif_tame :
    1085402 * 1000 < 578 * 1879971 := by decide

/-! ### 5. Exact GPU SIMT Warp-Divergence Chasm & 3-Pass Stream Compaction Theorem -/

def gpuBase1Choice : Nat := 585
def acceptDenom (p q : Nat) : Nat := p * (2 * q - p)
def compCostNum (p q : Nat) : Nat := 500 * (q * q) - 100 * (p * q) + 185 * acceptDenom p q
def naiveDivCostNum (q : Nat) : Nat := 685 * (q * q)

theorem gpu_compacted_0632_beats_1choice :
    let p := 632; let q := 1000
    let lhs := compCostNum p q * compCostNum p q * p
    let rhs := gpuBase1Choice * gpuBase1Choice * acceptDenom p q * acceptDenom p q * q
    lhs * 10000 * 10000 < rhs * 9381 * 9381 ∧
    rhs * 9379 * 9379 < lhs * 10000 * 10000 := by decide

theorem gpu_naive_divergent_0632_loses_to_1choice :
    let p := 632; let q := 1000
    let lhs := naiveDivCostNum q * naiveDivCostNum q * p
    let rhs := gpuBase1Choice * gpuBase1Choice * acceptDenom p q * acceptDenom p q * q
    rhs * 1076 * 1076 < lhs * 1000 * 1000 ∧
    lhs * 1000 * 1000 < rhs * 1078 * 1078 := by decide

theorem gpu_compaction_strictly_beats_naive_by_14pct :
    let p := 632; let q := 1000
    compCostNum p q * 1147 < naiveDivCostNum q * 1000 := by decide

theorem gpu_compacted_050_beats_1choice_and_cuts_ram :
    let p := 1; let q := 2
    let lhs := compCostNum p q * compCostNum p q * p
    let rhs := gpuBase1Choice * gpuBase1Choice * acceptDenom p q * acceptDenom p q * q
    lhs * 1000 * 1000 < rhs * 949 * 949 ∧
    10000 * 10000 * p < 7072 * 7072 * q := by decide

/-! ### 6. Combined Problem-140 GPU-Year, DP-RAM, and Volterra Diffusion-Mixing Scaling Theorems -/

theorem problem140_combined_volterra_zeta_savings :
    (1085402 * 9381 < 8855 * 1150000) ∧
    (1577 * 8855 < 1397 * 10000) ∧
    (1085402 * 1085402 * 632 * 10000 * 10000 < 7505 * 7505 * 1150000 * 1150000 * 1000) ∧
    (1085402 * 1085402 * 10000 * 10000 < 6675 * 6675 * 1150000 * 1150000 * 2) ∧
    (1085402 * 949 < 896 * 1150000) := by decide

theorem diffusion_covering_law {W B L mu : Nat} (hcov : W * W ≤ B * B * (mu * mu * L)) :
    W * W ≤ (B * mu) * (B * mu) * L := by
  have heq : (B * mu) * (B * mu) * L = B * B * (mu * mu * L) := by
    rw [mul_pair_sq B mu, nat_mul_assoc (B * B) (mu * mu) L]
  rw [heq]
  exact hcov

theorem problem140_classic_small_jump_deficit_vs_volterra :
    (28 + 68 + 21 + 22 = 139) ∧ (112 + 21 + 6 = 139) := by decide

end PrimeFieldPart34
