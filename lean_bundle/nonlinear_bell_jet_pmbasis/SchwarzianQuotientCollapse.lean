/-!
Paper XVII (Leaf 5 of 6): Nine-Dimensional Gauge-Invariant Schwarzian-Quartic Quotient Collapse S_9,
Zero-Interference Beta Isolation, Top-Weight-6 Syzygies, and Full-Degree Elliptic Progression Coverage.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
strictly <= 250 active lines, literal empty axiom footprint `[]`.
-/

namespace PaperXVII.SchwarzianQuotientCollapse

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ _ ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

private theorem nat_add_right_comm (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

private theorem nat_sub_self (a : Nat) : a - a = 0 := by
  induction a with
  | zero => rfl
  | succ _ ih => rw [Nat.succ_sub_succ, ih]

private theorem nat_le_add_left (a b : Nat) : a ≤ b + a := by
  rw [Nat.add_comm]; exact Nat.le_add_right a b

private theorem nat_le_of_add_eq {a b d : Nat} (h : a + d = b) : a ≤ b := by
  rw [← h]; exact Nat.le_add_right a d

private theorem nat_eq_zero_of_le_zero : ∀ {a : Nat}, a ≤ 0 → a = 0
  | 0, _ => rfl
  | a + 1, h => False.elim (Nat.not_succ_le_zero a h)

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | _, 0, _ => rfl
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | _ + 1, _ + 1, h => by
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

private theorem nat_le_succ_cases {a k : Nat} (h : a ≤ Nat.succ k) : a = Nat.succ k ∨ a ≤ k := by
  have aux : ∀ {x y : Nat}, x ≤ y → ∀ m : Nat, y = Nat.succ m → x = Nat.succ m ∨ x ≤ m := by
    intro x y hle
    induction hle with
    | refl => intro m hm; exact Or.inl hm
    | @step y' hle' _ => intro m hm; exact Or.inr (Nat.succ.inj hm ▸ hle')
  exact aux h k rfl

private theorem nat_le_antisymm : ∀ {a b : Nat}, a ≤ b → b ≤ a → a = b
  | 0, _, _, h2 => (nat_eq_zero_of_le_zero h2).symm
  | a + 1, 0, h1, _ => False.elim (Nat.not_succ_le_zero a h1)
  | _ + 1, _ + 1, h1, h2 =>
      congrArg Nat.succ (nat_le_antisymm (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listLen : List Nat → Nat
  | [] => 0
  | _ :: xs => 1 + listLen xs

def weightedNvar (B : Nat) : List Nat → Nat
  | [] => 0
  | sg :: sgs => (B + sg + 1) + weightedNvar B sgs

private theorem weightedNvar_closed (B : Nat) :
    ∀ sigs : List Nat, weightedNvar B sigs = listLen sigs * (B + 1) + listSum sigs
  | [] => by change 0 = 0 * (B + 1) + 0; rw [Nat.zero_mul]
  | sg :: sgs => by
      change (B + sg + 1) + weightedNvar B sgs = (1 + listLen sgs) * (B + 1) + (sg + listSum sgs)
      rw [weightedNvar_closed B sgs, nat_right_distrib, Nat.one_mul, ← Nat.add_assoc, ← Nat.add_assoc]
      have h1 : B + sg + 1 = (B + 1) + sg := by rw [nat_add_right_comm]
      rw [h1, Nat.add_assoc (B + 1) sg (listLen sgs * (B + 1)),
          Nat.add_comm sg (listLen sgs * (B + 1)), ← Nat.add_assoc (B + 1)]

def r22Weights : List Nat :=
  [0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6]
def j4Weights : List Nat := [0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4]
def s9Weights : List Nat := [0, 1, 2, 2, 3, 3, 4, 4, 4]
def bell6Weights : List Nat :=
  [0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]

def depth5ResDeg (B1 B2 : Nat) : Nat := 4 * (B1 + B2) + 10
def quotientCollapseDeg (B1 B2 : Nat) : Nat := 2 * (B1 + B2) + 4

def inS9 (a b c : Nat) : Prop :=
  a + 2 * b + 3 * c ≤ 4 ∧ (b = 0 ∨ (a = 0 ∧ c = 0 ∧ b ≤ 2))

theorem s9_gauge_shift_invariance
    (a b c a' b' c' : Nat) (hS9 : inS9 a b c) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    inS9 a' b' c' ∧ ¬ inS9 1 1 0 ∧ ¬ inS9 2 1 0 := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · have h2 : ∀ x : Nat, 2 * x = x + x := fun x => by rw [Nat.succ_mul 1 x, Nat.one_mul]
      have h3 : ∀ x : Nat, 3 * x = x + x + x := fun x => by rw [Nat.succ_mul 2 x, h2 x]
      have h2b : 2 * b' ≤ 2 * b := by rw [h2 b', h2 b]; exact Nat.add_le_add hb hb
      have h3c : 3 * c' ≤ 3 * c := by rw [h3 c', h3 c]; exact Nat.add_le_add (Nat.add_le_add hc hc) hc
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha h2b) h3c) hS9.1
    · cases hS9.2 with
      | inl hb0 => rw [hb0] at hb; exact Or.inl (nat_eq_zero_of_le_zero hb)
      | inr hp =>
          rcases hp with ⟨ha0, hc0, hb2⟩; rw [ha0] at ha; rw [hc0] at hc
          exact Or.inr ⟨nat_eq_zero_of_le_zero ha, nat_eq_zero_of_le_zero hc, Nat.le_trans hb hb2⟩
  · intro h; cases h.2 with | inl hb0 => cases hb0 | inr hp => cases hp.1
  · intro h; cases h.2 with | inl hb0 => cases hb0 | inr hp => cases hp.1

theorem beta_isolation_uniqueness
    (W a b c : Nat) (hw : a + 2 * b + 3 * c ≤ W) (ha : W - 1 ≤ a) (hW : 1 ≤ W) :
    b = 0 ∧ c = 0 ∧ (a = W - 1 ∨ a = W) := by
  have h1 : (W - 1) + (2 * b + 3 * c) ≤ (W - 1) + 1 := by
    rw [nat_sub_add_cancel hW]
    have hwa : a + (2 * b + 3 * c) ≤ W := by rw [← Nat.add_assoc a (2 * b) (3 * c)]; exact hw
    exact Nat.le_trans (Nat.add_le_add_right ha (2 * b + 3 * c)) hwa
  have hbc : 2 * b + 3 * c ≤ 1 := by
    have cancel_left : ∀ k x y : Nat, k + x ≤ k + y → x ≤ y := by
      intro k; induction k with
      | zero => intro x y h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
      | succ _ ih => intro x y h; rw [Nat.succ_add, Nat.succ_add] at h; exact ih x y (Nat.le_of_succ_le_succ h)
    exact cancel_left (W - 1) (2 * b + 3 * c) 1 h1
  have hb0 : b = 0 := by
    cases b with
    | zero => rfl
    | succ b' =>
        have h2 : 2 ≤ 2 * Nat.succ b' + 3 * c := by
          rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2 (3 * c), ← Nat.add_assoc]
          exact nat_le_add_left 2 (2 * b' + 3 * c)
        exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_trans h2 hbc)))
  have hc0 : c = 0 := by
    cases c with
    | zero => rfl
    | succ c' =>
        have h3 : 3 ≤ 2 * b + 3 * Nat.succ c' := by
          rw [Nat.mul_succ, ← Nat.add_assoc]; exact nat_le_add_left 3 (2 * b + 3 * c')
        exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ (Nat.le_trans h3 hbc)))
  have haW : a ≤ W := by rw [hb0, hc0, Nat.mul_zero, Nat.add_zero] at hw; exact hw
  have ha_cases : a = W - 1 ∨ a = W := by
    have hW_eq : (W - 1) + 1 = W := nat_sub_add_cancel hW
    rw [← hW_eq] at haW
    cases nat_le_succ_cases haW with
    | inl heq => exact Or.inr (heq.trans hW_eq)
    | inr hle => exact Or.inl (nat_le_antisymm hle ha)
  exact ⟨hb0, hc0, ha_cases⟩

theorem top_weight6_and_schwarzian_recovery_identities (Q1 Q2 : Nat) (hQ : Q2 ≤ Q1) :
    let e1 := Q1 + Q2; let e2 := Q1 * Q2
    (3 * e1) * (2 * e2) = 2 * 1 * (3 * e1 * e2) ∧
    3 * (Q1 * Q1 + Q1 * Q2 + Q2 * Q2) + 3 * e2 = 3 * (e1 * e1) ∧
    (Q1 - Q2) * (Q1 - Q2) + 4 * e2 = e1 * e1 ∧
    18 * (e1 * e1 * e2) = (3 * e1) * (3 * e1) * (2 * e2) ∧
    2 * (3 * (Q1 * Q1)) = 3 * (2 * (Q1 * Q1)) := by
  intro e1 e2
  have h2qq : Q1 * Q2 + Q1 * Q2 = 2 * (Q1 * Q2) := by
    rw [Nat.succ_mul 1 (Q1 * Q2), Nat.one_mul]
  have he1_sq : e1 * e1 = Q1 * Q1 + 2 * (Q1 * Q2) + Q2 * Q2 := by
    show (Q1 + Q2) * (Q1 + Q2) = Q1 * Q1 + 2 * (Q1 * Q2) + Q2 * Q2
    rw [Nat.left_distrib, nat_right_distrib, nat_right_distrib, Nat.mul_comm Q2 Q1]
    calc (Q1 * Q1 + Q1 * Q2) + (Q1 * Q2 + Q2 * Q2)
        = Q1 * Q1 + ((Q1 * Q2 + Q1 * Q2) + Q2 * Q2) := by
            rw [Nat.add_assoc (Q1 * Q1), Nat.add_assoc (Q1 * Q2)]
      _ = Q1 * Q1 + 2 * (Q1 * Q2) + Q2 * Q2 := by rw [h2qq, ← Nat.add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_one]
    calc (3 * e1) * (2 * e2)
        = 3 * (2 * (e1 * e2)) := by
            rw [nat_mul_assoc 3 e1 (2 * e2), ← nat_mul_assoc e1 2 e2, Nat.mul_comm e1 2, nat_mul_assoc]
      _ = 2 * (3 * e1 * e2) := by rw [← nat_mul_assoc 3 2, Nat.mul_comm 3 2, nat_mul_assoc, nat_mul_assoc 3 e1 e2]
  · rw [← Nat.left_distrib, he1_sq]
    apply congrArg (3 * ·)
    calc Q1 * Q1 + Q1 * Q2 + Q2 * Q2 + Q1 * Q2
        = Q1 * Q1 + ((Q1 * Q2 + Q1 * Q2) + Q2 * Q2) := by
            rw [Nat.add_assoc (Q1 * Q1), Nat.add_assoc (Q1 * Q1), nat_add_right_comm (Q1 * Q2) (Q2 * Q2) (Q1 * Q2)]
      _ = Q1 * Q1 + 2 * (Q1 * Q2) + Q2 * Q2 := by rw [h2qq, ← Nat.add_assoc]
  · have hQ1 : (Q1 - Q2) + Q2 = Q1 := nat_sub_add_cancel hQ
    show (Q1 - Q2) * (Q1 - Q2) + 4 * (Q1 * Q2) = (Q1 + Q2) * (Q1 + Q2)
    generalize Q1 - Q2 = d at hQ1 ⊢
    rw [← hQ1]
    have h2q : Q2 + Q2 = 2 * Q2 := by rw [Nat.succ_mul 1 Q2, Nat.one_mul]
    have h2Q2 : d + Q2 + Q2 = d + 2 * Q2 := by rw [Nat.add_assoc d Q2 Q2, h2q]
    rw [h2Q2, Nat.left_distrib, nat_right_distrib, nat_right_distrib,
        Nat.left_distrib 4 (d * Q2) (Q2 * Q2), nat_right_distrib d (2 * Q2) (2 * Q2), Nat.mul_comm (2 * Q2) d]
    have h4d : d * (2 * Q2) + d * (2 * Q2) = 4 * (d * Q2) := by
      rw [← nat_mul_assoc d 2 Q2, Nat.mul_comm d 2, nat_mul_assoc 2 d Q2, ← nat_right_distrib 2 2 (d * Q2)]
    have h4q : (2 * Q2) * (2 * Q2) = 4 * (Q2 * Q2) := by
      rw [nat_mul_assoc 2 Q2 (2 * Q2), ← nat_mul_assoc Q2 2 Q2, Nat.mul_comm Q2 2, nat_mul_assoc, ← nat_mul_assoc]
    rw [h4q, ← h4d, Nat.add_assoc (d * d), Nat.add_assoc (d * (2 * Q2))]
  · symm
    have h33 : (3 * e1) * (3 * e1) = 9 * (e1 * e1) := by
      rw [nat_mul_assoc 3 e1 (3 * e1), ← nat_mul_assoc e1 3 e1, Nat.mul_comm e1 3, nat_mul_assoc 3 e1 e1, ← nat_mul_assoc 3 3]
    rw [h33, nat_mul_assoc 9 (e1 * e1) (2 * e2), ← nat_mul_assoc (e1 * e1) 2 e2,
        Nat.mul_comm (e1 * e1) 2, nat_mul_assoc 2 (e1 * e1) e2, ← nat_mul_assoc 9 2]
  · rw [← nat_mul_assoc 2 3, ← nat_mul_assoc 3 2]

theorem equal_exponent_discriminant_vanishing (Q : Nat) :
    (Q - Q) * (Q - Q) * (Q + Q) = 0 := by
  rw [nat_sub_self, Nat.zero_mul]

theorem elliptic_progression_r22_j4_s9_valid :
    (weightedNvar 175 r22Weights ≤ 4197 ∧ weightedNvar 377 j4Weights ≤ 4197 ∧
     weightedNvar 462 s9Weights ≤ 4197 ∧ weightedNvar 706 r22Weights ≤ 16381 ∧
     weightedNvar 1418 r22Weights ≤ 32765 ∧ weightedNvar 2974 j4Weights ≤ 32765 ∧
     weightedNvar 3636 s9Weights ≤ 32765 ∧ weightedNvar 7276 s9Weights ≤ 65533) ∧
    (depth5ResDeg 176 176 ≤ 1418 ∧ depth5ResDeg (3 * 59 - 3) (3 * 59 - 3) ≤ 1418 ∧
     depth5ResDeg (4 * 44 - 3) (4 * 44 - 3) ≤ 1418 ∧ quotientCollapseDeg 1818 1818 ≤ 7276 ∧
     quotientCollapseDeg (3 * 607 - 3) (3 * 607 - 3) ≤ 7276 ∧
     quotientCollapseDeg (4 * 455 - 3) (4 * 455 - 3) ≤ 7276) :=
  ⟨⟨nat_le_of_add_eq (d := 52) rfl, nat_le_of_add_eq (d := 9) rfl,
    nat_le_of_add_eq (d := 7) rfl, nat_le_of_add_eq (d := 23) rfl,
    nat_le_of_add_eq (d := 31) rfl, nat_le_of_add_eq (d := 10) rfl,
    nat_le_of_add_eq (d := 9) rfl, nat_le_of_add_eq (d := 17) rfl⟩,
   ⟨nat_le_of_add_eq (d := 0) rfl, nat_le_of_add_eq (d := 16) rfl,
    nat_le_of_add_eq (d := 24) rfl, nat_le_of_add_eq (d := 0) rfl,
    nat_le_of_add_eq (d := 0) rfl, nat_le_of_add_eq (d := 4) rfl⟩⟩

theorem depth5_riccati_sum_master_theorem (B B1 B2 R Q1 Q2 : Nat) (hQ : Q2 ≤ Q1) :
    (listLen r22Weights = 23 ∧ listSum r22Weights = 97) ∧
    (listLen s9Weights = 9 ∧ listSum s9Weights = 23) ∧
    weightedNvar (depth5ResDeg B1 B2) r22Weights =
      5 * weightedNvar (quotientCollapseDeg B1 B2) s9Weights + 2 * (B1 + B2) + 10 ∧
    (depth5ResDeg B1 B2 + 6 * R) + 2 * R = depth5ResDeg B1 (B2 + 2 * R) ∧
    (weightedNvar B r22Weights + (7 * B + 45) = weightedNvar B bell6Weights) ∧
    ((Q1 - Q2) * (Q1 - Q2) + 4 * (Q1 * Q2) = (Q1 + Q2) * (Q1 + Q2)) ∧
    weightedNvar 1418 r22Weights ≤ 32765 ∧ weightedNvar 7276 s9Weights ≤ 65533 := by
  have h5x : weightedNvar (depth5ResDeg B1 B2) r22Weights =
      5 * weightedNvar (quotientCollapseDeg B1 B2) s9Weights + 2 * (B1 + B2) + 10 := by
    rw [weightedNvar_closed _ r22Weights, weightedNvar_closed _ s9Weights]
    change 23 * (depth5ResDeg B1 B2 + 1) + 97 =
           5 * (9 * (quotientCollapseDeg B1 B2 + 1) + 23) + 2 * (B1 + B2) + 10
    unfold depth5ResDeg quotientCollapseDeg; generalize B1 + B2 = S
    have hlhs : 23 * (4 * S + 10 + 1) + 97 = 92 * S + 350 := by
      rw [Nat.add_assoc (4 * S) 10 1, Nat.left_distrib 23 (4 * S) 11, ← nat_mul_assoc 23 4 S, Nat.add_assoc]
    have hrhs : 5 * (9 * (2 * S + 4 + 1) + 23) + 2 * S + 10 = 92 * S + 350 := by
      rw [Nat.add_assoc (2 * S) 4 1, Nat.left_distrib 9 (2 * S) 5, ← nat_mul_assoc 9 2 S, Nat.add_assoc,
          Nat.left_distrib 5 (18 * S) 68, ← nat_mul_assoc 5 18 S]
      have h90_2 : 90 * S + 2 * S = 92 * S := (nat_right_distrib 90 2 S).symm
      calc 90 * S + 340 + 2 * S + 10
          = (90 * S + 2 * S) + (340 + 10) := by rw [nat_add_right_comm (90 * S) 340 (2 * S), Nat.add_assoc]
        _ = 92 * S + 350 := by rw [h90_2]
    rw [hlhs, hrhs]
  have h6R : (depth5ResDeg B1 B2 + 6 * R) + 2 * R = depth5ResDeg B1 (B2 + 2 * R) := by
    unfold depth5ResDeg
    rw [← Nat.add_assoc B1 B2 (2 * R), Nat.left_distrib 4 (B1 + B2) (2 * R), ← nat_mul_assoc 4 2 R,
        Nat.add_assoc (4 * (B1 + B2) + 10) (6 * R) (2 * R), ← nat_right_distrib 6 2 R,
        nat_add_right_comm (4 * (B1 + B2)) 10 (8 * R)]
  have hgap : weightedNvar B r22Weights + (7 * B + 45) = weightedNvar B bell6Weights := by
    rw [weightedNvar_closed B r22Weights, weightedNvar_closed B bell6Weights]
    change 23 * (B + 1) + 97 + (7 * B + 45) = 30 * (B + 1) + 135
    rw [Nat.left_distrib 23 B 1, Nat.left_distrib 30 B 1, Nat.mul_one, Nat.mul_one,
        Nat.add_assoc (23 * B) 23 97, nat_add_right_comm (23 * B) (23 + 97) (7 * B + 45),
        ← Nat.add_assoc (23 * B) (7 * B) 45, Nat.add_assoc (23 * B + 7 * B) 45 (23 + 97),
        ← nat_right_distrib 23 7 B, Nat.add_assoc (30 * B) 30 135]
  have h10 := top_weight6_and_schwarzian_recovery_identities Q1 Q2 hQ
  have h12 := elliptic_progression_r22_j4_s9_valid
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h5x, h6R, hgap, h10.2.2.1, h12.1.2.2.2.2.1, h12.1.2.2.2.2.2.2.2⟩

end PaperXVII.SchwarzianQuotientCollapse
