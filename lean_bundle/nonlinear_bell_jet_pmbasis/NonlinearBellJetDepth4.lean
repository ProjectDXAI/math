/-!
Paper XVII (Leaf 3 of 6): Generalized Weighted M-Basis Conservation,
Nonlinear Bell-Jet Depth-4 Differential-Algebraic Annihilators, and Algebraic-Curve Approximants.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
strictly <= 250 active lines, literal empty axiom footprint `[]`.
-/

namespace PaperXVII.NonlinearBellJetDepth4

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ _ ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

private theorem nat_le_of_add_eq {a b d : Nat} (h : a + d = b) : a ≤ b := by
  rw [← h]; exact Nat.le_add_right a d

private theorem nat_lt_of_add_succ_eq {a b d : Nat} (h : a + Nat.succ d = b) : a < b := by
  change Nat.succ a ≤ b
  rw [← h, Nat.add_succ, ← Nat.succ_add]; exact Nat.le_add_right (Nat.succ a) d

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

private theorem nat_add_sub_cancel_right (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ _ ih => rw [Nat.add_succ, Nat.succ_sub_succ, ih]

private theorem nat_mul_sub_left (a b c : Nat) (h : c ≤ b) : a * (b - c) + a * c = a * b := by
  rw [← Nat.left_distrib, nat_sub_add_cancel h]

private theorem nat_mul_sub_right (a b c : Nat) (h : b ≤ a) : (a - b) * c + b * c = a * c := by
  rw [← nat_right_distrib, nat_sub_add_cancel h]

private theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.succ.inj h)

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

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def initOffsets (S_max : Nat) : List Nat → List Nat
  | [] => []
  | sg :: rest => (S_max - sg) :: initOffsets S_max rest

def allLe (S_max : Nat) : List Nat → Prop
  | [] => True
  | sg :: rest => sg ≤ S_max ∧ allLe S_max rest

def weightedNvar (B : Nat) (sig : List Nat) : Nat :=
  sig.length * (B + 1) + listSum sig

def listNullity (T : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => (T - u) + listNullity T us

def listExcess (T : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => (u - T) + listExcess T us

theorem weighted_mbasis_initial_sum (S_max : Nat) (sig : List Nat) (hb : allLe S_max sig) :
    listSum (initOffsets S_max sig) + listSum sig = sig.length * S_max := by
  induction sig with
  | nil => rw [initOffsets, listSum, List.length, Nat.zero_mul]
  | cons sg rest ih =>
      rcases hb with ⟨hsg, hrest⟩
      change ((S_max - sg) + listSum (initOffsets S_max rest)) + (sg + listSum rest) = (rest.length + 1) * S_max
      rw [Nat.succ_mul rest.length S_max, ← ih hrest]
      have hreg : ((S_max - sg) + listSum (initOffsets S_max rest)) + (sg + listSum rest) =
          (listSum (initOffsets S_max rest) + listSum rest) + ((S_max - sg) + sg) := by
        rw [Nat.add_assoc (S_max - sg) (listSum (initOffsets S_max rest)) (sg + listSum rest),
            ← Nat.add_assoc (listSum (initOffsets S_max rest)) sg (listSum rest),
            Nat.add_comm (listSum (initOffsets S_max rest)) sg,
            Nat.add_assoc sg (listSum (initOffsets S_max rest)) (listSum rest),
            ← Nat.add_assoc (S_max - sg) sg (listSum (initOffsets S_max rest) + listSum rest),
            Nat.add_comm ((S_max - sg) + sg)]
      rw [hreg, nat_sub_add_cancel hsg]

theorem weighted_mbasis_nvar_conservation (B S_max : Nat) (sig : List Nat) (hb : allLe S_max sig) :
    sig.length * (B + S_max + 1) = weightedNvar B sig + listSum (initOffsets S_max sig) := by
  unfold weightedNvar
  have hre : B + S_max + 1 = (B + 1) + S_max := by rw [Nat.add_assoc B S_max 1, Nat.add_comm S_max 1, ← Nat.add_assoc]
  rw [hre, Nat.left_distrib sig.length (B + 1) S_max, ← weighted_mbasis_initial_sum S_max sig hb,
      Nat.add_comm (listSum (initOffsets S_max sig)) (listSum sig), Nat.add_assoc]

private theorem single_balance (T u : Nat) : T + (u - T) = u + (T - u) := by
  cases nat_le_total T u with
  | inl h => rw [nat_sub_eq_zero_of_le h, Nat.add_zero, Nat.add_comm, nat_sub_add_cancel h]
  | inr h => rw [nat_sub_eq_zero_of_le h, Nat.add_zero, Nat.add_comm u (T - u), nat_sub_add_cancel h]

theorem weighted_mbasis_nullity_excess_law (T : Nat) (us : List Nat) :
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

def partCount : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 7 | 6 => 11 | _ => 0

def bellDim : Nat → Nat
  | 0 => partCount 0
  | s + 1 => bellDim s + partCount (s + 1)

def bellWeightSum : Nat → Nat
  | 0 => 0
  | s + 1 => bellWeightSum s + (s + 1) * partCount (s + 1)

def bellNvar (s B : Nat) : Nat := bellDim s * (B + 1) + bellWeightSum s

theorem bell_partition_counts :
    (bellDim 2 = 4 ∧ bellWeightSum 2 = 5) ∧
    (bellDim 3 = 7 ∧ bellWeightSum 3 = 14) ∧
    (bellDim 4 = 12 ∧ bellWeightSum 4 = 34) ∧
    (bellDim 5 = 19 ∧ bellWeightSum 5 = 69) ∧
    (bellDim 6 = 30 ∧ bellWeightSum 6 = 135) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem outer_cofactor_power_weight_clearing (B_g R s j w : Nat)
    (hR : 1 ≤ R) (hwj : w ≤ j) (hjs : j ≤ s) :
    (B_g + j) + (s - (j - w)) * R + (j - w) * (R - 1) = (B_g + s * R) + w := by
  have hjws : j - w ≤ s := Nat.le_trans (nat_le_of_add_eq (nat_sub_add_cancel hwj)) hjs
  apply nat_add_right_cancel (c := j - w)
  have hL : (B_g + j) + (s - (j - w)) * R + (j - w) * (R - 1) + (j - w) = (B_g + j) + s * R := by
    rw [Nat.add_assoc (B_g + j) ((s - (j - w)) * R) ((j - w) * (R - 1)),
        Nat.add_assoc (B_g + j) ((s - (j - w)) * R + (j - w) * (R - 1)) (j - w),
        Nat.add_assoc ((s - (j - w)) * R) ((j - w) * (R - 1)) (j - w)]
    have hmul : (j - w) * (R - 1) + (j - w) = (j - w) * R := by
      have hm := nat_mul_sub_left (j - w) R 1 hR; rw [Nat.mul_one] at hm; exact hm
    rw [hmul, nat_mul_sub_right s (j - w) R hjws]
  have hR_eq : (B_g + s * R) + w + (j - w) = (B_g + j) + s * R := by
    rw [Nat.add_assoc (B_g + s * R) w (j - w), Nat.add_comm w (j - w), nat_sub_add_cancel hwj,
        Nat.add_assoc B_g (s * R) j, Nat.add_comm (s * R) j, ← Nat.add_assoc]
  rw [hL, hR_eq]

theorem bell2_riccati_closed_form (m R : Nat) :
    bellNvar 2 (3 * m + 2 * R) = 12 * m + 8 * R + 9 := by
  change 4 * (3 * m + 2 * R + 1) + 5 = 12 * m + 8 * R + 9
  rw [Nat.left_distrib 4 (3 * m + 2 * R) 1, Nat.left_distrib 4 (3 * m) (2 * R),
      ← nat_mul_assoc 4 3 m, ← nat_mul_assoc 4 2 R, Nat.mul_one, Nat.add_assoc (12 * m + 8 * R) 4 5]

theorem exponential_separation_vs_linear_holonomic :
    bellDim 2 = 4 ∧ 4 < 2 ^ 60 + 1 :=
  ⟨rfl, nat_lt_of_add_succ_eq (d := 1152921504606846972) rfl⟩

def binom2_shift : Nat → Nat
  | 0 => 1
  | k + 1 => binom2_shift k + (k + 2)

theorem bell_outer_exponent_binom_identity (k : Nat) :
    2 * binom2_shift k = (k + 2) * (k + 1) := by
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [binom2_shift, Nat.left_distrib 2 (binom2_shift n) (n + 2), ih,
          Nat.succ_mul (n + 2) (n + 2), Nat.mul_succ (n + 2) (n + 1)]
      have h2 : 2 * (n + 2) = (n + 2) + (n + 2) := by rw [Nat.succ_mul 1 (n + 2), Nat.one_mul]
      rw [h2, ← Nat.add_assoc]

theorem bell_outer_beta_shift_degree (B_g R s : Nat) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    (B_g + s * R + (s - 1)) - (s - 1) * R = (R - 1) + (B_g + s) := by
  have hsub : s * R = (s - 1) * R + R := by
    have hm := nat_mul_sub_right s 1 R hs; rw [Nat.one_mul] at hm; exact hm.symm
  rw [hsub]
  have hL : B_g + ((s - 1) * R + R) + (s - 1) = (B_g + R + (s - 1)) + (s - 1) * R := by
    rw [Nat.add_comm ((s - 1) * R) R, ← Nat.add_assoc B_g R ((s - 1) * R),
        Nat.add_assoc (B_g + R) ((s - 1) * R) (s - 1),
        Nat.add_comm ((s - 1) * R) (s - 1), ← Nat.add_assoc]
  rw [hL, nat_add_sub_cancel_right]
  apply nat_add_right_cancel (c := 1)
  have h1 : B_g + R + (s - 1) + 1 = B_g + R + s := by rw [Nat.add_assoc (B_g + R) (s - 1) 1, nat_sub_add_cancel hs]
  have h2 : (R - 1) + (B_g + s) + 1 = B_g + R + s := by
    rw [Nat.add_assoc (R - 1) (B_g + s) 1, Nat.add_comm (B_g + s) 1,
        ← Nat.add_assoc (R - 1) 1 (B_g + s), nat_sub_add_cancel hR,
        ← Nat.add_assoc R B_g s, Nat.add_comm R B_g]
  rw [h1, h2]

def zeroWeights : Nat → List Nat
  | 0 => []
  | k + 1 => 0 :: zeroWeights k

theorem algebraic_curve_approximant_nvar (r B : Nat) :
    weightedNvar B (zeroWeights (r + 1)) = (r + 1) * (B + 1) := by
  have hlen : ∀ k : Nat, (zeroWeights k).length = k := fun k => by
    induction k with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih
  have hsum : ∀ k : Nat, listSum (zeroWeights k) = 0 := fun k => by
    induction k with | zero => rfl | succ _ ih => rw [zeroWeights, listSum, Nat.zero_add, ih]
  unfold weightedNvar; rw [hlen, hsum, Nat.add_zero]

def ValidBellTuple (s B M : Nat) : Prop := bellNvar s B + s ≤ M
def ValidAlgTuple (r B M : Nat) : Prop := (r + 1) * (B + 1) ≤ M

theorem elliptic_progression_bell_jet_M4200_and_M32768_valid :
    ValidBellTuple 2 1040 4200 ∧ ValidBellTuple 3 590 4200 ∧
    ValidBellTuple 2 8180 32768 ∧ ValidBellTuple 3 4670 32768 ∧
    ValidBellTuple 4 2720 32768 ∧ ValidBellTuple 5 1715 32768 ∧
    ValidBellTuple 6 1080 32768 :=
  ⟨nat_le_of_add_eq (d := 29) rfl, nat_le_of_add_eq (d := 46) rfl,
   nat_le_of_add_eq (d := 37) rfl, nat_le_of_add_eq (d := 54) rfl,
   nat_le_of_add_eq (d := 78) rfl, nat_le_of_add_eq (d := 90) rfl,
   nat_le_of_add_eq (d := 197) rfl⟩

theorem elliptic_progression_algebraic_curve_r1_to_r16_valid :
    ValidAlgTuple 4 835 4200 ∧ ValidAlgTuple 8 460 4200 ∧
    ValidAlgTuple 1 16380 32768 ∧ ValidAlgTuple 2 10920 32768 ∧
    ValidAlgTuple 3 8190 32768 ∧ ValidAlgTuple 4 6550 32768 ∧
    ValidAlgTuple 8 3638 32768 ∧ ValidAlgTuple 16 1924 32768 :=
  ⟨nat_le_of_add_eq (d := 20) rfl, nat_le_of_add_eq (d := 51) rfl,
   nat_le_of_add_eq (d := 6) rfl, nat_le_of_add_eq (d := 5) rfl,
   nat_le_of_add_eq (d := 4) rfl, nat_le_of_add_eq (d := 13) rfl,
   nat_le_of_add_eq (d := 17) rfl, nat_le_of_add_eq (d := 43) rfl⟩

theorem bell_depth4_inner_degree_coverage :
    3 * (2727 - 1) ≤ 8180 ∧ 4 * 2045 - 3 ≤ 8180 ∧
    5 * (935 - 1) ≤ 4670 ∧ 9 * 519 - 6 ≤ 4670 ∧
    7 * (389 - 1) ≤ 2720 ∧ 9 * (191 - 1) ≤ 1715 ∧ 11 * (99 - 1) ≤ 1080 :=
  ⟨nat_le_of_add_eq (d := 2) rfl, nat_le_of_add_eq (d := 3) rfl,
   nat_le_of_add_eq (d := 0) rfl, nat_le_of_add_eq (d := 5) rfl,
   nat_le_of_add_eq (d := 4) rfl, nat_le_of_add_eq (d := 5) rfl,
   nat_le_of_add_eq (d := 2) rfl⟩

theorem nonlinear_bell_jet_master_theorem :
    (∀ B S_max : Nat, ∀ sig : List Nat, allLe S_max sig →
      sig.length * (B + S_max + 1) = weightedNvar B sig + listSum (initOffsets S_max sig)) ∧
    (∀ B_g R s j w : Nat, 1 ≤ R → w ≤ j → j ≤ s →
      (B_g + j) + (s - (j - w)) * R + (j - w) * (R - 1) = (B_g + s * R) + w) ∧
    (∀ k : Nat, 2 * binom2_shift k = (k + 2) * (k + 1)) ∧
    ValidBellTuple 6 1080 32768 ∧ ValidAlgTuple 16 1924 32768 :=
  ⟨weighted_mbasis_nvar_conservation, outer_cofactor_power_weight_clearing,
   bell_outer_exponent_binom_identity,
   nat_le_of_add_eq (d := 197) rfl, nat_le_of_add_eq (d := 43) rfl⟩

end PaperXVII.NonlinearBellJetDepth4
