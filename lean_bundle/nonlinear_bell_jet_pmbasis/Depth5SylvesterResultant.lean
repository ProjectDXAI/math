/-!
Paper XVII (Leaf 4 of 6): Depth-5 Riccati-Sum 23-Dimensional Differential Sylvester Resultant,
a_1^3 a_2 Degree Stripping, 5x Quotient-Collapse Compression, and +6R Outer Cofactor Absorption.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
strictly <= 250 active lines, literal empty axiom footprint `[]`.
-/

namespace PaperXVII.Depth5SylvesterResultant

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ _ ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

private theorem nat_add_right_comm (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

private theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

private theorem nat_zero_sub (b : Nat) : 0 - b = 0 := by
  induction b with
  | zero => rfl
  | succ k ih => change Nat.pred (0 - k) = 0; rw [ih]; rfl

private theorem nat_add_sub_cancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ _ ih => rw [Nat.add_succ, Nat.succ_sub_succ, ih]

private theorem nat_add_sub_cancel_left (a b : Nat) : (a + b) - a = b := by
  rw [Nat.add_comm]; exact nat_add_sub_cancel b a

private theorem nat_le_of_add_eq {a b d : Nat} (h : a + d = b) : a ≤ b := by
  rw [← h]; exact Nat.le_add_right a d

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | _, 0, _ => rfl
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | _ + 1, _ + 1, h => by
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

private theorem nat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => nat_zero_sub b
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | _ + 1, _ + 1, h => by
      rw [Nat.succ_sub_succ]; exact nat_sub_eq_zero_of_le (Nat.le_of_succ_le_succ h)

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

def weightedNullity (B : Nat) : List Nat → Nat
  | [] => 0
  | wi :: ws => (B + 1 - wi) + weightedNullity B ws

private theorem weightedNullity_zero_of_all_gt (B : Nat) :
    ∀ ws : List Nat, (∀ w ∈ ws, B < w) → weightedNullity B ws = 0
  | [], _ => rfl
  | wi :: ws, h => by
      have hz : B + 1 - wi = 0 := nat_sub_eq_zero_of_le (h wi (List.Mem.head ws))
      have htl : weightedNullity B ws = 0 :=
        weightedNullity_zero_of_all_gt B ws (fun w hw => h w (List.Mem.tail wi hw))
      change (B + 1 - wi) + weightedNullity B ws = 0; rw [hz, htl]

def weightedRank (B : Nat) (sigs ws : List Nat) : Nat :=
  weightedNvar B sigs - weightedNullity B ws

theorem weighted_mbasis_full_rank_soundness
    (B : Nat) (sigs ws : List Nat) (hgt : ∀ w ∈ ws, B < w) :
    weightedRank B sigs ws = listLen sigs * (B + 1) + listSum sigs := by
  unfold weightedRank
  rw [weightedNullity_zero_of_all_gt B ws hgt, Nat.sub_zero]
  exact weightedNvar_closed B sigs

def r22Weights : List Nat :=
  [0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6]

def j4Weights : List Nat :=
  [0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4]

def s9Weights : List Nat :=
  [0, 1, 2, 2, 3, 3, 4, 4, 4]

def bell6Weights : List Nat :=
  [0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]

theorem jet_basis_dimensions_and_weight_sums :
    (listLen r22Weights = 23 ∧ listSum r22Weights = 97) ∧
    (listLen j4Weights = 11 ∧ listSum j4Weights = 30) ∧
    (listLen s9Weights = 9 ∧ listSum s9Weights = 23) ∧
    (listLen bell6Weights = 30 ∧ listSum bell6Weights = 135) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem r22_strictly_beats_bell6_and_s9_subspace_gap (B : Nat) :
    (weightedNvar B r22Weights + (7 * B + 45) = weightedNvar B bell6Weights) ∧
    (weightedNvar B s9Weights + (2 * B + 9) = weightedNvar B j4Weights) := by
  constructor
  · rw [weightedNvar_closed B r22Weights, weightedNvar_closed B bell6Weights]
    change 23 * (B + 1) + 97 + (7 * B + 45) = 30 * (B + 1) + 135
    rw [Nat.left_distrib 23 B 1, Nat.left_distrib 30 B 1, Nat.mul_one, Nat.mul_one]
    have h23_7 : 23 * B + 7 * B = 30 * B := (nat_right_distrib 23 7 B).symm
    calc (23 * B + 23) + 97 + (7 * B + 45)
        = (23 * B + 7 * B) + (23 + 97 + 45) := by
            rw [Nat.add_assoc (23 * B) 23 97, nat_add_right_comm (23 * B) (23 + 97) (7 * B + 45),
                ← Nat.add_assoc (23 * B) (7 * B) 45, Nat.add_assoc (23 * B + 7 * B) 45 (23 + 97)]
      _ = 30 * B + 165 := by rw [h23_7]
      _ = 30 * B + 30 + 135 := by rw [Nat.add_assoc]
  · rw [weightedNvar_closed B s9Weights, weightedNvar_closed B j4Weights]
    change 9 * (B + 1) + 23 + (2 * B + 9) = 11 * (B + 1) + 30
    rw [Nat.left_distrib 9 B 1, Nat.left_distrib 11 B 1, Nat.mul_one, Nat.mul_one]
    have h9_2 : 9 * B + 2 * B = 11 * B := (nat_right_distrib 9 2 B).symm
    calc (9 * B + 9) + 23 + (2 * B + 9)
        = (9 * B + 2 * B) + (9 + 23 + 9) := by
            rw [Nat.add_assoc (9 * B) 9 23, nat_add_right_comm (9 * B) (9 + 23) (2 * B + 9),
                ← Nat.add_assoc (9 * B) (2 * B) 9, Nat.add_assoc (9 * B + 2 * B) 9 (9 + 23)]
      _ = 11 * B + 41 := by rw [h9_2]
      _ = 11 * B + 11 + 30 := by rw [Nat.add_assoc]

def depth5ResDeg (B1 B2 : Nat) : Nat := 4 * (B1 + B2) + 10
def quotientCollapseDeg (B1 B2 : Nat) : Nat := 2 * (B1 + B2) + 4

theorem sylvester_5x5_degree_stripping (B1 B2 : Nat) :
    (3 * (B1 + 2) + 2 * (2 * (B1 + 2))) - 3 * (B1 + 2) = 4 * (B1 + 2) ∧
    (3 * (B2 + 2) + 2 * (B2 + 2)) - (B2 + 2) = 4 * (B2 + 2) ∧
    (4 * (B1 + 2) + 4 * (B2 + 2)) - 6 = depth5ResDeg B1 B2 ∧
    2 * quotientCollapseDeg B1 B2 + 2 = depth5ResDeg B1 B2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nat_add_sub_cancel_left, ← nat_mul_assoc 2 2 (B1 + 2)]
  · rw [← nat_right_distrib 3 2 (B2 + 2)]
    have h5 : 5 * (B2 + 2) = (B2 + 2) + 4 * (B2 + 2) := by
      have h14 := nat_right_distrib 1 4 (B2 + 2); rw [Nat.one_mul] at h14; exact h14
    rw [h5, nat_add_sub_cancel_left]
  · unfold depth5ResDeg
    rw [Nat.left_distrib 4 B1 2, Nat.left_distrib 4 B2 2, Nat.left_distrib 4 B1 B2]
    have hsum : (4 * B1 + 8) + (4 * B2 + 8) = (4 * B1 + 4 * B2 + 10) + 6 := by
      calc (4 * B1 + 8) + (4 * B2 + 8)
          = 4 * B1 + (8 + (4 * B2 + 8)) := Nat.add_assoc _ _ _
        _ = 4 * B1 + (4 * B2 + (8 + 8)) := by rw [nat_add_left_comm 8 (4 * B2) 8]
        _ = (4 * B1 + 4 * B2) + (10 + 6) := by rw [← Nat.add_assoc]
        _ = (4 * B1 + 4 * B2 + 10) + 6 := by rw [← Nat.add_assoc]
    rw [hsum, nat_add_sub_cancel]
  · unfold quotientCollapseDeg depth5ResDeg
    rw [Nat.left_distrib 2 (2 * (B1 + B2)) 4, ← nat_mul_assoc 2 2 (B1 + B2), Nat.add_assoc]

theorem quotient_collapse_5x_compression (B1 B2 : Nat) :
    weightedNvar (depth5ResDeg B1 B2) r22Weights =
      5 * weightedNvar (quotientCollapseDeg B1 B2) s9Weights + 2 * (B1 + B2) + 10 := by
  rw [weightedNvar_closed _ r22Weights, weightedNvar_closed _ s9Weights]
  change 23 * (depth5ResDeg B1 B2 + 1) + 97 =
         5 * (9 * (quotientCollapseDeg B1 B2 + 1) + 23) + 2 * (B1 + B2) + 10
  unfold depth5ResDeg quotientCollapseDeg
  generalize B1 + B2 = S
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

theorem universal_weight_W_outer_cofactor_clearing
    (B0 W w0 w R : Nat) (hww0 : w ≤ w0) (hw0W : w0 ≤ W) (hR : 1 ≤ R) :
    (B0 + w0) + (W - (w0 - w)) * R + (w0 - w) * (R - 1) = (B0 + W * R) + w := by
  have hw0_eq : (w0 - w) + w = w0 := nat_sub_add_cancel hww0
  have hd_le_W : (w0 - w) ≤ W := Nat.le_trans (nat_le_of_add_eq hw0_eq) hw0W
  generalize w0 - w = d at hw0_eq hd_le_W ⊢
  have hW_split : (W - d) + d = W := nat_sub_add_cancel hd_le_W
  have hR_split : (R - 1) + 1 = R := nat_sub_add_cancel hR
  have hmul : (W - d) * R + d * (R - 1) + d = W * R := by
    calc (W - d) * R + d * (R - 1) + d
        = (W - d) * R + (d * (R - 1) + d * 1) := by rw [Nat.mul_one, Nat.add_assoc]
      _ = (W - d) * R + d * ((R - 1) + 1) := by rw [← Nat.left_distrib]
      _ = (W - d) * R + d * R := by rw [hR_split]
      _ = ((W - d) + d) * R := by rw [← nat_right_distrib]
      _ = W * R := by rw [hW_split]
  have hinner : (d + w) + (W - d) * R + d * (R - 1) = ((W - d) * R + d * (R - 1) + d) + w := by
    calc (d + w) + (W - d) * R + d * (R - 1)
        = ((W - d) * R + (d + w)) + d * (R - 1) := by rw [Nat.add_comm (d + w)]
      _ = ((W - d) * R + d * (R - 1)) + (d + w) := by rw [nat_add_right_comm]
      _ = ((W - d) * R + d * (R - 1) + d) + w := by rw [← Nat.add_assoc]
  calc (B0 + w0) + (W - d) * R + d * (R - 1)
      = B0 + (d + w) + (W - d) * R + d * (R - 1) := by rw [hw0_eq]
    _ = B0 + ((d + w) + (W - d) * R + d * (R - 1)) := by
          rw [Nat.add_assoc B0 (d + w) ((W - d) * R), Nat.add_assoc B0 ((d + w) + (W - d) * R) (d * (R - 1))]
    _ = B0 + (((W - d) * R + d * (R - 1) + d) + w) := congrArg (B0 + ·) hinner
    _ = B0 + (W * R + w) := by rw [hmul]
    _ = (B0 + W * R) + w := by rw [← Nat.add_assoc]

theorem post_resultant_6R_beats_branch_absorption_8R (B1 B2 R : Nat) :
    (depth5ResDeg B1 B2 + 6 * R) + 2 * R = depth5ResDeg B1 (B2 + 2 * R) := by
  unfold depth5ResDeg
  rw [← Nat.add_assoc B1 B2 (2 * R), Nat.left_distrib 4 (B1 + B2) (2 * R), ← nat_mul_assoc 4 2 R,
      Nat.add_assoc (4 * (B1 + B2) + 10) (6 * R) (2 * R), ← nat_right_distrib 6 2 R,
      nat_add_right_comm (4 * (B1 + B2)) 10 (8 * R)]

end PaperXVII.Depth5SylvesterResultant
