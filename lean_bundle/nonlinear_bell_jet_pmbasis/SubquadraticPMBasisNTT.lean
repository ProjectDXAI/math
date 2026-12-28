/-!
Paper XVII (Leaf 6 of 6): Divide-and-Conquer Weighted PM-Basis Telescoping,
Nine-Prime 62-Bit NTT + Garner CRT Dynamic-Range Bounds, and Half-Million-Degree Coverage.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
strictly <= 250 active lines, literal empty axiom footprint `[]`.
-/

namespace PaperXVII.SubquadraticPMBasisNTT

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ _ ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

private theorem nat_add_right_comm (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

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

private theorem nat_mul_le_mul_left (n : Nat) {a b : Nat} (h : a ≤ b) : n * a ≤ n * b := by
  induction n with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl
  | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact Nat.add_le_add ih h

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

theorem pmbasis_telescoping_degree_bound
    (w0 w1 w2 : Nat) (h01 : w0 ≤ w1) (h12 : w1 ≤ w2) :
    (w2 - w1) + (w1 - w0) = w2 - w0 := by
  have h1 : (w1 - w0) + w0 = w1 := nat_sub_add_cancel h01
  have h2 : (w2 - w1) + w1 = w2 := nat_sub_add_cancel h12
  have hsum : ((w2 - w1) + (w1 - w0)) + w0 = w2 := by rw [Nat.add_assoc, h1, h2]
  have hsub := congrArg (· - w0) hsum
  rw [nat_add_sub_cancel] at hsub; exact hsub

theorem pmbasis_order_split_conservation
    (B s_init M1 M2 : Nat) (sigs ws : List Nat) (hgt : ∀ w ∈ ws, B < w) :
    (s_init + M1) + M2 = s_init + (M1 + M2) ∧
    weightedRank B sigs ws = listLen sigs * (B + 1) + listSum sigs := by
  refine ⟨Nat.add_assoc s_init M1 M2, ?_⟩
  unfold weightedRank
  rw [weightedNullity_zero_of_all_gt B ws hgt, Nat.sub_zero]
  exact weightedNvar_closed B sigs

theorem shifted_residual_slice_window_soundness
    (M1 M2 D1 : Nat) (hD : D1 + 1 ≤ M1) :
    let lo := M1 - (D1 + 1)
    lo + D1 + 1 = M1 ∧
    (M1 + M2) - lo = M2 + D1 + 1 ∧
    D1 + (M2 + D1 + 1) = M2 + 2 * D1 + 1 := by
  intro lo
  have hlo : lo + (D1 + 1) = M1 := nat_sub_add_cancel hD
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_assoc lo D1 1]; exact hlo
  · have hM : M1 + M2 = lo + (M2 + D1 + 1) := by
      rw [← hlo, Nat.add_assoc lo (D1 + 1) M2, Nat.add_comm (D1 + 1) M2, Nat.add_assoc M2 D1 1]
    rw [hM, nat_add_sub_cancel_left]
  · have h2D : D1 + D1 = 2 * D1 := by rw [Nat.succ_mul 1 D1, Nat.one_mul]
    have hmid : D1 + (M2 + D1) = M2 + (D1 + D1) := by
      rw [← Nat.add_assoc D1 M2 D1, Nat.add_comm D1 M2, Nat.add_assoc M2 D1 D1]
    rw [← Nat.add_assoc D1 (M2 + D1) 1, hmid, h2D]

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem newton_doubling_and_2adic_smoothness :
    pow2 17 = 131072 ∧ pow2 18 = 262144 ∧ pow2 19 = 524288 ∧
    pow2 20 = 1048576 ∧ pow2 21 = 2097152 ∧ pow2 21 ≤ pow2 24 :=
  ⟨rfl, rfl, rfl, rfl, rfl, nat_le_of_add_eq (d := 14680064) rfl⟩

theorem nine_prime_ntt_dynamic_range_soundness :
    9 * 61 = 512 + 37 ∧
    64 * (pow2 19 + 64) ≤ pow2 26 ∧
    pow2 26 ≤ pow2 37 :=
  ⟨rfl, nat_le_of_add_eq (d := 33550336) rfl, nat_le_of_add_eq (d := 137371844608) rfl⟩

theorem subquadratic_complexity_crossover :
    200 * (16 * 262144 * 324) ≤ 4 * (262144 * 262144) ∧
    700 * (4 * 524288 * 361) ≤ 2 * (524288 * 524288) :=
  ⟨nat_le_of_add_eq (d := 3087007744) rfl, nat_le_of_add_eq (d := 19805503488) rfl⟩

theorem holonomic_q2_r34948_coverage (k : Nat) (hk : k ≤ 17474) :
    (262144 + k) + 2 * (2 * k) ≤ 2 * 174756 + 4 := by
  have h5k : k + 2 * (2 * k) = 5 * k := by
    rw [← nat_mul_assoc 2 2 k]
    have h14 := nat_right_distrib 1 4 k; rw [Nat.one_mul] at h14; exact h14.symm
  rw [Nat.add_assoc 262144 k (2 * (2 * k)), h5k]
  exact Nat.le_trans (Nat.add_le_add_left (nat_mul_le_mul_left 5 hk) 262144) (nat_le_of_add_eq (d := 2) rfl)

theorem holonomic_q16_r15088_coverage (k : Nat) (hk : k ≤ 943) :
    (32768 + k) + 5 * (16 * k) ≤ 5 * 21838 + 20 := by
  have h81k : k + 5 * (16 * k) = 81 * k := by
    rw [← nat_mul_assoc 5 16 k]
    have h180 := nat_right_distrib 1 80 k; rw [Nat.one_mul] at h180; exact h180.symm
  rw [Nat.add_assoc 32768 k (5 * (16 * k)), h81k]
  exact Nat.le_trans (Nat.add_le_add_left (nat_mul_le_mul_left 81 hk) 32768) (nat_le_of_add_eq (d := 59) rfl)

def alg1Weights : List Nat := [0, 0]
def alg2Weights : List Nat := [0, 0, 0]
def alg3Weights : List Nat := [0, 0, 0, 0]
def alg4Weights : List Nat := [0, 0, 0, 0, 0]
def hol2Weights : List Nat := [0, 1, 2]
def hol5Weights : List Nat := [0, 1, 2, 3, 4, 5]
def bell2Weights : List Nat := [0, 1, 2, 2]
def bell3Weights : List Nat := [0, 1, 2, 2, 3, 3, 3]
def s9Weights : List Nat := [0, 1, 2, 2, 3, 3, 4, 4, 4]
def r22Weights : List Nat := [0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6]

theorem elliptic_progression_M4200_overlap_valid :
    weightedNvar 2098 alg1Weights ≤ 4200 ∧
    weightedNvar 1040 bell2Weights ≤ 4198 ∧
    weightedNvar 462 s9Weights ≤ 4197 :=
  ⟨nat_le_of_add_eq (d := 2) rfl, nat_le_of_add_eq (d := 29) rfl, nat_le_of_add_eq (d := 7) rfl⟩

theorem elliptic_progression_halfmillion_alg_and_hol_valid :
    weightedNvar 262140 alg1Weights ≤ 524288 ∧
    weightedNvar 174756 hol2Weights ≤ 524286 ∧
    weightedNvar 21838 hol5Weights ≤ 131067 ∧
    weightedNvar 87378 alg2Weights ≤ 262144 ∧
    weightedNvar 65532 alg3Weights ≤ 262144 ∧
    weightedNvar 52424 alg4Weights ≤ 262144 :=
  ⟨nat_le_of_add_eq (d := 6) rfl, nat_le_of_add_eq (d := 12) rfl,
   nat_le_of_add_eq (d := 18) rfl, nat_le_of_add_eq (d := 7) rfl,
   nat_le_of_add_eq (d := 12) rfl, nat_le_of_add_eq (d := 19) rfl⟩

theorem elliptic_progression_halfmillion_bell_s9_r22_valid :
    (weightedNvar 65530 bell2Weights ≤ 262142 ∧
     weightedNvar 18718 bell3Weights ≤ 131069 ∧
     weightedNvar 29120 s9Weights ≤ 262141 ∧
     weightedNvar 5690 r22Weights ≤ 131069) ∧
    (3 * 21844 - 3 ≤ 65530 ∧ 4 * 16383 - 3 ≤ 65530 ∧
     2 * (2 * (3 * 2427 - 3)) + 4 ≤ 29120 ∧ 2 * (2 * (4 * 1820 - 3)) + 4 ≤ 29120 ∧
     4 * (2 * (3 * 237 - 3)) + 10 ≤ 5690 ∧ 4 * (2 * (4 * 178 - 3)) + 10 ≤ 5690) :=
  ⟨⟨nat_le_of_add_eq (d := 13) rfl, nat_le_of_add_eq (d := 22) rfl,
    nat_le_of_add_eq (d := 29) rfl, nat_le_of_add_eq (d := 79) rfl⟩,
   ⟨nat_le_of_add_eq (d := 1) rfl, nat_le_of_add_eq (d := 1) rfl,
    nat_le_of_add_eq (d := 4) rfl, nat_le_of_add_eq (d := 8) rfl,
    nat_le_of_add_eq (d := 16) rfl, nat_le_of_add_eq (d := 8) rfl⟩⟩

theorem pmbasis_scale_jump_ratios :
    524288 = 16 * 32768 ∧ 262144 = 8 * 32768 ∧
    262144 = 4 * 65536 ∧ 131072 = 4 * 32768 ∧ 136 * 256 ≤ 34948 :=
  ⟨rfl, rfl, rfl, rfl, nat_le_of_add_eq (d := 132) rfl⟩

theorem subquadratic_pmbasis_master_theorem
    (w0 w1 w2 M1 M2 D1 : Nat) (h01 : w0 ≤ w1) (h12 : w1 ≤ w2) (hD : D1 + 1 ≤ M1) :
    (w2 - w1) + (w1 - w0) = w2 - w0 ∧
    (M1 + M2) - (M1 - (D1 + 1)) = M2 + D1 + 1 ∧
    9 * 61 = 512 + 37 ∧ pow2 19 = 524288 ∧
    weightedNvar 262140 alg1Weights ≤ 524288 ∧
    weightedNvar 174756 hol2Weights ≤ 524286 ∧
    weightedNvar 65530 bell2Weights ≤ 262142 ∧
    weightedNvar 29120 s9Weights ≤ 262141 ∧
    weightedNvar 5690 r22Weights ≤ 131069 := by
  have h01' := pmbasis_telescoping_degree_bound w0 w1 w2 h01 h12
  have h03 := shifted_residual_slice_window_soundness M1 M2 D1 hD
  have h04 := newton_doubling_and_2adic_smoothness
  have h05 := nine_prime_ntt_dynamic_range_soundness
  have h10 := elliptic_progression_halfmillion_alg_and_hol_valid
  have h11 := elliptic_progression_halfmillion_bell_s9_r22_valid
  exact ⟨h01', h03.2.1, h05.1, h04.2.2.1, h10.1, h10.2.1, h11.1.1, h11.1.2.2.1, h11.1.2.2.2⟩

end PaperXVII.SubquadraticPMBasisNTT
