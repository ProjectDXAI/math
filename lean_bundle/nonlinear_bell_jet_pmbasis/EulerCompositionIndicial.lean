/-!
Paper XVII (Leaf 2 of 6): Order-t Euler-Composition Holonomic Annihilators,
Strict Dominance Over Multi-Term Over-Order Bounds, and Stirling Indicial Degree Balance.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
strictly <= 250 active lines, literal empty axiom footprint `[]`.
-/

namespace PaperXVII.EulerCompositionIndicial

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

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  induction c with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.add_le_add ih h

private theorem nat_le_of_two_mul_le_two_mul : ∀ {a b : Nat}, 2 * a ≤ 2 * b → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero (2 * a + 1) h)
  | _ + 1, _ + 1, h =>
      Nat.succ_le_succ (nat_le_of_two_mul_le_two_mul (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

private theorem nat_eq_of_two_mul_eq : ∀ {a b : Nat}, 2 * a = 2 * b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.noConfusion h)
  | _ + 1, 0, h => False.elim (Nat.noConfusion h)
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_two_mul_eq (Nat.succ.inj (Nat.succ.inj h)))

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

private theorem nat_mul_sub_right (a b c : Nat) (h : b ≤ a) : (a - b) * c + b * c = a * c := by
  rw [← nat_right_distrib, nat_sub_add_cancel h]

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

private theorem tri_two_mul_add_one (k : Nat) : tri (2 * k + 1) = (2 * k + 1) * (k + 1) := by
  apply nat_eq_of_two_mul_eq
  rw [two_mul_tri, Nat.mul_comm 2 ((2 * k + 1) * (k + 1)), nat_mul_assoc,
      Nat.mul_comm (k + 1) 2, Nat.left_distrib 2 k 1, Nat.mul_one]

def holUnknowns (B s : Nat) : Nat := (s + 1) * (B + 1) + tri s

theorem euler_composition_top_staircase (k m : Nat) :
    let t := k + 1; let d := m + 1
    t * d + k * m = (2 * k + 1) * m + t := by
  intro t d
  change (k + 1) * (m + 1) + k * m = (2 * k + 1) * m + (k + 1)
  rw [Nat.mul_succ (k + 1) m, Nat.add_assoc ((k + 1) * m) (k + 1) (k * m),
      Nat.add_comm (k + 1) (k * m), ← Nat.add_assoc ((k + 1) * m) (k * m) (k + 1),
      ← nat_right_distrib (k + 1) k m]
  have h2k : k + k = 2 * k := by rw [Nat.succ_mul 1 k, Nat.one_mul]
  have h2k1 : (k + 1) + k = 2 * k + 1 := by rw [Nat.add_comm (k + 1) k, ← Nat.add_assoc k k 1, h2k]
  rw [h2k1]

theorem euler_composition_unknown_count (k m : Nat) :
    let t := k + 1; let B := (2 * k + 1) * m
    2 * holUnknowns B t = (t + 1) * (2 * (2 * k + 1) * m + t + 2) := by
  intro t B; unfold holUnknowns
  rw [Nat.left_distrib 2 ((t + 1) * (B + 1)) (tri t), two_mul_tri t]
  have h1 : 2 * ((t + 1) * (B + 1)) = (t + 1) * (2 * B + 2) := by
    rw [← nat_mul_assoc 2 (t + 1) (B + 1), Nat.mul_comm 2 (t + 1),
        nat_mul_assoc (t + 1) 2 (B + 1), Nat.left_distrib 2 B 1, Nat.mul_one]
  rw [h1, Nat.mul_comm t (t + 1), ← Nat.left_distrib (t + 1) (2 * B + 2) t]
  apply congrArg ((t + 1) * ·)
  rw [← nat_mul_assoc 2 (2 * k + 1) m, Nat.add_assoc (2 * (2 * k + 1) * m) 2 t,
      Nat.add_comm 2 t, ← Nat.add_assoc]

theorem euler_composition_strictly_beats_multiterm_all_t_ge_2 (k m : Nat) :
    let t := k + 2; let s_mt := 2 * (k + 1) + 1; let B := s_mt * m
    holUnknowns B t < holUnknowns B s_mt := by
  intro t s_mt B
  have hC : 2 * holUnknowns B t = (t + 1) * (2 * s_mt * m + t + 2) :=
    euler_composition_unknown_count (k + 1) m
  have hM : 2 * holUnknowns B s_mt = 2 * (t * (2 * s_mt * m + s_mt + 2)) := by
    unfold holUnknowns
    have hs1 : s_mt + 1 = 2 * t := by
      change 2 * (k + 1) + 1 + 1 = 2 * (k + 2)
      rw [Nat.left_distrib 2 k 1, Nat.left_distrib 2 k 2, Nat.mul_one, Nat.add_assoc]
    rw [hs1, tri_two_mul_add_one (k + 1), Nat.mul_comm 2 t, nat_mul_assoc t 2 (B + 1),
        Nat.mul_comm s_mt t, ← Nat.left_distrib]
    apply congrArg (fun x => 2 * (t * x))
    rw [Nat.left_distrib 2 B 1, Nat.mul_one, ← nat_mul_assoc 2 s_mt m,
        Nat.add_assoc (2 * s_mt * m) 2 s_mt, Nat.add_comm 2 s_mt, ← Nat.add_assoc]
  have hm_le : (t + 1) * (2 * s_mt * m) ≤ (2 * t) * (2 * s_mt * m) := by
    have ht1 : t + 1 ≤ 2 * t := by
      change k + 3 ≤ 2 * (k + 2); rw [Nat.left_distrib 2 k 2, Nat.succ_mul 1 k, Nat.one_mul]
      rw [Nat.add_assoc k k 4, Nat.add_comm k 4, ← Nat.add_assoc k 4 k]
      exact Nat.le_trans (Nat.le.step Nat.le.refl) (Nat.le_add_right (k + 4) k)
    exact nat_mul_le_mul_right ht1 (2 * s_mt * m)
  have hc_le : (t + 1) * (t + 2) + 2 ≤ (2 * t) * (s_mt + 2) := by
    have hL : ((k + 3) * (k + 4) + 2) + (3 * k * k + 11 * k + 6) = 4 * k * k + 18 * k + 20 := by
      rw [nat_right_distrib k 3 (k + 4), Nat.left_distrib k k 4, Nat.left_distrib 3 k 4, Nat.mul_comm k 4]
      have h1 : k * k + 4 * k + (3 * k + 12) + 2 = k * k + 7 * k + 14 := by
        rw [← Nat.add_assoc (k * k + 4 * k) (3 * k) 12, Nat.add_assoc (k * k) (4 * k) (3 * k),
            ← nat_right_distrib 4 3 k, Nat.add_assoc (k * k + 7 * k) 12 2]
      rw [h1, Nat.add_assoc (k * k + 7 * k) 14 (3 * k * k + 11 * k + 6),
          Nat.add_comm 14 (3 * k * k + 11 * k + 6), Nat.add_assoc (3 * k * k + 11 * k) 6 14,
          ← Nat.add_assoc (k * k + 7 * k) (3 * k * k + 11 * k) 20]
      apply congrArg (· + 20)
      rw [Nat.add_assoc (k * k) (7 * k) (3 * k * k + 11 * k), ← Nat.add_assoc (7 * k) (3 * k * k) (11 * k),
          Nat.add_comm (7 * k) (3 * k * k), Nat.add_assoc (3 * k * k) (7 * k) (11 * k),
          ← nat_right_distrib 7 11 k, ← Nat.add_assoc (k * k) (3 * k * k) (18 * k)]
      apply congrArg (· + 18 * k)
      rw [← Nat.one_mul (k * k), nat_mul_assoc 3 k k, ← nat_right_distrib 1 3 (k * k), ← nat_mul_assoc 4 k k]
    have hR : (2 * (k + 2)) * (2 * (k + 1) + 1 + 2) = 4 * k * k + 18 * k + 20 := by
      rw [Nat.left_distrib 2 k 2, Nat.left_distrib 2 k 1, Nat.mul_one,
          Nat.add_assoc (2 * k) 2 1, Nat.add_assoc (2 * k) 3 2,
          nat_right_distrib (2 * k) 4 (2 * k + 5), Nat.left_distrib (2 * k) (2 * k) 5, Nat.left_distrib 4 (2 * k) 5]
      have h4kk : 2 * k * (2 * k) = 4 * k * k := by
        rw [← nat_mul_assoc (2 * k) 2 k, Nat.mul_comm (2 * k) 2, ← nat_mul_assoc 2 2 k]
      have h10k : 2 * k * 5 = 10 * k := by rw [Nat.mul_comm (2 * k) 5, ← nat_mul_assoc 5 2 k]
      rw [h4kk, h10k, ← nat_mul_assoc 4 2 k, ← Nat.add_assoc (4 * k * k + 10 * k) (8 * k) 20,
          Nat.add_assoc (4 * k * k) (10 * k) (8 * k), ← nat_right_distrib 10 8 k]
    exact nat_le_of_add_eq (hL.trans hR.symm)
  have h2le : 2 * (holUnknowns B t + 1) ≤ 2 * holUnknowns B s_mt := by
    rw [Nat.left_distrib 2 (holUnknowns B t) 1, Nat.mul_one, hC, hM,
        ← nat_mul_assoc 2 t (2 * s_mt * m + s_mt + 2),
        Nat.add_assoc (2 * s_mt * m) t 2, Nat.left_distrib (t + 1) (2 * s_mt * m) (t + 2),
        Nat.add_assoc ((t + 1) * (2 * s_mt * m)) ((t + 1) * (t + 2)) 2,
        Nat.add_assoc (2 * s_mt * m) s_mt 2, Nat.left_distrib (2 * t) (2 * s_mt * m) (s_mt + 2)]
    exact Nat.add_le_add hm_le hc_le
  exact nat_le_of_two_mul_le_two_mul h2le

theorem euler_composition_pullback_R (B t R : Nat) :
    holUnknowns (B + R) t = holUnknowns B t + (t + 1) * R := by
  unfold holUnknowns
  have hbr : B + R + 1 = (B + 1) + R := by rw [Nat.add_assoc B R 1, Nat.add_comm R 1, ← Nat.add_assoc]
  rw [hbr, Nat.left_distrib (t + 1) (B + 1) R,
      Nat.add_assoc ((t + 1) * (B + 1)) ((t + 1) * R) (tri t),
      Nat.add_comm ((t + 1) * R) (tri t), ← Nat.add_assoc]

theorem euler_single_kernel_H_power_degree (k d : Nat) :
    let t := k + 1
    (t * d + k * (d - 1)) - k * (d - 1) = t * d :=
  nat_add_sub_cancel_right ((k + 1) * d) (k * (d - 1))

theorem indicial_stirling_basis_degree (k m j : Nat) (hj : j ≤ 2 * k + 1) :
    j * (m + 1) + (2 * k + 1 - j) * m = (2 * k + 1) * m + j := by
  rw [Nat.mul_succ j m, Nat.add_assoc (j * m) j ((2 * k + 1 - j) * m),
      Nat.add_comm j ((2 * k + 1 - j) * m), ← Nat.add_assoc (j * m) ((2 * k + 1 - j) * m) j,
      Nat.add_comm (j * m) ((2 * k + 1 - j) * m), nat_mul_sub_right (2 * k + 1) j m hj]

def ValidSparseCompTuple (t d R M B : Nat) : Prop :=
  (2 * t - 1) * (d - 1) + R ≤ B ∧ holUnknowns B t + t ≤ M

theorem elliptic_progression_sparse_comp_to_t32_valid :
    ValidSparseCompTuple 4 115 0 4200 798 ∧
    ValidSparseCompTuple 8 30 0 4200 435 ∧
    ValidSparseCompTuple 2 3640 0 32768 10917 ∧
    ValidSparseCompTuple 4 930 0 32768 6503 ∧
    ValidSparseCompTuple 4 900 64 32768 6357 ∧
    ValidSparseCompTuple 8 240 0 32768 3585 ∧
    ValidSparseCompTuple 16 61 0 32768 1860 ∧
    ValidSparseCompTuple 32 16 0 32768 945 :=
  ⟨⟨Nat.le.refl, nat_le_of_add_eq (d := 191) rfl⟩, ⟨Nat.le.refl, nat_le_of_add_eq (d := 232) rfl⟩,
   ⟨Nat.le.refl, nat_le_of_add_eq (d := 9) rfl⟩, ⟨Nat.le.refl, nat_le_of_add_eq (d := 234) rfl⟩,
   ⟨Nat.le.refl, nat_le_of_add_eq (d := 964) rfl⟩, ⟨Nat.le.refl, nat_le_of_add_eq (d := 450) rfl⟩,
   ⟨Nat.le.refl, nat_le_of_add_eq (d := 979) rfl⟩, ⟨Nat.le.refl, nat_le_of_add_eq (d := 990) rfl⟩⟩

theorem euler_composition_indicial_master_theorem :
    (∀ k m : Nat, (k + 1) * (m + 1) + k * m = (2 * k + 1) * m + (k + 1)) ∧
    (∀ k m : Nat, holUnknowns ((2 * (k + 1) + 1) * m) (k + 2) < holUnknowns ((2 * (k + 1) + 1) * m) (2 * (k + 1) + 1)) ∧
    (∀ B t R : Nat, holUnknowns (B + R) t = holUnknowns B t + (t + 1) * R) ∧
    (∀ k m j : Nat, j ≤ 2 * k + 1 → j * (m + 1) + (2 * k + 1 - j) * m = (2 * k + 1) * m + j) ∧
    3 * 2000 * (6 * 40960 * 40960) < 39481 * 39481 * 39481 ∧
    ValidSparseCompTuple 32 16 0 32768 945 :=
  ⟨euler_composition_top_staircase, euler_composition_strictly_beats_multiterm_all_t_ge_2,
   euler_composition_pullback_R, indicial_stirling_basis_degree,
   nat_lt_of_add_succ_eq (d := 1143005921640) rfl,
   ⟨Nat.le.refl, nat_le_of_add_eq (d := 990) rfl⟩⟩

end PaperXVII.EulerCompositionIndicial
