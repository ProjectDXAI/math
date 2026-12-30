/-
Paper LIII Standalone Leaf 1: Exact One-Sided Rigidity at d = r + 1 (Theorem 2.1).

Zero explicit imports (implicit Lean 4.37.1 `Init` prelude only), zero `sorry`,
zero `axiom`, zero `native_decide`, literal `[]` axioms across all exported theorems.
-/

namespace PaperLIII
namespace OneSidedRigidity

private theorem add_r_cancel : forall {a b k : Nat}, a + k = b + k -> a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => add_r_cancel (Nat.succ.inj h)

private theorem add_l_cancel {k a b : Nat} (h : k + a = k + b) : a = b :=
  add_r_cancel (by rw [Nat.add_comm a k, Nat.add_comm b k]; exact h)

private theorem le_of_add_r : forall {a b k : Nat}, a + k <= b + k -> a <= b
  | _, _, 0, h => h
  | _, _, _ + 1, h => le_of_add_r (Nat.le_of_succ_le_succ h)

private theorem le_of_add_l {k a b : Nat} (h : k + a <= k + b) : a <= b :=
  le_of_add_r (by rw [Nat.add_comm a k, Nat.add_comm b k]; exact h)

private theorem nat_eq_of_add_le_split {a b c d : Nat}
    (h1 : a <= b) (h2 : c <= d) (hsum : b + d <= a + c) : a = b /\ c = d := by
  have hab : a = b :=
    Nat.le_antisymm h1 (le_of_add_r (Nat.le_trans hsum (Nat.add_le_add_left h2 a)))
  have hcd : c = d :=
    Nat.le_antisymm h2 (le_of_add_l (Nat.le_trans hsum (Nat.add_le_add_right h1 c)))
  exact ⟨hab, hcd⟩

private theorem nat_eq_of_two_mul_eq {x y : Nat} (h : x + x = y + y) : x = y := by
  cases Nat.lt_trichotomy x y with
  | inl hlt =>
      have hsum : x + x < y + y := Nat.add_lt_add hlt hlt
      rw [h] at hsum; exact False.elim (Nat.lt_irrefl _ hsum)
  | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt =>
          have hsum : y + y < x + x := Nat.add_lt_add hgt hgt
          rw [h] at hsum; exact False.elim (Nat.lt_irrefl _ hsum)

theorem onesided_rank_coset_squeeze_left
    (r a b sU sW : Nat)
    (h_d : r + 1 <= 1 + sU + sW) (h_sU : sU <= a) (h_sU_cap : sU <= r - 1)
    (h_sW : sW + 1 <= b) (h_ab : a + b <= r + 1) :
    a + b = r + 1 /\ sU = a /\ sW + 1 = b /\ a <= r - 1 := by
  have h1 : 1 + sU + sW = sU + (sW + 1) := by
    rw [Nat.add_comm 1 sU, Nat.add_assoc, Nat.add_comm 1 sW]
  rw [h1] at h_d
  have hab_eq : a + b = r + 1 := Nat.le_antisymm h_ab (Nat.le_trans h_d (Nat.add_le_add h_sU h_sW))
  have hsp := nat_eq_of_add_le_split h_sU h_sW (Nat.le_trans h_ab h_d)
  have ha_cap : a <= r - 1 := by rw [← hsp.1]; exact h_sU_cap
  exact ⟨hab_eq, hsp.1, hsp.2, ha_cap⟩

theorem onesided_rank_coset_squeeze_right
    (r a b sU sW : Nat)
    (h_d : r + 1 <= 1 + sU + sW) (h_sU : sU + 1 <= a)
    (h_sW : sW <= b) (h_sW_cap : sW <= r - 1) (h_ab : a + b <= r + 1) :
    a + b = r + 1 /\ sU + 1 = a /\ sW = b /\ b <= r - 1 := by
  have h1 : 1 + sU + sW = (sU + 1) + sW := by rw [Nat.add_comm 1 sU]
  rw [h1] at h_d
  have hab_eq : a + b = r + 1 := Nat.le_antisymm h_ab (Nat.le_trans h_d (Nat.add_le_add h_sU h_sW))
  have hsp := nat_eq_of_add_le_split h_sU h_sW (Nat.le_trans h_ab h_d)
  have hb_cap : b <= r - 1 := by rw [← hsp.2]; exact h_sW_cap
  exact ⟨hab_eq, hsp.1, hsp.2, hb_cap⟩

theorem onesided_line2_impossible
    (r a b sU sW : Nat)
    (h_d : r + 1 <= 1 + sU + sW) (h_sU : sU <= a) (h_sW : sW + 1 <= b)
    (h_line2 : a + b <= r) : False := by
  have h1 : 1 + sU + sW = sU + (sW + 1) := by
    rw [Nat.add_comm 1 sU, Nat.add_assoc, Nat.add_comm 1 sW]
  rw [h1] at h_d
  exact Nat.not_succ_le_self r (Nat.le_trans h_d (Nat.le_trans (Nat.add_le_add h_sU h_sW) h_line2))

theorem twosided_rank_coset_exact_r
    (r a b sU sW : Nat)
    (h_d : r + 1 <= 1 + sU + sW) (h_sU : sU <= a) (h_sW : sW <= b) (h_step3 : a + b <= r) :
    a + b = r /\ sU = a /\ sW = b := by
  have h1 : 1 + sU + sW = (sU + sW) + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 (sU + sW)]
  rw [h1] at h_d
  have hr_le : r <= sU + sW := Nat.le_of_succ_le_succ h_d
  have hab_eq : a + b = r := Nat.le_antisymm h_step3 (Nat.le_trans hr_le (Nat.add_le_add h_sU h_sW))
  have hsp := nat_eq_of_add_le_split h_sU h_sW (Nat.le_trans h_step3 hr_le)
  exact ⟨hab_eq, hsp.1, hsp.2⟩

def listSum : List Nat -> Nat
  | [] => 0
  | x :: xs => x + listSum xs

def countGe2 : List Nat -> Nat
  | [] => 0
  | x :: xs => (match x with | 0 => 0 | 1 => 0 | _ + 2 => 1) + countGe2 xs

private theorem sum_ge_len_plus_excess :
    forall (ms : List Nat), (forall x, x ∈ ms -> 1 <= x) -> ms.length + countGe2 ms <= listSum ms
  | [], _ => Nat.le_refl 0
  | x :: xs, hpos => by
      have hx : 1 <= x := hpos x (List.Mem.head xs)
      have hxs := sum_ge_len_plus_excess xs (fun y hy => hpos y (List.Mem.tail x hy))
      cases x with
      | zero => exact False.elim (Nat.not_lt_zero 0 hx)
      | succ k =>
          cases k with
          | zero =>
              change (xs.length + 1) + (0 + countGe2 xs) <= 1 + listSum xs
              rw [Nat.zero_add, Nat.add_comm xs.length 1, Nat.add_assoc]
              exact Nat.add_le_add_left hxs 1
          | succ m =>
              change (xs.length + 1) + (1 + countGe2 xs) <= (m + 2) + listSum xs
              have hl : (xs.length + 1) + (1 + countGe2 xs) = 2 + (xs.length + countGe2 xs) := by
                rw [Nat.add_comm xs.length 1, Nat.add_assoc, ← Nat.add_assoc xs.length 1 (countGe2 xs),
                    Nat.add_comm xs.length 1, Nat.add_assoc 1 xs.length (countGe2 xs),
                    ← Nat.add_assoc 1 1 (xs.length + countGe2 xs)]
              rw [hl]; exact Nat.add_le_add (Nat.le_add_left 2 m) hxs

private theorem countGe2_eq_zero_all_one :
    forall (ms : List Nat), (forall x, x ∈ ms -> 1 <= x) -> countGe2 ms = 0 -> forall x, x ∈ ms -> x = 1
  | [], _, _, _, h => nomatch h
  | x :: xs, hpos, h0, y, hy => by
      have hx : 1 <= x := hpos x (List.Mem.head xs)
      cases x with
      | zero => exact False.elim (Nat.not_lt_zero 0 hx)
      | succ k =>
          cases k with
          | zero =>
              change 0 + countGe2 xs = 0 at h0
              rw [Nat.zero_add] at h0
              cases hy with
              | head _ => rfl
              | tail _ hy' =>
                  exact countGe2_eq_zero_all_one xs (fun z hz => hpos z (List.Mem.tail 1 hz)) h0 y hy'
          | succ m =>
              change 1 + countGe2 xs = 0 at h0
              rw [Nat.add_comm] at h0
              exact False.elim (by cases h0)

theorem edge_multiplicity_dichotomy
    (r : Nat) (ms : List Nat)
    (hpos : forall x, x ∈ ms -> 1 <= x) (hconn : r - 1 <= ms.length) (hsum : listSum ms = r) :
    (ms.length = r /\ forall x, x ∈ ms -> x = 1) \/ (ms.length = r - 1 /\ countGe2 ms <= 1) := by
  have hbound : ms.length + countGe2 ms <= r := by rw [← hsum]; exact sum_ge_len_plus_excess ms hpos
  have hlen_le : ms.length <= r := Nat.le_trans (Nat.le_add_right ms.length (countGe2 ms)) hbound
  cases Nat.eq_or_lt_of_le hlen_le with
  | inl heq =>
      left
      have h0le : countGe2 ms <= 0 := by
        rw [heq] at hbound
        exact le_of_add_l (by rw [Nat.add_zero]; exact hbound)
      exact ⟨heq, countGe2_eq_zero_all_one ms hpos (Nat.le_antisymm h0le (Nat.zero_le _))⟩
  | inr hlt =>
      right
      cases r with
      | zero => exact False.elim (Nat.not_lt_zero ms.length hlt)
      | succ r' =>
          have hle_rm1 : ms.length <= r' := Nat.le_of_succ_le_succ hlt
          have hlen_eq : ms.length = r' := Nat.le_antisymm hle_rm1 hconn
          have hge2 : countGe2 ms <= 1 := by
            rw [hlen_eq] at hbound
            exact le_of_add_l hbound
          exact ⟨hlen_eq, hge2⟩

theorem leaf_peeling_left_forces_zero_shift
    (b1 b2 t uU uW : Nat) (huU : 1 <= uU) (hleft : t * uU = 0) (hright : b1 = b2 + t * uW) :
    t = 0 /\ b1 = b2 := by
  have ht : t = 0 := by
    cases t with
    | zero => rfl
    | succ k =>
        rw [Nat.succ_mul] at hleft
        have hpos : 1 <= k * uU + uU := Nat.le_trans huU (Nat.le_add_left uU (k * uU))
        rw [hleft] at hpos; exact False.elim (Nat.not_lt_zero 0 hpos)
  rw [ht, Nat.zero_mul, Nat.add_zero] at hright
  exact ⟨ht, hright⟩

theorem leaf_peeling_right_forces_zero_shift
    (a1 a2 t uU uW : Nat) (huW : 1 <= uW) (hleft : a1 = a2 + t * uU) (hright : t * uW = 0) :
    t = 0 /\ a1 = a2 := by
  have ht : t = 0 := by
    cases t with
    | zero => rfl
    | succ k =>
        rw [Nat.succ_mul] at hright
        have hpos : 1 <= k * uW + uW := Nat.le_trans huW (Nat.le_add_left uW (k * uW))
        rw [hright] at hpos; exact False.elim (Nat.not_lt_zero 0 hpos)
  rw [ht, Nat.zero_mul, Nat.add_zero] at hleft
  exact ⟨ht, hleft⟩

theorem case2b_four_walk_pairing1_zero
    (a1 a2 b1 : Nat) (h12 : a1 + b1 = a2 + b1) : a1 = a2 :=
  add_r_cancel h12

theorem case2b_four_walk_pairing2_zero
    (a1 b1 b2 : Nat) (h14 : a1 + b2 = a1 + b1) : b1 = b2 :=
  (add_l_cancel h14).symm

theorem case2b_four_walk_pairing3_zero
    (a1 a2 b1 b2 : Nat) (h13 : a1 + b2 = a2 + b1) (h24 : a2 + b2 = a1 + b1) :
    a1 = a2 /\ b1 = b2 := by
  have hsum : (a1 + a2) + (b2 + b2) = (a1 + a2) + (b1 + b1) := by
    have hadd : (a1 + b2) + (a2 + b2) = (a2 + b1) + (a1 + b1) :=
      (congrArg (fun x => x + (a2 + b2)) h13).trans (congrArg (fun x => (a2 + b1) + x) h24)
    have hl : (a1 + b2) + (a2 + b2) = (a1 + a2) + (b2 + b2) := by
      rw [Nat.add_assoc, ← Nat.add_assoc b2 a2 b2, Nat.add_comm b2 a2,
          Nat.add_assoc a2 b2 b2, ← Nat.add_assoc]
    have hr : (a2 + b1) + (a1 + b1) = (a1 + a2) + (b1 + b1) := by
      rw [Nat.add_assoc, ← Nat.add_assoc b1 a1 b1, Nat.add_comm b1 a1,
          Nat.add_assoc a1 b1 b1, ← Nat.add_assoc, Nat.add_comm a2 a1]
    rw [← hl, ← hr]; exact hadd
  have hb : b1 = b2 := (nat_eq_of_two_mul_eq (add_l_cancel hsum)).symm
  rw [← hb] at h13
  exact ⟨add_r_cancel h13, hb⟩

private theorem doubled_cycle_shift_const
    (m : Nat) (phi : Nat -> Nat)
    (hstep : forall s, s < 2 * m -> phi (s + 2 * m) + phi (s + 1) = phi s + phi (s + 1 + 2 * m)) :
    forall s, s <= 2 * m -> phi (s + 2 * m) + phi 0 = phi s + phi (2 * m) := by
  intro s
  induction s with
  | zero => intro _; rw [Nat.zero_add, Nat.add_comm]
  | succ k ih =>
      intro hle
      have h1 := ih (Nat.le_of_lt hle)
      have h2 := hstep k hle
      have hcomb :
          phi (k + 2 * m) + (phi (k + 1) + phi (2 * m)) =
          phi (k + 2 * m) + (phi (k + 1 + 2 * m) + phi 0) := by
        have hL := congrArg (fun x => x + phi (2 * m)) h2
        have hR : (phi k + phi (k + 1 + 2 * m)) + phi (2 * m) =
                  phi (k + 1 + 2 * m) + (phi k + phi (2 * m)) := by
          rw [Nat.add_comm (phi k) (phi (k + 1 + 2 * m)), Nat.add_assoc]
        have hR2 : phi (k + 1 + 2 * m) + (phi k + phi (2 * m)) =
                   phi (k + 2 * m) + (phi (k + 1 + 2 * m) + phi 0) := by
          rw [← h1, Nat.add_comm (phi (k + 1 + 2 * m)) (phi (k + 2 * m) + phi 0),
              Nat.add_assoc, Nat.add_comm (phi 0) (phi (k + 1 + 2 * m))]
        rw [← Nat.add_assoc]; exact hL.trans (hR.trans hR2)
      exact (add_l_cancel hcomb).symm

theorem case2a_doubled_even_cycle_zero_shift
    (m : Nat) (phi : Nat -> Nat)
    (hclosed : phi (4 * m) = phi 0)
    (hstep : forall s, s < 2 * m -> phi (s + 2 * m) + phi (s + 1) = phi s + phi (s + 1 + 2 * m)) :
    forall s, s <= 2 * m -> phi (s + 2 * m) = phi s := by
  have hconst := doubled_cycle_shift_const m phi hstep
  have h2m := hconst (2 * m) (Nat.le_refl (2 * m))
  have h4m : 2 * m + 2 * m = 4 * m := by
    rw [Nat.two_mul, Nat.succ_mul 3 m, Nat.succ_mul 2 m, Nat.two_mul, ← Nat.add_assoc]
  rw [h4m, hclosed] at h2m
  have h0eq : phi 0 = phi (2 * m) := nat_eq_of_two_mul_eq h2m
  intro s hs
  have hcs := hconst s hs
  rw [← h0eq] at hcs
  exact add_r_cancel hcs

end OneSidedRigidity
end PaperLIII
