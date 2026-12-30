-- Discrete scaffolding for exact zero-slack 1D arithmetic-progression tent sums
-- and 2-block anisotropic Babai shrinkage over the Karamata polytope.
-- Zero external imports, literal [] axioms.

namespace CubeNativeProphetLaplace.Exact1DAPAndAnisoBabai

namespace Internal

def nMax (a b : Nat) : Nat := if a <= b then b else a

theorem nMax_ge_left (a b : Nat) : a <= nMax a b := by
  unfold nMax
  split
  · next h => exact h
  · exact Nat.le_refl a

theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add a (b * k) b, ih]

theorem nSub_add_cancel {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m =>
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, ih (Nat.le_of_succ_le_succ h)]

theorem nSub_eq_zero_of_le : ∀ {a b : Nat}, a <= b -> a - b = 0
  | 0, _, _ => Nat.zero_sub _
  | a + 1, 0, h => False.elim (Nat.not_lt_zero a h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    exact nSub_eq_zero_of_le (Nat.le_of_succ_le_succ h)

theorem nSub_le_sub_left (M : Nat) {a b : Nat} (h : a <= b) : M - b <= M - a := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans (Nat.pred_le (M - m)) ih

theorem nPow_mono_base {a b : Nat} (h : a <= b) : ∀ k : Nat, a ^ k <= b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (nPow_mono_base h k) h

def apSum (M L : Nat) : Nat -> Nat
  | 0 => M
  | k + 1 => apSum M L k + 2 * (M - (k + 1) * L)

def listMax : List Nat -> Nat
  | [] => 0
  | x :: xs => nMax x (listMax xs)

end Internal

open Internal

/-- Exact zero-subtraction 1D arithmetic-progression identity:
    apSum M L k + k * (k + 1) * L = M + 2 * k * M for all k * L <= M. -/
theorem exact_1d_ap_identity (M L : Nat) :
    ∀ k : Nat, k * L <= M -> apSum M L k + k * (k + 1) * L = M + 2 * k * M
  | 0, _ => by
    unfold apSum
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
  | k + 1, hk1 => by
    have hk : k * L <= M := Nat.le_trans (Nat.mul_le_mul_right L (Nat.le_succ k)) hk1
    have ih := exact_1d_ap_identity M L k hk
    have hstep : 2 * (M - (k + 1) * L) + 2 * ((k + 1) * L) = 2 * M := by
      rw [← Nat.mul_add 2 (M - (k + 1) * L) ((k + 1) * L), nSub_add_cancel hk1]
    have htri : (k + 1) * (k + 2) * L = k * (k + 1) * L + 2 * ((k + 1) * L) := by
      have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
        rw [Nat.mul_add (k + 1) k 2, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
      rw [h1, nAddMul (k * (k + 1)) (2 * (k + 1)) L, nMulAssoc 2 (k + 1) L]
    have hrhs : M + 2 * (k + 1) * M = (M + 2 * k * M) + 2 * M := by
      rw [Nat.mul_add 2 k 1, Nat.mul_one, nAddMul (2 * k) 2 M, Nat.add_assoc M (2 * k * M) (2 * M)]
    change apSum M L k + 2 * (M - (k + 1) * L) + (k + 1) * (k + 2) * L = M + 2 * (k + 1) * M
    rw [htri, hrhs]
    calc
      apSum M L k + 2 * (M - (k + 1) * L) + (k * (k + 1) * L + 2 * ((k + 1) * L))
          = (apSum M L k + k * (k + 1) * L) + (2 * (M - (k + 1) * L) + 2 * ((k + 1) * L)) := by
            rw [Nat.add_assoc (apSum M L k) (2 * (M - (k + 1) * L)) (k * (k + 1) * L + 2 * ((k + 1) * L))]
            rw [← Nat.add_assoc (2 * (M - (k + 1) * L)) (k * (k + 1) * L) (2 * ((k + 1) * L))]
            rw [Nat.add_comm (2 * (M - (k + 1) * L)) (k * (k + 1) * L)]
            rw [Nat.add_assoc (k * (k + 1) * L) (2 * (M - (k + 1) * L)) (2 * ((k + 1) * L))]
            rw [← Nat.add_assoc (apSum M L k) (k * (k + 1) * L) (2 * (M - (k + 1) * L) + 2 * ((k + 1) * L))]
      _ = (M + 2 * k * M) + 2 * M := by rw [ih, hstep]

/-- Tail terms vanish identically once (k + 1) * L >= M. -/
theorem ap_tail_vanishes (M L k : Nat) (h : M <= (k + 1) * L) :
    M - (k + 1) * L = 0 :=
  nSub_eq_zero_of_le h

/-- Replacing true span step L by a certified lower bound L_min <= L preserves upper-bound validity. -/
theorem ap_step_lower_bound_mono (M L_min L : Nat) (hL : L_min <= L) :
    ∀ k : Nat, apSum M L k <= apSum M L_min k
  | 0 => Nat.le_refl M
  | k + 1 => by
    have ih := ap_step_lower_bound_mono M L_min L hL k
    have hmul : (k + 1) * L_min <= (k + 1) * L := Nat.mul_le_mul_left (k + 1) hL
    have hsub : M - (k + 1) * L <= M - (k + 1) * L_min := nSub_le_sub_left M hmul
    exact Nat.add_le_add ih (Nat.mul_le_mul_left 2 hsub)

/-- Anisotropic 2-block Babai shrinkage preserves disjoint fundamental-cell containment. -/
theorem aniso_box_disjoint_containment (x1 x2 th1 th2 D : Nat)
    (h1 : th1 <= D) (h2 : th2 <= D) :
    th1 * x1 + th2 * x2 <= D * x1 + D * x2 :=
  Nat.add_le_add (Nat.mul_le_mul_right x1 h1) (Nat.mul_le_mul_right x2 h2)

/-- Exact 2-block anisotropic Babai volume product scaling. -/
theorem aniso_volume_scaling (th1 th2 D n1 n2 : Nat)
    (h1 : th1 <= D) (h2 : th2 <= D) :
    (th1 ^ n1) * (th2 ^ n2) <= (D ^ n1) * (D ^ n2) :=
  Nat.mul_le_mul (nPow_mono_base h1 n1) (nPow_mono_base h2 n2)

/-- Weighted 2-block squared-norm reduction under shrinkage th1, th2 <= D. -/
theorem aniso_q_reduction (th1 th2 D q1 q2 : Nat)
    (h1 : th1 <= D) (h2 : th2 <= D) :
    (th1 * th1) * q1 + (th2 * th2) * q2 <= (D * D) * (q1 + q2) := by
  have hs1 : th1 * th1 <= D * D := Nat.mul_le_mul h1 h1
  have hs2 : th2 * th2 <= D * D := Nat.mul_le_mul h2 h2
  rw [Nat.mul_add (D * D) q1 q2]
  exact Nat.add_le_add (Nat.mul_le_mul_right q1 hs1) (Nat.mul_le_mul_right q2 hs2)

/-- Karamata polytope breakpoint maximum dominates any interior value bounded by the head. -/
theorem karamata_breakpoint_list_max (val_pt bp_head : Nat) (bp_tail : List Nat)
    (hhead : val_pt <= bp_head) :
    val_pt <= listMax (bp_head :: bp_tail) :=
  Nat.le_trans hhead (nMax_ge_left bp_head (listMax bp_tail))

end CubeNativeProphetLaplace.Exact1DAPAndAnisoBabai
