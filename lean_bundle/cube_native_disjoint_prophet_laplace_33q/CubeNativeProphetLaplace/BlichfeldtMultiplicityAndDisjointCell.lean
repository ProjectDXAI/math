-- Discrete scaffolding for Blichfeldt parabolic multiplicity-1 packing,
-- disjoint uniform-ball packing, and multi-tier sublattice-separated
-- disjoint-cell subtraction. Zero external imports, literal [] axioms.

namespace CubeNativeProphetLaplace.BlichfeldtMultiplicityAndDisjointCell

namespace Internal

def nMin (a b : Nat) : Nat := if a <= b then a else b

theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nSub_add_cancel {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m =>
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, ih (Nat.le_of_succ_le_succ h)]

theorem nSub_anti_right {a b c : Nat} (h : b <= c) : a - c <= a - b := by
  induction h with
  | refl => exact Nat.le_refl (a - b)
  | @step m _ ih => exact Nat.le_trans (Nat.pred_le (a - m)) ih

theorem nLeOfAddLeAddRight {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

end Internal

open Internal

/-- Two-point Blichfeldt parabolic weight bound from the parallelogram separation inequality. -/
theorem blichfeldt_pair_weight_le_one (T2 dx2 dy2 : Nat)
    (hsep : T2 <= 2 * dx2 + 2 * dy2)
    (hx : 2 * dx2 <= T2) (hy : 2 * dy2 <= T2) :
    (T2 - 2 * dx2) + (T2 - 2 * dy2) <= T2 := by
  have hsum : (T2 - 2 * dx2) + (T2 - 2 * dy2) + (2 * dx2 + 2 * dy2) = T2 + T2 := by
    have h1 : (T2 - 2 * dx2) + 2 * dx2 = T2 := nSub_add_cancel hx
    have h2 : (T2 - 2 * dy2) + 2 * dy2 = T2 := nSub_add_cancel hy
    calc
      (T2 - 2 * dx2) + (T2 - 2 * dy2) + (2 * dx2 + 2 * dy2)
          = ((T2 - 2 * dx2) + 2 * dx2) + ((T2 - 2 * dy2) + 2 * dy2) := by
            rw [Nat.add_assoc (T2 - 2 * dx2) (T2 - 2 * dy2) (2 * dx2 + 2 * dy2)]
            rw [← Nat.add_assoc (T2 - 2 * dy2) (2 * dx2) (2 * dy2)]
            rw [Nat.add_comm (T2 - 2 * dy2) (2 * dx2)]
            rw [Nat.add_assoc (2 * dx2) (T2 - 2 * dy2) (2 * dy2)]
            rw [← Nat.add_assoc (T2 - 2 * dx2) (2 * dx2) ((T2 - 2 * dy2) + 2 * dy2)]
      _ = T2 + T2 := by rw [h1, h2]
  have hle : (T2 - 2 * dx2) + (T2 - 2 * dy2) + T2 <= T2 + T2 := by
    calc
      (T2 - 2 * dx2) + (T2 - 2 * dy2) + T2
          <= (T2 - 2 * dx2) + (T2 - 2 * dy2) + (2 * dx2 + 2 * dy2) := Nat.add_le_add_left hsep _
      _ = T2 + T2 := hsum
  exact nLeOfAddLeAddRight hle

/-- General k-point Blichfeldt multiplicity-1 closure from the variance separation bound. -/
theorem blichfeldt_kpoint_multiplicity_one (k T2 sum_2d2 : Nat)
    (hk : 1 <= k) (hvar : (k - 1) * T2 <= sum_2d2) (_hcap : sum_2d2 <= k * T2) :
    k * T2 - sum_2d2 <= T2 := by
  have hk1 : (k - 1) + 1 = k := nSub_add_cancel hk
  have hdecomp : k * T2 = (k - 1) * T2 + T2 := by
    calc
      k * T2 = ((k - 1) + 1) * T2 := by rw [hk1]
      _ = (k - 1) * T2 + 1 * T2 := nAddMul (k - 1) 1 T2
      _ = (k - 1) * T2 + T2 := by rw [Nat.one_mul]
  have h1 : k * T2 - sum_2d2 <= k * T2 - (k - 1) * T2 := nSub_anti_right hvar
  have h2 : k * T2 - (k - 1) * T2 = T2 := by
    rw [hdecomp, Nat.add_comm ((k - 1) * T2) T2]
    induction ((k - 1) * T2) with
    | zero => rfl
    | succ m ih =>
      change ((T2 + m) + 1) - (m + 1) = T2
      rw [Nat.succ_sub_succ]
      exact ih
  rw [h2] at h1
  exact h1

/-- Disjoint uniform-ball packing at radius r_u <= T / 2. -/
theorem uniform_ball_disjoint (T r_u dx dy : Nat)
    (hrad : 2 * r_u <= T) (htri : T <= dx + dy) (hx : dx < r_u) :
    ¬ (dy < r_u) := by
  intro hy
  have hsum : dx + dy < r_u + r_u := Nat.add_lt_add hx hy
  rw [← Nat.two_mul] at hsum
  exact Nat.not_lt_of_ge htri (Nat.lt_of_lt_of_le hsum hrad)

/-- Exact disjoint-cell subtraction inequality: c1*(N0 + N1) <= W + delta*N0. -/
theorem disjoint_cell_subtraction (c0 delta c1 N0 N1 W : Nat)
    (hc : c0 + delta = c1)
    (hvol : c0 * N0 + c1 * N1 <= W) :
    c1 * (N0 + N1) <= W + delta * N0 := by
  have hexp : c1 * (N0 + N1) = (c0 * N0 + c1 * N1) + delta * N0 := by
    calc
      c1 * (N0 + N1) = c1 * N0 + c1 * N1 := Nat.mul_add c1 N0 N1
      _ = (c0 + delta) * N0 + c1 * N1 := by rw [← hc]
      _ = (c0 * N0 + delta * N0) + c1 * N1 := by rw [nAddMul c0 delta N0]
      _ = c0 * N0 + (delta * N0 + c1 * N1) := Nat.add_assoc (c0 * N0) (delta * N0) (c1 * N1)
      _ = c0 * N0 + (c1 * N1 + delta * N0) := by rw [Nat.add_comm (delta * N0) (c1 * N1)]
      _ = (c0 * N0 + c1 * N1) + delta * N0 := (Nat.add_assoc (c0 * N0) (c1 * N1) (delta * N0)).symm
  rw [hexp]
  exact Nat.add_le_add_right hvol (delta * N0)

/-- Disjoint-cell subtraction never exceeds the unsubtracted union bound. -/
theorem disjoint_cell_beats_naive_union (c0 delta c1 N0 W : Nat)
    (hc : c0 + delta = c1) :
    W + delta * N0 <= W + c1 * N0 := by
  have hd : delta <= c1 := by rw [← hc]; exact Nat.le_add_left delta c0
  exact Nat.add_le_add_left (Nat.mul_le_mul_right N0 hd) W

/-- Monotone transfer to any certified upper bound N0 <= N0_ub. -/
theorem disjoint_cell_ub_transfer (c0 delta c1 N0 N0_ub N1 W : Nat)
    (hc : c0 + delta = c1)
    (hvol : c0 * N0 + c1 * N1 <= W)
    (hN0 : N0 <= N0_ub) :
    c1 * (N0 + N1) <= W + delta * N0_ub :=
  Nat.le_trans
    (disjoint_cell_subtraction c0 delta c1 N0 N1 W hc hvol)
    (Nat.add_le_add_left (Nat.mul_le_mul_left delta hN0) W)

/-- Additive lower-bound cell-packing form for arbitrary N0_lb <= N0. -/
theorem disjoint_cell_lower_bound_form (c0 delta c1 N0 N0_lb N1 W : Nat)
    (hc : c0 + delta = c1)
    (hsum : N0 + N1 <= W)
    (hlb : N0_lb <= N0) :
    c0 * N0 + c1 * N1 + delta * N0_lb <= c1 * W := by
  have h1 : c0 * N0 + c1 * N1 + delta * N0_lb <= c0 * N0 + c1 * N1 + delta * N0 :=
    Nat.add_le_add_left (Nat.mul_le_mul_left delta hlb) (c0 * N0 + c1 * N1)
  have h2 : c0 * N0 + c1 * N1 + delta * N0 = c1 * (N0 + N1) := by
    calc
      c0 * N0 + c1 * N1 + delta * N0
          = c0 * N0 + (c1 * N1 + delta * N0) := Nat.add_assoc (c0 * N0) (c1 * N1) (delta * N0)
      _ = c0 * N0 + (delta * N0 + c1 * N1) := by rw [Nat.add_comm (c1 * N1) (delta * N0)]
      _ = (c0 * N0 + delta * N0) + c1 * N1 := (Nat.add_assoc (c0 * N0) (delta * N0) (c1 * N1)).symm
      _ = (c0 + delta) * N0 + c1 * N1 := by rw [← nAddMul c0 delta N0]
      _ = c1 * N0 + c1 * N1 := by rw [hc]
      _ = c1 * (N0 + N1) := (Nat.mul_add c1 N0 N1).symm
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left c1 hsum)

/-- Exact threshold nesting for the two-tier separation thresholds 0.120 < 0.195. -/
theorem two_tier_threshold_nesting (r_min M : Nat)
    (h195 : 195 * M <= r_min) :
    120 * M <= r_min :=
  Nat.le_trans (Nat.mul_le_mul_right M (by decide : 120 <= 195)) h195

end CubeNativeProphetLaplace.BlichfeldtMultiplicityAndDisjointCell
