-- Discrete scaffolding for exact two-window monotone Abel summation by parts,
-- left-boundary drop soundness, prefix-max table caps, and ceiling-index lookup
-- soundness. Zero external imports, literal [] axioms.

namespace CubeNativeProphetLaplace.TwoWindowAbelSummation

namespace Internal

def nMin (a b : Nat) : Nat := if a <= b then a else b
def nMax (a b : Nat) : Nat := if a <= b then b else a

theorem nMin_le_left (a b : Nat) : nMin a b <= a := by
  unfold nMin; split
  · exact Nat.le_refl a
  · next h =>
    cases Nat.le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

theorem le_nMin (x a b : Nat) (ha : x <= a) (hb : x <= b) : x <= nMin a b := by
  unfold nMin; split
  · exact ha
  · exact hb

theorem le_nMax_left (a b : Nat) : a <= nMax a b := by
  unfold nMax; split
  · next h => exact h
  · exact Nat.le_refl a

theorem le_nMax_right (a b : Nat) : b <= nMax a b := by
  unfold nMax; split
  · exact Nat.le_refl b
  · next h =>
    cases Nat.le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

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

def abelDirect (M_prev g_prev : Nat) : List (Nat × Nat) -> Nat
  | [] => 0
  | (M_next, g_next) :: t => (M_next - M_prev) * g_prev + abelDirect M_next g_next t

def abelParts (M_prev g_prev : Nat) : List (Nat × Nat) -> Nat
  | [] => M_prev * g_prev
  | (M_next, g_next) :: t => M_next * (g_prev - g_next) + abelParts M_next g_next t

def validWindow (M_prev g_prev : Nat) : List (Nat × Nat) -> Prop
  | [] => True
  | (M_next, g_next) :: t => M_prev <= M_next ∧ g_next <= g_prev ∧ validWindow M_next g_next t

def ceilQuot (q : Nat) : Nat -> Nat
  | 0 => q
  | _ + 1 => q + 1

end Internal

open Internal

/-- Exact zero-subtraction Abel summation-by-parts identity on arbitrary finite windows:
    abelDirect M0 g0 xs + M0 * g0 = abelParts M0 g0 xs. -/
theorem abel_window_identity :
    ∀ (xs : List (Nat × Nat)) (M0 g0 : Nat), validWindow M0 g0 xs ->
      abelDirect M0 g0 xs + M0 * g0 = abelParts M0 g0 xs
  | [], M0, g0, _ => by
    unfold abelDirect abelParts
    exact Nat.zero_add (M0 * g0)
  | (M1, g1) :: t, M0, g0, ⟨hM, hg, ht⟩ => by
    have ih := abel_window_identity t M1 g1 ht
    have hM_step : (M1 - M0) * g0 + M0 * g0 = M1 * g0 := by
      rw [← nAddMul (M1 - M0) M0 g0, nSub_add_cancel hM]
    have hg_step : M1 * (g0 - g1) + M1 * g1 = M1 * g0 := by
      rw [← Nat.mul_add M1 (g0 - g1) g1, nSub_add_cancel hg]
    change ((M1 - M0) * g0 + abelDirect M1 g1 t) + M0 * g0 =
           M1 * (g0 - g1) + abelParts M1 g1 t
    calc
      ((M1 - M0) * g0 + abelDirect M1 g1 t) + M0 * g0
          = ((M1 - M0) * g0 + M0 * g0) + abelDirect M1 g1 t := by
            rw [Nat.add_assoc ((M1 - M0) * g0) (abelDirect M1 g1 t) (M0 * g0),
                Nat.add_comm (abelDirect M1 g1 t) (M0 * g0),
                ← Nat.add_assoc ((M1 - M0) * g0) (M0 * g0) (abelDirect M1 g1 t)]
      _ = M1 * g0 + abelDirect M1 g1 t := by rw [hM_step]
      _ = (M1 * (g0 - g1) + M1 * g1) + abelDirect M1 g1 t := by rw [← hg_step]
      _ = M1 * (g0 - g1) + (abelDirect M1 g1 t + M1 * g1) := by
            rw [Nat.add_assoc (M1 * (g0 - g1)) (M1 * g1) (abelDirect M1 g1 t),
                Nat.add_comm (M1 * g1) (abelDirect M1 g1 t)]
      _ = M1 * (g0 - g1) + abelParts M1 g1 t := by rw [ih]

/-- Dropping the non-positive left-boundary term -M0 * g0 preserves upper-bound soundness. -/
theorem abel_drop_left_boundary_sound (xs : List (Nat × Nat)) (M0 g0 : Nat)
    (hv : validWindow M0 g0 xs) :
    abelDirect M0 g0 xs <= abelParts M0 g0 xs := by
  have h := abel_window_identity xs M0 g0 hv
  rw [← h]
  exact Nat.le_add_right _ (M0 * g0)

/-- Three-piece window partition [0, c_lo], (c_lo, c_hi], (c_hi, K] soundness. -/
theorem three_piece_partition_sound (s1 s2 s3 u1 u2 u3 : Nat)
    (h1 : s1 <= u1) (h2 : s2 <= u2) (h3 : s3 <= u3) :
    s1 + s2 + s3 <= u1 + u2 + u3 :=
  Nat.add_le_add (Nat.add_le_add h1 h2) h3

/-- Running prefix-max enforces monotone window caps. -/
theorem prefix_max_cap (q_prev q_cur : Nat) :
    q_prev <= nMax q_prev q_cur ∧ q_cur <= nMax q_prev q_cur :=
  ⟨le_nMax_left q_prev q_cur, le_nMax_right q_prev q_cur⟩

/-- Exact ceiling-index lookup soundness on monotone cumulative tables. -/
theorem ceil_quot_lookup_sound (tab : Nat -> Nat)
    (hmono : ∀ a b, a <= b -> tab a <= tab b) (x q rem step : Nat)
    (hdecomp : x = q * step + rem) (hrem : rem <= step) :
    x <= ceilQuot q rem * step ∧ tab q <= tab (ceilQuot q rem) := by
  cases rem with
  | zero =>
    change x <= q * step ∧ tab q <= tab q
    refine ⟨?_, Nat.le_refl (tab q)⟩
    rw [hdecomp, Nat.add_zero]
    exact Nat.le_refl (q * step)
  | succ r =>
    change x <= (q + 1) * step ∧ tab q <= tab (q + 1)
    refine ⟨?_, hmono q (q + 1) (Nat.le_succ q)⟩
    rw [hdecomp, nAddMul q 1 step, Nat.one_mul]
    exact Nat.add_le_add_left hrem (q * step)

/-- Zero-regression fusion over cutoffs via nMin. -/
theorem cutoff_fusion_nonregressing (exact_tot best_prev cand : Nat)
    (h1 : exact_tot <= best_prev) (h2 : exact_tot <= cand) :
    exact_tot <= nMin best_prev cand ∧ nMin best_prev cand <= best_prev :=
  ⟨le_nMin exact_tot best_prev cand h1 h2, nMin_le_left best_prev cand⟩

end CubeNativeProphetLaplace.TwoWindowAbelSummation
