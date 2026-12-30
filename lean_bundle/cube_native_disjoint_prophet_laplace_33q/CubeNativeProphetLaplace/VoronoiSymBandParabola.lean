-- Discrete algebraic and geometric-envelope scaffolding for Voronoi quotient
-- tiling, coarea surface-spike exponent balance, and symmetric-band parabola
-- second-moment shift cancellation. Zero external imports, literal [] axioms.

namespace CubeNativeProphetLaplace.VoronoiSymBandParabola

namespace Internal

theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add a (b * k) b, ih]

theorem nSuccSubSucc (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.pred ((a + 1) - (k + 1)) = Nat.pred (a - k)
    exact congrArg Nat.pred ih

theorem nAddSubCancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ k ih =>
    exact (nSuccSubSucc (a + k) k).trans ih

theorem nSubAddCancel {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m =>
      rw [nSuccSubSucc m k, ← Nat.add_assoc, ih (Nat.le_of_succ_le_succ h)]

theorem nSqAdd (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [nAddMul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a, Nat.two_mul]
  rw [Nat.add_assoc (a * a) (a * b) (a * b + b * b),
      ← Nat.add_assoc (a * b) (a * b) (b * b),
      ← Nat.add_assoc (a * a) (a * b + a * b) (b * b)]

end Internal

open Internal

/-- Gaussian upper-edge exponent domination: d^2 + v^2 <= (d + v)^2. -/
theorem coarea_upper_exponent_domination (d v : Nat) :
    d * d + v * v <= (d + v) * (d + v) := by
  rw [nSqAdd d v, Nat.add_assoc (d * d) (2 * (d * v)) (v * v),
      Nat.add_comm (2 * (d * v)) (v * v), ← Nat.add_assoc (d * d) (v * v) (2 * (d * v))]
  exact Nat.le_add_right (d * d + v * v) (2 * (d * v))

/-- Exact lower-edge dimension exponent balance 2*(q - 1) + (d1 - q) = (d1 + q - 1) - 1. -/
theorem coarea_lower_chord_exponent_balance (d1 q : Nat) (hq : 1 <= q) (hqd : q <= d1) :
    2 * (q - 1) + (d1 - q) = (d1 + q - 1) - 1 := by
  cases q with
  | zero => exact False.elim (Nat.not_lt_zero 0 hq)
  | succ k =>
    have hstep : (d1 - (k + 1)) + (k + 1) = d1 := nSubAddCancel hqd
    have h2 : k + (d1 - (k + 1)) = d1 - 1 := by
      have h3 : (k + (d1 - (k + 1))) + 1 = d1 := by
        rw [Nat.add_comm k (d1 - (k + 1)), Nat.add_assoc]
        exact hstep
      exact (nAddSubCancel (k + (d1 - (k + 1))) 1).symm.trans (congrArg (· - 1) h3)
    have h1 : 2 * k + (d1 - (k + 1)) = k + (d1 - 1) := by
      rw [Nat.two_mul, Nat.add_assoc, h2]
    have hd1 : 1 <= d1 := Nat.le_trans hq hqd
    have hs : (d1 - 1) + 1 = d1 := nSubAddCancel hd1
    have h5 : d1 + (k + 1) - 1 = d1 + k := by
      rw [← Nat.add_assoc]
      exact nAddSubCancel (d1 + k) 1
    have h6 : d1 + k - 1 = k + (d1 - 1) := by
      have h7 : (k + (d1 - 1)) + 1 = d1 + k := by
        rw [Nat.add_assoc, hs, Nat.add_comm]
      exact (congrArg (· - 1) h7.symm).trans (nAddSubCancel (k + (d1 - 1)) 1)
    exact h1.trans (h5.symm ▸ h6.symm)

/-- Conway-Sloane A_{r-1} Voronoi second-moment numerator identity for r >= 2. -/
theorem conway_sloane_Ar1_numerator_identity (r : Nat) (hr : 2 <= r) :
    (r - 1) * (r + 2) + 2 = r * r + r := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero 1 hr)
  | succ k =>
    cases k with
    | zero => exact False.elim (Nat.not_le_of_lt (Nat.lt_succ_self 1) hr)
    | succ m =>
      change (m + 1) * (m + 4) + 2 = (m + 2) * (m + 2) + (m + 2)
      rw [nAddMul, Nat.mul_add, Nat.mul_add, Nat.one_mul, nAddMul, Nat.mul_add, Nat.mul_add]
      have hL : (m * m + m * 4 + (m + 4)) + 2 = m * m + (m * 4 + m) + 6 := by
        calc
          (m * m + m * 4 + (m + 4)) + 2
              = (m * m + (m * 4 + m) + 4) + 2 := by
                rw [Nat.add_assoc (m * m) (m * 4) (m + 4), ← Nat.add_assoc (m * 4) m 4,
                    ← Nat.add_assoc (m * m) (m * 4 + m) 4]
          _ = m * m + (m * 4 + m) + 6 := by
                rw [Nat.add_assoc (m * m + (m * 4 + m)) 4 2]
      have hR : (m * m + m * 2 + (2 * m + 4)) + (m + 2) = m * m + (m * 4 + m) + 6 := by
        have h4m : m * 2 + 2 * m = m * 4 := by
          rw [Nat.mul_comm 2 m, ← Nat.mul_add m 2 2]
        calc
          (m * m + m * 2 + (2 * m + 4)) + (m + 2)
              = (m * m + m * 4 + 4) + (m + 2) := by
                rw [Nat.add_assoc (m * m) (m * 2) (2 * m + 4), ← Nat.add_assoc (m * 2) (2 * m) 4,
                    h4m, ← Nat.add_assoc (m * m) (m * 4) 4]
          _ = (m * m + m * 4) + (m + 6) := by
                rw [Nat.add_assoc (m * m + m * 4) 4 (m + 2), ← Nat.add_assoc 4 m 2,
                    Nat.add_comm 4 m, Nat.add_assoc m 4 2]
          _ = m * m + (m * 4 + m) + 6 := by
                rw [← Nat.add_assoc (m * m + m * 4) m 6, Nat.add_assoc (m * m) (m * 4) m]
      exact hL.trans hR.symm

/-- Quotient-tiling determinant factorization identity. -/
theorem voronoi_quotient_det_tiling_identity (vol_int sum_exp det_q det_ker : Nat)
    (h : vol_int = sum_exp * det_q) :
    vol_int * det_ker = sum_exp * (det_q * det_ker) := by
  rw [h, nMulAssoc]

/-- Symmetric-band outer radius quadratic bound: w^2 + 2*w*rin + ry^2 <= (w + (rin + ex))^2. -/
theorem symband_outer_radius_bound
    (R w rin ry ex : Nat)
    (hRw : R <= w)
    (hex : ry * ry <= rin * rin + 2 * (R * ex)) :
    w * w + 2 * (w * rin) + ry * ry <= (w + (rin + ex)) * (w + (rin + ex)) := by
  have hsq : (w + (rin + ex)) * (w + (rin + ex)) =
      w * w + 2 * (w * (rin + ex)) + (rin + ex) * (rin + ex) := nSqAdd w (rin + ex)
  have h1 : 2 * (w * (rin + ex)) = 2 * (w * rin) + 2 * (w * ex) := by
    rw [Nat.mul_add w rin ex, Nat.mul_add 2 (w * rin) (w * ex)]
  have h2 : rin * rin <= (rin + ex) * (rin + ex) := by
    rw [nSqAdd rin ex]
    exact Nat.le_trans (Nat.le_add_right (rin * rin) (2 * (rin * ex)))
      (Nat.le_add_right (rin * rin + 2 * (rin * ex)) (ex * ex))
  have h3 : 2 * (R * ex) <= 2 * (w * ex) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right ex hRw)
  have h4 : ry * ry <= 2 * (w * ex) + (rin + ex) * (rin + ex) := by
    have hA : ry * ry <= rin * rin + 2 * (w * ex) := Nat.le_trans hex (Nat.add_le_add_left h3 (rin * rin))
    rw [Nat.add_comm (2 * (w * ex)) ((rin + ex) * (rin + ex))]
    exact Nat.le_trans hA (Nat.add_le_add_right h2 (2 * (w * ex)))
  rw [hsq, h1, ← Nat.add_assoc (w * w) (2 * (w * rin)) (2 * (w * ex)),
      Nat.add_assoc (w * w + 2 * (w * rin)) (2 * (w * ex)) ((rin + ex) * (rin + ex))]
  exact Nat.add_le_add_left h4 (w * w + 2 * (w * rin))

/-- Even-symmetry cross-term cancellation: (base + c) + (base - c) = 2 * base. -/
theorem parabola_even_cross_term_cancel (base c : Nat) (hc : c <= base) :
    (base + c) + (base - c) = 2 * base := by
  rw [Nat.add_assoc base c (base - c), Nat.add_comm c (base - c), nSubAddCancel hc, Nat.two_mul]

/-- Parabola second-moment shift cancellation: (T2 + s2) - (w2 + s2) = T2 - w2. -/
theorem parabola_shift_identity (T2 w2 s2 : Nat) (hw : w2 <= T2) :
    (T2 + s2) - (w2 + s2) = T2 - w2 := by
  have h1 : (T2 - w2) + (w2 + s2) = T2 + s2 := by
    rw [← Nat.add_assoc (T2 - w2) w2 s2, nSubAddCancel hw]
  rw [← h1, nAddSubCancel (T2 - w2) (w2 + s2)]

/-- Negative control: omitting a positive surface spike breaks upper-bound soundness. -/
theorem nc_dropping_surface_spike_fails (I_vol : Nat) :
    ¬ (I_vol + 1 <= I_vol) :=
  Nat.not_succ_le_self I_vol

end CubeNativeProphetLaplace.VoronoiSymBandParabola
