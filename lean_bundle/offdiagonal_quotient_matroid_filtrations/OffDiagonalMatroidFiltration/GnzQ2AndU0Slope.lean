-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar I.1b (Theorem 3):
-- Exact 3-Case Constructive q_2-Clamp Derivative & Universal r_U u_0-Slope Reduction Across All 5 Branches.
import OffDiagonalMatroidFiltration.GnzTailAndMSlope

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def q2_mid_pair : PExpr × PExpr :=
  let pb := pv 0; let pq := pv 1; let pd := pv 2
  ((pb + pq) * (pb + pq + 2 * pd), pb * pb + 2 * (pb + pq) * (pq + pd))

private theorem q2_mid_ok : polyLe (normExpr q2_mid_pair.1) (normExpr q2_mid_pair.2) = true := rfl

private def q2_lo_pair : PExpr × PExpr :=
  let pb := pv 0; let pd := pv 1; let pg := pv 2
  ((pb + pd) * (pb + pd), pb * pb + 2 * (pb + pd + pg) * pd)

private theorem q2_lo_ok : polyLe (normExpr q2_lo_pair.1) (normExpr q2_lo_pair.2) = true := rfl

/-- Constructive pure-Nat clamp min(2*h, b0) using Nat.ble (zero Classical axioms). -/
def clampQ2 (h b0 : Nat) : Nat :=
  match Nat.ble (2 * h) b0 with
  | true => 2 * h
  | false => b0

/-- Theorem 3 (Exact 3-Case q_2-Clamp Derivative & Universal r_U u_0-Slope Reduction Across All 5 Branches):
    (a) For q2 = min(2*h, b0), q2' = min(2*h, b0 + db): q2'*(2*(b0+db) - q2') <= q2*(2*b0 - q2) + 4*h*db.
    (b) Exact u0-slope <= rU at fixed offset m_hi = u0 + (2*r - rU) across ALL 5 branches
        (Branch A, B_nom, B_ac, B_clo, B_ed) for ALL s1 + ag = rU, h <= min(ag, s1), t <= s1. -/
theorem gnz_q2_clamp_exact_slope_and_u0_reduction_all_branches
    (rU s1 ag h t b0 db du : Nat)
    (hrU : rU = s1 + ag)
    (hh_s1 : h <= s1)
    (_hh_ag : h <= ag)
    (ht_s1 : t <= s1) :
    (let q2 := clampQ2 h b0; let q2' := clampQ2 h (b0 + db)
     q2' * (2 * (b0 + db) - q2') <= q2 * (2 * b0 - q2) + 4 * h * db) ∧
    ((ag + h) * du <= rU * du) ∧
    (4 * h <= s1 -> (ag + 2 * h) * du <= rU * du) ∧
    (s1 <= 4 * h -> rU * ((ag + 2 * h) * du) <= (rU + (4 * h - s1)) * (rU * du)) ∧
    (2 * (t + ag) * du <= 2 * rU * du) ∧
    (rU * (2 * (t + ag) * du) <= (2 * rU + (3 * t + h - 2 * s1)) * (rU * du)) := by
  have hble_true_of_le : ∀ {a b : Nat}, a <= b -> Nat.ble a b = true := by
    intro a b h
    induction a generalizing b with
    | zero => rfl
    | succ a' ih =>
        cases b with
        | zero => exact absurd h (Nat.not_succ_le_zero a')
        | succ b' => exact ih (Nat.le_of_succ_le_succ h)
  have hle_of_ble_false : ∀ {a b : Nat}, Nat.ble a b = false -> b <= a := by
    intro a b h
    cases Nat.le_total a b with
    | inl hle => rw [hble_true_of_le hle] at h; cases h
    | inr hge => exact hge
  have hq2 : clampQ2 h (b0 + db) * (2 * (b0 + db) - clampQ2 h (b0 + db)) <=
             clampQ2 h b0 * (2 * b0 - clampQ2 h b0) + 4 * h * db := by
    dsimp only [clampQ2]
    cases hb1 : Nat.ble (2 * h) b0 with
    | true =>
        have h1 : 2 * h <= b0 := nat_le_of_ble_true hb1
        have h2 : 2 * h <= b0 + db := Nat.le_trans h1 (le_add_right_p b0 db)
        rw [hble_true_of_le h2]
        cases exists_add_of_le_p h1 with
        | intro r0 hr0 =>
            have hs1 : 2 * b0 - 2 * h = b0 + r0 := by
              have hEq : 2 * b0 = (b0 + r0) + 2 * h := by
                rw [← hr0]; let e : Nat -> Nat | 0 => h | _ => r0
                exact pexpr_eq_of_norm e (2 * (2 * pv 0 + pv 1)) (((2 * pv 0 + pv 1) + pv 1) + 2 * pv 0) rfl
              rw [hEq, add_sub_cancel_p]
            have hs2 : 2 * (b0 + db) - 2 * h = (b0 + r0) + 2 * db := by
              have hEq : 2 * (b0 + db) = ((b0 + r0) + 2 * db) + 2 * h := by
                rw [← hr0]; let e : Nat -> Nat | 0 => h | 1 => r0 | _ => db
                exact pexpr_eq_of_norm e (2 * ((2 * pv 0 + pv 1) + pv 2)) ((((2 * pv 0 + pv 1) + pv 1) + 2 * pv 2) + 2 * pv 0) rfl
              rw [hEq, add_sub_cancel_p]
            rw [hs1, hs2]
            let e : Nat -> Nat | 0 => h | 1 => b0 + r0 | _ => db
            exact pexpr_le_of_norm e (2 * pv 0 * (pv 1 + 2 * pv 2)) (2 * pv 0 * pv 1 + 4 * pv 0 * pv 2) rfl
    | false =>
        have hb0_le : b0 <= 2 * h := hle_of_ble_false hb1
        have hs0 : 2 * b0 - b0 = b0 := by rw [Nat.two_mul b0, add_sub_cancel_p]
        rw [hs0]
        cases hb2 : Nat.ble (2 * h) (b0 + db) with
        | true =>
            have h2 : 2 * h <= b0 + db := nat_le_of_ble_true hb2
            cases exists_add_of_le_p hb0_le with
            | intro q hq =>
                cases exists_add_of_le_p h2 with
                | intro d2 hd2 =>
                    have hdb : db = q + d2 := add_left_cancel_p (c := b0) (by rw [← Nat.add_assoc, hq, hd2])
                    have hs2 : 2 * (b0 + db) - 2 * h = (b0 + q) + 2 * d2 := by
                      have hEq : 2 * (b0 + db) = ((b0 + q) + 2 * d2) + 2 * h := by
                        rw [hdb, ← hq]; let e : Nat -> Nat | 0 => b0 | 1 => q | _ => d2
                        exact pexpr_eq_of_norm e (2 * (pv 0 + (pv 1 + pv 2))) (((pv 0 + pv 1) + 2 * pv 2) + (pv 0 + pv 1)) rfl
                      rw [hEq, add_sub_cancel_p]
                    have h4h : 4 * h = 2 * (b0 + q) := by
                      rw [hq]; let e : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e (4 * pv 0) (2 * (2 * pv 0)) rfl
                    rw [hs2, hdb, h4h, ← hq]
                    let e : Nat -> Nat | 0 => b0 | 1 => q | _ => d2
                    exact pexpr_le_of_norm e q2_mid_pair.1 q2_mid_pair.2 q2_mid_ok
        | false =>
            have hle2 : b0 + db <= 2 * h := hle_of_ble_false hb2
            have hs2 : 2 * (b0 + db) - (b0 + db) = b0 + db := by rw [Nat.two_mul (b0 + db), add_sub_cancel_p]
            rw [hs2]
            cases exists_add_of_le_p hle2 with
            | intro g hg =>
                have h4h : 4 * h = 2 * (b0 + db + g) := by
                  rw [hg]; let e : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e (4 * pv 0) (2 * (2 * pv 0)) rfl
                rw [h4h]
                let e : Nat -> Nat | 0 => b0 | 1 => db | _ => g
                exact pexpr_le_of_norm e q2_lo_pair.1 q2_lo_pair.2 q2_lo_ok
  have hagh : ag + h <= rU := by rw [hrU, Nat.add_comm s1 ag]; exact add_le_add_left_p ag hh_s1
  have h1 : (ag + h) * du <= rU * du := mul_le_mul_right_p hagh du
  have h2 : 4 * h <= s1 -> (ag + 2 * h) * du <= rU * du := fun h4 =>
    mul_le_mul_right_p (by
      rw [hrU, Nat.add_comm s1 ag]
      exact add_le_add_left_p ag (Nat.le_trans (le_add_right_p (2 * h) (2 * h)) (by
        have hEq : 2 * h + 2 * h = 4 * h := by let e : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e (2 * pv 0 + 2 * pv 0) (4 * pv 0) rfl
        rw [hEq]; exact h4))) du
  have h3 : s1 <= 4 * h -> rU * ((ag + 2 * h) * du) <= (rU + (4 * h - s1)) * (rU * du) := by
    intro h4
    cases exists_add_of_le_p h4 with
    | intro d hd =>
        have hsub : 4 * h - s1 = d := by rw [← hd, Nat.add_comm s1 d, add_sub_cancel_p]
        rw [hsub]
        have hle : ag + 2 * h <= rU + d := by
          rw [hrU, Nat.add_comm s1 ag, Nat.add_assoc, hd]
          exact add_le_add_left_p ag (Nat.le_trans (le_add_right_p (2 * h) (2 * h)) (by
            have hEq : 2 * h + 2 * h = 4 * h := by let e : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e (2 * pv 0 + 2 * pv 0) (4 * pv 0) rfl
            rw [hEq]; exact Nat.le.refl))
        have hm := mul_le_mul_right_p (mul_le_mul_left_p rU hle) du
        let e : Nat -> Nat | 0 => rU | 1 => ag + 2 * h | 2 => rU + d | _ => du
        have hL : rU * (ag + 2 * h) * du = rU * ((ag + 2 * h) * du) := mul_assoc_p _ _ _
        have hR : rU * (rU + d) * du = (rU + d) * (rU * du) :=
          pexpr_eq_of_norm e (pv 0 * pv 2 * pv 3) (pv 2 * (pv 0 * pv 3)) rfl
        rw [hL, hR] at hm; exact hm
  have hta : t + ag <= rU := by rw [hrU]; exact add_le_add_right_p ht_s1 ag
  have h4 : 2 * (t + ag) * du <= 2 * rU * du := mul_le_mul_right_p (mul_le_mul_left_p 2 hta) du
  have h5 : rU * (2 * (t + ag) * du) <= (2 * rU + (3 * t + h - 2 * s1)) * (rU * du) := by
    have hm := mul_le_mul_left_p rU (Nat.le_trans h4 (mul_le_mul_right_p (le_add_right_p (2 * rU) (3 * t + h - 2 * s1)) du))
    let e : Nat -> Nat | 0 => rU | 1 => 2 * rU + (3 * t + h - 2 * s1) | _ => du
    have hR : rU * ((2 * rU + (3 * t + h - 2 * s1)) * du) = (2 * rU + (3 * t + h - 2 * s1)) * (rU * du) :=
      pexpr_eq_of_norm e (pv 0 * (pv 1 * pv 2)) (pv 1 * (pv 0 * pv 2)) rfl
    rw [hR] at hm; exact hm
  exact ⟨hq2, h1, h2, h3, h4, h5⟩

end OffDiagonalMatroidFiltration
