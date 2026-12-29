-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar I.2 (Theorem 4):
-- Super-Diagonal dU-Lift Law at (u0, m) = (2*rU + 2*dU, 3*rU + 4*dU) Across All 5 Diagonal Pieces
-- (Exact K_ac Invariance and Zero-dU^2 Lift +dU*ag for Branch A, B_nom, B_ac, B_clo, B_ed).
import OffDiagonalMatroidFiltration.GnzQ2AndU0Slope

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def lift_bed_hi_pair : PExpr × PExpr :=
  let ph := pv 0; let pda := pv 1; let pds := pv 2; let pt := pv 3
  let pag := ph + pda; let ps1 := 2 * pag + pds; let prU := ps1 + pag
  ((2 * pag + 3 * pt + ph) * pag + prU * (2 * ph), prU * (4 * pag + 2 * pt))

private theorem lift_bed_hi_ok : polyLe (normExpr lift_bed_hi_pair.1) (normExpr lift_bed_hi_pair.2) = true := rfl

/-- Theorem 4 (Super-Diagonal dU-Lift Law Across All Five Pieces Without Using +dU^2):
    At u0 = 2*r = 2*rU + 2*dU and m = 4*r - rU = 3*rU + 4*dU (r = rU + dU, rU = s1 + ag):
    (a) Exact K_ac invariance: 4*u0 = 2*m + s1 + rU + ag (8*dU - 8*dU = 0) and 3*u0 = m + 2*s1 + (rU + 2*ag + 2*dU).
    (b) Branch A & B_nom lift: dU * ag <= 2 * dU * (ag + h).
    (c) B_ac lift: dU * ag <= 2 * dU * ag (when 4*h <= s1) and
        (rU + (4*h - s1)) * (dU * ag) <= rU * (2 * dU * ag) (when 2*h <= s1 <= 4*h).
    (d) B_clo lift: 2 * (dU * ag) <= (4 * ag + 2 * h) * dU.
    (e) B_ed lift: 2 * (dU * ag) + 2 * h * dU <= (4 * ag + 2 * t) * dU (when h <= ag), and
        (2 * ag + 3 * t + h) * (dU * ag) + rU * (2 * h * dU) <= rU * ((4 * ag + 2 * t) * dU) (when 2*ag <= s1). -/
theorem gnz_superdiagonal_deltaU_lift_all_five_pieces
    (s1 ag h da t dU : Nat)
    (hag : ag = h + da) :
    let rU := s1 + ag
    let r := rU + dU
    let u0 := 2 * r
    let m := 3 * rU + 4 * dU
    (4 * u0 = 2 * m + s1 + rU + ag) ∧
    (3 * u0 = m + 2 * s1 + (rU + 2 * ag + 2 * dU)) ∧
    (dU * ag <= 2 * dU * (ag + h)) ∧
    (2 * h <= s1 -> s1 <= 4 * h -> (rU + (4 * h - s1)) * (dU * ag) <= rU * (2 * dU * ag)) ∧
    (2 * (dU * ag) <= (4 * ag + 2 * h) * dU) ∧
    (2 * (dU * ag) + 2 * h * dU <= (4 * ag + 2 * t) * dU) ∧
    (2 * ag <= s1 -> (2 * ag + 3 * t + h) * (dU * ag) + rU * (2 * h * dU) <= rU * ((4 * ag + 2 * t) * dU)) := by
  intro rU r u0 m
  have hKac : 4 * u0 = 2 * m + s1 + rU + ag := by
    let e : Nat -> Nat | 0 => s1 | 1 => ag | _ => dU
    exact pexpr_eq_of_norm e (4 * (2 * ((pv 0 + pv 1) + pv 2)))
      (2 * (3 * (pv 0 + pv 1) + 4 * pv 2) + pv 0 + (pv 0 + pv 1) + pv 1) rfl
  have hKed : 3 * u0 = m + 2 * s1 + (rU + 2 * ag + 2 * dU) := by
    let e : Nat -> Nat | 0 => s1 | 1 => ag | _ => dU
    exact pexpr_eq_of_norm e (3 * (2 * ((pv 0 + pv 1) + pv 2)))
      ((3 * (pv 0 + pv 1) + 4 * pv 2) + 2 * pv 0 + ((pv 0 + pv 1) + 2 * pv 1 + 2 * pv 2)) rfl
  have hAB : dU * ag <= 2 * dU * (ag + h) := by
    let e : Nat -> Nat | 0 => dU | 1 => ag | _ => h
    exact pexpr_le_of_norm e (pv 0 * pv 1) (2 * pv 0 * (pv 1 + pv 2)) rfl
  have hBac : 2 * h <= s1 -> s1 <= 4 * h -> (rU + (4 * h - s1)) * (dU * ag) <= rU * (2 * dU * ag) := by
    intro h2h hs4h
    have h4h_2s : 4 * h <= 2 * s1 := by
      have hm := mul_le_mul_left_p 2 h2h; rw [← mul_assoc_p 2 2 h] at hm; exact hm
    cases exists_add_of_le_p hs4h with
    | intro d hd =>
        have hsub : 4 * h - s1 = d := by rw [← hd, Nat.add_comm s1 d, add_sub_cancel_p]
        have hd_s1 : d <= s1 := le_of_add_le_add_left_p (c := s1) (by
          rw [hd]; have h2s : s1 + s1 = 2 * s1 := (Nat.two_mul s1).symm; rw [h2s]; exact h4h_2s)
        have hden : rU + d <= 2 * rU := by
          have hle := add_le_add_left_p rU (Nat.le_trans hd_s1 (le_add_right_p s1 ag))
          rw [← Nat.two_mul] at hle; exact hle
        rw [hsub]
        have hm := mul_le_mul_right_p hden (dU * ag)
        let e : Nat -> Nat | 0 => rU | 1 => dU | _ => ag
        have hR : 2 * rU * (dU * ag) = rU * (2 * dU * ag) :=
          pexpr_eq_of_norm e (2 * pv 0 * (pv 1 * pv 2)) (pv 0 * (2 * pv 1 * pv 2)) rfl
        rw [hR] at hm; exact hm
  have hBclo : 2 * (dU * ag) <= (4 * ag + 2 * h) * dU := by
    let e : Nat -> Nat | 0 => dU | 1 => ag | _ => h
    exact pexpr_le_of_norm e (2 * (pv 0 * pv 1)) ((4 * pv 1 + 2 * pv 2) * pv 0) rfl
  have hBed1 : 2 * (dU * ag) + 2 * h * dU <= (4 * ag + 2 * t) * dU := by
    rw [hag]
    let e : Nat -> Nat | 0 => h | 1 => da | 2 => t | _ => dU
    exact pexpr_le_of_norm e (2 * (pv 3 * (pv 0 + pv 1)) + 2 * pv 0 * pv 3)
      ((4 * (pv 0 + pv 1) + 2 * pv 2) * pv 3) rfl
  have hBed2 : 2 * ag <= s1 -> (2 * ag + 3 * t + h) * (dU * ag) + rU * (2 * h * dU) <= rU * ((4 * ag + 2 * t) * dU) := by
    intro h2a
    cases exists_add_of_le_p h2a with
    | intro ds hds =>
        have hcore : (2 * ag + 3 * t + h) * ag + rU * (2 * h) <= rU * (4 * ag + 2 * t) := by
          change (2 * ag + 3 * t + h) * ag + (s1 + ag) * (2 * h) <= (s1 + ag) * (4 * ag + 2 * t)
          rw [← hds, hag]
          let e : Nat -> Nat | 0 => h | 1 => da | 2 => ds | _ => t
          exact pexpr_le_of_norm e lift_bed_hi_pair.1 lift_bed_hi_pair.2 lift_bed_hi_ok
        have hm := mul_le_mul_right_p hcore dU
        let e : Nat -> Nat | 0 => 2 * ag + 3 * t + h | 1 => ag | 2 => rU | 3 => h | 4 => 4 * ag + 2 * t | _ => dU
        have hL : ((2 * ag + 3 * t + h) * ag + rU * (2 * h)) * dU = (2 * ag + 3 * t + h) * (dU * ag) + rU * (2 * h * dU) :=
          pexpr_eq_of_norm e ((pv 0 * pv 1 + pv 2 * (2 * pv 3)) * pv 5) (pv 0 * (pv 5 * pv 1) + pv 2 * (2 * pv 3 * pv 5)) rfl
        have hR : rU * (4 * ag + 2 * t) * dU = rU * ((4 * ag + 2 * t) * dU) :=
          pexpr_eq_of_norm e (pv 2 * pv 4 * pv 5) (pv 2 * (pv 4 * pv 5)) rfl
        rw [hL, hR] at hm; exact hm
  exact ⟨hKac, hKed, hAB, hBac, hBclo, hBed1, hBed2⟩

end OffDiagonalMatroidFiltration
