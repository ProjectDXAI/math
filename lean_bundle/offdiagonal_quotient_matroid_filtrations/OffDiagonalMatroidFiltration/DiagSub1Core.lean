-- Balanced-Slice Filtration Suite Section 2A2 (Theorem 7):
-- Diagonal Slice Branch B Subcase 1 (4*h <= s1) Closure for ALL r >= 1, ALL t <= s1.
import OffDiagonalMatroidFiltration.DiagBaseHelpers

namespace OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def sub1a_tk_pair : PExpr × PExpr :=
  let ph := pv 0; let pd1 := pv 1; let pd2 := pv 2
  let pag := 4 * ph + pd1; let ps1 := pag + pd2; let pr := ps1 + pag; let pda := 3 * ph + pd1
  (18 * pr * pag, (2 * ps1 + 2 * ph) * (ps1 + 9 * pag + ph) + 18 * pda * (pr + pda))

private theorem sub1a_tk_ok : polyLe (normExpr sub1a_tk_pair.1) (normExpr sub1a_tk_pair.2) = true := rfl

private def sub1b_tk_pair : PExpr × PExpr :=
  let pd1 := pv 0; let pd2 := pv 1; let pd3 := pv 2
  let p3h := pd1 + pd2; let p3ag := p3h + 3 * pd1; let p3s1 := 4 * p3h + 3 * pd3; let p3r := p3s1 + p3ag
  (18 * p3r * p3ag, (2 * p3s1 + 2 * p3h) * (p3s1 + 9 * p3ag + p3h) + 18 * (3 * pd1) * (p3r + 3 * pd1))

private theorem sub1b_tk_ok : polyLe (normExpr sub1b_tk_pair.1) (normExpr sub1b_tk_pair.2) = true := rfl

private def sub1_ac_pair : PExpr × PExpr :=
  let pag := pv 1 + pv 2; let pr := pv 0 + pag
  (pr * pag + pv 1 * pag, pag * (pr + pag) + pv 1 * pag)

private theorem sub1_ac_ok : polyLe (normExpr sub1_ac_pair.1) (normExpr sub1_ac_pair.2) = true := rfl

private def sub1_lo_pair : PExpr × PExpr :=
  let pag := pv 1 + pv 2; let pr := pv 0 + pag
  ((18 * pr * pag + (3 * pag) * (3 * pag)) + 3 * pv 1 * (3 * pag),
   (3 * pv 1 * (3 * pr + 6 * pag) + 18 * pv 2 * (pr + pv 2)) + (3 * pr + 6 * pag) * (3 * pag))

private theorem sub1_lo_ok : polyLe (normExpr sub1_lo_pair.1) (normExpr sub1_lo_pair.2) = true := rfl

/-- Theorem 7 (Diagonal Slice Branch B Subcase 1 — 4*h <= s1 Closure for ALL r >= 1, ALL t <= s1):
    Uses B_ac for t <= ag and concave-quadratic interpolation of B_ed on [ag, t_k] U [t_k, s1]. -/
theorem diag_branchB_sub1_base
    (s1 h da t : Nat)
    (h4h : 4 * h <= s1)
    (hs2a : 2 * (h + da) <= s1)
    (ht_s1 : t <= s1) :
    let ag := h + da; let r := s1 + ag
    (t <= ag -> r * ag + h * t <= ag * (r + ag) + h * ag) ∧
    (ag <= t -> 3 * t + h <= 2 * s1 ->
      2 * r * ag + (t + h) * t <= (t + h) * (r + 2 * ag) + 2 * da * (r + da)) ∧
    (ag <= t -> 2 * s1 <= 3 * t + h ->
      (2 * ag + 3 * t + h) * ag + (t + h) * t <= (t + h) * (r + 2 * ag) + 2 * da * (r + da)) := by
  intro ag r
  have hh_s1 : h <= s1 := Nat.le_trans (le_add_right_p h (3 * h)) (by
    have : h + 3 * h = 4 * h := by let e0 : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e0 (pv 0 + 3 * pv 0) (4 * pv 0) rfl
    rw [this]; exact h4h)
  have htk_le : 2 * s1 - h + h = 2 * s1 := by
    have hh2s : h <= 2 * s1 := Nat.le_trans hh_s1 (Nat.le_trans (le_add_left_p s1 s1) (by rw [← Nat.two_mul]; exact Nat.le.refl))
    cases exists_add_of_le_p hh2s with | intro d hd => rw [← hd, Nat.add_comm h d, add_sub_cancel_p, Nat.add_comm]
  have h_at_tk : 18 * r * ag <= (2 * s1 + 2 * h) * (s1 + 9 * ag + h) + 18 * da * (r + da) := by
    cases Nat.le_total (4 * h) ag with
    | inl h4a =>
        cases exists_add_of_le_p h4a with
        | intro d1 hd1 =>
            have hda_eq : da = 3 * h + d1 := add_left_cancel_p (c := h) (by
              change ag = h + (3 * h + d1)
              rw [← hd1]; let e0 : Nat -> Nat | 0 => h | _ => d1
              exact pexpr_eq_of_norm e0 (4 * pv 0 + pv 1) (pv 0 + (3 * pv 0 + pv 1)) rfl)
            have ha_s : ag <= s1 := Nat.le_trans (Nat.le_trans (le_add_left_p ag ag) (by rw [← Nat.two_mul]; exact Nat.le.refl)) hs2a
            cases exists_add_of_le_p ha_s with
            | intro d2 hd2 =>
                change 18 * (s1 + ag) * ag <= (2 * s1 + 2 * h) * (s1 + 9 * ag + h) + 18 * da * ((s1 + ag) + da)
                rw [← hd2, ← hd1, hda_eq]; let e : Nat -> Nat | 0 => h | 1 => d1 | _ => d2
                exact pexpr_le_of_norm e sub1a_tk_pair.1 sub1a_tk_pair.2 sub1a_tk_ok
    | inr ha4 =>
        cases exists_add_of_le_p ha4 with
        | intro d2 hd2 =>
            cases exists_add_of_le_p h4h with
            | intro d3 hd3 =>
                have h3h : 3 * h = da + d2 := add_left_cancel_p (c := h) (by
                  rw [← Nat.add_assoc]; change h + 3 * h = ag + d2; rw [hd2]
                  let e0 : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e0 (pv 0 + 3 * pv 0) (4 * pv 0) rfl)
                have hm : 9 * (18 * r * ag) <= 9 * ((2 * s1 + 2 * h) * (s1 + 9 * ag + h) + 18 * da * (r + da)) := by
                  let e : Nat -> Nat | 0 => da | 1 => d2 | _ => d3
                  have hraw : 18 * ((4 * (da + d2) + 3 * d3) + ((da + d2) + 3 * da)) * ((da + d2) + 3 * da) <=
                              (2 * (4 * (da + d2) + 3 * d3) + 2 * (da + d2)) * ((4 * (da + d2) + 3 * d3) + 9 * ((da + d2) + 3 * da) + (da + d2)) +
                              18 * (3 * da) * (((4 * (da + d2) + 3 * d3) + ((da + d2) + 3 * da)) + 3 * da) :=
                    pexpr_le_of_norm e sub1b_tk_pair.1 sub1b_tk_pair.2 sub1b_tk_ok
                  rw [← h3h] at hraw
                  have he1 : 3 * h + 3 * da = 3 * ag := by rw [← Nat.left_distrib]
                  have he2 : 4 * (3 * h) + 3 * d3 = 3 * s1 := by
                    rw [← hd3]; let e0 : Nat -> Nat | 0 => h | _ => d3
                    exact pexpr_eq_of_norm e0 (4 * (3 * pv 0) + 3 * pv 1) (3 * (4 * pv 0 + pv 1)) rfl
                  have he3 : 3 * s1 + 3 * ag = 3 * r := by rw [← Nat.left_distrib]
                  rw [he1, he2, he3] at hraw
                  let es : Nat -> Nat | 0 => r | 1 => ag | 2 => s1 | 3 => h | _ => da
                  have hL : 18 * (3 * r) * (3 * ag) = 9 * (18 * r * ag) :=
                    pexpr_eq_of_norm es (18 * (3 * pv 0) * (3 * pv 1)) (9 * (18 * pv 0 * pv 1)) rfl
                  have hR : (2 * (3 * s1) + 2 * (3 * h)) * (3 * s1 + 9 * (3 * ag) + 3 * h) + 18 * (3 * da) * (3 * r + 3 * da) =
                            9 * ((2 * s1 + 2 * h) * (s1 + 9 * ag + h) + 18 * da * (r + da)) :=
                    pexpr_eq_of_norm es
                      ((2 * (3 * pv 2) + 2 * (3 * pv 3)) * (3 * pv 2 + 9 * (3 * pv 1) + 3 * pv 3) + 18 * (3 * pv 4) * (3 * pv 0 + 3 * pv 4))
                      (9 * ((2 * pv 2 + 2 * pv 3) * (pv 2 + 9 * pv 1 + pv 3) + 18 * pv 4 * (pv 0 + pv 4))) rfl
                  rw [hL, hR] at hraw; exact hraw
                exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 8)) hm
  refine ⟨?_, ?_, fun _ h3t => diag_Bed_upper_segment_base s1 h da t hh_s1 ht_s1 h3t h_at_tk⟩
  · intro hta
    let e : Nat -> Nat | 0 => s1 | 1 => h | _ => da
    exact Nat.le_trans (add_le_add_left_p (r * ag) (mul_le_mul_left_p h hta))
      (pexpr_le_of_norm e sub1_ac_pair.1 sub1_ac_pair.2 sub1_ac_ok)
  · intro hat h3t
    have hsub3h : (3 * r + 6 * ag - 3 * h) + 3 * h = 3 * r + 6 * ag := by
      have hle : 3 * h <= 3 * r + 6 * ag := Nat.le_trans (mul_le_mul_left_p 3 (Nat.le_trans (le_add_right_p h da) (le_add_left_p s1 ag))) (le_add_right_p _ _)
      cases exists_add_of_le_p hle with | intro d hd => rw [← hd, Nat.add_comm (3 * h) d, add_sub_cancel_p, Nat.add_comm]
    have hlo : 18 * r * ag + (3 * ag) * (3 * ag) <=
               (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * r + 6 * ag - 3 * h) * (3 * ag) := by
      have hadd : (18 * r * ag + (3 * ag) * (3 * ag)) + 3 * h * (3 * ag) <=
                  ((3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * r + 6 * ag - 3 * h) * (3 * ag)) + 3 * h * (3 * ag) := by
        rw [Nat.add_assoc (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)), ← right_distrib_p (3 * r + 6 * ag - 3 * h) (3 * h) (3 * ag), hsub3h]
        let e : Nat -> Nat | 0 => s1 | 1 => h | _ => da
        exact pexpr_le_of_norm e sub1_lo_pair.1 sub1_lo_pair.2 sub1_lo_ok
      exact le_of_add_le_add_right_p hadd
    have hhi : 18 * r * ag + (2 * s1 - h) * (2 * s1 - h) <=
               (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * r + 6 * ag - 3 * h) * (2 * s1 - h) := by
      let tk := 2 * s1 - h; have h2s : 2 * s1 = tk + h := by rw [← htk_le]
      have h3r : 3 * r + 6 * ag = (s1 + 9 * ag + h) + tk := by
        have h3s : 3 * s1 = s1 + (tk + h) := by rw [← h2s]; let e0 : Nat -> Nat | _ => s1; exact pexpr_eq_of_norm e0 (3 * pv 0) (pv 0 + 2 * pv 0) rfl
        have h1 : 3 * r + 6 * ag = 3 * s1 + 9 * ag := by let e0 : Nat -> Nat | 0 => s1 | _ => ag; exact pexpr_eq_of_norm e0 (3 * (pv 0 + pv 1) + 6 * pv 1) (3 * pv 0 + 9 * pv 1) rfl
        rw [h1, h3s]; let e0 : Nat -> Nat | 0 => s1 | 1 => ag | 2 => h | _ => tk
        exact pexpr_eq_of_norm e0 ((pv 0 + (pv 3 + pv 2)) + 9 * pv 1) ((pv 0 + 9 * pv 1 + pv 2) + pv 3) rfl
      have hadd := add_le_add_right_p h_at_tk (tk * tk + 3 * h * tk)
      have hR : ((2 * s1 + 2 * h) * (s1 + 9 * ag + h) + 18 * da * (r + da)) + (tk * tk + 3 * h * tk) =
                ((3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * r + 6 * ag - 3 * h) * tk) + 3 * h * tk := by
        rw [Nat.add_assoc (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)), ← right_distrib_p (3 * r + 6 * ag - 3 * h) (3 * h) tk, hsub3h, h3r]
        have h2sh : 2 * s1 + 2 * h = tk + 3 * h := by rw [h2s]; let e0 : Nat -> Nat | 0 => tk | _ => h; exact pexpr_eq_of_norm e0 ((pv 0 + pv 1) + 2 * pv 1) (pv 0 + 3 * pv 1) rfl
        rw [h2sh]; let e0 : Nat -> Nat | 0 => tk | 1 => h | 2 => s1 + 9 * ag + h | _ => 18 * da * (r + da)
        exact pexpr_eq_of_norm e0 (((pv 0 + 3 * pv 1) * pv 2 + pv 3) + (pv 0 * pv 0 + 3 * pv 1 * pv 0))
          ((3 * pv 1 * (pv 2 + pv 0) + pv 3) + (pv 2 + pv 0) * pv 0) rfl
      rw [hR, ← Nat.add_assoc] at hadd; exact le_of_add_le_add_right_p hadd
    have hT_hi : 3 * t <= 2 * s1 - h := le_of_add_le_add_right_p (c := h) (by rw [htk_le]; exact h3t)
    have hmid := concave_quad_le_of_endpoints_p (mul_le_mul_left_p 3 hat) hT_hi hlo hhi
    have h9 : 9 * (2 * r * ag + (t + h) * t) <= 9 * ((t + h) * (r + 2 * ag) + 2 * da * (r + da)) := by
      have hadd := add_le_add_right_p hmid (3 * h * (3 * t))
      rw [Nat.add_assoc (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)), ← right_distrib_p (3 * r + 6 * ag - 3 * h) (3 * h) (3 * t), hsub3h] at hadd
      let e : Nat -> Nat | 0 => r | 1 => ag | 2 => t | 3 => h | _ => da
      have hL : 9 * (2 * r * ag + (t + h) * t) = (18 * r * ag + (3 * t) * (3 * t)) + 3 * h * (3 * t) :=
        pexpr_eq_of_norm e (9 * (2 * pv 0 * pv 1 + (pv 2 + pv 3) * pv 2))
          ((18 * pv 0 * pv 1 + (3 * pv 2) * (3 * pv 2)) + 3 * pv 3 * (3 * pv 2)) rfl
      have hR : (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * r + 6 * ag) * (3 * t) =
                9 * ((t + h) * (r + 2 * ag) + 2 * da * (r + da)) :=
        pexpr_eq_of_norm e ((3 * pv 3 * (3 * pv 0 + 6 * pv 1) + 18 * pv 4 * (pv 0 + pv 4)) + (3 * pv 0 + 6 * pv 1) * (3 * pv 2))
          (9 * ((pv 2 + pv 3) * (pv 0 + 2 * pv 1) + 2 * pv 4 * (pv 0 + pv 4))) rfl
      rw [hL, ← hR]; exact hadd
    exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 8)) h9

end OffDiagonalMatroidFiltration.Internal
