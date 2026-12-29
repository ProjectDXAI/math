-- Balanced-Slice Filtration Suite Section 2B (Theorem 8):
-- Diagonal Slice Branch B Subcase 2 (4*h >= s1) for ALL r >= 1, ALL t <= s1,
-- splitting at t_cut = r/8 and s1_cut = 5*r/7 (B_clo, B_ac, and 24-scaled concave-quadratic B_ed).
import OffDiagonalMatroidFiltration.DiagSub1Core

namespace OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def sub2_r8_pair : PExpr × PExpr :=
  let pd1 := pv 0; let pd2 := pv 1; let pd3 := pv 2
  let p2h := 2 * pd2 + pd1 + pd3; let p2ag := p2h + 2 * pd2; let p2s1 := 2 * p2ag + 2 * pd1; let p2r := p2s1 + p2ag
  (128 * p2r * p2ag, (p2r + 8 * p2h) * (7 * p2r + 16 * p2ag) + 128 * (2 * pd2) * (p2r + 2 * pd2))

private theorem sub2_r8_ok : polyLe (normExpr sub2_r8_pair.1) (normExpr sub2_r8_pair.2) = true := rfl

private def sub2_tk_pair : PExpr × PExpr :=
  let pd1 := pv 0; let pd2 := pv 1; let pd3 := pv 2
  let p2h := 2 * pd2 + pd1 + pd3; let p2ag := p2h + 2 * pd2; let p2s1 := 2 * p2ag + 2 * pd1; let p2r := p2s1 + p2ag
  (18 * p2r * p2ag, (2 * p2s1 + 2 * p2h) * (p2s1 + 9 * p2ag + p2h) + 18 * (2 * pd2) * (p2r + 2 * pd2))

private theorem sub2_tk_ok : polyLe (normExpr sub2_tk_pair.1) (normExpr sub2_tk_pair.2) = true := rfl

private def sub2_clo_pair : PExpr × PExpr :=
  let pag := pv 1 + pv 2; let pr := pv 0 + pag
  (16 * (2 * pr * pag) + 18 * pv 1 * pag + 9 * pv 1 * (5 * pag), 16 * (2 * pag * (pr + pag) + pv 1 * (2 * pag)))

private theorem sub2_clo_ok : polyLe (normExpr sub2_clo_pair.1) (normExpr sub2_clo_pair.2) = true := rfl

private def sub2_ac_pair : PExpr × PExpr :=
  let pag := pv 1 + pv 2; let pr := pv 0 + pag
  (16 * ((pr + 4 * pv 1) * pag) + 2 * pv 1 * pr, (16 * (pag * (pr + pag) + pv 1 * pag) + 2 * (pv 0 * pag)) + 7 * pag * (5 * pag))

private theorem sub2_ac_ok : polyLe (normExpr sub2_ac_pair.1) (normExpr sub2_ac_pair.2) = true := rfl

/-- Theorem 8 (Diagonal Slice Branch B Subcase 2 — 4*h >= s1 Closure for ALL r >= 1, ALL t <= s1):
    Splits at t_cut = r/8 and s1_cut = 5*r/7: uses B_clo (8*t <= r, 7*s1 <= 5*r),
    B_ac (8*t <= r, 5*r <= 7*s1), and concave-quadratic B_ed on [r/8, t_k] U [t_k, s1]. -/
theorem diag_branchB_sub2_base
    (s1 h da t : Nat)
    (hs4h : s1 <= 4 * h)
    (hs2a : 2 * (h + da) <= s1)
    (ht_s1 : t <= s1) :
    let ag := h + da; let r := s1 + ag
    (8 * t <= r -> 7 * s1 <= 5 * r -> 2 * r * ag + h * (r + t) <= 2 * ag * (r + ag) + h * (2 * ag)) ∧
    (8 * t <= r -> 5 * r <= 7 * s1 -> (r + (4 * h - s1)) * ag + h * t <= ag * (r + ag) + h * ag) ∧
    (r <= 8 * t -> 3 * t + h <= 2 * s1 ->
      2 * r * ag + (t + h) * t <= (t + h) * (r + 2 * ag) + 2 * da * (r + da)) ∧
    (r <= 8 * t -> 2 * s1 <= 3 * t + h ->
      (2 * ag + 3 * t + h) * ag + (t + h) * t <= (t + h) * (r + 2 * ag) + 2 * da * (r + da)) := by
  intro ag r
  have hsub2_params : ∃ d1 d3, s1 = 2 * ag + d1 ∧ 2 * h = 2 * da + d1 + d3 := by
    cases exists_add_of_le_p hs2a with
    | intro d1 hd1 =>
        cases exists_add_of_le_p hs4h with
        | intro d3 hd3 =>
            have h2h_eq : 2 * h = 2 * da + d1 + d3 := add_left_cancel_p (c := 2 * h) (by
              have h4 : 2 * h + 2 * h = 4 * h := by let e0 : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e0 (2 * pv 0 + 2 * pv 0) (4 * pv 0) rfl
              rw [h4, ← hd3, ← hd1]
              let e0 : Nat -> Nat | 0 => h | 1 => da | 2 => d1 | _ => d3
              exact pexpr_eq_of_norm e0 ((2 * (pv 0 + pv 1) + pv 2) + pv 3) (2 * pv 0 + (2 * pv 1 + pv 2 + pv 3)) rfl)
            exact ⟨d1, d3, hd1.symm, h2h_eq⟩
  have h_r8 : 128 * r * ag <= (r + 8 * h) * (7 * r + 16 * ag) + 128 * da * (r + da) := by
    rcases hsub2_params with ⟨d1, d3, hs1_eq, h2h_eq⟩
    have hm : 4 * (128 * r * ag) <= 4 * ((r + 8 * h) * (7 * r + 16 * ag) + 128 * da * (r + da)) := by
      let e : Nat -> Nat | 0 => d1 | 1 => da | _ => d3
      have hraw : 128 * ((2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + ((2 * da + d1 + d3) + 2 * da)) * ((2 * da + d1 + d3) + 2 * da) <=
                  (((2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + ((2 * da + d1 + d3) + 2 * da)) + 8 * (2 * da + d1 + d3)) *
                    (7 * ((2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + ((2 * da + d1 + d3) + 2 * da)) + 16 * ((2 * da + d1 + d3) + 2 * da)) +
                  128 * (2 * da) * (((2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + ((2 * da + d1 + d3) + 2 * da)) + 2 * da) :=
        pexpr_le_of_norm e sub2_r8_pair.1 sub2_r8_pair.2 sub2_r8_ok
      rw [← h2h_eq] at hraw
      have he1 : 2 * h + 2 * da = 2 * ag := by rw [← Nat.left_distrib]
      have he2 : 2 * (2 * ag) + 2 * d1 = 2 * s1 := by rw [hs1_eq]; exact (Nat.left_distrib 2 (2 * ag) d1).symm
      have he3 : 2 * s1 + 2 * ag = 2 * r := by rw [← Nat.left_distrib]
      rw [he1, he2, he3] at hraw
      let es : Nat -> Nat | 0 => r | 1 => ag | 2 => h | _ => da
      have hL : 128 * (2 * r) * (2 * ag) = 4 * (128 * r * ag) :=
        pexpr_eq_of_norm es (128 * (2 * pv 0) * (2 * pv 1)) (4 * (128 * pv 0 * pv 1)) rfl
      have hR : (2 * r + 8 * (2 * h)) * (7 * (2 * r) + 16 * (2 * ag)) + 128 * (2 * da) * (2 * r + 2 * da) =
                4 * ((r + 8 * h) * (7 * r + 16 * ag) + 128 * da * (r + da)) :=
        pexpr_eq_of_norm es ((2 * pv 0 + 8 * (2 * pv 2)) * (7 * (2 * pv 0) + 16 * (2 * pv 1)) + 128 * (2 * pv 3) * (2 * pv 0 + 2 * pv 3))
          (4 * ((pv 0 + 8 * pv 2) * (7 * pv 0 + 16 * pv 1) + 128 * pv 3 * (pv 0 + pv 3))) rfl
      rw [hL, hR] at hraw; exact hraw
    exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 3)) hm
  have h_tk : 18 * r * ag <= (2 * s1 + 2 * h) * (s1 + 9 * ag + h) + 18 * da * (r + da) := by
    rcases hsub2_params with ⟨d1, d3, hs1_eq, h2h_eq⟩
    have hm : 4 * (18 * r * ag) <= 4 * ((2 * s1 + 2 * h) * (s1 + 9 * ag + h) + 18 * da * (r + da)) := by
      let e : Nat -> Nat | 0 => d1 | 1 => da | _ => d3
      have hraw : 18 * ((2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + ((2 * da + d1 + d3) + 2 * da)) * ((2 * da + d1 + d3) + 2 * da) <=
                  (2 * (2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + 2 * (2 * da + d1 + d3)) *
                    ((2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + 9 * ((2 * da + d1 + d3) + 2 * da) + (2 * da + d1 + d3)) +
                  18 * (2 * da) * (((2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + ((2 * da + d1 + d3) + 2 * da)) + 2 * da) :=
        pexpr_le_of_norm e sub2_tk_pair.1 sub2_tk_pair.2 sub2_tk_ok
      rw [← h2h_eq] at hraw
      have he1 : 2 * h + 2 * da = 2 * ag := by rw [← Nat.left_distrib]
      have he2 : 2 * (2 * ag) + 2 * d1 = 2 * s1 := by rw [hs1_eq]; exact (Nat.left_distrib 2 (2 * ag) d1).symm
      have he3 : 2 * s1 + 2 * ag = 2 * r := by rw [← Nat.left_distrib]
      rw [he1, he2, he3] at hraw
      let es : Nat -> Nat | 0 => r | 1 => ag | 2 => s1 | 3 => h | _ => da
      have hL : 18 * (2 * r) * (2 * ag) = 4 * (18 * r * ag) :=
        pexpr_eq_of_norm es (18 * (2 * pv 0) * (2 * pv 1)) (4 * (18 * pv 0 * pv 1)) rfl
      have hR : (2 * (2 * s1) + 2 * (2 * h)) * (2 * s1 + 9 * (2 * ag) + 2 * h) + 18 * (2 * da) * (2 * r + 2 * da) =
                4 * ((2 * s1 + 2 * h) * (s1 + 9 * ag + h) + 18 * da * (r + da)) :=
        pexpr_eq_of_norm es ((2 * (2 * pv 2) + 2 * (2 * pv 3)) * (2 * pv 2 + 9 * (2 * pv 1) + 2 * pv 3) + 18 * (2 * pv 4) * (2 * pv 0 + 2 * pv 4))
          (4 * ((2 * pv 2 + 2 * pv 3) * (pv 2 + 9 * pv 1 + pv 3) + 18 * pv 4 * (pv 0 + pv 4))) rfl
      rw [hL, hR] at hraw; exact hraw
    exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 3)) hm
  have hh_s1 : h <= s1 := Nat.le_trans (le_add_right_p h da)
    (Nat.le_trans (Nat.le_trans (le_add_right_p ag ag) (by rw [← Nat.two_mul]; exact Nat.le.refl)) hs2a)
  have htk_le : 2 * s1 - h + h = 2 * s1 := by
    have hh2s : h <= 2 * s1 := Nat.le_trans hh_s1 (Nat.le_trans (le_add_left_p s1 s1) (by rw [← Nat.two_mul]; exact Nat.le.refl))
    cases exists_add_of_le_p hh2s with | intro d hd => rw [← hd, Nat.add_comm h d, add_sub_cancel_p, Nat.add_comm]
  refine ⟨?_, ?_, ?_, fun _ h3t => diag_Bed_upper_segment_base s1 h da t hh_s1 ht_s1 h3t h_tk⟩
  · intro h8t h7s
    have h2s5a : 2 * s1 <= 5 * ag := by
      have h1 : 5 * s1 + 2 * s1 <= 5 * s1 + 5 * ag := by
        let e0 : Nat -> Nat | 0 => s1 | _ => ag
        have ha : 5 * s1 + 2 * s1 = 7 * s1 := pexpr_eq_of_norm e0 (5 * pv 0 + 2 * pv 0) (7 * pv 0) rfl
        have hb : 5 * s1 + 5 * ag = 5 * (s1 + ag) := pexpr_eq_of_norm e0 (5 * pv 0 + 5 * pv 1) (5 * (pv 0 + pv 1)) rfl
        rw [ha, hb]; exact h7s
      exact le_of_add_le_add_left_p h1
    have h16 : 16 * (2 * r * ag + h * (r + t)) <= 16 * (2 * ag * (r + ag) + h * (2 * ag)) := by
      have ht_step := add_le_add_left_p (16 * (2 * r * ag) + 16 * h * r) (mul_le_mul_left_p (2 * h) h8t)
      have hs_step := mul_le_mul_left_p (9 * h) h2s5a
      let eL : Nat -> Nat | 0 => r | 1 => ag | 2 => h | _ => t
      have hL : 16 * (2 * r * ag + h * (r + t)) = 16 * (2 * r * ag) + 16 * h * r + 2 * h * (8 * t) :=
        pexpr_eq_of_norm eL (16 * (2 * pv 0 * pv 1 + pv 2 * (pv 0 + pv 3))) (16 * (2 * pv 0 * pv 1) + 16 * pv 2 * pv 0 + 2 * pv 2 * (8 * pv 3)) rfl
      let eM : Nat -> Nat | 0 => s1 | 1 => ag | _ => h
      have hM : 16 * (2 * r * ag) + 16 * h * r + 2 * h * r = 16 * (2 * r * ag) + 18 * h * ag + 9 * h * (2 * s1) :=
        pexpr_eq_of_norm eM (16 * (2 * (pv 0 + pv 1) * pv 1) + 16 * pv 2 * (pv 0 + pv 1) + 2 * pv 2 * (pv 0 + pv 1))
          (16 * (2 * (pv 0 + pv 1) * pv 1) + 18 * pv 2 * pv 1 + 9 * pv 2 * (2 * pv 0)) rfl
      let e : Nat -> Nat | 0 => s1 | 1 => h | _ => da
      have hR : 16 * (2 * r * ag) + 18 * h * ag + 9 * h * (5 * ag) <= 16 * (2 * ag * (r + ag) + h * (2 * ag)) :=
        pexpr_le_of_norm e sub2_clo_pair.1 sub2_clo_pair.2 sub2_clo_ok
      rw [hL]; exact Nat.le_trans ht_step (by rw [hM]; exact Nat.le_trans (add_le_add_left_p _ hs_step) hR)
    exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 15)) h16
  · intro h8t h5r
    have h5a2s : 5 * ag <= 2 * s1 := by
      have h1 : 5 * s1 + 5 * ag <= 5 * s1 + 2 * s1 := by
        let e0 : Nat -> Nat | 0 => s1 | _ => ag
        have ha : 5 * s1 + 5 * ag = 5 * (s1 + ag) := pexpr_eq_of_norm e0 (5 * pv 0 + 5 * pv 1) (5 * (pv 0 + pv 1)) rfl
        have hb : 5 * s1 + 2 * s1 = 7 * s1 := pexpr_eq_of_norm e0 (5 * pv 0 + 2 * pv 0) (7 * pv 0) rfl
        rw [ha, hb]; exact h5r
      exact le_of_add_le_add_left_p h1
    have h4h_eq : (4 * h - s1) + s1 = 4 * h := by
      cases exists_add_of_le_p hs4h with | intro d hd => rw [← hd, Nat.add_comm s1 d, add_sub_cancel_p, Nat.add_comm]
    have h16 : 16 * ((r + (4 * h - s1)) * ag + h * t) + 16 * (s1 * ag) <= 16 * (ag * (r + ag) + h * ag) + 16 * (s1 * ag) := by
      have hL : 16 * ((r + (4 * h - s1)) * ag + h * t) + 16 * (s1 * ag) = 16 * ((r + 4 * h) * ag) + 2 * h * (8 * t) := by
        have hsub : (r + (4 * h - s1)) * ag + s1 * ag = (r + 4 * h) * ag := by rw [← right_distrib_p, Nat.add_assoc, h4h_eq]
        let e0 : Nat -> Nat | 0 => (r + (4 * h - s1)) * ag | 1 => h | 2 => t | _ => s1 * ag
        have h0' : 16 * ((r + (4 * h - s1)) * ag + h * t) + 16 * (s1 * ag) = 16 * ((r + (4 * h - s1)) * ag + s1 * ag) + 2 * h * (8 * t) :=
          pexpr_eq_of_norm e0 (16 * (pv 0 + pv 1 * pv 2) + 16 * pv 3) (16 * (pv 0 + pv 3) + 2 * pv 1 * (8 * pv 2)) rfl
        rw [h0', hsub]
      rw [hL]
      have ht_step := add_le_add_left_p (16 * ((r + 4 * h) * ag)) (mul_le_mul_left_p (2 * h) h8t)
      have hs_step := mul_le_mul_left_p (7 * ag) h5a2s
      let e : Nat -> Nat | 0 => s1 | 1 => h | _ => da
      have hcore : 16 * ((r + 4 * h) * ag) + 2 * h * r <= (16 * (ag * (r + ag) + h * ag) + 2 * (s1 * ag)) + 7 * ag * (5 * ag) :=
        pexpr_le_of_norm e sub2_ac_pair.1 sub2_ac_pair.2 sub2_ac_ok
      have hstep2 := Nat.le_trans hcore (add_le_add_left_p _ hs_step)
      let eR : Nat -> Nat | 0 => ag * (r + ag) + h * ag | 1 => s1 | _ => ag
      have hR : (16 * (ag * (r + ag) + h * ag) + 2 * (s1 * ag)) + 7 * ag * (2 * s1) = 16 * (ag * (r + ag) + h * ag) + 16 * (s1 * ag) :=
        pexpr_eq_of_norm eR ((16 * pv 0 + 2 * (pv 1 * pv 2)) + 7 * pv 2 * (2 * pv 1))
          (16 * pv 0 + 16 * (pv 1 * pv 2)) rfl
      rw [hR] at hstep2; exact Nat.le_trans ht_step hstep2
    exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 15)) (le_of_add_le_add_right_p h16)
  · intro hr8t h3t
    have hsubC : (24 * r + 48 * ag - 24 * h) + 24 * h = 24 * r + 48 * ag := by
      have hle : 24 * h <= 24 * r + 48 * ag := Nat.le_trans (mul_le_mul_left_p 24 (Nat.le_trans (le_add_right_p h da) (le_add_left_p s1 ag))) (le_add_right_p _ _)
      cases exists_add_of_le_p hle with | intro d hd => rw [← hd, Nat.add_comm (24 * h) d, add_sub_cancel_p, Nat.add_comm]
    have hlo : 1152 * r * ag + (3 * r) * (3 * r) <=
               (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)) + (24 * r + 48 * ag - 24 * h) * (3 * r) := by
      have hadd : (1152 * r * ag + (3 * r) * (3 * r)) + 24 * h * (3 * r) <=
                  ((24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)) + (24 * r + 48 * ag - 24 * h) * (3 * r)) + 24 * h * (3 * r) := by
        rw [Nat.add_assoc (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)), ← right_distrib_p (24 * r + 48 * ag - 24 * h) (24 * h) (3 * r), hsubC]
        let e : Nat -> Nat | 0 => r | 1 => ag | 2 => h | _ => da
        have hL : (1152 * r * ag + (3 * r) * (3 * r)) + 24 * h * (3 * r) = 9 * (128 * r * ag) + 9 * (r * (r + 8 * h)) :=
          pexpr_eq_of_norm e ((1152 * pv 0 * pv 1 + (3 * pv 0) * (3 * pv 0)) + 24 * pv 2 * (3 * pv 0))
            (9 * (128 * pv 0 * pv 1) + 9 * (pv 0 * (pv 0 + 8 * pv 2))) rfl
        have hR : (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)) + (24 * r + 48 * ag) * (3 * r) =
                  9 * ((r + 8 * h) * (7 * r + 16 * ag) + 128 * da * (r + da)) + 9 * (r * (r + 8 * h)) :=
          pexpr_eq_of_norm e ((24 * pv 2 * (24 * pv 0 + 48 * pv 1) + 1152 * pv 3 * (pv 0 + pv 3)) + (24 * pv 0 + 48 * pv 1) * (3 * pv 0))
            (9 * ((pv 0 + 8 * pv 2) * (7 * pv 0 + 16 * pv 1) + 128 * pv 3 * (pv 0 + pv 3)) + 9 * (pv 0 * (pv 0 + 8 * pv 2))) rfl
        rw [hL, hR]; exact add_le_add_right_p (mul_le_mul_left_p 9 h_r8) _
      exact le_of_add_le_add_right_p hadd
    have hhi : 1152 * r * ag + (8 * (2 * s1 - h)) * (8 * (2 * s1 - h)) <=
               (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)) + (24 * r + 48 * ag - 24 * h) * (8 * (2 * s1 - h)) := by
      have hadd : (1152 * r * ag + (8 * (2 * s1 - h)) * (8 * (2 * s1 - h))) + 24 * h * (8 * (2 * s1 - h)) <=
                  ((24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)) + (24 * r + 48 * ag - 24 * h) * (8 * (2 * s1 - h))) + 24 * h * (8 * (2 * s1 - h)) := by
        rw [Nat.add_assoc (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)), ← right_distrib_p (24 * r + 48 * ag - 24 * h) (24 * h) (8 * (2 * s1 - h)), hsubC]
        let tk := 2 * s1 - h; have h2s : 2 * s1 = tk + h := by rw [← htk_le]
        have hre : 64 * ((2 * s1 + 2 * h) * (s1 + 9 * ag + h) + 18 * da * (r + da)) + (8 * tk) * (8 * tk) + 24 * h * (8 * tk) =
                   (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)) + (24 * r + 48 * ag) * (8 * tk) := by
          have h3r : 3 * r + 6 * ag = (s1 + 9 * ag + h) + tk := by
            have h3s : 3 * s1 = s1 + (tk + h) := by rw [← h2s]; let e0 : Nat -> Nat | _ => s1; exact pexpr_eq_of_norm e0 (3 * pv 0) (pv 0 + 2 * pv 0) rfl
            have h1 : 3 * r + 6 * ag = 3 * s1 + 9 * ag := by let e0 : Nat -> Nat | 0 => s1 | _ => ag; exact pexpr_eq_of_norm e0 (3 * (pv 0 + pv 1) + 6 * pv 1) (3 * pv 0 + 9 * pv 1) rfl
            rw [h1, h3s]; let e0 : Nat -> Nat | 0 => s1 | 1 => ag | 2 => h | _ => tk
            exact pexpr_eq_of_norm e0 ((pv 0 + (pv 3 + pv 2)) + 9 * pv 1) ((pv 0 + 9 * pv 1 + pv 2) + pv 3) rfl
          have h24r : 24 * r + 48 * ag = 8 * ((s1 + 9 * ag + h) + tk) := by
            rw [← h3r]; let e0 : Nat -> Nat | 0 => r | _ => ag; exact pexpr_eq_of_norm e0 (24 * pv 0 + 48 * pv 1) (8 * (3 * pv 0 + 6 * pv 1)) rfl
          have h2sh : 2 * s1 + 2 * h = tk + 3 * h := by rw [h2s]; let e0 : Nat -> Nat | 0 => tk | _ => h; exact pexpr_eq_of_norm e0 ((pv 0 + pv 1) + 2 * pv 1) (pv 0 + 3 * pv 1) rfl
          rw [h24r, h2sh]
          let e0 : Nat -> Nat | 0 => tk | 1 => h | 2 => s1 + 9 * ag + h | 3 => da | _ => r + da
          exact pexpr_eq_of_norm e0 (64 * ((pv 0 + 3 * pv 1) * pv 2 + 18 * pv 3 * pv 4) + (8 * pv 0) * (8 * pv 0) + 24 * pv 1 * (8 * pv 0))
            ((24 * pv 1 * (8 * (pv 2 + pv 0)) + 1152 * pv 3 * pv 4) + (8 * (pv 2 + pv 0)) * (8 * pv 0)) rfl
        rw [← hre]
        let e1 : Nat -> Nat | 0 => r | 1 => ag | 2 => (8 * tk) * (8 * tk) | _ => 24 * h * (8 * tk)
        have hL : (1152 * r * ag + (8 * tk) * (8 * tk)) + 24 * h * (8 * tk) = 64 * (18 * r * ag) + (8 * tk) * (8 * tk) + 24 * h * (8 * tk) :=
          pexpr_eq_of_norm e1 ((1152 * pv 0 * pv 1 + pv 2) + pv 3) (64 * (18 * pv 0 * pv 1) + pv 2 + pv 3) rfl
        rw [hL]; exact add_le_add_right_p (add_le_add_right_p (mul_le_mul_left_p 64 h_tk) _) _
      exact le_of_add_le_add_right_p hadd
    have hT_lo : 3 * r <= 24 * t := by have hm := mul_le_mul_left_p 3 hr8t; rw [← mul_assoc_p 3 8 t] at hm; exact hm
    have hT_hi : 24 * t <= 8 * (2 * s1 - h) := by
      have h3t_tk : 3 * t <= 2 * s1 - h := le_of_add_le_add_right_p (c := h) (by rw [htk_le]; exact h3t)
      have hm := mul_le_mul_left_p 8 h3t_tk
      rw [← mul_assoc_p 8 3 t] at hm; exact hm
    have hmid := concave_quad_le_of_endpoints_p hT_lo hT_hi hlo hhi
    have h576 : 576 * (2 * r * ag + (t + h) * t) <= 576 * ((t + h) * (r + 2 * ag) + 2 * da * (r + da)) := by
      have hadd := add_le_add_right_p hmid (24 * h * (24 * t))
      rw [Nat.add_assoc (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)), ← right_distrib_p (24 * r + 48 * ag - 24 * h) (24 * h) (24 * t), hsubC] at hadd
      let e : Nat -> Nat | 0 => r | 1 => ag | 2 => t | 3 => h | _ => da
      have hL : 576 * (2 * r * ag + (t + h) * t) = (1152 * r * ag + (24 * t) * (24 * t)) + 24 * h * (24 * t) :=
        pexpr_eq_of_norm e (576 * (2 * pv 0 * pv 1 + (pv 2 + pv 3) * pv 2))
          ((1152 * pv 0 * pv 1 + (24 * pv 2) * (24 * pv 2)) + 24 * pv 3 * (24 * pv 2)) rfl
      have hR : (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)) + (24 * r + 48 * ag) * (24 * t) =
                576 * ((t + h) * (r + 2 * ag) + 2 * da * (r + da)) :=
        pexpr_eq_of_norm e ((24 * pv 3 * (24 * pv 0 + 48 * pv 1) + 1152 * pv 4 * (pv 0 + pv 4)) + (24 * pv 0 + 48 * pv 1) * (24 * pv 2))
          (576 * ((pv 2 + pv 3) * (pv 0 + 2 * pv 1) + 2 * pv 4 * (pv 0 + pv 4))) rfl
      rw [hL, ← hR]; exact hadd
    exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 575)) h576

end OffDiagonalMatroidFiltration.Internal
