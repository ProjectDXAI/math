-- Balanced-Slice Filtration Suite Section 2A1 (Shared Concave-Quadratic B_ed Upper-Segment Lemma & Theorem 6):
-- Diagonal Slice Branch A (R0 >= (s1 - 2*h)_+) for ALL r >= 1.
import OffDiagonalMatroidFiltration.BlockingCore

namespace OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i


private def diag_bed_s1_pair : PExpr × PExpr :=
  let pag := pv 1 + pv 2; let pr := pv 0 + pag
  ((2 * pag + 3 * pv 0 + pv 1) * pag + (pv 0 + pv 1) * pv 0,
   (pv 0 + pv 1) * (pr + 2 * pag) + 2 * pv 2 * (pr + pv 2))

private theorem diag_bed_s1_ok : polyLe (normExpr diag_bed_s1_pair.1) (normExpr diag_bed_s1_pair.2) = true := rfl

/-- Shared endpoint identity at t = s1 for B_ed on the diagonal slice. -/
theorem diag_Bed_at_s1_base (s1 h da : Nat) :
    let ag := h + da; let r := s1 + ag
    (2 * ag + 3 * s1 + h) * ag + (s1 + h) * s1 <= (s1 + h) * (r + 2 * ag) + 2 * da * (r + da) := by
  intro ag r; let e : Nat -> Nat | 0 => s1 | 1 => h | _ => da
  exact pexpr_le_of_norm e diag_bed_s1_pair.1 diag_bed_s1_pair.2 diag_bed_s1_ok

/-- Shared upper-segment concave-quadratic interpolation of B_ed on [2*s1 - h, 3*s1] (given endpoint at t_k). -/
theorem diag_Bed_upper_segment_base
    (s1 h da t : Nat)
    (hh_s1 : h <= s1) (ht_s1 : t <= s1)
    (h3t : 2 * s1 <= 3 * t + h)
    (h_tk : 18 * (s1 + (h + da)) * (h + da) <= (2 * s1 + 2 * h) * (s1 + 9 * (h + da) + h) + 18 * da * ((s1 + (h + da)) + da)) :
    let ag := h + da; let r := s1 + ag
    (2 * ag + 3 * t + h) * ag + (t + h) * t <= (t + h) * (r + 2 * ag) + 2 * da * (r + da) := by
  intro ag r
  have hh2s : h <= 2 * s1 := Nat.le_trans hh_s1 (Nat.le_trans (le_add_left_p s1 s1) (by rw [← Nat.two_mul]; exact Nat.le.refl))
  have htk_le : 2 * s1 - h + h = 2 * s1 := by
    cases exists_add_of_le_p hh2s with | intro d hd => rw [← hd, Nat.add_comm h d, add_sub_cancel_p, Nat.add_comm]
  have hsubC : (3 * s1 - 3 * h) + (3 * h + 9 * ag) = 3 * r + 6 * ag := by
    cases exists_add_of_le_p (mul_le_mul_left_p 3 hh_s1) with
    | intro d hd =>
        rw [← hd, Nat.add_comm (3 * h) d, add_sub_cancel_p]
        have h3s : 3 * r + 6 * ag = 3 * s1 + 9 * ag := by
          let e1 : Nat -> Nat | 0 => s1 | _ => ag; exact pexpr_eq_of_norm e1 (3 * (pv 0 + pv 1) + 6 * pv 1) (3 * pv 0 + 9 * pv 1) rfl
        rw [h3s, ← hd]; let e2 : Nat -> Nat | 0 => h | 1 => d | _ => ag
        exact pexpr_eq_of_norm e2 (pv 1 + (3 * pv 0 + 9 * pv 2)) ((3 * pv 0 + pv 1) + 9 * pv 2) rfl
  have hhi : 9 * (2 * (ag * ag) + h * ag) + (3 * s1) * (3 * s1) <=
             (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * s1 - 3 * h) * (3 * s1) := by
    have hs1_9 := mul_le_mul_left_p 9 (diag_Bed_at_s1_base s1 h da)
    have hadd : (9 * (2 * (ag * ag) + h * ag) + (3 * s1) * (3 * s1)) + (3 * h + 9 * ag) * (3 * s1) <=
                ((3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * s1 - 3 * h) * (3 * s1)) + (3 * h + 9 * ag) * (3 * s1) := by
      rw [Nat.add_assoc (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)), ← right_distrib_p (3 * s1 - 3 * h) (3 * h + 9 * ag) (3 * s1), hsubC]
      let e : Nat -> Nat | 0 => r | 1 => ag | 2 => s1 | 3 => h | _ => da
      have hL : (9 * (2 * (ag * ag) + h * ag) + (3 * s1) * (3 * s1)) + (3 * h + 9 * ag) * (3 * s1) =
                9 * ((2 * ag + 3 * s1 + h) * ag + (s1 + h) * s1) :=
        pexpr_eq_of_norm e ((9 * (2 * (pv 1 * pv 1) + pv 3 * pv 1) + (3 * pv 2) * (3 * pv 2)) + (3 * pv 3 + 9 * pv 1) * (3 * pv 2))
          (9 * ((2 * pv 1 + 3 * pv 2 + pv 3) * pv 1 + (pv 2 + pv 3) * pv 2)) rfl
      have hR : (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * r + 6 * ag) * (3 * s1) =
                9 * ((s1 + h) * (r + 2 * ag) + 2 * da * (r + da)) :=
        pexpr_eq_of_norm e ((3 * pv 3 * (3 * pv 0 + 6 * pv 1) + 18 * pv 4 * (pv 0 + pv 4)) + (3 * pv 0 + 6 * pv 1) * (3 * pv 2))
          (9 * ((pv 2 + pv 3) * (pv 0 + 2 * pv 1) + 2 * pv 4 * (pv 0 + pv 4))) rfl
      rw [hL, hR]; exact hs1_9
    exact le_of_add_le_add_right_p hadd
  have hlo : 9 * (2 * (ag * ag) + h * ag) + (2 * s1 - h) * (2 * s1 - h) <=
             (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * s1 - 3 * h) * (2 * s1 - h) := by
    have hadd : (9 * (2 * (ag * ag) + h * ag) + (2 * s1 - h) * (2 * s1 - h)) + (3 * h + 9 * ag) * (2 * s1 - h) <=
                ((3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * s1 - 3 * h) * (2 * s1 - h)) + (3 * h + 9 * ag) * (2 * s1 - h) := by
      rw [Nat.add_assoc (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)), ← right_distrib_p (3 * s1 - 3 * h) (3 * h + 9 * ag) (2 * s1 - h), hsubC]
      let tk := 2 * s1 - h
      have h2s : 2 * s1 = tk + h := by rw [← htk_le]
      have h3r : 3 * r + 6 * ag = (s1 + 9 * ag + h) + tk := by
        have h3s : 3 * s1 = s1 + (tk + h) := by rw [← h2s]; let e0 : Nat -> Nat | _ => s1; exact pexpr_eq_of_norm e0 (3 * pv 0) (pv 0 + 2 * pv 0) rfl
        have h1 : 3 * r + 6 * ag = 3 * s1 + 9 * ag := by let e0 : Nat -> Nat | 0 => s1 | _ => ag; exact pexpr_eq_of_norm e0 (3 * (pv 0 + pv 1) + 6 * pv 1) (3 * pv 0 + 9 * pv 1) rfl
        rw [h1, h3s]; let e0 : Nat -> Nat | 0 => s1 | 1 => ag | 2 => h | _ => tk
        exact pexpr_eq_of_norm e0 ((pv 0 + (pv 3 + pv 2)) + 9 * pv 1) ((pv 0 + 9 * pv 1 + pv 2) + pv 3) rfl
      have hL : (9 * (2 * (ag * ag) + h * ag) + tk * tk) + (3 * h + 9 * ag) * tk =
                18 * r * ag + (tk * tk + 3 * h * tk) := by
        have h18r : 18 * r * ag = 9 * (tk + h) * ag + 18 * (ag * ag) := by
          rw [← h2s]; let e0 : Nat -> Nat | 0 => s1 | _ => ag
          exact pexpr_eq_of_norm e0 (18 * (pv 0 + pv 1) * pv 1) (9 * (2 * pv 0) * pv 1 + 18 * (pv 1 * pv 1)) rfl
        rw [h18r]; let e0 : Nat -> Nat | 0 => tk | 1 => h | _ => ag
        exact pexpr_eq_of_norm e0 ((9 * (2 * (pv 2 * pv 2) + pv 1 * pv 2) + pv 0 * pv 0) + (3 * pv 1 + 9 * pv 2) * pv 0)
          ((9 * (pv 0 + pv 1) * pv 2 + 18 * (pv 2 * pv 2)) + (pv 0 * pv 0 + 3 * pv 1 * pv 0)) rfl
      have hR : (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * r + 6 * ag) * tk =
                ((2 * s1 + 2 * h) * (s1 + 9 * ag + h) + 18 * da * (r + da)) + (tk * tk + 3 * h * tk) := by
        have h2sh : 2 * s1 + 2 * h = tk + 3 * h := by rw [h2s]; let e0 : Nat -> Nat | 0 => tk | _ => h; exact pexpr_eq_of_norm e0 ((pv 0 + pv 1) + 2 * pv 1) (pv 0 + 3 * pv 1) rfl
        rw [h3r, h2sh]; let e0 : Nat -> Nat | 0 => tk | 1 => h | 2 => s1 + 9 * ag + h | _ => 18 * da * (r + da)
        exact pexpr_eq_of_norm e0 ((3 * pv 1 * (pv 2 + pv 0) + pv 3) + (pv 2 + pv 0) * pv 0)
          (((pv 0 + 3 * pv 1) * pv 2 + pv 3) + (pv 0 * pv 0 + 3 * pv 1 * pv 0)) rfl
      rw [hL, hR]; exact add_le_add_right_p h_tk _
    exact le_of_add_le_add_right_p hadd
  have hT_lo : 2 * s1 - h <= 3 * t := le_of_add_le_add_right_p (c := h) (by rw [htk_le]; exact h3t)
  have hmid := concave_quad_le_of_endpoints_p hT_lo (mul_le_mul_left_p 3 ht_s1) hlo hhi
  have h9 : 9 * ((2 * ag + 3 * t + h) * ag + (t + h) * t) <= 9 * ((t + h) * (r + 2 * ag) + 2 * da * (r + da)) := by
    have hadd := add_le_add_right_p hmid ((3 * h + 9 * ag) * (3 * t))
    rw [Nat.add_assoc (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)), ← right_distrib_p (3 * s1 - 3 * h) (3 * h + 9 * ag) (3 * t), hsubC] at hadd
    let e : Nat -> Nat | 0 => r | 1 => ag | 2 => t | 3 => h | _ => da
    have hL : 9 * ((2 * ag + 3 * t + h) * ag + (t + h) * t) =
              (9 * (2 * (ag * ag) + h * ag) + (3 * t) * (3 * t)) + (3 * h + 9 * ag) * (3 * t) :=
      pexpr_eq_of_norm e (9 * ((2 * pv 1 + 3 * pv 2 + pv 3) * pv 1 + (pv 2 + pv 3) * pv 2))
        ((9 * (2 * (pv 1 * pv 1) + pv 3 * pv 1) + (3 * pv 2) * (3 * pv 2)) + (3 * pv 3 + 9 * pv 1) * (3 * pv 2)) rfl
    have hR : (3 * h * (3 * r + 6 * ag) + 18 * da * (r + da)) + (3 * r + 6 * ag) * (3 * t) =
              9 * ((t + h) * (r + 2 * ag) + 2 * da * (r + da)) :=
      pexpr_eq_of_norm e ((3 * pv 3 * (3 * pv 0 + 6 * pv 1) + 18 * pv 4 * (pv 0 + pv 4)) + (3 * pv 0 + 6 * pv 1) * (3 * pv 2))
        (9 * ((pv 2 + pv 3) * (pv 0 + 2 * pv 1) + 2 * pv 4 * (pv 0 + pv 4))) rfl
    rw [hL, ← hR]; exact hadd
  exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 8)) h9


private def branchA_case1_pair : PExpr × PExpr :=
  let pag := pv 0 + pv 1; let ps1 := 2 * pv 0 + pv 2; let pr := ps1 + pag
  (pr * pag + 4 * (pv 0 * pv 0), pag * (pr + pag) + pv 0 * pr)

private theorem branchA_case1_ok : polyLe (normExpr branchA_case1_pair.1) (normExpr branchA_case1_pair.2) = true := rfl

private def branchA_case2_pair : PExpr × PExpr :=
  let pag := pv 1 + pv 2; let pr := pv 0 + pag
  (pr * pag + pv 1 * (2 * pv 1 + pv 0), (pag * (pr + pag) + pv 1 * pr) + pv 1 * pv 3)

private theorem branchA_case2_ok : polyLe (normExpr branchA_case2_pair.1) (normExpr branchA_case2_pair.2) = true := rfl

/-- Theorem 6 (Diagonal Slice Branch A — R0 >= (s1 - 2*h)_+ Closure for ALL r >= 1):
    Proves Phi_U >= r * ag for all h <= min(ag, s1) when R0 >= (s1 - 2*h)_+. -/
theorem diag_branchA_base
    (s1 ag h : Nat)
    (hha : h <= ag) (_hhs : h <= s1) :
    let r := s1 + ag
    (2 * h <= s1 -> r * ag + 4 * (h * h) <= ag * (r + ag) + h * r) ∧
    (s1 <= 2 * h -> r * ag + h * (2 * s1) <= ag * (r + ag) + h * r) := by
  intro r
  apply And.intro
  · intro h2h
    cases exists_add_of_le_p hha with
    | intro da hda =>
        cases exists_add_of_le_p h2h with
        | intro ds hds =>
            change (s1 + ag) * ag + 4 * (h * h) <= ag * ((s1 + ag) + ag) + h * (s1 + ag)
            rw [← hda, ← hds]; let e : Nat -> Nat | 0 => h | 1 => da | _ => ds
            exact pexpr_le_of_norm e branchA_case1_pair.1 branchA_case1_pair.2 branchA_case1_ok
  · intro h2h
    cases exists_add_of_le_p hha with
    | intro da hda =>
        cases exists_add_of_le_p h2h with
        | intro ds hds =>
            have hstep : ((s1 + ag) * ag + h * (2 * s1)) + h * ds <= (ag * ((s1 + ag) + ag) + h * (s1 + ag)) + h * ds := by
              rw [← hda]
              have h2s : 2 * s1 + ds = 2 * h + s1 := by
                rw [← hds]; let e0 : Nat -> Nat | 0 => s1 | _ => ds
                exact pexpr_eq_of_norm e0 (2 * pv 0 + pv 1) ((pv 0 + pv 1) + pv 0) rfl
              let e : Nat -> Nat | 0 => s1 | 1 => h | 2 => da | _ => ds
              have hL : ((s1 + (h + da)) * (h + da) + h * (2 * s1)) + h * ds = (s1 + (h + da)) * (h + da) + h * (2 * s1 + ds) :=
                pexpr_eq_of_norm e (((pv 0 + (pv 1 + pv 2)) * (pv 1 + pv 2) + pv 1 * (2 * pv 0)) + pv 1 * pv 3)
                  ((pv 0 + (pv 1 + pv 2)) * (pv 1 + pv 2) + pv 1 * (2 * pv 0 + pv 3)) rfl
              rw [hL, h2s]
              exact pexpr_le_of_norm e branchA_case2_pair.1 branchA_case2_pair.2 branchA_case2_ok
            exact le_of_add_le_add_right_p hstep

end OffDiagonalMatroidFiltration.Internal
