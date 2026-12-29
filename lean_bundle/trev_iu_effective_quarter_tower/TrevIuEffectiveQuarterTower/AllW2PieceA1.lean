-- All-w_2 TREV-IU Closure (Section 3) Pillar I (Theorem 7):
-- Piece A1: All-w_2 `hF <= s <= 2*hF`, `s <= hF + x + t` Closure (`P1_B_edm_ok`, ZERO TREV-IU).
import TrevIuEffectiveQuarterTower.AllW2Global2xT

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Exact `ef >= hF` budget lemma: from `3*hZ + 3*dtot + c_ef <= r + x`, `z = hZ + dtot = z2 + dz`,
    `ef = z2 + c_ef`, and `2*hF <= Np <= 2*ef`, derives `2*dtot + 2*hZ + hF <= r + x`. -/
theorem Internal.ef_ge_hF_budget
    {r x hF hZ dtot z z2 dz c_ef ef Np Delta3 : Nat}
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (h3hZ : 3 * hZ <= Delta3)
    (hNp_hF : 2 * hF <= Np) (hNp_ef : Np <= 2 * ef) :
    2 * dtot + 2 * hZ + hF <= r + x := by
  have hhF_ef : hF <= ef := le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1)) (Nat.le_trans hNp_hF hNp_ef)
  have h1 : 2 * z + ef <= 3 * z + c_ef := by
    rw [hef, hdz]
    let e : Nat -> Nat | 0 => z2 | 1 => dz | _ => c_ef
    exact pexpr_le_of_norm e (2 * (pv 0 + pv 1) + (pv 0 + pv 2)) (3 * (pv 0 + pv 1) + pv 2) rfl
  have h2 : 3 * z + c_ef <= r + x := by
    rw [← hD3, hz]
    have hA := add_le_add_right_p h3hZ (3 * dtot + c_ef)
    let e : Nat -> Nat | 0 => hZ | 1 => dtot | _ => c_ef
    have hL : 3 * (hZ + dtot) + c_ef = 3 * hZ + (3 * dtot + c_ef) :=
      pexpr_eq_of_norm e (3 * (pv 0 + pv 1) + pv 2) (3 * pv 0 + (3 * pv 1 + pv 2)) rfl
    have hR : Delta3 + (3 * dtot + c_ef) = Delta3 + 3 * dtot + c_ef := by rw [← Nat.add_assoc]
    rw [hL, ← hR]; exact hA
  have h3 : 2 * dtot + 2 * hZ + hF <= 2 * z + ef := by
    rw [hz]; have hA := add_le_add_left_p (2 * (hZ + dtot)) hhF_ef
    let e : Nat -> Nat | 0 => dtot | 1 => hZ | _ => hF
    have hL : 2 * dtot + 2 * hZ + hF = 2 * (hZ + dtot) + hF :=
      pexpr_eq_of_norm e (2 * pv 0 + 2 * pv 1 + pv 2) (2 * (pv 1 + pv 0) + pv 2) rfl
    rw [hL]; exact hA
  exact Nat.le_trans h3 (Nat.le_trans h1 h2)

private theorem p1B_ef_affine_x {r s hF hZ W wG x x_lo x_hi t : Nat}
    (hlo : x_lo <= x) (hhi : x <= x_hi)
    (h0 : 2 * x_lo * t + (t + hF) * (x_lo + 2 * s + t) + 2 * hF * r + hZ * (r + x_lo) <=
          2 * (W * (hZ + wG)) + 2 * x_lo * s + (t + hF) * (3 * r) + hZ * (hF + 2 * hZ))
    (h1 : 2 * x_hi * t + (t + hF) * (x_hi + 2 * s + t) + 2 * hF * r + hZ * (r + x_hi) <=
          2 * (W * (hZ + wG)) + 2 * x_hi * s + (t + hF) * (3 * r) + hZ * (hF + 2 * hZ)) :
    2 * x * t + (t + hF) * (x + 2 * s + t) + 2 * hF * r + hZ * (r + x) <=
    2 * (W * (hZ + wG)) + 2 * x * s + (t + hF) * (3 * r) + hZ * (hF + 2 * hZ) := by
  cases exists_add_of_le_p hlo with
  | intro dx hdx =>
      cases exists_add_of_le_p hhi with
      | intro dhi hdhi =>
          let A0 := 2 * x_lo * t + (t + hF) * (x_lo + 2 * s + t) + 2 * hF * r + hZ * (r + x_lo)
          let B0 := 2 * (W * (hZ + wG)) + 2 * x_lo * s + (t + hF) * (3 * r) + hZ * (hF + 2 * hZ)
          let a1 := 2 * t + (t + hF) + hZ; let b1 := 2 * s
          have hxhi_eq : x_hi = x_lo + (dx + dhi) := by rw [← hdhi, ← hdx, Nat.add_assoc]
          have hL : ∀ (u : Nat), 2 * (x_lo + u) * t + (t + hF) * ((x_lo + u) + 2 * s + t) + 2 * hF * r + hZ * (r + (x_lo + u)) = A0 + a1 * u := fun u => by
            let e : Nat -> Nat | 0 => x_lo | 1 => u | 2 => t | 3 => hF | 4 => s | 5 => r | _ => hZ
            exact pexpr_eq_of_norm e (2 * (pv 0 + pv 1) * pv 2 + (pv 2 + pv 3) * ((pv 0 + pv 1) + 2 * pv 4 + pv 2) + 2 * pv 3 * pv 5 + pv 6 * (pv 5 + (pv 0 + pv 1)))
              ((2 * pv 0 * pv 2 + (pv 2 + pv 3) * (pv 0 + 2 * pv 4 + pv 2) + 2 * pv 3 * pv 5 + pv 6 * (pv 5 + pv 0)) + (2 * pv 2 + (pv 2 + pv 3) + pv 6) * pv 1) rfl
          have hR : ∀ (u : Nat), 2 * (W * (hZ + wG)) + 2 * (x_lo + u) * s + (t + hF) * (3 * r) + hZ * (hF + 2 * hZ) = B0 + b1 * u := fun u => by
            let e : Nat -> Nat | 0 => 2 * (W * (hZ + wG)) | 1 => x_lo | 2 => u | 3 => s | 4 => (t + hF) * (3 * r) | _ => hZ * (hF + 2 * hZ)
            exact pexpr_eq_of_norm e (pv 0 + 2 * (pv 1 + pv 2) * pv 3 + pv 4 + pv 5) ((pv 0 + 2 * pv 1 * pv 3 + pv 4 + pv 5) + (2 * pv 3) * pv 2) rfl
          rw [hxhi_eq, hL (dx + dhi), hR (dx + dhi)] at h1
          rw [← hdx, hL dx, hR dx]
          exact affine_le_of_endpoints_p (le_add_right_p dx dhi) h0 h1

private theorem p1B_ef_concave_t {r s hF hZ W wG x t t_lo t_hi : Nat}
    (hhs : hF <= s) (hx : x + s <= r) (hlo : t_lo <= t) (hhi : t <= t_hi)
    (h0 : 2 * x * t_lo + (t_lo + hF) * (x + 2 * s + t_lo) + 2 * hF * r + hZ * (r + x) <=
          2 * (W * (hZ + wG)) + 2 * x * s + (t_lo + hF) * (3 * r) + hZ * (hF + 2 * hZ))
    (h1 : 2 * x * t_hi + (t_hi + hF) * (x + 2 * s + t_hi) + 2 * hF * r + hZ * (r + x) <=
          2 * (W * (hZ + wG)) + 2 * x * s + (t_hi + hF) * (3 * r) + hZ * (hF + 2 * hZ)) :
    2 * x * t + (t + hF) * (x + 2 * s + t) + 2 * hF * r + hZ * (r + x) <=
    2 * (W * (hZ + wG)) + 2 * x * s + (t + hF) * (3 * r) + hZ * (hF + 2 * hZ) := by
  have hC_le : 3 * x + 2 * s + hF <= 3 * r := by
    have hA := add_le_add_p (mul_le_mul_left_p 3 hx) hhs
    let e : Nat -> Nat | 0 => x | 1 => s | _ => hF
    have hL : (3 * x + 2 * s + hF) + s = 3 * (x + s) + hF :=
      pexpr_eq_of_norm e ((3 * pv 0 + 2 * pv 1 + pv 2) + pv 1) (3 * (pv 0 + pv 1) + pv 2) rfl
    exact le_of_add_le_add_right_p (c := s) (by rw [hL]; exact hA)
  cases exists_add_of_le_p hC_le with
  | intro C hC =>
      let BL := hF * (x + 2 * s) + 2 * hF * r + hZ * (r + x)
      let BR := 2 * (W * (hZ + wG)) + 2 * x * s + 3 * hF * r + hZ * (hF + 2 * hZ)
      have hIdL : ∀ (T : Nat), (BL + T * T) + (3 * x + 2 * s + hF) * T = 2 * x * T + (T + hF) * (x + 2 * s + T) + 2 * hF * r + hZ * (r + x) := fun T => by
        let e : Nat -> Nat | 0 => hF | 1 => x | 2 => s | 3 => r | 4 => hZ | _ => T
        exact pexpr_eq_of_norm e (((pv 0 * (pv 1 + 2 * pv 2) + 2 * pv 0 * pv 3 + pv 4 * (pv 3 + pv 1)) + pv 5 * pv 5) + (3 * pv 1 + 2 * pv 2 + pv 0) * pv 5)
          (2 * pv 1 * pv 5 + (pv 5 + pv 0) * (pv 1 + 2 * pv 2 + pv 5) + 2 * pv 0 * pv 3 + pv 4 * (pv 3 + pv 1)) rfl
      have hIdR : ∀ (T : Nat), (BR + C * T) + (3 * x + 2 * s + hF) * T = 2 * (W * (hZ + wG)) + 2 * x * s + (T + hF) * (3 * r) + hZ * (hF + 2 * hZ) := fun T => by
        have h3r : (3 * x + 2 * s + hF) * T + C * T = 3 * r * T := by rw [← right_distrib_p, hC]
        let e : Nat -> Nat | 0 => 2 * (W * (hZ + wG)) + 2 * x * s | 1 => hF | 2 => r | 3 => C * T | 4 => (3 * x + 2 * s + hF) * T | 5 => T | _ => hZ * (hF + 2 * hZ)
        have hA : (BR + C * T) + (3 * x + 2 * s + hF) * T = (2 * (W * (hZ + wG)) + 2 * x * s + 3 * hF * r + hZ * (hF + 2 * hZ)) + ((3 * x + 2 * s + hF) * T + C * T) :=
          pexpr_eq_of_norm e (((pv 0 + 3 * pv 1 * pv 2 + pv 6) + pv 3) + pv 4) ((pv 0 + 3 * pv 1 * pv 2 + pv 6) + (pv 4 + pv 3)) rfl
        rw [hA, h3r]
        exact pexpr_eq_of_norm e ((pv 0 + 3 * pv 1 * pv 2 + pv 6) + 3 * pv 2 * pv 5) (pv 0 + (pv 5 + pv 1) * (3 * pv 2) + pv 6) rfl
      have hto : ∀ (T : Nat), (2 * x * T + (T + hF) * (x + 2 * s + T) + 2 * hF * r + hZ * (r + x) <=
          2 * (W * (hZ + wG)) + 2 * x * s + (T + hF) * (3 * r) + hZ * (hF + 2 * hZ)) -> BL + T * T <= BR + C * T := fun T h =>
        le_of_add_le_add_right_p (by rw [hIdL T, hIdR T]; exact h)
      have hmid := concave_quad_le_of_endpoints_p hlo hhi (hto _ h0) (hto _ h1)
      have hadd := add_le_add_right_p hmid ((3 * x + 2 * s + hF) * t)
      rw [hIdL t, hIdR t] at hadd; exact hadd

private def ef_lhs (ps pr phF phZ pt px : PExpr) : PExpr :=
  2 * px * pt + (pt + phF) * (px + 2 * ps + pt) + 2 * phF * pr + phZ * (pr + px)

private def ef_rhs (ps pr phF phZ pW pwG pt px : PExpr) : PExpr :=
  2 * (pW * (phZ + pwG)) + 2 * px * ps + (pt + phF) * (3 * pr) + phZ * (phF + 2 * phZ)

private def a1_phF : PExpr := pv 0 + pv 1
private def a1_ps : PExpr := 2 * pv 0 + pv 1
private def a1_pr : PExpr := a1_ps + a1_phF + pv 2 + pv 3
private def a1_pM : PExpr := a1_phF + pv 2 + pv 3

private theorem a1_ok_M0 : polyLe (normExpr (ef_lhs a1_ps a1_pr a1_phF (pv 2) 0 a1_pM)) (normExpr (ef_rhs a1_ps a1_pr a1_phF (pv 2) (pv 3) (pv 4) 0 a1_pM)) = true := rfl
private theorem a1_ok_Ms : polyLe (normExpr (ef_lhs a1_ps a1_pr a1_phF (pv 2) a1_ps a1_pM)) (normExpr (ef_rhs a1_ps a1_pr a1_phF (pv 2) (pv 3) (pv 4) a1_ps a1_pM)) = true := rfl
private theorem a1_ok_0d1 : polyLe (normExpr (ef_lhs a1_ps a1_pr a1_phF (pv 2) (pv 0) 0)) (normExpr (ef_rhs a1_ps a1_pr a1_phF (pv 2) (pv 3) (pv 4) (pv 0) 0)) = true := rfl
private theorem a1_ok_0s : polyLe (normExpr (ef_lhs a1_ps a1_pr a1_phF (pv 2) a1_ps 0)) (normExpr (ef_rhs a1_ps a1_pr a1_phF (pv 2) (pv 3) (pv 4) a1_ps 0)) = true := rfl

private def a1b_pd1 : PExpr := pv 0 + pv 1
private def a1b_phF : PExpr := a1b_pd1 + pv 2
private def a1b_ps : PExpr := 2 * a1b_pd1 + pv 2
private def a1b_phZ : PExpr := pv 1 + pv 3
private def a1b_pr : PExpr := a1b_ps + a1b_phF + a1b_phZ + pv 4
private theorem a1_ok_dz : polyLe (normExpr (ef_lhs a1b_ps a1b_pr a1b_phF a1b_phZ (pv 0) (pv 1))) (normExpr (ef_rhs a1b_ps a1b_pr a1b_phF a1b_phZ (pv 4) (pv 5) (pv 0) (pv 1))) = true := rfl

private def a1c_pdt : PExpr := pv 1 + pv 2
private def a1c_pd1 : PExpr := pv 0 + a1c_pdt
private def a1c_phF : PExpr := a1c_pd1 + pv 3
private def a1c_ps : PExpr := 2 * a1c_pd1 + pv 3
private def a1c_pr : PExpr := a1c_ps + a1c_phF + pv 1 + pv 4
private theorem a1_ok_zd : polyLe (normExpr (ef_lhs a1c_ps a1c_pr a1c_phF (pv 1) (pv 0) a1c_pdt)) (normExpr (ef_rhs a1c_ps a1c_pr a1c_phF (pv 1) (pv 4) (pv 5) (pv 0) a1c_pdt)) = true := rfl

/-- Theorem 7 (Piece A1: All-w_2 `hF <= s <= 2*hF`, `s <= hF + x + t` Closure): `P1_B_edm_ok` unconditionally. -/
theorem all_w2_pieceA1_s_le_2hF_xt_hi
    (r s hF hZ W wG x t dtot def_t : Nat)
    (hr : r = s + hF + hZ + W) (hhs : hF <= s) (hs_2hF : s <= 2 * hF)
    (hxt : s <= hF + x + t) (ht_hi : t <= s) (hx : x + s <= r)
    (hef_bud : 2 * dtot + 2 * hZ + hF <= r + x) (hdef : def_t <= hZ * dtot) :
    P1_B_edm_ok r s hF hZ W wG x t def_t := by
  have hstep : 2 * x * t + (t + hF) * (x + 2 * s + t) + 2 * hF * r + hZ * (r + x) <=
               2 * (W * (hZ + wG)) + 2 * x * s + (t + hF) * (3 * r) + hZ * (hF + 2 * hZ) := by
    cases exists_add_of_le_p hhs with
    | intro d1 hd1 =>
        have hd1_le : d1 <= hF := le_of_add_le_add_left_p (c := hF) (by rw [hd1, ← Nat.two_mul]; exact hs_2hF)
        cases exists_add_of_le_p hd1_le with
        | intro d2 hd2 =>
            let M := hF + hZ + W
            have hxM : x <= M := le_of_add_le_add_right_p (c := s) (by
              rw [hr] at hx; let e0 : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W
              have hM : M + s = s + hF + hZ + W := pexpr_eq_of_norm e0 ((pv 1 + pv 2 + pv 3) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3) rfl
              rw [hM]; exact hx)
            let env : Nat -> Nat | 0 => d1 | 1 => d2 | 2 => hZ | 3 => W | _ => wG
            have hs_eq : s = 2 * d1 + d2 := by rw [← hd1, ← hd2]; let e : Nat -> Nat | 0 => d1 | _ => d2; exact pexpr_eq_of_norm e ((pv 0 + pv 1) + pv 0) (2 * pv 0 + pv 1) rfl
            have hM_t : ∀ (T : Nat), T <= s ->
                2 * M * T + (T + hF) * (M + 2 * s + T) + 2 * hF * r + hZ * (r + M) <=
                2 * (W * (hZ + wG)) + 2 * M * s + (T + hF) * (3 * r) + hZ * (hF + 2 * hZ) := fun T hTs => by
              have hMs : M + s <= r := by
                rw [hr]; dsimp only [M]; let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W
                exact pexpr_le_of_norm e ((pv 1 + pv 2 + pv 3) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3) rfl
              apply p1B_ef_concave_t hhs hMs (zero_le_p T) hTs
              · dsimp only [M]; rw [hr, hs_eq, ← hd2]; exact pexpr_le_of_norm env _ _ a1_ok_M0
              · dsimp only [M]; rw [hr, hs_eq, ← hd2]; exact pexpr_le_of_norm env _ _ a1_ok_Ms
            cases Nat.le_total d1 t with
            | inl hd1t =>
                apply p1B_ef_affine_x (zero_le_p x) hxM
                · apply p1B_ef_concave_t hhs (by rw [Nat.zero_add, hr]; let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W; exact pexpr_le_of_norm e (pv 0) (pv 0 + pv 1 + pv 2 + pv 3) rfl) hd1t ht_hi
                  · rw [hr, hs_eq, ← hd2]; exact pexpr_le_of_norm env _ _ a1_ok_0d1
                  · rw [hr, hs_eq, ← hd2]; exact pexpr_le_of_norm env _ _ a1_ok_0s
                · exact hM_t t ht_hi
            | inr htd1 =>
                cases exists_add_of_le_p htd1 with
                | intro dt hdt =>
                    have hdt_x : dt <= x := le_of_add_le_add_right_p (c := hF + t) (by
                      have hL : dt + (hF + t) = s := by rw [← hd1, ← hdt]; let e : Nat -> Nat | 0 => dt | 1 => hF | _ => t; exact pexpr_eq_of_norm e (pv 0 + (pv 1 + pv 2)) (pv 1 + (pv 2 + pv 0)) rfl
                      have hR : x + (hF + t) = hF + x + t := by let e : Nat -> Nat | 0 => x | 1 => hF | _ => t; exact pexpr_eq_of_norm e (pv 0 + (pv 1 + pv 2)) (pv 1 + pv 0 + pv 2) rfl
                      rw [hL, hR]; exact hxt)
                    apply p1B_ef_affine_x hdt_x hxM _ (hM_t t ht_hi)
                    cases Nat.le_total dt hZ with
                    | inl hdz =>
                        cases exists_add_of_le_p hdz with
                        | intro dh hdh =>
                            let e2 : Nat -> Nat | 0 => t | 1 => dt | 2 => d2 | 3 => dh | 4 => W | _ => wG
                            rw [hr, hs_eq, ← hd2, ← hdt, ← hdh]
                            exact pexpr_le_of_norm e2 _ _ a1_ok_dz
                    | inr hzd =>
                        cases exists_add_of_le_p hzd with
                        | intro dh hdh =>
                            let e2 : Nat -> Nat | 0 => t | 1 => hZ | 2 => dh | 3 => d2 | 4 => W | _ => wG
                            rw [hr, hs_eq, ← hd2, ← hdt, ← hdh]
                            exact pexpr_le_of_norm e2 _ _ a1_ok_zd
  unfold P1_B_edm_ok
  have hD : 2 * def_t + hZ * (hF + 2 * hZ) <= hZ * (r + x) := by
    have h1 := add_le_add_right_p (mul_le_mul_left_p 2 hdef) (hZ * (hF + 2 * hZ))
    have hL : 2 * (hZ * dtot) + hZ * (hF + 2 * hZ) = hZ * (2 * dtot + 2 * hZ + hF) := by
      let e : Nat -> Nat | 0 => hZ | 1 => dtot | _ => hF
      exact pexpr_eq_of_norm e (2 * (pv 0 * pv 1) + pv 0 * (pv 2 + 2 * pv 0)) (pv 0 * (2 * pv 1 + 2 * pv 0 + pv 2)) rfl
    rw [hL] at h1; exact Nat.le_trans h1 (mul_le_mul_left_p hZ hef_bud)
  have hadd : (2 * x * t + (t + hF) * (x + 2 * s + t) + 2 * hF * r + 2 * def_t) + hZ * (hF + 2 * hZ) <=
              (2 * (W * (hZ + wG)) + 2 * x * s + (t + hF) * (3 * r)) + hZ * (hF + 2 * hZ) := by
    let e : Nat -> Nat | 0 => 2 * x * t + (t + hF) * (x + 2 * s + t) + 2 * hF * r | 1 => 2 * def_t | _ => hZ * (hF + 2 * hZ)
    have hL : (2 * x * t + (t + hF) * (x + 2 * s + t) + 2 * hF * r + 2 * def_t) + hZ * (hF + 2 * hZ) =
              (2 * x * t + (t + hF) * (x + 2 * s + t) + 2 * hF * r) + (2 * def_t + hZ * (hF + 2 * hZ)) :=
      pexpr_eq_of_norm e ((pv 0 + pv 1) + pv 2) (pv 0 + (pv 1 + pv 2)) rfl
    rw [hL]; exact Nat.le_trans (add_le_add_left_p _ hD) hstep
  exact le_of_add_le_add_right_p hadd

end TrevIuEffectiveQuarterTower
