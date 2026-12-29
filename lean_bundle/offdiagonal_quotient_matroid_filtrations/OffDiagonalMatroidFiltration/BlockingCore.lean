-- Off-Diagonal Quotient-Matroid Filtration Suite Internal Blocking & V-Side Core:
-- Self-contained 3-term AM-GM, 5*X_Z blocking, sharp zero-X_Z^2 6*X_Z blocking, and universal V-side.
import OffDiagonalMatroidFiltration.PolyNormSound

namespace OffDiagonalMatroidFiltration.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def amgm5_poly_pair : PExpr × PExpr :=
  let p5X := pv 0 + pv 1; let p5XG := p5X + 5 * pv 0
  (p5XG * p5XG * p5XG, 6 * p5X * (p5X * p5X + 15 * (p5X * pv 0) + 25 * (pv 0 * pv 0)))

private theorem amgm5_poly_ok : polyLe (normExpr amgm5_poly_pair.1) (normExpr amgm5_poly_pair.2) = true := rfl

private def sharp6_lhs_pair : PExpr × PExpr :=
  let pX := pv 0; let pG := pv 1; let pB := pv 2; let p6 := 6 * pX * pG * pB
  (27 * pX * pX * pX * (pG * pG * pG) * (8 * (pB * pB * pB)), p6 * p6 * p6)

private theorem sharp6_lhs_ok : normExpr sharp6_lhs_pair.1 = normExpr sharp6_lhs_pair.2 := rfl

private def sharp6_rhs_pair : PExpr × PExpr :=
  let pX := pv 0; let pG := pv 1; let pY := pv 2
  let pU := 3 * (pX * pX) * pY; let pV := pG * pG * pG
  (27 * pX * pX * pX * pV * (9 * pX * (pY * pY)), 27 * (pU * pU * pV))

private theorem sharp6_rhs_ok : normExpr sharp6_rhs_pair.1 = normExpr sharp6_rhs_pair.2 := rfl

private def vside_hi_pair : PExpr × PExpr :=
  let psv := pv 0; let pds := pv 1; let pq := pv 2; let pg := pv 3
  let prV := psv + pds; let pr := prV + (pq + pg)
  (pr * (pr + prV + pq), (pr + pq) * (pds + (pq + pg)) + pr * psv + pr * pr)

private theorem vside_hi_ok : polyLe (normExpr vside_hi_pair.1) (normExpr vside_hi_pair.2) = true := rfl

theorem nat_three_term_amgm_cubic (U V : Nat) :
    27 * (U * U * V) <= (2 * U + V) * (2 * U + V) * (2 * U + V) := by
  cases Nat.le_total U V with
  | inl huv =>
      cases exists_add_of_le_p huv with
      | intro d hd =>
          rw [← hd]; let e : Nat -> Nat | 0 => U | _ => d
          exact pexpr_le_of_norm e (27 * (pv 0 * pv 0 * (pv 0 + pv 1)))
            ((2 * pv 0 + (pv 0 + pv 1)) * (2 * pv 0 + (pv 0 + pv 1)) * (2 * pv 0 + (pv 0 + pv 1))) rfl
  | inr hvu =>
      cases exists_add_of_le_p hvu with
      | intro d hd =>
          rw [← hd]; let e : Nat -> Nat | 0 => V | _ => d
          exact pexpr_le_of_norm e (27 * ((pv 0 + pv 1) * (pv 0 + pv 1) * pv 0))
            ((2 * (pv 0 + pv 1) + pv 0) * (2 * (pv 0 + pv 1) + pv 0) * (2 * (pv 0 + pv 1) + pv 0)) rfl

theorem blocking_cancel_5XZ
    (XZ gam B dB Wdiff : Nat)
    (hB : B = gam + dB)
    (hg5 : gam <= 5 * XZ)
    (hWB : 8 * (B * B * B) <= 9 * XZ * ((B + Wdiff) * (B + Wdiff))) :
    gam * dB <= XZ * (XZ + 3 * gam + Wdiff) := by
  cases XZ with
  | zero =>
      rw [Nat.mul_zero] at hg5
      rw [Nat.eq_zero_of_le_zero hg5, Nat.zero_mul]; exact zero_le_p _
  | succ XZ' =>
      let X1 := XZ' + 1
      cases exists_add_of_le_p (hg5 : gam <= 5 * X1) with
      | intro d hd =>
          have hpoly : (5 * X1 + 5 * gam) * (5 * X1 + 5 * gam) * (5 * X1 + 5 * gam) <=
                       6 * (5 * X1) * ((5 * X1) * (5 * X1) + 15 * ((5 * X1) * gam) + 25 * (gam * gam)) := by
            rw [← hd]; let ep : Nat -> Nat | 0 => gam | _ => d
            exact pexpr_le_of_norm ep amgm5_poly_pair.1 amgm5_poly_pair.2 amgm5_poly_ok
          let exg : Nat -> Nat | 0 => X1 | _ => gam
          have hL1 : (5 * X1 + 5 * gam) * (5 * X1 + 5 * gam) * (5 * X1 + 5 * gam) =
                     125 * ((X1 + gam) * (X1 + gam) * (X1 + gam)) :=
            pexpr_eq_of_norm exg ((5 * pv 0 + 5 * pv 1) * (5 * pv 0 + 5 * pv 1) * (5 * pv 0 + 5 * pv 1))
              (125 * ((pv 0 + pv 1) * (pv 0 + pv 1) * (pv 0 + pv 1))) rfl
          have hR1 : 6 * (5 * X1) * ((5 * X1) * (5 * X1) + 15 * ((5 * X1) * gam) + 25 * (gam * gam)) =
                     125 * (6 * X1 * (X1 * X1 + 3 * X1 * gam + gam * gam)) :=
            pexpr_eq_of_norm exg (6 * (5 * pv 0) * ((5 * pv 0) * (5 * pv 0) + 15 * ((5 * pv 0) * pv 1) + 25 * (pv 1 * pv 1)))
              (125 * (6 * pv 0 * (pv 0 * pv 0 + 3 * pv 0 * pv 1 + pv 1 * pv 1))) rfl
          rw [hL1, hR1] at hpoly
          have hV := le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 124)) hpoly
          let V := 6 * X1 * (X1 * X1 + 3 * X1 * gam + gam * gam)
          let Y := B + Wdiff; let U := 3 * X1 * X1 * Y
          have hstep1 : (6 * X1 * B * (X1 + gam)) * (6 * X1 * B * (X1 + gam)) * (6 * X1 * B * (X1 + gam)) <=
                        27 * (U * U * V) := by
            have hb := mul_le_mul_p (mul_le_mul_left_p (27 * X1 * X1 * X1) hWB) hV
            let eL : Nat -> Nat | 0 => X1 | 1 => B | _ => gam
            have hl2 : 27 * X1 * X1 * X1 * (8 * (B * B * B)) * ((X1 + gam) * (X1 + gam) * (X1 + gam)) =
                       (6 * X1 * B * (X1 + gam)) * (6 * X1 * B * (X1 + gam)) * (6 * X1 * B * (X1 + gam)) :=
              pexpr_eq_of_norm eL (27 * pv 0 * pv 0 * pv 0 * (8 * (pv 1 * pv 1 * pv 1)) * ((pv 0 + pv 2) * (pv 0 + pv 2) * (pv 0 + pv 2)))
                ((6 * pv 0 * pv 1 * (pv 0 + pv 2)) * (6 * pv 0 * pv 1 * (pv 0 + pv 2)) * (6 * pv 0 * pv 1 * (pv 0 + pv 2))) rfl
            let eR : Nat -> Nat | 0 => X1 | 1 => gam | 2 => Y | _ => V
            have hr2 : 27 * X1 * X1 * X1 * (9 * X1 * (Y * Y)) * V = 27 * (U * U * V) :=
              pexpr_eq_of_norm eR (27 * pv 0 * pv 0 * pv 0 * (9 * pv 0 * (pv 2 * pv 2)) * pv 3)
                (27 * ((3 * pv 0 * pv 0 * pv 2) * (3 * pv 0 * pv 0 * pv 2) * pv 3)) rfl
            rw [hl2, hr2] at hb; exact hb
          have hstep2 := le_of_cube_le_cube_p (Nat.le_trans hstep1 (nat_three_term_amgm_cubic U V))
          let e2 : Nat -> Nat | 0 => X1 | 1 => gam | 2 => B | _ => Wdiff
          have hL2 : 6 * X1 * B * (X1 + gam) = (6 * X1) * (X1 * B + gam * B) :=
            pexpr_eq_of_norm e2 (6 * pv 0 * pv 2 * (pv 0 + pv 1)) ((6 * pv 0) * (pv 0 * pv 2 + pv 1 * pv 2)) rfl
          have hR2 : 2 * U + V = (6 * X1) * (X1 * B + (X1 * X1 + 3 * X1 * gam + gam * gam + X1 * Wdiff)) :=
            pexpr_eq_of_norm e2 (2 * (3 * pv 0 * pv 0 * (pv 2 + pv 3)) + 6 * pv 0 * (pv 0 * pv 0 + 3 * pv 0 * pv 1 + pv 1 * pv 1))
              ((6 * pv 0) * (pv 0 * pv 2 + (pv 0 * pv 0 + 3 * pv 0 * pv 1 + pv 1 * pv 1 + pv 0 * pv 3))) rfl
          rw [hL2, hR2] at hstep2
          have h3 := le_of_add_le_add_left_p (le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p _)) hstep2)
          rw [hB, Nat.left_distrib gam gam dB] at h3
          have hR3 : X1 * X1 + 3 * X1 * gam + gam * gam + X1 * Wdiff = gam * gam + X1 * (X1 + 3 * gam + Wdiff) :=
            pexpr_eq_of_norm e2 (pv 0 * pv 0 + 3 * pv 0 * pv 1 + pv 1 * pv 1 + pv 0 * pv 3)
              (pv 1 * pv 1 + pv 0 * (pv 0 + 3 * pv 1 + pv 3)) rfl
          rw [hR3] at h3; exact le_of_add_le_add_left_p h3

theorem sharp_zero_XZ2_blocking_6XZ
    (XZ gam B dB Wdiff : Nat)
    (hB : B = gam + dB)
    (hg6 : gam <= 6 * XZ)
    (hWB : 8 * (B * B * B) <= 9 * XZ * ((B + Wdiff) * (B + Wdiff))) :
    gam * dB <= XZ * (gam + dB + Wdiff) := by
  cases XZ with
  | zero =>
      rw [Nat.mul_zero] at hg6
      rw [Nat.eq_zero_of_le_zero hg6, Nat.zero_mul]; exact zero_le_p _
  | succ XZ' =>
      let X1 := XZ' + 1
      let Y := B + Wdiff; let U := 3 * (X1 * X1) * Y; let V := gam * gam * gam
      have h1 := mul_le_mul_left_p (27 * X1 * X1 * X1 * V) hWB
      let eL : Nat -> Nat | 0 => X1 | 1 => gam | _ => B
      let eR : Nat -> Nat | 0 => X1 | 1 => gam | _ => Y
      have hL : 27 * X1 * X1 * X1 * V * (8 * (B * B * B)) =
                (6 * X1 * gam * B) * (6 * X1 * gam * B) * (6 * X1 * gam * B) :=
        pexpr_eq_of_norm eL sharp6_lhs_pair.1 sharp6_lhs_pair.2 sharp6_lhs_ok
      have hR : 27 * X1 * X1 * X1 * V * (9 * X1 * (Y * Y)) = 27 * (U * U * V) :=
        pexpr_eq_of_norm eR sharp6_rhs_pair.1 sharp6_rhs_pair.2 sharp6_rhs_ok
      rw [hL, hR] at h1
      have h2 := le_of_cube_le_cube_p (Nat.le_trans h1 (nat_three_term_amgm_cubic U V))
      have hsum : 2 * U + V = gam * gam * gam + 6 * (X1 * X1) * Y :=
        pexpr_eq_of_norm eR (2 * (3 * (pv 0 * pv 0) * pv 2) + pv 1 * pv 1 * pv 1)
          (pv 1 * pv 1 * pv 1 + 6 * (pv 0 * pv 0) * pv 2) rfl
      rw [hsum] at h2
      have hg3 : gam * gam * gam <= 6 * X1 * (gam * gam) := by
        rw [mul_assoc_p gam gam gam]; exact mul_le_mul_right_p hg6 (gam * gam)
      have h3 := Nat.le_trans h2 (add_le_add_right_p hg3 (6 * (X1 * X1) * Y))
      let e2 : Nat -> Nat | 0 => X1 | 1 => gam | 2 => B | _ => Wdiff
      have hL2 : 6 * X1 * gam * B = (6 * X1) * (gam * B) :=
        pexpr_eq_of_norm e2 (6 * pv 0 * pv 1 * pv 2) ((6 * pv 0) * (pv 1 * pv 2)) rfl
      have hR2 : 6 * X1 * (gam * gam) + 6 * (X1 * X1) * (B + Wdiff) =
                 (6 * X1) * (gam * gam + X1 * (B + Wdiff)) :=
        pexpr_eq_of_norm e2 (6 * pv 0 * (pv 1 * pv 1) + 6 * (pv 0 * pv 0) * (pv 2 + pv 3))
          ((6 * pv 0) * (pv 1 * pv 1 + pv 0 * (pv 2 + pv 3))) rfl
      rw [hL2, hR2] at h3
      have h4 := le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p _)) h3
      rw [hB, Nat.left_distrib gam gam dB] at h4
      exact le_of_add_le_add_left_p h4

theorem gnz_v_side_universal
    (r v0 rV dv sv dsv : Nat)
    (hv : v0 = rV + dv) (hr : r = sv + dsv)
    (hsv_rV : sv <= rV) (hrV_r : rV <= r) (hv_2r : v0 <= 2 * r) :
    r * v0 <= dv * dsv + r * sv + r * r := by
  cases Nat.le_total v0 (r + rV) with
  | inl hle =>
      cases exists_add_of_le_p hle with
      | intro g hg =>
          cases exists_add_of_le_p hrV_r with
          | intro drV hdrV =>
              have hdv_g : dv + g = r :=
                add_left_cancel_p (by rw [← Nat.add_assoc, ← hv, hg, Nat.add_comm])
              have hadd : r * v0 + dv * sv <= (dv * dsv + r * sv + r * r) + dv * sv := by
                have h1 : (dv * dsv + r * sv + r * r) + dv * sv = dv * r + r * sv + r * r := by
                  rw [hr]; let e1 : Nat -> Nat | 0 => dv | 1 => sv | _ => dsv
                  exact pexpr_eq_of_norm e1 ((pv 0 * pv 2 + (pv 1 + pv 2) * pv 1 + (pv 1 + pv 2) * (pv 1 + pv 2)) + pv 0 * pv 1)
                    (pv 0 * (pv 1 + pv 2) + (pv 1 + pv 2) * pv 1 + (pv 1 + pv 2) * (pv 1 + pv 2)) rfl
                rw [h1, hv, ← hdrV]
                have hreq : rV + drV = dv + g := by rw [hdrV, hdv_g]
                let e2 : Nat -> Nat | 0 => rV | 1 => drV | 2 => dv | 3 => g | _ => sv
                have hstep : (rV + drV) * (rV + dv) + dv * sv <=
                             dv * (rV + drV) + (dv + g) * sv + (rV + drV) * (rV + drV) :=
                  pexpr_le_of_norm e2 ((pv 0 + pv 1) * (pv 0 + pv 2) + pv 2 * pv 4)
                    (pv 2 * (pv 0 + pv 1) + (pv 2 + pv 3) * pv 4 + (pv 0 + pv 1) * (pv 0 + pv 1)) rfl
                rw [← hreq] at hstep; exact hstep
              exact le_of_add_le_add_right_p hadd
  | inr hge =>
      cases exists_add_of_le_p hge with
      | intro q hq =>
          cases exists_add_of_le_p hsv_rV with
          | intro ds hds =>
              cases exists_add_of_le_p hrV_r with
              | intro drV hdrV =>
                  cases exists_add_of_le_p hv_2r with
                  | intro gap hgap =>
                      have hdv_eq : dv = r + q :=
                        add_left_cancel_p (c := rV) (by rw [← hv, ← hq, Nat.add_comm r rV, Nat.add_assoc])
                      have hds_eq : dsv = ds + drV :=
                        add_left_cancel_p (c := sv) (by rw [← hr, ← hdrV, ← hds, Nat.add_assoc])
                      have hq_gap : q + gap = drV := by
                        have h1 : (r + rV + q) + gap = (r + rV) + drV := by
                          rw [hq, hgap, ← hdrV]
                          let e0 : Nat -> Nat | 0 => rV | _ => drV
                          exact pexpr_eq_of_norm e0 (2 * (pv 0 + pv 1)) (((pv 0 + pv 1) + pv 0) + pv 1) rfl
                        rw [Nat.add_assoc] at h1; exact add_left_cancel_p h1
                      rw [hdv_eq, hds_eq, ← hq, ← hdrV, ← hds, ← hq_gap]
                      let e3 : Nat -> Nat | 0 => sv | 1 => ds | 2 => q | _ => gap
                      exact pexpr_le_of_norm e3 vside_hi_pair.1 vside_hi_pair.2 vside_hi_ok

end OffDiagonalMatroidFiltration.Internal
