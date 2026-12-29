-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Shared Miracle 1 Core for Piece D1 & D2):
-- Reusable `hxt_pen`/`hxt_a`/`hxt_b` reduction + universal ZERO-`dtot` closure (`dy + dg <= 3*w`, `w <= dw2`, `w <= hZ`, `R0 <= 2*hF + w`, `3*hZ <= Delta3`).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceDW2LeCore

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

-- Universal ZERO-`dtot` polynomials at `3*hZ <= Delta3` for ALL `w <= hZ` (degree 2, 9-12 terms, instant rfl).
private def z3a_2hF : PExpr := pv 0 + pv 1 + pv 2
private def z3a_2hZ : PExpr := z3a_2hF + 2 * pv 3 + 2 * pv 4
private theorem m1_zero_a_3hZ : polyLe
    (normExpr (4 * pv 0 * (2 * pv 0 + pv 1) + (2 * z3a_2hF + 2 * pv 0) * (z3a_2hF + z3a_2hZ)))
    (normExpr (6 * pv 0 * z3a_2hZ + z3a_2hF * (2 * z3a_2hF + 4 * z3a_2hZ) + (2 * pv 0 + pv 1) * (z3a_2hF + z3a_2hZ))) = true := rfl

private def z3b1_2hF : PExpr := pv 0 + pv 1 + 2 * pv 2
private def z3b1_2hZ : PExpr := z3b1_2hF + 2 * pv 3 + 2 * pv 4
private theorem m1_zero_b1_3hZ : polyLe
    (normExpr (2 * (pv 0 + pv 1) * pv 0 + (2 * z3b1_2hF + 2 * (pv 0 + pv 1)) * (z3b1_2hF + z3b1_2hZ)))
    (normExpr (3 * (pv 0 + pv 1) * z3b1_2hZ + z3b1_2hF * (2 * z3b1_2hF + 4 * z3b1_2hZ) + (2 * pv 0) * (z3b1_2hF + z3b1_2hZ))) = true := rfl

private def z3b2i_2hF : PExpr := pv 0 + pv 1
private def z3b2i_2w : PExpr := pv 0 + pv 1 + 2 * pv 2
private def z3b2i_2hZ : PExpr := z3b2i_2hF + 2 * (pv 2 + pv 3)
private theorem m1_zero_b2i_3hZ : polyLe
    (normExpr (2 * z3b2i_2w * pv 0 + (2 * z3b2i_2hF + 2 * z3b2i_2w) * (z3b2i_2hF + z3b2i_2hZ)))
    (normExpr (3 * z3b2i_2w * z3b2i_2hZ + z3b2i_2hF * (2 * z3b2i_2hF + 4 * z3b2i_2hZ) + (2 * pv 0) * (z3b2i_2hF + z3b2i_2hZ))) = true := rfl

private def z3b2ii_2hF : PExpr := 2 * pv 0
private def z3b2ii_2w : PExpr := 2 * pv 0 + pv 1 + pv 2
private def z3b2ii_2hZ : PExpr := z3b2ii_2hF + (pv 1 + pv 2 + 2 * pv 3)
private theorem m1_zero_b2ii_3hZ : polyLe
    (normExpr (2 * z3b2ii_2w * (2 * pv 0 + pv 1) + (2 * z3b2ii_2hF + 2 * z3b2ii_2w) * (z3b2ii_2hF + z3b2ii_2hZ)))
    (normExpr (3 * z3b2ii_2w * z3b2ii_2hZ + z3b2ii_2hF * (2 * z3b2ii_2hF + 4 * z3b2ii_2hZ) + (2 * (2 * pv 0 + pv 1)) * (z3b2ii_2hF + z3b2ii_2hZ))) = true := rfl

/-- Shared Miracle 1 `xt` penalty wrapper (for ANY `w <= dw2` and `h1B`: `2*Delta3 + 3*dtot <= R0 + a + 2*x + 3*hZ`). -/
theorem Internal.pieceD_m1_xt_pen
    {hF hZ x w dw2 R0 t dtot a Delta3 def_t P_xt : Nat}
    (hw_le : w <= dw2) (h1B : 2 * Delta3 + 3 * dtot <= R0 + a + 2 * x + 3 * hZ)
    (hP : 2 * (w * (R0 + 2 * x + 3 * hZ) + hF * (2 * hZ + 2 * x + t)) <= 2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + 2 * x * R0 + P_xt)
    (hcore : 2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + P_xt + 2 * def_t <= 2 * w * (2 * Delta3 + 3 * dtot) + 2 * hF * (2 * hF + dtot + 2 * Delta3)) :
    hF * (2 * hZ + 2 * x + t) + def_t <= x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3) := by
  refine Nat.le_trans ?_ (add_le_add_right_p (add_le_add_left_p (x * R0) (mul_le_mul_right_p hw_le a)) _)
  apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1))
  apply le_of_add_le_add_left_p (c := 2 * w * (R0 + 2 * x + 3 * hZ))
  have hA : 2 * w * (R0 + 2 * x + 3 * hZ) + 2 * (hF * (2 * hZ + 2 * x + t) + def_t) <=
            2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + 2 * x * R0 + P_xt + 2 * def_t := by
    have hL : 2 * w * (R0 + 2 * x + 3 * hZ) + 2 * (hF * (2 * hZ + 2 * x + t) + def_t) =
              2 * (w * (R0 + 2 * x + 3 * hZ) + hF * (2 * hZ + 2 * x + t)) + 2 * def_t := by
      let e : Nat -> Nat | 0 => w | 1 => R0 + 2 * x + 3 * hZ | 2 => hF * (2 * hZ + 2 * x + t) | _ => def_t
      exact pexpr_eq_of_norm e (2 * pv 0 * pv 1 + 2 * (pv 2 + pv 3)) (2 * (pv 0 * pv 1 + pv 2) + 2 * pv 3) rfl
    rw [hL]; exact add_le_add_right_p hP (2 * def_t)
  have hM : 2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + 2 * x * R0 + P_xt + 2 * def_t <=
            (2 * w * (2 * Delta3 + 3 * dtot) + 2 * hF * (2 * hF + dtot + 2 * Delta3)) + 2 * x * R0 := by
    have hX : 2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + 2 * x * R0 + P_xt + 2 * def_t =
              (2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + P_xt + 2 * def_t) + 2 * x * R0 := by
      let e : Nat -> Nat | 0 => 2 * w * R0 + 6 * w * hZ + 4 * hF * hZ | 1 => 2 * x * R0 | 2 => P_xt | _ => 2 * def_t
      exact pexpr_eq_of_norm e (pv 0 + pv 1 + pv 2 + pv 3) ((pv 0 + pv 2 + pv 3) + pv 1) rfl
    rw [hX]; exact add_le_add_right_p hcore (2 * x * R0)
  have h1B_m : 2 * w * (2 * Delta3 + 3 * dtot) <= 2 * w * (R0 + 2 * x + 3 * hZ) + 2 * w * a := by
    have h1 := mul_le_mul_left_p (2 * w) h1B
    have hR : 2 * w * (R0 + a + 2 * x + 3 * hZ) = 2 * w * (R0 + 2 * x + 3 * hZ) + 2 * w * a := by
      let e : Nat -> Nat | 0 => w | 1 => R0 | 2 => a | 3 => x | _ => hZ
      exact pexpr_eq_of_norm e (2 * pv 0 * (pv 1 + pv 2 + 2 * pv 3 + 3 * pv 4)) (2 * pv 0 * (pv 1 + 2 * pv 3 + 3 * pv 4) + 2 * pv 0 * pv 2) rfl
    rw [hR] at h1; exact h1
  refine Nat.le_trans hA (Nat.le_trans hM ?_)
  have hR2 : (2 * w * (R0 + 2 * x + 3 * hZ) + 2 * w * a + 2 * hF * (2 * hF + dtot + 2 * Delta3)) + 2 * x * R0 =
             2 * w * (R0 + 2 * x + 3 * hZ) + 2 * (x * R0 + w * a + hF * (2 * hF + dtot + 2 * Delta3)) := by
    let e : Nat -> Nat | 0 => 2 * w * (R0 + 2 * x + 3 * hZ) | 1 => w | 2 => a | 3 => hF | 4 => 2 * hF + dtot + 2 * Delta3 | 5 => x | _ => R0
    exact pexpr_eq_of_norm e ((pv 0 + 2 * pv 1 * pv 2 + 2 * pv 3 * pv 4) + 2 * pv 5 * pv 6) (pv 0 + 2 * (pv 5 * pv 6 + pv 1 * pv 2 + pv 3 * pv 4)) rfl
  rw [← hR2]; exact add_le_add_right_p (add_le_add_right_p h1B_m _) _

/-- Shared `xt` penalty for `2*w <= R0` and `R0 + dr = 2*hF + w`. -/
theorem Internal.pieceD_m1_hxt_a {hF hZ x w R0 t dr : Nat}
    (hdr : R0 + dr = 2 * hF + w) (h2wR : 2 * w <= R0)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) (ht : t <= hF + hZ) :
    2 * (w * (R0 + 2 * x + 3 * hZ) + hF * (2 * hZ + 2 * x + t)) <=
    2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + 2 * x * R0 + (2 * hF + dr + w) * (hF + hZ) := by
  have h1 : dr + w <= 2 * hF := le_of_add_le_add_left_p (c := R0) (by
    have hL : R0 + (dr + w) = 2 * hF + 2 * w := by rw [← Nat.add_assoc, hdr]; let e : Nat -> Nat | 0 => hF | _ => w; exact pexpr_eq_of_norm e ((2 * pv 0 + pv 1) + pv 1) (2 * pv 0 + 2 * pv 1) rfl
    rw [hL]; exact Nat.le_trans (add_le_add_left_p (2 * hF) h2wR) (by rw [Nat.add_comm]; exact Nat.le.refl))
  cases exists_add_of_le_p h1 with
  | intro q hq =>
      have h2 := add_le_add_p (mul_le_mul_left_p (dr + w) h2xt) (mul_le_mul_left_p q ht)
      have hB : 2 * (w * (R0 + 2 * x + 3 * hZ) + hF * (2 * hZ + 2 * x + t)) =
                2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + 2 * (2 * hF + w) * x + 2 * w * x + (2 * hF) * t := by
        let e : Nat -> Nat | 0 => w | 1 => R0 | 2 => x | 3 => hZ | 4 => hF | _ => t
        exact pexpr_eq_of_norm e (2 * (pv 0 * (pv 1 + 2 * pv 2 + 3 * pv 3) + pv 4 * (2 * pv 3 + 2 * pv 2 + pv 5)))
          (2 * pv 0 * pv 1 + 6 * pv 0 * pv 3 + 4 * pv 4 * pv 3 + 2 * (2 * pv 4 + pv 0) * pv 2 + 2 * pv 0 * pv 2 + (2 * pv 4) * pv 5) rfl
      have hL : 2 * (w * (R0 + 2 * x + 3 * hZ) + hF * (2 * hZ + 2 * x + t)) =
                2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + 2 * x * R0 + ((dr + w) * (2 * x + t) + q * t) := by
        rw [hB, ← hdr, ← hq]
        let e : Nat -> Nat | 0 => 2 * w * R0 + 6 * w * hZ + 4 * hF * hZ | 1 => R0 | 2 => dr | 3 => w | 4 => x | 5 => q | _ => t
        exact pexpr_eq_of_norm e (pv 0 + 2 * (pv 1 + pv 2) * pv 4 + 2 * pv 3 * pv 4 + (pv 2 + pv 3 + pv 5) * pv 6)
          (pv 0 + 2 * pv 4 * pv 1 + ((pv 2 + pv 3) * (2 * pv 4 + pv 6) + pv 5 * pv 6)) rfl
      have hR : (dr + w) * (2 * hF + 2 * hZ) + q * (hF + hZ) = (2 * hF + dr + w) * (hF + hZ) := by
        have hA : (dr + w) * (2 * hF + 2 * hZ) + q * (hF + hZ) = ((dr + w + q) + dr + w) * (hF + hZ) := by
          let e : Nat -> Nat | 0 => dr | 1 => w | 2 => q | 3 => hF | _ => hZ
          exact pexpr_eq_of_norm e ((pv 0 + pv 1) * (2 * pv 3 + 2 * pv 4) + pv 2 * (pv 3 + pv 4)) (((pv 0 + pv 1 + pv 2) + pv 0 + pv 1) * (pv 3 + pv 4)) rfl
        rw [hA, hq]
      rw [hL]; exact add_le_add_left_p _ (by rw [← hR]; exact h2)

/-- Shared `xt` penalty for `R0 <= 2*w` and `R0 + dr = 2*hF + w`. -/
theorem Internal.pieceD_m1_hxt_b {hF hZ x w R0 t dr : Nat}
    (hdr : R0 + dr = 2 * hF + w) (hR2w : R0 <= 2 * w)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) :
    2 * (w * (R0 + 2 * x + 3 * hZ) + hF * (2 * hZ + 2 * x + t)) <=
    2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + 2 * x * R0 + (dr + w) * (2 * hF + 2 * hZ) := by
  have h1 : 2 * hF <= dr + w := le_of_add_le_add_left_p (c := R0) (by
    have hR : R0 + (dr + w) = 2 * hF + 2 * w := by rw [← Nat.add_assoc, hdr]; let e : Nat -> Nat | 0 => hF | _ => w; exact pexpr_eq_of_norm e ((2 * pv 0 + pv 1) + pv 1) (2 * pv 0 + 2 * pv 1) rfl
    rw [hR]; exact Nat.le_trans (add_le_add_right_p hR2w (2 * hF)) (by rw [Nat.add_comm]; exact Nat.le.refl))
  have hB : 2 * (w * (R0 + 2 * x + 3 * hZ) + hF * (2 * hZ + 2 * x + t)) =
            2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + 2 * x * R0 + ((dr + w) * (2 * x) + (2 * hF) * t) := by
    have h0 : 2 * (w * (R0 + 2 * x + 3 * hZ) + hF * (2 * hZ + 2 * x + t)) =
              2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + 2 * (2 * hF + w) * x + 2 * w * x + (2 * hF) * t := by
      let e : Nat -> Nat | 0 => w | 1 => R0 | 2 => x | 3 => hZ | 4 => hF | _ => t
      exact pexpr_eq_of_norm e (2 * (pv 0 * (pv 1 + 2 * pv 2 + 3 * pv 3) + pv 4 * (2 * pv 3 + 2 * pv 2 + pv 5)))
        (2 * pv 0 * pv 1 + 6 * pv 0 * pv 3 + 4 * pv 4 * pv 3 + 2 * (2 * pv 4 + pv 0) * pv 2 + 2 * pv 0 * pv 2 + (2 * pv 4) * pv 5) rfl
    rw [h0, ← hdr]
    let e : Nat -> Nat | 0 => 2 * w * R0 + 6 * w * hZ + 4 * hF * hZ | 1 => R0 | 2 => dr | 3 => w | 4 => x | _ => (2 * hF) * t
    exact pexpr_eq_of_norm e (pv 0 + 2 * (pv 1 + pv 2) * pv 4 + 2 * pv 3 * pv 4 + pv 5) (pv 0 + 2 * pv 4 * pv 1 + ((pv 2 + pv 3) * (2 * pv 4) + pv 5)) rfl
  rw [hB]; refine add_le_add_left_p _ (Nat.le_trans (add_le_add_left_p _ (mul_le_mul_right_p h1 t)) ?_)
  rw [← Nat.left_distrib]; exact mul_le_mul_left_p (dr + w) h2xt

/-- Universal ZERO-`dtot` Miracle 1 Closure (works for BOTH D1 & D2 at `3*hZ <= Delta3`, ANY `w <= dw2`, `w <= hZ`, `dy + dg <= 3*w`, `R0 <= 2*hF + w`). -/
theorem Internal.pieceD_m1_zero_dtot
    {hF hZ x w dw2 R0 t dtot a Delta3 YZ dy dg dB def_t : Nat}
    (hw_le : w <= dw2) (hw_hZ : w <= hZ) (hR0_le : R0 <= 2 * hF + w)
    (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ) (h3hZ : 3 * hZ <= Delta3)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) (ht : t <= hF + hZ)
    (hdB_le : dB <= dtot) (hdef : def_t <= YZ * dtot + dg * dB)
    (h1B : 2 * Delta3 + 3 * dtot <= R0 + a + 2 * x + 3 * hZ) (hzd : dy + dg <= 3 * w) :
    hF * (2 * hZ + 2 * x + t) + def_t <= x * R0 + dw2 * a + hF * (2 * hF + dtot + 2 * Delta3) := by
  have h2hZ_eq : 2 * hZ = 2 * hF + 2 * dy + 2 * dg := by
    rw [← hdg, ← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => dg; exact pexpr_eq_of_norm e (2 * ((pv 0 + pv 1) + pv 2)) (2 * pv 0 + 2 * pv 1 + 2 * pv 2) rfl
  have hdef_z : 2 * def_t <= 2 * hF * dtot + 2 * w * (3 * dtot) := by
    have h1 : def_t <= (hF + (dy + dg)) * dtot := by
      refine Nat.le_trans hdef ?_; rw [← hYZ_F]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => dtot | _ => dg
      have hR : (hF + (dy + dg)) * dtot = (hF + dy) * dtot + dg * dtot := pexpr_eq_of_norm e ((pv 0 + (pv 1 + pv 3)) * pv 2) ((pv 0 + pv 1) * pv 2 + pv 3 * pv 2) rfl
      rw [hR]; exact add_le_add_left_p _ (mul_le_mul_left_p dg hdB_le)
    have h2 := Nat.le_trans (mul_le_mul_left_p 2 h1) (mul_le_mul_left_p 2 (mul_le_mul_right_p (add_le_add_left_p hF hzd) dtot))
    let e : Nat -> Nat | 0 => hF | 1 => w | _ => dtot
    have hR : 2 * ((hF + 3 * w) * dtot) = 2 * hF * dtot + 2 * w * (3 * dtot) := pexpr_eq_of_norm e (2 * ((pv 0 + 3 * pv 1) * pv 2)) (2 * pv 0 * pv 2 + 2 * pv 1 * (3 * pv 2)) rfl
    rw [hR] at h2; exact h2
  have hred3 : ∀ (P_xt : Nat),
      (2 * w * R0 + P_xt <= 2 * w * (3 * hZ) + 2 * hF * (2 * hF + 4 * hZ)) ->
      2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + P_xt + 2 * def_t <= 2 * w * (2 * Delta3 + 3 * dtot) + 2 * hF * (2 * hF + dtot + 2 * Delta3) := fun P_xt hcore => by
    have h1 := add_le_add_p (add_le_add_p hcore hdef_z) (add_le_add_p (mul_le_mul_left_p (4 * w) h3hZ) (mul_le_mul_left_p (4 * hF) h3hZ))
    apply le_of_add_le_add_right_p (c := 4 * w * (3 * hZ) + 4 * hF * (3 * hZ))
    let e : Nat -> Nat | 0 => w | 1 => R0 | 2 => hZ | 3 => hF | 4 => P_xt | 5 => def_t | 6 => dtot | _ => Delta3
    have hL : (2 * w * R0 + 6 * w * hZ + 4 * hF * hZ + P_xt + 2 * def_t) + (4 * w * (3 * hZ) + 4 * hF * (3 * hZ)) =
              ((2 * w * R0 + P_xt) + 2 * def_t + (4 * w * (3 * hZ) + 4 * hF * (3 * hZ))) + (6 * w * hZ + 4 * hF * hZ) :=
      pexpr_eq_of_norm e ((2 * pv 0 * pv 1 + 6 * pv 0 * pv 2 + 4 * pv 3 * pv 2 + pv 4 + 2 * pv 5) + (4 * pv 0 * (3 * pv 2) + 4 * pv 3 * (3 * pv 2)))
        (((2 * pv 0 * pv 1 + pv 4) + 2 * pv 5 + (4 * pv 0 * (3 * pv 2) + 4 * pv 3 * (3 * pv 2))) + (6 * pv 0 * pv 2 + 4 * pv 3 * pv 2)) rfl
    have hR : ((2 * w * (3 * hZ) + 2 * hF * (2 * hF + 4 * hZ)) + (2 * hF * dtot + 2 * w * (3 * dtot)) + (4 * w * Delta3 + 4 * hF * Delta3)) + (6 * w * hZ + 4 * hF * hZ) =
              (2 * w * (2 * Delta3 + 3 * dtot) + 2 * hF * (2 * hF + dtot + 2 * Delta3)) + (4 * w * (3 * hZ) + 4 * hF * (3 * hZ)) :=
      pexpr_eq_of_norm e (((2 * pv 0 * (3 * pv 2) + 2 * pv 3 * (2 * pv 3 + 4 * pv 2)) + (2 * pv 3 * pv 6 + 2 * pv 0 * (3 * pv 6)) + (4 * pv 0 * pv 7 + 4 * pv 3 * pv 7)) + (6 * pv 0 * pv 2 + 4 * pv 3 * pv 2))
        ((2 * pv 0 * (2 * pv 7 + 3 * pv 6) + 2 * pv 3 * (2 * pv 3 + pv 6 + 2 * pv 7)) + (4 * pv 0 * (3 * pv 2) + 4 * pv 3 * (3 * pv 2))) rfl
    rw [hL, ← hR]; exact add_le_add_right_p h1 _
  cases exists_add_of_le_p hR0_le with
  | intro dr hdr =>
    cases Nat.le_total (2 * w) R0 with
    | inl h2wR =>
        refine pieceD_m1_xt_pen hw_le h1B (pieceD_m1_hxt_a hdr h2wR h2xt ht) (hred3 _ ?_)
        apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1))
        apply le_of_add_le_add_right_p (c := R0 * (2 * hF + 2 * hZ))
        have hSa : (2 * hF + dr + w) + R0 = 2 * (2 * hF) + 2 * w := by
          have h1 : (2 * hF + dr + w) + R0 = 2 * hF + (R0 + dr) + w := by let e : Nat -> Nat | 0 => hF | 1 => dr | 2 => w | _ => R0; exact pexpr_eq_of_norm e ((2 * pv 0 + pv 1 + pv 2) + pv 3) (2 * pv 0 + (pv 3 + pv 1) + pv 2) rfl
          rw [h1, hdr]; let e : Nat -> Nat | 0 => hF | _ => w; exact pexpr_eq_of_norm e (2 * pv 0 + (2 * pv 0 + pv 1) + pv 1) (2 * (2 * pv 0) + 2 * pv 1) rfl
        have hL : 2 * (2 * w * R0 + (2 * hF + dr + w) * (hF + hZ)) + R0 * (2 * hF + 2 * hZ) = 4 * w * R0 + (2 * (2 * hF) + 2 * w) * (2 * hF + 2 * hZ) := by
          rw [← hSa]; let e : Nat -> Nat | 0 => w | 1 => R0 | 2 => 2 * hF + dr + w | 3 => hF | _ => hZ
          exact pexpr_eq_of_norm e (2 * (2 * pv 0 * pv 1 + pv 2 * (pv 3 + pv 4)) + pv 1 * (2 * pv 3 + 2 * pv 4)) (4 * pv 0 * pv 1 + (pv 2 + pv 1) * (2 * pv 3 + 2 * pv 4)) rfl
        have hR : 2 * (2 * w * (3 * hZ) + 2 * hF * (2 * hF + 4 * hZ)) + R0 * (2 * hF + 2 * hZ) = 6 * w * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 4 * (2 * hZ)) + R0 * (2 * hF + 2 * hZ) := by
          let e : Nat -> Nat | 0 => w | 1 => hZ | 2 => hF | _ => R0
          exact pexpr_eq_of_norm e (2 * (2 * pv 0 * (3 * pv 1) + 2 * pv 2 * (2 * pv 2 + 4 * pv 1)) + pv 3 * (2 * pv 2 + 2 * pv 1)) (6 * pv 0 * (2 * pv 1) + (2 * pv 2) * (2 * (2 * pv 2) + 4 * (2 * pv 1)) + pv 3 * (2 * pv 2 + 2 * pv 1)) rfl
        rw [hL, hR]
        cases exists_add_of_le_p h2wR with
        | intro r2 hr2 =>
            have h2hF : 2 * hF = w + r2 + dr := by apply add_right_cancel_p (c := w); rw [← hdr, ← hr2]; let e : Nat -> Nat | 0 => w | 1 => r2 | _ => dr; exact pexpr_eq_of_norm e ((2 * pv 0 + pv 1) + pv 2) ((pv 0 + pv 1 + pv 2) + pv 0) rfl
            rw [h2hZ_eq, h2hF, ← hr2]; let e : Nat -> Nat | 0 => w | 1 => r2 | 2 => dr | 3 => dy | _ => dg; exact pexpr_le_of_norm e _ _ m1_zero_a_3hZ
    | inr hR2w =>
        refine pieceD_m1_xt_pen hw_le h1B (pieceD_m1_hxt_b hdr hR2w h2xt) (hred3 _ ?_)
        apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1))
        apply le_of_add_le_add_right_p (c := (2 * R0) * (2 * hF + 2 * hZ))
        have hSb : 2 * (dr + w) + 2 * R0 = 2 * (2 * hF) + 2 * (2 * w) := by
          have h1 : 2 * (dr + w) + 2 * R0 = 2 * (R0 + dr) + 2 * w := by let e : Nat -> Nat | 0 => dr | 1 => w | _ => R0; exact pexpr_eq_of_norm e (2 * (pv 0 + pv 1) + 2 * pv 2) (2 * (pv 2 + pv 0) + 2 * pv 1) rfl
          rw [h1, hdr]; let e : Nat -> Nat | 0 => hF | _ => w; exact pexpr_eq_of_norm e (2 * (2 * pv 0 + pv 1) + 2 * pv 1) (2 * (2 * pv 0) + 2 * (2 * pv 1)) rfl
        have hL : 2 * (2 * w * R0 + (dr + w) * (2 * hF + 2 * hZ)) + (2 * R0) * (2 * hF + 2 * hZ) = 2 * (2 * w) * R0 + (2 * (2 * hF) + 2 * (2 * w)) * (2 * hF + 2 * hZ) := by
          rw [← hSb]; let e : Nat -> Nat | 0 => w | 1 => R0 | 2 => dr + w | _ => 2 * hF + 2 * hZ
          exact pexpr_eq_of_norm e (2 * (2 * pv 0 * pv 1 + pv 2 * pv 3) + (2 * pv 1) * pv 3) (2 * (2 * pv 0) * pv 1 + (2 * pv 2 + 2 * pv 1) * pv 3) rfl
        have hR : 2 * (2 * w * (3 * hZ) + 2 * hF * (2 * hF + 4 * hZ)) + (2 * R0) * (2 * hF + 2 * hZ) = 3 * (2 * w) * (2 * hZ) + (2 * hF) * (2 * (2 * hF) + 4 * (2 * hZ)) + (2 * R0) * (2 * hF + 2 * hZ) := by
          let e : Nat -> Nat | 0 => w | 1 => hZ | 2 => hF | _ => R0
          exact pexpr_eq_of_norm e (2 * (2 * pv 0 * (3 * pv 1) + 2 * pv 2 * (2 * pv 2 + 4 * pv 1)) + (2 * pv 3) * (2 * pv 2 + 2 * pv 1)) (3 * (2 * pv 0) * (2 * pv 1) + (2 * pv 2) * (2 * (2 * pv 2) + 4 * (2 * pv 1)) + (2 * pv 3) * (2 * pv 2 + 2 * pv 1)) rfl
        rw [hL, hR]
        cases Nat.le_total w hF with
        | inl hwF =>
            cases exists_add_of_le_p hR2w with
            | intro r2 hr2 =>
              cases exists_add_of_le_p hwF with
              | intro q hq =>
                  have h2hF : 2 * hF = R0 + r2 + 2 * q := by rw [← hq, Nat.left_distrib, ← hr2]
                  rw [h2hZ_eq, h2hF, ← hr2]; let e : Nat -> Nat | 0 => R0 | 1 => r2 | 2 => q | 3 => dy | _ => dg; exact pexpr_le_of_norm e _ _ m1_zero_b1_3hZ
        | inr hFw =>
            cases exists_add_of_le_p hFw with
            | intro r1 hr1 =>
                have hr1_dd : r1 <= dy + dg := le_of_add_le_add_left_p (c := hF) (by
                  rw [hr1]; have hR : hF + (dy + dg) = hZ := by rw [← hdg, ← hYZ_F, Nat.add_assoc]
                  rw [hR]; exact hw_hZ)
                cases exists_add_of_le_p hr1_dd with
                | intro q hq =>
                    have h2hZ_dd : 2 * hZ = 2 * hF + 2 * (dy + dg) := by rw [h2hZ_eq, Nat.left_distrib, Nat.add_assoc]
                    cases Nat.le_total R0 (2 * hF) with
                    | inl hR2hF =>
                        cases exists_add_of_le_p hR2hF with
                        | intro r3 hr3 =>
                            have h2w : 2 * w = R0 + r3 + 2 * r1 := by rw [← hr1, Nat.left_distrib, ← hr3]
                            rw [h2hZ_dd, h2w, ← hr3, ← hq]; let e : Nat -> Nat | 0 => R0 | 1 => r3 | 2 => r1 | _ => q; exact pexpr_le_of_norm e _ _ m1_zero_b2i_3hZ
                    | inr h2hFR =>
                        cases exists_add_of_le_p h2hFR with
                        | intro r3 hr3 =>
                            have hr3_2r1 : r3 <= 2 * r1 := le_of_add_le_add_left_p (c := 2 * hF) (by
                              have hR : 2 * hF + 2 * r1 = 2 * w := by rw [← hr1, Nat.left_distrib]
                              rw [hr3, hR]; exact hR2w)
                            cases exists_add_of_le_p hr3_2r1 with
                            | intro r2 hr2 =>
                                have h2w : 2 * w = 2 * hF + r3 + r2 := by rw [← hr1, Nat.left_distrib, ← hr2, Nat.add_assoc]
                                have h2dd : 2 * (dy + dg) = r3 + r2 + 2 * q := by rw [← hq, Nat.left_distrib, ← hr2]
                                rw [h2hZ_dd, h2w, h2dd, ← hr3]; let e : Nat -> Nat | 0 => hF | 1 => r3 | 2 => r2 | _ => q; exact pexpr_le_of_norm e _ _ m1_zero_b2ii_3hZ

end TrevIuEffectiveQuarterTower
