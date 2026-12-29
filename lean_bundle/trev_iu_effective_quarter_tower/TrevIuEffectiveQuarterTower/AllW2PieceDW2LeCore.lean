-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Reusable Piece D `w_2 <= hF` Lifting Engine & Universal `R_0` Bonuses):
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2MonsterP2bb

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private theorem d_lift_comb1 :
    normExpr (pv 0 * (pv 1 * (pv 1 + pv 2 + 2 * pv 3 + 2 * pv 4) + pv 7) + pv 4 * (pv 1 * (pv 5 + 2 * pv 6 + 2 * pv 8 + pv 9) + pv 7) + pv 0 * pv 1 * pv 8) =
    normExpr ((pv 0 * pv 7 + pv 4 * pv 7) + (pv 1 * (pv 0 * (pv 1 + 2 * pv 4) + pv 4 * (2 * pv 6 + 2 * pv 8 + pv 9)) + pv 0 * pv 1 * pv 8 + (pv 0 * pv 1 * (pv 2 + 2 * pv 3) + pv 4 * pv 1 * pv 5))) := rfl

private theorem d_lift_combR : polyLe
    (normExpr ((pv 0 * (2 * pv 1 * pv 2) + pv 0 * pv 1 * pv 3) + ((pv 0 * pv 4 + pv 5 * pv 4) + (pv 0 * pv 6 + pv 5 * pv 6) + pv 5 * pv 1 * (2 * pv 1 + pv 7 + 2 * pv 8))))
    (normExpr (pv 0 * (pv 9 + pv 4 + pv 6 + 2 * pv 1 * (pv 2 + pv 10)) + pv 5 * (pv 9 + pv 4 + pv 6 + pv 1 * (2 * pv 1 + 3 * pv 10 + pv 7 + 2 * pv 11 + 2 * pv 8)) + pv 0 * pv 1 * pv 3)) = true := rfl

/-- Reusable `w_2 <= hF` weighted `P1_Ab ∨ P1_Ac_ed` lifting engine for ALL Piece D (`D1` and `D2`). -/
theorem Internal.pieceD_w2le_lift_engine
    {r s hF hZ W wG x w2 dw R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 def_t E_def bon : Nat}
    (hhF : 1 <= hF) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s)
    (hw : w2 + dw = hF)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdefE : def_t <= hF * dtot + E_def)
    (hbon : w2 * (2 * hZ + 2 * x + t) + dw * x + bon <= w2 * (2 * hF + 4 * hZ) + x * R0)
    (hcore : dw * (hF + 2 * w2) + w2 * (4 * hZ) + E_def <= dw * Delta3 + w2 * (2 * Delta3) + bon) :
    P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t ∨
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t := by
  have hmid : hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t) + E_def) + dw * hF * x <=
              hF * (dw * Delta3 + w2 * (2 * hF + 2 * Delta3)) + hF * (x * R0) := by
    have h1 := add_le_add_p (mul_le_mul_left_p hF hcore) (mul_le_mul_left_p hF hbon)
    apply le_of_add_le_add_right_p (c := hF * (w2 * (4 * hZ) + bon))
    let e : Nat -> Nat | 0 => hF | 1 => dw | 2 => hF + 2 * w2 | 3 => w2 | 4 => 2 * hZ + 2 * x + t | 5 => E_def | 6 => x | 7 => hZ | 8 => bon | 9 => Delta3 | _ => R0
    have hL : (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t) + E_def) + dw * hF * x) + hF * (w2 * (4 * hZ) + bon) =
              hF * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + E_def) + hF * (w2 * (2 * hZ + 2 * x + t) + dw * x + bon) :=
      pexpr_eq_of_norm e ((pv 0 * (pv 1 * pv 2 + pv 3 * pv 4 + pv 5) + pv 1 * pv 0 * pv 6) + pv 0 * (pv 3 * (4 * pv 7) + pv 8))
        (pv 0 * (pv 1 * pv 2 + pv 3 * (4 * pv 7) + pv 5) + pv 0 * (pv 3 * pv 4 + pv 1 * pv 6 + pv 8)) rfl
    have hR : hF * (dw * Delta3 + w2 * (2 * Delta3) + bon) + hF * (w2 * (2 * hF + 4 * hZ) + x * R0) =
              (hF * (dw * Delta3 + w2 * (2 * hF + 2 * Delta3)) + hF * (x * R0)) + hF * (w2 * (4 * hZ) + bon) :=
      pexpr_eq_of_norm e (pv 0 * (pv 1 * pv 9 + pv 3 * (2 * pv 9) + pv 8) + pv 0 * (pv 3 * (2 * pv 0 + 4 * pv 7) + pv 6 * pv 10))
        ((pv 0 * (pv 1 * pv 9 + pv 3 * (2 * pv 0 + 2 * pv 9)) + pv 0 * (pv 6 * pv 10)) + pv 0 * (pv 3 * (4 * pv 7) + pv 8)) rfl
    rw [hL, ← hR]; exact h1
  have hcomb : dw * (hF * (hF + r + 2 * dtot + 2 * w2) + def_t) + w2 * (hF * (a + 2 * hZ + 2 * x + t) + def_t) <=
               dw * (W * (hZ + wG) + x * R0 + a * w2 + 2 * hF * (r + W)) + w2 * (W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) := by
    have hstep : dw * (hF * (hF + r + 2 * dtot + 2 * w2) + def_t) + w2 * (hF * (a + 2 * hZ + 2 * x + t) + def_t) + dw * hF * x <=
                 dw * (W * (hZ + wG) + x * R0 + a * w2 + 2 * hF * (r + W)) + w2 * (W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) + dw * hF * x := by
      have hdef_comb : dw * def_t + w2 * def_t <= hF * (hF * dtot + E_def) := by
        rw [← right_distrib_p, Nat.add_comm dw w2, hw]; exact mul_le_mul_left_p hF hdefE
      have hL : dw * (hF * (hF + r + 2 * dtot + 2 * w2) + def_t) + w2 * (hF * (a + 2 * hZ + 2 * x + t) + def_t) + dw * hF * x <=
                (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t) + E_def) + dw * hF * x) + (dw * hF * (r + 2 * dtot) + hF * hF * dtot + w2 * hF * a) := by
        have hA := add_le_add_right_p hdef_comb (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t)) + dw * hF * x + (dw * hF * (r + 2 * dtot) + w2 * hF * a))
        let e1 : Nat -> Nat | 0 => dw | 1 => hF | 2 => r | 3 => dtot | 4 => w2 | 5 => a | 6 => hZ | 7 => def_t | 8 => x | _ => t
        have h1 : dw * (hF * (hF + r + 2 * dtot + 2 * w2) + def_t) + w2 * (hF * (a + 2 * hZ + 2 * x + t) + def_t) + dw * hF * x =
                  (dw * def_t + w2 * def_t) + (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t)) + dw * hF * x + (dw * hF * (r + 2 * dtot) + w2 * hF * a)) :=
          pexpr_eq_of_norm e1 _ _ d_lift_comb1
        let e2 : Nat -> Nat | 0 => dw | 1 => hF | 2 => r | 3 => dtot | 4 => w2 | 5 => a | 6 => 2 * hZ + 2 * x + t | 7 => x | _ => E_def
        have h2 : hF * (hF * dtot + E_def) + (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t)) + dw * hF * x + (dw * hF * (r + 2 * dtot) + w2 * hF * a)) =
                  (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t) + E_def) + dw * hF * x) + (dw * hF * (r + 2 * dtot) + hF * hF * dtot + w2 * hF * a) :=
          pexpr_eq_of_norm e2 (pv 1 * (pv 1 * pv 3 + pv 8) + (pv 1 * (pv 0 * (pv 1 + 2 * pv 4) + pv 4 * pv 6) + pv 0 * pv 1 * pv 7 + (pv 0 * pv 1 * (pv 2 + 2 * pv 3) + pv 4 * pv 1 * pv 5)))
            ((pv 1 * (pv 0 * (pv 1 + 2 * pv 4) + pv 4 * pv 6 + pv 8) + pv 0 * pv 1 * pv 7) + (pv 0 * pv 1 * (pv 2 + 2 * pv 3) + pv 1 * pv 1 * pv 3 + pv 4 * pv 1 * pv 5)) rfl
        rw [h1, ← h2]; exact hA
      refine Nat.le_trans hL (Nat.le_trans (add_le_add_right_p hmid _) ?_)
      have ha_eq : w2 * hF * a = dw * (a * w2) + w2 * (a * w2) := by rw [← hw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | _ => a; exact pexpr_eq_of_norm e (pv 0 * (pv 0 + pv 1) * pv 2) (pv 1 * (pv 2 * pv 0) + pv 0 * (pv 2 * pv 0)) rfl
      have hxR : hF * (x * R0) = dw * (x * R0) + w2 * (x * R0) := by rw [← hw, right_distrib_p, Nat.add_comm]
      have hdt_split : hF * hF * dtot = dw * hF * dtot + w2 * hF * dtot := by
        have h1 : hF * hF * dtot = (w2 + dw) * hF * dtot := by rw [hw]
        rw [h1]; let e : Nat -> Nat | 0 => w2 | 1 => dw | 2 => hF | _ => dtot; exact pexpr_eq_of_norm e ((pv 0 + pv 1) * pv 2 * pv 3) (pv 1 * pv 2 * pv 3 + pv 0 * pv 2 * pv 3) rfl
      have hD3_dw : dw * hF * Delta3 + dw * hF * (r + 2 * dtot) + dw * hF * dtot <= dw * (2 * hF * r) + dw * hF * x := by
        have h1 : Delta3 + 3 * dtot <= r + x := by rw [← hD3]; exact le_add_right_p _ c_ef
        have h2 := mul_le_mul_left_p (dw * hF) (add_le_add_right_p h1 r)
        let e : Nat -> Nat | 0 => dw | 1 => hF | 2 => Delta3 | 3 => r | 4 => dtot | _ => x
        have hA : dw * hF * Delta3 + dw * hF * (r + 2 * dtot) + dw * hF * dtot = dw * hF * (Delta3 + 3 * dtot + r) := pexpr_eq_of_norm e (pv 0 * pv 1 * pv 2 + pv 0 * pv 1 * (pv 3 + 2 * pv 4) + pv 0 * pv 1 * pv 4) (pv 0 * pv 1 * (pv 2 + 3 * pv 4 + pv 3)) rfl
        have hB : dw * hF * (r + x + r) = dw * (2 * hF * r) + dw * hF * x := pexpr_eq_of_norm e (pv 0 * pv 1 * (pv 3 + pv 5 + pv 3)) (pv 0 * (2 * pv 1 * pv 3) + pv 0 * pv 1 * pv 5) rfl
        rw [hA, ← hB]; exact h2
      have hX : (hF * (dw * Delta3 + w2 * (2 * hF + 2 * Delta3)) + hF * (x * R0)) + (dw * hF * (r + 2 * dtot) + hF * hF * dtot + w2 * hF * a) =
                (dw * hF * Delta3 + dw * hF * (r + 2 * dtot) + dw * hF * dtot) + (hF * (x * R0) + w2 * hF * a + w2 * hF * (2 * hF + dtot + 2 * Delta3)) := by
        rw [hdt_split]; let e : Nat -> Nat | 0 => hF | 1 => dw | 2 => Delta3 | 3 => w2 | 4 => x * R0 | 5 => r + 2 * dtot | 6 => dtot | _ => a
        exact pexpr_eq_of_norm e ((pv 0 * (pv 1 * pv 2 + pv 3 * (2 * pv 0 + 2 * pv 2)) + pv 0 * pv 4) + (pv 1 * pv 0 * pv 5 + (pv 1 * pv 0 * pv 6 + pv 3 * pv 0 * pv 6) + pv 3 * pv 0 * pv 7))
          ((pv 1 * pv 0 * pv 2 + pv 1 * pv 0 * pv 5 + pv 1 * pv 0 * pv 6) + (pv 0 * pv 4 + pv 3 * pv 0 * pv 7 + pv 3 * pv 0 * (2 * pv 0 + pv 6 + 2 * pv 2))) rfl
      rw [hX]; refine Nat.le_trans (add_le_add_right_p hD3_dw _) ?_; rw [hxR, ha_eq]
      let e : Nat -> Nat | 0 => dw | 1 => hF | 2 => r | 3 => x | 4 => x * R0 | 5 => w2 | 6 => a * w2 | 7 => dtot | 8 => Delta3 | 9 => W * (hZ + wG) | 10 => W | _ => dz
      exact pexpr_le_of_norm e _ _ d_lift_combR
    exact le_of_add_le_add_right_p hstep
  cases comb_or_of_weighted_p (by rw [Nat.add_comm dw w2, hw]; exact hhF) hcomb with
  | inl hAb => exact Or.inl hAb
  | inr hAc => exact Or.inr (p1_Ac_ed_exact_reduction hr hs hz hdz hef hD3 hdef_ef ha hAc)

/-- Zero-bonus `hbon` (`dw <= R0`, `2*x + t <= 2*hF + 2*hZ`). -/
theorem Internal.pieceD_w2le_bon0 {hF hZ x w2 dw R0 t s : Nat}
    (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s) (hhFhZ : hF <= hZ) (hw : w2 + dw = hF)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) :
    w2 * (2 * hZ + 2 * x + t) + dw * x + 0 <= w2 * (2 * hF + 4 * hZ) + x * R0 := by
  rw [Nat.add_zero]
  have hR0_dw : dw <= R0 := by
    apply le_of_add_le_add_right_p (c := hF + w2)
    have hL : dw + (hF + w2) = 2 * hF := by rw [← hw]; let e : Nat -> Nat | 0 => w2 | _ => dw; exact pexpr_eq_of_norm e (pv 1 + ((pv 0 + pv 1) + pv 0)) (2 * (pv 0 + pv 1)) rfl
    have hR : R0 + (hF + w2) = s := by rw [← Nat.add_assoc, hs]
    rw [hL, hR]; exact Nat.le_trans (mul_le_mul_left_p 2 hhFhZ) hs2Z
  have h1 : w2 * (2 * hZ + 2 * x + t) <= w2 * (2 * hF + 4 * hZ) := mul_le_mul_left_p w2 (by
    have hA := add_le_add_left_p (2 * hZ) h2xt
    let e : Nat -> Nat | 0 => hZ | 1 => x | 2 => t | _ => hF
    have hL : 2 * hZ + (2 * x + t) = 2 * hZ + 2 * x + t := pexpr_eq_of_norm e (2 * pv 0 + (2 * pv 1 + pv 2)) (2 * pv 0 + 2 * pv 1 + pv 2) rfl
    have hR : 2 * hZ + (2 * hF + 2 * hZ) = 2 * hF + 4 * hZ := pexpr_eq_of_norm e (2 * pv 0 + (2 * pv 3 + 2 * pv 0)) (2 * pv 3 + 4 * pv 0) rfl
    rw [hL, hR] at hA; exact hA)
  have h2 : dw * x <= x * R0 := by rw [Nat.mul_comm x R0]; exact mul_le_mul_right_p hR0_dw x
  exact add_le_add_p h1 h2

/-- Universal partial/full `R0` bonus for `w_2 <= hF`: whenever `b <= w2` and `dw + 2*b <= R0`,
    `t <= hF + hZ`, `2*x + t <= 2*hF + 2*hZ`, yields `+ b * (hF + hZ)` for FREE!
    (At `b = w2`, needs only `hF + w2 <= R0` — weaker than `2*hF <= R0`! At `b = dy + dg`, holds automatically from `2*hZ <= s`!) -/
theorem Internal.pieceD_w2le_bonB {hF hZ x w2 dw R0 t b : Nat}
    (hb_le : b <= w2) (hR0 : dw + 2 * b <= R0)
    (h2xt : 2 * x + t <= 2 * hF + 2 * hZ) (ht : t <= hF + hZ) :
    w2 * (2 * hZ + 2 * x + t) + dw * x + b * (hF + hZ) <= w2 * (2 * hF + 4 * hZ) + x * R0 := by
  cases exists_add_of_le_p hb_le with
  | intro q hq =>
      have h1 : (dw + 2 * b) * x <= x * R0 := by rw [Nat.mul_comm x R0]; exact mul_le_mul_right_p hR0 x
      have h2 : q * (2 * x + t) + b * t <= q * (2 * hF + 2 * hZ) + b * (hF + hZ) :=
        add_le_add_p (mul_le_mul_left_p q h2xt) (mul_le_mul_left_p b ht)
      have hadd := add_le_add_p h2 h1
      have hL : w2 * (2 * hZ + 2 * x + t) + dw * x + b * (hF + hZ) =
                (q * (2 * x + t) + b * t + (dw + 2 * b) * x) + (w2 * (2 * hZ) + b * (hF + hZ)) := by
        rw [← hq]; let e : Nat -> Nat | 0 => b | 1 => q | 2 => hZ | 3 => x | 4 => t | 5 => dw | _ => hF
        exact pexpr_eq_of_norm e ((pv 0 + pv 1) * (2 * pv 2 + 2 * pv 3 + pv 4) + pv 5 * pv 3 + pv 0 * (pv 6 + pv 2))
          ((pv 1 * (2 * pv 3 + pv 4) + pv 0 * pv 4 + (pv 5 + 2 * pv 0) * pv 3) + ((pv 0 + pv 1) * (2 * pv 2) + pv 0 * (pv 6 + pv 2))) rfl
      have hR : (q * (2 * hF + 2 * hZ) + b * (hF + hZ) + x * R0) + (w2 * (2 * hZ) + b * (hF + hZ)) =
                w2 * (2 * hF + 4 * hZ) + x * R0 := by
        rw [← hq]; let e : Nat -> Nat | 0 => b | 1 => q | 2 => hF | 3 => hZ | _ => x * R0
        exact pexpr_eq_of_norm e ((pv 1 * (2 * pv 2 + 2 * pv 3) + pv 0 * (pv 2 + pv 3) + pv 4) + ((pv 0 + pv 1) * (2 * pv 3) + pv 0 * (pv 2 + pv 3)))
          ((pv 0 + pv 1) * (2 * pv 2 + 4 * pv 3) + pv 4) rfl
      rw [hL, ← hR]; exact add_le_add_right_p hadd _

/-- Automatic `dw + 2*(dy + dg) <= R0` from `R0 + hF + w2 = s`, `2*hZ <= s`, `w2 + dw = hF`, `hF + dy + dg = hZ`. -/
theorem Internal.pieceD_R0_ge_dw_2dydg {s hF hZ w2 dw R0 YZ dy dg : Nat}
    (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s) (hw : w2 + dw = hF) (hYZ : hF + dy = YZ) (hdg : YZ + dg = hZ) :
    dw + 2 * (dy + dg) <= R0 := by
  apply le_of_add_le_add_right_p (c := hF + w2)
  have hL : (dw + 2 * (dy + dg)) + (hF + w2) = 2 * hZ := by
    rw [← hdg, ← hYZ, ← hw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | 2 => dy | _ => dg
    exact pexpr_eq_of_norm e ((pv 1 + 2 * (pv 2 + pv 3)) + ((pv 0 + pv 1) + pv 0)) (2 * (((pv 0 + pv 1) + pv 2) + pv 3)) rfl
  have hR : R0 + (hF + w2) = s := by rw [← Nat.add_assoc, hs]
  rw [hL, hR]; exact hs2Z

end TrevIuEffectiveQuarterTower
