-- All-w_2 TREV-IU Closure (Section 3) Pillar II (Theorems 10-11):
-- Piece C Half 2 (`hF <= hZ`, `YZ <= hF`, ALL `w_2 >= 0`) + Complete Piece C Unification.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceCHfLeCore

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private theorem pc_hF_comb1 :
    normExpr (pv 0 * (pv 1 * (pv 1 + pv 2 + 2 * pv 3 + 2 * pv 4) + pv 7) + pv 4 * (pv 1 * (pv 5 + 2 * pv 6 + 2 * pv 8 + pv 9) + pv 7) + pv 0 * pv 1 * pv 8) =
    normExpr ((pv 0 * pv 7 + pv 4 * pv 7) + (pv 1 * (pv 0 * (pv 1 + 2 * pv 4) + pv 4 * (2 * pv 6 + 2 * pv 8 + pv 9)) + pv 0 * pv 1 * pv 8 + (pv 0 * pv 1 * (pv 2 + 2 * pv 3) + pv 4 * pv 1 * pv 5))) := rfl

private theorem pc_hF_comb2 :
    normExpr (pv 1 * (pv 1 * pv 3 + pv 9) + (pv 1 * (pv 0 * (pv 1 + 2 * pv 4) + pv 4 * (2 * pv 6 + 2 * pv 8 + pv 10)) + pv 0 * pv 1 * pv 8 + (pv 0 * pv 1 * (pv 2 + 2 * pv 3) + pv 4 * pv 1 * pv 5))) =
    normExpr ((pv 1 * (pv 0 * (pv 1 + 2 * pv 4) + pv 4 * (2 * pv 6 + 2 * pv 8 + pv 10) + pv 9) + pv 0 * pv 1 * pv 8) + (pv 0 * pv 1 * (pv 2 + 2 * pv 3) + pv 1 * pv 1 * pv 3 + pv 4 * pv 1 * pv 5)) := rfl

private theorem pc_hF_liftR : polyLe
    (normExpr ((pv 0 * (2 * pv 1 * pv 2) + pv 0 * pv 1 * pv 3) + ((pv 0 * pv 4 + pv 5 * pv 4) + (pv 0 * pv 6 + pv 5 * pv 6) + pv 5 * pv 1 * (2 * pv 1 + pv 7 + 2 * pv 8))))
    (normExpr (pv 0 * (pv 9 + pv 4 + pv 6 + 2 * pv 1 * (pv 2 + pv 10)) + pv 5 * (pv 9 + pv 4 + pv 6 + pv 1 * (2 * pv 1 + 3 * pv 10 + pv 7 + 2 * pv 11 + 2 * pv 8)) + pv 0 * pv 1 * pv 3)) = true := rfl

/-- Theorem 10 (Piece C Half 2: `hF <= hZ`, `YZ <= hF`, `2*hZ <= s`, `2*x + t <= 2*hF + 2*hZ`, ALL `w_2 >= 0`):
    Proves `P1_Ab_ok ∨ P1_Ac_ed_ok` unconditionally. -/
theorem all_w2_pieceC_hF_le_hZ
    (r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dB def_t : Nat)
    (hhF : 1 <= hF) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2 : 2 * hZ <= s)
    (hhFhZ : hF <= hZ) (hYZ : YZ <= hF) (h2xt : 2 * x + t <= 2 * hF + 2 * hZ)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x)
    (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdB_le : dB <= dtot) (hdef : ∀ dg, YZ + dg = hZ -> def_t <= YZ * dtot + dg * dB)
    (hdich : (hZ * dB <= Delta3 * YZ) ∨ (4 * hZ <= Delta3 ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * dB <= (Delta3 + hZ) * YZ))
    (hk3 : (3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ dB + 4 * hZ <= 4 * YZ + Delta3) ∨ 4 * hZ <= Delta3) :
    P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t ∨
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t := by
  have hhZ1 : 1 <= hZ := Nat.le_trans hhF hhFhZ
  have h2xt_add : 2 * hZ + 2 * x + t <= 2 * hF + 4 * hZ := by
    have hA := add_le_add_left_p (2 * hZ) h2xt
    let e : Nat -> Nat | 0 => hZ | 1 => x | 2 => t | _ => hF
    have hL : 2 * hZ + (2 * x + t) = 2 * hZ + 2 * x + t := pexpr_eq_of_norm e (2 * pv 0 + (2 * pv 1 + pv 2)) (2 * pv 0 + 2 * pv 1 + pv 2) rfl
    have hR : 2 * hZ + (2 * hF + 2 * hZ) = 2 * hF + 4 * hZ := pexpr_eq_of_norm e (2 * pv 0 + (2 * pv 3 + 2 * pv 0)) (2 * pv 3 + 4 * pv 0) rfl
    rw [hL, hR] at hA; exact hA
  cases exists_add_of_le_p hhFhZ with
  | intro dh hdh =>
    cases exists_add_of_le_p hYZ with
    | intro df hdf =>
      have hdef_hF : def_t <= hF * dtot + dh * dB := by
        refine Nat.le_trans (hdef (df + dh) (by rw [← hdh, ← hdf, Nat.add_assoc])) ?_
        have h1 := mul_le_mul_left_p df hdB_le
        rw [← hdf]; let e : Nat -> Nat | 0 => YZ | 1 => df | 2 => dh | 3 => dtot | _ => dB
        have hL : YZ * dtot + (df + dh) * dB = (YZ * dtot + dh * dB) + df * dB := pexpr_eq_of_norm e (pv 0 * pv 3 + (pv 1 + pv 2) * pv 4) ((pv 0 * pv 3 + pv 2 * pv 4) + pv 1 * pv 4) rfl
        have hR : (YZ + df) * dtot + dh * dB = (YZ * dtot + dh * dB) + df * dtot := pexpr_eq_of_norm e ((pv 0 + pv 1) * pv 3 + pv 2 * pv 4) ((pv 0 * pv 3 + pv 2 * pv 4) + pv 1 * pv 3) rfl
        rw [hL, hR]; exact add_le_add_left_p _ h1
      cases Nat.le_total hF w2 with
      | inl hw2_ge =>
          refine Or.inr (p1_Ac_ed_exact_reduction hr hs hz hdz hef hD3 hdef_ef ha ?_)
          have hcore := pieceC_hF_le_hZ_dB_bound hF hZ YZ Delta3 dB hF 0 dh hhZ1 hdh hYZ (Nat.add_zero hF) hdich hk3
          rw [Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add] at hcore
          have h1 : hF * a <= a * w2 := by rw [Nat.mul_comm a w2]; exact mul_le_mul_right_p hw2_ge a
          have h2 : hF * (2 * hZ + 2 * x + t) <= hF * (2 * hF + 4 * hZ) := mul_le_mul_left_p hF h2xt_add
          have hsum2 : (hF * (a + 2 * hZ + 2 * x + t) + def_t) + hF * (4 * hZ) <=
                       (W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) + hF * (4 * hZ) := by
            have h3 := add_le_add_p (add_le_add_p h1 h2) (add_le_add_left_p (hF * dtot) hcore)
            have h4 := Nat.le_trans (add_le_add_right_p (add_le_add_left_p _ hdef_hF) (hF * (4 * hZ))) (by
              let e : Nat -> Nat | 0 => hF * a | 1 => hF * (2 * hZ + 2 * x + t) | 2 => hF * dtot | 3 => dh * dB | _ => hF * (4 * hZ)
              have hL : (hF * a + hF * (2 * hZ + 2 * x + t) + (hF * dtot + dh * dB)) + hF * (4 * hZ) =
                        (hF * a + hF * (2 * hZ + 2 * x + t)) + (hF * dtot + (hF * (4 * hZ) + dh * dB)) :=
                pexpr_eq_of_norm e ((pv 0 + pv 1 + (pv 2 + pv 3)) + pv 4) ((pv 0 + pv 1) + (pv 2 + (pv 4 + pv 3))) rfl
              rw [hL]; exact h3)
            let e : Nat -> Nat | 0 => hF | 1 => a | 2 => hZ | 3 => x | 4 => t | 5 => def_t | 6 => w2 | 7 => dtot | 8 => Delta3 | 9 => W * (hZ + wG) + x * R0 | 10 => W | _ => dz
            have hL : (hF * (a + 2 * hZ + 2 * x + t) + def_t) + hF * (4 * hZ) = (hF * a + hF * (2 * hZ + 2 * x + t) + def_t) + hF * (4 * hZ) :=
              pexpr_eq_of_norm e ((pv 0 * (pv 1 + 2 * pv 2 + 2 * pv 3 + pv 4) + pv 5) + pv 0 * (4 * pv 2)) ((pv 0 * pv 1 + pv 0 * (2 * pv 2 + 2 * pv 3 + pv 4) + pv 5) + pv 0 * (4 * pv 2)) rfl
            have hR : (a * w2 + hF * (2 * hF + 4 * hZ)) + (hF * dtot + hF * (2 * Delta3)) <=
                      (W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) + hF * (4 * hZ) :=
              pexpr_le_of_norm e ((pv 1 * pv 6 + pv 0 * (2 * pv 0 + 4 * pv 2)) + (pv 0 * pv 7 + pv 0 * (2 * pv 8)))
                ((pv 9 + pv 1 * pv 6 + pv 0 * (2 * pv 0 + 3 * pv 10 + pv 7 + 2 * pv 11 + 2 * pv 8)) + pv 0 * (4 * pv 2)) rfl
            rw [hL]; exact Nat.le_trans h4 hR
          exact le_of_add_le_add_right_p hsum2
      | inr hw2_le =>
          cases exists_add_of_le_p hw2_le with
          | intro dw hdw =>
              have hcore := pieceC_hF_le_hZ_dB_bound hF hZ YZ Delta3 dB w2 dw dh hhZ1 hdh hYZ hdw hdich hk3
              have hR0_dw : dw <= R0 := by
                apply le_of_add_le_add_right_p (c := hF + w2)
                have hL : dw + (hF + w2) = 2 * hF := by rw [← hdw]; let e : Nat -> Nat | 0 => w2 | _ => dw; exact pexpr_eq_of_norm e (pv 1 + ((pv 0 + pv 1) + pv 0)) (2 * (pv 0 + pv 1)) rfl
                have hR : R0 + (hF + w2) = s := by rw [← Nat.add_assoc, hs]
                rw [hL, hR]; exact Nat.le_trans (mul_le_mul_left_p 2 hhFhZ) hs2
              have hcomb : dw * (hF * (hF + r + 2 * dtot + 2 * w2) + def_t) + w2 * (hF * (a + 2 * hZ + 2 * x + t) + def_t) <=
                           dw * (W * (hZ + wG) + x * R0 + a * w2 + 2 * hF * (r + W)) + w2 * (W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) := by
                have hmid : hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t) + dh * dB) + dw * hF * x <=
                            hF * (dw * Delta3 + w2 * (2 * hF + 2 * Delta3)) + hF * (x * R0) := by
                  have h1 := mul_le_mul_left_p hF hcore
                  have h2 := mul_le_mul_left_p (hF * w2) h2xt_add
                  have h3 : dw * hF * x <= hF * (x * R0) := by
                    have hA := mul_le_mul_right_p (mul_le_mul_right_p hR0_dw hF) x
                    let e : Nat -> Nat | 0 => hF | 1 => x | _ => R0
                    have hR : R0 * hF * x = hF * (x * R0) := pexpr_eq_of_norm e (pv 2 * pv 0 * pv 1) (pv 0 * (pv 1 * pv 2)) rfl
                    rw [← hR]; exact hA
                  have hadd := add_le_add_p (add_le_add_p h1 h2) h3
                  apply le_of_add_le_add_right_p (c := hF * (w2 * (4 * hZ)))
                  let e : Nat -> Nat | 0 => hF | 1 => dw | 2 => hF + 2 * w2 | 3 => w2 | 4 => hZ | 5 => x | 6 => t | 7 => dh * dB | 8 => Delta3 | _ => R0
                  have hL : (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t) + dh * dB) + dw * hF * x) + hF * (w2 * (4 * hZ)) =
                            (hF * (dw * (hF + 2 * w2) + w2 * (4 * hZ) + dh * dB) + hF * w2 * (2 * hZ + 2 * x + t)) + dw * hF * x :=
                    pexpr_eq_of_norm e ((pv 0 * (pv 1 * pv 2 + pv 3 * (2 * pv 4 + 2 * pv 5 + pv 6) + pv 7) + pv 1 * pv 0 * pv 5) + pv 0 * (pv 3 * (4 * pv 4)))
                      ((pv 0 * (pv 1 * pv 2 + pv 3 * (4 * pv 4) + pv 7) + pv 0 * pv 3 * (2 * pv 4 + 2 * pv 5 + pv 6)) + pv 1 * pv 0 * pv 5) rfl
                  have hR : (hF * (dw * Delta3 + w2 * (2 * Delta3)) + hF * w2 * (2 * hF + 4 * hZ)) + hF * (x * R0) =
                            (hF * (dw * Delta3 + w2 * (2 * hF + 2 * Delta3)) + hF * (x * R0)) + hF * (w2 * (4 * hZ)) :=
                    pexpr_eq_of_norm e ((pv 0 * (pv 1 * pv 8 + pv 3 * (2 * pv 8)) + pv 0 * pv 3 * (2 * pv 0 + 4 * pv 4)) + pv 0 * (pv 5 * pv 9))
                      ((pv 0 * (pv 1 * pv 8 + pv 3 * (2 * pv 0 + 2 * pv 8)) + pv 0 * (pv 5 * pv 9)) + pv 0 * (pv 3 * (4 * pv 4))) rfl
                  rw [hL, ← hR]; exact hadd
                have hstep : dw * (hF * (hF + r + 2 * dtot + 2 * w2) + def_t) + w2 * (hF * (a + 2 * hZ + 2 * x + t) + def_t) + dw * hF * x <=
                             dw * (W * (hZ + wG) + x * R0 + a * w2 + 2 * hF * (r + W)) + w2 * (W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) + dw * hF * x := by
                  have hdef_comb : dw * def_t + w2 * def_t <= hF * (hF * dtot + dh * dB) := by
                    rw [← right_distrib_p, Nat.add_comm dw w2, hdw]; exact mul_le_mul_left_p hF hdef_hF
                  have hL : dw * (hF * (hF + r + 2 * dtot + 2 * w2) + def_t) + w2 * (hF * (a + 2 * hZ + 2 * x + t) + def_t) + dw * hF * x <=
                            (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t) + dh * dB) + dw * hF * x) + (dw * hF * (r + 2 * dtot) + hF * hF * dtot + w2 * hF * a) := by
                    have hA := add_le_add_right_p hdef_comb (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t)) + dw * hF * x + (dw * hF * (r + 2 * dtot) + w2 * hF * a))
                    let e1 : Nat -> Nat | 0 => dw | 1 => hF | 2 => r | 3 => dtot | 4 => w2 | 5 => a | 6 => hZ | 7 => def_t | 8 => x | _ => t
                    have h1 : dw * (hF * (hF + r + 2 * dtot + 2 * w2) + def_t) + w2 * (hF * (a + 2 * hZ + 2 * x + t) + def_t) + dw * hF * x =
                              (dw * def_t + w2 * def_t) + (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t)) + dw * hF * x + (dw * hF * (r + 2 * dtot) + w2 * hF * a)) :=
                      pexpr_eq_of_norm e1 _ _ pc_hF_comb1
                    let e2 : Nat -> Nat | 0 => dw | 1 => hF | 2 => r | 3 => dtot | 4 => w2 | 5 => a | 6 => hZ | 7 => def_t | 8 => x | 9 => dh * dB | _ => t
                    have h2 : hF * (hF * dtot + dh * dB) + (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t)) + dw * hF * x + (dw * hF * (r + 2 * dtot) + w2 * hF * a)) =
                              (hF * (dw * (hF + 2 * w2) + w2 * (2 * hZ + 2 * x + t) + dh * dB) + dw * hF * x) + (dw * hF * (r + 2 * dtot) + hF * hF * dtot + w2 * hF * a) :=
                      pexpr_eq_of_norm e2 _ _ pc_hF_comb2
                    rw [h1, ← h2]; exact hA
                  refine Nat.le_trans hL (Nat.le_trans (add_le_add_right_p hmid _) ?_)
                  have ha_eq : w2 * hF * a = dw * (a * w2) + w2 * (a * w2) := by rw [← hdw]; let e : Nat -> Nat | 0 => w2 | 1 => dw | _ => a; exact pexpr_eq_of_norm e (pv 0 * (pv 0 + pv 1) * pv 2) (pv 1 * (pv 2 * pv 0) + pv 0 * (pv 2 * pv 0)) rfl
                  have hxR : hF * (x * R0) = dw * (x * R0) + w2 * (x * R0) := by rw [← hdw, right_distrib_p, Nat.add_comm]
                  have hdt_split : hF * hF * dtot = dw * hF * dtot + w2 * hF * dtot := by
                    have h1 : hF * hF * dtot = (w2 + dw) * hF * dtot := by rw [hdw]
                    rw [h1]; let e : Nat -> Nat | 0 => w2 | 1 => dw | 2 => hF | _ => dtot
                    exact pexpr_eq_of_norm e ((pv 0 + pv 1) * pv 2 * pv 3) (pv 1 * pv 2 * pv 3 + pv 0 * pv 2 * pv 3) rfl
                  have hD3_dw : dw * hF * Delta3 + dw * hF * (r + 2 * dtot) + dw * hF * dtot <= dw * (2 * hF * r) + dw * hF * x := by
                    have h1 : Delta3 + 3 * dtot <= r + x := by rw [← hD3]; exact le_add_right_p _ c_ef
                    have h2 := mul_le_mul_left_p (dw * hF) (add_le_add_right_p h1 r)
                    let e : Nat -> Nat | 0 => dw | 1 => hF | 2 => Delta3 | 3 => r | 4 => dtot | _ => x
                    have hA : dw * hF * Delta3 + dw * hF * (r + 2 * dtot) + dw * hF * dtot = dw * hF * (Delta3 + 3 * dtot + r) :=
                      pexpr_eq_of_norm e (pv 0 * pv 1 * pv 2 + pv 0 * pv 1 * (pv 3 + 2 * pv 4) + pv 0 * pv 1 * pv 4) (pv 0 * pv 1 * (pv 2 + 3 * pv 4 + pv 3)) rfl
                    have hB : dw * hF * (r + x + r) = dw * (2 * hF * r) + dw * hF * x :=
                      pexpr_eq_of_norm e (pv 0 * pv 1 * (pv 3 + pv 5 + pv 3)) (pv 0 * (2 * pv 1 * pv 3) + pv 0 * pv 1 * pv 5) rfl
                    rw [hA, ← hB]; exact h2
                  have hX : (hF * (dw * Delta3 + w2 * (2 * hF + 2 * Delta3)) + hF * (x * R0)) + (dw * hF * (r + 2 * dtot) + hF * hF * dtot + w2 * hF * a) =
                            (dw * hF * Delta3 + dw * hF * (r + 2 * dtot) + dw * hF * dtot) + (hF * (x * R0) + w2 * hF * a + w2 * hF * (2 * hF + dtot + 2 * Delta3)) := by
                    rw [hdt_split]; let e : Nat -> Nat | 0 => hF | 1 => dw | 2 => Delta3 | 3 => w2 | 4 => x * R0 | 5 => r + 2 * dtot | 6 => dtot | _ => a
                    exact pexpr_eq_of_norm e ((pv 0 * (pv 1 * pv 2 + pv 3 * (2 * pv 0 + 2 * pv 2)) + pv 0 * pv 4) + (pv 1 * pv 0 * pv 5 + (pv 1 * pv 0 * pv 6 + pv 3 * pv 0 * pv 6) + pv 3 * pv 0 * pv 7))
                      ((pv 1 * pv 0 * pv 2 + pv 1 * pv 0 * pv 5 + pv 1 * pv 0 * pv 6) + (pv 0 * pv 4 + pv 3 * pv 0 * pv 7 + pv 3 * pv 0 * (2 * pv 0 + pv 6 + 2 * pv 2))) rfl
                  rw [hX]; refine Nat.le_trans (add_le_add_right_p hD3_dw _) ?_
                  rw [hxR, ha_eq]
                  let e : Nat -> Nat | 0 => dw | 1 => hF | 2 => r | 3 => x | 4 => x * R0 | 5 => w2 | 6 => a * w2 | 7 => dtot | 8 => Delta3 | 9 => W * (hZ + wG) | 10 => W | _ => dz
                  exact pexpr_le_of_norm e _ _ pc_hF_liftR
                exact le_of_add_le_add_right_p hstep
              cases comb_or_of_weighted_p (by rw [Nat.add_comm dw w2, hdw]; exact hhF) hcomb with
              | inl hAb => exact Or.inl hAb
              | inr hAc => exact Or.inr (p1_Ac_ed_exact_reduction hr hs hz hdz hef hD3 hdef_ef ha hAc)

/-- Theorem 11 (Piece C Complete All-w_2 `YZ <= hF` Closure, BOTH halves). -/
theorem all_w2_pieceC_complete
    (r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dB def_t : Nat)
    (hhF : 1 <= hF) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2F : 2 * hF <= s) (hs2Z : 2 * hZ <= s)
    (hYZ_hF : YZ <= hF) (ht_hi : t <= s) (hx : x + s <= r) (h2xt : 2 * x + t <= 2 * hF + 2 * hZ)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (h3hZ : 3 * hZ <= Delta3)
    (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdB_le : dB <= dtot) (hdef_hZ : def_t <= hZ * dtot)
    (hdef_dg : ∀ dg, YZ + dg = hZ -> def_t <= YZ * dtot + dg * dB)
    (hdich : (hZ * dB <= Delta3 * YZ) ∨ (4 * hZ <= Delta3 ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * dB <= (Delta3 + hZ) * YZ))
    (hk3 : (3 * hZ <= Delta3 ∧ Delta3 <= 4 * hZ ∧ dB + 4 * hZ <= 4 * YZ + Delta3) ∨ 4 * hZ <= Delta3) :
    P1_Ab_ok r hF hZ W wG x w2 R0 dtot a def_t ∨
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t ∨
    P1_B_edm_ok r s hF hZ W wG x t def_t := by
  cases Nat.le_total hZ hF with
  | inl hhZ => exact all_w2_pieceC_hZ_le_hF r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 def_t hhF hr hs hs2F hhZ ht_hi hx hz hdz hef hD3 h3hZ hdef_ef ha hdef_hZ
  | inr hhF_le =>
      cases all_w2_pieceC_hF_le_hZ r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dB def_t hhF hr hs hs2Z hhF_le hYZ_hF h2xt hz hdz hef hD3 hdef_ef ha hdB_le hdef_dg hdich hk3 with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr (Or.inl h2)

end TrevIuEffectiveQuarterTower
