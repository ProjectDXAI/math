-- All-w_2 TREV-IU Closure (Section 3) Pillar I (Theorem 6):
-- Global Large `2*x + t >= 2*hF + 2*hZ` Closure (`P1_B_edm_ok` for ALL `YZ <= hZ`, ALL `w_2 >= 0`, ZERO TREV-IU).
import TrevIuEffectiveQuarterTower.AllW2PieceB

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def gl_hi_pair (hF_le : Bool) (t_hi : Bool) : PExpr × PExpr :=
  let phF := if hF_le then pv 0 else pv 0 + pv 1
  let phZ := if hF_le then pv 0 + pv 1 else pv 0
  let ps := if hF_le then 2 * phZ + pv 2 else 2 * phF + pv 2
  let ps2 := 2 * ps; let pr2 := ps2 + 2 * phF + 2 * phZ + 2 * pv 3
  let pM2 := 2 * phF + 2 * phZ + 2 * pv 3
  let pt2 := if t_hi then 2 * phF + 2 * phZ else 0
  (p1B_lhs_e ps2 pr2 (2 * phF) (2 * phZ) pt2 pM2, p1B_rhs_e ps2 pr2 (2 * phF) (2 * phZ) (2 * pv 3) (2 * pv 4) pt2 pM2)

private theorem gl_hi_1 : polyLe (normExpr (gl_hi_pair true false).1) (normExpr (gl_hi_pair true false).2) = true := rfl
private theorem gl_hi_2 : polyLe (normExpr (gl_hi_pair false false).1) (normExpr (gl_hi_pair false false).2) = true := rfl
private theorem gl_hi_3 : polyLe (normExpr (gl_hi_pair true true).1) (normExpr (gl_hi_pair true true).2) = true := rfl
private theorem gl_hi_4 : polyLe (normExpr (gl_hi_pair false true).1) (normExpr (gl_hi_pair false true).2) = true := rfl

private def gl_lo_pair (mode : Nat) : PExpr × PExpr :=
  match mode with
  | 0 => -- hF<=hZ, t<=hF: 0=t, 1=a, 2=dh, 3=ds, 4=W, 5=wG
      let phF := pv 0 + pv 1; let phZ := phF + pv 2; let pdt := pv 1 + phZ
      let ps2 := 2 * (2 * phZ + pv 3); let pr2 := ps2 + 2 * phF + 2 * phZ + 2 * pv 4
      (p1B_lhs_e ps2 pr2 (2 * phF) (2 * phZ) (2 * pv 0) (phF + phZ + pdt),
       p1B_rhs_e ps2 pr2 (2 * phF) (2 * phZ) (2 * pv 4) (2 * pv 5) (2 * pv 0) (phF + phZ + pdt))
  | 1 => -- hF<=hZ, 2hF<=t: 0=hF, 1=b, 2=dt, 3=ds, 4=W, 5=wG
      let pt := pv 0 + (pv 0 + pv 1); let phZ := (pv 0 + pv 1) + pv 2
      let ps2 := 2 * (2 * phZ + pv 3); let pr2 := ps2 + 2 * pv 0 + 2 * phZ + 2 * pv 4
      (p1B_lhs_e ps2 pr2 (2 * pv 0) (2 * phZ) (2 * pt) (pv 0 + phZ + pv 2),
       p1B_rhs_e ps2 pr2 (2 * pv 0) (2 * phZ) (2 * pv 4) (2 * pv 5) (2 * pt) (pv 0 + phZ + pv 2))
  | 2 => -- hF<=hZ, hF<=t<=2hF: 0=a, 1=b, 2=dh, 3=ds, 4=W, 5=wG
      let phF := pv 0 + pv 1; let pt := phF + pv 0; let pdt := pv 1 + pv 2; let phZ := pv 0 + pdt
      let ps2 := 2 * (2 * phZ + pv 3); let pr2 := ps2 + 2 * phF + 2 * phZ + 2 * pv 4
      (p1B_lhs_e ps2 pr2 (2 * phF) (2 * phZ) (2 * pt) (phF + phZ + pdt),
       p1B_rhs_e ps2 pr2 (2 * phF) (2 * phZ) (2 * pv 4) (2 * pv 5) (2 * pt) (phF + phZ + pdt))
  | 3 => -- hZ<=hF, t<=hZ: 0=t, 1=a, 2=dh, 3=ds, 4=W, 5=wG
      let phZ := pv 0 + pv 1; let phF := phZ + pv 2; let pdt := pv 1 + phF
      let ps2 := 2 * (2 * phF + pv 3); let pr2 := ps2 + 2 * phF + 2 * phZ + 2 * pv 4
      (p1B_lhs_e ps2 pr2 (2 * phF) (2 * phZ) (2 * pv 0) (phF + phZ + pdt),
       p1B_rhs_e ps2 pr2 (2 * phF) (2 * phZ) (2 * pv 4) (2 * pv 5) (2 * pv 0) (phF + phZ + pdt))
  | 4 => -- hZ<=hF, 2hZ<=t: 0=hZ, 1=b, 2=dt, 3=ds, 4=W, 5=wG
      let pt := pv 0 + (pv 0 + pv 1); let phF := (pv 0 + pv 1) + pv 2
      let ps2 := 2 * (2 * phF + pv 3); let pr2 := ps2 + 2 * phF + 2 * pv 0 + 2 * pv 4
      (p1B_lhs_e ps2 pr2 (2 * phF) (2 * pv 0) (2 * pt) (phF + pv 0 + pv 2),
       p1B_rhs_e ps2 pr2 (2 * phF) (2 * pv 0) (2 * pv 4) (2 * pv 5) (2 * pt) (phF + pv 0 + pv 2))
  | _ => -- hZ<=hF, hZ<=t<=2hZ: 0=a, 1=b, 2=dh, 3=ds, 4=W, 5=wG
      let phZ := pv 0 + pv 1; let pt := phZ + pv 0; let pdt := pv 1 + pv 2; let phF := pv 0 + pdt
      let ps2 := 2 * (2 * phF + pv 3); let pr2 := ps2 + 2 * phF + 2 * phZ + 2 * pv 4
      (p1B_lhs_e ps2 pr2 (2 * phF) (2 * phZ) (2 * pt) (phF + phZ + pdt),
       p1B_rhs_e ps2 pr2 (2 * phF) (2 * phZ) (2 * pv 4) (2 * pv 5) (2 * pt) (phF + phZ + pdt))

private theorem gl_lo_0 : polyLe (normExpr (gl_lo_pair 0).1) (normExpr (gl_lo_pair 0).2) = true := rfl
private theorem gl_lo_1 : polyLe (normExpr (gl_lo_pair 1).1) (normExpr (gl_lo_pair 1).2) = true := rfl
private theorem gl_lo_2 : polyLe (normExpr (gl_lo_pair 2).1) (normExpr (gl_lo_pair 2).2) = true := rfl
private theorem gl_lo_3 : polyLe (normExpr (gl_lo_pair 3).1) (normExpr (gl_lo_pair 3).2) = true := rfl
private theorem gl_lo_4 : polyLe (normExpr (gl_lo_pair 4).1) (normExpr (gl_lo_pair 4).2) = true := rfl
private theorem gl_lo_5 : polyLe (normExpr (gl_lo_pair 5).1) (normExpr (gl_lo_pair 5).2) = true := rfl

/-- Theorem 6 (Global All-w_2 `2*x + t >= 2*hF + 2*hZ` Closure):
    For ALL `2*hF <= s`, `2*hZ <= s`, `t <= hF + hZ`, `x + s <= r`, `2*hF + 2*hZ <= 2*x + t`,
    proves `P1_B_edm_ok` unconditionally for ALL `YZ <= hZ` using ONLY `3*dtot + 3*hZ <= r + x`. -/
theorem all_w2_global_2x_plus_t_ge_2hF_plus_2hZ
    (r s hF hZ W wG x t dtot def_t : Nat)
    (hr : r = s + hF + hZ + W) (h2hF : 2 * hF <= s) (h2hZ : 2 * hZ <= s)
    (ht_le : t <= hF + hZ) (hx : x + s <= r) (h2xt : 2 * hF + 2 * hZ <= 2 * x + t)
    (hbud : 3 * dtot + 3 * hZ <= r + x) (hdef : def_t <= hZ * dtot) :
    P1_B_edm_ok r s hF hZ W wG x t def_t := by
  apply p1B_edm_of_scaled hbud hdef
  apply p1B_homog_scale 2 r s hF hZ W wG x t (succ_le_succ_p (zero_le_p 1))
  cases exists_add_of_le_p ht_le with
  | intro dt hdt =>
      have hr2 : 2 * r = 2 * s + 2 * hF + 2 * hZ + 2 * W := by
        rw [hr]; let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W
        exact pexpr_eq_of_norm e (2 * (pv 0 + pv 1 + pv 2 + pv 3)) (2 * pv 0 + 2 * pv 1 + 2 * pv 2 + 2 * pv 3) rfl
      have hx2_lo : hF + hZ + dt <= 2 * x := by
        have h1 : (hF + hZ + dt) + t = 2 * hF + 2 * hZ := by
          have hA : (hF + hZ + dt) + t = (hF + hZ) + (t + dt) := by
            let e : Nat -> Nat | 0 => hF + hZ | 1 => dt | _ => t
            exact pexpr_eq_of_norm e ((pv 0 + pv 1) + pv 2) (pv 0 + (pv 2 + pv 1)) rfl
          rw [hA, hdt]; let e : Nat -> Nat | 0 => hF | _ => hZ
          exact pexpr_eq_of_norm e ((pv 0 + pv 1) + (pv 0 + pv 1)) (2 * pv 0 + 2 * pv 1) rfl
        exact le_of_add_le_add_right_p (c := t) (by rw [h1]; exact h2xt)
      let M2 := 2 * hF + 2 * hZ + 2 * W
      have hx2 : 2 * x + 2 * s <= 2 * r := by rw [← Nat.left_distrib]; exact mul_le_mul_left_p 2 hx
      have hx2_hi : 2 * x <= M2 := le_of_add_le_add_right_p (c := 2 * s) (by
        rw [hr2] at hx2; let e0 : Nat -> Nat | 0 => 2 * s | 1 => 2 * hF | 2 => 2 * hZ | _ => 2 * W
        have hM : M2 + 2 * s = 2 * s + 2 * hF + 2 * hZ + 2 * W := pexpr_eq_of_norm e0 ((pv 1 + pv 2 + pv 3) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3) rfl
        rw [hM]; exact hx2)
      apply p1B_scaled_affine_x hx2_lo hx2_hi
      · cases Nat.le_total hF hZ with
        | inl hfh =>
            cases exists_add_of_le_p hfh with
            | intro dh hdh =>
                cases exists_add_of_le_p h2hZ with
                | intro ds hds =>
                    cases Nat.le_total t hF with
                    | inl htf =>
                        cases exists_add_of_le_p htf with
                        | intro a ha =>
                            have hdt_eq : dt = a + hZ := add_left_cancel_p (c := t) (by rw [hdt, ← ha, Nat.add_assoc])
                            let env : Nat -> Nat | 0 => t | 1 => a | 2 => dh | 3 => ds | 4 => W | _ => wG
                            rw [hr2, ← hds, hdt_eq, ← hdh, ← ha]; exact pexpr_le_of_norm env (gl_lo_pair 0).1 (gl_lo_pair 0).2 gl_lo_0
                    | inr hft =>
                        cases exists_add_of_le_p hft with
                        | intro a ha =>
                            have hZ_eq : hZ = a + dt := add_left_cancel_p (c := hF) (by rw [← hdt, ← ha, Nat.add_assoc])
                            cases Nat.le_total hF a with
                            | inl hfa =>
                                cases exists_add_of_le_p hfa with
                                | intro b hb =>
                                    let env : Nat -> Nat | 0 => hF | 1 => b | 2 => dt | 3 => ds | 4 => W | _ => wG
                                    rw [hr2, ← hds, hZ_eq, ← ha, ← hb]; exact pexpr_le_of_norm env (gl_lo_pair 1).1 (gl_lo_pair 1).2 gl_lo_1
                            | inr haf =>
                                cases exists_add_of_le_p haf with
                                | intro b hb =>
                                    have hdt_eq : dt = b + dh := add_left_cancel_p (c := a) (by rw [← hZ_eq, ← hdh, ← hb, Nat.add_assoc])
                                    let env : Nat -> Nat | 0 => a | 1 => b | 2 => dh | 3 => ds | 4 => W | _ => wG
                                    rw [hr2, ← hds, hZ_eq, ← ha, hdt_eq, ← hb]; exact pexpr_le_of_norm env (gl_lo_pair 2).1 (gl_lo_pair 2).2 gl_lo_2
        | inr hhf =>
            cases exists_add_of_le_p hhf with
            | intro dh hdh =>
                cases exists_add_of_le_p h2hF with
                | intro ds hds =>
                    cases Nat.le_total t hZ with
                    | inl htz =>
                        cases exists_add_of_le_p htz with
                        | intro a ha =>
                            have hdt_eq : dt = a + hF := add_left_cancel_p (c := t) (by rw [hdt, Nat.add_comm hF hZ, ← ha, Nat.add_assoc])
                            let env : Nat -> Nat | 0 => t | 1 => a | 2 => dh | 3 => ds | 4 => W | _ => wG
                            rw [hr2, ← hds, hdt_eq, ← hdh, ← ha]; exact pexpr_le_of_norm env (gl_lo_pair 3).1 (gl_lo_pair 3).2 gl_lo_3
                    | inr hzt =>
                        cases exists_add_of_le_p hzt with
                        | intro a ha =>
                            have hF_eq : hF = a + dt := add_left_cancel_p (c := hZ) (by rw [Nat.add_comm hZ hF, ← hdt, ← ha, Nat.add_assoc])
                            cases Nat.le_total hZ a with
                            | inl hza =>
                                cases exists_add_of_le_p hza with
                                | intro b hb =>
                                    let env : Nat -> Nat | 0 => hZ | 1 => b | 2 => dt | 3 => ds | 4 => W | _ => wG
                                    rw [hr2, ← hds, hF_eq, ← ha, ← hb]; exact pexpr_le_of_norm env (gl_lo_pair 4).1 (gl_lo_pair 4).2 gl_lo_4
                            | inr haz =>
                                cases exists_add_of_le_p haz with
                                | intro b hb =>
                                    have hdt_eq : dt = b + dh := add_left_cancel_p (c := a) (by rw [← hF_eq, ← hdh, ← hb, Nat.add_assoc])
                                    let env : Nat -> Nat | 0 => a | 1 => b | 2 => dh | 3 => ds | 4 => W | _ => wG
                                    rw [hr2, ← hds, hF_eq, ← ha, hdt_eq, ← hb]; exact pexpr_le_of_norm env (gl_lo_pair 5).1 (gl_lo_pair 5).2 gl_lo_5
      · have hhs2 : 2 * hF <= 2 * s := mul_le_mul_left_p 2 (Nat.le_trans (by let e : Nat -> Nat | _ => hF; exact pexpr_le_of_norm e (pv 0) (2 * pv 0) rfl) h2hF)
        have hM2_le : M2 + 2 * s <= 2 * r := by
          rw [hr2]; dsimp only [M2]; let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W
          exact pexpr_le_of_norm e ((2 * pv 1 + 2 * pv 2 + 2 * pv 3) + 2 * pv 0) (2 * pv 0 + 2 * pv 1 + 2 * pv 2 + 2 * pv 3) rfl
        have ht2_hi : 2 * t <= 2 * hF + 2 * hZ := by rw [← Nat.left_distrib]; exact mul_le_mul_left_p 2 ht_le
        apply p1B_scaled_concave_t hhs2 hM2_le (zero_le_p (2 * t)) ht2_hi
        · cases Nat.le_total hF hZ with
          | inl hfh =>
              cases exists_add_of_le_p hfh with
              | intro dh hdh =>
                  cases exists_add_of_le_p h2hZ with
                  | intro ds hds =>
                      let env : Nat -> Nat | 0 => hF | 1 => dh | 2 => ds | 3 => W | _ => wG
                      dsimp only [M2]; rw [hr2, ← hds, ← hdh]; exact pexpr_le_of_norm env (gl_hi_pair true false).1 (gl_hi_pair true false).2 gl_hi_1
          | inr hhf =>
              cases exists_add_of_le_p hhf with
              | intro dh hdh =>
                  cases exists_add_of_le_p h2hF with
                  | intro ds hds =>
                      let env : Nat -> Nat | 0 => hZ | 1 => dh | 2 => ds | 3 => W | _ => wG
                      dsimp only [M2]; rw [hr2, ← hds, ← hdh]; exact pexpr_le_of_norm env (gl_hi_pair false false).1 (gl_hi_pair false false).2 gl_hi_2
        · cases Nat.le_total hF hZ with
          | inl hfh =>
              cases exists_add_of_le_p hfh with
              | intro dh hdh =>
                  cases exists_add_of_le_p h2hZ with
                  | intro ds hds =>
                      let env : Nat -> Nat | 0 => hF | 1 => dh | 2 => ds | 3 => W | _ => wG
                      dsimp only [M2]; rw [hr2, ← hds, ← hdh]; exact pexpr_le_of_norm env (gl_hi_pair true true).1 (gl_hi_pair true true).2 gl_hi_3
          | inr hhf =>
              cases exists_add_of_le_p hhf with
              | intro dh hdh =>
                  cases exists_add_of_le_p h2hF with
                  | intro ds hds =>
                      let env : Nat -> Nat | 0 => hZ | 1 => dh | 2 => ds | 3 => W | _ => wG
                      dsimp only [M2]; rw [hr2, ← hds, ← hdh]; exact pexpr_le_of_norm env (gl_hi_pair false true).1 (gl_hi_pair false true).2 gl_hi_4

end TrevIuEffectiveQuarterTower
