-- All-w_2 TREV-IU Closure (Section 3) Pillar I (Theorem 5):
-- Piece B: Universal All-w_2 `2*hF <= s <= 2*hZ` Closure (`P3_c_edm_ok ∨ P1_B_edm_ok`, ZERO TREV-IU).
import TrevIuEffectiveQuarterTower.AllW2Piece0

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def pb2_pair (pt px : PExpr) : PExpr × PExpr :=
  let ps := 2 * pv 0 + pv 1; let phZ2 := ps + pv 2
  let ps2 := 2 * ps; let pr2 := ps2 + 2 * pv 0 + phZ2 + 2 * pv 3
  (p1B_lhs_e ps2 pr2 (2 * pv 0) phZ2 pt px, p1B_rhs_e ps2 pr2 (2 * pv 0) phZ2 (2 * pv 3) (2 * pv 4) pt px)

private theorem pb2_c1 : polyLe (normExpr (pb2_pair (2 * pv 0 + pv 1) 0).1) (normExpr (pb2_pair (2 * pv 0 + pv 1) 0).2) = true := rfl
private theorem pb2_c2 : polyLe (normExpr (pb2_pair (2 * pv 0 + pv 1) (2 * pv 0 + (2 * pv 0 + pv 1 + pv 2) + 2 * pv 3)).1) (normExpr (pb2_pair (2 * pv 0 + pv 1) (2 * pv 0 + (2 * pv 0 + pv 1 + pv 2) + 2 * pv 3)).2) = true := rfl
private theorem pb2_c3 : polyLe (normExpr (pb2_pair (2 * (2 * pv 0 + pv 1)) 0).1) (normExpr (pb2_pair (2 * (2 * pv 0 + pv 1)) 0).2) = true := rfl
private theorem pb2_c4 : polyLe (normExpr (pb2_pair (2 * (2 * pv 0 + pv 1)) (2 * pv 0 + (2 * pv 0 + pv 1 + pv 2) + 2 * pv 3)).1) (normExpr (pb2_pair (2 * (2 * pv 0 + pv 1)) (2 * pv 0 + (2 * pv 0 + pv 1 + pv 2) + 2 * pv 3)).2) = true := rfl

/-- Theorem 5 (Piece B: Universal All-w_2 `2*hF <= s <= 2*hZ` Closure):
    Splits cleanly at `2*t <= s` (`P3_c_edm_ok`) vs `s <= 2*t` (`P1_B_edm_ok`), zero `w_2` dependence. -/
theorem all_w2_pieceB_s_le_2hZ
    (r s hF hZ W wG x u t H dtot def_t : Nat)
    (hr : r = s + hF + hZ + W) (h2hF : 2 * hF <= s) (hs_2hZ : s <= 2 * hZ)
    (hxu : x + u = hF + hZ + W) (ht_hi : t <= s) (hHs : H <= s) (hHhZ : H <= hZ)
    (hbud : 3 * dtot + 3 * hZ <= r + x) (hdef : def_t <= hZ * dtot) :
    P3_c_edm_ok r s hF hZ W wG x u t H ∨ P1_B_edm_ok r s hF hZ W wG x t def_t := by
  have hx_le : x + s <= r := by
    rw [hr]
    have h1 : x <= hF + hZ + W := by rw [← hxu]; exact le_add_right_p x u
    have h2 := add_le_add_right_p h1 s
    let e : Nat -> Nat | 0 => hF | 1 => hZ | 2 => W | _ => s
    have hR : (hF + hZ + W) + s = s + hF + hZ + W := pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2) + pv 3) (pv 3 + pv 0 + pv 1 + pv 2) rfl
    rw [hR] at h2; exact h2
  have hhs : hF <= s := Nat.le_trans (by let e : Nat -> Nat | _ => hF; exact pexpr_le_of_norm e (pv 0) (2 * pv 0) rfl) h2hF
  cases Nat.le_total (2 * t) s with
  | inl h2t =>
      refine Or.inl ?_
      unfold P3_c_edm_ok
      let M := hF + hZ + W
      have hxM : x <= M := by dsimp only [M]; rw [← hxu]; exact le_add_right_p x u
      have h_suff : 4 * H * x + 2 * hF * x + 5 * hF * s <= 4 * s * x + 4 * H * u + 2 * (hZ * hZ) + 2 * hF * r := by
        have hstep : 5 * hF * s + (8 * H + 2 * hF) * x <= 4 * H * M + 2 * (hZ * hZ) + 2 * hF * r + 4 * s * x := by
          apply affine_le_of_endpoints_p (A0 := 5 * hF * s) (B0 := 4 * H * M + 2 * (hZ * hZ) + 2 * hF * r)
            (a1 := 8 * H + 2 * hF) (b1 := 4 * s) hxM
          · have h2hF_2hZ : 2 * hF <= 2 * hZ := Nat.le_trans h2hF hs_2hZ
            have hhF_hZ : hF <= hZ := le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1)) h2hF_2hZ
            cases exists_add_of_le_p hhF_hZ with
            | intro dg hdg =>
                have h3 : 3 * hF * s <= 6 * hF * hZ := by
                  have h1 := mul_le_mul_left_p (3 * hF) hs_2hZ
                  let e : Nat -> Nat | 0 => hF | _ => hZ
                  have hR : 3 * hF * (2 * hZ) = 6 * hF * hZ := pexpr_eq_of_norm e (3 * pv 0 * (2 * pv 1)) (6 * pv 0 * pv 1) rfl
                  rw [hR] at h1; exact h1
                have hsq : 6 * hF * hZ <= 2 * (hZ * hZ) + 2 * hF * hF + 2 * hF * hZ := by
                  rw [← hdg]; let e : Nat -> Nat | 0 => hF | _ => dg
                  exact pexpr_le_of_norm e (6 * pv 0 * (pv 0 + pv 1)) (2 * ((pv 0 + pv 1) * (pv 0 + pv 1)) + 2 * pv 0 * pv 0 + 2 * pv 0 * (pv 0 + pv 1)) rfl
                rw [hr]
                have hL : 5 * hF * s = 2 * hF * s + 3 * hF * s := by
                  let e : Nat -> Nat | 0 => hF | _ => s; exact pexpr_eq_of_norm e (5 * pv 0 * pv 1) (2 * pv 0 * pv 1 + 3 * pv 0 * pv 1) rfl
                rw [hL]
                have h1 := add_le_add_left_p (2 * hF * s) (Nat.le_trans h3 hsq)
                let e : Nat -> Nat | 0 => hF | 1 => s | 2 => hZ | 3 => H | 4 => M | _ => W
                exact Nat.le_trans h1 (pexpr_le_of_norm e (2 * pv 0 * pv 1 + (2 * (pv 2 * pv 2) + 2 * pv 0 * pv 0 + 2 * pv 0 * pv 2))
                  (4 * pv 3 * pv 4 + 2 * (pv 2 * pv 2) + 2 * pv 0 * (pv 1 + pv 0 + pv 2 + pv 5)) rfl)
          · have hred : 4 * H * M + 3 * hF * s <= 2 * (hZ * hZ) + 4 * s * M := by
              cases Nat.le_total s hZ with
              | inl hs_hZ =>
                  have hHM : 4 * H * M <= 4 * s * M := mul_le_mul_right_p (mul_le_mul_left_p 4 hHs) M
                  have h3s : 3 * hF * s <= 2 * (hZ * hZ) := by
                    have h1 := mul_le_mul_left_p 3 (mul_le_mul_right_p h2hF s)
                    have h2 := mul_le_mul_p hs_hZ hs_hZ
                    have h3 := Nat.le_trans (mul_le_mul_left_p 3 h2) (by let e : Nat -> Nat | _ => hZ * hZ; exact pexpr_le_of_norm e (3 * pv 0) (4 * pv 0) rfl)
                    have hL : 2 * (3 * hF * s) = 3 * (2 * hF * s) := by let e : Nat -> Nat | 0 => hF | _ => s; exact pexpr_eq_of_norm e (2 * (3 * pv 0 * pv 1)) (3 * (2 * pv 0 * pv 1)) rfl
                    have hR : 4 * (hZ * hZ) = 2 * (2 * (hZ * hZ)) := by let e : Nat -> Nat | _ => hZ * hZ; exact pexpr_eq_of_norm e (4 * pv 0) (2 * (2 * pv 0)) rfl
                    exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1)) (by rw [hL, ← hR]; exact Nat.le_trans h1 h3)
                  exact Nat.le_trans (add_le_add_p hHM h3s) (by rw [Nat.add_comm]; exact Nat.le.refl)
              | inr hhZ_s =>
                  have hHM : 4 * H * M <= 4 * hZ * M := mul_le_mul_right_p (mul_le_mul_left_p 4 hHhZ) M
                  refine Nat.le_trans (add_le_add_right_p hHM (3 * hF * s)) ?_
                  cases Nat.le_total (2 * hF) hZ with
                  | inl h2fh =>
                      cases exists_add_of_le_p h2fh with
                      | intro df hdf =>
                          cases exists_add_of_le_p hhZ_s with
                          | intro ds hds =>
                              dsimp only [M]; rw [← hds, ← hdf]
                              let e : Nat -> Nat | 0 => hF | 1 => df | 2 => ds | _ => W
                              exact pexpr_le_of_norm e
                                (4 * (2 * pv 0 + pv 1) * (pv 0 + (2 * pv 0 + pv 1) + pv 3) + 3 * pv 0 * ((2 * pv 0 + pv 1) + pv 2))
                                (2 * ((2 * pv 0 + pv 1) * (2 * pv 0 + pv 1)) + 4 * ((2 * pv 0 + pv 1) + pv 2) * (pv 0 + (2 * pv 0 + pv 1) + pv 3)) rfl
                  | inr hhf2 =>
                      cases exists_add_of_le_p hhf2 with
                      | intro df hdf =>
                          cases exists_add_of_le_p h2hF with
                          | intro ds hds =>
                              have h2 : 4 * (2 * hZ) * ((hZ + df) + 2 * hZ + 2 * W) + 3 * (hZ + df) * (2 * (hZ + df) + 2 * ds) <=
                                        2 * (2 * hZ * (2 * hZ)) + 4 * (2 * (hZ + df) + 2 * ds) * ((hZ + df) + 2 * hZ + 2 * W) := by
                                let e : Nat -> Nat | 0 => hZ | 1 => df | 2 => ds | _ => W
                                exact pexpr_le_of_norm e
                                  (4 * (2 * pv 0) * ((pv 0 + pv 1) + 2 * pv 0 + 2 * pv 3) + 3 * (pv 0 + pv 1) * (2 * (pv 0 + pv 1) + 2 * pv 2))
                                  (2 * (2 * pv 0 * (2 * pv 0)) + 4 * (2 * (pv 0 + pv 1) + 2 * pv 2) * ((pv 0 + pv 1) + 2 * pv 0 + 2 * pv 3)) rfl
                              have hL : 4 * (4 * hZ * M + 3 * hF * s) =
                                        4 * (2 * hZ) * (2 * hF + 2 * hZ + 2 * W) + 3 * (2 * hF) * (2 * (2 * hF) + 2 * ds) := by
                                dsimp only [M]; rw [← hds]
                                let e : Nat -> Nat | 0 => hZ | 1 => hF | 2 => ds | _ => W
                                exact pexpr_eq_of_norm e (4 * (4 * pv 0 * (pv 1 + pv 0 + pv 3) + 3 * pv 1 * (2 * pv 1 + pv 2)))
                                  (4 * (2 * pv 0) * (2 * pv 1 + 2 * pv 0 + 2 * pv 3) + 3 * (2 * pv 1) * (2 * (2 * pv 1) + 2 * pv 2)) rfl
                              have hR : 4 * (2 * (hZ * hZ) + 4 * s * M) =
                                        2 * (2 * hZ * (2 * hZ)) + 4 * (2 * (2 * hF) + 2 * ds) * (2 * hF + 2 * hZ + 2 * W) := by
                                dsimp only [M]; rw [← hds]
                                let e : Nat -> Nat | 0 => hZ | 1 => hF | 2 => ds | _ => W
                                exact pexpr_eq_of_norm e (4 * (2 * (pv 0 * pv 0) + 4 * (2 * pv 1 + pv 2) * (pv 1 + pv 0 + pv 3)))
                                  (2 * (2 * pv 0 * (2 * pv 0)) + 4 * (2 * (2 * pv 1) + 2 * pv 2) * (2 * pv 1 + 2 * pv 0 + 2 * pv 3)) rfl
                              exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 3)) (by rw [hL, hR, ← hdf]; exact h2)
            have hadd := add_le_add_right_p hred (4 * H * M + 2 * hF * M + 2 * hF * s)
            have hrM : r = s + M := by rw [hr]; dsimp only [M]; let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W; exact pexpr_eq_of_norm e (pv 0 + pv 1 + pv 2 + pv 3) (pv 0 + (pv 1 + pv 2 + pv 3)) rfl
            rw [hrM]
            have hL : 5 * hF * s + (8 * H + 2 * hF) * M = (4 * H * M + 3 * hF * s) + (4 * H * M + 2 * hF * M + 2 * hF * s) := by
              let e2 : Nat -> Nat | 0 => hF | 1 => s | 2 => H | _ => M
              exact pexpr_eq_of_norm e2 (5 * pv 0 * pv 1 + (8 * pv 2 + 2 * pv 0) * pv 3) ((4 * pv 2 * pv 3 + 3 * pv 0 * pv 1) + (4 * pv 2 * pv 3 + 2 * pv 0 * pv 3 + 2 * pv 0 * pv 1)) rfl
            have hR : (2 * (hZ * hZ) + 4 * s * M) + (4 * H * M + 2 * hF * M + 2 * hF * s) =
                      4 * H * M + 2 * (hZ * hZ) + 2 * hF * (s + M) + 4 * s * M := by
              let e2 : Nat -> Nat | 0 => hZ * hZ | 1 => s | 2 => M | 3 => H | _ => hF
              exact pexpr_eq_of_norm e2 ((2 * pv 0 + 4 * pv 1 * pv 2) + (4 * pv 3 * pv 2 + 2 * pv 4 * pv 2 + 2 * pv 4 * pv 1))
                (4 * pv 3 * pv 2 + 2 * pv 0 + 2 * pv 4 * (pv 1 + pv 2) + 4 * pv 1 * pv 2) rfl
            rw [hL, ← hR]; exact hadd
        have hM_eq : 4 * H * M = 4 * H * x + 4 * H * u := by
          dsimp only [M]; rw [← hxu]; let e : Nat -> Nat | 0 => H | 1 => x | _ => u
          exact pexpr_eq_of_norm e (4 * pv 0 * (pv 1 + pv 2)) (4 * pv 0 * pv 1 + 4 * pv 0 * pv 2) rfl
        have hL : (4 * H * x + 2 * hF * x + 5 * hF * s) + 4 * H * x = 5 * hF * s + (8 * H + 2 * hF) * x := by
          let e : Nat -> Nat | 0 => H | 1 => x | 2 => hF | _ => s
          exact pexpr_eq_of_norm e ((4 * pv 0 * pv 1 + 2 * pv 2 * pv 1 + 5 * pv 2 * pv 3) + 4 * pv 0 * pv 1) (5 * pv 2 * pv 3 + (8 * pv 0 + 2 * pv 2) * pv 1) rfl
        have hR : (4 * s * x + 4 * H * u + 2 * (hZ * hZ) + 2 * hF * r) + 4 * H * x = 4 * H * M + 2 * (hZ * hZ) + 2 * hF * r + 4 * s * x := by
          rw [hM_eq]; let e : Nat -> Nat | 0 => s | 1 => x | 2 => H | 3 => u | 4 => hZ | 5 => hF | _ => r
          exact pexpr_eq_of_norm e ((4 * pv 0 * pv 1 + 4 * pv 2 * pv 3 + 2 * (pv 4 * pv 4) + 2 * pv 5 * pv 6) + 4 * pv 2 * pv 1)
            ((4 * pv 2 * pv 1 + 4 * pv 2 * pv 3) + 2 * (pv 4 * pv 4) + 2 * pv 5 * pv 6 + 4 * pv 0 * pv 1) rfl
        exact le_of_add_le_add_right_p (c := 4 * H * x) (by rw [hL, hR]; exact hstep)
      have h1 : 2 * (2 * H * x + hF * (x + 2 * s + t)) <= 4 * H * x + 2 * hF * x + 5 * hF * s := by
        have ht := mul_le_mul_left_p hF h2t
        let e : Nat -> Nat | 0 => H | 1 => x | 2 => hF | 3 => s | _ => t
        have hL : 2 * (2 * H * x + hF * (x + 2 * s + t)) = (4 * H * x + 2 * hF * x + 4 * hF * s) + hF * (2 * t) :=
          pexpr_eq_of_norm e (2 * (2 * pv 0 * pv 1 + pv 2 * (pv 1 + 2 * pv 3 + pv 4))) ((4 * pv 0 * pv 1 + 2 * pv 2 * pv 1 + 4 * pv 2 * pv 3) + pv 2 * (2 * pv 4)) rfl
        have hR : (4 * H * x + 2 * hF * x + 4 * hF * s) + hF * s = 4 * H * x + 2 * hF * x + 5 * hF * s :=
          pexpr_eq_of_norm e ((4 * pv 0 * pv 1 + 2 * pv 2 * pv 1 + 4 * pv 2 * pv 3) + pv 2 * pv 3) (4 * pv 0 * pv 1 + 2 * pv 2 * pv 1 + 5 * pv 2 * pv 3) rfl
        rw [hL, ← hR]; exact add_le_add_left_p _ ht
      have hfin : 2 * (2 * H * x + hF * (x + 2 * s + t)) <= 2 * (2 * (W * (hZ + wG)) + 2 * s * x + 2 * H * u + hZ * hZ + hF * r) :=
        Nat.le_trans (Nat.le_trans h1 h_suff) (by
          let e : Nat -> Nat | 0 => s | 1 => x | 2 => H | 3 => u | 4 => hZ | 5 => hF | 6 => r | _ => W * (hZ + wG)
          exact pexpr_le_of_norm e (4 * pv 0 * pv 1 + 4 * pv 2 * pv 3 + 2 * (pv 4 * pv 4) + 2 * pv 5 * pv 6)
            (2 * (2 * pv 7 + 2 * pv 0 * pv 1 + 2 * pv 2 * pv 3 + pv 4 * pv 4 + pv 5 * pv 6)) rfl)
      exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1)) hfin
  | inr h2t =>
      refine Or.inr ?_
      apply p1B_edm_of_scaled hbud hdef
      apply p1B_homog_scale 2 r s hF hZ W wG x t (succ_le_succ_p (zero_le_p 1))
      have hr2 : 2 * r = 2 * s + 2 * hF + 2 * hZ + 2 * W := by
        rw [hr]; let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W
        exact pexpr_eq_of_norm e (2 * (pv 0 + pv 1 + pv 2 + pv 3)) (2 * pv 0 + 2 * pv 1 + 2 * pv 2 + 2 * pv 3) rfl
      cases exists_add_of_le_p h2hF with
      | intro d1 hd1 =>
          cases exists_add_of_le_p hs_2hZ with
          | intro d2 hd2 =>
              let M2 := 2 * hF + 2 * hZ + 2 * W
              have hx2 : 2 * x + 2 * s <= 2 * r := by rw [← Nat.left_distrib]; exact mul_le_mul_left_p 2 hx_le
              have hxM2 : 2 * x <= M2 := le_of_add_le_add_right_p (c := 2 * s) (by
                rw [hr2] at hx2; let e0 : Nat -> Nat | 0 => 2 * s | 1 => 2 * hF | 2 => 2 * hZ | _ => 2 * W
                have hM : M2 + 2 * s = 2 * s + 2 * hF + 2 * hZ + 2 * W := pexpr_eq_of_norm e0 ((pv 1 + pv 2 + pv 3) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3) rfl
                rw [hM]; exact hx2)
              let env : Nat -> Nat | 0 => hF | 1 => d1 | 2 => d2 | 3 => W | _ => wG
              have h2hZ : 2 * hZ = 2 * hF + d1 + d2 := by rw [← hd2, ← hd1]
              apply p1B_scaled_concave_t (mul_le_mul_left_p 2 hhs) hx2 h2t (mul_le_mul_left_p 2 ht_hi)
              · apply p1B_scaled_affine_x (zero_le_p (2 * x)) hxM2
                · rw [hr2, h2hZ, ← hd1]; exact pexpr_le_of_norm env (pb2_pair (2 * pv 0 + pv 1) 0).1 (pb2_pair (2 * pv 0 + pv 1) 0).2 pb2_c1
                · dsimp only [M2]; rw [hr2, h2hZ, ← hd1]; exact pexpr_le_of_norm env (pb2_pair (2 * pv 0 + pv 1) (2 * pv 0 + (2 * pv 0 + pv 1 + pv 2) + 2 * pv 3)).1 (pb2_pair (2 * pv 0 + pv 1) (2 * pv 0 + (2 * pv 0 + pv 1 + pv 2) + 2 * pv 3)).2 pb2_c2
              · apply p1B_scaled_affine_x (zero_le_p (2 * x)) hxM2
                · rw [hr2, h2hZ, ← hd1]; exact pexpr_le_of_norm env (pb2_pair (2 * (2 * pv 0 + pv 1)) 0).1 (pb2_pair (2 * (2 * pv 0 + pv 1)) 0).2 pb2_c3
                · dsimp only [M2]; rw [hr2, h2hZ, ← hd1]; exact pexpr_le_of_norm env (pb2_pair (2 * (2 * pv 0 + pv 1)) (2 * pv 0 + (2 * pv 0 + pv 1 + pv 2) + 2 * pv 3)).1 (pb2_pair (2 * (2 * pv 0 + pv 1)) (2 * pv 0 + (2 * pv 0 + pv 1 + pv 2) + 2 * pv 3)).2 pb2_c4

end TrevIuEffectiveQuarterTower
