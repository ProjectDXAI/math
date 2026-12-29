-- All-w_2 TREV-IU Closure (Section 3) Pillar II (Piece C Helper 1):
-- `hZ <= hF`, `2*hF <= s`, `hF + hZ <= 2*x + t` => `P1_B_edm_ok` unconditionally (ZERO TREV-IU).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceA2

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def sc_L (pr phF phZ pt ps px : PExpr) : PExpr :=
  6 * pr * phF + 2 * phZ * (pr + px) + 3 * (pt + phF) * (px + 2 * ps + pt) + 6 * px * pt
private def sc_R (pr phF phZ pt ps px pW pwG : PExpr) : PExpr :=
  6 * (pW * (phZ + pwG)) + 6 * (phZ * phZ) + 6 * px * ps + 3 * (pt + phF) * (3 * pr)

private def pc_hF : PExpr := pv 0 + pv 1
private def pc_s : PExpr := 2 * pc_hF + pv 2
private def pc_r : PExpr := pc_s + pc_hF + pv 0 + pv 3
private def pc_M : PExpr := pc_hF + pv 0 + pv 3

private theorem pc_p1B_0_lo : polyLe (normExpr (sc_L pc_r pc_hF (pv 0) (pc_hF + pv 0) pc_s 0)) (normExpr (sc_R pc_r pc_hF (pv 0) (pc_hF + pv 0) pc_s 0 (pv 3) (pv 4))) = true := rfl
private theorem pc_p1B_0_s : polyLe (normExpr (sc_L pc_r pc_hF (pv 0) pc_s pc_s 0)) (normExpr (sc_R pc_r pc_hF (pv 0) pc_s pc_s 0 (pv 3) (pv 4))) = true := rfl
private theorem pc_p1B_M_0 : polyLe (normExpr (sc_L pc_r pc_hF (pv 0) 0 pc_s pc_M)) (normExpr (sc_R pc_r pc_hF (pv 0) 0 pc_s pc_M (pv 3) (pv 4))) = true := rfl
private theorem pc_p1B_M_s : polyLe (normExpr (sc_L pc_r pc_hF (pv 0) pc_s pc_s pc_M)) (normExpr (sc_R pc_r pc_hF (pv 0) pc_s pc_s pc_M (pv 3) (pv 4))) = true := rfl

private def sc2_L (pr phF phZ pt ps p2x : PExpr) : PExpr :=
  12 * pr * phF + 2 * phZ * (2 * pr + p2x) + 3 * (pt + phF) * (p2x + 4 * ps + 2 * pt) + 6 * p2x * pt
private def sc2_R (pr phF phZ pt ps p2x pW pwG : PExpr) : PExpr :=
  12 * (pW * (phZ + pwG)) + 12 * (phZ * phZ) + 6 * p2x * ps + 6 * (pt + phF) * (3 * pr)

private def p1_hZ : PExpr := pv 0 + pv 1
private def p1_hF : PExpr := p1_hZ + pv 2
private def p1_s : PExpr := 2 * p1_hF + pv 3
private def p1_r : PExpr := p1_s + p1_hF + p1_hZ + pv 4
private theorem pc_2xt_c1 : polyLe (normExpr (sc2_L p1_r p1_hF p1_hZ (pv 0) p1_s (pv 0 + 2 * pv 1 + pv 2))) (normExpr (sc2_R p1_r p1_hF p1_hZ (pv 0) p1_s (pv 0 + 2 * pv 1 + pv 2) (pv 4) (pv 5))) = true := rfl

private def p2_hZ : PExpr := pv 0 + pv 1
private def p2_hF : PExpr := p2_hZ + pv 2
private def p2_s : PExpr := 2 * p2_hF + pv 3
private def p2_r : PExpr := p2_s + p2_hF + p2_hZ + pv 4
private theorem pc_2xt_c2 : polyLe (normExpr (sc2_L p2_r p2_hF p2_hZ (p2_hZ + pv 0) p2_s (pv 1 + pv 2))) (normExpr (sc2_R p2_r p2_hF p2_hZ (p2_hZ + pv 0) p2_s (pv 1 + pv 2) (pv 4) (pv 5))) = true := rfl

private def p3_hF : PExpr := pv 0 + (pv 1 + pv 2)
private def p3_s : PExpr := 2 * p3_hF + pv 3
private def p3_r : PExpr := p3_s + p3_hF + pv 0 + pv 4
private theorem pc_2xt_c3 : polyLe (normExpr (sc2_L p3_r p3_hF (pv 0) (2 * pv 0 + pv 1) p3_s (pv 2))) (normExpr (sc2_R p3_r p3_hF (pv 0) (2 * pv 0 + pv 1) p3_s (pv 2) (pv 4) (pv 5))) = true := rfl

/-- Helper 1: For `hZ <= hF`, `2*hF <= s`, `hF + hZ <= 2*x + t`, `P1_B_edm_ok` holds unconditionally (ZERO TREV-IU). -/
theorem pieceC_p1B_hZ_le_hF_2xt_hi
    (r s hF hZ W wG x t dtot def_t : Nat)
    (hr : r = s + hF + hZ + W) (hhZ : hZ <= hF) (hs2 : 2 * hF <= s)
    (ht_hi : t <= s) (hx : x + s <= r) (hbud : 3 * dtot + 3 * hZ <= r + x)
    (hdef : def_t <= hZ * dtot) (h2xt : hF + hZ <= 2 * x + t) :
    P1_B_edm_ok r s hF hZ W wG x t def_t := by
  apply p1B_edm_of_scaled hbud hdef
  have hhs : hF <= s := Nat.le_trans (by let e : Nat -> Nat | _ => hF; exact pexpr_le_of_norm e (pv 0) (2 * pv 0) rfl) hs2
  cases exists_add_of_le_p hhZ with
  | intro df hdf =>
    cases exists_add_of_le_p hs2 with
    | intro ds hds =>
      let M := hF + hZ + W
      have hxM : x <= M := le_of_add_le_add_right_p (c := s) (by
        rw [hr] at hx; dsimp only [M]; let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W
        have hM : (hF + hZ + W) + s = s + hF + hZ + W := pexpr_eq_of_norm e ((pv 1 + pv 2 + pv 3) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3) rfl
        rw [hM]; exact hx)
      let env : Nat -> Nat | 0 => hZ | 1 => df | 2 => ds | 3 => W | _ => wG
      have hM_t : ∀ (T : Nat), T <= s ->
          6 * r * hF + 2 * hZ * (r + M) + 3 * (T + hF) * (M + 2 * s + T) + 6 * M * T <=
          6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * M * s + 3 * (T + hF) * (3 * r) := fun T hTs => by
        have hMs : M + s <= r := by rw [hr]; dsimp only [M]; let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W; exact pexpr_le_of_norm e ((pv 1 + pv 2 + pv 3) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3) rfl
        apply p1B_scaled_concave_t hhs hMs (zero_le_p T) hTs
        · dsimp only [M]; rw [hr, ← hds, ← hdf]; exact pexpr_le_of_norm env _ _ pc_p1B_M_0
        · dsimp only [M]; rw [hr, ← hds, ← hdf]; exact pexpr_le_of_norm env _ _ pc_p1B_M_s
      cases Nat.le_total (hF + hZ) t with
      | inl ht_lo =>
          apply p1B_scaled_affine_x (zero_le_p x) hxM _ (hM_t t ht_hi)
          apply p1B_scaled_concave_t hhs (by rw [Nat.zero_add, hr]; let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W; exact pexpr_le_of_norm e (pv 0) (pv 0 + pv 1 + pv 2 + pv 3) rfl) ht_lo ht_hi
          · rw [hr, ← hds, ← hdf]; exact pexpr_le_of_norm env _ _ pc_p1B_0_lo
          · rw [hr, ← hds, ← hdf]; exact pexpr_le_of_norm env _ _ pc_p1B_0_s
      | inr ht_le =>
          cases exists_add_of_le_p ht_le with
          | intro dt hdt =>
              have hdt2x : dt <= 2 * x := le_of_add_le_add_right_p (c := t) (by rw [Nat.add_comm dt t, hdt]; exact h2xt)
              have h2xM : 2 * x <= 2 * M := mul_le_mul_left_p 2 hxM
              have h2x_aff : 12 * r * hF + 2 * hZ * (2 * r + 2 * x) + 3 * (t + hF) * (2 * x + 4 * s + 2 * t) + 6 * (2 * x) * t <=
                             12 * (W * (hZ + wG)) + 12 * (hZ * hZ) + 6 * (2 * x) * s + 6 * (t + hF) * (3 * r) := by
                have h2M : 12 * r * hF + 2 * hZ * (2 * r + 2 * M) + 3 * (t + hF) * (2 * M + 4 * s + 2 * t) + 6 * (2 * M) * t <=
                           12 * (W * (hZ + wG)) + 12 * (hZ * hZ) + 6 * (2 * M) * s + 6 * (t + hF) * (3 * r) := by
                  have hmul := mul_le_mul_left_p 2 (hM_t t ht_hi)
                  let e : Nat -> Nat | 0 => r | 1 => hF | 2 => hZ | 3 => M | 4 => t | 5 => s | _ => W * (hZ + wG)
                  have hL : 12 * r * hF + 2 * hZ * (2 * r + 2 * M) + 3 * (t + hF) * (2 * M + 4 * s + 2 * t) + 6 * (2 * M) * t =
                            2 * (6 * r * hF + 2 * hZ * (r + M) + 3 * (t + hF) * (M + 2 * s + t) + 6 * M * t) :=
                    pexpr_eq_of_norm e (12 * pv 0 * pv 1 + 2 * pv 2 * (2 * pv 0 + 2 * pv 3) + 3 * (pv 4 + pv 1) * (2 * pv 3 + 4 * pv 5 + 2 * pv 4) + 6 * (2 * pv 3) * pv 4)
                      (2 * (6 * pv 0 * pv 1 + 2 * pv 2 * (pv 0 + pv 3) + 3 * (pv 4 + pv 1) * (pv 3 + 2 * pv 5 + pv 4) + 6 * pv 3 * pv 4)) rfl
                  have hR : 12 * (W * (hZ + wG)) + 12 * (hZ * hZ) + 6 * (2 * M) * s + 6 * (t + hF) * (3 * r) =
                            2 * (6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * M * s + 3 * (t + hF) * (3 * r)) :=
                    pexpr_eq_of_norm e (12 * pv 6 + 12 * (pv 2 * pv 2) + 6 * (2 * pv 3) * pv 5 + 6 * (pv 4 + pv 1) * (3 * pv 0))
                      (2 * (6 * pv 6 + 6 * (pv 2 * pv 2) + 6 * pv 3 * pv 5 + 3 * (pv 4 + pv 1) * (3 * pv 0))) rfl
                  rw [hL, hR]; exact hmul
                have h2dt : 12 * r * hF + 2 * hZ * (2 * r + dt) + 3 * (t + hF) * (dt + 4 * s + 2 * t) + 6 * dt * t <=
                            12 * (W * (hZ + wG)) + 12 * (hZ * hZ) + 6 * dt * s + 6 * (t + hF) * (3 * r) := by
                  cases Nat.le_total t hZ with
                  | inl hthZ =>
                      cases exists_add_of_le_p hthZ with
                      | intro r1 hr1 =>
                          have hdt_eq : dt = t + 2 * r1 + df := by
                            apply add_left_cancel_p (c := t)
                            rw [hdt, ← hdf, ← hr1]; let e : Nat -> Nat | 0 => t | 1 => r1 | _ => df
                            exact pexpr_eq_of_norm e (((pv 0 + pv 1) + pv 2) + (pv 0 + pv 1)) (pv 0 + (pv 0 + 2 * pv 1 + pv 2)) rfl
                          let e1 : Nat -> Nat | 0 => t | 1 => r1 | 2 => df | 3 => ds | 4 => W | _ => wG
                          rw [hr, ← hds, hdt_eq, ← hdf, ← hr1]; exact pexpr_le_of_norm e1 _ _ pc_2xt_c1
                  | inr hhZt =>
                      cases Nat.le_total t (2 * hZ) with
                      | inl ht2hZ =>
                          cases exists_add_of_le_p hhZt with
                          | intro r1 hr1 =>
                              have hr1hZ : r1 <= hZ := le_of_add_le_add_left_p (c := hZ) (by rw [hr1, ← Nat.two_mul]; exact ht2hZ)
                              cases exists_add_of_le_p hr1hZ with
                              | intro r2 hr2 =>
                                  have hdt_eq : dt = r2 + df := by
                                    apply add_left_cancel_p (c := t)
                                    rw [hdt, ← hdf, ← hr1, ← hr2]; let e : Nat -> Nat | 0 => r1 | 1 => r2 | _ => df
                                    exact pexpr_eq_of_norm e (((pv 0 + pv 1) + pv 2) + (pv 0 + pv 1)) (((pv 0 + pv 1) + pv 0) + (pv 1 + pv 2)) rfl
                                  let e2 : Nat -> Nat | 0 => r1 | 1 => r2 | 2 => df | 3 => ds | 4 => W | _ => wG
                                  rw [hr, ← hds, hdt_eq, ← hr1, ← hdf, ← hr2]; exact pexpr_le_of_norm e2 _ _ pc_2xt_c2
                      | inr h2hZt =>
                          cases exists_add_of_le_p h2hZt with
                          | intro r1 hr1 =>
                              have hdf_eq : r1 + dt = df := by
                                apply add_left_cancel_p (c := 2 * hZ)
                                have hL : 2 * hZ + (r1 + dt) = t + dt := by rw [← Nat.add_assoc, hr1]
                                have hR : 2 * hZ + df = hF + hZ := by rw [← hdf]; let e : Nat -> Nat | 0 => hZ | _ => df; exact pexpr_eq_of_norm e (2 * pv 0 + pv 1) ((pv 0 + pv 1) + pv 0) rfl
                                rw [hL, hR]; exact hdt
                              let e3 : Nat -> Nat | 0 => hZ | 1 => r1 | 2 => dt | 3 => ds | 4 => W | _ => wG
                              rw [hr, ← hds, ← hr1, ← hdf, ← hdf_eq]; exact pexpr_le_of_norm e3 _ _ pc_2xt_c3
                have hconv : ∀ (u : Nat),
                    (12 * r * hF + 2 * hZ * (2 * r + u) + 3 * (t + hF) * (u + 4 * s + 2 * t) + 6 * u * t =
                     (12 * r * hF + 4 * hZ * r + 3 * (t + hF) * (4 * s + 2 * t)) + (2 * hZ + 3 * (t + hF) + 6 * t) * u) ∧
                    (12 * (W * (hZ + wG)) + 12 * (hZ * hZ) + 6 * u * s + 6 * (t + hF) * (3 * r) =
                     (12 * (W * (hZ + wG)) + 12 * (hZ * hZ) + 6 * (t + hF) * (3 * r)) + (6 * s) * u) := fun u =>
                  ⟨by let e : Nat -> Nat | 0 => r | 1 => hF | 2 => hZ | 3 => t | 4 => s | _ => u
                      exact pexpr_eq_of_norm e (12 * pv 0 * pv 1 + 2 * pv 2 * (2 * pv 0 + pv 5) + 3 * (pv 3 + pv 1) * (pv 5 + 4 * pv 4 + 2 * pv 3) + 6 * pv 5 * pv 3)
                        ((12 * pv 0 * pv 1 + 4 * pv 2 * pv 0 + 3 * (pv 3 + pv 1) * (4 * pv 4 + 2 * pv 3)) + (2 * pv 2 + 3 * (pv 3 + pv 1) + 6 * pv 3) * pv 5) rfl,
                   by let e : Nat -> Nat | 0 => W * (hZ + wG) | 1 => hZ | 2 => s | 3 => t + hF | 4 => r | _ => u
                      exact pexpr_eq_of_norm e (12 * pv 0 + 12 * (pv 1 * pv 1) + 6 * pv 5 * pv 2 + 6 * pv 3 * (3 * pv 4))
                        ((12 * pv 0 + 12 * (pv 1 * pv 1) + 6 * pv 3 * (3 * pv 4)) + (6 * pv 2) * pv 5) rfl⟩
                cases exists_add_of_le_p hdt2x with
                | intro d1 hd1 =>
                  cases exists_add_of_le_p h2xM with
                  | intro d2 hd2 =>
                    rw [(hconv dt).1, (hconv dt).2] at h2dt
                    rw [(hconv (2 * M)).1, (hconv (2 * M)).2] at h2M
                    rw [(hconv (2 * x)).1, (hconv (2 * x)).2]
                    have hsum : 2 * M = dt + (d1 + d2) := by rw [← hd2, ← hd1, Nat.add_assoc]
                    rw [hsum] at h2M; rw [← hd1]
                    have hA : ∀ (v : Nat), (12 * r * hF + 4 * hZ * r + 3 * (t + hF) * (4 * s + 2 * t)) + (2 * hZ + 3 * (t + hF) + 6 * t) * (dt + v) =
                        ((12 * r * hF + 4 * hZ * r + 3 * (t + hF) * (4 * s + 2 * t)) + (2 * hZ + 3 * (t + hF) + 6 * t) * dt) + (2 * hZ + 3 * (t + hF) + 6 * t) * v := fun v => by
                      let e : Nat -> Nat | 0 => 12 * r * hF + 4 * hZ * r + 3 * (t + hF) * (4 * s + 2 * t) | 1 => 2 * hZ + 3 * (t + hF) + 6 * t | 2 => dt | _ => v
                      exact pexpr_eq_of_norm e (pv 0 + pv 1 * (pv 2 + pv 3)) ((pv 0 + pv 1 * pv 2) + pv 1 * pv 3) rfl
                    have hB : ∀ (v : Nat), (12 * (W * (hZ + wG)) + 12 * (hZ * hZ) + 6 * (t + hF) * (3 * r)) + (6 * s) * (dt + v) =
                        ((12 * (W * (hZ + wG)) + 12 * (hZ * hZ) + 6 * (t + hF) * (3 * r)) + (6 * s) * dt) + (6 * s) * v := fun v => by
                      let e : Nat -> Nat | 0 => 12 * (W * (hZ + wG)) + 12 * (hZ * hZ) + 6 * (t + hF) * (3 * r) | 1 => 6 * s | 2 => dt | _ => v
                      exact pexpr_eq_of_norm e (pv 0 + pv 1 * (pv 2 + pv 3)) ((pv 0 + pv 1 * pv 2) + pv 1 * pv 3) rfl
                    rw [hA (d1 + d2), hB (d1 + d2)] at h2M; rw [hA d1, hB d1]
                    exact affine_le_of_endpoints_p (le_add_right_p d1 d2) h2dt h2M
              apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1))
              let e : Nat -> Nat | 0 => r | 1 => hF | 2 => hZ | 3 => x | 4 => t | 5 => s | _ => W * (hZ + wG)
              have hL : 2 * (6 * r * hF + 2 * hZ * (r + x) + 3 * (t + hF) * (x + 2 * s + t) + 6 * x * t) =
                        12 * r * hF + 2 * hZ * (2 * r + 2 * x) + 3 * (t + hF) * (2 * x + 4 * s + 2 * t) + 6 * (2 * x) * t :=
                pexpr_eq_of_norm e (2 * (6 * pv 0 * pv 1 + 2 * pv 2 * (pv 0 + pv 3) + 3 * (pv 4 + pv 1) * (pv 3 + 2 * pv 5 + pv 4) + 6 * pv 3 * pv 4))
                  (12 * pv 0 * pv 1 + 2 * pv 2 * (2 * pv 0 + 2 * pv 3) + 3 * (pv 4 + pv 1) * (2 * pv 3 + 4 * pv 5 + 2 * pv 4) + 6 * (2 * pv 3) * pv 4) rfl
              have hR : 2 * (6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 3 * (t + hF) * (3 * r)) =
                        12 * (W * (hZ + wG)) + 12 * (hZ * hZ) + 6 * (2 * x) * s + 6 * (t + hF) * (3 * r) :=
                pexpr_eq_of_norm e (2 * (6 * pv 6 + 6 * (pv 2 * pv 2) + 6 * pv 3 * pv 5 + 3 * (pv 4 + pv 1) * (3 * pv 0)))
                  (12 * pv 6 + 12 * (pv 2 * pv 2) + 6 * (2 * pv 3) * pv 5 + 6 * (pv 4 + pv 1) * (3 * pv 0)) rfl
              rw [hL, hR]; exact h2x_aff

end TrevIuEffectiveQuarterTower
