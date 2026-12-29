-- All-w_2 TREV-IU Closure (Section 3) Pillar I (Theorems 3-4):
-- Universal All-w_2 (`w_2 >= 0`) TREV-IU-Free Boundary Closures:
--   Theorem 3 (Piece 0a): `hF + hZ <= t <= s => P1_B_edm_ok`
--   Theorem 4 (Piece 0b): `2*s <= 3*t + hF ∧ t <= s => P1_B_edm_ok`.
import TrevIuEffectiveQuarterTower.AllW2Formulas

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

namespace Internal

theorem p1B_scaled_affine_x {r s hF hZ W wG x x_lo x_hi t : Nat}
    (hlo : x_lo <= x) (hhi : x <= x_hi)
    (h0 : 6 * r * hF + 2 * hZ * (r + x_lo) + 3 * (t + hF) * (x_lo + 2 * s + t) + 6 * x_lo * t <=
          6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x_lo * s + 3 * (t + hF) * (3 * r))
    (h1 : 6 * r * hF + 2 * hZ * (r + x_hi) + 3 * (t + hF) * (x_hi + 2 * s + t) + 6 * x_hi * t <=
          6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x_hi * s + 3 * (t + hF) * (3 * r)) :
    6 * r * hF + 2 * hZ * (r + x) + 3 * (t + hF) * (x + 2 * s + t) + 6 * x * t <=
    6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 3 * (t + hF) * (3 * r) := by
  cases exists_add_of_le_p hlo with
  | intro dx hdx =>
      cases exists_add_of_le_p hhi with
      | intro dhi hdhi =>
          let A0 := 6 * r * hF + 2 * hZ * (r + x_lo) + 3 * (t + hF) * (x_lo + 2 * s + t) + 6 * x_lo * t
          let B0 := 6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x_lo * s + 3 * (t + hF) * (3 * r)
          let a1 := 2 * hZ + 3 * (t + hF) + 6 * t
          let b1 := 6 * s
          have hxhi_eq : x_hi = x_lo + (dx + dhi) := by rw [← hdhi, ← hdx, Nat.add_assoc]
          have hL_f : ∀ (u : Nat), 6 * r * hF + 2 * hZ * (r + (x_lo + u)) + 3 * (t + hF) * ((x_lo + u) + 2 * s + t) + 6 * (x_lo + u) * t = A0 + a1 * u := fun u => by
            let e : Nat -> Nat | 0 => r | 1 => hF | 2 => hZ | 3 => t | 4 => s | 5 => x_lo | _ => u
            exact pexpr_eq_of_norm e
              (6 * pv 0 * pv 1 + 2 * pv 2 * (pv 0 + (pv 5 + pv 6)) + 3 * (pv 3 + pv 1) * ((pv 5 + pv 6) + 2 * pv 4 + pv 3) + 6 * (pv 5 + pv 6) * pv 3)
              ((6 * pv 0 * pv 1 + 2 * pv 2 * (pv 0 + pv 5) + 3 * (pv 3 + pv 1) * (pv 5 + 2 * pv 4 + pv 3) + 6 * pv 5 * pv 3) + (2 * pv 2 + 3 * (pv 3 + pv 1) + 6 * pv 3) * pv 6) rfl
          have hR_f : ∀ (u : Nat), 6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * (x_lo + u) * s + 3 * (t + hF) * (3 * r) = B0 + b1 * u := fun u => by
            let e : Nat -> Nat | 0 => 6 * (W * (hZ + wG)) + 6 * (hZ * hZ) | 1 => x_lo | 2 => u | 3 => s | _ => 3 * (t + hF) * (3 * r)
            exact pexpr_eq_of_norm e (pv 0 + 6 * (pv 1 + pv 2) * pv 3 + pv 4) ((pv 0 + 6 * pv 1 * pv 3 + pv 4) + (6 * pv 3) * pv 2) rfl
          rw [hxhi_eq, hL_f (dx + dhi), hR_f (dx + dhi)] at h1
          rw [← hdx, hL_f dx, hR_f dx]
          exact affine_le_of_endpoints_p (le_add_right_p dx dhi) h0 h1

def p1B_lhs_e (ps pr phF phZ pt px : PExpr) : PExpr :=
  6 * pr * phF + 2 * phZ * (pr + px) + 3 * (pt + phF) * (px + 2 * ps + pt) + 6 * px * pt

def p1B_rhs_e (ps pr phF phZ pW pwG pt px : PExpr) : PExpr :=
  6 * (pW * (phZ + pwG)) + 6 * (phZ * phZ) + 6 * px * ps + 3 * (pt + phF) * (3 * pr)

theorem p1B_homog_scale (k r s hF hZ W wG x t : Nat) (hk : 1 <= k)
    (hsc : 6 * (k * r) * (k * hF) + 2 * (k * hZ) * (k * r + k * x) + 3 * (k * t + k * hF) * (k * x + 2 * (k * s) + k * t) + 6 * (k * x) * (k * t) <=
           6 * ((k * W) * (k * hZ + k * wG)) + 6 * ((k * hZ) * (k * hZ)) + 6 * (k * x) * (k * s) + 3 * (k * t + k * hF) * (3 * (k * r))) :
    6 * r * hF + 2 * hZ * (r + x) + 3 * (t + hF) * (x + 2 * s + t) + 6 * x * t <=
    6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 3 * (t + hF) * (3 * r) := by
  have hkk : 1 <= k * k := by
    have h1 := mul_le_mul_p hk hk; rw [Nat.one_mul] at h1; exact h1
  have hL : (k * k) * (6 * r * hF + 2 * hZ * (r + x) + 3 * (t + hF) * (x + 2 * s + t) + 6 * x * t) =
            6 * (k * r) * (k * hF) + 2 * (k * hZ) * (k * r + k * x) + 3 * (k * t + k * hF) * (k * x + 2 * (k * s) + k * t) + 6 * (k * x) * (k * t) := by
    let e : Nat -> Nat | 0 => k | 1 => r | 2 => hF | 3 => hZ | 4 => x | 5 => t | _ => s
    exact pexpr_eq_of_norm e ((pv 0 * pv 0) * (6 * pv 1 * pv 2 + 2 * pv 3 * (pv 1 + pv 4) + 3 * (pv 5 + pv 2) * (pv 4 + 2 * pv 6 + pv 5) + 6 * pv 4 * pv 5))
      (6 * (pv 0 * pv 1) * (pv 0 * pv 2) + 2 * (pv 0 * pv 3) * (pv 0 * pv 1 + pv 0 * pv 4) + 3 * (pv 0 * pv 5 + pv 0 * pv 2) * (pv 0 * pv 4 + 2 * (pv 0 * pv 6) + pv 0 * pv 5) + 6 * (pv 0 * pv 4) * (pv 0 * pv 5)) rfl
  have hR : (k * k) * (6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 3 * (t + hF) * (3 * r)) =
            6 * ((k * W) * (k * hZ + k * wG)) + 6 * ((k * hZ) * (k * hZ)) + 6 * (k * x) * (k * s) + 3 * (k * t + k * hF) * (3 * (k * r)) := by
    let e : Nat -> Nat | 0 => k | 1 => W | 2 => hZ | 3 => wG | 4 => x | 5 => s | 6 => t | 7 => hF | _ => r
    exact pexpr_eq_of_norm e ((pv 0 * pv 0) * (6 * (pv 1 * (pv 2 + pv 3)) + 6 * (pv 2 * pv 2) + 6 * pv 4 * pv 5 + 3 * (pv 6 + pv 7) * (3 * pv 8)))
      (6 * ((pv 0 * pv 1) * (pv 0 * pv 2 + pv 0 * pv 3)) + 6 * ((pv 0 * pv 2) * (pv 0 * pv 2)) + 6 * (pv 0 * pv 4) * (pv 0 * pv 5) + 3 * (pv 0 * pv 6 + pv 0 * pv 7) * (3 * (pv 0 * pv 8))) rfl
  exact le_of_mul_le_mul_left_p hkk (by rw [hL, hR]; exact hsc)

end Internal

private def p0a_pair (pt px : PExpr) : PExpr × PExpr :=
  let ps := pv 0 + pv 1 + pv 2; let pr := ps + pv 0 + pv 1 + pv 3
  (p1B_lhs_e ps pr (pv 0) (pv 1) pt px, p1B_rhs_e ps pr (pv 0) (pv 1) (pv 3) (pv 4) pt px)

private theorem p0a_c1 : polyLe (normExpr (p0a_pair (pv 0 + pv 1) 0).1) (normExpr (p0a_pair (pv 0 + pv 1) 0).2) = true := rfl
private theorem p0a_c2 : polyLe (normExpr (p0a_pair (pv 0 + pv 1) (pv 0 + pv 1 + pv 3)).1) (normExpr (p0a_pair (pv 0 + pv 1) (pv 0 + pv 1 + pv 3)).2) = true := rfl
private theorem p0a_c3 : polyLe (normExpr (p0a_pair (pv 0 + pv 1 + pv 2) 0).1) (normExpr (p0a_pair (pv 0 + pv 1 + pv 2) 0).2) = true := rfl
private theorem p0a_c4 : polyLe (normExpr (p0a_pair (pv 0 + pv 1 + pv 2) (pv 0 + pv 1 + pv 3)).1) (normExpr (p0a_pair (pv 0 + pv 1 + pv 2) (pv 0 + pv 1 + pv 3)).2) = true := rfl

/-- Theorem 3 (Piece 0a: Universal All-w_2 `t >= hF + hZ` Closure): `P1_B_edm_ok` unconditionally. -/
theorem all_w2_piece0a_t_ge_hF_plus_hZ
    (r s hF hZ W wG x t dtot def_t : Nat)
    (hr : r = s + hF + hZ + W) (ht_lo : hF + hZ <= t) (ht_hi : t <= s)
    (hx : x + s <= r) (hbud : 3 * dtot + 3 * hZ <= r + x) (hdef : def_t <= hZ * dtot) :
    P1_B_edm_ok r s hF hZ W wG x t def_t := by
  apply p1B_edm_of_scaled hbud hdef
  have hs_ge : hF + hZ <= s := Nat.le_trans ht_lo ht_hi
  cases exists_add_of_le_p hs_ge with
  | intro ds hds =>
      let M := hF + hZ + W
      have hxM : x <= M := le_of_add_le_add_right_p (c := s) (by
        rw [hr] at hx; let e0 : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W
        have hM : M + s = s + hF + hZ + W := pexpr_eq_of_norm e0 ((pv 1 + pv 2 + pv 3) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3) rfl
        rw [hM]; exact hx)
      let env : Nat -> Nat | 0 => hF | 1 => hZ | 2 => ds | 3 => W | _ => wG
      have hhs : hF <= s := Nat.le_trans (le_add_right_p hF hZ) hs_ge
      apply p1B_scaled_concave_t hhs hx ht_lo ht_hi
      · apply p1B_scaled_affine_x (zero_le_p x) hxM
        · rw [hr, ← hds]; exact pexpr_le_of_norm env (p0a_pair (pv 0 + pv 1) 0).1 (p0a_pair (pv 0 + pv 1) 0).2 p0a_c1
        · dsimp only [M]; rw [hr, ← hds]; exact pexpr_le_of_norm env (p0a_pair (pv 0 + pv 1) (pv 0 + pv 1 + pv 3)).1 (p0a_pair (pv 0 + pv 1) (pv 0 + pv 1 + pv 3)).2 p0a_c2
      · apply p1B_scaled_affine_x (zero_le_p x) hxM
        · rw [hr, ← hds]; exact pexpr_le_of_norm env (p0a_pair (pv 0 + pv 1 + pv 2) 0).1 (p0a_pair (pv 0 + pv 1 + pv 2) 0).2 p0a_c3
        · dsimp only [M]; rw [hr, ← hds]; exact pexpr_le_of_norm env (p0a_pair (pv 0 + pv 1 + pv 2) (pv 0 + pv 1 + pv 3)).1 (p0a_pair (pv 0 + pv 1 + pv 2) (pv 0 + pv 1 + pv 3)).2 p0a_c4

private def p0b_pair (pt px : PExpr) : PExpr × PExpr :=
  let ps3 := 3 * (pv 0 + pv 1); let pr3 := ps3 + 3 * pv 0 + 3 * pv 2 + 3 * pv 3
  (p1B_lhs_e ps3 pr3 (3 * pv 0) (3 * pv 2) pt px, p1B_rhs_e ps3 pr3 (3 * pv 0) (3 * pv 2) (3 * pv 3) (3 * pv 4) pt px)

private theorem p0b_c1 : polyLe (normExpr (p0b_pair (pv 0 + 2 * pv 1) 0).1) (normExpr (p0b_pair (pv 0 + 2 * pv 1) 0).2) = true := rfl
private theorem p0b_c2 : polyLe (normExpr (p0b_pair (pv 0 + 2 * pv 1) (3 * pv 0 + 3 * pv 2 + 3 * pv 3)).1) (normExpr (p0b_pair (pv 0 + 2 * pv 1) (3 * pv 0 + 3 * pv 2 + 3 * pv 3)).2) = true := rfl
private theorem p0b_c3 : polyLe (normExpr (p0b_pair (3 * (pv 0 + pv 1)) 0).1) (normExpr (p0b_pair (3 * (pv 0 + pv 1)) 0).2) = true := rfl
private theorem p0b_c4 : polyLe (normExpr (p0b_pair (3 * (pv 0 + pv 1)) (3 * pv 0 + 3 * pv 2 + 3 * pv 3)).1) (normExpr (p0b_pair (3 * (pv 0 + pv 1)) (3 * pv 0 + 3 * pv 2 + 3 * pv 3)).2) = true := rfl

/-- Theorem 4 (Piece 0b: Universal All-w_2 `2*s <= 3*t + hF` Closure): `P1_B_edm_ok` unconditionally. -/
theorem all_w2_piece0b_3t_ge_2s_minus_hF
    (r s hF hZ W wG x t dtot def_t : Nat)
    (hr : r = s + hF + hZ + W) (hhs : hF <= s) (h3t : 2 * s <= 3 * t + hF) (ht_hi : t <= s)
    (hx : x + s <= r) (hbud : 3 * dtot + 3 * hZ <= r + x) (hdef : def_t <= hZ * dtot) :
    P1_B_edm_ok r s hF hZ W wG x t def_t := by
  apply p1B_edm_of_scaled hbud hdef
  apply p1B_homog_scale 3 r s hF hZ W wG x t (succ_le_succ_p (zero_le_p 2))
  cases exists_add_of_le_p hhs with
  | intro ds hds =>
      have hr3 : 3 * r = 3 * s + 3 * hF + 3 * hZ + 3 * W := by
        rw [hr]; let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | _ => W
        exact pexpr_eq_of_norm e (3 * (pv 0 + pv 1 + pv 2 + pv 3)) (3 * pv 0 + 3 * pv 1 + 3 * pv 2 + 3 * pv 3) rfl
      have ht3_lo : hF + 2 * ds <= 3 * t := by
        have h1 : (hF + 2 * ds) + hF = 2 * s := by
          rw [← hds]; let e : Nat -> Nat | 0 => hF | _ => ds
          exact pexpr_eq_of_norm e ((pv 0 + 2 * pv 1) + pv 0) (2 * (pv 0 + pv 1)) rfl
        exact le_of_add_le_add_right_p (c := hF) (by rw [h1]; exact h3t)
      let M3 := 3 * hF + 3 * hZ + 3 * W
      have hx3 : 3 * x + 3 * s <= 3 * r := by rw [← Nat.left_distrib]; exact mul_le_mul_left_p 3 hx
      have hxM3 : 3 * x <= M3 := le_of_add_le_add_right_p (c := 3 * s) (by
        rw [hr3] at hx3; let e0 : Nat -> Nat | 0 => 3 * s | 1 => 3 * hF | 2 => 3 * hZ | _ => 3 * W
        have hM : M3 + 3 * s = 3 * s + 3 * hF + 3 * hZ + 3 * W := pexpr_eq_of_norm e0 ((pv 1 + pv 2 + pv 3) + pv 0) (pv 0 + pv 1 + pv 2 + pv 3) rfl
        rw [hM]; exact hx3)
      let env : Nat -> Nat | 0 => hF | 1 => ds | 2 => hZ | 3 => W | _ => wG
      apply p1B_scaled_concave_t (mul_le_mul_left_p 3 hhs) hx3 ht3_lo (mul_le_mul_left_p 3 ht_hi)
      · apply p1B_scaled_affine_x (zero_le_p (3 * x)) hxM3
        · rw [hr3, ← hds]; exact pexpr_le_of_norm env (p0b_pair (pv 0 + 2 * pv 1) 0).1 (p0b_pair (pv 0 + 2 * pv 1) 0).2 p0b_c1
        · dsimp only [M3]; rw [hr3, ← hds]; exact pexpr_le_of_norm env (p0b_pair (pv 0 + 2 * pv 1) (3 * pv 0 + 3 * pv 2 + 3 * pv 3)).1 (p0b_pair (pv 0 + 2 * pv 1) (3 * pv 0 + 3 * pv 2 + 3 * pv 3)).2 p0b_c2
      · apply p1B_scaled_affine_x (zero_le_p (3 * x)) hxM3
        · rw [hr3, ← hds]; exact pexpr_le_of_norm env (p0b_pair (3 * (pv 0 + pv 1)) 0).1 (p0b_pair (3 * (pv 0 + pv 1)) 0).2 p0b_c3
        · dsimp only [M3]; rw [hr3, ← hds]; exact pexpr_le_of_norm env (p0b_pair (3 * (pv 0 + pv 1)) (3 * pv 0 + 3 * pv 2 + 3 * pv 3)).1 (p0b_pair (3 * (pv 0 + pv 1)) (3 * pv 0 + 3 * pv 2 + 3 * pv 3)).2 p0b_c4

end TrevIuEffectiveQuarterTower
