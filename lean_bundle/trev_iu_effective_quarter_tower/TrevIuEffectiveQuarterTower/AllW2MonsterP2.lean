-- All-w_2 TREV-IU Closure (Section 3) Pillar III (Theorems 12-13):
-- Piece D Foundation: Top-of-Piece-D `P3_b` Guard + Complement Magic Inequalities,
-- Case 2 3-Line `dg*dB + 3*YZ^2 <= Delta3*YZ` & Unified D1/D2 `AY+dB` Bounds,
-- Monster `P2_bc_ed` Side 1 Closure, and `P2_bb` Side 2 Case I Closure (ALL `w_2 >= 0`).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2PieceC

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Universal Top-of-Piece-D `P3_b_ok` Guard (kills Witness D and ALL extreme `hZ/hF` points in 2 lines!). -/
theorem pieceD_p3b_guard
    (s hF hZ W wG x u w2 dtot H : Nat)
    (hHs : H <= s) (hp3b : 2 * hF * (dtot + w2) <= hZ * hZ) :
    P3_b_ok s hF hZ W wG x u w2 dtot H := by
  unfold P3_b_ok
  have h1 : 2 * H * x <= 2 * s * x := mul_le_mul_right_p (mul_le_mul_left_p 2 hHs) x
  have h2 := add_le_add_p h1 hp3b
  let e : Nat -> Nat | 0 => 2 * s * x | 1 => hZ * hZ | 2 => 2 * (W * (hZ + wG)) | 3 => 2 * H * u | _ => 2 * hF * W
  exact Nat.le_trans h2 (pexpr_le_of_norm e (pv 0 + pv 1) (pv 2 + pv 0 + pv 3 + pv 1 + pv 4) rfl)

/-- Complement Magic Inequality for D1: `hZ^2 <= 2*hF*(dtot + w2)` + `D1 Case II` => `dy * hZ^2 <= 4 * hF * YZ * w2`. -/
theorem pieceD_p3b_compl_D1
    {hF hZ YZ dy dtot w2 : Nat}
    (hYZ : hF + dy = YZ) (hcompl : hZ * hZ <= 2 * hF * (dtot + w2))
    (hcII : dy * dtot <= (YZ + hF) * w2) :
    dy * (hZ * hZ) <= 4 * hF * YZ * w2 := by
  have h1 := mul_le_mul_left_p dy hcompl
  have h2 : dy * (2 * hF * (dtot + w2)) = 2 * hF * (dy * dtot) + 2 * hF * (dy * w2) := by
    let e : Nat -> Nat | 0 => dy | 1 => hF | 2 => dtot | _ => w2
    exact pexpr_eq_of_norm e (pv 0 * (2 * pv 1 * (pv 2 + pv 3))) (2 * pv 1 * (pv 0 * pv 2) + 2 * pv 1 * (pv 0 * pv 3)) rfl
  rw [h2] at h1
  refine Nat.le_trans h1 (Nat.le_trans (add_le_add_right_p (mul_le_mul_left_p (2 * hF) hcII) _) ?_)
  rw [← hYZ]; let e : Nat -> Nat | 0 => hF | 1 => dy | _ => w2
  exact pexpr_le_of_norm e (2 * pv 0 * (((pv 0 + pv 1) + pv 0) * pv 2) + 2 * pv 0 * (pv 1 * pv 2)) (4 * pv 0 * (pv 0 + pv 1) * pv 2) rfl

/-- Complement Magic Inequality for D2: `hZ^2 <= 2*hF*(dtot + w2)` + `D2 Case II` =>
    `dy * hZ^2 + 2 * hF * YZ * dB <= 4 * hF * YZ * w2 + 2 * hF * YZ * hZ`. -/
theorem pieceD_p3b_compl_D2
    {hF hZ YZ dy dtot w2 dB : Nat}
    (hYZ : hF + dy = YZ) (hcompl : hZ * hZ <= 2 * hF * (dtot + w2))
    (hcII : dy * dtot + YZ * dB <= (YZ + hF) * w2 + YZ * hZ) :
    dy * (hZ * hZ) + 2 * hF * YZ * dB <= 4 * hF * YZ * w2 + 2 * hF * YZ * hZ := by
  have h1 := add_le_add_right_p (mul_le_mul_left_p dy hcompl) (2 * hF * YZ * dB)
  have hL : dy * (2 * hF * (dtot + w2)) + 2 * hF * YZ * dB = 2 * hF * (dy * dtot + YZ * dB) + 2 * hF * (dy * w2) := by
    let e : Nat -> Nat | 0 => dy | 1 => hF | 2 => dtot | 3 => w2 | 4 => YZ | _ => dB
    exact pexpr_eq_of_norm e (pv 0 * (2 * pv 1 * (pv 2 + pv 3)) + 2 * pv 1 * pv 4 * pv 5) (2 * pv 1 * (pv 0 * pv 2 + pv 4 * pv 5) + 2 * pv 1 * (pv 0 * pv 3)) rfl
  rw [hL] at h1
  refine Nat.le_trans h1 (Nat.le_trans (add_le_add_right_p (mul_le_mul_left_p (2 * hF) hcII) _) ?_)
  rw [← hYZ]; let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => w2 | _ => hZ
  exact pexpr_le_of_norm e (2 * pv 0 * (((pv 0 + pv 1) + pv 0) * pv 2 + (pv 0 + pv 1) * pv 3) + 2 * pv 0 * (pv 1 * pv 2))
    (4 * pv 0 * (pv 0 + pv 1) * pv 2 + 2 * pv 0 * (pv 0 + pv 1) * pv 3) rfl

/-- Exact 3-line Case 2 Master Inequality:
    (1) For ALL Case 2 (`1 <= hZ`, `YZ + dg = hZ`): `dg * dB + 3 * YZ * YZ <= Delta3 * YZ`.
    (2) When ALSO `2 * YZ <= hZ` (D1 Case 2): `YZ * AY + dg * dB + 3 * YZ * YZ <= Delta3 * YZ`. -/
theorem case2_dg_dB_master
    {hZ Delta3 YZ dg AY dB : Nat}
    (hhZ : 1 <= hZ) (hdg : YZ + dg = hZ)
    (hsq : hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ)
    (hsum : hZ * (AY + dB) <= (Delta3 + hZ) * YZ) :
    (dg * dB + 3 * YZ * YZ <= Delta3 * YZ) ∧
    (2 * YZ <= hZ -> YZ * AY + dg * dB + 3 * YZ * YZ <= Delta3 * YZ) := by
  have hstep : ∀ (X : Nat), X <= dg * (AY + dB) -> X + 3 * YZ * YZ <= Delta3 * YZ := fun X hX => by
    apply le_of_mul_le_mul_left_p hhZ
    have h1 : hZ * (X + 3 * YZ * YZ) <= dg * (hZ * (AY + dB)) + 3 * hZ * YZ * YZ := by
      have hA := add_le_add_right_p (mul_le_mul_left_p hZ hX) (hZ * (3 * YZ * YZ))
      let e : Nat -> Nat | 0 => hZ | 1 => X | 2 => YZ | 3 => dg | _ => AY + dB
      have hL : hZ * (X + 3 * YZ * YZ) = hZ * X + hZ * (3 * YZ * YZ) := Nat.left_distrib _ _ _
      have hR : hZ * (dg * (AY + dB)) + hZ * (3 * YZ * YZ) = dg * (hZ * (AY + dB)) + 3 * hZ * YZ * YZ :=
        pexpr_eq_of_norm e (pv 0 * (pv 3 * pv 4) + pv 0 * (3 * pv 2 * pv 2)) (pv 3 * (pv 0 * pv 4) + 3 * pv 0 * pv 2 * pv 2) rfl
      rw [hL, ← hR]; exact hA
    have h2 : dg * ((Delta3 + hZ) * YZ) + 3 * hZ * YZ * YZ <= hZ * (Delta3 * YZ) := by
      have hA : dg * ((Delta3 + hZ) * YZ) + 3 * hZ * YZ * YZ = dg * Delta3 * YZ + YZ * (hZ * hZ + 2 * hZ * YZ) := by
        rw [← hdg]; let e : Nat -> Nat | 0 => YZ | 1 => dg | _ => Delta3
        exact pexpr_eq_of_norm e (pv 1 * ((pv 2 + (pv 0 + pv 1)) * pv 0) + 3 * (pv 0 + pv 1) * pv 0 * pv 0)
          (pv 1 * pv 2 * pv 0 + pv 0 * ((pv 0 + pv 1) * (pv 0 + pv 1) + 2 * (pv 0 + pv 1) * pv 0)) rfl
      have hB : dg * Delta3 * YZ + YZ * (Delta3 * YZ) = hZ * (Delta3 * YZ) := by
        rw [← hdg]; let e : Nat -> Nat | 0 => YZ | 1 => dg | _ => Delta3
        exact pexpr_eq_of_norm e (pv 1 * pv 2 * pv 0 + pv 0 * (pv 2 * pv 0)) ((pv 0 + pv 1) * (pv 2 * pv 0)) rfl
      rw [hA, ← hB]; exact add_le_add_left_p _ (mul_le_mul_left_p YZ hsq)
    exact Nat.le_trans h1 (Nat.le_trans (add_le_add_right_p (mul_le_mul_left_p dg hsum) _) h2)
  refine ⟨hstep (dg * dB) (mul_le_mul_left_p dg (le_add_left_p AY dB)), fun h2YZ => hstep (YZ * AY + dg * dB) ?_⟩
  have hYZdg : YZ <= dg := le_of_add_le_add_left_p (c := YZ) (by rw [hdg, ← Nat.two_mul]; exact h2YZ)
  rw [Nat.left_distrib]; exact add_le_add_right_p (mul_le_mul_right_p hYZdg AY) (dg * dB)

/-- Unified D1 `AY + dB` bound (holds in BOTH Case 1 AND Case 2 `2*YZ <= hZ`): `YZ * AY + dg * dB <= Delta3 * YZ`. -/
theorem pieceD1_AY_dB_bound
    {hZ Delta3 YZ dg AY dB : Nat}
    (hhZ : 1 <= hZ) (hdg : YZ + dg = hZ)
    (hD1 : (hZ * (AY + dB) <= Delta3 * YZ) ∨ (2 * YZ <= hZ ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ)) :
    YZ * AY + dg * dB <= Delta3 * YZ := by
  cases hD1 with
  | inl hc1 =>
      have h1 : YZ <= hZ := by rw [← hdg]; exact le_add_right_p YZ dg
      have h2 : dg <= hZ := by rw [← hdg]; exact le_add_left_p YZ dg
      exact Nat.le_trans (add_le_add_p (mul_le_mul_right_p h1 AY) (mul_le_mul_right_p h2 dB)) (by rw [← Nat.left_distrib]; exact hc1)
  | inr hc2 =>
      exact Nat.le_trans (le_add_right_p _ (3 * YZ * YZ)) ((case2_dg_dB_master hhZ hdg hc2.2.1 hc2.2.2).2 hc2.1)

/-- Unified D2 `AY + dB` bound (1-line identity for ALL Case 2): `YZ * AY + dg * dB + YZ * dB <= Delta3 * YZ + YZ * hZ`. -/
theorem pieceD2_AY_dB_bound
    {hZ Delta3 YZ dg AY dB : Nat}
    (hdg : YZ + dg = hZ) (hsum : hZ * (AY + dB) <= (Delta3 + hZ) * YZ) :
    YZ * AY + dg * dB + YZ * dB <= Delta3 * YZ + YZ * hZ := by
  have h1 : YZ <= hZ := by rw [← hdg]; exact le_add_right_p YZ dg
  have hL : YZ * AY + dg * dB + YZ * dB = YZ * AY + hZ * dB := by
    rw [← hdg]; let e : Nat -> Nat | 0 => YZ | 1 => dg | 2 => AY | _ => dB
    exact pexpr_eq_of_norm e (pv 0 * pv 2 + pv 1 * pv 3 + pv 0 * pv 3) (pv 0 * pv 2 + (pv 0 + pv 1) * pv 3) rfl
  have hR : (Delta3 + hZ) * YZ = Delta3 * YZ + YZ * hZ := by
    let e : Nat -> Nat | 0 => Delta3 | 1 => hZ | _ => YZ
    exact pexpr_eq_of_norm e ((pv 0 + pv 1) * pv 2) (pv 0 * pv 2 + pv 2 * pv 1) rfl
  rw [hL, ← hR]; exact Nat.le_trans (add_le_add_right_p (mul_le_mul_right_p h1 AY) (hZ * dB)) (by rw [← Nat.left_distrib]; exact hsum)

/-- Universal Monster `P2_bc_ed` Side 1 Engine (serves BOTH D1 with `B = 0` and D2 with `B = YZ*dB`, `C = YZ*hZ`!). -/
theorem pieceD_p2bc_side1_engine
    (r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t B C : Nat)
    (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s)
    (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ) (ht : t <= hF + hZ)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdef : def_t <= YZ * dtot + dg * dB)
    (hAY : YZ * AY + dg * dB + B <= Delta3 * YZ + C)
    (hside1 : YZ * (a + x) + 2 * YZ * hZ + hF * hZ + C <= YZ * Delta3 + 2 * hF * YZ + dy * dtot + B) :
    P2_bc_ed_ok r s hF hZ W wG x w2 t dtot z def_ef YZ AY def_t := by
  have hM := (monster_and_R0_a_2x_identities r s hF hZ W x w2 R0 dtot z z2 dz c_ef ef Np def_ef a Delta3 hr hs hz hdz hef hD3 hdef_ef ha).1
  have hhF_YZ : hF <= YZ := by rw [← hYZ_F]; exact le_add_right_p hF dy
  have h2YZ_s : 2 * YZ <= s := Nat.le_trans (mul_le_mul_left_p 2 (by rw [← hdg]; exact le_add_right_p YZ dg)) hs2Z
  have hw2def : YZ * w2 + hF * def_ef <= YZ * (w2 + def_ef) := by rw [Nat.left_distrib]; exact add_le_add_left_p (YZ * w2) (mul_le_mul_right_p hhF_YZ def_ef)
  have hM_YZ : YZ * (c_ef + a + x + 2 * hZ) = YZ * (w2 + def_ef) + YZ * (Delta3 + 2 * hF + W + 2 * dz) := by
    rw [hM]; let e : Nat -> Nat | 0 => YZ | 1 => w2 | 2 => Delta3 | 3 => hF | 4 => W | 5 => dz | _ => def_ef
    exact pexpr_eq_of_norm e (pv 0 * (pv 1 + pv 2 + 2 * pv 3 + pv 4 + 2 * pv 5 + pv 6)) (pv 0 * (pv 1 + pv 6) + pv 0 * (pv 2 + 2 * pv 3 + pv 4 + 2 * pv 5)) rfl
  have h1 := add_le_add_p hAY hside1
  have htot : (x * YZ + YZ * AY + def_t + hF * r + YZ * (dtot + w2) + hF * (z + s + def_ef + t)) +
              (YZ * (c_ef + a + x + 2 * hZ) + x * YZ + B + C) <=
              (W * (hZ + wG) + x * s + YZ * (r + W) + hF * (2 * r)) +
              (YZ * (c_ef + a + x + 2 * hZ) + x * YZ + B + C) := by
    have hL_step : (x * YZ + YZ * AY + def_t + hF * r + YZ * (dtot + w2) + hF * (z + s + def_ef + t)) +
                   (YZ * (c_ef + a + x + 2 * hZ) + x * YZ + B + C) <=
                   (YZ * AY + dg * dB + B) + (YZ * (a + x) + 2 * YZ * hZ + hF * hZ + C) +
                   YZ * (w2 + def_ef) + x * (2 * YZ) + hF * (hF + hZ) +
                   (hF * r + 2 * YZ * dtot + hF * (dtot + s) + YZ * c_ef) := by
      have hA : (x * YZ + YZ * AY + def_t + hF * r + YZ * (dtot + w2) + hF * (z + s + def_ef + t)) +
                (YZ * (c_ef + a + x + 2 * hZ) + x * YZ + B + C) =
                ((def_t + (YZ * w2 + hF * def_ef)) + (hF * t + x * (2 * YZ))) +
                ((YZ * AY + B) + (YZ * (a + x) + 2 * YZ * hZ + hF * hZ + C) + (hF * r + YZ * dtot + hF * (dtot + s) + YZ * c_ef)) := by
        rw [hz]
        let e : Nat -> Nat | 0 => x | 1 => YZ | 2 => AY | 3 => def_t | 4 => hF | 5 => r | 6 => dtot | 7 => w2 | 8 => hZ | 9 => s | 10 => def_ef | 11 => t | 12 => c_ef | 13 => a | 14 => B | _ => C
        exact pexpr_eq_of_norm e
          ((pv 0 * pv 1 + pv 1 * pv 2 + pv 3 + pv 4 * pv 5 + pv 1 * (pv 6 + pv 7) + pv 4 * ((pv 8 + pv 6) + pv 9 + pv 10 + pv 11)) + (pv 1 * (pv 12 + pv 13 + pv 0 + 2 * pv 8) + pv 0 * pv 1 + pv 14 + pv 15))
          (((pv 3 + (pv 1 * pv 7 + pv 4 * pv 10)) + (pv 4 * pv 11 + pv 0 * (2 * pv 1))) + ((pv 1 * pv 2 + pv 14) + (pv 1 * (pv 13 + pv 0) + 2 * pv 1 * pv 8 + pv 4 * pv 8 + pv 15) + (pv 4 * pv 5 + pv 1 * pv 6 + pv 4 * (pv 6 + pv 9) + pv 1 * pv 12))) rfl
      rw [hA]
      have hB := add_le_add_right_p (add_le_add_p (add_le_add_p hdef hw2def) (add_le_add_right_p (mul_le_mul_left_p hF ht) (x * (2 * YZ))))
                 ((YZ * AY + B) + (YZ * (a + x) + 2 * YZ * hZ + hF * hZ + C) + (hF * r + YZ * dtot + hF * (dtot + s) + YZ * c_ef))
      refine Nat.le_trans hB ?_
      let e : Nat -> Nat | 0 => YZ | 1 => dtot | 2 => dg * dB | 3 => YZ * (w2 + def_ef) | 4 => hF | 5 => hZ | 6 => x | 7 => YZ * AY | 8 => B | 9 => YZ * (a + x) + 2 * YZ * hZ + hF * hZ + C | 10 => r | 11 => s | _ => c_ef
      exact pexpr_le_of_norm e (((pv 0 * pv 1 + pv 2 + pv 3) + (pv 4 * (pv 4 + pv 5) + pv 6 * (2 * pv 0))) + ((pv 7 + pv 8) + pv 9 + (pv 4 * pv 10 + pv 0 * pv 1 + pv 4 * (pv 1 + pv 11) + pv 0 * pv 12)))
        ((pv 7 + pv 2 + pv 8) + pv 9 + pv 3 + pv 6 * (2 * pv 0) + pv 4 * (pv 4 + pv 5) + (pv 4 * pv 10 + 2 * pv 0 * pv 1 + pv 4 * (pv 1 + pv 11) + pv 0 * pv 12)) rfl
    have hM_step : (YZ * AY + dg * dB + B) + (YZ * (a + x) + 2 * YZ * hZ + hF * hZ + C) +
                   YZ * (w2 + def_ef) + x * (2 * YZ) + hF * (hF + hZ) +
                   (hF * r + 2 * YZ * dtot + hF * (dtot + s) + YZ * c_ef) <=
                   (Delta3 * YZ + C) + (YZ * Delta3 + 2 * hF * YZ + dy * dtot + B) +
                   YZ * (w2 + def_ef) + x * s + hF * (hF + hZ) +
                   (hF * r + 2 * YZ * dtot + hF * (dtot + s) + YZ * c_ef) := by
      have hA := add_le_add_p (add_le_add_right_p h1 (YZ * (w2 + def_ef))) (mul_le_mul_left_p x h2YZ_s)
      exact add_le_add_right_p (add_le_add_right_p hA _) _
    refine Nat.le_trans hL_step (Nat.le_trans hM_step ?_)
    rw [hM_YZ]
    have hr2 : hF * (2 * r) = hF * r + hF * (s + hF + hZ + W) := by
      rw [hr]; let e : Nat -> Nat | 0 => hF | _ => s + hF + hZ + W
      exact pexpr_eq_of_norm e (pv 0 * (2 * pv 1)) (pv 0 * pv 1 + pv 0 * pv 1) rfl
    rw [hr2, ← hYZ_F]
    have hL2 : (Delta3 * (hF + dy) + C) + ((hF + dy) * Delta3 + 2 * hF * (hF + dy) + dy * dtot + B) +
               (hF + dy) * (w2 + def_ef) + x * s + hF * (hF + hZ) +
               (hF * r + 2 * (hF + dy) * dtot + hF * (dtot + s) + (hF + dy) * c_ef) =
               (hF + dy) * (w2 + def_ef) + (hF + dy) * (Delta3 + 2 * hF) + (hF + dy) * (Delta3 + 3 * dtot + c_ef) +
               x * s + hF * (hF + hZ) + hF * r + hF * s + B + C := by
      let e : Nat -> Nat | 0 => hF | 1 => dy | 2 => Delta3 | 3 => dtot | 4 => w2 + def_ef | 5 => x | 6 => s | 7 => hZ | 8 => r | 9 => c_ef | 10 => B | _ => C
      exact pexpr_eq_of_norm e
        ((pv 2 * (pv 0 + pv 1) + pv 11) + ((pv 0 + pv 1) * pv 2 + 2 * pv 0 * (pv 0 + pv 1) + pv 1 * pv 3 + pv 10) + (pv 0 + pv 1) * pv 4 + pv 5 * pv 6 + pv 0 * (pv 0 + pv 7) + (pv 0 * pv 8 + 2 * (pv 0 + pv 1) * pv 3 + pv 0 * (pv 3 + pv 6) + (pv 0 + pv 1) * pv 9))
        ((pv 0 + pv 1) * pv 4 + (pv 0 + pv 1) * (pv 2 + 2 * pv 0) + (pv 0 + pv 1) * (pv 2 + 3 * pv 3 + pv 9) + pv 5 * pv 6 + pv 0 * (pv 0 + pv 7) + pv 0 * pv 8 + pv 0 * pv 6 + pv 10 + pv 11) rfl
    rw [hL2, hD3]
    let e : Nat -> Nat | 0 => hF + dy | 1 => w2 + def_ef | 2 => Delta3 | 3 => hF | 4 => r | 5 => x | 6 => s | 7 => hZ | 8 => W | 9 => dz | 10 => W * (hZ + wG) | 11 => B | _ => C
    exact pexpr_le_of_norm e
      (pv 0 * pv 1 + pv 0 * (pv 2 + 2 * pv 3) + pv 0 * (pv 4 + pv 5) + pv 5 * pv 6 + pv 3 * (pv 3 + pv 7) + pv 3 * pv 4 + pv 3 * pv 6 + pv 11 + pv 12)
      ((pv 10 + pv 5 * pv 6 + pv 0 * (pv 4 + pv 8) + (pv 3 * pv 4 + pv 3 * (pv 6 + pv 3 + pv 7 + pv 8))) + ((pv 0 * pv 1 + pv 0 * (pv 2 + 2 * pv 3 + pv 8 + 2 * pv 9)) + pv 5 * pv 0 + pv 11 + pv 12)) rfl
  exact le_of_add_le_add_right_p htot

/-- Theorem 12 (Monster `P2_bc_ed` Side 1 Closure for BOTH D1 and D2). -/
theorem all_w2_pieceD_p2bc_side1_D1
    (r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t : Nat)
    (hhZ : 1 <= hZ) (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s)
    (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ) (ht : t <= hF + hZ)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdef : def_t <= YZ * dtot + dg * dB)
    (hD1 : (hZ * (AY + dB) <= Delta3 * YZ) ∨ (2 * YZ <= hZ ∧ hZ * hZ + 2 * hZ * YZ <= Delta3 * YZ ∧ hZ * (AY + dB) <= (Delta3 + hZ) * YZ))
    (hside1 : YZ * (a + x) + 2 * YZ * hZ + hF * hZ <= YZ * Delta3 + 2 * hF * YZ + dy * dtot) :
    P2_bc_ed_ok r s hF hZ W wG x w2 t dtot z def_ef YZ AY def_t :=
  pieceD_p2bc_side1_engine r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t 0 0
    hr hs hs2Z hYZ_F hdg ht hz hdz hef hD3 hdef_ef ha hdef (by rw [Nat.add_zero, Nat.add_zero]; exact pieceD1_AY_dB_bound hhZ hdg hD1) (by rw [Nat.add_zero, Nat.add_zero]; exact hside1)

theorem all_w2_pieceD_p2bc_side1_D2
    (r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t : Nat)
    (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s) (hs2Z : 2 * hZ <= s)
    (hYZ_F : hF + dy = YZ) (hdg : YZ + dg = hZ) (ht : t <= hF + hZ)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x) (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hdef : def_t <= YZ * dtot + dg * dB) (hsum : hZ * (AY + dB) <= (Delta3 + hZ) * YZ)
    (hside1 : YZ * (a + x) + 3 * YZ * hZ + hF * hZ <= YZ * Delta3 + 2 * hF * YZ + dy * dtot + YZ * dB) :
    P2_bc_ed_ok r s hF hZ W wG x w2 t dtot z def_ef YZ AY def_t :=
  pieceD_p2bc_side1_engine r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 YZ dy dg AY dB def_t (YZ * dB) (YZ * hZ)
    hr hs hs2Z hYZ_F hdg ht hz hdz hef hD3 hdef_ef ha hdef (pieceD2_AY_dB_bound hdg hsum) (by
      have hL : YZ * (a + x) + 2 * YZ * hZ + hF * hZ + YZ * hZ = YZ * (a + x) + 3 * YZ * hZ + hF * hZ := by
        let e : Nat -> Nat | 0 => YZ * (a + x) | 1 => YZ | 2 => hZ | _ => hF * hZ
        exact pexpr_eq_of_norm e (pv 0 + 2 * pv 1 * pv 2 + pv 3 + pv 1 * pv 2) (pv 0 + 3 * pv 1 * pv 2 + pv 3) rfl
      rw [hL]; exact hside1)

end TrevIuEffectiveQuarterTower
