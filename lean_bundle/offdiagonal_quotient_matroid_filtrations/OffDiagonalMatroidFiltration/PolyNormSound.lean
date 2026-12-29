-- Off-Diagonal Quotient-Matroid Filtration Suite Internal Polynomial Normalizer Soundness & Concave-Quadratic Interpolation.
-- Sound-by-reflection equality, monotonicity, and concave-quadratic endpoint interpolation over Nat.
import OffDiagonalMatroidFiltration.PolyNorm

namespace OffDiagonalMatroidFiltration.Internal

theorem evalPoly_insertTermPos (env : Nat -> Nat) (k : Nat) (vs : Mono) (p : Poly) :
    evalPoly env (insertTermPos k vs p) = k * evalVars env vs + evalPoly env p := by
  induction p with
  | nil => dsimp [insertTermPos, evalPoly]
  | cons hd tl ih =>
      cases hd with
      | mk k2 vs2 =>
          dsimp [insertTermPos]
          cases heq : eqVars vs vs2 with
          | true => dsimp [evalPoly]; rw [eqVars_sound heq, right_distrib_p, Nat.add_assoc]
          | false =>
              cases ltVars vs vs2 with
              | true => dsimp [evalPoly]
              | false =>
                  dsimp [evalPoly]
                  rw [ih, ← Nat.add_assoc, Nat.add_comm (k2 * evalVars env vs2), Nat.add_assoc]

theorem evalPoly_insertTerm (env : Nat -> Nat) (k : Nat) (vs : Mono) (p : Poly) :
    evalPoly env (insertTerm k vs p) = k * evalVars env vs + evalPoly env p := by
  cases k with
  | zero => dsimp [insertTerm]; rw [Nat.zero_mul, Nat.zero_add]
  | succ k' => exact evalPoly_insertTermPos env (k' + 1) vs p

theorem evalPoly_addPoly (env : Nat -> Nat) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => dsimp [addPoly, evalPoly]; rw [Nat.zero_add]
  | cons hd tl ih =>
      cases hd with
      | mk k vs => dsimp [addPoly, evalPoly]; rw [evalPoly_insertTerm, ih, Nat.add_assoc]

theorem evalPoly_mulTermPoly (env : Nat -> Nat) (k : Nat) (vs : Mono) (q : Poly) :
    evalPoly env (mulTermPoly k vs q) = (k * evalVars env vs) * evalPoly env q := by
  induction q with
  | nil => dsimp [mulTermPoly, evalPoly]
  | cons hd tl ih =>
      cases hd with
      | mk k2 vs2 =>
          dsimp [mulTermPoly, evalPoly]
          rw [evalPoly_insertTerm, evalVars_mergeVars, ih, Nat.left_distrib]
          have h1 : (k * k2) * (evalVars env vs * evalVars env vs2) =
                    (k * evalVars env vs) * (k2 * evalVars env vs2) := by
            rw [mul_assoc_p, ← mul_assoc_p k2 (evalVars env vs) (evalVars env vs2),
                Nat.mul_comm k2 (evalVars env vs), mul_assoc_p, ← mul_assoc_p]
          rw [h1]

theorem evalPoly_mulPoly (env : Nat -> Nat) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => dsimp [mulPoly, evalPoly]; rw [Nat.zero_mul]
  | cons hd tl ih =>
      cases hd with
      | mk k vs => dsimp [mulPoly, evalPoly]; rw [evalPoly_addPoly, evalPoly_mulTermPoly, ih, right_distrib_p]

theorem evalPoly_normExpr (env : Nat -> Nat) (e : PExpr) :
    evalPoly env (normExpr e) = e.eval env := by
  induction e with
  | c k =>
      cases k with
      | zero => rfl
      | succ _ => dsimp [normExpr, evalPoly, evalVars, PExpr.eval]; rw [Nat.mul_one, Nat.add_zero]
  | v _ => dsimp [normExpr, evalPoly, evalVars, PExpr.eval]; rw [Nat.one_mul, Nat.mul_one]
  | add _ _ iha ihb => dsimp [normExpr, PExpr.eval]; rw [evalPoly_addPoly, iha, ihb]
  | mul _ _ iha ihb => dsimp [normExpr, PExpr.eval]; rw [evalPoly_mulPoly, iha, ihb]

theorem polyLe_sound (env : Nat -> Nat) (p q : Poly) (h : polyLe p q = true) :
    evalPoly env p <= evalPoly env q := by
  dsimp [polyLe] at h
  induction q generalizing p with
  | nil =>
      cases p with
      | nil => exact Nat.le.refl
      | cons _ _ => dsimp [polyLeAux] at h; cases h
  | cons qhd qtl ihq =>
      cases p with
      | nil => exact zero_le_p _
      | cons phd ptl =>
          cases phd with
          | mk k1 vs1 =>
              cases qhd with
              | mk k2 vs2 =>
                  dsimp [polyLeAux] at h
                  cases heq : eqVars vs1 vs2 with
                  | true =>
                      rw [heq] at h
                      cases hble : Nat.ble k1 k2 with
                      | false => rw [hble] at h; cases h
                      | true =>
                          rw [hble] at h
                          dsimp [evalPoly]; rw [eqVars_sound heq]
                          exact add_le_add_p
                            (mul_le_mul_right_p (nat_le_of_ble_true hble) (evalVars env vs2))
                            (ihq ptl h)
                  | false =>
                      rw [heq] at h
                      cases hlt : ltVars vs2 vs1 with
                      | false => rw [hlt] at h; cases h
                      | true =>
                          rw [hlt] at h; dsimp [evalPoly]
                          exact Nat.le_trans (ihq ((k1, vs1) :: ptl) h) (le_add_left_p _ _)

theorem pexpr_eq_of_norm (env : Nat -> Nat) (a b : PExpr)
    (h : normExpr a = normExpr b) : PExpr.eval env a = PExpr.eval env b := by
  rw [← evalPoly_normExpr env a, ← evalPoly_normExpr env b, h]

theorem pexpr_le_of_norm (env : Nat -> Nat) (a b : PExpr)
    (h : polyLe (normExpr a) (normExpr b) = true) : PExpr.eval env a <= PExpr.eval env b := by
  rw [← evalPoly_normExpr env a, ← evalPoly_normExpr env b]
  exact polyLe_sound env (normExpr a) (normExpr b) h

private def cq_lhs_pair : PExpr × PExpr :=
  let vA := PExpr.v 0; let vtl := PExpr.v 1; let vd1 := PExpr.v 2; let vd2 := PExpr.v 3
  let vt := vtl + vd1; let vth := vt + vd2
  ((vd1 + vd2) * (vA + vt * vt), vd2 * (vA + vtl * vtl) + vd1 * (vA + vth * vth))

private theorem cq_lhs_ok : polyLe (normExpr cq_lhs_pair.1) (normExpr cq_lhs_pair.2) = true := rfl

private def cq_rhs_pair : PExpr × PExpr :=
  let vB := PExpr.v 0; let vC := PExpr.v 1; let vtl := PExpr.v 2; let vd1 := PExpr.v 3; let vd2 := PExpr.v 4
  let vt := vtl + vd1; let vth := vt + vd2
  (vd2 * (vB + vC * vtl) + vd1 * (vB + vC * vth), (vd1 + vd2) * (vB + vC * vt))

private theorem cq_rhs_ok : normExpr cq_rhs_pair.1 = normExpr cq_rhs_pair.2 := rfl

/-- Exact Pure-Nat Concave-Quadratic Interpolation:
    If A + t^2 <= B + C*t holds at t_lo and t_hi (with t_lo <= t <= t_hi), then it holds at t. -/
theorem concave_quad_le_of_endpoints_p {A B C t_lo t t_hi : Nat}
    (h1 : t_lo <= t) (h2 : t <= t_hi)
    (hlo : A + t_lo * t_lo <= B + C * t_lo)
    (hhi : A + t_hi * t_hi <= B + C * t_hi) :
    A + t * t <= B + C * t := by
  cases exists_add_of_le_p h1 with
  | intro d1 hd1 =>
      cases exists_add_of_le_p h2 with
      | intro d2 hd2 =>
          cases hsum : d1 + d2 with
          | zero =>
              have hd1_0 : d1 = 0 := Nat.eq_zero_of_le_zero (by rw [← hsum]; exact le_add_right_p d1 d2)
              rw [hd1_0, Nat.add_zero] at hd1; rw [← hd1]; exact hlo
          | succ m =>
              have hcomb := add_le_add_p (mul_le_mul_left_p d2 hlo) (mul_le_mul_left_p d1 hhi)
              rw [← hd2, ← hd1] at hcomb
              let eL : Nat -> Nat | 0 => A | 1 => t_lo | 2 => d1 | _ => d2
              let eR : Nat -> Nat | 0 => B | 1 => C | 2 => t_lo | 3 => d1 | _ => d2
              have hL : (d1 + d2) * (A + (t_lo + d1) * (t_lo + d1)) <=
                        d2 * (A + t_lo * t_lo) + d1 * (A + (t_lo + d1 + d2) * (t_lo + d1 + d2)) :=
                pexpr_le_of_norm eL cq_lhs_pair.1 cq_lhs_pair.2 cq_lhs_ok
              have hR : d2 * (B + C * t_lo) + d1 * (B + C * (t_lo + d1 + d2)) =
                        (d1 + d2) * (B + C * (t_lo + d1)) :=
                pexpr_eq_of_norm eR cq_rhs_pair.1 cq_rhs_pair.2 cq_rhs_ok
              have htot : (d1 + d2) * (A + (t_lo + d1) * (t_lo + d1)) <= (d1 + d2) * (B + C * (t_lo + d1)) :=
                Nat.le_trans hL (by rw [← hR]; exact hcomb)
              rw [hd1] at htot
              have hpos : 1 <= d1 + d2 := by rw [hsum]; exact succ_le_succ_p (zero_le_p m)
              exact le_of_mul_le_mul_left_p hpos htot

end OffDiagonalMatroidFiltration.Internal
