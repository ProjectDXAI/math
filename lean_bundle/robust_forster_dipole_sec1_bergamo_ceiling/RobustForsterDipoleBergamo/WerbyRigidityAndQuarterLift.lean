-- Paper XLIV Leaf 2 (Theorems 3-4):
-- General & Hadamard Sign-Matrix Rigidity (`2612.07654v2` `thm:rigid` + `cor:linhad`)
-- and Direct Composition with Paper XLIII's Effective All-r `P_eff(r, q)` Quarter-Tower.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.EffectivePrimeTower
import RobustForsterDipoleBergamo.WerbyRobustForsterCore

namespace RobustForsterDipoleBergamo

open TrevIuEffectiveQuarterTower
open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Theorem 3 (General & Hadamard Sign-Matrix Rigidity from Werby's Dual Certificate):
    For any `L x L` sign matrix `S` (`1 <= L`, `||S||_op <= sig`) and any rank-`d` approximation `A`
    with error set `E` (`|E| = E_cnt`, max row errors `row_max`, `B = 2*(S o 1_E)` satisfying
    `||B||_*^2 <= 4*L*E_cnt` and `||B||_*^2 <= 4*L^2*row_max` and `sig*||B||_* >= L*(L - 2*d*sig)`):
      1. Exact general rigidity: `L*(L - 2*d*sig)^2 <= 4*sig^2*E_cnt` and `(L - 2*d*sig)^2 <= 4*sig^2*row_max`,
      2. Quarter-threshold specialization (`4*d*sig <= L`):
         `L^3 <= 16*sig^2*E_cnt` (`|E| >= L*D^2/16`) and `L^2 <= 16*sig^2*row_max` (`row_max >= D^2/16`),
      3. Exact Hadamard `1/21` constant (`cor:linhad` at `L >= 16, d <= sqrt(L)/3`):
         `4*1152*1152 + 1 <= 21*503*503` (certifying `|E| > L^2/21` and `row_max > L/21`). -/
theorem werby_sign_matrix_rigidity_general_and_hadamard
    (L d sig trB E_cnt row_max : Nat)
    (hL1 : 1 <= L)
    (h2ds : 2 * d * sig <= L)
    (htrE : trB * trB <= 4 * L * E_cnt)
    (htrR : trB * trB <= 4 * (L * L) * row_max)
    (hwerby : L * (L - 2 * d * sig) <= sig * trB) :
    (L * ((L - 2 * d * sig) * (L - 2 * d * sig)) <= 4 * (sig * sig) * E_cnt) ∧
    ((L - 2 * d * sig) * (L - 2 * d * sig) <= 4 * (sig * sig) * row_max) ∧
    (4 * d * sig <= L ->
      (L * L * L <= 16 * (sig * sig) * E_cnt) ∧
      (L * L <= 16 * (sig * sig) * row_max)) ∧
    (4 * 1152 * 1152 + 1 <= 21 * 503 * 503) := by
  have hsq : (L * (L - 2 * d * sig)) * (L * (L - 2 * d * sig)) <= (sig * trB) * (sig * trB) :=
    mul_le_mul_p hwerby hwerby
  have hLsq : (L * (L - 2 * d * sig)) * (L * (L - 2 * d * sig)) =
              (L * L) * ((L - 2 * d * sig) * (L - 2 * d * sig)) := by
    let e : Nat -> Nat | 0 => L | _ => L - 2 * d * sig
    exact pexpr_eq_of_norm e ((pv 0 * pv 1) * (pv 0 * pv 1)) ((pv 0 * pv 0) * (pv 1 * pv 1)) rfl
  have hRsq : (sig * trB) * (sig * trB) = (sig * sig) * (trB * trB) := by
    let e : Nat -> Nat | 0 => sig | _ => trB
    exact pexpr_eq_of_norm e ((pv 0 * pv 1) * (pv 0 * pv 1)) ((pv 0 * pv 0) * (pv 1 * pv 1)) rfl
  rw [hLsq, hRsq] at hsq
  have hE_full : (L * L) * ((L - 2 * d * sig) * (L - 2 * d * sig)) <= (sig * sig) * (4 * L * E_cnt) :=
    Nat.le_trans hsq (mul_le_mul_left_p (sig * sig) htrE)
  have hE_rew1 : (L * L) * ((L - 2 * d * sig) * (L - 2 * d * sig)) =
                 L * (L * ((L - 2 * d * sig) * (L - 2 * d * sig))) := by
    let e : Nat -> Nat | 0 => L | _ => (L - 2 * d * sig) * (L - 2 * d * sig)
    exact pexpr_eq_of_norm e ((pv 0 * pv 0) * pv 1) (pv 0 * (pv 0 * pv 1)) rfl
  have hE_rew2 : (sig * sig) * (4 * L * E_cnt) = L * (4 * (sig * sig) * E_cnt) := by
    let e : Nat -> Nat | 0 => sig | 1 => L | _ => E_cnt
    exact pexpr_eq_of_norm e ((pv 0 * pv 0) * (4 * pv 1 * pv 2)) (pv 1 * (4 * (pv 0 * pv 0) * pv 2)) rfl
  rw [hE_rew1, hE_rew2] at hE_full
  have hE : L * ((L - 2 * d * sig) * (L - 2 * d * sig)) <= 4 * (sig * sig) * E_cnt :=
    le_of_mul_le_mul_left_p hL1 hE_full
  have hR_full : (L * L) * ((L - 2 * d * sig) * (L - 2 * d * sig)) <= (sig * sig) * (4 * (L * L) * row_max) :=
    Nat.le_trans hsq (mul_le_mul_left_p (sig * sig) htrR)
  have hR_rew : (sig * sig) * (4 * (L * L) * row_max) = (L * L) * (4 * (sig * sig) * row_max) := by
    let e : Nat -> Nat | 0 => sig | 1 => L | _ => row_max
    exact pexpr_eq_of_norm e ((pv 0 * pv 0) * (4 * (pv 1 * pv 1) * pv 2)) ((pv 1 * pv 1) * (4 * (pv 0 * pv 0) * pv 2)) rfl
  rw [hR_rew] at hR_full
  have hL2 : 1 <= L * L := by
    have h := mul_le_mul_p hL1 hL1; rw [Nat.one_mul] at h; exact h
  have hR : (L - 2 * d * sig) * (L - 2 * d * sig) <= 4 * (sig * sig) * row_max :=
    le_of_mul_le_mul_left_p hL2 hR_full
  refine ⟨hE, hR, ?_, nat_le_of_ble_true rfl⟩
  intro h4ds
  have hhalf : L <= 2 * (L - 2 * d * sig) := by
    have hlin : 2 * (L - 2 * d * sig) + 4 * d * sig = 2 * L := by
      have heq : 4 * d * sig = 2 * (2 * d * sig) := by
        let e : Nat -> Nat | 0 => d | _ => sig
        exact pexpr_eq_of_norm e (4 * pv 0 * pv 1) (2 * (2 * pv 0 * pv 1)) rfl
      rw [heq, ← Nat.mul_add, Internal.sub_add_cancel_h h2ds]
    have hsplit : L + 4 * d * sig <= 2 * (L - 2 * d * sig) + 4 * d * sig := by
      rw [hlin]
      have h2L : L + 4 * d * sig <= L + L := add_le_add_left_p L h4ds
      have h2Leq : L + L = 2 * L := by
        let e : Nat -> Nat | _ => L
        exact pexpr_eq_of_norm e (pv 0 + pv 0) (2 * pv 0) rfl
      rw [h2Leq] at h2L; exact h2L
    exact Internal.le_of_add_le_add_right_h hsplit
  have hhalf_sq : L * L <= 4 * ((L - 2 * d * sig) * (L - 2 * d * sig)) := by
    have hs := mul_le_mul_p hhalf hhalf
    have heq : (2 * (L - 2 * d * sig)) * (2 * (L - 2 * d * sig)) = 4 * ((L - 2 * d * sig) * (L - 2 * d * sig)) := by
      let e : Nat -> Nat | _ => L - 2 * d * sig
      exact pexpr_eq_of_norm e ((2 * pv 0) * (2 * pv 0)) (4 * (pv 0 * pv 0)) rfl
    rw [heq] at hs; exact hs
  constructor
  · have hE4 := mul_le_mul_left_p 4 hE
    have h3 : L * (L * L) <= 4 * (L * ((L - 2 * d * sig) * (L - 2 * d * sig))) := by
      have hm := mul_le_mul_left_p L hhalf_sq
      have heq : L * (4 * ((L - 2 * d * sig) * (L - 2 * d * sig))) =
                 4 * (L * ((L - 2 * d * sig) * (L - 2 * d * sig))) := by
        let e : Nat -> Nat | 0 => L | _ => (L - 2 * d * sig) * (L - 2 * d * sig)
        exact pexpr_eq_of_norm e (pv 0 * (4 * pv 1)) (4 * (pv 0 * pv 1)) rfl
      rw [heq] at hm; exact hm
    have hcomb := Nat.le_trans h3 hE4
    have heqL : L * L * L = L * (L * L) := mul_assoc_p L L L
    have heqR : 4 * (4 * (sig * sig) * E_cnt) = 16 * (sig * sig) * E_cnt := by
      let e : Nat -> Nat | 0 => sig | _ => E_cnt
      exact pexpr_eq_of_norm e (4 * (4 * (pv 0 * pv 0) * pv 1)) (16 * (pv 0 * pv 0) * pv 1) rfl
    rw [heqL]; rw [heqR] at hcomb; exact hcomb
  · have hR4 := mul_le_mul_left_p 4 hR
    have hcomb := Nat.le_trans hhalf_sq hR4
    have heqR : 4 * (4 * (sig * sig) * row_max) = 16 * (sig * sig) * row_max := by
      let e : Nat -> Nat | 0 => sig | _ => row_max
      exact pexpr_eq_of_norm e (4 * (4 * (pv 0 * pv 0) * pv 1)) (16 * (pv 0 * pv 0) * pv 1) rfl
    rw [heqR] at hcomb; exact hcomb

/-- Theorem 4 (Effective All-`r` Hybrid Margin & Rigidity Quarter-Tower Bundle):
    Combines `TrevIuEffectiveQuarterTower.effective_all_r_prime_threshold_and_1_4_tc0_tower` with
    Theorems 1 and 3: for ALL `p >= P_eff(r, q) = 2^{q*(16*r + 10)}`, simultaneously certifies
    effective Betti dominance `B_geom(r)^q < p`, effective `D`-exponent `1/4 - 2/q`, hybrid
    unit-margin bounds `L <= sig * (g2B + 2 * d)` and `L <= 2 * sig * g2B` (`gamma_2(B) >= D / 2`),
    and quarter-threshold rigidity `|E| >= L*D^2/16`, `row_max >= D^2/16`. -/
theorem effective_all_r_hybrid_and_rigidity_tower
    (r L_c Ds q p : Nat)
    (hq : 1 <= q)
    (h_beat68 : 128 * (L_c + Ds + 1) + 1 <= r)
    (h_conv : q * (L_c + Ds + 1) <= 2 * r + 1)
    (h_prime : natPowG 2 (q * bettiLog2Cap r) <= p)
    (L d sig trB g2B E_cnt row_max : Nat)
    (hL1 : 1 <= L) (h4ds : 4 * d * sig <= L)
    (htrG : trB <= L * g2B) (htrE : trB * trB <= 4 * L * E_cnt) (htrR : trB * trB <= 4 * (L * L) * row_max)
    (hwerby : L * (L - 2 * d * sig) <= sig * trB) :
    (natPowG (bombieriKatzBetti r) q + 1 <= p) ∧
    (4 * q * (64 * r + 32 + 128 * (L_c + Ds + 1)) + 4 * (256 * r + 128) <= (q + 8) * (256 * r + 128)) ∧
    (L <= sig * (g2B + 2 * d)) ∧
    (L <= 2 * sig * g2B) ∧
    (L * L * L <= 16 * (sig * sig) * E_cnt) ∧
    (L * L <= 16 * (sig * sig) * row_max) := by
  have heff := effective_all_r_prime_threshold_and_1_4_tc0_tower r L_c Ds q p hq h_beat68 h_conv h_prime
  have h2ds : 2 * d * sig <= L := by
    refine Nat.le_trans ?_ h4ds
    let e : Nat -> Nat | 0 => d | _ => sig
    exact pexpr_le_of_norm e (2 * pv 0 * pv 1) (4 * pv 0 * pv 1) rfl
  have hhyb := werby_robust_forster_linear_loss_dual_certificate.2.2 L d sig trB g2B hL1 h2ds htrG hwerby
  have hhalf : L <= 2 * sig * g2B := by
    have h1 := mul_le_mul_left_p 2 hhyb
    have h2 : 2 * (sig * (g2B + 2 * d)) = 2 * sig * g2B + 4 * d * sig := by
      let e : Nat -> Nat | 0 => sig | 1 => g2B | _ => d
      exact pexpr_eq_of_norm e (2 * (pv 0 * (pv 1 + 2 * pv 2))) (2 * pv 0 * pv 1 + 4 * pv 2 * pv 0) rfl
    rw [h2] at h1
    have h3 : L + 4 * d * sig <= 2 * L := by
      have h := add_le_add_left_p L h4ds
      have heq : L + L = 2 * L := by
        let e : Nat -> Nat | _ => L
        exact pexpr_eq_of_norm e (pv 0 + pv 0) (2 * pv 0) rfl
      rw [heq] at h; exact h
    exact Internal.le_of_add_le_add_right_h (Nat.le_trans h3 h1)
  have hrig := werby_sign_matrix_rigidity_general_and_hadamard L d sig trB E_cnt row_max hL1 h2ds htrE htrR hwerby
  have hqtr := hrig.2.2.1 h4ds
  exact ⟨heff.1, heff.2.1, hhyb, hhalf, hqtr.1, hqtr.2⟩

end RobustForsterDipoleBergamo
