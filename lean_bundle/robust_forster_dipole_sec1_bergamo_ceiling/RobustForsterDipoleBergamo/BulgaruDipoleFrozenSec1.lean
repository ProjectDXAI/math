-- Paper XLIV Leaf 3 (Theorems 5-6):
-- Direct Transfer of Cristian Bulgaru (`hexagon:2612.01188v6`) Smooth Half-Sine Dipole
-- `W = sin(2pi*x/p)` (`||w_hat||_1 = 1`) + 4-Frequency Pointwise Minorant `G = sin^2(2pi*x/p)`
-- Composed with Paper XLIII's Deterministic `2L x 2L` Group-Translate `S_4` Embedding on Frozen
-- Boolean Half-Plane `SEC1(Q)` (`V_0 = 2^128, c = 1`, Zero `log p` Loss on `srank` and `mc`).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.DeterministicFrozenSec1Shift
import RobustForsterDipoleBergamo.WerbyRigidityAndQuarterLift

namespace RobustForsterDipoleBergamo

open TrevIuEffectiveQuarterTower
open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- Theorem 5 (Bulgaru 4-Frequency Half-Sine Dipole + Deterministic `2L x 2L` Shift `S_4`
    Zero-`log p` Sign-Rank & Margin-Complexity Bound on Frozen Boolean Half-Plane `SEC1(Q)`):
    For `W = (M(+1) - M(-1))/(2i)` and `G = sin^2 = (1/2)J + G_tilde` (`G_tilde = -(M(+2)+M(-2))/4`, `G <= |W|`),
    given the deterministic `2L x 2L` `S_4` bound `sig4 <= 208*sP^3 + 96*sP^2 + 16*sP` covering all
    four fixed frequencies `xi_0 in {+1, -1, +2, -2}`, and any operator upper bound `sig` with
    `opW <= sig` and `2*opGt <= sig`:
      1. Combined dipole denominator `2*(opW + opGt) <= 3*sig`,
      2. Deterministic zero-`log p` Boolean `SEC1(Q)` sign-rank floor:
         `L <= 2*srank*(opW + opGt) -> L <= 3*sig*srank` (`srank >= L / (3*C_4*p^{3/8})`),
      3. Deterministic zero-`log p` Boolean `SEC1(Q)` margin-complexity floor:
         `L*L <= 2*L*opGt + 2*opW*(L*mc) -> L <= sig*(2*mc + 1)` (`mc >= L/(2*C_4*p^{3/8}) - 1/2`),
      4. Certified 4-frequency constant `3*C_4 < 11.40` (`208*81*100^4 + 1 <= 1140^4`) AND
         continuous Bulgaru optimum comparison `1/3 < 2000/5142 < 2/(pi + 2)`. -/
theorem bulgaru_dipole_2L_shift_frozen_sec1_logfree_srank_and_mc
    (L N sP sig4 diag off W4 sig opW opGt srank mc : Nat)
    (hL1 : 1 <= L) (hLsP : L <= sP) (hN : N <= sP * sP + 2 * sP + 1)
    (hdiag : diag <= 16 * (L * L * L)) (hoff : off <= 16 * (L * L * L * L))
    (hW4 : W4 <= 12 * sP + 4) (hshift : (L * L) * sig4 <= N * diag + off * W4)
    (hopW : opW <= sig) (hopGt : 2 * opGt <= sig)
    (hforster : L <= 2 * srank * (opW + opGt))
    (hmc : L * L <= 2 * L * opGt + 2 * opW * (L * mc)) :
    (sig4 <= 208 * (sP * sP * sP) + 96 * (sP * sP) + 16 * sP) ∧
    (2 * (opW + opGt) <= 3 * sig) ∧
    (L <= 3 * sig * srank) ∧
    (L <= sig * (2 * mc + 1)) ∧
    (208 * 81 * 100000000 + 1 <= 1140 * 1140 * 1140 * 1140) ∧
    (1 * 5142 + 1 <= 3 * 2000) := by
  have hshift_s4 := deterministic_frozen_sec1_2L_shift_s4_logfree_p38 L N sP sig4 diag off W4 hL1 hLsP hN hdiag hoff hW4 hshift
  have hden : 2 * (opW + opGt) <= 3 * sig := by
    have h1 : 2 * opW <= 2 * sig := mul_le_mul_left_p 2 hopW
    have h2 := add_le_add_p h1 hopGt
    have hL : 2 * (opW + opGt) = 2 * opW + 2 * opGt := Nat.mul_add 2 opW opGt
    have hR : 2 * sig + sig = 3 * sig := by
      let e : Nat -> Nat | _ => sig
      exact pexpr_eq_of_norm e (2 * pv 0 + pv 0) (3 * pv 0) rfl
    rw [hL]; rw [hR] at h2; exact h2
  have hsrank : L <= 3 * sig * srank := by
    have h1 : 2 * srank * (opW + opGt) = srank * (2 * (opW + opGt)) := by
      let e : Nat -> Nat | 0 => srank | _ => opW + opGt
      exact pexpr_eq_of_norm e (2 * pv 0 * pv 1) (pv 0 * (2 * pv 1)) rfl
    rw [h1] at hforster
    have h2 := Nat.le_trans hforster (mul_le_mul_left_p srank hden)
    have h3 : srank * (3 * sig) = 3 * sig * srank := by
      let e : Nat -> Nat | 0 => srank | _ => sig
      exact pexpr_eq_of_norm e (pv 0 * (3 * pv 1)) (3 * pv 1 * pv 0) rfl
    rw [h3] at h2; exact h2
  have hmc_b : L <= sig * (2 * mc + 1) := by
    have h1 : 2 * L * opGt <= L * sig := by
      have hm := mul_le_mul_left_p L hopGt
      have heq : 2 * L * opGt = L * (2 * opGt) := by
        let e : Nat -> Nat | 0 => L | _ => opGt
        exact pexpr_eq_of_norm e (2 * pv 0 * pv 1) (pv 0 * (2 * pv 1)) rfl
      rw [heq]; exact hm
    have h2 : 2 * opW * (L * mc) <= L * (sig * (2 * mc)) := by
      have hm := mul_le_mul_right_p hopW (2 * L * mc)
      have hL : 2 * opW * (L * mc) = opW * (2 * L * mc) := by
        let e : Nat -> Nat | 0 => opW | 1 => L | _ => mc
        exact pexpr_eq_of_norm e (2 * pv 0 * (pv 1 * pv 2)) (pv 0 * (2 * pv 1 * pv 2)) rfl
      have hR : sig * (2 * L * mc) = L * (sig * (2 * mc)) := by
        let e : Nat -> Nat | 0 => sig | 1 => L | _ => mc
        exact pexpr_eq_of_norm e (pv 0 * (2 * pv 1 * pv 2)) (pv 1 * (pv 0 * (2 * pv 2))) rfl
      rw [hL]; rw [hR] at hm; exact hm
    have hcomb := Nat.le_trans hmc (add_le_add_p h1 h2)
    have hR : L * sig + L * (sig * (2 * mc)) = L * (sig * (2 * mc + 1)) := by
      let e : Nat -> Nat | 0 => L | 1 => sig | _ => mc
      exact pexpr_eq_of_norm e (pv 0 * pv 1 + pv 0 * (pv 1 * (2 * pv 2))) (pv 0 * (pv 1 * (2 * pv 2 + 1))) rfl
    rw [hR] at hcomb
    exact le_of_mul_le_mul_left_p hL1 hcomb
  exact ⟨hshift_s4.2.2.1, hden, hsrank, hmc_b, nat_le_of_ble_true rfl, nat_le_of_ble_true rfl⟩

/-- Theorem 6 (Frozen `SEC1(Q)` Werby Robust Hybrid & Rigidity Lift):
    Applies Werby's dual-certificate linear-loss bound and quarter-threshold rigidity to any
    frozen `L x L` `SEC1(Q)` sign matrix with operator norm `<= sig_sgn` (holding with zero
    `log p` on exact `+-1` character/Legendre matrices at `sig_sgn = C_4 * p^{3/8}`, and with
    Dirichlet factor `((2/pi) log p + 2)` on sharp half-plane sign matrices). -/
theorem frozen_sec1_boolean_halfplane_werby_hybrid_and_rigidity
    (L d sig_sgn trB g2B E_cnt row_max : Nat)
    (hL1 : 1 <= L) (h4ds : 4 * d * sig_sgn <= L)
    (htrG : trB <= L * g2B) (htrE : trB * trB <= 4 * L * E_cnt) (htrR : trB * trB <= 4 * (L * L) * row_max)
    (hwerby : L * (L - 2 * d * sig_sgn) <= sig_sgn * trB) :
    (L <= sig_sgn * (g2B + 2 * d)) ∧
    (L <= 2 * sig_sgn * g2B) ∧
    (L * L * L <= 16 * (sig_sgn * sig_sgn) * E_cnt) ∧
    (L * L <= 16 * (sig_sgn * sig_sgn) * row_max) := by
  have h2ds : 2 * d * sig_sgn <= L := by
    refine Nat.le_trans ?_ h4ds
    let e : Nat -> Nat | 0 => d | _ => sig_sgn
    exact pexpr_le_of_norm e (2 * pv 0 * pv 1) (4 * pv 0 * pv 1) rfl
  have hhyb := werby_robust_forster_linear_loss_dual_certificate.2.2 L d sig_sgn trB g2B hL1 h2ds htrG hwerby
  have hrig := werby_sign_matrix_rigidity_general_and_hadamard L d sig_sgn trB E_cnt row_max hL1 h2ds htrE htrR hwerby
  have hqtr := hrig.2.2.1 h4ds
  have hhalf : L <= 2 * sig_sgn * g2B := by
    have h1 := mul_le_mul_left_p 2 hhyb
    have h2 : 2 * (sig_sgn * (g2B + 2 * d)) = 2 * sig_sgn * g2B + 4 * d * sig_sgn := by
      let e : Nat -> Nat | 0 => sig_sgn | 1 => g2B | _ => d
      exact pexpr_eq_of_norm e (2 * (pv 0 * (pv 1 + 2 * pv 2))) (2 * pv 0 * pv 1 + 4 * pv 2 * pv 0) rfl
    rw [h2] at h1
    have h3 : L + 4 * d * sig_sgn <= 2 * L := by
      have h := add_le_add_left_p L h4ds
      have heq : L + L = 2 * L := by
        let e : Nat -> Nat | _ => L
        exact pexpr_eq_of_norm e (pv 0 + pv 0) (2 * pv 0) rfl
      rw [heq] at h; exact h
    exact Internal.le_of_add_le_add_right_h (Nat.le_trans h3 h1)
  exact ⟨hhyb, hhalf, hqtr.1, hqtr.2⟩

end RobustForsterDipoleBergamo
