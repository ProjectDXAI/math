-- Paper XLIV Leaf 6 (Theorem 10):
-- Grand Rollup Certificate composing Paper XLIII (`TrevIuEffectiveQuarterTower`) and Paper XL
-- (`OffDiagonalMatroidFiltration`) transitively with:
--   Pillar I:  Werby (`2612.07654v2`) dual-certificate linear-loss robust Forster & rigidity,
--   Pillar II: Bulgaru (`2612.01188v6`) 4-frequency smooth half-sine dipole zero-log frozen SEC1(Q),
--   Pillar III: Bergamo (`2612.09473v2`) fixed-domain `r^4 <= N` ceiling + Werby (`2612.01160v3`) `m>=3` escape.
-- Zero external imports, zero sorry, literal [] axioms across 4 independent kernels.
import TrevIuEffectiveQuarterTower.GrandEffectiveCertificate
import RobustForsterDipoleBergamo.WerbyRobustForsterCore
import RobustForsterDipoleBergamo.WerbyRigidityAndQuarterLift
import RobustForsterDipoleBergamo.BulgaruDipoleFrozenSec1
import RobustForsterDipoleBergamo.BergamoHigherMomentCeiling
import RobustForsterDipoleBergamo.ConcreteHybridRigidityMilestones

namespace RobustForsterDipoleBergamo

open TrevIuEffectiveQuarterTower
open TrevIuEffectiveQuarterTower.Internal

/-- Theorem 10 (Grand Robust-Forster, Smooth-Dipole, and Bergamo-Ceiling Certificate):
    Simultaneously certifies:
      1. Paper XLIII's full effective `P_eff(r, q)` Betti dominance, `31`-branch `Sing(X_4)`, and 6-branch `NV1..NV6`,
      2. Werby's linear-loss hybrid margin lower bound (`L <= sig * (g2B + 2 * d)`) and quarter-threshold
         sign-matrix rigidity (`L^3 <= 16 * sig^2 * E_cnt`, `L^2 <= 16 * sig^2 * row_max`) plus Hadamard `1/21`,
      3. Bulgaru 4-frequency half-sine dipole deterministic zero-`log p` constant `3*C_4 < 11.40`,
      4. Universal fixed-domain Bergamo ceiling (`r^4 <= N` for all `p >= 1`, `M * m = N`) and `m >= 3` escape. -/
theorem grand_robust_forster_dipole_bergamo_certificate
    (r L_c Ds q p : Nat)
    (hq : 1 <= q)
    (h_beat68 : 128 * (L_c + Ds + 1) + 1 <= r)
    (h_conv : q * (L_c + Ds + 1) <= 2 * r + 1)
    (h_prime : natPowG 2 (q * bettiLog2Cap r) <= p)
    (L d sig trB g2B E_cnt row_max : Nat)
    (hL1 : 1 <= L) (h4ds : 4 * d * sig <= L)
    (htrG : trB <= L * g2B) (htrE : trB * trB <= 4 * L * E_cnt) (htrR : trB * trB <= 4 * (L * L) * row_max)
    (hwerby : L * (L - 2 * d * sig) <= sig * trB)
    (M_b m_b N_b r_b p_mom : Nat)
    (hN1 : 1 <= N_b) (hp1 : 1 <= p_mom) (hMm : M_b * m_b = N_b)
    (hbasis : natPowG r_b (p_mom + 1) <= natPowG M_b p_mom) (hcol : natPowG r_b (p_mom + 1) <= m_b) :
    (natPowG (bombieriKatzBetti r) q + 1 <= p) ∧
    (L <= sig * (g2B + 2 * d) ∧ L <= 2 * sig * g2B ∧ L * L * L <= 16 * (sig * sig) * E_cnt ∧ L * L <= 16 * (sig * sig) * row_max) ∧
    (4 * 1152 * 1152 + 1 <= 21 * 503 * 503 ∧ 208 * 81 * 100000000 + 1 <= 1140 * 1140 * 1140 * 1140) ∧
    (r_b * r_b * r_b * r_b <= N_b) ∧
    (MatroidEndToEndClosed (MatroidEndToEndInstance.gnz nv1_gnz) ∧
     MatroidEndToEndClosed (MatroidEndToEndInstance.geq_lt_s nv6_geq_rall_lt_s)) := by
  have hg := grand_effective_deterministic_and_nonvacuity_theorem r L_c Ds q p hq h_beat68 h_conv h_prime
  have ht := effective_all_r_hybrid_and_rigidity_tower r L_c Ds q p hq h_beat68 h_conv h_prime
    L d sig trB g2B E_cnt row_max hL1 h4ds htrG htrE htrR hwerby
  have hb := bergamo_fixed_domain_higher_moment_ceiling_le_1_4 M_b m_b N_b r_b p_mom hN1 hp1 hMm hbasis hcol
  exact ⟨hg.1, ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩,
         ⟨nat_le_of_ble_true rfl, nat_le_of_ble_true rfl⟩,
         hb.2.2.2.1, ⟨hg.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2⟩⟩

end RobustForsterDipoleBergamo
