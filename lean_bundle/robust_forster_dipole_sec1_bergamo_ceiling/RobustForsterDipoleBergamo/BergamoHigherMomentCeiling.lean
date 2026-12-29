-- Paper XLIV Leaf 4 (Theorems 7-8):
-- Direct Kill-Check Formalization of William Bergamo (`hexagon:2612.09473v2`) Higher-Moment
-- Fixed-Domain Sign-Rank Ceiling (`r^{(p+1)^2} <= N^p`, `r^4 <= N` for ALL `p >= 1`),
-- Unified 3-Way `N^{1/4}` (`2^{64}` at `256`-bit) Ceiling (Forster + `m=3` Kikuchi + All-`p` Bergamo),
-- and Timothy Werby (`hexagon:2612.01160v3`) `m >= 3` Multilinear Escape Exponent `(m-1)/(2m) > 1/4`.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.EffectivePrimeTower
import TrevIuEffectiveQuarterTower.DeterministicFrozenSec1Shift
import RobustForsterDipoleBergamo.WerbyRobustForsterCore

namespace RobustForsterDipoleBergamo

open TrevIuEffectiveQuarterTower
open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private theorem natPowG_mul_base (a b n : Nat) : natPowG (a * b) n = natPowG a n * natPowG b n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp [natPowG]
      rw [ih]
      let e : Nat -> Nat | 0 => natPowG a k | 1 => natPowG b k | 2 => a | _ => b
      exact pexpr_eq_of_norm e ((pv 0 * pv 1) * (pv 2 * pv 3)) ((pv 0 * pv 2) * (pv 1 * pv 3)) rfl

private theorem natPowG_mono_exp (b m n : Nat) (hb1 : 1 <= b) (hmn : m <= n) :
    natPowG b m <= natPowG b n := by
  let d := n - m
  have hn : n = m + d := (Internal.add_sub_of_le_h hmn).symm
  rw [hn, TrevIuEffectiveQuarterTower.Internal.natPowG_add]
  have hd_pos : 1 <= natPowG b d := by
    induction d with
    | zero => exact Nat.le.refl
    | succ k ih =>
        dsimp [natPowG]
        have h := mul_le_mul_p ih hb1
        rw [Nat.one_mul] at h; exact h
  have hm := mul_le_mul_left_p (natPowG b m) hd_pos
  rw [Nat.mul_one] at hm; exact hm

private theorem natPowG_le_of_pow_le {a b k : Nat} (hk : 1 <= k) (h : natPowG a k <= natPowG b k) :
    a <= b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
      cases Nat.eq_or_lt_of_le hba with
      | inl heq => rw [heq]; exact Nat.le.refl
      | inr hlt =>
          have hstrict := TrevIuEffectiveQuarterTower.Internal.natPowG_strict_mono_base b a k hk hlt
          have hbad := Nat.le_trans hstrict h
          exact False.elim (Nat.not_succ_le_self (natPowG b k) hbad)

private theorem natPowG_4 (x : Nat) : natPowG x 4 = x * x * x * x := by
  dsimp [natPowG]; rw [Nat.one_mul]

/-- Theorem 7 (Universal Fixed-Domain Higher-Moment Bergamo Sign-Rank Ceiling `r <= N^{1/4}`):
    For ANY fixed-domain `M x m` (`M * m = N`, `1 <= N`) sign matrix and ANY moment order `p_mom >= 1`,
    from Bergamo (`2612.09473v2` `th:moment`) combined with the single-basis bound `K_p^2 >= 1`
    (`r^{p+1} <= M^p`) and single-column alignment `K_p^{2p} >= M^p/m` (`r^{p+1} <= m`), proves:
      1. Exact fixed-domain exponent cap `r^{(p+1)^2} <= N^p`,
      2. Universal dominance `4 * p <= (p + 1)^2` for ALL `p`, with STRICT `<` whenever `p >= 2`
         (proving `p = 1` classical Forster is the unique maximizer of `p/(p+1)^2`),
      3. Universal `N^{1/4}` ceiling `r^4 <= N` for EVERY integer `p >= 1` and EVERY split `M*m = N`. -/
theorem bergamo_fixed_domain_higher_moment_ceiling_le_1_4
    (M m N r p_mom : Nat)
    (hN1 : 1 <= N)
    (hp1 : 1 <= p_mom)
    (hMm : M * m = N)
    (hbasis : natPowG r (p_mom + 1) <= natPowG M p_mom)
    (hcol : natPowG r (p_mom + 1) <= m) :
    (natPowG r ((p_mom + 1) * (p_mom + 1)) <= natPowG N p_mom) ∧
    (4 * p_mom <= (p_mom + 1) * (p_mom + 1)) ∧
    (2 <= p_mom -> 4 * p_mom + 1 <= (p_mom + 1) * (p_mom + 1)) ∧
    (r * r * r * r <= N) := by
  have hcol_p : natPowG (natPowG r (p_mom + 1)) p_mom <= natPowG m p_mom :=
    TrevIuEffectiveQuarterTower.Internal.natPowG_mono_base (natPowG r (p_mom + 1)) m p_mom hcol
  rw [← TrevIuEffectiveQuarterTower.Internal.natPowG_mul] at hcol_p
  have hprod := mul_le_mul_p hbasis hcol_p
  rw [← TrevIuEffectiveQuarterTower.Internal.natPowG_add, ← natPowG_mul_base, hMm] at hprod
  have hexp_eq : (p_mom + 1) + (p_mom + 1) * p_mom = (p_mom + 1) * (p_mom + 1) := by
    let e : Nat -> Nat | _ => p_mom
    exact pexpr_eq_of_norm e ((pv 0 + 1) + (pv 0 + 1) * pv 0) ((pv 0 + 1) * (pv 0 + 1)) rfl
  rw [hexp_eq] at hprod
  have h4p_le : 4 * p_mom <= (p_mom + 1) * (p_mom + 1) := by
    cases p_mom with
    | zero => exact nat_le_of_ble_true rfl
    | succ k =>
        let e : Nat -> Nat | _ => k
        exact pexpr_le_of_norm e (4 * (pv 0 + 1)) ((pv 0 + 1 + 1) * (pv 0 + 1 + 1)) rfl
  have h4p_strict : 2 <= p_mom -> 4 * p_mom + 1 <= (p_mom + 1) * (p_mom + 1) := by
    intro h2
    let k := p_mom - 2
    have hp : p_mom = k + 2 := (Internal.sub_add_cancel_h h2).symm
    rw [hp]
    let e : Nat -> Nat | _ => k
    exact pexpr_le_of_norm e (4 * (pv 0 + 2) + 1) ((pv 0 + 2 + 1) * (pv 0 + 2 + 1)) rfl
  have hr4 : r * r * r * r <= N := by
    have hk_pos : 1 <= (p_mom + 1) * (p_mom + 1) := by
      have h1 : 1 <= p_mom + 1 := Nat.le_trans hp1 (le_add_right_p p_mom 1)
      have h := mul_le_mul_p h1 h1; rw [Nat.one_mul] at h; exact h
    have h4pow := TrevIuEffectiveQuarterTower.Internal.natPowG_mono_base
      (natPowG r ((p_mom + 1) * (p_mom + 1))) (natPowG N p_mom) 4 hprod
    rw [← TrevIuEffectiveQuarterTower.Internal.natPowG_mul, ← TrevIuEffectiveQuarterTower.Internal.natPowG_mul] at h4pow
    have hcomm1 : ((p_mom + 1) * (p_mom + 1)) * 4 = 4 * ((p_mom + 1) * (p_mom + 1)) :=
      Nat.mul_comm _ 4
    have hcomm2 : p_mom * 4 = 4 * p_mom := Nat.mul_comm _ 4
    rw [hcomm1, hcomm2, TrevIuEffectiveQuarterTower.Internal.natPowG_mul] at h4pow
    have hNmono := natPowG_mono_exp N (4 * p_mom) ((p_mom + 1) * (p_mom + 1)) hN1 h4p_le
    have hcomb := Nat.le_trans h4pow hNmono
    have hr_le := natPowG_le_of_pow_le hk_pos hcomb
    rw [natPowG_4] at hr_le; exact hr_le
  exact ⟨hprod, h4p_le, h4p_strict, hr4⟩

/-- Theorem 8 (Unified 3-Way `N^{1/4}` Fixed-Domain Ceiling & Werby `m >= 3` Multilinear Escape):
    Unifies all three fixed-domain `N^{1/4}` (`2^{64}` at `256`-bit) ceilings into one theorem:
      1. 2-party Frobenius / Parseval (`L^2 <= L * op2 -> L <= op2`),
      2. `m = 3` Kikuchi realignment (`M*(M^3 + M^2*u^3) <= 2*u^9`),
      3. All-`p` Bergamo fixed-domain higher-moment ceiling (`4*p <= (p+1)^2`),
      4. Werby (`2612.01160v3`) `m`-block multilinear escape: for EVERY `m >= 3`,
         `m + 1 <= 2*(m - 1)` (strictly beating `1/4` via `(m - 1)/(2*m) > 1/4`, reaching `1/3` at `m=3`,
         `3/8` at `m=4`, and tending to `1/2` as `m -> infinity`). -/
theorem werby_mblock_multilinear_escape_and_unified_quarter_ceiling :
    (∀ L op2 : Nat, 1 <= L -> L * L <= L * op2 -> L <= op2) ∧
    (∀ u : Nat, 1 <= u ->
      let M := u * u
      M * (M * M * M + M * M * (u * u * u)) <= 2 * (u * u * u * u * u * u * u * u * u)) ∧
    (∀ p_mom : Nat, 4 * p_mom <= (p_mom + 1) * (p_mom + 1)) ∧
    (∀ m : Nat, 3 <= m -> m + 1 <= 2 * (m - 1) ∧ 2 * (m - 1) + 1 <= 2 * m) := by
  have hceil_p43 := universal_mparty_parseval_kikuchi_ceiling_and_7class_obstruction
  refine ⟨hceil_p43.1, hceil_p43.2.1, ?_, ?_⟩
  · intro p_mom
    cases p_mom with
    | zero => exact nat_le_of_ble_true rfl
    | succ k =>
        let e : Nat -> Nat | _ => k
        exact pexpr_le_of_norm e (4 * (pv 0 + 1)) ((pv 0 + 1 + 1) * (pv 0 + 1 + 1)) rfl
  · intro m hm3
    let k := m - 3
    have hm : m = k + 3 := (Internal.sub_add_cancel_h hm3).symm
    have hsub : m - 1 = k + 2 := by
      rw [hm]
      have heq : k + 3 = (k + 2) + 1 := by
        let e : Nat -> Nat | _ => k
        exact pexpr_eq_of_norm e (pv 0 + 3) ((pv 0 + 2) + 1) rfl
      rw [heq]; exact add_sub_cancel_p (k + 2) 1
    rw [hsub, hm]
    constructor
    · let e : Nat -> Nat | _ => k
      exact pexpr_le_of_norm e ((pv 0 + 3) + 1) (2 * (pv 0 + 2)) rfl
    · let e : Nat -> Nat | _ => k
      exact pexpr_le_of_norm e (2 * (pv 0 + 2) + 1) (2 * (pv 0 + 3)) rfl

end RobustForsterDipoleBergamo
