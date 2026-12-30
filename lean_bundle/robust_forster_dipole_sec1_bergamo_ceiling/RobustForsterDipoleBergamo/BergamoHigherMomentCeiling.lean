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

private theorem natPowG_pos_p (b n : Nat) (hb1 : 1 <= b) : 1 <= natPowG b n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ k ih =>
      dsimp [natPowG]
      have h := mul_le_mul_p ih hb1
      rw [Nat.one_mul] at h; exact h

private theorem natPowG_strict_mono_exp (b m n : Nat) (hb2 : 2 <= b) (hmn : m + 1 <= n) :
    natPowG b m + 1 <= natPowG b n := by
  have hb1 : 1 <= b := Nat.le_trans (nat_le_of_ble_true rfl) hb2
  have hpos : 1 <= natPowG b m := natPowG_pos_p b m hb1
  have h1 : natPowG b m + 1 <= natPowG b m * 2 := by
    have heq : natPowG b m * 2 = natPowG b m + natPowG b m := by
      let e : Nat -> Nat | _ => natPowG b m
      exact pexpr_eq_of_norm e (pv 0 * 2) (pv 0 + pv 0) rfl
    rw [heq]; exact add_le_add_left_p (natPowG b m) hpos
  have h2 : natPowG b m * 2 <= natPowG b (m + 1) := by
    dsimp [natPowG]; exact mul_le_mul_left_p (natPowG b m) hb2
  have h3 : natPowG b (m + 1) <= natPowG b n := natPowG_mono_exp b (m + 1) n hb1 hmn
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- Theorem 7 (Universal Fixed-Domain Higher-Moment Bergamo Sign-Rank Ceiling `r <= N^{1/4}` & Equality Rigidity):
    For ANY fixed-domain `M x m` (`M * m = N`, `1 <= N`) matrix and ANY moment order `p_mom >= 1`,
    from Bergamo (`2612.09473v2` `th:moment`) combined with the single-basis bound `K_p^2 >= gamma^2`
    (`r^{p+1} <= M^p`) and single-column alignment `K_p^{2p} >= M^p*gamma^{2p}/m` (`r^{p+1} <= m`), proves:
      1. Exact fixed-domain exponent cap `r^{(p+1)^2} <= N^p`,
      2. Universal dominance `4 * p <= (p + 1)^2` for ALL `p`, with STRICT `<` whenever `p >= 2`
         (proving `p = 1` classical Forster is the unique maximizer of `p/(p+1)^2`),
      3. Universal `N^{1/4}` ceiling `r^4 <= N` for EVERY integer `p >= 1` and EVERY split `M*m = N`,
      4. Discrete equality classification (`N >= 2`, `r^4 = N`): forces `p_mom = 1`, `M = r^2`, and
         `m = r^2` (forcing square aspect ratio `M = m = sqrt(N)` alongside analytic Hadamard rigidity). -/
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
    (r * r * r * r <= N) ∧
    (2 <= N -> r * r * r * r = N -> p_mom = 1 ∧ M = r * r ∧ m = r * r) := by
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
  have h4pow : natPowG (r * r * r * r) ((p_mom + 1) * (p_mom + 1)) <= natPowG N (4 * p_mom) := by
    have h4 := TrevIuEffectiveQuarterTower.Internal.natPowG_mono_base
      (natPowG r ((p_mom + 1) * (p_mom + 1))) (natPowG N p_mom) 4 hprod
    rw [← TrevIuEffectiveQuarterTower.Internal.natPowG_mul, ← TrevIuEffectiveQuarterTower.Internal.natPowG_mul] at h4
    have hcomm1 : ((p_mom + 1) * (p_mom + 1)) * 4 = 4 * ((p_mom + 1) * (p_mom + 1)) := Nat.mul_comm _ 4
    have hcomm2 : p_mom * 4 = 4 * p_mom := Nat.mul_comm _ 4
    rw [hcomm1, hcomm2, TrevIuEffectiveQuarterTower.Internal.natPowG_mul, natPowG_4] at h4
    exact h4
  have hr4 : r * r * r * r <= N := by
    have hk_pos : 1 <= (p_mom + 1) * (p_mom + 1) := by
      have h1 : 1 <= p_mom + 1 := Nat.le_trans hp1 (le_add_right_p p_mom 1)
      have h := mul_le_mul_p h1 h1; rw [Nat.one_mul] at h; exact h
    have hNmono := natPowG_mono_exp N (4 * p_mom) ((p_mom + 1) * (p_mom + 1)) hN1 h4p_le
    exact natPowG_le_of_pow_le hk_pos (Nat.le_trans h4pow hNmono)
  refine ⟨hprod, h4p_le, h4p_strict, hr4, ?_⟩
  intro hN2 hr4eq
  have hp_eq : p_mom = 1 := by
    cases Nat.lt_or_ge 1 p_mom with
    | inr hle1 => exact Nat.le_antisymm hle1 hp1
    | inl hge2 =>
        have hstrict := natPowG_strict_mono_exp N (4 * p_mom) ((p_mom + 1) * (p_mom + 1)) hN2 (h4p_strict hge2)
        rw [hr4eq] at h4pow
        exact False.elim (Nat.not_succ_le_self (natPowG N (4 * p_mom)) (Nat.le_trans hstrict h4pow))
  have hr2_pos : 1 <= r * r := by
    cases r with
    | zero =>
        have h0 : 0 = N := hr4eq
        rw [← h0] at hN2
        exact False.elim (Nat.not_succ_le_zero 1 hN2)
    | succ k =>
        let e : Nat -> Nat | _ => k
        exact pexpr_le_of_norm e 1 ((pv 0 + 1) * (pv 0 + 1)) rfl
  have hr2_M : r * r <= M := by
    rw [hp_eq] at hbasis
    dsimp [natPowG] at hbasis
    rw [Nat.one_mul, Nat.one_mul] at hbasis
    exact hbasis
  have hr2_m : r * r <= m := by
    rw [hp_eq] at hcol
    dsimp [natPowG] at hcol
    rw [Nat.one_mul] at hcol
    exact hcol
  have hMm_r4 : M * m = (r * r) * (r * r) := by
    have heq : r * r * r * r = (r * r) * (r * r) := by
      let e : Nat -> Nat | _ => r
      exact pexpr_eq_of_norm e (pv 0 * pv 0 * pv 0 * pv 0) ((pv 0 * pv 0) * (pv 0 * pv 0)) rfl
    rw [hMm, ← hr4eq, heq]
  have hM_eq : M = r * r := by
    cases Nat.le_total M (r * r) with
    | inl hle => exact Nat.le_antisymm hle hr2_M
    | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq => exact heq.symm
        | inr hlt =>
            have h1 := mul_le_mul_p hlt hr2_m
            rw [hMm_r4] at h1
            have h2 : (r * r) * (r * r) + 1 <= (r * r + 1) * (r * r) := by
              have heq : (r * r + 1) * (r * r) = (r * r) * (r * r) + r * r := by
                let e : Nat -> Nat | _ => r * r
                exact pexpr_eq_of_norm e ((pv 0 + 1) * pv 0) (pv 0 * pv 0 + pv 0) rfl
              rw [heq]; exact add_le_add_left_p ((r * r) * (r * r)) hr2_pos
            exact False.elim (Nat.not_succ_le_self ((r * r) * (r * r)) (Nat.le_trans h2 h1))
  have hm_eq : m = r * r := by
    cases Nat.le_total m (r * r) with
    | inl hle => exact Nat.le_antisymm hle hr2_m
    | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq => exact heq.symm
        | inr hlt =>
            have h1 := mul_le_mul_p hr2_M hlt
            rw [hMm_r4] at h1
            have h2 : (r * r) * (r * r) + 1 <= (r * r) * (r * r + 1) := by
              have heq : (r * r) * (r * r + 1) = (r * r) * (r * r) + r * r := by
                let e : Nat -> Nat | _ => r * r
                exact pexpr_eq_of_norm e (pv 0 * (pv 0 + 1)) (pv 0 * pv 0 + pv 0) rfl
              rw [heq]; exact add_le_add_left_p ((r * r) * (r * r)) hr2_pos
            exact False.elim (Nat.not_succ_le_self ((r * r) * (r * r)) (Nat.le_trans h2 h1))
  exact ⟨hp_eq, hM_eq, hm_eq⟩

/-- Theorem 8 (Unified 3-Way `N^{1/4}` Ceiling Arithmetic & `m >= 3` Target Exponent Comparison):
    Certifies the exact exponent inequalities behind the three fixed-domain `N^{1/4}` ceilings
    together with the target exponent comparison `(m-1)/(2*m) > 1/4` for `m >= 3` (which motivates
    seeking genuine `m >= 3` multilinear cancellation, without claiming an unconditional multilinear
    correlation theorem for arbitrary tensors):
      1. 2-party Frobenius / Parseval (`L^2 <= L * op2 -> L <= op2`),
      2. `m = 3` Kikuchi realignment (`M*(M^3 + M^2*u^3) <= 2*u^9`),
      3. All-`p` Bergamo fixed-domain higher-moment ceiling (`4*p <= (p+1)^2`),
      4. Target `m`-block exponent inequality: for EVERY `m >= 3`,
         `m + 1 <= 2*(m - 1)` and `2*(m - 1) + 1 <= 2*m`. -/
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
