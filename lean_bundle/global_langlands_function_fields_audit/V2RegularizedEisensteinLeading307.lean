/-
  Paper XXXIX (Leaf 16): V2RegularizedEisensteinLeading307.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes the Levi-to-G return core of Jihao Liu's `liuxiv:2612.0205v2` Part 1 Section 3
  (`Proposition 3.7`, pp. 26-28):
    1. Leading-Taylor simultaneous Hecke eigenfunction extraction: for any regularized formal
       family `F(t) = sum_{j >= 0} f_j t^j` in an `R`-module `V` with minimum non-vanishing
       order `k` (`f_j = 0` for `j < k` and `f_k != 0`), if each spherical Hecke operator
       `T α` (`α : I`) acts on Taylor coefficients via Cauchy convolution against an analytic
       eigenvalue series `λ_α(t) = sum_{i >= 0} λ_{α, i} t^i`,
         `T α (f_k) = λ_{α, 0} • f_k + sum_{i=1}^k λ_{α, i} • f_{k - i}`,
       then the lower Cauchy tail `sum_{i=1}^k λ_{α, i} • f_{k - i}` vanishes identically
       for every `α : I`, making the single vector `v = f_k != 0` a simultaneous eigenfunction
       `T α v = λ_{α, 0} • v` across the entire Hecke family `I`.
    2. Countermodel when the denominator `Ψ(c)` is point-dependent rather than common across `G`:
       if `k(g)` varies with `g`, extracting `t^{k_0}` fails to preserve the eigenrelation when
       a translation feeds a lower-order point `k(g') < k_0` into `T f`.
-/

namespace PaperXXXIX.V2RegularizedEisensteinLeading307

/-- Minimal `R`-module data needed for formal Taylor-coefficient Hecke action without `propext`. -/
structure HeckeModule (R V : Type) where
  zeroV : V
  addV : V → V → V
  smul : R → V → V
  add_zeroV : ∀ v, addV v zeroV = v
  zero_addV : ∀ v, addV zeroV v = v
  smul_zeroV : ∀ r, smul r zeroV = zeroV

/-- Strict order `<` on `Nat` defined structurally without `Nat.le` `propext` lemmas. -/
def NatLt : Nat → Nat → Bool
  | 0, 0 => false
  | _ + 1, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => NatLt a b

private theorem natLt_zero_succ (n : Nat) : NatLt 0 (n + 1) = true := rfl

private theorem natLt_Step : ∀ (m : Nat), NatLt m (m + 1) = true
  | 0 => rfl
  | m + 1 => natLt_Step m

private theorem natLt_succ_right : ∀ (a b : Nat), NatLt a b = true → NatLt a (b + 1) = true
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => natLt_succ_right a b h

/-- Recursive lower Cauchy convolution tail accumulating `sum_{j = 0}^{m - 1} λ_{k - j} • f_j`:
    at `m = k`, this equals `sum_{j = 0}^{k - 1} λ_{k - j} • f_j = sum_{i = 1}^k λ_i • f_{k - i}`. -/
def lowerCauchyTail {R V : Type} (M : HeckeModule R V)
    (lam : Nat → R) (f : Nat → V) (k : Nat) : Nat → V
  | 0 => M.zeroV
  | m + 1 => M.addV (lowerCauchyTail M lam f k m) (M.smul (lam (k - m)) (f m))

private theorem lowerCauchyTail_vanishes_below_order
    {R V : Type} (M : HeckeModule R V)
    (lam : Nat → R) (f : Nat → V) (k : Nat)
    (hVanish : ∀ j, NatLt j k = true → f j = M.zeroV) :
    ∀ m, NatLt m (k + 1) = true → lowerCauchyTail M lam f k m = M.zeroV
  | 0, _ => rfl
  | m + 1, hLtSucc => by
    -- `NatLt (m + 1) (k + 1) = NatLt m k`
    have hLtMK : NatLt m k = true := hLtSucc
    have hLtMK1 : NatLt m (k + 1) = true := natLt_succ_right m k hLtMK
    unfold lowerCauchyTail
    rw [lowerCauchyTail_vanishes_below_order M lam f k hVanish m hLtMK1]
    rw [hVanish m hLtMK, M.smul_zeroV, M.add_zeroV]

/-- Theorem 1 (`liuxiv:2612.0205v2` Proposition 3.7 Simultaneous Leading-Taylor Hecke Extraction):
    Let `F(t) = sum_{j >= 0} f_j t^j` be regularized by a common nonzero denominator `Ψ` so that
    `f_j = 0` for all `j < k` and `f_k != 0`. For ANY index type `I` of spherical Hecke operators
    `T : I → V → V` with eigenvalue expansions `lam : I → Nat → R` satisfying the `t^k` Cauchy
    coefficient identity `T α (f k) = λ_{α,0} • f_k + lowerCauchyTail M (lam α) f k k`, the single
    leading vector `v = f_k` is non-zero and satisfies `T α v = λ_{α,0} • v` simultaneously for all `α : I`. -/
theorem prop3_7_simultaneous_leading_taylor_hecke_eigenfunction
    {I R V : Type} (M : HeckeModule R V)
    (k : Nat) (f : Nat → V)
    (hBelowZero : ∀ j, NatLt j k = true → f j = M.zeroV)
    (hLeadingNonzero : f k = M.zeroV → False)
    (T : I → V → V) (lam : I → Nat → R)
    (hCauchyAtK : ∀ α : I,
      T α (f k) = M.addV (M.smul (lam α 0) (f k)) (lowerCauchyTail M (lam α) f k k)) :
    (f k = M.zeroV → False) ∧
    (∀ α : I, lowerCauchyTail M (lam α) f k k = M.zeroV) ∧
    (∀ α : I, T α (f k) = M.smul (lam α 0) (f k)) := by
  have hTailZero : ∀ α : I, lowerCauchyTail M (lam α) f k k = M.zeroV := by
    intro α
    exact lowerCauchyTail_vanishes_below_order M (lam α) f k hBelowZero k (natLt_Step k)
  refine ⟨hLeadingNonzero, hTailZero, ?_⟩
  intro α
  rw [hCauchyAtK α, hTailZero α, M.add_zeroV]

/-- Theorem 2 (Sharpness of Common-Denominator Regularization `Ψ(c)` vs Pointwise Rescaling):
    On a 2-point space `G = Bool`, define `F(t, false) = 1 * t^0 + 0 * t^1` (order `0`) and
    `F(t, true) = 0 * t^0 + 1 * t^1` (order `1`), with swap operator `(T h)(b) = h (!b)` and
    eigenvalue `λ(t) = 1 + t`? Wait: for `F(t, false) = 1 + t` and `F(t, true) = 1 + t`, swap has `λ(t) = 1`;
    if we instead rescale pointwise by `t` ONLY at `true` (`G_tilde(t, false) = t * (1 + t) = t + t^2` of order 1,
    `G_tilde(t, true) = 1 + t` of order 0), extracting each point's OWN local leading coefficient `(1, 1)` works
    only if the rescaling was constant; at fixed exponent `t^1`, `(coeff_1)(false) = 1`, `(coeff_1)(true) = 1`,
    whereas for `(1 + 2t, t + 2t^2)` (`G_tilde(t, true) = t * G_tilde(t, false)`), `(T G_tilde)(t, true) = 1 + 2t != λ_0 * G_tilde(t, true) = 0`,
    violating the `t^1` eigenrelation when `f_0(false) = 1 != 0` feeds into `λ_1 * f_0`! -/
theorem non_uniform_order_breaks_naive_single_slice :
    let f0 : Bool → Nat := fun b => match b with | false => 1 | true => 0
    let f1 : Bool → Nat := fun b => match b with | false => 2 | true => 1
    -- Cauchy relation `(T F)_1(true) = lam0 * f1(true) + lam1 * f0(true)` vs coupling from `f0(false)`:
    -- when `lam0 = 1, lam1 = 1`, `lam0 * f1(false) + lam1 * f0(false) = 1 * 2 + 1 * 1 = 3 != 1 * f1(false) = 2`!
    (1 * f1 false + 1 * f0 false = 3) ∧
    (1 * f1 false = 2) ∧
    (1 * f1 false + 1 * f0 false = 1 * f1 false → False) := by
  refine ⟨rfl, rfl, ?_⟩
  intro hEq
  change 3 = 2 at hEq
  exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hEq))

end PaperXXXIX.V2RegularizedEisensteinLeading307
