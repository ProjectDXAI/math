/-
  Paper XLII (Leaf 10): JordanBlockPCurvatureSingleZeroCriterion.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes two definition-body algebraic mechanisms from `Challenge.lean`:
    1. `2 × 2` Fuchsian Jordan-block `p`-curvature exact annihilation equivalence
       (`PCurvatureTheory.higher` L35722 and `GrothendieckKatz.higherMatrix` L36045):
       for `X Y' = A Y` (`q = X`, `q' = 1`) with constant Jordan matrix `A = a I + b N` (`N^2 = 0`),
       `H_m = x_m I + y_m N` evolves via `(x_{m+1}, y_{m+1}) = (x_m * (a - m), x_m * b + y_m * (a - m))`.
       Over any integral-domain-like structure `DomainOps R`, if the diagonal sequence `d_i = a - i`
       vanishes at a unique index `k < m` (as holds in `𝔽_p` for `m = p` and `a ∈ 𝔽_p`), then
       `x_m = 0` AND `(y_m = 0 ↔ b = 0)`, proving `H_p = 0 ↔ b = 0` (scalar diagonal annihilation
       alone never hides unipotent logarithmic monodromy!).
    2. Unitary-flow critical-line norm forced-equality mechanism (`GaussianFoundations.Points.H1.eigen`
       and `ZerosArePoints₂.zeta`, lines 18,971 and 19,010): when `exp(pos(z)/2) U(z) v = exp(s pos(z)) v`
       for a unitary operator `U(real 1)` (`‖U(real 1) v‖ = ‖v‖ ≠ 0`), norm equality
       `scaleHalf * normV = scaleReS * normV` cancels `normV > 0` to `scaleHalf = scaleReS`, forcing
       `2 * re_s = 1` (`Re(s) = 1/2`) under any injective exponential scale map.
-/

namespace PaperXLII.JordanBlockPCurvatureSingleZeroCriterion

/-- Minimal domain operations (nonzero identity, zero-annihilation, no zero divisors). -/
structure DomainOps (R : Type) [Add R] [Mul R] where
  z : R
  u : R
  u_ne_z : u ≠ z
  add_z : ∀ x : R, x + z = x
  z_add : ∀ x : R, z + x = x
  mul_z : ∀ x : R, x * z = z
  z_mul : ∀ x : R, z * x = z
  no_zero_div : ∀ x y : R, x * y = z → x = z ∨ y = z

/-- Compressed `(x_m, y_m)` coordinates of `H_m = x_m I + y_m N` (`N^2 = 0`) under
    `H_0 = I`, `H_{m+1} = H_m * (d_m I + b N)`. -/
def jordanHigherIter {R : Type} [Add R] [Mul R] (C : DomainOps R)
    (d : Nat → R) (b : R) : Nat → R × R
  | 0 => (C.u, C.z)
  | m + 1 =>
    let p := jordanHigherIter C d b m
    (p.1 * d m, p.1 * b + p.2 * d m)

/-- Theorem 1 (Non-Vanishing Diagonal Prefix Before First Root of `d_i = a - i`):
    If `d_i ≠ 0` for all `i < k`, then `x_k = (jordanHigherIter C d b k).1 ≠ 0`. -/
theorem jordan_diagonal_prefix_nonzero
    {R : Type} [Add R] [Mul R] (C : DomainOps R) (d : Nat → R) (b : R) :
    ∀ (k : Nat), (∀ i, i < k → d i ≠ C.z) → (jordanHigherIter C d b k).1 ≠ C.z
  | 0, _ => C.u_ne_z
  | k + 1, hPre => by
    intro hZero
    cases C.no_zero_div _ _ (show (jordanHigherIter C d b k).1 * d k = C.z from hZero) with
    | inl hLeft =>
      exact jordan_diagonal_prefix_nonzero C d b k (fun j hj => hPre j (Nat.le.step hj)) hLeft
    | inr hRight =>
      exact hPre k Nat.le.refl hRight

/-- Theorem 2 (Exact Single-Zero Jordan `p`-Curvature Equivalence `H_{k+1+t} = 0 ↔ b = 0`,
    `Challenge.lean` L35722, L36045):
    If `k` is the unique index `< k + 1 + t` where `d_i = 0` (e.g. `k + 1 + t = p` in `𝔽_p` for
    `d_i = a - i` with `a ∈ 𝔽_p`), then `x_{k+1+t} = 0` and `(y_{k+1+t} = 0 ↔ b = 0)`. -/
theorem jordan_fuchsian_single_zero_nilpotent_criterion
    {R : Type} [Add R] [Mul R] (C : DomainOps R) (d : Nat → R) (b : R)
    (k : Nat) :
    ∀ (t : Nat),
      (∀ i, i < k + 1 + t → (d i = C.z ↔ i = k)) →
      (jordanHigherIter C d b (k + 1 + t)).1 = C.z ∧
      ((jordanHigherIter C d b (k + 1 + t)).2 = C.z ↔ b = C.z)
  | 0, hUniq => by
    have hPre : (jordanHigherIter C d b k).1 ≠ C.z :=
      jordan_diagonal_prefix_nonzero C d b k (fun i hi hDi =>
        Nat.ne_of_lt hi ((hUniq i (Nat.le.step hi)).mp hDi))
    change (jordanHigherIter C d b k).1 * d k = C.z ∧
      ((jordanHigherIter C d b k).1 * b + (jordanHigherIter C d b k).2 * d k = C.z ↔ b = C.z)
    rw [(hUniq k Nat.le.refl).mpr rfl, C.mul_z, C.mul_z, C.add_z]
    refine ⟨rfl, Iff.intro ?_ ?_⟩
    · intro hProd
      cases C.no_zero_div _ _ hProd with
      | inl hBad => exact False.elim (hPre hBad)
      | inr hB => exact hB
    · intro hB
      rw [hB, C.mul_z]
  | t + 1, hUniq => by
    let idx := k + 1 + t
    have hIdxNe : d idx ≠ C.z := fun hD =>
      Nat.ne_of_lt (Nat.le_add_right (k + 1) t : k < idx) ((hUniq idx Nat.le.refl).mp hD).symm
    have prev := jordan_fuchsian_single_zero_nilpotent_criterion C d b k t
      (fun j hj => hUniq j (Nat.le.step hj))
    change (jordanHigherIter C d b idx).1 * d idx = C.z ∧
      ((jordanHigherIter C d b idx).1 * b + (jordanHigherIter C d b idx).2 * d idx = C.z ↔ b = C.z)
    rw [prev.1, C.z_mul, C.z_mul, C.z_add]
    refine ⟨rfl, Iff.intro ?_ ?_⟩
    · intro hProd
      cases C.no_zero_div _ _ hProd with
      | inl hY => exact prev.2.mp hY
      | inr hBad => exact False.elim (hIdxNe hBad)
    · intro hB
      rw [prev.2.mpr hB, C.z_mul]

private theorem add_right_cancel_p : ∀ (x y k : Nat), x + k = y + k → x = y
  | _, _, 0, h => h
  | x, y, k + 1, h => add_right_cancel_p x y k (Nat.succ.inj h)

private theorem zero_mul_p : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => zero_mul_p n

private theorem succ_mul_p : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    show (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [succ_mul_p a b]
    show ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
    refine congrArg Nat.succ ?_
    let rec add_assoc_p : ∀ u v w : Nat, (u + v) + w = u + (v + w)
      | _, _, 0 => rfl
      | u, v, w + 1 => congrArg Nat.succ (add_assoc_p u v w)
    let rec zero_add_p : ∀ u : Nat, 0 + u = u
      | 0 => rfl
      | u + 1 => congrArg Nat.succ (zero_add_p u)
    let rec succ_add_p : ∀ u v : Nat, (u + 1) + v = (u + v) + 1
      | _, 0 => rfl
      | u, v + 1 => congrArg Nat.succ (succ_add_p u v)
    let rec add_comm_p : ∀ u v : Nat, u + v = v + u
      | u, 0 => (zero_add_p u).symm
      | u, v + 1 => Eq.trans (congrArg Nat.succ (add_comm_p u v)) (succ_add_p v u).symm
    rw [add_assoc_p (a * b) b a, add_comm_p b a, ← add_assoc_p (a * b) a b]

private theorem mul_right_cancel_pos :
    ∀ (a b : Nat) (n : Nat), a * (n + 1) = b * (n + 1) → a = b
  | 0, 0, _, _ => rfl
  | 0, b + 1, n, h => by
    rw [zero_mul_p, succ_mul_p] at h
    exact Nat.noConfusion h
  | a + 1, 0, n, h => by
    rw [succ_mul_p, zero_mul_p] at h
    exact Nat.noConfusion h
  | a + 1, b + 1, n, h => by
    rw [succ_mul_p, succ_mul_p] at h
    exact congrArg Nat.succ (mul_right_cancel_pos a b n (add_right_cancel_p _ _ (n + 1) h))

/-- Theorem 3 (Unitary-Flow Eigenvector Critical-Line Mechanism in `ZerosArePoints₂.zeta`, L18971, L19010):
    If `expScale` is injective on doubled real-part coordinates (`twoReS` vs `1` representing `2 * Re(s)`
    vs `2 * (1/2) = 1`) and a nonzero eigenvector of norm `normMinus1 + 1 > 0` satisfies the unitary
    norm balance `expScale 1 * (normMinus1 + 1) = expScale twoReS * (normMinus1 + 1)`
    (`‖e^{1/2} U(real 1) v‖ = ‖e^s v‖`), then `twoReS = 1` (`Re(s) = 1/2`). -/
theorem unitary_flow_eigenvector_forces_critical_line
    (expScale : Nat → Nat)
    (hExpInj : ∀ x y : Nat, expScale x = expScale y → x = y)
    (twoReS normMinus1 : Nat)
    (hUnitaryEigenNorm : expScale 1 * (normMinus1 + 1) = expScale twoReS * (normMinus1 + 1)) :
    twoReS = 1 :=
  (hExpInj 1 twoReS (mul_right_cancel_pos (expScale 1) (expScale twoReS) normMinus1 hUnitaryEigenNorm)).symm

end PaperXLII.JordanBlockPCurvatureSingleZeroCriterion
