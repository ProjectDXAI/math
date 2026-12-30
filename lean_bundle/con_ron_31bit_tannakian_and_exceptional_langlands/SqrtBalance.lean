/-!
# Where the exponent 1/2 comes from: the `h = X^{-1/2}` balancing step (zero-import, axiom-free)

`Orbits/Integrals.lean` (`crossings_of_bezout`) feeds the Bézout upper bound

    B(h) = (1 + h) μ² + D + h X ((1 + h) μ² + D h)

into the lower bound `h · corr ψ(u) - C(h²/E(u) + 1/E(π)) corr ψ(1)` and divides by `h`.
With `X = m²` and `h = 1/m` one gets exactly

    B(h) / h = μ² X + 2 (μ² + D) √X + μ² ,

the square-root error term of the geometric Weil inequality.  This file records the finite
arithmetic behind that step over `ℕ`, with hand-rolled distributivity: the core lemmas
`Nat.add_mul`, `Nat.mul_assoc`, and the tactics `omega`, `ac_rfl`, `simp` all pull in `propext`,
whereas everything below depends on no axioms at all.

* `amgm`           : `2 p q ≤ p² + q²`  (the AM-GM inequality that makes `h = X^{-1/2}` optimal).
* `balance`        : `(m+1)² μ + 2 D m = m² μ + 2 (μ + D) m + μ`  (`m · B(1/m)` with `μ ↔ μ²`, `X = m²`).
* `crossTerm_optimal`: for any positive rational `h = a/b`, `μ (1/h + h X) ≥ 2 μ √X` in cleared form,
  with equality exactly when `a m = b` (`h = 1/m`).
* `prime_power_period_le_half`, `primitive_period_bound`, `base_le_sqrt`: a prime power `p^j`,
  `j ≥ 2`, has primitive period `≤ L/2` and base `≤ √X` (`Orbits/WeilInequality.lean`,
  `Crossings.sparse`), the reason higher prime powers only contribute `O(X^{1/2})`.
-/
namespace SqrtBalance

/-- Right distributivity from `Nat.mul_add` and `Nat.mul_comm` (axiom-free). -/
theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

/-- Associativity of multiplication by induction (axiom-free). -/
theorem mul_assoc' (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem two_mul' (a : Nat) : 2 * a = a + a := Nat.two_mul a

theorem add_right_comm' (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

/-- `(p + d)² = p² + 2 p d + d²` written without subtraction. -/
theorem sq_add (p d : Nat) : (p + d) * (p + d) = p * p + 2 * (p * d) + d * d := by
  rw [Nat.mul_add, add_mul' p d p, add_mul' p d d, two_mul' (p * d), Nat.mul_comm d p]
  rw [Nat.add_assoc (p * p) (p * d) (p * d + d * d), ← Nat.add_assoc (p * d) (p * d) (d * d),
    ← Nat.add_assoc (p * p) (p * d + p * d) (d * d)]

/-- AM-GM for `q = p + d`: `2 p (p + d) ≤ p² + (p + d)²`. -/
theorem amgm_aux (p d : Nat) : 2 * (p * (p + d)) ≤ p * p + (p + d) * (p + d) := by
  rw [sq_add, Nat.mul_add p p d, Nat.mul_add 2 (p * p) (p * d),
    ← Nat.add_assoc (p * p) (p * p + 2 * (p * d)) (d * d), ← Nat.add_assoc (p * p) (p * p) (2 * (p * d)),
    ← two_mul' (p * p)]
  exact Nat.le_add_right _ _

/-- AM-GM over `ℕ`: `2 p q ≤ p² + q²`. -/
theorem amgm (p q : Nat) : 2 * (p * q) ≤ p * p + q * q := by
  cases Nat.le_total p q with
  | inl h =>
    match Nat.le.dest h with
    | ⟨d, e⟩ =>
      rw [← e]
      exact amgm_aux p d
  | inr h =>
    match Nat.le.dest h with
    | ⟨d, e⟩ =>
      rw [← e, Nat.mul_comm (q + d) q, Nat.add_comm ((q + d) * (q + d)) (q * q)]
      exact amgm_aux q d

/-- The equality case of AM-GM. -/
theorem amgm_eq (p : Nat) : 2 * (p * p) = p * p + p * p := two_mul' _

/-- `m · B(1/m)` with `X = m²`:  `(m+1)² μ + 2 D m = m² μ + 2(μ + D) m + μ`. -/
theorem balance (m μ D : Nat) :
    (m + 1) * (m + 1) * μ + 2 * D * m = m * m * μ + 2 * (μ + D) * m + μ := by
  -- left-hand side
  rw [sq_add m 1, Nat.mul_one m, Nat.one_mul 1, add_mul' (m * m + 2 * m) 1 μ, add_mul' (m * m) (2 * m) μ,
    Nat.one_mul μ, mul_assoc' 2 m μ, Nat.mul_comm m μ, mul_assoc' 2 D m]
  -- right-hand side
  rw [mul_assoc' 2 (μ + D) m, add_mul' μ D m, Nat.mul_add 2 (μ * m) (D * m)]
  -- now: m*m*μ + 2*(μ*m) + μ + 2*(D*m) = m*m*μ + (2*(μ*m) + 2*(D*m)) + μ
  rw [add_right_comm' (m * m * μ + 2 * (μ * m)) μ (2 * (D * m)),
    Nat.add_assoc (m * m * μ) (2 * (μ * m)) (2 * (D * m))]

/-- Before dividing by `h`, with all denominators cleared by `m`. -/
theorem balance_cleared (m μ D : Nat) :
    m * ((m + 1) * (m + 1) * μ + 2 * D * m) = m * (m * m * μ + 2 * (μ + D) * m + μ) := by
  rw [balance]

/-- For `h = a / b > 0` and `X = m²`, the cross term `μ (1/h + h X)` cleared by `a b` is
`μ (b² + a² m²) ≥ 2 μ a m b = 2 μ √X · (a b)`, i.e. `1/h + h X ≥ 2 √X`. -/
theorem crossTerm_optimal (μ a b m : Nat) :
    μ * (2 * ((a * m) * b)) ≤ μ * (b * b + (a * m) * (a * m)) := by
  apply Nat.mul_le_mul_left
  rw [Nat.add_comm (b * b) ((a * m) * (a * m))]
  exact amgm (a * m) b

/-- Equality in `crossTerm_optimal` when `a m = b`, i.e. `h = a/b = 1/m = X^{-1/2}`. -/
theorem crossTerm_eq_of_balanced (μ a b m : Nat) (h : a * m = b) :
    μ * (2 * ((a * m) * b)) = μ * (b * b + (a * m) * (a * m)) := by
  rw [h, two_mul']

/-- `Crossings.sparse`: if the prime class is `γ^j` with `j ≥ 2` and `pos` is additive,
`L = j · ℓ` where `ℓ = pos γ` is the primitive period, so `2 ℓ ≤ L`. -/
theorem prime_power_period_le_half (ℓ j : Nat) (hj : 2 ≤ j) : 2 * ℓ ≤ j * ℓ :=
  Nat.mul_le_mul_right ℓ hj

/-- The primitive period of a higher prime power in a window of length `L` is at most `L / 2`
(cleared form `2 ℓ ≤ L`). -/
theorem primitive_period_bound (ℓ j L : Nat) (hj : 2 ≤ j) (hL : j * ℓ ≤ L) : 2 * ℓ ≤ L :=
  Nat.le_trans (prime_power_period_le_half ℓ j hj) hL

/-- Counting higher prime powers up to `X = m²`: a `j`-th power `a^j ≤ m²` with `j ≥ 2`
forces `a ≤ m`, so there are at most `m = √X` bases per exponent. -/
theorem base_le_sqrt (a m j : Nat) (hj : 2 ≤ j) (ha : 1 ≤ a) (h : a ^ j ≤ m * m) : a ≤ m := by
  have h2 : a * a ≤ a ^ j := by
    have : a ^ 2 ≤ a ^ j := Nat.pow_le_pow_right ha hj
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at this
    exact this
  have h3 : a * a ≤ m * m := Nat.le_trans h2 h
  cases Nat.lt_or_ge m a with
  | inl lt =>
    have : m * m < a * a :=
      Nat.mul_lt_mul_of_lt_of_le lt (Nat.le_of_lt lt) (Nat.lt_of_le_of_lt (Nat.zero_le m) lt)
    exact absurd (Nat.lt_of_lt_of_le this h3) (Nat.lt_irrefl _)
  | inr ge => exact ge

end SqrtBalance
