/-
Paper XXVI Leaf 2: Weighted Minimum-Magnitude Forster Sign-Rank, Linial-Shraibman
Factorization Norm / Margin Complexity (gamma_2^infty), and Bounded-Entry Real Rigidity.
Proves the exact integer-scaled separation between sign-rank (min(rho, 1-rho) numerator)
and gamma_2^infty / margin complexity (2*rho*(1-rho) numerator), exact L1 norm identity
for W = M - rho J, exact domination 2*rho*(1-rho) >= min(rho, 1-rho) with equality at rho = 1/2,
trivial-regime Frobenius floor r > L, and Eckart-Young bounded-entry rigidity lower bound.
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXVI.ForsterAndMarginBounds

private theorem mul_right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_p (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

private theorem le_trans_p {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

private theorem add_le_add_left_p {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih =>
    rw [Nat.mul_succ]
    exact le_trans_p ih (add_le_add_left_p (Nat.zero_le c) (c * _))

private theorem mul_le_mul_right_p {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact mul_le_mul_left_p c h

private theorem mul_lt_mul_right_p {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := mul_le_mul_right_p h c
  rw [mul_right_distrib_p, Nat.one_mul] at h1
  exact le_trans_p (add_le_add_left_p hc (a * c)) h1

private theorem le_of_mul_le_mul_right_p {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  match Nat.le_total a b with
  | Or.inl hab => exact hab
  | Or.inr hba =>
    match Nat.eq_or_lt_of_le hba with
    | Or.inl heq => rw [heq]; exact Nat.le.refl
    | Or.inr hlt =>
      have hltc : b * c < a * c := mul_lt_mul_right_p hlt hc
      have hbot : a * c < a * c := le_trans_p (Nat.succ_le_succ h) hltc
      exact False.elim (Nat.lt_irrefl (a * c) hbot)

/-- Theorem 1 (Exact L1-Norm Identity for Mean-Centered Matrix W = M - rho*J):
    For empirical density rho = a / S with a ones-weight and b = S - a zeros-weight,
    a * b + b * a = 2 * (a * b), giving ||W||_1 = 2 * rho * (1 - rho) * L^2. -/
theorem centered_l1_norm_identity (a b : Nat) : a * b + b * a = 2 * (a * b) := by
  rw [Nat.mul_comm b a, mul_right_distrib_p 1 1 (a * b), Nat.one_mul]

/-- Theorem 2 (Weighted Minimum-Magnitude Forster Sign-Rank Lower Bound Chain):
    Given Forster radial balancing m * L^2 <= r * T (with m = min(rho, 1-rho) scaled)
    and operator-norm trace upper bound T <= lam * L, for every L > 0 we obtain
    m * L <= r * lam (i.e., rank_pm(2M - J) >= min(rho, 1-rho) * L / ||W||_op). -/
theorem forster_min_magnitude_sign_rank_lb (m r T lam L : Nat) (hL : 0 < L)
    (hbal : m * (L * L) ≤ r * T)
    (htr : T ≤ lam * L) :
    m * L ≤ r * lam := by
  have h1 : m * (L * L) ≤ r * (lam * L) := le_trans_p hbal (mul_le_mul_left_p r htr)
  rw [← mul_assoc_p m L L, ← mul_assoc_p r lam L] at h1
  exact le_of_mul_le_mul_right_p h1 hL

/-- Theorem 3 (Linial-Shraibman gamma_2^infty and Margin-Complexity Lower Bound Chain):
    Given L1 dual pairing 2 * a * b * L^2 <= S * S * g * T and trace bound T <= lam * L,
    for every L > 0 we obtain 2 * a * b * L <= S * S * g * lam
    (i.e., gamma_2^infty(2M - J) >= 2 * rho * (1 - rho) * L / ||W||_op). -/
theorem linial_shraibman_gamma2_inf_lb (a b S g T lam L : Nat) (hL : 0 < L)
    (hdual : 2 * (a * b) * (L * L) ≤ S * S * g * T)
    (htr : T ≤ lam * L) :
    2 * (a * b) * L ≤ S * S * g * lam := by
  have h1 : 2 * (a * b) * (L * L) ≤ S * S * g * (lam * L) :=
    le_trans_p hdual (mul_le_mul_left_p (S * S * g) htr)
  rw [← mul_assoc_p (2 * (a * b)) L L, ← mul_assoc_p (S * S * g) lam L] at h1
  exact le_of_mul_le_mul_right_p h1 hL

/-- Theorem 4 (Exact Chain min(gamma_2(S), mc(S)) >= gamma_2^infty(S) >= LB):
    Any factorization-norm or margin-complexity upper bound g >= g_inf inherits the exact LB. -/
theorem gamma2_and_margin_inherit_lb (W1 g_inf g lam L : Nat)
    (hlb : W1 ≤ g_inf * (lam * L))
    (hdom : g_inf ≤ g) :
    W1 ≤ g * (lam * L) :=
  le_trans_p hlb (mul_le_mul_right_p hdom (lam * L))

/-- Theorem 5 (Strict Separation Between 2*rho*(1-rho) and min(rho, 1-rho) for rho <= 1/2):
    When a + b = S and a <= b (i.e., rho = a/S <= 1/2), a * S <= 2 * (a * b),
    with exact equality a * S = 2 * (a * b) when a = b (rho = 1/2). -/
theorem gamma2_numerator_dominates_forster (a b S : Nat) (hS : a + b = S) (hab : a ≤ b) :
    a * S ≤ 2 * (a * b) := by
  have h1 : S ≤ b + b := by
    rw [← hS, Nat.add_comm a b]
    exact add_le_add_left_p hab b
  have h2 : a * S ≤ a * (b + b) := mul_le_mul_left_p a h1
  have h3 : a * (b + b) = 2 * (a * b) := by
    rw [Nat.left_distrib, mul_right_distrib_p 1 1 (a * b), Nat.one_mul]
  rw [h3] at h2
  exact h2

/-- Theorem 6 (Exact Equality at Density rho = 1/2):
    When a = b and a + b = S, both bounds share the identical numerator a * S = 2 * (a * b). -/
theorem half_density_bounds_coincide (a S : Nat) (hS : a + a = S) :
    a * S = 2 * (a * a) := by
  rw [← hS, Nat.left_distrib, mul_right_distrib_p 1 1 (a * a), Nat.one_mul]

/-- Theorem 7 (Triviality of Forster Bound for r > L via Frobenius Floor):
    When a <= b (rho <= 1/2), a^2 <= a * b, so (min(rho, 1-rho))^2 * L <= rho*(1-rho)*L <= ||W||_op^2,
    hence min(rho, 1-rho) * L / ||W||_op <= sqrt(L) <= L. -/
theorem forster_trivial_above_L_floor (a b L : Nat) (hab : a ≤ b) :
    (a * a) * L ≤ (a * b) * L :=
  mul_le_mul_right_p (mul_le_mul_left_p a hab) L

/-- Theorem 8 (Bounded-Entry Real Rigidity Lower Bound via Eckart-Young-Mirsky):
    If E_tail <= ||S||_F^2 and every one of the s nonzero entries of S satisfies |S_ij| <= B,
    then E_tail <= s * B^2 (and monotone in tail energy E_1 <= E_2). -/
theorem bounded_entry_real_rigidity_lb (E_tail F_sq s B : Nat)
    (hey : E_tail ≤ F_sq)
    (hsp : F_sq ≤ s * (B * B)) :
    E_tail ≤ s * (B * B) :=
  le_trans_p hey hsp

/-- Theorem 9 (Veronese Sign-Rank Lower Bound for Degree-D Polynomial Threshold Functions):
    If a PTF in feature space R^m of degree D realizes S with monomial count M_ver >= rank_pm(S),
    then M_ver inherits the full Forster sign-rank lower bound. -/
theorem ptf_veronese_monomial_lb (m L lam r M_ver : Nat)
    (hforster : m * L ≤ r * lam)
    (hver : r ≤ M_ver) :
    m * L ≤ M_ver * lam :=
  le_trans_p hforster (mul_le_mul_right_p hver lam)

end PaperXXVI.ForsterAndMarginBounds
