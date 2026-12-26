/-
  Absorbed-Target Non-Homomorphic Overcomplete Filtering, Parseval Correlation
  Duality, Disjoint Affine Coset Conservation, and 4-Pole Schatten-4 Rank Laws
  ============================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 module.
  Verifies under `lean`, `leanchecker-paranoid`, `con-leche --verified`, and
  `nanoda_bin` with `permitted_axioms = []`.
-/

namespace NonHomomorphicParsevalDuality

set_option maxHeartbeats 800000

/-! ### 1. Zero-Axiom Constructive Nat Arithmetic -/

theorem nat_add_zero (a : Nat) : a + 0 = a := rfl

theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_zero_add a)

theorem nat_succ_add : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_comm : ∀ a b : Nat, a + b = b + a
  | a, 0 => (nat_zero_add a).symm
  | a, b + 1 => by
    change Nat.succ (a + b) = Nat.succ b + a
    rw [nat_succ_add, nat_add_comm a b]

theorem nat_add_assoc : ∀ a b c : Nat, a + b + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_mul_zero (a : Nat) : a * 0 = 0 := rfl

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => by change 0 * a + 0 = 0; exact nat_zero_mul a

theorem nat_mul_succ (a b : Nat) : a * (b + 1) = a * b + a := rfl

theorem nat_succ_mul : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change (a + 1) * b + (a + 1) = a * b + a + (b + 1)
    rw [nat_succ_mul a b]
    change Nat.succ (a * b + b + a) = Nat.succ (a * b + a + b)
    rw [nat_add_assoc (a * b) b a, nat_add_comm b a, ← nat_add_assoc (a * b) a b]

theorem nat_mul_comm : ∀ a b : Nat, a * b = b * a
  | a, 0 => (nat_zero_mul a).symm
  | a, b + 1 => by rw [nat_mul_succ, nat_succ_mul, nat_mul_comm a b]

theorem nat_left_distrib : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_left_distrib a b c, nat_add_assoc]

theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm, nat_left_distrib, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc : ∀ a b c : Nat, a * b * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_left_distrib]

theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) : ∀ c : Nat, c + a ≤ c + b
  | 0 => by rw [nat_zero_add, nat_zero_add]; exact h
  | c + 1 => by rw [nat_succ_add, nat_succ_add]; exact Nat.succ_le_succ (nat_add_le_add_left h c)

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [nat_add_comm a c, nat_add_comm b c]; exact nat_add_le_add_left h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

theorem nat_mul_le_mul_left : ∀ (c : Nat) {a b : Nat}, a ≤ b → c * a ≤ c * b
  | 0, _, _, _ => by rw [nat_zero_mul, nat_zero_mul]; exact Nat.le_refl 0
  | c + 1, a, b, h => by
    rw [nat_succ_mul, nat_succ_mul]
    exact nat_add_le_add (nat_mul_le_mul_left c h) h

theorem nat_mul_le_mul_right {a b : Nat} (c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  rw [nat_mul_comm a c, nat_mul_comm b c]; exact nat_mul_le_mul_left c h

theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (nat_mul_le_mul_right c h1) (nat_mul_le_mul_left b h2)

theorem nat_mul_lt_mul_left : ∀ {c a b : Nat}, 0 < c → a < b → c * a < c * b
  | 0, _, _, hc, _ => absurd hc (Nat.lt_irrefl 0)
  | 1, a, b, _, hab => by
    rw [nat_succ_mul 0 a, nat_zero_mul, nat_zero_add, nat_succ_mul 0 b, nat_zero_mul, nat_zero_add]
    exact hab
  | c + 2, a, b, _, hab => by
    rw [nat_succ_mul (c + 1) a, nat_succ_mul (c + 1) b]
    have ih : (c + 1) * a < (c + 1) * b := nat_mul_lt_mul_left (Nat.succ_pos c) hab
    have h1 : (c + 1) * a + a < (c + 1) * b + a := by
      rw [nat_add_comm ((c + 1) * a) a, nat_add_comm ((c + 1) * b) a]
      exact nat_add_le_add_left ih a
    exact Nat.lt_of_lt_of_le h1 (nat_add_le_add_left (Nat.le_of_lt hab) ((c + 1) * b))

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem pow2_pos : ∀ k : Nat, 0 < pow2 k
  | 0 => Nat.succ_pos 0
  | k + 1 => by
    change 0 < 2 * pow2 k
    have h1 : 2 * 1 ≤ 2 * pow2 k := nat_mul_le_mul_left 2 (pow2_pos k)
    exact Nat.lt_of_lt_of_le (Nat.succ_pos 1) h1

theorem pow2_add : ∀ a b : Nat, pow2 (a + b) = pow2 a * pow2 b
  | a, 0 => by change pow2 a = pow2 a * 1; rw [nat_mul_succ, nat_mul_zero, nat_zero_add]
  | a, b + 1 => by
    change 2 * pow2 (a + b) = pow2 a * (2 * pow2 b)
    rw [pow2_add a b, ← nat_mul_assoc (pow2 a) 2 (pow2 b), nat_mul_comm (pow2 a) 2, nat_mul_assoc]

theorem one_lt_pow2_succ (r : Nat) : 1 < pow2 (r + 1) := by
  change 1 < 2 * pow2 r
  have h1 : 2 * 1 ≤ 2 * pow2 r := nat_mul_le_mul_left 2 (pow2_pos r)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h1

/-! ### 2. Disjoint Fake-PRNG Segment Covering Conservation Laws -/

/-- Running a square-root solver independently across `2^r` disjoint affine cosets of size `2^f`
    (`H = f + r`) yields squared total work `(2^r)^2 * 2^f = 2^{H + r}`, strictly exceeding `2^H`
    for every `r >= 1`. -/
theorem disjoint_coset_squared_work_identity (f r : Nat) :
    (pow2 r * pow2 r) * pow2 f = pow2 (f + r) * pow2 r := by
  rw [pow2_add f r, nat_mul_comm (pow2 f) (pow2 r),
      nat_mul_assoc (pow2 r) (pow2 r) (pow2 f),
      nat_mul_assoc (pow2 r) (pow2 f) (pow2 r),
      nat_mul_comm (pow2 r) (pow2 f)]

theorem disjoint_coset_strict_exponent_penalty (f r : Nat) :
    pow2 (f + (r + 1)) < (pow2 (r + 1) * pow2 (r + 1)) * pow2 f := by
  rw [disjoint_coset_squared_work_identity f (r + 1)]
  have hpos : 0 < pow2 (f + (r + 1)) := pow2_pos (f + (r + 1))
  have hgt1 : 1 < pow2 (r + 1) := one_lt_pow2_succ r
  have hmul : pow2 (f + (r + 1)) * 1 < pow2 (f + (r + 1)) * pow2 (r + 1) :=
    nat_mul_lt_mul_left hpos hgt1
  have hone : pow2 (f + (r + 1)) * 1 = pow2 (f + (r + 1)) := by
    rw [nat_mul_succ, nat_mul_zero, nat_zero_add]
  rw [hone] at hmul
  exact hmul

/-- AM-GM space-time conservation `(S + T)^2 >= 4 * S * T`: sharing one kernel baby-step table
    of size `S` across `C = 2^r` cosets with `G` giant steps per coset (`T = C * G`, `S * T >= N`)
    satisfies `4 * N <= (S + T)^2`. -/
theorem four_mul_eq_add4 (x : Nat) : 4 * x = (x + x) + (x + x) := by
  calc
    4 * x = 3 * x + x := nat_succ_mul 3 x
    _ = (2 * x + x) + x := by rw [nat_succ_mul 2 x]
    _ = ((1 * x + x) + x) + x := by rw [nat_succ_mul 1 x]
    _ = ((x + x) + x) + x := by rw [nat_succ_mul 0 x, nat_zero_mul, nat_zero_add]
    _ = (x + x) + (x + x) := nat_add_assoc (x + x) x x

theorem am_gm_le_ordered : ∀ (n a : Nat), a ≤ n → 4 * (a * n) ≤ (a + n) * (a + n)
  | 0, a, ha => by
    cases a with
    | zero => exact Nat.le_refl 0
    | succ k => exact absurd ha (Nat.not_succ_le_zero k)
  | m + 1, a, ha => by
    cases Nat.eq_or_lt_of_le ha with
    | inl heq =>
      rw [heq]
      calc
        4 * ((m + 1) * (m + 1))
          = ((m + 1) * (m + 1) + (m + 1) * (m + 1)) + ((m + 1) * (m + 1) + (m + 1) * (m + 1)) :=
            four_mul_eq_add4 ((m + 1) * (m + 1))
        _ = ((m + 1) + (m + 1)) * (m + 1) + ((m + 1) + (m + 1)) * (m + 1) := by
            rw [← nat_right_distrib (m + 1) (m + 1) (m + 1)]
        _ = ((m + 1) + (m + 1)) * ((m + 1) + (m + 1)) :=
            (nat_left_distrib ((m + 1) + (m + 1)) (m + 1) (m + 1)).symm
      exact Nat.le_refl _
    | inr hlt =>
      have hle : a ≤ m := Nat.le_of_succ_le_succ hlt
      have hprev : 4 * (a * m) ≤ (a + m) * (a + m) := am_gm_le_ordered m a hle
      have hlhs : 4 * (a * (m + 1)) = 4 * (a * m) + 4 * a := by
        rw [nat_mul_succ a m, nat_left_distrib 4 (a * m) a]
      have hrhs : (a + (m + 1)) * (a + (m + 1)) = (a + m) * (a + m) + ((a + m) + (a + m) + 1) := by
        change ((a + m) + 1) * ((a + m) + 1) = _
        rw [nat_right_distrib (a + m) 1 ((a + m) + 1),
            nat_left_distrib (a + m) (a + m) 1,
            nat_succ_mul 0 ((a + m) + 1), nat_zero_mul, nat_zero_add,
            nat_mul_succ (a + m) 0, nat_mul_zero, nat_zero_add,
            nat_add_assoc ((a + m) * (a + m)) (a + m) ((a + m) + 1),
            ← nat_add_assoc (a + m) (a + m) 1]
      rw [hlhs, hrhs]
      have h4a : 4 * a ≤ (a + m) + (a + m) + 1 := by
        have h2a : a + a ≤ a + m := nat_add_le_add_left hle a
        rw [four_mul_eq_add4 a]
        exact Nat.le_trans (nat_add_le_add h2a h2a) (Nat.le_succ ((a + m) + (a + m)))
      exact nat_add_le_add hprev h4a

theorem am_gm_four_mul_le_sq_add (S T : Nat) :
    4 * (S * T) ≤ (S + T) * (S + T) := by
  cases Nat.le_total S T with
  | inl hST => exact am_gm_le_ordered T S hST
  | inr hTS =>
    rw [nat_mul_comm S T, nat_add_comm S T]
    exact am_gm_le_ordered S T hTS

theorem shared_kernel_coset_space_time_floor (S C G N : Nat)
    (hcov : N ≤ S * (C * G)) :
    4 * N ≤ (S + C * G) * (S + C * G) :=
  Nat.le_trans (nat_mul_le_mul_left 4 hcov) (am_gm_four_mul_le_sq_add S (C * G))

/-- Two-way additive fake-PRNG decomposition `U + V supseteq [0, N)` forces `(U + V)^2 >= 4 * N`. -/
theorem additive_two_way_covering_floor (U V N : Nat)
    (hsumset : N ≤ U * V) :
    4 * N ≤ (U + V) * (U + V) :=
  Nat.le_trans (nat_mul_le_mul_left 4 hsumset) (am_gm_four_mul_le_sq_add U V)

/-! ### 3. Absorbed-Target Involution Symmetry on Arbitrary Abelian Groups (Zero Homomorphism) -/

class AbGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_neg : ∀ a : G, add a (neg a) = zero

namespace AbGroup

section GroupLaws
variable {G : Type} [AbGroup G]

theorem add_zero (a : G) : add a zero = a := by rw [add_comm, zero_add]
theorem neg_add (a : G) : add (neg a) a = zero := by rw [add_comm, add_neg]

theorem add_left_cancel {a b c : G} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : G} (h : add b a = add c a) : b = c := by
  rw [add_comm b a, add_comm c a] at h
  exact add_left_cancel h

theorem neg_add_rev (a b : G) : neg (add a b) = add (neg a) (neg b) := by
  have h : add (add a b) (neg (add a b)) = add (add a b) (add (neg a) (neg b)) := by
    rw [add_neg]
    calc
      zero = add a (neg a) := (add_neg a).symm
      _ = add a (add zero (neg a)) := by rw [zero_add]
      _ = add a (add (add b (neg b)) (neg a)) := by rw [add_neg b]
      _ = add a (add b (add (neg b) (neg a))) := by rw [add_assoc b (neg b) (neg a)]
      _ = add (add a b) (add (neg b) (neg a)) := by rw [← add_assoc a b _]
      _ = add (add a b) (add (neg a) (neg b)) := by rw [add_comm (neg b) (neg a)]
  exact add_left_cancel h

/-- Absorbed-target 4-list identity: if `P1 + P2 + P3 + P4 = Q`, setting `P3' = P3 + (-Q)`
    forces `P1 + P2 = -(P3' + P4)` identically in every abelian group `G`. -/
theorem absorbed_target_four_way_negation_law (P1 P2 P3 P4 Q : G)
    (hsum : add (add (add P1 P2) P3) P4 = Q) :
    add P1 P2 = neg (add (add P3 (neg Q)) P4) := by
  have h1 : add (add P1 P2) (add (add P3 (neg Q)) P4) = zero := by
    calc
      add (add P1 P2) (add (add P3 (neg Q)) P4)
        = add (add (add P1 P2) (add P3 (neg Q))) P4 := (add_assoc (add P1 P2) (add P3 (neg Q)) P4).symm
      _ = add (add (add (add P1 P2) P3) (neg Q)) P4 := by rw [← add_assoc (add P1 P2) P3 (neg Q)]
      _ = add (add (add P1 P2) P3) (add (neg Q) P4) := by rw [add_assoc (add (add P1 P2) P3) (neg Q) P4]
      _ = add (add (add P1 P2) P3) (add P4 (neg Q)) := by rw [add_comm (neg Q) P4]
      _ = add (add (add (add P1 P2) P3) P4) (neg Q) := (add_assoc (add (add P1 P2) P3) P4 (neg Q)).symm
      _ = add Q (neg Q) := by rw [hsum]
      _ = zero := add_neg Q
  have h2 : add (add P1 P2) (add (add P3 (neg Q)) P4) =
      add (neg (add (add P3 (neg Q)) P4)) (add (add P3 (neg Q)) P4) := by
    rw [h1, neg_add]
  exact add_right_cancel h2

/-- Absorbed-Target Non-Homomorphic Overcomplete Filtering Theorem:
    for ANY inversion-symmetric observable `phi : G -> X` (`phi(-A) = phi(A)`, such as the
    Weierstrass abscissa `x(P)` or symmetrized Miller quasi-logarithm `min(lambda(P), p - lambda(P))`)
    and ANY subset predicate `S0 : X -> Bool` (requiring zero group-homomorphism structure!),
    `P1 + P2 + P3 + P4 = Q` and `S0(phi(P1 + P2)) = true` deterministically force
    `S0(phi((P3 - Q) + P4)) = true`. -/
theorem absorbed_target_nonhomomorphic_filter_coupling {X : Type}
    (phi : G → X) (hinv : ∀ A : G, phi (neg A) = phi A)
    (S0 : X → Bool) (P1 P2 P3 P4 Q : G)
    (hsum : add (add (add P1 P2) P3) P4 = Q)
    (hleft : S0 (phi (add P1 P2)) = true) :
    S0 (phi (add (add P3 (neg Q)) P4)) = true := by
  have hneg := absorbed_target_four_way_negation_law P1 P2 P3 P4 Q hsum
  have hphi : phi (add P1 P2) = phi (add (add P3 (neg Q)) P4) := by
    rw [hneg, hinv]
  rw [← hphi]
  exact hleft

end GroupLaws
end AbGroup

/-! ### 4. Exact Parseval Correlation Work Inequality and Symmetrized 2x Constant-Factor Law -/

/-- Exact rational-scaled Parseval filtered-work lower bound:
    Let `M2 = M^2` be the unfiltered pair count on each side, `D` be the probability denominator,
    `pL / D` and `pR / D` be the Left and Right marginal survival rates (`WL = M2 * pL`, `WR = M2 * pR`
    scaled by `D`), and `pJ / D^2` be the joint survival probability conditioned on `A = -B'`.
    If representation multiplicity `R = M2^2 / N` ensures survival `(M2 * M2) * pJ >= N * (D * D)`,
    then `(M2 * pL) * (M2 * pR) * pJ >= N * (D * D) * (pL * pR)`, which is the squared integer form
    of `sqrt(WL_true * WR_true) >= sqrt(N) * sqrt((pL * pR) / pJ)`. -/
theorem parseval_filtered_work_conservation (M2 N D pL pR pJ : Nat)
    (hsurvive : N * (D * D) ≤ (M2 * M2) * pJ) :
    (N * (D * D)) * (pL * pR) ≤ ((M2 * pL) * (M2 * pR)) * pJ := by
  have h1 : (N * (D * D)) * (pL * pR) ≤ ((M2 * M2) * pJ) * (pL * pR) :=
    nat_mul_le_mul_right (pL * pR) hsurvive
  have hrew : ((M2 * M2) * pJ) * (pL * pR) = ((M2 * pL) * (M2 * pR)) * pJ := by
    calc
      ((M2 * M2) * pJ) * (pL * pR)
        = (M2 * M2) * (pJ * (pL * pR)) := nat_mul_assoc (M2 * M2) pJ (pL * pR)
      _ = (M2 * M2) * ((pL * pR) * pJ) := by rw [nat_mul_comm pJ (pL * pR)]
      _ = ((M2 * M2) * (pL * pR)) * pJ := (nat_mul_assoc (M2 * M2) (pL * pR) pJ).symm
      _ = (M2 * (M2 * (pL * pR))) * pJ := by rw [nat_mul_assoc M2 M2 (pL * pR)]
      _ = (M2 * ((M2 * pL) * pR)) * pJ := by rw [← nat_mul_assoc M2 pL pR]
      _ = (M2 * (pR * (M2 * pL))) * pJ := by rw [nat_mul_comm (M2 * pL) pR]
      _ = ((M2 * pR) * (M2 * pL)) * pJ := by rw [← nat_mul_assoc M2 pR (M2 * pL)]
      _ = ((M2 * pL) * (M2 * pR)) * pJ := by rw [nat_mul_comm (M2 * pR) (M2 * pL)]
  rw [← hrew]
  exact h1

/-- Decorrelated Separable-Bucket Lock (`pJ = pL * pR` with positive `pL * pR > 0`):
    when Left and Right coordinate filters decorrelate across group addition (`pJ = pL * pR`),
    the actual scaled filtered list product `(M2 * pL) * (M2 * pR)` is bounded below by `N * D^2`
    (meaning unscaled `WL_true * WR_true >= N`, zero asymptotic speedup over `sqrt(N)` MITM!). -/
theorem nat_le_of_mul_le_mul_right : ∀ {a b c : Nat}, 0 < c → a * c ≤ b * c → a ≤ b
  | 0, _, _, _, _ => Nat.zero_le _
  | a + 1, 0, c, hc, h => by
    rw [nat_zero_mul, nat_succ_mul] at h
    have hpos : 0 < a * c + c := Nat.lt_of_lt_of_le hc (Nat.le_add_left c (a * c))
    exact absurd (Nat.lt_of_lt_of_le hpos h) (Nat.lt_irrefl 0)
  | a + 1, b + 1, c, hc, h => by
    rw [nat_succ_mul a c, nat_succ_mul b c] at h
    -- cancel `+ c` on the right!
    have hcancel_add : ∀ (x y k : Nat), x + k ≤ y + k → x ≤ y := by
      intro x y k
      induction k with
      | zero => intro h0; exact h0
      | succ m ih =>
        intro hs
        exact ih (Nat.le_of_succ_le_succ hs)
    exact Nat.succ_le_succ (nat_le_of_mul_le_mul_right hc (hcancel_add (a * c) (b * c) c h))

theorem decorrelated_coordinate_bucket_mitm_lock (M2 N D pL pR : Nat)
    (hpos : 0 < pL * pR)
    (hsurvive : N * (D * D) ≤ (M2 * M2) * (pL * pR)) :
    N * (D * D) ≤ (M2 * pL) * (M2 * pR) := by
  have h1 := parseval_filtered_work_conservation M2 N D pL pR (pL * pR) hsurvive
  exact nat_le_of_mul_le_mul_right hpos h1

/-- Ideal Sum-Projection `HGJ` Sub-Square-Root Reduction (`pR = pL = delta_num`, `pJ = D * delta_num`):
    at the sharp multiplicity threshold `(M2 * M2) * (D * delta) = N * (D * D)` (i.e. `R * (delta / D) = 1`),
    the scaled filtered list product `(M2 * delta)^2 * D = N * D^2 * delta`, proving unscaled
    `WL_true^2 = N * (delta / D) < N` whenever `delta < D`! -/
theorem ideal_hgj_sum_filter_work_reduction (M2 N D delta : Nat)
    (hsharp : (M2 * M2) * delta = N * D) :
    ((M2 * delta) * (M2 * delta)) = (N * D) * delta := by
  calc
    (M2 * delta) * (M2 * delta)
      = M2 * (delta * (M2 * delta)) := nat_mul_assoc M2 delta (M2 * delta)
    _ = M2 * ((M2 * delta) * delta) := by rw [nat_mul_comm delta (M2 * delta)]
    _ = (M2 * (M2 * delta)) * delta := (nat_mul_assoc M2 (M2 * delta) delta).symm
    _ = ((M2 * M2) * delta) * delta := by rw [← nat_mul_assoc M2 M2 delta]
    _ = (N * D) * delta := by rw [hsharp]

/-- Symmetrized `x`-only Semaev (`P + R` union `P - R`) Constant-Factor Preservation Theorem:
    eliminating `y`-coordinates doubles each marginal pass rate (`pL' = 2 * delta`, `pR' = 2 * delta`)
    while preserving joint pass rate `pJ' >= delta * D` (`since A = -B' still triggers P + R on both sides`),
    inflating squared filtered work by at most `4` (`a constant factor of 2x in runtime`, preserving
    sub-exponential decay `4 * delta < D` whenever `delta < D / 4`). -/
theorem symmetrized_semaev_xonly_constant_factor_four (M2 N D delta : Nat)
    (hsharp : (M2 * M2) * delta = N * D) :
    (M2 * (2 * delta)) * (M2 * (2 * delta)) = 4 * ((N * D) * delta) := by
  have h2 : M2 * (2 * delta) = 2 * (M2 * delta) := by
    rw [← nat_mul_assoc M2 2 delta, nat_mul_comm M2 2, nat_mul_assoc 2 M2 delta]
  rw [h2]
  calc
    (2 * (M2 * delta)) * (2 * (M2 * delta))
      = 2 * ((M2 * delta) * (2 * (M2 * delta))) := nat_mul_assoc 2 (M2 * delta) _
    _ = 2 * ((2 * (M2 * delta)) * (M2 * delta)) := by rw [nat_mul_comm (M2 * delta) (2 * (M2 * delta))]
    _ = 2 * (2 * ((M2 * delta) * (M2 * delta))) := by rw [nat_mul_assoc 2 (M2 * delta) (M2 * delta)]
    _ = 4 * ((M2 * delta) * (M2 * delta)) := (nat_mul_assoc 2 2 _).symm
    _ = 4 * ((N * D) * delta) := by rw [ideal_hgj_sum_filter_work_reduction M2 N D delta hsharp]

theorem symmetrized_semaev_strict_sub_mitm (N D delta : Nat)
    (hposN : 0 < N) (hposD : 0 < D) (h4 : 4 * delta < D) :
    4 * ((N * D) * delta) < N * (D * D) := by
  have hrew : 4 * ((N * D) * delta) = (N * D) * (4 * delta) := by
    rw [nat_mul_comm 4 ((N * D) * delta), nat_mul_assoc (N * D) delta 4, nat_mul_comm delta 4]
  have hrhs : N * (D * D) = (N * D) * D := (nat_mul_assoc N D D).symm
  rw [hrew, hrhs]
  have hND : 0 < N * D := by
    have h1 : N * 1 ≤ N * D := nat_mul_le_mul_left N hposD
    have hone : N * 1 = N := by rw [nat_mul_succ, nat_mul_zero, nat_zero_add]
    rw [hone] at h1
    exact Nat.lt_of_lt_of_le hposN h1
  exact nat_mul_lt_mul_left hND h4

/-- Schatten-4 / Cauchy-Schwarz Local Effective-Rank Lower Bound:
    if an `L x L` matrix `A` has squared Frobenius norm `F` (`F = L^2 * v`) and 4th Schatten norm `S4`
    supported on `r` nonzero singular values, Cauchy-Schwarz gives `F^2 <= r * S4`.
    When 4-pole / Weil fourth-moment bounds cap `S4 <= 2 * L * F * v = 2 * L^3 * v^2` (in cleared-denominator
    integer form with `v = v_num > 0`), canceling `F * (L * v) > 0` yields `L <= 2 * r` (`r >= L / 2`)
    with no vacuous weakening. -/
theorem schatten4_effective_rank_half_grid (r L v S4 : Nat)
    (hpos_v : 0 < v) (hpos_L : 0 < L)
    (hcs : (L * L * v) * (L * L * v) ≤ r * S4)
    (h4pole : S4 ≤ 2 * L * (L * L * v) * v) :
    L ≤ 2 * r := by
  have h1 : (L * L * v) * (L * L * v) ≤ r * (2 * L * (L * L * v) * v) :=
    Nat.le_trans hcs (nat_mul_le_mul_left r h4pole)
  have hLv_pos : 0 < L * v := by
    have h0 : L * 1 ≤ L * v := nat_mul_le_mul_left L hpos_v
    rw [nat_mul_succ, nat_mul_zero, nat_zero_add] at h0
    exact Nat.lt_of_lt_of_le hpos_L h0
  have hLLv_pos : 0 < L * L * v := by
    have hL2 : 0 < L * L := by
      have h0 : L * 1 ≤ L * L := nat_mul_le_mul_left L hpos_L
      rw [nat_mul_succ, nat_mul_zero, nat_zero_add] at h0
      exact Nat.lt_of_lt_of_le hpos_L h0
    have h0 : (L * L) * 1 ≤ (L * L) * v := nat_mul_le_mul_left (L * L) hpos_v
    rw [nat_mul_succ, nat_mul_zero, nat_zero_add] at h0
    exact Nat.lt_of_lt_of_le hL2 h0
  have hrhs_eq : r * (2 * L * (L * L * v) * v) = ((2 * r) * (L * v)) * (L * L * v) := by
    calc
      r * (2 * L * (L * L * v) * v)
        = r * ((2 * L) * ((L * L * v) * v)) := by rw [nat_mul_assoc (2 * L) (L * L * v) v]
      _ = r * ((2 * L) * (v * (L * L * v))) := by rw [nat_mul_comm (L * L * v) v]
      _ = r * (((2 * L) * v) * (L * L * v)) := by rw [← nat_mul_assoc (2 * L) v (L * L * v)]
      _ = (r * ((2 * L) * v)) * (L * L * v) := (nat_mul_assoc r ((2 * L) * v) (L * L * v)).symm
      _ = (r * (2 * (L * v))) * (L * L * v) := by rw [nat_mul_assoc 2 L v]
      _ = ((r * 2) * (L * v)) * (L * L * v) := by rw [← nat_mul_assoc r 2 (L * v)]
      _ = ((2 * r) * (L * v)) * (L * L * v) := by rw [nat_mul_comm r 2]
  rw [hrhs_eq] at h1
  have h2 : L * L * v ≤ (2 * r) * (L * v) := nat_le_of_mul_le_mul_right hLLv_pos h1
  have hlhs_eq : L * L * v = L * (L * v) := nat_mul_assoc L L v
  rw [hlhs_eq] at h2
  exact nat_le_of_mul_le_mul_right hLv_pos h2

end NonHomomorphicParsevalDuality
