-- Discrete cubic and quartic sum-of-squares algebraic cores for the
-- Anderson-Khintchine symmetric 2-convex hinge bound (KP2) and disjoint-polarity
-- two-threshold Prophet majorant. Zero external imports, literal [] axioms.

namespace CubeNativeProphetLaplace.AndersonKhintchineCubicSOS

namespace Internal

theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add a (b * k) b, ih]

theorem nExistsAdd {a b : Nat} (h : a <= b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @step m _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨d + 1, by rw [hd]; rfl⟩

theorem nLeOfMulLeMulLeftPos {k a b : Nat} (hk : 0 < k) (h : k * a <= k * b) : a <= b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    cases Nat.eq_or_lt_of_le hba with
    | inl heq => rw [heq]; exact Nat.le_refl a
    | inr hlt => exact False.elim (Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_left hlt hk))

theorem nSub_anti_right {a b c : Nat} (h : b <= c) : a - c <= a - b := by
  induction h with
  | refl => exact Nat.le_refl (a - b)
  | @step m _ ih => exact Nat.le_trans (Nat.pred_le (a - m)) ih

theorem nPow_mono_base {a b : Nat} (h : a <= b) : ∀ k : Nat, a ^ k <= b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (nPow_mono_base h k) h

theorem nSqAdd (x y : Nat) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Nat.mul_add (x + y) x y, nAddMul x y x, nAddMul x y y, Nat.mul_comm y x,
      Nat.add_assoc (x * x) (x * y) (x * y + y * y),
      ← Nat.add_assoc (x * y) (x * y) (y * y), ← Nat.two_mul (x * y), ← Nat.add_assoc]

theorem nAddTwoMul (z : Nat) : z + 2 * z = 3 * z := by
  rw [show (3 : Nat) = 1 + 2 from rfl, nAddMul 1 2 z, Nat.one_mul]

theorem nTwoMulAdd (z : Nat) : 2 * z + z = 3 * z := by rw [Nat.add_comm, nAddTwoMul]

theorem nCubeAdd (x y : Nat) :
    (x + y) * (x + y) * (x + y) =
      x * x * x + 3 * (x * x * y) + 3 * (x * (y * y)) + y * y * y := by
  rw [nSqAdd x y, Nat.mul_add, nAddMul, nAddMul, nAddMul, nAddMul]
  have h1 : (2 * (x * y)) * x = 2 * (x * x * y) := by
    rw [nMulAssoc 2 (x * y) x, Nat.mul_comm (x * y) x, ← nMulAssoc x x y]
  have h2 : (y * y) * x = x * (y * y) := Nat.mul_comm (y * y) x
  have h3 : (2 * (x * y)) * y = 2 * (x * (y * y)) := by rw [nMulAssoc 2 (x * y) y, nMulAssoc x y y]
  rw [h1, h2, h3]
  have hr : ((x * x * x + 2 * (x * x * y)) + x * (y * y)) + ((x * x * y + 2 * (x * (y * y))) + y * y * y) =
      x * x * x + (x * x * y + 2 * (x * x * y)) + (x * (y * y) + 2 * (x * (y * y))) + y * y * y := by
    rw [Nat.add_assoc (x * x * x) (2 * (x * x * y)) (x * (y * y)),
        Nat.add_assoc (x * x * x) (2 * (x * x * y) + x * (y * y)) ((x * x * y + 2 * (x * (y * y))) + y * y * y),
        ← Nat.add_assoc (2 * (x * x * y) + x * (y * y)) (x * x * y + 2 * (x * (y * y))) (y * y * y)]
    have hm : (2 * (x * x * y) + x * (y * y)) + (x * x * y + 2 * (x * (y * y))) =
        (x * x * y + 2 * (x * x * y)) + (x * (y * y) + 2 * (x * (y * y))) := by
      rw [Nat.add_comm (2 * (x * x * y)) (x * (y * y)),
          Nat.add_assoc (x * (y * y)) (2 * (x * x * y)) (x * x * y + 2 * (x * (y * y))),
          ← Nat.add_assoc (2 * (x * x * y)) (x * x * y) (2 * (x * (y * y))),
          Nat.add_comm (2 * (x * x * y)) (x * x * y),
          ← Nat.add_assoc (x * (y * y)) (x * x * y + 2 * (x * x * y)) (2 * (x * (y * y))),
          Nat.add_comm (x * (y * y)) (x * x * y + 2 * (x * x * y)), Nat.add_assoc]
    rw [hm, ← Nat.add_assoc (x * x * x), ← Nat.add_assoc (x * x * x)]
  rw [hr, nAddTwoMul (x * x * y), nAddTwoMul (x * (y * y))]

theorem nMulSq (k x : Nat) : (k * x) * (k * x) = (k * k) * (x * x) := by
  rw [nMulAssoc k x (k * x), Nat.mul_comm x (k * x), nMulAssoc k x x, ← nMulAssoc k k (x * x)]

theorem nMulCube (k x : Nat) : (k * x) * (k * x) * (k * x) = (k * k * k) * (x * x * x) := by
  rw [nMulSq k x, nMulAssoc (k * k) (x * x) (k * x), Nat.mul_comm (x * x) (k * x),
      nMulAssoc k x (x * x), Nat.mul_comm x (x * x), ← nMulAssoc (k * k) k (x * x * x)]

theorem nCube3x (x d : Nat) :
    4 * ((3 * x + d) * (3 * x + d) * (3 * x + d)) =
      108 * (x * x * x) + 108 * (x * x * d) + 36 * (x * (d * d)) + 4 * (d * d * d) := by
  rw [nCubeAdd (3 * x) d, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have r1 : 4 * ((3 * x) * (3 * x) * (3 * x)) = 108 * (x * x * x) := by
    rw [nMulCube 3 x, ← nMulAssoc 4 27 (x * x * x)]
  have r2 : 4 * (3 * ((3 * x) * (3 * x) * d)) = 108 * (x * x * d) := by
    rw [nMulSq 3 x, nMulAssoc 9 (x * x) d, ← nMulAssoc 3 9 (x * x * d), ← nMulAssoc 4 27 (x * x * d)]
  have r3 : 4 * (3 * ((3 * x) * (d * d))) = 36 * (x * (d * d)) := by
    rw [nMulAssoc 3 x (d * d), ← nMulAssoc 3 3 (x * (d * d)), ← nMulAssoc 4 9 (x * (d * d))]
  rw [r1, r2, r3]

theorem nSq_ge_four_prod (a b : Nat) : 4 * (a * b) <= (a + b) * (a + b) := by
  cases Nat.le_total a b with
  | inl hab =>
    obtain ⟨d, rfl⟩ := nExistsAdd hab
    have hl : 4 * (a * (a + d)) = 4 * (a * a) + 4 * (a * d) := by rw [Nat.mul_add, Nat.mul_add]
    have hr : (a + (a + d)) * (a + (a + d)) = 4 * (a * a) + 4 * (a * d) + d * d := by
      have h1 : a + (a + d) = 2 * a + d := by rw [← Nat.add_assoc, Nat.two_mul]
      rw [h1, nSqAdd (2 * a) d, nMulSq 2 a, nMulAssoc 2 a d, ← nMulAssoc 2 2 (a * d)]
    rw [hl, hr]; exact Nat.le_add_right _ (d * d)
  | inr hba =>
    obtain ⟨d, rfl⟩ := nExistsAdd hba
    have hl : 4 * ((b + d) * b) = 4 * (b * b) + 4 * (b * d) := by
      rw [Nat.mul_comm (b + d) b, Nat.mul_add, Nat.mul_add]
    have hr : ((b + d) + b) * ((b + d) + b) = 4 * (b * b) + 4 * (b * d) + d * d := by
      have h1 : (b + d) + b = 2 * b + d := by rw [Nat.add_comm (b + d) b, ← Nat.add_assoc, Nat.two_mul]
      rw [h1, nSqAdd (2 * b) d, nMulSq 2 b, nMulAssoc 2 b d, ← nMulAssoc 2 2 (b * d)]
    rw [hl, hr]; exact Nat.le_add_right _ (d * d)

theorem nCubicCase1 (b d : Nat) :
    27 * ((2 * b + d) * (2 * b + d) * b) <= 4 * ((3 * b + d) * (3 * b + d) * (3 * b + d)) := by
  have hl : 27 * ((2 * b + d) * (2 * b + d) * b) =
      108 * (b * b * b) + 108 * (b * b * d) + 27 * (b * (d * d)) := by
    rw [nSqAdd (2 * b) d, nMulSq 2 b, nMulAssoc 2 b d, ← nMulAssoc 2 2 (b * d),
        nAddMul, nAddMul, Nat.mul_add, Nat.mul_add]
    have t1 : 27 * (4 * (b * b) * b) = 108 * (b * b * b) := by
      rw [nMulAssoc 4 (b * b) b, ← nMulAssoc 27 4 (b * b * b)]
    have t2 : 27 * (4 * (b * d) * b) = 108 * (b * b * d) := by
      rw [nMulAssoc 4 (b * d) b, Nat.mul_comm (b * d) b, ← nMulAssoc b b d, ← nMulAssoc 27 4 (b * b * d)]
    rw [t1, t2, Nat.mul_comm (d * d) b]
  rw [hl, nCube3x b d]
  have hmid : 27 * (b * (d * d)) <= 36 * (b * (d * d)) := Nat.mul_le_mul_right (b * (d * d)) (by decide : 27 <= 36)
  exact Nat.le_trans (Nat.add_le_add_left hmid _) (Nat.le_add_right _ (4 * (d * d * d)))

theorem nCubicCase2 (a d : Nat) :
    108 * (a * a * (a + d)) <= 4 * ((3 * a + d) * (3 * a + d) * (3 * a + d)) := by
  rw [Nat.mul_add (a * a) a d, Nat.mul_add, nCube3x a d]
  exact Nat.le_trans (Nat.le_add_right _ (36 * (a * (d * d)))) (Nat.le_add_right _ (4 * (d * d * d)))

end Internal

open Internal

/-- Exact cubic SOS core of KP2: 27 * a^2 * b <= 4 * (a + b)^3 for all a, b : Nat. -/
theorem cubic_khintchine_sos_core (a b : Nat) :
    27 * (a * a * b) <= 4 * ((a + b) * (a + b) * (a + b)) := by
  cases Nat.le_total (2 * b) a with
  | inl hge =>
    obtain ⟨d, rfl⟩ := nExistsAdd hge
    have hsum : (2 * b + d) + b = 3 * b + d := by
      rw [Nat.add_comm (2 * b) d, Nat.add_assoc d (2 * b) b, Nat.add_comm (2 * b) b, nAddTwoMul b, Nat.add_comm]
    rw [hsum]; exact nCubicCase1 b d
  | inr hle =>
    obtain ⟨d, hd⟩ := nExistsAdd hle
    have hmul8 : 8 * (27 * (a * a * b)) <= 8 * (4 * ((a + b) * (a + b) * (a + b))) := by
      have hl : 8 * (27 * (a * a * b)) = 108 * (a * a * (a + d)) := by
        calc 8 * (27 * (a * a * b)) = 108 * (2 * (a * a * b)) := by rw [← nMulAssoc 8 27, ← nMulAssoc 108 2]
          _ = 108 * (a * a * (2 * b)) := by rw [Nat.mul_comm 2 (a * a * b), nMulAssoc (a * a) b 2, Nat.mul_comm b 2]
          _ = 108 * (a * a * (a + d)) := by rw [hd]
      have hr : 8 * (4 * ((a + b) * (a + b) * (a + b))) = 4 * ((3 * a + d) * (3 * a + d) * (3 * a + d)) := by
        have h2ab : 2 * (a + b) = 3 * a + d := by rw [Nat.mul_add 2 a b, hd, ← Nat.add_assoc, nTwoMulAdd a]
        have h8 : 8 * ((a + b) * (a + b) * (a + b)) = (2 * (a + b)) * (2 * (a + b)) * (2 * (a + b)) :=
          (nMulCube 2 (a + b)).symm
        rw [← nMulAssoc 8 4, Nat.mul_comm 8 4, nMulAssoc 4 8, h8, h2ab]
      rw [hl, hr]; exact nCubicCase2 a d
    exact nLeOfMulLeMulLeftPos (by decide : 0 < 8) hmul8

/-- Exact equality at the saddle a = 2*b (y = (a + b)/b = 3). -/
theorem cubic_khintchine_sharp_at_y3 (b : Nat) :
    27 * ((2 * b) * (2 * b) * b) = 4 * ((2 * b + b) * (2 * b + b) * (2 * b + b)) := by
  rw [nTwoMulAdd b, nMulSq 2 b, nMulCube 3 b,
      nMulAssoc 4 (b * b) b, ← nMulAssoc 27 4 (b * b * b), ← nMulAssoc 4 27 (b * b * b)]

/-- Quartic core of the weaker third-moment bound: 16 * a^2 * b^2 <= (a + b)^4. -/
theorem quartic_kp3_core (a b : Nat) :
    16 * ((a * a) * (b * b)) <= ((a + b) * (a + b)) * ((a + b) * (a + b)) := by
  have h := nSq_ge_four_prod a b
  have hsq := Nat.mul_le_mul h h
  have hl : (4 * (a * b)) * (4 * (a * b)) = 16 * ((a * a) * (b * b)) := by
    rw [nMulAssoc 4 (a * b) (4 * (a * b)), Nat.mul_comm (a * b) (4 * (a * b)),
        nMulAssoc 4 (a * b) (a * b), ← nMulAssoc 4 4 ((a * b) * (a * b))]
    have hab : (a * b) * (a * b) = (a * a) * (b * b) := by
      rw [nMulAssoc a b (a * b), Nat.mul_comm b (a * b), nMulAssoc a b b, ← nMulAssoc a a (b * b)]
    rw [hab]
  rw [← hl]; exact hsq

/-- Cleared-denominator variance strict improvement: 1/12 < pi/32 (using 314/100 < pi). -/
theorem true_var_beats_spherical_convex_order : 32 * 100 < 12 * 314 := by decide

/-- Two-threshold disjoint-polarity hinge monotonicity: (z - (a + M)) <= (z - a). -/
theorem two_threshold_hinge_mono (z a M : Nat) : z - (a + M) <= z - a :=
  nSub_anti_right (Nat.le_add_right a M)

/-- Disjoint-polarity margin dominates single-threshold splitting when SM <= S0. -/
theorem disjoint_polarity_margin_le (a S0 SM : Nat) (hSM : SM <= S0) :
    2 * a + S0 + SM <= 2 * a + 2 * S0 := by
  rw [Nat.two_mul S0, ← Nat.add_assoc (2 * a) S0 S0]
  exact Nat.add_le_add_left hSM (2 * a + S0)

/-- Volume power monotonicity under tightened margin: (D + g_new)^d <= (D + g_old)^d. -/
theorem disjoint_polarity_volume_power_mono (D g_new g_old d : Nat) (hg : g_new <= g_old) :
    (D + g_new) ^ d <= (D + g_old) ^ d :=
  nPow_mono_base (Nat.add_le_add_left hg D) d

end CubeNativeProphetLaplace.AndersonKhintchineCubicSOS
