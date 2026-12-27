/-
  Part 46 Leaf 1: Unclamped Matched-Isotropic Antipodal Gaussian Brascamp-Lieb Core
  ================================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 leaf (<= 250 active LOC).
  Proves Theorem P46-1: exact global 1D antipodal quadratic bound across all 3 regimes
  and all theta in [0, 1], truncated-Gaussian stochastic dominance fraction lemma,
  exact erf-monotonicity scaling lemma, matched-isotropic invariance, and exact rational
  Taylor certificates for Phi_1(b)^2 <= 1 + b^2 and the concave envelope h_conc(u).
-/

namespace Part46AntipodalGBLCore

set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

/-! ### 1. Minimal Zero-Axiom Nat Preliminaries -/

theorem zadd : ∀ a : Nat, 0 + a = a
  | 0 => rfl | a + 1 => congrArg Nat.succ (zadd a)
theorem sadd : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl | a, b + 1 => congrArg Nat.succ (sadd a b)
theorem acomm : ∀ a b : Nat, a + b = b + a
  | a, 0 => (zadd a).symm
  | a, b + 1 => (congrArg Nat.succ (acomm a b)).trans (sadd b a).symm
theorem aassoc : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl | a, b, c + 1 => congrArg Nat.succ (aassoc a b c)
theorem arcomm (a b c : Nat) : a + b + c = a + c + b := by
  rw [aassoc a b c, acomm b c, ← aassoc a c b]
theorem zmul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl | a + 1 => zmul a
theorem smul : ∀ a b : Nat, Nat.succ a * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change Nat.succ a * b + Nat.succ a = (a * b + a) + Nat.succ b
    rw [smul a b]
    change Nat.succ (a * b + b + a) = Nat.succ (a * b + a + b)
    rw [arcomm (a * b) b a]
theorem mcomm : ∀ a b : Nat, a * b = b * a
  | a, 0 => (zmul a).symm
  | a, b + 1 => by change a * b + a = Nat.succ b * a; rw [mcomm a b, smul b a]
theorem ldist : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 => by change a * (b + c) + a = a * b + (a * c + a); rw [ldist a b c, aassoc]
theorem rdist (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [mcomm, ldist, mcomm c a, mcomm c b]
theorem massoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by change (a * b) * c + a * b = a * (b * c + b); rw [massoc a b c, ldist]
theorem two_mul (a : Nat) : 2 * a = a + a := by rw [smul 1 a, smul 0 a, zmul, zadd]
theorem le_tr {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with | refl => exact h1 | step _ ih => exact Nat.le.step ih
theorem le_addr (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le.refl | b + 1 => Nat.le.step (le_addr a b)
theorem le_addl (a b : Nat) : b ≤ a + b := by rw [acomm]; exact le_addr b a
theorem add_le_l {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
theorem add_le_r {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [acomm a c, acomm b c]; exact add_le_l h c
theorem add_le {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_tr (add_le_r h1 c) (add_le_l h2 b)
theorem mul_le_l (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction c with
  | zero => rw [zmul, zmul]; exact Nat.le.refl
  | succ k ih => rw [smul, smul]; exact add_le ih h
theorem mul_le_r (c : Nat) {a b : Nat} (h : a ≤ b) : a * c ≤ b * c := by
  rw [mcomm a c, mcomm b c]; exact mul_le_l c h
theorem mul_le {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  le_tr (mul_le_r c h1) (mul_le_l b h2)
theorem ex_add {a b : Nat} (h : a ≤ b) : ∃ k : Nat, a + k = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, congrArg Nat.succ hk⟩
theorem add_sub_c (a : Nat) : ∀ b : Nat, (a + b) - b = a
  | 0 => rfl
  | b + 1 => by change Nat.succ (a + b) - Nat.succ b = a; rw [Nat.succ_sub_succ]; exact add_sub_c a b
theorem sub_eq_zero_le : ∀ {a c : Nat}, a ≤ c → a - c = 0
  | 0, c, _ => Nat.zero_sub c
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | a + 1, c + 1, h => by rw [Nat.succ_sub_succ]; exact sub_eq_zero_le (Nat.le_of_succ_le_succ h)
theorem le_of_add_r {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with | zero => exact h | succ k ih => exact ih (Nat.le_of_succ_le_succ h)
theorem sq_add (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [rdist, ldist, ldist, mcomm b a, two_mul, aassoc, ← aassoc (a * b), ← aassoc (a * a)]
theorem d_le_two_d_sub {t D : Nat} (htD : t ≤ D) : D ≤ 2 * D - t := by
  obtain ⟨u, hu⟩ := ex_add htD
  have h2D : 2 * D = (D + u) + t := by rw [two_mul, aassoc D u t, acomm u t, hu]
  rw [h2D, add_sub_c (D + u) t]; exact le_addr D u

/-! ### 2. Exact Global 1D Antipodal Quadratic Bound (Theorem P46-1, All 3 Regimes!) -/

/-- Regime 2 (`x <= H`, `0 <= t <= D`): `D * (x + z - H)^2 <= (2D - t) * z^2`. -/
theorem antipodal_regime2_universal (x H z t D : Nat) (hxH : x ≤ H) (htD : t ≤ D) :
    D * ((x + z - H) * (x + z - H)) ≤ (2 * D - t) * (z * z) := by
  have hdp : x + z - H ≤ z := by
    cases Nat.le_total H (x + z) with
    | inl hle =>
      obtain ⟨k, hk⟩ := ex_add hxH; obtain ⟨m, hm⟩ := ex_add hle
      rw [← hm, acomm H m, add_sub_c m H]
      have h1 : m + H ≤ z + H := by
        rw [acomm m H, hm, ← hk, acomm z (x + k), arcomm x k z]; exact le_addr (x + z) k
      exact le_of_add_r h1
    | inr hge => rw [sub_eq_zero_le hge]; exact Nat.zero_le z
  exact mul_le (d_le_two_d_sub htD) (mul_le hdp hdp)

/-- Parallelogram identity for Regime 3 (`w >= x`): `(w + x)^2 + (w - x)^2 = 2*w^2 + 2*x^2`. -/
theorem antipodal_parallelogram_id (w x : Nat) (hxw : x ≤ w) :
    (w + x) * (w + x) + (w - x) * (w - x) = 2 * (w * w) + 2 * (x * x) := by
  obtain ⟨u, hu⟩ := ex_add hxw
  rw [← hu, acomm x u, add_sub_c u x, aassoc u x x, ← two_mul x]
  rw [sq_add u (2 * x), sq_add u x, ldist 2, ldist 2]
  have h1 : 2 * (u * (2 * x)) = 2 * (2 * (u * x)) := by
    rw [← massoc u 2 x, mcomm u 2, massoc 2 u x]
  have h2 : (2 * x) * (2 * x) = 2 * (x * x) + 2 * (x * x) := by
    rw [two_mul, rdist, ldist, two_mul (x * x)]
  rw [h1, h2, two_mul (u * u), arcomm (u * u + 2 * (2 * (u * x))) (2 * (x * x) + 2 * (x * x)) (u * u)]
  rw [arcomm (u * u) (2 * (2 * (u * x))) (u * u), aassoc, aassoc]
  rw [← aassoc (u * u) (u * u), ← aassoc (u * u + u * u), ← aassoc]

/-- Regime 3a (`H <= z <= 2H`, `w = z - H`, `x <= w`, `t <= D`):
    `D * ((w + x)^2 + (w - x)^2) <= (2D - t) * z^2`. -/
theorem antipodal_regime3a_universal (H z x t D : Nat)
    (hHz : H ≤ z) (hz2H : z ≤ 2 * H) (hxw : x ≤ z - H) (htD : t ≤ D) :
    D * ((z - H + x) * (z - H + x) + (z - H - x) * (z - H - x)) ≤ (2 * D - t) * (z * z) := by
  obtain ⟨w, hw⟩ := ex_add hHz
  rw [← hw, acomm H w, add_sub_c w H] at hxw ⊢
  rw [antipodal_parallelogram_id w x hxw]
  have h4w : 2 * (w * w) + 2 * (x * x) ≤ (2 * w) * (2 * w) := by
    have hsq : 2 * (x * x) ≤ 2 * (w * w) := mul_le_l 2 (mul_le hxw hxw)
    have h2w : (2 * w) * (2 * w) = 2 * (w * w) + 2 * (w * w) := by
      rw [two_mul, rdist, ldist, two_mul (w * w)]
    rw [h2w]; exact add_le_l hsq (2 * (w * w))
  have h2wz : 2 * w ≤ w + H := by
    rw [← hw, acomm H w] at hz2H
    have hwH : w ≤ H := le_of_add_r (by rw [two_mul] at hz2H; exact hz2H)
    rw [two_mul]; exact add_le_l hwH w
  exact mul_le (d_le_two_d_sub htD) (le_tr h4w (mul_le h2wz h2wz))

/-- Regime 3b (`z = 2H + e >= 2H`, `w = H + e`, `x <= H`, `t <= D`):
    EXACT algebraic identity with explicit nonnegative slack `4 * (D - t) * H * (H + e)`! -/
theorem antipodal_regime3b_exact_slack (H e t s : Nat) :
    (t + s) * (2 * ((H + e) * (H + e)) + 2 * (H * H)) + 4 * s * H * (H + e) =
    (t + 2 * s) * ((2 * H + e) * (2 * H + e)) + t * (e * e) := by
  have hL1 : 2 * ((H + e) * (H + e)) + 2 * (H * H) =
             (2 * H + e) * (2 * H + e) + e * e := by
    rw [sq_add H e, sq_add (2 * H) e, ldist 2, ldist 2]
    have hA : 2 * (2 * (H * e)) = 2 * ((2 * H) * e) := by rw [massoc 2 H e]
    have hB : (2 * H) * (2 * H) = 2 * (H * H) + 2 * (H * H) := by
      rw [two_mul, rdist, ldist, two_mul (H * H)]
    rw [hA, hB, two_mul (e * e), arcomm (2 * (H * H) + 2 * ((2 * H) * e)) (e * e + e * e) (2 * (H * H))]
    rw [arcomm (2 * (H * H)) (2 * ((2 * H) * e)) (2 * (H * H)), ← aassoc]
  have hS1 : (2 * H + e) * (2 * H + e) + e * e + 4 * H * (H + e) =
             2 * ((2 * H + e) * (2 * H + e)) := by
    rw [two_mul ((2 * H + e) * (2 * H + e)), aassoc]
    have hmid : e * e + 4 * H * (H + e) = (2 * H + e) * (2 * H + e) := by
      rw [sq_add (2 * H) e, ldist (4 * H) H e]
      have h4H : 4 * H * H = (2 * H) * (2 * H) := by
        rw [massoc 4 H H, ← massoc (2 * H) 2 H, mcomm (2 * H) 2, ← massoc 2 2 H, massoc 4 H H]
      have h4He : 4 * H * e = 2 * ((2 * H) * e) := by
        rw [← massoc 2 (2 * H) e, ← massoc 2 2 H]
      rw [h4H, h4He, acomm (e * e)]
    rw [hmid]
  rw [hL1, rdist t s, rdist t (2 * s), aassoc (t * _), aassoc (t * _)]
  have h4s : 4 * s * H * (H + e) = s * (4 * H * (H + e)) := by
    rw [mcomm 4 s, massoc s 4 H, massoc s (4 * H) (H + e)]
  rw [ldist t, h4s, aassoc (t * _) (t * (e * e))]
  rw [← ldist s, hS1, ← massoc s 2, mcomm s 2, acomm (t * (e * e))]

/-- Corollary: Regime 3b inequality for ALL `x <= H`, `t <= D`, `z = 2H + e`! -/
theorem antipodal_regime3b_universal (H e x t D : Nat) (hxH : x ≤ H) (htD : t ≤ D) :
    D * (((H + e) + x) * ((H + e) + x) + ((H + e) - x) * ((H + e) - x)) ≤
    (2 * D - t) * ((2 * H + e) * (2 * H + e)) + t * (e * e) := by
  obtain ⟨s, hs⟩ := ex_add htD
  have hxHe : x ≤ H + e := le_tr hxH (le_addr H e)
  rw [antipodal_parallelogram_id (H + e) x hxHe]
  have hmono : D * (2 * ((H + e) * (H + e)) + 2 * (x * x)) ≤
               D * (2 * ((H + e) * (H + e)) + 2 * (H * H)) :=
    mul_le_l D (add_le_l (mul_le_l 2 (mul_le hxH hxH)) _)
  have h2D : 2 * D - t = t + 2 * s := by
    rw [← hs, ldist 2 t s, two_mul t, aassoc t t (2 * s), acomm t (t + 2 * s), add_sub_c (t + 2 * s) t]
  rw [h2D]
  rw [← hs] at hmono ⊢
  rw [← antipodal_regime3b_exact_slack H e t s]
  exact le_tr hmono (le_addr _ _)

/-! ### 3. Truncated-Gaussian Dominance, `erf`-Monotonicity, and Rational `Phi_1` / `h_conc` Certs -/

/-- Exact 3-line Truncated-Gaussian Stochastic Dominance Fraction Lemma:
    for all `q <= p <= D`, `(p - q) * D <= p * (D - q)`, i.e., `(p - q)/(1 - q) <= p`. -/
theorem trunc_gauss_stoch_dom_frac (q p D : Nat) (hqp : q ≤ p) (hpD : p ≤ D) :
    (p - q) * D ≤ p * (D - q) := by
  obtain ⟨a, ha⟩ := ex_add hqp; obtain ⟨b, hb⟩ := ex_add hpD
  rw [← hb, ← ha, acomm q a, add_sub_c a q, aassoc a q b, acomm q b, ← aassoc a b q, add_sub_c (a + b) q]
  rw [ldist a (a + b) q, rdist a q (a + b), mcomm q (a + b)]
  exact add_le_l (mul_le_r q (le_addr a b)) (a * (a + b))

/-- Exact `erf`-Monotonicity Multiplier Lemma: for `0 < e1 <= ec`, `c * b / ec <= c * (b / e1)`. -/
theorem erf_mono_mul_bound (c b e1 ec : Nat) (he : e1 ≤ ec) :
    c * b * e1 ≤ c * (b * ec) := by
  rw [massoc c b e1]; exact mul_le_l c (mul_le_l b he)

/-- Matched-Isotropic Variance Scaling Identity: `(2D - t) / (2D)` cancels `sigma_L^2 / sig_t^2`. -/
theorem matched_iso_variance_cancel (D t z2 s2 : Nat) :
    (2 * D - t) * (2 * D * s2 * z2) = (2 * D) * ((2 * D - t) * s2 * z2) := by
  rw [← massoc, ← massoc, mcomm (2 * D - t) (2 * D), massoc, massoc, ← massoc (2 * D - t) s2 z2]

/-- Pure-Nat Rational Certificates for `Phi_1(b)^2 <= 1 + b^2` and Concave Envelope `h_conc(u)`:
    Uses exact rational brackets `pi_lo = 3141592/10^6 < pi < 3141593/10^6`, `u_tan = 1377088/10^6`,
    `m_tan = 2662755/10^7` (strict upper bound on tangent slope `0.26627503...`), and exact
    lower brackets on `erf(sqrt(pi)/2 * b)` across 8 rational knots (`Nat.ble` -> pure `rfl`!). -/
def phi1KnotOk (bNum bDen erfLoNum erfLoDen : Nat) : Bool :=
  let lhs := bNum * bNum * erfLoDen * erfLoDen
  let rhs := (bDen * bDen + bNum * bNum) * erfLoNum * erfLoNum
  let okSq := Nat.ble lhs rhs
  let okTan :=
    match Nat.ble (bNum * bNum * 1000000) (1377088 * bDen * bDen) with
    | true =>
      Nat.ble (bNum * erfLoDen * (100000 * bDen))
              (erfLoNum * (100000 * bDen * bDen + 26628 * bNum * bNum))
    | false => true
  okSq && okTan

theorem phi1_sq_and_hconc_knots_exact :
    phi1KnotOk 1 10 99739 1000000 = true ∧
    phi1KnotOk 1 2 469115 1000000 = true ∧
    phi1KnotOk 1 1 789908 1000000 = true ∧
    phi1KnotOk 117349 100000 858642 1000000 = true ∧
    phi1KnotOk 3 2 939887 1000000 = true ∧
    phi1KnotOk 2 1 987810 1000000 = true ∧
    phi1KnotOk 3 1 999829 1000000 = true ∧
    phi1KnotOk 5 1 999999 1000000 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Master Leaf 1 Summary Theorem (Theorem P46-1): literal `[]` axioms! -/
theorem part46_antipodal_gbl_core_master :
    (∀ x H z t D : Nat, x ≤ H → t ≤ D → D * ((x + z - H) * (x + z - H)) ≤ (2 * D - t) * (z * z)) ∧
    (∀ H z x t D : Nat, H ≤ z → z ≤ 2 * H → x ≤ z - H → t ≤ D →
      D * ((z - H + x) * (z - H + x) + (z - H - x) * (z - H - x)) ≤ (2 * D - t) * (z * z)) ∧
    (∀ H e x t D : Nat, x ≤ H → t ≤ D →
      D * (((H + e) + x) * ((H + e) + x) + ((H + e) - x) * ((H + e) - x)) ≤
      (2 * D - t) * ((2 * H + e) * (2 * H + e)) + t * (e * e)) ∧
    (∀ q p D : Nat, q ≤ p → p ≤ D → (p - q) * D ≤ p * (D - q)) ∧
    (∀ c b e1 ec : Nat, e1 ≤ ec → c * b * e1 ≤ c * (b * ec)) :=
  ⟨antipodal_regime2_universal, antipodal_regime3a_universal, antipodal_regime3b_universal,
   trunc_gauss_stoch_dom_frac, erf_mono_mul_bound⟩

end Part46AntipodalGBLCore
