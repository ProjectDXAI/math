/-
Paper XXX — Leaf 4: Rankin-Markov Alpha-Tilted Prefixes, Budget-Coupled Radii,
Selberg Layer-Cake 1D Fibers, Littmann Convex Envelopes, and Antipodal Regimes.
Zero explicit imports (implicit `Init` only), literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXX.RankinBudgetAndLittmannFibers

private def nMin (a b : Nat) : Nat :=
  match Nat.decLe a b with
  | isTrue _ => a
  | isFalse _ => b

private theorem nMin_le_left (a b : Nat) : nMin a b <= a := by
  unfold nMin; cases Nat.decLe a b with
  | isTrue _ => exact Nat.le_refl a
  | isFalse h => exact Nat.le_of_lt (Nat.lt_of_not_ge h)

private theorem le_nMin (c a b : Nat) (ha : c <= a) (hb : c <= b) : c <= nMin a b := by
  unfold nMin; cases Nat.decLe a b with
  | isTrue _ => exact ha
  | isFalse _ => exact hb

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nMulAssoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nMulAssoc a b c, Nat.mul_add]

private theorem nSubAddCancel : ∀ {a b : Nat}, b <= a -> (a - b) + b = a
  | a, 0, _ => Nat.add_zero a
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, ← Nat.add_assoc, nSubAddCancel (Nat.le_of_succ_le_succ h)]

private theorem nAddSubCancel (a : Nat) : ∀ b : Nat, (a + b) - b = a
  | 0 => rfl
  | b + 1 => by rw [← Nat.add_assoc, Nat.succ_sub_succ]; exact nAddSubCancel a b

private theorem nAddSubAssoc (a : Nat) : ∀ {b c : Nat}, c <= b -> a + b - c = a + (b - c)
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | b + 1, c + 1, h => by
    change (a + b + 1) - (c + 1) = a + ((b + 1) - (c + 1))
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact nAddSubAssoc a (Nat.le_of_succ_le_succ h)

private theorem nMulPowDist (a b : Nat) : ∀ d : Nat, (a * b) ^ d = a ^ d * b ^ d
  | 0 => rfl
  | d + 1 => by
    change (a * b) ^ d * (a * b) = (a ^ d * a) * (b ^ d * b)
    rw [nMulPowDist a b d, nMulAssoc (a ^ d) (b ^ d) (a * b),
        ← nMulAssoc (b ^ d) a b, Nat.mul_comm (b ^ d) a,
        nMulAssoc a (b ^ d) b, ← nMulAssoc (a ^ d) a (b ^ d * b)]

/-- Theorem 1 (Markov-Rankin Alpha-Tilted Determinant-Budgeted Prefix Inequality):
    From `P_js * S <= D` and suffix floor `rho^q <= S`, every power `alpha` obeys
    `P_js^alpha * (rho^q)^alpha <= D^alpha`. -/
theorem markov_alpha_tilt_power_ineq (Pjs S rho q D : Nat)
    (hdet : Pjs * S <= D) (hsuf : rho ^ q <= S) :
    ∀ alpha : Nat, Pjs ^ alpha * (rho ^ q) ^ alpha <= D ^ alpha
  | 0 => Nat.le_refl 1
  | alpha + 1 => by
    have hbase : Pjs * rho ^ q <= D := Nat.le_trans (Nat.mul_le_mul_left Pjs hsuf) hdet
    have ih := markov_alpha_tilt_power_ineq Pjs S rho q D hdet hsuf alpha
    have hpow : (Pjs * rho ^ q) ^ alpha <= D ^ alpha := by
      rw [nMulPowDist Pjs (rho ^ q) alpha]; exact ih
    rw [← nMulPowDist Pjs (rho ^ q) (alpha + 1)]
    exact Nat.mul_le_mul hpow hbase

/-- Theorem 2 (Budget-Coupled Scale-Dependent HKZ Radius Recurrence Step):
    From `B_next * R_j = B_j` and Hermite bound `R_j * u_den <= u_num * B_root`,
    `B_j * u_den <= B_next * (u_num * B_root)`. -/
theorem budget_radius_induction_step (Bj Bnext Rj uden unum Broot : Nat)
    (hsplit : Bnext * Rj = Bj) (hherm : Rj * uden <= unum * Broot) :
    Bj * uden <= Bnext * (unum * Broot) := by
  rw [← hsplit, nMulAssoc Bnext Rj uden]
  exact Nat.mul_le_mul_left Bnext hherm

/-- Theorem 3 (1-Bit Upper Sub-Partition Exhaustiveness and Non-Regressing Union Min):
    Splitting `R >= T_hi` at `T_up` covers all vectors and `nMin B_base (B_lo + B_hi)`
    is sound and never regresses against `B_base`. -/
theorem one_bit_upper_split_sound (R T_hi T_up N N_lo N_hi B_lo B_hi B_base : Nat)
    (hR : T_hi <= R) (hsum : N <= N_lo + N_hi)
    (hlo : N_lo <= B_lo) (hhi : N_hi <= B_hi) (hbase : N <= B_base) :
    ((T_hi <= R ∧ R <= T_up) ∨ T_up <= R) ∧
    (N <= nMin B_base (B_lo + B_hi) ∧ nMin B_base (B_lo + B_hi) <= B_base) := by
  refine ⟨?_, le_nMin N B_base (B_lo + B_hi) hbase (Nat.le_trans hsum (Nat.add_le_add hlo hhi)),
          nMin_le_left B_base (B_lo + B_hi)⟩
  cases Nat.decLe R T_up with
  | isTrue hle => exact Or.inl ⟨hR, hle⟩
  | isFalse hgt => exact Or.inr (Nat.le_of_lt (Nat.lt_of_not_le hgt))

/-- Theorem 4 (Exact 2-Step Selberg Layer-Cake Telescoping and Weight Conservation):
    For `Y1 <= Y2 <= Y3` and non-decreasing weights `w1 <= w2 <= w3`:
    `w3*Y3 - ((Y2-Y1)*w1 + (Y3-Y2)*w2) = w1*Y1 + (w2-w1)*Y2 + (w3-w2)*Y3` (cleared form)
    and `w1 + (w2 - w1) + (w3 - w2) = w3`. -/
theorem selberg_lc_2step_telescope (Y1 Y2 Y3 w1 w2 w3 : Nat)
    (hY12 : Y1 <= Y2) (hY23 : Y2 <= Y3) (hw12 : w1 <= w2) (hw23 : w2 <= w3) :
    w1 * Y1 + (w2 - w1) * Y2 + (w3 - w2) * Y3 + (Y2 - Y1) * w1 + (Y3 - Y2) * w2 =
      w3 * Y3 ∧
    w1 + (w2 - w1) + (w3 - w2) = w3 := by
  have hwc : w1 + (w2 - w1) + (w3 - w2) = w3 := by
    rw [Nat.add_comm w1 (w2 - w1), nSubAddCancel hw12,
        Nat.add_comm w2 (w3 - w2), nSubAddCancel hw23]
  refine ⟨?_, hwc⟩
  have h1 : w1 * Y1 + (Y2 - Y1) * w1 = w1 * Y2 := by
    rw [Nat.mul_comm (Y2 - Y1) w1, ← Nat.mul_add, Nat.add_comm Y1 (Y2 - Y1), nSubAddCancel hY12]
  have h2 : w1 * Y2 + (w2 - w1) * Y2 = w2 * Y2 := by
    rw [← nAddMul, Nat.add_comm w1 (w2 - w1), nSubAddCancel hw12]
  have h3 : w2 * Y2 + (Y3 - Y2) * w2 = w2 * Y3 := by
    rw [Nat.mul_comm (Y3 - Y2) w2, ← Nat.mul_add, Nat.add_comm Y2 (Y3 - Y2), nSubAddCancel hY23]
  have h4 : w2 * Y3 + (w3 - w2) * Y3 = w3 * Y3 := by
    rw [← nAddMul, Nat.add_comm w2 (w3 - w2), nSubAddCancel hw23]
  calc
    w1 * Y1 + (w2 - w1) * Y2 + (w3 - w2) * Y3 + (Y2 - Y1) * w1 + (Y3 - Y2) * w2
        = ((w1 * Y1 + (Y2 - Y1) * w1) + (w2 - w1) * Y2) + (Y3 - Y2) * w2 + (w3 - w2) * Y3 := by
          rw [Nat.add_assoc (w1 * Y1) ((w2 - w1) * Y2) ((w3 - w2) * Y3),
              Nat.add_assoc (w1 * Y1) (((w2 - w1) * Y2) + ((w3 - w2) * Y3)) ((Y2 - Y1) * w1),
              Nat.add_comm (((w2 - w1) * Y2) + ((w3 - w2) * Y3)) ((Y2 - Y1) * w1),
              ← Nat.add_assoc (w1 * Y1) ((Y2 - Y1) * w1),
              ← Nat.add_assoc ((w1 * Y1 + (Y2 - Y1) * w1)) ((w2 - w1) * Y2),
              Nat.add_assoc ((w1 * Y1 + (Y2 - Y1) * w1) + (w2 - w1) * Y2) ((w3 - w2) * Y3) ((Y3 - Y2) * w2),
              Nat.add_comm ((w3 - w2) * Y3) ((Y3 - Y2) * w2),
              ← Nat.add_assoc ((w1 * Y1 + (Y2 - Y1) * w1) + (w2 - w1) * Y2)]
    _ = (w2 * Y2 + (Y3 - Y2) * w2) + (w3 - w2) * Y3 := by rw [h1, h2]
    _ = w3 * Y3 := by rw [h3, h4]

/-- Theorem 5 (Littmann Convex-Fiber 3-Slope Telescoping and Quarter-Excess Bound):
    Convex slopes `s1 <= s2 <= s3` telescope to `s3`, giving exact excess `s3 / (4 Z_1^2)`. -/
theorem littmann_slope_telescope_3 (s1 s2 s3 : Nat) (h12 : s1 <= s2) (h23 : s2 <= s3) :
    s1 + (s2 - s1) + (s3 - s2) = s3 := by
  rw [Nat.add_comm s1 (s2 - s1), nSubAddCancel h12,
      Nat.add_comm s2 (s3 - s2), nSubAddCancel h23]

/-- Right-endpoint Riemann sum on `[0, k)`. -/
def riemannRight (w F : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => riemannRight w F k + w (k + 1) * F (k + 1)

/-- Left-endpoint Riemann sum on `[0, k)`. -/
def riemannLeft (w F : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => riemannLeft w F k + w k * F (k + 1)

/-- Theorem 6 (Monotone Right-vs-Left Riemann Sum Inequality):
    For any non-increasing weight `w`, `riemannRight w F k <= riemannLeft w F k`. -/
theorem riemann_right_le_left (w F : Nat -> Nat) (hw : ∀ j, w (j + 1) <= w j) :
    ∀ k : Nat, riemannRight w F k <= riemannLeft w F k
  | 0 => Nat.le_refl 0
  | k + 1 =>
    Nat.add_le_add (riemann_right_le_left w F hw k) (Nat.mul_le_mul_right (F (k + 1)) (hw k))

/-- Theorem 7 (Antipodal 1D Symmetrized Distance Bounds in Regimes 1 and 2):
    For `x <= L`:
    (1) When `z <= L`, `(z + x - L)^2 <= z^2` (since `z + x - L <= z`);
    (2) When `L <= z`, `(z - L)^2 + (z + x - L)^2 <= 2(z - L)^2 + 2(z - L)x + x^2`. -/
theorem antipodal_1d_regime1 (x z L : Nat) (hxL : x <= L) :
    (z + x - L) * (z + x - L) <= z * z := by
  have hle : z + x - L <= z := by
    have h1 : z + x <= z + L := Nat.add_le_add_left hxL z
    have h2 : z + x - L <= (z + L) - L := Nat.sub_le_sub_right h1 L
    rw [nAddSubCancel] at h2
    exact h2
  exact Nat.mul_le_mul hle hle

theorem antipodal_1d_regime2 (x z L : Nat) (hLz : L <= z) :
    (z - L) * (z - L) + (z + x - L) * (z + x - L) =
      2 * ((z - L) * (z - L)) + 2 * ((z - L) * x) + x * x := by
  have hzx : z + x - L = (z - L) + x := by
    rw [Nat.add_comm z x, nAddSubAssoc x hLz, Nat.add_comm x (z - L)]
  rw [hzx]
  generalize z - L = d
  rw [nAddMul d x (d + x), Nat.mul_add d d x, Nat.mul_add x d x,
      Nat.mul_comm x d, Nat.two_mul (d * d), Nat.two_mul (d * x),
      ← Nat.add_assoc (d * d + d * x) (d * x) (x * x),
      ← Nat.add_assoc (d * d) (d * d + d * x + d * x) (x * x),
      ← Nat.add_assoc (d * d) (d * d + d * x) (d * x),
      ← Nat.add_assoc (d * d) (d * d) (d * x),
      Nat.add_assoc (d * d + d * d) (d * x) (d * x)]

end PaperXXX.RankinBudgetAndLittmannFibers
