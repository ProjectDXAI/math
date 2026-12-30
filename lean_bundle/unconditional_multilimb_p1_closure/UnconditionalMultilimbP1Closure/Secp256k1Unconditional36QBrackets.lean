-- Exact integer/rational bracket theorems converting outward-rounded verified
-- (E_{phi_0}, E_xi, C_p(L)) inputs into literal unconditional-reduction secp256k1
-- gate lower bounds on archived Paper XLVI K[s] certificates (> 32.2477Q at r = 15,
-- > 36.1849Q and > 2^55 at byte-aligned r = 16 Classical, > 33.3388Q Elementary,
-- > 26.4022Q at r = 17 Classical), plus exact Theorem 6.3 shift-count bounds
-- q_walk = floor((M - 1) / h) + 1 and mu_3-collapse impossibility 3(M - 1)^2 < p
-- for Level-2 d = r + 1 separation. Zero explicit imports, literal [] axioms.

namespace UnconditionalMultilimbP1Closure.Secp256k1Unconditional36QBrackets

private def divFuel (h : Nat) : Nat -> Nat -> Nat
  | 0, _ => 0
  | fuel + 1, m =>
    if h = 0 then 0
    else if m < h then 0
    else 1 + divFuel h fuel (m - h)

/-- Axiom-free structural Euclidean floor division floor(m / h). -/
def floorDiv (m h : Nat) : Nat := divFuel h m m

private theorem nMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add a (b * k) b, ih]

private theorem nSubAddCancel {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m =>
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, ih (Nat.le_of_succ_le_succ h)]

private theorem nPowAdd (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih => rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, nMulAssoc]

private theorem nMulPow (a b e : Nat) : (a * b) ^ e = a ^ e * b ^ e := by
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    rw [nMulAssoc (a ^ k) (b ^ k) (a * b), Nat.mul_comm (b ^ k) (a * b),
        nMulAssoc a b (b ^ k), ← nMulAssoc (a ^ k) a (b * b ^ k),
        Nat.mul_comm b (b ^ k)]

private theorem nPowMonoBase : ∀ (e a b : Nat), a <= b -> a ^ e <= b ^ e
  | 0, _, _, _ => Nat.le_refl 1
  | e + 1, a, b, h => Nat.mul_le_mul (nPowMonoBase e a b h) h

private theorem nLtOfMulLtMulLeft {a b c : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_lt_of_le (Nat.mul_le_mul_left c hge) h)

private theorem nLtOfMulLtMulRight {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_lt_of_le (Nat.mul_le_mul_right c hge) h)

private theorem ltOfPowLt (e a b : Nat) (h : a ^ e < b ^ e) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_lt_of_le (nPowMonoBase e b a hge) h)

private theorem divFuelSpec (h : Nat) (hh : 1 <= h) :
    ∀ (fuel m : Nat), m <= fuel ->
      h * divFuel h fuel m <= m ∧ m < h * (divFuel h fuel m + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    rw [hm0]; unfold divFuel
    rw [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    exact ⟨Nat.le_refl 0, hh⟩
  | succ k ih =>
    intro m hm
    unfold divFuel
    split
    · next h0 => rw [h0] at hh; exact False.elim (Nat.not_lt_zero 0 hh)
    · split
      · next hlt =>
        rw [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
        exact ⟨Nat.zero_le m, hlt⟩
      · next hge =>
        have hle : h <= m := match Nat.lt_or_ge m h with
          | Or.inl hlt => False.elim (hge hlt)
          | Or.inr h' => h'
        have hsub_le : m - h <= k := by
          have h1 : (m - h) + 1 <= k + 1 := by
            have h2 : (m - h) + 1 <= (m - h) + h := Nat.add_le_add_left hh (m - h)
            rw [nSubAddCancel hle] at h2
            exact Nat.le_trans h2 hm
          exact Nat.le_of_succ_le_succ h1
        have ⟨hlo, hhi⟩ := ih (m - h) hsub_le
        rw [Nat.mul_add h 1 (divFuel h k (m - h)), Nat.mul_one h,
            Nat.add_assoc 1 (divFuel h k (m - h)) 1,
            Nat.mul_add h 1 (divFuel h k (m - h) + 1), Nat.mul_one h]
        refine ⟨?_, ?_⟩
        · have hstep := Nat.add_le_add_right hlo h
          rw [nSubAddCancel hle, Nat.add_comm] at hstep
          exact hstep
        · have hstep := Nat.add_lt_add_right hhi h
          rw [nSubAddCancel hle, Nat.add_comm] at hstep
          exact hstep

/-- Exact Euclidean floor specification for floorDiv: h * floorDiv m h <= m < h * (floorDiv m h + 1). -/
theorem floorDiv_euclidean_spec (m h : Nat) (hh : 1 <= h) :
    h * floorDiv m h <= m ∧ m < h * (floorDiv m h + 1) :=
  divFuelSpec h hh m m (Nat.le_refl m)

/-- General monotone transfer for outward-rounded point-existence gate brackets. -/
theorem gate_exist_bracket_transfer (r L S_c c_act c_ub E_act E_ub G_target G_act : Nat)
    (hc : c_act <= c_ub) (hE : E_act <= E_ub)
    (hcert : G_target ^ (2 * r) * c_ub ^ (2 * r) * E_ub < L ^ (r - 1) * S_c ^ (2 * r))
    (hdef : L ^ (r - 1) * S_c ^ (2 * r) <= G_act ^ (2 * r) * c_act ^ (2 * r) * E_act) :
    G_target < G_act := by
  have hmono : G_target ^ (2 * r) * c_act ^ (2 * r) * E_act <=
      G_target ^ (2 * r) * c_ub ^ (2 * r) * E_ub :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (G_target ^ (2 * r)) (nPowMonoBase (2 * r) c_act c_ub hc)) hE
  have hlt := Nat.lt_of_le_of_lt hmono (Nat.lt_of_lt_of_le hcert hdef)
  rw [nMulAssoc (G_target ^ (2 * r)), nMulAssoc (G_act ^ (2 * r))] at hlt
  exact ltOfPowLt (2 * r) G_target G_act (nLtOfMulLtMulRight hlt)

/-- General monotone transfer for outward-rounded fixed-frequency G_xi gate brackets
    with normalized moment denominator S_e (e.g. S_e = 100 for 2-decimal ceiling). -/
theorem gate_xi_bracket_transfer (r L S_c S_e c_act c_ub E_act E_ub G_target G_act : Nat)
    (hc : c_act <= c_ub) (hE : E_act <= E_ub)
    (hcert : (20 * G_target) ^ (2 * r) * c_ub ^ (2 * r) * (6 * E_ub) <
      11 ^ (2 * r) * L ^ (r - 1) * S_c ^ (2 * r) * S_e)
    (hdef : 11 ^ (2 * r) * L ^ (r - 1) * S_c ^ (2 * r) * S_e <=
      (20 * G_act) ^ (2 * r) * c_act ^ (2 * r) * (6 * E_act)) :
    G_target < G_act := by
  have hmono : (20 * G_target) ^ (2 * r) * c_act ^ (2 * r) * (6 * E_act) <=
      (20 * G_target) ^ (2 * r) * c_ub ^ (2 * r) * (6 * E_ub) :=
    Nat.mul_le_mul
      (Nat.mul_le_mul_left ((20 * G_target) ^ (2 * r)) (nPowMonoBase (2 * r) c_act c_ub hc))
      (Nat.mul_le_mul_left 6 hE)
  have hlt := Nat.lt_of_le_of_lt hmono (Nat.lt_of_lt_of_le hcert hdef)
  rw [nMulAssoc ((20 * G_target) ^ (2 * r)), nMulAssoc ((20 * G_act) ^ (2 * r))] at hlt
  exact nLtOfMulLtMulLeft (ltOfPowLt (2 * r) (20 * G_target) (20 * G_act) (nLtOfMulLtMulRight hlt))

/-- Unconditional-reduction secp256k1 r = 13..15 brackets on Paper XLVI K[s]:
    r = 15 G_exist > 32.2477Q and exact S_e = 100 scaled G_xi brackets certifying
    all published digits at r = 13 (> 17.7295Q), r = 14 (> 20.7979Q),
    r = 15 Classical (> 23.6204Q), and r = 15 Elementary (> 23.4503Q). -/
theorem secp256k1_r15_unconditional_gt_32_2477Q :
    ((322477 * 10 ^ 11) ^ 30 * 17219819 ^ 30 * 9694849 < (370 ^ 15) ^ 14 * (10 ^ 6) ^ 30) ∧
    ((20 * (177295 * 10 ^ 11)) ^ 26 * 14762918 ^ 26 * (6 * 9069) <
      11 ^ 26 * (920 ^ 13) ^ 12 * (10 ^ 6) ^ 26 * 100) ∧
    ((20 * (207979 * 10 ^ 11)) ^ 28 * 15989538 ^ 28 * (6 * 16324) <
      11 ^ 28 * (565 ^ 14) ^ 13 * (10 ^ 6) ^ 28 * 100) ∧
    ((20 * (236204 * 10 ^ 11)) ^ 30 * 17219819 ^ 30 * (6 * 29893) <
      11 ^ 30 * (370 ^ 15) ^ 14 * (10 ^ 6) ^ 30 * 100) ∧
    ((20 * (234503 * 10 ^ 11)) ^ 30 * 17219819 ^ 30 * (6 * 37134) <
      11 ^ 30 * (370 ^ 15) ^ 14 * (10 ^ 6) ^ 30 * 100) := by
  decide

/-- Unconditional-reduction byte-aligned r = 16 (256^16 = 2^128) brackets on Paper XLVI K[s]:
    breaks 2^55 literally (G_exist > 36.184969Q > 2^55.00624 > 2^55) with G_xi > 20.2754Q. -/
theorem secp256k1_r16_paper46_unconditional_gt_36_1849Q_and_2pow55 :
    ((2 ^ 55) ^ 32 * 18453271 ^ 32 * 38935105 < (256 ^ 16) ^ 15 * (10 ^ 6) ^ 32) ∧
    ((36184969 * 10 ^ 9) ^ 32 * 18453271 ^ 32 * 38935105 < (256 ^ 16) ^ 15 * (10 ^ 6) ^ 32) ∧
    ((20 * (202754 * 10 ^ 11)) ^ 32 * 18453271 ^ 32 * (6 * 3577975) <
      11 ^ 32 * (256 ^ 16) ^ 15 * (10 ^ 6) ^ 32) := by
  decide

/-- Unconditional-reduction byte-aligned r = 16 Elementary (> 33.3388Q, G_xi > 17.3749Q)
    and r = 17 Classical (> 26.4022Q) brackets on Paper XLVI K[s]. -/
theorem secp256k1_r16_elem_and_r17_classical_brackets :
    ((333388 * 10 ^ 11) ^ 32 * 18453271 ^ 32 * 535555457 < (256 ^ 16) ^ 15 * (10 ^ 6) ^ 32) ∧
    ((20 * (173749 * 10 ^ 11)) ^ 32 * 18453271 ^ 32 * (6 * 500198326) <
      11 ^ 32 * (256 ^ 16) ^ 15 * (10 ^ 6) ^ 32) ∧
    ((264022 * 10 ^ 11) ^ 34 * 19689580 ^ 34 * 49045810195205 <
      (184 ^ 17) ^ 16 * (10 ^ 6) ^ 34) := by
  decide

/-- Negative control: byte-aligned r = 16 on Paper XLVI K[s] cannot exceed the 36.2941Q
    Catalan ceiling (> 36.295Q fails). -/
theorem nc_r16_paper46_cannot_exceed_catalan_ceiling_36_295Q :
    ¬ ((36295 * 10 ^ 12) ^ 32 * 18453271 ^ 32 * 38935105 < (256 ^ 16) ^ 15 * (10 ^ 6) ^ 32) := by
  decide

/-- Exact Theorem 6.3 shift-span bound: any step-h arithmetic progression inside [0, M)
    with endpoints x_min and x_min + d * h < M has span d <= floor((M - 1) / h), hence
    contains at most q_walk(M, h) = floor((M - 1) / h) + 1 integer points. -/
theorem ceven1_shift_span_le_floor_div (M h x_min d : Nat)
    (hh : 1 <= h) (hx : x_min + d * h < M) :
    d <= floorDiv (M - 1) h := by
  have hM1 : 1 <= M := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  have hdh_le : d * h <= M - 1 := by
    have hle1 : d * h <= x_min + d * h := Nat.le_add_left (d * h) x_min
    have hlt : d * h < M := Nat.lt_of_le_of_lt hle1 hx
    have hsucc : d * h + 1 <= M := hlt
    rw [← nSubAddCancel hM1] at hsucc
    exact Nat.le_of_succ_le_succ hsucc
  have hspec := (floorDiv_euclidean_spec (M - 1) h hh).2
  have hmul : h * d < h * (floorDiv (M - 1) h + 1) := by
    rw [Nat.mul_comm h d]
    exact Nat.lt_of_le_of_lt hdh_le hspec
  exact Nat.le_of_succ_le_succ (nLtOfMulLtMulLeft hmul)

/-- Exact Theorem 6.3 ceiling-shift scale bound on q_walk = floor((M - 1) / h) + 1:
    h * q_walk <= M - 1 + h and h^r * q_walk^(r - a) = h^a * (h * q_walk)^(r - a)
    <= h^a * (M - 1 + h)^(r - a) for all 1 <= h <= M and a <= r. -/
theorem ceven1_ceiling_shift_scale_bound (h M r a : Nat)
    (hh : 1 <= h) (har : a <= r) :
    h * (floorDiv (M - 1) h + 1) <= (M - 1) + h ∧
    h ^ r * (floorDiv (M - 1) h + 1) ^ (r - a) <= h ^ a * ((M - 1) + h) ^ (r - a) := by
  have hhq : h * (floorDiv (M - 1) h + 1) <= (M - 1) + h := by
    rw [Nat.mul_add h (floorDiv (M - 1) h) 1, Nat.mul_one h]
    exact Nat.add_le_add_right (floorDiv_euclidean_spec (M - 1) h hh).1 h
  have hr : a + (r - a) = r := by rw [Nat.add_comm, nSubAddCancel har]
  have hpow : h ^ r = h ^ a * h ^ (r - a) := by rw [← nPowAdd h a (r - a), hr]
  have h2 : h ^ r * (floorDiv (M - 1) h + 1) ^ (r - a) <= h ^ a * ((M - 1) + h) ^ (r - a) := by
    rw [hpow, nMulAssoc (h ^ a) (h ^ (r - a)) ((floorDiv (M - 1) h + 1) ^ (r - a)),
        ← nMulPow h (floorDiv (M - 1) h + 1) (r - a)]
    exact Nat.mul_le_mul_left (h ^ a)
      (nPowMonoBase (r - a) (h * (floorDiv (M - 1) h + 1)) ((M - 1) + h) hhq)
  exact ⟨hhq, h2⟩

/-- Exact Theorem 6.3 Step 1 mu_3-collapse impossibility & 2x2-minor integrality lock:
    if x, y <= M - 1 and 3 * M^2 < p, then x^2 + x*y + y^2 <= 3*(M - 1)^2 < p
    and 2*(M - 1)^2 < p; moreover 3 * 920^2 < p_secp (covering r = 13..48). -/
theorem ceven1_mu3_no_collapse_and_secp_lock (x y M p : Nat)
    (hx : x <= M - 1) (hy : y <= M - 1) (h3M : 3 * M * M < p) :
    x * x + x * y + y * y <= 3 * (M - 1) * (M - 1) ∧
    3 * (M - 1) * (M - 1) < p ∧
    2 * (M - 1) * (M - 1) < p ∧
    3 * 920 * 920 < 2 ^ 256 - 2 ^ 32 - 977 := by
  have hm_le : M - 1 <= M := Nat.sub_le M 1
  have hxx : x * x <= (M - 1) * (M - 1) := Nat.mul_le_mul hx hx
  have hxy : x * y <= (M - 1) * (M - 1) := Nat.mul_le_mul hx hy
  have hyy : y * y <= (M - 1) * (M - 1) := Nat.mul_le_mul hy hy
  have hsum : x * x + x * y + y * y <= 3 * (M - 1) * (M - 1) := by
    have h1 := Nat.add_le_add (Nat.add_le_add hxx hxy) hyy
    have h3 : (M - 1) * (M - 1) + (M - 1) * (M - 1) + (M - 1) * (M - 1) =
        3 * (M - 1) * (M - 1) := by
      rw [Nat.succ_mul 2 (M - 1), Nat.succ_mul 1 (M - 1), Nat.one_mul,
          Nat.mul_comm ((M - 1) + (M - 1) + (M - 1)) (M - 1),
          Nat.mul_add (M - 1) ((M - 1) + (M - 1)) (M - 1),
          Nat.mul_add (M - 1) (M - 1) (M - 1)]
    rw [h3] at h1
    exact h1
  have h3le : 3 * (M - 1) * (M - 1) <= 3 * M * M :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hm_le) hm_le
  have h3lt : 3 * (M - 1) * (M - 1) < p := Nat.lt_of_le_of_lt h3le h3M
  have h2le : 2 * (M - 1) * (M - 1) <= 3 * (M - 1) * (M - 1) :=
    Nat.mul_le_mul_right (M - 1) (Nat.mul_le_mul_right (M - 1) (Nat.le_succ 2))
  have hsecp : 3 * 920 * 920 < 2 ^ 256 - 2 ^ 32 - 977 := by decide
  exact ⟨hsum, h3lt, Nat.lt_of_le_of_lt h2le h3lt, hsecp⟩

end UnconditionalMultilimbP1Closure.Secp256k1Unconditional36QBrackets
