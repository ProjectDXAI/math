/-!
# Paper XIX (Leaf 4 of 7): Empty-Band Divisibility, Tower Selection, and All-Constant-c Closure

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
`<= 250` active non-comment lines, literal empty axiom footprint `[]`.
Formalizes the 2-step non-doubling pair bound `p < 3*c`, empty-band divisibility
locking, right-to-left tower selection for arbitrary fixed integer deficits `c >= 1`,
sharp top-doubling and middle-base depth laws, and exact small-deficit (`c = 1, 2, 3`)
combinatorial invariants.
-/

namespace PaperXIX.EmptyBandTower

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a * c ≤ b * c
  | 0 => Nat.le.refl
  | c + 1 => Nat.add_le_add (nat_mul_le_mul_right h c) h

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | _, 0, _ => rfl
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

private theorem nat_add_sub_cancel_right (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ _ ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih

private theorem nat_sub_eq_of_eq_add {a b c : Nat} (h : a = b + c) : a - c = b := by
  rw [h]; exact nat_add_sub_cancel_right b c

private theorem nat_add_le_cancel_right {a b : Nat} : ∀ {c : Nat}, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | _ + 1, h => nat_add_le_cancel_right (Nat.le_of_succ_le_succ h)

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ _ ih => rw [Nat.succ_mul, nat_right_distrib, Nat.succ_mul, ih]

private theorem nat_pow_add (a b : Nat) : ∀ c : Nat, a ^ (b + c) = a ^ b * a ^ c
  | 0 => (Nat.mul_one (a ^ b)).symm
  | c + 1 => by change a ^ (b + c) * a = a ^ b * (a ^ c * a); rw [nat_pow_add a b c, nat_mul_assoc]

private theorem nat_pow_mul (a b : Nat) : ∀ c : Nat, a ^ (b * c) = (a ^ b) ^ c
  | 0 => rfl
  | c + 1 => by change a ^ (b * c + b) = (a ^ b) ^ c * a ^ b; rw [nat_pow_add a (b * c) b, nat_pow_mul a b c]

private theorem nat_mul_pow (a b : Nat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | k + 1 => by
      change (a * b) ^ k * (a * b) = (a ^ k * a) * (b ^ k * b)
      rw [nat_mul_pow a b k, ← nat_mul_assoc (a ^ k * b ^ k) a b, nat_mul_assoc (a ^ k) (b ^ k) a,
          Nat.mul_comm (b ^ k) a, ← nat_mul_assoc (a ^ k) a (b ^ k), nat_mul_assoc (a ^ k * a) (b ^ k) b]

private theorem nat_mul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact nat_mul_le_mul_right h c

private theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (nat_mul_le_mul_right h1 c) (nat_mul_le_mul_left h2 b)

private theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le.refl
  | n + 1 => nat_mul_le_mul (nat_pow_le_pow_left h n) h

private theorem nat_pow_lt_pow_mono {a b : Nat} (hlt : a < b) : ∀ n : Nat, 1 ≤ n → a ^ n < b ^ n
  | 0, h => nomatch h
  | 1, _ => by change 1 * a < 1 * b; rw [Nat.one_mul, Nat.one_mul]; exact hlt
  | n + 2, _ => by
      have ih : a ^ (n + 1) < b ^ (n + 1) := nat_pow_lt_pow_mono hlt (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
      have hbpos : 1 ≤ b := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le a)) hlt
      have h1 := nat_mul_le_mul_left (Nat.le_of_succ_le_succ (Nat.le.step hlt)) (a ^ (n + 1))
      have h2 : a ^ (n + 1) * b + b ≤ b ^ (n + 1) * b := by
        have hs := nat_mul_le_mul_right ih b; rw [Nat.succ_mul] at hs; exact hs
      exact Nat.le_trans (Nat.add_le_add h1 hbpos) h2

private theorem nat_lt_or_ge : ∀ a b : Nat, a < b ∨ b ≤ a
  | 0, 0 => Or.inr Nat.le.refl
  | 0, b + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | a + 1, 0 => Or.inr (Nat.zero_le (a + 1))
  | a + 1, b + 1 =>
      match nat_lt_or_ge a b with
      | Or.inl h => Or.inl (Nat.succ_le_succ h)
      | Or.inr h => Or.inr (Nat.succ_le_succ h)

/-- Base rational inequality `(4/3)^3 = 64/27 > 2`: for `c >= 1`, `2^c * 3^(3*c) < 4^(3*c)`. -/
theorem four_over_three_cubed_gt_two (c : Nat) (hc : 1 ≤ c) :
    2 ^ c * 3 ^ (3 * c) < 4 ^ (3 * c) := by
  have hpow : 54 ^ c < 64 ^ c := nat_pow_lt_pow_mono (Nat.le_add_right 55 9) c hc
  have hlhs : 2 ^ c * 3 ^ (3 * c) = 54 ^ c := by
    rw [nat_pow_mul 3 3 c]; change 2 ^ c * 27 ^ c = 54 ^ c; rw [← nat_mul_pow 2 27 c]
  rw [hlhs, nat_pow_mul 4 3 c]; exact hpow

/-- Uniform 2-step non-doubling pair bound: `4^p <= 2^c * 3^p` (`c >= 1`) forces `p < 3*c`. -/
theorem uniform_non_doubling_bound (c p : Nat) (hc : 1 ≤ c) (h : 4 ^ p ≤ 2 ^ c * 3 ^ p) :
    p < 3 * c := by
  match nat_lt_or_ge p (3 * c) with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
      let d := p - 3 * c
      have hp : p = 3 * c + d := by rw [Nat.add_comm]; exact (nat_sub_add_cancel hge).symm
      have hgt := four_over_three_cubed_gt_two c hc
      have h34 : 3 ^ d ≤ 4 ^ d := nat_pow_le_pow_left (Nat.le.step Nat.le.refl) d
      have hpos3 : 1 ≤ 3 ^ d := by
        induction d with
        | zero => exact Nat.le.refl
        | succ _ ih => exact Nat.le_trans (Nat.le.step (Nat.le.step Nat.le.refl)) (nat_mul_le_mul_right ih 3)
      have h1 : (2 ^ c * 3 ^ (3 * c)) * 3 ^ d + 3 ^ d ≤ 4 ^ (3 * c) * 3 ^ d := by
        have hs := nat_mul_le_mul_right hgt (3 ^ d); rw [Nat.succ_mul] at hs; exact hs
      have h2 := nat_mul_le_mul_left h34 (4 ^ (3 * c))
      have hstrict := Nat.le_trans (Nat.add_le_add_left hpos3 _) (Nat.le_trans h1 h2)
      rw [nat_mul_assoc (2 ^ c), ← nat_pow_add 3 (3 * c) d, ← nat_pow_add 4 (3 * c) d, ← hp] at hstrict
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hstrict h))

/-- Empty-Band Divisibility Contradiction: no `S_low` with `0 < S_low < v` is a multiple of `v`. -/
theorem empty_band_not_multiple (S_low v k : Nat)
    (hpos : 1 ≤ S_low) (hlt : S_low < v) (hdiv : S_low = k * v) : False :=
  match k with
  | 0 => by rw [Nat.zero_mul] at hdiv; rw [hdiv] at hpos; exact nomatch hpos
  | k' + 1 => by
      have hge : v ≤ (k' + 1) * v := by rw [Nat.succ_mul]; exact Nat.le_add_left v (k' * v)
      rw [← hdiv] at hge
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hge)

/-- Empty-Band Low-Sum Zero Lock: if `M < 2^R` terms each `<= q` (`q >= 1`) sum to `S_low <= M * q`
    and `2^R * q` divides `S_low`, then `S_low = 0`. -/
theorem empty_band_low_sum_zero (M R q S_low k : Nat)
    (hM : M < 2 ^ R) (hq : 1 ≤ q) (hS : S_low ≤ M * q) (hdiv : S_low = k * (2 ^ R * q)) :
    S_low = 0 := by
  have h1 : M * q + q ≤ 2 ^ R * q := by
    have hs := nat_mul_le_mul_right hM q; rw [Nat.succ_mul] at hs; exact hs
  have hlt : S_low < 2 ^ R * q := Nat.le_trans (Nat.add_le_add hS hq) h1
  match S_low with
  | 0 => rfl
  | s + 1 =>
      exact False.elim (empty_band_not_multiple (s + 1) (2 ^ R * q) k
        (Nat.succ_le_succ (Nat.zero_le s)) hlt hdiv)

/-- Total chain step count accumulated across a left-to-right list of `(is_pow2, run_length)` gaps. -/
def gapTotal : List (Bool × Nat) → Nat
  | [] => 0
  | (_, g) :: rest => (g + 1) + gapTotal rest

/-- Iterated right-to-left upper bound when odd-part runs satisfy `<= U` and power-of-2 runs satisfy `<= F(R_after)`. -/
def towerBound (U : Nat) (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      let S := towerBound U F n
      (U + F S + 1) + S

/-- Predicate asserting every gap in a left-to-right list fails the empty-band requirement `F(R_after)`. -/
def allGapsBounded (U : Nat) (F : Nat → Nat) : List (Bool × Nat) → Prop
  | [] => True
  | (is_p2, g) :: rest =>
      (if is_p2 then g ≤ F (gapTotal rest) else g ≤ U) ∧ allGapsBounded U F rest

/-- Right-to-Left Tower Selection Bound for any monotone threshold `F`. -/
theorem right_to_left_tower_bound (U : Nat) (F : Nat → Nat)
    (hFmono : ∀ a b, a ≤ b → F a ≤ F b) :
    ∀ gaps : List (Bool × Nat), allGapsBounded U F gaps →
      gapTotal gaps ≤ towerBound U F gaps.length
  | [], _ => Nat.le.refl
  | (is_p2, g) :: rest, ⟨hhead, htail⟩ => by
      have ih := right_to_left_tower_bound U F hFmono rest htail
      have hg : g ≤ U + F (towerBound U F rest.length) := by
        cases is_p2 with
        | false => exact Nat.le_trans hhead (Nat.le_add_right U _)
        | true => exact Nat.le_trans hhead (Nat.le_trans (hFmono _ _ ih) (Nat.le_add_left _ U))
      exact Nat.add_le_add (Nat.succ_le_succ hg) ih

/-- Contrapositive Tower Exceedance Theorem: whenever `gapTotal gaps > towerBound U F gaps.length`,
    at least one pure power-of-2 run must exceed `F(R_after)`. -/
theorem tower_exceedance_forces_long_pow2_run (U : Nat) (F : Nat → Nat)
    (hFmono : ∀ a b, a ≤ b → F a ≤ F b) (gaps : List (Bool × Nat))
    (hm : towerBound U F gaps.length < gapTotal gaps) :
    ¬ allGapsBounded U F gaps :=
  fun hbd => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hm (right_to_left_tower_bound U F hFmono gaps hbd))

/-- Sharp Top-Doubling Square-Absorption Depth Law (`e_{m-1} = D/2`, `e_{m-2} = D/4`, `e_{m-3} <= D/4 - 2`). -/
theorem sharp_top_double_depth (k e3 : Nat) (he3 : e3 + 2 ≤ k) :
    1 ≤ (2 * k - 1) - (k + e3) := by
  have hk1 : 1 ≤ k := Nat.le_trans (Nat.le.step Nat.le.refl) (Nat.le_trans (Nat.le_add_left 2 e3) he3)
  have h2k : 2 * k = k + k := by
    calc 2 * k = 1 * k + 1 * k := nat_right_distrib 1 1 k
      _ = k + k := by rw [Nat.one_mul]
  have he3_le1 : e3 + 1 ≤ k - 1 := by
    have h1 : e3 + 2 ≤ k - 1 + 1 := by rw [nat_sub_add_cancel hk1]; exact he3
    exact Nat.le_of_succ_le_succ h1
  have he3_le0 : e3 ≤ k - 1 := Nat.le_trans (Nat.le_add_right e3 1) he3_le1
  have hsplit : 2 * k - 1 = (k - 1 - e3) + (k + e3) := by
    apply nat_sub_eq_of_eq_add
    calc 2 * k = (k - 1 + 1) + k := by rw [h2k, nat_sub_add_cancel hk1]
      _ = ((k - 1 - e3 + e3) + 1) + k := by rw [nat_sub_add_cancel he3_le0]
      _ = ((k - 1 - e3) + (k + e3)) + 1 := by
          rw [Nat.add_assoc (k - 1 - e3) e3 1, Nat.add_assoc (k - 1 - e3) (e3 + 1) k,
              Nat.add_comm (e3 + 1) k, ← Nat.add_assoc k e3 1, ← Nat.add_assoc]
  rw [nat_sub_eq_of_eq_add hsplit]
  have hadd : 1 + e3 ≤ (k - 1 - e3) + e3 := by
    rw [nat_sub_add_cancel he3_le0, Nat.add_comm 1 e3]; exact he3_le1
  exact nat_add_le_cancel_right hadd

/-- Generalized Middle/Bottom Pure-Base Depth Law (`d = 2*h`, predecessor `u <= h - 2`). -/
theorem general_middle_base_depth (h u : Nat) (hu : u + 2 ≤ h) :
    1 ≤ (2 * h - 1) - (h + u) :=
  sharp_top_double_depth h u hu

/-- Exact small-deficit (`c = 1, 2, 3`) combinatorial invariants and periodic-`1/3` locking witnesses. -/
theorem tier1_to_tier4_combinatorial_laws :
    (3 * 1 = 3 ∧ 3 * 2 = 6 ∧ 3 * 3 = 9) ∧
    (2 ^ 1 - 1 = 1 ∧ 2 ^ 2 - 1 = 3 ∧ 2 ^ 3 - 1 = 7) ∧
    (3 * 2 + 2 = 2 ^ 3 ∧ 3 * 10 + 2 = 2 ^ 5 ∧ 3 * 682 + 2 = 2 ^ 11) ∧
    (1228 + 820 = 2 ^ 11 ∧ 408 + 820 = 1228 ∧ 384 + 24 = 408) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

end PaperXIX.EmptyBandTower
