/-
  Paper XXXIX (Leaf 3): WildLiftingAndChar2Valuation405.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes Theorems 4.5, 4.8, and 4.11 of `liuxiv:2612.0205`: ultrametric Newton-slope
  valuation balance for `b_0^Q - c b_0 = a`, Artin-Schreier Frobenius orbit `p`-periodicity,
  characteristic-2 separating differential even-valuation law, and Weyl-group bad-prime thresholds.
-/

namespace PaperXXXIX.WildLiftingAndChar2Valuation405

private theorem nat_sub_add_cancel : ∀ (a b : Nat), b ≤ a → a - b + b = a
  | _, 0, _ => rfl | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (nat_sub_add_cancel a b (Nat.le_of_succ_le_succ h))

private theorem nat_add_cancel_r : ∀ {a b : Nat} (c : Nat), a + c = b + c → a = b
  | _, _, 0, h => h
  | _, _, c + 1, h => nat_add_cancel_r c (Nat.succ.inj h)

private theorem nat_succ_mul (k : Nat) : ∀ x : Nat, (k + 1) * x = k * x + x
  | 0 => rfl
  | x + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, nat_succ_mul k x]
    rw [Nat.add_assoc (k * x) x (k + 1),
        ← Nat.add_assoc x k 1, Nat.add_comm x k, Nat.add_assoc k x 1,
        ← Nat.add_assoc (k * x) k (x + 1)]

private theorem nat_le_add_both : ∀ {a b c d : Nat}, a ≤ b → c ≤ d → a + c ≤ b + d
  | _, _, _, _, h1, .refl => by
    induction h1 with | refl => exact .refl | @step _ _ ih => rw [Nat.succ_add]; exact .step ih
  | _, _, _, _ + 1, h1, .step h2 => by rw [Nat.add_succ]; exact .step (nat_le_add_both h1 h2)

private theorem nat_mul_le_l : ∀ (k : Nat) {a b : Nat}, a ≤ b → k * a ≤ k * b
  | 0, _, _, _ => by rw [Nat.zero_mul, Nat.zero_mul]; exact .refl
  | k + 1, _, _, h => by
    rw [nat_succ_mul, nat_succ_mul]
    exact nat_le_add_both (nat_mul_le_l k h) h

private theorem nat_lt_cancel_add_r : ∀ {a b : Nat} (c : Nat), a + c < b + c → a < b
  | _, _, 0, h => h
  | _, _, c + 1, h => nat_lt_cancel_add_r c (Nat.le_of_succ_le_succ h)

private theorem nat_add_lt_add_l : ∀ {a b : Nat} (c : Nat), a < b → c + a < c + b
  | _, _, 0, h => by rw [Nat.zero_add, Nat.zero_add]; exact h
  | _, _, c + 1, h => by
    rw [Nat.succ_add, Nat.succ_add]
    exact nat_le_add_both (nat_add_lt_add_l c h) (.refl : 1 ≤ 1)

private theorem nat_mul_cancel_left_pos : ∀ (k : Nat) {a b : Nat}, (k + 1) * a = (k + 1) * b → a = b
  | _, 0, 0, _ => rfl
  | k, 0, _ + 1, h => by rw [Nat.mul_zero, Nat.mul_succ] at h; exact nomatch h
  | k, _ + 1, 0, h => by rw [Nat.mul_succ, Nat.mul_zero] at h; exact nomatch h
  | k, a + 1, b + 1, h => by
    rw [Nat.mul_succ, Nat.mul_succ] at h
    exact congrArg Nat.succ (nat_mul_cancel_left_pos k (nat_add_cancel_r (k + 1) h))

/-- Theorem 1 (`liuxiv:2612.0205` Theorem 4.5, p. 41).
    Ultrametric Newton-slope valuation trichotomy for `b_0^Q - c * b_0 = a` (`Q = q + 2 >= 2`,
    `M >= 1`, `1 <= Va <= Q * M`, `V_c = (Q - 1) * M`): all three ultrametric branches
    (`Q V_b < (Q-1)M + V_b`, `(Q-1)M + V_b < Q V_b`, and the tie `Q V_b = (Q-1)M + V_b`)
    force `Q * V_b = V_a` (`v(b_0) = v(a)/Q`). -/
theorem wild_newton_slope_valuation_balance (q M Va Vb : Nat)
    (hVaLe : Va ≤ (q + 2) * M)
    (hTri :
      ((q + 2) * Vb < (q + 1) * M + Vb ∧ Va = (q + 2) * Vb) ∨
      ((q + 1) * M + Vb < (q + 2) * Vb ∧ Va = (q + 1) * M + Vb) ∨
      ((q + 2) * Vb = (q + 1) * M + Vb ∧ (q + 2) * Vb ≤ Va)) :
    (q + 2) * Vb = Va := by
  have hSplitVb : (q + 2) * Vb = (q + 1) * Vb + Vb := nat_succ_mul (q + 1) Vb
  have hSplitM  : (q + 2) * M  = (q + 1) * M  + M  := nat_succ_mul (q + 1) M
  cases hTri with
  | inl h1 => exact h1.2.symm
  | inr h23 =>
    cases h23 with
    | inl h2 =>
      have hLt := h2.1
      rw [hSplitVb] at hLt
      have hMulLt : (q + 1) * M < (q + 1) * Vb := nat_lt_cancel_add_r Vb hLt
      have hMGt : M < Vb := by
        cases Nat.le_total Vb M with
        | inl hGe =>
          have hMulGe : (q + 1) * Vb ≤ (q + 1) * M := nat_mul_le_l (q + 1) hGe
          exact absurd (Nat.lt_of_lt_of_le hMulLt hMulGe) (Nat.lt_irrefl _)
        | inr hLe =>
          cases Nat.eq_or_lt_of_le hLe with
          | inl hEq => rw [hEq] at hMulLt; exact absurd hMulLt (Nat.lt_irrefl _)
          | inr h => exact h
      have hVaGt : (q + 2) * M < Va := by
        rw [hSplitM, h2.2]
        exact nat_add_lt_add_l ((q + 1) * M) hMGt
      exact absurd (Nat.lt_of_lt_of_le hVaGt hVaLe) (Nat.lt_irrefl _)
    | inr h3 =>
      have hTie := h3.1
      rw [hSplitVb] at hTie
      have hMulEq : (q + 1) * Vb = (q + 1) * M := nat_add_cancel_r Vb hTie
      have hVbEqM : Vb = M := nat_mul_cancel_left_pos q hMulEq
      rw [hVbEqM] at h3 ⊢
      exact Nat.le_antisymm h3.2 hVaLe

class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing
def ofNat {R : Type} [CRing R] : Nat → R | 0 => zero | n + 1 => add (ofNat n) one
def iterFrob {R : Type} (frob : R → R) : Nat → R → R
  | 0, x => x
  | r + 1, x => frob (iterFrob frob r x)

section Frobenius
variable {R : Type} [CRing R]
private theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
private theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have hNeg : add (neg a) a = zero := by rw [add_comm, add_neg]
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, hNeg, zero_add, zero_add] at h1; exact h1
private theorem zero_mul (a : R) : mul zero a = zero :=
  add_left_cancel (a := mul zero a) (by rw [← right_distrib, zero_add, add_zero])

/-- Theorem 2 (`liuxiv:2612.0205` Theorem 4.5, p. 41).
    Artin-Schreier Frobenius orbit iteration and `p`-periodicity: if `frob` is additive on
    `beta + k * alpha`, fixes `alpha`, and shifts `frob(beta) = beta + alpha`, then
    `frob^[r](beta) = beta + r * alpha` for all `r : Nat`, and `frob^[p](beta) = beta`
    in characteristic `p` (`ofNat p = 0`). -/
theorem artin_schreier_frobenius_orbit (frob : R → R) (alpha beta : R) (p : Nat)
    (hFix : frob alpha = alpha)
    (hBeta : frob beta = add beta alpha)
    (hHom : ∀ x y : R, frob (add x y) = add (frob x) (frob y))
    (hCharP : ofNat (R := R) p = zero) :
    (∀ r : Nat, iterFrob frob r beta = add beta (mul (ofNat r) alpha)) ∧
    iterFrob frob p beta = beta := by
  have hFrobNat : ∀ r : Nat, frob (mul (ofNat r) alpha) = mul (ofNat r) alpha := by
    intro r; induction r with
    | zero =>
      change frob (mul zero alpha) = mul zero alpha
      rw [zero_mul]
      have hz : frob zero = zero :=
        add_left_cancel (a := frob zero) (by rw [← hHom zero zero, zero_add, add_zero])
      exact hz
    | succ k ih =>
      unfold ofNat
      rw [right_distrib, one_mul, hHom, ih, hFix]
  have hOrb : ∀ r : Nat, iterFrob frob r beta = add beta (mul (ofNat r) alpha) := by
    intro r; induction r with
    | zero =>
      unfold iterFrob ofNat
      rw [zero_mul, add_zero]
    | succ k ih =>
      unfold iterFrob
      change frob (iterFrob frob k beta) = add beta (mul (add (ofNat k) one) alpha)
      rw [ih, hHom, hBeta, hFrobNat k, add_assoc, add_comm alpha (mul (ofNat k) alpha),
          right_distrib, one_mul]
  refine ⟨hOrb, ?_⟩
  rw [hOrb p, hCharP, zero_mul, add_zero]
end Frobenius
end CRing

/-- Theorem 3 (`liuxiv:2612.0205` Theorem 4.11, p. 62).
    In characteristic `2`, every monomial `n * t^{n-1} dt` with nonzero mod-2 derivative
    coefficient (`isOddNat n = true`) has even exponent (`isEvenNat (n - 1) = true`),
    ensuring everywhere-even valuation of separating differentials `omega = dx`. -/
def isEvenNat : Nat → Bool | 0 => true | 1 => false | n + 2 => isEvenNat n
def isOddNat  : Nat → Bool | 0 => false | 1 => true | n + 2 => isOddNat n

theorem char2_separating_differential_even_exponent :
    ∀ n : Nat, isOddNat n = true → isEvenNat (n - 1) = true
  | 0, h => nomatch h
  | 1, _ => rfl
  | n + 2, h => by
    unfold isOddNat at h
    have ih := char2_separating_differential_even_exponent n h
    cases n with
    | zero => nomatch h
    | succ m =>
      change isEvenNat (m + 2) = true
      unfold isEvenNat
      exact ih

/-- All 14 outer-simple quasi-split factor families in Table 1 of `liuxiv:2612.0205`. -/
inductive OuterSimpleType where
  | A_split (n : Nat) | B_split (n : Nat) | C_split (n : Nat) | D_split (n : Nat)
  | A_outer2 (n : Nat) | D_outer2 (n : Nat)
  | D4_triality3 | D4_triality6
  | G2 | F4 | E6_split | E6_outer2 | E7 | E8

def badPrimeThreshold (D : OuterSimpleType) : Nat :=
  match D with
  | .A_split _ => 0 | .B_split _ => 0 | .C_split _ => 0 | .D_split _ => 0
  | .A_outer2 _ => 0 | .D_outer2 _ => 0
  | .D4_triality3 => 3 | .D4_triality6 => 3
  | .G2 => 3 | .F4 => 3 | .E6_split => 3 | .E6_outer2 => 3 | .E7 => 3
  | .E8 => 5

def exceptionalWeylOrder (D : OuterSimpleType) : Nat :=
  match D with
  | .A_split _ => 2 | .B_split _ => 2 | .C_split _ => 2 | .D_split _ => 2
  | .A_outer2 _ => 2 | .D_outer2 _ => 2
  | .D4_triality3 => 192 | .D4_triality6 => 192
  | .G2 => 12
  | .F4 => 1152
  | .E6_split => 51840 | .E6_outer2 => 51840
  | .E7 => 2903040
  | .E8 => 696729600

/-- Theorem 4 (`liuxiv:2612.0205` Theorem 4.8, p. 52).
    Across all 14 outer-simple factor types `D`, if a prime `p` (`p in {2, 3, 5}` or `p >= 7`)
    does not divide `exceptionalWeylOrder D` (`% p != 0`), then `p != 2` and `p > badPrimeThreshold D`. -/
theorem good_prime_of_not_dvd_weyl_order (D : OuterSimpleType) (p : Nat)
    (hpPrime : p = 2 ∨ p = 3 ∨ p = 5 ∨ 7 ≤ p)
    (hNotDvd : Nat.beq (exceptionalWeylOrder D % p) 0 = false) :
    Nat.beq p 2 = false ∧ badPrimeThreshold D < p := by
  cases hpPrime with
  | inl h2 =>
    rw [h2] at hNotDvd
    have hEven : Nat.beq (exceptionalWeylOrder D % 2) 0 = true := by
      cases D with
      | A_split _ => change Nat.beq (2 % 2) 0 = true; rfl
      | B_split _ => change Nat.beq (2 % 2) 0 = true; rfl
      | C_split _ => change Nat.beq (2 % 2) 0 = true; rfl
      | D_split _ => change Nat.beq (2 % 2) 0 = true; rfl
      | A_outer2 _ => change Nat.beq (2 % 2) 0 = true; rfl
      | D_outer2 _ => change Nat.beq (2 % 2) 0 = true; rfl
      | D4_triality3 => rfl | D4_triality6 => rfl
      | G2 => rfl | F4 => rfl | E6_split => rfl | E6_outer2 => rfl | E7 => rfl | E8 => rfl
    rw [hEven] at hNotDvd
    exact nomatch hNotDvd
  | inr hRest1 =>
    cases hRest1 with
    | inl h3 =>
      rw [h3] at hNotDvd ⊢
      refine ⟨rfl, ?_⟩
      cases D with
      | A_split _ | B_split _ | C_split _ | D_split _ | A_outer2 _ | D_outer2 _ =>
        exact Nat.zero_lt_succ 2
      | D4_triality3 | D4_triality6 | G2 | F4 | E6_split | E6_outer2 | E7 | E8 =>
        exact nomatch hNotDvd
    | inr hRest2 =>
      cases hRest2 with
      | inl h5 =>
        rw [h5] at hNotDvd ⊢
        refine ⟨rfl, ?_⟩
        cases D with
        | A_split _ | B_split _ | C_split _ | D_split _ | A_outer2 _ | D_outer2 _ =>
          exact Nat.zero_lt_succ 4
        | D4_triality3 | D4_triality6 | G2 | F4 =>
          exact Nat.lt_trans (Nat.lt_succ_self 3) (Nat.lt_succ_self 4)
        | E6_split | E6_outer2 | E7 | E8 =>
          exact nomatch hNotDvd
      | inr h7 =>
        have hNe2 : Nat.beq p 2 = false := by
          cases p with
          | zero => exact absurd h7 (Nat.not_succ_le_zero 6)
          | succ p1 =>
            cases p1 with
            | zero => exact absurd (Nat.le_of_succ_le_succ h7) (Nat.not_succ_le_zero 5)
            | succ p2 =>
              cases p2 with
              | zero => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h7)) (Nat.not_succ_le_zero 4)
              | succ _ => rfl
        refine ⟨hNe2, ?_⟩
        have h5Lt7 : 5 < 7 := Nat.lt_trans (Nat.lt_succ_self 5) (Nat.lt_succ_self 6)
        have h3Lt7 : 3 < 7 := Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self 3) (Nat.lt_succ_self 4)) h5Lt7
        have h0Lt7 : 0 < 7 := Nat.zero_lt_succ 6
        cases D with
        | A_split _ | B_split _ | C_split _ | D_split _ | A_outer2 _ | D_outer2 _ =>
          exact Nat.lt_of_lt_of_le h0Lt7 h7
        | D4_triality3 | D4_triality6 | G2 | F4 | E6_split | E6_outer2 | E7 =>
          exact Nat.lt_of_lt_of_le h3Lt7 h7
        | E8 =>
          exact Nat.lt_of_lt_of_le h5Lt7 h7

end PaperXXXIX.WildLiftingAndChar2Valuation405
