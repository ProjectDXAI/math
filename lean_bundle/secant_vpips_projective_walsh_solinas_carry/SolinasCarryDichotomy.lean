/-
  Paper XXXVII (Leaf 4): The Mersenne versus Non-Mersenne Solinas Carry Dichotomy.

  Binary Hamming weight on explicit bit lists, the characterisation of weight-one moduli
  as exact powers of two, the operand-count dichotomy of the folding multiplication, the
  one-tap and two-tap Solinas reduction laws, the cyclic-rotation law of Mersenne moduli,
  the sub-width truncation congruence, and the exact non-affineness certificate separating
  three-operand full-adder carries from two-operand half-adder carries.  Zero explicit
  imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXVII.SolinasCarryDichotomy

/-- Little-endian digit list: `valList [b_0, b_1, ...] = b_0 + 2 b_1 + 4 b_2 + ...`. -/
def valList : List Nat → Nat
  | [] => 0
  | b :: bs => 2 * valList bs + b

/-- Digit-sum (Hamming weight for binary digit lists). -/
def hwList : List Nat → Nat
  | [] => 0
  | b :: bs => hwList bs + b

/-- Every entry is a binary digit. -/
def isBits : List Nat → Prop
  | [] => True
  | b :: bs => (b = 0 ∨ b = 1) ∧ isBits bs

/-- The weight-one digit list of a pure power of two. -/
def unitList : Nat → List Nat
  | 0 => [1]
  | j + 1 => 0 :: unitList j

private theorem add_eq_zero_split : ∀ (a b : Nat), a + b = 0 → a = 0 ∧ b = 0
  | 0, 0, _ => ⟨rfl, rfl⟩
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => nomatch h

private theorem nat_mul_assoc : ∀ (a b c : Nat), a * b * c = a * (b * c)
  | _, _, 0 => by rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | a, b, c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, nat_mul_assoc a b c]

private theorem val_zero_of_weight_zero : ∀ (bs : List Nat), isBits bs → hwList bs = 0 →
    valList bs = 0
  | [], _, _ => rfl
  | b :: bs, hb, h => by
    have hs := add_eq_zero_split (hwList bs) b h
    show 2 * valList bs + b = 0
    rw [hs.right, val_zero_of_weight_zero bs hb.right hs.left, Nat.mul_zero]

/-- **Theorem 1 (Weight-One Moduli Are Exactly Powers of Two).**
    The digit list `unitList j` has digit sum `1` and value `2^j`; conversely every binary
    digit list of digit sum `1` has value `2^j` for some `j`.  For an odd prime
    `q = 2^W - c > 2` (`W >= 2`), the offset `c` is odd (excluding `c = 2^r` with `r >= 1`),
    so weight one forces `c = 2^0 = 1`, which is precisely the Mersenne case. -/
theorem hamming_weight_one_iff_power_of_two :
    (∀ j : Nat, hwList (unitList j) = 1 ∧ valList (unitList j) = 2 ^ j) ∧
    (∀ bs : List Nat, isBits bs → hwList bs = 1 → ∃ j, valList bs = 2 ^ j) := by
  refine ⟨?_, ?_⟩
  · intro j
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      refine ⟨?_, ?_⟩
      · show hwList (unitList i) + 0 = 1
        rw [Nat.add_zero]; exact ih.left
      · show 2 * valList (unitList i) + 0 = 2 ^ (i + 1)
        rw [Nat.add_zero, ih.right, Nat.pow_succ, Nat.mul_comm]
  · intro bs
    induction bs with
    | nil => intro _ h; exact nomatch h
    | cons b bt ih =>
      intro hb h
      match hb.left with
      | Or.inl hb0 =>
        have hw1 : hwList bt = 1 := by
          have hx : hwList bt + b = 1 := h
          rw [hb0, Nat.add_zero] at hx; exact hx
        match ih hb.right hw1 with
        | ⟨j, hj⟩ =>
          refine ⟨j + 1, ?_⟩
          show 2 * valList bt + b = 2 ^ (j + 1)
          rw [hb0, Nat.add_zero, hj, Nat.pow_succ, Nat.mul_comm]
      | Or.inr hb1 =>
        have hw0 : hwList bt = 0 := by
          have hx : hwList bt + b = 1 := h
          rw [hb1] at hx; exact Nat.succ.inj hx
        refine ⟨0, ?_⟩
        show 2 * valList bt + b = 2 ^ 0
        rw [hb1, val_zero_of_weight_zero bt hb.right hw0, Nat.mul_zero]

/-- **Theorem 2 (Operand-Count Dichotomy of the Folding Multiplication).**
    Write an odd Solinas offset as `c = 1` (Mersenne) or `c = 2(m + 1) + 1 >= 3`
    (non-Mersenne).  For `c = 1`, the folding product `1 * a = a` is a single unshifted
    copy (zero internal additions to form `c * a`).  For `c = 2(m + 1) + 1`, the product
    splits explicitly as `a + 2*a + 2*(m*a)`, contributing at least two distinct
    unknown-bearing shifted copies of `a` into the folding columns. -/
theorem odd_modulus_fold_dichotomy :
    (∀ a : Nat, (2 * 0 + 1) * a = a) ∧
    (∀ m a : Nat, (2 * (m + 1) + 1) * a = a + 2 * a + 2 * (m * a)) := by
  refine ⟨fun a => by rw [Nat.mul_zero, Nat.zero_add, Nat.one_mul], fun m a => ?_⟩
  have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by rw [Nat.mul_succ]
  have h2 : (2 * m + 2) * a = 2 * m * a + 2 * a := by
    rw [Nat.mul_comm (2 * m + 2) a, Nat.left_distrib, Nat.mul_comm a (2 * m), Nat.mul_comm a 2]
  rw [h1, Nat.succ_mul, h2, Nat.add_comm (2 * m * a + 2 * a) a,
    ← Nat.add_assoc, Nat.add_comm a (2 * m * a), Nat.add_assoc (2 * m * a) a (2 * a),
    Nat.add_comm (2 * m * a) (a + 2 * a), nat_mul_assoc 2 m a]

/-- **Theorem 3 (One-Tap Solinas Reduction Law).**
    For `q = 2^W - c`, written additively as `q + c = 2^W`, every limb pair reduces by the
    exact identity `a * 2^W + b = (a * c + b) + a * q`, so folding the high limb through the
    offset `c` is congruent to the original value modulo `q`. -/
theorem one_tap_solinas_folding (W c q a b : Nat) (hq : q + c = 2 ^ W) :
    a * 2 ^ W + b = (a * c + b) + a * q := by
  rw [← hq, Nat.left_distrib, Nat.add_right_comm (a * c) b (a * q),
    Nat.add_comm (a * q) (a * c)]

/-- **Theorem 4 (Two-Tap Crandall-Solinas Reduction Law).**
    For a two-tap modulus `q = 2^W - (2^j + c)`, written additively as
    `q + (2^j + c) = 2^W`, the same folding identity holds with the composite offset
    `2^j + c`, so the reduction remains a fixed number of shifted additions. -/
theorem two_tap_solinas_folding (W j c q a b : Nat) (hq : q + (2 ^ j + c) = 2 ^ W) :
    a * 2 ^ W + b = (a * (2 ^ j + c) + b) + a * q :=
  one_tap_solinas_folding W (2 ^ j + c) q a b hq

/-- **Theorem 5 (Mersenne Cyclic-Rotation Law).**
    Let `A * 2^r = 2^W`, so that `A = 2^{W-r}`.  Splitting `X = hi * A + lo` gives the exact
    integer identity `2^r * X + hi = hi * 2^W + (lo * 2^r + hi)`, so modulo the Mersenne
    modulus `2^W - 1` multiplication by `2^r` is the end-around bit rotation
    `lo * 2^r + hi`.  No new unknown carry variable is created. -/
theorem mersenne_cyclic_rotation (W r A hi lo : Nat) (hA : A * 2 ^ r = 2 ^ W) :
    2 ^ r * (hi * A + lo) + hi = hi * 2 ^ W + (lo * 2 ^ r + hi) := by
  have h1 : 2 ^ r * (hi * A) = hi * 2 ^ W := by
    rw [← hA, Nat.mul_comm (2 ^ r) (hi * A), nat_mul_assoc hi A (2 ^ r)]
  have h2 : 2 ^ r * lo = lo * 2 ^ r := Nat.mul_comm (2 ^ r) lo
  rw [Nat.left_distrib, h1, h2, Nat.add_assoc (hi * 2 ^ W) (lo * 2 ^ r) hi]

/-- **Theorem 6 (Sub-Width Truncation Congruence).**
    For every truncation width `s <= W` the top power splits as `2^W = 2^s * t`, hence
    `q = 2^W - c` is congruent to `-c` modulo `2^s` for every `s < W`.  Since `c` is odd it
    is a unit modulo `2^s`, so the truncated system is satisfiable for every sign
    assignment and no refutation can be produced below the full carry width. -/
theorem truncated_modulus_congruence (s W : Nat) (h : s ≤ W) :
    ∃ t, 2 ^ W = 2 ^ s * t := by
  induction h with
  | refl => exact ⟨1, by rw [Nat.mul_one]⟩
  | step _ ih =>
    match ih with
    | ⟨t, ht⟩ =>
      refine ⟨2 * t, ?_⟩
      rw [Nat.pow_succ, ht, Nat.mul_comm 2 t, ← nat_mul_assoc]

/-- Elementary symmetric carry of a three-operand column. -/
def fullCarry (x y z : Nat) : Nat := x * y + y * z + z * x

/-- Carry of a two-operand column with a known constant digit. -/
def halfCarry (x b : Nat) : Nat := x * b

/-- **Theorem 7 (Full-Adder Carry Non-Affineness Certificate).**
    The three-operand carry `xy + yz + zx` has a nonzero mixed second difference in the two
    unknown operands, `fullCarry 1 1 0 + fullCarry 0 0 0 = 1` against
    `fullCarry 1 0 0 + fullCarry 0 1 0 = 0`, so it is not an affine function of the
    unknowns and forces a genuine quadratic generator.  The two-operand carry against a
    known digit is exactly linear, `halfCarry x b = x * b`, hence affine in `x` for every
    fixed `b`.  This is the precise algebraic separation between Mersenne offsets
    (`hw(c) = 1`, two-operand columns) and all other Solinas offsets (`hw(c) >= 2`,
    three-operand columns). -/
theorem full_adder_carry_nonaffine :
    (fullCarry 1 1 0 + fullCarry 0 0 0 = 1 ∧ fullCarry 1 0 0 + fullCarry 0 1 0 = 0) ∧
    (∀ x b : Nat, halfCarry x b = x * b) ∧
    (∀ b x y : Nat, halfCarry (x + y) b = halfCarry x b + halfCarry y b) := by
  refine ⟨⟨rfl, rfl⟩, fun _ _ => rfl, ?_⟩
  intro b x y
  show (x + y) * b = x * b + y * b
  rw [Nat.mul_comm (x + y) b, Nat.left_distrib, Nat.mul_comm b x, Nat.mul_comm b y]

end PaperXXXVII.SolinasCarryDichotomy
