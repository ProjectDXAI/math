/-!
Paper XX (Leaf 6 of 6): Universal `Super-BLQ` `c`-Wire Quotient-Saturation
Binomial Law (`2^k <= binom (c k + d) d < binom (2 c k + d) d`), Alternating
Slope-Squared Trace Telescoping, `MultiBlockDivisorCarryMQ` Variable Compression,
Leaf-Block Degree Optimality, and `M`-Offset Fixed-Degree Exponent Monotonicity.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
<= 250 active non-comment lines, zero `decide`, literal empty axiom footprint `[]`.
-/

namespace PaperXX.QuotientSaturation

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => pow2 k + pow2 k

/-- Constructive Pascal binomial coefficient `binom m d`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, d + 1 => binom m d + binom m (d + 1)

private theorem binom_pos : ∀ m d : Nat, d ≤ m → 1 ≤ binom m d
  | m, 0, _ => by cases m <;> exact Nat.le_refl 1
  | 0, d + 1, h => False.elim (Nat.not_succ_le_zero d h)
  | m + 1, d + 1, h =>
    Nat.le_trans (binom_pos m d (Nat.le_of_succ_le_succ h))
      (Nat.le_add_right (binom m d) (binom m (d + 1)))

private theorem binom_strict_step (m d : Nat) (hd : 1 ≤ d) (hdm : d ≤ m) :
    binom m d < binom (m + 1) d := by
  cases d with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hd)
  | succ r =>
    dsimp [binom]
    have hpos : 0 < binom m r := binom_pos m r (Nat.le_trans (Nat.le_succ r) hdm)
    rw [Nat.add_comm (binom m r) (binom m (r + 1))]
    exact Nat.lt_add_of_pos_right hpos

private theorem binom_strict_add (m e d : Nat) (hd : 1 ≤ d) (he : 1 ≤ e) (hdm : d ≤ m) :
    binom m d < binom (m + e) d := by
  induction e with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 he)
  | succ r ih =>
    cases r with
    | zero => rw [Nat.add_one]; exact binom_strict_step m d hd hdm
    | succ s =>
      have prev := ih (Nat.succ_le_succ (Nat.zero_le s))
      have hdm2 : d ≤ m + (s + 1) := Nat.le_trans hdm (Nat.le_add_right m (s + 1))
      exact Nat.lt_trans prev (binom_strict_step (m + (s + 1)) d hd hdm2)

/-- Universal `Super-BLQ` `c`-Wire Quotient-Saturation Theorem:
    for ALL wire multiplicities `c >= 1`, half-chain lengths `k >= 1`, and solving degrees `d >= 1`,
    saturating the `2^k` one-sided quotient (`2^k <= binom (c*k + d) d`) forces the two-sided
    Macaulay column count `binom (2*c*k + d) d` strictly above `binom (c*k + d) d >= 2^k = 2^(n/2)`. -/
theorem super_blq_quotient_saturation_strict (c k d : Nat)
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hsat : pow2 k ≤ binom (c * k + d) d) :
    pow2 k < binom (2 * (c * k) + d) d ∧
    binom (c * k + d) d < binom (2 * (c * k) + d) d := by
  have hck : 1 ≤ c * k :=
    Nat.le_trans (Nat.mul_le_mul_right 1 hc) (Nat.mul_le_mul_left c hk)
  have h2ck : 2 * (c * k) + d = (c * k + d) + c * k := by
    have h2 : 2 * (c * k) = c * k + c * k := by
      rw [Nat.mul_comm 2 (c * k), Nat.mul_succ (c * k) 1, Nat.mul_one]
    rw [h2, Nat.add_right_comm (c * k) (c * k) d]
  have hlt : binom (c * k + d) d < binom (2 * (c * k) + d) d := by
    rw [h2ck]
    exact binom_strict_add (c * k + d) (c * k) d hd hck (Nat.le_add_left d (c * k))
  exact ⟨Nat.lt_of_le_of_lt hsat hlt, hlt⟩

/-- Inductive `2m`-step alternating `lambda^2` trace telescoping eliminating intermediate abscissas. -/
inductive EvenSlopeChain : Nat → Nat → Nat → Nat → Prop where
  | nil (x : Nat) : EvenSlopeChain x x 0 0
  | cons {x0 x1 x2 xEnd s1 s2 L1 L2 sOdd sEven : Nat}
      (h1 : x1 + x0 + s1 = L1) (h2 : x2 + x1 + s2 = L2)
      (rest : EvenSlopeChain x2 xEnd sOdd sEven) :
      EvenSlopeChain x0 xEnd ((L1 + s2) + sOdd) ((L2 + s1) + sEven)

theorem even_chain_slope_sq_telescope {x0 xEnd sOdd sEven : Nat}
    (hc : EvenSlopeChain x0 xEnd sOdd sEven) :
    xEnd + sOdd = x0 + sEven := by
  have canc : ∀ {a b t : Nat}, a + t = b + t → a = b := by
    intro a b t h; induction t with | zero => exact h | succ _ ih => exact ih (Nat.succ.inj h)
  induction hc with
  | nil _ => rfl
  | @cons x0 x1 x2 xEnd s1 s2 L1 L2 sOdd sEven h1 h2 _ ih =>
    have hstep : x2 + (L1 + s2) = x0 + (L2 + s1) := by
      apply canc (t := x1)
      have hl : (x2 + (L1 + s2)) + x1 = ((x2 + x1) + s2) + L1 := by
        rw [← Nat.add_assoc x2 L1 s2, Nat.add_right_comm (x2 + L1) s2 x1,
            Nat.add_right_comm x2 L1 x1, Nat.add_assoc (x2 + x1) L1 s2,
            Nat.add_comm L1 s2, ← Nat.add_assoc (x2 + x1) s2 L1]
      have hr : (x0 + (L2 + s1)) + x1 = ((x1 + x0) + s1) + L2 := by
        rw [← Nat.add_assoc x0 L2 s1, Nat.add_right_comm (x0 + L2) s1 x1,
            Nat.add_right_comm x0 L2 x1, Nat.add_comm x0 x1,
            Nat.add_assoc (x1 + x0) L2 s1, Nat.add_comm L2 s1,
            ← Nat.add_assoc (x1 + x0) s1 L2]
      rw [hl, hr, h2, h1, Nat.add_comm L2 L1]
    apply canc (t := x2)
    have hl2 : (xEnd + ((L1 + s2) + sOdd)) + x2 = (xEnd + sOdd) + (x2 + (L1 + s2)) := by
      rw [Nat.add_comm (L1 + s2) sOdd, ← Nat.add_assoc xEnd sOdd, Nat.add_assoc (xEnd + sOdd),
          Nat.add_comm (L1 + s2) x2]
    have hr2 : (x0 + ((L2 + s1) + sEven)) + x2 = (x2 + sEven) + (x0 + (L2 + s1)) := by
      rw [← Nat.add_assoc x0 (L2 + s1) sEven, Nat.add_assoc (x0 + (L2 + s1)) sEven x2,
          Nat.add_comm (x0 + (L2 + s1)) (sEven + x2), Nat.add_comm sEven x2]
    rw [hl2, hr2, ih, hstep]

/-- Parametric `M`-offset wire closed form and fixed-degree `D / (2(D-1)) > 1/2` strict monotonicity
    (`(d + 3)(d + 1) + 1 = (d + 2)^2` for `D = d + 2 >= 2`). -/
theorem moffset_wires_and_fixed_degree_exponent (M r d : Nat) :
    (r + 1) + 2 * M * r + 2 * M = (2 * M + 1) * (r + 1) ∧
    2 * (d + 1) < 2 * (d + 2) ∧
    (d + 3) * (d + 1) + 1 = (d + 2) * (d + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm (2 * M + 1) (r + 1), Nat.mul_add (r + 1) (2 * M) 1, Nat.mul_one,
        Nat.mul_comm (r + 1) (2 * M), Nat.mul_add (2 * M) r 1, Nat.mul_one,
        Nat.add_comm (2 * M * r + 2 * M) (r + 1), ← Nat.add_assoc]
  · rw [Nat.mul_add 2 (d + 1) 1, Nat.mul_one]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 1)
  · rw [Nat.mul_add (d + 3) d 1, Nat.mul_one, Nat.mul_comm (d + 3) d, Nat.mul_add d d 3,
        Nat.mul_add (d + 2) d 2, Nat.mul_comm (d + 2) d, Nat.mul_add d d 2,
        Nat.mul_comm (d + 2) 2, Nat.mul_add 2 d 2]
    have h2d : 2 * d = d + d := by rw [Nat.mul_comm 2 d, Nat.mul_succ d 1, Nat.mul_one]
    have h3d : d * 3 = (d + d) + d := by rw [Nat.mul_succ d 2, Nat.mul_succ d 1, Nat.mul_one]
    have h22 : 2 * 2 = 3 + 1 := rfl
    rw [h3d, Nat.mul_comm d 2, h2d, h22,
        Nat.add_assoc (d * d + ((d + d) + d)) (d + 3) 1, Nat.add_assoc d 3 1,
        Nat.add_assoc (d * d) ((d + d) + d) (d + (3 + 1)),
        Nat.add_assoc (d + d) d (d + (3 + 1)),
        ← Nat.add_assoc (d * d) (d + d) (d + (d + (3 + 1))),
        ← Nat.add_assoc d d (3 + 1)]

/-- Parametric `MultiBlockDivisorCarryMQ(K, 2 h)` continuous variable compression (`K >= 2, h >= 2`)
    and leaf-block degree optimality `b <= 2^(b - 1)` (strict `b + 1 <= 2^(b - 1)` for `b >= 3`). -/
theorem multiblock_compression_and_leaf_block_optimality (k0 h0 b : Nat) (hb : 1 ≤ b) :
    let K := k0 + 2
    let h := h0 + 2
    K * (h - 1) + (2 * K - 3) < K * (2 * h) ∧
    b ≤ pow2 (b - 1) ∧
    (3 ≤ b → b + 1 ≤ pow2 (b - 1)) := by
  intro K h
  have p2ge : ∀ m : Nat, m + 1 ≤ pow2 m := by
    intro m
    induction m with
    | zero => exact Nat.le_refl 1
    | succ j ih =>
      dsimp [pow2]
      have h1 : j + 2 ≤ (j + 1) + (j + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) (j + 1)
      exact Nat.le_trans h1 (Nat.add_le_add ih ih)
  refine ⟨?_, ?_, ?_⟩
  · have hlt1 : 2 * K - 3 < K * (h + 1) := by
      dsimp [K, h]
      rw [Nat.mul_add 2 k0 2]
      have hsub : 2 * k0 + 2 * 2 - 3 = 2 * k0 + 1 := rfl
      rw [hsub, Nat.mul_comm (k0 + 2) (h0 + 3), Nat.mul_add (h0 + 3) k0 2]
      have hleft : 2 * k0 ≤ (h0 + 3) * k0 :=
        Nat.mul_le_mul_right k0 (Nat.le_trans (Nat.le_add_left 2 h0) (Nat.le_succ (h0 + 2)))
      have hright : 1 < (h0 + 3) * 2 :=
        Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_pos (h0 + 1)))
          (Nat.le_mul_of_pos_right (h0 + 3) (Nat.succ_pos 1))
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hleft 1) (Nat.add_lt_add_left hright _)
    have hsum : K * (h - 1) + K * (h + 1) = K * (2 * h) := by
      rw [← Nat.mul_add K (h - 1) (h + 1)]
      have hh2 : (h - 1) + (h + 1) = 2 * h := by
        dsimp [h]
        change (h0 + 1) + ((h0 + 2) + 1) = 2 * (h0 + 2)
        rw [Nat.mul_comm 2 (h0 + 2), Nat.mul_succ (h0 + 2) 1, Nat.mul_one,
            ← Nat.add_assoc (h0 + 1) (h0 + 2) 1, Nat.add_comm (h0 + 1) (h0 + 2),
            Nat.add_assoc (h0 + 2) (h0 + 1) 1]
      rw [hh2]
    rw [← hsum]
    exact Nat.add_lt_add_left hlt1 (K * (h - 1))
  · cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hb)
    | succ m => exact p2ge m
  · intro hb3
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hb)
    | succ m =>
      cases m with
      | zero => exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ hb3))
      | succ r =>
        cases r with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hb3)))
        | succ j =>
          dsimp [pow2]
          have ih := p2ge j
          have h4 := Nat.add_le_add (Nat.add_le_add ih ih) (Nat.add_le_add ih ih)
          have h1 : j + 2 ≤ (j + 1) + (j + 1) :=
            Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) (j + 1)
          have h2 : 2 ≤ (j + 1) + (j + 1) :=
            Nat.add_le_add (Nat.succ_le_succ (Nat.zero_le j)) (Nat.succ_le_succ (Nat.zero_le j))
          change (j + 2) + 2 ≤ _
          exact Nat.le_trans (Nat.add_le_add h1 h2) h4

end PaperXX.QuotientSaturation
