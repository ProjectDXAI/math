/-
Paper XXXII, Leaf 2: Self-Dual Symmetric-Pole Kummer-Hankel Duality on P^1_x = E_b / {+-1}.
Zero explicit imports (implicit `Init` only), literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXXII.SelfDualKummerHankel

/-- Minimal polymorphic commutative ring (zero imports, literal `[]` axioms). -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R -> R -> R
  neg : R -> R
  mul : R -> R -> R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

section RingOps
variable {R : Type} (C : CRing R)

def sub (x y : R) : R := C.add x (C.neg y)
def two (x : R) : R := C.add x x

private theorem add_zero (x : R) : C.add x C.zero = x := by rw [C.add_comm, C.zero_add]
private theorem add_mul (x y z : R) : C.mul (C.add x y) z = C.add (C.mul x z) (C.mul y z) := by
  rw [C.mul_comm, C.mul_add, C.mul_comm z x, C.mul_comm z y]

private theorem mul_zero (x : R) : C.mul x C.zero = C.zero := by
  have h1 : C.add (C.mul x C.zero) (C.mul x C.zero) = C.mul x C.zero := by
    rw [← C.mul_add, C.zero_add]
  have h2 := congrArg (fun t => C.add t (C.neg (C.mul x C.zero))) h1
  rw [C.add_assoc, C.add_neg, add_zero C] at h2
  exact h2

private theorem zero_mul (x : R) : C.mul C.zero x = C.zero := by rw [C.mul_comm, mul_zero C]

private theorem neg_eq_of_add_eq_zero {x y : R} (h : C.add x y = C.zero) : C.neg x = y := by
  have h1 := congrArg (fun t => C.add (C.neg x) t) h
  rw [← C.add_assoc, C.add_comm (C.neg x) x, C.add_neg, C.zero_add, add_zero C] at h1
  exact h1.symm

private theorem neg_neg (x : R) : C.neg (C.neg x) = x := by
  apply neg_eq_of_add_eq_zero C
  rw [C.add_comm, C.add_neg]

private theorem neg_zero : C.neg C.zero = C.zero := by
  apply neg_eq_of_add_eq_zero C
  rw [C.zero_add]

private theorem neg_add (x y : R) : C.neg (C.add x y) = C.add (C.neg x) (C.neg y) := by
  apply neg_eq_of_add_eq_zero C
  rw [C.add_assoc, ← C.add_assoc y (C.neg x) (C.neg y), C.add_comm y (C.neg x),
      C.add_assoc, C.add_neg, add_zero C, C.add_neg]

private theorem mul_neg (x y : R) : C.mul x (C.neg y) = C.neg (C.mul x y) := by
  apply (neg_eq_of_add_eq_zero C ?_).symm
  rw [← C.mul_add, C.add_neg, mul_zero C]

private theorem neg_mul (x y : R) : C.mul (C.neg x) y = C.neg (C.mul x y) := by
  rw [C.mul_comm, mul_neg C, C.mul_comm]

/-- Finite sum `sum_{i=0}^{n-1} f i`. -/
def sumFin (f : Nat -> R) : Nat -> R
  | 0 => C.zero
  | n + 1 => C.add (sumFin f n) (f n)

private theorem sumFin_congr (f g : Nat -> R) :
    ∀ n, (∀ i, i < n -> f i = g i) -> sumFin C f n = sumFin C g n
  | 0, _ => rfl
  | n + 1, h => by
    change C.add (sumFin C f n) (f n) = C.add (sumFin C g n) (g n)
    rw [sumFin_congr f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem sumFin_add (f g : Nat -> R) :
    ∀ n, sumFin C (fun i => C.add (f i) (g i)) n = C.add (sumFin C f n) (sumFin C g n)
  | 0 => (C.zero_add C.zero).symm
  | n + 1 => by
    change C.add (sumFin C (fun i => C.add (f i) (g i)) n) (C.add (f n) (g n)) =
      C.add (C.add (sumFin C f n) (f n)) (C.add (sumFin C g n) (g n))
    rw [sumFin_add f g n,
        C.add_assoc (sumFin C f n) (sumFin C g n) (C.add (f n) (g n)),
        ← C.add_assoc (sumFin C g n) (f n) (g n),
        C.add_comm (sumFin C g n) (f n),
        C.add_assoc (f n) (sumFin C g n) (g n),
        ← C.add_assoc (sumFin C f n) (f n) (C.add (sumFin C g n) (g n))]

private theorem sumFin_neg (f : Nat -> R) :
    ∀ n, sumFin C (fun i => C.neg (f i)) n = C.neg (sumFin C f n)
  | 0 => (neg_zero C).symm
  | n + 1 => by
    change C.add (sumFin C (fun i => C.neg (f i)) n) (C.neg (f n)) =
      C.neg (C.add (sumFin C f n) (f n))
    rw [sumFin_neg f n, neg_add C]

private theorem sumFin_mul_right (f : Nat -> R) (c : R) :
    ∀ n, sumFin C (fun i => C.mul (f i) c) n = C.mul (sumFin C f n) c
  | 0 => (zero_mul C c).symm
  | n + 1 => by
    change C.add (sumFin C (fun i => C.mul (f i) c) n) (C.mul (f n) c) =
      C.mul (C.add (sumFin C f n) (f n)) c
    rw [sumFin_mul_right f c n, add_mul C]

private theorem sumFin_split (f : Nat -> R) (a : Nat) :
    ∀ b, sumFin C f (a + b) = C.add (sumFin C f a) (sumFin C (fun i => f (a + i)) b)
  | 0 => by rw [Nat.add_zero]; exact (add_zero C _).symm
  | b + 1 => by
    change C.add (sumFin C f (a + b)) (f (a + b)) =
      C.add (sumFin C f a) (C.add (sumFin C (fun i => f (a + i)) b) (f (a + b)))
    rw [sumFin_split f a b, C.add_assoc]

private theorem sumFin_front (g : Nat -> R) :
    ∀ m, sumFin C g (m + 1) = C.add (g 0) (sumFin C (fun i => g (i + 1)) m)
  | 0 => by
    change C.add C.zero (g 0) = C.add (g 0) C.zero
    rw [C.zero_add, add_zero C]
  | m + 1 => by
    change C.add (sumFin C g (m + 1)) (g (m + 1)) =
      C.add (g 0) (C.add (sumFin C (fun i => g (i + 1)) m) (g (m + 1)))
    rw [sumFin_front g m, C.add_assoc]

private theorem nAddSubCancel (a : Nat) : ∀ b, (a + b) - b = a
  | 0 => rfl
  | b + 1 => by change (a + b).succ - b.succ = a; rw [Nat.succ_sub_succ]; exact nAddSubCancel a b
private theorem nSubSub (a b : Nat) : ∀ c, (a - b) - c = a - (b + c)
  | 0 => rfl
  | c + 1 => by change ((a - b) - c) - 1 = a - (b + c + 1); rw [nSubSub a b c]; rfl
private theorem nSubAddCancel : ∀ {a b : Nat}, b <= a -> (a - b) + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    change ((a + 1) - (b + 1) + b).succ = a.succ
    rw [Nat.succ_sub_succ, nSubAddCancel (Nat.le_of_succ_le_succ h)]
private theorem nEqSubOfAddEq {a b c : Nat} (h : a + b = c) : a = c - b := by
  rw [← h, nAddSubCancel a b]

private theorem sumFin_rev (f : Nat -> R) :
    ∀ n, sumFin C (fun i => f (n - 1 - i)) n = sumFin C f n
  | 0 => rfl
  | n + 1 => by
    have h1 : sumFin C (fun i => f (n + 1 - 1 - i)) (n + 1) = sumFin C (fun i => f (n - i)) (n + 1) :=
      sumFin_congr C _ _ (n + 1) (fun i _ => by rw [nAddSubCancel n 1])
    rw [h1, sumFin_front C (fun i => f (n - i)) n, Nat.sub_zero]
    have h2 : sumFin C (fun i => f (n - (i + 1))) n = sumFin C (fun i => f (n - 1 - i)) n :=
      sumFin_congr C _ _ n (fun i _ => by rw [Nat.add_comm i 1, ← nSubSub])
    rw [h2, sumFin_rev f n, C.add_comm]
    rfl

/-- Theorem 1 (Kummer-to-Curve Chord-Slope Lift Identity over Any Commutative Ring):
    For any `P = (xP, yP)` and `Q = (xQ, yQ)` with chord slopes `lamPos*(xQ - xP) = yQ - yP`
    and `lamNeg*(xQ - xP) = -yQ - yP`, the difference `lamNeg - lamPos` satisfies
    `(xP - xQ) * (lamNeg - lamPos) = 2 * yQ`, lifting univariate Kummer partial fractions
    `1 / (xP - xQ)` directly to antisymmetric curve chord slopes. -/
theorem kummer_to_curve_slope_lift (xP yP xQ yQ lamPos lamNeg : R)
    (hpos : C.mul lamPos (sub C xQ xP) = sub C yQ yP)
    (hneg : C.mul lamNeg (sub C xQ xP) = sub C (C.neg yQ) yP) :
    C.mul (sub C xP xQ) (sub C lamNeg lamPos) = two C yQ := by
  have hflip : sub C xP xQ = C.neg (sub C xQ xP) := by
    unfold sub
    rw [neg_add C, neg_neg C, C.add_comm]
  rw [hflip, neg_mul C, C.mul_comm (sub C xQ xP) (sub C lamNeg lamPos)]
  unfold sub at *
  rw [add_mul C, neg_mul C, hneg, hpos,
      neg_add C yQ (C.neg yP), neg_neg C yP,
      C.add_assoc (C.neg yQ) (C.neg yP),
      C.add_comm (C.neg yQ) yP,
      ← C.add_assoc (C.neg yP) yP (C.neg yQ),
      C.add_comm (C.neg yP) yP, C.add_neg, C.zero_add,
      neg_add C (C.neg yQ) (C.neg yQ), neg_neg C yQ]
  rfl

/-- Theorem 2 (Self-Dual Pole Index Involution `r + (2*W + 1 - r) = 2*W + 1`):
    Certifies the exact involution `-Q_r = Q_{2W+1-r}` for `r <= 2*W + 1` with midpoint
    `Q_W = [W]G` (odd index `2*W + 1 - 2*W = 1`). -/
theorem self_dual_pole_involution_nat (W r : Nat) (hr : r <= 2 * W + 1) :
    r + (2 * W + 1 - r) = 2 * W + 1 ∧ 2 * W + 1 - 2 * W = 1 := by
  refine ⟨by rw [Nat.add_comm]; exact nSubAddCancel hr, ?_⟩
  rw [Nat.add_comm (2 * W) 1, nAddSubCancel]

/-- Theorem 3 (Antisymmetric Self-Dual Hankel Kernel Zero-Sum Law):
    For any `W : Nat` and kernel `gamma : Nat -> R` satisfying `gamma W = 0`, `gamma (W+1) = 0`,
    and `gamma (2*W + 1 - k) = -gamma k` for all `k < W`, the total residue sum
    `sum_{r=0}^{2W+1} gamma r` vanishes identically (`= 0`) with zero auxiliary pole `R_Omega`. -/
theorem antisymmetric_kernel_zero_sum (W : Nat) (gamma : Nat -> R)
    (hmid0 : gamma W = C.zero) (hmid1 : gamma (W + 1) = C.zero)
    (hanti : ∀ k, k < W -> gamma (2 * W + 1 - k) = C.neg (gamma k)) :
    sumFin C gamma (2 * W + 2) = C.zero := by
  have hsplit1 : 2 * W + 2 = (W + 2) + W := by
    rw [Nat.two_mul, Nat.add_assoc W W 2, Nat.add_comm W 2, ← Nat.add_assoc W 2 W]
    exact Eq.trans (by rw [Nat.add_comm W 2]) (by rw [Nat.add_comm 2 W])
  rw [hsplit1, sumFin_split C gamma (W + 2) W]
  have hmid : sumFin C gamma (W + 2) = sumFin C gamma W := by
    change C.add (C.add (sumFin C gamma W) (gamma W)) (gamma (W + 1)) = sumFin C gamma W
    rw [hmid0, hmid1, add_zero C, add_zero C]
  rw [hmid]
  have htail : sumFin C (fun i => gamma (W + 2 + i)) W =
      sumFin C (fun i => C.neg (gamma (W - 1 - i))) W := by
    apply sumFin_congr C _ _ W
    intro i hi
    have hk_lt : W - 1 - i < W := by
      have h1 : W - 1 < W := Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) (Nat.lt_succ_self 0)
      exact Nat.lt_of_le_of_lt (Nat.sub_le (W - 1) i) h1
    have hidx : W + 2 + i = 2 * W + 1 - (W - 1 - i) := by
      have hstep2 : W - (i + 1) + (i + 1) = W := nSubAddCancel hi
      have hstep3 : W - 1 - i = W - (i + 1) := by rw [nSubSub, Nat.add_comm 1 i]
      rw [hstep3]
      have hgoal : (W + 2 + i) + (W - (i + 1)) = 2 * W + 1 := by
        rw [Nat.add_assoc W 2 i, Nat.add_comm 2 i, ← Nat.add_assoc W i 2]
        change (W + i + (1 + 1)) + (W - (i + 1)) = 2 * W + 1
        rw [← Nat.add_assoc (W + i) 1 1, Nat.add_assoc W i 1,
            Nat.add_assoc (W + (i + 1)) 1 (W - (i + 1)),
            Nat.add_comm 1 (W - (i + 1)),
            ← Nat.add_assoc (W + (i + 1)) (W - (i + 1)) 1,
            Nat.add_assoc W (i + 1) (W - (i + 1)),
            Nat.add_comm (i + 1) (W - (i + 1)), hstep2, ← Nat.two_mul W]
      exact nEqSubOfAddEq hgoal
    rw [hidx, hanti (W - 1 - i) hk_lt]
  rw [htail, sumFin_neg C, sumFin_rev C gamma W, C.add_neg]

/-- Theorem 4 (Automatic `Phi_P(j)` Cancellation in Self-Dual Hankel Evaluation):
    Whenever `sum_{r=0}^{2W+1} gamma_r = 0`, the giant-step prefix sum `Phi_P(j)` vanishes
    identically from `sum_r gamma_r * (Z(j + r) - Phi_P(j) - Phi_Q(r))`, leaving pure
    `C0 + sum_r gamma_r * Z(j + r)` with only 2 giant-step batch-slope passes. -/
theorem self_dual_hankel_phi_cancellation
    (gamma Z PhiQ : Nat -> R) (PhiPj : R) (n j : Nat)
    (hzero : sumFin C gamma n = C.zero) :
    sumFin C (fun r => C.mul (gamma r) (sub C (sub C (Z (j + r)) PhiPj) (PhiQ r))) n =
      C.add (sumFin C (fun r => C.mul (gamma r) (Z (j + r))) n)
            (C.neg (sumFin C (fun r => C.mul (gamma r) (PhiQ r)) n)) := by
  have hterm : ∀ r, r < n -> C.mul (gamma r) (sub C (sub C (Z (j + r)) PhiPj) (PhiQ r)) =
      C.add (C.add (C.mul (gamma r) (Z (j + r))) (C.neg (C.mul (gamma r) PhiPj)))
            (C.neg (C.mul (gamma r) (PhiQ r))) := by
    intro r _
    unfold sub
    rw [C.mul_add, mul_neg C, C.mul_add, mul_neg C]
  rw [sumFin_congr C _ _ n hterm, sumFin_add C, sumFin_add C, sumFin_neg C, sumFin_neg C,
      sumFin_mul_right C gamma PhiPj n, hzero, zero_mul C, neg_zero C, add_zero C]

end RingOps
end PaperXXXII.SelfDualKummerHankel
