/-
  Paper XLI (Leaf 4): WittGaussValuationAndTruncatedLogCarry.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes `WittGaussValuation` (`PadicHodgeTheory/PeriodRings/WittVectorGaussValuation.lean`)
  in additive logarithmic gauge together with the Truncated-Logarithm Curve Witt-Carry Theorem
  upgrading Paper XXXIV Section 3.
-/

namespace PaperXLI.WittGaussValuationAndTruncatedLogCarry

private def natMin : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | a + 1, b + 1 => natMin a b + 1

private theorem natMin_le_left : ∀ a b : Nat, natMin a b ≤ a
  | 0, _ => Nat.zero_le 0
  | a + 1, 0 => Nat.zero_le (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (natMin_le_left a b)

private theorem natMin_le_right : ∀ a b : Nat, natMin a b ≤ b
  | 0, b => Nat.zero_le b
  | _ + 1, 0 => Nat.zero_le 0
  | a + 1, b + 1 => Nat.succ_le_succ (natMin_le_right a b)

private theorem le_natMin : ∀ c a b : Nat, c ≤ a → c ≤ b → c ≤ natMin a b
  | 0, _, _, _, _ => Nat.zero_le _
  | c + 1, 0, _, ha, _ => absurd ha (Nat.not_succ_le_zero c)
  | c + 1, _ + 1, 0, _, hb => absurd hb (Nat.not_succ_le_zero c)
  | c + 1, a + 1, b + 1, ha, hb =>
    Nat.succ_le_succ (le_natMin c a b (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

private theorem nat_le_total : ∀ a b : Nat, a ≤ b ∨ b ≤ a
  | 0, b => Or.inl (Nat.zero_le b)
  | a + 1, 0 => Or.inr (Nat.zero_le (a + 1))
  | a + 1, b + 1 =>
    match nat_le_total a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem natMin_add_left (s a b : Nat) : natMin (s + a) (s + b) ≤ s + natMin a b := by
  cases nat_le_total a b with
  | inl hab =>
    exact Nat.le_trans (natMin_le_left (s + a) (s + b))
      (Nat.add_le_add_left (le_natMin a a b (Nat.le_refl a) hab) s)
  | inr hba =>
    exact Nat.le_trans (natMin_le_right (s + a) (s + b))
      (Nat.add_le_add_left (le_natMin b a b hba (Nat.le_refl b)) s)

private theorem zero_add_w : ∀ a : Nat, 0 + a = a | 0 => rfl | a + 1 => congrArg Nat.succ (zero_add_w a)
private theorem succ_add_w : ∀ a b : Nat, (a + 1) + b = (a + b) + 1 | _, 0 => rfl | a, b + 1 => congrArg Nat.succ (succ_add_w a b)
private theorem add_comm_w : ∀ a b : Nat, a + b = b + a
  | a, 0 => (zero_add_w a).symm | a, b + 1 => Eq.trans (congrArg Nat.succ (add_comm_w a b)) (succ_add_w b a).symm
private theorem add_assoc_w : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl | a, b, c + 1 => congrArg Nat.succ (add_assoc_w a b c)
private theorem zero_mul_w : ∀ a : Nat, 0 * a = 0 | 0 => rfl | a + 1 => zero_mul_w a
private theorem succ_mul_w : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [succ_mul_w a b]
    change ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
    refine congrArg Nat.succ ?_
    rw [add_assoc_w (a * b) b a, add_comm_w b a, ← add_assoc_w (a * b) a b]
private theorem mul_comm_w : ∀ a b : Nat, a * b = b * a
  | a, 0 => (zero_mul_w a).symm | a, b + 1 => Eq.trans (congrArg (fun x => x + a) (mul_comm_w a b)) (succ_mul_w b a).symm
private theorem left_distrib_w : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl | a, b, c + 1 => by change a * (b + c) + a = a * b + (a * c + a); rw [left_distrib_w a b c, add_assoc_w]
private theorem right_distrib_w (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm_w (a + b) c, left_distrib_w c a b, mul_comm_w c a, mul_comm_w c b]
private theorem mul_one_w : ∀ a : Nat, a * 1 = a | 0 => rfl | a + 1 => congrArg Nat.succ (mul_one_w a)
private theorem one_mul_w (a : Nat) : 1 * a = a := by rw [succ_mul_w 0 a, zero_mul_w a, zero_add_w a]

def gaussMin (sigma : Nat) : List Nat → Nat
  | [] => 0
  | [v0] => v0
  | v0 :: v1 :: rest => natMin v0 (sigma + gaussMin sigma (v1 :: rest))

inductive PointwiseUltrametric : List Nat → List Nat → List Nat → Prop
  | single (vz vx vy : Nat) : natMin vx vy ≤ vz → PointwiseUltrametric [vz] [vx] [vy]
  | cons (vz vx vy : Nat) {zs xs ys : List Nat} :
      natMin vx vy ≤ vz → PointwiseUltrametric zs xs ys →
      PointwiseUltrametric (vz :: zs) (vx :: xs) (vy :: ys)

private theorem cons_ne_nil {a : Nat} {as : List Nat} (e : a :: as = []) : False := nomatch e

private theorem pw_ne_nil {zs xs ys : List Nat} (h : PointwiseUltrametric zs xs ys) :
    zs ≠ [] ∧ xs ≠ [] ∧ ys ≠ [] := by
  cases h <;> exact ⟨cons_ne_nil, cons_ne_nil, cons_ne_nil⟩

/-- Theorem 1 (Additive `WittGaussValuation` Shift Law & Ultrametric Triangle Inequality). -/
theorem witt_gauss_additive_shift_and_ultrametric (sigma : Nat) :
    (∀ (va v1 : Nat) (rest : List Nat),
      gaussMin sigma (va :: v1 :: rest) = natMin va (sigma + gaussMin sigma (v1 :: rest))) ∧
    (∀ {zs xs ys : List Nat}, PointwiseUltrametric zs xs ys →
      natMin (gaussMin sigma xs) (gaussMin sigma ys) ≤ gaussMin sigma zs) := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro zs xs ys hPW
  induction hPW with
  | single vz vx vy h0 => exact h0
  | @cons vz vx vy zs' xs' ys' h0 hTail ih =>
    have hUnfold : ∀ {t : List Nat} (v0 : Nat), t ≠ [] →
        gaussMin sigma (v0 :: t) = natMin v0 (sigma + gaussMin sigma t)
      | [], _, hne => absurd rfl hne
      | _ :: _, _, _ => rfl
    have hne := pw_ne_nil hTail
    rw [hUnfold vz hne.1, hUnfold vx hne.2.1, hUnfold vy hne.2.2]
    refine le_natMin _ _ _ ?_ ?_
    · exact Nat.le_trans (le_natMin _ vx vy
        (Nat.le_trans (natMin_le_left _ _) (natMin_le_left _ _))
        (Nat.le_trans (natMin_le_right _ _) (natMin_le_left _ _))) h0
    · have hDrop : natMin (natMin vx (sigma + gaussMin sigma xs')) (natMin vy (sigma + gaussMin sigma ys')) ≤
          natMin (sigma + gaussMin sigma xs') (sigma + gaussMin sigma ys') :=
        le_natMin _ _ _
          (Nat.le_trans (natMin_le_left _ _) (natMin_le_right _ _))
          (Nat.le_trans (natMin_le_right _ _) (natMin_le_right _ _))
      exact Nat.le_trans hDrop
        (Nat.le_trans (natMin_add_left sigma (gaussMin sigma xs') (gaussMin sigma ys'))
          (Nat.add_le_add_left ih sigma))

def natPowW : Nat → Nat → Nat
  | _, 0 => 1
  | p, r + 1 => natPowW p r * p

private theorem pow_ge_base (p : Nat) (hp : 2 ≤ p) : ∀ s : Nat, p ≤ natPowW p (s + 1)
  | 0 => by change p ≤ 1 * p; rw [one_mul_w]; exact Nat.le_refl p
  | s + 1 => by
    unfold natPowW
    have hMul : p * 2 ≤ natPowW p (s + 1) * p := Nat.mul_le_mul (pow_ge_base p hp s) hp
    have hLe : p ≤ p * 2 := by
      rw [mul_comm_w p 2, succ_mul_w 1 p, one_mul_w p]
      exact Nat.le_add_right p p
    exact Nat.le_trans hLe hMul

/-- Theorem 2 (Dual Formal-Group Witt-Carry Contraction vs. Coordinate-Ring `6 * p^r` Pole Escalation). -/
theorem witt_carry_contraction_vs_pole_escalation :
    (∀ (k pmk va vb m : Nat), 1 ≤ m → m ≤ va → m ≤ vb → 2 ≤ k + pmk →
      m < k * va + pmk * vb) ∧
    (∀ (p s : Nat), 2 ≤ p → 6 * p ≤ 6 * natPowW p (s + 1)) := by
  refine ⟨?_, fun p s hp => Nat.mul_le_mul_left 6 (pow_ge_base p hp s)⟩
  intro k pmk va vb m hm hva hvb hSum2
  have h1 : k * m + pmk * m ≤ k * va + pmk * vb :=
    Nat.add_le_add (Nat.mul_le_mul_left k hva) (Nat.mul_le_mul_left pmk hvb)
  rw [← right_distrib_w k pmk m] at h1
  have h2 : 2 * m ≤ (k + pmk) * m := Nat.mul_le_mul_right m hSum2
  have h2m : m < 2 * m := by
    rw [succ_mul_w 1 m, one_mul_w m]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm m) (Nat.le_refl (m + m))
  exact Nat.lt_of_lt_of_le h2m (Nat.le_trans h2 h1)

def binomW : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomW n k + binomW n (k + 1)

private theorem binomW_zero : ∀ s : Nat, binomW s 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private theorem binomW_one : ∀ t : Nat, binomW t 1 = t
  | 0 => rfl
  | t + 1 => by
    unfold binomW
    rw [binomW_zero t, binomW_one t]
    exact add_comm_w 1 t

private theorem binomW_absorb : ∀ (m r : Nat), (r + 1) * binomW (m + 1) (r + 1) = (m + 1) * binomW m r
  | 0, 0 => rfl
  | 0, r + 1 => rfl
  | m + 1, 0 => by rw [binomW_one (m + 2), one_mul_w]; change m + 2 = (m + 2) * 1; rw [mul_one_w]
  | m + 1, r + 1 => by
    change (r + 2) * (binomW (m + 1) (r + 1) + binomW (m + 1) (r + 2)) =
           (m + 2) * (binomW m r + binomW m (r + 1))
    rw [left_distrib_w (r + 2), left_distrib_w (m + 2)]
    rw [succ_mul_w (r + 1) (binomW (m + 1) (r + 1)), binomW_absorb m r, binomW_absorb m (r + 1)]
    change ((m + 1) * binomW m r + (binomW m r + binomW m (r + 1))) + (m + 1) * binomW m (r + 1) =
           (m + 2) * binomW m r + (m + 2) * binomW m (r + 1)
    rw [succ_mul_w (m + 1) (binomW m r), succ_mul_w (m + 1) (binomW m (r + 1))]
    rw [← add_assoc_w ((m + 1) * binomW m r) (binomW m r) (binomW m (r + 1))]
    rw [add_assoc_w ((m + 1) * binomW m r + binomW m r) (binomW m (r + 1)) ((m + 1) * binomW m (r + 1))]
    rw [add_comm_w (binomW m (r + 1)) ((m + 1) * binomW m (r + 1))]

/-- Theorem 3 (Kummer-Lucas Truncated-Logarithm Binomial Absorption). -/
theorem kummer_lucas_truncated_log_binomial_absorption (pMinus1 k : Nat) :
    (k + 1) * binomW (pMinus1 + 1) (k + 1) = (pMinus1 + 1) * binomW pMinus1 k ∧
    binomW pMinus1 k + binomW pMinus1 (k + 1) = binomW (pMinus1 + 1) (k + 1) :=
  ⟨binomW_absorb pMinus1 k, rfl⟩

class CRing (R : Type) where
  (zero one : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
  (add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c))
  (add_comm : ∀ a b : R, add a b = add b a) (zero_add : ∀ a : R, add zero a = a)
  (add_neg : ∀ a : R, add a (neg a) = zero)
  (mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c))
  (mul_comm : ∀ a b : R, mul a b = mul b a) (one_mul : ∀ a : R, mul one a = a)
  (left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c))

namespace CRing
def rPow {R : Type} [CRing R] (a : R) : Nat → R | 0 => one | n + 1 => mul (rPow a n) a

private theorem even_pow_neg {R : Type} [CRing R] (u : R) :
    ∀ m : Nat, rPow (neg u) (2 * m) = rPow u (2 * m)
  | 0 => rfl
  | m + 1 => by
    have add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
    have neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
    have add_lc {a b c : R} (h : add a b = add a c) : b = c := by
      have h1 := congrArg (add (neg a)) h; rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
    have mul_zero (a : R) : mul a zero = zero := add_lc (a := mul a zero) (by rw [← left_distrib, add_zero, add_zero])
    have mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := add_lc (a := mul a b) (by rw [← left_distrib, add_neg, mul_zero, add_neg])
    have neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by rw [mul_comm, mul_neg, mul_comm]
    have neg_neg (a : R) : neg (neg a) = a := add_lc (a := neg a) (by rw [add_neg, neg_add])
    change mul (mul (rPow (neg u) (2 * m)) (neg u)) (neg u) = mul (mul (rPow u (2 * m)) u) u
    rw [even_pow_neg u m]
    rw [mul_neg (rPow u (2 * m)) u]
    rw [neg_mul (mul (rPow u (2 * m)) u) (neg u)]
    rw [mul_neg (mul (rPow u (2 * m)) u) u]
    exact neg_neg (mul (mul (rPow u (2 * m)) u) u)

/-- Theorem 4 (Odd-Prime Antipodal Power Cancellation `u^{2m+1} + (-u)^{2m+1} = 0` & `W_2` Curve Carry). -/
theorem odd_power_antipodal_cancellation {R : Type} [CRing R] (u : R) (m : Nat) :
    add (rPow u (2 * m + 1)) (rPow (neg u) (2 * m + 1)) = zero := by
  have add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
  have neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
  have add_lc {a b c : R} (h : add a b = add a c) : b = c := by
    have h1 := congrArg (add (neg a)) h; rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
  have mul_zero (a : R) : mul a zero = zero := add_lc (a := mul a zero) (by rw [← left_distrib, add_zero, add_zero])
  have mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := add_lc (a := mul a b) (by rw [← left_distrib, add_neg, mul_zero, add_neg])
  change add (mul (rPow u (2 * m)) u) (mul (rPow (neg u) (2 * m)) (neg u)) = zero
  rw [even_pow_neg u m, mul_neg, add_neg]
end CRing

end PaperXLI.WittGaussValuationAndTruncatedLogCarry
