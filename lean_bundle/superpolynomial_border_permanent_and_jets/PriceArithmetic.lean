/- Quantitative last step after the geometric price comparison.
   s is the alphabet bit width. l is any integer lower dyadic scale for n
   that also satisfies the indicated price budget. -/
namespace PriceArithmetic

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

private theorem powPlus (a b c : Nat) : a^(b+c) = a^b*a^c := by
  induction c with
  | zero => exact (Nat.mul_one (a^b)).symm
  | succ c ih =>
    rw [Nat.add_succ, Nat.pow_succ, ih, Nat.pow_succ a c, assoc]

private theorem power (a b c : Nat) : (a^b)^c = a^(c*b) := by
  induction c with
  | zero => rw [Nat.zero_mul, Nat.pow_zero, Nat.pow_zero]
  | succ c ih =>
    rw [Nat.pow_succ, ih, Nat.succ_mul, powPlus]

private theorem cancel {a b k : Nat} (h : a+k ≤ b+k) : a ≤ b :=
  Nat.le_of_not_lt (fun h' => Nat.not_le_of_gt (Nat.add_lt_add_right h' k) h)

-- The scaled hub inequality has 772s on the saving side. The Gaussian
-- and rounding charge is at most one more unit of s.
theorem absorb (s l : Nat) (hs : 137438953472 ≤ s)
    (hp : 772*s ≤ 64*(l+1) + s + 103129546752) : 385*s ≤ 32*l := by
  have charge : 64 + 103129546752 ≤ s :=
    Nat.le_trans (Nat.le_of_ble_eq_true rfl) hs
  have upper : 64*(l+1) + s + 103129546752 ≤ 64*l + s + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm (64*l) 64 s, Nat.add_assoc]
    exact Nat.add_le_add_left charge _
  have lower : 770*s + s + s ≤ 64*l + s + s := by
    rw [← Nat.succ_mul, ← Nat.succ_mul]
    exact Nat.le_trans hp upper
  have half : 2 * (385*s) ≤ 2 * (32*l) := by
    rw [← assoc, ← assoc]
    exact cancel (cancel lower)
  exact Nat.le_of_mul_le_mul_left half (Nat.succ_pos _)

theorem exponent (s l : Nat) (hs : 7182 ≤ s) (h : 385*s ≤ 32*l) :
    513*(3*s+14) ≤ 128*l := by
  have upper : 1540*s ≤ 128*l := by
    have scaled := Nat.mul_le_mul_left 4 h
    rw [← assoc, ← assoc] at scaled
    exact scaled
  rw [Nat.mul_add, ← assoc]
  exact Nat.le_trans (Nat.add_le_add_left hs _) ((Nat.succ_mul 1539 s).symm ▸ upper)

set_option exponentiation.threshold 1024 in
theorem fixedOrder (m n s l : Nat)
    (hs : 137438953472 ≤ s)
    (hm : m ≤ 2 ^ (3*s+14)) (hn : 2^l ≤ n)
    (hp : 772*s ≤ 64*(l+1) + s + 103129546752) :
    m^513 ≤ n^128 := by
  have h := exponent s l (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hs) (absorb s l hs hp)
  have middle : (2 ^ (3*s+14))^513 ≤ (2^l)^128 := by
    rw [power, power]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) h
  exact Nat.le_trans (Nat.pow_le_pow_left hm 513)
    (Nat.le_trans middle (Nat.pow_le_pow_left hn 128))

#print axioms absorb
#print axioms exponent
#print axioms fixedOrder
end PriceArithmetic
