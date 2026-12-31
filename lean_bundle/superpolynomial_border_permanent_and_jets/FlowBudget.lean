/- Integer consequences of the explicit six-wire layout.
   Geometric premises and the checked flow file are described in PROOF.md. -/
namespace Explicit

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

private theorem plus (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem extra {x y : Nat} (h : x ≤ y) : ∃ z, y = x + z := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨z+1,congrArg Nat.succ hz⟩

private theorem remove {a b c : Nat} (h : a+b = a+c) : b = c := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem minProduct (a b h k : Nat) (ha : h ≤ a) (hb : h ≤ b)
    (size : a+b = h+k) : h*k ≤ a*b := by
  obtain ⟨x,e⟩ := extra ha
  rw [e, Nat.add_assoc] at size
  have eq := remove size
  rw [e, ← eq, Nat.mul_add, plus]
  rw [Nat.mul_comm x b, Nat.add_comm (h*b) (b*x)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right x hb) _

-- 159 retained coordinates. A half cut has at least 78 on either side.
-- The private coordinate reserves at least 1/1024 in squared norm.
theorem force (a b : Nat) (ha : 78 ≤ a) (hb : 78 ≤ b) (h : a+b=159) :
    512 * (1024*537710925289019) ≤
      1023*((a*b)*(159*524288^2)) := by
  have low := minProduct a b 78 81 ha hb h
  apply Nat.le_trans _ (Nat.mul_le_mul_left 1023 (Nat.mul_le_mul_right (159*524288^2) low))
  exact Nat.le_of_ble_eq_true rfl

theorem projectionRate : 181^2 ≤ 512*8^2 := Nat.le_of_ble_eq_true rfl

private theorem plusPow (a b c : Nat) : a^(b+c) = a^b*a^c := by
  induction c with
  | zero => exact (Nat.mul_one (a^b)).symm
  | succ c ih => rw [Nat.add_succ, Nat.pow_succ, ih, Nat.pow_succ a c, assoc]

private theorem power (a b c : Nat) : (a^b)^c = a^(c*b) := by
  induction c with
  | zero => rw [Nat.zero_mul, Nat.pow_zero, Nat.pow_zero]
  | succ c ih => rw [Nat.pow_succ, ih, Nat.succ_mul, plusPow]

private theorem fourth {x y : Nat} (h : x^4 ≤ y^4) : x ≤ y := by
  apply Nat.le_of_not_lt
  intro bad
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) bad
  have strict : y^4 < x^4 := by
    rw [Nat.pow_succ, Nat.pow_succ x]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt bad) 3))
      (Nat.mul_lt_mul_of_pos_left bad (Nat.pow_pos pos))
  exact Nat.not_le_of_gt strict h

theorem paid (s l : Nat) (hs : 2147483648 ≤ s)
    (hp : 2*s ≤ 1266155520 ∨ 2894*s ≤ 64*(l+1)+1266155520) : 2893*s ≤ 64*l := by
  cases hp with
  | inl small =>
    have falseBound := Nat.le_trans (Nat.mul_le_mul_left 2 hs) small
    exact False.elim (Nat.not_le_of_gt (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) falseBound)
  | inr h =>
    rw [Nat.succ_mul 2893 s, Nat.mul_add, Nat.mul_one, Nat.add_assoc] at h
    have absorb : 64+1266155520 ≤ s := Nat.le_trans (Nat.le_of_ble_eq_true rfl) hs
    have total := Nat.le_trans h (Nat.add_le_add_left absorb (64*l))
    exact Nat.le_of_not_lt (fun bad => Nat.not_le_of_gt (Nat.add_lt_add_right bad s) total)

theorem powers (s l : Nat) (hs : 2147483648 ≤ s) (hp : 2893*s ≤ 64*l) :
    257*(45*s+80) ≤ 256*l := by
  have small : 257*80 ≤ s := Nat.le_trans (Nat.le_of_ble_eq_true rfl) hs
  have high := Nat.mul_le_mul_left 4 hp
  rw [← assoc, ← assoc] at high
  rw [Nat.mul_add, ← assoc]
  have low : 11565*s+257*80 ≤ 11566*s := by
    rw [Nat.succ_mul 11565 s]
    exact Nat.add_le_add_left small _
  exact Nat.le_trans low (Nat.le_trans (Nat.mul_le_mul_right s (show 11566 ≤ 11572 from
    Nat.le_of_ble_eq_true rfl)) high)

set_option exponentiation.threshold 1024 in
theorem quartic (m n s l : Nat) (hs : 2147483648 ≤ s)
    (hm : m^4 ≤ 2^(45*s+80)) (hn : 2^l ≤ n)
    (hp : 2*s ≤ 1266155520 ∨ 2894*s ≤ 64*(l+1)+1266155520) :
    m^257 ≤ n^64 := by
  have h := powers s l hs (paid s l hs hp)
  have middle : (2^(45*s+80))^257 ≤ (2^l)^256 := by
    rw [power, power]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) h
  have full := Nat.le_trans (Nat.pow_le_pow_left hm 257)
    (Nat.le_trans middle (Nat.pow_le_pow_left hn 256))
  apply fourth
  rw [power, power, Nat.mul_comm 4 257]
  rw [power] at full
  exact full

#print axioms minProduct
#print axioms force
#print axioms projectionRate
#print axioms paid
#print axioms powers
#print axioms quartic
end Explicit
