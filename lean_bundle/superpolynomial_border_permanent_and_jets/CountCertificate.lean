/- A single cross multiplication for the 2049-slot graph.
   block a b is the product of the b successive integers starting at a. -/
namespace CountCertificate

def block (a : Nat) : Nat → Nat
  | 0 => 1
  | b+1 => block a b * (a+b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem fixedRatio :
    12 * block 2928 145 * block 1 269 < block 756 269 * block 1 145 :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

theorem shortTail (x y : Nat) (h : x ≤ 145) (g : 2928 ≤ y) : 2*x < y :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 h)
    (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) g)

/-- The integer recurrence for the binomial row, without division. -/
structure ChooseRow (m : Nat) (b : Nat → Nat) : Prop where
  start : b 0 = 1
  next : ∀ i a, i+a=m → (i+1)*b (i+1) = a*b i

def «prefix» (b : Nat → Nat) : Nat → Nat
  | 0 => b 0
  | n+1 => «prefix» b n + b (n+1)

private theorem assoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

private theorem switch (a b c : Nat) : (a*b)*c = (a*c)*b := by
  rw [assoc, Nat.mul_comm b c, assoc]

private theorem blockHead (a i : Nat) : block a (i+1) = a * block (a+1) i := by
  induction i with
  | zero => rw [block, block, block, Nat.mul_one, Nat.one_mul, Nat.add_zero]
  | succ i ih =>
    change block a (i+1) * (a+(i+1)) = a * (block (a+1) i * (a+1+i))
    rw [ih, assoc, Nat.add_right_comm a 1 i, Nat.add_assoc a i 1]

theorem consecutive (m : Nat) (b : Nat → Nat) (h : ChooseRow m b) (i a : Nat)
    (hsize : i+a=m) : b i * block 1 i = block (a+1) i := by
  induction i generalizing a with
  | zero => rw [h.start, block, block, Nat.mul_one]
  | succ i ih =>
    have he : i + (a+1) = m := by rw [Nat.add_succ, ← Nat.succ_add, hsize]
    change b (i+1) * (block 1 i * (1+i)) = _
    rw [Nat.add_comm 1 i, ← assoc, switch, Nat.mul_comm (b (i+1)), h.next i (a+1) he,
        assoc, ih (a+1) he, blockHead]

private theorem gap {a b : Nat} (h : a ≤ b) : ∃ c : Nat, a+c=b := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨c+1,congrArg Nat.succ hc⟩

theorem doubleStep (b : Nat → Nat) (h : ChooseRow 3072 b) (i : Nat) (hi : i+1 ≤ 145) :
    2*b i ≤ b (i+1) := by
  have small : i ≤ 144 := Nat.le_of_succ_le_succ hi
  obtain ⟨a,ha⟩ := gap (Nat.le_trans small (show 144 ≤ 3072 from Nat.le_of_ble_eq_true rfl))
  have big : 2928 ≤ a := by
    apply Nat.le_of_not_lt
    intro bad
    have fail := Nat.lt_of_le_of_lt (Nat.add_le_add_right small a) (Nat.add_lt_add_left bad 144)
    rw [ha] at fail
    exact Nat.not_lt_of_ge (Nat.le_refl 3072) fail
  apply Nat.le_of_mul_le_mul_left (c := i+1) _ (Nat.succ_pos _)
  rw [← assoc, Nat.mul_comm (i+1) 2, h.next i a ha]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt (shortTail _ _ hi big))

theorem mass (b : Nat → Nat) (h : ChooseRow 3072 b) (i : Nat) (hi : i ≤ 145) :
    «prefix» b i ≤ 2*b i := by
  induction i with
  | zero =>
    rw [«prefix», Nat.two_mul]
    exact Nat.le_add_right _ _
  | succ i ih =>
    rw [«prefix», Nat.two_mul]
    exact Nat.add_le_add_right (Nat.le_trans (ih (Nat.le_of_succ_le hi)) (doubleStep b h i hi)) _

theorem countGap (B D : Nat → Nat) (hB : ChooseRow 3072 B) (hD : ChooseRow 1024 D) :
    6*«prefix» B 145 < D 269 := by
  have r := fixedRatio
  rw [← consecutive 3072 B hB 145 2927 rfl, ← consecutive 1024 D hD 269 755 rfl,
    ← assoc, switch (D 269), assoc (12 * B 145), assoc (D 269)] at r
  have core : 12 * B 145 < D 269 := by
    apply Nat.lt_of_not_le
    intro bad
    exact Nat.not_le_of_gt r (Nat.mul_le_mul_right _ bad)
  apply Nat.lt_of_le_of_lt _ core
  have t := Nat.mul_le_mul_left 6 (mass B hB 145 (Nat.le_refl _))
  rw [← assoc] at t
  exact t

#print axioms fixedRatio
#print axioms shortTail
#print axioms consecutive
#print axioms doubleStep
#print axioms mass
#print axioms countGap
end CountCertificate
