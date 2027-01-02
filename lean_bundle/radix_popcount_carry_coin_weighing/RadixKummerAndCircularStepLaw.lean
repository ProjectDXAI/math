/-
Paper LXI Standalone Leaf 5: Universal Radix-b Kummer Carry Conservation
and Single-Digit Circular Sum-of-Squares Law over Z / b Z.

Zero explicit imports (Lean 4.37.1 Init prelude only), zero sorry, zero axiom,
literal [] axiom footprint across all 5 checkers.
-/

namespace PaperLXI
namespace RadixKummerAndCircularStepLaw

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nMulAssoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
      change (a * b) * c + a * b = a * (b * c + b)
      rw [nMulAssoc a b c, Nat.mul_add]

private theorem nSubAddCancel : ∀ {a b : Nat}, b <= a -> (a - b) + b = a
  | a, 0, _ => Nat.add_zero a
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, nSubAddCancel (Nat.le_of_succ_le_succ h)]

private theorem ble_true_of_le : ∀ {a b : Nat}, a <= b -> Nat.ble a b = true
  | 0, _, _ => rfl
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | a + 1, b + 1, h => @ble_true_of_le a b (Nat.le_of_succ_le_succ h)

private theorem ble_false_of_gt : ∀ {a b : Nat}, b < a -> Nat.ble a b = false
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => @ble_false_of_gt a b (Nat.lt_of_succ_lt_succ h)

private theorem le_of_ble_true : ∀ {a b : Nat}, Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (@le_of_ble_true a b h)

def digitSum : List Nat -> Nat
  | [] => 0
  | d :: ds => d + digitSum ds

def radixCarry1 (b : Nat) : List Nat -> Nat -> List Nat
  | [], c => cond (Nat.beq c 0) [] [c]
  | x :: xs, c =>
      cond (Nat.ble b (x + c)) (((x + c) - b) :: radixCarry1 b xs 1) ((x + c) :: radixCarry1 b xs 0)

def radixCarries1 (b : Nat) : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: xs, c =>
      cond (Nat.ble b (x + c)) (1 + radixCarries1 b xs 1) (radixCarries1 b xs 0)

def radixSum (b : Nat) : List Nat -> List Nat -> Nat -> List Nat
  | [], ys, c => radixCarry1 b ys c
  | x :: xs, [], c =>
      cond (Nat.ble b (x + c)) (((x + c) - b) :: radixCarry1 b xs 1) ((x + c) :: radixCarry1 b xs 0)
  | x :: xs, y :: ys, c =>
      cond (Nat.ble b (x + y + c)) (((x + y + c) - b) :: radixSum b xs ys 1) ((x + y + c) :: radixSum b xs ys 0)

def radixCarries (b : Nat) : List Nat -> List Nat -> Nat -> Nat
  | [], ys, c => radixCarries1 b ys c
  | x :: xs, [], c =>
      cond (Nat.ble b (x + c)) (1 + radixCarries1 b xs 1) (radixCarries1 b xs 0)
  | x :: xs, y :: ys, c =>
      cond (Nat.ble b (x + y + c)) (1 + radixCarries b xs ys 1) (radixCarries b xs ys 0)

private theorem carry_step_split {b tot S : Nat} (hb : 1 <= b) (htot : b <= tot)
    {A K : Nat} (hih : 1 + S = A + (b - 1) * K) :
    tot + S = ((tot - b) + A) + (b - 1) * (1 + K) := by
  have hb1 : (b - 1) + 1 = b := nSubAddCancel hb
  have htot_eq : (tot - b) + (b - 1) + 1 = tot := by
    rw [Nat.add_assoc, hb1, nSubAddCancel htot]
  rw [Nat.mul_add (b - 1) 1 K, Nat.mul_one,
      Nat.add_assoc (tot - b) A ((b - 1) + (b - 1) * K),
      ← Nat.add_assoc A (b - 1) ((b - 1) * K), Nat.add_comm A (b - 1),
      Nat.add_assoc (b - 1) A ((b - 1) * K), ← hih,
      ← Nat.add_assoc (tot - b) (b - 1) (1 + S), ← Nat.add_assoc ((tot - b) + (b - 1)) 1 S,
      htot_eq]

private theorem radix_carry1_aux {b : Nat} (hb : 1 <= b) :
    ∀ (u : List Nat) (c : Nat), c <= 1 ->
      c + digitSum u = digitSum (radixCarry1 b u c) + (b - 1) * radixCarries1 b u c
  | [], 0, _ => by change 0 = 0 + (b - 1) * 0; rw [Nat.mul_zero]
  | [], 1, _ => by change 1 + 0 = (1 + 0) + (b - 1) * 0; rw [Nat.mul_zero, Nat.add_zero]
  | [], k + 2, hc => False.elim (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ hc))
  | x :: xs, c, _ => by
      change c + (x + digitSum xs) =
             digitSum (cond (Nat.ble b (x + c)) (((x + c) - b) :: radixCarry1 b xs 1)
                                                ((x + c) :: radixCarry1 b xs 0)) +
             (b - 1) * cond (Nat.ble b (x + c)) (1 + radixCarries1 b xs 1) (radixCarries1 b xs 0)
      rw [← Nat.add_assoc c x (digitSum xs), Nat.add_comm c x]
      cases h : Nat.ble b (x + c) with
      | true =>
          exact carry_step_split hb (le_of_ble_true h) (radix_carry1_aux hb xs 1 (Nat.le_refl 1))
      | false =>
          have ih := radix_carry1_aux hb xs 0 (Nat.zero_le 1)
          rw [Nat.zero_add] at ih
          change (x + c) + digitSum xs = ((x + c) + digitSum (radixCarry1 b xs 0)) + (b - 1) * radixCarries1 b xs 0
          rw [Nat.add_assoc (x + c), ih]

private theorem radix_carry_conservation_aux {b : Nat} (hb : 1 <= b) :
    ∀ (u v : List Nat) (c : Nat), c <= 1 ->
      c + (digitSum u + digitSum v) =
        digitSum (radixSum b u v c) + (b - 1) * radixCarries b u v c
  | [], ys, c, hc => by
      change c + (0 + digitSum ys) = digitSum (radixCarry1 b ys c) + (b - 1) * radixCarries1 b ys c
      rw [Nat.zero_add]; exact radix_carry1_aux hb ys c hc
  | x :: xs, [], c, hc => by
      change c + ((x + digitSum xs) + 0) =
             digitSum (radixCarry1 b (x :: xs) c) + (b - 1) * radixCarries1 b (x :: xs) c
      rw [Nat.add_zero]; exact radix_carry1_aux hb (x :: xs) c hc
  | x :: xs, y :: ys, c, _ => by
      change c + ((x + digitSum xs) + (y + digitSum ys)) =
             digitSum (cond (Nat.ble b (x + y + c)) (((x + y + c) - b) :: radixSum b xs ys 1)
                                                    ((x + y + c) :: radixSum b xs ys 0)) +
             (b - 1) * cond (Nat.ble b (x + y + c)) (1 + radixCarries b xs ys 1) (radixCarries b xs ys 0)
      have hL : c + ((x + digitSum xs) + (y + digitSum ys)) =
                (x + y + c) + (digitSum xs + digitSum ys) := by
        rw [Nat.add_assoc x (digitSum xs) (y + digitSum ys),
            ← Nat.add_assoc (digitSum xs) y (digitSum ys), Nat.add_comm (digitSum xs) y,
            Nat.add_assoc y (digitSum xs) (digitSum ys), ← Nat.add_assoc x y _,
            ← Nat.add_assoc c (x + y) _, Nat.add_comm c (x + y)]
      rw [hL]
      cases h : Nat.ble b (x + y + c) with
      | true =>
          exact carry_step_split hb (le_of_ble_true h)
                  (radix_carry_conservation_aux hb xs ys 1 (Nat.le_refl 1))
      | false =>
          have ih := radix_carry_conservation_aux hb xs ys 0 (Nat.zero_le 1)
          rw [Nat.zero_add] at ih
          change (x + y + c) + (digitSum xs + digitSum ys) =
                 ((x + y + c) + digitSum (radixSum b xs ys 0)) + (b - 1) * radixCarries b xs ys 0
          rw [Nat.add_assoc (x + y + c), ih]

/-- Theorem 1 (Universal Radix-b Kummer Carry Conservation for All Bases b >= 2). -/
theorem universal_radix_b_kummer_carry_conservation {b : Nat} (hb : 1 <= b) (u v : List Nat) :
    digitSum u + digitSum v = digitSum (radixSum b u v 0) + (b - 1) * radixCarries b u v 0 := by
  have h := radix_carry_conservation_aux hb u v 0 (Nat.zero_le 1)
  rw [Nat.zero_add] at h
  exact h

def finSum (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => finSum f n + f n

private theorem finSum_const (c : Nat) : ∀ n : Nat, finSum (fun _ => c) n = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
      change finSum (fun _ => c) n + c = (n + 1) * c
      rw [finSum_const c n, nAddMul n 1 c, Nat.one_mul]

private theorem finSum_congr {f g : Nat -> Nat} :
    ∀ n : Nat, (∀ k : Nat, k < n -> f k = g k) -> finSum f n = finSum g n
  | 0, _ => rfl
  | n + 1, h => by
      change finSum f n + f n = finSum g n + g n
      rw [finSum_congr n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem finSum_split (f : Nat -> Nat) (a : Nat) :
    ∀ b : Nat, finSum f (a + b) = finSum f a + finSum (fun i => f (a + i)) b
  | 0 => (Nat.add_zero _).symm
  | b + 1 => by
      change finSum f (a + b) + f (a + b) = finSum f a + (finSum (fun i => f (a + i)) b + f (a + b))
      rw [finSum_split f a b, Nat.add_assoc]

def circDigitSqSum (b u : Nat) : Nat :=
  finSum (fun x => cond (Nat.blt (x + u) b) (u * u) ((b - u) * (b - u))) b

/-- Theorem 2 (Exact Single-Digit Circular Sum-of-Squares Law over Z / b Z: b * u * (b - u)). -/
theorem circDigitSqSum_closed (b u : Nat) (hu : u <= b) :
    circDigitSqSum b u = b * (u * (b - u)) := by
  unfold circDigitSqSum
  have hb : b = (b - u) + u := (nSubAddCancel hu).symm
  let term := fun x => cond (Nat.blt (x + u) b) (u * u) ((b - u) * (b - u))
  change finSum term b = b * (u * (b - u))
  have h1 : finSum term b = finSum term ((b - u) + u) := congrArg (finSum term) hb
  rw [h1, finSum_split term (b - u) u]
  have hlo : finSum term (b - u) = (b - u) * (u * u) := by
    rw [← finSum_const (u * u) (b - u)]
    apply finSum_congr; intro x hx; dsimp [term]; unfold Nat.blt
    have hlt : x + u + 1 <= b := by
      have h2 := Nat.add_le_add_right hx u
      rw [Nat.add_assoc x 1 u, Nat.add_comm 1 u, ← Nat.add_assoc, ← hb] at h2; exact h2
    rw [ble_true_of_le hlt]; rfl
  have hhi : finSum (fun i => term ((b - u) + i)) u = u * ((b - u) * (b - u)) := by
    rw [← finSum_const ((b - u) * (b - u)) u]
    apply finSum_congr; intro i _; dsimp [term]; unfold Nat.blt
    have hge : b < (b - u) + i + u + 1 := by
      rw [Nat.add_assoc (b - u) i u, Nat.add_comm i u, ← Nat.add_assoc (b - u) u i, ← hb]
      exact Nat.lt_succ_of_le (Nat.le_add_right b i)
    rw [ble_false_of_gt hge]; rfl
  rw [hlo, hhi]
  have hA : (b - u) * (u * u) = u * (u * (b - u)) := by
    rw [← nMulAssoc (b - u) u u, Nat.mul_comm (b - u) u, Nat.mul_comm (u * (b - u)) u]
  have hB : u * ((b - u) * (b - u)) = (b - u) * (u * (b - u)) := by
    rw [← nMulAssoc u (b - u) (b - u), Nat.mul_comm u (b - u), nMulAssoc (b - u) u (b - u), Nat.mul_comm (b - u) u]
  rw [hA, hB, ← nAddMul u (b - u) (u * (b - u)), Nat.add_comm u (b - u), ← hb]

end RadixKummerAndCircularStepLaw
end PaperLXI
