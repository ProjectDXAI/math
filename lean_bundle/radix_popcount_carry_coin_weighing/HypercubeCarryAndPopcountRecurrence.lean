/-
Paper LXI Standalone Leaf 1: Exact 2^d-Hypercube Overflow Carry Count,
MSB Cross-Term Cancellation, and Modular Popcount Second-Moment Recurrence.

Zero explicit imports (Lean 4.37.1 Init prelude only), zero sorry, zero axiom,
literal [] axiom footprint across all 5 checkers.
-/

namespace PaperLXI
namespace HypercubeCarryAndPopcountRecurrence

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nMulAssoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
      change (a * b) * c + a * b = a * (b * c + b)
      rw [nMulAssoc a b c, Nat.mul_add]

private theorem nAddSubCancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => exact Nat.sub_zero a
  | succ k ih => rw [← Nat.add_assoc, Nat.succ_sub_succ]; exact ih

private theorem nTwoMul (n : Nat) : 2 * n = n + n := by
  rw [Nat.mul_comm 2 n, Nat.mul_add n 1 1, Nat.mul_one]

def b2n : Bool -> Nat
  | false => 0
  | true => 1

def lenL {α : Type} : List α -> Nat
  | [] => 0
  | _ :: xs => lenL xs + 1

def appL {α : Type} : List α -> List α -> List α
  | [], ys => ys
  | x :: xs, ys => x :: appL xs ys

def mapL {α β : Type} (f : α -> β) : List α -> List β
  | [] => []
  | x :: xs => f x :: mapL f xs

def popNat : List Bool -> Nat
  | [] => 0
  | b :: bs => popNat bs + b2n b

def valMSB : List Bool -> Nat
  | [] => 0
  | b :: rest => cond b (2 ^ lenL rest) 0 + valMSB rest

def carryOutMSB : List Bool -> List Bool -> Bool
  | [], _ => false
  | _ :: _, [] => false
  | v :: vs, w :: ws =>
      let c := carryOutMSB vs ws
      (v && w) || (c && xor v w)

def modAddMSB : List Bool -> List Bool -> List Bool
  | [], _ => []
  | _ :: _, [] => []
  | v :: vs, w :: ws =>
      let c := carryOutMSB vs ws
      xor (xor v w) c :: modAddMSB vs ws

def sqDiffNat (a b : Nat) : Nat :=
  (a - b) * (a - b) + (b - a) * (b - a)

private theorem sqDiffNat_shift_both (a b : Nat) :
    sqDiffNat (a + 1) (b + 1) = sqDiffNat a b := by
  unfold sqDiffNat
  rw [Nat.succ_sub_succ a b, Nat.succ_sub_succ b a]

private theorem nat_quad_step (m : Nat) :
    m * m + (m + 2) * (m + 2) = 2 * ((m + 1) * (m + 1)) + 2 := by
  have h2 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
    rw [nAddMul m 2 (m + 2), Nat.mul_add m m 2, Nat.mul_add 2 m 2]
    change (m * m + m * 2) + (2 * m + 4) = m * m + 4 * m + 4
    rw [Nat.mul_comm m 2, Nat.add_assoc (m * m) (2 * m) (2 * m + 4),
        ← Nat.add_assoc (2 * m) (2 * m) 4, ← nAddMul 2 2 m, ← Nat.add_assoc]
  have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    rw [nAddMul m 1 (m + 1), Nat.mul_add m m 1, Nat.mul_one, Nat.one_mul,
        Nat.add_assoc (m * m) m (m + 1), ← Nat.add_assoc m m 1, ← nTwoMul m, ← Nat.add_assoc]
  rw [h2, h1, Nat.mul_add 2 (m * m + 2 * m) 1, Nat.mul_add 2 (m * m) (2 * m),
      ← nMulAssoc 2 2 m, nTwoMul (m * m)]
  change m * m + ((m * m + 4 * m) + 4) = ((m * m + m * m) + 4 * m) + 2 + 2
  rw [← Nat.add_assoc (m * m) (m * m + 4 * m) 4, ← Nat.add_assoc (m * m) (m * m) (4 * m),
      Nat.add_assoc ((m * m + m * m) + 4 * m) 2 2]

theorem sqDiffNat_plus_minus_one : ∀ (a b : Nat),
    sqDiffNat a (b + 1) + sqDiffNat (a + 1) b = 2 * sqDiffNat a b + 2
  | 0, 0 => rfl
  | a + 1, 0 => by
      unfold sqDiffNat
      rw [Nat.succ_sub_succ a 0, Nat.succ_sub_succ 0 a, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero,
          Nat.zero_sub, Nat.zero_mul, Nat.add_zero, Nat.zero_sub, Nat.zero_mul, Nat.add_zero,
          Nat.zero_sub, Nat.zero_mul, Nat.add_zero]
      exact nat_quad_step a
  | 0, b + 1 => by
      unfold sqDiffNat
      rw [Nat.succ_sub_succ 0 b, Nat.succ_sub_succ b 0, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero,
          Nat.zero_sub, Nat.zero_mul, Nat.zero_add, Nat.zero_sub, Nat.zero_mul, Nat.zero_add,
          Nat.zero_sub, Nat.zero_mul, Nat.zero_add]
      change (b + 2) * (b + 2) + b * b = 2 * ((b + 1) * (b + 1)) + 2
      rw [Nat.add_comm ((b + 2) * (b + 2)) (b * b)]
      exact nat_quad_step b
  | a + 1, b + 1 => by
      rw [sqDiffNat_shift_both a (b + 1), sqDiffNat_shift_both (a + 1) b, sqDiffNat_shift_both a b]
      exact sqDiffNat_plus_minus_one a b

private theorem sqDiffNat_msb_pair (a b : Nat) (wd c : Bool) :
    sqDiffNat (a + b2n false) (b + b2n (xor (xor false wd) c)) +
    sqDiffNat (a + b2n true)  (b + b2n (xor (xor true wd) c)) =
      2 * sqDiffNat a b + 2 * b2n (xor wd c) := by
  cases wd <;> cases c
  · change sqDiffNat a b + sqDiffNat (a + 1) (b + 1) = 2 * sqDiffNat a b + 0
    rw [sqDiffNat_shift_both a b, Nat.add_zero, ← nTwoMul (sqDiffNat a b)]
  · change sqDiffNat a (b + 1) + sqDiffNat (a + 1) b = 2 * sqDiffNat a b + 2
    exact sqDiffNat_plus_minus_one a b
  · change sqDiffNat a (b + 1) + sqDiffNat (a + 1) b = 2 * sqDiffNat a b + 2
    exact sqDiffNat_plus_minus_one a b
  · change sqDiffNat a b + sqDiffNat (a + 1) (b + 1) = 2 * sqDiffNat a b + 0
    rw [sqDiffNat_shift_both a b, Nat.add_zero, ← nTwoMul (sqDiffNat a b)]

def allVecs : Nat -> List (List Bool)
  | 0 => [[]]
  | d + 1 => appL (mapL (fun v => false :: v) (allVecs d))
                  (mapL (fun v => true :: v) (allVecs d))

def sumL : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumL xs

private theorem sumL_app : ∀ (xs ys : List Nat), sumL (appL xs ys) = sumL xs + sumL ys
  | [], _ => (Nat.zero_add _).symm
  | x :: xs, ys => by
      change x + sumL (appL xs ys) = (x + sumL xs) + sumL ys
      rw [sumL_app xs ys, Nat.add_assoc]

private theorem mapL_app {α β : Type} (f : α -> β) : ∀ (xs ys : List α),
    mapL f (appL xs ys) = appL (mapL f xs) (mapL f ys)
  | [], _ => rfl
  | x :: xs, ys => congrArg (f x :: ·) (mapL_app f xs ys)

private theorem mapL_mapL {α β γ : Type} (g : β -> γ) (f : α -> β) : ∀ (xs : List α),
    mapL g (mapL f xs) = mapL (fun x => g (f x)) xs
  | [] => rfl
  | x :: xs => congrArg (g (f x) :: ·) (mapL_mapL g f xs)

private theorem mapL_congr {α β : Type} (f g : α -> β) (h : ∀ x, f x = g x) :
    ∀ (xs : List α), mapL f xs = mapL g xs
  | [] => rfl
  | x :: xs => by change f x :: mapL f xs = g x :: mapL g xs; rw [h x, mapL_congr f g h xs]

private theorem lenL_app {α : Type} : ∀ (xs ys : List α), lenL (appL xs ys) = lenL xs + lenL ys
  | [], ys => (Nat.zero_add (lenL ys)).symm
  | _ :: xs, ys => by
      change lenL (appL xs ys) + 1 = (lenL xs + 1) + lenL ys
      rw [lenL_app xs ys, Nat.add_assoc (lenL xs) 1 (lenL ys),
          Nat.add_comm 1 (lenL ys), ← Nat.add_assoc]

private theorem lenL_map {α β : Type} (f : α -> β) : ∀ (xs : List α), lenL (mapL f xs) = lenL xs
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (lenL_map f xs)

theorem allVecs_len : ∀ d : Nat, lenL (allVecs d) = 2 ^ d
  | 0 => rfl
  | d + 1 => by
      change lenL (appL (mapL _ (allVecs d)) (mapL _ (allVecs d))) = 2 ^ (d + 1)
      rw [lenL_app, lenL_map, lenL_map, allVecs_len d, Nat.pow_succ 2 d,
          Nat.mul_comm (2 ^ d) 2, nTwoMul (2 ^ d)]

private theorem sumL_const {α : Type} (k : Nat) : ∀ (xs : List α),
    sumL (mapL (fun _ => k) xs) = lenL xs * k
  | [] => (Nat.zero_mul k).symm
  | _ :: xs => by
      change k + sumL (mapL (fun _ => k) xs) = (lenL xs + 1) * k
      rw [sumL_const k xs, nAddMul (lenL xs) 1 k, Nat.one_mul, Nat.add_comm]

private theorem sumL_pair {α : Type} (f g u z : α -> Nat)
    (h : ∀ x, f x + g x = 2 * u x + 2 * z x) :
    ∀ (xs : List α), sumL (mapL f xs) + sumL (mapL g xs) =
      2 * sumL (mapL u xs) + 2 * sumL (mapL z xs)
  | [] => rfl
  | x :: xs => by
      let sf := sumL (mapL f xs)
      let sg := sumL (mapL g xs)
      change (f x + sf) + (g x + sg) = 2 * (u x + sumL (mapL u xs)) + 2 * (z x + sumL (mapL z xs))
      rw [Nat.add_assoc (f x) sf (g x + sg), ← Nat.add_assoc sf (g x) sg, Nat.add_comm sf (g x),
          Nat.add_assoc (g x) sf sg, ← Nat.add_assoc (f x) (g x) (sf + sg),
          h x, sumL_pair f g u z h xs, Nat.mul_add 2 (u x), Nat.mul_add 2 (z x),
          Nat.add_assoc (2 * u x) (2 * z x) _, ← Nat.add_assoc (2 * z x) (2 * sumL (mapL u xs)) _,
          Nat.add_comm (2 * z x) (2 * sumL (mapL u xs)),
          Nat.add_assoc (2 * sumL (mapL u xs)) (2 * z x) _, ← Nat.add_assoc (2 * u x)]

/-- Theorem 1 (Exact 2^d-Hypercube Overflow Carry Count Equals Unsigned Value valMSB w). -/
theorem hypercubeCarryCount_eq_valMSB : ∀ (w : List Bool),
    sumL (mapL (fun v => b2n (carryOutMSB v w)) (allVecs (lenL w))) = valMSB w
  | [] => rfl
  | wd :: wlow => by
      change sumL (mapL (fun v => b2n (carryOutMSB v (wd :: wlow)))
               (appL (mapL (fun v => false :: v) (allVecs (lenL wlow)))
                     (mapL (fun v => true :: v) (allVecs (lenL wlow))))) = valMSB (wd :: wlow)
      rw [mapL_app, sumL_app, mapL_mapL, mapL_mapL]
      cases wd with
      | false =>
          have h0 : mapL (fun x => b2n (carryOutMSB (false :: x) (false :: wlow))) (allVecs (lenL wlow)) =
                    mapL (fun _ => 0) (allVecs (lenL wlow)) :=
            mapL_congr _ _ (fun x => by
              change b2n ((false && false) || (carryOutMSB x wlow && xor false false)) = 0
              cases carryOutMSB x wlow <;> rfl) _
          have h1 : mapL (fun x => b2n (carryOutMSB (true :: x) (false :: wlow))) (allVecs (lenL wlow)) =
                    mapL (fun x => b2n (carryOutMSB x wlow)) (allVecs (lenL wlow)) :=
            mapL_congr _ _ (fun x => by
              change b2n ((true && false) || (carryOutMSB x wlow && xor true false)) = b2n (carryOutMSB x wlow)
              cases carryOutMSB x wlow <;> rfl) _
          rw [h0, h1, sumL_const 0, Nat.mul_zero, Nat.zero_add, hypercubeCarryCount_eq_valMSB wlow]
          exact (Nat.zero_add (valMSB wlow)).symm
      | true =>
          have h0 : mapL (fun x => b2n (carryOutMSB (false :: x) (true :: wlow))) (allVecs (lenL wlow)) =
                    mapL (fun x => b2n (carryOutMSB x wlow)) (allVecs (lenL wlow)) :=
            mapL_congr _ _ (fun x => by
              change b2n ((false && true) || (carryOutMSB x wlow && xor false true)) = b2n (carryOutMSB x wlow)
              cases carryOutMSB x wlow <;> rfl) _
          have h1 : mapL (fun x => b2n (carryOutMSB (true :: x) (true :: wlow))) (allVecs (lenL wlow)) =
                    mapL (fun _ => 1) (allVecs (lenL wlow)) :=
            mapL_congr _ _ (fun x => by
              change b2n ((true && true) || (carryOutMSB x wlow && xor true true)) = 1
              cases carryOutMSB x wlow <;> rfl) _
          rw [h0, h1, sumL_const 1, Nat.mul_one, allVecs_len, hypercubeCarryCount_eq_valMSB wlow]
          exact Nat.add_comm (valMSB wlow) (2 ^ lenL wlow)

private theorem sumL_complement_carry (wlow : List Bool) :
    sumL (mapL (fun v => b2n (xor true (carryOutMSB v wlow))) (allVecs (lenL wlow))) =
      2 ^ lenL wlow - valMSB wlow := by
  have hpart : ∀ (vs : List (List Bool)),
      sumL (mapL (fun v => b2n (xor true (carryOutMSB v wlow))) vs) +
      sumL (mapL (fun v => b2n (carryOutMSB v wlow)) vs) = lenL vs := by
    intro vs; induction vs with
    | nil => rfl
    | cons v rest ih =>
        let a := b2n (xor true (carryOutMSB v wlow))
        let b := b2n (carryOutMSB v wlow)
        have hab : a + b = 1 := by dsimp [a, b]; cases carryOutMSB v wlow <;> rfl
        let s1 := sumL (mapL (fun x => b2n (xor true (carryOutMSB x wlow))) rest)
        let s2 := sumL (mapL (fun x => b2n (carryOutMSB x wlow)) rest)
        change (a + s1) + (b + s2) = lenL rest + 1
        rw [Nat.add_assoc a s1 (b + s2), ← Nat.add_assoc s1 b s2, Nat.add_comm s1 b,
            Nat.add_assoc b s1 s2, ← Nat.add_assoc a b (s1 + s2), hab, ih, Nat.add_comm 1]
  have hp := hpart (allVecs (lenL wlow))
  rw [allVecs_len, hypercubeCarryCount_eq_valMSB wlow] at hp
  rw [← hp, nAddSubCancel]

def hypercubePopDiffSqSum (w : List Bool) : Nat :=
  sumL (mapL (fun v => sqDiffNat (popNat v) (popNat (modAddMSB v w))) (allVecs (lenL w)))

def momentRecMSB : List Bool -> Nat
  | [] => 0
  | wd :: wlow =>
      2 * momentRecMSB wlow + 2 * cond wd (2 ^ lenL wlow - valMSB wlow) (valMSB wlow)

/-- Theorem 2 (Exact 2^d-Hypercube MSB Peeling Recurrence for Modular Popcount Variance). -/
theorem hypercubePopDiffSqSum_eq_momentRecMSB : ∀ (w : List Bool),
    hypercubePopDiffSqSum w = momentRecMSB w
  | [] => rfl
  | wd :: wlow => by
      unfold hypercubePopDiffSqSum
      change sumL (mapL _ (appL (mapL (fun v => false :: v) (allVecs (lenL wlow)))
                                (mapL (fun v => true :: v) (allVecs (lenL wlow))))) =
             momentRecMSB (wd :: wlow)
      rw [mapL_app, sumL_app, mapL_mapL, mapL_mapL]
      let f := fun v => sqDiffNat (popNat v + b2n false) (popNat (modAddMSB v wlow) + b2n (xor (xor false wd) (carryOutMSB v wlow)))
      let g := fun v => sqDiffNat (popNat v + b2n true)  (popNat (modAddMSB v wlow) + b2n (xor (xor true wd) (carryOutMSB v wlow)))
      let u := fun v => sqDiffNat (popNat v) (popNat (modAddMSB v wlow))
      let z := fun v => b2n (xor wd (carryOutMSB v wlow))
      change sumL (mapL f (allVecs (lenL wlow))) + sumL (mapL g (allVecs (lenL wlow))) = momentRecMSB (wd :: wlow)
      rw [sumL_pair f g u z (fun v => sqDiffNat_msb_pair (popNat v) (popNat (modAddMSB v wlow)) wd (carryOutMSB v wlow))]
      have ih := hypercubePopDiffSqSum_eq_momentRecMSB wlow
      unfold hypercubePopDiffSqSum at ih
      change 2 * sumL (mapL u (allVecs (lenL wlow))) + 2 * sumL (mapL z (allVecs (lenL wlow))) = _
      rw [ih]
      cases wd with
      | false =>
          have hz : mapL z (allVecs (lenL wlow)) = mapL (fun v => b2n (carryOutMSB v wlow)) (allVecs (lenL wlow)) :=
            mapL_congr _ _ (fun v => by dsimp [z]; cases carryOutMSB v wlow <;> rfl) _
          rw [hz, hypercubeCarryCount_eq_valMSB wlow]; rfl
      | true =>
          rw [sumL_complement_carry wlow]; rfl

end HypercubeCarryAndPopcountRecurrence
end PaperLXI
