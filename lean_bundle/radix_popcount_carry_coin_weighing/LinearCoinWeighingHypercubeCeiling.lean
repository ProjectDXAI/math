/-
Paper LXI Standalone Leaf 2: Universal Linear {0, 1} Coin-Weighing Hypercube
Variance Identity and Exact d * 2^d Ceiling.

Zero explicit imports (Lean 4.37.1 Init prelude only), zero sorry, zero axiom,
literal [] axiom footprint across all 5 checkers.
-/

namespace PaperLXI
namespace LinearCoinWeighingHypercubeCeiling

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nMulAssoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
      change (a * b) * c + a * b = a * (b * c + b)
      rw [nMulAssoc a b c, Nat.mul_add]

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

def dotMSB : List Bool -> List Bool -> Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | v :: vs, w :: ws => dotMSB vs ws + b2n (v && w)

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

private theorem sqDiffNat_plus_minus_one : ∀ (a b : Nat),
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

def allVecs : Nat -> List (List Bool)
  | 0 => [[]]
  | d + 1 => appL (mapL (fun v => false :: v) (allVecs d))
                  (mapL (fun v => true :: v) (allVecs d))

def sumL : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumL xs

private theorem sumL_app : ∀ (xs ys : List Nat), sumL (appL xs ys) = sumL xs + sumL ys
  | [], _ => (Nat.zero_add _).symm
  | x :: xs, ys => by change x + sumL (appL xs ys) = (x + sumL xs) + sumL ys; rw [sumL_app xs ys, Nat.add_assoc]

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

private theorem allVecs_len : ∀ d : Nat, lenL (allVecs d) = 2 ^ d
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
          h x, sumL_pair f g u z h xs, Nat.mul_add 2 (u x), Nat.mul_add 2 (z x)]
      let A := 2 * u x
      let B := 2 * z x
      let C := 2 * sumL (mapL u xs)
      let D := 2 * sumL (mapL z xs)
      change (A + B) + (C + D) = (A + C) + (B + D)
      rw [Nat.add_assoc A B (C + D), ← Nat.add_assoc B C D, Nat.add_comm B C,
          Nat.add_assoc C B D, ← Nat.add_assoc A C (B + D)]

def hypercubeLinearVarSum (w : List Bool) : Nat :=
  sumL (mapL (fun v => sqDiffNat (2 * dotMSB v w) (popNat w)) (allVecs (lenL w)))

/-- Theorem 1 (Exact Linear {0, 1} Coin-Weighing Hypercube Variance Identity). -/
theorem hypercubeLinearVarSum_exact : ∀ (w : List Bool),
    hypercubeLinearVarSum w = popNat w * 2 ^ lenL w
  | [] => rfl
  | wd :: wlow => by
      unfold hypercubeLinearVarSum
      change sumL (mapL _ (appL (mapL (fun v => false :: v) (allVecs (lenL wlow)))
                                (mapL (fun v => true :: v) (allVecs (lenL wlow))))) =
             popNat (wd :: wlow) * 2 ^ (lenL wlow + 1)
      rw [mapL_app, sumL_app, mapL_mapL, mapL_mapL, Nat.pow_succ 2 (lenL wlow)]
      have ih := hypercubeLinearVarSum_exact wlow
      unfold hypercubeLinearVarSum at ih
      cases wd with
      | false =>
          have hf : mapL (fun x => sqDiffNat (2 * dotMSB (false :: x) (false :: wlow)) (popNat (false :: wlow))) (allVecs (lenL wlow)) =
                    mapL (fun x => sqDiffNat (2 * dotMSB x wlow) (popNat wlow)) (allVecs (lenL wlow)) :=
            mapL_congr _ _ (fun x => by
              change sqDiffNat (2 * (dotMSB x wlow + 0)) (popNat wlow + 0) = _
              rw [Nat.add_zero, Nat.add_zero]) _
          have ht : mapL (fun x => sqDiffNat (2 * dotMSB (true :: x) (false :: wlow)) (popNat (false :: wlow))) (allVecs (lenL wlow)) =
                    mapL (fun x => sqDiffNat (2 * dotMSB x wlow) (popNat wlow)) (allVecs (lenL wlow)) :=
            mapL_congr _ _ (fun x => by
              change sqDiffNat (2 * (dotMSB x wlow + 0)) (popNat wlow + 0) = _
              rw [Nat.add_zero, Nat.add_zero]) _
          rw [hf, ht, ih, ← nTwoMul (popNat wlow * 2 ^ lenL wlow), Nat.mul_comm 2 _, nMulAssoc]
          change popNat wlow * (2 ^ lenL wlow * 2) = (popNat wlow + 0) * (2 ^ lenL wlow * 2)
          rw [Nat.add_zero]
      | true =>
          let f := fun x => sqDiffNat (2 * (dotMSB x wlow + 0)) (popNat wlow + 1)
          let g := fun x => sqDiffNat (2 * (dotMSB x wlow + 1)) (popNat wlow + 1)
          let u := fun x => sqDiffNat (2 * dotMSB x wlow) (popNat wlow)
          let z := fun (_ : List Bool) => 1
          change sumL (mapL f (allVecs (lenL wlow))) + sumL (mapL g (allVecs (lenL wlow))) =
                 (popNat wlow + 1) * (2 ^ lenL wlow * 2)
          have hstep : ∀ x, f x + g x = 2 * u x + 2 * z x := by
            intro x; dsimp [f, g, u, z]
            rw [Nat.add_zero, Nat.mul_add 2 (dotMSB x wlow) 1, Nat.mul_one]
            have h2 : 2 * dotMSB x wlow + 2 = (2 * dotMSB x wlow + 1) + 1 := rfl
            rw [h2, sqDiffNat_shift_both (2 * dotMSB x wlow + 1) (popNat wlow)]
            exact sqDiffNat_plus_minus_one (2 * dotMSB x wlow) (popNat wlow)
          rw [sumL_pair f g u z hstep, ih, sumL_const 1, Nat.mul_one, allVecs_len,
              nAddMul (popNat wlow) 1 (2 ^ lenL wlow * 2), Nat.one_mul,
              Nat.mul_comm 2 (popNat wlow * 2 ^ lenL wlow), nMulAssoc, Nat.mul_comm 2 (2 ^ lenL wlow)]

private theorem popNat_le_len : ∀ (w : List Bool), popNat w <= lenL w
  | [] => Nat.le_refl 0
  | b :: bs => by
      have ih := popNat_le_len bs
      cases b with
      | false =>
          change popNat bs + 0 <= lenL bs + 1
          rw [Nat.add_zero]; exact Nat.le_trans ih (Nat.le_succ _)
      | true => exact Nat.succ_le_succ ih

/-- Theorem 2 (Universal Linear {0, 1} Coin-Weighing Variance Ceiling <= d * 2^d). -/
theorem linear_coin_weighing_variance_ceiling (w : List Bool) :
    hypercubeLinearVarSum w <= lenL w * 2 ^ lenL w := by
  rw [hypercubeLinearVarSum_exact]
  exact Nat.mul_le_mul_right (2 ^ lenL w) (popNat_le_len w)

end LinearCoinWeighingHypercubeCeiling
end PaperLXI
