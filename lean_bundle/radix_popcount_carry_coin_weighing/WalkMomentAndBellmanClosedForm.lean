/-
Paper LXI Standalone Leaf 3: Equivalence of MSB Hypercube Recurrence and LSB
Bellman Prefix Walk, Plus Exact Parity Closed Forms for B_d.

Zero explicit imports (Lean 4.37.1 Init prelude only), zero sorry, zero axiom,
literal [] axiom footprint across all 5 checkers.
-/

namespace PaperLXI
namespace WalkMomentAndBellmanClosedForm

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

private theorem nAddSubCancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => exact Nat.sub_zero a
  | succ k ih => rw [← Nat.add_assoc, Nat.succ_sub_succ]; exact ih

private theorem nTwoMul (n : Nat) : 2 * n = n + n := by
  rw [Nat.mul_comm 2 n, Nat.mul_add n 1 1, Nat.mul_one]

def lenL {α : Type} : List α -> Nat
  | [] => 0
  | _ :: xs => lenL xs + 1

def appL {α : Type} : List α -> List α -> List α
  | [], ys => ys
  | x :: xs, ys => x :: appL xs ys

def revL {α : Type} : List α -> List α
  | [] => []
  | x :: xs => appL (revL xs) [x]

def valMSB : List Bool -> Nat
  | [] => 0
  | b :: rest => cond b (2 ^ lenL rest) 0 + valMSB rest

def momentRecMSB : List Bool -> Nat
  | [] => 0
  | wd :: wlow =>
      2 * momentRecMSB wlow + 2 * cond wd (2 ^ lenL wlow - valMSB wlow) (valMSB wlow)

def walkMoment : List Bool -> Nat -> Nat -> Nat
  | [], _, _ => 0
  | b :: rest, P, S =>
      2 ^ (lenL rest + 1) * cond b (S - P) P +
        walkMoment rest (P + cond b S 0) (2 * S)

def valScaled : List Bool -> Nat -> Nat -> Nat
  | [], P, _ => P
  | b :: rest, P, S => valScaled rest (P + cond b S 0) (2 * S)

private theorem lenL_app {α : Type} : ∀ (xs ys : List α), lenL (appL xs ys) = lenL xs + lenL ys
  | [], ys => (Nat.zero_add (lenL ys)).symm
  | _ :: xs, ys => by
      change lenL (appL xs ys) + 1 = (lenL xs + 1) + lenL ys
      rw [lenL_app xs ys, Nat.add_assoc (lenL xs) 1 (lenL ys),
          Nat.add_comm 1 (lenL ys), ← Nat.add_assoc]

private theorem lenL_rev {α : Type} : ∀ (xs : List α), lenL (revL xs) = lenL xs
  | [] => rfl
  | x :: xs => by change lenL (appL (revL xs) [x]) = lenL xs + 1; rw [lenL_app, lenL_rev xs]; rfl

private theorem valScaled_snoc : ∀ (ws : List Bool) (P S : Nat) (wd : Bool),
    valScaled (appL ws [wd]) P S = valScaled ws P S + cond wd (2 ^ lenL ws * S) 0
  | [], P, S, wd => by
      cases wd with
      | false => rfl
      | true => change P + S = P + 1 * S; rw [Nat.one_mul]
  | b :: rest, P, S, wd => by
      let P' := P + cond b S 0
      change valScaled (appL rest [wd]) P' (2 * S) =
             valScaled rest P' (2 * S) + cond wd (2 ^ (lenL rest + 1) * S) 0
      rw [valScaled_snoc rest P' (2 * S) wd, Nat.pow_succ 2 (lenL rest), nMulAssoc (2 ^ lenL rest) 2 S]

private theorem valScaled_rev_eq_valMSB : ∀ (w : List Bool), valScaled (revL w) 0 1 = valMSB w
  | [] => rfl
  | wd :: wlow => by
      change valScaled (appL (revL wlow) [wd]) 0 1 = cond wd (2 ^ lenL wlow) 0 + valMSB wlow
      rw [valScaled_snoc, valScaled_rev_eq_valMSB wlow, lenL_rev, Nat.add_comm]
      cases wd with
      | false => rfl
      | true => rw [Nat.mul_one]

private theorem walkMoment_snoc : ∀ (ws : List Bool) (P S : Nat) (wd : Bool),
    walkMoment (appL ws [wd]) P S =
      2 * walkMoment ws P S +
        2 * cond wd (2 ^ lenL ws * S - valScaled ws P S) (valScaled ws P S)
  | [], P, S, wd => by
      cases wd with
      | false => change 2 * P + 0 = 2 * 0 + 2 * P; rw [Nat.add_zero, Nat.mul_zero, Nat.zero_add]
      | true => change 2 * (S - P) + 0 = 2 * 0 + 2 * (1 * S - P); rw [Nat.add_zero, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
  | b :: rest, P, S, wd => by
      let P' := P + cond b S 0
      let X := cond b (S - P) P
      let n := lenL rest
      have hlen : lenL (appL rest [wd]) = n + 1 := lenL_app rest [wd]
      change 2 ^ (lenL (appL rest [wd]) + 1) * X + walkMoment (appL rest [wd]) P' (2 * S) =
             2 * (2 ^ (n + 1) * X + walkMoment rest P' (2 * S)) +
             2 * cond wd (2 ^ (n + 1) * S - valScaled rest P' (2 * S)) (valScaled rest P' (2 * S))
      have hpow : 2 ^ ((n + 1) + 1) * X = 2 * (2 ^ (n + 1) * X) := by
        rw [Nat.pow_succ 2 (n + 1), Nat.mul_comm (2 ^ (n + 1)) 2, nMulAssoc 2 (2 ^ (n + 1)) X]
      have hpowS : 2 ^ n * (2 * S) = 2 ^ (n + 1) * S := by
        rw [Nat.pow_succ 2 n, nMulAssoc (2 ^ n) 2 S]
      rw [hlen, walkMoment_snoc rest P' (2 * S) wd, hpow, hpowS,
          Nat.mul_add 2 (2 ^ (n + 1) * X) (walkMoment rest P' (2 * S)), Nat.add_assoc]

/-- Theorem 1 (Exact Equivalence of MSB Recurrence and LSB Prefix Bellman Walk). -/
theorem momentRecMSB_eq_walkMoment : ∀ (w : List Bool),
    momentRecMSB w = walkMoment (revL w) 0 1
  | [] => rfl
  | wd :: wlow => by
      change 2 * momentRecMSB wlow + 2 * cond wd (2 ^ lenL wlow - valMSB wlow) (valMSB wlow) =
             walkMoment (appL (revL wlow) [wd]) 0 1
      rw [walkMoment_snoc, ← momentRecMSB_eq_walkMoment wlow, valScaled_rev_eq_valMSB wlow,
          lenL_rev, Nat.mul_one]

def bellmanG : Nat -> Nat
  | 0 => 0
  | n + 1 => 3 * 2 ^ (n + 1) - bellmanG n

def bellmanB : Nat -> Nat
  | 0 => 0
  | n + 1 => 2 * bellmanB n + 3 * bellmanG (n + 1)

private theorem bellmanG_le : ∀ n : Nat, bellmanG n <= 3 * 2 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => Nat.sub_le (3 * 2 ^ (n + 1)) (bellmanG n)

private theorem bellmanG_sum (n : Nat) : bellmanG (n + 1) + bellmanG n = 3 * 2 ^ (n + 1) := by
  change (3 * 2 ^ (n + 1) - bellmanG n) + bellmanG n = 3 * 2 ^ (n + 1)
  have hle : bellmanG n <= 3 * 2 ^ (n + 1) := by
    rw [Nat.pow_succ 2 n, ← nMulAssoc 3 (2 ^ n) 2, Nat.mul_comm (3 * 2 ^ n) 2, nTwoMul]
    exact Nat.le_trans (bellmanG_le n) (Nat.le_add_right _ _)
  exact nSubAddCancel hle

private theorem bellmanG_even_odd : ∀ m : Nat,
    bellmanG (2 * m) + 2 = 2 ^ (2 * m + 1) ∧
    bellmanG (2 * m + 1) = 2 ^ (2 * m + 2) + 2
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
      have ⟨_, ho⟩ := bellmanG_even_odd m
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by rw [Nat.mul_add 2 m 1, Nat.mul_one]
      rw [h2m2]
      have hs1 := bellmanG_sum (2 * m + 1)
      have h3mul : ∀ X : Nat, 3 * X = 2 * X + X := fun X => by
        rw [Nat.mul_comm 3 X, Nat.mul_add X 2 1, Nat.mul_one, Nat.mul_comm X 2]
      have hge : bellmanG (2 * m + 2) + 2 = 2 ^ (2 * m + 3) := by
        have h3 : 3 * 2 ^ (2 * m + 2) = 2 ^ (2 * m + 3) + 2 ^ (2 * m + 2) := by
          rw [h3mul (2 ^ (2 * m + 2)), Nat.pow_succ 2 (2 * m + 2), Nat.mul_comm (2 ^ (2 * m + 2)) 2]
        have h4 : (bellmanG (2 * m + 2) + 2) + 2 ^ (2 * m + 2) =
                  2 ^ (2 * m + 3) + 2 ^ (2 * m + 2) := by
          rw [Nat.add_assoc, Nat.add_comm 2 (2 ^ (2 * m + 2)), ← ho, hs1, h3]
        have h5 := congrArg (fun z => z - 2 ^ (2 * m + 2)) h4
        rw [nAddSubCancel, nAddSubCancel] at h5; exact h5
      refine ⟨hge, ?_⟩
      have hs2 := bellmanG_sum (2 * m + 2)
      have h3' : 3 * 2 ^ (2 * m + 3) + 2 = (2 ^ (2 * m + 4) + 2) + 2 ^ (2 * m + 3) := by
        rw [h3mul (2 ^ (2 * m + 3)), Nat.pow_succ 2 (2 * m + 3), Nat.mul_comm (2 ^ (2 * m + 3)) 2,
            Nat.add_assoc (2 * 2 ^ (2 * m + 3)) (2 ^ (2 * m + 3)) 2,
            Nat.add_comm (2 ^ (2 * m + 3)) 2, ← Nat.add_assoc]
      have h4' : bellmanG (2 * m + 3) + 2 ^ (2 * m + 3) =
                 (2 ^ (2 * m + 4) + 2) + 2 ^ (2 * m + 3) := by
        rw [← hge, ← Nat.add_assoc, hs2, h3', hge]
      have h5' := congrArg (fun z => z - 2 ^ (2 * m + 3)) h4'
      rw [nAddSubCancel, nAddSubCancel] at h5'; exact h5'

/-- Theorem 2 (Exact Closed Form B_d = (6 d + 2) 2^d - 2 (-1)^d Across Even and Odd d). -/
theorem bellmanB_even_odd : ∀ m : Nat,
    bellmanB (2 * m) + 2 = (6 * (2 * m) + 2) * 2 ^ (2 * m) ∧
    bellmanB (2 * m + 1) = (6 * (2 * m + 1) + 2) * 2 ^ (2 * m + 1) + 2
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
      have ⟨_, bo⟩ := bellmanB_even_odd m
      have ⟨ge, go⟩ := bellmanG_even_odd (m + 1)
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by rw [Nat.mul_add 2 m 1, Nat.mul_one]
      rw [h2m2] at ge go ⊢
      have hge3 : 3 * bellmanG (2 * m + 2) + 6 = 6 * 2 ^ (2 * m + 2) := by
        have h := congrArg (fun z => 3 * z) ge
        rw [Nat.mul_add 3 _ 2, Nat.pow_succ 2 (2 * m + 2), ← nMulAssoc 3 (2 ^ (2 * m + 2)) 2,
            Nat.mul_comm (3 * 2 ^ (2 * m + 2)) 2, ← nMulAssoc 2 3] at h; exact h
      have hbe2 : bellmanB (2 * m + 2) + 2 = (6 * (2 * m + 2) + 2) * 2 ^ (2 * m + 2) := by
        change (2 * bellmanB (2 * m + 1) + 3 * bellmanG (2 * m + 2)) + 2 = _
        rw [bo, Nat.mul_add 2 _ 2, Nat.add_assoc (2 * _) 4 _, Nat.add_comm 4 _,
            ← Nat.add_assoc, Nat.add_assoc _ (3 * bellmanG (2 * m + 2)) 6, hge3,
            Nat.mul_comm 2 (_ * 2 ^ (2 * m + 1)), nMulAssoc _ (2 ^ (2 * m + 1)) 2,
            ← Nat.pow_succ 2 (2 * m + 1), ← nAddMul _ 6 (2 ^ (2 * m + 2))]
        have hcoef : (6 * (2 * m + 1) + 2) + 6 = 6 * (2 * m + 2) + 2 := by
          rw [Nat.mul_add 6 (2 * m + 1) 1, Nat.mul_one,
              Nat.add_assoc (6 * (2 * m + 1)) 2 6, Nat.add_comm 2 6, ← Nat.add_assoc]
        rw [hcoef]
      refine ⟨hbe2, ?_⟩
      change 2 * bellmanB (2 * m + 2) + 3 * bellmanG (2 * m + 3) =
             (6 * (2 * m + 3) + 2) * 2 ^ (2 * m + 3) + 2
      rw [go, Nat.mul_add 3 (2 ^ (2 * m + 4)) 2]
      have h2b : 2 * bellmanB (2 * m + 2) + 4 = 2 * ((6 * (2 * m + 2) + 2) * 2 ^ (2 * m + 2)) := by
        rw [← hbe2, Nat.mul_add 2 _ 2]
      have hsplit6 : 6 = 4 + 2 := rfl
      rw [hsplit6, ← Nat.add_assoc (3 * 2 ^ (2 * m + 4)) 4 2,
          ← Nat.add_assoc (2 * bellmanB (2 * m + 2)) (3 * 2 ^ (2 * m + 4) + 4) 2,
          Nat.add_comm (3 * 2 ^ (2 * m + 4)) 4,
          ← Nat.add_assoc (2 * bellmanB (2 * m + 2)) 4 (3 * 2 ^ (2 * m + 4)), h2b,
          Nat.mul_comm 2 (_ * 2 ^ (2 * m + 2)), nMulAssoc _ (2 ^ (2 * m + 2)) 2,
          ← Nat.pow_succ 2 (2 * m + 2), Nat.pow_succ 2 (2 * m + 3),
          ← nMulAssoc 3 (2 ^ (2 * m + 3)) 2, Nat.mul_comm (3 * 2 ^ (2 * m + 3)) 2,
          ← nMulAssoc 2 3 (2 ^ (2 * m + 3)), ← nAddMul _ 6 (2 ^ (2 * m + 3))]
      have hcoef2 : (6 * (2 * m + 2) + 2) + 6 = 6 * (2 * m + 3) + 2 := by
        rw [Nat.mul_add 6 (2 * m + 2) 1, Nat.mul_one,
            Nat.add_assoc (6 * (2 * m + 2)) 2 6, Nat.add_comm 2 6, ← Nat.add_assoc]
      rw [hcoef2]

end WalkMomentAndBellmanClosedForm
end PaperLXI
