/-
  Paper XXV Leaf 2: ResonanceWhitneyRanks2And3.lean
  Zero-import, literal empty-axiom ([]) Lean 4.37.1 formalization of:
    1. Exact all-dimension rank-2 primitive Plucker-height Whitney expansion
       W_{2,1}(n) = S(n+1, 3) + 3 * S(n+1, 4), its universal exponential
       closed form 2 * W_{2,1}(n) + 2 * 3^n = 4^n + 2^n for all n >= 0,
       and all 9 saved benchmark evaluations (n = 3..11).
    2. Exact all-dimension rank-3 primitive Plucker-height Whitney expansions
       W_{3,1}(n) and W_{3,2}(n), unrefined consolidation, all 6 saved
       histograms (n = 4..9), and the height-2 dominance crossover at n = 8.
-/

namespace ResonanceWhitney.Ranks2And3

def stirlingS2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirlingS2 n (k + 1) + stirlingS2 n k

def powNat (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => powNat a n * a

/-- Rank-2 primitive Plucker-height Whitney number W_{2,1}(n) = S(n+1, 3) + 3 * S(n+1, 4). -/
def whitney2_h1 (n : Nat) : Nat :=
  stirlingS2 (n + 1) 3 + 3 * stirlingS2 (n + 1) 4

/-- Rank-3 height-1 Whitney number W_{3,1}(n) = S_4 + 19 S_5 + 135 S_6 + 360 S_7. -/
def whitney3_h1 (n : Nat) : Nat :=
  stirlingS2 (n + 1) 4 +
  19 * stirlingS2 (n + 1) 5 +
  135 * stirlingS2 (n + 1) 6 +
  360 * stirlingS2 (n + 1) 7

/-- Rank-3 height-2 Whitney number W_{3,2}(n) = 16 S_5 + 120 S_6 + 480 S_7 + 840 S_8. -/
def whitney3_h2 (n : Nat) : Nat :=
  16 * stirlingS2 (n + 1) 5 +
  120 * stirlingS2 (n + 1) 6 +
  480 * stirlingS2 (n + 1) 7 +
  840 * stirlingS2 (n + 1) 8

/-- Unrefined rank-3 Whitney number W_3(n) = W_{3,1}(n) + W_{3,2}(n). -/
def whitney3_total (n : Nat) : Nat :=
  whitney3_h1 n + whitney3_h2 n

private theorem add_swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c]
  rw [Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ _ ih => change a * b * _ + a * b = a * (b * _ + b); rw [Nat.left_distrib, ih]

private theorem add_right_cancel_p : ∀ {a b c : Nat}, a + c = b + c → a = b
  | _, _, 0, h => by rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | _, _, _ + 1, h => add_right_cancel_p (Nat.succ.inj h)

/-- Exact unrefined rank-3 Stirling expansion consolidating W_{3,1}(n) + W_{3,2}(n). -/
theorem whitney3_total_stirling_consolidation (n : Nat) :
    whitney3_total n =
      stirlingS2 (n + 1) 4 +
      35 * stirlingS2 (n + 1) 5 +
      255 * stirlingS2 (n + 1) 6 +
      840 * stirlingS2 (n + 1) 7 +
      840 * stirlingS2 (n + 1) 8 := by
  unfold whitney3_total whitney3_h1 whitney3_h2
  have hmerge : ∀ a4 a5 a6 a7 b5 b6 b7 b8 : Nat,
      (a4 + a5 + a6 + a7) + (b5 + b6 + b7 + b8) =
      a4 + (a5 + b5) + (a6 + b6) + (a7 + b7) + b8 := by
    intro a4 a5 a6 a7 b5 b6 b7 b8
    rw [← Nat.add_assoc (a4 + a5 + a6 + a7) (b5 + b6 + b7) b8]
    apply congrArg (fun t => t + b8)
    rw [add_swap4 (a4 + a5 + a6) a7 (b5 + b6) b7]
    apply congrArg (fun t => t + (a7 + b7))
    rw [add_swap4 (a4 + a5) a6 b5 b6]
    apply congrArg (fun t => t + (a6 + b6))
    exact Nat.add_assoc a4 a5 b5
  rw [hmerge]
  rw [← right_distrib_p 19 16, ← right_distrib_p 135 120, ← right_distrib_p 360 480]

private theorem stirlingS2_one : ∀ m : Nat, stirlingS2 (m + 1) 1 = 1
  | 0 => rfl
  | m + 1 => by change 1 * stirlingS2 (m + 1) 1 + 0 = 1; rw [stirlingS2_one m, Nat.one_mul]

private theorem stirlingS2_two_id : ∀ m : Nat, stirlingS2 (m + 1) 2 + 1 = powNat 2 m
  | 0 => rfl
  | m + 1 => by
    change (2 * stirlingS2 (m + 1) 2 + stirlingS2 (m + 1) 1) + 1 = powNat 2 m * 2
    rw [stirlingS2_one m, Nat.add_assoc]
    change 2 * stirlingS2 (m + 1) 2 + 2 * 1 = powNat 2 m * 2
    rw [← Nat.left_distrib 2 (stirlingS2 (m + 1) 2) 1, stirlingS2_two_id m, Nat.mul_comm]

private theorem stirlingS2_three_id : ∀ m : Nat,
    2 * stirlingS2 (m + 1) 3 + powNat 2 (m + 1) = powNat 3 m + 1
  | 0 => rfl
  | m + 1 => by
    change 2 * (3 * stirlingS2 (m + 1) 3 + stirlingS2 (m + 1) 2) + powNat 2 (m + 1) * 2 =
           powNat 3 m * 3 + 1
    apply add_right_cancel_p (c := 2)
    rw [Nat.left_distrib 2 (3 * stirlingS2 (m + 1) 3) (stirlingS2 (m + 1) 2)]
    rw [Nat.add_assoc (2 * (3 * stirlingS2 (m + 1) 3) + 2 * stirlingS2 (m + 1) 2) (powNat 2 (m + 1) * 2) 2]
    rw [Nat.add_comm (powNat 2 (m + 1) * 2) 2]
    rw [← Nat.add_assoc (2 * (3 * stirlingS2 (m + 1) 3) + 2 * stirlingS2 (m + 1) 2) 2 (powNat 2 (m + 1) * 2)]
    rw [Nat.add_assoc (2 * (3 * stirlingS2 (m + 1) 3)) (2 * stirlingS2 (m + 1) 2) 2]
    have h2s : 2 * stirlingS2 (m + 1) 2 + 2 = 2 * powNat 2 m := by
      change 2 * stirlingS2 (m + 1) 2 + 2 * 1 = 2 * powNat 2 m
      rw [← Nat.left_distrib 2 (stirlingS2 (m + 1) 2) 1, stirlingS2_two_id m]
    rw [h2s, Nat.add_assoc (2 * (3 * stirlingS2 (m + 1) 3)) (2 * powNat 2 m) (powNat 2 (m + 1) * 2)]
    have h2p : 2 * powNat 2 m + powNat 2 (m + 1) * 2 = 3 * powNat 2 (m + 1) := by
      change 2 * powNat 2 m + (powNat 2 m * 2) * 2 = 3 * (powNat 2 m * 2)
      rw [Nat.mul_comm (powNat 2 m) 2, Nat.mul_comm (2 * powNat 2 m) 2]
      have h1x : 1 * (2 * powNat 2 m) + 2 * (2 * powNat 2 m) = 3 * (2 * powNat 2 m) :=
        (right_distrib_p 1 2 (2 * powNat 2 m)).symm
      rw [Nat.one_mul] at h1x; exact h1x
    rw [h2p]
    have hmul6 : 2 * (3 * stirlingS2 (m + 1) 3) = 3 * (2 * stirlingS2 (m + 1) 3) := by
      rw [← mul_assoc_p, ← mul_assoc_p]
    rw [hmul6, ← Nat.left_distrib 3, stirlingS2_three_id m, Nat.left_distrib 3, Nat.mul_comm 3 (powNat 3 m)]

/-- Universal exponential closed form for W_{2,1}(n) = (4^n - 2 * 3^n + 2^n) / 2 for ALL n >= 0:
    2 * W_{2,1}(n) + 2 * 3^n = 4^n + 2^n. -/
theorem whitney2_universal_exponential_closed_form : ∀ n : Nat,
    2 * whitney2_h1 n + 2 * powNat 3 n = powNat 4 n + powNat 2 n
  | 0 => rfl
  | n + 1 => by
    let S2 := stirlingS2 (n + 1) 2
    let S3 := stirlingS2 (n + 1) 3
    let S4 := stirlingS2 (n + 1) 4
    change 2 * ((3 * S3 + S2) + 3 * (4 * S4 + S3)) + 2 * (powNat 3 n * 3) =
           powNat 4 n * 4 + powNat 2 n * 2
    have hlin : (3 * S3 + S2) + 3 * (4 * S4 + S3) = 4 * whitney2_h1 n + (2 * S3 + S2) := by
      unfold whitney2_h1
      rw [Nat.left_distrib 3 (4 * S4) S3, ← mul_assoc_p 3 4 S4]
      rw [Nat.left_distrib 4 S3 (3 * S4), ← mul_assoc_p 4 3 S4]
      rw [add_swap4 (3 * S3) S2 (12 * S4) (3 * S3), Nat.add_comm S2 (3 * S3)]
      rw [← Nat.add_assoc (3 * S3 + 12 * S4) (3 * S3) S2, Nat.add_comm (3 * S3) (12 * S4)]
      rw [Nat.add_assoc (12 * S4) (3 * S3) (3 * S3), ← right_distrib_p 3 3 S3]
      have h6 : 6 * S3 = 4 * S3 + 2 * S3 := right_distrib_p 4 2 S3
      rw [h6, ← Nat.add_assoc (12 * S4) (4 * S3) (2 * S3), Nat.add_comm (12 * S4) (4 * S3)]
      rw [Nat.add_assoc (4 * S3 + 12 * S4) (2 * S3) S2]
    rw [hlin, Nat.left_distrib 2]
    apply add_right_cancel_p (c := 2 + 2 * powNat 2 (n + 1) + 2 * powNat 3 n)
    have hmul4 : 2 * (4 * whitney2_h1 n) = 4 * (2 * whitney2_h1 n) := by
      rw [← mul_assoc_p, ← mul_assoc_p]
    rw [hmul4]
    have hsub : 2 * (2 * S3 + S2) + (2 + 2 * powNat 2 (n + 1)) =
                2 * powNat 3 n + 2 + 2 * powNat 2 n := by
      rw [← Nat.add_assoc (2 * (2 * S3 + S2)) 2 (2 * powNat 2 (n + 1))]
      rw [Nat.left_distrib 2 (2 * S3) S2, Nat.add_assoc (2 * (2 * S3)) (2 * S2) 2]
      have h2s : 2 * S2 + 2 = 2 * powNat 2 n := by
        change 2 * S2 + 2 * 1 = 2 * powNat 2 n
        rw [← Nat.left_distrib 2 S2 1, stirlingS2_two_id n]
      rw [h2s, Nat.add_assoc (2 * (2 * S3)) (2 * powNat 2 n) (2 * powNat 2 (n + 1))]
      rw [Nat.add_comm (2 * powNat 2 n) (2 * powNat 2 (n + 1))]
      rw [← Nat.add_assoc (2 * (2 * S3)) (2 * powNat 2 (n + 1)) (2 * powNat 2 n)]
      rw [← Nat.left_distrib 2 (2 * S3) (powNat 2 (n + 1)), stirlingS2_three_id n]
      rw [Nat.left_distrib 2 (powNat 3 n) 1]
    have ih4 := congrArg (fun t => 4 * t) (whitney2_universal_exponential_closed_form n)
    rw [Nat.left_distrib 4 (2 * whitney2_h1 n), Nat.left_distrib 4 (powNat 4 n)] at ih4
    have h6_3 : 2 * (powNat 3 n * 3) + 2 * powNat 3 n = 4 * (2 * powNat 3 n) := by
      rw [← mul_assoc_p 2 (powNat 3 n) 3, Nat.mul_comm (2 * powNat 3 n) 3]
      have h1 : 3 * (2 * powNat 3 n) + 1 * (2 * powNat 3 n) = 4 * (2 * powNat 3 n) :=
        (right_distrib_p 3 1 (2 * powNat 3 n)).symm
      rw [Nat.one_mul] at h1; exact h1
    have hlhs : (4 * (2 * whitney2_h1 n) + 2 * (2 * S3 + S2) + 2 * (powNat 3 n * 3)) +
                (2 + 2 * powNat 2 (n + 1) + 2 * powNat 3 n) =
                (4 * (2 * whitney2_h1 n) + 4 * (2 * powNat 3 n)) +
                (2 * (2 * S3 + S2) + (2 + 2 * powNat 2 (n + 1))) := by
      rw [add_swap4 (4 * (2 * whitney2_h1 n) + 2 * (2 * S3 + S2)) (2 * (powNat 3 n * 3))
                    (2 + 2 * powNat 2 (n + 1)) (2 * powNat 3 n)]
      rw [h6_3]
      rw [Nat.add_assoc (4 * (2 * whitney2_h1 n)) (2 * (2 * S3 + S2)) (2 + 2 * powNat 2 (n + 1))]
      rw [Nat.add_assoc (4 * (2 * whitney2_h1 n)) (2 * (2 * S3 + S2) + (2 + 2 * powNat 2 (n + 1))) (4 * (2 * powNat 3 n))]
      rw [Nat.add_comm (2 * (2 * S3 + S2) + (2 + 2 * powNat 2 (n + 1))) (4 * (2 * powNat 3 n))]
      rw [← Nat.add_assoc (4 * (2 * whitney2_h1 n)) (4 * (2 * powNat 3 n))]
    rw [hlhs, ih4, hsub]
    rw [Nat.mul_comm 4 (powNat 4 n)]
    have h2n : 4 * powNat 2 n + 2 * powNat 2 n = powNat 2 n * 2 + 2 * powNat 2 (n + 1) := by
      change 4 * powNat 2 n + 2 * powNat 2 n = powNat 2 n * 2 + 2 * (powNat 2 n * 2)
      rw [Nat.mul_comm (powNat 2 n) 2, ← mul_assoc_p 2 2 (powNat 2 n)]
      rw [← right_distrib_p 4 2, ← right_distrib_p 2 4]
    rw [add_swap4 (powNat 4 n * 4) (4 * powNat 2 n) (2 * powNat 3 n + 2) (2 * powNat 2 n)]
    rw [h2n, add_swap4 (powNat 4 n * 4) (2 * powNat 3 n + 2) (powNat 2 n * 2) (2 * powNat 2 (n + 1))]
    apply congrArg (fun t => (powNat 4 n * 4 + powNat 2 n * 2) + t)
    rw [Nat.add_comm (2 * powNat 3 n) 2, Nat.add_assoc 2 (2 * powNat 3 n) (2 * powNat 2 (n + 1))]
    rw [Nat.add_comm (2 * powNat 3 n) (2 * powNat 2 (n + 1)), ← Nat.add_assoc]

/-- Exact match on all 9 saved rank-2 resonance Whitney counts (n = 3..11). -/
theorem whitney2_all_nine_saved_counts :
    whitney2_h1 3 = 9 ∧ whitney2_h1 4 = 55 ∧ whitney2_h1 5 = 285 ∧
    whitney2_h1 6 = 1351 ∧ whitney2_h1 7 = 6069 ∧ whitney2_h1 8 = 26335 ∧
    whitney2_h1 9 = 111645 ∧ whitney2_h1 10 = 465751 ∧ whitney2_h1 11 = 1921029 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact match on all 6 saved rank-3 height histograms (n = 4..9) and crossover at n = 8. -/
theorem whitney3_all_six_saved_histograms_and_crossover :
    (whitney3_h1 4 = 29 ∧ whitney3_h2 4 = 16) ∧
    (whitney3_h1 5 = 485 ∧ whitney3_h2 5 = 360) ∧
    (whitney3_h1 6 = 6205 ∧ whitney3_h2 6 = 5240) ∧
    (whitney3_h1 7 = 67641 ∧ whitney3_h2 7 = 63000) ∧
    (whitney3_h1 8 = 663369 ∧ whitney3_h2 8 = 680736) ∧
    (whitney3_h1 9 = 6040525 ∧ whitney3_h2 9 = 6872040 ∧ whitney3_total 9 = 12912565) ∧
    (whitney3_h2 3 + 1 = whitney3_h1 3 ∧ whitney3_h2 4 + 13 = whitney3_h1 4 ∧
     whitney3_h2 5 + 125 = whitney3_h1 5 ∧ whitney3_h2 6 + 965 = whitney3_h1 6 ∧
     whitney3_h2 7 + 4641 = whitney3_h1 7 ∧ whitney3_h1 8 + 17367 = whitney3_h2 8) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private def sSum (c1 c2 c3 c4 c5 c6 c7 c8 m : Nat) : Nat :=
  c1 * stirlingS2 m 1 + c2 * stirlingS2 m 2 + c3 * stirlingS2 m 3 + c4 * stirlingS2 m 4 +
  c5 * stirlingS2 m 5 + c6 * stirlingS2 m 6 + c7 * stirlingS2 m 7 + c8 * stirlingS2 m 8

private theorem sSum_step (c1 c2 c3 c4 c5 c6 c7 c8 m : Nat) :
    sSum c1 c2 c3 c4 c5 c6 c7 c8 (m + 2) =
    sSum (c1 + c2) (2 * c2 + c3) (3 * c3 + c4) (4 * c4 + c5)
         (5 * c5 + c6) (6 * c6 + c7) (7 * c7 + c8) (8 * c8) (m + 1) := by
  unfold sSum
  have h1 : stirlingS2 (m + 2) 1 = 1 * stirlingS2 (m + 1) 1 + 0 := rfl
  have h2 : stirlingS2 (m + 2) 2 = 2 * stirlingS2 (m + 1) 2 + stirlingS2 (m + 1) 1 := rfl
  have h3 : stirlingS2 (m + 2) 3 = 3 * stirlingS2 (m + 1) 3 + stirlingS2 (m + 1) 2 := rfl
  have h4 : stirlingS2 (m + 2) 4 = 4 * stirlingS2 (m + 1) 4 + stirlingS2 (m + 1) 3 := rfl
  have h5 : stirlingS2 (m + 2) 5 = 5 * stirlingS2 (m + 1) 5 + stirlingS2 (m + 1) 4 := rfl
  have h6 : stirlingS2 (m + 2) 6 = 6 * stirlingS2 (m + 1) 6 + stirlingS2 (m + 1) 5 := rfl
  have h7 : stirlingS2 (m + 2) 7 = 7 * stirlingS2 (m + 1) 7 + stirlingS2 (m + 1) 6 := rfl
  have h8 : stirlingS2 (m + 2) 8 = 8 * stirlingS2 (m + 1) 8 + stirlingS2 (m + 1) 7 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, Nat.add_zero, Nat.one_mul, Nat.left_distrib c2, Nat.left_distrib c3, Nat.left_distrib c4, Nat.left_distrib c5, Nat.left_distrib c6, Nat.left_distrib c7, Nat.left_distrib c8, ← mul_assoc_p c2 2, Nat.mul_comm c2 2, ← mul_assoc_p c3 3, Nat.mul_comm c3 3, ← mul_assoc_p c4 4, Nat.mul_comm c4 4, ← mul_assoc_p c5 5, Nat.mul_comm c5 5, ← mul_assoc_p c6 6, Nat.mul_comm c6 6, ← mul_assoc_p c7 7, Nat.mul_comm c7 7, ← mul_assoc_p c8 8, Nat.mul_comm c8 8, right_distrib_p c1 c2, right_distrib_p (2 * c2) c3, right_distrib_p (3 * c3) c4, right_distrib_p (4 * c4) c5, right_distrib_p (5 * c5) c6, right_distrib_p (6 * c6) c7, right_distrib_p (7 * c7) c8]
  have sw : ∀ x y z : Nat, x + (y + z) = (x + z) + y := fun x y z => by rw [Nat.add_comm y z, ← Nat.add_assoc]
  rw [sw (c1 * _), Nat.add_assoc _ (2 * c2 * _), sw (2 * c2 * _), ← Nat.add_assoc _ (2 * c2 * _ + _), Nat.add_assoc _ (3 * c3 * _), sw (3 * c3 * _), ← Nat.add_assoc _ (3 * c3 * _ + _), Nat.add_assoc _ (4 * c4 * _), sw (4 * c4 * _), ← Nat.add_assoc _ (4 * c4 * _ + _), Nat.add_assoc _ (5 * c5 * _), sw (5 * c5 * _), ← Nat.add_assoc _ (5 * c5 * _ + _), Nat.add_assoc _ (6 * c6 * _), sw (6 * c6 * _), ← Nat.add_assoc _ (6 * c6 * _ + _), Nat.add_assoc _ (7 * c7 * _), sw (7 * c7 * _), ← Nat.add_assoc _ (7 * c7 * _ + _)]

private theorem sSum_add (a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 m : Nat) :
    sSum a1 a2 a3 a4 a5 a6 a7 a8 m + sSum b1 b2 b3 b4 b5 b6 b7 b8 m =
    sSum (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7) (a8 + b8) m := by
  unfold sSum
  rw [right_distrib_p a1 b1, right_distrib_p a2 b2, right_distrib_p a3 b3, right_distrib_p a4 b4, right_distrib_p a5 b5, right_distrib_p a6 b6, right_distrib_p a7 b7, right_distrib_p a8 b8, add_swap4 _ _ _ (b8 * _), add_swap4 _ _ _ (b7 * _), add_swap4 _ _ _ (b6 * _), add_swap4 _ _ _ (b5 * _), add_swap4 _ _ _ (b4 * _), add_swap4 _ _ _ (b3 * _), add_swap4 (a1 * _) (a2 * _) (b1 * _) (b2 * _)]

private theorem sStep {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 m : Nat}
    (h1 : a1 + a2 = b1) (h2 : 2 * a2 + a3 = b2) (h3 : 3 * a3 + a4 = b3) (h4 : 4 * a4 + a5 = b4)
    (h5 : 5 * a5 + a6 = b5) (h6 : 6 * a6 + a7 = b6) (h7 : 7 * a7 + a8 = b7) (h8 : 8 * a8 = b8) :
    sSum a1 a2 a3 a4 a5 a6 a7 a8 (m + 2) = sSum b1 b2 b3 b4 b5 b6 b7 b8 (m + 1) := by rw [sSum_step, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Universal all-n >= 8 rank-3 dominance W_{3,2}(n) > W_{3,1}(n) via 8-fold Stirling shift. -/
theorem whitney3_universal_dominance (k : Nat) :
    whitney3_h1 (k + 8) + sSum 17367 814148 11619584 108831812 725609940 3374464560 9942204720 14092861440 (k + 1) =
    whitney3_h2 (k + 8) ∧ whitney3_h1 (k + 8) + 17367 ≤ whitney3_h2 (k + 8) := by
  have h1 : whitney3_h1 (k + 8) = sSum 0 0 0 1 19 135 360 0 (k + 9) := by
    unfold whitney3_h1 sSum; rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.one_mul, Nat.zero_add]; rfl
  have h2 : whitney3_h2 (k + 8) = sSum 0 0 0 0 16 120 480 840 (k + 9) := by
    unfold whitney3_h2 sSum; rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_add]
  have hs1 : whitney3_h1 (k + 8) = sSum 663369 5377156 35304848 181243132 684750580 1697414760 2075328360 0 (k + 1) :=
    h1.trans <| (sStep (b1 := 0) (b2 := 0) (b3 := 1) (b4 := 23) (b5 := 230) (b6 := 1170) (b7 := 2520) (b8 := 0) rfl rfl rfl rfl rfl rfl rfl rfl).trans <| (sStep (b1 := 0) (b2 := 1) (b3 := 26) (b4 := 322) (b5 := 2320) (b6 := 9540) (b7 := 17640) (b8 := 0) rfl rfl rfl rfl rfl rfl rfl rfl).trans <|
    (sStep (b1 := 1) (b2 := 28) (b3 := 400) (b4 := 3608) (b5 := 21140) (b6 := 74880) (b7 := 123480) (b8 := 0) rfl rfl rfl rfl rfl rfl rfl rfl).trans <| (sStep (b1 := 29) (b2 := 456) (b3 := 4808) (b4 := 35572) (b5 := 180580) (b6 := 572760) (b7 := 864360) (b8 := 0) rfl rfl rfl rfl rfl rfl rfl rfl).trans <|
    (sStep (b1 := 485) (b2 := 5720) (b3 := 49996) (b4 := 322868) (b5 := 1475660) (b6 := 4300920) (b7 := 6050520) (b8 := 0) rfl rfl rfl rfl rfl rfl rfl rfl).trans <| (sStep (b1 := 6205) (b2 := 61436) (b3 := 472856) (b4 := 2767132) (b5 := 11679220) (b6 := 31856040) (b7 := 42353640) (b8 := 0) rfl rfl rfl rfl rfl rfl rfl rfl).trans <|
    (sStep (b1 := 67641) (b2 := 595728) (b3 := 4185700) (b4 := 22747748) (b5 := 90252140) (b6 := 233489880) (b7 := 296475480) (b8 := 0) rfl rfl rfl rfl rfl rfl rfl rfl).trans <| sStep rfl rfl rfl rfl rfl rfl rfl rfl
  have hs2 : whitney3_h2 (k + 8) = sSum 680736 6191304 46924432 290074944 1410360520 5071879320 12017533080 14092861440 (k + 1) :=
    h2.trans <| (sStep (b1 := 0) (b2 := 0) (b3 := 0) (b4 := 16) (b5 := 200) (b6 := 1200) (b7 := 4200) (b8 := 6720) rfl rfl rfl rfl rfl rfl rfl rfl).trans <| (sStep (b1 := 0) (b2 := 0) (b3 := 16) (b4 := 264) (b5 := 2200) (b6 := 11400) (b7 := 36120) (b8 := 53760) rfl rfl rfl rfl rfl rfl rfl rfl).trans <|
    (sStep (b1 := 0) (b2 := 16) (b3 := 312) (b4 := 3256) (b5 := 22400) (b6 := 104520) (b7 := 306600) (b8 := 430080) rfl rfl rfl rfl rfl rfl rfl rfl).trans <| (sStep (b1 := 16) (b2 := 344) (b3 := 4192) (b4 := 35424) (b5 := 216520) (b6 := 933720) (b7 := 2576280) (b8 := 3440640) rfl rfl rfl rfl rfl rfl rfl rfl).trans <|
    (sStep (b1 := 360) (b2 := 4880) (b3 := 48000) (b4 := 358216) (b5 := 2016320) (b6 := 8178600) (b7 := 21474600) (b8 := 27525120) rfl rfl rfl rfl rfl rfl rfl rfl).trans <| (sStep (b1 := 5240) (b2 := 57760) (b3 := 502216) (b4 := 3449184) (b5 := 18260200) (b6 := 70546200) (b7 := 177847320) (b8 := 220200960) rfl rfl rfl rfl rfl rfl rfl rfl).trans <|
    (sStep (b1 := 63000) (b2 := 617736) (b3 := 4955832) (b4 := 32056936) (b5 := 161847200) (b6 := 601124520) (b7 := 1465132200) (b8 := 1761607680) rfl rfl rfl rfl rfl rfl rfl rfl).trans <| sStep rfl rfl rfl rfl rfl rfl rfl rfl
  have heq : whitney3_h1 (k + 8) + sSum 17367 814148 11619584 108831812 725609940 3374464560 9942204720 14092861440 (k + 1) = whitney3_h2 (k + 8) := by rw [hs1, hs2, sSum_add]
  refine ⟨heq, ?_⟩
  rw [← heq]; unfold sSum; rw [stirlingS2_one k, Nat.mul_one]
  exact Nat.le.intro (by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc 17367])

end ResonanceWhitney.Ranks2And3
