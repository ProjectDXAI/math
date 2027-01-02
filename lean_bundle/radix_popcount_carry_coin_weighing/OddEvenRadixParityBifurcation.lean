/-
Paper LXI Standalone Leaf 6: Odd-vs-Even Radix Parity Bifurcation for Modular
Digit-Sum Autocorrelation (Zero-Defect Odd Midpoint Repunit Attainment vs.
Even-Radix Straddling Frustration).

Zero explicit imports (Lean 4.37.1 Init prelude only), zero sorry, zero axiom,
literal [] axiom footprint across all 5 checkers.
-/

namespace PaperLXI
namespace OddEvenRadixParityBifurcation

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

private theorem le_of_ble_true : ∀ {a b : Nat}, Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (@le_of_ble_true a b h)

private theorem gt_of_ble_false : ∀ {a b : Nat}, Nat.ble a b = false -> b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (@gt_of_ble_false a b h)

private theorem add_le_cancel_left : ∀ (x y z : Nat), x + y <= x + z -> y <= z
  | 0, y, z, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | s + 1, y, z, h => by
      rw [Nat.add_comm (s + 1) y, ← Nat.add_assoc y s 1, Nat.add_comm y s,
          Nat.add_comm (s + 1) z, ← Nat.add_assoc z s 1, Nat.add_comm z s] at h
      exact add_le_cancel_left s y z (Nat.le_of_succ_le_succ h)

private theorem two_m_plus_one_split (m : Nat) : 2 * m + 1 = (m + 1) + m := by
  rw [nTwoMul m, Nat.add_assoc m m 1, Nat.add_comm m 1, ← Nat.add_assoc, Nat.add_comm 1 m]

private theorem odd_parabola_le (m a : Nat) :
    a * ((2 * m + 1) - a) <= m * (m + 1) := by
  cases h1 : Nat.ble a m with
  | true =>
      have ham : a <= m := le_of_ble_true h1
      let k := m - a
      have hm : m = a + k := by rw [Nat.add_comm a k]; exact (nSubAddCancel ham).symm
      have hsub : (2 * m + 1) - a = a + 2 * k + 1 := by
        rw [hm, Nat.mul_add 2 a k, nTwoMul a,
            Nat.add_assoc a a (2 * k), Nat.add_assoc a (a + 2 * k) 1, Nat.add_comm a _]
        exact nAddSubCancel (a + 2 * k + 1) a
      rw [hsub, hm, Nat.mul_add a (a + 2 * k) 1, Nat.mul_add a a (2 * k), Nat.mul_one,
          nAddMul a k (a + k + 1), Nat.mul_add a (a + k) 1, Nat.mul_add a a k, Nat.mul_one]
      have h2k : a * (2 * k) = a * k + a * k := by rw [nTwoMul k, Nat.mul_add a k k]
      rw [h2k, ← Nat.add_assoc (a * a) (a * k) (a * k), Nat.add_assoc (a * a + a * k) (a * k) a,
          Nat.add_comm (a * k) a, ← Nat.add_assoc (a * a + a * k) a (a * k)]
      have hle : a * k <= k * (a + k + 1) := by
        rw [Nat.mul_comm a k, Nat.mul_add k (a + k) 1, Nat.mul_add k a k]
        exact Nat.le_trans (Nat.le_add_right (k * a) (k * k)) (Nat.le_add_right _ _)
      exact Nat.add_le_add_left hle _
  | false =>
      have hgt : m + 1 <= a := gt_of_ble_false h1
      cases h2 : Nat.ble a (2 * m + 1) with
      | false =>
          have hbig : 2 * m + 1 <= a := Nat.le_of_lt (gt_of_ble_false h2)
          have hz : (2 * m + 1) - a = 0 := by
            have h3 := Nat.sub_le_sub_right hbig a
            rw [Nat.sub_self] at h3; exact Nat.le_antisymm h3 (Nat.zero_le _)
          rw [hz, Nat.mul_zero]; exact Nat.zero_le _
      | true =>
          have hale : a <= 2 * m + 1 := le_of_ble_true h2
          let r := (2 * m + 1) - a
          have hrle : r <= m := by
            have hadd : a + r = 2 * m + 1 := by rw [Nat.add_comm a r]; exact nSubAddCancel hale
            have h3 : (m + 1) + r <= (m + 1) + m := by
              rw [← two_m_plus_one_split m, ← hadd]; exact Nat.add_le_add_right hgt r
            exact add_le_cancel_left (m + 1) r m h3
          let k := m - r
          have hm : m = r + k := by rw [Nat.add_comm r k]; exact (nSubAddCancel hrle).symm
          have ha : a = r + 2 * k + 1 := by
            have hadd : r + a = 2 * m + 1 := nSubAddCancel hale
            have h2m : 2 * m + 1 = r + (r + 2 * k + 1) := by
              rw [hm, Nat.mul_add 2 r k, nTwoMul r,
                  Nat.add_assoc r r (2 * k), Nat.add_assoc r (r + 2 * k) 1]
            rw [h2m] at hadd
            have hsub := congrArg (fun z => z - r) hadd
            rw [Nat.add_comm r a, nAddSubCancel, Nat.add_comm r (r + 2 * k + 1), nAddSubCancel] at hsub
            exact hsub
          change a * r <= m * (m + 1)
          rw [Nat.mul_comm a r, ha, hm, Nat.mul_add r (r + 2 * k) 1, Nat.mul_add r r (2 * k),
              Nat.mul_one, nAddMul r k (r + k + 1), Nat.mul_add r (r + k) 1, Nat.mul_add r r k, Nat.mul_one]
          have h2k : r * (2 * k) = r * k + r * k := by rw [nTwoMul k, Nat.mul_add r k k]
          rw [h2k, ← Nat.add_assoc (r * r) (r * k) (r * k), Nat.add_assoc (r * r + r * k) (r * k) r,
              Nat.add_comm (r * k) r, ← Nat.add_assoc (r * r + r * k) r (r * k)]
          have hle : r * k <= k * (r + k + 1) := by
            rw [Nat.mul_comm r k, Nat.mul_add k (r + k) 1, Nat.mul_add k r k]
            exact Nat.le_trans (Nat.le_add_right (k * r) (k * k)) (Nat.le_add_right _ _)
          exact Nat.add_le_add_left hle _

/-- Theorem 1 (Odd-Radix b = 2m + 1 Zero-Defect Step Optimality & Midpoint Attainment). -/
theorem odd_radix_step_bound_and_midpoint_attainment (m wi P S : Nat) (hPS : P <= S) :
    wi * ((2 * m + 1) - wi) * (S - P) + (wi + 1) * (2 * m - wi) * P <= m * (m + 1) * S ∧
    m * ((2 * m + 1) - m) * (S - P) + (m + 1) * (2 * m - m) * P = m * (m + 1) * S := by
  have h1 := odd_parabola_le m wi
  have h2 := odd_parabola_le m (wi + 1)
  rw [Nat.succ_sub_succ (2 * m) wi] at h2
  refine ⟨?_, ?_⟩
  · have ha := Nat.add_le_add (Nat.mul_le_mul_right (S - P) h1) (Nat.mul_le_mul_right P h2)
    rw [← Nat.mul_add (m * (m + 1)) (S - P) P, nSubAddCancel hPS] at ha; exact ha
  · have hm1 : (2 * m + 1) - m = m + 1 := by rw [two_m_plus_one_split m, nAddSubCancel]
    have hm2 : 2 * m - m = m := by rw [nTwoMul m, nAddSubCancel]
    rw [hm1, hm2, Nat.mul_comm (m + 1) m, ← Nat.mul_add (m * (m + 1)) (S - P) P, nSubAddCancel hPS]

def lenN : List Nat -> Nat
  | [] => 0
  | _ :: xs => lenN xs + 1

def radixWalkMoment (b : Nat) : List Nat -> Nat -> Nat -> Nat
  | [], _, _ => 0
  | wi :: rest, P, S =>
      b ^ (lenN rest + 1) * (wi * (b - wi) * (S - P) + (wi + 1) * ((b - 1) - wi) * P) +
        radixWalkMoment b rest (P + wi * S) (b * S)

def AllDigitsLe (maxD : Nat) : List Nat -> Prop
  | [] => True
  | x :: xs => x <= maxD ∧ AllDigitsLe maxD xs

private theorem odd_walk_upper_aux (m : Nat) :
    ∀ (ws : List Nat) (P S : Nat), AllDigitsLe (2 * m) ws -> P <= S ->
      radixWalkMoment (2 * m + 1) ws P S <=
        m * (m + 1) * lenN ws * (2 * m + 1) ^ lenN ws * S
  | [], _, _, _, _ => Nat.zero_le _
  | wi :: rest, P, S, ⟨hwi, hrest⟩, hPS => by
      let b := 2 * m + 1
      let n := lenN rest
      have hPS' : P + wi * S <= b * S := by
        have h1 : P + wi * S <= S + (2 * m) * S :=
          Nat.add_le_add hPS (Nat.mul_le_mul_right S hwi)
        have h2 : S + (2 * m) * S = b * S := by
          dsimp [b]; rw [Nat.add_comm S _, nAddMul (2 * m) 1 S, Nat.one_mul]
        rw [h2] at h1; exact h1
      have ih := odd_walk_upper_aux m rest (P + wi * S) (b * S) hrest hPS'
      have hstep := (odd_radix_step_bound_and_midpoint_attainment m wi P S hPS).1
      have hsub1 : (b - 1) - wi = 2 * m - wi := by
        rw [show b - 1 = 2 * m from nAddSubCancel (2 * m) 1]
      change b ^ (n + 1) * (wi * (b - wi) * (S - P) + (wi + 1) * ((b - 1) - wi) * P) +
             radixWalkMoment b rest (P + wi * S) (b * S) <=
             m * (m + 1) * (n + 1) * b ^ (n + 1) * S
      rw [hsub1]
      have hA : b ^ (n + 1) * (wi * (b - wi) * (S - P) + (wi + 1) * (2 * m - wi) * P) <=
                m * (m + 1) * b ^ (n + 1) * S := by
        have hm1 := Nat.mul_le_mul_left (b ^ (n + 1)) hstep
        rw [← nMulAssoc (b ^ (n + 1)) (m * (m + 1)) S, Nat.mul_comm (b ^ (n + 1)) (m * (m + 1))] at hm1
        exact hm1
      rw [← nMulAssoc (m * (m + 1) * n * b ^ n) b S,
          nMulAssoc (m * (m + 1) * n) (b ^ n) b, ← Nat.pow_succ b n] at ih
      have htot := Nat.add_le_add hA ih
      rw [← nAddMul (m * (m + 1) * b ^ (n + 1)) (m * (m + 1) * n * b ^ (n + 1)) S,
          ← nAddMul (m * (m + 1)) (m * (m + 1) * n) (b ^ (n + 1))] at htot
      have hc : m * (m + 1) + m * (m + 1) * n = m * (m + 1) * (n + 1) := by
        rw [Nat.mul_add (m * (m + 1)) n 1, Nat.mul_one, Nat.add_comm]
      rw [hc] at htot; exact htot

/-- Theorem 2 (All-Dimension Odd-Radix Sharp Variance Bound with Zero Boundary Defect). -/
theorem odd_radix_sharp_variance_bound (m : Nat) (ws : List Nat)
    (hdigits : AllDigitsLe (2 * m) ws) :
    radixWalkMoment (2 * m + 1) ws 0 1 <=
      m * (m + 1) * lenN ws * (2 * m + 1) ^ lenN ws := by
  have h := odd_walk_upper_aux m ws 0 1 hdigits (Nat.zero_le 1)
  rw [Nat.mul_one] at h; exact h

private theorem even_parabola_exact_le (m a : Nat) :
    a <= m -> a * (2 * m - a) + (m - a) * (m - a) = m * m := by
  intro ham
  let k := m - a
  have hm : m = a + k := by rw [Nat.add_comm a k]; exact (nSubAddCancel ham).symm
  have hsub : 2 * m - a = a + 2 * k := by
    rw [hm, Nat.mul_add 2 a k, nTwoMul a, Nat.add_assoc a a (2 * k), Nat.add_comm a (a + 2 * k)]
    exact nAddSubCancel (a + 2 * k) a
  change a * (2 * m - a) + k * k = m * m
  rw [hsub, hm, Nat.mul_add a a (2 * k), nTwoMul k, Nat.mul_add a k k, nAddMul a k (a + k),
      Nat.mul_add a a k, Nat.mul_add k a k, Nat.mul_comm k a, Nat.add_assoc (a * a) (a * k + a * k) (k * k),
      Nat.add_assoc (a * k) (a * k) (k * k), ← Nat.add_assoc (a * a) (a * k) (a * k + k * k)]

private theorem even_parabola_exact_ge (m a : Nat) (hma : m <= a) (ha2 : a <= 2 * m) :
    a * (2 * m - a) + (a - m) * (a - m) = m * m := by
  let r := 2 * m - a
  have hr_add : r + a = 2 * m := nSubAddCancel ha2
  have hrm : r <= m := add_le_cancel_left m r m (by
    rw [← nTwoMul m, ← hr_add, Nat.add_comm m r]; exact Nat.add_le_add_left hma r)
  have hk_eq : a - m = m - r := by
    have h2 : ((m - r) + m) + r = a + r := by
      rw [Nat.add_assoc (m - r) m r, Nat.add_comm m r, ← Nat.add_assoc,
          nSubAddCancel hrm, ← nTwoMul m, ← hr_add, Nat.add_comm r a]
    have h3 := congrArg (· - r) h2
    rw [nAddSubCancel, nAddSubCancel] at h3; rw [← h3, nAddSubCancel]
  have ha_eq : a = 2 * m - r := by rw [← hr_add, Nat.add_comm r a, nAddSubCancel]
  change a * r + (a - m) * (a - m) = m * m
  rw [hk_eq, ha_eq, Nat.mul_comm (2 * m - r) r]; exact even_parabola_exact_le m r hrm

private theorem even_parabola_bounds (m a : Nat) (hm : 1 <= m) :
    a * (2 * m - a) <= m * m ∧ (a < m -> a * (2 * m - a) + 1 <= m * m) ∧
    (m < a -> a * (2 * m - a) + 1 <= m * m) := by
  cases h1 : Nat.ble a m with
  | true =>
      have ham : a <= m := le_of_ble_true h1
      have hex := even_parabola_exact_le m a ham
      refine ⟨by rw [← hex]; exact Nat.le_add_right _ _, ?_, ?_⟩
      · intro hlt
        have hk1 : 1 <= m - a := by
          have h3 : (a + 1) - a = 1 := by rw [Nat.add_comm a 1, nAddSubCancel]
          have h4 := Nat.sub_le_sub_right hlt a
          rw [h3] at h4; exact h4
        rw [← hex]
        exact Nat.add_le_add_left (Nat.mul_le_mul hk1 hk1) _
      · intro hgt
        exact False.elim (Nat.lt_irrefl m (Nat.lt_of_lt_of_le hgt ham))
  | false =>
      have hgt : m < a := gt_of_ble_false h1
      cases h2 : Nat.ble a (2 * m) with
      | true =>
          have ha2 : a <= 2 * m := le_of_ble_true h2
          have hex := even_parabola_exact_ge m a (Nat.le_of_lt hgt) ha2
          refine ⟨by rw [← hex]; exact Nat.le_add_right _ _, ?_, ?_⟩
          · intro hlt; exact False.elim (Nat.lt_irrefl a (Nat.lt_trans hlt hgt))
          · intro _
            have hk1 : 1 <= a - m := by
              have h3 := Nat.sub_le_sub_right hgt m
              have h4 : (m + 1) - m = 1 := by rw [Nat.add_comm m 1, nAddSubCancel]
              rw [h4] at h3; exact h3
            rw [← hex]
            exact Nat.add_le_add_left (Nat.mul_le_mul hk1 hk1) _
      | false =>
          have hbig : 2 * m <= a := Nat.le_of_lt (gt_of_ble_false h2)
          have hz : 2 * m - a = 0 := by
            have hs := Nat.sub_le_sub_right hbig a; rw [Nat.sub_self] at hs
            exact Nat.le_antisymm hs (Nat.zero_le _)
          rw [hz, Nat.mul_zero, Nat.zero_add]
          exact ⟨Nat.zero_le _, fun hlt => False.elim (Nat.lt_irrefl a (Nat.lt_trans hlt hgt)),
                 fun _ => Nat.mul_le_mul hm hm⟩

/-- Theorem 3 (Even-Radix b = 2m Frustration: No Digit Achieves m^2 on Both Carry Branches). -/
theorem even_radix_no_simultaneous_peak (m wi : Nat) (hm : 1 <= m) :
    wi * (2 * m - wi) + (wi + 1) * ((2 * m - 1) - wi) + 1 <= 2 * (m * m) := by
  have hb1 := even_parabola_bounds m wi hm
  have hb2 := even_parabola_bounds m (wi + 1) hm
  have hsub : 2 * m - (wi + 1) = (2 * m - 1) - wi := by
    have h2m : 2 * m = (2 * m - 1) + 1 :=
      (nSubAddCancel (Nat.le_trans hm (by rw [nTwoMul m]; exact Nat.le_add_right m m))).symm
    exact Eq.trans (congrArg (· - (wi + 1)) h2m) (Nat.succ_sub_succ (2 * m - 1) wi)
  rw [hsub] at hb2
  rw [nTwoMul (m * m)]
  cases hlt : Nat.ble (wi + 1) m with
  | true =>
      have h1 : wi < m := le_of_ble_true hlt
      have hs := hb1.2.1 h1
      rw [Nat.add_assoc (wi * (2 * m - wi)) _ 1, Nat.add_comm _ 1, ← Nat.add_assoc]
      exact Nat.add_le_add hs hb2.1
  | false =>
      have h2 : m < wi + 1 := gt_of_ble_false hlt
      have hs := hb2.2.2 h2
      rw [Nat.add_assoc]
      exact Nat.add_le_add hb1.1 hs

end OddEvenRadixParityBifurcation
end PaperLXI
