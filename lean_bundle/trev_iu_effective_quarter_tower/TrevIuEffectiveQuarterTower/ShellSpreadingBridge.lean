-- End-to-End Real-Matroid Bridge (Section 4) Pillar I.2 (Theorem 4):
-- Arbitrary-Length `List Nat` Shell-Spreading Quadratic Energy Law & Disjoint-Max-Shell `m`-Free Floor:
-- Proves `hZ^2 + H*hZ <= 2*H*S_h`, `2*m*H^2 + hZ*h_rest <= 2*H*S_h`, and `hZ^2 + m*H^2 <= 2*H*S_h`.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.ListFiltrationCore

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

def listSumN : List Nat -> Nat
  | [] => 0
  | x :: xs => x + listSumN xs

def weightedSumN (w : Nat) : List Nat -> Nat
  | [] => 0
  | x :: xs => w * x + weightedSumN (w + 1) xs

def linDeficitN (w L : Nat) : List Nat -> Nat
  | [] => 0
  | _ :: xs => (match Nat.ble w L with | true => L - w | false => 0) + linDeficitN (w + 1) L xs

def allLeN (H : Nat) : List Nat -> Prop
  | [] => True
  | x :: xs => x <= H ∧ allLeN H xs

private theorem sub_eq_zero_of_le_f {a b : Nat} (h : a <= b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a' ih =>
      cases b with
      | zero => cases h
      | succ b' => rw [succ_sub_succ_p]; exact ih (Nat.le_of_succ_le_succ h)

private theorem ble_true_of_le_f : ∀ {a b : Nat}, a <= b -> Nat.ble a b = true
  | 0, _, _ => rfl
  | Nat.succ _, 0, h => by cases h
  | Nat.succ a', Nat.succ b', h => ble_true_of_le_f (a := a') (b := b') (Nat.le_of_succ_le_succ h)

theorem Internal.exists_div_mod_f (n k : Nat) :
    ∃ q r, r <= k ∧ q * (k + 1) + r = n := by
  induction n with
  | zero => exact ⟨0, 0, zero_le_p k, by rw [Nat.zero_mul, Nat.add_zero]⟩
  | succ n' ih =>
      cases ih with
      | intro q hq =>
          cases hq with
          | intro r hr =>
              cases exists_add_of_le_p hr.1 with
              | intro d hd =>
                  cases d with
                  | zero =>
                      rw [Nat.add_zero] at hd
                      refine ⟨q + 1, 0, zero_le_p k, ?_⟩
                      rw [Nat.add_zero, Nat.succ_mul, ← hr.2, hd, Nat.add_assoc]
                  | succ d' =>
                      refine ⟨q, r + 1, ?_, by rw [← Nat.add_assoc, hr.2]⟩
                      rw [← hd, Nat.add_comm d' 1, ← Nat.add_assoc]
                      exact le_add_right_p (r + 1) d'

private theorem term_bound_f (h H w L : Nat) (hh : h <= H) :
    L * h <= w * h + (match Nat.ble w L with | true => L - w | false => 0) * H := by
  cases hble : Nat.ble w L with
  | true =>
      cases exists_add_of_le_p (nat_le_of_ble_true hble) with
      | intro d hd =>
          have hsub : L - w = d := by rw [← hd, Nat.add_comm w d, add_sub_cancel_p]
          rw [hsub, ← hd, right_distrib_p w d h]
          exact add_le_add_left_p (w * h) (mul_le_mul_left_p d hh)
  | false =>
      cases Nat.le_total L w with
      | inl hLw => rw [Nat.zero_mul, Nat.add_zero]; exact mul_le_mul_right_p hLw h
      | inr hwL => rw [ble_true_of_le_f hwL] at hble; cases hble

private theorem linDeficitN_le (w L : Nat) (hs : List Nat) :
    2 * linDeficitN w L hs <= (L - w + 1) * (L - w) := by
  induction hs generalizing w with
  | nil => dsimp [linDeficitN]; exact zero_le_p _
  | cons _ xs ih =>
      dsimp [linDeficitN]
      cases hble : Nat.ble w L with
      | true =>
          cases exists_add_of_le_p (nat_le_of_ble_true hble) with
          | intro d hd =>
              have hs1 : L - w = d := by rw [← hd, Nat.add_comm w d, add_sub_cancel_p]
              rw [hs1]
              cases d with
              | zero =>
                  rw [Nat.add_zero] at hd
                  have hnext : L - (w + 1) = 0 := sub_eq_zero_of_le_f (Nat.le.step (by rw [hd]; exact Nat.le.refl))
                  have hih := ih (w + 1); rw [hnext, Nat.mul_zero] at hih
                  dsimp only; rw [Nat.zero_add, Nat.mul_zero]; exact hih
              | succ d' =>
                  have h1 : (w + 1) + d' = L := by rw [Nat.add_assoc, Nat.add_comm 1 d', ← Nat.add_assoc]; exact hd
                  have hnext : L - (w + 1) = d' := by rw [← h1, Nat.add_comm (w + 1) d', add_sub_cancel_p]
                  have hih := ih (w + 1); rw [hnext] at hih
                  rw [Nat.left_distrib 2 (d' + 1) (linDeficitN (w + 1) L xs)]
                  have hsum := add_le_add_left_p (2 * (d' + 1)) hih
                  let e : Nat -> Nat | _ => d'
                  have heq : 2 * (d' + 1) + (d' + 1) * d' = (d' + 1 + 1) * (d' + 1) :=
                    pexpr_eq_of_norm e (2 * (pv 0 + 1) + (pv 0 + 1) * pv 0) ((pv 0 + 1 + 1) * (pv 0 + 1)) rfl
                  rw [heq] at hsum; exact hsum
      | false =>
          rw [Nat.zero_add]
          cases Nat.le_total L w with
          | inl hLw =>
              have hih := ih (w + 1)
              rw [sub_eq_zero_of_le_f (Nat.le.step hLw), Nat.mul_zero] at hih
              rw [sub_eq_zero_of_le_f hLw, Nat.mul_zero]; exact hih
          | inr hwL => rw [ble_true_of_le_f hwL] at hble; cases hble

private theorem weightedSumN_threshold (w L H : Nat) (hs : List Nat) (hall : allLeN H hs) :
    L * listSumN hs <= weightedSumN w hs + linDeficitN w L hs * H := by
  induction hs generalizing w with
  | nil => dsimp [listSumN, weightedSumN, linDeficitN]; exact zero_le_p _
  | cons x xs ih =>
      cases hall with
      | intro hx hxs =>
          dsimp [listSumN, weightedSumN, linDeficitN]
          rw [Nat.left_distrib L x (listSumN xs), right_distrib_p _ _ H]
          have hsum := add_le_add_p (term_bound_f x H w L hx) (ih (w + 1) hxs)
          let e : Nat -> Nat | 0 => w * x | 1 => (match Nat.ble w L with | true => L - w | false => 0) * H | 2 => weightedSumN (w + 1) xs | _ => linDeficitN (w + 1) L xs * H
          have hR : (w * x + (match Nat.ble w L with | true => L - w | false => 0) * H) + (weightedSumN (w + 1) xs + linDeficitN (w + 1) L xs * H) =
                    (w * x + weightedSumN (w + 1) xs) + ((match Nat.ble w L with | true => L - w | false => 0) * H + linDeficitN (w + 1) L xs * H) :=
            pexpr_eq_of_norm e ((pv 0 + pv 1) + (pv 2 + pv 3)) ((pv 0 + pv 2) + (pv 1 + pv 3)) rfl
          rw [hR] at hsum; exact hsum

private def sp_quad_pair : PExpr × PExpr :=
  let pL := pv 0; let pU := pv 1; let pV := pv 2
  let pH := pU + pV; let pHZ := pL * pH + pU
  (pHZ * pHZ + pH * pHZ + pL * (pL + 1) * (pH * pH) + pU * pV,
   2 * (pL + 1) * (pH * pHZ))

private theorem sp_quad_ok : normExpr sp_quad_pair.1 = normExpr sp_quad_pair.2 := rfl

theorem Internal.shell_spreading_list_quad (hs : List Nat) (H : Nat) (hall : allLeN H hs) :
    listSumN hs * listSumN hs + H * listSumN hs <= 2 * H * weightedSumN 1 hs := by
  cases H with
  | zero =>
      have h0 : listSumN hs = 0 := by
        induction hs with
        | nil => rfl
        | cons x xs ih =>
            cases hall with
            | intro hx hxs => dsimp [listSumN]; rw [Nat.eq_zero_of_le_zero hx, Nat.zero_add]; exact ih hxs
      rw [h0, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]; exact Nat.le.refl
  | succ H' =>
      let H1 := H' + 1; let hZ := listSumN hs
      cases Internal.exists_div_mod_f hZ H' with
      | intro L hL =>
          cases hL with
          | intro u hu =>
              cases exists_add_of_le_p (Nat.le.step hu.1) with
              | intro v hv =>
                  have h2 := mul_le_mul_left_p 2 (weightedSumN_threshold 1 (L + 1) H1 hs hall)
                  rw [Nat.left_distrib 2 (weightedSumN 1 hs) (linDeficitN 1 (L + 1) hs * H1),
                      ← mul_assoc_p 2 (L + 1) hZ, ← mul_assoc_p 2 (linDeficitN 1 (L + 1) hs) H1] at h2
                  have hdef := linDeficitN_le 1 (L + 1) hs
                  rw [add_sub_cancel_p L 1] at hdef
                  have hthr : 2 * (L + 1) * hZ <= 2 * weightedSumN 1 hs + (L + 1) * L * H1 :=
                    Nat.le_trans h2 (add_le_add_left_p _ (mul_le_mul_right_p hdef H1))
                  have hmul := mul_le_mul_left_p H1 hthr
                  let env : Nat -> Nat | 0 => L | 1 => u | _ => v
                  have hqeq : (hZ * hZ + H1 * hZ) + L * (L + 1) * (H1 * H1) + u * v = 2 * (L + 1) * (H1 * hZ) := by
                    have h := pexpr_eq_of_norm env sp_quad_pair.1 sp_quad_pair.2 sp_quad_ok
                    change ((L * (u + v) + u) * (L * (u + v) + u) + (u + v) * (L * (u + v) + u) +
                            L * (L + 1) * ((u + v) * (u + v)) + u * v) =
                           2 * (L + 1) * ((u + v) * (L * (u + v) + u)) at h
                    rw [hv, hu.2] at h; exact h
                  have h1 : (hZ * hZ + H1 * hZ) + L * (L + 1) * (H1 * H1) <= 2 * (L + 1) * (H1 * hZ) := by
                    rw [← hqeq]; exact le_add_right_p _ (u * v)
                  let e2 : Nat -> Nat | 0 => L | 1 => H1 | 2 => hZ | _ => weightedSumN 1 hs
                  have hl : H1 * (2 * (L + 1) * hZ) = 2 * (L + 1) * (H1 * hZ) :=
                    pexpr_eq_of_norm e2 (pv 1 * (2 * (pv 0 + 1) * pv 2)) (2 * (pv 0 + 1) * (pv 1 * pv 2)) rfl
                  have hr : H1 * (2 * weightedSumN 1 hs + (L + 1) * L * H1) =
                            2 * H1 * weightedSumN 1 hs + L * (L + 1) * (H1 * H1) :=
                    pexpr_eq_of_norm e2 (pv 1 * (2 * pv 3 + (pv 0 + 1) * pv 0 * pv 1))
                      (2 * pv 1 * pv 3 + pv 0 * (pv 0 + 1) * (pv 1 * pv 1)) rfl
                  rw [hl, hr] at hmul
                  exact le_of_add_le_add_right_p (Nat.le_trans h1 hmul)

/-- Theorem 4 (Arbitrary-Delta `List Nat` Shell-Spreading & Disjoint-Max-Shell `m`-Free Floor):
    Proves `hZ^2 + H*hZ <= 2*H*S_h`, `2*m*H^2 + hZ*h_rest <= 2*H*S_h`, and the sharp averaged floor
    `hZ^2 + m*H^2 <= 2*H*S_h` over arbitrary shell lists. -/
theorem list_shell_spreading_quadratic_and_mfree_floor
    (hs hs_rest : List Nat) (H m wstar Sh : Nat)
    (hall : allLeN H hs) (hall_r : allLeN H hs_rest)
    (hsum_eq : H + listSumN hs_rest = listSumN hs)
    (hmw : m <= wstar)
    (hSh_eq : weightedSumN 1 hs = Sh)
    (hSh_ge : wstar * H + weightedSumN 1 hs_rest <= Sh) :
    let hZ := listSumN hs
    let hrest := listSumN hs_rest
    hZ * hZ + H * hZ <= 2 * H * Sh ∧
    2 * m * (H * H) + hZ * hrest <= 2 * H * Sh ∧
    hZ * hZ + m * (H * H) <= 2 * H * Sh := by
  intro hZ hrest
  have h1 : hZ * hZ + H * hZ <= 2 * H * Sh := by rw [← hSh_eq]; exact Internal.shell_spreading_list_quad hs H hall
  have hrest_q : hrest * hrest + H * hrest <= 2 * H * weightedSumN 1 hs_rest :=
    Internal.shell_spreading_list_quad hs_rest H hall_r
  have h2 : 2 * m * (H * H) + hZ * hrest <= 2 * H * Sh := by
    have hm1 : 2 * m * (H * H) <= 2 * H * (wstar * H) := by
      let e : Nat -> Nat | 0 => m | 1 => H | _ => wstar
      have hL : 2 * m * (H * H) = m * (2 * H * H) := pexpr_eq_of_norm e (2 * pv 0 * (pv 1 * pv 1)) (pv 0 * (2 * pv 1 * pv 1)) rfl
      have hR : 2 * H * (wstar * H) = wstar * (2 * H * H) := pexpr_eq_of_norm e (2 * pv 1 * (pv 2 * pv 1)) (pv 2 * (2 * pv 1 * pv 1)) rfl
      rw [hL, hR]; exact mul_le_mul_right_p hmw (2 * H * H)
    have hsum := add_le_add_p hm1 hrest_q
    rw [← Nat.left_distrib (2 * H) (wstar * H) (weightedSumN 1 hs_rest)] at hsum
    have hL2 : 2 * m * (H * H) + hZ * hrest = 2 * m * (H * H) + (hrest * hrest + H * hrest) := by
      have hhZ : hZ = H + hrest := hsum_eq.symm
      rw [hhZ]; let e : Nat -> Nat | 0 => m | 1 => H | _ => hrest
      exact pexpr_eq_of_norm e (2 * pv 0 * (pv 1 * pv 1) + (pv 1 + pv 2) * pv 2) (2 * pv 0 * (pv 1 * pv 1) + (pv 2 * pv 2 + pv 1 * pv 2)) rfl
    rw [hL2]; exact Nat.le_trans hsum (mul_le_mul_left_p (2 * H) hSh_ge)
  have h3 : hZ * hZ + m * (H * H) <= 2 * H * Sh := by
    have havg := add_le_add_p h1 h2
    have hL3 : (hZ * hZ + H * hZ) + (2 * m * (H * H) + hZ * hrest) = 2 * (hZ * hZ + m * (H * H)) := by
      have hZ_split : H * hZ + hZ * hrest = hZ * hZ := by
        have hA : H * hZ + hZ * hrest = (H + hrest) * hZ := by
          let e : Nat -> Nat | 0 => H | 1 => hZ | _ => hrest
          exact pexpr_eq_of_norm e (pv 0 * pv 1 + pv 1 * pv 2) ((pv 0 + pv 2) * pv 1) rfl
        have hhZ : H + hrest = hZ := hsum_eq
        rw [hA, hhZ]
      let e : Nat -> Nat | 0 => hZ * hZ | 1 => H * hZ | 2 => m | 3 => H * H | _ => hZ * hrest
      have hB : (hZ * hZ + H * hZ) + (2 * m * (H * H) + hZ * hrest) = hZ * hZ + (H * hZ + hZ * hrest) + 2 * (m * (H * H)) :=
        pexpr_eq_of_norm e ((pv 0 + pv 1) + (2 * pv 2 * pv 3 + pv 4)) (pv 0 + (pv 1 + pv 4) + 2 * (pv 2 * pv 3)) rfl
      rw [hB, hZ_split]
      let e2 : Nat -> Nat | 0 => hZ * hZ | _ => m * (H * H)
      exact pexpr_eq_of_norm e2 (pv 0 + pv 0 + 2 * pv 1) (2 * (pv 0 + pv 1)) rfl
    have hR3 : 2 * H * Sh + 2 * H * Sh = 2 * (2 * H * Sh) := by
      let e : Nat -> Nat | _ => 2 * H * Sh; exact pexpr_eq_of_norm e (pv 0 + pv 0) (2 * pv 0) rfl
    rw [hL3, hR3] at havg
    exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 1)) havg
  exact ⟨h1, h2, h3⟩

end TrevIuEffectiveQuarterTower
