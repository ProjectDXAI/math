-- All-w_2 TREV-IU Closure (Section 3) Internal Pure-Structural Division & Constructive TREV-IU Cutoff Triple.
-- Zero Nat.div, zero WellFounded recursion, literal [] axioms.
import TrevIuEffectiveQuarterTower.PolyNormSound

namespace TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

def divModAux : Nat -> Nat -> Nat -> Nat × Nat
  | 0, a, _ => (0, a)
  | fuel + 1, a, b =>
      match Nat.ble b a with
      | true =>
          let p := divModAux fuel (a - b) b
          (p.1 + 1, p.2)
      | false => (0, a)

theorem divModAux_spec : ∀ (fuel : Nat) {a b : Nat}, 1 <= b -> a <= fuel ->
    (divModAux fuel a b).1 * b + (divModAux fuel a b).2 = a ∧ (divModAux fuel a b).2 + 1 <= b
  | 0, a, b, hb, haf => by
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero haf
      rw [ha0]; dsimp [divModAux]; rw [Nat.zero_mul]; exact ⟨rfl, hb⟩
  | fuel + 1, a, b, hb, haf => by
      dsimp [divModAux]
      cases hba : Nat.ble b a with
      | false =>
          dsimp; rw [Nat.zero_mul, Nat.zero_add]
          exact ⟨rfl, nat_lt_of_ble_false hba⟩
      | true =>
          dsimp
          have hle : b <= a := nat_le_of_ble_true hba
          have hsub : (a - b) + b = a := sub_add_cancel_p hle
          have haf' : a - b <= fuel :=
            Nat.le_of_succ_le_succ (Nat.le_trans (add_le_add_left_p (a - b) hb) (by rw [hsub]; exact haf))
          have ih := divModAux_spec fuel hb haf'
          refine ⟨?_, ih.2⟩
          rw [right_distrib_p, Nat.one_mul, Nat.add_assoc, Nat.add_comm b _, ← Nat.add_assoc, ih.1, hsub]

/-- Constructive TREV-IU cutoff triple `(m, k0, rho)` implementing `k0 = max(3, ceil(Delta3/hZ) - 1)`
    with `k0 = m + 3` and `(k0 + 1)*hZ = Delta3 + rho`, `0 <= rho <= hZ`, `k0*hZ <= Delta3`. -/
def trevCutoffTriple (Delta3 hZ : Nat) : Nat × Nat × Nat :=
  let p := divModAux Delta3 Delta3 hZ
  match p.2 with
  | 0 =>
      match Nat.ble p.1 3 with
      | true => (0, 3, hZ)
      | false => (p.1 - 4, p.1 - 1, 0)
  | _ + 1 => (p.1 - 3, p.1, hZ - p.2)

theorem trevCutoffTriple_spec {Delta3 hZ : Nat} (hhZ : 1 <= hZ) (hD3 : 3 * hZ <= Delta3) :
    let t := trevCutoffTriple Delta3 hZ
    t.2.1 = t.1 + 3 ∧ (t.2.1 + 1) * hZ = Delta3 + t.2.2 ∧ t.2.2 <= hZ ∧ t.2.1 * hZ <= Delta3 := by
  have hdm := divModAux_spec Delta3 hhZ Nat.le.refl
  dsimp [trevCutoffTriple]
  generalize hp : divModAux Delta3 Delta3 hZ = p at hdm ⊢
  cases p with
  | mk q rem =>
      dsimp at hdm ⊢
      cases rem with
      | zero =>
          dsimp; rw [Nat.add_zero] at hdm
          cases hq3 : Nat.ble q 3 with
          | true =>
              dsimp
              have hq_le : q <= 3 := nat_le_of_ble_true hq3
              have hq_ge : 3 <= q := le_of_mul_le_mul_right_p hhZ (by rw [hdm.1]; exact hD3)
              have hq_eq : q = 3 := le_antisymm_p hq_le hq_ge
              have hD3_eq : Delta3 = 3 * hZ := by rw [← hdm.1, hq_eq]
              refine ⟨rfl, ?_, Nat.le.refl, hD3⟩
              rw [hD3_eq]; let e : Nat -> Nat | _ => hZ
              exact pexpr_eq_of_norm e ((3 + 1) * pv 0) (3 * pv 0 + pv 0) rfl
          | false =>
              dsimp
              have hq4 : 4 <= q := nat_lt_of_ble_false hq3
              cases exists_add_of_le_p hq4 with
              | intro dq hdq =>
                  have hm : q - 4 = dq := by rw [← hdq, Nat.add_comm 4 dq, add_sub_cancel_p]
                  have hk : q - 1 = dq + 3 := by
                    have hq1 : q = (dq + 3) + 1 := by
                      rw [← hdq]; let e : Nat -> Nat | _ => dq
                      exact pexpr_eq_of_norm e (4 + pv 0) ((pv 0 + 3) + 1) rfl
                    rw [hq1, add_sub_cancel_p]
                  rw [hm, hk, Nat.add_zero]
                  refine ⟨rfl, ?_, zero_le_p hZ, ?_⟩
                  · have heq : (dq + 3) + 1 = q := by
                      rw [← hdq]; let e : Nat -> Nat | _ => dq
                      exact pexpr_eq_of_norm e ((pv 0 + 3) + 1) (4 + pv 0) rfl
                    rw [heq, hdm.1]
                  · rw [← hdm.1, ← hdq]
                    let e : Nat -> Nat | 0 => dq | _ => hZ
                    exact pexpr_le_of_norm e ((pv 0 + 3) * pv 1) ((4 + pv 0) * pv 1) rfl
      | succ r' =>
          dsimp
          have hq3 : 3 <= q := by
            cases le_or_succ_le_p 3 q with
            | inr hq2 =>
                have hle : q <= 2 := Nat.le_of_succ_le_succ hq2
                have h1 : q * hZ + ((r' + 1) + 1) <= 2 * hZ + hZ :=
                  add_le_add_p (mul_le_mul_right_p hle hZ) hdm.2
                have h2 : 2 * hZ + hZ = 3 * hZ := by
                  let e : Nat -> Nat | _ => hZ
                  exact pexpr_eq_of_norm e (2 * pv 0 + pv 0) (3 * pv 0) rfl
                rw [← Nat.add_assoc, hdm.1, h2] at h1
                have hbad : Delta3 + 1 <= Delta3 + 0 := Nat.le_trans h1 (by rw [Nat.add_zero]; exact hD3)
                exact absurd (le_of_add_le_add_left_p hbad) (Nat.not_succ_le_zero 0)
            | inl h3 => exact h3
          cases exists_add_of_le_p hq3 with
          | intro dq hdq =>
              have hm : q - 3 = dq := by rw [← hdq, Nat.add_comm 3 dq, add_sub_cancel_p]
              have hr_le : r' + 1 <= hZ := Nat.le_trans (le_add_right_p (r' + 1) 1) hdm.2
              have hsub : (hZ - (r' + 1)) + (r' + 1) = hZ := sub_add_cancel_p hr_le
              rw [hm]
              refine ⟨by rw [← hdq, Nat.add_comm], ?_, ?_, ?_⟩
              · rw [right_distrib_p, Nat.one_mul, ← hdm.1]
                let e : Nat -> Nat | 0 => q * hZ | 1 => r' + 1 | _ => hZ - (r' + 1)
                have hA : q * hZ + ((hZ - (r' + 1)) + (r' + 1)) = (q * hZ + (r' + 1)) + (hZ - (r' + 1)) :=
                  pexpr_eq_of_norm e (pv 0 + (pv 2 + pv 1)) ((pv 0 + pv 1) + pv 2) rfl
                rw [hsub] at hA; exact hA
              · have hle_sub : hZ - (r' + 1) <= (hZ - (r' + 1)) + (r' + 1) := le_add_right_p _ _
                rw [hsub] at hle_sub; exact hle_sub
              · rw [← hdm.1]; exact le_add_right_p _ _

end TrevIuEffectiveQuarterTower.Internal
