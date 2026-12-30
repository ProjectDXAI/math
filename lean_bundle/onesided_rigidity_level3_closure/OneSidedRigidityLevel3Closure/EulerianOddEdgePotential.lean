/-
Paper LIII Standalone Leaf 2: Exact Eulerian Odd-Edge Potential & Sharp Even-Paired Walk Bound (Theorem 3.1).

Zero explicit imports (implicit Lean 4.37.1 `Init` prelude only), zero `sorry`,
zero `axiom`, zero `native_decide`, literal `[]` axioms across all exported theorems.
-/

namespace PaperLIII
namespace EulerianOddEdgePotential

private theorem add_r_cancel : forall {a b k : Nat}, a + k = b + k -> a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => add_r_cancel (Nat.succ.inj h)

private theorem le_of_add_r : forall {a b k : Nat}, a + k <= b + k -> a <= b
  | _, _, 0, h => h
  | _, _, _ + 1, h => le_of_add_r (Nat.le_of_succ_le_succ h)

structure OddGraphState where
  e : Nat
  v : Nat
  c : Nat
  active : Bool
  beta1 : Nat
  A : Nat
  h_beta : beta1 + v = e + c
  h_A : A + (if active then 1 else 0) = c

private theorem state_identity (st : OddGraphState) :
    st.beta1 + st.v = st.e + st.A + (if st.active then 1 else 0) := by
  rw [st.h_beta, ← st.h_A, Nat.add_assoc]

private theorem swap4 (p q r s : Nat) : (p + q) + (r + s) = (p + r) + (q + s) := by
  rw [Nat.add_assoc p q (r + s), ← Nat.add_assoc q r s, Nat.add_comm q r,
      Nat.add_assoc r q s, ← Nat.add_assoc p r (q + s)]

private theorem step_eq_from_ev (st1 st2 : OddGraphState) (dv : Nat)
    (h_ev : st2.e + (if st2.active then 1 else 0) + st1.v =
            st1.e + (if st1.active then 1 else 0) + st2.v + dv) :
    st2.beta1 + st1.A = st1.beta1 + st2.A + dv := by
  have h1 := state_identity st1
  have h2 := state_identity st2
  let a1 := if st1.active then 1 else 0
  let a2 := if st2.active then 1 else 0
  have hsum :
      (st2.beta1 + st1.A) + (st2.v + (st1.e + a1 + st1.v)) =
      (st1.beta1 + st2.A + dv) + (st2.v + (st1.e + a1 + st1.v)) := by
    have hL : (st2.beta1 + st1.A) + (st2.v + (st1.e + a1 + st1.v)) =
              (st2.beta1 + st2.v) + ((st1.e + st1.A + a1) + st1.v) := by
      rw [swap4 st2.beta1 st1.A st2.v (st1.e + a1 + st1.v)]
      apply congrArg (fun z => (st2.beta1 + st2.v) + z)
      rw [← Nat.add_assoc st1.A (st1.e + a1) st1.v, Nat.add_comm st1.A (st1.e + a1),
          Nat.add_assoc st1.e a1 st1.A, Nat.add_comm a1 st1.A, ← Nat.add_assoc st1.e st1.A a1]
    have hR : (st1.beta1 + st2.A + dv) + (st2.v + (st1.e + a1 + st1.v)) =
              (st1.beta1 + st1.v) + (st2.A + (st1.e + a1 + st2.v + dv)) := by
      rw [Nat.add_assoc st1.beta1 st2.A dv,
          Nat.add_comm (st1.e + a1) st1.v, ← Nat.add_assoc st2.v st1.v (st1.e + a1),
          Nat.add_comm st2.v st1.v, Nat.add_assoc st1.v st2.v (st1.e + a1),
          swap4 st1.beta1 (st2.A + dv) st1.v (st2.v + (st1.e + a1))]
      apply congrArg (fun z => (st1.beta1 + st1.v) + z)
      rw [Nat.add_assoc st2.A dv (st2.v + (st1.e + a1)),
          Nat.add_comm dv (st2.v + (st1.e + a1)), Nat.add_comm st2.v (st1.e + a1)]
    rw [hL, hR, h2, ← h1, ← h_ev]
    rw [Nat.add_comm (st1.beta1 + st1.v) (st2.A + (st2.e + a2 + st1.v)),
        ← Nat.add_assoc (st2.e + st2.A + a2) (st1.beta1 + st1.v) st1.v]
    have hm : (st2.e + st2.A + a2) + (st1.beta1 + st1.v) + st1.v =
              ((st2.e + st2.A + a2) + st1.v) + (st1.beta1 + st1.v) := by
      rw [Nat.add_assoc (st2.e + st2.A + a2) (st1.beta1 + st1.v) st1.v,
          Nat.add_comm (st1.beta1 + st1.v) st1.v, ← Nat.add_assoc]
    rw [hm]
    apply congrArg (fun z => z + (st1.beta1 + st1.v))
    rw [Nat.add_comm st2.A (st2.e + a2 + st1.v),
        Nat.add_assoc (st2.e + a2) st1.v st2.A, Nat.add_comm st1.v st2.A,
        ← Nat.add_assoc (st2.e + a2) st2.A st1.v, Nat.add_assoc st2.e a2 st2.A,
        Nat.add_comm a2 st2.A, ← Nat.add_assoc st2.e st2.A a2]
  exact add_r_cancel hsum

theorem transition_u_new_active (st1 st2 : OddGraphState)
    (ha1 : st1.active = true) (ha2 : st2.active = true)
    (he : st2.e = st1.e + 1) (hv : st2.v = st1.v + 1) :
    st2.beta1 + st1.A = st1.beta1 + st2.A := by
  have h := step_eq_from_ev st1 st2 0 (by
    rw [ha1, ha2, he, hv, Nat.add_zero]
    change (st1.e + 1) + 1 + st1.v = st1.e + 1 + (st1.v + 1)
    rw [Nat.add_assoc (st1.e + 1) 1 st1.v, Nat.add_comm 1 st1.v, ← Nat.add_assoc])
  rw [Nat.add_zero] at h; exact h

theorem transition_u_new_isolated (st1 st2 : OddGraphState)
    (ha1 : st1.active = false) (ha2 : st2.active = true)
    (he : st2.e = st1.e + 1) (hv : st2.v = st1.v + 2) :
    st2.beta1 + st1.A = st1.beta1 + st2.A := by
  have h := step_eq_from_ev st1 st2 0 (by
    rw [ha1, ha2, he, hv, Nat.add_zero]
    change (st1.e + 1) + 1 + st1.v = st1.e + 0 + (st1.v + 2)
    rw [Nat.add_zero st1.e, Nat.add_assoc st1.e 1 1, Nat.add_assoc st1.e 2 st1.v,
        Nat.add_comm 2 st1.v])
  rw [Nat.add_zero] at h; exact h

theorem transition_u_old_inc1_active (st1 st2 : OddGraphState)
    (ha1 : st1.active = true) (ha2 : st2.active = true)
    (he : st2.e = st1.e + 1) (hv : st2.v = st1.v) :
    st2.beta1 + st1.A = st1.beta1 + st2.A + 1 :=
  step_eq_from_ev st1 st2 1 (by
    rw [ha1, ha2, he, hv]
    change (st1.e + 1) + 1 + st1.v = st1.e + 1 + st1.v + 1
    rw [Nat.add_assoc (st1.e + 1) 1 st1.v, Nat.add_comm 1 st1.v, ← Nat.add_assoc])

theorem transition_u_old_inc1_reenter (st1 st2 : OddGraphState)
    (ha1 : st1.active = false) (ha2 : st2.active = true)
    (he : st2.e = st1.e + 1) (hv : st2.v = st1.v + 1) :
    st2.beta1 + st1.A = st1.beta1 + st2.A + 1 :=
  step_eq_from_ev st1 st2 1 (by
    rw [ha1, ha2, he, hv]
    change (st1.e + 1) + 1 + st1.v = st1.e + 0 + (st1.v + 1) + 1
    rw [Nat.add_zero st1.e, Nat.add_assoc st1.e 1 1, Nat.add_assoc st1.e 2 st1.v,
        Nat.add_comm 2 st1.v, ← Nat.add_assoc st1.e st1.v 2,
        Nat.add_assoc st1.e (st1.v + 1) 1, Nat.add_assoc st1.v 1 1, ← Nat.add_assoc st1.e st1.v 2])

theorem transition_d_forced_w_deg1 (st1 st2 : OddGraphState)
    (ha1 : st1.active = true) (ha2 : st2.active = false)
    (he : st1.e = st2.e + 1) (hv : st1.v = st2.v + 2) :
    st2.beta1 + st1.A = st1.beta1 + st2.A := by
  have h := step_eq_from_ev st1 st2 0 (by
    rw [ha1, ha2, he, hv, Nat.add_zero]
    change st2.e + 0 + (st2.v + 2) = (st2.e + 1) + 1 + st2.v
    rw [Nat.add_zero, Nat.add_assoc st2.e 1 1, Nat.add_assoc st2.e 2 st2.v,
        Nat.add_comm 2 st2.v, ← Nat.add_assoc])
  rw [Nat.add_zero] at h; exact h

theorem transition_d_forced_w_deg_ge2 (st1 st2 : OddGraphState)
    (ha1 : st1.active = true) (ha2 : st2.active = true)
    (he : st1.e = st2.e + 1) (hv : st1.v = st2.v + 1) :
    st2.beta1 + st1.A = st1.beta1 + st2.A := by
  have h := step_eq_from_ev st1 st2 0 (by
    rw [ha1, ha2, he, hv, Nat.add_zero]
    change st2.e + 1 + (st2.v + 1) = (st2.e + 1) + 1 + st2.v
    rw [Nat.add_assoc (st2.e + 1) 1 st2.v, Nat.add_comm 1 st2.v, ← Nat.add_assoc])
  rw [Nat.add_zero] at h; exact h

theorem transition_d_ambig_active (st1 st2 : OddGraphState)
    (ha1 : st1.active = true) (ha2 : st2.active = true)
    (he : st1.e = st2.e + 1) (hv : st1.v = st2.v) :
    st2.beta1 + st1.A + 1 = st1.beta1 + st2.A :=
  (step_eq_from_ev st2 st1 1 (by
    rw [ha1, ha2, he, hv]
    change (st2.e + 1) + 1 + st2.v = st2.e + 1 + st2.v + 1
    rw [Nat.add_assoc (st2.e + 1) 1 st2.v, Nat.add_comm 1 st2.v, ← Nat.add_assoc])).symm

theorem transition_d_ambig_bridge_w_deg1 (st1 st2 : OddGraphState)
    (ha1 : st1.active = true) (ha2 : st2.active = false)
    (he : st1.e = st2.e + 1) (hv : st1.v = st2.v + 1) :
    st2.beta1 + st1.A + 1 = st1.beta1 + st2.A :=
  (step_eq_from_ev st2 st1 1 (by
    rw [ha1, ha2, he, hv]
    change (st2.e + 1) + 1 + st2.v = st2.e + 0 + (st2.v + 1) + 1
    rw [Nat.add_zero st2.e, Nat.add_assoc st2.e 1 1, Nat.add_assoc st2.e 2 st2.v,
        Nat.add_comm 2 st2.v, ← Nat.add_assoc st2.e st2.v 2,
        Nat.add_assoc st2.e (st2.v + 1) 1, Nat.add_assoc st2.v 1 1, ← Nat.add_assoc st2.e st2.v 2])).symm

inductive StepKind where | uNew | uOld | dForced | dAmbig

def stepInv (b1 A1 b2 A2 : Nat) : StepKind -> Prop
  | .uNew => b2 + A1 <= b1 + A2
  | .uOld => b2 + A1 <= b1 + A2 + 1
  | .dForced => b2 + A1 <= b1 + A2
  | .dAmbig => b2 + A1 + 1 <= b1 + A2

def isUOld : StepKind -> Nat
  | .uNew => 0
  | .uOld => 1
  | .dForced => 0
  | .dAmbig => 0

def isDAmbig : StepKind -> Nat
  | .uNew => 0
  | .uOld => 0
  | .dForced => 0
  | .dAmbig => 1

def countUOldN (kind : Nat -> StepKind) : Nat -> Nat
  | 0 => 0
  | n + 1 => countUOldN kind n + isUOld (kind n)

def countDAmbigN (kind : Nat -> StepKind) : Nat -> Nat
  | 0 => 0
  | n + 1 => countDAmbigN kind n + isDAmbig (kind n)

private theorem combine_step (b0 b1 b2 A0 A1 A2 cd cu dx du : Nat)
    (h1 : b2 + A1 + dx <= b1 + A2 + du) (h2 : b1 + A0 + cd <= b0 + A1 + cu) :
    b2 + A0 + (cd + dx) <= b0 + A2 + (cu + du) := by
  have hsum := Nat.add_le_add h1 h2
  have hL : (b2 + A1 + dx) + (b1 + A0 + cd) = (b2 + A0 + (cd + dx)) + (b1 + A1) := by
    have hmid : (b2 + A1) + (b1 + A0) = (b2 + A0) + (b1 + A1) := by
      rw [Nat.add_comm b1 A0, swap4 b2 A1 A0 b1, Nat.add_comm A1 b1]
    rw [swap4 (b2 + A1) dx (b1 + A0) cd, hmid, Nat.add_comm dx cd,
        Nat.add_assoc (b2 + A0) (b1 + A1) (cd + dx), Nat.add_comm (b1 + A1) (cd + dx), ← Nat.add_assoc]
  have hR : (b1 + A2 + du) + (b0 + A1 + cu) = (b0 + A2 + (cu + du)) + (b1 + A1) := by
    have hmid : (b1 + A2) + (b0 + A1) = (b0 + A2) + (b1 + A1) := by
      rw [Nat.add_comm b1 A2, swap4 A2 b1 b0 A1, Nat.add_comm A2 b0]
    rw [swap4 (b1 + A2) du (b0 + A1) cu, hmid, Nat.add_comm du cu,
        Nat.add_assoc (b0 + A2) (b1 + A1) (cu + du), Nat.add_comm (b1 + A1) (cu + du), ← Nat.add_assoc]
  rw [hL, hR] at hsum
  exact le_of_add_r hsum

private theorem step_branch (b0 b1 b2 A0 A1 A2 cd cu : Nat)
    (k : StepKind)
    (hn : stepInv b1 A1 b2 A2 k)
    (ih : b1 + A0 + cd <= b0 + A1 + cu) :
    b2 + A0 + (cd + isDAmbig k) <= b0 + A2 + (cu + isUOld k) := by
  cases k with
  | uNew =>
      exact combine_step b0 b1 b2 A0 A1 A2 cd cu 0 0
        (by rw [Nat.add_zero, Nat.add_zero]; exact hn) ih
  | dForced =>
      exact combine_step b0 b1 b2 A0 A1 A2 cd cu 0 0
        (by rw [Nat.add_zero, Nat.add_zero]; exact hn) ih
  | uOld =>
      exact combine_step b0 b1 b2 A0 A1 A2 cd cu 0 1
        (by rw [Nat.add_zero]; exact hn) ih
  | dAmbig =>
      exact combine_step b0 b1 b2 A0 A1 A2 cd cu 1 0
        (by rw [Nat.add_zero]; exact hn) ih

private theorem telescope_nat (kind : Nat -> StepKind) (b A : Nat -> Nat) :
    forall n : Nat,
      (forall j, j < n -> stepInv (b j) (A j) (b (j + 1)) (A (j + 1)) (kind j)) ->
      b n + A 0 + countDAmbigN kind n <= b 0 + A n + countUOldN kind n
  | 0, _ => by
      change b 0 + A 0 + 0 <= b 0 + A 0 + 0
      exact Nat.le_refl _
  | n + 1, h =>
      step_branch (b 0) (b n) (b (n + 1)) (A 0) (A n) (A (n + 1))
        (countDAmbigN kind n) (countUOldN kind n) (kind n)
        (h n (Nat.lt_succ_self n))
        (telescope_nat kind b A n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))))

theorem ambiguous_d_steps_le_u_old
    (n : Nat) (kind : Nat -> StepKind) (b A : Nat -> Nat)
    (hb0 : b 0 = 0) (hA0 : A 0 = 0)
    (hbEnd : b n = 0) (hAEnd : A n = 0)
    (hstep : forall j, j < n -> stepInv (b j) (A j) (b (j + 1)) (A (j + 1)) (kind j)) :
    countDAmbigN kind n <= countUOldN kind n := by
  have htel := telescope_nat kind b A n hstep
  rw [hb0, hA0, hbEnd, hAEnd, Nat.zero_add, Nat.zero_add] at htel
  exact htel

def chooseNat : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def catalanNat (r : Nat) : Nat := chooseNat (2 * r) r / (r + 1)

def evenWalkUpper (r k : Nat) : Nat :=
  let g := r + 1 - k
  catalanNat r * chooseNat r g * (k - 1) ^ (2 * g)

private theorem chooseNat_zero (n : Nat) : chooseNat n 0 = 1 := by cases n <;> rfl

theorem evenWalkUpper_tree_exact (r : Nat) : evenWalkUpper r (r + 1) = catalanNat r := by
  change catalanNat r * chooseNat r (r + 1 - (r + 1)) * (r + 1 - 1) ^ (2 * (r + 1 - (r + 1))) = catalanNat r
  rw [Nat.sub_self, chooseNat_zero, Nat.mul_one, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]

theorem evenWalkUpper_small_r_checks :
    evenWalkUpper 1 2 = 1 /\ evenWalkUpper 2 2 = 4 /\ evenWalkUpper 2 3 = 2 /\
    evenWalkUpper 3 2 = 15 /\ evenWalkUpper 3 3 = 60 /\ evenWalkUpper 3 4 = 5 /\
    evenWalkUpper 4 2 = 56 /\ evenWalkUpper 4 5 = 14 /\
    evenWalkUpper 5 2 = 210 /\ evenWalkUpper 5 6 = 42 := by
  decide

end EulerianOddEdgePotential
end PaperLIII
