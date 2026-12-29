-- All-w_2 TREV-IU Closure (Section 3) Core Predicates, Monster Exact Identities (Theorems 1-2),
-- and Reusable `P1_B_edm` Concave-Quadratic Interpolation Engine.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.TrevDichotomy

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

/-- The 8 exact unclamped pure-Nat Quotient-Matroid Filtration G_eq predicates (valid for ALL signed b, c_ed, c_edm). -/
def P1_Ab_ok (r hF hZ W wG x w2 R0 dtot a def_t : Nat) : Prop :=
  hF * (hF + r + 2 * dtot + 2 * w2) + def_t <= W * (hZ + wG) + x * R0 + a * w2 + 2 * hF * (r + W)

def P1_Ac_ed_ok (r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t : Nat) : Prop :=
  hF * (hF + r + dtot + w2 + z + s + def_ef + t) + def_t <= W * (hZ + wG) + x * R0 + a * w2 + hF * (r + W) + hF * (2 * r)

def P1_Ac_edm_ok (r s hF hZ W wG x w2 R0 t dtot a def_t : Nat) : Prop :=
  hF * (2 * hF + 2 * r + 2 * dtot + 2 * w2 + x + 2 * s + t) + 2 * def_t <=
  2 * (W * (hZ + wG)) + 2 * x * R0 + 2 * a * w2 + 2 * hF * (r + W) + hF * (3 * r)

def P1_B_edm_ok (r s hF hZ W wG x t def_t : Nat) : Prop :=
  2 * x * t + (t + hF) * (x + 2 * s + t) + 2 * hF * r + 2 * def_t <=
  2 * (W * (hZ + wG)) + 2 * x * s + (t + hF) * (3 * r)

def P2_bb_ok (r s hF hZ W wG x w2 dtot YZ AY def_t : Nat) : Prop :=
  x * YZ + YZ * AY + def_t + hF * r + (YZ + hF) * (dtot + w2) <=
  W * (hZ + wG) + x * s + (YZ + hF) * (r + W)

def P2_bc_ed_ok (r s hF hZ W wG x w2 t dtot z def_ef YZ AY def_t : Nat) : Prop :=
  x * YZ + YZ * AY + def_t + hF * r + YZ * (dtot + w2) + hF * (z + s + def_ef + t) <=
  W * (hZ + wG) + x * s + YZ * (r + W) + hF * (2 * r)

def P3_c_edm_ok (r s hF hZ W wG x u t H : Nat) : Prop :=
  2 * H * x + hF * (x + 2 * s + t) <= 2 * (W * (hZ + wG)) + 2 * s * x + 2 * H * u + hZ * hZ + hF * r

def P3_b_ok (s hF hZ W wG x u w2 dtot H : Nat) : Prop :=
  2 * H * x + 2 * hF * (dtot + w2) <= 2 * (W * (hZ + wG)) + 2 * s * x + 2 * H * u + hZ * hZ + 2 * hF * W

/-- Theorem 1 (The Monster Exact Identity & R0 + a + 2*x Conservation Identity):
    For ALL real-matroid Quotient-Matroid Filtration G_eq instances (`w_2 >= 0`):
      (A) `c_ef + a + x + 2*hZ = w_2 + Delta3 + 2*hF + W + 2*dz + def_ef`
      (B) `R_0 + a + 2*x + 3*hZ = 2*Delta3 + 3*dtot + 2*dz + def_ef`. -/
theorem monster_and_R0_a_2x_identities
    (r s hF hZ W x w2 R0 dtot z z2 dz c_ef ef Np def_ef a Delta3 : Nat)
    (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x)
    (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r) :
    (c_ef + a + x + 2 * hZ = w2 + Delta3 + 2 * hF + W + 2 * dz + def_ef) ∧
    (R0 + a + 2 * x + 3 * hZ = 2 * Delta3 + 3 * dtot + 2 * dz + def_ef) := by
  have h1 : (R0 + a + 2 * x + 3 * hZ) + (Np + z + 2 * z2 + 2 * c_ef) =
            (2 * Delta3 + 3 * dtot + 2 * dz + def_ef) + (Np + z + 2 * z2 + 2 * c_ef) := by
    have hL : (R0 + a + 2 * x + 3 * hZ) + (Np + z + 2 * z2 + 2 * c_ef) =
              (a + z + Np + R0) + 2 * x + 3 * hZ + 2 * (z2 + c_ef) := by
      let e : Nat -> Nat | 0 => R0 | 1 => a | 2 => x | 3 => hZ | 4 => Np | 5 => z | 6 => z2 | _ => c_ef
      exact pexpr_eq_of_norm e ((pv 0 + pv 1 + 2 * pv 2 + 3 * pv 3) + (pv 4 + pv 5 + 2 * pv 6 + 2 * pv 7))
        ((pv 1 + pv 5 + pv 4 + pv 0) + 2 * pv 2 + 3 * pv 3 + 2 * (pv 6 + pv 7)) rfl
    have hR2 : (2 * Delta3 + 3 * dtot + 2 * dz + def_ef) + (Np + z + 2 * z2 + 2 * c_ef) =
               2 * (Delta3 + 3 * dtot + c_ef) + (Np + def_ef) + 3 * hZ := by
      have h2dz : 2 * z2 + 2 * dz = 2 * hZ + 2 * dtot := by
        rw [← Nat.left_distrib, ← hdz, hz, Nat.left_distrib]
      have hA : (2 * Delta3 + 3 * dtot + 2 * dz + def_ef) + (Np + z + 2 * z2 + 2 * c_ef) =
                2 * Delta3 + 3 * dtot + 2 * c_ef + (Np + def_ef) + z + (2 * z2 + 2 * dz) := by
        let e : Nat -> Nat | 0 => Delta3 | 1 => dtot | 2 => dz | 3 => def_ef | 4 => Np | 5 => z | 6 => z2 | _ => c_ef
        exact pexpr_eq_of_norm e ((2 * pv 0 + 3 * pv 1 + 2 * pv 2 + pv 3) + (pv 4 + pv 5 + 2 * pv 6 + 2 * pv 7))
          (2 * pv 0 + 3 * pv 1 + 2 * pv 7 + (pv 4 + pv 3) + pv 5 + (2 * pv 6 + 2 * pv 2)) rfl
      rw [hA, h2dz, hz]
      let e : Nat -> Nat | 0 => Delta3 | 1 => dtot | 2 => c_ef | 3 => Np + def_ef | _ => hZ
      exact pexpr_eq_of_norm e (2 * pv 0 + 3 * pv 1 + 2 * pv 2 + pv 3 + (pv 4 + pv 1) + (2 * pv 4 + 2 * pv 1))
        (2 * (pv 0 + 3 * pv 1 + pv 2) + pv 3 + 3 * pv 4) rfl
    rw [hL, ha, ← hef, hR2, hD3, hdef_ef]
    let e : Nat -> Nat | 0 => r | 1 => x | 2 => hZ | _ => ef
    exact pexpr_eq_of_norm e (2 * pv 0 + 2 * pv 1 + 3 * pv 2 + 2 * pv 3) (2 * (pv 0 + pv 1) + 2 * pv 3 + 3 * pv 2) rfl
  have hB : R0 + a + 2 * x + 3 * hZ = 2 * Delta3 + 3 * dtot + 2 * dz + def_ef := add_right_cancel_p h1
  have hA_add : (c_ef + a + x + 2 * hZ) + (R0 + hF + hZ + Delta3 + 3 * dtot) =
                (w2 + Delta3 + 2 * hF + W + 2 * dz + def_ef) + (R0 + hF + hZ + Delta3 + 3 * dtot) := by
    have hL2 : (c_ef + a + x + 2 * hZ) + (R0 + hF + hZ + Delta3 + 3 * dtot) + x =
               (R0 + a + 2 * x + 3 * hZ) + (Delta3 + 3 * dtot + c_ef) + hF := by
      let e : Nat -> Nat | 0 => c_ef | 1 => a | 2 => x | 3 => hZ | 4 => R0 | 5 => hF | 6 => Delta3 | _ => dtot
      exact pexpr_eq_of_norm e (((pv 0 + pv 1 + pv 2 + 2 * pv 3) + (pv 4 + pv 5 + pv 3 + pv 6 + 3 * pv 7)) + pv 2)
        ((pv 4 + pv 1 + 2 * pv 2 + 3 * pv 3) + (pv 6 + 3 * pv 7 + pv 0) + pv 5) rfl
    have hR2 : (w2 + Delta3 + 2 * hF + W + 2 * dz + def_ef) + (R0 + hF + hZ + Delta3 + 3 * dtot) + x =
               (2 * Delta3 + 3 * dtot + 2 * dz + def_ef) + (s + hF + hZ + W + x) + hF := by
      rw [← hs]
      let e : Nat -> Nat | 0 => w2 | 1 => Delta3 | 2 => hF | 3 => W | 4 => dz | 5 => def_ef | 6 => R0 | 7 => hZ | 8 => dtot | _ => x
      exact pexpr_eq_of_norm e (((pv 0 + pv 1 + 2 * pv 2 + pv 3 + 2 * pv 4 + pv 5) + (pv 6 + pv 2 + pv 7 + pv 1 + 3 * pv 8)) + pv 9)
        ((2 * pv 1 + 3 * pv 8 + 2 * pv 4 + pv 5) + ((pv 6 + pv 2 + pv 0) + pv 2 + pv 7 + pv 3 + pv 9) + pv 2) rfl
    exact add_right_cancel_p (c := x) (by rw [hL2, hR2, hB, hD3, hr])
  exact ⟨add_right_cancel_p hA_add, hB⟩

/-- Theorem 2 (Universal P1_Ac_ed Exact Reduction Identity, Zero Inequality Loss):
    Eliminates `z`, `s`, `w_2`, and `def_ef` identically inside `P1_Ac_ed_ok` using Theorem 1(B). -/
theorem p1_Ac_ed_exact_reduction
    {r s hF hZ W wG x w2 R0 t dtot z z2 dz c_ef ef Np def_ef a Delta3 def_t : Nat}
    (hr : r = s + hF + hZ + W) (hs : R0 + hF + w2 = s)
    (hz : z = hZ + dtot) (hdz : z = z2 + dz) (hef : ef = z2 + c_ef)
    (hD3 : Delta3 + 3 * dtot + c_ef = r + x)
    (hdef_ef : Np + def_ef = 2 * ef) (ha : a + z + Np + R0 = 2 * r)
    (hred : hF * (a + 2 * hZ + 2 * x + t) + def_t <=
            W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) :
    P1_Ac_ed_ok r s hF hZ W wG x w2 R0 t dtot z def_ef a def_t := by
  have hB := (monster_and_R0_a_2x_identities r s hF hZ W x w2 R0 dtot z z2 dz c_ef ef Np def_ef a Delta3
    hr hs hz hdz hef hD3 hdef_ef ha).2
  have hid : (hF + r + dtot + w2 + z + s + def_ef + t) + (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) =
             (r + W + 2 * r) + (a + 2 * hZ + 2 * x + t) := by
    have h1 : (hF + r + dtot + w2 + z + s + def_ef + t) + (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) + R0 =
              (r + W + 2 * r) + (a + 2 * hZ + 2 * x + t) + R0 := by
      have hL : (hF + r + dtot + w2 + z + s + def_ef + t) + (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) + R0 =
                r + (R0 + hF + w2) + s + 2 * hF + 3 * W + hZ + (2 * Delta3 + 3 * dtot + 2 * dz + def_ef) + t := by
        rw [hz]
        let e : Nat -> Nat | 0 => hF | 1 => r | 2 => dtot | 3 => w2 | 4 => hZ | 5 => s | 6 => def_ef | 7 => t | 8 => W | 9 => dz | 10 => Delta3 | _ => R0
        exact pexpr_eq_of_norm e (((pv 0 + pv 1 + pv 2 + pv 3 + (pv 4 + pv 2) + pv 5 + pv 6 + pv 7) + (2 * pv 0 + 3 * pv 8 + pv 2 + 2 * pv 9 + 2 * pv 10)) + pv 11)
          (pv 1 + (pv 11 + pv 0 + pv 3) + pv 5 + 2 * pv 0 + 3 * pv 8 + pv 4 + (2 * pv 10 + 3 * pv 2 + 2 * pv 9 + pv 6) + pv 7) rfl
      rw [hL, hs, ← hB]
      have hR : (r + W + 2 * r) + (a + 2 * hZ + 2 * x + t) + R0 =
                r + 2 * (s + hF + hZ + W) + W + (R0 + a + 2 * x + 2 * hZ + t) := by
        rw [hr]
        let e : Nat -> Nat | 0 => s + hF + hZ + W | 1 => W | 2 => a | 3 => hZ | 4 => x | 5 => t | _ => R0
        exact pexpr_eq_of_norm e (((pv 0 + pv 1 + 2 * pv 0) + (pv 2 + 2 * pv 3 + 2 * pv 4 + pv 5)) + pv 6)
          (pv 0 + 2 * pv 0 + pv 1 + (pv 6 + pv 2 + 2 * pv 4 + 2 * pv 3 + pv 5)) rfl
      rw [hR]
      let e : Nat -> Nat | 0 => r | 1 => s | 2 => hF | 3 => W | 4 => hZ | 5 => R0 | 6 => a | 7 => x | _ => t
      exact pexpr_eq_of_norm e (pv 0 + pv 1 + pv 1 + 2 * pv 2 + 3 * pv 3 + pv 4 + (pv 5 + pv 6 + 2 * pv 7 + 3 * pv 4) + pv 8)
        (pv 0 + 2 * (pv 1 + pv 2 + pv 4 + pv 3) + pv 3 + (pv 5 + pv 6 + 2 * pv 7 + 2 * pv 4 + pv 8)) rfl
    exact add_right_cancel_p h1
  unfold P1_Ac_ed_ok
  have hadd : (hF * (hF + r + dtot + w2 + z + s + def_ef + t) + def_t) + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) <=
              (W * (hZ + wG) + x * R0 + a * w2 + hF * (r + W) + hF * (2 * r)) + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) := by
    have hL : (hF * (hF + r + dtot + w2 + z + s + def_ef + t) + def_t) + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) =
              hF * ((hF + r + dtot + w2 + z + s + def_ef + t) + (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) + def_t := by
      let e : Nat -> Nat | 0 => hF | 1 => hF + r + dtot + w2 + z + s + def_ef + t | 2 => def_t | _ => 2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3
      exact pexpr_eq_of_norm e ((pv 0 * pv 1 + pv 2) + pv 0 * pv 3) (pv 0 * (pv 1 + pv 3) + pv 2) rfl
    rw [hL, hid]
    have hL2 : hF * ((r + W + 2 * r) + (a + 2 * hZ + 2 * x + t)) + def_t =
               (hF * (a + 2 * hZ + 2 * x + t) + def_t) + (hF * (r + W) + hF * (2 * r)) := by
      let e : Nat -> Nat | 0 => hF | 1 => r + W | 2 => 2 * r | 3 => a + 2 * hZ + 2 * x + t | _ => def_t
      exact pexpr_eq_of_norm e (pv 0 * ((pv 1 + pv 2) + pv 3) + pv 4) ((pv 0 * pv 3 + pv 4) + (pv 0 * pv 1 + pv 0 * pv 2)) rfl
    have hR2 : (W * (hZ + wG) + x * R0 + a * w2 + hF * (r + W) + hF * (2 * r)) + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3) =
               (W * (hZ + wG) + x * R0 + a * w2 + hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)) + (hF * (r + W) + hF * (2 * r)) := by
      let e : Nat -> Nat | 0 => W * (hZ + wG) + x * R0 + a * w2 | 1 => hF * (r + W) | 2 => hF * (2 * r) | _ => hF * (2 * hF + 3 * W + dtot + 2 * dz + 2 * Delta3)
      exact pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2) + pv 3) ((pv 0 + pv 3) + (pv 1 + pv 2)) rfl
    rw [hL2, hR2]; exact add_le_add_right_p hred _
  exact le_of_add_le_add_right_p hadd

namespace Internal

/-- Reusable `P1_B_edm` def_t elimination: reduces `P1_B_edm_ok` to the 3x-scaled inequality
    `6*r*hF + 2*hZ*(r + x) + 3*(t + hF)*(x + 2*s + t) + 6*x*t <= 6*base0 + 6*hZ^2 + 6*x*s + 3*(t + hF)*(3*r)`. -/
theorem p1B_edm_of_scaled {r s hF hZ W wG x t dtot def_t : Nat}
    (hbud : 3 * dtot + 3 * hZ <= r + x) (hdef : def_t <= hZ * dtot)
    (hsc : 6 * r * hF + 2 * hZ * (r + x) + 3 * (t + hF) * (x + 2 * s + t) + 6 * x * t <=
           6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 3 * (t + hF) * (3 * r)) :
    P1_B_edm_ok r s hF hZ W wG x t def_t := by
  unfold P1_B_edm_ok
  have hD : 6 * def_t + 6 * (hZ * hZ) <= 2 * hZ * (r + x) :=
    Nat.le_trans (add_le_add_right_p (mul_le_mul_left_p 6 hdef) (6 * (hZ * hZ))) (by
      have h2 := mul_le_mul_left_p (2 * hZ) hbud
      let e0 : Nat -> Nat | 0 => hZ | 1 => dtot | _ => r + x
      have hL : 6 * (hZ * dtot) + 6 * (hZ * hZ) = 2 * hZ * (3 * dtot + 3 * hZ) :=
        pexpr_eq_of_norm e0 (6 * (pv 0 * pv 1) + 6 * (pv 0 * pv 0)) (2 * pv 0 * (3 * pv 1 + 3 * pv 0)) rfl
      rw [hL]; exact h2)
  have h3 : 3 * (2 * x * t + (t + hF) * (x + 2 * s + t) + 2 * hF * r + 2 * def_t) + 6 * (hZ * hZ) <=
            3 * (2 * (W * (hZ + wG)) + 2 * x * s + (t + hF) * (3 * r)) + 6 * (hZ * hZ) := by
    let e : Nat -> Nat | 0 => r | 1 => hF | 2 => def_t | 3 => t | 4 => x | 5 => s | 6 => hZ | _ => W * (hZ + wG)
    have hL : 3 * (2 * x * t + (t + hF) * (x + 2 * s + t) + 2 * hF * r + 2 * def_t) + 6 * (hZ * hZ) =
              (6 * def_t + 6 * (hZ * hZ)) + (6 * r * hF + 3 * (t + hF) * (x + 2 * s + t) + 6 * x * t) :=
      pexpr_eq_of_norm e (3 * (2 * pv 4 * pv 3 + (pv 3 + pv 1) * (pv 4 + 2 * pv 5 + pv 3) + 2 * pv 1 * pv 0 + 2 * pv 2) + 6 * (pv 6 * pv 6))
        ((6 * pv 2 + 6 * (pv 6 * pv 6)) + (6 * pv 0 * pv 1 + 3 * (pv 3 + pv 1) * (pv 4 + 2 * pv 5 + pv 3) + 6 * pv 4 * pv 3)) rfl
    have hM : 2 * hZ * (r + x) + (6 * r * hF + 3 * (t + hF) * (x + 2 * s + t) + 6 * x * t) =
              6 * r * hF + 2 * hZ * (r + x) + 3 * (t + hF) * (x + 2 * s + t) + 6 * x * t :=
      pexpr_eq_of_norm e (2 * pv 6 * (pv 0 + pv 4) + (6 * pv 0 * pv 1 + 3 * (pv 3 + pv 1) * (pv 4 + 2 * pv 5 + pv 3) + 6 * pv 4 * pv 3))
        (6 * pv 0 * pv 1 + 2 * pv 6 * (pv 0 + pv 4) + 3 * (pv 3 + pv 1) * (pv 4 + 2 * pv 5 + pv 3) + 6 * pv 4 * pv 3) rfl
    have hR : 6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 3 * (t + hF) * (3 * r) =
              3 * (2 * (W * (hZ + wG)) + 2 * x * s + (t + hF) * (3 * r)) + 6 * (hZ * hZ) :=
      pexpr_eq_of_norm e (6 * pv 7 + 6 * (pv 6 * pv 6) + 6 * pv 4 * pv 5 + 3 * (pv 3 + pv 1) * (3 * pv 0))
        (3 * (2 * pv 7 + 2 * pv 4 * pv 5 + (pv 3 + pv 1) * (3 * pv 0)) + 6 * (pv 6 * pv 6)) rfl
    rw [hL, ← hR]; exact Nat.le_trans (add_le_add_right_p hD _) (by rw [hM]; exact hsc)
  exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 2)) (le_of_add_le_add_right_p h3)

/-- Reusable concave-quadratic-in-`t` endpoint interpolation for `p1B_edm_of_scaled`:
    for any `t_lo <= t <= t_hi` and `hF <= s, x + s <= r`, proving the scaled inequality at
    `T = t_lo` and `T = t_hi` proves it for `T = t`! -/
theorem p1B_scaled_concave_t {r s hF hZ W wG x t t_lo t_hi : Nat}
    (hhs : hF <= s) (hx : x + s <= r) (hlo : t_lo <= t) (hhi : t <= t_hi)
    (h_tlo : 6 * r * hF + 2 * hZ * (r + x) + 3 * (t_lo + hF) * (x + 2 * s + t_lo) + 6 * x * t_lo <=
             6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 3 * (t_lo + hF) * (3 * r))
    (h_thi : 6 * r * hF + 2 * hZ * (r + x) + 3 * (t_hi + hF) * (x + 2 * s + t_hi) + 6 * x * t_hi <=
             6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 3 * (t_hi + hF) * (3 * r)) :
    6 * r * hF + 2 * hZ * (r + x) + 3 * (t + hF) * (x + 2 * s + t) + 6 * x * t <=
    6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 3 * (t + hF) * (3 * r) := by
  have hC_le : 9 * x + 6 * s + 3 * hF <= 9 * r := by
    have h1 := add_le_add_p (mul_le_mul_left_p 9 hx) (mul_le_mul_left_p 3 hhs)
    let e0 : Nat -> Nat | 0 => x | 1 => s | 2 => hF | _ => r
    have hL : (9 * x + 6 * s + 3 * hF) + 3 * s = 9 * (x + s) + 3 * hF :=
      pexpr_eq_of_norm e0 ((9 * pv 0 + 6 * pv 1 + 3 * pv 2) + 3 * pv 1) (9 * (pv 0 + pv 1) + 3 * pv 2) rfl
    exact le_of_add_le_add_right_p (c := 3 * s) (by rw [hL]; exact h1)
  cases exists_add_of_le_p hC_le with
  | intro C hC =>
      let BaseL := 6 * r * hF + 2 * hZ * (r + x) + 3 * hF * (x + 2 * s)
      let BaseR := 6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 9 * r * hF
      have hIdL : ∀ (T : Nat), (3 * BaseL + (3 * T) * (3 * T)) + (9 * x + 6 * s + 3 * hF) * (3 * T) =
            3 * (6 * r * hF + 2 * hZ * (r + x) + 3 * (T + hF) * (x + 2 * s + T) + 6 * x * T) := fun T => by
        let e : Nat -> Nat | 0 => r | 1 => hF | 2 => hZ | 3 => T | 4 => s | _ => x
        exact pexpr_eq_of_norm e ((3 * (6 * pv 0 * pv 1 + 2 * pv 2 * (pv 0 + pv 5) + 3 * pv 1 * (pv 5 + 2 * pv 4)) + (3 * pv 3) * (3 * pv 3)) + (9 * pv 5 + 6 * pv 4 + 3 * pv 1) * (3 * pv 3))
          (3 * (6 * pv 0 * pv 1 + 2 * pv 2 * (pv 0 + pv 5) + 3 * (pv 3 + pv 1) * (pv 5 + 2 * pv 4 + pv 3) + 6 * pv 5 * pv 3)) rfl
      have hIdR : ∀ (T : Nat), (3 * BaseR + C * (3 * T)) + (9 * x + 6 * s + 3 * hF) * (3 * T) =
            3 * (6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 3 * (T + hF) * (3 * r)) := fun T => by
        have h9r : (9 * x + 6 * s + 3 * hF) * (3 * T) + C * (3 * T) = 9 * r * (3 * T) := by rw [← right_distrib_p, hC]
        let e2 : Nat -> Nat | 0 => 6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s | 1 => r | 2 => hF | 3 => C * (3 * T) | 4 => (9 * x + 6 * s + 3 * hF) * (3 * T) | _ => T
        have h1 : (3 * BaseR + C * (3 * T)) + (9 * x + 6 * s + 3 * hF) * (3 * T) =
                  3 * BaseR + ((9 * x + 6 * s + 3 * hF) * (3 * T) + C * (3 * T)) :=
          pexpr_eq_of_norm e2 ((3 * (pv 0 + 9 * pv 1 * pv 2) + pv 3) + pv 4) (3 * (pv 0 + 9 * pv 1 * pv 2) + (pv 4 + pv 3)) rfl
        rw [h1, h9r]
        exact pexpr_eq_of_norm e2 (3 * (pv 0 + 9 * pv 1 * pv 2) + 9 * pv 1 * (3 * pv 5))
          (3 * (pv 0 + 3 * (pv 5 + pv 2) * (3 * pv 1))) rfl
      have hto_q : ∀ (T : Nat),
          (6 * r * hF + 2 * hZ * (r + x) + 3 * (T + hF) * (x + 2 * s + T) + 6 * x * T <=
           6 * (W * (hZ + wG)) + 6 * (hZ * hZ) + 6 * x * s + 3 * (T + hF) * (3 * r)) ->
          3 * BaseL + (3 * T) * (3 * T) <= 3 * BaseR + C * (3 * T) := fun T h =>
        le_of_add_le_add_right_p (by rw [hIdL T, hIdR T]; exact mul_le_mul_left_p 3 h)
      have hmid := concave_quad_le_of_endpoints_p (mul_le_mul_left_p 3 hlo) (mul_le_mul_left_p 3 hhi) (hto_q _ h_tlo) (hto_q _ h_thi)
      have hadd := add_le_add_right_p hmid ((9 * x + 6 * s + 3 * hF) * (3 * t))
      rw [hIdL t, hIdR t] at hadd
      exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 2)) hadd

/-- Universal weighted disjunction extractor: if `1 <= u + v` and `u*L1 + v*L2 <= u*R1 + v*R2`,
    then `L1 <= R1 ∨ L2 <= R2`. -/
theorem comb_or_of_weighted_p {u v L1 R1 L2 R2 : Nat}
    (hpos : 1 <= u + v) (hcomb : u * L1 + v * L2 <= u * R1 + v * R2) :
    L1 <= R1 ∨ L2 <= R2 := by
  cases Nat.le_total L1 R1 with
  | inl h1 => exact Or.inl h1
  | inr h1 =>
      cases v with
      | zero =>
          rw [Nat.add_zero] at hpos
          rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at hcomb
          exact Or.inl (le_of_mul_le_mul_left_p hpos hcomb)
      | succ v' =>
          refine Or.inr (le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p v')) ?_)
          have hstep := Nat.le_trans (add_le_add_right_p (mul_le_mul_left_p u h1) ((v' + 1) * L2)) hcomb
          exact le_of_add_le_add_left_p hstep

end Internal

end TrevIuEffectiveQuarterTower
