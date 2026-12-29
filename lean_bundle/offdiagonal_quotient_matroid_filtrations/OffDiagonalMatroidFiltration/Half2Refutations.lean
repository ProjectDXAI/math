-- Off-Diagonal Quotient-Matroid Filtration Suite Pillar III.2 (Theorems 16-18):
-- Exact Integer Refutations of reduced four-bound, Shell-Free Six-Bound max(P1..P6),
-- and Unrelaxed 30-Shell Single-Block {P1..P6} in high-gamma regime (Zero Axioms, Pure Nat).
import OffDiagonalMatroidFiltration.Half2CubicAndBudget

namespace OffDiagonalMatroidFiltration

open OffDiagonalMatroidFiltration.Internal

/-- Theorem 16 (Exact Integer Refutation of reduced four-bound system at m = 0, r = 100000):
    Every reduced four-bound constraint holds (gam = 6*XZ, bud = 87006 <= 100000, cubic 8*B^3 <= 9*XZ*(B+Wdiff)^2,
    D1_2 = 4291784 >= 0), yet ALL FOUR bounds fail strictly (2*P1_A1 = -5172760, 2*P3m_b = -325820,
    2*P4_b = -4831260, 2*P5_A1 = -649288), while dropped 2*P2_b = +6019620 > 0. -/
theorem reduced_four_bound_m0_exact_integer_refutation :
    let r := 100000; let XZ := 92; let gam := 552; let dB := 5491; let dstar := 9472
    let hF := 26; let H := 28; let cef := 52; let Wdiff := 40133
    let hZ := XZ + gam; let B := gam + dB; let dtot := dstar + dB
    let bud := 3 * XZ + 3 * gam + 3 * dB + Wdiff + 3 * dstar + cef
    let u := hF + hZ; let b := r - dtot; let M0 := r - dtot
    let D1_pos := 2 * H * (M0 - u); let D1_neg := hZ * hZ + H * hZ; let D1_2 := D1_pos - D1_neg
    let D2 := XZ * dstar + hZ * dB
    (gam = 6 * XZ) ∧ (bud = 87006) ∧ (bud <= r) ∧ (hF <= XZ + dstar + cef) ∧
    (8 * (B * B * B) <= 9 * XZ * ((B + Wdiff) * (B + Wdiff))) ∧
    (D1_neg <= D1_pos) ∧ (D1_2 = 4291784) ∧ (D2 = 4407628) ∧
    (2 * hF * (2 * b) + 5172760 = 2 * hF * (hF + r) + 2 * D2) ∧
    (2 * H * u + hZ * hZ + 325820 = 2 * hF * dtot) ∧
    (2 * H * M0 + 4831260 = 2 * D2 + 2 * hF * dtot) ∧
    (2 * hF * (2 * b) + 649288 = 2 * hF * (hF + r) + D1_2) ∧
    (2 * XZ * (2 * XZ) + 2 * D2 + 2 * hF * dtot + 6019620 = 2 * XZ * b) := by
  exact ⟨rfl, rfl, nat_le_of_ble_true rfl, nat_le_of_ble_true rfl, nat_le_of_ble_true rfl,
    nat_le_of_ble_true rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 17 (Exact Integer Refutation of Shell-Free Six-Bound max(P1..P6) at m = 0, r = 1000000):
    Every shell-free six-bound constraint holds (6*XZ <= gam, bud = 995212 <= 1000000,
    8*B^3 <= 9*XZ*(B+Wdiff)^2, D1_2 = 103590100 >= 0, M0 = b = 772175), yet ALL SIX bounds
    2*P1..2*P6 are strictly negative (max = -23104000 < 0)! -/
theorem shell_free_six_bound_m0_exact_integer_refutation :
    let r := 1000000; let XZ := 65; let gam := 1955; let dB := 17825; let dstar := 210000
    let hF := 70; let H := 70; let cef := 140; let Wdiff := 305537
    let hZ := XZ + gam; let B := gam + dB; let dtot := dstar + dB
    let bud := 3 * XZ + 3 * gam + 3 * dB + Wdiff + 3 * dstar + cef
    let u := hF + hZ; let b := r - dtot; let M0 := r - dtot
    let D1_pos := 2 * H * (M0 - u); let D1_neg := hZ * hZ + H * hZ; let D1_2 := D1_pos - D1_neg
    let D2 := XZ * dstar + hZ * dB
    let Dmin_2 := if D1_2 <= 2 * D2 then D1_2 else 2 * D2
    (6 * XZ <= gam) ∧ (bud = 995212) ∧ (bud <= r) ∧ (hF <= XZ + dstar + cef) ∧
    (8 * (B * B * B) <= 9 * XZ * ((B + Wdiff) * (B + Wdiff))) ∧
    (D1_neg <= D1_pos) ∧ (D1_2 = 103590100) ∧ (D2 = 49656500) ∧
    (2 * hF * (2 * b) + 23113800 = 2 * hF * (hF + r) + 2 * D2) ∧
    (2 * XZ * b + 30842650 = 2 * XZ * (2 * XZ) + 2 * D2 + 2 * hF * dtot) ∧
    (2 * H * M0 + 27381100 = D1_2 + 2 * hF * dtot) ∧
    (2 * H * M0 + 23104000 = 2 * D2 + 2 * hF * dtot) ∧
    (2 * hF * (2 * b) + 27390900 = 2 * hF * (hF + r) + D1_2) ∧
    (2 * H * b + 23104000 = Dmin_2 + 2 * hF * dtot) := by
  exact ⟨nat_le_of_ble_true rfl, rfl, nat_le_of_ble_true rfl, nat_le_of_ble_true rfl, nat_le_of_ble_true rfl,
    nat_le_of_ble_true rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Internal

def shX (k : Nat) : Nat := if k == 2 then 65 else 0
def shGam (k : Nat) : Nat := if k == 3 then 65 else if 4 <= k && k <= 30 then 70 else 0
def shDB (k : Nat) : Nat := if 4 <= k && k <= 26 then (k - 2) * 65 - 70 else 0
def shDstar (k : Nat) : Nat := if k == 3 then 210000 else 0
def shH (k : Nat) : Nat := shX k + shGam k
def shB (k : Nat) : Nat := shGam k + shDB k
def shD (k : Nat) : Nat := shDstar k + shDB k

def sumUpto (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => sumUpto f n + f (n + 1)

def sumFromTo (f : Nat -> Nat) (lo hi : Nat) : Nat :=
  sumUpto (fun k => if lo <= k then f k else 0) hi

def allLemma1Ok : Nat -> Bool
  | 0 => true
  | n + 1 => allLemma1Ok n && (if 2 <= n + 1 then Nat.ble (shB (n + 1)) (((n + 1) - 2) * 65) else true)

def shEdgeTot : Nat :=
  3 * (shX 2 + shDstar 2) + sumFromTo (fun k => k * (shX k + shDstar k + shB k)) 3 30 + 75

def shDefF : Nat :=
  sumFromTo (fun k => shH k * sumFromTo shD k 30) 2 30

def shDefIU : Nat :=
  sumFromTo (fun k => shX k * sumFromTo shDstar k 30) 2 30 + sumFromTo shH 2 30 * sumFromTo shDB 2 30

def maxUpto (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => let m := maxUpto f n; let v := f (n + 1); if m <= v then v else m

def shBestM0_2 : Nat :=
  maxUpto (fun k => if 2 <= k && 0 < shH k then 2 * shH k * 772175 - (k - 1) * shH k * shH k else 0) 30

def shBestB_2 : Nat :=
  maxUpto (fun k => if 2 <= k && 0 < shH k then 2 * shH k * (772175 - (k - 1) * shH k) else 0) 30

end Internal

/-- Theorem 18 (Exact Unrelaxed 30-Shell Integer Refutation of Single-Block {P1..P6}):
    Explicitly verifies the 30-shell vector (k = 2..30, r = 1000000):
    (a) Exact shell sums: XZ = 65, gam = 1955, hZ = 2020, dB = 17825, dstar = 210000, dtot = 227825.
    (b) Shell-capacity bound B_k <= (k-2)*XZ holds at EVERY single shell k = 2..30.
    (c) Exact unrelaxed total edge count 995750 <= 1000000.
    (d) Exact unrelaxed deficits def_f_exact = 49194850 and def_iu_exact = 49656500.
    (e) ALL SIX exact unrelaxed single-block bounds 2*P1_ex..2*P6_ex are strictly negative
        (max = -22190500 < 0), proving closing high-gamma regime requires a new inequality beyond {P1..P6}! -/
theorem unrelaxed_30shell_six_bound_exact_integer_refutation :
    let r := 1000000; let hF := 70; let XZ := 65; let dtot := 227825; let b := 772175
    let defF := shDefF; let defIU := shDefIU
    let bestM0 := shBestM0_2; let bestB := shBestB_2
    let defMin := if defF <= defIU then defF else defIU
    (sumFromTo shX 2 30 = 65) ∧ (sumFromTo shGam 2 30 = 1955) ∧
    (sumFromTo shDB 2 30 = 17825) ∧ (sumFromTo shDstar 2 30 = 210000) ∧
    (allLemma1Ok 30 = true) ∧ (shEdgeTot = 995750) ∧ (shEdgeTot <= r) ∧
    (defF = 49194850) ∧ (defIU = 49656500) ∧
    (2 * hF * (2 * b) + 23113800 = 2 * hF * (hF + r) + 2 * defIU) ∧
    (2 * XZ * b + 30842650 = 2 * XZ * (2 * XZ) + 2 * defIU + 2 * hF * dtot) ∧
    (bestM0 + 22195400 = 2 * defF + 2 * hF * dtot) ∧
    (bestM0 + 23118700 = 2 * defIU + 2 * hF * dtot) ∧
    (2 * hF * (2 * b) + 22190500 = 2 * hF * (hF + r) + 2 * defF) ∧
    (bestB + 22210100 = 2 * defMin + 2 * hF * dtot) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, nat_le_of_ble_true rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end OffDiagonalMatroidFiltration
