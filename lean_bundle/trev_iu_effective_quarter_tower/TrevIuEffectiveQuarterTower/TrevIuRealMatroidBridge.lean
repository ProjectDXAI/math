-- End-to-End Real-Matroid Bridge (Section 4) Pillar II.2 (Theorem 10):
-- Exact Real-Matroid Structural Derivation from Max-Degree-First + TREV-IU(k0) Peeling
-- (including `d_L < r` slack `e_rem >= 0` at `x = 0`) to ALL hypotheses of Section 3 `AllW2GeqInstance`
-- and the exact 2-step reverse peeling conservation identity.
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.AllW2Formulas

namespace TrevIuEffectiveQuarterTower


open TrevIuEffectiveQuarterTower.Internal

private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def rev_id_core_pair : PExpr × PExpr :=
  let pS := pv 0; let pHF := pv 1; let pHZ := pv 2; let pDU := pv 3; let pWG := pv 4
  let pR := pS + pHF + pHZ + (pDU + pWG)
  ((pR * pR + pR * pS + pDU * (pR + pDU)) + pR * pHF + (pHZ + pWG) * (2 * pR),
   (2 * pR * pR + pDU * pDU + (pDU + pWG) * (pHZ + pWG)) + (pHZ + pWG) * (pS + pHF + pHZ))

private theorem rev_id_core_ok : normExpr rev_id_core_pair.1 = normExpr rev_id_core_pair.2 := rfl

/-- Theorem 10 (Real-Matroid Max-Degree-First + `TREV-IU(k0)` Structural Derivation):
    From raw real-matroid incidence counts (including arbitrary `d_L <= r + x` with slack
    `e_rem = (r + x) - d_L >= 0`, covering `d_L < r` at `x = 0`), derives:
      1. `2*hF <= N_p` (from `hF <= lenB <= lenA`, `N_p = lenA + lenB`),
      2. `a + z + N_p + R_0 = 2*r` (from vertex disjointness `z + N_p + R_0 <= u_0 <= 2*r`),
      3. `Delta3 + 3*dtot + c_ef = r + x` and `3*hZ <= Delta3`,
      4. Exact 4-line `TREV-IU(k0)` inequality at `tr := trevCutoffTriple Delta3 hZ` for `1 <= hZ`,
      5. Exact 2-step reverse peeling identity `B0 + (phi1 + phi2) + r*hF + def_t = 2*r^2 + dU^2 + W*(hZ + wG)`
         and `def_t <= YZ*dtot + dg*dB` for `YZ + dg = hZ`. -/
theorem real_matroid_trev_iu_structural_derivation
    (r s dU hF hZ wG W x R0 lenA lenB Np u0 z dtot dstar dB dB_le d_gt h1 h2 gam_le YZ AY B_le
     z_le z_gt c_ef dL Delta3 B0 phi1 phi2 def_t : Nat)
    (hW : W = dU + wG)
    (hr : r = s + hF + hZ + W)
    (hNp : Np = lenA + lenB)
    (hBA : lenB <= lenA)
    (hhFB : hF <= lenB)
    (hu0_le : u0 <= 2 * r)
    (hdisj : z + Np + R0 <= u0)
    (_hB_split : B_le = gam_le + dB_le)
    (hh1 : h1 = YZ + gam_le)
    (hhZ : hZ = h1 + h2)
    (hdB : dB = dB_le + d_gt)
    (hdt : dtot = dstar + dB)
    (hzle : z_le = h1 + dB_le + dstar)
    (hzgt : z_gt = h2 + d_gt)
    (hz : z = z_le + z_gt)
    (hdL_le : dL <= r + x)
    (h3z : 3 * z + c_ef <= dL)
    (hB0 : B0 = r * r + r * s + dU * (r + dU))
    (hphi1 : phi1 + YZ * (z + (s + hF)) = YZ * (2 * r))
    (hphi2 : phi2 + (hZ - YZ) * ((hZ - YZ) + dB + (s + hF + YZ)) + wG * (s + hF + hZ) = ((hZ - YZ) + wG) * (2 * r))
    (hdef : def_t = YZ * dstar + hZ * dB)
    (hD3_def : Delta3 + 3 * dtot + c_ef = r + x)
    (htrev_lin : ∀ k0, 1 <= hZ -> k0 = (trevCutoffTriple Delta3 hZ).2.1 ->
      AY + dB_le + h1 <= (k0 + 1) * YZ ∧ 3 * z_le + (k0 + 1) * z_gt + c_ef <= dL) :
    (2 * hF <= Np) ∧
    (∃ a, a + z + Np + R0 = 2 * r) ∧
    (z = hZ + dtot ∧ (1 <= hZ -> 3 * hZ <= Delta3)) ∧
    (1 <= hZ ->
      let tr := trevCutoffTriple Delta3 hZ
      (tr.1 + 1) * (AY + dB) + (tr.2.1 + 1) * hZ <= (tr.1 + 1) * (tr.2.1 + 1) * YZ + Delta3) ∧
    (B0 + (phi1 + phi2) + r * hF + def_t = 2 * r * r + dU * dU + W * (hZ + wG)) ∧
    (∀ dg, YZ + dg = hZ -> def_t <= YZ * dtot + dg * dB) := by
  have h2hF : 2 * hF <= Np := by
    rw [hNp]; have h1 := add_le_add_p (Nat.le_trans hhFB hBA) hhFB
    rw [← Nat.two_mul] at h1; exact h1
  have ha_ex : ∃ a, a + z + Np + R0 = 2 * r := by
    cases exists_add_of_le_p (Nat.le_trans hdisj hu0_le) with
    | intro a ha =>
        refine ⟨a, ?_⟩
        rw [← ha]
        let e : Nat -> Nat | 0 => a | 1 => z | 2 => Np | _ => R0
        exact pexpr_eq_of_norm e (pv 0 + pv 1 + pv 2 + pv 3) ((pv 1 + pv 2 + pv 3) + pv 0) rfl
  have hz_eq : z = hZ + dtot := by
    rw [hz, hzle, hzgt, hhZ, hdt, hdB]
    let e : Nat -> Nat | 0 => h1 | 1 => dB_le | 2 => dstar | 3 => h2 | _ => d_gt
    exact pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2) + (pv 3 + pv 4)) ((pv 0 + pv 3) + (pv 2 + (pv 1 + pv 4))) rfl
  have hYZ_le : YZ <= hZ := by
    rw [hhZ, hh1]; let e : Nat -> Nat | 0 => YZ | 1 => gam_le | _ => h2
    exact pexpr_le_of_norm e (pv 0) ((pv 0 + pv 1) + pv 2) rfl
  have h3hZ_pf : 1 <= hZ -> 3 * hZ <= Delta3 := by
    intro _
    have h3z_rx : 3 * z + c_ef <= r + x := Nat.le_trans h3z hdL_le
    rw [hz_eq, ← hD3_def] at h3z_rx
    let e : Nat -> Nat | 0 => hZ | 1 => dtot | 2 => c_ef | _ => Delta3
    have hL : 3 * (hZ + dtot) + c_ef = 3 * hZ + (3 * dtot + c_ef) :=
      pexpr_eq_of_norm e (3 * (pv 0 + pv 1) + pv 2) (3 * pv 0 + (3 * pv 1 + pv 2)) rfl
    have hR : Delta3 + 3 * dtot + c_ef = Delta3 + (3 * dtot + c_ef) := by rw [Nat.add_assoc]
    rw [hL, hR] at h3z_rx; exact le_of_add_le_add_right_p h3z_rx
  have h3hZ_and_master : (1 <= hZ -> 3 * hZ <= Delta3) ∧
      (1 <= hZ -> let tr := trevCutoffTriple Delta3 hZ
        (tr.1 + 1) * (AY + dB) + (tr.2.1 + 1) * hZ <= (tr.1 + 1) * (tr.2.1 + 1) * YZ + Delta3) := by
    refine ⟨h3hZ_pf, ?_⟩
    intro hhZ1
    dsimp only
    let tr := trevCutoffTriple Delta3 hZ
    have htr_k : tr.2.1 = tr.1 + 3 := (trevCutoffTriple_spec hhZ1 (h3hZ_pf hhZ1)).1
    have hlin := htrev_lin tr.2.1 hhZ1 rfl
    have hbud := Nat.le_trans hlin.2 hdL_le
    have hm1 := mul_le_mul_left_p (tr.1 + 1) hlin.1
    have hcomb := add_le_add_p hm1 hbud
    rw [hzle, hzgt, ← hD3_def, htr_k] at hcomb
    apply le_of_add_le_add_right_p (c := 3 * dtot + c_ef)
    change ((tr.1 + 1) * (AY + dB) + (tr.2.1 + 1) * hZ) + (3 * dtot + c_ef) <=
           ((tr.1 + 1) * (tr.2.1 + 1) * YZ + Delta3) + (3 * dtot + c_ef)
    rw [htr_k, hhZ, hdt, hdB]
    let e : Nat -> Nat
      | 0 => tr.1 | 1 => AY | 2 => dB_le | 3 => d_gt | 4 => h1 | 5 => h2
      | 6 => dstar | 7 => YZ | 8 => Delta3 | _ => c_ef
    have hL : ((tr.1 + 1) * (AY + (dB_le + d_gt)) + (tr.1 + 3 + 1) * (h1 + h2)) + (3 * (dstar + (dB_le + d_gt)) + c_ef) =
              (tr.1 + 1) * (AY + dB_le + h1) + (3 * (h1 + dB_le + dstar) + ((tr.1 + 3) + 1) * (h2 + d_gt) + c_ef) :=
      pexpr_eq_of_norm e
        (((pv 0 + 1) * (pv 1 + (pv 2 + pv 3)) + (pv 0 + 3 + 1) * (pv 4 + pv 5)) + (3 * (pv 6 + (pv 2 + pv 3)) + pv 9))
        ((pv 0 + 1) * (pv 1 + pv 2 + pv 4) + (3 * (pv 4 + pv 2 + pv 6) + ((pv 0 + 3) + 1) * (pv 5 + pv 3) + pv 9)) rfl
    have hR : ((tr.1 + 1) * (tr.1 + 3 + 1) * YZ + Delta3) + (3 * (dstar + (dB_le + d_gt)) + c_ef) =
              (tr.1 + 1) * ((tr.1 + 3 + 1) * YZ) + (Delta3 + 3 * (dstar + (dB_le + d_gt)) + c_ef) :=
      pexpr_eq_of_norm e
        (((pv 0 + 1) * (pv 0 + 3 + 1) * pv 7 + pv 8) + (3 * (pv 6 + (pv 2 + pv 3)) + pv 9))
        ((pv 0 + 1) * ((pv 0 + 3 + 1) * pv 7) + (pv 8 + 3 * (pv 6 + (pv 2 + pv 3)) + pv 9)) rfl
    rw [hdt, hdB] at hcomb
    rw [hL, hR]; exact hcomb
  have hrev_id : B0 + (phi1 + phi2) + r * hF + def_t = 2 * r * r + dU * dU + W * (hZ + wG) := by
    cases exists_add_of_le_p hYZ_le with
    | intro dg hdg =>
        have hsub : hZ - YZ = dg := by rw [← hdg, Nat.add_comm YZ dg, add_sub_cancel_p]
        rw [hsub] at hphi2
        have hdef_split : def_t = YZ * dtot + dg * dB := by
          rw [hdef, ← hdg, hdt]
          let e : Nat -> Nat | 0 => YZ | 1 => dg | 2 => dstar | _ => dB
          exact pexpr_eq_of_norm e (pv 0 * pv 2 + (pv 0 + pv 1) * pv 3) (pv 0 * (pv 2 + pv 3) + pv 1 * pv 3) rfl
        have hsum_phi : (phi1 + phi2) + (YZ * (z + (s + hF)) + dg * (dg + dB + (s + hF + YZ)) + wG * (s + hF + hZ)) =
                        (hZ + wG) * (2 * r) := by
          let e : Nat -> Nat | 0 => phi1 | 1 => phi2 | 2 => YZ * (z + (s + hF)) | 3 => dg * (dg + dB + (s + hF + YZ)) | _ => wG * (s + hF + hZ)
          have hL : (phi1 + phi2) + (YZ * (z + (s + hF)) + dg * (dg + dB + (s + hF + YZ)) + wG * (s + hF + hZ)) =
                    (phi1 + YZ * (z + (s + hF))) + (phi2 + dg * (dg + dB + (s + hF + YZ)) + wG * (s + hF + hZ)) :=
            pexpr_eq_of_norm e ((pv 0 + pv 1) + (pv 2 + pv 3 + pv 4)) ((pv 0 + pv 2) + (pv 1 + pv 3 + pv 4)) rfl
          rw [hL, hphi1, hphi2, ← hdg]
          let e2 : Nat -> Nat | 0 => YZ | 1 => dg | 2 => wG | _ => r
          exact pexpr_eq_of_norm e2 (pv 0 * (2 * pv 3) + (pv 1 + pv 2) * (2 * pv 3)) (((pv 0 + pv 1) + pv 2) * (2 * pv 3)) rfl
        have hneg_eq : YZ * (z + (s + hF)) + dg * (dg + dB + (s + hF + YZ)) + wG * (s + hF + hZ) =
                       (hZ + wG) * (s + hF + hZ) + def_t := by
          rw [hz_eq, hdef_split, ← hdg]
          let e : Nat -> Nat | 0 => YZ | 1 => dg | 2 => dtot | 3 => s | 4 => hF | 5 => dB | _ => wG
          exact pexpr_eq_of_norm e
            (pv 0 * (((pv 0 + pv 1) + pv 2) + (pv 3 + pv 4)) + pv 1 * (pv 1 + pv 5 + (pv 3 + pv 4 + pv 0)) + pv 6 * (pv 3 + pv 4 + (pv 0 + pv 1)))
            (((pv 0 + pv 1) + pv 6) * (pv 3 + pv 4 + (pv 0 + pv 1)) + (pv 0 * pv 2 + pv 1 * pv 5)) rfl
        apply add_right_cancel_p (c := (hZ + wG) * (s + hF + hZ))
        have hL2 : (B0 + (phi1 + phi2) + r * hF + def_t) + (hZ + wG) * (s + hF + hZ) =
                   B0 + r * hF + ((phi1 + phi2) + ((hZ + wG) * (s + hF + hZ) + def_t)) := by
          let e : Nat -> Nat | 0 => B0 | 1 => phi1 + phi2 | 2 => r * hF | 3 => def_t | _ => (hZ + wG) * (s + hF + hZ)
          exact pexpr_eq_of_norm e ((pv 0 + pv 1 + pv 2 + pv 3) + pv 4) (pv 0 + pv 2 + (pv 1 + (pv 4 + pv 3))) rfl
        rw [hL2, ← hneg_eq, hsum_phi, hB0, hr, hW]
        let e : Nat -> Nat | 0 => s | 1 => hF | 2 => hZ | 3 => dU | _ => wG
        exact pexpr_eq_of_norm e rev_id_core_pair.1 rev_id_core_pair.2 rev_id_core_ok
  have hdef_dg : ∀ dg, YZ + dg = hZ -> def_t <= YZ * dtot + dg * dB := fun dg hdg => by
    rw [hdef, ← hdg, hdt]
    let e : Nat -> Nat | 0 => YZ | 1 => dg | 2 => dstar | _ => dB
    exact pexpr_le_of_norm e (pv 0 * pv 2 + (pv 0 + pv 1) * pv 3) (pv 0 * (pv 2 + pv 3) + pv 1 * pv 3) rfl
  exact ⟨h2hF, ha_ex, ⟨hz_eq, h3hZ_and_master.1⟩, h3hZ_and_master.2, hrev_id, hdef_dg⟩

end TrevIuEffectiveQuarterTower
