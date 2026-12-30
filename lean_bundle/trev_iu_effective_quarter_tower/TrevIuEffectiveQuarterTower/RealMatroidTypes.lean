-- End-to-End Real-Matroid Bridge (Section 4) Pillar III.1a:
-- Concrete Real-Matroid `G_eq` Instance Structures (`Rall >= s` and `Rall < s`).
-- Zero external imports, zero sorry, literal [] axioms.
import TrevIuEffectiveQuarterTower.P1P2AbelBridge

namespace TrevIuEffectiveQuarterTower

open TrevIuEffectiveQuarterTower.Internal

/-- Discrete incidence-and-potential record interface for `G_eq` (`Rall >= s`, `d_L <= 2*r - s`,
    ALL `w_2 >= 0`, BOTH halves, arbitrary shell depth `Delta >= 2`). Encodes the peeling,
    shell-spreading, and clamped Abel-sum inequalities extracted externally from representable matroids. -/
structure RealMatroidGeqGeS : Type where
  r : Nat
  s : Nat
  dU : Nat
  hF : Nat
  hZ : Nat
  wG : Nat
  W : Nat
  x : Nat
  u : Nat
  w2 : Nat
  R0 : Nat
  t : Nat
  dtot : Nat
  z : Nat
  z2 : Nat
  dz : Nat
  c_ef : Nat
  ef : Nat
  lenA : Nat
  lenB : Nat
  Np : Nat
  def_ef : Nat
  u0 : Nat
  dL : Nat
  Delta3 : Nat
  dstar : Nat
  dB : Nat
  dB_le : Nat
  d_gt : Nat
  h1 : Nat
  h2 : Nat
  gam_le : Nat
  B_le : Nat
  z_le : Nat
  z_gt : Nat
  YZ : Nat
  AY : Nat
  H : Nat
  m : Nat
  wstar : Nat
  mAB : Nat
  M0 : Nat
  B0 : Nat
  Phi_F : Nat
  phi1_rev : Nat
  phi2_rev : Nat
  Phi_filt_upper : Nat
  def_t : Nat
  phi_top : Nat
  shs : List (Nat × Nat)
  hs_list : List Nat
  hs_rest : List Nat
  cs : List Nat
  -- Structural real-matroid conservation
  hW : W = dU + wG
  hr : r = s + hF + hZ + W
  hs : R0 + hF + w2 = s
  hxu : x + u = hF + hZ + W
  hdz : z = z2 + dz
  hef : ef = z2 + c_ef
  hNp : Np = lenA + lenB
  hBA : lenB <= lenA
  hhFB : hF <= lenB
  hdef_ef : Np + def_ef = 2 * ef
  hu0_le : u0 <= 2 * r
  hdisj : z + Np + R0 <= u0
  hB_split : B_le = gam_le + dB_le
  hh1 : h1 = YZ + gam_le
  hhZ : hZ = h1 + h2
  hdB : dB = dB_le + d_gt
  hdt : dtot = dstar + dB
  hzle : z_le = h1 + dB_le + dstar
  hzgt : z_gt = h2 + d_gt
  hz_parts : z = z_le + z_gt
  hdL_le : dL <= r + x
  h3z : 3 * z + c_ef <= dL
  hD3_def : Delta3 + 3 * dtot + c_ef = r + x
  hHs : H <= s
  hHhZ : H <= hZ
  hYZ_s : YZ <= s
  ht_s : t <= s
  hB0 : B0 = r * r + r * s + dU * (r + dU)
  -- TREV-IU(k0) linear blocking-slope + tail edge budget + 2-step reverse peeling
  htrev_lin : ∀ k0, 1 <= hZ -> k0 = (trevCutoffTriple Delta3 hZ).2.1 ->
    AY + dB_le + h1 <= (k0 + 1) * YZ ∧ 3 * z_le + (k0 + 1) * z_gt + c_ef <= dL
  hphi1_rev : phi1_rev + YZ * (z + (s + hF)) = YZ * (2 * r)
  hphi2_rev : phi2_rev + (hZ - YZ) * ((hZ - YZ) + dB + (s + hF + YZ)) + wG * (s + hF + hZ) = ((hZ - YZ) + wG) * (2 * r)
  hdef_t : def_t = YZ * dstar + hZ * dB
  -- Arbitrary-Delta `List` Nested Filtration & Shell-Spreading
  hsh_H : sumH shs = hZ
  hsh_D : sumD shs = dtot
  hsh_le : allLeH H shs
  hhs_sum : listSumN hs_list = hZ
  hhs_w : weightedSumN 1 hs_list = weightedHFrom 1 shs
  hhs_le : allLeN H hs_list
  hhs_rest_le : allLeN H hs_rest
  hhs_rest_sum : H + listSumN hs_rest = listSumN hs_list
  hmw : m <= wstar
  hSh_ge : wstar * H + weightedSumN 1 hs_rest <= weightedHFrom 1 shs
  hM0 : M0 + dtot + mAB = r + hF + W
  hsh_bud : weightedDFrom 1 shs + weightedHFrom 1 shs + hZ + dtot + mAB <= r + x
  hfilt_upper : Phi_filt_upper + filtNegSum (s + hF) shs + wG * (s + hF + hZ) = 2 * r * (hZ + wG)
  -- Real-matroid Abel rank-drop lower bounds on `[1, s + hF]`
  hPhi_P1A : x * R0 + (2 * r - (z + Np + R0)) * w2 + sharedBasisClampedSum (r + W) (dtot + w2) hF + phi_top <= Phi_F
  hPhi_P1B : 2 * x * (s - t) + (t + hF) * (3 * r) <= 2 * Phi_F + (t + hF) * (x + 2 * s + t)
  hcs_len : cs.length = YZ
  hcs_nd : isNondecN cs
  hcs_AY : listSumN cs <= 2 * AY
  hPhi_P2 : (s - YZ) * x + discreteYStarClampedSum x (r + W) (dtot + w2) 0 cs + phi_top <= Phi_F
  hPhi_P3 : (s - H) * x + shellClampedSum x M0 m H + phi_top <= Phi_F
  htop_b : hF * (r + W) <= phi_top + hF * (dtot + w2)
  htop_ced : hF * (2 * r) <= phi_top + hF * (z + s + def_ef + t)
  htop_cedm : hF * (3 * r) <= 2 * phi_top + hF * (x + 2 * s + t)

/-- Discrete incidence-and-potential record interface for the `G_eq` boundary regime `Rall < s`
    (`hF = 0`, closed via exact shell absorption + `P3`). -/
structure RealMatroidGeqLtS : Type where
  r : Nat
  s : Nat
  Rall : Nat
  s_gap : Nat
  dU : Nat
  wG : Nat
  W : Nat
  hZ_raw : Nat
  hZ_p : Nat
  x : Nat
  u : Nat
  z : Nat
  dtot_raw : Nat
  dtot_p : Nat
  H_p : Nat
  m : Nat
  wstar : Nat
  mAB : Nat
  M0 : Nat
  B0 : Nat
  Phi_s : Nat
  Phi_filt_upper : Nat
  shs_above : List (Nat × Nat)
  hs_list : List Nat
  hs_rest : List Nat
  hW : W = dU + wG
  hs_gap : Rall + s_gap = s
  hhZ_split : hZ_raw = s_gap + hZ_p
  hr : r = Rall + hZ_raw + W
  hz : z = hZ_raw + dtot_raw
  hdt_p : dtot_p = dtot_raw + s_gap
  hxu : x + u = hZ_p + W
  hM0 : M0 + dtot_p + mAB = r + W
  hB0 : B0 = r * r + r * s + dU * (r + dU)
  hHs : H_p <= s
  hsh_H : sumH shs_above = hZ_p
  hsh_D : sumD shs_above = dtot_p
  hsh_le : allLeH H_p shs_above
  hhs_sum : listSumN hs_list = hZ_p
  hhs_w : weightedSumN 1 hs_list = weightedHFrom 1 shs_above
  hhs_le : allLeN H_p hs_list
  hhs_rest_le : allLeN H_p hs_rest
  hhs_rest_sum : H_p + listSumN hs_rest = listSumN hs_list
  hmw : m <= wstar
  hSh_ge : wstar * H_p + weightedSumN 1 hs_rest <= weightedHFrom 1 shs_above
  hsh_bud : weightedDFrom 1 shs_above + weightedHFrom 1 shs_above + hZ_p + dtot_p + mAB <= r + x
  hfilt_upper : Phi_filt_upper + filtNegSum s shs_above + wG * (s + hZ_p) = 2 * r * (hZ_p + wG)
  hPhi_P3 : (s - H_p) * x + shellClampedSum x M0 m H_p <= Phi_s

end TrevIuEffectiveQuarterTower
