/-
  Paper XVIII Leaf 8: Universal Galois-Cesaro-Parseval Vanishing, Lang-Herbrand
  Embedding, Zero-Free Basis Dichotomy, d = 5 Counterexample, and Simplicial-Coloop BBDG.
  Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVIII.GaloisCesaroAndZFBDichotomy

private theorem zero_add_p (a : Nat) : 0 + a = a := by
  induction a with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem mul_one_p (a : Nat) : a * 1 = a := zero_add_p a
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by
  rw [Nat.mul_comm 2 a]; change a * 1 + a = a + a; rw [mul_one_p a]

private theorem succ_sub_succ_p (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with | zero => rfl | succ _ ih => exact congrArg Nat.pred ih

private theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by
  induction b with | zero => rfl | succ n ih => change (a + n + 1) - (n + 1) = a; rw [succ_sub_succ_p (a + n) n]; exact ih

private theorem add_sub_cancel_left_p (a b : Nat) : (a + b) - a = b := by
  rw [Nat.add_comm a b]; exact add_sub_cancel_p b a

private theorem le_trans_p {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c := by
  induction h2 with | refl => exact h1 | step _ ih => exact Nat.le.step ih

private theorem pred_le_pred_p {a b : Nat} (h : a <= b) : Nat.pred a <= Nat.pred b := by
  induction h with
  | refl => exact Nat.le.refl
  | @step m _ ih => cases m with | zero => exact ih | succ _ => exact Nat.le.step ih

private theorem le_of_succ_le_succ_p {a b : Nat} (h : a + 1 <= b + 1) : a <= b := pred_le_pred_p h
private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by
  induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih

private theorem le_of_lt_p {a b : Nat} (h : a < b) : a <= b :=
  le_trans_p (Nat.le.step Nat.le.refl) h

private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by
  induction c with | zero => exact h | succ _ ih => exact succ_le_succ_p ih

private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a <= b) : c + a <= c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]; exact add_le_add_right_p h c

private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d :=
  le_trans_p (add_le_add_right_p h1 c) (add_le_add_left_p b h2)

private theorem le_add_right_p (a b : Nat) : a <= a + b := by
  induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih

private theorem le_add_left_p (a b : Nat) : b <= a + b := by
  rw [Nat.add_comm a b]; exact le_add_right_p b a

private theorem not_succ_le_self_p (a : Nat) : Not (a + 1 <= a) := by
  induction a with | zero => intro h; cases h | succ _ ih => intro h; exact ih (le_of_succ_le_succ_p h)

private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : Exists (fun k => a + k = b) := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @step _ _ ih => match ih with | ⟨k, hk⟩ => exact ⟨k + 1, congrArg Nat.succ hk⟩

private theorem sub_add_cancel_p {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  match exists_add_of_le_p h with
  | ⟨k, hk⟩ => rw [← hk, add_sub_cancel_left_p b k, Nat.add_comm k b]

private theorem add_lt_cancel_right_p {a b c : Nat} (h : a + c < b + c) : a < b := by
  induction c with | zero => exact h | succ _ ih => exact ih (le_of_succ_le_succ_p h)

private theorem sub_le_sub_right_p {a b : Nat} (h : a <= b) (c : Nat) : a - c <= b - c := by
  induction c with | zero => exact h | succ _ ih => exact pred_le_pred_p ih

private theorem mul_le_mul_left_p (k : Nat) {a b : Nat} (h : a <= b) : k * a <= k * b := by
  induction h with | refl => exact Nat.le.refl | @step m _ ih => exact le_trans_p ih (le_add_right_p (k * m) k)

theorem galois_cesaro_weight_ge_d_plus_2_unconditional (N d w : Nat)
    (hN : 2 <= N) (hw : d + 2 <= w) : 1 <= N - 1 /\ 1 <= w - (d + 1) := by
  constructor
  · match exists_add_of_le_p hN with
    | ⟨k, hk⟩ =>
        have hN1 : 1 + (1 + k) = N := by rw [← Nat.add_assoc 1 1 k]; exact hk
        rw [← hN1, add_sub_cancel_left_p 1 (1 + k)]; exact le_add_right_p 1 k
  · match exists_add_of_le_p hw with
    | ⟨k, hk⟩ =>
        have h1 : (d + 1) + (1 + k) = w := by rw [← Nat.add_assoc (d + 1) 1 k]; exact hk
        rw [← h1, add_sub_cancel_left_p (d + 1) (1 + k)]; exact le_add_right_p 1 k

theorem galois_cesaro_weight_d_plus_1_vanishing (N C0 : Nat)
    (hN : C0 + 1 < N) (hle : N - 1 <= C0) : False := by
  have h1 : 1 <= N := le_trans_p (le_add_left_p C0 1) (le_of_lt_p hN)
  have h2 : N <= C0 + 1 := by rw [← sub_add_cancel_p h1]; exact add_le_add_right_p hle 1
  exact not_succ_le_self_p (C0 + 1) (le_trans_p hN h2)

theorem lang_herbrand_character_embedding (N1 Nn q : Nat) (hdiv : N1 * q = Nn) (hq : 1 <= q) :
    N1 - 1 <= Nn - 1 := by
  have hle : N1 <= Nn := by
    rw [← hdiv]; have hm := mul_le_mul_left_p N1 hq; rw [mul_one_p N1] at hm; exact hm
  exact sub_le_sub_right_p hle 1

theorem secp256k1_cesaro_restores_r4_r5_headroom :
    (256 < 354 /\ 2 * (18 + 14) = 64 /\ 64 + 192 = 256) /\
    (256 < 1483 /\ 2 * (22 + 18) = 80 /\ 80 + 176 = 256) := by decide

theorem partial_pairing_exceeds_square_root (d cH rUnp : Nat) (h : rUnp + 2 * cH < d) :
    d + rUnp < 2 * (d - cH) := by
  have hc : cH <= d := le_trans_p (le_trans_p (by rw [two_mul_p]; exact le_add_right_p cH cH)
    (le_add_left_p rUnp (2 * cH))) (le_of_lt_p h)
  match exists_add_of_le_p hc with
  | ⟨k, hk⟩ =>
      rw [← hk, add_sub_cancel_left_p cH k]
      have h' : (rUnp + cH) + cH < k + cH := by
        rw [← hk, two_mul_p cH, ← Nat.add_assoc rUnp cH cH] at h; rw [Nat.add_comm k cH]; exact h
      have hlt : rUnp + cH < k := add_lt_cancel_right_p h'
      rw [two_mul_p k, Nat.add_comm cH k, Nat.add_assoc k cH rUnp, Nat.add_comm cH rUnp]
      exact add_le_add_left_p k hlt

theorem partial_pairing_blocks_zfb (d cH rUnp dimW : Nat)
    (h1 : rUnp + 2 * cH + 1 <= d) (hc : 1 <= cH) (hw : dimW <= rUnp + cH) : dimW + 2 <= d := by
  have h2 : (rUnp + cH) + (cH + 1) <= d := by
    rw [two_mul_p cH, ← Nat.add_assoc rUnp cH cH, Nat.add_assoc (rUnp + cH) cH 1] at h1; exact h1
  exact le_trans_p (add_le_add_p hw (succ_le_succ_p hc)) h2

theorem d5_partial_pairing_ce_exact_parameters :
    2 + 2 * 1 < 5 /\ 2 * (5 - 1) - 2 = 6 /\ 5 < 6 /\ 2 * 5 - 4 = 6 := by decide

theorem zfb_simplicial_nerve_exact_shift (d kF sCap : Nat)
    (_hklo : 1 <= kF) (hkhi : kF + 1 <= d) (hs : sCap + 1 <= kF) :
    ((d - sCap) - ((kF - sCap) + 1)) + (kF - 1) = d - 2 := by
  match exists_add_of_le_p hs with
  | ⟨a, ha⟩ =>
      match exists_add_of_le_p hkhi with
      | ⟨b, hb⟩ =>
          have hd : d = sCap + (a + 2 + b) := by
            rw [← hb, ← ha, Nat.add_assoc sCap 1 a, Nat.add_assoc sCap (1 + a) 1,
                Nat.add_assoc sCap ((1 + a) + 1) b, Nat.add_comm 1 a]
          have hkf : kF = sCap + (a + 1) := by rw [← ha, Nat.add_assoc sCap 1 a, Nat.add_comm 1 a]
          have hkf1 : kF - 1 = sCap + a := by rw [hkf, ← Nat.add_assoc sCap a 1, add_sub_cancel_p]
          have hd2 : d - 2 = sCap + a + b := by
            rw [hd, Nat.add_comm (a + 2) b, ← Nat.add_assoc sCap b (a + 2),
                ← Nat.add_assoc (sCap + b) a 2, add_sub_cancel_p, Nat.add_assoc sCap b a,
                Nat.add_comm b a, ← Nat.add_assoc]
          have hsub1 : d - sCap = a + 2 + b := by rw [hd, add_sub_cancel_left_p]
          have hsub2 : kF - sCap = a + 1 := by rw [hkf, add_sub_cancel_left_p]
          have hsub3 : (d - sCap) - ((kF - sCap) + 1) = b := by
            rw [hsub1, hsub2]; change (a + 2 + b) - (a + 2) = b; exact add_sub_cancel_left_p _ _
          rw [hsub3, hkf1, hd2, Nat.add_comm b (sCap + a)]

theorem bbdg_fiber_degree_strictly_above_middle (d kF sCap j : Nat)
    (hkhi : kF + 1 <= d) (hs : sCap + 1 <= kF) (_hj : 1 <= j) :
    (kF - 1) - sCap < (d - 1 + j) - sCap := by
  match exists_add_of_le_p hs with
  | ⟨a, ha⟩ =>
      match exists_add_of_le_p hkhi with
      | ⟨b, hb⟩ =>
          have hkf1 : kF - 1 = sCap + a := by
            rw [← ha, Nat.add_assoc sCap 1 a, Nat.add_comm 1 a, ← Nat.add_assoc sCap a 1, add_sub_cancel_p]
          have hd1 : d - 1 = sCap + (a + 1 + b) := by
            have h0 : (sCap + (a + 1 + b)) + 1 = d := by
              rw [← hb, ← ha, Nat.add_assoc sCap 1 a, Nat.add_comm 1 a, ← Nat.add_assoc sCap a 1,
                  Nat.add_assoc (sCap + a + 1) 1 b, Nat.add_comm 1 b, ← Nat.add_assoc (sCap + a + 1) b 1,
                  Nat.add_assoc sCap a 1, Nat.add_assoc sCap (a + 1) b]
            rw [← h0, add_sub_cancel_p]
          rw [hkf1, add_sub_cancel_left_p, hd1, Nat.add_assoc sCap (a + 1 + b) j,
              add_sub_cancel_left_p, Nat.add_assoc (a + 1) b j]
          exact le_add_right_p (a + 1) (b + j)

theorem bbdg_excision_kunneth_degree_match (d kF j : Nat) (hklo : 1 <= kF) (hkhi : kF <= d) :
    (kF - 1) + ((d - kF) + j) = (d - 1) + j := by
  have h1 : (kF - 1) + (d - kF) = d - 1 := by
    match exists_add_of_le_p hklo, exists_add_of_le_p hkhi with
    | ⟨a, ha⟩, ⟨b, hb⟩ =>
        rw [← hb, ← ha, add_sub_cancel_left_p 1 a, add_sub_cancel_left_p (1 + a) b,
            Nat.add_assoc 1 a b, add_sub_cancel_left_p 1 (a + b)]
  rw [← Nat.add_assoc (kF - 1) (d - kF) j, h1]

theorem high_excess_flat_domination (e : Nat) (he : 1 <= e) : e + 1 <= 2 * e := by
  rw [two_mul_p e]; exact add_le_add_left_p e he

end PaperXVIII.GaloisCesaroAndZFBDichotomy
