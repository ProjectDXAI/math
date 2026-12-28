/-
  Paper XXXI (Leaf 6): Complete Zero-Axiom Proof of Lebesgue's (1869) Theorem
  `y^2 != x^3 + 7` Over All Integers (`x >= 0`, `x = -1`, and `x <= -2`).
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
-/

namespace PaperXXXI.Lebesgue1869Complete

private theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true | 0 => rfl | n + 1 => nat_beq_refl n
private theorem nat_ne_of_beq {a b : Nat} (hb : Nat.beq a b = false) (h : a = b) : False := by
  have ht := nat_beq_refl b; rw [h] at hb; rw [hb] at ht; exact nomatch ht
private theorem nSuccInj {a b : Nat} (h : a + 1 = b + 1) : a = b := congrArg Nat.pred h
private theorem nAddLeftCancel : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by rw [Nat.succ_add, Nat.succ_add] at h; exact nAddLeftCancel (nSuccInj h)
private theorem nRightDistrib (a b c : Nat) : (a + b) * c = a * c + b * c := by rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem nMulAssoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, nMulAssoc a b c, Nat.left_distrib]
private theorem nAddSwap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc, ← Nat.add_assoc]
private theorem nLeOrGt (a b : Nat) : a ≤ b ∨ b < a := by cases Nat.le_total a b with | inl h => exact Or.inl h | inr h => cases Nat.decEq a b with | isTrue e => exact Or.inl (e ▸ Nat.le.refl) | isFalse ne => exact Or.inr (Nat.lt_of_le_of_ne h (fun e => ne e.symm))
private theorem nEqOrLt {a b : Nat} (h : a ≤ b) : a = b ∨ a < b := by cases Nat.decEq a b with | isTrue e => exact Or.inl e | isFalse ne => exact Or.inr (Nat.lt_of_le_of_ne h ne)
private theorem nExistsAdd {x y : Nat} (h : x ≤ y) : ∃ r : Nat, y = x + r := by induction h with | refl => exact ⟨0, rfl⟩ | step _ ih => let ⟨r, hr⟩ := ih; exact ⟨r + 1, congrArg Nat.succ hr⟩
private theorem nLeAddLeft (a b : Nat) : b ≤ a + b := by rw [Nat.add_comm a b]; exact Nat.add_le_add_left (Nat.zero_le a) b

def ndvd (d n : Nat) : Prop := ∃ k : Nat, n = d * k
def ncong (q a b : Nat) : Prop := ∃ u v : Nat, a + q * u = b + q * v
def isPrimeNat (q : Nat) : Prop := 2 ≤ q ∧ ∀ d : Nat, ndvd d q → d = 1 ∨ d = q

private theorem ndvd_refl (n : Nat) : ndvd n n := ⟨1, (Nat.mul_one n).symm⟩
private theorem ndvd_trans {a b c : Nat} (h1 : ndvd a b) (h2 : ndvd b c) : ndvd a c := let ⟨k1, e1⟩ := h1; let ⟨k2, e2⟩ := h2; ⟨k1 * k2, by rw [e2, e1, nMulAssoc]⟩
private theorem ndvd_mul_left {d a : Nat} (b : Nat) (h : ndvd d a) : ndvd d (b * a) := let ⟨k, e⟩ := h; ⟨b * k, by rw [e, ← nMulAssoc, Nat.mul_comm b d, nMulAssoc]⟩
private theorem ndvd_mul_right {d a : Nat} (b : Nat) (h : ndvd d a) : ndvd d (a * b) := let ⟨k, e⟩ := h; ⟨k * b, by rw [e, nMulAssoc]⟩
private theorem ndvd_add_right_rev {d a b : Nat} (h1 : ndvd d (a + b)) (h2 : ndvd d a) : ndvd d b := by
  let ⟨k1, e1⟩ := h1; let ⟨k2, e2⟩ := h2
  cases d with | zero => rw [Nat.zero_mul] at e1 e2; rw [e2, Nat.zero_add] at e1; exact ⟨0, e1⟩ | succ m => match nLeOrGt k2 k1 with
    | Or.inl hle => let ⟨r, hr⟩ := nExistsAdd hle; refine ⟨r, ?_⟩; rw [e2, hr, Nat.left_distrib] at e1; exact nAddLeftCancel e1
    | Or.inr hgt =>
      exfalso; have hst := Nat.mul_le_mul_left (m + 1) hgt; rw [Nat.mul_succ] at hst
      have hlt : (m + 1) * k1 < (m + 1) * k2 := Nat.le_trans (by rw [Nat.add_succ]; exact Nat.succ_le_succ (Nat.add_le_add_left (Nat.zero_le m) _)) hst
      exact Nat.lt_irrefl _ (Nat.le_trans hlt (by rw [← e1, e2]; exact Nat.add_le_add_left (Nat.zero_le b) _))

private theorem ncong_refl (q a : Nat) : ncong q a a := ⟨0, 0, rfl⟩
private theorem ncong_symm {q a b : Nat} (h : ncong q a b) : ncong q b a := let ⟨u, v, e⟩ := h; ⟨v, u, e.symm⟩
private theorem ncong_trans {q a b c : Nat} (h1 : ncong q a b) (h2 : ncong q b c) : ncong q a c := by
  let ⟨u1, v1, e1⟩ := h1; let ⟨u2, v2, e2⟩ := h2; refine ⟨u1 + u2, v1 + v2, ?_⟩
  have hs : (a + q * u1) + (b + q * u2) = (b + q * v1) + (c + q * v2) := by rw [e1, e2]
  rw [nAddSwap a (q * u1) b (q * u2), Nat.add_comm a b, Nat.add_assoc, ← Nat.left_distrib, nAddSwap b (q * v1) c (q * v2), Nat.add_assoc, ← Nat.left_distrib] at hs
  exact nAddLeftCancel hs
private theorem ncong_add {q a b c d : Nat} (h1 : ncong q a b) (h2 : ncong q c d) : ncong q (a + c) (b + d) := by
  let ⟨u1, v1, e1⟩ := h1; let ⟨u2, v2, e2⟩ := h2; refine ⟨u1 + u2, v1 + v2, ?_⟩
  have hs : (a + q * u1) + (c + q * u2) = (b + q * v1) + (d + q * v2) := by rw [e1, e2]
  rw [Nat.left_distrib, Nat.left_distrib, ← nAddSwap a (q * u1) c (q * u2), ← nAddSwap b (q * v1) d (q * v2)]; exact hs
private theorem ncong_mul_left {q a b : Nat} (c : Nat) (h : ncong q a b) : ncong q (c * a) (c * b) := by
  let ⟨u, v, e⟩ := h; refine ⟨c * u, c * v, ?_⟩; have h1 := congrArg (fun x => c * x) e
  have hm : ∀ k : Nat, c * (q * k) = q * (c * k) := fun k => by rw [← nMulAssoc c q k, Nat.mul_comm c q, nMulAssoc]
  rw [Nat.left_distrib, Nat.left_distrib, hm u, hm v] at h1; exact h1
private theorem ncong_mul {q a b c d : Nat} (h1 : ncong q a b) (h2 : ncong q c d) : ncong q (a * c) (b * d) := ncong_trans (ncong_mul_left a h2) (by rw [Nat.mul_comm a d, Nat.mul_comm b d]; exact ncong_mul_left d h1)
private theorem ncong_of_dvd {q a : Nat} (h : ndvd q a) : ncong q a 0 := let ⟨k, e⟩ := h; ⟨0, k, by rw [Nat.mul_zero, Nat.zero_add, e]; rfl⟩
private theorem ndvd_of_ncong_zero {q a : Nat} (h : ncong q a 0) : ndvd q a := by let ⟨u, v, e⟩ := h; rw [Nat.zero_add, Nat.add_comm a (q * u)] at e; exact ndvd_add_right_rev ⟨v, e⟩ ⟨u, rfl⟩

private def divMod (d : Nat) : Nat → Nat × Nat
  | 0 => (0, 0) | a + 1 => match Nat.beq ((divMod d a).2 + 1) d with | true => ((divMod d a).1 + 1, 0) | false => ((divMod d a).1, (divMod d a).2 + 1)
private theorem nat_eq_of_beq : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)
private theorem divMod_spec (d : Nat) (hd : 0 < d) : ∀ a : Nat, a = d * (divMod d a).1 + (divMod d a).2 ∧ (divMod d a).2 < d
  | 0 => ⟨by change 0 = d * 0 + 0; rw [Nat.mul_zero], hd⟩
  | a + 1 => by
    have ih := divMod_spec d hd a; unfold divMod
    cases hb : Nat.beq ((divMod d a).2 + 1) d with
    | true => have heq := nat_eq_of_beq _ _ hb; have hs : a + 1 = d * (divMod d a).1 + ((divMod d a).2 + 1) := congrArg Nat.succ ih.1; rw [heq, ← Nat.mul_succ] at hs; exact ⟨hs, hd⟩
    | false => refine ⟨congrArg Nat.succ ih.1, ?_⟩; match nEqOrLt ih.2 with | Or.inl e => exact False.elim (nat_ne_of_beq hb e) | Or.inr hlt => exact hlt
private theorem divMod_lt_contra {d q1 r1 q2 r2 : Nat} (hr1 : r1 < d) (hlt : q1 < q2) (he : d * q1 + r1 = d * q2 + r2) : False := by
  have h1 : d * q1 + d ≤ d * q2 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d hlt
  have h3 : d * q2 ≤ d * q1 + r1 := by rw [he]; exact Nat.add_le_add_left (Nat.zero_le r2) (d * q2)
  exact Nat.lt_irrefl _ (Nat.le_trans (Nat.add_le_add_left hr1 (d * q1)) (Nat.le_trans h1 h3))
private theorem rem_eq_of_ncong {d a b : Nat} (hd : 0 < d) (h : ncong d a b) : (divMod d a).2 = (divMod d b).2 := by
  let ⟨u, v, e⟩ := h; have ⟨ha, hra⟩ := divMod_spec d hd a; have ⟨hb, hrb⟩ := divMod_spec d hd b
  have heq : d * ((divMod d a).1 + u) + (divMod d a).2 = d * ((divMod d b).1 + v) + (divMod d b).2 := by
    rw [Nat.left_distrib, Nat.left_distrib, Nat.add_assoc, Nat.add_comm (d * u), ← Nat.add_assoc, ← ha, Nat.add_assoc, Nat.add_comm (d * v), ← Nat.add_assoc, ← hb]; exact e
  match nLeOrGt ((divMod d a).1 + u) ((divMod d b).1 + v) with
  | Or.inl hle => match nEqOrLt hle with | Or.inl eq => rw [eq] at heq; exact nAddLeftCancel heq | Or.inr hlt => exact False.elim (divMod_lt_contra hra hlt heq)
  | Or.inr hgt => exact False.elim (divMod_lt_contra hrb hgt heq.symm)
private theorem ndvd_of_rem_zero {d a : Nat} (hd : 0 < d) (h : (divMod d a).2 = 0) : ndvd d a := ⟨(divMod d a).1, by have hs := (divMod_spec d hd a).1; rw [h] at hs; exact hs⟩
private theorem rem_zero_of_ndvd {d a : Nat} (hd : 0 < d) (h : ndvd d a) : (divMod d a).2 = 0 := rem_eq_of_ncong hd (ncong_of_dvd h)

private def minDivGo (n : Nat) : Nat → Nat → Nat | 0, _ => n | f + 1, d => match (divMod d n).2 with | 0 => d | _ + 1 => minDivGo n f (d + 1)
private theorem minDivGo_dvd (n : Nat) : ∀ f d : Nat, 0 < d → ndvd (minDivGo n f d) n
  | 0, _, _ => ndvd_refl n | f + 1, d, hd => by unfold minDivGo; cases h : (divMod d n).2 with | zero => exact ndvd_of_rem_zero hd h | succ _ => exact minDivGo_dvd n f (d + 1) (Nat.succ_le_succ (Nat.zero_le d))
private theorem minDivGo_ge (n : Nat) (hn : 2 ≤ n) : ∀ f d : Nat, 2 ≤ d → 2 ≤ minDivGo n f d
  | 0, _, _ => hn | f + 1, d, hd => by unfold minDivGo; cases (divMod d n).2 with | zero => exact hd | succ _ => exact minDivGo_ge n hn f (d + 1) (Nat.le.step hd)
private theorem minDivGo_no_smaller (n : Nat) : ∀ f d k : Nat, d ≤ k → k < d + f → k < minDivGo n f d → (divMod k n).2 ≠ 0
  | 0, d, k, hdk, hklt, _ => False.elim (Nat.lt_irrefl k (Nat.le_trans hklt hdk))
  | f + 1, d, k, hdk, hklt, hkm => by
    unfold minDivGo at hkm; cases h : (divMod d n).2 with
    | zero => rw [h] at hkm; exact False.elim (Nat.lt_irrefl k (Nat.le_trans hkm hdk))
    | succ m => rw [h] at hkm; match nEqOrLt hdk with | Or.inl e => rw [← e, h]; exact nat_ne_of_beq rfl | Or.inr hlt => exact minDivGo_no_smaller n f (d + 1) k hlt (by rw [Nat.succ_add, ← Nat.add_succ]; exact hklt) hkm
private theorem minDivGo_le (n : Nat) : ∀ f d : Nat, 0 < d → d ≤ n → minDivGo n f d ≤ n
  | 0, _, _, _ => Nat.le.refl | f + 1, d, hd, hdn => by
    unfold minDivGo; cases h : (divMod d n).2 with | zero => exact hdn | succ _ =>
      match nEqOrLt hdn with | Or.inl e => rw [e] at h hd; rw [rem_zero_of_ndvd hd (ndvd_refl n)] at h; exact False.elim (nat_ne_of_beq rfl h) | Or.inr hlt => exact minDivGo_le n f (d + 1) (Nat.succ_le_succ (Nat.zero_le d)) hlt
private theorem minDiv_is_prime {n : Nat} (hn : 2 ≤ n) : isPrimeNat (minDivGo n n 2) ∧ ndvd (minDivGo n n 2) n := by
  have h2 : 0 < 2 := Nat.succ_le_succ (Nat.zero_le 1)
  have hdvd := minDivGo_dvd n n 2 h2; have hge := minDivGo_ge n hn n 2 Nat.le.refl; have hle := minDivGo_le n n 2 h2 hn
  refine ⟨⟨hge, fun d hdn => ?_⟩, hdvd⟩; have hd_n := ndvd_trans hdn hdvd
  cases d with | zero => let ⟨k, hk⟩ := hdn; rw [Nat.zero_mul] at hk; rw [hk] at hge; exact False.elim (Nat.not_succ_le_zero 1 hge) | succ m => cases m with
    | zero => exact Or.inl rfl
    | succ r =>
      have hdm : r + 2 ≤ minDivGo n n 2 := by let ⟨k, hk⟩ := hdn; cases k with | zero => rw [Nat.mul_zero] at hk; rw [hk] at hge; exact False.elim (Nat.not_succ_le_zero 1 hge) | succ j => rw [hk, Nat.mul_succ]; exact nLeAddLeft _ (r + 2)
      match nEqOrLt hdm with
      | Or.inl e => exact Or.inr e
      | Or.inr hlt => exact False.elim (minDivGo_no_smaller n n 2 (r + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r))) (Nat.le_trans hlt (Nat.le_trans hle (nLeAddLeft 2 n))) hlt (rem_zero_of_ndvd (Nat.succ_le_succ (Nat.zero_le _)) hd_n))

private theorem euclid_aux (q b : Nat) (hq : isPrimeNat q) : ∀ bound a : Nat, a < bound → 0 < a → a < q → ndvd q (a * b) → ndvd q b
  | 0, _, hlt, _, _, _ => False.elim (Nat.not_succ_le_zero _ hlt)
  | bound + 1, a, hlt, ha, haq, hab => by
    have ⟨hdiv, hrlt⟩ := divMod_spec a ha q; cases hr : (divMod a q).2 with
    | zero => match hq.2 a (ndvd_of_rem_zero ha hr) with | Or.inl e => rw [e, Nat.one_mul] at hab; exact hab | Or.inr e => rw [e] at haq; exact False.elim (Nat.lt_irrefl q haq)
    | succ m =>
      have hsum : (divMod a q).1 * (a * b) + (divMod a q).2 * b = q * b := by have h1 := congrArg (fun x => x * b) hdiv.symm; rw [nRightDistrib, Nat.mul_comm a (divMod a q).1, nMulAssoc] at h1; exact h1
      exact euclid_aux q b hq bound (divMod a q).2 (Nat.le_trans hrlt (Nat.le_of_succ_le_succ hlt)) (by rw [hr]; exact Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_trans hrlt (Nat.le_of_succ_le_succ (Nat.le.step haq))) (ndvd_add_right_rev (by rw [hsum]; exact ndvd_mul_right b (ndvd_refl q)) (ndvd_mul_left (divMod a q).1 hab))
private theorem euclid_prime_dvd_mul {q a b : Nat} (hq : isPrimeNat q) (h : ndvd q (a * b)) : ndvd q a ∨ ndvd q b := by
  have hqp : 0 < q := Nat.le_trans (Nat.le.step Nat.le.refl) hq.1; have ⟨hdiv, hlt⟩ := divMod_spec q hqp a
  cases hr : (divMod q a).2 with
  | zero => exact Or.inl (ndvd_of_rem_zero hqp hr)
  | succ m =>
    have hsum : q * ((divMod q a).1 * b) + (divMod q a).2 * b = a * b := by have h1 := congrArg (fun x => x * b) hdiv.symm; rw [nRightDistrib, nMulAssoc] at h1; exact h1
    exact Or.inr (euclid_aux q b hq q (divMod q a).2 hlt (by rw [hr]; exact Nat.succ_le_succ (Nat.zero_le m)) hlt (ndvd_add_right_rev (by rw [hsum]; exact h) ⟨_, rfl⟩))

private theorem mod4_cases (n : Nat) : (∃ k, n = 4 * k + 0) ∨ (∃ k, n = 4 * k + 1) ∨ (∃ k, n = 4 * k + 2) ∨ (∃ k, n = 4 * k + 3) := by
  have ⟨hs, hlt⟩ := divMod_spec 4 (Nat.succ_le_succ (Nat.zero_le 3)) n
  cases hr : (divMod 4 n).2 with | zero => exact Or.inl ⟨_, by rw [hr] at hs; exact hs⟩ | succ r1 => cases r1 with | zero => exact Or.inr (Or.inl ⟨_, by rw [hr] at hs; exact hs⟩) | succ r2 => cases r2 with
    | zero => exact Or.inr (Or.inr (Or.inl ⟨_, by rw [hr] at hs; exact hs⟩))
    | succ r3 => cases r3 with | zero => exact Or.inr (Or.inr (Or.inr ⟨_, by rw [hr] at hs; exact hs⟩)) | succ r4 => rw [hr] at hlt; exact False.elim (Nat.not_succ_le_zero r4 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hlt)))))
private theorem ncong4_of_eq {n k r : Nat} (h : n = 4 * k + r) : ncong 4 n r := ⟨0, k, by rw [Nat.mul_zero, Nat.add_zero, Nat.add_comm r, h]⟩
private theorem exists_prime_3mod4_aux : ∀ b n : Nat, n < b → (∃ k, n = 4 * k + 3) → ∃ q, isPrimeNat q ∧ ndvd q n ∧ ∃ r, q = 4 * r + 3
  | 0, _, hlt, _ => False.elim (Nat.not_succ_le_zero _ hlt)
  | b + 1, n, hlt, ⟨k, hk⟩ => by
    have h4p : 0 < 4 := Nat.succ_le_succ (Nat.zero_le 3)
    have ⟨hq, ⟨m, hm⟩⟩ := minDiv_is_prime (n := n) (by rw [hk]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
    have hn3 : ncong 4 (minDivGo n n 2 * m) 3 := by rw [← hm]; exact ncong4_of_eq hk
    rcases mod4_cases (minDivGo n n 2) with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · have h0 := rem_eq_of_ncong h4p (ncong_trans (ncong_symm hn3) (ncong_mul (ncong4_of_eq hu) (ncong_refl 4 m))); rw [Nat.zero_mul] at h0; exact False.elim (nat_ne_of_beq rfl h0)
    · rcases mod4_cases m with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
      · exact False.elim (nat_ne_of_beq rfl (rem_eq_of_ncong h4p (ncong_trans (ncong_symm hn3) (ncong_mul (ncong4_of_eq hu) (ncong4_of_eq hv)))))
      · exact False.elim (nat_ne_of_beq rfl (rem_eq_of_ncong h4p (ncong_trans (ncong_symm hn3) (ncong_mul (ncong4_of_eq hu) (ncong4_of_eq hv)))))
      · exact False.elim (nat_ne_of_beq rfl (rem_eq_of_ncong h4p (ncong_trans (ncong_symm hn3) (ncong_mul (ncong4_of_eq hu) (ncong4_of_eq hv)))))
      · have hmlt : m < n := by have h2m : m + m ≤ minDivGo n n 2 * m := (by have h := Nat.mul_le_mul_right m hq.1; rw [Nat.two_mul] at h; exact h); have hm1 : 1 ≤ m := (by rw [hv]; exact Nat.succ_le_succ (Nat.zero_le _)); rw [hm]; exact Nat.le_trans (Nat.add_le_add_left hm1 m) h2m
        let ⟨p, hp, hpm, hp3⟩ := exists_prime_3mod4_aux b m (Nat.le_trans hmlt (Nat.le_of_succ_le_succ hlt)) ⟨v, hv⟩
        exact ⟨p, hp, ndvd_trans hpm ⟨minDivGo n n 2, hm.trans (Nat.mul_comm _ _)⟩, hp3⟩
    · rcases mod4_cases m with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ <;> exact False.elim (nat_ne_of_beq rfl (rem_eq_of_ncong h4p (ncong_trans (ncong_symm hn3) (ncong_mul (ncong4_of_eq hu) (ncong4_of_eq hv)))))
    · exact ⟨minDivGo n n 2, hq, ⟨m, hm⟩, ⟨u, hu⟩⟩

private def nchoose : Nat → Nat → Nat | _, 0 => 1 | 0, _ + 1 => 0 | n + 1, k + 1 => nchoose n k + nchoose n (k + 1)
private def npow (a : Nat) : Nat → Nat | 0 => 1 | n + 1 => npow a n * a
private def binomSum (a n : Nat) : Nat → Nat | 0 => 1 | m + 1 => binomSum a n m + nchoose n (m + 1) * npow a (m + 1)
private theorem nchoose_zero : ∀ n : Nat, nchoose n 0 = 1 | 0 => rfl | _ + 1 => rfl
private theorem nchoose_one : ∀ m : Nat, nchoose m 1 = m | 0 => rfl | r + 1 => by unfold nchoose; rw [nchoose_zero, nchoose_one r, Nat.add_comm]
private theorem nchoose_gt : ∀ u v : Nat, u < v → nchoose u v = 0 | 0, 0, h => False.elim (Nat.not_succ_le_zero _ h) | 0, _ + 1, _ => rfl | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h) | u + 1, v + 1, h => by unfold nchoose; have h1 := Nat.le_of_succ_le_succ h; rw [nchoose_gt u v h1, nchoose_gt u (v + 1) (Nat.le.step h1)]
private theorem nchoose_self : ∀ n : Nat, nchoose n n = 1 | 0 => rfl | n + 1 => by unfold nchoose; rw [nchoose_self n, nchoose_gt n (n + 1) Nat.le.refl]
private theorem nchoose_abs : ∀ n k : Nat, (k + 1) * nchoose (n + 1) (k + 1) = (n + 1) * nchoose n k
  | 0, 0 => rfl | 0, k + 1 => by change (k + 2) * 0 = 1 * 0; rw [Nat.mul_zero, Nat.mul_zero]
  | n + 1, 0 => by change 1 * (nchoose (n + 1) 0 + nchoose (n + 1) 1) = (n + 2) * 1; rw [nchoose_zero, nchoose_one, Nat.one_mul, Nat.mul_one, Nat.add_comm]
  | n + 1, k + 1 => by
    have ih1 := nchoose_abs n k; have ih2 := nchoose_abs n (k + 1)
    change (k + 2) * (nchoose (n + 1) (k + 1) + nchoose (n + 1) (k + 2)) = (n + 2) * (nchoose n k + nchoose n (k + 1))
    rw [Nat.left_distrib (k + 2), ih2, Nat.succ_mul (k + 1), ih1, Nat.left_distrib (n + 2), Nat.succ_mul (n + 1), Nat.succ_mul (n + 1)]
    change ((n + 1) * nchoose n k + (nchoose n k + nchoose n (k + 1))) + (n + 1) * nchoose n (k + 1) = _
    rw [← Nat.add_assoc ((n + 1) * nchoose n k) (nchoose n k), Nat.add_assoc, Nat.add_comm (nchoose n (k + 1))]
private theorem prime_dvd_choose {q k : Nat} (hq : isPrimeNat q) (hk1 : 1 ≤ k) (hklt : k < q) : ndvd q (nchoose q k) := by
  cases q with | zero => exact False.elim (Nat.not_succ_le_zero 1 hq.1) | succ n => cases k with | zero => exact False.elim (Nat.not_succ_le_zero 0 hk1) | succ j =>
    match euclid_prime_dvd_mul hq ⟨nchoose n j, nchoose_abs n j⟩ with | Or.inr h => exact h | Or.inl ⟨c, hc⟩ => cases c with
      | zero => rw [Nat.mul_zero] at hc; exact False.elim (nat_ne_of_beq rfl hc) | succ r => exact False.elim (Nat.lt_irrefl _ (Nat.le_trans (Nat.succ_le_succ (by rw [hc, Nat.mul_succ]; exact nLeAddLeft _ (n + 1))) hklt))
private theorem binomSum_step (a n : Nat) : ∀ m : Nat, binomSum a (n + 1) (m + 1) = binomSum a n (m + 1) + binomSum a n m * a
  | 0 => by change 1 + nchoose (n + 1) 1 * (1 * a) = (1 + nchoose n 1 * (1 * a)) + 1 * a; rw [nchoose_one, nchoose_one, Nat.one_mul, Nat.succ_mul, Nat.add_assoc]
  | m + 1 => by
    have ih := binomSum_step a n m
    change binomSum a (n + 1) (m + 1) + (nchoose n (m + 1) + nchoose n (m + 2)) * (npow a (m + 1) * a) = (binomSum a n (m + 1) + nchoose n (m + 2) * (npow a (m + 1) * a)) + (binomSum a n m + nchoose n (m + 1) * npow a (m + 1)) * a
    rw [ih, nRightDistrib (nchoose n (m + 1)), nRightDistrib (binomSum a n m), nMulAssoc (nchoose n (m + 1)), Nat.add_comm (nchoose n (m + 1) * _)]; exact nAddSwap _ _ _ _
private theorem binom_thm (a : Nat) : ∀ n : Nat, npow (a + 1) n = binomSum a n n
  | 0 => rfl | n + 1 => by
    change npow (a + 1) n * (a + 1) = binomSum a (n + 1) (n + 1); rw [binom_thm a n, binomSum_step a n n]
    change binomSum a n n * (a + 1) = (binomSum a n n + nchoose n (n + 1) * npow a (n + 1)) + binomSum a n n * a
    rw [nchoose_gt n (n + 1) Nat.le.refl, Nat.zero_mul, Nat.add_zero (binomSum a n n), Nat.mul_succ, Nat.add_comm]
private theorem binomSum_mid (a q : Nat) (hq : isPrimeNat q) : ∀ m : Nat, m < q → ncong q (binomSum a q m) 1
  | 0, _ => ncong_refl q 1 | m + 1, h => ncong_add (binomSum_mid a q hq m (Nat.le_of_succ_le_succ (Nat.le.step h))) (ncong_of_dvd (ndvd_mul_right _ (prime_dvd_choose hq (Nat.succ_le_succ (Nat.zero_le m)) h)))
private theorem fermat_little {q : Nat} (hq : isPrimeNat q) : ∀ a : Nat, ncong q (npow a q) a
  | 0 => by cases q with | zero => exact False.elim (Nat.not_succ_le_zero 1 hq.1) | succ n => change ncong (n + 1) (npow 0 n * 0) 0; rw [Nat.mul_zero]; exact ncong_refl _ 0
  | a + 1 => by rw [binom_thm a q]; cases q with | zero => exact False.elim (Nat.not_succ_le_zero 1 hq.1) | succ n =>
      change ncong (n + 1) (binomSum a (n + 1) n + nchoose (n + 1) (n + 1) * npow a (n + 1)) (a + 1)
      rw [nchoose_self, Nat.one_mul]; have hs := ncong_add (binomSum_mid a (n + 1) hq n Nat.le.refl) (fermat_little hq a); rw [Nat.add_comm 1 a] at hs; exact hs

private theorem not_prime_3mod4_dvd_sq_add_1 {q r y : Nat} (hq : isPrimeNat q) (h3 : q = 4 * r + 3) : ¬ ndvd q (y * y + 1) := by
  intro hd
  have hsq1 : ncong q ((y * y) * (y * y)) 1 := by
    have h1 : ncong q ((y * y) * (y * y) + y * y) 0 := ncong_of_dvd (by rw [← Nat.mul_succ]; exact ndvd_mul_left _ hd)
    have h4 : ncong q ((y * y) * (y * y) + (y * y + 1)) 1 := by have h := ncong_add h1 (ncong_refl q 1); rw [Nat.add_assoc, Nat.zero_add] at h; exact h
    exact ncong_trans (ncong_symm (ncong_add (ncong_refl q _) (ncong_of_dvd hd))) h4
  have hpow2 : ∀ t : Nat, ncong q (npow (y * y) (2 * t)) 1 := fun t => by
    induction t with | zero => exact ncong_refl q 1 | succ s ih =>
      have e : npow (y * y) (2 * (s + 1)) = npow (y * y) (2 * s) * ((y * y) * (y * y)) := by rw [Nat.mul_succ]; exact nMulAssoc _ _ _
      rw [e]; have hm := ncong_mul ih hsq1; rw [Nat.one_mul] at hm; exact hm
  have hpe : ∀ k : Nat, npow y (2 * k) = npow (y * y) k := fun k => by induction k with | zero => rfl | succ s ih => rw [Nat.mul_succ]; change (npow y (2 * s) * y) * y = npow (y * y) s * (y * y); rw [ih, nMulAssoc]
  have hyq : npow y q = (npow (y * y) (2 * r) * (y * y)) * y := by rw [h3]; change npow y (4 * r + 2) * y = _; have h42 : 4 * r + 2 = 2 * (2 * r + 1) := (by rw [Nat.left_distrib, ← nMulAssoc 2 2 r]); rw [h42, hpe (2 * r + 1)]; rfl
  have hy3 : ncong q y ((y * y) * y) := ncong_trans (ncong_symm (fermat_little hq y)) (by rw [hyq]; have hm := ncong_mul (ncong_mul (hpow2 r) (ncong_refl q (y * y))) (ncong_refl q y); rw [Nat.one_mul] at hm; exact hm)
  have h2y : ndvd q (2 * y) := ndvd_of_ncong_zero (by rw [Nat.two_mul]; have hs := ncong_add hy3 (ncong_refl q y); rw [show (y * y) * y + y = (y * y + 1) * y by rw [nRightDistrib, Nat.one_mul]] at hs; exact ncong_trans hs (ncong_of_dvd (ndvd_mul_right y hd)))
  match euclid_prime_dvd_mul hq h2y with
  | Or.inl ⟨c, hc⟩ => cases c with | zero => rw [Nat.mul_zero] at hc; exact False.elim (nat_ne_of_beq rfl hc) | succ s => rw [h3, Nat.mul_succ] at hc; exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (by rw [hc]; exact nLeAddLeft _ _ : 4 * r + 3 ≤ 2)))
  | Or.inr hqy => let ⟨c, hc⟩ := ndvd_add_right_rev hd (ndvd_mul_right y hqy); cases c with | zero => rw [Nat.mul_zero] at hc; exact False.elim (nat_ne_of_beq rfl hc) | succ s =>
      have hge : 2 ≤ 1 := Nat.le_trans hq.1 (by rw [hc, Nat.mul_succ]; exact nLeAddLeft _ q)
      exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hge)

private theorem cube_add1_add8 (t : Nat) : (t + 1) * (t + 1) * (t + 1) + 8 = (t + 3) * (t * t + 3) := by
  have s1 : (t + 1) * (t + 1) = t * t + t + t + 1 := by rw [nRightDistrib, Nat.left_distrib, Nat.mul_one, Nat.one_mul, ← Nat.add_assoc]
  have s2 : (t * t + t + t + 1) * (t + 1) = (t * t * t + t * t + t * t + t) + (t * t + t + t + 1) := by rw [Nat.left_distrib, Nat.mul_one, nRightDistrib, nRightDistrib, nRightDistrib, Nat.one_mul]
  have s3 : (t + 3) * (t * t + 3) = (t * t * t + 3 * t) + (3 * (t * t) + 9) := by rw [nRightDistrib, Nat.left_distrib, Nat.left_distrib, Nat.mul_comm t 3, ← nMulAssoc t t t]
  have a3 : ∀ x : Nat, x + x + x = 3 * x := fun x => by rw [Nat.succ_mul 2, Nat.two_mul]
  rw [s1, s2, s3, Nat.add_assoc (t * t * t + t * t + t * t + t), Nat.add_assoc (t * t * t + t * t + t * t) t, Nat.add_assoc (t * t * t), Nat.add_assoc (t * t * t), Nat.add_assoc (t * t * t)]
  congr 1; rw [Nat.add_assoc (t * t) t t, Nat.add_assoc (t * t) (t + t) 1, Nat.add_assoc (t * t) (t + t + 1) 8, ← Nat.add_assoc t (t * t), Nat.add_comm t (t * t), Nat.add_assoc (t * t) t, ← Nat.add_assoc (t * t + t * t) (t * t), a3 (t * t), Nat.add_assoc (t + t) 1 8, ← Nat.add_assoc t (t + t) (1 + 8), ← Nat.add_assoc t t t, a3 t, ← Nat.add_assoc (3 * (t * t)), Nat.add_comm (3 * (t * t)) (3 * t), Nat.add_assoc (3 * t)]

/-- Theorem 1 (Lebesgue 1869 Over `Nat`): For EVERY `x y : Nat`, `y^2 != x^3 + 7`! -/
theorem lebesgue_1869_no_nat_solutions (x y : Nat) : y * y ≠ x * x * x + 7 := by
  intro heq; have h4p : 0 < 4 := Nat.succ_le_succ (Nat.zero_le 3)
  have hx1 : ∃ k : Nat, x = 4 * k + 1 := by
    have hbad : ∀ ry rx : Nat, ncong 4 y ry → ncong 4 x rx → Nat.beq (divMod 4 (ry * ry)).2 (divMod 4 (rx * rx * rx + 7)).2 = false → False := fun ry rx hy hx hb =>
      nat_ne_of_beq hb (rem_eq_of_ncong h4p (ncong_trans (ncong_symm (ncong_mul hy hy)) (by rw [heq]; exact ncong_add (ncong_mul (ncong_mul hx hx) hx) (ncong_refl 4 7))))
    rcases mod4_cases x with ⟨k, hx⟩ | ⟨k, hx⟩ | ⟨k, hx⟩ | ⟨k, hx⟩
    · rcases mod4_cases y with ⟨j, hy⟩ | ⟨j, hy⟩ | ⟨j, hy⟩ | ⟨j, hy⟩ <;> exact False.elim (hbad _ 0 (ncong4_of_eq hy) (ncong4_of_eq hx) rfl)
    · exact ⟨k, hx⟩
    · rcases mod4_cases y with ⟨j, hy⟩ | ⟨j, hy⟩ | ⟨j, hy⟩ | ⟨j, hy⟩ <;> exact False.elim (hbad _ 2 (ncong4_of_eq hy) (ncong4_of_eq hx) rfl)
    · rcases mod4_cases y with ⟨j, hy⟩ | ⟨j, hy⟩ | ⟨j, hy⟩ | ⟨j, hy⟩ <;> exact False.elim (hbad _ 3 (ncong4_of_eq hy) (ncong4_of_eq hx) rfl)
  let ⟨k, hx⟩ := hx1
  have hsq : 4 * (4 * k * k) = (4 * k) * (4 * k) := by rw [← nMulAssoc 4 (4 * k) k, Nat.mul_comm 4 (4 * k), nMulAssoc (4 * k) 4 k]
  have hfac : y * y + 1 = (x + 2) * (4 * (4 * k * k) + 3) := by rw [heq, hx, hsq]; exact cube_add1_add8 (4 * k)
  let ⟨q, hq, hqd, ⟨r, hq3⟩⟩ := exists_prime_3mod4_aux (4 * (4 * k * k) + 4) (4 * (4 * k * k) + 3) Nat.le.refl ⟨4 * k * k, rfl⟩
  exact not_prime_3mod4_dvd_sq_add_1 hq hq3 (by rw [hfac]; exact ndvd_mul_left (x + 2) hqd)

/-- Theorem 2 (Lebesgue 1869 Negative-`x` Obstructions Completing All of `Z`):
    (a) At `x = -1`: `y^2 != 6` for every `y : Nat`.
    (b) At `x = -(k + 2) <= -2`: `y^2 + (k + 2)^3 != 7` for every `y k : Nat`. -/
theorem lebesgue_1869_negative_x_complete (y k : Nat) :
    y * y ≠ 6 ∧ y * y + (k + 2) * (k + 2) * (k + 2) ≠ 7 := by
  constructor
  · intro h; cases y with | zero => exact nat_ne_of_beq rfl h | succ y1 => cases y1 with | zero => exact nat_ne_of_beq rfl h | succ y2 => cases y2 with | zero => exact nat_ne_of_beq rfl h | succ y3 =>
      have h9 : 9 ≤ (y3 + 3) * (y3 + 3) := Nat.mul_le_mul (nLeAddLeft y3 3) (nLeAddLeft y3 3)
      rw [h] at h9; exact Nat.not_succ_le_zero 2 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h9))))))
  · intro h; have h8 : 8 ≤ (k + 2) * (k + 2) * (k + 2) := Nat.mul_le_mul (Nat.mul_le_mul (nLeAddLeft k 2) (nLeAddLeft k 2)) (nLeAddLeft k 2)
    have hge : 8 ≤ y * y + (k + 2) * (k + 2) * (k + 2) := Nat.le_trans h8 (nLeAddLeft (y * y) _)
    rw [h] at hge; exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hge)))))))

end PaperXXXI.Lebesgue1869Complete
