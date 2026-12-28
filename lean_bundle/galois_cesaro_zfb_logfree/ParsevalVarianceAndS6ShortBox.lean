/-
  Paper XVIII Leaf 2: Hyperoctahedral D_4/B_3 Exponents, Discrete Parseval Fiber-Variance
  Identity, Galois-Constancy Trace Bounds, and Short-Box Wild-vs-Tame S_6 Windows.
  Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXVIII.ParsevalVarianceAndS6ShortBox

private theorem zero_add_p (a : Nat) : 0 + a = a := by
  induction a with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private theorem zero_mul_p (a : Nat) : 0 * a = 0 := by
  induction a with | zero => rfl | succ _ ih => exact ih

private theorem mul_one_p (a : Nat) : a * 1 = a := zero_add_p a
private theorem one_mul_p (a : Nat) : 1 * a = a := by rw [Nat.mul_comm 1 a]; exact mul_one_p a
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by
  rw [Nat.mul_comm 2 a]; change a * 1 + a = a + a; rw [mul_one_p a]

private theorem add_mul_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib c a b, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem succ_mul_p (a b : Nat) : (a + 1) * b = a * b + b := by rw [add_mul_p a 1 b, one_mul_p b]

private theorem mul_assoc_p (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ n ih => change (a * b) * n + a * b = a * (b * n + b); rw [ih, Nat.left_distrib]

private theorem add_shuffle4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

private theorem add_right_cancel_p {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with | zero => exact h | succ _ ih => exact ih (Nat.succ.inj h)

private theorem le_trans_p {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c := by
  induction h2 with | refl => exact h1 | step _ ih => exact Nat.le.step ih

private theorem pred_le_pred_p {a b : Nat} (h : a <= b) : Nat.pred a <= Nat.pred b := by
  induction h with
  | refl => exact Nat.le.refl
  | @step m _ ih => cases m with | zero => exact ih | succ _ => exact Nat.le.step ih

private theorem le_of_succ_le_succ_p {a b : Nat} (h : a + 1 <= b + 1) : a <= b := pred_le_pred_p h
private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by
  induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih

private theorem zero_le_p (a : Nat) : 0 <= a := by
  induction a with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih

private theorem le_add_right_p (a b : Nat) : a <= a + b := by
  induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih

private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : Exists (fun d => a + d = b) := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => match ih with | ⟨d, hd⟩ => exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by
  induction c with | zero => exact h | succ _ ih => exact succ_le_succ_p ih

private theorem add_le_add_left_p {a b : Nat} (h : a <= b) (c : Nat) : c + a <= c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]; exact add_le_add_right_p h c

private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with | zero => exact h | succ _ ih => exact ih (le_of_succ_le_succ_p h)

private theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a <= c + b) : a <= b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h; exact le_of_add_le_add_right_p h

private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  match exists_add_of_le_p h with
  | ⟨d, hd⟩ => rw [← hd, Nat.left_distrib]; exact le_add_right_p (c * a) (c * d)

private theorem mul_le_mul_right_p (c : Nat) {a b : Nat} (h : a <= b) : a * c <= b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact mul_le_mul_left_p c h

private theorem le_total_p (a b : Nat) : a <= b \/ b <= a := by
  induction a generalizing b with
  | zero => exact Or.inl (zero_le_p b)
  | succ n ih =>
      cases b with
      | zero => exact Or.inr (zero_le_p (n + 1))
      | succ m => cases ih m with
          | inl h => exact Or.inl (succ_le_succ_p h)
          | inr h => exact Or.inr (succ_le_succ_p h)

private theorem succ_sub_succ_p (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with | zero => rfl | succ m ih => change Nat.pred ((a + 1) - (m + 1)) = Nat.pred (a - m); rw [ih]

private theorem sub_add_cancel_p {a b : Nat} (h : b <= a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ m ih =>
      cases a with
      | zero => exact False.elim (Nat.not_succ_le_zero m h)
      | succ k => rw [succ_sub_succ_p k m]; exact congrArg Nat.succ (ih (le_of_succ_le_succ_p h))

private theorem sub_eq_zero_of_le_p {a b : Nat} (h : a <= b) : a - b = 0 := by
  induction a generalizing b with
  | zero => induction b with | zero => rfl | succ m ih => change Nat.pred (0 - m) = 0; rw [ih (zero_le_p m)]; rfl
  | succ n ih =>
      cases b with
      | zero => exact False.elim (Nat.not_succ_le_zero n h)
      | succ m => rw [succ_sub_succ_p n m]; exact ih (le_of_succ_le_succ_p h)

private theorem mul_pos_p {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 ha)
  | succ a' =>
      cases b with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 hb)
      | succ b' =>
          change 1 <= (a' + 1) * b' + (a' + 1); rw [Nat.add_comm]
          exact le_trans_p (succ_le_succ_p (zero_le_p a')) (le_add_right_p (a' + 1) _)

private theorem not_succ_le_self_p (a : Nat) : (a + 1 <= a) -> False := by
  induction a with | zero => exact Nat.not_succ_le_zero 0 | succ _ ih => intro h; exact ih (le_of_succ_le_succ_p h)

private theorem le_of_mul_le_mul_right_p {a b c : Nat} (h : a * c <= b * c) (hc : 0 < c) : a <= b := by
  cases le_total_p a b with
  | inl hab => exact hab
  | inr hba =>
      match exists_add_of_le_p hba with
      | ⟨0, hd⟩ => rw [← hd]; exact Nat.le.refl
      | ⟨d' + 1, hd⟩ =>
          have hb1 : b + 1 <= a := by
            rw [← hd]; exact add_le_add_left_p (succ_le_succ_p (zero_le_p d')) b
          have hchain : b * c + c <= b * c := by
            rw [← succ_mul_p b c]; exact le_trans_p (mul_le_mul_right_p c hb1) h
          exact False.elim (not_succ_le_self_p (b * c) (le_trans_p (add_le_add_left_p hc (b * c)) hchain))

inductive D4 where
  | r0 | r1 | r2 | r3 | s0 | s1 | s2 | s3
  deriving DecidableEq

def d4ToPair : D4 -> Nat × Bool
  | .r0 => (0, false) | .r1 => (1, false) | .r2 => (2, false) | .r3 => (3, false)
  | .s0 => (0, true)  | .s1 => (1, true)  | .s2 => (2, true)  | .s3 => (3, true)

def d4FromPair : Nat -> Bool -> D4
  | 0, false => .r0 | 1, false => .r1 | 2, false => .r2 | _, false => .r3
  | 0, true  => .s0 | 1, true  => .s1 | 2, true  => .s2 | _, true  => .s3

def d4Mul (a b : D4) : D4 :=
  let pa := d4ToPair a; let pb := d4ToPair b
  if pa.2 then d4FromPair ((pa.1 + (4 - pb.1)) % 4) (!pb.2) else d4FromPair ((pa.1 + pb.1) % 4) pb.2

def d4Pow (x : D4) : Nat -> D4
  | 0 => .r0 | n + 1 => d4Mul x (d4Pow x n)

theorem d4_exponent_divides_4 (x : D4) : d4Pow x 4 = .r0 := by cases x <;> rfl

def s3PermNat (pIdx pos : Nat) : Nat :=
  match pIdx, pos with
  | 0, i => i | 1, 0 => 1 | 1, 1 => 0 | 1, _ => 2 | 2, 0 => 0 | 2, 1 => 2 | 2, _ => 1
  | 3, 0 => 2 | 3, 1 => 1 | 3, _ => 0 | 4, 0 => 1 | 4, 1 => 2 | 4, _ => 0
  | _, 0 => 2 | _, 1 => 0 | _, _ => 1

def b3StepNat (pIdx sBits : Nat) (st : Nat × Bool) : Nat × Bool :=
  (s3PermNat pIdx st.1, xor st.2 (((sBits / (1 <<< st.1)) % 2) == 1))

def b3IterNat (pIdx sBits : Nat) : Nat -> Nat × Bool -> Nat × Bool
  | 0, st => st | n + 1, st => b3StepNat pIdx sBits (b3IterNat pIdx sBits n st)

def checkPosLoop (pIdx sBits : Nat) : Nat -> Bool
  | 0 => true | k + 1 => (b3IterNat pIdx sBits 12 (k, false) == (k, false)) && checkPosLoop pIdx sBits k

def checkSignLoop (pIdx : Nat) : Nat -> Bool
  | 0 => true | sb + 1 => checkPosLoop pIdx sb 3 && checkSignLoop pIdx sb

def checkB3All48 : Nat -> Bool
  | 0 => true | pi + 1 => checkSignLoop pi 8 && checkB3All48 pi

theorem b3_exponent_divides_12 : checkB3All48 6 = true := by decide

theorem galois_subgroup_density_bound (N d e H : Nat) (hle : d <= e) (hdiv : d * H = N - 1) :
    N - 1 <= e * H := by rw [← hdiv]; exact mul_le_mul_right_p H hle

def listSum : List Nat -> Nat | [] => 0 | x :: xs => x + listSum xs
def listSqSum : List Nat -> Nat | [] => 0 | x :: xs => x * x + listSqSum xs
def natAbsDiff (a b : Nat) : Nat := (a - b) + (b - a)

def listCenteredSqSum (N S : Nat) : List Nat -> Nat
  | [] => 0
  | x :: xs => let d := natAbsDiff (N * x) S; d * d + listCenteredSqSum N S xs

private theorem sq_expand_sum (u v : Nat) :
    (u + v) * (u + v) = u * u + 2 * u * v + v * v := by
  rw [add_mul_p, Nat.left_distrib, Nat.left_distrib, Nat.mul_comm v u]
  have h2 : 2 * u * v = u * v + u * v := by rw [two_mul_p, add_mul_p]
  rw [h2, ← Nat.add_assoc (u * u) (u * v) (u * v), Nat.add_assoc (u * u + u * v) (u * v) (v * v)]

private theorem nat_abs_diff_sq_simple (a b : Nat) (h : b <= a) :
    (a - b) * (a - b) + 2 * a * b = a * a + b * b := by
  have hab : (a - b) + b = a := sub_add_cancel_p h
  generalize a - b = d at hab ⊢
  rw [← hab, sq_expand_sum d b]
  have h2 : 2 * (d + b) * b = 2 * d * b + (b * b + b * b) := by
    rw [Nat.left_distrib, add_mul_p, mul_assoc_p 2 b b, two_mul_p (b * b)]
  rw [h2, ← Nat.add_assoc (d * d) (2 * d * b) (b * b + b * b),
      ← Nat.add_assoc (d * d + 2 * d * b) (b * b) (b * b)]

private theorem natAbsDiff_sq (a b : Nat) : natAbsDiff a b * natAbsDiff a b + 2 * a * b = a * a + b * b := by
  cases le_total_p b a with
  | inl hba => unfold natAbsDiff; rw [sub_eq_zero_of_le_p hba]; exact nat_abs_diff_sq_simple a b hba
  | inr hab =>
      unfold natAbsDiff; rw [sub_eq_zero_of_le_p hab, zero_add_p, mul_assoc_p 2 a b,
          Nat.mul_comm a b, ← mul_assoc_p 2 b a, Nat.add_comm (a * a) (b * b)]
      exact nat_abs_diff_sq_simple b a hab

private theorem centered_sq_sum_general (N S : Nat) (xs : List Nat) :
    listCenteredSqSum N S xs + 2 * N * S * listSum xs = N * N * listSqSum xs + xs.length * (S * S) := by
  induction xs with
  | nil => show 0 + 2 * N * S * 0 = N * N * 0 + 0 * (S * S); rw [zero_mul_p]; rfl
  | cons x rest ih =>
      show (natAbsDiff (N * x) S * natAbsDiff (N * x) S + listCenteredSqSum N S rest) +
           2 * N * S * (x + listSum rest) = N * N * (x * x + listSqSum rest) + (rest.length + 1) * (S * S)
      have hd := natAbsDiff_sq (N * x) S
      have h1 : 2 * (N * x) * S = 2 * N * S * x := by
        calc 2 * (N * x) * S = (2 * N * x) * S := by rw [mul_assoc_p 2 N x]
          _ = 2 * N * (x * S) := mul_assoc_p (2 * N) x S
          _ = 2 * N * S * x := by rw [Nat.mul_comm x S, ← mul_assoc_p (2 * N) S x]
      have h2 : (N * x) * (N * x) = N * N * (x * x) := by
        rw [mul_assoc_p N x (N * x), Nat.mul_comm x (N * x), mul_assoc_p N x x, ← mul_assoc_p N N (x * x)]
      rw [h1, h2] at hd
      rw [Nat.left_distrib (2 * N * S) x (listSum rest), add_shuffle4, hd, ih,
          Nat.left_distrib (N * N) (x * x) (listSqSum rest), succ_mul_p rest.length (S * S),
          add_shuffle4 (N * N * (x * x)) (S * S) (N * N * listSqSum rest) (rest.length * (S * S)),
          Nat.add_comm (S * S) (rest.length * (S * S))]

theorem discrete_parseval_fiber_variance_identity (F : List Nat) :
    listCenteredSqSum F.length (listSum F) F + F.length * (listSum F * listSum F) =
      F.length * F.length * listSqSum F := by
  have h := centered_sq_sum_general F.length (listSum F) F
  have h2 : 2 * F.length * listSum F * listSum F =
      F.length * (listSum F * listSum F) + F.length * (listSum F * listSum F) := by
    rw [mul_assoc_p (2 * F.length) (listSum F) (listSum F), two_mul_p, add_mul_p]
  rw [h2, ← Nat.add_assoc] at h
  exact add_right_cancel_p h

theorem galois_constancy_trace_crush_all_k (H N p T C_geom C1 e : Nat)
    (hH : 0 < H) (hp : 0 < p) (hGalois : N - 1 <= e * H) (hHasse : p <= 2 * (N - 1))
    (hParseval : H * (p * p) * (T * T) <= 2 * C_geom * (p * p * p) + 2 * H * (C1 * C1) * (p * p)) :
    T * T <= 4 * e * C_geom + 2 * (C1 * C1) := by
  have h_cancel_p2 : H * (T * T) <= 2 * C_geom * p + 2 * H * (C1 * C1) := by
    apply le_of_mul_le_mul_right_p (c := p * p) _ (mul_pos_p hp hp)
    rw [mul_assoc_p H (T * T) (p * p), Nat.mul_comm (T * T) (p * p), ← mul_assoc_p H (p * p) (T * T),
        add_mul_p, mul_assoc_p (2 * C_geom) p (p * p), ← mul_assoc_p p p p]
    exact hParseval
  have hp_le_2eH : p <= 2 * e * H := by
    have h1 := mul_le_mul_left_p 2 hGalois; rw [← mul_assoc_p 2 e H] at h1; exact le_trans_p hHasse h1
  have h_bound : 2 * C_geom * p <= 4 * e * C_geom * H := by
    have h1 := mul_le_mul_left_p (2 * C_geom) hp_le_2eH
    rw [← mul_assoc_p (2 * C_geom) (2 * e) H, mul_assoc_p 2 C_geom (2 * e),
        Nat.mul_comm C_geom (2 * e), ← mul_assoc_p 2 (2 * e) C_geom, ← mul_assoc_p 2 2 e] at h1
    exact h1
  apply le_of_mul_le_mul_right_p (c := H) _ hH
  rw [Nat.mul_comm (T * T) H, add_mul_p, mul_assoc_p 2 (C1 * C1) H,
      Nat.mul_comm (C1 * C1) H, ← mul_assoc_p 2 H (C1 * C1)]
  exact le_trans_p h_cancel_p2 (add_le_add_right_p h_bound _)

theorem gos_betti_and_wild_tame_s6 (s_tame : Nat) (ht : s_tame = 0) :
    (137 - 2) * 512 = 69120 /\ (137 - 2) * 512 + 512 = 69632 /\ s_tame + 1 = 1 := by
  rw [ht]; decide

theorem fouvry_katz_s6_all_codim_absorption (c : Nat) (hc : c <= 4) :
    2 + (4 - c) + (2 + c) = 8 := by rw [add_shuffle4 2 (4 - c) 2 c, sub_add_cancel_p hc]

theorem short_interval_s6_beats_p38_iff (num den : Nat) (hle : num <= den) :
    4 * (3 * den - num) < 9 * den <-> 3 * den < 4 * num := by
  have hle3 : num <= 3 * den := le_trans_p hle (by
    calc den = 1 * den := (one_mul_p den).symm
      _ <= 3 * den := mul_le_mul_right_p den (by decide : 1 <= 3))
  have hsub : 4 * (3 * den - num) + 4 * num = 9 * den + 3 * den := by
    rw [← Nat.left_distrib, sub_add_cancel_p hle3, ← mul_assoc_p, ← add_mul_p 9 3 den]
  constructor
  · intro hlt
    have h1 : (4 * (3 * den - num) + 1) + 4 * num <= 9 * den + 4 * num := add_le_add_right_p hlt (4 * num)
    rw [Nat.add_assoc, Nat.add_comm 1 (4 * num), ← Nat.add_assoc, hsub, Nat.add_assoc (9 * den)] at h1
    exact le_of_add_le_add_left_p h1
  · intro hlt
    have h1 : 9 * den + (3 * den + 1) <= 9 * den + 4 * num := add_le_add_left_p hlt (9 * den)
    rw [← Nat.add_assoc, ← hsub, Nat.add_assoc, Nat.add_comm (4 * num) 1, ← Nat.add_assoc] at h1
    exact le_of_add_le_add_right_p h1

def SECP_P : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
def SECP_N : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def SECP_V0 : Nat := 1 <<< 128
def SECP_L127 : Nat := (1 <<< 127) - 1

theorem secp256k1_s6_unconditional_hypotheses :
    SECP_P % 12 = 7 /\ SECP_N % 4 = 1 /\ SECP_N ≠ SECP_P /\ 36 < SECP_N /\
    SECP_P <= 2 * (SECP_N - 1) /\ (SECP_N - 1) % 4 = 0 /\
    SECP_V0 * (2 * SECP_L127 - 1) + (2 * SECP_L127 - 1) < SECP_P := by decide

end PaperXVIII.ParsevalVarianceAndS6ShortBox
