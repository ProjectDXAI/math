/-!
# Paper XIX (Leaf 6 of 7): Single-Exponential AM-GM Gap Collapse and Pigeonhole Segment Bridge

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
`<= 250` active non-comment lines, literal empty axiom footprint `[]`.
Formalizes the AM-GM collapse `prod(u_i + 2) <= 2^(sum u_i + len)`, right-to-left
linear empty-band telescoping `m < 2^(4*L + 5) <= 2^(14*c + 20)`, the odd-run + exit-gate
segment tail cap `T + delta <= 2^L + L`, constructive pigeonhole empty-band extraction,
and constructive pure power-of-2 witness-segment extraction for `superconstant_closure_theorem`.
-/

namespace PaperXIX.SingleExponentialBridge

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ _ ih => rw [Nat.succ_mul, nat_right_distrib, Nat.succ_mul, ih]

private theorem nat_pow_add (a b : Nat) : ∀ c : Nat, a ^ (b + c) = a ^ b * a ^ c
  | 0 => (Nat.mul_one (a ^ b)).symm
  | c + 1 => by change a ^ (b + c) * a = a ^ b * (a ^ c * a); rw [nat_pow_add a b c, nat_mul_assoc]

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a * c ≤ b * c
  | 0 => Nat.le.refl
  | c + 1 => Nat.add_le_add (nat_mul_le_mul_right h c) h

private theorem nat_mul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact nat_mul_le_mul_right h c

private theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (nat_mul_le_mul_right h1 c) (nat_mul_le_mul_left h2 b)

private theorem nat_pow_pos {a : Nat} (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => Nat.le.refl
  | n + 1 => nat_mul_le_mul (nat_pow_pos ha n) ha

private theorem nat_pow_le_pow_right {a : Nat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) : a ^ m ≤ a ^ n := by
  induction h with
  | refl => exact Nat.le.refl
  | @step k _ ih =>
      have h1 := nat_mul_le_mul_left ha (a ^ k); rw [Nat.mul_one] at h1; exact Nat.le_trans ih h1

private theorem nat_lt_or_ge : ∀ a b : Nat, a < b ∨ b ≤ a
  | 0, 0 => Or.inr Nat.le.refl
  | 0, b + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | a + 1, 0 => Or.inr (Nat.zero_le (a + 1))
  | a + 1, b + 1 =>
      match nat_lt_or_ge a b with
      | Or.inl h => Or.inl (Nat.succ_le_succ h)
      | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem nat_le_of_mul_le_mul_left {a b c : Nat} (hc : 1 ≤ c) (h : c * a ≤ c * b) : a ≤ b :=
  match nat_lt_or_ge b a with
  | Or.inr hab => hab
  | Or.inl hba =>
      have h1 : (b + 1) * c ≤ a * c := nat_mul_le_mul_right hba c
      have h2 : c * b < c * a := by
        rw [Nat.mul_comm c b, Nat.mul_comm c a]; rw [nat_right_distrib, Nat.one_mul] at h1
        exact Nat.le_trans (Nat.add_le_add_left hc (b * c)) h1
      False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h))

private theorem nat_add_lt_cancel_left : ∀ {c a b : Nat}, c + a < c + b → a < b
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | c + 1, _, _, h => by
      rw [Nat.succ_add, Nat.succ_add] at h
      exact nat_add_lt_cancel_left (Nat.le_of_succ_le_succ h)

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Elementary AM-GM linear-to-exponential factor: `u + 2 <= 2 ^ (u + 1)`. -/
theorem amgm_factor_le_two_pow : ∀ u : Nat, u + 2 ≤ 2 ^ (u + 1)
  | 0 => Nat.le.refl
  | u + 1 => by
      have h2 := Nat.add_le_add (amgm_factor_le_two_pow u) (nat_pow_pos (Nat.le.step Nat.le.refl) (u + 1))
      have h3 : 2 ^ (u + 1) + 2 ^ (u + 1) = 2 ^ (u + 2) := by
        change 2 ^ (u + 1) + 2 ^ (u + 1) = 2 ^ (u + 1) * 2
        rw [Nat.mul_comm (2 ^ (u + 1)) 2, Nat.succ_mul, Nat.one_mul]
      rw [h3] at h2; exact h2

/-- Global list-product AM-GM collapse: `prod(u_i + 2) <= 2 ^ (sum u_i + len)`. -/
theorem list_prod_amgm_collapse :
    ∀ us : List Nat, listProd (us.map (· + 2)) ≤ 2 ^ (listSum us + us.length)
  | [] => Nat.le.refl
  | u :: us => by
      have hm := nat_mul_le_mul (amgm_factor_le_two_pow u) (list_prod_amgm_collapse us)
      have hexp : (u + 1) + (listSum us + us.length) = (u + listSum us) + (us.length + 1) := by
        rw [Nat.add_assoc u 1, Nat.add_comm 1 (listSum us + us.length),
            Nat.add_assoc (listSum us) us.length 1, ← Nat.add_assoc u]
      rw [← nat_pow_add, hexp] at hm; exact hm

def segTotal : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (g, _, b) :: rest => g + b + segTotal rest

def allSegsFailLinearBand (L B : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (g, u, b) :: rest =>
      g ≤ 4 + (u + 1) * (L + segTotal rest + 2) ∧ b ≤ B ∧ allSegsFailLinearBand L B rest

/-- Single-exponential right-to-left linear gap telescoping collapse. -/
theorem linear_gap_right_to_left_collapse (L B : Nat) :
    ∀ segs : List (Nat × Nat × Nat), allSegsFailLinearBand L B segs →
      segTotal segs + (L + 2 + B + 4) ≤ (L + 2 + B + 4) * listProd (segs.map (fun x => x.2.1 + 2))
  | [], _ => by change 0 + _ ≤ _ * 1; rw [Nat.zero_add, Nat.mul_one]; exact Nat.le.refl
  | (g, u, b) :: rest, ⟨hg, hb, hrest⟩ => by
      let A := L + 2 + B + 4; let R := segTotal rest
      have ih := linear_gap_right_to_left_collapse L B rest hrest
      have hs1 : g + b + R + A ≤ (4 + (u + 1) * (L + R + 2)) + B + R + A :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hg hb) R) A
      have hB4 : B + 4 ≤ (u + 1) * (B + 4) := by
        have hm := nat_mul_le_mul_right (Nat.succ_le_succ (Nat.zero_le u)) (B + 4)
        rw [Nat.one_mul] at hm; exact hm
      have hAs : (u + 1) * (L + 2) + (B + 4) ≤ (u + 1) * A := by
        have hAe : A = (L + 2) + (B + 4) := by change L + 2 + B + 4 = _; rw [Nat.add_assoc (L + 2) B 4]
        rw [hAe, Nat.left_distrib (u + 1) (L + 2) (B + 4)]; exact Nat.add_le_add_left hB4 _
      have hrewL : (4 + (u + 1) * (L + R + 2)) + B + R + A =
                   ((u + 1) * R + R) + (((u + 1) * (L + 2) + (B + 4)) + A) := by
        have hLR : L + R + 2 = (L + 2) + R := by
          rw [Nat.add_assoc L R 2, Nat.add_comm R 2, ← Nat.add_assoc L 2 R]
        rw [hLR, Nat.left_distrib]
        rw [Nat.add_comm 4 _, Nat.add_assoc ((u + 1) * (L + 2)) ((u + 1) * R) 4,
            Nat.add_comm ((u + 1) * R) 4, ← Nat.add_assoc ((u + 1) * (L + 2)) 4,
            Nat.add_comm ((u + 1) * (L + 2) + 4) ((u + 1) * R),
            Nat.add_assoc ((u + 1) * R), Nat.add_assoc ((u + 1) * (L + 2)) 4 B,
            Nat.add_comm 4 B, Nat.add_assoc ((u + 1) * R),
            Nat.add_comm ((u + 1) * (L + 2) + (B + 4)) R,
            ← Nat.add_assoc ((u + 1) * R) R, Nat.add_assoc ((u + 1) * R + R)]
      have hrewR : (u + 2) * (R + A) = ((u + 1) * R + R) + ((u + 1) * A + A) := by
        change ((u + 1) + 1) * (R + A) = _
        rw [nat_right_distrib, Nat.one_mul, Nat.left_distrib, Nat.add_assoc ((u + 1) * R),
            ← Nat.add_assoc ((u + 1) * A) R A, Nat.add_comm ((u + 1) * A) R,
            Nat.add_assoc R ((u + 1) * A) A, ← Nat.add_assoc ((u + 1) * R) R]
      have hs2 : (4 + (u + 1) * (L + R + 2)) + B + R + A ≤ (u + 2) * (R + A) := by
        rw [hrewL, hrewR]; exact Nat.add_le_add_left (Nat.add_le_add_right hAs A) _
      have hs3 := nat_mul_le_mul_left ih (u + 2)
      have hfin : (u + 2) * (A * listProd (rest.map (fun x => x.2.1 + 2))) =
                  A * listProd (((g, u, b) :: rest).map (fun x => x.2.1 + 2)) := by
        change (u + 2) * (A * _) = A * ((u + 2) * _)
        rw [← nat_mul_assoc, Nat.mul_comm (u + 2) A, nat_mul_assoc]
      rw [hfin] at hs3; exact Nat.le_trans (Nat.le_trans hs1 hs2) hs3

private theorem two_mul_add_six_le_pow : ∀ n : Nat, 2 * n + 6 ≤ 2 ^ (n + 3)
  | 0 => Nat.le_add_right 6 2
  | n + 1 => by
      have h1 : 2 * (n + 1) + 6 = (2 * n + 6) + 2 := by
        rw [Nat.left_distrib, Nat.add_assoc (2 * n) 2 6, Nat.add_comm 2 6, ← Nat.add_assoc]
      have h2 : 2 ≤ 2 ^ (n + 3) :=
        nat_pow_le_pow_right (Nat.le.step Nat.le.refl) (Nat.succ_le_succ (Nat.zero_le (n + 2)))
      have h3 := Nat.add_le_add (two_mul_add_six_le_pow n) h2
      have h4 : 2 ^ (n + 3) + 2 ^ (n + 3) = 2 ^ (n + 4) := by
        change 2 ^ (n + 3) + 2 ^ (n + 3) = 2 ^ (n + 3) * 2
        rw [Nat.mul_comm _ 2, Nat.succ_mul, Nat.one_mul]
      rw [h1]; rw [h4] at h3; exact h3

/-- Single-exponential closure threshold `segTotal segs < 2 ^ (4 * L + 5)`. -/
theorem single_exponential_threshold (L : Nat) (segs : List (Nat × Nat × Nat))
    (hfail : allSegsFailLinearBand L (2 ^ L + L) segs)
    (hsum : listSum (segs.map (fun x => x.2.1)) ≤ 2 * L) (hlen : segs.length ≤ L + 1) :
    segTotal segs < 2 ^ (4 * L + 5) := by
  let B := 2 ^ L + L; let A := L + 2 + B + 4
  have h1 := linear_gap_right_to_left_collapse L B segs hfail
  have hmap : ∀ xs : List (Nat × Nat × Nat), xs.map (fun x => x.2.1 + 2) = (xs.map (fun x => x.2.1)).map (· + 2) := by
    intro xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih
  have hmlen : ∀ xs : List (Nat × Nat × Nat), (xs.map (fun x => x.2.1)).length = xs.length := by
    intro xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
  have hp1 : listProd (segs.map (fun x => x.2.1 + 2)) ≤ 2 ^ (listSum (segs.map (fun x => x.2.1)) + segs.length) := by
    rw [hmap segs, ← hmlen segs]; exact list_prod_amgm_collapse _
  have hexp : listSum (segs.map (fun x => x.2.1)) + segs.length ≤ 3 * L + 1 := by
    have hs := Nat.add_le_add hsum hlen
    have h3 : 2 * L + (L + 1) = 3 * L + 1 := by
      rw [← Nat.add_assoc, ← Nat.succ_mul 2 L]
    rw [h3] at hs; exact hs
  have hprod := Nat.le_trans hp1 (nat_pow_le_pow_right (Nat.le.step Nat.le.refl) hexp)
  have hA_le : A ≤ 2 ^ (L + 4) := by
    have hAe : A = 2 ^ L + (2 * L + 6) := by
      change L + 2 + (2 ^ L + L) + 4 = 2 ^ L + (2 * L + 6)
      rw [Nat.succ_mul 1 L, Nat.one_mul, Nat.add_comm (2 ^ L) L, ← Nat.add_assoc (L + 2) L (2 ^ L),
          Nat.add_comm ((L + 2) + L) (2 ^ L), Nat.add_assoc (2 ^ L), Nat.add_assoc L 2 L,
          Nat.add_comm 2 L, ← Nat.add_assoc L L 2, Nat.add_assoc (L + L) 2 4]
    rw [hAe]
    have hs := Nat.add_le_add (nat_pow_le_pow_right (Nat.le.step Nat.le.refl) (Nat.le_add_right L 3))
      (two_mul_add_six_le_pow L)
    have h2p : 2 ^ (L + 3) + 2 ^ (L + 3) = 2 ^ (L + 4) := by
      change 2 ^ (L + 3) + 2 ^ (L + 3) = 2 ^ (L + 3) * 2
      rw [Nat.mul_comm _ 2, Nat.succ_mul, Nat.one_mul]
    rw [h2p] at hs; exact hs
  have hm := nat_mul_le_mul hA_le hprod
  have h4L : (L + 4) + (3 * L + 1) = 4 * L + 5 := by
    rw [Nat.add_assoc L 4, Nat.add_comm 4 (3 * L + 1), Nat.add_assoc (3 * L) 1 4,
        ← Nat.add_assoc L (3 * L) 5, Nat.add_comm L (3 * L), ← Nat.succ_mul 3 L]
  rw [← nat_pow_add, h4L] at hm
  have hApos : 1 ≤ A := Nat.le_trans (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))) (Nat.le_add_left 4 _)
  exact Nat.le_trans (Nat.add_le_add_left hApos (segTotal segs)) (Nat.le_trans h1 hm)

/-- Super-Constant Deficit Stratum Closure Theorem (`c(m) <= (log_2 m - 20) / 14`). -/
theorem superconstant_closure_theorem (c L m : Nat) (hL : 3 * L < 10 * (c + 1)) (hm : 2 ^ (14 * c + 20) ≤ m)
    (segs : List (Nat × Nat × Nat)) (htot : segTotal segs = m)
    (hsum : listSum (segs.map (fun x => x.2.1)) ≤ 2 * L) (hlen : segs.length ≤ L + 1) :
    ¬ allSegsFailLinearBand L (2 ^ L + L) segs := by
  intro hfail
  have hlt : m < 2 ^ (4 * L + 5) := by rw [← htot]; exact single_exponential_threshold L segs hfail hsum hlen
  have h3_exp : 3 * (4 * L + 5) ≤ 3 * (14 * c + 20) := by
    have hL_le : 3 * L ≤ 10 * c + 10 := by rw [Nat.left_distrib 10 c 1] at hL; exact Nat.le_trans (Nat.le.step Nat.le.refl) hL
    have h2 : 4 * (3 * L) + 15 ≤ 40 * c + 55 := by
      have hm := Nat.add_le_add_right (nat_mul_le_mul_left hL_le 4) 15
      have h40 : 4 * (10 * c + 10) + 15 = 40 * c + 55 := by rw [Nat.left_distrib 4 (10 * c) 10, ← nat_mul_assoc, Nat.add_assoc]
      rw [h40] at hm; exact hm
    have hL3 : 3 * (4 * L + 5) = 4 * (3 * L) + 15 := by rw [Nat.left_distrib 3 (4 * L) 5, ← nat_mul_assoc, Nat.mul_comm 3 4, nat_mul_assoc]
    have hR3 : 3 * (14 * c + 20) = 42 * c + 60 := by rw [Nat.left_distrib 3 (14 * c) 20, ← nat_mul_assoc]
    rw [hL3, hR3]
    exact Nat.le_trans h2 (Nat.add_le_add (nat_mul_le_mul_right (Nat.le_add_right 40 2) c) (Nat.le_add_right 55 5))
  have hexp := nat_le_of_mul_le_mul_left (Nat.le.step (Nat.le.step Nat.le.refl)) h3_exp
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (Nat.le_trans (nat_pow_le_pow_right (Nat.le.step Nat.le.refl) hexp) hm))

/-- Odd-Part Locking to Segment Tail Bridge (`T + delta <= 2^L + L`). -/
theorem odd_run_plus_exit_gate_le_cap (T L_before L_after L delta : Nat)
    (hlock : T ≤ 2 ^ (L_before + L_after) + L_after) (hbef : 1 ≤ L_before)
    (hsum : L_before + L_after ≤ L) (hdel : delta ≤ 1) : T + delta ≤ 2 ^ L + L := by
  have hp := nat_pow_le_pow_right (Nat.le.step Nat.le.refl) hsum
  have ha : L_after + delta ≤ L := by
    have h1 : L_after + 1 ≤ L := by rw [Nat.add_comm L_after 1]; exact Nat.le_trans (Nat.add_le_add_right hbef L_after) hsum
    exact Nat.le_trans (Nat.add_le_add_left hdel L_after) h1
  have ht := Nat.add_le_add_right hlock delta; rw [Nat.add_assoc] at ht
  exact Nat.le_trans ht (Nat.add_le_add hp ha)

/-- Constructive list membership and suffix predicates for witness extraction. -/
inductive Mem {α : Type} (x : α) : List α → Prop
  | head (xs : List α) : Mem x (x :: xs)
  | tail (y : α) {xs : List α} : Mem x xs → Mem x (y :: xs)

def allSegsBLe (B : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (_, _, b) :: rest => b ≤ B ∧ allSegsBLe B rest

/-- Constructive Pigeonhole Empty-Band Bridge (accounting for `u_fences <= u` deleted referenced fence wires):
    if `subBlocks.length <= u + 1` and `4 + (u + 1) * (W + 1) < 4 + u_fences + listSum subBlocks`,
    constructively extracts an unreferenced sub-block `w in subBlocks` of width `W + 1 <= w`. -/
theorem pigeonhole_empty_band_of_long_run (u u_fences W : Nat) (subBlocks : List Nat)
    (huf : u_fences ≤ u) (hlen : subBlocks.length ≤ u + 1)
    (hlong : 4 + (u + 1) * (W + 1) < 4 + u_fences + listSum subBlocks) :
    ∃ w : Nat, Mem w subBlocks ∧ W + 1 ≤ w := by
  have hpad : (4 + u_fences) + (u + 1) * W ≤ 4 + (u + 1) * (W + 1) := by
    have hw1 : (u + 1) * (W + 1) = (u + 1) + (u + 1) * W := by
      rw [Nat.left_distrib (u + 1) W 1, Nat.mul_one, Nat.add_comm]
    rw [hw1, ← Nat.add_assoc 4 (u + 1) ((u + 1) * W)]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_trans huf (Nat.le.step Nat.le.refl)) 4) _
  have hgt : subBlocks.length * W < listSum subBlocks :=
    Nat.lt_of_le_of_lt (nat_mul_le_mul_right hlen W) (nat_add_lt_cancel_left (Nat.lt_of_le_of_lt hpad hlong))
  have hex : ∀ xs : List Nat, xs.length * W < listSum xs → ∃ w : Nat, Mem w xs ∧ W + 1 ≤ w := by
    intro xs; induction xs with
    | nil => intro h; change 0 * W < 0 at h; rw [Nat.zero_mul] at h; nomatch h
    | cons x rest ih =>
        intro h
        match nat_lt_or_ge W x with
        | Or.inl hwx => exact ⟨x, Mem.head rest, hwx⟩
        | Or.inr hxw =>
            have h1 : W + rest.length * W < W + listSum rest := by
              have h2 : (rest.length + 1) * W = W + rest.length * W := by
                rw [Nat.succ_mul, Nat.add_comm]
              rw [← h2]; exact Nat.lt_of_lt_of_le h (Nat.add_le_add_right hxw (listSum rest))
            match ih (nat_add_lt_cancel_left h1) with
            | ⟨w, hm, hw⟩ => exact ⟨w, Mem.tail x hm, hw⟩
  exact hex subBlocks hgt

/-- End-to-End Constructive Super-Constant Witness-Segment Extraction Bridge:
    under `3 * L < 10 * (c + 1)` and `2 ^ (14 * c + 20) <= m`, constructively extracts a pure
    power-of-2 segment `(g, u, b)` (`g >= 5 > 0`) exceeding the linear empty-band threshold. -/
theorem end_to_end_superconstant_witness_bridge (c L m : Nat)
    (hL : 3 * L < 10 * (c + 1)) (hm : 2 ^ (14 * c + 20) ≤ m)
    (segs : List (Nat × Nat × Nat)) (htot : segTotal segs = m)
    (hsum : listSum (segs.map (fun x => x.2.1)) ≤ 2 * L) (hlen : segs.length ≤ L + 1)
    (hB : allSegsBLe (2 ^ L + L) segs) :
    ∃ g u b R_after : Nat, Mem (g, u, b) segs ∧ 4 + (u + 1) * (L + R_after + 2) < g := by
  have hnot := superconstant_closure_theorem c L m hL hm segs htot hsum hlen
  have hex : ∀ xs : List (Nat × Nat × Nat), allSegsBLe (2 ^ L + L) xs →
      ¬ allSegsFailLinearBand L (2 ^ L + L) xs →
      ∃ g u b R_after : Nat, Mem (g, u, b) xs ∧ 4 + (u + 1) * (L + R_after + 2) < g := by
    intro xs; induction xs with
    | nil => intro _ hn; exact False.elim (hn True.intro)
    | cons hd rest ih =>
        match hd with
        | (g, u, b) =>
            intro ⟨hb, hBr⟩ hn
            match nat_lt_or_ge (4 + (u + 1) * (L + segTotal rest + 2)) g with
            | Or.inl hlt => exact ⟨g, u, b, segTotal rest, Mem.head rest, hlt⟩
            | Or.inr hle =>
                match ih hBr (fun hf => hn ⟨hle, hb, hf⟩) with
                | ⟨g', u', b', R', hm', hlt'⟩ => exact ⟨g', u', b', R', Mem.tail (g, u, b) hm', hlt'⟩
  exact hex segs hB hnot

end PaperXIX.SingleExponentialBridge
