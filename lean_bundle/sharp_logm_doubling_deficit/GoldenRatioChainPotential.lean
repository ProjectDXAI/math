/-!
# Paper XIX (Leaf 5 of 7): Golden-Ratio Fibonacci Chain Potential and `3*L < 10*(c + 1)` Bound

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
`<= 250` active non-comment lines, literal empty axiom footprint `[]`.
Formalizes the integer Fibonacci potential `V(e_prev, e_cur) = 34 * e_cur + 21 * e_prev`
across addition-chain traces `ChainTrace`, proving `2^3 * 17^10 < 21^10`,
`3 * L < 10 * (c + 1)`, and the direct bridge from `ChainTrace 1 1 ep (2^(m-c)) d L`
(`d + L = m`, `c <= m`) to `21^L <= 2^(c + 1) * 17^L` and `3 * L < 10 * (c + 1)`.
-/

namespace PaperXIX.GoldenRatioPotential

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ _ ih => rw [Nat.succ_mul, nat_right_distrib, Nat.succ_mul, ih]

private theorem nat_pow_add (a b : Nat) : ∀ c : Nat, a ^ (b + c) = a ^ b * a ^ c
  | 0 => (Nat.mul_one (a ^ b)).symm
  | c + 1 => by change a ^ (b + c) * a = a ^ b * (a ^ c * a); rw [nat_pow_add a b c, nat_mul_assoc]

private theorem nat_pow_mul (a b : Nat) : ∀ c : Nat, a ^ (b * c) = (a ^ b) ^ c
  | 0 => rfl
  | c + 1 => by change a ^ (b * c + b) = (a ^ b) ^ c * a ^ b; rw [nat_pow_add, nat_pow_mul a b c]

private theorem nat_mul_pow (a b : Nat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
      change (a * b) ^ n * (a * b) = (a ^ n * a) * (b ^ n * b)
      rw [nat_mul_pow a b n, ← nat_mul_assoc (a ^ n * b ^ n) a b, nat_mul_assoc (a ^ n) (b ^ n) a,
          Nat.mul_comm (b ^ n) a, ← nat_mul_assoc (a ^ n) a (b ^ n), nat_mul_assoc (a ^ n * a) (b ^ n) b]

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

private theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le.refl
  | n + 1 => nat_mul_le_mul (nat_pow_le_pow_left h n) h

private theorem nat_lt_or_ge : ∀ a b : Nat, a < b ∨ b ≤ a
  | 0, 0 => Or.inr Nat.le.refl
  | 0, b + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | a + 1, 0 => Or.inr (Nat.zero_le (a + 1))
  | a + 1, b + 1 =>
      match nat_lt_or_ge a b with
      | Or.inl h => Or.inl (Nat.succ_le_succ h)
      | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem nat_mul_lt_mul_of_pos_right {a b c : Nat} (h : a < b) (hc : 1 ≤ c) : a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := nat_mul_le_mul_right h c
  rw [nat_right_distrib, Nat.one_mul] at h1
  exact Nat.le_trans (Nat.add_le_add_left hc (a * c)) h1

private theorem nat_mul_lt_mul_of_pos_left {a b c : Nat} (h : a < b) (hc : 1 ≤ c) : c * a < c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact nat_mul_lt_mul_of_pos_right h hc

private theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : c * a < c * b) : a < b :=
  match nat_lt_or_ge a b with
  | Or.inl hab => hab
  | Or.inr hba => False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (nat_mul_le_mul_left hba c)))

private theorem nat_le_of_mul_le_mul_left {a b c : Nat} (hc : 1 ≤ c) (h : c * a ≤ c * b) : a ≤ b :=
  match nat_lt_or_ge b a with
  | Or.inr hab => hab
  | Or.inl hba => False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (nat_mul_lt_mul_of_pos_left hba hc) h))

private theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | _, 0, _ => rfl
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

private theorem nat_le_of_add_eq {a b d : Nat} (h : a + d = b) : a ≤ b := by
  rw [← h]; exact Nat.le_add_right a d

private theorem nat_lt_of_add_succ_eq {a b d : Nat} (h : a + (d + 1) = b) : a < b := by
  rw [← h]; exact Nat.succ_le_succ (Nat.le_add_right a d)

/-- Golden-ratio integer potential `V = 34 * e_cur + 21 * e_prev` at doubling steps. -/
theorem golden_potential_doubling (e_prev e_cur : Nat) (hstep : e_cur ≤ 2 * e_prev) :
    34 * (2 * e_cur) + 21 * e_cur ≤ 2 * (34 * e_cur + 21 * e_prev) := by
  have hL : 34 * (2 * e_cur) + 21 * e_cur = 68 * e_cur + 21 * e_cur := by rw [← nat_mul_assoc]
  have hR : 2 * (34 * e_cur + 21 * e_prev) = 68 * e_cur + 21 * (2 * e_prev) := by
    rw [Nat.left_distrib, ← nat_mul_assoc 2 34 e_cur, ← nat_mul_assoc 2 21 e_prev,
        Nat.mul_comm 2 21, nat_mul_assoc 21 2 e_prev]
  rw [hL, hR]; exact Nat.add_le_add_left (nat_mul_le_mul_left hstep 21) (68 * e_cur)

/-- Golden-ratio integer potential at non-doubling steps (`21 * 55 = 1155 <= 1156 = 34 * 34`). -/
theorem golden_potential_nondoubling (e_prev e_cur e_next : Nat) (hnd : e_next ≤ e_cur + e_prev) :
    21 * (34 * e_next + 21 * e_cur) ≤ 34 * (34 * e_cur + 21 * e_prev) := by
  have h1 : 34 * e_next + 21 * e_cur ≤ 55 * e_cur + 34 * e_prev := by
    have ha := Nat.add_le_add_right (nat_mul_le_mul_left hnd 34) (21 * e_cur)
    rw [Nat.left_distrib, Nat.add_comm (34 * e_cur) (34 * e_prev), Nat.add_assoc,
        ← nat_right_distrib 34 21 e_cur, Nat.add_comm (34 * e_prev)] at ha
    exact ha
  have h3 : 21 * (34 * e_next + 21 * e_cur) ≤ 21 * (55 * e_cur + 34 * e_prev) :=
    nat_mul_le_mul_left h1 21
  have h4 : 21 * (55 * e_cur + 34 * e_prev) = 1155 * e_cur + 714 * e_prev := by
    rw [Nat.left_distrib, ← nat_mul_assoc, ← nat_mul_assoc]
  have h5 : 34 * (34 * e_cur + 21 * e_prev) = 1156 * e_cur + 714 * e_prev := by
    rw [Nat.left_distrib, ← nat_mul_assoc, ← nat_mul_assoc]
  rw [h4] at h3; rw [h5]
  exact Nat.le_trans h3 (Nat.add_le_add_right (nat_mul_le_mul_right (Nat.le.step Nat.le.refl) e_cur) _)

/-- Valid non-decreasing addition-chain trace tracking `d` doublings and `l` non-doublings. -/
inductive ChainTrace : Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | nil (e0 e1 : Nat) (h : e1 ≤ 2 * e0) : ChainTrace e0 e1 e0 e1 0 0
  | dbl {e0 e1 ep ec d l : Nat} (tr : ChainTrace e0 e1 ep ec d l) (h : ec ≤ 2 * ep) :
      ChainTrace e0 e1 ec (2 * ec) (d + 1) l
  | nondbl {e0 e1 ep ec en d l : Nat} (tr : ChainTrace e0 e1 ep ec d l)
      (hnd : en ≤ ec + ep) (h2 : en ≤ 2 * ec) :
      ChainTrace e0 e1 ec en d (l + 1)

/-- Global sharp golden-ratio chain potential invariant across arbitrary traces. -/
theorem sharp_golden_chain_invariant {e0 e1 ep ec d l : Nat} (tr : ChainTrace e0 e1 ep ec d l) :
    21 ^ l * (34 * ec + 21 * ep) ≤ 2 ^ d * 34 ^ l * (34 * e1 + 21 * e0) := by
  match tr with
  | .nil _ _ _ => change 1 * (34 * e1 + 21 * e0) ≤ 1 * 1 * (34 * e1 + 21 * e0); exact Nat.le.refl
  | .dbl (ep := ep') (ec := ec') (d := d') (l := l') tr' h =>
      have ih := sharp_golden_chain_invariant tr'
      have h1 := nat_mul_le_mul_left (golden_potential_doubling ep' ec' h) (21 ^ l')
      have h2 : 21 ^ l' * (2 * (34 * ec' + 21 * ep')) = 2 * (21 ^ l' * (34 * ec' + 21 * ep')) := by
        rw [← nat_mul_assoc, Nat.mul_comm (21 ^ l') 2, nat_mul_assoc]
      have h3 := nat_mul_le_mul_left ih 2
      have h4 : 2 * (2 ^ d' * 34 ^ l' * (34 * e1 + 21 * e0)) =
                (2 ^ d' * 2) * 34 ^ l' * (34 * e1 + 21 * e0) := by
        rw [← nat_mul_assoc, ← nat_mul_assoc, Nat.mul_comm 2 (2 ^ d')]
      rw [h2] at h1; rw [h4] at h3; exact Nat.le_trans h1 h3
  | .nondbl (ep := ep') (ec := ec') (en := en') (d := d') (l := l') tr' hnd _ =>
      have ih := sharp_golden_chain_invariant tr'
      have h1 : (21 ^ l' * 21) * (34 * en' + 21 * ec') = 21 ^ l' * (21 * (34 * en' + 21 * ec')) :=
        nat_mul_assoc (21 ^ l') 21 _
      have h2 := nat_mul_le_mul_left (golden_potential_nondoubling ep' ec' en' hnd) (21 ^ l')
      have h3 : 21 ^ l' * (34 * (34 * ec' + 21 * ep')) = 34 * (21 ^ l' * (34 * ec' + 21 * ep')) := by
        rw [← nat_mul_assoc, Nat.mul_comm (21 ^ l') 34, nat_mul_assoc]
      have h4 := nat_mul_le_mul_left ih 34
      have h5 : 34 * (2 ^ d' * 34 ^ l' * (34 * e1 + 21 * e0)) =
                2 ^ d' * (34 ^ l' * 34) * (34 * e1 + 21 * e0) := by
        rw [← nat_mul_assoc, ← nat_mul_assoc, Nat.mul_comm 34 (2 ^ d'),
            nat_mul_assoc (2 ^ d') 34 (34 ^ l'), Nat.mul_comm 34 (34 ^ l')]
      rw [h3] at h2; rw [h5] at h4; exact h1 ▸ Nat.le_trans h2 h4

/-- Compact rational dominance witness `2^3 * 17^10 < 21^10`. -/
theorem golden_ratio_power_dominance : 2 ^ 3 * 17 ^ 10 < 21 ^ 10 := by
  have hA5 := nat_pow_le_pow_left (nat_le_of_add_eq (a := 38 * 17 ^ 2) (b := 25 * 21 ^ 2) (d := 43) rfl) 5
  rw [nat_mul_pow, nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul] at hA5
  have hB2 := nat_pow_le_pow_left (nat_le_of_add_eq (a := 23 * 25 ^ 2) (b := 10 * 38 ^ 2) (d := 65) rfl) 2
  rw [nat_mul_pow, nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul] at hB2
  have hB3 : (23 ^ 2 * 38) * 25 ^ 4 ≤ 10 ^ 2 * 38 ^ 5 := by
    have hm := nat_mul_le_mul_right hB2 38
    rw [nat_mul_assoc (23 ^ 2), Nat.mul_comm (25 ^ 4) 38, ← nat_mul_assoc, nat_mul_assoc (10 ^ 2)] at hm
    exact hm
  have hC : 8 * (10 ^ 2 * 25) < 23 ^ 2 * 38 := nat_lt_of_add_succ_eq (d := 101) rfl
  have hC1 := nat_mul_lt_mul_of_pos_right hC (nat_pow_pos (nat_le_of_add_eq (d := 24) rfl) 4)
  have hC2 : (10 ^ 2 * 25 ^ 5) * 2 ^ 3 < 10 ^ 2 * 38 ^ 5 := by
    have hrew : (10 ^ 2 * 25 ^ 5) * 2 ^ 3 = 8 * (10 ^ 2 * 25) * 25 ^ 4 := by
      have h5 : 25 ^ 5 = 25 * 25 ^ 4 := Nat.mul_comm (25 ^ 4) 25
      rw [h5, Nat.mul_comm _ (2 ^ 3), ← nat_mul_assoc (10 ^ 2) 25 (25 ^ 4), ← nat_mul_assoc]
    rw [hrew]; exact Nat.le_trans hC1 hB3
  have hD1 : (10 ^ 2 * 25 ^ 5) * (2 ^ 3 * 17 ^ 10) < (10 ^ 2 * 38 ^ 5) * 17 ^ 10 := by
    rw [← nat_mul_assoc]
    exact nat_mul_lt_mul_of_pos_right hC2 (nat_pow_pos (nat_le_of_add_eq (d := 16) rfl) 10)
  have hD2 : (10 ^ 2 * 38 ^ 5) * 17 ^ 10 ≤ (10 ^ 2 * 25 ^ 5) * 21 ^ 10 := by
    rw [nat_mul_assoc (10 ^ 2) (38 ^ 5), nat_mul_assoc (10 ^ 2) (25 ^ 5)]
    exact nat_mul_le_mul_left hA5 (10 ^ 2)
  exact nat_lt_of_mul_lt_mul_left (Nat.le_trans hD1 hD2)

/-- Sharp `3 * L < 10 * (c + 1)` non-doubling step bound from `21^L <= 2^(c + 1) * 17^L`. -/
theorem sharp_nondoubling_bound_10_over_3 (c L : Nat) (h : 21 ^ L ≤ 2 ^ (c + 1) * 17 ^ L) :
    3 * L < 10 * (c + 1) := by
  match nat_lt_or_ge (3 * L) (10 * (c + 1)) with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
      have h3 := nat_pow_le_pow_left h 3
      rw [nat_mul_pow, ← nat_pow_mul, ← nat_pow_mul, ← nat_pow_mul,
          Nat.mul_comm L 3, Nat.mul_comm (c + 1) 3] at h3
      have hdom : ∀ k : Nat, 1 ≤ k → 2 ^ (3 * k) * 17 ^ (10 * k) < 21 ^ (10 * k) := by
        intro k hk; induction k with
        | zero => nomatch hk
        | succ k ih =>
            cases k with
            | zero => exact golden_ratio_power_dominance
            | succ k' =>
                have h1 := ih (Nat.succ_le_succ (Nat.zero_le k'))
                have hp1 : 1 ≤ 21 ^ (10 * (k' + 1)) := nat_pow_pos (nat_le_of_add_eq (d := 20) rfl) _
                have hp2 : 1 ≤ 2 ^ 3 * 17 ^ 10 :=
                  nat_mul_le_mul (nat_pow_pos (Nat.le.step Nat.le.refl) 3)
                    (nat_pow_pos (nat_le_of_add_eq (d := 16) rfl) 10)
                have hm1 := nat_mul_lt_mul_of_pos_right h1 hp2
                have hm2 := nat_mul_lt_mul_of_pos_left golden_ratio_power_dominance hp1
                have hL : (2 ^ (3 * (k' + 1)) * 17 ^ (10 * (k' + 1))) * (2 ^ 3 * 17 ^ 10) =
                          2 ^ (3 * (k' + 2)) * 17 ^ (10 * (k' + 2)) := by
                  rw [nat_mul_assoc, ← nat_mul_assoc (17 ^ _), Nat.mul_comm (17 ^ _) (2 ^ 3),
                      nat_mul_assoc (2 ^ 3), ← nat_mul_assoc (2 ^ _), ← nat_pow_add, ← nat_pow_add]; rfl
                have hR : 21 ^ (10 * (k' + 1)) * 21 ^ 10 = 21 ^ (10 * (k' + 2)) := by rw [← nat_pow_add]; rfl
                rw [hL] at hm1; rw [hR] at hm2
                exact Nat.le_trans hm1 (Nat.le_trans (Nat.le.step Nat.le.refl) hm2)
      let d := 3 * L - 10 * (c + 1)
      have hd : 10 * (c + 1) + d = 3 * L := by rw [Nat.add_comm]; exact nat_sub_add_cancel hge
      have hs1 := nat_mul_lt_mul_of_pos_right (hdom (c + 1) (Nat.succ_le_succ (Nat.zero_le c)))
        (nat_pow_pos (nat_le_of_add_eq (a := 1) (b := 17) (d := 16) rfl) d)
      have hs2 := nat_mul_le_mul_left
        (nat_pow_le_pow_left (nat_le_of_add_eq (a := 17) (b := 21) (d := 4) rfl) d)
        (21 ^ (10 * (c + 1)))
      rw [nat_mul_assoc, ← nat_pow_add, hd] at hs1; rw [← nat_pow_add, hd] at hs2
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.le_trans hs1 hs2) h3))

/-- Direct Bridge Theorem from `ChainTrace 1 1 ep (2^(m - c)) d L` (`d + L = m`, `c <= m`)
    to `21^L <= 2^(c + 1) * 17^L` and `3 * L < 10 * (c + 1)` via `55 < 68 = 2 * 34`. -/
theorem chain_trace_deficit_nondoubling_bound {ep d L m c : Nat}
    (tr : ChainTrace 1 1 ep (2 ^ (m - c)) d L) (hsteps : d + L = m) (hc : c ≤ m) :
    21 ^ L ≤ 2 ^ (c + 1) * 17 ^ L ∧ 3 * L < 10 * (c + 1) := by
  have hinv := sharp_golden_chain_invariant tr
  have hL1 : (34 * 2 ^ (m - c)) * 21 ^ L ≤ 2 ^ d * 34 ^ L * 55 := by
    rw [Nat.mul_comm (34 * 2 ^ (m - c)) (21 ^ L)]
    exact Nat.le_trans (nat_mul_le_mul_left (Nat.le_add_right _ (21 * ep)) (21 ^ L)) hinv
  have hR1 : 2 ^ d * 34 ^ L * 55 ≤ (34 * 2 ^ (m - c)) * (2 ^ (c + 1) * 17 ^ L) := by
    have h34 : 34 ^ L = 2 ^ L * 17 ^ L := nat_mul_pow 2 17 L
    have hm : 2 ^ m = 2 ^ (m - c) * 2 ^ c :=
      calc 2 ^ m = 2 ^ ((m - c) + c) := congrArg (2 ^ ·) (nat_sub_add_cancel hc).symm
        _ = 2 ^ (m - c) * 2 ^ c := nat_pow_add 2 (m - c) c
    have h55 : 2 ^ d * 34 ^ L * 55 ≤ (2 ^ m * 17 ^ L) * (34 * 2) := by
      rw [h34, ← nat_mul_assoc (2 ^ d) (2 ^ L) (17 ^ L), ← nat_pow_add 2 d L, hsteps]
      exact nat_mul_le_mul_left (nat_le_of_add_eq (a := 55) (b := 68) (d := 13) rfl) (2 ^ m * 17 ^ L)
    have hrew : (2 ^ m * 17 ^ L) * (34 * 2) = (34 * 2 ^ (m - c)) * (2 ^ (c + 1) * 17 ^ L) := by
      rw [hm]
      calc ((2 ^ (m - c) * 2 ^ c) * 17 ^ L) * (34 * 2)
        _ = 2 ^ (m - c) * ((2 ^ c * 17 ^ L) * (34 * 2)) := by
            rw [nat_mul_assoc (2 ^ (m - c)) (2 ^ c) (17 ^ L), nat_mul_assoc (2 ^ (m - c))]
        _ = 2 ^ (m - c) * (34 * ((2 ^ c * 2) * 17 ^ L)) := by
            apply congrArg (2 ^ (m - c) * ·)
            rw [← nat_mul_assoc (2 ^ c * 17 ^ L) 34 2, Nat.mul_comm (2 ^ c * 17 ^ L) 34,
                nat_mul_assoc 34 (2 ^ c * 17 ^ L) 2, nat_mul_assoc (2 ^ c) (17 ^ L) 2,
                Nat.mul_comm (17 ^ L) 2, ← nat_mul_assoc (2 ^ c) 2 (17 ^ L)]
        _ = (34 * 2 ^ (m - c)) * ((2 ^ c * 2) * 17 ^ L) := by
            rw [← nat_mul_assoc (2 ^ (m - c)) 34, Nat.mul_comm (2 ^ (m - c)) 34]
        _ = (34 * 2 ^ (m - c)) * (2 ^ (c + 1) * 17 ^ L) := rfl
    rw [← hrew]; exact h55
  have hpos : 1 ≤ 34 * 2 ^ (m - c) := by
    change 1 * 1 ≤ 34 * 2 ^ (m - c)
    exact nat_mul_le_mul (nat_le_of_add_eq (a := 1) (b := 34) (d := 33) rfl)
      (nat_pow_pos (Nat.le.step Nat.le.refl) (m - c))
  have h21 := nat_le_of_mul_le_mul_left hpos (Nat.le_trans hL1 hR1)
  exact ⟨h21, sharp_nondoubling_bound_10_over_3 c L h21⟩

end PaperXIX.GoldenRatioPotential
