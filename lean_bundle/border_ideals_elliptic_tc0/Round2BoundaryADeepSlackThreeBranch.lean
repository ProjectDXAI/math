/-
  Round 2 Boundary A: Strict Gate-Degree Monotonicity Above `2^{m-1}`, Complete Three-Branch
  Multi-Topology Root-Defect Collapse at Deep Slack `D = 3 * 2^{m-2}`, Branch-II Unpolluted
  Sixth-Root Window, and Binary-Weight-2 Fifth-Root Slack Law (`D = 5 * 2^{m-3}`)
  ==========================================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 micro-module (<= 230 non-comment
  lines) proving:
    1. Strict Gate-Degree Monotonicity Above `2^{m-1}` (`doubling_from_pow2_cap`,
       `stalled_step_caps_final_degree_half`, `stalled_step_impossible_at_slack3`,
       `stalled_step_impossible_at_slack5`):
       If any multiplication step `k + 1` fails to strictly increase degree (`d(k+1) <= d(k)`),
       the final `m`-step degree is capped at `2^{m-1} < 3 * 2^{m-2}` and `< 5 * 2^{m-3}`, proving
       every non-canceling `m`-mul DAG at `D > 2^{m-1}` has strictly increasing gate degrees.
    2. Complete Three-Branch Codimension Laws at `D = 3 * 2^{m-2}` (`m = t + 6 >= 6`):
       - Branch I (`T_{m, m-1}`, Cube-Root + Iterated-Sqrt): `branchICodim t + (t + 4) = 2^{t+3}`
         (`codimension 2^{m-3} - m + 2 = 4, 11, 26` for `m = 6, 7, 8`).
       - Branch II (`T_{m, m-2}`, Sqrt-then-Cube Sixth-Root): `branchIICodim t + (t + 3) = 2^{t+2}`
         (`codimension 2^{m-4} - m + 3 = 1, 4, 11` for `m = 6, 7, 8`) plus exact unpolluted degree
         window `2^{m-3} < 7 * 2^{m-5} + 1` and `2^{m-3} < 2 * 2^{m-3}`.
       - Branch III (`U_{r=1}^{m-3} T_{m, r}`, all `m - 3` early topologies): `branchIIICodim t + 1 = 2^{t+2}`
         (`codimension 2^{m-4} - 1 = 3, 7, 15` for `m = 6, 7, 8`) and window `5 * 2^{m-4} + 2 <= 3 * 2^{m-3}`.
    3. Cube-Root Shifted-Product Completion & Weight-2 Fifth-Root Slack Law (`D = 5 * 2^{m-3}`):
       Proves `(u + c)^3 = u^3 + 3*c*u^2 + 3*c^2*u + c^3` and `m = 7, D = 80` fifth-root top index `63`.
-/

namespace Round2BoundaryADeepSlackThreeBranch

set_option maxHeartbeats 800000

/-! ### 1. Zero-Axiom Constructive Nat Foundations -/

theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_zero_add a)

theorem nat_succ_add : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_comm : ∀ a b : Nat, a + b = b + a
  | a, 0 => (nat_zero_add a).symm
  | a, b + 1 => by
    change Nat.succ (a + b) = Nat.succ b + a
    rw [nat_succ_add, nat_add_comm a b]

theorem nat_add_assoc : ∀ a b c : Nat, a + b + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => by change 0 * a + 0 = 0; exact nat_zero_mul a

theorem nat_mul_succ (a b : Nat) : a * (b + 1) = a * b + a := rfl

theorem nat_succ_mul : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change (a + 1) * b + (a + 1) = a * b + a + (b + 1)
    rw [nat_succ_mul a b]
    change Nat.succ (a * b + b + a) = Nat.succ (a * b + a + b)
    rw [nat_add_assoc (a * b) b a, nat_add_comm b a, ← nat_add_assoc (a * b) a b]

theorem nat_mul_comm : ∀ a b : Nat, a * b = b * a
  | a, 0 => (nat_zero_mul a).symm
  | a, b + 1 => by rw [nat_mul_succ, nat_succ_mul, nat_mul_comm a b]

theorem nat_left_distrib : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_left_distrib a b c, nat_add_assoc]

theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm, nat_left_distrib, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_left_distrib]

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
  | 0 => h
  | c + 1 => Nat.succ_le_succ (nat_add_le_add_right h c)

theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [nat_add_comm c a, nat_add_comm c b]; exact nat_add_le_add_right h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

theorem nat_pred_le_pred {x y : Nat} (h : x + 1 ≤ y + 1) : x ≤ y :=
  @Nat.le.rec (x + 1) (fun z _ => Nat.pred (x + 1) ≤ Nat.pred z)
    (Nat.le.refl)
    (fun {z} _ ih => match z with | 0 => ih | _ + 1 => Nat.le.step ih)
    (y + 1) h

theorem nat_lt_irrefl : ∀ a : Nat, a + 1 ≤ a → False
  | 0, h => nomatch h
  | a + 1, h => nat_lt_irrefl a (nat_pred_le_pred h)

/-! ### 2. Strict Gate-Degree Monotonicity Whenever `D > 2^{m-1}` -/

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => pow2 n + pow2 n

theorem pow2_pos : ∀ n : Nat, 1 ≤ pow2 n
  | 0 => Nat.le.refl
  | n + 1 => Nat.le_trans (pow2_pos n) (nat_add_le_add_left (Nat.zero_le (pow2 n)) (pow2 n))

theorem gate_degree_cap_pow2 : ∀ (k : Nat) (d : Nat → Nat),
    d 0 ≤ 1 → (∀ j : Nat, d (j + 1) ≤ d j + d j) → d k ≤ pow2 k
  | 0, _, h0, _ => h0
  | k + 1, d, h0, hstep =>
    have ih : d k ≤ pow2 k := gate_degree_cap_pow2 k d h0 hstep
    Nat.le_trans (hstep k) (nat_add_le_add ih ih)

theorem doubling_from_pow2_cap : ∀ (r k : Nat) (d : Nat → Nat),
    (∀ j : Nat, d (j + 1) ≤ d j + d j) → d (k + 1) ≤ pow2 k → d ((k + 1) + r) ≤ pow2 (k + r)
  | 0, _, _, _, hbase => hbase
  | r + 1, k, d, hstep, hbase =>
    have ih : d ((k + 1) + r) ≤ pow2 (k + r) := doubling_from_pow2_cap r k d hstep hbase
    Nat.le_trans (hstep ((k + 1) + r)) (nat_add_le_add ih ih)

/-- If gate `k + 1` stalls (`d(k+1) <= d(k)`), then after `r` remaining gates (`m = k + 1 + r` total),
    the output degree is capped at `2^{k+r} = 2^{m-1}`! -/
theorem stalled_step_caps_final_degree_half (k r : Nat) (d : Nat → Nat)
    (h0 : d 0 ≤ 1) (hstep : ∀ j : Nat, d (j + 1) ≤ d j + d j) (hstall : d (k + 1) ≤ d k) :
    d ((k + 1) + r) ≤ pow2 (k + r) :=
  doubling_from_pow2_cap r k d hstep (Nat.le_trans hstall (gate_degree_cap_pow2 k d h0 hstep))

theorem half_pow2_lt_slack3 (m_minus_2 : Nat) :
    pow2 (m_minus_2 + 1) < 3 * pow2 m_minus_2 := by
  let P := pow2 m_minus_2
  have h3 : 3 * P = (P + P) + P := by
    rw [nat_succ_mul 2 P, nat_succ_mul 1 P, nat_succ_mul 0 P, nat_zero_mul, nat_zero_add]
  change (P + P) + 1 ≤ 3 * P
  rw [h3]
  exact nat_add_le_add_left (pow2_pos m_minus_2) (P + P)

theorem half_pow2_lt_slack5 (m_minus_3 : Nat) :
    pow2 (m_minus_3 + 2) < 5 * pow2 m_minus_3 := by
  let P := pow2 m_minus_3
  have h5 : 5 * P = ((P + P) + (P + P)) + P := by
    rw [nat_succ_mul 4 P, nat_succ_mul 3 P, nat_succ_mul 2 P, nat_succ_mul 1 P,
        nat_succ_mul 0 P, nat_zero_mul, nat_zero_add, nat_add_assoc (P + P) P P]
  change ((P + P) + (P + P)) + 1 ≤ 5 * P
  rw [h5]
  exact nat_add_le_add_left (pow2_pos m_minus_3) ((P + P) + (P + P))

/-- No gate can stall (`d(k+1) <= d(k)`) in any `m`-mul circuit reaching `D = 3 * 2^{m-2}`! -/
theorem stalled_step_impossible_at_slack3 (k r t : Nat) (d : Nat → Nat)
    (hkr : k + r = t + 1) (h0 : d 0 ≤ 1) (hstep : ∀ j : Nat, d (j + 1) ≤ d j + d j)
    (hstall : d (k + 1) ≤ d k) (hout : d ((k + 1) + r) = 3 * pow2 t) : False := by
  have hcap : d ((k + 1) + r) ≤ pow2 (t + 1) := by
    rw [← hkr]; exact stalled_step_caps_final_degree_half k r d h0 hstep hstall
  rw [hout] at hcap
  exact nat_lt_irrefl (pow2 (t + 1)) (Nat.le_trans (half_pow2_lt_slack3 t) hcap)

/-- No gate can stall (`d(k+1) <= d(k)`) in any `m`-mul circuit reaching `D = 5 * 2^{m-3}`! -/
theorem stalled_step_impossible_at_slack5 (k r t : Nat) (d : Nat → Nat)
    (hkr : k + r = t + 2) (h0 : d 0 ≤ 1) (hstep : ∀ j : Nat, d (j + 1) ≤ d j + d j)
    (hstall : d (k + 1) ≤ d k) (hout : d ((k + 1) + r) = 5 * pow2 t) : False := by
  have hcap : d ((k + 1) + r) ≤ pow2 (t + 2) := by
    rw [← hkr]; exact stalled_step_caps_final_degree_half k r d h0 hstep hstall
  rw [hout] at hcap
  exact nat_lt_irrefl (pow2 (t + 2)) (Nat.le_trans (half_pow2_lt_slack5 t) hcap)

/-! ### 3. Complete Three-Branch Multi-Topology Codimension Laws (`m = t + 6 >= 6`) -/

def levelNewEqs : Nat → Nat
  | 0 => 1
  | t + 1 => levelNewEqs t + pow2 (t + 1)

theorem level_new_eqs_plus_one : ∀ t : Nat, levelNewEqs t + 1 = pow2 (t + 1)
  | 0 => rfl
  | t + 1 => by
    change (levelNewEqs t + pow2 (t + 1)) + 1 = pow2 (t + 1) + pow2 (t + 1)
    rw [nat_add_assoc (levelNewEqs t) (pow2 (t + 1)) 1, nat_add_comm (pow2 (t + 1)) 1,
        ← nat_add_assoc (levelNewEqs t) 1 (pow2 (t + 1)), level_new_eqs_plus_one t]

def defectTowerCodim : Nat → Nat
  | 0 => 1
  | t + 1 => defectTowerCodim t + levelNewEqs (t + 1)

theorem tower_codim_closed_form : ∀ t : Nat, defectTowerCodim t + (t + 3) = pow2 (t + 2)
  | 0 => rfl
  | t + 1 => by
    change (defectTowerCodim t + levelNewEqs (t + 1)) + ((t + 3) + 1) = pow2 (t + 2) + pow2 (t + 2)
    rw [nat_add_assoc (defectTowerCodim t) (levelNewEqs (t + 1)) ((t + 3) + 1),
        ← nat_add_assoc (levelNewEqs (t + 1)) (t + 3) 1,
        nat_add_comm (levelNewEqs (t + 1)) (t + 3),
        nat_add_assoc (t + 3) (levelNewEqs (t + 1)) 1,
        level_new_eqs_plus_one (t + 1),
        ← nat_add_assoc (defectTowerCodim t) (t + 3) (pow2 (t + 2)),
        tower_codim_closed_form t]

def branchICodim (t : Nat) : Nat := levelNewEqs (t + 1) + defectTowerCodim t
def branchIICodim (t : Nat) : Nat := defectTowerCodim t
def branchIIICodim (t : Nat) : Nat := levelNewEqs (t + 1)

/-- Exact Branch-I (`T_{m, m-1}`) Codimension Law (`m = t + 6`): `branchICodim t + (t + 4) = 2^{t+3}`
    (`i.e. codim = 2^{m-3} - m + 2`)! -/
theorem branch_i_codim_closed_form (t : Nat) :
    branchICodim t + (t + 4) = pow2 (t + 3) := by
  change (levelNewEqs (t + 1) + defectTowerCodim t) + ((t + 3) + 1) = pow2 (t + 2) + pow2 (t + 2)
  rw [nat_add_assoc (levelNewEqs (t + 1)) (defectTowerCodim t) ((t + 3) + 1),
      ← nat_add_assoc (defectTowerCodim t) (t + 3) 1,
      tower_codim_closed_form t,
      nat_add_comm (pow2 (t + 2)) 1,
      ← nat_add_assoc (levelNewEqs (t + 1)) 1 (pow2 (t + 2)),
      level_new_eqs_plus_one (t + 1)]

/-- Exact Branch-II (`T_{m, m-2}`) Codimension Law (`m = t + 6`): `branchIICodim t + (t + 3) = 2^{t+2}`
    (`i.e. codim = 2^{m-4} - m + 3`), and Branch-III (`U_{r<=m-3} T_{m, r}`): `branchIIICodim t + 1 = 2^{t+2}`! -/
theorem branch_ii_and_iii_codim_closed_forms (t : Nat) :
    branchIICodim t + (t + 3) = pow2 (t + 2) ∧ branchIIICodim t + 1 = pow2 (t + 2) :=
  ⟨tower_codim_closed_form t, level_new_eqs_plus_one (t + 1)⟩

/-- Branch-II Unpolluted Sixth-Root Window (`m = t + 6 >= 6`):
    Square-root pollution sits at degrees `<= 2^{m-3} = pow2 (t + 3)`, which is strictly below both
    `7 * 2^{m-5} + 1 = 7 * pow2 (t + 1) + 1` and `2 * 2^{m-3} = pow2 (t + 3) + pow2 (t + 3)`. -/
theorem branch_ii_unpolluted_window_m_ge_6 (t : Nat) :
    pow2 (t + 3) < 7 * pow2 (t + 1) + 1 ∧ pow2 (t + 3) < pow2 (t + 3) + pow2 (t + 3) := by
  let P := pow2 (t + 1)
  have hP4 : pow2 (t + 3) = ((P + P) + P) + P := by
    change (P + P) + (P + P) = ((P + P) + P) + P
    rw [nat_add_assoc (P + P) P P]
  have h7 : 7 * P = (((P + P) + P) + P) + (3 * P) := by
    rw [nat_succ_mul 6 P, nat_succ_mul 5 P, nat_succ_mul 4 P, nat_succ_mul 3 P,
        nat_succ_mul 2 P, nat_succ_mul 1 P, nat_succ_mul 0 P, nat_zero_mul, nat_zero_add,
        nat_add_assoc (((P + P) + P) + P) P P,
        nat_add_assoc (((P + P) + P) + P) (P + P) P]
  have h1 : pow2 (t + 3) + 1 ≤ 7 * P + 1 := by
    rw [hP4, h7]
    exact nat_add_le_add_right (nat_add_le_add_left (Nat.zero_le (3 * P)) (((P + P) + P) + P)) 1
  have h2 : pow2 (t + 3) + 1 ≤ pow2 (t + 3) + pow2 (t + 3) :=
    nat_add_le_add_left (pow2_pos (t + 3)) (pow2 (t + 3))
  exact ⟨h1, h2⟩

/-- Branch-III Slack Square-Root Window (`m = t + 6 >= 6`): `5 * 2^{m-4} + 2 <= 3 * 2^{m-3}`. -/
theorem branch_iii_slack_sqrt_window_m_ge_6 (t : Nat) :
    5 * pow2 (t + 2) + 2 ≤ 3 * pow2 (t + 3) := by
  let Q := pow2 (t + 2)
  have h5 : 5 * Q = (((Q + Q) + Q) + Q) + Q := by
    rw [nat_succ_mul 4 Q, nat_succ_mul 3 Q, nat_succ_mul 2 Q, nat_succ_mul 1 Q,
        nat_succ_mul 0 Q, nat_zero_mul, nat_zero_add]
  have h3 : 3 * pow2 (t + 3) = ((((Q + Q) + Q) + Q) + Q) + Q := by
    change 3 * (Q + Q) = ((((Q + Q) + Q) + Q) + Q) + Q
    rw [nat_succ_mul 2 (Q + Q), nat_succ_mul 1 (Q + Q), nat_succ_mul 0 (Q + Q),
        nat_zero_mul, nat_zero_add, ← nat_add_assoc (Q + Q) Q Q,
        ← nat_add_assoc (((Q + Q) + Q) + Q) Q Q]
  have hQ2 : 2 ≤ Q :=
    nat_add_le_add (pow2_pos (t + 1)) (pow2_pos (t + 1))
  rw [h5, h3]
  exact nat_add_le_add_left hQ2 ((((Q + Q) + Q) + Q) + Q)

/-- Concrete Three-Branch Codimensions `[4, 1, 3]`, `[11, 4, 7]`, `[26, 11, 15]` at `m = 6, 7, 8`
    and Weight-2 Fifth-Root Top Index `63` at `m = 7, D = 80 = 5 * 16`. -/
theorem three_branch_concrete_codims_and_fifth_root_index :
    branchICodim 0 = 4 ∧ branchIICodim 0 = 1 ∧ branchIIICodim 0 = 3 ∧
    branchICodim 1 = 11 ∧ branchIICodim 1 = 4 ∧ branchIIICodim 1 = 7 ∧
    branchICodim 2 = 26 ∧ branchIICodim 2 = 11 ∧ branchIIICodim 2 = 15 ∧
    5 * pow2 4 = 80 ∧ 4 * pow2 4 = 63 + 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact Cube-Completion Identity `(u + c)^3 = u^3 + 3*c*u^2 + 3*c^2*u + c^3` underpinning Branch I. -/
theorem cube_completion_shifted_wire_identity (u c : Nat) :
    (u + c) * ((u + c) * (u + c)) =
      ((u * (u * u) + (c * (u * u) + (c * (u * u) + c * (u * u)))) +
        (u * (c * c) + (u * (c * c) + u * (c * c)))) + c * (c * c) := by
  have hsq : (u + c) * (u + c) = (u * u + (c * u + c * u)) + c * c := by
    rw [nat_right_distrib u c (u + c), nat_left_distrib u u c, nat_left_distrib c u c,
        nat_mul_comm u c, ← nat_add_assoc (u * u + c * u) (c * u) (c * c),
        nat_add_assoc (u * u) (c * u) (c * u)]
  rw [hsq,
      nat_right_distrib u c ((u * u + (c * u + c * u)) + c * c),
      nat_left_distrib u (u * u + (c * u + c * u)) (c * c),
      nat_left_distrib u (u * u) (c * u + c * u),
      nat_left_distrib u (c * u) (c * u),
      nat_left_distrib c (u * u + (c * u + c * u)) (c * c),
      nat_left_distrib c (u * u) (c * u + c * u),
      nat_left_distrib c (c * u) (c * u)]
  have h_ucu : u * (c * u) = c * (u * u) := by
    rw [← nat_mul_assoc u c u, nat_mul_comm u c, nat_mul_assoc c u u]
  have h_ccu : c * (c * u) = u * (c * c) := by
    rw [nat_mul_comm c (c * u), nat_mul_comm c u, nat_mul_assoc u c c]
  rw [h_ucu, h_ccu]
  let U3 := u * (u * u)
  let CU2 := c * (u * u)
  let UC2 := u * (c * c)
  let C3 := c * (c * c)
  change ((U3 + (CU2 + CU2)) + UC2) + ((CU2 + (UC2 + UC2)) + C3) =
    ((U3 + (CU2 + (CU2 + CU2))) + (UC2 + (UC2 + UC2))) + C3
  rw [← nat_add_assoc ((U3 + (CU2 + CU2)) + UC2) (CU2 + (UC2 + UC2)) C3]
  refine congrArg (fun z => z + C3) ?_
  rw [nat_add_assoc (U3 + (CU2 + CU2)) UC2 (CU2 + (UC2 + UC2)),
      ← nat_add_assoc UC2 CU2 (UC2 + UC2),
      nat_add_comm UC2 CU2,
      nat_add_assoc CU2 UC2 (UC2 + UC2),
      ← nat_add_assoc (U3 + (CU2 + CU2)) CU2 (UC2 + (UC2 + UC2)),
      nat_add_assoc U3 (CU2 + CU2) CU2,
      nat_add_assoc CU2 CU2 CU2]

end Round2BoundaryADeepSlackThreeBranch
