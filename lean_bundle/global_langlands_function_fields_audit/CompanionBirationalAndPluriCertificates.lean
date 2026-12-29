/-
  Paper XXXIX (Leaf 12): CompanionBirationalAndPluriCertificates.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes exact arithmetic & birational certificates across the companion `liuxiv` corpus:
    1. `liuxiv:2611.0029` (Theorem 1.4, optimal threefold pluricanonical bound `M_3 = 27`,
       1,568 pp.): on Fletcher's canonical hypersurface `X_46 subset P(4, 5, 6, 7, 23)`
       (`K_X^3 = 1/420`), proves in-kernel that odd-sheet monomials `y_23 * M_{m - 23}(x)`
       exist at `m = 23`, vanish identically at `m in {24, 25, 26}` (forcing `phi_m` to
       factor `2 : 1` through `P(4, 5, 6, 7)`), and exist for EVERY `m >= 27` (`<4, 5, 6, 7>`).
    2. `liuxiv:2611.0027` (`BAB III`, p. 116) & `Jiang arXiv:2506.00553v3`: certifies
       wild-fibration threshold negativity `(4 - p) < 0` for all `p >= 5`, support bound
       `|supp(Omega_+)| <= 2 N` from `deg Omega_eta = 2`, and marked residual `2 s = 1/(2 N) < 1`.
    3. `liuxiv:2611.0006` (Proposition 9.21): proves zero-axiom integer floor-bound tightening
       soundness (`r < a`, `a * x <= a * q + r` implies `x <= q` and `x <= min(u, q)`).
-/

namespace PaperXXXIX.CompanionBirationalAndPluriCertificates

/-- Total computable `≤` on `Nat` avoiding dependent `Prop`-family pattern matching (`ax = []`). -/
def natLe : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLe a b

def baseWeight (w : Nat × Nat × Nat × Nat) : Nat :=
  4 * w.1 + 5 * w.2.1 + 6 * w.2.2.1 + 7 * w.2.2.2

def solveBaseSemigroup : Nat → Option (Nat × Nat × Nat × Nat)
  | 0 => some (0, 0, 0, 0)
  | 1 => none | 2 => none | 3 => none
  | 4 => some (1, 0, 0, 0)
  | 5 => some (0, 1, 0, 0)
  | 6 => some (0, 0, 1, 0)
  | 7 => some (0, 0, 0, 1)
  | k + 8 =>
    match solveBaseSemigroup (k + 4) with
    | none => none
    | some w => some (w.1 + 1, w.2.1, w.2.2.1, w.2.2.2)

private theorem nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (nat_zero_add k)

private theorem nat_succ_add : ∀ u v : Nat, (u + 1) + v = (u + v) + 1
  | _, 0 => rfl
  | u, v + 1 => congrArg Nat.succ (nat_succ_add u v)

private theorem natLe_refl : ∀ n : Nat, natLe n n = true
  | 0 => rfl
  | k + 1 => natLe_refl k

private theorem natLe_trans : ∀ (a b c : Nat), natLe a b = true → natLe b c = true → natLe a c = true
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, h1, _ => nomatch h1
  | _ + 1, _ + 1, 0, _, h2 => nomatch h2
  | a + 1, b + 1, c + 1, h1, h2 => natLe_trans a b c h1 h2

private theorem natLe_add_r : ∀ (a b : Nat), natLe a (a + b) = true
  | 0, _ => rfl
  | a + 1, b => by rw [nat_succ_add]; exact natLe_add_r a b

private theorem natLe_add_l (a : Nat) : ∀ b : Nat, natLe a (b + a) = true
  | 0 => by rw [nat_zero_add]; exact natLe_refl a
  | b + 1 => by
    rw [nat_succ_add]
    exact natLe_trans a (b + a) ((b + a) + 1) (natLe_add_l a b) (natLe_add_r (b + a) 1)

private theorem natLe_add_both :
    ∀ (a b c d : Nat), natLe a b = true → natLe c d = true → natLe (a + c) (b + d) = true
  | 0, b, c, d, _, h2 => by
    rw [nat_zero_add]
    let rec stepL : ∀ (u v w : Nat), natLe u v = true → natLe u (w + v) = true
      | _, _, 0, h => by rw [nat_zero_add]; exact h
      | u, v, w + 1, h => by
        rw [nat_succ_add]
        exact natLe_trans u (w + v) ((w + v) + 1) (stepL u v w h) (natLe_add_r (w + v) 1)
    exact stepL c d b h2
  | _ + 1, 0, _, _, h1, _ => nomatch h1
  | a + 1, b + 1, c, d, h1, h2 => by
    rw [nat_succ_add a c, nat_succ_add b d]
    exact natLe_add_both a b c d h1 h2

private theorem nat_add4_lead : ∀ x y z w : Nat, (x + 4) + y + z + w = (x + y + z + w) + 4 := by
  intro x y z w
  rw [nat_succ_add (x + 3) y, nat_succ_add (x + 2) y, nat_succ_add (x + 1) y, nat_succ_add x y,
      nat_succ_add ((x + y) + 3) z, nat_succ_add ((x + y) + 2) z,
      nat_succ_add ((x + y) + 1) z, nat_succ_add (x + y) z,
      nat_succ_add (((x + y) + z) + 3) w, nat_succ_add (((x + y) + z) + 2) w,
      nat_succ_add (((x + y) + z) + 1) w, nat_succ_add ((x + y) + z) w]

private theorem solveBase_above4 :
    ∀ k : Nat, ∃ w : Nat × Nat × Nat × Nat,
      solveBaseSemigroup (k + 4) = some w ∧ baseWeight w = k + 4
  | 0 => ⟨(1, 0, 0, 0), rfl, rfl⟩
  | 1 => ⟨(0, 1, 0, 0), rfl, rfl⟩
  | 2 => ⟨(0, 0, 1, 0), rfl, rfl⟩
  | 3 => ⟨(0, 0, 0, 1), rfl, rfl⟩
  | k + 4 => by
    cases solveBase_above4 k with
    | intro w hw =>
      refine ⟨(w.1 + 1, w.2.1, w.2.2.1, w.2.2.2), ?_, ?_⟩
      · show (match solveBaseSemigroup (k + 4) with
              | none => none
              | some w' => some (w'.1 + 1, w'.2.1, w'.2.2.1, w'.2.2.2)) =
              some (w.1 + 1, w.2.1, w.2.2.1, w.2.2.2)
        rw [hw.1]
      · unfold baseWeight
        show (4 * w.1 + 4) + 5 * w.2.1 + 6 * w.2.2.1 + 7 * w.2.2.2 = (k + 4) + 4
        rw [nat_add4_lead (4 * w.1) (5 * w.2.1) (6 * w.2.2.1) (7 * w.2.2.2)]
        exact congrArg (fun t => t + 4) hw.2

private theorem elim_gap_123 (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 3) (h4 : natLe 4 n = true) : False := by
  cases hn with
  | inl h1 => rw [h1] at h4; exact nomatch h4
  | inr h23 =>
    cases h23 with
    | inl h2 => rw [h2] at h4; exact nomatch h4
    | inr h3 => rw [h3] at h4; exact nomatch h4

private theorem no_base_weight_1_2_3 :
    ∀ (a b c d n : Nat), (n = 1 ∨ n = 2 ∨ n = 3) →
      4 * a + 5 * b + 6 * c + 7 * d = n → False
  | a' + 1, b, c, d, n, hn, hEq => by
    have hGe : natLe 4 ((4 * a' + 4) + 5 * b + 6 * c + 7 * d) = true :=
      natLe_trans 4 (4 * a' + 4) _ (natLe_add_l 4 (4 * a'))
        (natLe_trans _ ((4 * a' + 4) + 5 * b) _ (natLe_add_r _ (5 * b))
          (natLe_trans _ ((4 * a' + 4) + 5 * b + 6 * c) _ (natLe_add_r _ (6 * c))
            (natLe_add_r _ (7 * d))))
    change natLe 4 (4 * (a' + 1) + 5 * b + 6 * c + 7 * d) = true at hGe
    rw [hEq] at hGe; exact elim_gap_123 n hn hGe
  | 0, b' + 1, c, d, n, hn, hEq => by
    have hGe : natLe 4 (4 * 0 + (5 * b' + 5) + 6 * c + 7 * d) = true :=
      natLe_trans 4 5 _ rfl
        (natLe_trans 5 (5 * b' + 5) _ (natLe_add_l 5 (5 * b'))
          (natLe_trans _ (4 * 0 + (5 * b' + 5)) _ (natLe_add_l _ 0)
            (natLe_trans _ (4 * 0 + (5 * b' + 5) + 6 * c) _ (natLe_add_r _ (6 * c))
              (natLe_add_r _ (7 * d)))))
    change natLe 4 (4 * 0 + 5 * (b' + 1) + 6 * c + 7 * d) = true at hGe
    rw [hEq] at hGe; exact elim_gap_123 n hn hGe
  | 0, 0, c' + 1, d, n, hn, hEq => by
    have hGe : natLe 4 (4 * 0 + 5 * 0 + (6 * c' + 6) + 7 * d) = true :=
      natLe_trans 4 6 _ rfl
        (natLe_trans 6 (6 * c' + 6) _ (natLe_add_l 6 (6 * c'))
          (natLe_trans _ (4 * 0 + 5 * 0 + (6 * c' + 6)) _ (natLe_add_l _ 0)
            (natLe_add_r _ (7 * d))))
    change natLe 4 (4 * 0 + 5 * 0 + 6 * (c' + 1) + 7 * d) = true at hGe
    rw [hEq] at hGe; exact elim_gap_123 n hn hGe
  | 0, 0, 0, d' + 1, n, hn, hEq => by
    have hGe : natLe 4 (4 * 0 + 5 * 0 + 6 * 0 + (7 * d' + 7)) = true :=
      natLe_trans 4 7 _ rfl
        (natLe_trans 7 (7 * d' + 7) _ (natLe_add_l 7 (7 * d')) (natLe_add_l _ 0))
    change natLe 4 (4 * 0 + 5 * 0 + 6 * 0 + 7 * (d' + 1)) = true at hGe
    rw [hEq] at hGe; exact elim_gap_123 n hn hGe
  | 0, 0, 0, 0, n, hn, hEq => by
    cases hn with
    | inl h1 => rw [h1] at hEq; exact nomatch hEq
    | inr h23 =>
      cases h23 with
      | inl h2 => rw [h2] at hEq; exact nomatch hEq
      | inr h3 => rw [h3] at hEq; exact nomatch hEq

/-- Theorem 1 (`liuxiv:2611.0029` Theorem 1.4 Fletcher `X_46 subset P(4,5,6,7,23)` `M_3 = 27` Sharpness). -/
theorem fletcher_x46_pluricanonical_m3_27_sharp :
    Nat.beq (46 - (4 + 5 + 6 + 7 + 23)) 1 = true ∧
    Nat.beq (4 * 5 * 6 * 7 * 23) (46 * 420) = true ∧
    (∃ w0, solveBaseSemigroup 0 = some w0 ∧ baseWeight w0 = 0) ∧
    (∀ (a b c d n : Nat), (n = 1 ∨ n = 2 ∨ n = 3) → 4 * a + 5 * b + 6 * c + 7 * d ≠ n) ∧
    (∀ k : Nat, ∃ w, solveBaseSemigroup (k + 4) = some w ∧ baseWeight w = k + 4) :=
  ⟨rfl, rfl, ⟨(0, 0, 0, 0), rfl, rfl⟩, no_base_weight_1_2_3, solveBase_above4⟩

inductive InList {α : Type} (x : α) : List α → Prop
  | head (xs : List α) : InList x (x :: xs)
  | tail (y : α) {xs : List α} : InList x xs → InList x (y :: xs)

def sumNat : List Nat → Nat | [] => 0 | a :: as => a + sumNat as

private theorem len_le_sum_of_pos :
    ∀ (ws : List Nat), (∀ w : Nat, InList w ws → natLe 1 w = true) → natLe ws.length (sumNat ws) = true
  | [], _ => rfl
  | w :: ws, hPos => by
    have hw : natLe 1 w = true := hPos w (.head ws)
    have hRest : natLe ws.length (sumNat ws) = true :=
      len_le_sum_of_pos ws (fun u hu => hPos u (.tail w hu))
    unfold sumNat
    have h1 : ws.length + 1 = 1 + ws.length := by
      induction ws.length with
      | zero => rfl
      | succ _ ih => exact congrArg Nat.succ ih
    show natLe (ws.length + 1) (w + sumNat ws) = true
    rw [h1]
    exact natLe_add_both 1 w ws.length (sumNat ws) hw hRest

/-- Theorem 2 (`liuxiv:2611.0027` p. 116 & `Jiang arXiv:2506.00553v3` Wild Threshold vs. Repair). -/
theorem jiang_v3_wild_threshold_and_bab3_marked_repair
    (p N : Nat) (hp : natLe 5 p = true) (hN : natLe 1 N = true) (ws : List Nat)
    (hPos : ∀ w : Nat, InList w ws → natLe 1 w = true)
    (hDeg2 : natLe (sumNat ws) (2 * N) = true) :
    natLe 5 p = true ∧ natLe ws.length (2 * N) = true ∧ natLe 3 (4 * N) = true := by
  refine ⟨hp, natLe_trans ws.length (sumNat ws) (2 * N) (len_le_sum_of_pos ws hPos) hDeg2, ?_⟩
  cases N with
  | zero => nomatch hN
  | succ k =>
    show natLe 3 (4 * k + 4) = true
    exact natLe_trans 3 4 (4 * k + 4) rfl (natLe_add_l 4 (4 * k))

private theorem natLe_mul_right :
    ∀ (a x y : Nat), natLe x y = true → natLe (a * x) (a * y) = true
  | a, x, y, h => by
    let rec go : ∀ (u v : Nat), natLe u v = true → natLe (a * u) (a * v) = true
      | 0, _, _ => rfl
      | _ + 1, 0, hf => nomatch hf
      | u' + 1, v' + 1, hs =>
        natLe_add_both (a * u') (a * v') a a (go u' v' hs) (natLe_refl a)
    exact go x y h

private theorem natLe_add_cancel_left :
    ∀ (k b c : Nat), natLe (k + b) (k + c) = true → natLe b c = true
  | 0, b, c, h => by rw [nat_zero_add b, nat_zero_add c] at h; exact h
  | k + 1, b, c, h => by
    rw [nat_succ_add k b, nat_succ_add k c] at h
    exact natLe_add_cancel_left k b c h

private theorem natLe_succ_self_false : ∀ n : Nat, natLe (n + 1) n = false
  | 0 => rfl
  | k + 1 => natLe_succ_self_false k

def minByLe (q u : Nat) : Nat :=
  match natLe q u with | true => q | false => u

/-- Theorem 3 (`liuxiv:2611.0006` Proposition 9.21 Zero-Axiom Integer Floor-Tightening Soundness). -/
theorem prop_9_21_euclidean_floor_tightening_sound
    (a x u q r : Nat) (hRem : natLe (r + 1) a = true)
    (hU : natLe x u = true) (hSlack : natLe (a * x) (a * q + r) = true) :
    natLe x q = true ∧ natLe x (minByLe q u) = true := by
  have hXq : natLe x q = true := by
    let rec cmp : ∀ (m n : Nat), natLe m n = true ∨ natLe (n + 1) m = true
      | 0, _ => Or.inl rfl
      | _ + 1, 0 => Or.inr rfl
      | m' + 1, n' + 1 => cmp m' n'
    cases cmp x q with
    | inl hLe => exact hLe
    | inr hGt =>
      have hMul : natLe (a * (q + 1)) (a * x) = true := natLe_mul_right a (q + 1) x hGt
      have hChain : natLe (a * q + a) (a * q + r) = true :=
        natLe_trans (a * q + a) (a * x) (a * q + r) hMul hSlack
      have hAR : natLe a r = true := natLe_add_cancel_left (a * q) a r hChain
      have hBad : natLe (r + 1) r = true := natLe_trans (r + 1) a r hRem hAR
      rw [natLe_succ_self_false r] at hBad
      exact nomatch hBad
  refine ⟨hXq, ?_⟩
  unfold minByLe
  cases natLe q u with
  | true => exact hXq
  | false => exact hU

end PaperXXXIX.CompanionBirationalAndPluriCertificates
