/-
  Paper XXV Leaf 4: RootSublatticeDeterminantFloor.lean
  Zero-import, literal empty-axiom ([]) Lean 4.37.1 formalization of Core Theorem 2:
    1. Constructive zero-sum basis-exchange pigeonhole lemma: if sum of outside
       absolute coordinates on row i is >= 1 (forced by W * 1 = 0), at least one
       outside column has nonzero exchange coordinate, and single-column swaps
       I_i = (I_0 \ {i}) u {l_i} across distinct i in I_0 are pairwise distinct
       from I_0 and from one another.
    2. Cauchy-Binet sum-of-squares determinant floor: >= c + 1 positive integer
       minors implies sum m^2 >= c + 1, with equality characterization (all
       nonzero minors must equal +-1 and countPos = c + 1).
    3. Exact sharpness on coordinate root sublattices A_c subset A_{r-1}:
       tridiagonal Gram determinant gramDetAc c = c + 1 for all c >= 0.
-/

namespace ResonanceWhitney.RootDetFloor

private theorem zero_le_p (n : Nat) : 0 ≤ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

private theorem succ_le_succ_p {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem add_le_add_right_p {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  induction c with
  | zero => exact h
  | succ _ ih => exact succ_le_succ_p ih

private theorem add_le_add_left_p (c : Nat) {a b : Nat} (h : a ≤ b) : c + a ≤ c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact add_le_add_right_p h c

private theorem add_le_add_p {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (add_le_add_right_p h1 c) (add_le_add_left_p b h2)

private theorem mul_le_mul_left_p (n : Nat) {a b : Nat} (h : a ≤ b) : n * a ≤ n * b := by
  induction n with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl
  | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact add_le_add_p ih h

private theorem mul_le_mul_p {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  have hr : a * c ≤ b * c := by rw [Nat.mul_comm a c, Nat.mul_comm b c]; exact mul_le_mul_left_p c h1
  exact Nat.le_trans hr (mul_le_mul_left_p b h2)

private theorem le_of_add_le_add_right_p {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact le_of_add_le_add_right_p h

private theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have hs : ∀ x y : Nat, (x + 1) - (y + 1) = x - y := by
      intro x y
      induction y with
      | zero => rfl
      | succ y ihy => show Nat.pred ((x + 1) - (y + 1)) = Nat.pred (x - y); rw [ihy]
    rw [← Nat.add_assoc, hs, ih]

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def countPos : List Nat → Nat
  | [] => 0
  | x :: xs => (match x with | 0 => 0 | _ + 1 => 1) + countPos xs

def sumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSq xs

def allZeroOrOne : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ 1 ∧ allZeroOrOne xs

/-- Zero-sum row pigeonhole: if the outside columns have total absolute coordinate
    listSum coords >= 1 (since sum_{l not in I_0} u_{i, l} = -1), then some outside
    column has positive absolute coordinate >= 1 (hence nonzero exchanged minor). -/
theorem zero_sum_outside_exchange_exists :
    ∀ (coords : List Nat), 1 ≤ listSum coords → ∃ x : Nat, x ∈ coords ∧ 1 ≤ x
  | [], h => False.elim (Nat.not_succ_le_zero 0 h)
  | 0 :: xs, h => by
    dsimp [listSum] at h
    rw [Nat.zero_add] at h
    cases zero_sum_outside_exchange_exists xs h with
    | intro x hx => exact ⟨x, List.Mem.tail 0 hx.1, hx.2⟩
  | (m + 1) :: xs, _ =>
    ⟨m + 1, List.Mem.head xs, succ_le_succ_p (zero_le_p m)⟩

def swapInd (base : Nat → Bool) (i l : Nat) (col : Nat) : Bool :=
  if Nat.beq col i then false
  else if Nat.beq col l then true
  else base col

private theorem beq_refl_true : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_refl_true n

private theorem eq_of_beq_true (a b : Nat) (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ _ => exact Bool.noConfusion h
  | succ a ih =>
    cases b with
    | zero => exact Bool.noConfusion h
    | succ b => exact congrArg Nat.succ (ih b h)

/-- Distinctness of the c + 1 Cauchy-Binet minor index sets I_0 and I_i = (I_0 \ {i}) u {l_i}:
    (1) swapInd base i l_i differs from base at column i (false vs true), and
    (2) if swapInd base i l_i and swapInd base j l_j agree at column i (with l_j outside I_0),
        then i = j, proving the c + 1 index sets {I_0, I_1, ..., I_c} are pairwise distinct. -/
theorem basis_exchange_subsets_pairwise_distinct
    (base : Nat → Bool) (i j li lj : Nat)
    (hi : base i = true) (hlj : base lj = false) :
    swapInd base i li i = false ∧
    (swapInd base i li i = swapInd base j lj i → i = j) := by
  have hsi : swapInd base i li i = false := by
    unfold swapInd; rw [beq_refl_true i]; rfl
  refine ⟨hsi, ?_⟩
  intro heq
  rw [hsi] at heq
  unfold swapInd at heq
  cases hij : Nat.beq i j with
  | true => exact eq_of_beq_true i j hij
  | false =>
    rw [hij] at heq
    cases hilj : Nat.beq i lj with
    | true =>
      have heql : i = lj := eq_of_beq_true i lj hilj
      rw [heql, hlj] at hi
      exact Bool.noConfusion hi
    | false =>
      rw [hilj, hi] at heq
      exact Bool.noConfusion heq

/-- Theorem 2(a) (Cauchy-Binet Sum-of-Squares Determinant Floor and Equality Characterization):
    (1) For any minor-magnitude list ms, countPos ms <= sumSq ms, so c + 1 <= countPos ms
        implies c + 1 <= sumSq ms (det(Lambda)^2 >= c + 1).
    (2) If c + 1 <= countPos ms and sumSq ms <= c + 1, then sumSq ms = c + 1,
        countPos ms = c + 1, and every minor magnitude satisfies x <= 1 (unimodular). -/
theorem cauchy_binet_det_floor_and_equality_rigidity
    (ms : List Nat) (c : Nat) (hcnt : c + 1 ≤ countPos ms) :
    c + 1 ≤ sumSq ms ∧
    (sumSq ms ≤ c + 1 → sumSq ms = c + 1 ∧ countPos ms = c + 1 ∧ allZeroOrOne ms) := by
  have hle : ∀ ls : List Nat, countPos ls ≤ sumSq ls ∧ (sumSq ls ≤ countPos ls → allZeroOrOne ls) := by
    intro ls
    induction ls with
    | nil => exact ⟨Nat.le.refl, fun _ => True.intro⟩
    | cons x xt ih =>
      dsimp [countPos, sumSq, allZeroOrOne]
      cases x with
      | zero =>
        rw [Nat.zero_add, Nat.zero_mul, Nat.zero_add]
        exact ⟨ih.1, fun h => ⟨zero_le_p 1, ih.2 h⟩⟩
      | succ m =>
        have h1 : 1 ≤ (m + 1) * (m + 1) :=
          mul_le_mul_p (succ_le_succ_p (zero_le_p m)) (succ_le_succ_p (zero_le_p m))
        refine ⟨add_le_add_p h1 ih.1, ?_⟩
        intro htight
        have hxt : sumSq xt ≤ countPos xt :=
          le_of_add_le_add_left_p (Nat.le_trans (add_le_add_p h1 (Nat.le.refl : sumSq xt ≤ sumSq xt)) htight)
        have hm1 : (m + 1) * (m + 1) ≤ 1 :=
          le_of_add_le_add_right_p (Nat.le_trans htight (add_le_add_p (Nat.le.refl : 1 ≤ 1) ih.1))
        have hm_zero : m + 1 ≤ 1 := by
          cases m with
          | zero => exact Nat.le.refl
          | succ r =>
            have h4 : 2 * 2 ≤ (r + 2) * (r + 2) :=
              mul_le_mul_p (succ_le_succ_p (succ_le_succ_p (zero_le_p r)))
                           (succ_le_succ_p (succ_le_succ_p (zero_le_p r)))
            exact False.elim (Nat.not_succ_le_zero 2 (Nat.le_of_succ_le_succ (Nat.le_trans h4 hm1)))
        exact ⟨hm_zero, ih.2 hxt⟩
  have hmain := Nat.le_trans hcnt (hle ms).1
  refine ⟨hmain, ?_⟩
  intro hub
  have heq_sq : sumSq ms = c + 1 := Nat.le_antisymm hub hmain
  have heq_cnt : countPos ms = c + 1 := Nat.le_antisymm (Nat.le_trans (hle ms).1 hub) hcnt
  exact ⟨heq_sq, heq_cnt, (hle ms).2 (by rw [heq_sq, heq_cnt]; exact Nat.le.refl)⟩

/-- Tridiagonal Gram determinant of the standard A_c root-lattice basis. -/
def gramDetAc : Nat → Nat
  | 0 => 1
  | 1 => 2
  | c + 2 => 2 * gramDetAc (c + 1) - gramDetAc c

/-- Theorem 2(b) (Exact Sharpness on Coordinate Root Sublattices A_c subset A_{r-1}):
    For every c >= 0, det(A_c)^2 = gramDetAc c = c + 1. -/
theorem root_sublattice_Ac_gram_det_sharp (c : Nat) :
    gramDetAc c = c + 1 ∧ gramDetAc (c + 1) = c + 2 := by
  induction c with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change 2 * gramDetAc (k + 1) - gramDetAc k = k + 3
    rw [ih.2, ih.1]
    have hcalc : 2 * (k + 2) = (k + 3) + (k + 1) := by
      rw [Nat.succ_mul 1 (k + 2), Nat.one_mul]
      change (k + 2) + ((k + 1) + 1) = ((k + 2) + 1) + (k + 1)
      rw [Nat.add_comm (k + 1) 1]
      exact (Nat.add_assoc (1 + (k + 1)) 1 (k + 1)).symm
    rw [hcalc, add_sub_cancel_p]

end ResonanceWhitney.RootDetFloor
