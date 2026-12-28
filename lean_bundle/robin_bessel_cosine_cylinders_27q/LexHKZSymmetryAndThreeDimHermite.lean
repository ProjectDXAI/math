/-
Paper XXX — Leaf 2: Lex-Canonical HKZ Symmetry Factorization, Shrinking-Block
Singleton Peeling, 2-Step HKZ Cylinders, and 3D Hermite Sublattice Bounds.
Zero explicit imports (implicit `Init` only), literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXX.LexHKZSymmetryAndThreeDimHermite

/-- Constructive factorial `n!`. -/
def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Falling factorial `p * (p - 1) * ... * (p - k + 1)`. -/
def falling : Nat -> Nat -> Nat
  | _, 0 => 1
  | p, k + 1 => p * falling (p - 1) k

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nMulAssoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nMulAssoc a b c, Nat.mul_add]

private theorem nMulLeftComm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nMulAssoc, Nat.mul_comm a b, nMulAssoc]

private theorem nSubAddCancel : ∀ {a b : Nat}, b <= a -> (a - b) + b = a
  | a, 0, _ => Nat.add_zero a
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, ← Nat.add_assoc, nSubAddCancel (Nat.le_of_succ_le_succ h)]

private theorem nLeOfAddRight {a b : Nat} : ∀ {c : Nat}, a + c <= b + c -> a <= b
  | 0, h => h
  | _ + 1, h => nLeOfAddRight (Nat.le_of_succ_le_succ h)

/-- Abstract additive lattice with nested HKZ projection subspaces `W_j <= W_{k-1} <= span(G)`
    and primitive sublattice `G = L cap span(G)`. -/
structure PrimLatticeProj (V : Type) where
  sub : V -> V -> V
  inL : V -> Prop
  inG : V -> Prop
  inWk : V -> Prop
  projJ : V -> V
  projK : V -> V
  sub_inL : ∀ {x y}, inL x -> inL y -> inL (sub x y)
  inG_inL : ∀ {x}, inG x -> inL x
  sub_cancel : ∀ {x y}, inG x -> inG (sub x y) -> inG y
  projK_ker : ∀ {x y}, projK x = projK y -> inWk (sub x y)
  projK_comp_projJ : ∀ y, projK (projJ y) = projK y
  prim_inWk : ∀ {w}, inL w -> inWk w -> inG w

/-- Theorem 1 (Primitive Sublattice Orthogonal Lift Invariant):
    If `v in pi_{W_j^perp}(L)` satisfies `v perp W_{k-1}` and `v in pi_{W_{k-1}^perp}(G)`,
    then `v` automatically lifts into `pi_{W_j^perp}(G)` with zero half-integer lift ambiguity. -/
theorem primitive_sublattice_orthogonal_lift_invariant {V : Type} (C : PrimLatticeProj V)
    (v : V)
    (hvL : ∃ y, C.inL y ∧ C.projJ y = v)
    (hvOrth : C.projK v = v)
    (hvGk : ∃ x, C.inG x ∧ C.projK x = v) :
    ∃ y, C.inG y ∧ C.projJ y = v := by
  cases hvL with
  | intro y hy =>
    cases hvGk with
    | intro x hx =>
      have hpy : C.projK y = v := by
        rw [← C.projK_comp_projJ y, hy.2, hvOrth]
      have hpeq : C.projK x = C.projK y := Eq.trans hx.2 hpy.symm
      have hwk : C.inWk (C.sub x y) := C.projK_ker hpeq
      have hsubL : C.inL (C.sub x y) := C.sub_inL (C.inG_inL hx.1) hy.1
      have hsubG : C.inG (C.sub x y) := C.prim_inWk hsubL hwk
      exact ⟨y, C.sub_cancel hx.1 hsubG, hy.2⟩

/-- Theorem 2 (Orthogonal-Disjoint Norm Monotonicity and Post-`sqrt(2)` Root Pruning):
    Every nonzero lifted vector `v in G_j` obeys `normSq b_j <= normSq v`, pruning all
    root vectors (`normSq = 2`) whenever `normSq b_j > 2`. -/
theorem lex_canonical_disjoint_norm_monotone {V : Type}
    (inGj : V -> Prop) (normSq : V -> Nat) (bj v : V)
    (hmin : ∀ u, inGj u -> normSq bj <= normSq u)
    (hvGj : inGj v) :
    normSq bj <= normSq v ∧ (2 < normSq bj -> normSq v = 2 -> False) := by
  have hle := hmin v hvGj
  refine ⟨hle, ?_⟩
  intro hgt heq
  rw [heq] at hle
  exact Nat.not_lt_of_ge hle hgt

/-- Theorem 3 (Strict Disjointness of Consecutive Equal-Signature Merges and Splits):
    A dual merge `(p, q) -> p + q` creates a strictly larger block; a primal split
    `p -> (k, p - k)` creates two strictly smaller blocks. -/
theorem equal_signature_run_strict_disjointness (p q k : Nat)
    (hp : 1 <= p) (hq : 1 <= q) (hk1 : 1 <= k) (hkp : k < p) :
    (p < p + q ∧ q < p + q) ∧ (k < p ∧ p - k < p) := by
  refine ⟨⟨?_, ?_⟩, ⟨hkp, ?_⟩⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.add_le_add_left hq p)
  · rw [Nat.add_comm]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self q) (Nat.add_le_add_left hp q)
  · have hadd : (p - k) + k = p := nSubAddCancel (Nat.le_of_lt hkp)
    have hlt : (p - k) + 0 < (p - k) + k :=
      Nat.add_lt_add_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) (p - k)
    rw [Nat.add_zero, hadd] at hlt
    exact hlt

/-- Theorem 4 (Joint Global and Consecutive-Run Factorial Symmetry Factorization):
    Free outer `S_K` and inner `S_L` actions compose with zero correlation loss into
    `(K! * L!) * C_joint = C_ordered`. -/
theorem joint_global_and_run_symmetry_factorization (K L C_joint C_mid C_ordered : Nat)
    (h_inner : fact L * C_mid = C_ordered)
    (h_outer : fact K * C_joint = C_mid) :
    (fact K * fact L) * C_joint = C_ordered := by
  rw [Nat.mul_comm (fact K) (fact L), nMulAssoc (fact L) (fact K) C_joint, h_outer, h_inner]

/-- Theorem 5 (Shrinking-Block Singleton-Peeling Strict Norm Drop):
    In `A*_{r-1}`, `(p - 1)(p + 1) + 1 = p^2`, proving `(p - 1)/p < p/(p + 1)` strictly. -/
theorem shrinking_block_peeling_strict_norm_drop (p : Nat) (hp : 1 <= p) :
    (p - 1) * (p + 1) + 1 = p * p ∧ (p - 1) * (p + 1) < p * p := by
  have hsub : (p - 1) + 1 = p := nSubAddCancel hp
  have h1 : (p - 1) * (p + 1) + 1 = p * p := by
    calc (p - 1) * (p + 1) + 1
        = (p - 1) * p + (p - 1) * 1 + 1 := by rw [Nat.mul_add]
      _ = (p - 1) * p + ((p - 1) + 1) := by rw [Nat.mul_one, Nat.add_assoc]
      _ = (p - 1) * p + 1 * p := by rw [hsub, Nat.one_mul]
      _ = ((p - 1) + 1) * p := by rw [← nAddMul]
      _ = p * p := by rw [hsub]
  exact ⟨h1, h1 ▸ Nat.lt_succ_self ((p - 1) * (p + 1))⟩

/-- Theorem 6 (Shrinking-Block Peeling Factorial Step and Terminal 2-Block Safety):
    Step-by-step division matches `1 / k!` and `2 * (p0 - 1)! <= p0!` for all `p0 >= 2`. -/
theorem shrinking_block_peeling_factorial_and_terminal (k p_rem C_prev C_next F_prev p0 : Nat)
    (h_prev : fact k * C_prev = F_prev)
    (h_step : (k + 1) * C_next = p_rem * C_prev)
    (hp0 : 2 <= p0) :
    fact (k + 1) * C_next = p_rem * F_prev ∧ 2 * fact (p0 - 1) <= fact p0 := by
  constructor
  · change ((k + 1) * fact k) * C_next = p_rem * F_prev
    rw [Nat.mul_comm (k + 1) (fact k), nMulAssoc (fact k) (k + 1) C_next, h_step,
        ← nMulAssoc (fact k) p_rem C_prev, Nat.mul_comm (fact k) p_rem,
        nMulAssoc p_rem (fact k) C_prev, h_prev]
  · have h1 : 1 <= p0 := Nat.le_trans (Nat.le_succ 1) hp0
    have hsub : (p0 - 1) + 1 = p0 := nSubAddCancel h1
    have hfact : fact p0 = p0 * fact (p0 - 1) := by
      have h := congrArg fact hsub
      rw [← h]
      change (p0 - 1 + 1) * fact (p0 - 1) = p0 * fact (p0 - 1)
      rw [hsub]
    rw [hfact]
    exact Nat.mul_le_mul_right (fact (p0 - 1)) hp0

/-- Theorem 7 (Exact 2-Step HKZ Pythagorean Cylinder Lower Bound):
    From `D^2 R0^2 <= D^2 R2^2 + m1^2 R1^2 + m2^2 R0^2` with `m2 <= D`,
    `(D^2 - m2^2) R0^2 <= D^2 R2^2 + m1^2 R1^2`. -/
theorem two_step_hkz_pythagorean_lb (D m1 m2 R0sq R1sq R2sq : Nat)
    (hm2 : m2 <= D)
    (h_hkz2 : D * D * R0sq <= D * D * R2sq + m1 * m1 * R1sq + m2 * m2 * R0sq) :
    (D * D - m2 * m2) * R0sq <= D * D * R2sq + m1 * m1 * R1sq := by
  have hm2sq : m2 * m2 <= D * D := Nat.mul_le_mul hm2 hm2
  have hmul : (D * D - m2 * m2) * R0sq + m2 * m2 * R0sq = D * D * R0sq := by
    rw [← nAddMul, nSubAddCancel hm2sq]
  exact nLeOfAddRight (hmul.symm ▸ h_hkz2)

/-- Theorem 8 (3D Hermite Sublattice Inequality and Strict Dominance Over 1-Step HKZ):
    1. Cancelling `R0sq > 0` from `G3_den * R0sq^3 <= G3_num * (R0sq * R1sq * R2sq)` yields
       `G3_den * R0sq^2 <= G3_num * (R1sq * R2sq)`.
    2. For classical `gamma_3^3 = 2` at the 1-step boundary `4 R1^2 = 3 R0^2`,
       this forces `2 R0^2 <= 3 R2^2`, strictly beating `9 R0^2 <= 16 R2^2` (`27 < 32`). -/
theorem hermite_3d_sublattice_beats_one_step (G3_den G3_num R0sq R1sq R2sq : Nat)
    (hR0 : 0 < R0sq)
    (hH3_gen : G3_den * (R0sq * (R0sq * R0sq)) <= G3_num * (R0sq * (R1sq * R2sq))) :
    G3_den * (R0sq * R0sq) <= G3_num * (R1sq * R2sq) := by
  have h1 : R0sq * (G3_den * (R0sq * R0sq)) <= R0sq * (G3_num * (R1sq * R2sq)) := by
    rw [nMulLeftComm R0sq G3_den (R0sq * R0sq), nMulLeftComm R0sq G3_num (R1sq * R2sq)]
    exact hH3_gen
  exact Nat.le_of_mul_le_mul_left h1 hR0

theorem hermite_3d_boundary_dominance (R0sq R1sq R2sq : Nat)
    (hR0 : 0 < R0sq)
    (hbnd : 4 * R1sq = 3 * R0sq)
    (hH3 : R0sq * R0sq <= 2 * (R1sq * R2sq)) :
    2 * R0sq <= 3 * R2sq ∧ 27 < 32 := by
  have h4 := Nat.mul_le_mul_left 4 hH3
  have hl : 4 * (R0sq * R0sq) = R0sq * (2 * (2 * R0sq)) := by
    rw [nMulLeftComm 4 R0sq R0sq, ← nMulAssoc 2 2 R0sq]
  have hr : 4 * (2 * (R1sq * R2sq)) = R0sq * (2 * (3 * R2sq)) := by
    rw [nMulLeftComm 4 2 (R1sq * R2sq), ← nMulAssoc 4 R1sq R2sq, hbnd,
        Nat.mul_comm 3 R0sq, nMulAssoc R0sq 3 R2sq, nMulLeftComm 2 R0sq (3 * R2sq)]
  rw [hl, hr] at h4
  have h2 := Nat.le_of_mul_le_mul_left h4 hR0
  exact ⟨Nat.le_of_mul_le_mul_left h2 (Nat.zero_lt_succ 1),
         Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 28))))⟩

end PaperXXX.LexHKZSymmetryAndThreeDimHermite
