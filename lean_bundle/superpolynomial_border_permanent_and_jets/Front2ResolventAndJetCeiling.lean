/-!
# Front 2 Zero-Import 5-Kernel Certificate: Unitriangular ABP Resolvent & Block-Toeplitz Jet Ceiling
Strictly zero axioms (`[]` in Lean, leanchecker, con-leche, con-ron, and nanoda_bin).
-/
set_option autoImplicit false

namespace Front2Resolvent

structure RingOps (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  mul  : R → R → R
  neg  : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add  : ∀ a, add zero a = a
  add_zero  : ∀ a, add a zero = a
  add_comm  : ∀ a b, add a b = add b a
  add_right_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a, mul one a = a
  mul_one   : ∀ a, mul a one = a
  zero_mul  : ∀ a, mul zero a = zero
  mul_zero  : ∀ a, mul a zero = zero
  left_distrib  : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_mul : ∀ a b, mul (neg a) b = neg (mul a b)

theorem neg_zero_eq {R : Type} (rg : RingOps R) : rg.neg rg.zero = rg.zero := by
  have h1 := rg.add_right_neg rg.zero; rw [rg.zero_add] at h1; exact h1

theorem neg_add_eq {R : Type} (rg : RingOps R) (x y : R) :
    rg.neg (rg.add x y) = rg.add (rg.neg x) (rg.neg y) := by
  have hsum : rg.add (rg.add x y) (rg.add (rg.neg x) (rg.neg y)) = rg.zero := by
    rw [rg.add_assoc, ← rg.add_assoc y (rg.neg x), rg.add_comm y (rg.neg x),
      rg.add_assoc (rg.neg x) y, rg.add_right_neg, rg.add_zero, rg.add_right_neg]
  have huniq : rg.add (rg.neg (rg.add x y)) (rg.add (rg.add x y) (rg.add (rg.neg x) (rg.neg y))) =
      rg.add (rg.neg (rg.add x y)) rg.zero := congrArg (rg.add (rg.neg (rg.add x y))) hsum
  rw [← rg.add_assoc, rg.add_comm (rg.neg (rg.add x y)) (rg.add x y), rg.add_right_neg,
    rg.zero_add, rg.add_zero] at huniq
  exact Eq.symm huniq

theorem add_four_swap {R : Type} (rg : RingOps R) (a b c d : R) :
    rg.add (rg.add a b) (rg.add c d) = rg.add (rg.add a c) (rg.add b d) := by
  rw [rg.add_assoc a b (rg.add c d), ← rg.add_assoc b c d, rg.add_comm b c,
    rg.add_assoc c b d, ← rg.add_assoc a c (rg.add b d)]

abbrev Mat (R : Type) := Nat → Nat → R

def bchoice {R : Type} (b : Bool) (x y : R) : R :=
  match b with
  | true  => x
  | false => y

theorem nat_beq_refl : ∀ (a : Nat), Nat.beq a a = true
  | 0 => rfl
  | a + 1 => nat_beq_refl a

theorem nat_eq_of_beq_true : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq_true h)

theorem nat_beq_false_of_ne : ∀ {a b : Nat}, a ≠ b → Nat.beq a b = false
  | 0, 0, h => False.elim (h rfl)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => @nat_beq_false_of_ne a b (fun hab => h (congrArg Nat.succ hab))

theorem nat_ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b :=
  fun heq => by subst heq; exact Bool.noConfusion (Eq.trans (Eq.symm (nat_beq_refl a)) h)

def finSum {R : Type} (rg : RingOps R) : Nat → (Nat → R) → R
  | 0, _     => rg.zero
  | n + 1, f => rg.add (finSum rg n f) (f n)

def matId {R : Type} (rg : RingOps R) : Mat R := fun i j => bchoice (Nat.beq i j) rg.one rg.zero
def matAdd {R : Type} (rg : RingOps R) (A B : Mat R) : Mat R := fun i j => rg.add (A i j) (B i j)
def matSub {R : Type} (rg : RingOps R) (A B : Mat R) : Mat R := fun i j => rg.add (A i j) (rg.neg (B i j))
def matMul {R : Type} (rg : RingOps R) (N : Nat) (A B : Mat R) : Mat R := fun i j => finSum rg N (fun t => rg.mul (A i t) (B t j))

def matPow {R : Type} (rg : RingOps R) (N : Nat) (M : Mat R) : Nat → Mat R
  | 0     => matId rg
  | d + 1 => matMul rg N M (matPow rg N M d)

def neumann {R : Type} (rg : RingOps R) (N : Nat) (M : Mat R) : Nat → Mat R
  | 0     => fun _ _ => rg.zero
  | K + 1 => matAdd rg (neumann rg N M K) (matPow rg N M K)

def IsStrictUpper {R : Type} (rg : RingOps R) (N : Nat) (M : Mat R) : Prop :=
  ∀ i j, i < N → j < N → ¬ (i < j) → M i j = rg.zero

theorem finSum_zero {R : Type} (rg : RingOps R) :
    ∀ (n : Nat) (f : Nat → R), (∀ t, t < n → f t = rg.zero) → finSum rg n f = rg.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
    unfold finSum
    rw [finSum_zero rg n f (fun t ht => h t (Nat.lt_trans ht (Nat.lt_succ_self n))),
      h n (Nat.lt_succ_self n), rg.add_zero]

theorem finSum_eq_single {R : Type} (rg : RingOps R) :
    ∀ (n : Nat) (f : Nat → R) (k : Nat), k < n →
      (∀ t, t < n → (Nat.beq t k = false) → f t = rg.zero) → finSum rg n f = f k
  | 0, _, _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | n + 1, f, k, hk, hzero => by
    unfold finSum
    cases hb : Nat.beq n k with
    | true =>
      have hnk : n = k := nat_eq_of_beq_true hb
      subst hnk
      rw [finSum_zero rg n f (fun t ht =>
        hzero t (Nat.lt_trans ht (Nat.lt_succ_self n)) (nat_beq_false_of_ne (Nat.ne_of_lt ht))),
        rg.zero_add]
    | false =>
      have hk_lt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) (Ne.symm (nat_ne_of_beq_false hb))
      rw [hzero n (Nat.lt_succ_self n) hb, rg.add_zero]
      exact finSum_eq_single rg n f k hk_lt
        (fun t ht htk => hzero t (Nat.lt_trans ht (Nat.lt_succ_self n)) htk)

theorem matMul_id_left {R : Type} (rg : RingOps R) (N : Nat) (A : Mat R)
    (i j : Nat) (hi : i < N) : matMul rg N (matId rg) A i j = A i j := by
  unfold matMul matId
  rw [finSum_eq_single rg N _ i hi (fun t _ hti => by
    have hit : Nat.beq i t = false := nat_beq_false_of_ne (Ne.symm (nat_ne_of_beq_false hti))
    change rg.mul (bchoice (Nat.beq i t) rg.one rg.zero) (A t j) = rg.zero
    rw [hit]; exact rg.zero_mul (A t j))]
  change rg.mul (bchoice (Nat.beq i i) rg.one rg.zero) (A i j) = A i j
  rw [nat_beq_refl i]; exact rg.one_mul (A i j)

theorem matMul_add_right {R : Type} (rg : RingOps R) :
    ∀ (N : Nat) (A B C : Mat R) (i j : Nat),
      matMul rg N A (matAdd rg B C) i j = rg.add (matMul rg N A B i j) (matMul rg N A C i j)
  | 0, _, _, _, _, _ => Eq.symm (rg.add_zero rg.zero)
  | n + 1, A, B, C, i, j => by
    have ih := matMul_add_right rg n A B C i j
    change rg.add (matMul rg n A (matAdd rg B C) i j) (rg.mul (A i n) (rg.add (B n j) (C n j))) =
      rg.add (rg.add (matMul rg n A B i j) (rg.mul (A i n) (B n j)))
        (rg.add (matMul rg n A C i j) (rg.mul (A i n) (C n j)))
    rw [ih, rg.left_distrib]; exact add_four_swap rg _ _ _ _

theorem matMul_sub_left {R : Type} (rg : RingOps R) :
    ∀ (N : Nat) (A B C : Mat R) (i j : Nat),
      matMul rg N (matSub rg A B) C i j = matSub rg (matMul rg N A C) (matMul rg N B C) i j
  | 0, _, _, _, _, _ => by
    change rg.zero = rg.add rg.zero (rg.neg rg.zero)
    rw [neg_zero_eq rg, rg.add_zero]
  | n + 1, A, B, C, i, j => by
    have ih := matMul_sub_left rg n A B C i j
    change rg.add (matMul rg n (matSub rg A B) C i j) (rg.mul (rg.add (A i n) (rg.neg (B i n))) (C n j)) =
      rg.add (rg.add (matMul rg n A C i j) (rg.mul (A i n) (C n j)))
        (rg.neg (rg.add (matMul rg n B C i j) (rg.mul (B i n) (C n j))))
    rw [ih]
    change rg.add (rg.add (matMul rg n A C i j) (rg.neg (matMul rg n B C i j)))
      (rg.mul (rg.add (A i n) (rg.neg (B i n))) (C n j)) = _
    rw [rg.right_distrib, rg.neg_mul, neg_add_eq rg]; exact add_four_swap rg _ _ _ _

theorem telescope_neumann_succ {R : Type} (rg : RingOps R) (N : Nat) (M : Mat R) (i j : Nat) (hi : i < N) :
    ∀ K : Nat,
      matMul rg N (matSub rg (matId rg) M) (neumann rg N M (K + 1)) i j =
        matSub rg (matId rg) (matPow rg N M (K + 1)) i j
  | 0 => by
    change matMul rg N (matSub rg (matId rg) M) (matAdd rg (fun _ _ => rg.zero) (matId rg)) i j = _
    rw [matMul_add_right]
    have hz : matMul rg N (matSub rg (matId rg) M) (fun _ _ => rg.zero) i j = rg.zero :=
      finSum_zero rg N _ (fun _ _ => rg.mul_zero _)
    rw [hz, rg.zero_add, matMul_sub_left]
    change rg.add (matMul rg N (matId rg) (matId rg) i j) (rg.neg (matMul rg N M (matId rg) i j)) = _
    rw [matMul_id_left rg N (matId rg) i j hi]; rfl
  | k + 1 => by
    change matMul rg N (matSub rg (matId rg) M) (matAdd rg (neumann rg N M (k + 1)) (matPow rg N M (k + 1))) i j = _
    rw [matMul_add_right, telescope_neumann_succ rg N M i j hi k, matMul_sub_left]
    change rg.add (rg.add (matId rg i j) (rg.neg (matPow rg N M (k + 1) i j)))
      (rg.add (matMul rg N (matId rg) (matPow rg N M (k + 1)) i j)
        (rg.neg (matMul rg N M (matPow rg N M (k + 1)) i j))) =
      rg.add (matId rg i j) (rg.neg (matPow rg N M (k + 2) i j))
    rw [matMul_id_left rg N (matPow rg N M (k + 1)) i j hi]
    have hpow : matMul rg N M (matPow rg N M (k + 1)) i j = matPow rg N M (k + 2) i j := rfl
    rw [hpow, rg.add_assoc, ← rg.add_assoc (rg.neg (matPow rg N M (k + 1) i j)),
      rg.add_comm (rg.neg (matPow rg N M (k + 1) i j)) (matPow rg N M (k + 1) i j),
      rg.add_right_neg, rg.zero_add]

theorem pow_strict_upper_step {R : Type} (rg : RingOps R) (N : Nat) (M : Mat R)
    (hM : IsStrictUpper rg N M) :
    ∀ (d i j : Nat), i < N → j < N → j < i + d → matPow rg N M d i j = rg.zero
  | 0, i, j, _, _, hlt => by
    unfold matPow matId
    have hne : Nat.beq i j = false := nat_beq_false_of_ne (fun heq => by subst heq; exact Nat.lt_irrefl i hlt)
    rw [hne]; rfl
  | d + 1, i, j, hi, hj, hlt => by
    unfold matPow matMul
    apply finSum_zero rg N
    intro t ht
    cases Nat.lt_or_ge i t with
    | inr hti => rw [hM i t hi ht (Nat.not_lt.mpr hti), rg.zero_mul]
    | inl hit =>
      have h_td : j < t + d := by
        have h1 : i + (d + 1) ≤ t + d := by
          rw [← Nat.add_assoc i d 1, Nat.add_right_comm i d 1]
          exact Nat.add_le_add_right hit d
        exact Nat.lt_of_lt_of_le hlt h1
      rw [pow_strict_upper_step rg N M hM d t j ht hj h_td, rg.mul_zero]

theorem pow_strict_upper_zero {R : Type} (rg : RingOps R) (N : Nat) (M : Mat R)
    (hM : IsStrictUpper rg N M) (i j : Nat) (hi : i < N) (hj : j < N) :
    matPow rg N M N i j = rg.zero :=
  pow_strict_upper_step rg N M hM N i j hi hj (Nat.lt_of_lt_of_le hj (Nat.le_add_left N i))

theorem unitriangular_neumann_right_inv {R : Type} (rg : RingOps R) (N : Nat) (M : Mat R)
    (hM : IsStrictUpper rg N M) (i j : Nat) (hi : i < N) (hj : j < N) :
    matMul rg N (matSub rg (matId rg) M) (neumann rg N M N) i j = matId rg i j := by
  cases N with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ K =>
    rw [telescope_neumann_succ rg (K + 1) M i j hi K]
    change rg.add (matId rg i j) (rg.neg (matPow rg (K + 1) M (K + 1) i j)) = matId rg i j
    rw [pow_strict_upper_zero rg (K + 1) M hM i j hi hj, neg_zero_eq rg, rg.add_zero]

theorem abp_resolvent_strict_upper_preserved {R : Type} (rg : RingOps R) (N : Nat)
    (E R0 : Mat R) (hE : IsStrictUpper rg N E)
    (hR0 : ∀ i j, i < N → j < N → j < i → R0 i j = rg.zero) :
    IsStrictUpper rg N (matMul rg N E R0) := by
  intro i j hi hj hij
  unfold matMul
  apply finSum_zero rg N
  intro t ht
  cases Nat.lt_or_ge i t with
  | inl hit => rw [hR0 t j ht hj (Nat.lt_of_le_of_lt (Nat.not_lt.mp hij) hit), rg.mul_zero]
  | inr hti => rw [hE i t hi ht (Nat.not_lt.mpr hti), rg.zero_mul]

/-- Indexed directly by vertex-jet block coordinates `p = u*(k+1)+s1, q = w*(k+1)+s2` (`s1, s2 <= k`),
    avoiding `Nat.div` classical-choice lemmas. -/
def blockToeplitzEntry {R : Type} (rg : RingOps R) (M : Nat → Mat R)
    (u s1 w s2 : Nat) : R :=
  bchoice (Nat.ble s1 s2) (M (s2 - s1) u w) rg.zero

theorem block_toeplitz_jet_strict_upper {R : Type} (rg : RingOps R) (N k : Nat)
    (M : Nat → Mat R) (hM : ∀ r, IsStrictUpper rg N (M r))
    (u s1 w s2 : Nat) (hu : u < N) (hw : w < N) (hs1 : s1 < k + 1)
    (hnot : ¬ (u * (k + 1) + s1 < w * (k + 1) + s2)) :
    blockToeplitzEntry rg M u s1 w s2 = rg.zero := by
  unfold blockToeplitzEntry
  cases hb : Nat.ble s1 s2 with
  | false => rfl
  | true =>
    have h_uw : ¬ (u < w) := fun huw => by
      have h1 : (u + 1) * (k + 1) ≤ w * (k + 1) := Nat.mul_le_mul_right (k + 1) huw
      rw [Nat.succ_mul] at h1
      have h2 : u * (k + 1) + s1 < u * (k + 1) + (k + 1) := Nat.add_lt_add_left hs1 _
      exact hnot (Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (Nat.le_add_right _ s2)))
    exact hM (s2 - s1) u w hu hw h_uw

theorem nat_mul_assoc_pure : ∀ (a b c : Nat), (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ b c, Nat.mul_add, nat_mul_assoc_pure a b c]

theorem jet_polar_cubic_ceiling (m k : Nat) :
    m * ((k + 1) * (m * m)) = (k + 1) * (m * (m * m)) := by
  rw [← nat_mul_assoc_pure, Nat.mul_comm m (k + 1), nat_mul_assoc_pure]

end Front2Resolvent
