/-
Paper XXXIV — Leaf 5: Atkin-Ruelle Lattes Transfer Operator Finite-Order Unitarity,
Exact Cleared Rational Pole Pushforwards (U_{sqrt(-3)}, U_2), and Characteristic-q
Tate-Pairing Fourier Dirichlet Kernel & BN-E_7 Cyclotomic Divisibility.
Zero explicit imports, literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXXIV.AtkinRuelleUnitarityAndTateFourier

structure CR (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section Helpers
variable {R : Type} {C : CR R}

def sub (C : CR R) (a b : R) : R := C.add a (C.neg b)
def smul (C : CR R) : Nat → R → R
  | 0, _ => C.zero
  | n + 1, a => C.add (smul C n a) a

private theorem add_zero (a : R) : C.add a C.zero = a := by rw [C.add_comm, C.zero_add]
private theorem add_right_neg (a : R) : C.add a (C.neg a) = C.zero := by rw [C.add_comm, C.add_left_neg]
private theorem add_left_comm (a b c : R) : C.add a (C.add b c) = C.add b (C.add a c) := by
  rw [← C.add_assoc, C.add_comm a b, C.add_assoc]
private theorem add_swap_mid (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc a b, add_left_comm b c d, ← C.add_assoc a c]
private theorem mul_left_comm (a b c : R) : C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]
private theorem right_distrib (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
private theorem mul_zero (a : R) : C.mul a C.zero = C.zero := by
  have h1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.mul a C.zero := by rw [← C.left_distrib, C.zero_add]
  have h2 := congrArg (C.add (C.neg (C.mul a C.zero))) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add] at h2; exact h2
private theorem mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have h1 : C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero := by rw [← C.left_distrib, add_right_neg, mul_zero]
  have h2 := congrArg (C.add (C.neg (C.mul a b))) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero] at h2; exact h2
private theorem neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by rw [C.mul_comm, mul_neg, C.mul_comm]
private theorem neg_add (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h1 : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    rw [add_swap_mid, add_right_neg, add_right_neg, C.zero_add]
  have h2 := congrArg (C.add (C.neg (C.add a b))) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero] at h2; exact h2.symm
private theorem neg_zero : C.neg C.zero = C.zero := by
  have h := C.zero_add (C.neg C.zero); rw [add_right_neg] at h; exact h.symm
private theorem smul_add (n : Nat) (a b : R) : smul C n (C.add a b) = C.add (smul C n a) (smul C n b) := by
  induction n with | zero => exact (C.zero_add C.zero).symm | succ k ih => unfold smul; rw [ih, add_swap_mid]
private theorem smul_neg (n : Nat) (a : R) : smul C n (C.neg a) = C.neg (smul C n a) := by
  induction n with | zero => exact neg_zero.symm | succ k ih => unfold smul; rw [ih, neg_add]
private theorem smul_mul_left (n : Nat) (a b : R) : C.mul (smul C n a) b = smul C n (C.mul a b) := by
  induction n with | zero => rw [C.mul_comm]; exact mul_zero b | succ k ih => unfold smul; rw [right_distrib, ih]
private theorem smul_mul_right (n : Nat) (a b : R) : C.mul a (smul C n b) = smul C n (C.mul a b) := by
  rw [C.mul_comm, smul_mul_left, C.mul_comm]
private theorem smul_add_nat (m n : Nat) (a : R) : smul C (m + n) a = C.add (smul C m a) (smul C n a) := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ k ih => change C.add (smul C (m + k) a) a = C.add (smul C m a) (C.add (smul C k a) a); rw [ih, C.add_assoc]
private theorem smul_mul_nat (m n : Nat) (a : R) : smul C (m * n) a = smul C n (smul C m a) := by
  induction n with
  | zero => rfl
  | succ k ih => change smul C (m * k + m) a = C.add (smul C k (smul C m a)) (smul C m a); rw [smul_add_nat, ih]
end Helpers

section Theorems
variable {R : Type} (C : CR R)

/-- Contiguous interval sum `rangeSum C f s len = sum_{j=0}^{len-1} f(s + j)`. -/
def rangeSum (f : Nat → R) (s : Nat) : Nat → R
  | 0 => C.zero
  | len + 1 => C.add (rangeSum f s len) (f (s + len))

/-- Iterated Atkin-Ruelle doubling transfer `(M2^r f)(k) = (M2^{r-1} f)(2k) + (M2^{r-1} f)(2k+1)`. -/
def iterM2 : Nat → (Nat → R) → (Nat → R)
  | 0, f, k => f k
  | r + 1, f, k => C.add (iterM2 r f (2 * k)) (iterM2 r f (2 * k + 1))

private theorem rangeSum_one (f : Nat → R) (s : Nat) : rangeSum C f s 1 = f s := by
  change C.add C.zero (f (s + 0)) = f s; rw [Nat.add_zero, C.zero_add]

private theorem rangeSum_add (f : Nat → R) (s a b : Nat) :
    rangeSum C f s (a + b) = C.add (rangeSum C f s a) (rangeSum C f (s + a) b) := by
  induction b with
  | zero => change rangeSum C f s (a + 0) = C.add (rangeSum C f s a) C.zero; rw [Nat.add_zero, add_zero]
  | succ m ih =>
    change C.add (rangeSum C f s (a + m)) (f (s + (a + m))) =
           C.add (rangeSum C f s a) (C.add (rangeSum C f (s + a) m) (f (s + a + m)))
    rw [ih, C.add_assoc, Nat.add_assoc]

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with | zero => rfl | succ k ih => rw [Nat.mul_succ, Nat.mul_succ b k, Nat.mul_add, ih]

/-- Theorem 1 (Exact Dyadic Interval-Sum Formula for the Iterated Atkin-Ruelle Operator):
    For every depth `r >= 0` and index `k`, `(M2^r f)(k) = sum_{j=0}^{2^r - 1} f(2^r * k + j)`. -/
theorem atkin_ruelle_iter_interval_sum (f : Nat → R) (r : Nat) :
    ∀ k : Nat, iterM2 C r f k = rangeSum C f (2 ^ r * k) (2 ^ r) := by
  induction r with
  | zero =>
    intro k; change f k = rangeSum C f (1 * k) 1; rw [Nat.one_mul, rangeSum_one]
  | succ m ih =>
    intro k; unfold iterM2; rw [ih (2 * k), ih (2 * k + 1)]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_one]
    have h1 : 2 ^ m * (2 * k) = 2 ^ (m + 1) * k := by rw [Nat.pow_succ, nat_mul_assoc (2 ^ m) 2 k]
    have h2 : 2 ^ m * (2 * k + 1) = 2 ^ (m + 1) * k + 2 ^ m := by rw [Nat.mul_add (2 ^ m) (2 * k) 1, Nat.mul_one, h1]
    rw [h1, h2, ← rangeSum_add, ← hpow]

private theorem periodic_shift (f : Nat → R) (n : Nat) (hper : ∀ m, f (m + n) = f m) :
    ∀ a t : Nat, f (a + t * n) = f a := by
  intro a t
  induction t with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]

private theorem rangeSum_periodic_const (f : Nat → R) (n : Nat)
    (hper : ∀ m, f (m + n) = f m) (hzero : rangeSum C f 0 n = C.zero) :
    ∀ s : Nat, rangeSum C f s n = C.zero := by
  intro s
  induction s with
  | zero => exact hzero
  | succ k ih =>
    have h1 : rangeSum C f k (n + 1) = C.add (rangeSum C f k n) (f (k + n)) := rfl
    have h2 : rangeSum C f k (1 + n) = C.add (rangeSum C f k 1) (rangeSum C f (k + 1) n) :=
      rangeSum_add C f k 1 n
    rw [Nat.add_comm 1 n] at h2
    rw [h1, ih, hper k, C.zero_add, rangeSum_one] at h2
    have h3 := congrArg (C.add (C.neg (f k))) h2
    rw [C.add_left_neg, ← C.add_assoc, C.add_left_neg, C.zero_add] at h3
    exact h3.symm

private theorem rangeSum_mul_zero (f : Nat → R) (n : Nat)
    (hper : ∀ m, f (m + n) = f m) (hzero : rangeSum C f 0 n = C.zero) :
    ∀ M s : Nat, rangeSum C f s (M * n) = C.zero := by
  intro M
  induction M with
  | zero => intro s; rw [Nat.zero_mul]; rfl
  | succ q ih =>
    intro s; rw [Nat.succ_mul, rangeSum_add, ih s, rangeSum_periodic_const C f n hper hzero, C.zero_add]

/-- Theorem 2 (Characteristic-Free Exact Finite-Order Unitarity of the Atkin-Ruelle Operator):
    On ANY `n`-periodic zero-mean function `f` over ANY commutative ring `R`, whenever
    `2^d = M * n + 1` (i.e. `d` is a multiple of `ord_n(2)`), `(M2^d f)(k) = f(k)` identically. -/
theorem atkin_ruelle_finite_order_unitarity (f : Nat → R) (n d M : Nat)
    (hper : ∀ m, f (m + n) = f m)
    (hzero : rangeSum C f 0 n = C.zero)
    (hord : 2 ^ d = M * n + 1) :
    ∀ k : Nat, iterM2 C d f k = f k := by
  intro k
  rw [atkin_ruelle_iter_interval_sum, hord, Nat.add_comm (M * n) 1, rangeSum_add,
      rangeSum_mul_zero C f n hper hzero M, add_zero, rangeSum_one]
  have hk : (1 + M * n) * k = k + (M * k) * n := by
    rw [nat_add_mul 1 (M * n) k, Nat.one_mul, nat_mul_assoc M n k, Nat.mul_comm n k, ← nat_mul_assoc M k n]
  rw [hk, periodic_shift f n hper k (M * k)]

/-- Theorem 3 (Exact Cleared Rational-Pole Pushforward Identities for `U_{sqrt(-3)}` and `U_2`):
    (a) `2*(a^3 + 3*u*a^2 + 4*b) + (a^3 - 8*b) = a*(3*a^2 + 6*u*a)`;
    (b) `3*a^2*(a^4 - 4*u*a^3 - 8*b*a - 4*u*b) + (a^6 + 20*b*a^3 - 8*b^2) = (a^3 + b)*(4*a^3 - 12*u*a^2 - 8*b)`. -/
theorem atkin_ruelle_pole_pushforward_u3_and_u2 (a b u : R) :
    let a2 := C.mul a a; let a3 := C.mul a2 a; let a4 := C.mul a3 a; let a6 := C.mul a3 a3
    C.add (smul C 2 (C.add (C.add a3 (smul C 3 (C.mul u a2))) (smul C 4 b))) (sub C a3 (smul C 8 b)) =
      C.mul a (C.add (smul C 3 a2) (smul C 6 (C.mul u a))) ∧
    C.add (C.mul (smul C 3 a2) (sub C (sub C (sub C a4 (smul C 4 (C.mul u a3))) (smul C 8 (C.mul b a)))
                                     (smul C 4 (C.mul u b))))
          (sub C (C.add a6 (smul C 20 (C.mul b a3))) (smul C 8 (C.mul b b))) =
      C.mul (C.add a3 b) (sub C (sub C (smul C 4 a3) (smul C 12 (C.mul u a2))) (smul C 8 b)) := by
  intro a2 a3 a4 a6
  refine ⟨?_, ?_⟩
  · unfold sub
    rw [smul_add, smul_add, ← smul_mul_nat (C := C) 3 2, ← smul_mul_nat (C := C) 4 2,
        C.left_distrib a, smul_mul_right, smul_mul_right, C.mul_comm a a2, mul_left_comm a u a,
        add_swap_mid (C.add (smul C 2 a3) (smul C 6 (C.mul u a2))) (smul C 8 b) a3 (C.neg (smul C 8 b)),
        add_right_neg, add_zero, C.add_assoc (smul C 2 a3), C.add_comm (smul C 6 (C.mul u a2)) a3,
        ← C.add_assoc (smul C 2 a3) a3]; rfl
  · have ha2a4 : C.mul a2 a4 = a6 := by
      dsimp only [a6, a4, a3, a2]; rw [C.mul_comm (C.mul a a), C.mul_assoc (C.mul (C.mul a a) a) a (C.mul a a), C.mul_comm a (C.mul a a)]
    have h4 : C.add (smul C 3 a6) a6 = smul C 4 a6 := rfl
    have h24 : C.add (C.neg (smul C 24 (C.mul b a3))) (smul C 20 (C.mul b a3)) = C.neg (smul C 4 (C.mul b a3)) := by
      rw [show smul C 24 (C.mul b a3) = C.add (smul C 4 (C.mul b a3)) (smul C 20 (C.mul b a3)) from smul_add_nat 4 20 _,
          neg_add, C.add_assoc, C.add_left_neg, add_zero]
    have h48 : C.add (smul C 4 (C.mul b a3)) (C.neg (smul C 8 (C.mul b a3))) = C.neg (smul C 4 (C.mul b a3)) := by
      rw [show smul C 8 (C.mul b a3) = C.add (smul C 4 (C.mul b a3)) (smul C 4 (C.mul b a3)) from smul_add_nat 4 4 _,
          neg_add, ← C.add_assoc, add_right_neg, C.zero_add]
    unfold sub
    rw [smul_mul_left, C.left_distrib a2, C.left_distrib a2, C.left_distrib a2, mul_neg, mul_neg, mul_neg,
        ha2a4, smul_mul_right, mul_left_comm a2 u a3, C.mul_comm a2 a3, smul_mul_right, mul_left_comm a2 b a,
        smul_mul_right, mul_left_comm a2 u b, C.mul_comm a2 b,
        smul_add, smul_add, smul_add, smul_neg, smul_neg, smul_neg,
        ← smul_mul_nat (C := C) 4 3, ← smul_mul_nat (C := C) 8 3, ← smul_mul_nat (C := C) 4 3,
        right_distrib a3 b, C.left_distrib a3, C.left_distrib a3, C.left_distrib b, C.left_distrib b,
        mul_neg, mul_neg, mul_neg, mul_neg, smul_mul_right, smul_mul_right, smul_mul_right,
        smul_mul_right, smul_mul_right, smul_mul_right, mul_left_comm a3 u a2,
        C.mul_comm a3 b, mul_left_comm b u a2]
    let T1 := smul C 3 a6; let T2 := C.neg (smul C 12 (C.mul u (C.mul a3 a2)))
    let T3 := C.neg (smul C 24 (C.mul b a3)); let T4 := C.neg (smul C 12 (C.mul u (C.mul b a2)))
    let T5 := smul C 20 (C.mul b a3); let T6 := C.neg (smul C 8 (C.mul b b))
    let R1 := smul C 4 a6; let R3 := C.neg (smul C 8 (C.mul b a3)); let R4 := smul C 4 (C.mul b a3)
    change C.add (C.add (C.add (C.add T1 T2) T3) T4) (C.add (C.add a6 T5) T6) =
           C.add (C.add (C.add R1 T2) R3) (C.add (C.add R4 T4) T6)
    rw [add_swap_mid (C.add (C.add T1 T2) T3) T4 (C.add a6 T5) T6,
        add_swap_mid (C.add T1 T2) T3 a6 T5, C.add_assoc T1 T2 a6, C.add_comm T2 a6,
        ← C.add_assoc T1 a6 T2, h4, h24,
        C.add_assoc R4 T4 T6, ← C.add_assoc (C.add (C.add R1 T2) R3) R4 (C.add T4 T6),
        C.add_assoc (C.add R1 T2) R3 R4, C.add_comm R3 R4, h48]

/-- Geometric sum `geomSum C z N = sum_{j=0}^{N-1} z^j` and ring power `rpow C z N = z^N`. -/
def rpow (z : R) : Nat → R
  | 0 => C.one
  | n + 1 => C.mul z (rpow z n)

def geomSum (z : R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (geomSum z n) (rpow C z n)

/-- Theorem 4 (Characteristic-q Tate-Pairing Fourier Dirichlet Kernel Telescoping):
    Over any commutative ring `R`, `(z - 1) * sum_{j=0}^{N-1} z^j = z^N - 1`. -/
theorem tate_dirichlet_kernel_telescoping (z : R) (N : Nat) :
    C.mul (sub C z C.one) (geomSum C z N) = sub C (rpow C z N) C.one := by
  induction N with
  | zero => unfold geomSum rpow sub; rw [mul_zero, add_right_neg]
  | succ k ih =>
    change C.mul (sub C z C.one) (C.add (geomSum C z k) (rpow C z k)) =
           sub C (C.mul z (rpow C z k)) C.one
    rw [C.left_distrib, ih]; unfold sub
    rw [right_distrib, neg_mul, C.one_mul, C.add_comm (rpow C z k) (C.neg C.one),
        C.add_assoc (C.neg C.one), ← C.add_assoc (rpow C z k),
        C.add_comm (rpow C z k) (C.mul z (rpow C z k)), C.add_assoc (C.mul z (rpow C z k)),
        add_right_neg, add_zero, C.add_comm]

/-- Theorem 5 (Exact Barreto-Naehrig `E_7(F_2143)` Embedding-Degree `k = 12` Arithmetic Witness):
    Exact `Nat` identities for BN-`E_7` (`u = -3`, `q = 2143`, `n = 2089`, trace `t = 55`, CM norm
    `4*q = 55^2 + 3*43^2`, sextic-twist `E'(F_{q^2})` cofactor `13^3 = 2197`, and
    `n | Phi_12(q) = q^4 - q^2 + 1` with quotient `10096018777`). -/
theorem bn_e7_cyclotomic_divisibility_witness :
    2143 ^ 4 + 1 = 2143 ^ 2 + 2089 * 10096018777 ∧
    2143 + 1 = 2089 + 55 ∧
    4 * 2143 = 55 ^ 2 + 3 * 43 ^ 2 ∧
    2143 ^ 2 + 1 = 2917 + 2089 * (13 ^ 3) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end Theorems

end PaperXXXIV.AtkinRuelleUnitarityAndTateFourier
