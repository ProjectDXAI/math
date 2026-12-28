/-
Paper XXXII, Leaf 1: Universal 4-Term Frobenius-Stickelberger Chord-Slope 2-Cocycle
and Dual-Sign Elliptic Mittag-Leffler Chirp-Z Toeplitz Separation.
Zero explicit imports (implicit `Init` only), literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXXII.ChordCocycleToeplitz

/-- Minimal polymorphic commutative ring (zero imports, literal `[]` axioms). -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R -> R -> R
  neg : R -> R
  mul : R -> R -> R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

section RingOps
variable {R : Type} (C : CRing R)

def sub (x y : R) : R := C.add x (C.neg y)

private theorem add_zero (x : R) : C.add x C.zero = x := by rw [C.add_comm, C.zero_add]
private theorem add_mul (x y z : R) : C.mul (C.add x y) z = C.add (C.mul x z) (C.mul y z) := by
  rw [C.mul_comm, C.mul_add, C.mul_comm z x, C.mul_comm z y]
private theorem mul_zero (x : R) : C.mul x C.zero = C.zero := by
  have h1 : C.add (C.mul x C.zero) (C.mul x C.zero) = C.mul x C.zero := by rw [← C.mul_add, C.zero_add]
  have h2 := congrArg (fun t => C.add t (C.neg (C.mul x C.zero))) h1; rw [C.add_assoc, C.add_neg, add_zero C] at h2; exact h2
private theorem zero_mul (x : R) : C.mul C.zero x = C.zero := by rw [C.mul_comm, mul_zero C]
private theorem neg_add_cancel_left (x y : R) : C.add (C.neg x) (C.add x y) = y := by
  rw [← C.add_assoc, C.add_comm (C.neg x) x, C.add_neg, C.zero_add]
private theorem add_neg_cancel_right (x y : R) : C.add (C.add x y) (C.neg y) = x := by rw [C.add_assoc, C.add_neg, add_zero C]
private theorem neg_eq_of_add_eq_zero {x y : R} (h : C.add x y = C.zero) : C.neg x = y := by
  have h1 := congrArg (fun t => C.add (C.neg x) t) h; rw [neg_add_cancel_left C, add_zero C] at h1; exact h1.symm
private theorem neg_neg (x : R) : C.neg (C.neg x) = x := neg_eq_of_add_eq_zero C (by rw [C.add_comm, C.add_neg])
private theorem neg_zero : C.neg C.zero = C.zero := neg_eq_of_add_eq_zero C (C.zero_add C.zero)
private theorem neg_add (x y : R) : C.neg (C.add x y) = C.add (C.neg x) (C.neg y) :=
  neg_eq_of_add_eq_zero C (by rw [C.add_assoc, ← C.add_assoc y (C.neg x), C.add_comm y (C.neg x), C.add_assoc, C.add_neg, add_zero C, C.add_neg])
private theorem mul_neg (x y : R) : C.mul x (C.neg y) = C.neg (C.mul x y) :=
  (neg_eq_of_add_eq_zero C (by rw [← C.mul_add, C.add_neg, mul_zero C])).symm
private theorem neg_mul (x y : R) : C.mul (C.neg x) y = C.neg (C.mul x y) := by rw [C.mul_comm, mul_neg C, C.mul_comm]

/-- Finite sum `sum_{i=0}^{n-1} f i` over any `CRing R`. -/
def sumFin (f : Nat -> R) : Nat -> R
  | 0 => C.zero
  | n + 1 => C.add (sumFin f n) (f n)

private theorem sumFin_congr (f g : Nat -> R) (h : ∀ i, f i = g i) :
    ∀ n, sumFin C f n = sumFin C g n
  | 0 => rfl
  | n + 1 => by
    change C.add (sumFin C f n) (f n) = C.add (sumFin C g n) (g n)
    rw [sumFin_congr f g h n, h n]

private theorem sumFin_add (f g : Nat -> R) :
    ∀ n, sumFin C (fun i => C.add (f i) (g i)) n = C.add (sumFin C f n) (sumFin C g n)
  | 0 => (C.zero_add C.zero).symm
  | n + 1 => by
    change C.add (sumFin C (fun i => C.add (f i) (g i)) n) (C.add (f n) (g n)) =
      C.add (C.add (sumFin C f n) (f n)) (C.add (sumFin C g n) (g n))
    rw [sumFin_add f g n,
        C.add_assoc (sumFin C f n) (sumFin C g n) (C.add (f n) (g n)),
        ← C.add_assoc (sumFin C g n) (f n) (g n),
        C.add_comm (sumFin C g n) (f n),
        C.add_assoc (f n) (sumFin C g n) (g n),
        ← C.add_assoc (sumFin C f n) (f n) (C.add (sumFin C g n) (g n))]

private theorem sumFin_neg (f : Nat -> R) :
    ∀ n, sumFin C (fun i => C.neg (f i)) n = C.neg (sumFin C f n)
  | 0 => (neg_zero C).symm
  | n + 1 => by
    change C.add (sumFin C (fun i => C.neg (f i)) n) (C.neg (f n)) =
      C.neg (C.add (sumFin C f n) (f n))
    rw [sumFin_neg f n, neg_add C]

private theorem sumFin_mul_right (f : Nat -> R) (c : R) :
    ∀ n, sumFin C (fun i => C.mul (f i) c) n = C.mul (sumFin C f n) c
  | 0 => (zero_mul C c).symm
  | n + 1 => by
    change C.add (sumFin C (fun i => C.mul (f i) c) n) (C.mul (f n) c) =
      C.mul (C.add (sumFin C f n) (f n)) c
    rw [sumFin_mul_right f c n, add_mul C]

/-- Theorem 1 (Chord-Sum Slope Linearization on Any Short Weierstrass Curve):
    Under `y_AB = s*(x_1 - x_AB) - y_1` and `u*(x_3 - x_AB) = y_3 - y_AB`, the combined
    2-cocycle term `(s + u)*(x_3 - x_AB)` collapses linearly to `s*(x_3 - x_1) + (y_1 + y_3)`. -/
theorem chord_sum_linearization_left (x1 y1 x3 y3 xAB s u : R)
    (hu : C.mul u (sub C x3 xAB) = sub C y3 (sub C (C.mul s (sub C x1 xAB)) y1)) :
    C.mul (C.add s u) (sub C x3 xAB) = C.add (C.mul s (sub C x3 x1)) (C.add y1 y3) := by
  rw [add_mul C, hu]
  unfold sub
  rw [neg_add C, neg_neg C, C.mul_add s x3 (C.neg xAB), mul_neg C s xAB,
      C.mul_add s x1 (C.neg xAB), mul_neg C s xAB, neg_add C, neg_neg C,
      C.mul_add s x3 (C.neg x1), mul_neg C s x1]
  have hc : C.add (C.neg (C.mul s xAB)) (C.add (C.neg (C.mul s x1)) (C.mul s xAB)) =
      C.neg (C.mul s x1) := by
    rw [C.add_comm (C.neg (C.mul s x1)) (C.mul s xAB), neg_add_cancel_left C]
  rw [C.add_assoc (C.mul s x3) (C.neg (C.mul s xAB)),
      C.add_comm y3 (C.add (C.add (C.neg (C.mul s x1)) (C.mul s xAB)) y1),
      C.add_assoc (C.add (C.neg (C.mul s x1)) (C.mul s xAB)) y1 y3,
      ← C.add_assoc (C.neg (C.mul s xAB)) (C.add (C.neg (C.mul s x1)) (C.mul s xAB)) (C.add y1 y3),
      hc, ← C.add_assoc]

/-- Theorem 2 (Symmetric Right Chord-Sum Slope Linearization):
    Under `y_BC = t*(x_2 - x_BC) - y_2` and `v*(x_BC - x_1) = y_BC - y_1`, the paired term
    `(t + v)*(x_BC - x_1)` collapses linearly to `t*(x_2 - x_1) - (y_1 + y_2)`. -/
theorem chord_sum_linearization_right (x1 y1 x2 y2 xBC t v : R)
    (hv : C.mul v (sub C xBC x1) = sub C (sub C (C.mul t (sub C x2 xBC)) y2) y1) :
    C.mul (C.add t v) (sub C xBC x1) = sub C (C.mul t (sub C x2 x1)) (C.add y1 y2) := by
  rw [add_mul C, hv]
  unfold sub
  rw [C.mul_add t xBC (C.neg x1), mul_neg C t x1,
      C.mul_add t x2 (C.neg xBC), mul_neg C t xBC,
      C.mul_add t x2 (C.neg x1), mul_neg C t x1, neg_add C]
  have h1 : C.add (C.mul t xBC) (C.add (C.add (C.add (C.mul t x2) (C.neg (C.mul t xBC))) (C.neg y2)) (C.neg y1)) =
      C.add (C.mul t x2) (C.add (C.neg y1) (C.neg y2)) := by
    rw [C.add_assoc (C.add (C.mul t x2) (C.neg (C.mul t xBC))) (C.neg y2) (C.neg y1),
        ← C.add_assoc (C.mul t xBC) (C.add (C.mul t x2) (C.neg (C.mul t xBC))) (C.add (C.neg y2) (C.neg y1)),
        C.add_comm (C.mul t x2) (C.neg (C.mul t xBC)),
        ← C.add_assoc (C.mul t xBC) (C.neg (C.mul t xBC)) (C.mul t x2),
        C.add_neg, C.zero_add, C.add_comm (C.neg y2) (C.neg y1)]
  rw [C.add_assoc (C.mul t xBC) (C.neg (C.mul t x1)),
      C.add_comm (C.neg (C.mul t x1)),
      ← C.add_assoc (C.mul t xBC), h1,
      C.add_assoc (C.mul t x2) (C.add (C.neg y1) (C.neg y2)) (C.neg (C.mul t x1)),
      C.add_comm (C.add (C.neg y1) (C.neg y2)) (C.neg (C.mul t x1)),
      ← C.add_assoc]

/-- Theorem 3 (Inductive Cocycle Prefix Separation `lam(P_j, -Q_k) = Z(j+k) - Phi_P(j) - Phi_Q(k)`):
    Any 2D slope table `lam j k` obeying the 1-step 4-term cocycle relation
    `lam j (k + 1) + stepQ k = lam (j + 1) k + stepP j` separates identically into
    `Z(j + k) - Phi_P(j) - Phi_Q(k)` where `Z(m) = lam m 0 + Phi_P(m)`. -/
theorem cocycle_index_separation
    (lam : Nat -> Nat -> R) (stepP stepQ : Nat -> R)
    (hcoc : ∀ j k, C.add (lam j (k + 1)) (stepQ k) = C.add (lam (j + 1) k) (stepP j)) :
    ∀ k j, lam j k =
      sub C (sub C (C.add (lam (j + k) 0) (sumFin C stepP (j + k))) (sumFin C stepP j))
            (sumFin C stepQ k)
  | 0, j => by
    change lam j 0 = sub C (sub C (C.add (lam (j + 0) 0) (sumFin C stepP (j + 0))) (sumFin C stepP j)) C.zero
    rw [Nat.add_zero]
    unfold sub
    rw [neg_zero C, add_zero C, add_neg_cancel_right C]
  | k + 1, j => by
    have ih := cocycle_index_separation lam stepP stepQ hcoc k (j + 1)
    have h1 := congrArg (fun t => C.add t (C.neg (stepQ k))) (hcoc j k)
    rw [add_neg_cancel_right C] at h1
    rw [h1, ih]
    have hidx : j + 1 + k = j + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
    rw [hidx]
    change C.add (C.add (sub C (sub C (C.add (lam (j + (k + 1)) 0) (sumFin C stepP (j + (k + 1))))
          (C.add (sumFin C stepP j) (stepP j))) (sumFin C stepQ k)) (stepP j)) (C.neg (stepQ k)) =
      sub C (sub C (C.add (lam (j + (k + 1)) 0) (sumFin C stepP (j + (k + 1))))
          (sumFin C stepP j)) (C.add (sumFin C stepQ k) (stepQ k))
    unfold sub
    rw [neg_add C (sumFin C stepP j) (stepP j), neg_add C (sumFin C stepQ k) (stepQ k)]
    have hcomb : ∀ Z Pp Pq sp sq : R,
        C.add (C.add (C.add (C.add Z (C.add (C.neg Pp) (C.neg sp))) (C.neg Pq)) sp) (C.neg sq) =
        C.add (C.add Z (C.neg Pp)) (C.add (C.neg Pq) (C.neg sq)) := by
      intro Z Pp Pq sp sq
      rw [C.add_assoc (C.add Z (C.add (C.neg Pp) (C.neg sp))) (C.neg Pq) sp,
          C.add_comm (C.neg Pq) sp,
          ← C.add_assoc (C.add Z (C.add (C.neg Pp) (C.neg sp))) sp (C.neg Pq),
          C.add_assoc Z (C.add (C.neg Pp) (C.neg sp)) sp,
          C.add_assoc (C.neg Pp) (C.neg sp) sp,
          C.add_comm (C.neg sp) sp, C.add_neg, add_zero C,
          C.add_assoc (C.add Z (C.neg Pp)) (C.neg Pq) (C.neg sq)]
    exact hcomb _ _ _ _ _

/-- Theorem 4 (Mittag-Leffler Residue Toeplitz Factorization):
    When `sum_{k=0}^{W} alpha_k + alpha_inf = 0`, weighting `Z(j + k) - Phi_P(j) - Phi_Q(k)`
    by `alpha_k` collapses all `W + 1` pole slopes into a single 1D Toeplitz cross-correlation
    `sum_{k=0}^{W} alpha_k Z(j + k)` plus `alpha_inf * Phi_P(j)` plus a `j`-independent constant. -/
theorem mittag_leffler_toeplitz_collapse
    (alpha Z PhiQ : Nat -> R) (alphaInf PhiPj : R) (n : Nat)
    (hres : C.add (sumFin C alpha n) alphaInf = C.zero) (j : Nat) :
    sumFin C (fun k => C.mul (alpha k) (sub C (sub C (Z (j + k)) PhiPj) (PhiQ k))) n =
      C.add (C.add (sumFin C (fun k => C.mul (alpha k) (Z (j + k))) n)
                   (C.mul alphaInf PhiPj))
            (C.neg (sumFin C (fun k => C.mul (alpha k) (PhiQ k)) n)) := by
  have hterm : ∀ k, C.mul (alpha k) (sub C (sub C (Z (j + k)) PhiPj) (PhiQ k)) =
      C.add (C.add (C.mul (alpha k) (Z (j + k))) (C.neg (C.mul (alpha k) PhiPj)))
            (C.neg (C.mul (alpha k) (PhiQ k))) := by
    intro k
    unfold sub
    rw [C.mul_add, mul_neg C, C.mul_add, mul_neg C]
  rw [sumFin_congr C _ _ hterm n, sumFin_add C, sumFin_add C, sumFin_neg C, sumFin_neg C,
      sumFin_mul_right C alpha PhiPj n, ← neg_mul C, neg_eq_of_add_eq_zero C hres]

/-- Theorem 5 (Antipodal Branch Prefix Negation `Phi_{-P}(j) = -Phi_P(j)`):
    Negating every chord step `step(-P_t, -S) = -step(P_t, S)` negates the prefix sum
    identically, sharing one curve progression across both `+P_j` and `-P_j` branches. -/
theorem dual_sign_prefix_negation (stepP : Nat -> R) (j : Nat) :
    sumFin C (fun t => C.neg (stepP t)) j = C.neg (sumFin C stepP j) :=
  sumFin_neg C stepP j

/-- Theorem 6 (Universal 4-Term Frobenius-Stickelberger Chord-Slope 2-Cocycle Over Any `CRing R`):
    Under the secant/tangent chord-addition equations on `Y^2 = X^3 + a*X + b`, the cleared
    4-term cocycle relation `((s + u) - (t + v)) * (x3 - xAB) * (xBC - x1) = 0` holds identically. -/
theorem chord_slope_four_term_cocycle (a x1 y1 x2 y2 x3 y3 s t u v : R)
    (hu : C.mul u (sub C x3 (sub C (sub C (C.mul s s) x1) x2)) =
      sub C y3 (sub C (C.mul s (sub C x1 (sub C (sub C (C.mul s s) x1) x2))) y1))
    (hv : C.mul v (sub C (sub C (sub C (C.mul t t) x2) x3) x1) =
      sub C (sub C (C.mul t (sub C x2 (sub C (sub C (C.mul t t) x2) x3))) y2) y1)
    (h1 : sub C y2 y1 = C.mul s (sub C x2 x1))
    (h2 : sub C y3 y2 = C.mul t (sub C x3 x2))
    (hc1 : C.mul s (C.add y1 y2) = C.add (C.add (C.add (C.mul x1 x1) (C.mul x1 x2)) (C.mul x2 x2)) a)
    (hc2 : C.mul t (C.add y2 y3) = C.add (C.add (C.add (C.mul x2 x2) (C.mul x2 x3)) (C.mul x3 x3)) a) :
    C.mul (C.mul (sub C (C.add s u) (C.add t v)) (sub C x3 (sub C (sub C (C.mul s s) x1) x2)))
          (sub C (sub C (sub C (C.mul t t) x2) x3) x1) = C.zero := by
  let xAB := sub C (sub C (C.mul s s) x1) x2
  let xBC := sub C (sub C (C.mul t t) x2) x3
  let S := C.add (C.add x1 x2) x3
  have a4 : ∀ w1 w2 z1 z2 : R, C.add (C.add w1 w2) (C.add z1 z2) = C.add (C.add w1 z1) (C.add w2 z2) := fun w1 w2 z1 z2 => by
    rw [C.add_assoc w1 w2, ← C.add_assoc w2 z1, C.add_comm w2 z1, C.add_assoc z1 w2, ← C.add_assoc w1 z1]
  have ms : ∀ p q r : R, C.mul p (sub C q r) = sub C (C.mul p q) (C.mul p r) := fun p q r => by unfold sub; rw [C.mul_add, mul_neg C]
  have sm : ∀ p q r : R, C.mul (sub C p q) r = sub C (C.mul p r) (C.mul q r) := fun p q r => by unfold sub; rw [add_mul C, neg_mul C]
  have sa : ∀ p q r : R, sub C p r = C.add (sub C p q) (sub C q r) := fun p q r => by unfold sub; rw [C.add_assoc, neg_add_cancel_left C]
  have hL := chord_sum_linearization_left C x1 y1 x3 y3 xAB s u hu
  have hR := chord_sum_linearization_right C x1 y1 x2 y2 xBC t v hv
  have hdiff : C.mul (C.mul (sub C (C.add s u) (C.add t v)) (sub C x3 xAB)) (sub C xBC x1) =
      sub C (C.mul (C.add (C.mul s (sub C x3 x1)) (C.add y1 y3)) (sub C xBC x1))
            (C.mul (sub C (C.mul t (sub C x2 x1)) (C.add y1 y2)) (sub C x3 xAB)) := by
    rw [sm, sm, hL, C.mul_assoc (C.add t v) (sub C x3 xAB) (sub C xBC x1), C.mul_comm (sub C x3 xAB), ← C.mul_assoc (C.add t v), hR]
  have hxBC : sub C xBC x1 = sub C (C.mul t t) S := by
    show sub C (sub C (sub C (C.mul t t) x2) x3) x1 = sub C (C.mul t t) (C.add (C.add x1 x2) x3)
    unfold sub; rw [neg_add C, neg_add C, C.add_assoc (C.mul t t), C.add_assoc (C.mul t t),
        C.add_comm (C.add (C.neg x2) (C.neg x3)) (C.neg x1), ← C.add_assoc (C.neg x1)]
  have hxAB : sub C x3 xAB = sub C S (C.mul s s) := by
    show sub C x3 (sub C (sub C (C.mul s s) x1) x2) = sub C (C.add (C.add x1 x2) x3) (C.mul s s)
    unfold sub; rw [neg_add C, neg_add C, neg_neg C, neg_neg C, C.add_comm x3,
        C.add_assoc (C.neg (C.mul s s)) x1 x2, C.add_assoc (C.neg (C.mul s s)) (C.add x1 x2) x3,
        C.add_comm (C.neg (C.mul s s))]
  have h1s : C.add (C.mul s (sub C x3 x1)) (C.add y1 y3) = C.add (C.mul s (sub C x3 x2)) (C.add y2 y3) := by
    rw [sa x3 x2 x1, C.mul_add s, ← h1]; unfold sub; rw [C.add_assoc (C.mul s _), C.add_assoc y2 (C.neg y1), neg_add_cancel_left C]
  have hS : C.add (C.mul (sub C (C.mul t (sub C x2 x1)) (C.add y1 y2)) S)
      (C.mul (C.add (C.mul s (sub C x3 x2)) (C.add y2 y3)) S) = C.mul (C.mul (C.add s t) (sub C x3 x1)) S := by
    rw [← add_mul C]; congr 1
    have hsp : C.add (sub C (C.mul t (sub C x2 x1)) (C.add y1 y2)) (C.add (C.mul s (sub C x3 x2)) (C.add y2 y3)) =
        C.add (C.add (C.mul t (sub C x2 x1)) (C.mul s (sub C x3 x2))) (sub C y3 y1) := by
      unfold sub; rw [a4, neg_add C y1 y2, a4 (C.neg y1) (C.neg y2) y2 y3, C.add_assoc (C.neg y1) y2, ← C.add_assoc y2 (C.neg y2), C.add_neg, C.zero_add, C.add_comm (C.neg y1) y3]
    rw [hsp, sa y3 y2 y1, h2, h1, a4, add_mul C, sa x3 x2 x1, C.mul_add s, C.mul_add t,
        C.add_comm (C.mul t (sub C x2 x1)) (C.mul t (sub C x3 x2)), C.add_comm]
  have hQ : C.add (C.mul (C.add (C.mul s (sub C x3 x2)) (C.add y2 y3)) (C.mul t t))
      (C.mul (sub C (C.mul t (sub C x2 x1)) (C.add y1 y2)) (C.mul s s)) = C.mul (C.mul (C.add s t) (sub C x3 x1)) S := by
    let U := C.add (C.add (C.add (C.mul x2 x2) (C.mul x2 x3)) (C.mul x3 x3)) a
    let V := C.add (C.add (C.add (C.mul x1 x1) (C.mul x1 x2)) (C.mul x2 x2)) a
    have hc1' : C.mul s (C.add y1 y2) = V := hc1
    have hc2' : C.mul t (C.add y2 y3) = U := hc2
    rw [add_mul C, sm, C.mul_assoc s (sub C x3 x2), C.mul_comm (sub C x3 x2), C.mul_assoc t t, ← h2, ← C.mul_assoc s t,
        C.mul_assoc t (sub C x2 x1), C.mul_comm (sub C x2 x1), C.mul_assoc s s, ← h1, ← C.mul_assoc t s, C.mul_comm t s,
        C.mul_comm (C.add y2 y3), C.mul_assoc t t, hc2', C.mul_comm (C.add y1 y2), C.mul_assoc s s, hc1']
    have hst : C.add (C.mul (C.mul s t) (sub C y3 y2)) (C.mul (C.mul s t) (sub C y2 y1)) = sub C (C.mul s U) (C.mul t V) := by
      rw [← C.mul_add (C.mul s t), ← sa y3 y2 y1, ← hc1', ← hc2', ← C.mul_assoc s t, ← C.mul_assoc t s, C.mul_comm t s, ← ms]
      congr 1; unfold sub; rw [neg_add C, a4 y2 y3 (C.neg y1) (C.neg y2), C.add_comm y3 (C.neg y2),
          C.add_comm (C.add y2 (C.neg y1)), a4 (C.neg y2) y3 y2 (C.neg y1),
          C.add_comm (C.neg y2) y2, C.add_neg, C.zero_add]
    have hcomb : C.add (C.add (C.mul (C.mul s t) (sub C y3 y2)) (C.mul t U)) (sub C (C.mul (C.mul s t) (sub C y2 y1)) (C.mul s V)) =
        C.mul (C.add s t) (sub C U V) := by
      change C.add (C.add _ _) (C.add _ (C.neg _)) = _; rw [a4, hst]
      unfold sub; rw [a4 (C.mul s U) (C.neg (C.mul t V)) (C.mul t U) (C.neg (C.mul s V)), ← add_mul C,
          C.add_comm (C.neg (C.mul t V)), ← neg_add C, ← add_mul C, ← mul_neg C, ← C.mul_add (C.add s t)]
    have hUV : sub C U V = C.mul (sub C x3 x1) S := by
      have hdrop : ∀ p q r u : R, C.add (C.add (C.add p q) r) (C.add u (C.neg p)) = C.add (C.add q r) u := fun p q r u => by
        rw [C.add_comm p q, C.add_assoc q p r, C.add_comm p r, ← C.add_assoc q r p, a4, C.add_neg, add_zero C]
      rw [sm]; unfold U V S sub; rw [C.mul_add x3, C.mul_add x3, C.mul_add x1, C.mul_add x1,
          C.mul_comm x3 x1, C.mul_comm x3 x2, neg_add C, neg_add C, neg_add C, neg_add C, neg_add C,
          a4 (C.add (C.add (C.mul x2 x2) (C.mul x2 x3)) (C.mul x3 x3)) a _ (C.neg a), C.add_neg, add_zero C,
          hdrop (C.mul x2 x2) (C.mul x2 x3) (C.mul x3 x3), hdrop (C.mul x1 x3) (C.mul x2 x3) (C.mul x3 x3)]
    rw [hcomb, hUV, C.mul_assoc]
  rw [hdiff, h1s, hxBC, hxAB, ms _ (C.mul t t) S, ms _ S (C.mul s s)]
  have hfin : ∀ P1 Q1 P2 Q2 : R, C.add P1 P2 = C.add Q1 Q2 -> sub C (sub C P1 Q1) (sub C Q2 P2) = C.zero := fun P1 Q1 P2 Q2 heq => by
    have h0 : sub C (sub C P1 Q1) (sub C Q2 P2) = sub C (C.add P1 P2) (C.add Q1 Q2) := by
      unfold sub; rw [neg_add C, neg_neg C, neg_add C, C.add_comm (C.neg Q2) P2, a4]
    rw [h0, heq]; unfold sub; exact C.add_neg _
  exact hfin _ _ _ _ (Eq.trans hQ (Eq.trans hS.symm (C.add_comm _ _)))

end RingOps
end PaperXXXII.ChordCocycleToeplitz
