/-!
Paper XV (Leaf 4 of 4): Coupled Dual-Place (z^{2r_v}, t^{2*delta}) Euler Valuation
Preservation, Universal Row Conservation, and Elliptic Coordinate-Ring F_p[E_7]
Fuss-Catalan Uniformizer & Genus-1 Riemann-Roch Downward Staircase.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
<= 250 active LOC, literal empty axiom footprint `[]`.
-/

namespace PaperXV.DualPlaceAndEllipticE7

/-- Minimal commutative differential ring structure for `E_7` coordinate-ring & Euler identities. -/
structure DiffRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  D : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  D_add : ∀ a b, D (add a b) = add (D a) (D b)
  D_mul : ∀ a b, D (mul a b) = add (mul (D a) b) (mul a (D b))
  D_one : D one = zero

namespace DiffRing

variable {R : Type} (C : DiffRing R)

def sub (a b : R) : R := C.add a (C.neg b)
def natMul : Nat → R → R | 0, _ => C.zero | n + 1, x => C.add (natMul n x) x
def natCast (n : Nat) : R := C.natMul n C.one
def pow (x : R) : Nat → R | 0 => C.one | n + 1 => C.mul (pow x n) x

private theorem zero_add (a : R) : C.add C.zero a = a := by rw [C.add_comm, C.add_zero]
private theorem neg_add (a : R) : C.add (C.neg a) a = C.zero := by rw [C.add_comm, C.add_neg]
private theorem one_mul (a : R) : C.mul C.one a = a := by rw [C.mul_comm, C.mul_one]
private theorem add_left_cancel {a b c : R} (h : C.add c a = C.add c b) : a = b := by
  have h1 := congrArg (C.add (C.neg c)) h
  rw [← C.add_assoc, ← C.add_assoc, C.neg_add, C.zero_add, C.zero_add] at h1; exact h1
private theorem mul_zero (a : R) : C.mul a C.zero = C.zero :=
  C.add_left_cancel (c := C.mul a C.zero) (by rw [← C.left_distrib, C.add_zero, C.add_zero])
private theorem right_distrib (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
private theorem neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) :=
  C.add_left_cancel (by rw [← C.right_distrib, C.add_neg, C.mul_comm C.zero b, C.mul_zero, C.add_neg])
private theorem mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  rw [C.mul_comm, C.neg_mul, C.mul_comm]
private theorem neg_add_distrib (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) :=
  C.add_left_cancel (by
    rw [C.add_neg, C.add_assoc a b, ← C.add_assoc b (C.neg a), C.add_comm b (C.neg a),
        C.add_assoc (C.neg a) b, C.add_neg, C.add_zero, C.add_neg])
private theorem neg_neg (a : R) : C.neg (C.neg a) = a := C.add_left_cancel (by rw [C.add_neg, C.neg_add])
private theorem sub_self (a : R) : C.sub a a = C.zero := C.add_neg a
private theorem sub_mul_left (a b c : R) : C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := by
  dsimp [sub]; rw [C.left_distrib, C.mul_neg]
private theorem sub_add_cancel_left (a b c : R) : C.sub (C.add a b) (C.add a c) = C.sub b c := by
  dsimp [sub]
  rw [C.neg_add_distrib, C.add_assoc a b, ← C.add_assoc b (C.neg a), C.add_comm b (C.neg a),
      C.add_assoc (C.neg a) b, ← C.add_assoc a (C.neg a), C.add_neg, C.zero_add]
private theorem natMul_mul_left (n : Nat) (a b : R) : C.mul a (C.natMul n b) = C.natMul n (C.mul a b) := by
  induction n with
  | zero => exact C.mul_zero a
  | succ _ ih => dsimp [natMul]; rw [C.left_distrib, ih]
private theorem natMul_add (n : Nat) (a b : R) : C.natMul n (C.add a b) = C.add (C.natMul n a) (C.natMul n b) := by
  induction n with
  | zero => dsimp [natMul]; rw [C.add_zero]
  | succ k ih =>
      dsimp [natMul]; rw [ih]
      rw [C.add_assoc (C.natMul k a) (C.natMul k b), ← C.add_assoc (C.natMul k b) a b,
          C.add_comm (C.natMul k b) a, C.add_assoc a (C.natMul k b) b, ← C.add_assoc (C.natMul k a) a]
private theorem D_zero : C.D C.zero = C.zero :=
  C.add_left_cancel (c := C.D C.zero) (by rw [← C.D_add, C.add_zero, C.add_zero])
private theorem D_neg (a : R) : C.D (C.neg a) = C.neg (C.D a) :=
  C.add_left_cancel (by rw [← C.D_add, C.add_neg, C.D_zero, C.add_neg])
private theorem D_sub (a b : R) : C.D (C.sub a b) = C.sub (C.D a) (C.D b) := by dsimp [sub]; rw [C.D_add, C.D_neg]
private theorem D_natCast (n : Nat) : C.D (C.natCast n) = C.zero := by
  induction n with
  | zero => exact C.D_zero
  | succ _ ih => dsimp [natCast, natMul] at ih ⊢; rw [C.D_add, ih, C.D_one, C.add_zero]
private theorem D_sq (v : R) : C.D (C.mul v v) = C.natMul 2 (C.mul v (C.D v)) := by
  dsimp [natMul]; rw [C.D_mul, C.zero_add, C.mul_comm (C.D v) v]

end DiffRing

/-- Recursive infinity Euler operator `P_{alpha, j+1}(f)[k] = (alpha - (j + k)) * P_{alpha, j}(f)[k]`. -/
def eulerOpSeq {R : Type} (C : DiffRing R) (alpha : R) : Nat → (Nat → R) → (Nat → R)
  | 0, f => f
  | j + 1, f => fun k => C.mul (C.sub alpha (C.natCast (j + k))) (eulerOpSeq C alpha j f k)

/-- Theorem 1 (Zero Valuation Loss of the Infinity Euler Operator for All `j`). -/
theorem dual_place_euler_valuation_preservation
    {R : Type} (C : DiffRing R) (alpha : R) (f : Nat → R) (N j : Nat)
    (hf : ∀ k, k < N → f k = C.zero) :
    ∀ k, k < N → eulerOpSeq C alpha j f k = C.zero := by
  induction j with
  | zero => exact hf
  | succ _ ih => intro k hk; dsimp [eulerOpSeq]; rw [ih k hk, C.mul_zero]

/-- Theorem 2 (Exact Dual-Place Row Conservation Independent of Denominator Degree `r_v`). -/
theorem dual_place_global_operator_row_conservation
    (r rv delta m rz : Nat) (hsplit : rv + delta = r) (hrz : rz + m = 2 * rv) :
    (rz + 2 * delta) + m = 2 * r := by
  rw [← hsplit, Nat.left_distrib, ← hrz]
  rw [Nat.add_assoc rz (2 * delta) m, Nat.add_comm (2 * delta) m, ← Nat.add_assoc]

/-- Theorem 3 (Invariant Derivation on `E_7: y^2 = x^3 + 7` Annihilates the Curve Equation). -/
theorem E7_invariant_derivation_annihilates_curve
    {R : Type} (C : DiffRing R) (x y : R)
    (hDx : C.D x = C.natMul 2 y) (hDy : C.D y = C.natMul 3 (C.mul x x)) :
    C.D (C.sub (C.sub (C.mul y y) (C.pow x 3)) (C.natCast 7)) = C.zero := by
  rw [C.D_sub, C.D_sub, C.D_natCast, C.D_sq, hDy]
  have hDx3 : C.D (C.pow x 3) = C.natMul 6 (C.mul (C.mul x x) y) := by
    have hx3 : C.pow x 3 = C.mul (C.mul x x) x := by dsimp [DiffRing.pow]; rw [C.one_mul]
    rw [hx3, C.D_mul, C.D_sq, hDx]
    have ht1 : C.mul (C.natMul 2 (C.mul x (C.natMul 2 y))) x = C.natMul 4 (C.mul (C.mul x x) y) := by
      rw [C.mul_comm, C.natMul_mul_left, C.natMul_mul_left, C.natMul_mul_left]
      have h4 : ∀ a : R, C.natMul 2 (C.natMul 2 a) = C.natMul 4 a := by
        intro a; dsimp [DiffRing.natMul]; rw [C.zero_add, C.zero_add, ← C.add_assoc]
      rw [h4]; apply congrArg (C.natMul 4)
      rw [← C.mul_assoc]
    have ht2 : C.mul (C.mul x x) (C.natMul 2 y) = C.natMul 2 (C.mul (C.mul x x) y) := C.natMul_mul_left 2 _ _
    rw [ht1, ht2]
    have h42 : ∀ a : R, C.add (C.natMul 4 a) (C.natMul 2 a) = C.natMul 6 a := by
      intro a; dsimp [DiffRing.natMul]
      rw [C.zero_add, ← C.add_assoc (C.add (C.add (C.add a a) a) a)]
    exact h42 (C.mul (C.mul x x) y)
  have hDy2 : C.natMul 2 (C.mul y (C.natMul 3 (C.mul x x))) = C.natMul 6 (C.mul (C.mul x x) y) := by
    rw [C.natMul_mul_left]
    have h23 : ∀ a : R, C.natMul 2 (C.natMul 3 a) = C.natMul 6 a := by
      intro a; dsimp [DiffRing.natMul]; rw [C.zero_add, C.zero_add, ← C.add_assoc, ← C.add_assoc]
    rw [h23, C.mul_comm y (C.mul x x)]
  rw [hDx3, hDy2, C.sub_self, C.sub_self]

/-- Theorem 4 (Exact `E_7` Fuss-Catalan `O`-adic Uniformizer Identity `w(1-w)^2 = 7 t^6`). -/
theorem E7_fuss_catalan_cubic_uniformizer_identity
    {R : Type} (C : DiffRing R) (w t : R)
    (hfc : C.mul w (C.mul (C.sub C.one w) (C.sub C.one w)) = C.mul (C.natCast 7) (C.pow t 6)) :
    let X := C.sub C.one w
    C.sub (C.mul X X) (C.pow X 3) = C.mul (C.natCast 7) (C.pow t 6) := by
  intro X
  have hX3 : C.pow X 3 = C.mul (C.mul X X) X := by dsimp [DiffRing.pow]; rw [C.one_mul]
  rw [hX3]
  have h2 : C.sub C.one X = w := by
    dsimp [X, DiffRing.sub]; rw [C.neg_add_distrib, C.neg_neg, ← C.add_assoc, C.add_neg, C.zero_add]
  have h3 : C.mul (C.mul X X) (C.sub C.one X) = C.sub (C.mul X X) (C.mul (C.mul X X) X) := by
    rw [C.sub_mul_left, C.mul_one]
  rw [← h3, h2, C.mul_comm]; exact hfc

/-- Theorem 5 (Exact `t`-adic Formula for the Invariant Derivation `D(t)` on `E_7`). -/
theorem E7_invariant_derivation_t_formula
    {R : Type} (C : DiffRing R) (x y : R)
    (hE7 : C.mul y y = C.add (C.pow x 3) (C.natCast 7)) :
    C.sub (C.natMul 2 (C.mul y y)) (C.natMul 3 (C.pow x 3)) =
    C.sub (C.natCast 21) (C.add (C.pow x 3) (C.natCast 7)) := by
  rw [hE7, C.natMul_add]
  have h14_7 : C.natCast 21 = C.add (C.natMul 2 (C.natCast 7)) (C.natCast 7) := by
    dsimp [DiffRing.natCast, DiffRing.natMul]; rw [C.zero_add, C.zero_add]; repeat rw [C.add_assoc]
  rw [h14_7]
  have h3x : C.natMul 3 (C.pow x 3) = C.add (C.natMul 2 (C.pow x 3)) (C.pow x 3) := rfl
  rw [h3x, C.sub_add_cancel_left, C.add_comm (C.natMul 2 (C.natCast 7)) (C.natCast 7),
      C.add_comm (C.pow x 3) (C.natCast 7), C.sub_add_cancel_left]

/-- Genus-1 Riemann-Roch downward-staircase column sum: `sum_{j=0}^m (Bm + m - j)`. -/
def ellDownStairCols (Bm : Nat) : Nat → Nat
  | 0 => Bm
  | k + 1 => ellDownStairCols (Bm + 1) k + Bm

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ _ ih => rw [Nat.succ_mul, nat_right_distrib, Nat.succ_mul, ih]

private theorem nat_le_add_left (a b : Nat) : a ≤ b + a := by
  rw [Nat.add_comm]; exact Nat.le_add_right a b

private theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]; exact nat_add_le_add_left h c

/-- Theorem 6 (Exact Genus-1 Downward-Staircase Pole Conservation and Column Count). -/
theorem elliptic_ring_rr_pole_and_col_conservation (Bm m j mj R_ell r_ell : Nat) (hm : j + mj = m) :
    (Bm + mj) + mj * R_ell + (r_ell + j * (R_ell + 1)) = (Bm + m) + m * R_ell + r_ell ∧
    2 * ellDownStairCols Bm m + m * (m + 1) = 2 * (m + 1) * (Bm + m) := by
  refine ⟨?_, ?_⟩
  · rw [← hm, nat_right_distrib j mj R_ell, Nat.mul_succ j R_ell]
    calc (Bm + mj) + mj * R_ell + (r_ell + (j * R_ell + j))
      _ = (Bm + j + mj) + (j * R_ell + mj * R_ell) + r_ell := by
            rw [Nat.add_comm r_ell (j * R_ell + j),
                ← Nat.add_assoc (Bm + mj + mj * R_ell) (j * R_ell + j) r_ell]
            apply congrArg (· + r_ell)
            rw [Nat.add_assoc (Bm + mj) (mj * R_ell) (j * R_ell + j),
                Nat.add_comm (mj * R_ell) (j * R_ell + j),
                Nat.add_assoc (j * R_ell) j (mj * R_ell),
                Nat.add_comm j (mj * R_ell),
                ← Nat.add_assoc (j * R_ell) (mj * R_ell) j,
                ← Nat.add_assoc (Bm + mj) (j * R_ell + mj * R_ell) j,
                Nat.add_assoc (Bm + mj) (j * R_ell + mj * R_ell) j,
                Nat.add_comm (j * R_ell + mj * R_ell) j,
                ← Nat.add_assoc (Bm + mj) j (j * R_ell + mj * R_ell),
                Nat.add_assoc Bm mj j, Nat.add_comm mj j, ← Nat.add_assoc Bm j mj]
      _ = Bm + (j + mj) + (j * R_ell + mj * R_ell) + r_ell := by rw [Nat.add_assoc Bm j mj]
  · clear hm j mj R_ell r_ell
    induction m generalizing Bm with
    | zero => dsimp [ellDownStairCols]
    | succ k ih =>
        dsimp [ellDownStairCols]
        have hre : 2 * (ellDownStairCols (Bm + 1) k + Bm) + (k + 1) * (k + 2) =
                   (2 * ellDownStairCols (Bm + 1) k + k * (k + 1)) + (2 * Bm + 2 * (k + 1)) := by
          have hk : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
            rw [Nat.mul_comm (k + 1) (k + 2), nat_right_distrib k 2 (k + 1)]
          rw [Nat.left_distrib, hk,
              Nat.add_assoc (2 * ellDownStairCols (Bm + 1) k) (2 * Bm),
              Nat.add_comm (2 * Bm) (k * (k + 1) + 2 * (k + 1)),
              Nat.add_assoc (k * (k + 1)) (2 * (k + 1)) (2 * Bm),
              Nat.add_comm (2 * (k + 1)) (2 * Bm), ← Nat.add_assoc]
        rw [hre, ih (Bm + 1)]
        have h1 : Bm + 1 + k = Bm + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
        have h2 : 2 * Bm + 2 * (k + 1) = 2 * (Bm + (k + 1)) := (Nat.left_distrib 2 Bm (k + 1)).symm
        rw [h1, h2, nat_mul_assoc 2 (k + 1) (Bm + (k + 1)),
            ← Nat.left_distrib 2 ((k + 1) * (Bm + (k + 1))) (Bm + (k + 1)),
            ← Nat.succ_mul (k + 1) (Bm + (k + 1)), ← nat_mul_assoc]

/-- Theorem 7 (Strict Overdeterminacy for Every Odd `2k+3` and Even `2k+4` Lattes Map on `E_7`). -/
theorem lattes_m_ge_3_strict_overdeterminacy (k : Nat) :
    let m_odd := 2 * k + 3; let r_odd := m_odd * m_odd; let dpsi_odd := 2 * k * k + 6 * k + 4
    let m_even := 2 * k + 4; let r_even := m_even * m_even; let dpsi_even := 2 * k * k + 8 * k + 6
    (2 * dpsi_odd + 1 = r_odd ∧ r_odd + 3 ≤ 3 * dpsi_odd + 1) ∧
    (2 * dpsi_even + 4 = r_even ∧ r_even + 6 ≤ 3 * dpsi_even + 4) := by
  intro m_odd r_odd dpsi_odd m_even r_even dpsi_even
  have hodd : 2 * dpsi_odd + 1 = r_odd := by
    dsimp [m_odd, r_odd, dpsi_odd]
    rw [Nat.left_distrib (2 * k + 3) (2 * k) 3, nat_right_distrib (2 * k) 3 (2 * k),
        nat_right_distrib (2 * k) 3 3, Nat.left_distrib 2 (2 * k * k + 6 * k) 4,
        Nat.left_distrib 2 (2 * k * k) (6 * k)]
    have h4 : 2 * k * (2 * k) = 2 * (2 * k * k) := by
      rw [nat_mul_assoc 2 k (2 * k), Nat.mul_comm k (2 * k), ← nat_mul_assoc 2 (2 * k) k]
    have h12 : 3 * (2 * k) + 2 * k * 3 = 2 * (6 * k) := by
      rw [Nat.mul_comm (2 * k) 3, ← nat_right_distrib 3 3 (2 * k), ← nat_mul_assoc 6 2 k, Nat.mul_comm 6 2, nat_mul_assoc 2 6 k]
    rw [h4, Nat.add_assoc (2 * (2 * k * k)) (3 * (2 * k)), ← Nat.add_assoc (3 * (2 * k)) (2 * k * 3) (3 * 3), h12, ← Nat.add_assoc]
  have heven : 2 * dpsi_even + 4 = r_even := by
    dsimp [m_even, r_even, dpsi_even]
    rw [Nat.left_distrib (2 * k + 4) (2 * k) 4, nat_right_distrib (2 * k) 4 (2 * k),
        nat_right_distrib (2 * k) 4 4, Nat.left_distrib 2 (2 * k * k + 8 * k) 6,
        Nat.left_distrib 2 (2 * k * k) (8 * k)]
    have h4 : 2 * k * (2 * k) = 2 * (2 * k * k) := by
      rw [nat_mul_assoc 2 k (2 * k), Nat.mul_comm k (2 * k), ← nat_mul_assoc 2 (2 * k) k]
    have h16 : 4 * (2 * k) + 2 * k * 4 = 2 * (8 * k) := by
      rw [Nat.mul_comm (2 * k) 4, ← nat_right_distrib 4 4 (2 * k), ← nat_mul_assoc 8 2 k, Nat.mul_comm 8 2, nat_mul_assoc 2 8 k]
    rw [h4, Nat.add_assoc (2 * (2 * k * k)) (4 * (2 * k)), ← Nat.add_assoc (4 * (2 * k)) (2 * k * 4) (4 * 4), h16, ← Nat.add_assoc]
  refine ⟨⟨hodd, ?_⟩, ⟨heven, ?_⟩⟩
  · rw [← hodd]; have h3 : 3 * dpsi_odd = 2 * dpsi_odd + dpsi_odd := by rw [Nat.succ_mul 2]
    rw [h3, Nat.add_assoc (2 * dpsi_odd) 1 3, Nat.add_assoc (2 * dpsi_odd) dpsi_odd 1]
    exact nat_add_le_add_left (Nat.le_trans (nat_le_add_left 4 (2 * k * k + 6 * k)) (Nat.le_succ _)) _
  · rw [← heven]; have h3 : 3 * dpsi_even = 2 * dpsi_even + dpsi_even := by rw [Nat.succ_mul 2]
    rw [h3, Nat.add_assoc (2 * dpsi_even) 4 6, Nat.add_assoc (2 * dpsi_even) dpsi_even 4]
    exact nat_add_le_add_left (nat_add_le_add_right (nat_le_add_left 6 (2 * k * k + 8 * k)) 4) _

end PaperXV.DualPlaceAndEllipticE7
