/-!
Paper XX (Leaf 4 of 6): Split-Prime 4-Product Cubic Spectral Pencil
(`det(N - tau D) = 4 (tau^3 + b_E)` and Division-Free 4-Product Simultaneous
Channel Recovery over Arbitrary Commutative Rings) and Parametric Leaf Gram
Lattice Bounds (`27 k^2 <= 64 p^2`, `8 K <= 27 p`, and `729 X^4 <= 4096 V`).

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
<= 250 active non-comment lines, zero `decide`, literal empty axiom footprint `[]`.
-/

namespace PaperXX.SpectralAndGram

structure CRing (A : Type) where
  zero : A
  one  : A
  add  : A → A → A
  neg  : A → A
  mul  : A → A → A
  add_comm  : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero  : ∀ x, add x zero = x
  add_neg   : ∀ x, add x (neg x) = zero
  mul_comm  : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_one   : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

section CubicSpectralPencil
variable {A : Type} (R : CRing A)

def subR (x y : A) : A := R.add x (R.neg y)
def twoR (x : A) : A := R.add x x
def threeR (x : A) : A := R.add x (twoR R x)
def fourR (x : A) : A := twoR R (twoR R x)
def tr3 (x y z : A) : A := R.add (R.add x y) z
def wave (u a b c : A) : A := tr3 R a (R.mul u b) (R.mul (R.mul u u) c)

private theorem add_cancel_s {x y t : A} (h : R.add x t = R.add y t) : x = y := by
  have h1 : R.add (R.add x t) (R.neg t) = R.add (R.add y t) (R.neg t) :=
    congrArg (fun u => R.add u (R.neg t)) h
  rw [R.add_assoc, R.add_assoc, R.add_neg, R.add_zero, R.add_zero] at h1; exact h1

private theorem mul_zero_s (x : A) : R.mul x R.zero = R.zero :=
  add_cancel_s R (t := R.mul x R.zero) (by rw [← R.left_distrib, R.add_zero, R.add_comm R.zero, R.add_zero])

private theorem zero_mul_s (x : A) : R.mul R.zero x = R.zero :=
  Eq.trans (R.mul_comm R.zero x) (mul_zero_s R x)

private theorem rdist_s (a b c : A) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm (R.add a b) c, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem neg_mul_s (a b : A) : R.mul (R.neg a) b = R.neg (R.mul a b) :=
  add_cancel_s R (t := R.mul a b)
    (by rw [← rdist_s, R.add_comm (R.neg a), R.add_neg, zero_mul_s, R.add_comm (R.neg _), R.add_neg])

private theorem mul_neg_s (a b : A) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  rw [R.mul_comm, neg_mul_s, R.mul_comm]

private theorem neg_neg_s (a : A) : R.neg (R.neg a) = a :=
  add_cancel_s R (t := R.neg a) (by rw [R.add_comm (R.neg (R.neg a)), R.add_neg, R.add_neg])

private theorem neg_add_s (a b : A) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) :=
  add_cancel_s R (t := R.add a b) (by
    rw [R.add_comm (R.neg (R.add a b)) (R.add a b), R.add_neg,
        R.add_assoc (R.neg a) (R.neg b) (R.add a b),
        ← R.add_assoc (R.neg b) a b, R.add_comm (R.neg b) a,
        R.add_assoc a (R.neg b) b, R.add_comm (R.neg b) b, R.add_neg, R.add_zero,
        R.add_comm (R.neg a) a, R.add_neg])

private theorem swap4_s (a b c d : A) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

def det3 (m11 m12 m13 m21 m22 m23 m31 m32 m33 : A) : A :=
  R.add
    (subR R (R.mul m11 (subR R (R.mul m22 m33) (R.mul m23 m32)))
            (R.mul m12 (subR R (R.mul m21 m33) (R.mul m23 m31))))
    (R.mul m13 (subR R (R.mul m21 m32) (R.mul m22 m31)))

def quarterPencilDet4 (bE tau : A) : A :=
  R.mul (R.neg (twoR R R.one))
    (det3 R (twoR R bE) R.zero (R.neg tau)
            R.zero (twoR R tau) R.one
            (R.neg tau) R.one R.zero)

/-- Exact cubic spectral pencil determinant identity: `det(N - tau D) = 4 (tau^3 + b_E)`. -/
theorem cubic_spectral_pencil_det (bE tau : A) :
    quarterPencilDet4 R bE tau = fourR R (R.add (R.mul (R.mul tau tau) tau) bE) := by
  have h0neg : R.neg R.zero = R.zero :=
    add_cancel_s R (t := R.zero) (by rw [R.add_comm (R.neg R.zero), R.add_neg, R.add_zero])
  have hdet3 : det3 R (twoR R bE) R.zero (R.neg tau) R.zero (twoR R tau) R.one (R.neg tau) R.one R.zero =
      R.neg (twoR R (R.add (R.mul (R.mul tau tau) tau) bE)) := by
    dsimp [det3, subR]
    rw [mul_zero_s R (twoR R tau), R.mul_one, R.add_comm R.zero (R.neg R.one), R.add_zero,
        zero_mul_s R (R.add _ _), h0neg, R.add_zero,
        zero_mul_s R R.one, R.add_comm R.zero (R.neg _), R.add_zero,
        mul_neg_s R (twoR R tau) tau, neg_neg_s, mul_neg_s R (twoR R bE) R.one, R.mul_one,
        neg_mul_s R tau (R.mul (twoR R tau) tau)]
    have htau : R.mul tau (R.mul (twoR R tau) tau) = twoR R (R.mul (R.mul tau tau) tau) := by
      dsimp [twoR]; rw [rdist_s, R.left_distrib, ← R.mul_assoc tau tau tau]
    rw [htau, ← neg_add_s, R.add_comm (twoR R bE)]
    dsimp [twoR]; rw [swap4_s R (R.mul (R.mul tau tau) tau) (R.mul (R.mul tau tau) tau) bE bE]
  dsimp [quarterPencilDet4, fourR]
  rw [hdet3, neg_mul_s, mul_neg_s, neg_neg_s]
  dsimp [twoR]; rw [rdist_s, R.mul_comm R.one, R.mul_one]

private theorem regroup3 (a b c d e f g h i : A) :
    tr3 R (tr3 R a b c) (tr3 R d e f) (tr3 R g h i) = tr3 R (tr3 R a d g) (tr3 R b e h) (tr3 R c f i) := by
  dsimp [tr3]
  rw [swap4_s R (R.add a b) c (R.add d e) f, swap4_s R a b d e,
      swap4_s R (R.add (R.add a d) (R.add b e)) (R.add c f) (R.add g h) i,
      swap4_s R (R.add a d) (R.add b e) g h]

private theorem tr3_mul (a b c x : A) :
    tr3 R (R.mul a x) (R.mul b x) (R.mul c x) = R.mul (tr3 R a b c) x := by
  dsimp [tr3]; rw [rdist_s R (R.add a b), rdist_s R a b]

private theorem rotate_wave (u a b c t : A) (hcube : R.mul (R.mul u u) u = t) :
    R.mul u (wave R u a b c) = wave R u (R.mul t c) a b := by
  dsimp [wave, tr3]
  rw [R.left_distrib, R.left_distrib u a, ← R.mul_assoc u u b,
      ← R.mul_assoc u (R.mul u u), R.mul_comm u (R.mul u u), hcube, R.add_comm _ (R.mul t c), R.add_assoc]

private theorem trace_wave (u v w a b c : A)
    (hs1 : tr3 R u v w = R.zero) (hs2 : tr3 R (R.mul u u) (R.mul v v) (R.mul w w) = R.zero) :
    tr3 R (wave R u a b c) (wave R v a b c) (wave R w a b c) = threeR R a := by
  dsimp [wave]
  rw [regroup3 R, tr3_mul R u v w, tr3_mul R (R.mul u u) (R.mul v v) (R.mul w w), hs1, hs2, zero_mul_s, zero_mul_s]
  dsimp [tr3, threeR, twoR]; rw [R.add_zero, R.add_zero, R.add_assoc]

private theorem dist_wave (u p x y z : A) :
    R.mul p (wave R u x y z) = tr3 R (R.mul p x) (R.mul (R.mul u p) y) (R.mul (R.mul u (R.mul u p)) z) := by
  dsimp [wave, tr3]
  rw [R.left_distrib, R.left_distrib p x, ← R.mul_assoc p u y, R.mul_comm p u,
      ← R.mul_assoc p (R.mul u u), R.mul_comm p (R.mul u u), R.mul_assoc u u p]

private theorem filter_waves (u v w a b c x y z t : A)
    (hs1 : tr3 R u v w = R.zero) (hs2 : tr3 R (R.mul u u) (R.mul v v) (R.mul w w) = R.zero)
    (hu : R.mul (R.mul u u) u = t) (hv : R.mul (R.mul v v) v = t) (hw : R.mul (R.mul w w) w = t) :
    tr3 R (R.mul (wave R u a b c) (wave R u x y z))
          (R.mul (wave R v a b c) (wave R v x y z))
          (R.mul (wave R w a b c) (wave R w x y z)) =
      tr3 R (R.mul (threeR R a) x) (R.mul (threeR R (R.mul t c)) y) (R.mul (threeR R (R.mul t b)) z) := by
  rw [dist_wave R u, dist_wave R v, dist_wave R w, regroup3 R, tr3_mul R,
      tr3_mul R (R.mul u _) (R.mul v _), tr3_mul R (R.mul u (R.mul u _)) (R.mul v (R.mul v _)),
      trace_wave R u v w a b c hs1 hs2,
      rotate_wave R u a b c t hu, rotate_wave R v a b c t hv, rotate_wave R w a b c t hw,
      trace_wave R u v w (R.mul t c) a b hs1 hs2,
      rotate_wave R u (R.mul t c) a b t hu, rotate_wave R v (R.mul t c) a b t hv,
      rotate_wave R w (R.mul t c) a b t hw, trace_wave R u v w (R.mul t b) (R.mul t c) a hs1 hs2]

/-- Split-prime 4-product cubic spectral diagonalization over any `CRing`. -/
theorem split_prime_four_product_channels (u v w a b c x y z t d q : A)
    (hs1 : tr3 R u v w = R.zero) (hs2 : tr3 R (R.mul u u) (R.mul v v) (R.mul w w) = R.zero)
    (hu : R.mul (R.mul u u) u = t) (hv : R.mul (R.mul v v) v = t) (hw : R.mul (R.mul w w) w = t) :
    let l := R.mul (wave R u a b c) (wave R u x y z)
    let m := R.mul (wave R v a b c) (wave R v x y z)
    let n := R.mul (wave R w a b c) (wave R w x y z)
    let o := R.mul d q
    tr3 R l m n = tr3 R (R.mul (threeR R a) x) (R.mul (threeR R (R.mul t c)) y) (R.mul (threeR R (R.mul t b)) z) ∧
    tr3 R (R.mul u l) (R.mul v m) (R.mul w n) =
      tr3 R (R.mul (threeR R (R.mul t c)) x) (R.mul (threeR R (R.mul t b)) y) (R.mul (threeR R (R.mul t a)) z) ∧
    R.add (R.add (tr3 R l m n) o) (subR R (tr3 R l m n) o) = twoR R (tr3 R l m n) := by
  refine ⟨filter_waves R u v w a b c x y z t hs1 hs2 hu hv hw, ?_, ?_⟩
  · rw [← R.mul_assoc u, ← R.mul_assoc v, ← R.mul_assoc w,
        rotate_wave R u a b c t hu, rotate_wave R v a b c t hv, rotate_wave R w a b c t hw]
    exact filter_waves R u v w (R.mul t c) a b x y z t hs1 hs2 hu hv hw
  · dsimp [subR, twoR]; rw [swap4_s, R.add_neg, R.add_zero]

end CubicSpectralPencil

private theorem assoc_g (x y z : Nat) : (x * y) * z = x * (y * z) := by
  induction z with | zero => rfl | succ k ih => rw [Nat.mul_succ, Nat.mul_succ y, Nat.mul_add, ih]

private theorem swap_g (x y z : Nat) : x * (y * z) = y * (x * z) := by
  rw [← assoc_g, Nat.mul_comm x y, assoc_g]

private theorem mul_le_g {a b c d : Nat} (h : a ≤ b) (g : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h) (Nat.mul_le_mul_left b g)

private theorem transpose_g (x y u v : Nat) : (x * y) * (u * v) = (x * u) * (y * v) := by
  rw [assoc_g, swap_g y u v, ← assoc_g]

private theorem cube_repr_g (x : Nat) : x ^ 3 = x * (x * x) := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, assoc_g]

private theorem mul_pow3_g (a b : Nat) : (a * b) ^ 3 = a ^ 3 * b ^ 3 := by
  rw [cube_repr_g, cube_repr_g, cube_repr_g, transpose_g a b a b, transpose_g a b (a * a) (b * b)]

private theorem cube_reflect_g {x y : Nat} (h : x ^ 3 ≤ y ^ 3) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inr hle => exact hle
  | inl hlt =>
    have hp : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le y) hlt
    have hk : y * (x * x) < x * (x * x) := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hp hp)
    have hl : y * (y * y) ≤ y * (x * x) := Nat.mul_le_mul_left y (mul_le_g (Nat.le_of_lt hlt) (Nat.le_of_lt hlt))
    rw [cube_repr_g, cube_repr_g] at h
    exact False.elim (Nat.not_le_of_lt (Nat.lt_of_le_of_lt hl hk) h)

theorem leaf_gram_reduced_length {a b X Y V : Nat} (hpos : 0 < X)
    (hr : a * (X * X) ≤ b * Y) (hs : a * (Y * Y) ≤ b * (X * V)) :
    a ^ 3 * X ^ 3 ≤ b ^ 3 * V := by
  have hl := mul_le_g hr hr
  rw [transpose_g a (X * X) a (X * X), transpose_g b Y b Y] at hl
  have hk := Nat.mul_le_mul_left a hl
  rw [swap_g a (b * b)] at hk
  have hj := Nat.le_trans hk (Nat.mul_le_mul_left (b * b) hs)
  rw [← assoc_g a (a * a), ← assoc_g (b * b) b, assoc_g b b b,
      assoc_g X X (X * X), swap_g (a * (a * a)) X, swap_g (b * (b * b)) X] at hj
  rw [cube_repr_g, cube_repr_g, cube_repr_g]
  exact Nat.le_of_mul_le_mul_left hj hpos

theorem leaf_gram_uniform_volume {a b X Y Z V : Nat}
    (hx : a * X ^ 3 ≤ b * V) (hy : a * Y ^ 3 ≤ b * V) (hz : a * Z ^ 3 ≤ b * V) :
    a * ((X * Y) * Z) ≤ b * V := by
  have hxy : (a * a) * (X ^ 3 * Y ^ 3) ≤ (b * V) * (b * V) := by
    rw [← transpose_g a (X ^ 3) a (Y ^ 3)]; exact mul_le_g hx hy
  have hxyz : ((a * a) * a) * ((X ^ 3 * Y ^ 3) * Z ^ 3) ≤ ((b * V) * (b * V)) * (b * V) := by
    rw [← transpose_g (a * a) _ a (Z ^ 3)]; exact mul_le_g hxy hz
  rw [assoc_g a a a, ← cube_repr_g a, ← mul_pow3_g X Y, ← mul_pow3_g (X * Y) Z,
      ← mul_pow3_g a ((X * Y) * Z), assoc_g (b * V) (b * V) (b * V), ← cube_repr_g (b * V)] at hxyz
  exact cube_reflect_g hxyz

theorem leaf_gram_ordinary_and_eisenstein_quotients {p E k E_hex K : Nat} (hp : 0 < p)
    (hord : 27 * (E * E) ≤ 64 * ((p * p) * (p * p))) (he : E = p * k)
    (hhex : 8 * E_hex ≤ 27 * (p * p)) (heh : E_hex = p * K) :
    27 * (k * k) ≤ 64 * (p * p) ∧ 8 * K ≤ 27 * p := by
  refine ⟨?_, ?_⟩
  · rw [he, transpose_g p k p k, swap_g 27 (p * p), swap_g 64 (p * p)] at hord
    exact Nat.le_of_mul_le_mul_left hord (Nat.mul_pos hp hp)
  · rw [heh, swap_g 8 p K, swap_g 27 p p] at hhex
    exact Nat.le_of_mul_le_mul_left hhex hp

theorem anisotropic_fourth_order_gram {a b X Y Z V : Nat}
    (px : 0 < X) (py : 0 < Y) (pz : 0 < Z)
    (hf : a * (X * X) ≤ b * Y) (hg : a * (Y * Y) ≤ b * (X * Z)) (hh : a * (Z * Z) ≤ b * (Y * V)) :
    (a * (a * (a * (a * (a * a))))) * (X * (X * (X * X))) ≤ (b * (b * (b * (b * (b * b))))) * V := by
  let a2 := a * a; let b2 := b * b; let X2 := X * X; let Y2 := Y * Y; let Z2 := Z * Z
  have f2 : a2 * (X2 * X2) ≤ b2 * Y2 := by
    rw [← transpose_g a X2 a X2, ← transpose_g b Y b Y]; exact mul_le_g hf hf
  have f3 : (a * a2) * (X2 * (X2 * X2)) ≤ (b * b2) * (Y * Y2) := by
    rw [← transpose_g a X2 a2 (X2 * X2), ← transpose_g b Y b2 Y2]; exact mul_le_g hf f2
  have g2 : a2 * (Y2 * Y2) ≤ b2 * (X2 * Z2) := by
    have h0 := mul_le_g hg hg
    rw [transpose_g a Y2 a Y2, transpose_g b (X * Z) b (X * Z), transpose_g X Z X Z] at h0; exact h0
  have gh : (a2 * a) * ((Y2 * Y2) * Z2) ≤ (b2 * b) * ((X2 * Z2) * (Y * V)) := by
    rw [← transpose_g a2 (Y2 * Y2) a Z2, ← transpose_g b2 (X2 * Z2) b (Y * V)]; exact mul_le_g g2 hh
  have tot := mul_le_g f3 gh
  have hcpos : 0 < (X2 * Z2) * (Y2 * Y2) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos px px) (Nat.mul_pos pz pz))
                (Nat.mul_pos (Nat.mul_pos py py) (Nat.mul_pos py py))
  have hlhs : ((a * a2) * (X2 * (X2 * X2))) * ((a2 * a) * ((Y2 * Y2) * Z2)) =
      ((X2 * Z2) * (Y2 * Y2)) * ((a * (a * (a * (a * (a * a))))) * (X * (X * (X * X)))) := by
    rw [transpose_g (a * a2) (X2 * (X2 * X2)) (a2 * a) ((Y2 * Y2) * Z2)]
    have ha6 : (a * a2) * (a2 * a) = a * (a * (a * (a * (a * a)))) := by dsimp [a2]; repeat rw [assoc_g]
    have hx4 : (X2 * (X2 * X2)) * ((Y2 * Y2) * Z2) = ((X2 * Z2) * (Y2 * Y2)) * (X * (X * (X * X))) := by
      rw [Nat.mul_comm (Y2 * Y2) Z2, ← assoc_g (X2 * (X2 * X2)) Z2 (Y2 * Y2),
          assoc_g X2 (X2 * X2) Z2, Nat.mul_comm (X2 * X2) Z2, ← assoc_g X2 Z2 (X2 * X2),
          assoc_g (X2 * Z2) (X2 * X2) (Y2 * Y2), Nat.mul_comm (X2 * X2) (Y2 * Y2),
          ← assoc_g (X2 * Z2) (Y2 * Y2) (X2 * X2)]; dsimp [X2]; rw [assoc_g X X (X * X)]
    rw [ha6, hx4, swap_g (a * (a * (a * (a * (a * a))))) ((X2 * Z2) * (Y2 * Y2))]
  have hrhs : ((b * b2) * (Y * Y2)) * ((b2 * b) * ((X2 * Z2) * (Y * V))) =
      ((X2 * Z2) * (Y2 * Y2)) * ((b * (b * (b * (b * (b * b))))) * V) := by
    rw [transpose_g (b * b2) (Y * Y2) (b2 * b) ((X2 * Z2) * (Y * V))]
    have hb6 : (b * b2) * (b2 * b) = b * (b * (b * (b * (b * b)))) := by dsimp [b2]; repeat rw [assoc_g]
    have hy4 : (Y * Y2) * ((X2 * Z2) * (Y * V)) = ((X2 * Z2) * (Y2 * Y2)) * V := by
      rw [swap_g (Y * Y2) (X2 * Z2) (Y * V), ← assoc_g (Y * Y2) Y V]
      have hyy : (Y * Y2) * Y = Y2 * Y2 := by dsimp [Y2]; rw [assoc_g Y (Y * Y) Y, assoc_g Y Y Y, assoc_g Y Y (Y * Y)]
      rw [hyy, ← assoc_g (X2 * Z2) (Y2 * Y2) V]
    rw [hb6, hy4, swap_g (b * (b * (b * (b * (b * b))))) ((X2 * Z2) * (Y2 * Y2))]
  rw [hlhs, hrhs] at tot
  exact Nat.le_of_mul_le_mul_left tot hcpos

end PaperXX.SpectralAndGram
