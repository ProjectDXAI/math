/-!
Paper XX (Leaf 3 of 6): Eisenstein `Z[omega]` Norm-Multiplicative Algebra and
General Parametric 2D Hexagonal Norm-Disk vs. 1D Scalar-Shadow Separation Theorem
(Gauss-Lagrange 2D Lattice Reduction + Infinite Split-Modulus Separation Families).

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
<= 250 active non-comment lines, zero `decide`, literal empty axiom footprint `[]`.
-/

namespace PaperXX.EisensteinShadow

/-- Abstract commutative unital ring for Eisenstein cyclotomic evaluations `t^2 + t + 1 = 0`. -/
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

section EisensteinRing
variable {A : Type} (R : CRing A)

def subR (x y : A) : A := R.add x (R.neg y)
def ev (a b t : A) : A := R.add a (R.mul b t)
def eisenNorm (a b : A) : A := subR R (R.add (R.mul a a) (R.mul b b)) (R.mul a b)
def prodRe (a b c d : A) : A := subR R (R.mul a c) (R.mul b d)
def prodIm (a b c d : A) : A := subR R (R.add (R.mul a d) (R.mul b c)) (R.mul b d)

private theorem add_cancel_e {x y t : A} (h : R.add x t = R.add y t) : x = y := by
  have h1 : R.add (R.add x t) (R.neg t) = R.add (R.add y t) (R.neg t) :=
    congrArg (fun u => R.add u (R.neg t)) h
  rw [R.add_assoc, R.add_assoc, R.add_neg, R.add_zero, R.add_zero] at h1; exact h1

private theorem mul_zero_e (x : A) : R.mul x R.zero = R.zero :=
  add_cancel_e R (t := R.mul x R.zero)
    (by rw [← R.left_distrib, R.add_zero, R.add_comm R.zero, R.add_zero])

private theorem rdist_e (a b c : A) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm (R.add a b) c, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem neg_mul_e (a b : A) : R.mul (R.neg a) b = R.neg (R.mul a b) :=
  add_cancel_e R (t := R.mul a b)
    (by rw [← rdist_e, R.add_comm (R.neg a), R.add_neg, R.mul_comm R.zero, mul_zero_e,
            R.add_comm (R.neg _), R.add_neg])

private theorem swap4_e (a b c d : A) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem eval_cross (a b c d t u : A) :
    R.mul (ev R a b t) (ev R c d u) =
      R.add (R.add (R.mul a c) (R.mul (R.mul b d) (R.mul t u)))
            (R.add (R.mul (R.mul a d) u) (R.mul (R.mul b c) t)) := by
  dsimp [ev]
  rw [rdist_e, R.left_distrib, R.left_distrib (R.mul b t), ← R.mul_assoc a d,
      R.mul_comm (R.mul b t) c, ← R.mul_assoc c b t, R.mul_comm c b]
  have hm : R.mul (R.mul b t) (R.mul d u) = R.mul (R.mul b d) (R.mul t u) := by
    rw [R.mul_assoc, ← R.mul_assoc t d u, R.mul_comm t d, R.mul_assoc d t u, ← R.mul_assoc]
  rw [hm, R.add_comm (R.mul (R.mul b c) t), swap4_e]

/-- Eisenstein product evaluation `(a + b t)(c + d t) = (a c - b d) + (a d + b c - b d) t`
    whenever `t^2 + 1 + t = 0`. -/
theorem eisenstein_eval_product (a b c d t : A)
    (hroot : R.add (R.mul t t) (R.add R.one t) = R.zero) :
    R.mul (ev R a b t) (ev R c d t) = ev R (prodRe R a b c d) (prodIm R a b c d) t := by
  have hk : R.add (R.mul (R.mul b d) (R.mul t t))
                  (R.add (R.mul b d) (R.mul (R.mul b d) t)) = R.zero := by
    have h1 := congrArg (R.mul (R.mul b d)) hroot
    rw [R.left_distrib, R.left_distrib (R.mul b d) R.one t, R.mul_one, mul_zero_e] at h1
    exact h1
  rw [eval_cross R, ← rdist_e R (R.mul a d) (R.mul b c) t]
  dsimp [ev, prodRe, prodIm, subR]
  rw [rdist_e R (R.add (R.mul a d) (R.mul b c)) (R.neg (R.mul b d)) t, neg_mul_e]
  apply add_cancel_e R (t := R.add (R.mul b d) (R.mul (R.mul b d) t))
  rw [swap4_e R (R.add (R.mul a c) (R.neg (R.mul b d))),
      R.add_assoc (R.mul a c) (R.neg (R.mul b d)) (R.mul b d),
      R.add_comm (R.neg (R.mul b d)) (R.mul b d), R.add_neg, R.add_zero,
      R.add_assoc (R.add (R.mul a d) (R.mul b c) |> fun s => R.mul s t),
      R.add_comm (R.neg (R.mul (R.mul b d) t)), R.add_neg, R.add_zero]
  rw [R.add_assoc (R.mul a c) (R.mul (R.mul b d) (R.mul t t)),
      R.add_comm (R.mul (R.mul b d) (R.mul t t)) (R.mul (R.add (R.mul a d) (R.mul b c)) t),
      ← R.add_assoc (R.mul a c), R.add_assoc _ (R.mul (R.mul b d) (R.mul t t)), hk, R.add_zero]

/-- Conjugate evaluation `(a + b t)(a + b u) = a^2 + b^2 - a b` under `t u = 1`, `u + t + 1 = 0`. -/
theorem eisenstein_eval_norm (a b t u : A)
    (htu : R.mul t u = R.one) (hsum : R.add (R.add u t) R.one = R.zero) :
    R.mul (ev R a b t) (ev R a b u) = eisenNorm R a b := by
  have hk : R.add (R.mul (R.mul a b) (R.add u t)) (R.mul a b) = R.zero := by
    have h1 := congrArg (R.mul (R.mul a b)) hsum
    rw [R.left_distrib, R.mul_one, mul_zero_e] at h1; exact h1
  rw [eval_cross R, htu, R.mul_one, R.mul_comm b a, ← R.left_distrib (R.mul a b) u t]
  apply add_cancel_e R (t := R.mul a b)
  dsimp [eisenNorm, subR]
  rw [R.add_assoc (R.add (R.mul a a) (R.mul b b)) (R.neg (R.mul a b)) (R.mul a b),
      R.add_comm (R.neg (R.mul a b)), R.add_neg, R.add_zero,
      R.add_assoc (R.add (R.mul a a) (R.mul b b)), hk, R.add_zero]

/-- Multiplicativity of the Eisenstein quadratic norm `N(alpha * beta) = N(alpha) * N(beta)`. -/
theorem eisenstein_norm_multiplicative (a b c d t u : A)
    (hrt : R.add (R.mul t t) (R.add R.one t) = R.zero)
    (hru : R.add (R.mul u u) (R.add R.one u) = R.zero)
    (htu : R.mul t u = R.one) (hsum : R.add (R.add u t) R.one = R.zero) :
    eisenNorm R (prodRe R a b c d) (prodIm R a b c d) =
      R.mul (eisenNorm R a b) (eisenNorm R c d) := by
  rw [← eisenstein_eval_norm R _ _ t u htu hsum,
      ← eisenstein_eval_product R a b c d t hrt,
      ← eisenstein_eval_product R a b c d u hru]
  have hm : R.mul (R.mul (ev R a b t) (ev R c d t)) (R.mul (ev R a b u) (ev R c d u)) =
      R.mul (R.mul (ev R a b t) (ev R a b u)) (R.mul (ev R c d t) (ev R c d u)) := by
    rw [R.mul_assoc, ← R.mul_assoc (ev R c d t), R.mul_comm (ev R c d t) (ev R a b u),
        R.mul_assoc (ev R a b u), ← R.mul_assoc]
  rw [hm, eisenstein_eval_norm R a b t u htu hsum, eisenstein_eval_norm R c d t u htu hsum]

end EisensteinRing

/-! ### Parametric 2D Gauss-Lagrange Hexagonal Lattice Shadow Surjection vs. Joint 2D Hole -/

def SameMod (q a b : Nat) : Prop := ∃ h k : Nat, a + q * h = b + q * k
def FlatTri (x y z : Nat) : Prop := x + y = z ∨ x + z = y ∨ y + z = x
def HexDisk (D x y z : Nat) : Prop := FlatTri x y z ∧ x * x + y * y + z * z ≤ D + D
def SignedRes (q r x : Nat) : Prop := SameMod q x r ∨ SameMod q (x + r) 0
def MarginalOnto (q D : Nat) : Prop := ∀ r, r < q → ∃ x y z, SignedRes q r x ∧ HexDisk D x y z
def JointPairHit (q D a : Nat) : Prop :=
  ∃ x y z, SignedRes q a x ∧ SignedRes q a y ∧ SignedRes q (a + a) z ∧ HexDisk D x y z

private theorem le_cancel_h {x y k : Nat} (h : k + x ≤ k + y) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inl e => exact False.elim (Nat.not_le_of_lt (Nat.add_lt_add_left e k) h)
  | inr e => exact e

private theorem sq_mono_h {u v : Nat} (h : u ≤ v) : u * u ≤ v * v :=
  Nat.le_trans (Nat.mul_le_mul_right u h) (Nat.mul_le_mul_left v h)

private theorem same_small_h {q a b : Nat} (ha : a < q) (hb : b < q) (h : SameMod q a b) : a = b := by
  obtain ⟨i, j, e⟩ := h
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact e
    | succ j =>
      have he : a = (b + q * j) + q := by rw [Nat.add_assoc, ← Nat.mul_succ]; exact e
      exact False.elim (Nat.not_le_of_lt ha (he ▸ Nat.le_add_left q (b + q * j)))
  | succ i ih =>
    cases j with
    | zero =>
      have he : b = (a + q * i) + q := by rw [Nat.add_assoc, ← Nat.mul_succ]; exact e.symm
      exact False.elim (Nat.not_le_of_lt hb (he ▸ Nat.le_add_left q (a + q * i)))
    | succ j =>
      rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc] at e
      have canc : ∀ u v : Nat, u + q = v + q → u = v := by
        intro u v huv; rw [Nat.add_comm u q, Nat.add_comm v q] at huv
        exact Nat.le_antisymm (le_cancel_h (Nat.le_of_eq huv)) (le_cancel_h (Nat.le_of_eq huv.symm))
      exact ih j (canc _ _ e)

private theorem res_dist_lb {a q r x : Nat} (ha : 0 < a) (hlo : a ≤ r) (hhi : a + r ≤ q)
    (hs : SignedRes q r x) : a ≤ x := by
  cases Nat.lt_or_ge x a with
  | inr hge => exact hge
  | inl hlt =>
    have xlo := Nat.lt_of_lt_of_le hlt hlo
    have rlo := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left ha) hhi
    cases hs with
    | inl h1 => exact False.elim (Nat.ne_of_lt xlo (same_small_h (Nat.lt_trans xlo rlo) rlo h1))
    | inr h2 =>
      have h0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le r) rlo
      have hk := same_small_h (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt r) hhi) h0 h2
      have hpos : 0 < x + r := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha hlo) (Nat.le_add_left r x)
      exact False.elim (Nat.ne_of_lt hpos hk.symm)

/-- Parametric 1D marginal surjection with simultaneous 2D joint-residue hole `(a, -a) mod q`. -/
theorem hexagonal_1d_marginals_with_2d_hole {q D a b c : Nat}
    (hq : q = (b + c) + (b + c) + 1)
    (hcov : (b + c) * (b + c) + b * b + c * c ≤ D + D)
    (ha : 0 < a) (hfit : a + (a + a) ≤ q)
    (hgap : D + D < a * a + a * a + (a + a) * (a + a)) :
    MarginalOnto q D ∧ (∀ r, r < q → ∃ x y z, SignedRes q r y ∧ HexDisk D x y z) ∧
      ¬ JointPairHit q D a := by
  have leftOnto : MarginalOnto q D := by
    intro r hr
    have hlow : ∃ x, x ≤ b + c ∧ SignedRes q r x := by
      cases Nat.lt_or_ge (b + c) r with
      | inr hle => exact ⟨r, hle, Or.inl ⟨0, 0, rfl⟩⟩
      | inl hgt =>
        obtain ⟨x, he⟩ := Nat.le.dest (Nat.le_of_lt hr)
        have hm : (b + c + 1) + x ≤ (b + c + 1) + (b + c) := by
          rw [Nat.add_right_comm (b + c) 1 (b + c), ← hq, ← he]
          exact Nat.add_le_add_right hgt x
        refine ⟨x, le_cancel_h hm, Or.inr ⟨0, 1, ?_⟩⟩
        rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add, Nat.add_comm x r, he]
    obtain ⟨x, hx, hsr⟩ := hlow
    have hsplit : ∃ y z, y ≤ b ∧ z ≤ c ∧ y + z = x := by
      cases Nat.lt_or_ge b x with
      | inr hl => exact ⟨x, 0, hl, Nat.zero_le c, rfl⟩
      | inl hg =>
        obtain ⟨z, he⟩ := Nat.le.dest (Nat.le_of_lt hg)
        rw [← he] at hx; exact ⟨b, z, Nat.le_refl b, le_cancel_h hx, he⟩
    obtain ⟨y, z, hy, hz, hyz⟩ := hsplit
    exact ⟨x, y, z, hsr, Or.inr (Or.inr hyz),
      Nat.le_trans (Nat.add_le_add (Nat.add_le_add (sq_mono_h hx) (sq_mono_h hy)) (sq_mono_h hz)) hcov⟩
  have rightOnto : ∀ r, r < q → ∃ x y z, SignedRes q r y ∧ HexDisk D x y z := by
    intro r hr
    obtain ⟨y, x, z, hsr, htri, hsmall⟩ := leftOnto r hr
    rw [Nat.add_comm (y * y) (x * x)] at hsmall
    have htri' : FlatTri x y z := by
      cases htri with
      | inl he => exact Or.inl ((Nat.add_comm x y).trans he)
      | inr hrest => exact Or.inr (Or.symm hrest)
    exact ⟨x, y, z, hsr, htri', hsmall⟩
  have noHit : ¬ JointPairHit q D a := by
    intro hhit
    obtain ⟨x, y, z, rx, ry, rz, htri, hle⟩ := hhit
    have haa : a ≤ a + a := Nat.le_add_right a a
    have hsm := Nat.le_trans (Nat.add_le_add_left haa a) hfit
    have hx := res_dist_lb ha (Nat.le_refl a) hsm rx
    have hy := res_dist_lb ha (Nat.le_refl a) hsm ry
    have hz := res_dist_lb ha haa hfit rz
    have hlb : a * a + a * a + (a + a) * (a + a) ≤ x * x + y * y + z * z := by
      cases htri with
      | inl he =>
        rw [← he]
        exact Nat.add_le_add (Nat.add_le_add (sq_mono_h hx) (sq_mono_h hy)) (sq_mono_h (Nat.add_le_add hx hy))
      | inr hrest =>
        cases hrest with
        | inl he =>
          rw [Nat.add_right_comm (x * x), ← he]
          exact Nat.add_le_add (Nat.add_le_add (sq_mono_h hx) (sq_mono_h hz)) (sq_mono_h (Nat.add_le_add hx hz))
        | inr he =>
          rw [Nat.add_assoc (x * x), Nat.add_comm (x * x), ← he]
          exact Nat.add_le_add (Nat.add_le_add (sq_mono_h hy) (sq_mono_h hz)) (sq_mono_h (Nat.add_le_add hy hz))
    exact Nat.not_le_of_lt hgap (Nat.le_trans hlb hle)
  exact ⟨leftOnto, rightOnto, noHit⟩

/-- Infinite parametric separation family `q = 12 t + 1` (for all `t >= 1`, covering `q = 13, 37, ...`):
    at `D = S(12 t + 1) = 27 t^2` and `a = 4 t`, both 1D marginals surject onto `Z / q Z`
    while the joint 2D residue `(4 t, -4 t) mod q` is strictly excluded (`54 t^2 < 96 t^2`). -/
theorem hexagonal_infinite_family_12t_plus_1 (r : Nat) :
    let t := r + 1
    let q := 12 * t + 1
    let D := 27 * (t * t)
    let a := 4 * t
    MarginalOnto q D ∧ (∀ u, u < q → ∃ x y z, SignedRes q u y ∧ HexDisk D x y z) ∧
      ¬ JointPairHit q D a := by
  intro t q D a
  have mul_distr_l : ∀ m x y : Nat, (x + y) * m = x * m + y * m := by
    intro m x y; rw [Nat.mul_comm (x + y) m, Nat.mul_add, Nat.mul_comm m x, Nat.mul_comm m y]
  have mul_t2 : ∀ k : Nat, (k * t) * (k * t) = (k * k) * (t * t) := by
    intro k
    have ass : ∀ u v w : Nat, (u * v) * w = u * (v * w) := by
      intro u v w; induction w with | zero => rfl | succ s ih => rw [Nat.mul_succ, Nat.mul_succ v, Nat.mul_add, ih]
    rw [← ass (k * t) k t, ass k t k, Nat.mul_comm t k, ← ass k k t, ass (k * k) t t]
  apply hexagonal_1d_marginals_with_2d_hole (b := 3 * t) (c := 3 * t)
  · have h1 : 3 * t + 3 * t = 6 * t := Eq.symm (mul_distr_l t 3 3)
    have h2 : 6 * t + 6 * t = 12 * t := Eq.symm (mul_distr_l t 6 6)
    dsimp [q]; rw [h1, h2]
  · have h1 : 3 * t + 3 * t = 6 * t := Eq.symm (mul_distr_l t 3 3)
    rw [h1, mul_t2 6, mul_t2 3]
    have h54 : 36 * (t * t) + 9 * (t * t) + 9 * (t * t) = 54 * (t * t) := by
      rw [← mul_distr_l (t * t) 36 9, ← mul_distr_l (t * t) 45 9]
    have hD2 : D + D = 54 * (t * t) := Eq.symm (mul_distr_l (t * t) 27 27)
    rw [h54, hD2]; exact Nat.le_refl _
  · exact Nat.mul_pos (Nat.succ_pos 3) (Nat.succ_pos r)
  · dsimp [a, q]
    have h4 : 4 * t + 4 * t = 8 * t := Eq.symm (mul_distr_l t 4 4)
    have h12 : 4 * t + 8 * t = 12 * t := Eq.symm (mul_distr_l t 4 8)
    rw [h4, h12]; exact Nat.le_succ (12 * t)
  · dsimp [a]
    have h4 : 4 * t + 4 * t = 8 * t := Eq.symm (mul_distr_l t 4 4)
    rw [h4, mul_t2 4, mul_t2 8]
    have h96 : 16 * (t * t) + 16 * (t * t) + 64 * (t * t) = (54 + 42) * (t * t) := by
      rw [← mul_distr_l (t * t) 16 16, ← mul_distr_l (t * t) 32 64]
    have hD2 : D + D = 54 * (t * t) := Eq.symm (mul_distr_l (t * t) 27 27)
    rw [h96, hD2, mul_distr_l (t * t) 54 42]
    have htpos : 0 < t * t := Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r)
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 41) htpos)

end PaperXX.EisensteinShadow
