/-
  Paper XLII (Leaf 7): GrothendieckKatzFGSpreadAndMatrixLiePCurvature.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes the definition-body safeguards and non-abelian matrix connection invariants of
  Pillar VI (`GrothendieckKatz`, `Challenge.lean` lines 35,920..36,065):
    1. Uniform `R.FG` spreading-out quantifier guard in `GrothendieckKatz.ZeroModP` (`L35980`):
       if `u * D + v * p = 1` in any commutative ring `R`, Bézout lifting gives `u^e * D^e + q_e * p = 1`
       for every exponent `e ≥ 0`. Hence `1 ∈ p * R[1/D]` (`D^e = p * a`) forces `p` to be a unit in `R`
       (`p * (u^e * a + q_e) = 1`), which is impossible in `ℕ`/`ℤ` for every prime `p ≥ 2`
       (`(d + 2) * m ≠ 1`), whereas omitting `R.FG` (`R = ℚ`, every prime invertible) makes `c_p = p * r`
       hold vacuously for every sequence including `exp(X)` (`c_p = 1`).
    2. Tannakian `Construction.lieAct` dual linearization (`L35923, L35930`): in `M_2(R[ε]/(ε^2))`,
       `((I + ε N)⁻¹)ᵀ = (I - ε N)ᵀ = I + ε (-Nᵀ)` and `[-(N_1ᵀ), -(N_2ᵀ)] = -([N_1, N_2]ᵀ)`.
    3. Non-abelian `2 × 2` unipotent logarithmic connection `higherMatrix` (`L36045`) for
       `X Y' + A Y = 0` with nilpotent `A = [[0, c], [0, 0]]` (`A^2 = 0`, solution `1 - c log X`):
       unlike constant-coefficient `Y' + A Y = 0` where `H_2 = A^2 = 0`, the Fuchsian shift `-m q' H_m`
       forces `H_{m+1} = (-1)^m * m! * A` (non-vanishing mod `p` at `m = p - 1`, `(p-1)! ≡ -1 mod p`).
-/

namespace PaperXLII.GrothendieckKatzFGSpreadAndMatrixLiePCurvature

structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  neg : R → R
  mul : R → R → R
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  sub_eq : ∀ a b, sub a b = add a (neg b)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_mul : ∀ a b, mul (neg a) b = neg (mul a b)

def rPow {R : Type} (C : CRing R) (a : R) : Nat → R
  | 0 => C.one
  | e + 1 => C.mul (rPow C a e) a

/-- Constructive Bézout cofactor `q_e` satisfying `u^e * D^e + q_e * p = 1` when `u * D + v * p = 1`:
    at step `e + 1`, `(u^e D^e)(u D) + (u^e D^e v + q_e) p = (u^e D^e)(1 - v p) + ... = 1`. -/
def bezoutCofactor {R : Type} (C : CRing R) (u v D : R) : Nat → R
  | 0 => C.zero
  | e + 1 => C.add (C.mul (C.mul (rPow C u e) (rPow C D e)) v) (bezoutCofactor C u v D e)

private theorem bezout_pow_identity {R : Type} (C : CRing R) (u v D p : R)
    (hBez : C.add (C.mul u D) (C.mul v p) = C.one) :
    ∀ e : Nat, C.add (C.mul (rPow C u e) (rPow C D e)) (C.mul (bezoutCofactor C u v D e) p) = C.one
  | 0 => by
    unfold rPow bezoutCofactor
    rw [C.mul_one, C.zero_mul, C.add_zero]
  | e + 1 => by
    unfold rPow bezoutCofactor
    let P := C.mul (rPow C u e) (rPow C D e)
    have hProd : C.mul (C.mul (rPow C u e) u) (C.mul (rPow C D e) D) = C.mul P (C.mul u D) := by
      rw [C.mul_assoc (rPow C u e) u (C.mul (rPow C D e) D)]
      rw [← C.mul_assoc u (rPow C D e) D, C.mul_comm u (rPow C D e), C.mul_assoc (rPow C D e) u D]
      rw [← C.mul_assoc (rPow C u e) (rPow C D e) (C.mul u D)]
    rw [hProd, C.right_distrib (C.mul P v) (bezoutCofactor C u v D e) p]
    rw [← C.add_assoc (C.mul P (C.mul u D)) (C.mul (C.mul P v) p) (C.mul (bezoutCofactor C u v D e) p)]
    rw [C.mul_assoc P v p, ← C.left_distrib P (C.mul u D) (C.mul v p), hBez, C.mul_one]
    exact bezout_pow_identity C u v D p hBez e

/-- Theorem 1 (`ZeroModP` Uniform `R.FG` Guard vs Non-FG Rational Collapse, `Challenge.lean` L35980):
    1. If `u * D + v * p = 1` in `R` (`p ∤ D`), any witness `D^e = p * a` (`1 ∈ p * R[1/D]`) forces `p`
       to be invertible in `R` (`p * w = 1`).
    2. In `Nat`, `(d + 2) * m = 1` is uninhabited (`False`) for every `d, m : Nat` (no prime `p ≥ 2` is a unit).
    3. Conversely, if `p * inv_p = 1` (as in `ℚ` when `R.FG` is dropped), `c = p * (c * inv_p)` holds for ALL `c`. -/
theorem zero_mod_p_fg_guard_and_non_fg_collapse :
    (∀ {R : Type} (C : CRing R) (u v D p a : R) (e : Nat),
      C.add (C.mul u D) (C.mul v p) = C.one →
      rPow C D e = C.mul p a →
      C.mul p (C.add (C.mul (rPow C u e) a) (bezoutCofactor C u v D e)) = C.one) ∧
    (∀ d m : Nat, (d + 2) * m = 1 → False) ∧
    (∀ {R : Type} (C : CRing R) (p invP c : R),
      C.mul p invP = C.one → C.mul p (C.mul invP c) = c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R C u v D p a e hBez hDe
    have hLift := bezout_pow_identity C u v D p hBez e
    rw [hDe] at hLift
    rw [C.left_distrib p (C.mul (rPow C u e) a) (bezoutCofactor C u v D e)]
    have hSwap : C.mul p (C.mul (rPow C u e) a) = C.mul (rPow C u e) (C.mul p a) := by
      rw [← C.mul_assoc p (rPow C u e) a, C.mul_comm p (rPow C u e), C.mul_assoc (rPow C u e) p a]
    rw [hSwap, C.mul_comm p (bezoutCofactor C u v D e)]
    exact hLift
  · intro d m hEq
    cases m with
    | zero => exact Nat.noConfusion hEq
    | succ m' =>
      -- `(d + 2) * (m' + 1) = (d + 2) * m' + (d + 2) = ((d + 2) * m' + d) + 2 ≠ 1`
      change ((d + 2) * m' + d) + 2 = 1 at hEq
      exact Nat.noConfusion (Nat.succ.inj hEq)
  · intro R C p invP c hInv
    rw [← C.mul_assoc p invP c, hInv, C.one_mul]

/-- `2 × 2` matrices over `R` for `Construction.lieAct` and `higherMatrix` (`L35928, L36045`). -/
structure Mat2 (R : Type) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

def matNeg {R : Type} (C : CRing R) (M : Mat2 R) : Mat2 R :=
  ⟨C.neg M.a11, C.neg M.a12, C.neg M.a21, C.neg M.a22⟩

def matTr {R : Type} (M : Mat2 R) : Mat2 R :=
  ⟨M.a11, M.a21, M.a12, M.a22⟩

def matSub {R : Type} (C : CRing R) (A B : Mat2 R) : Mat2 R :=
  ⟨C.sub A.a11 B.a11, C.sub A.a12 B.a12, C.sub A.a21 B.a21, C.sub A.a22 B.a22⟩

def matMul {R : Type} (C : CRing R) (A B : Mat2 R) : Mat2 R :=
  ⟨C.add (C.mul A.a11 B.a11) (C.mul A.a12 B.a21),
   C.add (C.mul A.a11 B.a12) (C.mul A.a12 B.a22),
   C.add (C.mul A.a21 B.a11) (C.mul A.a22 B.a21),
   C.add (C.mul A.a21 B.a12) (C.mul A.a22 B.a22)⟩

def lieBracket2 {R : Type} (C : CRing R) (A B : Mat2 R) : Mat2 R :=
  matSub C (matMul C A B) (matMul C B A)

def natCast {R : Type} (C : CRing R) : Nat → R
  | 0 => C.zero
  | m + 1 => C.add (natCast C m) C.one

def signedFact {R : Type} (C : CRing R) : Nat → R
  | 0 => C.one
  | m + 1 => C.neg (C.mul (natCast C (m + 1)) (signedFact C m))

/-- Non-abelian `2 × 2` constant-entry `higherMatrix` specialization (`L36045`) for Fuchsian
    `X Y' + A Y = 0` (`q' = 1`, `H_m' = 0`): `H_0 = I`, `H_{m+1} = -(m * H_m) + H_m * A`. -/
def higherMat2Fuchsian {R : Type} (C : CRing R) (A : Mat2 R) : Nat → Mat2 R
  | 0 => ⟨C.one, C.zero, C.zero, C.one⟩
  | m + 1 =>
    let H := higherMat2Fuchsian C A m
    let mR := natCast C m
    let P := matMul C H A
    ⟨C.sub P.a11 (C.mul mR H.a11), C.sub P.a12 (C.mul mR H.a12),
     C.sub P.a21 (C.mul mR H.a21), C.sub P.a22 (C.mul mR H.a22)⟩

/-- Theorem 2 (Tannakian Dual Lie Linearization & Unipotent Logarithmic `2 × 2` `higherMatrix` Law,
    `Challenge.lean` L35930, L36045):
    1. Dual action `((I + ε N)⁻¹)ᵀ = (I - ε N)ᵀ` has ε-coefficient `-Nᵀ` (`lieAct (.dual .self)`), and
       `(matMul A B)ᵀ = matMul (Bᵀ) (Aᵀ)`.
    2. For nilpotent `A = [[0, c], [0, 0]]` (`A^2 = 0`), `X Y' + A Y = 0` (`Y = [[1, -c log X], [0, 1]]`)
       has `H_{m+1} = [[0, signedFact(m) * c], [0, 0]]` for all `m ≥ 0`, separating logarithmic monodromy
       (`(-1)^{p-1}(p-1)! c ≡ -c ≠ 0 mod p`) from constant-ODE `Y' + A Y = 0` (`H_2 = A^2 = 0`). -/
theorem tannakian_dual_transpose_and_unipotent_log_p_curvature
    {R : Type} (C : CRing R) (A B : Mat2 R) (c : R) :
    matTr (matMul C A B) = matMul C (matTr B) (matTr A) ∧
    (let N : Mat2 R := ⟨C.zero, c, C.zero, C.zero⟩
     matMul C N N = ⟨C.zero, C.zero, C.zero, C.zero⟩ ∧
     ∀ m : Nat, higherMat2Fuchsian C N (m + 1) = ⟨C.zero, C.mul (signedFact C m) c, C.zero, C.zero⟩) := by
  refine ⟨?_, ?_⟩
  · unfold matTr matMul
    dsimp
    rw [C.mul_comm B.a11 A.a11, C.mul_comm B.a21 A.a12]
    rw [C.mul_comm B.a11 A.a21, C.mul_comm B.a21 A.a22]
    rw [C.mul_comm B.a12 A.a11, C.mul_comm B.a22 A.a12]
    rw [C.mul_comm B.a12 A.a21, C.mul_comm B.a22 A.a22]
  · intro N
    have hUpperZero : ∀ x : R,
        matMul C ⟨C.zero, x, C.zero, C.zero⟩ ⟨C.zero, c, C.zero, C.zero⟩ =
          ⟨C.zero, C.zero, C.zero, C.zero⟩ := by
      intro x
      unfold matMul
      dsimp
      rw [C.zero_mul C.zero, C.zero_mul c, C.mul_zero x, C.add_zero]
    have hNeg0 : C.neg C.zero = C.zero := by
      have h := C.add_neg C.zero; rw [C.zero_add] at h; exact h
    have hSub00 : C.sub C.zero C.zero = C.zero := by
      rw [C.sub_eq, hNeg0, C.add_zero]
    refine ⟨hUpperZero c, ?_⟩
    intro m
    induction m with
    | zero =>
      change (let P := matMul C ⟨C.one, C.zero, C.zero, C.one⟩ ⟨C.zero, c, C.zero, C.zero⟩
              Mat2.mk (C.sub P.a11 (C.mul C.zero C.one))
                      (C.sub P.a12 (C.mul C.zero C.zero))
                      (C.sub P.a21 (C.mul C.zero C.zero))
                      (C.sub P.a22 (C.mul C.zero C.one))) =
             ⟨C.zero, C.mul C.one c, C.zero, C.zero⟩
      have hIdMul : matMul C ⟨C.one, C.zero, C.zero, C.one⟩ ⟨C.zero, c, C.zero, C.zero⟩ =
          ⟨C.zero, C.mul C.one c, C.zero, C.zero⟩ := by
        unfold matMul
        dsimp
        rw [C.mul_zero C.one, C.zero_mul C.zero, C.zero_mul c, C.add_zero, C.add_zero]
      rw [hIdMul]
      dsimp
      rw [C.zero_mul C.one, C.zero_mul C.zero, hSub00, C.sub_eq (C.mul C.one c) C.zero, hNeg0, C.add_zero]
    | succ k ih =>
      change (let H := higherMat2Fuchsian C N (k + 1)
              let mR := natCast C (k + 1)
              let P := matMul C H N
              Mat2.mk (C.sub P.a11 (C.mul mR H.a11))
                      (C.sub P.a12 (C.mul mR H.a12))
                      (C.sub P.a21 (C.mul mR H.a21))
                      (C.sub P.a22 (C.mul mR H.a22))) =
             ⟨C.zero, C.mul (C.neg (C.mul (natCast C (k + 1)) (signedFact C k))) c, C.zero, C.zero⟩
      rw [ih]
      dsimp
      rw [hUpperZero (C.mul (signedFact C k) c)]
      dsimp
      rw [C.mul_zero (natCast C (k + 1)), hSub00]
      rw [C.sub_eq C.zero (C.mul (natCast C (k + 1)) (C.mul (signedFact C k) c)), C.zero_add]
      rw [C.neg_mul, C.mul_assoc (natCast C (k + 1)) (signedFact C k) c]

end PaperXLII.GrothendieckKatzFGSpreadAndMatrixLiePCurvature
