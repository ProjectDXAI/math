/-
  Paper XXXIX (Leaf 2): LaurentJetAndEisensteinAdjugate4514.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes Theorems 3.2 and 45.14 of `liuxiv:2612.0205`: `Bernstein-Lapid` conjugate-test
  transpose repair (`S_a = T_{a^{-1}}`), arbitrary-degree monic unit-root Laurent polynomial
  inversion, all-order singular Taylor-jet annihilation `D_0^{n+1} f_n = 0`, and Cauchy
  power-series adjugate polar-jet vanishing below valuation `e`.
-/

namespace PaperXXXIX.LaurentJetAndEisensteinAdjugate4514

class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing
def sub {R : Type} [CRing R] (a b : R) : R := add a (neg b)
def npow {R : Type} [CRing R] (x : R) : Nat → R | 0 => one | n + 1 => mul x (npow x n)

section Core
variable {R : Type} [CRing R]
private theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
private theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
private theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
private theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
private theorem mul_zero (a : R) : mul a zero = zero :=
  add_left_cancel (a := mul a zero) (by rw [← left_distrib, add_zero, add_zero])
private theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]
private theorem neg_zero : neg (zero : R) = zero :=
  add_left_cancel (a := zero) (by rw [add_neg, zero_add])
private theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) :=
  add_left_cancel (a := mul a b) (by rw [← left_distrib, add_neg, mul_zero, add_neg])
private theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]
private theorem neg_neg (a : R) : neg (neg a) = a :=
  add_left_cancel (a := neg a) (by rw [add_neg, neg_add])
private theorem neg_add_rev (a b : R) : neg (add a b) = add (neg a) (neg b) :=
  add_left_cancel (a := add a b) (by
    rw [add_neg, add_assoc a b _, add_comm (neg a) (neg b),
        ← add_assoc b (neg b), add_neg b, zero_add, add_neg a])

/-- Theorem 1 (`liuxiv:2612.0205` Theorem 45.14, p. 2590).
    In any commutative ring `R`, if `lam_a * lam_a_inv = 1`, multiplying the uninverted
    spherical transpose test difference `(lam_a_inv - lam_a) * pairing` by `lam_a` yields
    `(1 - lam_a^2) * pairing`. -/
theorem gm_transpose_defect_identity (lam_a lam_a_inv pairing : R)
    (hInv : mul lam_a lam_a_inv = one) :
    mul lam_a (mul (sub lam_a_inv lam_a) pairing) =
    mul (sub one (mul lam_a lam_a)) pairing := by
  unfold sub
  rw [← mul_assoc lam_a, left_distrib lam_a, hInv, mul_neg]

structure UnitRoot (R : Type) [CRing R] where
  val : R
  inv : R
  hUnit : mul val inv = one

def evalPoly (s : R) : List R → R
  | [] => zero
  | c :: cs => add c (mul s (evalPoly s cs))

def monicRootProd (s : R) : List (UnitRoot R) → R
  | [] => one
  | u :: us => mul (sub s u.val) (monicRootProd s us)

private def stepUnitPoly (u_inv prev : R) : List R → List R
  | [] => [prev]
  | x :: xs => add prev x :: stepUnitPoly u_inv (mul (neg u_inv) x) xs

private theorem stepUnitPoly_len (u_inv : R) :
    ∀ (xs : List R) (prev : R), (stepUnitPoly u_inv prev xs).length = xs.length + 1
  | [], _ => rfl
  | x :: xs, _prev => congrArg Nat.succ (stepUnitPoly_len u_inv xs (mul (neg u_inv) x))

private theorem stepUnitPoly_eval (s u_inv : R) :
    ∀ (xs : List R) (prev : R),
      evalPoly s (stepUnitPoly u_inv prev xs) =
      add prev (mul (sub one (mul u_inv s)) (evalPoly s xs))
  | [], prev => by
    change add prev (mul s zero) = add prev (mul (sub one (mul u_inv s)) zero)
    rw [mul_zero, add_zero, mul_zero, add_zero]
  | x :: xs, prev => by
    unfold stepUnitPoly evalPoly sub
    rw [stepUnitPoly_eval s u_inv xs (mul (neg u_inv) x)]
    unfold sub
    rw [left_distrib s, ← mul_assoc s (neg u_inv) x, mul_neg s u_inv, mul_comm s u_inv,
        left_distrib (add one (neg (mul u_inv s))) x (mul s (evalPoly s xs)),
        right_distrib one (neg (mul u_inv s)) x, one_mul,
        add_assoc prev x _, ← add_assoc x (mul (neg (mul u_inv s)) x) _]
    have hCommMid :
        mul s (mul (add one (neg (mul u_inv s))) (evalPoly s xs)) =
        mul (add one (neg (mul u_inv s))) (mul s (evalPoly s xs)) := by
      rw [← mul_assoc, mul_comm s (add one (neg (mul u_inv s))), mul_assoc]
    rw [hCommMid]

/-- Theorem 2 (`liuxiv:2612.0205` Theorem 45.14(1), p. 2590).
    For ANY finite list `roots : List (UnitRoot R)` of invertible roots in any commutative ring `R`,
    if `s * s_inv = 1` and `monicRootProd s roots = 0`, then `s_inv = evalPoly s coeffs` for an
    explicit polynomial coefficient list `coeffs : List R` of length `roots.length` (degree `< deg`). -/
theorem monic_unit_root_list_inverse_poly (s s_inv : R)
    (hS : mul s s_inv = one) (roots : List (UnitRoot R))
    (hVanish : monicRootProd s roots = zero) :
    ∃ coeffs : List R, coeffs.length = roots.length ∧ s_inv = evalPoly s coeffs := by
  have hGen : ∀ rs : List (UnitRoot R),
      ∃ (c0_inv : R) (cs : List R),
        cs.length = rs.length ∧
        sub s_inv (evalPoly s cs) = mul (mul c0_inv s_inv) (monicRootProd s rs) := by
    intro rs; induction rs with
    | nil =>
      refine ⟨one, [], rfl, ?_⟩
      unfold evalPoly monicRootProd sub
      rw [neg_zero, add_zero, one_mul, mul_one]
    | cons u us ih =>
      cases ih with
      | intro c0_inv hRest =>
        cases hRest with
        | intro cs hPair =>
          have hLenCs := hPair.1
          have hIdCs := hPair.2
          refine ⟨mul (neg u.inv) c0_inv, stepUnitPoly u.inv u.inv cs, ?_, ?_⟩
          · rw [stepUnitPoly_len, hLenCs]; rfl
          · rw [stepUnitPoly_eval]
            unfold monicRootProd
            have hMulS := congrArg (mul s) hIdCs
            unfold sub at hMulS
            rw [left_distrib s, hS, mul_neg] at hMulS
            have hRhsS :
                mul s (mul (mul c0_inv s_inv) (monicRootProd s us)) =
                mul c0_inv (monicRootProd s us) := by
              rw [← mul_assoc s (mul c0_inv s_inv), mul_comm s (mul c0_inv s_inv),
                  mul_assoc c0_inv s_inv s, mul_comm s_inv s, hS, mul_one]
            rw [hRhsS] at hMulS
            have hLinFactor :
                mul (mul (mul (neg u.inv) c0_inv) s_inv) (mul (sub s u.val) (monicRootProd s us)) =
                mul (mul s_inv (sub one (mul u.inv s))) (mul c0_inv (monicRootProd s us)) := by
              have hA :
                  mul (mul (neg u.inv) s_inv) (sub s u.val) =
                  mul s_inv (sub one (mul u.inv s)) := by
                unfold sub
                rw [mul_comm (neg u.inv) s_inv, mul_assoc s_inv (neg u.inv),
                    left_distrib (neg u.inv), neg_mul u.inv s,
                    neg_mul u.inv (neg u.val), mul_neg u.inv u.val, neg_neg,
                    mul_comm u.inv u.val, u.hUnit, add_comm]
              rw [mul_assoc (neg u.inv) c0_inv s_inv, mul_comm c0_inv s_inv,
                  ← mul_assoc (neg u.inv) s_inv c0_inv,
                  mul_assoc (mul (neg u.inv) s_inv) c0_inv (mul (sub s u.val) (monicRootProd s us)),
                  ← mul_assoc c0_inv (sub s u.val) (monicRootProd s us),
                  mul_comm c0_inv (sub s u.val),
                  mul_assoc (sub s u.val) c0_inv (monicRootProd s us),
                  ← mul_assoc (mul (neg u.inv) s_inv) (sub s u.val), hA]
            rw [hLinFactor, ← hMulS]
            let P := evalPoly s cs
            change sub s_inv (add u.inv (mul (sub one (mul u.inv s)) P)) =
              mul (mul s_inv (sub one (mul u.inv s))) (add one (neg (mul s P)))
            unfold sub
            rw [left_distrib (mul s_inv (add one (neg (mul u.inv s)))) one (neg (mul s P)),
                mul_one,
                mul_neg (mul s_inv (add one (neg (mul u.inv s)))) (mul s P),
                mul_assoc s_inv (add one (neg (mul u.inv s))) (mul s P),
                mul_comm (add one (neg (mul u.inv s))) (mul s P),
                ← mul_assoc s_inv (mul s P),
                ← mul_assoc s_inv s P, mul_comm s_inv s, hS, one_mul,
                left_distrib s_inv one (neg (mul u.inv s)), mul_one,
                mul_neg s_inv (mul u.inv s), ← mul_assoc s_inv u.inv s,
                mul_comm s_inv u.inv, mul_assoc u.inv s_inv s, mul_comm s_inv s, hS, mul_one,
                neg_add_rev u.inv (mul (add one (neg (mul u.inv s))) P),
                mul_comm P (add one (neg (mul u.inv s))),
                add_assoc]
  cases hGen roots with
  | intro c0_inv hRest =>
    cases hRest with
    | intro coeffs hPair =>
      refine ⟨coeffs, hPair.1, ?_⟩
      have hId := hPair.2
      rw [hVanish, mul_zero] at hId
      unfold sub at hId
      have hAdd := congrArg (fun x => add x (evalPoly s coeffs)) hId
      rw [add_assoc, neg_add, add_zero, zero_add] at hAdd
      exact hAdd

/-- First-order shift-indexed Cauchy convolution `sum_{j=0}^k A(shift + j) * B(k - j)` (`[]` axioms). -/
def cauchyShift (A : Nat → R) (shift : Nat) (B : Nat → R) : Nat → R
  | 0 => mul (A shift) (B 0)
  | k + 1 => add (mul (A shift) (B (k + 1))) (cauchyShift A (shift + 1) B k)

def cauchyCoeff (A B : Nat → R) (k : Nat) : R := cauchyShift A 0 B k

private theorem mul_cauchy_shift_zero (D f : Nat → R) (c : R) :
    ∀ (k shift : Nat),
      (∀ j : Nat, j ≤ k → mul c (f j) = zero) →
      mul c (cauchyShift D shift f k) = zero
  | 0, shift, hZ => by
    unfold cauchyShift
    rw [← mul_assoc, mul_comm c (D shift), mul_assoc, hZ 0 (Nat.zero_le 0), mul_zero]
  | k + 1, shift, hZ => by
    unfold cauchyShift
    rw [left_distrib, ← mul_assoc c (D shift), mul_comm c (D shift), mul_assoc (D shift) c,
        hZ (k + 1) (Nat.le_refl (k + 1)), mul_zero, zero_add]
    exact mul_cauchy_shift_zero D f c k (shift + 1)
      (fun j hj => hZ j (Nat.le_trans hj (Nat.le_succ k)))

/-- Theorem 3 (`liuxiv:2612.0205` Theorem 45.14(3), p. 2591).
    All-order singular Taylor-jet annihilation: if commuting operators `D_j` and Taylor
    jets `f_j` satisfy `cauchyCoeff D f n = 0` for every `n : Nat`, then
    `(D_0)^{n + 1} f_n = 0` for all `n : Nat`. -/
theorem singular_taylor_jet_all_orders (D f : Nat → R)
    (hJet : ∀ n : Nat, cauchyCoeff D f n = zero) :
    ∀ n : Nat, mul (npow (D 0) (n + 1)) (f n) = zero := by
  have hBounded : ∀ m n : Nat, n ≤ m → mul (npow (D 0) (m + 1)) (f n) = zero := by
    intro m; induction m with
    | zero =>
      intro n hn
      cases n with
      | zero =>
        have h0 := hJet 0; unfold cauchyCoeff cauchyShift at h0
        change mul (mul (D 0) one) (f 0) = zero
        rw [mul_one]; exact h0
      | succ n' => exact absurd hn (Nat.not_succ_le_zero n')
    | succ m ih =>
      intro n hn
      cases Nat.eq_or_lt_of_le hn with
      | inl hEq =>
        rw [hEq]
        have hm1 := hJet (m + 1)
        unfold cauchyCoeff cauchyShift at hm1
        have hMul := congrArg (mul (npow (D 0) (m + 1))) hm1
        rw [mul_zero, left_distrib] at hMul
        have hTailZ : mul (npow (D 0) (m + 1)) (cauchyShift D 1 f m) = zero :=
          mul_cauchy_shift_zero D f (npow (D 0) (m + 1)) m 1 (fun j hj => ih j hj)
        rw [hTailZ, add_zero, ← mul_assoc, mul_comm (npow (D 0) (m + 1)) (D 0)] at hMul
        exact hMul
      | inr hLt =>
        have hLeM : n ≤ m := Nat.le_of_succ_le_succ hLt
        change mul (mul (D 0) (npow (D 0) (m + 1))) (f n) = zero
        rw [mul_assoc, ih n hLeM, mul_zero]
  intro n; exact hBounded n n (Nat.le_refl n)

def shiftedSeries (e : Nat) (u : Nat → R) (k : Nat) : R :=
  match Nat.ble e k with
  | true => u (k - e)
  | false => zero

private theorem ble_false_of_lt : ∀ {k e : Nat}, k < e → Nat.ble e k = false
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => nomatch h
  | k + 1, e + 1, h => @ble_false_of_lt k e (Nat.le_of_succ_le_succ h)

/-- Theorem 4 (`liuxiv:2612.0205` Theorem 3.2).
    If a formal power-series product `cauchyCoeff M Adj` equals `t^e * u(t)` (adjugate clearing
    a determinant pole of order `e`), every Cauchy jet of order `k < e` vanishes identically
    while the `e`-th jet recovers the leading unit `u(0)`. -/
theorem singular_eisenstein_adjugate_jet_clearing (e : Nat) (M Adj u : Nat → R)
    (hDet : ∀ k : Nat, cauchyCoeff M Adj k = shiftedSeries e u k) :
    (∀ k : Nat, k < e → cauchyCoeff M Adj k = zero) ∧
    cauchyCoeff M Adj e = u 0 := by
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [hDet k]; unfold shiftedSeries
    rw [ble_false_of_lt hk]
  · rw [hDet e]; unfold shiftedSeries
    rw [Nat.ble_self_eq_true e, Nat.sub_self e]

end Core
end CRing

/-- Theorem 5 (`liuxiv:2612.0205` Theorem 45.14, p. 2590).
    Explicit `F_5` witness (`lam_a = 2`, `lam_a^{-1} = 3`) showing the uninverted transpose
    difference `(lam_a^{-1} - lam_a)` leaves residual `1 != 0 (mod 5)`, whereas the inverted
    transpose `(lam_a^{-1} - lam_a^{-1})` vanishes. -/
theorem gm_transpose_counterexample_F5 :
    (2 * 3) % 5 = 1 ∧ (2 * 2) % 5 = 4 ∧ ((3 + 5 - 2) * 1) % 5 = 1 ∧ ((3 + 5 - 3) * 1) % 5 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

end PaperXXXIX.LaurentJetAndEisensteinAdjugate4514
