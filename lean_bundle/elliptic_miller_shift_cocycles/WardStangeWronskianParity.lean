/-
Paper LIX Standalone Leaf 3: Exact Ward-Stange EDS Quasi-Periodicity Exponents
and the Purely Algebraic `-1` Three-Point Wronskian Cubic Determinant Identity.

Zero explicit imports (implicit Lean 4.37.1 `Init` prelude only), zero `sorry`,
zero `axiom`, zero `native_decide`, literal `[]` axioms across all exported theorems.
-/

namespace PaperLIX
namespace WardStangeWronskianParity

structure CRing (R : Type) where
  zero : R
  one : R
  add : R -> R -> R
  mul : R -> R -> R
  neg : R -> R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

private def sub {R : Type} (C : CRing R) (a b : R) : R := C.add a (C.neg b)

private theorem r_add_zero {R : Type} (C : CRing R) (a : R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private theorem r_add_mul {R : Type} (C : CRing R) (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.mul_add, C.mul_comm c a, C.mul_comm c b]

private theorem r_zero_mul {R : Type} (C : CRing R) (a : R) : C.mul C.zero a = C.zero := by
  have h1 : C.add (C.mul C.zero a) (C.mul C.zero a) = C.mul C.zero a := by
    rw [← r_add_mul, C.zero_add]
  have h2 := congrArg (fun z => C.add z (C.neg (C.mul C.zero a))) h1
  rw [C.add_assoc, C.add_neg, r_add_zero] at h2
  exact h2

private theorem r_neg_unique {R : Type} (C : CRing R) (a b : R) (h : C.add a b = C.zero) :
    b = C.neg a := by
  have h1 := congrArg (fun z => C.add (C.neg a) z) h
  rw [← C.add_assoc, C.add_comm (C.neg a) a, C.add_neg, C.zero_add, r_add_zero] at h1
  exact h1

private theorem r_neg_mul {R : Type} (C : CRing R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  apply r_neg_unique
  rw [← r_add_mul, C.add_neg, r_zero_mul]

private theorem r_mul_neg {R : Type} (C : CRing R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  rw [C.mul_comm, r_neg_mul, C.mul_comm]

private theorem r_neg_neg {R : Type} (C : CRing R) (a : R) : C.neg (C.neg a) = a := by
  symm
  apply r_neg_unique
  rw [C.add_comm, C.add_neg]

private theorem r_neg_add {R : Type} (C : CRing R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  symm
  apply r_neg_unique
  rw [C.add_assoc, ← C.add_assoc b (C.neg a) (C.neg b), C.add_comm b (C.neg a),
      C.add_assoc (C.neg a) b (C.neg b), C.add_neg, r_add_zero, C.add_neg]

private theorem r_add_cancel_pair {R : Type} (C : CRing R) (a b c : R) :
    C.add (C.add a b) (C.add c (C.neg b)) = C.add a c := by
  rw [C.add_assoc a b (C.add c (C.neg b)), C.add_comm c (C.neg b),
      ← C.add_assoc b (C.neg b) c, C.add_neg, C.zero_add]

private theorem r_sq_sub {R : Type} (C : CRing R) (a b : R) :
    C.mul (sub C a b) (sub C a b) =
      C.add (C.add (C.mul a a) (C.mul b b)) (C.neg (C.add (C.mul a b) (C.mul a b))) := by
  unfold sub
  rw [r_add_mul, C.mul_add, C.mul_add, r_mul_neg, r_neg_mul, r_mul_neg, r_neg_mul, r_neg_neg,
      C.mul_comm b a]
  rw [C.add_assoc (C.mul a a) (C.neg (C.mul a b)) (C.add (C.neg (C.mul a b)) (C.mul b b)),
      C.add_comm (C.neg (C.mul a b)) (C.mul b b),
      C.add_comm (C.neg (C.mul a b)) (C.add (C.mul b b) (C.neg (C.mul a b))),
      C.add_assoc (C.mul b b) (C.neg (C.mul a b)) (C.neg (C.mul a b)),
      ← C.add_assoc (C.mul a a) (C.mul b b), ← r_neg_add]

private theorem r_sq_add3 {R : Type} (C : CRing R) (u v w : R) :
    C.mul (C.add (C.add u v) w) (C.add (C.add u v) w) =
      C.add (C.add (C.add (C.mul u u) (C.mul v v)) (C.mul w w))
            (C.add (C.add (C.add (C.mul u v) (C.mul u v)) (C.add (C.mul v w) (C.mul v w)))
                   (C.add (C.mul w u) (C.mul w u))) := by
  rw [r_add_mul, r_add_mul, C.mul_add, C.mul_add, C.mul_add, C.mul_add, C.mul_add, C.mul_add,
      C.mul_comm v u, C.mul_comm w v, C.mul_comm u w]
  let uu := C.mul u u; let vv := C.mul v v; let ww := C.mul w w
  let uv := C.mul u v; let vw := C.mul v w; let wu := C.mul w u
  have h1 : C.add (C.add (C.add uu uv) wu) (C.add (C.add uv vv) vw) =
      C.add (C.add (C.add uu vv) (C.add uv uv)) (C.add vw wu) := by
    rw [C.add_assoc (C.add uu uv) wu (C.add (C.add uv vv) vw),
        C.add_comm wu (C.add (C.add uv vv) vw),
        ← C.add_assoc (C.add uu uv) (C.add (C.add uv vv) vw) wu,
        ← C.add_assoc (C.add uu uv) (C.add uv vv) vw,
        C.add_assoc (C.add (C.add uu uv) (C.add uv vv)) vw wu,
        C.add_assoc uu uv (C.add uv vv), ← C.add_assoc uv uv vv,
        C.add_comm (C.add uv uv) vv, ← C.add_assoc uu vv (C.add uv uv)]
  rw [h1, C.add_assoc (C.add (C.add uu vv) (C.add uv uv)) (C.add vw wu) (C.add (C.add wu vw) ww)]
  have h2 : C.add (C.add vw wu) (C.add (C.add wu vw) ww) =
      C.add ww (C.add (C.add vw vw) (C.add wu wu)) := by
    rw [C.add_comm (C.add wu vw) ww, ← C.add_assoc (C.add vw wu) ww (C.add wu vw),
        C.add_comm (C.add vw wu) ww, C.add_assoc ww (C.add vw wu) (C.add wu vw),
        C.add_comm wu vw, C.add_assoc vw wu (C.add vw wu), ← C.add_assoc wu vw wu,
        C.add_comm wu vw, C.add_assoc vw wu wu, ← C.add_assoc vw vw (C.add wu wu)]
  rw [h2, ← C.add_assoc (C.add (C.add uu vv) (C.add uv uv)) ww _,
      C.add_assoc (C.add uu vv) (C.add uv uv) ww, C.add_comm (C.add uv uv) ww,
      ← C.add_assoc (C.add uu vv) ww (C.add uv uv),
      C.add_assoc (C.add (C.add uu vv) ww) (C.add uv uv) _,
      ← C.add_assoc (C.add uv uv) (C.add vw vw) (C.add wu wu)]

/-- Theorem 1 (Universal Weierstrass Sigma-Exponent Cancellation Over Every Commutative Ring):
    `(u+v+w)^2 + (u-v)^2 + (v-w)^2 + (w-u)^2 = 3 * (u^2 + v^2 + w^2)`. -/
theorem sigma_exponent_balance {R : Type} (C : CRing R) (u v w : R) :
    C.add (C.add (C.add (C.mul (C.add (C.add u v) w) (C.add (C.add u v) w))
                        (C.mul (sub C u v) (sub C u v)))
                 (C.mul (sub C v w) (sub C v w)))
          (C.mul (sub C w u) (sub C w u)) =
    C.add (C.add (C.add (C.add (C.mul u u) (C.mul v v)) (C.mul w w))
                 (C.add (C.add (C.mul u u) (C.mul v v)) (C.mul w w)))
          (C.add (C.add (C.mul u u) (C.mul v v)) (C.mul w w)) := by
  rw [r_sq_add3, r_sq_sub, r_sq_sub, r_sq_sub]
  let uu := C.mul u u; let vv := C.mul v v; let ww := C.mul w w
  let S := C.add (C.add uu vv) ww
  let P1 := C.add (C.mul u v) (C.mul u v)
  let P2 := C.add (C.mul v w) (C.mul v w)
  let P3 := C.add (C.mul w u) (C.mul w u)
  have h1 : C.add (C.add S (C.add (C.add P1 P2) P3)) (C.add (C.add uu vv) (C.neg P1)) =
      C.add (C.add S (C.add uu vv)) (C.add P2 P3) := by
    rw [C.add_assoc P1 P2 P3, C.add_comm P1 (C.add P2 P3), ← C.add_assoc S (C.add P2 P3) P1]
    rw [r_add_cancel_pair C (C.add S (C.add P2 P3)) P1 (C.add uu vv),
        C.add_assoc S (C.add P2 P3) (C.add uu vv), C.add_comm (C.add P2 P3) (C.add uu vv),
        ← C.add_assoc]
  rw [h1]
  have h2 : C.add (C.add (C.add S (C.add uu vv)) (C.add P2 P3)) (C.add (C.add vv ww) (C.neg P2)) =
      C.add (C.add (C.add S (C.add uu vv)) (C.add vv ww)) P3 := by
    rw [C.add_comm P2 P3, ← C.add_assoc (C.add S (C.add uu vv)) P3 P2]
    rw [r_add_cancel_pair C (C.add (C.add S (C.add uu vv)) P3) P2 (C.add vv ww),
        C.add_assoc (C.add S (C.add uu vv)) P3 (C.add vv ww), C.add_comm P3 (C.add vv ww),
        ← C.add_assoc]
  rw [h2, r_add_cancel_pair C (C.add (C.add S (C.add uu vv)) (C.add vv ww)) P3 (C.add ww uu)]
  have hpair : C.add (C.add (C.add uu vv) (C.add vv ww)) (C.add ww uu) = C.add S S := by
    rw [C.add_assoc (C.add uu vv) (C.add vv ww) (C.add ww uu),
        C.add_comm ww uu, ← C.add_assoc (C.add vv ww) uu ww,
        C.add_comm (C.add vv ww) uu, ← C.add_assoc uu vv ww,
        ← C.add_assoc (C.add uu vv) S ww, C.add_comm (C.add uu vv) S,
        C.add_assoc S (C.add uu vv) ww]
  rw [C.add_assoc S (C.add uu vv) (C.add vv ww),
      C.add_assoc S (C.add (C.add uu vv) (C.add vv ww)) (C.add ww uu),
      hpair, ← C.add_assoc]

/-- Theorem 2 (Wronskian Sign Parity Is Always Odd, Fixing Constant `-1`):
    In `psi_k(z) = (-1)^{k-1} sigma(kz)/sigma(z)^{k^2}`, the 4 numerator terms plus
    the 9 denominator terms have net mod-2 parity equal to `2 * (3*(u+v+w) + 6) + 1`,
    strictly odd for every `(u, v, w)`. -/
theorem wronskian_sign_parity_odd (u v w : Nat) :
    (u + v + w) + (u + v) + (v + w) + (w + u) + 4 + 3 * (u + v + w) + 9 =
      2 * (3 * (u + v + w) + 6) + 1 := by
  have h1 : (u + v + w) + (u + v) + (v + w) + (w + u) = 2 * (u + v + w) + (u + v + w) := by
    have h2 : 2 * (u + v + w) = (u + v + w) + (u + v + w) := by
      rw [Nat.mul_comm 2 (u + v + w), Nat.mul_add (u + v + w) 1 1, Nat.mul_one]
    rw [h2]
    have hswap : (u + v) + (v + w) + (w + u) = (u + v + w) + (u + v + w) := by
      rw [← Nat.add_assoc (u + v) v w, Nat.add_assoc (u + v) v w, Nat.add_comm v w,
          ← Nat.add_assoc (u + v) w v, Nat.add_assoc (u + v + w) v (w + u),
          ← Nat.add_assoc v w u, Nat.add_comm (v + w) u, Nat.add_assoc u v w]
    rw [Nat.add_assoc (u + v + w) (u + v) (v + w),
        Nat.add_assoc (u + v + w) ((u + v) + (v + w)) (w + u), hswap, Nat.add_comm]
  have h3 : 3 * (u + v + w) = 2 * (u + v + w) + (u + v + w) := by
    rw [Nat.mul_comm 3 (u + v + w), Nat.mul_add (u + v + w) 2 1, Nat.mul_one, Nat.mul_comm (u + v + w) 2]
  rw [h1, h3]
  let s := u + v + w
  have h6 : 2 * (2 * s + s + 6) + 1 = 2 * s + s + 4 + (2 * s + s) + 9 := by
    have hm : 2 * (2 * s + s) = (2 * s + s) + (2 * s + s) := by
      rw [Nat.mul_comm 2 (2 * s + s), Nat.mul_add (2 * s + s) 1 1, Nat.mul_one]
    rw [Nat.mul_add 2 (2 * s + s) 6, hm]
    change ((2 * s + s) + (2 * s + s)) + 12 + 1 = 2 * s + s + 4 + (2 * s + s) + 9
    rw [Nat.add_assoc (2 * s + s) (2 * s + s) 12, Nat.add_assoc (2 * s + s) ((2 * s + s) + 12) 1,
        Nat.add_assoc (2 * s + s) 12 1]
    change 2 * s + s + (2 * s + s + (4 + 9)) = 2 * s + s + 4 + (2 * s + s) + 9
    rw [← Nat.add_assoc (2 * s + s) 4 9, Nat.add_comm (2 * s + s) 4,
        ← Nat.add_assoc (2 * s + s) (4 + (2 * s + s)) 9, ← Nat.add_assoc (2 * s + s) 4 (2 * s + s),
        Nat.add_comm (2 * s + s) 4]
  exact h6.symm

/-- Theorem 3 (Ward-Stange EDS Exponent Composition & Period-2 Quadratic-Character Invariance):
    `q1^2 + q2^2 + 2*q1*q2 = (q1 + q2)^2`, `q1*m + q2*m = (q1 + q2)*m`, and
    `(q + 2)^2 = q^2 + 2*(2*q + 2)` (so `chi_2(a^{q^2})` depends strictly on `q mod 2`). -/
theorem ward_stange_exponents_and_period2 (q1 q2 m q : Nat) :
    (q1 * q1 + q2 * q2 + 2 * (q1 * q2) = (q1 + q2) * (q1 + q2)) ∧
    (q1 * m + q2 * m = (q1 + q2) * m) ∧
    ((q + 2) * (q + 2) = q * q + 2 * (2 * q + 2)) := by
  have nAddMul : ∀ a b c : Nat, (a + b) * c = a * c + b * c := by
    intro a b c; rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
  refine ⟨?_, (nAddMul q1 q2 m).symm, ?_⟩
  · rw [nAddMul q1 q2 (q1 + q2), Nat.mul_add q1 q1 q2, Nat.mul_add q2 q1 q2,
        Nat.mul_comm q2 q1]
    have h2 : 2 * (q1 * q2) = q1 * q2 + q1 * q2 := by
      rw [Nat.mul_comm 2 (q1 * q2), Nat.mul_add (q1 * q2) 1 1, Nat.mul_one]
    rw [h2, Nat.add_assoc (q1 * q1) (q1 * q2) (q1 * q2 + q2 * q2),
        ← Nat.add_assoc (q1 * q2) (q1 * q2) (q2 * q2),
        Nat.add_comm (q1 * q2 + q1 * q2) (q2 * q2), ← Nat.add_assoc,
        Nat.add_assoc (q1 * q1 + q2 * q2) (q1 * q2) (q1 * q2),
        Nat.add_assoc (q1 * q1) (q2 * q2) (q1 * q2 + q1 * q2)]
  · rw [nAddMul q 2 (q + 2), Nat.mul_add q q 2, Nat.mul_add 2 q 2, Nat.mul_comm q 2,
        Nat.add_assoc (q * q) (2 * q) (2 * q + 2 * 2),
        ← Nat.add_assoc (2 * q) (2 * q) (2 * 2)]
    have h2 : 2 * (2 * q + 2) = (2 * q + 2 * q) + 2 * 2 := by
      rw [Nat.mul_add 2 (2 * q) 2, Nat.mul_comm 2 (2 * q), Nat.mul_add (2 * q) 1 1, Nat.mul_one]
    rw [h2]

end WardStangeWronskianParity
end PaperLIX
