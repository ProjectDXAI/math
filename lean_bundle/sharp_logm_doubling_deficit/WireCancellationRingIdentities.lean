/-!
# Paper XIX (Leaf 2 of 7): Commutative-Ring Deep Wire-Cancellation and Square-Absorption Identities

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
`<= 250` active non-comment lines, literal empty axiom footprint `[]`.
Formalizes over an arbitrary commutative ring `CRing R` (instantiated by `K[X]`):
  1. Deep binomial cancellation `(W + A)(W + B) - (W + C)(W + D) = A*B - C*D` (`A + B = C + D`).
  2. Polarization identity `4*(A*B) = (A + B)^2 - (A - B)^2`.
  3. Difference-of-squares reduction `4*(A*B - C*D) = (C - D)^2 - (A - B)^2` (`A + B = C + D`).
  4. Weighted Lagrange square-absorption identity `(g1 + g2)(g1(U+M1)^2 + g2(U+M2)^2) = ...`.
-/

namespace PaperXIX.WireCancellationRing

/-- Minimal zero-import commutative ring structure. -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type} (r : CRing R)

def sub (a b : R) : R := r.add a (r.neg b)
def sq (a : R) : R := r.mul a a
def two (a : R) : R := r.add a a
def four (a : R) : R := r.add (r.add a a) (r.add a a)

private theorem zero_add (a : R) : r.add r.zero a = a := by
  rw [r.add_comm, r.add_zero]

private theorem neg_add_self (a : R) : r.add (r.neg a) a = r.zero := by
  rw [r.add_comm, r.add_neg]

private theorem add_mul (a b c : R) : r.mul (r.add a b) c = r.add (r.mul a c) (r.mul b c) := by
  rw [r.mul_comm, r.mul_add, r.mul_comm c a, r.mul_comm c b]

private theorem add_left_cancel {a b c : R} (h : r.add a b = r.add a c) : b = c :=
  calc b
    _ = r.add r.zero b := (r.zero_add b).symm
    _ = r.add (r.add (r.neg a) a) b := by rw [r.neg_add_self]
    _ = r.add (r.neg a) (r.add a b) := r.add_assoc _ _ _
    _ = r.add (r.neg a) (r.add a c) := by rw [h]
    _ = r.add (r.add (r.neg a) a) c := (r.add_assoc _ _ _).symm
    _ = r.add r.zero c := by rw [r.neg_add_self]
    _ = c := r.zero_add c

private theorem neg_unique {a b : R} (h : r.add a b = r.zero) : b = r.neg a :=
  r.add_left_cancel (Eq.trans h (r.add_neg a).symm)

private theorem neg_neg (a : R) : r.neg (r.neg a) = a :=
  (r.neg_unique (r.neg_add_self a)).symm

private theorem neg_add (a b : R) : r.neg (r.add a b) = r.add (r.neg a) (r.neg b) := by
  apply Eq.symm; apply r.neg_unique
  calc r.add (r.add a b) (r.add (r.neg a) (r.neg b))
    _ = r.add (r.add (r.add a b) (r.neg a)) (r.neg b) := (r.add_assoc _ _ _).symm
    _ = r.add (r.add (r.add b a) (r.neg a)) (r.neg b) := by rw [r.add_comm a b]
    _ = r.add (r.add b (r.add a (r.neg a))) (r.neg b) := by rw [r.add_assoc b a (r.neg a)]
    _ = r.zero := by rw [r.add_neg, r.add_zero, r.add_neg]

private theorem mul_zero (a : R) : r.mul a r.zero = r.zero := by
  apply r.add_left_cancel (a := r.mul a r.zero)
  rw [← r.mul_add, r.add_zero, r.add_zero]

private theorem mul_neg (a b : R) : r.mul a (r.neg b) = r.neg (r.mul a b) := by
  apply r.neg_unique
  rw [← r.mul_add, r.add_neg, r.mul_zero]

private theorem neg_mul (a b : R) : r.mul (r.neg a) b = r.neg (r.mul a b) := by
  rw [r.mul_comm, r.mul_neg, r.mul_comm]

private theorem neg_mul_neg (a b : R) : r.mul (r.neg a) (r.neg b) = r.mul a b := by
  rw [r.neg_mul, r.mul_neg, r.neg_neg]

private theorem sub_add_cancel_left (S X Y : R) :
    r.sub (r.add S X) (r.add S Y) = r.sub X Y := by
  unfold sub; rw [r.neg_add]
  calc r.add (r.add S X) (r.add (r.neg S) (r.neg Y))
    _ = r.add (r.add (r.add S X) (r.neg S)) (r.neg Y) := (r.add_assoc _ _ _).symm
    _ = r.add (r.add X (r.add S (r.neg S))) (r.neg Y) := by
        rw [r.add_comm S X, r.add_assoc X S (r.neg S)]
    _ = r.add X (r.neg Y) := by rw [r.add_neg, r.add_zero]

private theorem sq_add (A B : R) :
    r.sq (r.add A B) = r.add (r.add (r.sq A) (r.sq B)) (r.two (r.mul A B)) := by
  unfold sq two
  calc r.mul (r.add A B) (r.add A B)
    _ = r.add (r.mul (r.add A B) A) (r.mul (r.add A B) B) := r.mul_add _ _ _
    _ = r.add (r.add (r.mul A A) (r.mul A B)) (r.add (r.mul A B) (r.mul B B)) := by
        rw [r.add_mul, r.add_mul, r.mul_comm B A]
    _ = r.add (r.mul A A) (r.add (r.add (r.mul A B) (r.mul A B)) (r.mul B B)) := by
        rw [r.add_assoc, ← r.add_assoc (r.mul A B) (r.mul A B) (r.mul B B)]
    _ = r.add (r.add (r.mul A A) (r.mul B B)) (r.add (r.mul A B) (r.mul A B)) := by
        rw [r.add_comm (r.add (r.mul A B) (r.mul A B)) (r.mul B B), ← r.add_assoc]

private theorem sq_sub (A B : R) :
    r.sq (r.sub A B) = r.add (r.add (r.sq A) (r.sq B)) (r.neg (r.two (r.mul A B))) := by
  unfold sub; rw [r.sq_add A (r.neg B)]; unfold sq two
  rw [r.neg_mul_neg, r.mul_neg, ← r.neg_add]

private theorem add_four_swap (a b c d : R) :
    r.add (r.add a b) (r.add c d) = r.add (r.add a c) (r.add b d) :=
  calc r.add (r.add a b) (r.add c d)
    _ = r.add (r.add (r.add a b) c) d := (r.add_assoc _ _ _).symm
    _ = r.add (r.add a (r.add c b)) d := by rw [r.add_assoc a b c, r.add_comm b c]
    _ = r.add (r.add a c) (r.add b d) := by rw [← r.add_assoc a c b, r.add_assoc]

end CRing

/-- Deep wire-cancellation binomial identity: when `A + B = C + D`, both `W^2` and
    `(A + B)*W` cancel identically, leaving `(W + A)(W + B) - (W + C)(W + D) = A*B - C*D`. -/
theorem deep_cancel_binomial_identity {R : Type} (r : CRing R)
    (W A B C D : R) (h : r.add A B = r.add C D) :
    r.sub (r.mul (r.add W A) (r.add W B)) (r.mul (r.add W C) (r.add W D)) =
      r.sub (r.mul A B) (r.mul C D) := by
  have expand : ∀ X Y : R,
      r.mul (r.add W X) (r.add W Y) = r.add (r.add (r.mul W W) (r.mul (r.add X Y) W)) (r.mul X Y) := by
    intro X Y
    calc r.mul (r.add W X) (r.add W Y)
      _ = r.add (r.add (r.mul W W) (r.mul X W)) (r.add (r.mul Y W) (r.mul X Y)) := by
          rw [r.mul_add, r.add_mul, r.add_mul, r.mul_comm W Y]
      _ = r.add (r.add (r.mul W W) (r.mul (r.add X Y) W)) (r.mul X Y) := by
          rw [← r.add_assoc _ _ (r.mul X Y), r.add_assoc (r.mul W W), ← r.add_mul X Y W]
  rw [expand A B, expand C D, h]
  exact r.sub_add_cancel_left (r.add (r.mul W W) (r.mul (r.add C D) W)) (r.mul A B) (r.mul C D)

/-- Polarization identity in any commutative ring: `4*(A*B) = (A + B)^2 - (A - B)^2`. -/
theorem polarization_four_ab {R : Type} (r : CRing R) (A B : R) :
    r.four (r.mul A B) = r.sub (r.sq (r.add A B)) (r.sq (r.sub A B)) := by
  rw [r.sq_add A B, r.sq_sub A B, r.sub_add_cancel_left]
  unfold CRing.sub CRing.four CRing.two; rw [r.neg_neg]

/-- Exact difference-of-squares reduction of deeply canceled products:
    when `A + B = C + D`, `4*(A*B - C*D) = (C - D)^2 - (A - B)^2`. -/
theorem deep_cancel_diff_of_squares {R : Type} (r : CRing R)
    (A B C D : R) (h : r.add A B = r.add C D) :
    r.four (r.sub (r.mul A B) (r.mul C D)) = r.sub (r.sq (r.sub C D)) (r.sq (r.sub A B)) := by
  have hfour_sub : ∀ X Y : R, r.four (r.sub X Y) = r.sub (r.four X) (r.four Y) := by
    intro X Y; unfold CRing.four CRing.sub
    rw [r.add_four_swap X (r.neg Y) X (r.neg Y), r.add_four_swap, r.neg_add, r.neg_add]
  rw [hfour_sub, polarization_four_ab r A B, polarization_four_ab r C D, h]
  let S := r.sq (r.add C D); let X := r.sq (r.sub A B); let Y := r.sq (r.sub C D)
  change r.sub (r.sub S X) (r.sub S Y) = r.sub Y X
  unfold CRing.sub; rw [r.neg_add S (r.neg Y), r.neg_neg Y]
  calc r.add (r.add S (r.neg X)) (r.add (r.neg S) Y)
    _ = r.add (r.add S (r.neg S)) (r.add (r.neg X) Y) := r.add_four_swap S (r.neg X) (r.neg S) Y
    _ = r.add Y (r.neg X) := by rw [r.add_neg, r.zero_add, r.add_comm]

/-- Exact weighted square-absorption identity in any commutative ring:
    `(g1 + g2)(g1(U + M1)^2 + g2(U + M2)^2) = ((g1 + g2)U + g1 M1 + g2 M2)^2 + g1 g2 (M1 - M2)^2`. -/
theorem square_absorption_identity {R : Type} (r : CRing R) (g1 g2 U M1 M2 : R) :
    r.mul (r.add g1 g2) (r.add (r.mul g1 (r.sq (r.add U M1))) (r.mul g2 (r.sq (r.add U M2)))) =
      r.add (r.sq (r.add (r.mul (r.add g1 g2) U) (r.add (r.mul g1 M1) (r.mul g2 M2))))
            (r.mul (r.mul g1 g2) (r.sq (r.sub M1 M2))) := by
  let X := r.add U M1; let Y := r.add U M2
  have hXY : r.add (r.mul g1 X) (r.mul g2 Y) =
      r.add (r.mul (r.add g1 g2) U) (r.add (r.mul g1 M1) (r.mul g2 M2)) := by
    change r.add (r.mul g1 (r.add U M1)) (r.mul g2 (r.add U M2)) = _
    rw [r.mul_add, r.mul_add, r.add_mul]
    exact r.add_four_swap (r.mul g1 U) (r.mul g1 M1) (r.mul g2 U) (r.mul g2 M2)
  have hsub : r.sub X Y = r.sub M1 M2 := r.sub_add_cancel_left U M1 M2
  rw [← hXY, ← hsub]
  have hcr : r.mul (r.mul g1 X) (r.mul g2 Y) = r.mul (r.mul g1 g2) (r.mul X Y) := by
    rw [r.mul_assoc g1 X (r.mul g2 Y), ← r.mul_assoc X g2 Y, r.mul_comm X g2,
        r.mul_assoc g2 X Y, ← r.mul_assoc g1 g2 (r.mul X Y)]
  have hsq1 : r.sq (r.add (r.mul g1 X) (r.mul g2 Y)) =
      r.add (r.add (r.mul (r.mul g1 g1) (r.sq X)) (r.mul (r.mul g2 g2) (r.sq Y)))
            (r.two (r.mul (r.mul g1 g2) (r.mul X Y))) := by
    rw [r.sq_add, hcr]; unfold CRing.sq
    have h1 : r.mul (r.mul g1 X) (r.mul g1 X) = r.mul (r.mul g1 g1) (r.mul X X) := by
      rw [r.mul_assoc g1 X (r.mul g1 X), ← r.mul_assoc X g1 X, r.mul_comm X g1,
          r.mul_assoc g1 X X, ← r.mul_assoc g1 g1 (r.mul X X)]
    have h2 : r.mul (r.mul g2 Y) (r.mul g2 Y) = r.mul (r.mul g2 g2) (r.mul Y Y) := by
      rw [r.mul_assoc g2 Y (r.mul g2 Y), ← r.mul_assoc Y g2 Y, r.mul_comm Y g2,
          r.mul_assoc g2 Y Y, ← r.mul_assoc g2 g2 (r.mul Y Y)]
    rw [h1, h2]
  have hsq2 : r.mul (r.mul g1 g2) (r.sq (r.sub X Y)) =
      r.add (r.add (r.mul (r.mul g1 g2) (r.sq X)) (r.mul (r.mul g1 g2) (r.sq Y)))
            (r.neg (r.two (r.mul (r.mul g1 g2) (r.mul X Y)))) := by
    rw [r.sq_sub, r.mul_add, r.mul_add, r.mul_neg]; unfold CRing.two; rw [r.mul_add]
  rw [hsq1, hsq2]
  let A1 := r.add (r.mul (r.mul g1 g1) (r.sq X)) (r.mul (r.mul g2 g2) (r.sq Y))
  let A2 := r.add (r.mul (r.mul g1 g2) (r.sq X)) (r.mul (r.mul g1 g2) (r.sq Y))
  let C := r.two (r.mul (r.mul g1 g2) (r.mul X Y))
  have hcancel : r.add (r.add A1 C) (r.add A2 (r.neg C)) = r.add A1 A2 := by
    rw [r.add_four_swap A1 C A2 (r.neg C), r.add_neg, r.add_zero]
  rw [hcancel]
  change r.mul (r.add g1 g2) (r.add (r.mul g1 (r.sq X)) (r.mul g2 (r.sq Y))) = _
  rw [r.add_mul, r.mul_add, r.mul_add,
      ← r.mul_assoc g1 g1 (r.sq X), ← r.mul_assoc g1 g2 (r.sq Y),
      ← r.mul_assoc g2 g1 (r.sq X), r.mul_comm g2 g1, ← r.mul_assoc g2 g2 (r.sq Y)]
  let P1 := r.mul (r.mul g1 g1) (r.sq X); let P2 := r.mul (r.mul g1 g2) (r.sq Y)
  let P3 := r.mul (r.mul g1 g2) (r.sq X); let P4 := r.mul (r.mul g2 g2) (r.sq Y)
  change r.add (r.add P1 P2) (r.add P3 P4) = r.add (r.add P1 P4) (r.add P3 P2)
  rw [r.add_comm P3 P4, r.add_four_swap P1 P2 P4 P3, r.add_comm P2 P3]

end PaperXIX.WireCancellationRing
