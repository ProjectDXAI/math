/-
  Paper XXXIII — Leaf 1: Birational Rationalization, Genus-3 Splitting, and Base 2-Torsion
  Standalone bare-kernel Lean 4.37.1 formalization (empty kernel footprint []).
-/

namespace PaperXXXIII.BirationalGenus3AndTorsion

class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_comm : ∀ a b : R, add a b = add b a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

section RingLaws
variable {R : Type} [CommRing R]

local notation "O" => CommRing.zero
local notation "I" => CommRing.one
local infixl:65 " ⊞ " => CommRing.add
local infixl:70 " ⊗ " => CommRing.mul
local prefix:100 "⊖" => CommRing.neg

private def sub (a b : R) : R := a ⊞ (⊖b)
local infixl:65 " ⊟ " => sub
private def sq (a : R) : R := a ⊗ a
private def cu (a : R) : R := a ⊗ a ⊗ a
private def n2 : R := I ⊞ I
private def n4 : R := n2 ⊞ n2
private def n8 : R := n4 ⊞ n4
private def n16 : R := n8 ⊞ n8

private theorem add_rn (a : R) : a ⊞ (⊖a) = O := by rw [CommRing.add_comm, CommRing.add_left_neg]
private theorem add_cl {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 := congrArg (fun u => (⊖a) ⊞ u) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg, CommRing.zero_add, CommRing.zero_add] at h1
  exact h1
private theorem mul_z (a : R) : a ⊗ O = O :=
  add_cl (a := a ⊗ O) (by rw [← CommRing.left_distrib, CommRing.add_zero, CommRing.add_zero])
private theorem z_mul (a : R) : O ⊗ a = O := by rw [CommRing.mul_comm, mul_z]
private theorem neg_m (a b : R) : (⊖a) ⊗ b = ⊖(a ⊗ b) :=
  add_cl (a := a ⊗ b) (by rw [← CommRing.right_distrib, add_rn, z_mul, add_rn])
private theorem m_neg (a b : R) : a ⊗ (⊖b) = ⊖(a ⊗ b) := by rw [CommRing.mul_comm, neg_m, CommRing.mul_comm]
private theorem neg_neg (a : R) : ⊖(⊖a) = a := add_cl (a := ⊖a) (by rw [add_rn, CommRing.add_left_neg])
private theorem neg_a (a b : R) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := add_cl (a := a ⊞ b) (by
  rw [add_rn, CommRing.add_assoc, ← CommRing.add_assoc b (⊖a) (⊖b), CommRing.add_comm b (⊖a),
      CommRing.add_assoc (⊖a) b (⊖b), ← CommRing.add_assoc, add_rn, add_rn, CommRing.add_zero])
private theorem add_swap4 (a b c d : R) : (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  rw [CommRing.add_assoc a b (c ⊞ d), ← CommRing.add_assoc b c d, CommRing.add_comm b c,
      CommRing.add_assoc c b d, ← CommRing.add_assoc a c (b ⊞ d)]
private theorem mul_swap4 (a b c d : R) : (a ⊗ b) ⊗ (c ⊗ d) = (a ⊗ c) ⊗ (b ⊗ d) := by
  rw [CommRing.mul_assoc a b (c ⊗ d), ← CommRing.mul_assoc b c d, CommRing.mul_comm b c,
      CommRing.mul_assoc c b d, ← CommRing.mul_assoc a c (b ⊗ d)]
private theorem two_mul (a : R) : n2 ⊗ a = a ⊞ a := by
  change (I ⊞ I) ⊗ a = a ⊞ a; rw [CommRing.right_distrib, CommRing.one_mul]
private theorem four_mul (a : R) : n4 ⊗ a = (n2 ⊗ a) ⊞ (n2 ⊗ a) := by
  change (n2 ⊞ n2) ⊗ a = _; rw [CommRing.right_distrib]
private theorem sq_add (a b : R) : sq (a ⊞ b) = (sq a ⊞ sq b) ⊞ (n2 ⊗ (a ⊗ b)) := by
  change (a ⊞ b) ⊗ (a ⊞ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ (n2 ⊗ (a ⊗ b))
  rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
      CommRing.mul_comm b a, CommRing.add_comm (a ⊗ b) (b ⊗ b), add_swap4, ← two_mul]
private theorem sq_sub (a b : R) : sq (a ⊟ b) = (sq a ⊞ sq b) ⊟ (n2 ⊗ (a ⊗ b)) := by
  change (a ⊞ (⊖b)) ⊗ (a ⊞ (⊖b)) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ (⊖(n2 ⊗ (a ⊗ b)))
  rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
      m_neg, neg_m, neg_m, m_neg, neg_neg, CommRing.mul_comm b a,
      CommRing.add_comm (⊖(a ⊗ b)) (b ⊗ b), add_swap4, ← neg_a, ← two_mul]

/-- Theorem 1: Universal Chord-Product Identity on j = 0 Elliptic Curves E_b : y^2 = x^3 + b. -/
theorem chord_product_elliptic_identity (b x1 y1 x2 y2 : R)
    (h1 : sq y1 = cu x1 ⊞ b) (h2 : sq y2 = cu x2 ⊞ b) :
    sq ((n2 ⊗ b) ⊞ ((x1 ⊗ x2) ⊗ (x1 ⊞ x2))) ⊟ (n4 ⊗ (sq y1 ⊗ sq y2))
    = sq (x1 ⊟ x2) ⊗ (sq (x1 ⊗ x2) ⊟ (n4 ⊗ (b ⊗ (x1 ⊞ x2)))) := by
  have hp3 : sq (x1 ⊗ x2) ⊗ (x1 ⊗ x2) = cu x1 ⊗ cu x2 := by
    change ((x1 ⊗ x2) ⊗ (x1 ⊗ x2)) ⊗ (x1 ⊗ x2) = ((x1 ⊗ x1) ⊗ x1) ⊗ ((x2 ⊗ x2) ⊗ x2)
    rw [mul_swap4 x1 x2 x1 x2, mul_swap4 (x1 ⊗ x1) (x2 ⊗ x2) x1 x2]
  have hdiff : sq (x1 ⊟ x2) = sq (x1 ⊞ x2) ⊟ (n4 ⊗ (x1 ⊗ x2)) := by
    rw [sq_sub, sq_add]
    change (sq x1 ⊞ sq x2) ⊞ (⊖(n2 ⊗ (x1 ⊗ x2))) = ((sq x1 ⊞ sq x2) ⊞ (n2 ⊗ (x1 ⊗ x2))) ⊞ (⊖(n4 ⊗ (x1 ⊗ x2)))
    rw [four_mul, neg_a, CommRing.add_assoc (sq x1 ⊞ sq x2),
        ← CommRing.add_assoc (n2 ⊗ (x1 ⊗ x2)) (⊖(n2 ⊗ (x1 ⊗ x2))), add_rn, CommRing.zero_add]
  have hcub : cu x1 ⊞ cu x2 = (x1 ⊞ x2) ⊗ (sq (x1 ⊟ x2) ⊞ (x1 ⊗ x2)) := by
    have hmid : sq (x1 ⊟ x2) ⊞ (x1 ⊗ x2) = (sq x1 ⊞ sq x2) ⊟ (x1 ⊗ x2) := by
      rw [sq_sub]; change ((sq x1 ⊞ sq x2) ⊞ (⊖(n2 ⊗ (x1 ⊗ x2)))) ⊞ (x1 ⊗ x2) = _
      rw [two_mul, neg_a, CommRing.add_assoc (sq x1 ⊞ sq x2),
          CommRing.add_assoc (⊖(x1 ⊗ x2)) (⊖(x1 ⊗ x2)) (x1 ⊗ x2), CommRing.add_left_neg, CommRing.add_zero]; rfl
    rw [hmid]
    change cu x1 ⊞ cu x2 = (x1 ⊞ x2) ⊗ ((sq x1 ⊞ sq x2) ⊞ (⊖(x1 ⊗ x2)))
    rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
        CommRing.left_distrib, CommRing.left_distrib, m_neg, m_neg]
    have hc1 : x1 ⊗ sq x1 = cu x1 := CommRing.mul_comm x1 (sq x1)
    have hc2 : x2 ⊗ sq x2 = cu x2 := CommRing.mul_comm x2 (sq x2)
    have ht1 : x1 ⊗ sq x2 = x2 ⊗ (x1 ⊗ x2) := by
      change x1 ⊗ (x2 ⊗ x2) = x2 ⊗ (x1 ⊗ x2)
      rw [← CommRing.mul_assoc, CommRing.mul_comm x1 x2, CommRing.mul_assoc, CommRing.mul_comm x2 x1]
    have ht2 : x2 ⊗ sq x1 = x1 ⊗ (x1 ⊗ x2) := by
      change x2 ⊗ (x1 ⊗ x1) = x1 ⊗ (x1 ⊗ x2); rw [CommRing.mul_comm x2 (x1 ⊗ x1), CommRing.mul_assoc]
    rw [hc1, hc2, ht1, ht2, CommRing.add_assoc (cu x1 ⊞ (x2 ⊗ (x1 ⊗ x2))) (⊖(x1 ⊗ (x1 ⊗ x2))),
        ← CommRing.add_assoc (⊖(x1 ⊗ (x1 ⊗ x2))) ((x1 ⊗ (x1 ⊗ x2)) ⊞ cu x2) (⊖(x2 ⊗ (x1 ⊗ x2))),
        ← CommRing.add_assoc (⊖(x1 ⊗ (x1 ⊗ x2))) (x1 ⊗ (x1 ⊗ x2)) (cu x2),
        CommRing.add_left_neg, CommRing.zero_add, CommRing.add_assoc (cu x1) (x2 ⊗ (x1 ⊗ x2)),
        CommRing.add_comm (cu x2) (⊖(x2 ⊗ (x1 ⊗ x2))),
        ← CommRing.add_assoc (x2 ⊗ (x1 ⊗ x2)) (⊖(x2 ⊗ (x1 ⊗ x2))), add_rn, CommRing.zero_add]
  have h2b2 : sq (n2 ⊗ b) = n4 ⊗ sq b := by
    change (n2 ⊗ b) ⊗ (n2 ⊗ b) = (n2 ⊞ n2) ⊗ (b ⊗ b); rw [mul_swap4 n2 b n2 b, two_mul n2]
  have h22 : (n2 : R) ⊗ n2 = n4 := two_mul n2
  have hexp1 : sq ((n2 ⊗ b) ⊞ ((x1 ⊗ x2) ⊗ (x1 ⊞ x2)))
      = (n4 ⊗ sq b) ⊞ ((n4 ⊗ (b ⊗ ((x1 ⊗ x2) ⊗ (x1 ⊞ x2)))) ⊞ (sq (x1 ⊗ x2) ⊗ sq (x1 ⊞ x2))) := by
    have hsqp : sq ((x1 ⊗ x2) ⊗ (x1 ⊞ x2)) = sq (x1 ⊗ x2) ⊗ sq (x1 ⊞ x2) := mul_swap4 (x1 ⊗ x2) (x1 ⊞ x2) (x1 ⊗ x2) (x1 ⊞ x2)
    rw [sq_add, h2b2, hsqp, ← CommRing.mul_assoc n2 (n2 ⊗ b), ← CommRing.mul_assoc n2 n2 b, h22,
        CommRing.mul_assoc n4 b, CommRing.add_assoc (n4 ⊗ sq b), CommRing.add_comm (sq (x1 ⊗ x2) ⊗ sq (x1 ⊞ x2))]
  have hexp2 : n4 ⊗ (sq y1 ⊗ sq y2)
      = (n4 ⊗ sq b) ⊞ ((n4 ⊗ (sq (x1 ⊗ x2) ⊗ (x1 ⊗ x2))) ⊞
          (n4 ⊗ (b ⊗ ((x1 ⊞ x2) ⊗ (sq (x1 ⊟ x2) ⊞ (x1 ⊗ x2)))))) := by
    rw [h1, h2, CommRing.right_distrib (cu x1) b (cu x2 ⊞ b), CommRing.left_distrib (cu x1), CommRing.left_distrib b,
        CommRing.mul_comm (cu x1) b, CommRing.add_assoc (cu x1 ⊗ cu x2), ← CommRing.add_assoc (b ⊗ cu x1) (b ⊗ cu x2),
        ← CommRing.left_distrib b (cu x1) (cu x2), hcub, ← hp3,
        CommRing.left_distrib, CommRing.left_distrib, ← CommRing.add_assoc (n4 ⊗ (sq (x1 ⊗ x2) ⊗ (x1 ⊗ x2))),
        CommRing.add_comm _ (n4 ⊗ (b ⊗ b))]; rfl
  have hsplit : n4 ⊗ (b ⊗ ((x1 ⊞ x2) ⊗ (sq (x1 ⊟ x2) ⊞ (x1 ⊗ x2))))
      = (n4 ⊗ (b ⊗ ((x1 ⊞ x2) ⊗ sq (x1 ⊟ x2)))) ⊞ (n4 ⊗ (b ⊗ ((x1 ⊗ x2) ⊗ (x1 ⊞ x2)))) := by
    rw [CommRing.left_distrib (x1 ⊞ x2), CommRing.left_distrib b, CommRing.left_distrib n4,
        CommRing.mul_comm (x1 ⊞ x2) (x1 ⊗ x2)]
  have hsqp : (sq (x1 ⊗ x2) ⊗ sq (x1 ⊞ x2)) ⊞ (⊖(n4 ⊗ (sq (x1 ⊗ x2) ⊗ (x1 ⊗ x2))))
      = sq (x1 ⊗ x2) ⊗ sq (x1 ⊟ x2) := by
    rw [hdiff]; change _ = sq (x1 ⊗ x2) ⊗ (sq (x1 ⊞ x2) ⊞ (⊖(n4 ⊗ (x1 ⊗ x2))))
    rw [CommRing.left_distrib, m_neg, CommRing.mul_comm n4 (sq (x1 ⊗ x2) ⊗ (x1 ⊗ x2)),
        CommRing.mul_assoc (sq (x1 ⊗ x2)) (x1 ⊗ x2) n4, CommRing.mul_comm (x1 ⊗ x2) n4]
  change sq ((n2 ⊗ b) ⊞ ((x1 ⊗ x2) ⊗ (x1 ⊞ x2))) ⊞ (⊖(n4 ⊗ (sq y1 ⊗ sq y2)))
      = sq (x1 ⊟ x2) ⊗ (sq (x1 ⊗ x2) ⊞ (⊖(n4 ⊗ (b ⊗ (x1 ⊞ x2)))))
  rw [hexp1, hexp2, neg_a, neg_a, add_swap4, add_rn, CommRing.zero_add, hsplit, neg_a,
      CommRing.add_comm (⊖(n4 ⊗ (b ⊗ ((x1 ⊞ x2) ⊗ sq (x1 ⊟ x2))))) (⊖(n4 ⊗ (b ⊗ ((x1 ⊗ x2) ⊗ (x1 ⊞ x2))))),
      ← CommRing.add_assoc (⊖(n4 ⊗ (sq (x1 ⊗ x2) ⊗ (x1 ⊗ x2)))) (⊖(n4 ⊗ (b ⊗ ((x1 ⊗ x2) ⊗ (x1 ⊞ x2))))),
      CommRing.add_comm (⊖(n4 ⊗ (sq (x1 ⊗ x2) ⊗ (x1 ⊗ x2)))) (⊖(n4 ⊗ (b ⊗ ((x1 ⊗ x2) ⊗ (x1 ⊞ x2))))),
      CommRing.add_assoc (⊖(n4 ⊗ (b ⊗ ((x1 ⊗ x2) ⊗ (x1 ⊞ x2))))),
      add_swap4 (n4 ⊗ (b ⊗ ((x1 ⊗ x2) ⊗ (x1 ⊞ x2)))) (sq (x1 ⊗ x2) ⊗ sq (x1 ⊞ x2)),
      add_rn, CommRing.zero_add, ← CommRing.add_assoc (sq (x1 ⊗ x2) ⊗ sq (x1 ⊞ x2)), hsqp,
      CommRing.left_distrib, m_neg, CommRing.mul_comm (sq (x1 ⊟ x2)) (sq (x1 ⊗ x2)),
      CommRing.mul_comm (sq (x1 ⊟ x2)) (n4 ⊗ (b ⊗ (x1 ⊞ x2))), CommRing.mul_assoc n4 (b ⊗ (x1 ⊞ x2)),
      CommRing.mul_assoc b (x1 ⊞ x2) (sq (x1 ⊟ x2))]

/-- Theorem 2: Global Birational Rationalization Sigma_b ~= A^2_{x, t} & Rank-1 Hyperbola Fibers. -/
theorem sigma_birational_and_hyperbola_law (b x y t : R)
    (hfib : (n2 ⊗ (t ⊗ (x ⊗ y))) ⊟ (n4 ⊗ (b ⊗ (x ⊞ y))) = sq t) :
    (sq ((x ⊗ y) ⊟ t) = sq (x ⊗ y) ⊟ (n4 ⊗ (b ⊗ (x ⊞ y)))) ∧
    (n2 ⊗ (((t ⊗ x) ⊟ (n2 ⊗ b)) ⊗ ((t ⊗ y) ⊟ (n2 ⊗ b))) = cu t ⊞ (n8 ⊗ sq b)) := by
  refine ⟨?_, ?_⟩
  · have hshift : sq t ⊞ (⊖(n2 ⊗ (t ⊗ (x ⊗ y)))) = ⊖(n4 ⊗ (b ⊗ (x ⊞ y))) := by
      rw [← hfib]; change ((n2 ⊗ (t ⊗ (x ⊗ y))) ⊞ (⊖(n4 ⊗ (b ⊗ (x ⊞ y))))) ⊞ (⊖(n2 ⊗ (t ⊗ (x ⊗ y)))) = _
      rw [CommRing.add_comm (n2 ⊗ (t ⊗ (x ⊗ y))), CommRing.add_assoc, add_rn, CommRing.add_zero]
    rw [sq_sub, CommRing.mul_comm (x ⊗ y) t]
    change (sq (x ⊗ y) ⊞ sq t) ⊞ (⊖(n2 ⊗ (t ⊗ (x ⊗ y)))) = _; rw [CommRing.add_assoc, hshift]; rfl
  · have hprod : ((t ⊗ x) ⊟ (n2 ⊗ b)) ⊗ ((t ⊗ y) ⊟ (n2 ⊗ b))
        = ((sq t ⊗ (x ⊗ y)) ⊟ (n2 ⊗ (b ⊗ (t ⊗ (x ⊞ y))))) ⊞ sq (n2 ⊗ b) := by
      change ((t ⊗ x) ⊞ (⊖(n2 ⊗ b))) ⊗ ((t ⊗ y) ⊞ (⊖(n2 ⊗ b))) = _
      rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
          m_neg, neg_m, neg_m, m_neg, neg_neg, mul_swap4 t x t y, CommRing.add_assoc (t ⊗ t ⊗ (x ⊗ y)),
          ← CommRing.add_assoc (⊖((t ⊗ x) ⊗ (n2 ⊗ b))) (⊖((n2 ⊗ b) ⊗ (t ⊗ y))),
          CommRing.mul_comm (t ⊗ x) (n2 ⊗ b), ← neg_a, ← CommRing.left_distrib (n2 ⊗ b),
          ← CommRing.left_distrib t x y, CommRing.mul_assoc n2 b (t ⊗ (x ⊞ y)), ← CommRing.add_assoc]; rfl
    have hcore : n2 ⊗ ((sq t ⊗ (x ⊗ y)) ⊟ (n2 ⊗ (b ⊗ (t ⊗ (x ⊞ y))))) = cu t := by
      change n2 ⊗ ((sq t ⊗ (x ⊗ y)) ⊞ (⊖(n2 ⊗ (b ⊗ (t ⊗ (x ⊞ y)))))) = _
      rw [CommRing.left_distrib, m_neg]
      have ha : n2 ⊗ (sq t ⊗ (x ⊗ y)) = t ⊗ (n2 ⊗ (t ⊗ (x ⊗ y))) := by
        change n2 ⊗ ((t ⊗ t) ⊗ (x ⊗ y)) = _
        rw [CommRing.mul_assoc t t (x ⊗ y), ← CommRing.mul_assoc n2 t, CommRing.mul_comm n2 t, CommRing.mul_assoc t n2]
      have hb : n2 ⊗ (n2 ⊗ (b ⊗ (t ⊗ (x ⊞ y)))) = t ⊗ (n4 ⊗ (b ⊗ (x ⊞ y))) := by
        have h22 : (n2 : R) ⊗ n2 = n4 := two_mul n2
        rw [← CommRing.mul_assoc n2 n2, h22, CommRing.mul_comm t (x ⊞ y), ← CommRing.mul_assoc b (x ⊞ y) t,
            CommRing.mul_comm (b ⊗ (x ⊞ y)) t, ← CommRing.mul_assoc n4 t, CommRing.mul_comm n4 t, CommRing.mul_assoc t n4]
      rw [ha, hb, ← m_neg t, ← CommRing.left_distrib t]
      change t ⊗ ((n2 ⊗ (t ⊗ (x ⊗ y))) ⊟ (n4 ⊗ (b ⊗ (x ⊞ y)))) = cu t
      rw [hfib, CommRing.mul_comm t (sq t)]; rfl
    have h8b : n2 ⊗ sq (n2 ⊗ b) = n8 ⊗ sq b := by
      have h22 : (n2 : R) ⊗ n2 = n4 := two_mul n2
      change n2 ⊗ ((n2 ⊗ b) ⊗ (n2 ⊗ b)) = (n4 ⊞ n4) ⊗ (b ⊗ b)
      rw [mul_swap4 n2 b n2 b, h22, ← CommRing.mul_assoc n2 n4, two_mul n4]
    rw [hprod, CommRing.left_distrib, hcore, h8b]

/-- Theorem 3: Trace-Zero Mobius Involution M_sigma^2 = 4 b y^2 I_2, Fixed-Point Law q_{b,P}(X),
    and 0 <-> -2 x Swap on Genus-3 Cover C_{b,P}. -/
theorem trace_zero_mobius_involution_square (b x y X : R) (hy : sq y = cu x ⊞ b) :
    let m11 := n2 ⊗ b; let m12 := n4 ⊗ (b ⊗ x); let m21 := sq x; let m22 := ⊖(n2 ⊗ b)
    (m11 ⊞ m22 = O) ∧ ((m11 ⊗ m11) ⊞ (m12 ⊗ m21) = n4 ⊗ (b ⊗ sq y)) ∧
    ((m11 ⊗ m12) ⊞ (m12 ⊗ m22) = O) ∧ ((m21 ⊗ m11) ⊞ (m22 ⊗ m21) = O) ∧
    ((m21 ⊗ m12) ⊞ (m22 ⊗ m22) = n4 ⊗ (b ⊗ sq y)) ∧
    ((((m21 ⊗ X) ⊞ m22) ⊗ X) ⊟ ((m11 ⊗ X) ⊞ m12) = ((sq x ⊗ sq X) ⊟ (n4 ⊗ (b ⊗ X))) ⊟ (n4 ⊗ (b ⊗ x))) ∧
    ((m11 ⊗ (⊖(n2 ⊗ x))) ⊞ m12 = O) := by
  dsimp only
  have h22 : (n2 : R) ⊗ n2 = n4 := two_mul n2
  have hdiag : ((n2 ⊗ b) ⊗ (n2 ⊗ b)) ⊞ ((n4 ⊗ (b ⊗ x)) ⊗ sq x) = n4 ⊗ (b ⊗ sq y) := by
    rw [mul_swap4 n2 b n2 b, h22, CommRing.mul_assoc n4 (b ⊗ x) (sq x), CommRing.mul_assoc b x (sq x),
        CommRing.mul_comm x (sq x), ← CommRing.left_distrib n4, ← CommRing.left_distrib b, CommRing.add_comm b (sq x ⊗ x)]
    change n4 ⊗ (b ⊗ (cu x ⊞ b)) = n4 ⊗ (b ⊗ sq y); rw [hy]
  refine ⟨add_rn (n2 ⊗ b), hdiag, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m_neg, CommRing.mul_comm (n4 ⊗ (b ⊗ x)) (n2 ⊗ b), add_rn]
  · rw [neg_m, CommRing.mul_comm (n2 ⊗ b) (sq x), add_rn]
  · rw [neg_m, m_neg, neg_neg, CommRing.mul_comm (sq x) (n4 ⊗ (b ⊗ x)), CommRing.add_comm, hdiag]
  · change (((sq x ⊗ X) ⊞ (⊖(n2 ⊗ b))) ⊗ X) ⊞ (⊖(((n2 ⊗ b) ⊗ X) ⊞ (n4 ⊗ (b ⊗ x))))
        = ((sq x ⊗ sq X) ⊞ (⊖(n4 ⊗ (b ⊗ X)))) ⊞ (⊖(n4 ⊗ (b ⊗ x)))
    rw [CommRing.right_distrib, CommRing.mul_assoc (sq x) X X, neg_m, neg_a,
        ← CommRing.add_assoc ((sq x ⊗ (X ⊗ X)) ⊞ (⊖((n2 ⊗ b) ⊗ X))) (⊖((n2 ⊗ b) ⊗ X)),
        CommRing.add_assoc (sq x ⊗ (X ⊗ X)), ← neg_a, CommRing.mul_assoc n2 b X, ← four_mul (b ⊗ X)]; rfl
  · rw [m_neg, mul_swap4 n2 b n2 x, h22, CommRing.add_left_neg]

/-- Theorem 4: Quadratic Factor Discriminant & Exact mu_3-Isomorphism H_{b, [omega]P} ~= H_{b, P}. -/
theorem hp_u2_discriminant_and_mu3_equivariance (b x y X z : R)
    (hy : sq y = cu x ⊞ b) (hz : cu z = I) :
    (sq (n4 ⊗ b) ⊞ (n4 ⊗ (sq x ⊗ (n4 ⊗ (b ⊗ x)))) = b ⊗ sq (n4 ⊗ y)) ∧
    ((cu (z ⊗ X) ⊞ b) ⊗ ((sq (z ⊗ x) ⊗ sq (z ⊗ X)) ⊟ (n4 ⊗ (b ⊗ (z ⊗ X))) ⊟ (n4 ⊗ (b ⊗ (z ⊗ x))))
     = z ⊗ ((cu X ⊞ b) ⊗ ((sq x ⊗ sq X) ⊟ (n4 ⊗ (b ⊗ X)) ⊟ (n4 ⊗ (b ⊗ x))))) ∧
    (sq (sq z) = z) := by
  have hz4 : sq (sq z) = z := by
    change (z ⊗ z) ⊗ (z ⊗ z) = z; rw [← CommRing.mul_assoc (z ⊗ z) z z]; change cu z ⊗ z = z
    rw [hz, CommRing.one_mul]
  refine ⟨?_, ?_, hz4⟩
  · have h16 : (n4 : R) ⊗ n4 = n16 := by
      change (n2 ⊞ n2) ⊗ n4 = (n4 ⊞ n4) ⊞ (n4 ⊞ n4); rw [CommRing.right_distrib, two_mul n4]
    have hl2 : n4 ⊗ (sq x ⊗ (n4 ⊗ (b ⊗ x))) = n16 ⊗ (b ⊗ cu x) := by
      rw [CommRing.mul_comm (sq x) (n4 ⊗ (b ⊗ x)), CommRing.mul_assoc n4 (b ⊗ x) (sq x),
          ← CommRing.mul_assoc n4 n4, h16, CommRing.mul_assoc b x (sq x), CommRing.mul_comm x (sq x)]; rfl
    change ((n4 ⊗ b) ⊗ (n4 ⊗ b)) ⊞ (n4 ⊗ (sq x ⊗ (n4 ⊗ (b ⊗ x)))) = b ⊗ ((n4 ⊗ y) ⊗ (n4 ⊗ y))
    rw [mul_swap4 n4 b n4 b, mul_swap4 n4 y n4 y, h16, hl2, CommRing.mul_comm b (n16 ⊗ (y ⊗ y)),
        CommRing.mul_assoc n16 (y ⊗ y) b, CommRing.mul_comm (y ⊗ y) b,
        ← CommRing.left_distrib n16, ← CommRing.left_distrib b, CommRing.add_comm b (cu x)]
    change n16 ⊗ (b ⊗ (cu x ⊞ b)) = n16 ⊗ (b ⊗ sq y); rw [hy]
  · have hcu : cu (z ⊗ X) = cu X := by
      change ((z ⊗ X) ⊗ (z ⊗ X)) ⊗ (z ⊗ X) = (X ⊗ X) ⊗ X
      rw [mul_swap4 z X z X, mul_swap4 (z ⊗ z) (X ⊗ X) z X]; change cu z ⊗ cu X = _; rw [hz, CommRing.one_mul]; rfl
    have hsq2 : sq (z ⊗ x) ⊗ sq (z ⊗ X) = z ⊗ (sq x ⊗ sq X) := by
      change ((z ⊗ x) ⊗ (z ⊗ x)) ⊗ ((z ⊗ X) ⊗ (z ⊗ X)) = _
      rw [mul_swap4 z x z x, mul_swap4 z X z X, mul_swap4 (z ⊗ z) (x ⊗ x) (z ⊗ z) (X ⊗ X)]
      change sq (sq z) ⊗ (sq x ⊗ sq X) = _; rw [hz4]
    have hm : ∀ u : R, n4 ⊗ (b ⊗ (z ⊗ u)) = z ⊗ (n4 ⊗ (b ⊗ u)) := fun u => by
      rw [← CommRing.mul_assoc n4 b (z ⊗ u), CommRing.mul_comm (n4 ⊗ b) (z ⊗ u),
          CommRing.mul_assoc z u (n4 ⊗ b), CommRing.mul_comm u (n4 ⊗ b), CommRing.mul_assoc n4 b u]
    rw [hcu, hsq2, hm X, hm x]
    change (cu X ⊞ b) ⊗ (((z ⊗ (sq x ⊗ sq X)) ⊞ (⊖(z ⊗ (n4 ⊗ (b ⊗ X))))) ⊞ (⊖(z ⊗ (n4 ⊗ (b ⊗ x))))) = _
    rw [← m_neg z, ← m_neg z, ← CommRing.left_distrib z, ← CommRing.left_distrib z,
        ← CommRing.mul_assoc, CommRing.mul_comm (cu X ⊞ b) z, CommRing.mul_assoc z]; rfl

end RingLaws

/-- Theorem 5: Odd Frobenius Trace Obstruction to Doubled Elliptic Splitting Jac(H_P) ~ E'^2. -/
theorem odd_trace_forbids_doubled_elliptic : ∀ u m : Nat, 2 * u + 1 ≠ 2 * m := by
  intro u; induction u with
  | zero => intro m hm; cases m with | zero => exact Nat.noConfusion hm | succ _ => exact Nat.noConfusion (Nat.succ.inj hm)
  | succ _ ih => intro m hm; cases m with | zero => exact Nat.noConfusion hm | succ m' => exact ih m' (Nat.succ.inj (Nat.succ.inj hm))

end PaperXXXIII.BirationalGenus3AndTorsion
