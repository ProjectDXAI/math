/-
  Paper XXXIII — Leaf 2: Universal 4-Torsion Trichotomy, 8-Torsion Doubling Norms,
  2-Sylow Halving Algebra, and Cartier-Manin mu_3-Conjugation
  Standalone bare-kernel Lean 4.37.1 formalization (empty kernel footprint []).
-/

namespace PaperXXXIII.FourTorsionAndSylowHalving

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
private def ofNat : Nat → R | 0 => O | n + 1 => ofNat n ⊞ I

private theorem add_rn (a : R) : a ⊞ (⊖a) = O := by rw [CommRing.add_comm, CommRing.add_left_neg]
private theorem add_cl {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 := congrArg (fun u => (⊖a) ⊞ u) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg, CommRing.zero_add, CommRing.zero_add] at h1; exact h1
private theorem mul_z (a : R) : a ⊗ O = O := add_cl (a := a ⊗ O) (by rw [← CommRing.left_distrib, CommRing.add_zero, CommRing.add_zero])
private theorem z_mul (a : R) : O ⊗ a = O := by rw [CommRing.mul_comm, mul_z]
private theorem neg_m (a b : R) : (⊖a) ⊗ b = ⊖(a ⊗ b) := add_cl (a := a ⊗ b) (by rw [← CommRing.right_distrib, add_rn, z_mul, add_rn])
private theorem m_neg (a b : R) : a ⊗ (⊖b) = ⊖(a ⊗ b) := by rw [CommRing.mul_comm, neg_m, CommRing.mul_comm]
private theorem neg_neg (a : R) : ⊖(⊖a) = a := add_cl (a := ⊖a) (by rw [add_rn, CommRing.add_left_neg])
private theorem neg_m_neg (a b : R) : (⊖a) ⊗ (⊖b) = a ⊗ b := by rw [neg_m, m_neg, neg_neg]
private theorem neg_a (a b : R) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := add_cl (a := a ⊞ b) (by
  rw [add_rn, CommRing.add_assoc, ← CommRing.add_assoc b (⊖a) (⊖b), CommRing.add_comm b (⊖a), CommRing.add_assoc (⊖a) b (⊖b), ← CommRing.add_assoc, add_rn, add_rn, CommRing.add_zero])
private theorem ofNat_a (m : Nat) : ∀ n, ofNat (R := R) (m + n) = ofNat m ⊞ ofNat n
  | 0 => (CommRing.add_zero _).symm
  | n + 1 => by change ofNat (m + n) ⊞ I = ofNat m ⊞ (ofNat n ⊞ I); rw [ofNat_a m n, CommRing.add_assoc]
private theorem ofNat_m (m : Nat) : ∀ n, ofNat (R := R) (m * n) = ofNat m ⊗ ofNat n
  | 0 => (mul_z _).symm
  | n + 1 => by change ofNat (m * n + m) = ofNat m ⊗ (ofNat n ⊞ I); rw [ofNat_a, ofNat_m m n, CommRing.left_distrib, CommRing.mul_one]
private theorem add_swap4 (a b c d : R) : (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  rw [CommRing.add_assoc a b (c ⊞ d), ← CommRing.add_assoc b c d, CommRing.add_comm b c, CommRing.add_assoc c b d, ← CommRing.add_assoc a c]
private theorem mul_swap4 (a b c d : R) : (a ⊗ b) ⊗ (c ⊗ d) = (a ⊗ c) ⊗ (b ⊗ d) := by
  rw [CommRing.mul_assoc a b (c ⊗ d), ← CommRing.mul_assoc b c d, CommRing.mul_comm b c, CommRing.mul_assoc c b d, ← CommRing.mul_assoc a c]
private theorem two_m (a : R) : ofNat 2 ⊗ a = a ⊞ a := by change ((O ⊞ I) ⊞ I) ⊗ a = _; rw [CommRing.zero_add, CommRing.right_distrib, CommRing.one_mul]
private theorem one_m (a : R) : ofNat 1 ⊗ a = a := by change (O ⊞ I) ⊗ a = _; rw [CommRing.zero_add, CommRing.one_mul]
private theorem sq_add (a b : R) : sq (a ⊞ b) = (sq a ⊞ sq b) ⊞ (ofNat 2 ⊗ (a ⊗ b)) := by
  change (a ⊞ b) ⊗ (a ⊞ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ (ofNat 2 ⊗ (a ⊗ b))
  rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib, CommRing.mul_comm b a, CommRing.add_comm (a ⊗ b) (b ⊗ b), add_swap4, ← two_m]
private theorem sq_sub (a b : R) : sq (a ⊟ b) = (sq a ⊞ sq b) ⊟ (ofNat 2 ⊗ (a ⊗ b)) := by
  change (a ⊞ (⊖b)) ⊗ (a ⊞ (⊖b)) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ (⊖(ofNat 2 ⊗ (a ⊗ b)))
  rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib, m_neg, neg_m, neg_m, m_neg, neg_neg,
      CommRing.mul_comm b a, CommRing.add_comm (⊖(a ⊗ b)) (b ⊗ b), add_swap4, ← neg_a, ← two_m]
private theorem cu_neg (u : R) : cu (⊖u) = ⊖(cu u) := by change ((⊖u) ⊗ (⊖u)) ⊗ (⊖u) = ⊖((u ⊗ u) ⊗ u); rw [neg_m_neg, m_neg]
private theorem cu_mul (u v : R) : cu (u ⊗ v) = cu u ⊗ cu v := by
  change ((u ⊗ v) ⊗ (u ⊗ v)) ⊗ (u ⊗ v) = ((u ⊗ u) ⊗ u) ⊗ ((v ⊗ v) ⊗ v); rw [mul_swap4 u v u v, mul_swap4 (u ⊗ u) (v ⊗ v) u v]
private theorem sq_cu (u : R) : cu (sq u) = sq (cu u) := by
  change ((u ⊗ u) ⊗ (u ⊗ u)) ⊗ (u ⊗ u) = ((u ⊗ u) ⊗ u) ⊗ ((u ⊗ u) ⊗ u); rw [mul_swap4 (u ⊗ u) u (u ⊗ u) u, mul_swap4 (u ⊗ u) (u ⊗ u) u u]

/-- Cubic norm N_{K_3}(a0 + a1*theta + a2*theta^2) in R[theta]/(theta^3 + b). -/
def cubicNorm (b a0 a1 a2 : R) : R :=
  ((cu a0 ⊟ (b ⊗ cu a1)) ⊞ (sq b ⊗ cu a2)) ⊞ (ofNat 3 ⊗ (b ⊗ (a0 ⊗ (a1 ⊗ a2))))

/-- Theorem 1: Universal Closed-Form 4-Torsion Trichotomy Identities for General E_b. -/
theorem branch_a_and_branch_b_4torsion_identities (b x X : R) :
    let qP := ((sq x ⊗ sq X) ⊟ (ofNat 4 ⊗ (b ⊗ X))) ⊟ (ofNat 4 ⊗ (b ⊗ x))
    ((qP ⊗ sq X) ⊞ (ofNat 4 ⊗ (b ⊗ (cu X ⊞ b))) = sq ((x ⊗ sq X) ⊟ (ofNat 2 ⊗ b))) ∧
    ((qP ⊗ sq (X ⊟ x)) ⊞ (ofNat 4 ⊗ ((cu x ⊞ b) ⊗ (cu X ⊞ b))) = sq (((x ⊗ sq X) ⊞ (sq x ⊗ X)) ⊞ (ofNat 2 ⊗ b))) ∧
    ((⊖(ofNat 4 ⊗ b)) ⊗ (⊖(ofNat 4 ⊗ (cu x ⊞ b))) = ofNat 16 ⊗ (b ⊗ (cu x ⊞ b))) := by
  dsimp only
  have h2b2 : sq (ofNat 2 ⊗ b) = ofNat 4 ⊗ sq b := by
    change (ofNat 2 ⊗ b) ⊗ (ofNat 2 ⊗ b) = _; rw [mul_swap4 (ofNat 2) b (ofNat 2) b, ← ofNat_m 2 2]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [sq_sub, h2b2]
    change ((((sq x ⊗ sq X) ⊞ (⊖(ofNat 4 ⊗ (b ⊗ X)))) ⊞ (⊖(ofNat 4 ⊗ (b ⊗ x)))) ⊗ sq X) ⊞ (ofNat 4 ⊗ (b ⊗ (cu X ⊞ b)))
        = (sq (x ⊗ sq X) ⊞ (ofNat 4 ⊗ sq b)) ⊞ (⊖(ofNat 2 ⊗ ((x ⊗ sq X) ⊗ (ofNat 2 ⊗ b))))
    rw [CommRing.right_distrib, CommRing.right_distrib, neg_m, neg_m, CommRing.left_distrib b (cu X) b, CommRing.left_distrib (ofNat 4)]
    have hX3 : (ofNat 4 ⊗ (b ⊗ X)) ⊗ sq X = ofNat 4 ⊗ (b ⊗ cu X) := by
      rw [CommRing.mul_assoc (ofNat 4) (b ⊗ X), CommRing.mul_assoc b X (sq X), CommRing.mul_comm X (sq X)]; rfl
    have hr1 : (sq x ⊗ sq X) ⊗ sq X = sq (x ⊗ sq X) := by
      change ((x ⊗ x) ⊗ sq X) ⊗ sq X = (x ⊗ sq X) ⊗ (x ⊗ sq X); rw [mul_swap4 x (sq X) x (sq X), ← CommRing.mul_assoc]
    have hr3 : ofNat 2 ⊗ ((x ⊗ sq X) ⊗ (ofNat 2 ⊗ b)) = (ofNat 4 ⊗ (b ⊗ x)) ⊗ sq X := by
      rw [CommRing.mul_comm (x ⊗ sq X) (ofNat 2 ⊗ b), ← CommRing.mul_assoc (ofNat 2) (ofNat 2 ⊗ b), ← CommRing.mul_assoc (ofNat 2) (ofNat 2) b,
          ← ofNat_m 2 2, CommRing.mul_assoc (ofNat 4) b, ← CommRing.mul_assoc b x (sq X), ← CommRing.mul_assoc (ofNat 4) (b ⊗ x)]
    rw [hX3, hr1, hr3, add_swap4, CommRing.add_assoc (sq (x ⊗ sq X)), CommRing.add_left_neg, CommRing.add_zero,
        CommRing.add_comm (⊖((ofNat 4 ⊗ (b ⊗ x)) ⊗ sq X)) (ofNat 4 ⊗ (b ⊗ b)), ← CommRing.add_assoc]; rfl
  · let A := (x ⊗ sq X) ⊞ (sq x ⊗ X)
    have hb0 : ((sq x ⊗ sq X) ⊗ sq (X ⊟ x)) ⊞ (ofNat 4 ⊗ (cu x ⊗ cu X)) = sq A := by
      rw [sq_sub, sq_add]
      have h1 : sq (x ⊗ sq X) = (sq x ⊗ sq X) ⊗ sq X := by
        change (x ⊗ sq X) ⊗ (x ⊗ sq X) = (sq x ⊗ sq X) ⊗ sq X; rw [mul_swap4 x (sq X) x (sq X)]; exact (CommRing.mul_assoc (sq x) (sq X) (sq X)).symm
      have h2 : sq (sq x ⊗ X) = (sq x ⊗ sq X) ⊗ sq x := by
        change (sq x ⊗ X) ⊗ (sq x ⊗ X) = (sq x ⊗ sq X) ⊗ sq x
        rw [mul_swap4 (sq x) X (sq x) X]; change (sq x ⊗ sq x) ⊗ sq X = _
        rw [CommRing.mul_assoc (sq x) (sq x) (sq X), CommRing.mul_comm (sq x) (sq X), ← CommRing.mul_assoc, CommRing.mul_comm (sq x) (sq X)]
      have h3 : (x ⊗ sq X) ⊗ (sq x ⊗ X) = cu x ⊗ cu X := by rw [mul_swap4 x (sq X) (sq x) X, CommRing.mul_comm x (sq x)]; rfl
      have hmid : (sq x ⊗ sq X) ⊗ (ofNat 2 ⊗ (X ⊗ x)) = ofNat 2 ⊗ (cu x ⊗ cu X) := by
        rw [CommRing.mul_comm (sq x ⊗ sq X), CommRing.mul_assoc (ofNat 2), CommRing.mul_comm (X ⊗ x), mul_swap4 (sq x) (sq X) X x,
            CommRing.mul_comm (sq x) X, mul_swap4 X (sq x) (sq X) x, CommRing.mul_comm (X ⊗ sq X), CommRing.mul_comm X (sq X)]; rfl
      change ((sq x ⊗ sq X) ⊗ ((sq X ⊞ sq x) ⊞ (⊖(ofNat 2 ⊗ (X ⊗ x))))) ⊞ (ofNat 4 ⊗ (cu x ⊗ cu X)) = _
      rw [h1, h2, h3, ← CommRing.left_distrib (sq x ⊗ sq X), CommRing.left_distrib, m_neg, hmid, CommRing.add_assoc ((sq x ⊗ sq X) ⊗ (sq X ⊞ sq x)),
          show ofNat (R := R) 4 = ofNat 2 ⊞ ofNat 2 from ofNat_a 2 2, CommRing.right_distrib, ← CommRing.add_assoc (⊖(ofNat 2 ⊗ (cu x ⊗ cu X))), CommRing.add_left_neg, CommRing.zero_add]
    have hb1 : (⊖((ofNat 4 ⊗ (b ⊗ (X ⊞ x))) ⊗ sq (X ⊟ x))) ⊞ (ofNat 4 ⊗ (b ⊗ (cu x ⊞ cu X))) = ofNat 4 ⊗ (b ⊗ A) := by
      have hprod : (X ⊞ x) ⊗ sq (X ⊟ x) = (cu x ⊞ cu X) ⊟ A := by
        rw [sq_sub]; change (X ⊞ x) ⊗ ((sq X ⊞ sq x) ⊞ (⊖(ofNat 2 ⊗ (X ⊗ x)))) = (cu x ⊞ cu X) ⊞ (⊖A)
        rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib, m_neg, m_neg,
            CommRing.mul_comm X (sq X), CommRing.mul_comm x (sq x), CommRing.mul_comm X (sq x), two_m (X ⊗ x), CommRing.left_distrib X,
            CommRing.left_distrib x, ← CommRing.mul_assoc X X x, CommRing.mul_comm (X ⊗ X) x, CommRing.mul_comm X x, ← CommRing.mul_assoc x x X, neg_a, neg_a]
        change (((cu X ⊞ (sq x ⊗ X)) ⊞ ((⊖(x ⊗ sq X)) ⊞ (⊖(x ⊗ sq X)))) ⊞ (((x ⊗ sq X) ⊞ cu x) ⊞ ((⊖(sq x ⊗ X)) ⊞ (⊖(sq x ⊗ X))))) = (cu x ⊞ cu X) ⊞ (⊖A)
        rw [add_swap4 (cu X ⊞ (sq x ⊗ X)), CommRing.add_comm (x ⊗ sq X) (cu x), add_swap4 (cu X) (sq x ⊗ X) (cu x) (x ⊗ sq X),
            add_swap4 (⊖(x ⊗ sq X)) (⊖(x ⊗ sq X)) (⊖(sq x ⊗ X)) (⊖(sq x ⊗ X)), ← neg_a (x ⊗ sq X) (sq x ⊗ X),
            CommRing.add_comm (sq x ⊗ X) (x ⊗ sq X)]
        change ((cu X ⊞ cu x) ⊞ A) ⊞ ((⊖A) ⊞ (⊖A)) = (cu x ⊞ cu X) ⊞ (⊖A)
        rw [CommRing.add_assoc (cu X ⊞ cu x), ← CommRing.add_assoc A (⊖A) (⊖A), add_rn, CommRing.zero_add, CommRing.add_comm (cu X) (cu x)]
      have hc : (cu x ⊞ cu X) ⊟ ((X ⊞ x) ⊗ sq (X ⊟ x)) = A := by
        rw [hprod]; change (cu x ⊞ cu X) ⊞ (⊖((cu x ⊞ cu X) ⊞ (⊖A))) = A; rw [neg_a, neg_neg, ← CommRing.add_assoc, add_rn, CommRing.zero_add]
      rw [← hc, CommRing.mul_assoc (ofNat 4) (b ⊗ (X ⊞ x)), CommRing.mul_assoc b (X ⊞ x), ← m_neg (ofNat 4), ← m_neg b, ← CommRing.left_distrib (ofNat 4), ← CommRing.left_distrib b, CommRing.add_comm]; rfl
    have hqP : ((((sq x ⊗ sq X) ⊟ (ofNat 4 ⊗ (b ⊗ X))) ⊟ (ofNat 4 ⊗ (b ⊗ x))) ⊗ sq (X ⊟ x))
        = ((sq x ⊗ sq X) ⊗ sq (X ⊟ x)) ⊞ (⊖((ofNat 4 ⊗ (b ⊗ (X ⊞ x))) ⊗ sq (X ⊟ x))) := by
      change (((sq x ⊗ sq X) ⊞ (⊖(ofNat 4 ⊗ (b ⊗ X)))) ⊞ (⊖(ofNat 4 ⊗ (b ⊗ x)))) ⊗ sq (X ⊟ x) = _
      rw [CommRing.add_assoc (sq x ⊗ sq X), ← neg_a, ← CommRing.left_distrib (ofNat 4), ← CommRing.left_distrib b, CommRing.right_distrib, neg_m]
    have h4p : ofNat 4 ⊗ ((cu x ⊞ b) ⊗ (cu X ⊞ b)) = (ofNat 4 ⊗ (cu x ⊗ cu X)) ⊞ ((ofNat 4 ⊗ (b ⊗ (cu x ⊞ cu X))) ⊞ (ofNat 4 ⊗ sq b)) := by
      rw [CommRing.right_distrib (cu x) b (cu X ⊞ b), CommRing.left_distrib (cu x), CommRing.left_distrib b, CommRing.mul_comm (cu x) b,
          CommRing.add_assoc (cu x ⊗ cu X), ← CommRing.add_assoc (b ⊗ cu x) (b ⊗ cu X), ← CommRing.left_distrib b (cu x) (cu X), CommRing.left_distrib (ofNat 4), CommRing.left_distrib (ofNat 4)]; rfl
    rw [hqP, h4p, sq_add A (ofNat 2 ⊗ b), h2b2, CommRing.mul_comm A (ofNat 2 ⊗ b), ← CommRing.mul_assoc (ofNat 2) (ofNat 2 ⊗ b),
        ← CommRing.mul_assoc (ofNat 2) (ofNat 2) b, ← ofNat_m 2 2, CommRing.mul_assoc (ofNat 4) b A, CommRing.add_assoc ((sq x ⊗ sq X) ⊗ sq (X ⊟ x)),
        ← CommRing.add_assoc (⊖((ofNat 4 ⊗ (b ⊗ (X ⊞ x))) ⊗ sq (X ⊟ x))) (ofNat 4 ⊗ (cu x ⊗ cu X)),
        CommRing.add_comm (⊖((ofNat 4 ⊗ (b ⊗ (X ⊞ x))) ⊗ sq (X ⊟ x))) (ofNat 4 ⊗ (cu x ⊗ cu X)), CommRing.add_assoc (ofNat 4 ⊗ (cu x ⊗ cu X)),
        ← CommRing.add_assoc ((sq x ⊗ sq X) ⊗ sq (X ⊟ x)), hb0, ← CommRing.add_assoc (⊖((ofNat 4 ⊗ (b ⊗ (X ⊞ x))) ⊗ sq (X ⊟ x))), hb1, CommRing.add_comm (ofNat 4 ⊗ (b ⊗ A)), ← CommRing.add_assoc]
  · rw [neg_m_neg, mul_swap4 (ofNat 4) b (ofNat 4) (cu x ⊞ b), ← ofNat_m 4 4]

/-- Theorem 2: Exact Cubic-Norm Resultant Square & Doubling-Map 8-Torsion Norms over ANY CommRing R. -/
theorem cubic_norm_doubling_8torsion_law (b x : R) :
    (cubicNorm b (⊖(ofNat 4 ⊗ (b ⊗ x))) (⊖(ofNat 4 ⊗ b)) (sq x) = sq (b ⊗ (cu x ⊟ (ofNat 8 ⊗ b)))) ∧
    (cubicNorm b (⊖(ofNat 2 ⊗ b)) O x = sq b ⊗ (cu x ⊟ (ofNat 8 ⊗ b))) ∧
    (cubicNorm b (ofNat 2 ⊗ b) (sq x) x = ⊖(b ⊗ ((cu x ⊞ b) ⊗ (cu x ⊟ (ofNat 8 ⊗ b))))) := by
  have h2c : cu (ofNat (R := R) 2) = ofNat 8 := by change (ofNat 2 ⊗ ofNat 2) ⊗ ofNat 2 = _; rw [← ofNat_m 2 2, ← ofNat_m 4 2]
  have h4c : cu (ofNat (R := R) 4) = ofNat 64 := by change (ofNat 4 ⊗ ofNat 4) ⊗ ofNat 4 = _; rw [← ofNat_m 4 4, ← ofNat_m 16 4]
  refine ⟨?_, ?_, ?_⟩
  · unfold cubicNorm; rw [cu_neg, cu_neg, cu_mul, cu_mul, cu_mul, h4c, sq_cu]
    have ht1 : cu b ⊗ cu x = sq b ⊗ (b ⊗ cu x) := CommRing.mul_assoc (sq b) b (cu x)
    have ht2 : ⊖(b ⊗ (⊖(ofNat 64 ⊗ cu b))) = ofNat 64 ⊗ (sq b ⊗ sq b) := by
      rw [m_neg, neg_neg, CommRing.mul_comm b (ofNat 64 ⊗ cu b), CommRing.mul_assoc (ofNat 64)]
      change ofNat 64 ⊗ (((b ⊗ b) ⊗ b) ⊗ b) = ofNat 64 ⊗ ((b ⊗ b) ⊗ (b ⊗ b)); rw [CommRing.mul_assoc (b ⊗ b) b b]
    have ht4 : ofNat 3 ⊗ (b ⊗ ((⊖(ofNat 4 ⊗ (b ⊗ x))) ⊗ ((⊖(ofNat 4 ⊗ b)) ⊗ sq x))) = ofNat 48 ⊗ (sq b ⊗ (b ⊗ cu x)) := by
      rw [neg_m (ofNat 4 ⊗ b) (sq x), m_neg (⊖(ofNat 4 ⊗ (b ⊗ x))), neg_m (ofNat 4 ⊗ (b ⊗ x)), neg_neg,
          CommRing.mul_assoc (ofNat 4) b (sq x), mul_swap4 (ofNat 4) (b ⊗ x) (ofNat 4) (b ⊗ sq x), ← ofNat_m 4 4, CommRing.mul_comm b (ofNat 16 ⊗ _),
          CommRing.mul_assoc (ofNat 16) _ b, ← CommRing.mul_assoc (ofNat 3) (ofNat 16), ← ofNat_m 3 16, mul_swap4 b x b (sq x), CommRing.mul_comm x (sq x)]
      change ofNat 48 ⊗ ((sq b ⊗ cu x) ⊗ b) = _; rw [CommRing.mul_assoc (sq b) (cu x) b, CommRing.mul_comm (cu x) b]
    change (((⊖(ofNat 64 ⊗ (cu b ⊗ cu x))) ⊞ (⊖(b ⊗ (⊖(ofNat 64 ⊗ cu b))))) ⊞ (sq b ⊗ sq (cu x))) ⊞ _ = _
    rw [ht1, ht2, ht4, CommRing.add_assoc (⊖(ofNat 64 ⊗ _)) (ofNat 64 ⊗ _), CommRing.add_assoc (⊖(ofNat 64 ⊗ _)),
        CommRing.add_comm ((ofNat 64 ⊗ (sq b ⊗ sq b)) ⊞ _), ← CommRing.add_assoc (⊖(ofNat 64 ⊗ _)),
        show (⊖(ofNat 64 ⊗ (sq b ⊗ (b ⊗ cu x)))) ⊞ (ofNat 48 ⊗ (sq b ⊗ (b ⊗ cu x))) = ⊖(ofNat 16 ⊗ (sq b ⊗ (b ⊗ cu x))) from by
          rw [show ofNat (R := R) 64 = ofNat 16 ⊞ ofNat 48 from ofNat_a 16 48, CommRing.right_distrib, neg_a, CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero]]
    change _ = (b ⊗ (cu x ⊟ (ofNat 8 ⊗ b))) ⊗ (b ⊗ (cu x ⊟ (ofNat 8 ⊗ b)))
    rw [mul_swap4 b _ b _, show (cu x ⊟ (ofNat 8 ⊗ b)) ⊗ (cu x ⊟ (ofNat 8 ⊗ b)) = sq (cu x ⊟ (ofNat 8 ⊗ b)) from rfl,
        sq_sub, show sq (ofNat 8 ⊗ b) = ofNat 64 ⊗ sq b from by change (ofNat 8 ⊗ b) ⊗ (ofNat 8 ⊗ b) = _; rw [mul_swap4 (ofNat 8) b (ofNat 8) b, ← ofNat_m 8 8]; rfl]
    change _ = sq b ⊗ ((sq (cu x) ⊞ (ofNat 64 ⊗ sq b)) ⊞ (⊖(ofNat 2 ⊗ (cu x ⊗ (ofNat 8 ⊗ b)))))
    rw [CommRing.left_distrib (sq b), CommRing.left_distrib (sq b), m_neg, CommRing.mul_comm (sq b) (ofNat 64 ⊗ sq b),
        CommRing.mul_assoc (ofNat 64) (sq b) (sq b), CommRing.mul_comm (cu x) (ofNat 8 ⊗ b), ← CommRing.mul_assoc (ofNat 2) (ofNat 8 ⊗ b),
        ← CommRing.mul_assoc (ofNat 2) (ofNat 8) b, ← ofNat_m 2 8, CommRing.mul_assoc (ofNat 16) b (cu x), CommRing.mul_comm (sq b) (ofNat 16 ⊗ _),
        CommRing.mul_assoc (ofNat 16) (b ⊗ cu x) (sq b), CommRing.mul_comm (b ⊗ cu x) (sq b), CommRing.add_comm ((sq b ⊗ sq (cu x)) ⊞ _), CommRing.add_comm (sq b ⊗ sq (cu x))]
  · unfold cubicNorm
    change (((cu (⊖(ofNat 2 ⊗ b)) ⊞ (⊖(b ⊗ ((O ⊗ O) ⊗ O)))) ⊞ (sq b ⊗ cu x)) ⊞ (ofNat 3 ⊗ (b ⊗ ((⊖(ofNat 2 ⊗ b)) ⊗ (O ⊗ x))))) = sq b ⊗ (cu x ⊞ (⊖(ofNat 8 ⊗ b)))
    rw [z_mul O, z_mul O, mul_z b, z_mul x, mul_z (⊖(ofNat 2 ⊗ b)), mul_z b, mul_z (ofNat 3),
        show (⊖(O : R)) = O from by have h := add_rn (O : R); rw [CommRing.zero_add] at h; exact h,
        CommRing.add_zero, CommRing.add_zero, cu_neg, cu_mul, h2c, CommRing.left_distrib, m_neg, CommRing.add_comm]
    apply congrArg (fun u => (sq b ⊗ cu x) ⊞ (⊖u))
    change ofNat 8 ⊗ ((b ⊗ b) ⊗ b) = (b ⊗ b) ⊗ (ofNat 8 ⊗ b)
    rw [CommRing.mul_comm (b ⊗ b) (ofNat 8 ⊗ b), CommRing.mul_assoc (ofNat 8) b (b ⊗ b), CommRing.mul_comm b (b ⊗ b)]
  · unfold cubicNorm; rw [cu_mul, h2c, sq_cu]
    have ht4 : ofNat 3 ⊗ (b ⊗ ((ofNat 2 ⊗ b) ⊗ (sq x ⊗ x))) = ofNat 6 ⊗ (sq b ⊗ cu x) := by
      rw [CommRing.mul_comm (ofNat 2 ⊗ b) (sq x ⊗ x), ← CommRing.mul_assoc b (sq x ⊗ x), CommRing.mul_comm (b ⊗ (sq x ⊗ x)) (ofNat 2 ⊗ b),
          ← CommRing.mul_assoc (ofNat 3) (ofNat 2 ⊗ b), ← CommRing.mul_assoc (ofNat 3) (ofNat 2) b, ← ofNat_m 3 2]
      change (ofNat 6 ⊗ b) ⊗ (b ⊗ cu x) = _; rw [CommRing.mul_assoc (ofNat 6) b (b ⊗ cu x), ← CommRing.mul_assoc b b (cu x)]; rfl
    change (((ofNat 8 ⊗ cu b) ⊞ (⊖(b ⊗ sq (cu x)))) ⊞ (sq b ⊗ cu x)) ⊞ _ = ⊖(b ⊗ ((cu x ⊞ b) ⊗ (cu x ⊞ (⊖(ofNat 8 ⊗ b)))))
    rw [ht4, CommRing.add_assoc ((ofNat 8 ⊗ cu b) ⊞ _),
        show (sq b ⊗ cu x) ⊞ (ofNat 6 ⊗ (sq b ⊗ cu x)) = ofNat 7 ⊗ (sq b ⊗ cu x) from by
          rw [show ofNat (R := R) 7 = ofNat 1 ⊞ ofNat 6 from ofNat_a 1 6, CommRing.right_distrib, one_m],
        CommRing.right_distrib (cu x) b, CommRing.left_distrib (cu x), CommRing.left_distrib b (cu x) (⊖(ofNat 8 ⊗ b)),
        m_neg (cu x), m_neg b, CommRing.left_distrib b, CommRing.left_distrib b, CommRing.left_distrib b, m_neg b, m_neg b, neg_a, neg_a, neg_a, neg_neg, neg_neg]
    have h8x : b ⊗ (cu x ⊗ (ofNat 8 ⊗ b)) = ofNat 8 ⊗ (sq b ⊗ cu x) := by
      rw [CommRing.mul_comm (cu x) (ofNat 8 ⊗ b), CommRing.mul_assoc (ofNat 8) b (cu x), CommRing.mul_comm b (ofNat 8 ⊗ _), CommRing.mul_assoc (ofNat 8), CommRing.mul_comm (b ⊗ cu x) b, ← CommRing.mul_assoc b b (cu x)]; rfl
    have h8b : b ⊗ (b ⊗ (ofNat 8 ⊗ b)) = ofNat 8 ⊗ cu b := by
      rw [CommRing.mul_comm b (ofNat 8 ⊗ b), CommRing.mul_assoc (ofNat 8) b b, CommRing.mul_comm b (ofNat 8 ⊗ _), CommRing.mul_assoc (ofNat 8)]; rfl
    rw [h8x, h8b, ← CommRing.mul_assoc b b (cu x)]; change _ = (⊖(b ⊗ sq (cu x)) ⊞ (ofNat 8 ⊗ (sq b ⊗ cu x))) ⊞ ((⊖(sq b ⊗ cu x)) ⊞ (ofNat 8 ⊗ cu b))
    rw [CommRing.add_assoc (⊖(b ⊗ sq (cu x))), ← CommRing.add_assoc (ofNat 8 ⊗ (sq b ⊗ cu x)) (⊖(sq b ⊗ cu x)),
        show (ofNat 8 ⊗ (sq b ⊗ cu x)) ⊞ (⊖(sq b ⊗ cu x)) = ofNat 7 ⊗ (sq b ⊗ cu x) from by
          rw [show ofNat (R := R) 8 = ofNat 7 ⊞ ofNat 1 from ofNat_a 7 1, CommRing.right_distrib, one_m, CommRing.add_assoc, add_rn, CommRing.add_zero],
        CommRing.add_comm (ofNat 7 ⊗ (sq b ⊗ cu x)) (ofNat 8 ⊗ cu b), ← CommRing.add_assoc (⊖(b ⊗ sq (cu x))), CommRing.add_comm (⊖(b ⊗ sq (cu x))) (ofNat 8 ⊗ cu b)]

/-- Theorem 3: Closed-Form K_2 Square-Root Law & General (3, 2, 1) 4-Torsion Halving Master Law. -/
theorem k2_sqrt_and_general_321_halving_master (p0 p1 a0 a1 r g2 g3 lin a u4 : R)
    (hr : sq r = (sq a0 ⊟ (p1 ⊗ (a0 ⊗ a1))) ⊞ (p0 ⊗ sq a1)) (h321 : (g2 ⊗ sq lin) ⊟ g3 = sq a ⊗ sq u4) :
    let tr2r := ((ofNat 2 ⊗ a0) ⊟ (p1 ⊗ a1)) ⊞ (ofNat 2 ⊗ r)
    ((sq (a0 ⊞ r) ⊟ (p0 ⊗ sq a1) = tr2r ⊗ a0) ∧ ((ofNat 2 ⊗ ((a0 ⊞ r) ⊗ a1)) ⊟ (p1 ⊗ sq a1) = tr2r ⊗ a1)) ∧
    (sq (g2 ⊗ lin) ⊟ (g2 ⊗ g3) = g2 ⊗ (sq a ⊗ sq u4)) := by
  dsimp only; refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [sq_add, hr]
    change (((sq a0 ⊞ ((sq a0 ⊞ (⊖(p1 ⊗ (a0 ⊗ a1)))) ⊞ (p0 ⊗ sq a1))) ⊞ (ofNat 2 ⊗ (a0 ⊗ r))) ⊞ (⊖(p0 ⊗ sq a1))) = (((ofNat 2 ⊗ a0) ⊞ (⊖(p1 ⊗ a1))) ⊞ (ofNat 2 ⊗ r)) ⊗ a0
    rw [CommRing.add_assoc (sq a0 ⊞ _) (ofNat 2 ⊗ (a0 ⊗ r)), CommRing.add_comm (ofNat 2 ⊗ (a0 ⊗ r)), ← CommRing.add_assoc (sq a0 ⊞ _),
        CommRing.add_assoc (sq a0) _ (⊖(p0 ⊗ sq a1)), CommRing.add_assoc (sq a0 ⊞ (⊖(p1 ⊗ (a0 ⊗ a1)))) (p0 ⊗ sq a1) (⊖(p0 ⊗ sq a1)), add_rn, CommRing.add_zero,
        ← CommRing.add_assoc (sq a0) (sq a0), ← two_m (sq a0), CommRing.right_distrib, CommRing.right_distrib, neg_m]
    change ((ofNat 2 ⊗ (a0 ⊗ a0)) ⊞ (⊖(p1 ⊗ (a0 ⊗ a1)))) ⊞ (ofNat 2 ⊗ (a0 ⊗ r)) = _
    rw [← CommRing.mul_assoc (ofNat 2) a0 a0, CommRing.mul_comm a0 a1, ← CommRing.mul_assoc p1 a1 a0, CommRing.mul_comm a0 r, ← CommRing.mul_assoc (ofNat 2) r a0]
  · change (ofNat 2 ⊗ ((a0 ⊞ r) ⊗ a1)) ⊞ (⊖(p1 ⊗ sq a1)) = (((ofNat 2 ⊗ a0) ⊞ (⊖(p1 ⊗ a1))) ⊞ (ofNat 2 ⊗ r)) ⊗ a1
    rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib, neg_m,
        CommRing.mul_assoc (ofNat 2) a0 a1, CommRing.mul_assoc (ofNat 2) r a1, CommRing.mul_assoc p1 a1 a1,
        CommRing.add_assoc (ofNat 2 ⊗ (a0 ⊗ a1)), CommRing.add_comm (ofNat 2 ⊗ (r ⊗ a1)), ← CommRing.add_assoc]; rfl
  · rw [← congrArg (fun u => g2 ⊗ u) h321]
    change (g2 ⊗ lin) ⊗ (g2 ⊗ lin) ⊞ (⊖(g2 ⊗ g3)) = g2 ⊗ ((g2 ⊗ (lin ⊗ lin)) ⊞ (⊖g3))
    rw [CommRing.left_distrib, m_neg, mul_swap4 g2 lin g2 lin, ← CommRing.mul_assoc g2 g2 (lin ⊗ lin)]

/-- Theorem 4: Cartier-Manin mu_3-Conjugation Trace and Determinant Invariance over ANY CommRing R. -/
theorem cartier_manin_mu3_conjugation_invariance (m00 m01 m10 m11 z : R) (hz : cu z = I) :
    (m00 ⊞ m11 = m00 ⊞ m11) ∧ ((m00 ⊗ m11) ⊟ ((z ⊗ m01) ⊗ (sq z ⊗ m10)) = (m00 ⊗ m11) ⊟ (m01 ⊗ m10)) := by
  refine ⟨rfl, ?_⟩
  rw [mul_swap4 z m01 (sq z) m10, CommRing.mul_comm z (sq z)]
  change (m00 ⊗ m11) ⊟ (cu z ⊗ (m01 ⊗ m10)) = _; rw [hz, CommRing.one_mul]

end RingLaws

private theorem add_assoc_n (a b c : Nat) : (a + b) + c = a + (b + c) := by induction c with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih
private theorem zero_add_n (a : Nat) : 0 + a = a := by induction a with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih
private theorem succ_add_n (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by induction b with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih
private theorem add_comm_n (a b : Nat) : a + b = b + a := by induction b with | zero => exact (zero_add_n a).symm | succ _ ih => rw [succ_add_n]; exact congrArg Nat.succ ih
private theorem mul_add_n (a b c : Nat) : a * (b + c) = a * b + a * c := by induction c with | zero => rfl | succ k ih => change a * (b + k) + a = a * b + (a * k + a); rw [ih, add_assoc_n]
private theorem add_rc_n {a b c : Nat} (h : a + c = b + c) : a = b := by induction c with | zero => exact h | succ _ ih => exact ih (Nat.succ.inj h)

/-- Theorem 5: Cartier-Manin Exponent Divisibility: a + 2 b = 3 r => 3 | (2 a + b). -/
theorem cartier_manin_exponent_divisibility_by_3 (a b r q : Nat)
    (h1 : a + 2 * b = 3 * r) (h2 : r + q = a + b) : 2 * a + b = 3 * q := by
  have h2x : ∀ x : Nat, 2 * x = x + x := fun x => by
    induction x with | zero => rfl | succ k ih =>
      change Nat.succ (Nat.succ (2 * k)) = Nat.succ ((Nat.succ k) + k); rw [ih, succ_add_n k k]
  have h3x : ∀ x : Nat, 3 * x = (x + x) + x := fun x => by
    induction x with | zero => rfl | succ k ih =>
      change Nat.succ (Nat.succ (Nat.succ (3 * k))) = Nat.succ ((Nat.succ ((Nat.succ k) + k)) + k)
      rw [ih, succ_add_n ((Nat.succ k) + k) k, succ_add_n k k, succ_add_n (k + k) k]
  have h3ab : (a + 2 * b) + (2 * a + b) = 3 * (a + b) := by
    rw [h2x b, h2x a, mul_add_n, h3x a, h3x b, add_assoc_n a (b + b), ← add_assoc_n (b + b) (a + a) b,
        add_comm_n (b + b) (a + a), add_assoc_n (a + a) (b + b) b, ← add_assoc_n a (a + a), add_comm_n a (a + a)]
  rw [h1, ← h2, mul_add_n, add_comm_n (3 * r) (2 * a + b), add_comm_n (3 * r) (3 * q)] at h3ab
  exact add_rc_n h3ab

end PaperXXXIII.FourTorsionAndSylowHalving
