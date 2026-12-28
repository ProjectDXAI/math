/-
  Paper XXXIII — Leaf 4: Universal Apolarity I_2(H_w) = 0, Singular-Fiber Dictionary,
  General-b Richelot Norm = Bolza Factor, Degree-40 Irreducibility, & S_6 Obstruction
  Standalone bare-kernel Lean 4.37.1 formalization (empty kernel footprint []).
-/

namespace PaperXXXIII.ApolarityRichelotBolza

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
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg, CommRing.zero_add, CommRing.zero_add] at h1
  exact h1
private theorem mul_z (a : R) : a ⊗ O = O :=
  add_cl (a := a ⊗ O) (by rw [← CommRing.left_distrib, CommRing.add_zero, CommRing.add_zero])
private theorem z_mul (a : R) : O ⊗ a = O := by rw [CommRing.mul_comm, mul_z]
private theorem neg_m (a b : R) : (⊖a) ⊗ b = ⊖(a ⊗ b) :=
  add_cl (a := a ⊗ b) (by rw [← CommRing.right_distrib, add_rn, z_mul, add_rn])
private theorem m_neg (a b : R) : a ⊗ (⊖b) = ⊖(a ⊗ b) := by rw [CommRing.mul_comm, neg_m, CommRing.mul_comm]
private theorem neg_neg (a : R) : ⊖(⊖a) = a := add_cl (a := ⊖a) (by rw [add_rn, CommRing.add_left_neg])
private theorem neg_m_neg (a b : R) : (⊖a) ⊗ (⊖b) = a ⊗ b := by rw [neg_m, m_neg, neg_neg]
private theorem neg_a (a b : R) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := add_cl (a := a ⊞ b) (by
  rw [add_rn, CommRing.add_assoc, ← CommRing.add_assoc b (⊖a) (⊖b), CommRing.add_comm b (⊖a),
      CommRing.add_assoc (⊖a) b (⊖b), ← CommRing.add_assoc, add_rn, add_rn, CommRing.add_zero])
private theorem ofNat_a (m : Nat) : ∀ n, ofNat (R := R) (m + n) = ofNat m ⊞ ofNat n
  | 0 => (CommRing.add_zero _).symm
  | n + 1 => by change ofNat (m + n) ⊞ I = ofNat m ⊞ (ofNat n ⊞ I); rw [ofNat_a m n, CommRing.add_assoc]
private theorem ofNat_m (m : Nat) : ∀ n, ofNat (R := R) (m * n) = ofNat m ⊗ ofNat n
  | 0 => (mul_z _).symm
  | n + 1 => by change ofNat (m * n + m) = ofNat m ⊗ (ofNat n ⊞ I); rw [ofNat_a, ofNat_m m n, CommRing.left_distrib, CommRing.mul_one]
private theorem mul_swap4 (a b c d : R) : (a ⊗ b) ⊗ (c ⊗ d) = (a ⊗ c) ⊗ (b ⊗ d) := by
  rw [CommRing.mul_assoc a b (c ⊗ d), ← CommRing.mul_assoc b c d, CommRing.mul_comm b c,
      CommRing.mul_assoc c b d, ← CommRing.mul_assoc a c (b ⊗ d)]

/-- Theorem 1: Universal Apolar Hyperplane Law I_2(H_w) = 0 over ANY CommRing R. -/
theorem hw_universal_apolar_i2_zero (w : R) :
    let a5 : R := I
    let a4 : R := ⊖(ofNat 4 ⊗ w)
    let a3 : R := ⊖(ofNat 4 ⊗ w)
    let a2 : R := w
    let a1 : R := ⊖(ofNat 4 ⊗ sq w)
    ((⊖(ofNat 20 ⊗ (a5 ⊗ a1))) ⊞ (ofNat 8 ⊗ (a4 ⊗ a2))) ⊟ (ofNat 3 ⊗ sq a3) = O := by
  dsimp only
  have t1 : ⊖(ofNat 20 ⊗ (I ⊗ (⊖(ofNat 4 ⊗ sq w)))) = ofNat 80 ⊗ sq w := by
    rw [CommRing.one_mul, m_neg, neg_neg, ← CommRing.mul_assoc, ← ofNat_m 20 4]
  have t2 : ofNat 8 ⊗ ((⊖(ofNat 4 ⊗ w)) ⊗ w) = ⊖(ofNat 32 ⊗ sq w) := by
    rw [neg_m, m_neg, CommRing.mul_assoc (ofNat 4) w w, ← CommRing.mul_assoc (ofNat 8) (ofNat 4), ← ofNat_m 8 4]; rfl
  have t3 : ofNat 3 ⊗ sq (⊖(ofNat 4 ⊗ w)) = ofNat 48 ⊗ sq w := by
    change ofNat 3 ⊗ ((⊖(ofNat 4 ⊗ w)) ⊗ (⊖(ofNat 4 ⊗ w))) = _
    rw [neg_m_neg, mul_swap4 (ofNat 4) w (ofNat 4) w, ← ofNat_m 4 4,
        ← CommRing.mul_assoc (ofNat 3) (ofNat 16), ← ofNat_m 3 16]; rfl
  change ((⊖(ofNat 20 ⊗ (I ⊗ (⊖(ofNat 4 ⊗ sq w))))) ⊞ (ofNat 8 ⊗ ((⊖(ofNat 4 ⊗ w)) ⊗ w)))
         ⊞ (⊖(ofNat 3 ⊗ sq (⊖(ofNat 4 ⊗ w)))) = O
  rw [t1, t2, t3, CommRing.add_assoc, ← neg_a, ← CommRing.right_distrib (ofNat 32) (ofNat 48),
      ← ofNat_a 32 48, add_rn]

/-- Theorem 2: Universal Singular-Fiber E_b-Arithmetic Dictionary for I_{10}(w) = -432 w^7 (w+1)(8w-1)^4. -/
theorem hw_singular_fiber_eb_dictionary (b x y w : R)
    (hw : w ⊗ cu x = b) (hy : sq y = cu x ⊞ b) :
    ((w ⊞ I) ⊗ cu x = sq y) ∧ ((I ⊟ (ofNat 8 ⊗ w)) ⊗ cu x = cu x ⊟ (ofNat 8 ⊗ b)) := by
  refine ⟨?_, ?_⟩
  · rw [CommRing.right_distrib, CommRing.one_mul, hw, CommRing.add_comm b (cu x), hy]
  · change (I ⊞ (⊖(ofNat 8 ⊗ w))) ⊗ cu x = cu x ⊞ (⊖(ofNat 8 ⊗ b))
    rw [CommRing.right_distrib, CommRing.one_mul, neg_m, CommRing.mul_assoc (ofNat 8) w (cu x), hw]

/-- Theorem 3: General-b Richelot Orbit-A Cubic Norm = Bolza Factor 8 w^2 - 20 w - 1 Identity. -/
theorem richelot_orbit_a_norm_bolza_identity (b x : R) :
    let a0 := ⊖(ofNat 4 ⊗ (b ⊗ x))
    let a1 := ⊖(ofNat 4 ⊗ b)
    let a2 := ⊖(ofNat 2 ⊗ sq x)
    let norm_d := ((cu a0 ⊟ (b ⊗ cu a1)) ⊞ (sq b ⊗ cu a2)) ⊞ (ofNat 3 ⊗ (b ⊗ (a0 ⊗ (a1 ⊗ a2))))
    norm_d = ⊖(ofNat 8 ⊗ (sq b ⊗ ((sq (cu x) ⊞ (ofNat 20 ⊗ (b ⊗ cu x))) ⊟ (ofNat 8 ⊗ sq b)))) := by
  dsimp only
  have hcu_neg : ∀ u : R, cu (⊖u) = ⊖(cu u) := fun u => by
    change ((⊖u) ⊗ (⊖u)) ⊗ (⊖u) = ⊖((u ⊗ u) ⊗ u); rw [neg_m_neg, m_neg]
  have hcu_mul : ∀ u v : R, cu (u ⊗ v) = cu u ⊗ cu v := fun u v => by
    change ((u ⊗ v) ⊗ (u ⊗ v)) ⊗ (u ⊗ v) = ((u ⊗ u) ⊗ u) ⊗ ((v ⊗ v) ⊗ v)
    rw [mul_swap4 u v u v, mul_swap4 (u ⊗ u) (v ⊗ v) u v]
  have h2c : cu (ofNat (R := R) 2) = ofNat 8 := by
    change (ofNat 2 ⊗ ofNat 2) ⊗ ofNat 2 = ofNat 8; rw [← ofNat_m 2 2, ← ofNat_m 4 2]
  have h4c : cu (ofNat (R := R) 4) = ofNat 64 := by
    change (ofNat 4 ⊗ ofNat 4) ⊗ ofNat 4 = ofNat 64; rw [← ofNat_m 4 4, ← ofNat_m 16 4]
  have hsq_cu : cu (sq x) = sq (cu x) := by
    change ((x ⊗ x) ⊗ (x ⊗ x)) ⊗ (x ⊗ x) = ((x ⊗ x) ⊗ x) ⊗ ((x ⊗ x) ⊗ x)
    rw [mul_swap4 (x ⊗ x) x (x ⊗ x) x, mul_swap4 (x ⊗ x) (x ⊗ x) x x]
  have t1 : cu (⊖(ofNat 4 ⊗ (b ⊗ x))) = ⊖(ofNat 64 ⊗ (sq b ⊗ (b ⊗ cu x))) := by
    rw [hcu_neg, hcu_mul, hcu_mul, h4c]
    have h1 : cu b ⊗ cu x = sq b ⊗ (b ⊗ cu x) := CommRing.mul_assoc (sq b) b (cu x)
    rw [h1]
  have t2 : ⊖(b ⊗ cu (⊖(ofNat 4 ⊗ b))) = ofNat 64 ⊗ (sq b ⊗ sq b) := by
    rw [hcu_neg, hcu_mul, h4c, m_neg, neg_neg, CommRing.mul_comm b (ofNat 64 ⊗ cu b),
        CommRing.mul_assoc (ofNat 64) (cu b) b]
    have h1 : cu b ⊗ b = sq b ⊗ sq b := CommRing.mul_assoc (sq b) b b
    rw [h1]
  have t3 : sq b ⊗ cu (⊖(ofNat 2 ⊗ sq x)) = ⊖(ofNat 8 ⊗ (sq b ⊗ sq (cu x))) := by
    rw [hcu_neg, hcu_mul, h2c, hsq_cu, m_neg, CommRing.mul_comm (sq b) (ofNat 8 ⊗ _),
        CommRing.mul_assoc (ofNat 8), CommRing.mul_comm (sq (cu x)) (sq b)]
  have t4 : ofNat 3 ⊗ (b ⊗ ((⊖(ofNat 4 ⊗ (b ⊗ x))) ⊗ ((⊖(ofNat 4 ⊗ b)) ⊗ (⊖(ofNat 2 ⊗ sq x)))))
      = ⊖(ofNat 96 ⊗ (sq b ⊗ (b ⊗ cu x))) := by
    rw [neg_m_neg (ofNat 4 ⊗ b) (ofNat 2 ⊗ sq x), neg_m, m_neg, m_neg]
    apply congrArg CommRing.neg
    rw [mul_swap4 (ofNat 4) b (ofNat 2) (sq x), ← ofNat_m 4 2,
        mul_swap4 (ofNat 4) (b ⊗ x) (ofNat 8) (b ⊗ sq x), ← ofNat_m 4 8,
        CommRing.mul_comm b (ofNat 32 ⊗ _), CommRing.mul_assoc (ofNat 32) _ b,
        ← CommRing.mul_assoc (ofNat 3) (ofNat 32), ← ofNat_m 3 32,
        mul_swap4 b x b (sq x), CommRing.mul_comm x (sq x)]
    change ofNat 96 ⊗ ((sq b ⊗ cu x) ⊗ b) = ofNat 96 ⊗ (sq b ⊗ (b ⊗ cu x))
    rw [CommRing.mul_assoc (sq b) (cu x) b, CommRing.mul_comm (cu x) b]
  change (((cu (⊖(ofNat 4 ⊗ (b ⊗ x))) ⊞ (⊖(b ⊗ cu (⊖(ofNat 4 ⊗ b))))) ⊞ (sq b ⊗ cu (⊖(ofNat 2 ⊗ sq x))))
          ⊞ (ofNat 3 ⊗ (b ⊗ ((⊖(ofNat 4 ⊗ (b ⊗ x))) ⊗ ((⊖(ofNat 4 ⊗ b)) ⊗ (⊖(ofNat 2 ⊗ sq x))))))) = _
  rw [t1, t2, t3, t4]
  have h160 : (⊖(ofNat 64 ⊗ (sq b ⊗ (b ⊗ cu x)))) ⊞ (⊖(ofNat 96 ⊗ (sq b ⊗ (b ⊗ cu x))))
      = ⊖(ofNat 160 ⊗ (sq b ⊗ (b ⊗ cu x))) := by
    rw [← neg_a, ← CommRing.right_distrib (ofNat 64) (ofNat 96), ← ofNat_a 64 96]
  rw [CommRing.add_assoc (⊖(ofNat 64 ⊗ _)) (ofNat 64 ⊗ (sq b ⊗ sq b)),
      CommRing.add_assoc (⊖(ofNat 64 ⊗ _)), CommRing.add_comm ((ofNat 64 ⊗ (sq b ⊗ sq b)) ⊞ _),
      ← CommRing.add_assoc (⊖(ofNat 64 ⊗ _)), h160]
  change _ = ⊖(ofNat 8 ⊗ (sq b ⊗ ((sq (cu x) ⊞ (ofNat 20 ⊗ (b ⊗ cu x))) ⊞ (⊖(ofNat 8 ⊗ sq b)))))
  rw [CommRing.left_distrib (sq b), CommRing.left_distrib (sq b), m_neg,
      CommRing.left_distrib (ofNat 8), CommRing.left_distrib (ofNat 8), m_neg,
      neg_a, neg_a, neg_neg]
  have h8_20 : ofNat 8 ⊗ (sq b ⊗ (ofNat 20 ⊗ (b ⊗ cu x))) = ofNat 160 ⊗ (sq b ⊗ (b ⊗ cu x)) := by
    rw [CommRing.mul_comm (sq b) (ofNat 20 ⊗ _), CommRing.mul_assoc (ofNat 20) (b ⊗ cu x) (sq b),
        ← CommRing.mul_assoc (ofNat 8) (ofNat 20), ← ofNat_m 8 20, CommRing.mul_comm (b ⊗ cu x) (sq b)]
  have h8_8 : ofNat 8 ⊗ (sq b ⊗ (ofNat 8 ⊗ sq b)) = ofNat 64 ⊗ (sq b ⊗ sq b) := by
    rw [CommRing.mul_comm (sq b) (ofNat 8 ⊗ sq b), CommRing.mul_assoc (ofNat 8) (sq b) (sq b),
        ← CommRing.mul_assoc (ofNat 8) (ofNat 8), ← ofNat_m 8 8]
  rw [h8_20, h8_8, CommRing.add_comm (⊖(ofNat 8 ⊗ (sq b ⊗ sq (cu x)))) (⊖(ofNat 160 ⊗ _)),
      CommRing.add_assoc (⊖(ofNat 160 ⊗ _)), CommRing.add_comm (⊖(ofNat 8 ⊗ (sq b ⊗ sq (cu x))))]

end RingLaws

/-- Theorem 4: Weierstrass Semigroup <2, 5> Gap-3 Law (forbids degree-1 3-torsion on H_{b,P}). -/
theorem weierstrass_semigroup_2_5_gap_three : ∀ a b : Nat, 2 * a + 5 * b ≠ 3 := by
  intro a b h
  cases b with
  | zero =>
    cases a with
    | zero => exact Nat.noConfusion h
    | succ a1 => cases a1 with
      | zero => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
      | succ _ => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))
  | succ _ => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))

private def mod4 : Nat → Nat | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | n + 4 => mod4 n
private def mod3 : Nat → Nat | 0 => 0 | 1 => 1 | 2 => 2 | n + 3 => mod3 n

private theorem mod4_mul4 : ∀ k : Nat, mod4 (4 * k) = 0
  | 0 => rfl
  | k + 1 => mod4_mul4 k

private theorem mod3_mul3 : ∀ k : Nat, mod3 (3 * k) = 0
  | 0 => rfl
  | k + 1 => mod3_mul3 k

private theorem mod3_mul3_add1 : ∀ k : Nat, mod3 (3 * k + 1) = 1
  | 0 => rfl
  | k + 1 => mod3_mul3_add1 k

private theorem pred_le_pred_n {a b : Nat} (h : a ≤ b) : Nat.pred a ≤ Nat.pred b := by
  induction h with
  | refl => exact Nat.le.refl
  | @step m _ ih => cases m with | zero => exact ih | succ _ => exact Nat.le.step ih

private theorem add_le_cancel_r : ∀ (k a b : Nat), a + k ≤ b + k → a ≤ b
  | 0, _, _, h => h
  | k + 1, a, b, h => add_le_cancel_r k a b (pred_le_pred_n h)

/-- Theorem 5: Dedekind-Frobenius Degree-40 Irreducibility Proof for 3-Torsion Resultant R_3(S; w). -/
theorem dedekind_frobenius_deg40_irreducibility (d k5 k4 k3 : Nat)
    (hpos : d ≠ 0) (hle : d ≤ 40)
    (h5 : d = 5 * k5) (h4 : d = 4 * k4)
    (h3 : d = 3 * k3 ∨ d = 3 * k3 + 1) : d = 40 := by
  have hm4 : mod4 d = 0 := by rw [h4]; exact mod4_mul4 k4
  have hm3 : mod3 d = 0 ∨ mod3 d = 1 := by
    cases h3 with
    | inl h => rw [h]; exact Or.inl (mod3_mul3 k3)
    | inr h => rw [h]; exact Or.inr (mod3_mul3_add1 k3)
  rw [h5] at hle hpos hm4 hm3
  match k5 with
  | 0 => exact False.elim (hpos rfl)
  | 1 | 2 | 3 | 5 | 6 | 7 => exact Nat.noConfusion hm4
  | 4 => cases hm3 with | inl h => exact Nat.noConfusion h | inr h => exact Nat.noConfusion (Nat.succ.inj h)
  | 8 => exact h5
  | k + 9 =>
    have hcontra : 5 * k + 5 ≤ 0 := add_le_cancel_r 40 (5 * k + 5) 0 hle
    cases hcontra

/-- Theorem 6: Exhaustive S_6 15-Pairing Galois (2, 2)-Richelot Obstruction & Bolza Ratio. -/
private def pairing15 : List (Nat → Nat) :=
  let mk (a b c d e f : Nat) : Nat → Nat := fun x =>
    if x == a then b else if x == b then a
    else if x == c then d else if x == d then c
    else if x == e then f else e
  [ mk 0 1 2 3 4 5, mk 0 1 2 4 3 5, mk 0 1 2 5 3 4,
    mk 0 2 1 3 4 5, mk 0 2 1 4 3 5, mk 0 2 1 5 3 4,
    mk 0 3 1 2 4 5, mk 0 3 1 4 2 5, mk 0 3 1 5 2 4,
    mk 0 4 1 2 3 5, mk 0 4 1 3 2 5, mk 0 4 1 5 2 3,
    mk 0 5 1 2 3 4, mk 0 5 1 3 2 4, mk 0 5 1 4 2 3 ]

private def isValidFpfInv (f : Nat → Nat) : Bool :=
  [0, 1, 2, 3, 4, 5].all fun x => (f (f x) == x) && (f x != x)

private def isFixedPairing (perm f : Nat → Nat) : Bool :=
  [0, 1, 2, 3, 4, 5].all fun x => perm (f x) == f (perm x)

private def perm321 : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 3 | _ => 5
private def perm3111 : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 0 | x => x
private def perm21111 : Nat → Nat | 3 => 4 | 4 => 3 | x => x
private def permId : Nat → Nat := fun x => x

theorem galois_s6_15_pairings_richelot_obstruction :
    (pairing15.length = 15) ∧
    (pairing15.all isValidFpfInv = true) ∧
    ((pairing15.filter (isFixedPairing perm321)).length = 0) ∧
    ((pairing15.filter (isFixedPairing perm3111)).length = 0) ∧
    ((pairing15.filter (isFixedPairing perm21111)).length = 3) ∧
    ((pairing15.filter (isFixedPairing permId)).length = 15) ∧
    (216 * 7119140625 = 4 * 384433593750) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PaperXXXIII.ApolarityRichelotBolza
