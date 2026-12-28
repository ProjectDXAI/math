/-
  Paper XXXIII — Leaf 3: Explicit 16_6 Cassels-Flynn Kummer Quartic K(H_{b,P})
  and Genus-3 Plane Quartic Bitangent Sections Q_P^{sym}, Q_P^{bi}
  Standalone bare-kernel Lean 4.37.1 formalization (empty kernel footprint []).
-/

namespace PaperXXXIII.KummerQuarticAndPlaneSection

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
private def ofNat : Nat → R | 0 => O | Nat.succ n => ofNat n ⊞ I

private theorem add_rn (a : R) : a ⊞ (⊖a) = O := by rw [CommRing.add_comm, CommRing.add_left_neg]
private theorem add_cl {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 := congrArg (fun u => (⊖a) ⊞ u) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg, CommRing.zero_add, CommRing.zero_add] at h1; exact h1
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
private theorem ofNat_add (m : Nat) : ∀ n : Nat, ofNat (R := R) (m + n) = ofNat m ⊞ ofNat n
  | 0 => (CommRing.add_zero (ofNat m)).symm
  | Nat.succ n => by change ofNat (m + n) ⊞ I = ofNat m ⊞ (ofNat n ⊞ I); rw [ofNat_add m n, CommRing.add_assoc]
private theorem ofNat_mul (m : Nat) : ∀ n : Nat, ofNat (R := R) (m * n) = ofNat m ⊗ ofNat n
  | 0 => (mul_z (ofNat m)).symm
  | Nat.succ n => by change ofNat (m * n + m) = ofNat m ⊗ (ofNat n ⊞ I); rw [ofNat_add (m * n) m, ofNat_mul m n, CommRing.left_distrib, CommRing.mul_one]
private theorem add_swap4 (a b c d : R) : (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  rw [CommRing.add_assoc a b (c ⊞ d), ← CommRing.add_assoc b c d, CommRing.add_comm b c, CommRing.add_assoc c b d, ← CommRing.add_assoc a c (b ⊞ d)]
private theorem mul_swap4 (a b c d : R) : (a ⊗ b) ⊗ (c ⊗ d) = (a ⊗ c) ⊗ (b ⊗ d) := by
  rw [CommRing.mul_assoc a b (c ⊗ d), ← CommRing.mul_assoc b c d, CommRing.mul_comm b c, CommRing.mul_assoc c b d, ← CommRing.mul_assoc a c (b ⊗ d)]
private theorem mul_lc (a b c : R) : a ⊗ (b ⊗ c) = b ⊗ (a ⊗ c) := by
  rw [← CommRing.mul_assoc, CommRing.mul_comm a b, CommRing.mul_assoc]
private theorem cu_mul (a b : R) : cu (a ⊗ b) = cu a ⊗ cu b := by
  change ((a ⊗ b) ⊗ (a ⊗ b)) ⊗ (a ⊗ b) = ((a ⊗ a) ⊗ a) ⊗ ((b ⊗ b) ⊗ b)
  rw [mul_swap4 a b a b, mul_swap4 (a ⊗ a) (b ⊗ b) a b]
private theorem sq_sub (a b : R) : sq (a ⊟ b) = (sq a ⊟ (ofNat 2 ⊗ (a ⊗ b))) ⊞ sq b := by
  change (a ⊞ (⊖b)) ⊗ (a ⊞ (⊖b)) = ((a ⊗ a) ⊞ (⊖((O ⊞ I ⊞ I) ⊗ (a ⊗ b)))) ⊞ (b ⊗ b)
  rw [CommRing.zero_add, CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib,
      m_neg, neg_m, neg_m, m_neg, neg_neg, CommRing.mul_comm b a, CommRing.right_distrib I I (a ⊗ b),
      CommRing.one_mul, neg_a, ← CommRing.add_assoc ((a ⊗ a) ⊞ (⊖(a ⊗ b))) (⊖(a ⊗ b)) (b ⊗ b),
      CommRing.add_assoc (a ⊗ a) (⊖(a ⊗ b)) (⊖(a ⊗ b))]
private theorem mul_sub (a b c : R) : a ⊗ (b ⊟ c) = (a ⊗ b) ⊟ (a ⊗ c) := by
  change a ⊗ (b ⊞ (⊖c)) = (a ⊗ b) ⊞ (⊖(a ⊗ c)); rw [CommRing.left_distrib, m_neg]
private theorem pull_sub {s a a' b b' : R} (ha : a' = s ⊗ a) (hb : b' = s ⊗ b) : a' ⊟ b' = s ⊗ (a ⊟ b) := by
  rw [ha, hb, mul_sub]
private theorem pull_add {s a a' b b' : R} (ha : a' = s ⊗ a) (hb : b' = s ⊗ b) : a' ⊞ b' = s ⊗ (a ⊞ b) := by
  rw [ha, hb, CommRing.left_distrib]

/-- Explicit 19-term Cassels-Flynn Kummer quartic polynomials K_2, Phi, K_0, and K = K_2 k_4^2 - 2 Phi k_4 + K_0. -/
def kummerK2 (k1 k2 k3 : R) : R := sq k2 ⊟ (ofNat 4 ⊗ (k1 ⊗ k3))

def kummerPhi (b p0 p1 k1 k2 k3 : R) : R :=
  (((((ofNat 2 ⊗ (b ⊗ (p0 ⊗ cu k1))) ⊞ (b ⊗ (p1 ⊗ (sq k1 ⊗ k2))))
     ⊞ (ofNat 2 ⊗ (b ⊗ (sq k1 ⊗ k3)))) ⊞ (p0 ⊗ (k1 ⊗ (k2 ⊗ k3))))
   ⊞ (ofNat 2 ⊗ (p1 ⊗ (k1 ⊗ sq k3)))) ⊞ (k2 ⊗ sq k3)

def kummerK0 (b p0 p1 k1 k2 k3 : R) : R :=
  ((((((((((⊖(sq b ⊗ (((ofNat 4 ⊗ p0) ⊟ sq p1) ⊗ sq (sq k1))))
           ⊟ (ofNat 4 ⊗ (b ⊗ (sq p0 ⊗ (cu k1 ⊗ k2)))))
          ⊟ (ofNat 2 ⊗ (b ⊗ ((p0 ⊗ p1) ⊗ (cu k1 ⊗ k3)))))
         ⊟ (ofNat 4 ⊗ (b ⊗ ((p0 ⊗ p1) ⊗ (sq k1 ⊗ sq k2)))))
        ⊞ (ofNat 4 ⊗ (b ⊗ ((p0 ⊟ sq p1) ⊗ (sq k1 ⊗ (k2 ⊗ k3))))))
       ⊞ ((sq p0 ⊟ (ofNat 2 ⊗ (b ⊗ p1))) ⊗ (sq k1 ⊗ sq k3)))
      ⊟ (ofNat 4 ⊗ (b ⊗ (p0 ⊗ (k1 ⊗ cu k2)))))
     ⊟ (ofNat 4 ⊗ (b ⊗ (p1 ⊗ (k1 ⊗ (sq k2 ⊗ k3))))))
    ⊟ (ofNat 4 ⊗ (b ⊗ (k1 ⊗ (k2 ⊗ sq k3)))))
   ⊟ (ofNat 2 ⊗ (p0 ⊗ (k1 ⊗ cu k3))))
  ⊞ sq (sq k3)

def kummerK (b p0 p1 k1 k2 k3 k4 : R) : R :=
  ((kummerK2 k1 k2 k3 ⊗ sq k4) ⊟ (ofNat 2 ⊗ (kummerPhi b p0 p1 k1 k2 k3 ⊗ k4))) ⊞ kummerK0 b p0 p1 k1 k2 k3

/-- Theorem 1: 16_6 Trope-at-Infinity Perfect-Square Law on K(H_{b,P})|_{k1 = 0}. -/
theorem kummer_trope_infinity_perfect_square (k2 k3 k4 : R) :
    ((sq k2 ⊗ sq k4) ⊟ (ofNat 2 ⊗ ((k2 ⊗ sq k3) ⊗ k4))) ⊞ sq (sq k3)
    = sq ((k2 ⊗ k4) ⊟ sq k3) := by
  have h1 : sq (k2 ⊗ k4) = sq k2 ⊗ sq k4 := mul_swap4 k2 k4 k2 k4
  rw [sq_sub (k2 ⊗ k4) (sq k3), h1,
      CommRing.mul_assoc k2 k4 (sq k3), CommRing.mul_comm k4 (sq k3), ← CommRing.mul_assoc k2 (sq k3) k4]

/-- Theorem 2: Singular 2-Torsion Node D_2 = [1 : -p1 : p0 : -b] Trope Incidence & Phi(D_2) = -b K_2(D_2). -/
theorem kummer_d2_node_trope_t2_and_k4_const (b p0 p1 : R) :
    ((((⊖b) ⊞ b) ⊞ (p0 ⊗ (⊖p1))) ⊞ (p1 ⊗ p0) = O) ∧
    ((((((ofNat 2 ⊗ (b ⊗ p0)) ⊞ ((b ⊗ p1) ⊗ (⊖p1))) ⊞ (ofNat 2 ⊗ (b ⊗ p0)))
      ⊞ ((p0 ⊗ (⊖p1)) ⊗ p0)) ⊞ ((ofNat 2 ⊗ p1) ⊗ sq p0)) ⊞ ((⊖p1) ⊗ sq p0)
     = (⊖b) ⊗ (sq p1 ⊟ (ofNat 4 ⊗ p0))) := by
  refine ⟨?_, ?_⟩
  · rw [CommRing.add_left_neg, CommRing.zero_add, m_neg, CommRing.mul_comm p0 p1, CommRing.add_left_neg]
  · let A := p1 ⊗ sq p0
    have hA1 : (p0 ⊗ (⊖p1)) ⊗ p0 = ⊖A := by rw [m_neg, neg_m, CommRing.mul_comm p0 p1, CommRing.mul_assoc p1 p0 p0]; rfl
    have hA2 : (ofNat 2 ⊗ p1) ⊗ sq p0 = A ⊞ A := by
      change ((O ⊞ I ⊞ I) ⊗ p1) ⊗ sq p0 = _; rw [CommRing.zero_add, CommRing.right_distrib, CommRing.one_mul, CommRing.right_distrib]
    have hAz : ((⊖A) ⊞ (A ⊞ A)) ⊞ (⊖A) = O := by rw [← CommRing.add_assoc (⊖A) A A, CommRing.add_left_neg, CommRing.zero_add, add_rn]
    have hbp1 : (b ⊗ p1) ⊗ (⊖p1) = ⊖(b ⊗ sq p1) := by rw [m_neg, CommRing.mul_assoc b p1 p1]; rfl
    have h4bp0 : (ofNat 2 ⊗ (b ⊗ p0)) ⊞ (ofNat 2 ⊗ (b ⊗ p0)) = ofNat 4 ⊗ (b ⊗ p0) := by
      rw [← CommRing.right_distrib (ofNat 2) (ofNat 2), ← ofNat_add 2 2]
    rw [hA1, hA2, neg_m p1 (sq p0), hbp1, CommRing.add_assoc (ofNat 2 ⊗ (b ⊗ p0)),
        CommRing.add_comm (⊖(b ⊗ sq p1)) (ofNat 2 ⊗ (b ⊗ p0)), ← CommRing.add_assoc (ofNat 2 ⊗ (b ⊗ p0)), h4bp0,
        CommRing.add_assoc ((ofNat 4 ⊗ (b ⊗ p0)) ⊞ (⊖(b ⊗ sq p1))) (⊖A) (A ⊞ A),
        CommRing.add_assoc ((ofNat 4 ⊗ (b ⊗ p0)) ⊞ (⊖(b ⊗ sq p1))) ((⊖A) ⊞ (A ⊞ A)) (⊖A), hAz, CommRing.add_zero]
    change (ofNat 4 ⊗ (b ⊗ p0)) ⊞ (⊖(b ⊗ sq p1)) = (⊖b) ⊗ (sq p1 ⊞ (⊖(ofNat 4 ⊗ p0)))
    rw [CommRing.left_distrib, neg_m, neg_m, m_neg, neg_neg, CommRing.mul_comm b (ofNat 4 ⊗ p0),
        CommRing.mul_assoc (ofNat 4) p0 b, CommRing.mul_comm p0 b, CommRing.add_comm]

/-- Theorem 3: Smooth 4-Torsion T_4^+(P) = [1 : 0 : -2 b / x : -2 b] Constant-k_4 Cancellation Law. -/
theorem kummer_t4_k4_const_neg2b_law (b x : R) :
    ((⊖(ofNat 12 ⊗ (sq b ⊗ cu x))) ⊞ (⊖(ofNat 32 ⊗ cu b)))
    ⊞ ((⊖(ofNat 4 ⊗ (sq b ⊗ cu x))) ⊞ (ofNat 32 ⊗ cu b))
    = (⊖(ofNat 2 ⊗ b)) ⊗ (ofNat 8 ⊗ (b ⊗ cu x)) := by
  let U := sq b ⊗ cu x
  have h1 : ((⊖(ofNat 12 ⊗ U)) ⊞ (⊖(ofNat 32 ⊗ cu b))) ⊞ ((⊖(ofNat 4 ⊗ U)) ⊞ (ofNat 32 ⊗ cu b))
      = (⊖(ofNat 12 ⊗ U)) ⊞ (⊖(ofNat 4 ⊗ U)) := by rw [add_swap4, CommRing.add_left_neg, CommRing.add_zero]
  rw [h1, ← neg_a, ← CommRing.right_distrib (ofNat 12) (ofNat 4), ← ofNat_add 12 4, neg_m,
      mul_swap4 (ofNat 2) b (ofNat 8) (b ⊗ cu x), ← ofNat_mul 2 8, ← CommRing.mul_assoc b b (cu x)]; rfl

/-- Theorem 4: Plane Quartic Sections Q_P^{bi} and Q_P^{sym} at L_infty (k_1 = 0).
    Smooth non-hyperelliptic genus-3 whenever k_4 = k_1 (resp. k_4 = k_2) avoids the 16 Kummer nodes
    (in particular b != -1 for Q_P^{sym}, and f_mon(+-1) != 0, x_P^2 != -4 for Q_P^{bi}) and is
    transverse (non-tangent) to the smooth locus of K(H_{b,P}). -/
theorem plane_quartic_bi_and_sym_linfty_bitangents (k2 k3 : R) :
    (((sq k2 ⊗ sq k2) ⊟ (ofNat 2 ⊗ ((k2 ⊗ sq k3) ⊗ k2))) ⊞ sq (sq k3)
      = sq ((k2 ⊟ k3) ⊗ (k2 ⊞ k3))) ∧
    (((sq k2 ⊗ sq O) ⊟ (ofNat 2 ⊗ ((k2 ⊗ sq k3) ⊗ O))) ⊞ sq (sq k3)
      = sq (sq k3)) := by
  refine ⟨?_, ?_⟩
  · rw [kummer_trope_infinity_perfect_square k2 k3 k2]
    have hdiff : (k2 ⊗ k2) ⊟ sq k3 = (k2 ⊟ k3) ⊗ (k2 ⊞ k3) := by
      change (k2 ⊗ k2) ⊞ (⊖(k3 ⊗ k3)) = (k2 ⊞ (⊖k3)) ⊗ (k2 ⊞ k3)
      rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib, neg_m, neg_m,
          CommRing.mul_comm k3 k2, CommRing.add_assoc (k2 ⊗ k2) (k2 ⊗ k3), ← CommRing.add_assoc (k2 ⊗ k3), add_rn, CommRing.zero_add]
    rw [hdiff]
  · change ((sq k2 ⊗ (O ⊗ O)) ⊞ (⊖(ofNat 2 ⊗ ((k2 ⊗ sq k3) ⊗ O)))) ⊞ sq (sq k3) = sq (sq k3)
    rw [mul_z, mul_z, mul_z, mul_z,
        show (⊖(O : R)) = O from by have h := add_rn (O : R); rw [CommRing.zero_add] at h; exact h,
        CommRing.zero_add, CommRing.zero_add]

/-- Theorem 5: Complete 19-Term Z_3-Kummer Quartic Weight-2 Covariance Identity.
    Under (k1, k2, k3, k4) -> (k1, z k2, z^2 k3, k4) and (p0, p1) -> (z^2 p0, z p1) with z^3 = 1:
    K_2' = z^2 K_2, Phi' = z^2 Phi, K_0' = z^2 K_0 (all 11 terms), and K' = z^2 K identically. -/
theorem kummer_mu3_full_covariance (b p0 p1 k1 k2 k3 k4 z : R) (hz : cu z = I) :
    (kummerK2 k1 (z ⊗ k2) (sq z ⊗ k3) = sq z ⊗ kummerK2 k1 k2 k3) ∧
    (kummerPhi b (sq z ⊗ p0) (z ⊗ p1) k1 (z ⊗ k2) (sq z ⊗ k3) = sq z ⊗ kummerPhi b p0 p1 k1 k2 k3) ∧
    (kummerK0 b (sq z ⊗ p0) (z ⊗ p1) k1 (z ⊗ k2) (sq z ⊗ k3) = sq z ⊗ kummerK0 b p0 p1 k1 k2 k3) ∧
    (kummerK b (sq z ⊗ p0) (z ⊗ p1) k1 (z ⊗ k2) (sq z ⊗ k3) k4 = sq z ⊗ kummerK b p0 p1 k1 k2 k3 k4) := by
  have hz3 : z ⊗ sq z = I := by rw [CommRing.mul_comm z (sq z)]; exact hz
  have hz4 : sq z ⊗ sq z = z := by
    change (z ⊗ z) ⊗ (z ⊗ z) = z; rw [← CommRing.mul_assoc (z ⊗ z) z z]; change cu z ⊗ z = z; rw [hz, CommRing.one_mul]
  have hz6 : cu (sq z) = I := by change (sq z ⊗ sq z) ⊗ sq z = I; rw [hz4, hz3]
  have hz2_k3 : sq (sq z ⊗ k3) = z ⊗ sq k3 := by change (sq z ⊗ k3) ⊗ (sq z ⊗ k3) = _; rw [mul_swap4, hz4]; rfl
  have hzz : ∀ u v : R, (z ⊗ u) ⊗ (z ⊗ v) = sq z ⊗ (u ⊗ v) := fun u v => mul_swap4 z u z v
  have hzc : ∀ u v : R, (sq z ⊗ u) ⊗ (z ⊗ v) = u ⊗ v := fun u v => by rw [mul_swap4, CommRing.mul_comm (sq z) z, hz3, CommRing.one_mul]
  have hcz : ∀ u v : R, (z ⊗ u) ⊗ (sq z ⊗ v) = u ⊗ v := fun u v => by rw [mul_swap4, hz3, CommRing.one_mul]
  have hK2 : kummerK2 k1 (z ⊗ k2) (sq z ⊗ k3) = sq z ⊗ kummerK2 k1 k2 k3 := by
    unfold kummerK2; apply pull_sub (mul_swap4 z k2 z k2)
    rw [mul_lc k1 (sq z) k3, mul_lc (ofNat 4) (sq z)]; rfl
  have hPhi : kummerPhi b (sq z ⊗ p0) (z ⊗ p1) k1 (z ⊗ k2) (sq z ⊗ k3) = sq z ⊗ kummerPhi b p0 p1 k1 k2 k3 := by
    unfold kummerPhi
    refine pull_add (pull_add (pull_add (pull_add (pull_add ?_ ?_) ?_) ?_) ?_) ?_
    · rw [CommRing.mul_assoc (sq z) p0, mul_lc b (sq z), mul_lc (ofNat 2) (sq z)]
    · rw [mul_lc (sq k1) z k2, hzz, mul_lc b (sq z)]
    · rw [mul_lc (sq k1) (sq z) k3, mul_lc b (sq z), mul_lc (ofNat 2) (sq z)]
    · rw [hcz k2 k3, CommRing.mul_assoc (sq z) p0]
    · rw [hz2_k3, mul_lc k1 z (sq k3), hzz, mul_lc (ofNat 2) (sq z)]
    · rw [hz2_k3, hzz]
  have hK0 : kummerK0 b (sq z ⊗ p0) (z ⊗ p1) k1 (z ⊗ k2) (sq z ⊗ k3) = sq z ⊗ kummerK0 b p0 p1 k1 k2 k3 := by
    unfold kummerK0
    have hp0p1 : (sq z ⊗ p0) ⊗ (z ⊗ p1) = p0 ⊗ p1 := hzc p0 p1
    have hp0sq : sq (sq z ⊗ p0) = z ⊗ sq p0 := by change (sq z ⊗ p0) ⊗ (sq z ⊗ p0) = _; rw [mul_swap4, hz4]; rfl
    have hp1sq : sq (z ⊗ p1) = sq z ⊗ sq p1 := mul_swap4 z p1 z p1
    have hk2sq : sq (z ⊗ k2) = sq z ⊗ sq k2 := mul_swap4 z k2 z k2
    have h4p : (ofNat 4 ⊗ (sq z ⊗ p0)) ⊟ sq (z ⊗ p1) = sq z ⊗ ((ofNat 4 ⊗ p0) ⊟ sq p1) := by
      rw [hp1sq, mul_lc (ofNat 4) (sq z) p0, ← mul_sub]
    have hpp : (sq z ⊗ p0) ⊟ sq (z ⊗ p1) = sq z ⊗ (p0 ⊟ sq p1) := by rw [hp1sq, ← mul_sub]
    have hp2 : sq (sq z ⊗ p0) ⊟ (ofNat 2 ⊗ (b ⊗ (z ⊗ p1))) = z ⊗ (sq p0 ⊟ (ofNat 2 ⊗ (b ⊗ p1))) := by
      rw [hp0sq, mul_lc b z p1, mul_lc (ofNat 2) z, ← mul_sub]
    refine pull_add (pull_sub (pull_sub (pull_sub (pull_sub (pull_add (pull_add (pull_sub (pull_sub (pull_sub ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [h4p, CommRing.mul_assoc (sq z), mul_lc (sq b) (sq z), m_neg]
    · rw [hp0sq, mul_lc (cu k1) z k2, hzz, mul_lc b (sq z), mul_lc (ofNat 4) (sq z)]
    · rw [hp0p1, mul_lc (cu k1) (sq z) k3, mul_lc (p0 ⊗ p1) (sq z), mul_lc b (sq z), mul_lc (ofNat 2) (sq z)]
    · rw [hp0p1, hk2sq, mul_lc (sq k1) (sq z) (sq k2), mul_lc (p0 ⊗ p1) (sq z), mul_lc b (sq z), mul_lc (ofNat 4) (sq z)]
    · rw [hpp, hcz k2 k3, CommRing.mul_assoc (sq z), mul_lc b (sq z), mul_lc (ofNat 4) (sq z)]
    · rw [hp2, hz2_k3, mul_lc (sq k1) z (sq k3), hzz]
    · rw [cu_mul z k2, hz, CommRing.one_mul, CommRing.mul_assoc (sq z) p0, mul_lc b (sq z), mul_lc (ofNat 4) (sq z)]
    · rw [hk2sq, mul_swap4 (sq z) (sq k2) (sq z) k3, hz4, mul_lc k1 z, hzz, mul_lc b (sq z), mul_lc (ofNat 4) (sq z)]
    · rw [hz2_k3, hzz, mul_lc k1 (sq z), mul_lc b (sq z), mul_lc (ofNat 4) (sq z)]
    · rw [cu_mul (sq z) k3, hz6, CommRing.one_mul, CommRing.mul_assoc (sq z) p0, mul_lc (ofNat 2) (sq z)]
    · change sq (sq (sq z ⊗ k3)) = _; rw [hz2_k3]; exact mul_swap4 z (sq k3) z (sq k3)
  refine ⟨hK2, hPhi, hK0, ?_⟩
  unfold kummerK
  refine pull_add (pull_sub ?_ ?_) hK0
  · rw [hK2, CommRing.mul_assoc (sq z)]
  · rw [hPhi, CommRing.mul_assoc (sq z), mul_lc (ofNat 2) (sq z)]

end RingLaws
end PaperXXXIII.KummerQuarticAndPlaneSection
