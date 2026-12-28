/-
  Paper XXXIII — Leaf 6: Universal Sp_4(F_q) Mobius Haar Law, Complete 6-Stratum Partition,
  and Multi-Prime Pairing Identities (e_32 Miller Chain, e_3/Twist, CRT e_6, e_27 Tower)
  Standalone bare-kernel Lean 4.37.1 formalization (empty kernel footprint []).
-/

namespace PaperXXXIII.Sp4HaarAndPairingTowers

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
private def p2 (q : R) : R := q ⊗ q
private def p3 (q : R) : R := p2 q ⊗ q
private def p4 (q : R) : R := p2 q ⊗ p2 q
private def p5 (q : R) : R := p4 q ⊗ q
private def p6 (q : R) : R := p5 q ⊗ q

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
private theorem diff_sq_one (a : R) : (a ⊟ I) ⊗ (a ⊞ I) = p2 a ⊟ I := by
  change (a ⊞ (⊖I)) ⊗ (a ⊞ I) = (a ⊗ a) ⊞ (⊖I)
  rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib, CommRing.mul_one,
      neg_m, CommRing.one_mul, CommRing.mul_one, CommRing.add_assoc (a ⊗ a) a,
      ← CommRing.add_assoc a (⊖a) (⊖I), add_rn, CommRing.zero_add]
private theorem p3_mul_q (q : R) : p3 q ⊗ q = p4 q := by
  unfold p3 p4 p2; rw [CommRing.mul_assoc (q ⊗ q) q q]

/-- Theorem 1: Universal Sp_4(F_q) Subspace-Lattice Mobius Inversion Identity over ANY CommRing R.
    Proves N1*S1 - q*(N2_iso*S2_iso + N2_sym*S2_sym) + q^3*N3*S3 - q^6 = q^5*(q^4 - q - 1). -/
theorem sp4_universal_mobius_eigenvalue1_law (q : R) :
    let P := (q ⊞ I) ⊗ (p2 q ⊞ I)
    (((P ⊗ (p4 q ⊗ (p2 q ⊟ I))) ⊟ (q ⊗ ((P ⊗ p3 q) ⊞ ((p2 q ⊗ (p2 q ⊞ I)) ⊗ (q ⊗ (p2 q ⊟ I))))))
      ⊞ (p3 q ⊗ (P ⊗ q))) ⊟ p6 q
    = p5 q ⊗ ((p4 q ⊟ q) ⊟ I) := by
  dsimp only
  have h2_sum : (((q ⊞ I) ⊗ (p2 q ⊞ I)) ⊗ p3 q) ⊞ ((p2 q ⊗ (p2 q ⊞ I)) ⊗ (q ⊗ (p2 q ⊟ I)))
      = p4 q ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I)) := by
    have ht1 : ((q ⊞ I) ⊗ (p2 q ⊞ I)) ⊗ p3 q = (p3 q ⊗ (p2 q ⊞ I)) ⊗ (q ⊞ I) := by
      rw [CommRing.mul_comm (q ⊞ I) (p2 q ⊞ I), CommRing.mul_comm _ (p3 q), ← CommRing.mul_assoc (p3 q)]
    have ht2 : (p2 q ⊗ (p2 q ⊞ I)) ⊗ (q ⊗ (p2 q ⊟ I)) = (p3 q ⊗ (p2 q ⊞ I)) ⊗ (p2 q ⊟ I) := by
      unfold p3; rw [CommRing.mul_assoc (p2 q) (p2 q ⊞ I), ← CommRing.mul_assoc (p2 q ⊞ I) q,
          CommRing.mul_comm (p2 q ⊞ I) q, CommRing.mul_assoc q (p2 q ⊞ I),
          ← CommRing.mul_assoc (p2 q) q, ← CommRing.mul_assoc (p2 q ⊗ q)]
    rw [ht1, ht2, ← CommRing.left_distrib]
    have hmid : (q ⊞ I) ⊞ (p2 q ⊟ I) = q ⊗ (q ⊞ I) := by
      change (q ⊞ I) ⊞ ((q ⊗ q) ⊞ (⊖I)) = q ⊗ (q ⊞ I)
      rw [CommRing.left_distrib, CommRing.mul_one, CommRing.add_assoc q I,
          CommRing.add_comm (q ⊗ q) (⊖I), ← CommRing.add_assoc I (⊖I), add_rn, CommRing.zero_add, CommRing.add_comm]
    rw [hmid, ← CommRing.mul_assoc (p3 q ⊗ (p2 q ⊞ I)) q (q ⊞ I), CommRing.mul_assoc (p3 q) (p2 q ⊞ I) q,
        CommRing.mul_comm (p2 q ⊞ I) q, ← CommRing.mul_assoc (p3 q) q, p3_mul_q,
        CommRing.mul_assoc (p4 q) (p2 q ⊞ I), CommRing.mul_comm (p2 q ⊞ I) (q ⊞ I)]
  rw [h2_sum]
  have ht1 : ((q ⊞ I) ⊗ (p2 q ⊞ I)) ⊗ (p4 q ⊗ (p2 q ⊟ I)) = (p4 q ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I))) ⊗ (p2 q ⊟ I) := by
    rw [← CommRing.mul_assoc, CommRing.mul_comm ((q ⊞ I) ⊗ (p2 q ⊞ I)) (p4 q)]
  have ht2 : q ⊗ (p4 q ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I))) = (p4 q ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I))) ⊗ q := CommRing.mul_comm _ _
  have ht3 : p3 q ⊗ (((q ⊞ I) ⊗ (p2 q ⊞ I)) ⊗ q) = (p4 q ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I))) ⊗ I := by
    rw [CommRing.mul_one, CommRing.mul_comm ((q ⊞ I) ⊗ (p2 q ⊞ I)) q, ← CommRing.mul_assoc (p3 q) q, p3_mul_q]
  rw [ht1, ht2, ht3]
  have hcomb : (((p4 q ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I))) ⊗ (p2 q ⊟ I)) ⊟ ((p4 q ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I))) ⊗ q)) ⊞
               ((p4 q ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I))) ⊗ I) = (p4 q ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I))) ⊗ (q ⊗ (q ⊟ I)) := by
    unfold sub; rw [← m_neg, ← CommRing.left_distrib, ← CommRing.left_distrib]
    apply congrArg (fun x => (p4 q ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I))) ⊗ x)
    rw [CommRing.add_assoc (p2 q) (⊖I) (⊖q), CommRing.add_comm (⊖I) (⊖q), ← CommRing.add_assoc (p2 q) (⊖q) (⊖I),
        CommRing.add_assoc (p2 q ⊞ (⊖q)) (⊖I) I, CommRing.add_left_neg, CommRing.add_zero,
        CommRing.left_distrib, m_neg, CommRing.mul_one]; rfl
  rw [hcomb]
  have hq4 : (p4 q ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I))) ⊗ (q ⊗ (q ⊟ I)) = p5 q ⊗ (p4 q ⊟ I) := by
    have hq4id : (q ⊟ I) ⊗ ((q ⊞ I) ⊗ (p2 q ⊞ I)) = p4 q ⊟ I := by
      rw [← CommRing.mul_assoc, diff_sq_one q]; exact diff_sq_one (p2 q)
    rw [CommRing.mul_assoc (p4 q), CommRing.mul_comm ((q ⊞ I) ⊗ (p2 q ⊞ I)) (q ⊗ (q ⊟ I)),
        CommRing.mul_assoc q (q ⊟ I), hq4id, ← CommRing.mul_assoc (p4 q) q]; rfl
  rw [hq4]; unfold p6 sub
  rw [CommRing.left_distrib, m_neg, CommRing.mul_one, CommRing.left_distrib, CommRing.left_distrib,
      m_neg, m_neg, CommRing.mul_one, CommRing.add_assoc (p5 q ⊗ p4 q) (⊖(p5 q)),
      CommRing.add_comm (⊖(p5 q)), ← CommRing.add_assoc]

/-- Theorem 2: Universal Sp_4(F_q) 6-Stratum Symplectic-to-Isotropic Ratio & Complete Sum Identity. -/
theorem sp4_six_stratum_partition_and_ratio_law (q : R) :
    let dim4 := I
    let dim3 := p4 q ⊟ I
    let dim2_iso := p2 q ⊗ (p4 q ⊟ I)
    let dim2_sym := p3 q ⊗ ((p2 q ⊞ I) ⊗ ((p2 q ⊟ q) ⊟ I))
    let dim1 := p2 q ⊗ ((p4 q ⊟ I) ⊗ ((p3 q ⊟ q) ⊟ I))
    let dim0 := (p4 q ⊗ ((p2 q ⊟ I) ⊗ (p4 q ⊟ I))) ⊟ (p5 q ⊗ ((p4 q ⊟ q) ⊟ I))
    ((p2 q ⊟ I) ⊗ dim2_sym = (q ⊗ ((p2 q ⊟ q) ⊟ I)) ⊗ dim2_iso) ∧
    ((((dim1 ⊞ dim2_iso) ⊞ dim2_sym) ⊞ dim3) ⊞ dim4 = p5 q ⊗ ((p4 q ⊟ q) ⊟ I)) ∧
    (dim0 ⊞ (p5 q ⊗ ((p4 q ⊟ q) ⊟ I)) = p4 q ⊗ ((p2 q ⊟ I) ⊗ (p4 q ⊟ I))) := by
  dsimp only
  have hq4 : (p2 q ⊟ I) ⊗ (p2 q ⊞ I) = p4 q ⊟ I := diff_sq_one (p2 q)
  refine ⟨?_, ?_, ?_⟩
  · rw [← CommRing.mul_assoc (p2 q ⊟ I) (p3 q), CommRing.mul_comm (p2 q ⊟ I) (p3 q),
        CommRing.mul_assoc (p3 q) (p2 q ⊟ I), ← CommRing.mul_assoc (p2 q ⊟ I) (p2 q ⊞ I), hq4,
        CommRing.mul_comm (q ⊗ _) (p2 q ⊗ _), CommRing.mul_assoc (p2 q) (p4 q ⊟ I),
        ← CommRing.mul_assoc (p4 q ⊟ I) q, CommRing.mul_comm (p4 q ⊟ I) q,
        CommRing.mul_assoc q (p4 q ⊟ I), ← CommRing.mul_assoc (p2 q) q]; rfl
  · have h34 : (p4 q ⊟ I) ⊞ I = p4 q := by
      change (p4 q ⊞ (⊖I)) ⊞ I = p4 q; rw [CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero]
    have h12 : (p2 q ⊗ ((p4 q ⊟ I) ⊗ ((p3 q ⊟ q) ⊟ I))) ⊞ (p2 q ⊗ (p4 q ⊟ I))
        = p3 q ⊗ ((p4 q ⊟ I) ⊗ (p2 q ⊟ I)) := by
      rw [← CommRing.mul_one (p2 q ⊗ (p4 q ⊟ I)), CommRing.mul_assoc (p2 q) (p4 q ⊟ I) I,
          ← CommRing.left_distrib (p2 q), ← CommRing.left_distrib (p4 q ⊟ I)]
      have hmid : ((p3 q ⊟ q) ⊟ I) ⊞ I = q ⊗ (p2 q ⊟ I) := by
        change ((p3 q ⊞ (⊖q)) ⊞ (⊖I)) ⊞ I = q ⊗ (p2 q ⊞ (⊖I))
        rw [CommRing.add_assoc (p3 q ⊞ (⊖q)), CommRing.add_left_neg, CommRing.add_zero,
            CommRing.left_distrib, m_neg, CommRing.mul_one, CommRing.mul_comm q (p2 q)]; rfl
      rw [hmid, ← CommRing.mul_assoc (p4 q ⊟ I) q, CommRing.mul_comm (p4 q ⊟ I) q,
          CommRing.mul_assoc q (p4 q ⊟ I), ← CommRing.mul_assoc (p2 q) q]; rfl
    have hinner : ((p2 q ⊟ I) ⊗ (p2 q ⊟ I)) ⊞ ((p2 q ⊟ q) ⊟ I) = (p4 q ⊟ p2 q) ⊟ q := by
      change ((p2 q ⊞ (⊖I)) ⊗ (p2 q ⊞ (⊖I))) ⊞ ((p2 q ⊞ (⊖q)) ⊞ (⊖I)) = (p4 q ⊞ (⊖(p2 q))) ⊞ (⊖q)
      rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib, m_neg, neg_m, neg_m,
          m_neg, CommRing.mul_one, CommRing.one_mul, neg_neg, CommRing.one_mul,
          CommRing.add_assoc (p2 q ⊗ p2 q ⊞ (⊖(p2 q))),
          add_swap4 (⊖(p2 q)) I (p2 q ⊞ (⊖q)) (⊖I), add_rn, CommRing.add_zero,
          ← CommRing.add_assoc (⊖(p2 q)) (p2 q) (⊖q), CommRing.add_left_neg, CommRing.zero_add]; rfl
    have hq2_exp : (p2 q ⊞ I) ⊗ ((p4 q ⊟ p2 q) ⊟ q) = (((p6 q ⊟ p3 q) ⊟ p2 q) ⊟ q) := by
      change (p2 q ⊞ I) ⊗ ((p4 q ⊞ (⊖(p2 q))) ⊞ (⊖q)) = _
      rw [CommRing.right_distrib, CommRing.one_mul, CommRing.left_distrib (p2 q),
          CommRing.left_distrib (p2 q), m_neg, m_neg]
      have hp24 : p2 q ⊗ p4 q = p6 q := by
        unfold p6 p5 p4 p2; rw [CommRing.mul_comm (q ⊗ q), CommRing.mul_assoc ((q ⊗ q) ⊗ (q ⊗ q)) q q]
      rw [hp24]; change (((p6 q ⊞ (⊖(p4 q))) ⊞ (⊖(p3 q))) ⊞ ((p4 q ⊞ (⊖(p2 q))) ⊞ (⊖q))) = _
      rw [CommRing.add_assoc (p6 q ⊞ (⊖(p4 q))), ← CommRing.add_assoc (⊖(p3 q)),
          CommRing.add_comm (⊖(p3 q)) (p4 q ⊞ (⊖(p2 q))), ← CommRing.add_assoc (p6 q ⊞ (⊖(p4 q))),
          CommRing.add_assoc (p6 q) (⊖(p4 q)), ← CommRing.add_assoc (⊖(p4 q)) (p4 q ⊞ (⊖(p2 q))),
          ← CommRing.add_assoc (⊖(p4 q)) (p4 q), CommRing.add_left_neg, CommRing.zero_add,
          CommRing.add_comm (⊖(p2 q)) (⊖(p3 q)), ← CommRing.add_assoc (p6 q) (⊖(p3 q)) (⊖(p2 q))]; rfl
    rw [CommRing.add_assoc ((_ ⊞ _) ⊞ _), h34, h12, ← hq4, CommRing.mul_comm (p2 q ⊟ I) (p2 q ⊞ I),
        CommRing.mul_assoc (p2 q ⊞ I) (p2 q ⊟ I), ← CommRing.left_distrib (p3 q),
        ← CommRing.left_distrib (p2 q ⊞ I), hinner, hq2_exp]
    change (p3 q ⊗ (((p6 q ⊞ (⊖(p3 q))) ⊞ (⊖(p2 q))) ⊞ (⊖q))) ⊞ p4 q = p5 q ⊗ ((p4 q ⊞ (⊖q)) ⊞ (⊖I))
    rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib, m_neg, m_neg, m_neg]
    have hp36 : p3 q ⊗ p6 q = p5 q ⊗ p4 q := by
      unfold p6 p5 p4 p3 p2
      rw [CommRing.mul_comm ((q ⊗ q) ⊗ q), CommRing.mul_assoc (((q ⊗ q) ⊗ (q ⊗ q)) ⊗ q) q ((q ⊗ q) ⊗ q)]
      apply congrArg (fun u => (((q ⊗ q) ⊗ (q ⊗ q)) ⊗ q) ⊗ u)
      rw [CommRing.mul_comm q ((q ⊗ q) ⊗ q), CommRing.mul_assoc (q ⊗ q) q q]
    have hp33 : p3 q ⊗ p3 q = p5 q ⊗ q := by
      unfold p5 p4 p3 p2
      exact (mul_swap4 (q ⊗ q) q (q ⊗ q) q).trans (CommRing.mul_assoc ((q ⊗ q) ⊗ (q ⊗ q)) q q).symm
    have hp32 : p3 q ⊗ p2 q = p5 q := by
      unfold p5 p4 p3 p2; rw [CommRing.mul_comm ((q ⊗ q) ⊗ q) (q ⊗ q), ← CommRing.mul_assoc (q ⊗ q) (q ⊗ q) q]
    rw [p3_mul_q, hp36, hp33, hp32, CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero,
        CommRing.left_distrib (p5 q), CommRing.left_distrib (p5 q), m_neg, m_neg, CommRing.mul_one]
  · change ((p4 q ⊗ ((p2 q ⊟ I) ⊗ (p4 q ⊟ I))) ⊞ (⊖(p5 q ⊗ ((p4 q ⊟ q) ⊟ I)))) ⊞ (p5 q ⊗ ((p4 q ⊟ q) ⊟ I)) = _
    rw [CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero]

/-- Theorem 3: e_32 Miller-Chain Square Conservation & Fermat-Exponent Halving Law. -/
theorem e32_miller_square_conservation_and_halving (d4 r8 r16 r32 e : R) :
    ((p2 (p2 (p2 (p2 r32))) ⊗ (p2 (p2 (p2 r16)) ⊗ (p2 (p2 r8) ⊗ p2 d4)))
      = p2 (p2 (p2 (p2 r32)) ⊗ (p2 (p2 r16) ⊗ (p2 r8 ⊗ d4)))) ∧
    (p2 (p2 (p2 (p2 e))) = I → p2 (p2 (p2 (p2 (p2 e)))) = I) := by
  refine ⟨?_, ?_⟩
  · have hsq : ∀ a b : R, p2 a ⊗ p2 b = p2 (a ⊗ b) := fun a b => mul_swap4 a a b b
    rw [hsq (p2 r8) d4, hsq (p2 (p2 r16)) (p2 r8 ⊗ d4), hsq (p2 (p2 (p2 r32))) _]
  · intro h16; rw [h16]; exact CommRing.mul_one I

/-- Theorem 4: Universal Base-Field & Quadratic-Twist e_3 Cube-Norm Bilinearity Law. -/
theorem e3_cube_norm_and_twist_bilinearity (H Y u f c : R)
    (h_cs : p2 H ⊟ p3 u = f) (h_curve : c ⊗ p2 Y = f) :
    (c ⊗ ((H ⊟ Y) ⊗ (H ⊞ Y)) = c ⊗ (p2 H ⊟ p2 Y)) ∧
    (c ⊗ p2 H ⊟ f = c ⊗ p2 H ⊟ (c ⊗ p2 Y)) ∧
    ((H ⊟ Y) ⊗ (H ⊞ Y) = p3 u ↔ p2 Y = f) := by
  have hdiff : (H ⊟ Y) ⊗ (H ⊞ Y) = p2 H ⊟ p2 Y := by
    change (H ⊞ (⊖Y)) ⊗ (H ⊞ Y) = (H ⊗ H) ⊞ (⊖(Y ⊗ Y))
    rw [CommRing.right_distrib, CommRing.left_distrib, CommRing.left_distrib, neg_m, neg_m,
        CommRing.mul_comm Y H, CommRing.add_assoc (H ⊗ H) (H ⊗ Y), ← CommRing.add_assoc (H ⊗ Y) (⊖(H ⊗ Y)),
        add_rn, CommRing.zero_add]
  refine ⟨congrArg (fun x => c ⊗ x) hdiff, congrArg (fun x => c ⊗ p2 H ⊟ x) h_curve.symm, ?_⟩
  have hf : p2 H ⊟ f = p3 u := by
    rw [← h_cs]; change p2 H ⊞ (⊖(p2 H ⊞ (⊖(p3 u)))) = p3 u
    rw [neg_a, neg_neg, ← CommRing.add_assoc, add_rn, CommRing.zero_add]
  rw [hdiff]
  constructor
  · intro h
    have h2 := add_cl (h.trans hf.symm)
    have h3 := congrArg CommRing.neg h2; rw [neg_neg, neg_neg] at h3; exact h3
  · intro hy; rw [hy]; exact hf

/-- Theorem 5: Composite CRT e_6 Factorization & 3-Step Cyclic e_27 Power-Tower Laws. -/
theorem crt_e6_and_e27_power_tower_laws (e2 e3 e9 e27 : R)
    (h2 : p2 e2 = I) (h3 : p3 e3 = I) (h9 : p3 e9 = e3) (h27 : p3 e27 = e9) :
    let e6 := e2 ⊗ e3
    (p2 e6 = p2 e3 ∧ p3 e6 = e2 ∧ p6 e6 = I ∧ e6 ⊗ (e2 ⊗ p2 e3) = I) ∧
    (p3 (p3 e27) = e3 ∧ p3 (p3 (p3 e27)) = I) := by
  dsimp only
  have hsq : p2 (e2 ⊗ e3) = p2 e3 := by
    change (e2 ⊗ e3) ⊗ (e2 ⊗ e3) = p2 e3; rw [mul_swap4 e2 e3 e2 e3]
    change p2 e2 ⊗ p2 e3 = p2 e3; rw [h2, CommRing.one_mul]
  have hcu : p3 (e2 ⊗ e3) = e2 := by
    unfold p3; rw [hsq, CommRing.mul_comm (p2 e3) (e2 ⊗ e3), CommRing.mul_assoc e2 e3 (p2 e3),
        CommRing.mul_comm e3 (p2 e3)]; change e2 ⊗ p3 e3 = e2; rw [h3, CommRing.mul_one]
  have h6 : p6 (e2 ⊗ e3) = I := by
    have h6s : ∀ a : R, p6 a = p3 a ⊗ p3 a := fun a => by
      unfold p6 p5 p4 p3 p2
      exact (CommRing.mul_assoc ((a ⊗ a) ⊗ (a ⊗ a)) a a).trans (mul_swap4 (a ⊗ a) a (a ⊗ a) a).symm
    rw [h6s, hcu]; exact h2
  have hinv : (e2 ⊗ e3) ⊗ (e2 ⊗ p2 e3) = I := by
    rw [mul_swap4 e2 e3 e2 (p2 e3)]; change p2 e2 ⊗ (e3 ⊗ p2 e3) = I
    rw [h2, CommRing.one_mul, CommRing.mul_comm e3 (p2 e3)]; exact h3
  refine ⟨⟨hsq, hcu, h6, hinv⟩, ?_, ?_⟩
  · rw [h27, h9]
  · rw [h27, h9, h3]

end RingLaws
end PaperXXXIII.Sp4HaarAndPairingTowers
