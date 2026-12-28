/-
  Paper XXXIII — Leaf 5: Bruin-Flynn-Testa (3, 3)-Isogenies, Symplectic Unipotence & Transvections,
  PGL_2(F_3) x Z/2 Involution Algebra, Humbert H_9 Vanishing, & 3-Adic Frobenius Conjugation
  Standalone bare-kernel Lean 4.37.1 formalization (empty kernel footprint []).
-/

namespace PaperXXXIII.BruinFlynnTestaIsogenies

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
private def two : R := I ⊞ I
private def four : R := two ⊞ two

private theorem add_right_neg_p (a : R) : a ⊞ (⊖a) = O := by
  rw [CommRing.add_comm, CommRing.add_left_neg]

private theorem add_cancel_left_p {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 := congrArg (fun u => (⊖a) ⊞ u) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

private theorem mul_zero_p (a : R) : a ⊗ O = O := by
  have h : (a ⊗ O) ⊞ (a ⊗ O) = (a ⊗ O) ⊞ O := by
    rw [← CommRing.left_distrib, CommRing.add_zero, CommRing.add_zero]
  exact add_cancel_left_p h

private theorem zero_mul_p (a : R) : O ⊗ a = O := by
  rw [CommRing.mul_comm, mul_zero_p]

private theorem neg_mul_p (a b : R) : (⊖a) ⊗ b = ⊖(a ⊗ b) := by
  have h : (a ⊗ b) ⊞ ((⊖a) ⊗ b) = (a ⊗ b) ⊞ (⊖(a ⊗ b)) := by
    rw [← CommRing.right_distrib, add_right_neg_p, zero_mul_p, add_right_neg_p]
  exact add_cancel_left_p h

private theorem mul_neg_p (a b : R) : a ⊗ (⊖b) = ⊖(a ⊗ b) := by
  rw [CommRing.mul_comm, neg_mul_p, CommRing.mul_comm]

private theorem neg_neg_p (a : R) : ⊖(⊖a) = a := by
  have h : (⊖a) ⊞ (⊖(⊖a)) = (⊖a) ⊞ a := by
    rw [add_right_neg_p, CommRing.add_left_neg]
  exact add_cancel_left_p h

private theorem neg_add_p (a b : R) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  have h : (a ⊞ b) ⊞ (⊖(a ⊞ b)) = (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b)) := by
    rw [add_right_neg_p, CommRing.add_assoc, ← CommRing.add_assoc b (⊖a) (⊖b),
        CommRing.add_comm b (⊖a), CommRing.add_assoc (⊖a) b (⊖b), ← CommRing.add_assoc,
        add_right_neg_p, add_right_neg_p, CommRing.add_zero]
  exact add_cancel_left_p h

private theorem diff_sq_p (u v : R) : sq (u ⊞ v) ⊟ sq (u ⊟ v) = four ⊗ u ⊗ v := by
  change ((u ⊞ v) ⊗ (u ⊞ v)) ⊞ (⊖((u ⊞ (⊖v)) ⊗ (u ⊞ (⊖v)))) = ((two ⊞ two) ⊗ u) ⊗ v
  have h1 : (u ⊞ v) ⊗ (u ⊞ v) = (u ⊗ u) ⊞ ((two ⊗ u ⊗ v) ⊞ (v ⊗ v)) := by
    rw [CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib, CommRing.mul_comm v u]
    have htwo : two ⊗ u ⊗ v = (u ⊗ v) ⊞ (u ⊗ v) := by
      change ((I ⊞ I) ⊗ u) ⊗ v = _; rw [CommRing.right_distrib, CommRing.one_mul, CommRing.right_distrib]
    rw [htwo, CommRing.add_assoc, CommRing.add_assoc]
  have h2 : (u ⊞ (⊖v)) ⊗ (u ⊞ (⊖v)) = (u ⊗ u) ⊞ ((⊖(two ⊗ u ⊗ v)) ⊞ (v ⊗ v)) := by
    rw [CommRing.left_distrib, CommRing.right_distrib, CommRing.right_distrib,
        mul_neg_p, neg_mul_p, neg_mul_p, mul_neg_p, neg_neg_p, CommRing.mul_comm v u]
    have htwo : ⊖(two ⊗ u ⊗ v) = (⊖(u ⊗ v)) ⊞ (⊖(u ⊗ v)) := by
      change ⊖(((I ⊞ I) ⊗ u) ⊗ v) = _
      rw [CommRing.right_distrib, CommRing.one_mul, CommRing.right_distrib, neg_add_p]
    rw [htwo, CommRing.add_assoc, CommRing.add_assoc]
  rw [h1, h2, neg_add_p, neg_add_p, neg_neg_p]
  rw [CommRing.add_assoc (u ⊗ u), ← CommRing.add_assoc ((two ⊗ u ⊗ v) ⊞ (v ⊗ v)) (⊖(u ⊗ u)),
      CommRing.add_comm ((two ⊗ u ⊗ v) ⊞ (v ⊗ v)) (⊖(u ⊗ u)),
      CommRing.add_assoc (⊖(u ⊗ u)), ← CommRing.add_assoc (u ⊗ u) (⊖(u ⊗ u)),
      add_right_neg_p, CommRing.zero_add]
  rw [CommRing.add_assoc (two ⊗ u ⊗ v), ← CommRing.add_assoc (v ⊗ v) (two ⊗ u ⊗ v),
      CommRing.add_comm (v ⊗ v) (two ⊗ u ⊗ v), CommRing.add_assoc (two ⊗ u ⊗ v),
      ← CommRing.add_assoc (two ⊗ u ⊗ v) (two ⊗ u ⊗ v), add_right_neg_p, CommRing.add_zero]
  rw [CommRing.right_distrib, CommRing.right_distrib]

private theorem rearrange_eq_p (g1 g2 d1 d2 : R) (h : g2 ⊟ g1 = d1 ⊟ d2) : g1 ⊞ d1 = g2 ⊞ d2 := by
  have h1 : (g2 ⊞ (⊖g1)) ⊞ (g1 ⊞ d2) = (d1 ⊞ (⊖d2)) ⊞ (g1 ⊞ d2) := congrArg (fun x => x ⊞ (g1 ⊞ d2)) h
  have hl : (g2 ⊞ (⊖g1)) ⊞ (g1 ⊞ d2) = g2 ⊞ d2 := by
    rw [CommRing.add_assoc g2 (⊖g1) (g1 ⊞ d2), ← CommRing.add_assoc (⊖g1) g1 d2,
        CommRing.add_left_neg, CommRing.zero_add]
  have hr : (d1 ⊞ (⊖d2)) ⊞ (g1 ⊞ d2) = g1 ⊞ d1 := by
    rw [CommRing.add_assoc d1 (⊖d2) (g1 ⊞ d2), CommRing.add_comm g1 d2,
        ← CommRing.add_assoc (⊖d2) d2 g1, CommRing.add_left_neg, CommRing.zero_add, CommRing.add_comm]
  rw [hl, hr] at h1; exact h1.symm

/-- Theorem 1: Bruin-Flynn-Testa (2014) Dual Cube-Square Master Identity over ANY CommRing R. -/
theorem bft_dual_cube_square_master_identity (s t v M H1 H2 : R)
    (h_factor : cu H1 ⊟ (t ⊗ cu H2) = v ⊗ M) :
    let G1 := (s ⊗ M) ⊟ v
    let G2 := (s ⊗ M) ⊞ v
    (G1 ⊞ (two ⊗ v) = G2) ∧
    (sq G1 ⊞ (four ⊗ s ⊗ cu H1) = sq G2 ⊞ (four ⊗ s ⊗ t ⊗ cu H2)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · change ((s ⊗ M) ⊞ (⊖v)) ⊞ ((I ⊞ I) ⊗ v) = (s ⊗ M) ⊞ v
    rw [CommRing.right_distrib, CommRing.one_mul, CommRing.add_assoc (s ⊗ M),
        ← CommRing.add_assoc (⊖v) v v, CommRing.add_left_neg, CommRing.zero_add]
  · apply rearrange_eq_p
    rw [diff_sq_p (s ⊗ M) v]
    have hmul := congrArg (fun x => (four ⊗ s) ⊗ x) h_factor
    have hl : (four ⊗ s) ⊗ (cu H1 ⊟ (t ⊗ cu H2)) = (four ⊗ s ⊗ cu H1) ⊟ (four ⊗ s ⊗ t ⊗ cu H2) := by
      change (four ⊗ s) ⊗ (cu H1 ⊞ (⊖(t ⊗ cu H2))) = _
      rw [CommRing.left_distrib, mul_neg_p, CommRing.mul_assoc (four ⊗ s) t (cu H2)]; rfl
    have hr : (four ⊗ s) ⊗ (v ⊗ M) = four ⊗ (s ⊗ M) ⊗ v := by
      rw [CommRing.mul_assoc four s (v ⊗ M), CommRing.mul_comm v M,
          ← CommRing.mul_assoc s M v, ← CommRing.mul_assoc four (s ⊗ M) v]
    rw [hl, hr] at hmul; exact hmul.symm

structure Mat2 (R : Type) where
  m11 : R
  m12 : R
  m21 : R
  m22 : R

private def mat2_id : Mat2 R := ⟨I, O, O, I⟩
private def mat2_tr (X : Mat2 R) : Mat2 R := ⟨X.m11, X.m21, X.m12, X.m22⟩
private def mat2_mul (X Y : Mat2 R) : Mat2 R :=
  ⟨(X.m11 ⊗ Y.m11) ⊞ (X.m12 ⊗ Y.m21), (X.m11 ⊗ Y.m12) ⊞ (X.m12 ⊗ Y.m22),
   (X.m21 ⊗ Y.m11) ⊞ (X.m22 ⊗ Y.m21), (X.m21 ⊗ Y.m12) ⊞ (X.m22 ⊗ Y.m22)⟩
private def mat2_sub (X Y : Mat2 R) : Mat2 R :=
  ⟨X.m11 ⊟ Y.m11, X.m12 ⊟ Y.m12, X.m21 ⊟ Y.m21, X.m22 ⊟ Y.m22⟩
private def mat2_zero : Mat2 R := ⟨O, O, O, O⟩

private theorem mat2_id_mul_p (X : Mat2 R) : mat2_mul (mat2_id (R := R)) X = X := by
  cases X with | mk a b c d =>
    unfold mat2_mul mat2_id; simp only []
    rw [CommRing.one_mul, zero_mul_p, CommRing.add_zero, CommRing.one_mul, zero_mul_p, CommRing.add_zero,
        zero_mul_p, CommRing.one_mul, CommRing.zero_add, zero_mul_p, CommRing.one_mul, CommRing.zero_add]

private theorem mat2_mul_id_p (X : Mat2 R) : mat2_mul X (mat2_id (R := R)) = X := by
  cases X with | mk a b c d =>
    unfold mat2_mul mat2_id; simp only []
    rw [CommRing.mul_one, mul_zero_p, CommRing.add_zero, mul_zero_p, CommRing.mul_one, CommRing.zero_add,
        CommRing.mul_one, mul_zero_p, CommRing.add_zero, mul_zero_p, CommRing.mul_one, CommRing.zero_add]

private theorem eq_of_sub_zero_p {a b : R} (h : a ⊟ b = O) : a = b := by
  have h1 : (a ⊞ (⊖b)) ⊞ b = O ⊞ b := congrArg (fun x => x ⊞ b) h
  rw [CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero, CommRing.zero_add] at h1; exact h1

/-- Theorem 2: Sp_4 Unipotent Maximal-Isotropic Eigenvalue Law over ANY CommRing R.
    A block-upper-triangular symplectic matrix [[I_2, B], [0, A]] forces A = I_2 and B^T = B. -/
theorem sp4_unipotent_maximal_isotropic_law (A B : Mat2 R)
    (h12 : mat2_mul (mat2_tr (mat2_id (R := R))) A = mat2_id)
    (h22 : mat2_sub (mat2_mul (mat2_tr B) A) (mat2_mul (mat2_tr A) B) = mat2_zero) :
    A = mat2_id ∧ mat2_tr B = B := by
  have hid : mat2_tr (mat2_id (R := R)) = mat2_id := rfl
  rw [hid, mat2_id_mul_p] at h12
  refine ⟨h12, ?_⟩
  rw [h12, hid, mat2_mul_id_p, mat2_id_mul_p] at h22
  cases B with | mk b11 b12 b21 b22 =>
    change Mat2.mk (b11 ⊟ b11) (b21 ⊟ b12) (b12 ⊟ b21) (b22 ⊟ b22) = Mat2.mk O O O O at h22
    injection h22 with _ he12 _ _
    have e21 : b21 = b12 := eq_of_sub_zero_p he12
    change Mat2.mk b11 b21 b12 b22 = Mat2.mk b11 b12 b21 b22
    rw [e21]

/-- Theorem 3: Symplectic Transvection Unipotence Law (T - I)^2 = 0 over ANY CommRing R.
    For any symplectic transvection T(v) = v + c * omega(v, r) * r with omega(r, r) = 0,
    applying (T - I) twice yields c * omega(c * omega(v, r) * r, r) = c^2 * omega(v, r) * omega(r, r) = 0. -/
theorem symplectic_transvection_unipotent_law (c om_vr om_rr : R) (hiso : om_rr = O) :
    c ⊗ ((c ⊗ om_vr) ⊗ om_rr) = O := by
  rw [hiso, mul_zero_p, mul_zero_p]

/-- Theorem 4: Bruin-Flynn-Testa Birational Involution psi_3 Product-Invariance & Involution Law. -/
theorem bft_psi3_product_and_involution_law (r3 s t r3_inv st1_inv : R)
    (hr3 : r3 ⊗ r3_inv = I) (hst1 : (s ⊗ t ⊞ I) ⊗ st1_inv = I) :
    let s3 := (t ⊗ (s ⊗ t ⊞ I)) ⊗ r3_inv
    let t3 := (r3 ⊗ s) ⊗ st1_inv
    (s3 ⊗ t3 = s ⊗ t) ∧
    (((t3 ⊗ (s3 ⊗ t3 ⊞ I)) ⊗ r3_inv = s) ∧ ((r3 ⊗ s3) ⊗ st1_inv = t)) := by
  dsimp only
  have hprod : ((t ⊗ (s ⊗ t ⊞ I)) ⊗ r3_inv) ⊗ ((r3 ⊗ s) ⊗ st1_inv) = s ⊗ t := by
    rw [CommRing.mul_assoc (t ⊗ (s ⊗ t ⊞ I)) r3_inv ((r3 ⊗ s) ⊗ st1_inv),
        ← CommRing.mul_assoc r3_inv (r3 ⊗ s) st1_inv, ← CommRing.mul_assoc r3_inv r3 s,
        CommRing.mul_comm r3_inv r3, hr3, CommRing.one_mul, CommRing.mul_comm s st1_inv,
        ← CommRing.mul_assoc (t ⊗ (s ⊗ t ⊞ I)) st1_inv s, CommRing.mul_assoc t (s ⊗ t ⊞ I) st1_inv,
        hst1, CommRing.mul_one, CommRing.mul_comm]
  refine ⟨hprod, ?_, ?_⟩
  · rw [hprod, CommRing.mul_assoc (r3 ⊗ s) st1_inv (s ⊗ t ⊞ I), CommRing.mul_comm st1_inv (s ⊗ t ⊞ I),
        hst1, CommRing.mul_one, CommRing.mul_assoc r3 s r3_inv, CommRing.mul_comm s r3_inv,
        ← CommRing.mul_assoc r3 r3_inv s, hr3, CommRing.one_mul]
  · rw [← CommRing.mul_assoc r3 (t ⊗ (s ⊗ t ⊞ I)) r3_inv, CommRing.mul_comm r3 (t ⊗ (s ⊗ t ⊞ I)),
        CommRing.mul_assoc (t ⊗ (s ⊗ t ⊞ I)) r3 r3_inv, hr3, CommRing.mul_one,
        CommRing.mul_assoc t (s ⊗ t ⊞ I) st1_inv, hst1, CommRing.mul_one]

/-- Theorem 5: Universal 3-Adic Symplectic Frobenius Conjugation Law U * M' = M * U.
    Governs depth-2 and depth-3 BFT isogeny walks: shifting by U = diag(1, tau) sends
    M = [[1 + tau A, B], [tau C, 1 + tau D]] to M' = [[1 + tau A, tau B], [C, 1 + tau D]]. -/
theorem three_adic_symplectic_frobenius_conjugation (tau A B C D : R) :
    let m11 := I ⊞ (tau ⊗ A)
    let m22 := I ⊞ (tau ⊗ D)
    ((I ⊗ m11 = m11 ⊗ I) ∧ (I ⊗ (tau ⊗ B) = B ⊗ tau) ∧
     (tau ⊗ C = (tau ⊗ C) ⊗ I) ∧ (tau ⊗ m22 = m22 ⊗ tau)) ∧
    ((I ⊞ (O ⊗ A) = I) ∧ (O ⊗ B = O) ∧ (O ⊗ C = O) ∧ (I ⊞ (O ⊗ D) = I)) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [CommRing.one_mul, CommRing.mul_one]
  · rw [CommRing.one_mul, CommRing.mul_comm]
  · rw [CommRing.mul_one]
  · rw [CommRing.mul_comm]
  · rw [zero_mul_p, CommRing.add_zero]
  · exact zero_mul_p B
  · exact zero_mul_p C
  · rw [zero_mul_p, CommRing.add_zero]

end RingLaws

/-- Theorem 6: Exact Humbert-H_9 Degeneration Delta(-6, 4/3, 9) = 0 over Z & BFT Group Orders. -/
theorem humbert_h9_delta_exact_vanishing :
    let r : Int := -6
    let t : Int := 9
    let c0 : Int := r * r * r - 3 * r * t + t * t + t
    let c1 : Int := -(r - t) * (3 * r * r * r - r * r - 7 * r * t + 2 * t * t + 3 * t)
    (c0 = 36 ∧ c1 = -1755) ∧
    (16 * c0 * c0 + 12 * c1 + 9 * c0 = 0) ∧
    (((3 ^ 2 - 1) * (3 ^ 2 - 3)) / (3 - 1) = 24 ∧ 24 * 2 = 48) :=
  ⟨⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩⟩

end PaperXXXIII.BruinFlynnTestaIsogenies
