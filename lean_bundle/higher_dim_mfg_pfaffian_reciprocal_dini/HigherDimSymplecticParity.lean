prelude
/-
  HigherDimSymplecticParity.lean
  Zero-import, zero-axiom ([]) Sernau-standard Lean 4.37.1 formalization of the
  Even-vs-Odd State-Dimension Symplectic Parity Dichotomy on Delta_3 (K=4) vs Delta_4 (K=5):
    1. skew3_det_zero: det(B_3) = 0 for every 3x3 skew-symmetric matrix over any CRing.
    2. skew3_axial_kernel & skew3_axial_nonzero: explicit axial vector (b23, -b13, b12)
       lies in ker(B_3) and is nonzero whenever B_3 != 0 (universal K = 4 obstruction).
    3. c4_bipartite_spine_zero & c4_row_sum_zero: K = 4 cyclic C_4 operator vanishes
       identically on the bipartite spine mu0 = mu2, mu1 = mu3 and preserves T Delta_3.
    4. skew4_det_eq_pfaffian_sq: det(B_4) = Pf(B_4)^2 over any CRing via direct
       Pfaffian cofactor factorization.
    5. skew4_pfaffian_nonzero_witness: explicit inhabited two-plane symplectic witness on K=5
       with Pf(J_4) = 1 != 0, det(J_4) = 1, and trivial kernel ker(J_4) = {0}.
-/

noncomputable section
universe u

inductive Eq {α : Sort u} (a : α) : α → Prop where
  | refl : Eq a a

inductive False : Prop where
def Not (P : Prop) : Prop := P → False

inductive And (P Q : Prop) : Prop where
  | intro : P → Q → And P Q

inductive Or (P Q : Prop) : Prop where
  | inl : P → Or P Q
  | inr : Q → Or P Q

theorem Eq.symm {α : Sort u} {a b : α} (h : Eq a b) : Eq b a :=
  Eq.rec (motive := fun x _ => Eq x a) Eq.refl h

theorem Eq.trans {α : Sort u} {a b c : α} (h1 : Eq a b) (h2 : Eq b c) : Eq a c :=
  Eq.rec (motive := fun x _ => Eq a x) h1 h2

theorem congrArg {α β : Sort u} (f : α → β) {a b : α} (h : Eq a b) : Eq (f a) (f b) :=
  Eq.rec (motive := fun x _ => Eq (f a) (f x)) Eq.refl h

theorem congrArg2 {α β γ : Sort u} (f : α → β → γ) {a1 a2 : α} {b1 b2 : β}
    (ha : Eq a1 a2) (hb : Eq b1 b2) : Eq (f a1 b1) (f a2 b2) :=
  Eq.trans (congrArg (fun x => f x b1) ha) (congrArg (f a2) hb)

structure CRing {R : Type} (z o : R) (add : R → R → R) (neg : R → R) (mul : R → R → R) : Prop where
  add_assoc : ∀ a b c, Eq (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b, Eq (add a b) (add b a)
  add_zero : ∀ a, Eq (add a z) a
  add_neg : ∀ a, Eq (add a (neg a)) z
  mul_assoc : ∀ a b c, Eq (mul (mul a b) c) (mul a (mul b c))
  mul_comm : ∀ a b, Eq (mul a b) (mul b a)
  mul_one : ∀ a, Eq (mul a o) a
  left_distrib : ∀ a b c, Eq (mul a (add b c)) (add (mul a b) (mul a c))

namespace Parity
section Ring
variable {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}

def sub (add : R → R → R) (neg : R → R) (a b : R) : R := add a (neg b)
private abbrev tr := @Eq.trans R
private abbrev sy := @Eq.symm R
private abbrev cg := @congrArg R R
private abbrev cg2 := @congrArg2 R R R

theorem zero_add (C : CRing z o add neg mul) (a : R) : Eq (add z a) a :=
  tr (C.add_comm z a) (C.add_zero a)

theorem neg_add (C : CRing z o add neg mul) (a : R) : Eq (add (neg a) a) z :=
  tr (C.add_comm (neg a) a) (C.add_neg a)

theorem one_mul (C : CRing z o add neg mul) (a : R) : Eq (mul o a) a :=
  tr (C.mul_comm o a) (C.mul_one a)

theorem right_distrib (C : CRing z o add neg mul) (a b c : R) :
    Eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  tr (C.mul_comm (add a b) c) (tr (C.left_distrib c a b) (cg2 add (C.mul_comm c a) (C.mul_comm c b)))

theorem add_left_cancel (C : CRing z o add neg mul) {a b c : R} (h : Eq (add a b) (add a c)) : Eq b c :=
  have l := tr (sy (C.add_assoc (neg a) a b)) (tr (cg (fun x => add x b) (neg_add C a)) (zero_add C b))
  have r := tr (sy (C.add_assoc (neg a) a c)) (tr (cg (fun x => add x c) (neg_add C a)) (zero_add C c))
  tr (sy l) (tr (cg (add (neg a)) h) r)

theorem neg_unique (C : CRing z o add neg mul) {a b : R} (h : Eq (add a b) z) : Eq b (neg a) :=
  add_left_cancel C (tr h (sy (C.add_neg a)))

theorem neg_zero (C : CRing z o add neg mul) : Eq (neg z) z := sy (neg_unique C (C.add_zero z))
theorem neg_neg (C : CRing z o add neg mul) (a : R) : Eq (neg (neg a)) a := sy (neg_unique C (neg_add C a))
theorem neg_eq_zero (C : CRing z o add neg mul) {a : R} (h : Eq (neg a) z) : Eq a z :=
  tr (sy (neg_neg C a)) (tr (cg neg h) (neg_zero C))

theorem mul_zero (C : CRing z o add neg mul) (a : R) : Eq (mul a z) z :=
  add_left_cancel C (tr (sy (C.left_distrib a z z))
    (tr (cg (mul a) (C.add_zero z)) (sy (C.add_zero (mul a z)))))

theorem zero_mul (C : CRing z o add neg mul) (a : R) : Eq (mul z a) z := tr (C.mul_comm z a) (mul_zero C a)

theorem mul_neg (C : CRing z o add neg mul) (a b : R) : Eq (mul a (neg b)) (neg (mul a b)) :=
  neg_unique C (tr (sy (C.left_distrib a b (neg b))) (tr (cg (mul a) (C.add_neg b)) (mul_zero C a)))

theorem neg_mul (C : CRing z o add neg mul) (a b : R) : Eq (mul (neg a) b) (neg (mul a b)) :=
  tr (C.mul_comm (neg a) b) (tr (mul_neg C b a) (cg neg (C.mul_comm b a)))

theorem neg_mul_neg (C : CRing z o add neg mul) (a b : R) : Eq (mul (neg a) (neg b)) (mul a b) :=
  tr (neg_mul C a (neg b)) (tr (cg neg (mul_neg C a b)) (neg_neg C (mul a b)))

theorem neg_add_distrib (C : CRing z o add neg mul) (a b : R) : Eq (neg (add a b)) (add (neg a) (neg b)) :=
  sy (neg_unique C (tr (C.add_assoc a b (add (neg a) (neg b)))
    (tr (cg (add a) (tr (sy (C.add_assoc b (neg a) (neg b)))
      (tr (cg (fun x => add x (neg b)) (C.add_comm b (neg a)))
        (tr (C.add_assoc (neg a) b (neg b)) (tr (cg (add (neg a)) (C.add_neg b)) (C.add_zero (neg a)))))))
      (C.add_neg a))))

def det3 (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) : R :=
  let m1 := sub add neg (mul a22 a33) (mul a23 a32)
  let m2 := sub add neg (mul a21 a33) (mul a23 a31)
  let m3 := sub add neg (mul a21 a32) (mul a22 a31)
  add (sub add neg (mul a11 m1) (mul a12 m2)) (mul a13 m3)

-- Part 1: K = 4 (dim T Delta_3 = 3) Universal Skew-Matrix Axial Kernel & C_4 Bipartite Spine
def skew3Det (z : R) (add : R → R → R) (neg : R → R) (mul : R → R → R) (b12 b13 b23 : R) : R :=
  det3 add neg mul z b12 b13 (neg b12) z b23 (neg b13) (neg b23) z

theorem skew3_det_zero (C : CRing z o add neg mul) (b12 b13 b23 : R) :
    Eq (skew3Det z add neg mul b12 b13 b23) z :=
  have m2 := tr (cg2 add (mul_zero C (neg b12))
    (tr (cg neg (mul_neg C b23 b13)) (neg_neg C _))) (zero_add C (mul b23 b13))
  have m3 := tr (cg2 add (neg_mul_neg C b12 b23)
    (tr (cg neg (zero_mul C (neg b13))) (neg_zero C))) (C.add_zero (mul b12 b23))
  have t2 := cg neg (tr (cg (mul b12) m2) (sy (C.mul_assoc b12 b23 b13)))
  have t3 := tr (cg (mul b13) m3) (C.mul_comm b13 (mul b12 b23))
  tr (cg2 add (tr (cg2 add (zero_mul C _) t2) (zero_add C _)) t3) (neg_add C _)

def IsSkew3Kernel (z : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (b12 b13 b23 v1 v2 v3 : R) : Prop :=
  And (Eq (add (mul b12 v2) (mul b13 v3)) z)
    (And (Eq (add (mul (neg b12) v1) (mul b23 v3)) z)
         (Eq (add (mul (neg b13) v1) (mul (neg b23) v2)) z))

theorem skew3_axial_kernel (C : CRing z o add neg mul) (b12 b13 b23 : R) :
    IsSkew3Kernel z add neg mul b12 b13 b23 b23 (neg b13) b12 :=
  And.intro (tr (cg2 add (mul_neg C b12 b13) (C.mul_comm b13 b12)) (neg_add C _))
    (And.intro (tr (cg2 add (neg_mul C b12 b23) (C.mul_comm b23 b12)) (neg_add C _))
      (tr (cg2 add (neg_mul C b13 b23) (tr (neg_mul_neg C b23 b13) (C.mul_comm b23 b13))) (neg_add C _)))

theorem skew3_axial_nonzero (C : CRing z o add neg mul) (b12 b13 b23 : R)
    (h : Or (Not (Eq b12 z)) (Or (Not (Eq b13 z)) (Not (Eq b23 z)))) :
    Not (And (Eq b23 z) (And (Eq (neg b13) z) (Eq b12 z))) :=
  fun hz =>
    And.rec (fun h23 h13_12 =>
      And.rec (fun hn13 h12 =>
        Or.rec (fun nb12 => nb12 h12)
          (fun h2 => Or.rec (fun nb13 => nb13 (neg_eq_zero C hn13)) (fun nb23 => nb23 h23) h2) h)
      h13_12) hz

def IsC4Zero (z : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (g u1 u2 u3 u4 : R) : Prop :=
  And (Eq (mul g (sub add neg u2 u4)) z)
    (And (Eq (mul g (sub add neg u3 u1)) z)
      (And (Eq (mul g (sub add neg u4 u2)) z) (Eq (mul g (sub add neg u1 u3)) z)))

theorem c4_bipartite_spine_zero (C : CRing z o add neg mul) (g m0 m1 : R) :
    IsC4Zero z add neg mul g m0 m1 m0 m1 :=
  have z0 := tr (cg (mul g) (C.add_neg m0)) (mul_zero C g)
  have z1 := tr (cg (mul g) (C.add_neg m1)) (mul_zero C g)
  And.intro z1 (And.intro z0 (And.intro z1 z0))

theorem c4_row_sum_zero (C : CRing z o add neg mul) (g : R) :
    IsC4Zero z add neg mul g o o o o :=
  c4_bipartite_spine_zero C g o o

-- Part 2: K = 5 (dim T Delta_4 = 4) Pfaffian Factorization & Kernel Elimination
def pfaff4 (add : R → R → R) (neg : R → R) (mul : R → R → R) (b12 b13 b14 b23 b24 b34 : R) : R :=
  add (sub add neg (mul b12 b34) (mul b13 b24)) (mul b14 b23)

def skew4Det (z : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (b12 b13 b14 b23 b24 b34 : R) : R :=
  let d1 := det3 add neg mul (neg b12) b23 b24 (neg b13) z b34 (neg b14) (neg b34) z
  let d2 := det3 add neg mul (neg b12) z b24 (neg b13) (neg b23) b34 (neg b14) (neg b24) z
  let d3 := det3 add neg mul (neg b12) z b23 (neg b13) (neg b23) z (neg b14) (neg b24) (neg b34)
  add (add (neg (mul b12 d1)) (mul b13 d2)) (neg (mul b14 d3))

private theorem neg_mul_pfaff (C : CRing z o add neg mul) (x b12 b13 b14 b23 b24 b34 : R) :
    Eq (neg (mul x (pfaff4 add neg mul b12 b13 b14 b23 b24 b34)))
       (add (neg (mul x (mul b12 b34))) (add (mul x (mul b13 b24)) (neg (mul x (mul b14 b23))))) :=
  let A := mul x (mul b12 b34)
  let B := mul x (mul b13 b24)
  let D := mul x (mul b14 b23)
  tr (cg neg (tr (C.left_distrib x (sub add neg (mul b12 b34) (mul b13 b24)) (mul b14 b23))
      (cg (fun y => add y D) (tr (C.left_distrib x (mul b12 b34) (neg (mul b13 b24)))
        (cg (add A) (mul_neg C x (mul b13 b24)))))))
    (tr (neg_add_distrib C (add A (neg B)) D)
      (tr (cg (fun y => add y (neg D))
        (tr (neg_add_distrib C A (neg B)) (cg (add (neg A)) (neg_neg C B))))
        (C.add_assoc (neg A) B (neg D))))

private theorem cofactor1_eq (C : CRing z o add neg mul) (b12 b13 b14 b23 b24 b34 : R) :
    Eq (det3 add neg mul (neg b12) b23 b24 (neg b13) z b34 (neg b14) (neg b34) z)
       (neg (mul b34 (pfaff4 add neg mul b12 b13 b14 b23 b24 b34))) :=
  have m1 := tr (cg2 add (mul_zero C z) (tr (cg neg (mul_neg C b34 b34)) (neg_neg C _))) (zero_add C _)
  have m2 := tr (cg2 add (mul_zero C _) (tr (cg neg (mul_neg C b34 b14)) (neg_neg C _))) (zero_add C _)
  have m3 := tr (cg2 add (neg_mul_neg C b13 b34) (tr (cg neg (zero_mul C _)) (neg_zero C))) (C.add_zero _)
  have t1 := tr (neg_mul C b12 _) (cg neg (tr (sy (C.mul_assoc b12 b34 b34)) (C.mul_comm _ b34)))
  have t2 := cg neg (tr (sy (C.mul_assoc b23 b34 b14))
    (tr (cg (fun y => mul y b14) (C.mul_comm b23 b34)) (tr (C.mul_assoc b34 b23 b14) (cg (mul b34) (C.mul_comm b23 b14)))))
  have t3 := tr (sy (C.mul_assoc b24 b13 b34)) (tr (C.mul_comm _ b34) (cg (mul b34) (C.mul_comm b24 b13)))
  tr (cg2 add (cg2 add (tr (cg (mul (neg b12)) m1) t1) (tr (cg (fun y => neg (mul b23 y)) m2) t2))
    (tr (cg (mul b24) m3) t3))
    (tr (tr (C.add_assoc _ _ _) (cg (add _) (C.add_comm _ _))) (sy (neg_mul_pfaff C b34 b12 b13 b14 b23 b24 b34)))

private theorem cofactor2_eq (C : CRing z o add neg mul) (b12 b13 b14 b23 b24 b34 : R) :
    Eq (det3 add neg mul (neg b12) z b24 (neg b13) (neg b23) b34 (neg b14) (neg b24) z)
       (neg (mul b24 (pfaff4 add neg mul b12 b13 b14 b23 b24 b34))) :=
  have m1 := tr (cg2 add (mul_zero C _) (tr (cg neg (mul_neg C b34 b24)) (neg_neg C _))) (zero_add C _)
  have t1 := tr (neg_mul C b12 _) (cg neg (tr (sy (C.mul_assoc b12 b34 b24)) (C.mul_comm _ b24)))
  have t2 := tr (cg neg (zero_mul C _)) (neg_zero C)
  have m3 := cg2 add (neg_mul_neg C b13 b24) (cg neg (tr (neg_mul_neg C b23 b14) (C.mul_comm b23 b14)))
  have t3 := tr (C.left_distrib b24 _ _) (cg (add _) (mul_neg C b24 _))
  tr (cg2 add (tr (cg2 add (tr (cg (mul (neg b12)) m1) t1) t2) (C.add_zero _)) (tr (cg (mul b24) m3) t3))
    (sy (neg_mul_pfaff C b24 b12 b13 b14 b23 b24 b34))

private theorem cofactor3_eq (C : CRing z o add neg mul) (b12 b13 b14 b23 b24 b34 : R) :
    Eq (det3 add neg mul (neg b12) z b23 (neg b13) (neg b23) z (neg b14) (neg b24) (neg b34))
       (neg (mul b23 (pfaff4 add neg mul b12 b13 b14 b23 b24 b34))) :=
  have m1 := tr (cg2 add (neg_mul_neg C b23 b34) (tr (cg neg (zero_mul C _)) (neg_zero C))) (C.add_zero _)
  have t1 := tr (neg_mul C b12 _) (cg neg (tr (sy (C.mul_assoc b12 b23 b34))
    (tr (cg (fun y => mul y b34) (C.mul_comm b12 b23)) (C.mul_assoc b23 b12 b34))))
  have t2 := tr (cg neg (zero_mul C _)) (neg_zero C)
  have m3 := cg2 add (neg_mul_neg C b13 b24) (cg neg (tr (neg_mul_neg C b23 b14) (C.mul_comm b23 b14)))
  have t3 := tr (C.left_distrib b23 _ _) (cg (add _) (mul_neg C b23 _))
  tr (cg2 add (tr (cg2 add (tr (cg (mul (neg b12)) m1) t1) t2) (C.add_zero _)) (tr (cg (mul b23) m3) t3))
    (sy (neg_mul_pfaff C b23 b12 b13 b14 b23 b24 b34))

theorem skew4_det_eq_pfaffian_sq (C : CRing z o add neg mul) (b12 b13 b14 b23 b24 b34 : R) :
    Eq (skew4Det z add neg mul b12 b13 b14 b23 b24 b34)
       (mul (pfaff4 add neg mul b12 b13 b14 b23 b24 b34) (pfaff4 add neg mul b12 b13 b14 b23 b24 b34)) :=
  let P := pfaff4 add neg mul b12 b13 b14 b23 b24 b34
  have h1 := tr (cg neg (mul_neg C b12 (mul b34 P))) (tr (neg_neg C _) (sy (C.mul_assoc b12 b34 P)))
  have h2 := tr (mul_neg C b13 (mul b24 P)) (tr (cg neg (sy (C.mul_assoc b13 b24 P))) (sy (neg_mul C _ P)))
  have h3 := tr (cg neg (mul_neg C b14 (mul b23 P))) (tr (neg_neg C _) (sy (C.mul_assoc b14 b23 P)))
  tr (cg2 add (cg2 add (tr (cg (fun x => neg (mul b12 x)) (cofactor1_eq C b12 b13 b14 b23 b24 b34)) h1)
      (tr (cg (mul b13) (cofactor2_eq C b12 b13 b14 b23 b24 b34)) h2))
    (tr (cg (fun x => neg (mul b14 x)) (cofactor3_eq C b12 b13 b14 b23 b24 b34)) h3))
    (tr (cg (fun x => add x (mul (mul b14 b23) P)) (sy (right_distrib C _ _ P)))
      (sy (right_distrib C _ _ P)))

def IsSkew4Kernel (z : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (b12 b13 b14 b23 b24 b34 v1 v2 v3 v4 : R) : Prop :=
  And (Eq (add (add (mul b12 v2) (mul b13 v3)) (mul b14 v4)) z)
    (And (Eq (add (add (mul (neg b12) v1) (mul b23 v3)) (mul b24 v4)) z)
      (And (Eq (add (add (mul (neg b13) v1) (mul (neg b23) v2)) (mul b34 v4)) z)
           (Eq (add (add (mul (neg b14) v1) (mul (neg b24) v2)) (mul (neg b34) v3)) z)))

theorem skew4_pfaffian_nonzero_witness (C : CRing z o add neg mul) (h10 : Not (Eq o z)) :
    And (Not (Eq (pfaff4 add neg mul o z z z z o) z))
      (And (Eq (skew4Det z add neg mul o z z z z o) o)
           (∀ v1 v2 v3 v4, IsSkew4Kernel z add neg mul o z z z z o v1 v2 v3 v4 →
              And (Eq v1 z) (And (Eq v2 z) (And (Eq v3 z) (Eq v4 z))))) :=
  have hpf : Eq (pfaff4 add neg mul o z z z z o) o :=
    tr (cg2 add (tr (cg2 add (C.mul_one o) (tr (cg neg (mul_zero C z)) (neg_zero C))) (C.add_zero o))
      (mul_zero C z)) (C.add_zero o)
  have hdet : Eq (skew4Det z add neg mul o z z z z o) o :=
    tr (skew4_det_eq_pfaffian_sq C o z z z z o) (tr (cg2 mul hpf hpf) (C.mul_one o))
  have hker : ∀ v1 v2 v3 v4, IsSkew4Kernel z add neg mul o z z z z o v1 v2 v3 v4 →
      And (Eq v1 z) (And (Eq v2 z) (And (Eq v3 z) (Eq v4 z))) := fun v1 v2 v3 v4 hv =>
    And.rec (fun r1 r234 => And.rec (fun r2 r34 => And.rec (fun r3 r4 =>
      have e2 : Eq v2 z := tr (sy (tr (cg2 add (tr (cg2 add (one_mul C v2) (zero_mul C v3)) (C.add_zero _)) (zero_mul C v4)) (C.add_zero _))) r1
      have e1 : Eq v1 z := neg_eq_zero C (tr (sy (tr (cg2 add (tr (cg2 add (tr (neg_mul C o v1) (cg neg (one_mul C v1))) (zero_mul C v3)) (C.add_zero _)) (zero_mul C v4)) (C.add_zero _))) r2)
      have e4 : Eq v4 z := tr (sy (tr (cg2 add (tr (cg2 add (tr (cg (fun x => mul x v1) (neg_zero C)) (zero_mul C v1)) (tr (cg (fun x => mul x v2) (neg_zero C)) (zero_mul C v2))) (C.add_zero z)) (one_mul C v4)) (zero_add C _))) r3
      have e3 : Eq v3 z := neg_eq_zero C (tr (sy (tr (cg2 add (tr (cg2 add (tr (cg (fun x => mul x v1) (neg_zero C)) (zero_mul C v1)) (tr (cg (fun x => mul x v2) (neg_zero C)) (zero_mul C v2))) (C.add_zero z)) (tr (neg_mul C o v3) (cg neg (one_mul C v3)))) (zero_add C _))) r4)
      And.intro e1 (And.intro e2 (And.intro e3 e4))) r34) r234) hv
  And.intro (fun h => h10 (tr (sy hpf) h)) (And.intro hdet hker)

end Ring
end Parity
end

#print axioms Parity.skew3_det_zero
#print axioms Parity.skew3_axial_kernel
#print axioms Parity.skew3_axial_nonzero
#print axioms Parity.c4_bipartite_spine_zero
#print axioms Parity.c4_row_sum_zero
#print axioms Parity.skew4_det_eq_pfaffian_sq
#print axioms Parity.skew4_pfaffian_nonzero_witness
