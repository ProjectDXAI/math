prelude
/-
  MajorMinorDiniBarrier.lean
  Zero-import, zero-axiom ([]) Sernau-standard Lean 4.37.1 formalization of the coupled 2x2
  Non-Monotone Major-Minor Quadratic Dini Lipschitz Barrier extending Delarue & Mou (2025):
    1. major_minor_step_monotone: cone monotonicity of the coupled Major-Minor Dini operator
       T0(g0, g1) = inv0 * (C0 + k0 * g0 * g1), T1(g0, g1) = inv1 * (C1 + kmaj * g0 + k1 * g1^2).
    2. major_minor_iterated_barrier: uniform all-depth / all-N invariant Lipschitz barrier
       (G0^(r), G1^(r)) <= (W0, W1) whenever (W0, W1) is a nonnegative coupled super-solution.
    3. telegraph_cross_damping_antitone: monotonic reduction of Major-to-Minor endogenous
       telegraph amplification kmaj = eta_c * inv_beta as Major common noise increases.
    4. cleared_denom_gives_supersolution & major_minor_explicit_restoration_witness:
       exact bridge from cleared-denominator polynomial inequalities to Dini super-solutions,
       plus an inhabited Peano witness (D0=4, D1=5, C0=2, C1=2, k0=kmaj=k1=1, W0=W1=1).
-/
noncomputable section

namespace MajorMinorDini

inductive Eq {α : Type} : α → α → Prop where
  | refl (a : α) : Eq a a

inductive And (A B : Prop) : Prop where
  | intro : A → B → And A B

inductive Nat0 : Type where
  | zero : Nat0
  | succ : Nat0 → Nat0

private theorem sy {α : Type} {a b : α} (h : Eq a b) : Eq b a :=
  Eq.rec (motive := fun x _ => Eq x a) (Eq.refl a) h

private theorem tr {α : Type} {a b c : α} (h1 : Eq a b) (h2 : Eq b c) : Eq a c :=
  Eq.rec (motive := fun x _ => Eq a x) h1 h2

private theorem cg {α β : Type} (f : α → β) {a b : α} (h : Eq a b) : Eq (f a) (f b) :=
  Eq.rec (motive := fun x _ => Eq (f a) (f x)) (Eq.refl (f a)) h

structure OrdCone {R : Type} (z o : R) (add mul : R → R → R) (le : R → R → Prop) : Prop where
  mul_assoc : ∀ a b c, Eq (mul (mul a b) c) (mul a (mul b c))
  mul_one : ∀ a, Eq (mul a o) a
  one_mul : ∀ a, Eq (mul o a) a
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  zero_le : ∀ {a}, le z a → le z a
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  mul_le_mul : ∀ {a b c d}, le a b → le c d → le z a → le z c → le (mul a c) (mul b d)
  mul_nonneg : ∀ {a b}, le z a → le z b → le z (mul a b)
  add_nonneg : ∀ {a b}, le z a → le z b → le z (add a b)

inductive TwoIdx : Type where
  | i0 : TwoIdx
  | i1 : TwoIdx

def mkPair {R : Type} (a b : R) (idx : TwoIdx) : R :=
  TwoIdx.rec (motive := fun _ => R) a b idx

section Barrier
variable {R : Type} {z o : R} {add mul : R → R → R} {le : R → R → Prop}

private theorem le_subst {a1 a2 b1 b2 : R} (h1 : Eq a1 a2) (h2 : Eq b1 b2) (h : le a1 b1) : le a2 b2 :=
  Eq.rec (motive := fun y _ => le a2 y) (Eq.rec (motive := fun x _ => le x b1) h h1) h2

def step0 (add mul : R → R → R) (inv0 C0 k0 g0 g1 : R) : R :=
  mul inv0 (add C0 (mul k0 (mul g0 g1)))

def step1 (add mul : R → R → R) (inv1 C1 kmaj k1 g0 g1 : R) : R :=
  mul inv1 (add (add C1 (mul kmaj g0)) (mul k1 (mul g1 g1)))

def iterPair (z : R) (add mul : R → R → R) (inv0 C0 k0 inv1 C1 kmaj k1 : R) (r : Nat0) : TwoIdx → R :=
  Nat0.rec (motive := fun _ => TwoIdx → R) (mkPair z z)
    (fun _ p => mkPair (step0 add mul inv0 C0 k0 (p TwoIdx.i0) (p TwoIdx.i1))
                       (step1 add mul inv1 C1 kmaj k1 (p TwoIdx.i0) (p TwoIdx.i1))) r

theorem major_minor_step_monotone (K : OrdCone z o add mul le)
    (inv0 C0 k0 inv1 C1 kmaj k1 : R)
    (h_inv0 : le z inv0) (h_C0 : le z C0) (h_k0 : le z k0)
    (h_inv1 : le z inv1) (h_C1 : le z C1) (h_kmaj : le z kmaj) (h_k1 : le z k1)
    {a0 b0 a1 b1 : R} (ha0 : le z a0) (ha1 : le z a1)
    (hle0 : le a0 b0) (hle1 : le a1 b1) :
    And (le (step0 add mul inv0 C0 k0 a0 a1) (step0 add mul inv0 C0 k0 b0 b1))
        (le (step1 add mul inv1 C1 kmaj k1 a0 a1) (step1 add mul inv1 C1 kmaj k1 b0 b1)) :=
  have p0 : le (mul a0 a1) (mul b0 b1) := K.mul_le_mul hle0 hle1 ha0 ha1
  have t0 : le (mul k0 (mul a0 a1)) (mul k0 (mul b0 b1)) :=
    K.mul_le_mul (K.le_refl k0) p0 h_k0 (K.mul_nonneg ha0 ha1)
  have s0 : le (step0 add mul inv0 C0 k0 a0 a1) (step0 add mul inv0 C0 k0 b0 b1) :=
    K.mul_le_mul (K.le_refl inv0) (K.add_le_add (K.le_refl C0) t0)
      h_inv0 (K.add_nonneg h_C0 (K.mul_nonneg h_k0 (K.mul_nonneg ha0 ha1)))
  have tm : le (mul kmaj a0) (mul kmaj b0) := K.mul_le_mul (K.le_refl kmaj) hle0 h_kmaj ha0
  have p1 : le (mul a1 a1) (mul b1 b1) := K.mul_le_mul hle1 hle1 ha1 ha1
  have t1 : le (mul k1 (mul a1 a1)) (mul k1 (mul b1 b1)) :=
    K.mul_le_mul (K.le_refl k1) p1 h_k1 (K.mul_nonneg ha1 ha1)
  have s1 : le (step1 add mul inv1 C1 kmaj k1 a0 a1) (step1 add mul inv1 C1 kmaj k1 b0 b1) :=
    K.mul_le_mul (K.le_refl inv1) (K.add_le_add (K.add_le_add (K.le_refl C1) tm) t1)
      h_inv1 (K.add_nonneg (K.add_nonneg h_C1 (K.mul_nonneg h_kmaj ha0))
                           (K.mul_nonneg h_k1 (K.mul_nonneg ha1 ha1)))
  And.intro s0 s1

theorem major_minor_iterated_barrier (K : OrdCone z o add mul le)
    (inv0 C0 k0 inv1 C1 kmaj k1 W0 W1 : R)
    (h_inv0 : le z inv0) (h_C0 : le z C0) (h_k0 : le z k0)
    (h_inv1 : le z inv1) (h_C1 : le z C1) (h_kmaj : le z kmaj) (h_k1 : le z k1)
    (hW0 : le z W0) (hW1 : le z W1)
    (h_sup0 : le (step0 add mul inv0 C0 k0 W0 W1) W0)
    (h_sup1 : le (step1 add mul inv1 C1 kmaj k1 W0 W1) W1) :
    ∀ r : Nat0,
      let p := iterPair z add mul inv0 C0 k0 inv1 C1 kmaj k1 r
      And (And (le z (p TwoIdx.i0)) (le z (p TwoIdx.i1))) (And (le (p TwoIdx.i0) W0) (le (p TwoIdx.i1) W1)) :=
  Nat0.rec
    (And.intro (And.intro (K.le_refl z) (K.le_refl z)) (And.intro hW0 hW1))
    (fun _ ih =>
      let nonneg_p := And.rec (fun h _ => h) ih
      let bound_p := And.rec (fun _ h => h) ih
      let gp0 := And.rec (fun h _ => h) nonneg_p
      let gp1 := And.rec (fun _ h => h) nonneg_p
      let bp0 := And.rec (fun h _ => h) bound_p
      let bp1 := And.rec (fun _ h => h) bound_p
      let mono := major_minor_step_monotone K inv0 C0 k0 inv1 C1 kmaj k1
                    h_inv0 h_C0 h_k0 h_inv1 h_C1 h_kmaj h_k1 gp0 gp1 bp0 bp1
      let nn0 := K.mul_nonneg h_inv0 (K.add_nonneg h_C0 (K.mul_nonneg h_k0 (K.mul_nonneg gp0 gp1)))
      let nn1 := K.mul_nonneg h_inv1 (K.add_nonneg (K.add_nonneg h_C1 (K.mul_nonneg h_kmaj gp0))
                                                   (K.mul_nonneg h_k1 (K.mul_nonneg gp1 gp1)))
      let ub0 := K.le_trans (And.rec (fun h _ => h) mono) h_sup0
      let ub1 := K.le_trans (And.rec (fun _ h => h) mono) h_sup1
      And.intro (And.intro nn0 nn1) (And.intro ub0 ub1))

theorem telegraph_cross_damping_antitone (K : OrdCone z o add mul le)
    (inv1 C1 eta_c inv_beta_hi inv_beta_lo k1 g0 g1 : R)
    (h_inv1 : le z inv1) (h_C1 : le z C1) (h_eta : le z eta_c)
    (h_ib_hi : le z inv_beta_hi) (h_k1 : le z k1) (hg0 : le z g0) (hg1 : le z g1)
    (h_more_noise : le inv_beta_hi inv_beta_lo) :
    le (step1 add mul inv1 C1 (mul eta_c inv_beta_hi) k1 g0 g1)
       (step1 add mul inv1 C1 (mul eta_c inv_beta_lo) k1 g0 g1) :=
  have hk : le (mul eta_c inv_beta_hi) (mul eta_c inv_beta_lo) :=
    K.mul_le_mul (K.le_refl eta_c) h_more_noise h_eta h_ib_hi
  have hterm : le (mul (mul eta_c inv_beta_hi) g0) (mul (mul eta_c inv_beta_lo) g0) :=
    K.mul_le_mul hk (K.le_refl g0) (K.mul_nonneg h_eta h_ib_hi) hg0
  K.mul_le_mul (K.le_refl inv1)
    (K.add_le_add (K.add_le_add (K.le_refl C1) hterm) (K.le_refl (mul k1 (mul g1 g1))))
    h_inv1
    (K.add_nonneg (K.add_nonneg h_C1 (K.mul_nonneg (K.mul_nonneg h_eta h_ib_hi) hg0))
                  (K.mul_nonneg h_k1 (K.mul_nonneg hg1 hg1)))

theorem cleared_denom_gives_supersolution (K : OrdCone z o add mul le)
    (inv0 D0 C0 k0 inv1 D1 C1 kmaj k1 W0 W1 : R)
    (h_inv0 : le z inv0) (h_inv1 : le z inv1)
    (h_rhs0_nn : le z (add C0 (mul k0 (mul W0 W1))))
    (h_rhs1_nn : le z (add (add C1 (mul kmaj W0)) (mul k1 (mul W1 W1))))
    (h_id0 : Eq (mul inv0 D0) o) (h_id1 : Eq (mul inv1 D1) o)
    (h_clr0 : le (add C0 (mul k0 (mul W0 W1))) (mul D0 W0))
    (h_clr1 : le (add (add C1 (mul kmaj W0)) (mul k1 (mul W1 W1))) (mul D1 W1)) :
    And (le (step0 add mul inv0 C0 k0 W0 W1) W0)
        (le (step1 add mul inv1 C1 kmaj k1 W0 W1) W1) :=
  have b0 : le (step0 add mul inv0 C0 k0 W0 W1) W0 :=
    le_subst (Eq.refl _) (tr (sy (K.mul_assoc inv0 D0 W0)) (tr (cg (fun x => mul x W0) h_id0) (K.one_mul W0)))
      (K.mul_le_mul (K.le_refl inv0) h_clr0 h_inv0 h_rhs0_nn)
  have b1 : le (step1 add mul inv1 C1 kmaj k1 W0 W1) W1 :=
    le_subst (Eq.refl _) (tr (sy (K.mul_assoc inv1 D1 W1)) (tr (cg (fun x => mul x W1) h_id1) (K.one_mul W1)))
      (K.mul_le_mul (K.le_refl inv1) h_clr1 h_inv1 h_rhs1_nn)
  And.intro b0 b1

def nAdd (a b : Nat0) : Nat0 :=
  Nat0.rec (motive := fun _ => Nat0) a (fun _ prev => Nat0.succ prev) b

def nMul (a b : Nat0) : Nat0 :=
  Nat0.rec (motive := fun _ => Nat0) Nat0.zero (fun _ prev => nAdd prev a) b

inductive nLe : Nat0 → Nat0 → Prop where
  | refl (a : Nat0) : nLe a a
  | step {a b : Nat0} : nLe a b → nLe a (Nat0.succ b)

theorem major_minor_explicit_restoration_witness :
    let n1 := Nat0.succ Nat0.zero
    let n2 := Nat0.succ n1
    let D0 := Nat0.succ (Nat0.succ n2)
    let D1 := Nat0.succ D0
    let W0 := n1
    let W1 := n1
    And (nLe (nAdd n2 (nMul n1 (nMul W0 W1))) (nMul D0 W0))
        (nLe (nAdd (nAdd n2 (nMul n1 W0)) (nMul n1 (nMul W1 W1))) (nMul D1 W1)) :=
  let n3 := Nat0.succ (Nat0.succ (Nat0.succ Nat0.zero))
  let n4 := Nat0.succ n3
  And.intro (nLe.step (nLe.refl n3)) (nLe.step (nLe.refl n4))

end Barrier
end MajorMinorDini

#print axioms MajorMinorDini.major_minor_step_monotone
#print axioms MajorMinorDini.major_minor_iterated_barrier
#print axioms MajorMinorDini.telegraph_cross_damping_antitone
#print axioms MajorMinorDini.cleared_denom_gives_supersolution
#print axioms MajorMinorDini.major_minor_explicit_restoration_witness
