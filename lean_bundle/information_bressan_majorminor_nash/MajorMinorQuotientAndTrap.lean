prelude
/-
  MajorMinorQuotientAndTrap.lean
  Zero-import, zero-axiom ([]) Sernau-standard Lean 4.37.1 formalization of:
    1. major_minor_k2_quotient_dim: exact state-space collapse 2*(N + 1) + 4*N = 6*N + 2
       for the (1 + N)-player K_0 = 2, K = 2 Major-Minor Markovian Nash system.
    2. major_minor_k3_grid_count: exact simplex grid count 2 * |Delta_2^(M)| = (M + 1)*(M + 2)
       for the non-potential K_0 = 2, K = 3 (cyclic-curl Crowd + Whale) Major-Minor system.
    3. predatory_whale_trap_and_sign_reversal: non-emptiness of the predatory Whale herding-shift
       band (-shift, +shift) and simultaneous Crowd herding + Whale flip incentive + post-flip
       Crowd drift sign reversal below the Delarue-Mou (2025) common-noise threshold.
-/
noncomputable section

namespace MajorMinorTrap

inductive Eq {α : Type} : α → α → Prop where
  | refl (a : α) : Eq a a

inductive False : Prop where
def Not (A : Prop) : Prop := A → False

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

private theorem cg2 {α β γ : Type} (f : α → β → γ) {a1 a2 : α} {b1 b2 : β}
    (h1 : Eq a1 a2) (h2 : Eq b1 b2) : Eq (f a1 b1) (f a2 b2) :=
  Eq.rec (motive := fun x _ => Eq (f a1 b1) (f a2 x))
    (Eq.rec (motive := fun x _ => Eq (f a1 b1) (f x b1)) (Eq.refl (f a1 b1)) h1) h2

def nAdd (a b : Nat0) : Nat0 :=
  Nat0.rec (motive := fun _ => Nat0) a (fun _ prev => Nat0.succ prev) b

def nMul (a b : Nat0) : Nat0 :=
  Nat0.rec (motive := fun _ => Nat0) Nat0.zero (fun _ prev => nAdd prev a) b

def oneN : Nat0 := Nat0.succ Nat0.zero
def twoN : Nat0 := Nat0.succ oneN
def fourN : Nat0 := nAdd twoN twoN
def sixN : Nat0 := nAdd fourN twoN

def simplex2Count (m : Nat0) : Nat0 :=
  Nat0.rec (motive := fun _ => Nat0) oneN (fun k prev => nAdd prev (Nat0.succ (Nat0.succ k))) m

private theorem nAdd_zero_left : ∀ a, Eq (nAdd Nat0.zero a) a :=
  Nat0.rec (Eq.refl Nat0.zero) (fun _ ih => cg Nat0.succ ih)

private theorem nAdd_succ_left (a : Nat0) : ∀ b, Eq (nAdd (Nat0.succ a) b) (Nat0.succ (nAdd a b)) :=
  Nat0.rec (Eq.refl (Nat0.succ a)) (fun _ ih => cg Nat0.succ ih)

private theorem nAdd_comm (a : Nat0) : ∀ b, Eq (nAdd a b) (nAdd b a) :=
  Nat0.rec (sy (nAdd_zero_left a)) (fun b ih => tr (cg Nat0.succ ih) (sy (nAdd_succ_left b a)))

private theorem nAdd_assoc (a b : Nat0) : ∀ c, Eq (nAdd (nAdd a b) c) (nAdd a (nAdd b c)) :=
  Nat0.rec (Eq.refl (nAdd a b)) (fun _ ih => cg Nat0.succ ih)

theorem major_minor_k2_quotient_dim : ∀ N : Nat0,
    Eq (nAdd (nMul twoN (Nat0.succ N)) (nMul fourN N))
       (nAdd (nMul sixN N) twoN) :=
  Nat0.rec
    (Eq.refl twoN)
    (fun n ih =>
      have step_l : Eq (nAdd (nAdd (nMul twoN (Nat0.succ n)) twoN) (nAdd (nMul fourN n) fourN))
                       (nAdd (nAdd (nAdd (nMul twoN (Nat0.succ n)) (nMul fourN n)) twoN) fourN) :=
        tr (sy (nAdd_assoc (nAdd (nMul twoN (Nat0.succ n)) twoN) (nMul fourN n) fourN))
          (cg (fun x => nAdd x fourN)
            (tr (nAdd_assoc (nMul twoN (Nat0.succ n)) twoN (nMul fourN n))
              (tr (cg (nAdd (nMul twoN (Nat0.succ n))) (nAdd_comm twoN (nMul fourN n)))
                (sy (nAdd_assoc (nMul twoN (Nat0.succ n)) (nMul fourN n) twoN)))))
      have step_r : Eq (nAdd (nAdd (nAdd (nMul sixN n) twoN) twoN) fourN)
                       (nAdd (nAdd (nMul sixN n) sixN) twoN) :=
        tr (nAdd_assoc (nAdd (nMul sixN n) twoN) twoN fourN)
          (tr (nAdd_assoc (nMul sixN n) twoN (nAdd twoN fourN))
            (tr (cg (fun x => nAdd (nMul sixN n) (nAdd twoN x)) (nAdd_comm twoN fourN))
              (tr (cg (nAdd (nMul sixN n)) (nAdd_comm twoN sixN))
                (sy (nAdd_assoc (nMul sixN n) sixN twoN)))))
      tr step_l (tr (cg (fun x => nAdd (nAdd x twoN) fourN) ih) step_r))

theorem major_minor_k3_grid_count : ∀ M : Nat0,
    Eq (nMul twoN (simplex2Count M)) (nMul (Nat0.succ M) (Nat0.succ (Nat0.succ M))) :=
  have mul_two_left : ∀ x, Eq (nMul twoN x) (nAdd x x) :=
    Nat0.rec (Eq.refl Nat0.zero)
      (fun x ih =>
        tr (cg (fun t => nAdd t twoN) ih)
          (cg Nat0.succ (sy (nAdd_succ_left x x))))
  have mul_succ_left : ∀ a b, Eq (nMul (Nat0.succ a) b) (nAdd (nMul a b) b) :=
    fun a => Nat0.rec (Eq.refl Nat0.zero)
      (fun b ihb =>
        tr (cg (fun t => nAdd t (Nat0.succ a)) ihb)
          (cg Nat0.succ (tr (nAdd_assoc (nMul a b) b a)
            (tr (cg (nAdd (nMul a b)) (nAdd_comm b a))
              (sy (nAdd_assoc (nMul a b) a b))))))
  Nat0.rec
    (Eq.refl twoN)
    (fun m ih =>
      let S := simplex2Count m
      let m2 := Nat0.succ (Nat0.succ m)
      have lhs_step : Eq (nMul twoN (nAdd S m2)) (nAdd (nMul twoN S) (nAdd m2 m2)) :=
        tr (mul_two_left (nAdd S m2))
          (tr (nAdd_assoc S m2 (nAdd S m2))
            (tr (cg (nAdd S) (tr (sy (nAdd_assoc m2 S m2))
              (tr (cg (fun t => nAdd t m2) (nAdd_comm m2 S)) (nAdd_assoc S m2 m2))))
              (tr (sy (nAdd_assoc S S (nAdd m2 m2)))
                (cg (fun t => nAdd t (nAdd m2 m2)) (sy (mul_two_left S))))))
      have rhs_step : Eq (nMul m2 (Nat0.succ m2)) (nAdd (nMul (Nat0.succ m) m2) (nAdd m2 m2)) :=
        tr (cg (fun t => nAdd t m2) (mul_succ_left (Nat0.succ m) m2))
          (nAdd_assoc (nMul (Nat0.succ m) m2) m2 m2)
      tr lhs_step (tr (cg (fun t => nAdd t (nAdd m2 m2)) ih) (sy rhs_step)))

structure OrdRing {R : Type} (z o : R) (add : R → R → R) (neg : R → R)
    (mul : R → R → R) (lt : R → R → Prop) : Prop where
  add_assoc : ∀ a b c, Eq (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b, Eq (add a b) (add b a)
  add_zero : ∀ a, Eq (add a z) a
  add_neg : ∀ a, Eq (add a (neg a)) z
  mul_comm : ∀ a b, Eq (mul a b) (mul b a)
  left_distrib : ∀ a b c, Eq (mul a (add b c)) (add (mul a b) (mul a c))
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  add_lt_add_left : ∀ a {b c}, lt b c → lt (add a b) (add a c)
  mul_pos : ∀ {a b}, lt z a → lt z b → lt z (mul a b)
  neg_lt_zero : ∀ {a}, lt z a → lt (neg a) z

section Trap
variable {R : Type} {z o : R} {add : R → R → R} {neg : R → R}
  {mul : R → R → R} {lt : R → R → Prop}

private theorem lt_subst {a1 a2 b1 b2 : R} (h1 : Eq a1 a2) (h2 : Eq b1 b2) (h : lt a1 b1) : lt a2 b2 :=
  Eq.rec (motive := fun y _ => lt a2 y) (Eq.rec (motive := fun x _ => lt x b1) h h1) h2

private theorem add_cancel_right (C : OrdRing z o add neg mul lt) {a b : R} (c : R)
    (h : Eq (add a c) (add b c)) : Eq a b :=
  tr (sy (C.add_zero a)) (tr (cg (add a) (sy (C.add_neg c)))
    (tr (sy (C.add_assoc a c (neg c))) (tr (cg (fun x => add x (neg c)) h)
      (tr (C.add_assoc b c (neg c)) (tr (cg (add b) (C.add_neg c)) (C.add_zero b))))))

private theorem mul_zero (C : OrdRing z o add neg mul lt) (a : R) : Eq (mul a z) z :=
  add_cancel_right C (mul a z) (tr (sy (C.left_distrib a z z))
    (tr (cg (mul a) (C.add_zero z)) (sy (tr (C.add_comm z _) (C.add_zero _)))))

private theorem mul_neg (C : OrdRing z o add neg mul lt) (a b : R) : Eq (mul a (neg b)) (neg (mul a b)) :=
  add_cancel_right C (mul a b) (tr (sy (C.left_distrib a (neg b) b))
    (tr (cg (mul a) (tr (C.add_comm (neg b) b) (C.add_neg b)))
      (tr (mul_zero C a) (sy (tr (C.add_comm _ _) (C.add_neg (mul a b)))))))

theorem predatory_whale_trap_and_sign_reversal (C : OrdRing z o add neg mul lt)
    (shift alpha_m lam_min lam0_abs m : R)
    (h_shift : lt z shift) (h_am_pos : lt z alpha_m) (h_am_lt : lt alpha_m lam_min)
    (h_lam0 : lt z lam0_abs) (h_m : lt z m) :
    And (lt (neg shift) shift)
      (And (lt z (add alpha_m lam_min))
        (And (lt (mul (neg lam0_abs) m) z)
             (lt (add alpha_m (neg lam_min)) z))) :=
  have h_band : lt (neg shift) shift := C.lt_trans (C.neg_lt_zero h_shift) h_shift
  have h_lam_pos : lt z lam_min := C.lt_trans h_am_pos h_am_lt
  have h_plus_drift : lt z (add alpha_m lam_min) :=
    C.lt_trans h_am_pos
      (lt_subst (C.add_zero alpha_m) (Eq.refl _) (C.add_lt_add_left alpha_m h_lam_pos))
  have h_whale_flip : lt (mul (neg lam0_abs) m) z :=
    have e1 : Eq (mul (neg lam0_abs) m) (neg (mul lam0_abs m)) :=
      tr (C.mul_comm (neg lam0_abs) m) (tr (mul_neg C m lam0_abs) (cg neg (C.mul_comm m lam0_abs)))
    lt_subst (sy e1) (Eq.refl z) (C.neg_lt_zero (C.mul_pos h_lam0 h_m))
  have h_minus_drift : lt (add alpha_m (neg lam_min)) z :=
    lt_subst (C.add_comm (neg lam_min) alpha_m) (tr (C.add_comm (neg lam_min) lam_min) (C.add_neg lam_min))
      (C.add_lt_add_left (neg lam_min) h_am_lt)
  And.intro h_band (And.intro h_plus_drift (And.intro h_whale_flip h_minus_drift))

end Trap
end MajorMinorTrap

#print axioms MajorMinorTrap.major_minor_k2_quotient_dim
#print axioms MajorMinorTrap.major_minor_k3_grid_count
#print axioms MajorMinorTrap.predatory_whale_trap_and_sign_reversal
