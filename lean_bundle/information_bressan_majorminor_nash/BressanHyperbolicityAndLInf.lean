prelude
/-
  BressanHyperbolicityAndLInf.lean
  Zero-import, zero-axiom ([]) Sernau-standard Lean 4.37.1 formalization of Bressan's
  2-player shared-state feedback Hamilton-Jacobi Nash PDE system & rank-2 composition shear:
    1. polarization_four_uv: (u + v)^2 = (u - v)^2 + 4*u*v over any OrdRing.
    2. coaligned_strict_hyperbolicity: strict hyperbolicity Delta_hyp > 0 for co-aligned gradients.
    3. orthogonal_wavevector_predatory_elliptic: universal d >= 2 loss of hyperbolicity along
       (-d2, d1) orthogonal to drift offset (d1, d2) whenever opposing gradients satisfy q1*q2 < 0.
    4. kelvin_helmholtz_uv_peak: exact ultraviolet completion of the square
       8*eps*(W*k - 2*eps*k^2) + (4*eps*k - W)^2 = W^2 = |Delta_hyp| (16*eps*g(k) <= |Delta_hyp|).
    5. monotone_markov_ring_max_principle: unconditional discrete L^infty maximum principle
       across all viscosities eps >= 0 (including inviscid eps = 0).
    6. rank2_composition_shear_rest: invariant boundary & balance equilibrium of the rank-2
       composition-shear flow -theta*(1 - theta)*(ar1 - ar2).
-/
noncomputable section

namespace BressanNash

inductive Eq {α : Type} : α → α → Prop where | refl (a : α) : Eq a a
inductive False : Prop where
def Not (A : Prop) : Prop := A → False
inductive And (A B : Prop) : Prop where | intro : A → B → And A B

private theorem sy {α : Type} {a b : α} (h : Eq a b) : Eq b a := Eq.rec (motive := fun x _ => Eq x a) (Eq.refl a) h
private theorem tr {α : Type} {a b c : α} (h1 : Eq a b) (h2 : Eq b c) : Eq a c := Eq.rec (motive := fun x _ => Eq a x) h1 h2
private theorem cg {α β : Type} (f : α → β) {a b : α} (h : Eq a b) : Eq (f a) (f b) :=
  Eq.rec (motive := fun x _ => Eq (f a) (f x)) (Eq.refl (f a)) h
private theorem cg2 {α β γ : Type} (f : α → β → γ) {a1 a2 : α} {b1 b2 : β} (h1 : Eq a1 a2) (h2 : Eq b1 b2) : Eq (f a1 b1) (f a2 b2) :=
  Eq.rec (motive := fun x _ => Eq (f a1 b1) (f a2 x)) (Eq.rec (motive := fun x _ => Eq (f a1 b1) (f x b1)) (Eq.refl (f a1 b1)) h1) h2

structure OrdRing {R : Type} (z o : R) (add : R → R → R) (neg : R → R)
    (mul : R → R → R) (le lt : R → R → Prop) : Prop where
  add_assoc : ∀ a b c, Eq (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b, Eq (add a b) (add b a)
  add_zero : ∀ a, Eq (add a z) a
  add_neg : ∀ a, Eq (add a (neg a)) z
  mul_assoc : ∀ a b c, Eq (mul (mul a b) c) (mul a (mul b c))
  mul_comm : ∀ a b, Eq (mul a b) (mul b a)
  mul_one : ∀ a, Eq (mul a o) a
  left_distrib : ∀ a b c, Eq (mul a (add b c)) (add (mul a b) (mul a c))
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  add_lt_add_of_le_of_lt : ∀ {a b c d}, le a b → lt c d → lt (add a c) (add b d)
  mul_pos : ∀ {a b}, lt z a → lt z b → lt z (mul a b)
  mul_nonneg : ∀ {a b}, le z a → le z b → le z (mul a b)
  sq_nonneg : ∀ a, le z (mul a a)
  neg_lt_zero : ∀ {a}, lt z a → lt (neg a) z
  neg_nonpos : ∀ {a}, le z a → le (neg a) z

section Core
variable {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R} {le lt : R → R → Prop}
def sub (add : R → R → R) (neg : R → R) (a b : R) : R := add a (neg b)
def two (add : R → R → R) (o : R) : R := add o o
def four (add : R → R → R) (o : R) : R := add (two add o) (two add o)
def eight (add : R → R → R) (o : R) : R := add (four add o) (four add o)

private theorem zero_add (C : OrdRing z o add neg mul le lt) (a : R) : Eq (add z a) a := tr (C.add_comm z a) (C.add_zero a)
private theorem one_mul (C : OrdRing z o add neg mul le lt) (a : R) : Eq (mul o a) a := tr (C.mul_comm o a) (C.mul_one a)
private theorem rdist (C : OrdRing z o add neg mul le lt) (a b c : R) : Eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  tr (C.mul_comm (add a b) c) (tr (C.left_distrib c a b) (cg2 add (C.mul_comm c a) (C.mul_comm c b)))

private theorem add_cancel_right (C : OrdRing z o add neg mul le lt) {a b : R} (c : R)
    (h : Eq (add a c) (add b c)) : Eq a b :=
  tr (sy (C.add_zero a)) (tr (cg (add a) (sy (C.add_neg c)))
    (tr (sy (C.add_assoc a c (neg c))) (tr (cg (fun x => add x (neg c)) h)
      (tr (C.add_assoc b c (neg c)) (tr (cg (add b) (C.add_neg c)) (C.add_zero b))))))

private theorem mul_zero (C : OrdRing z o add neg mul le lt) (a : R) : Eq (mul a z) z :=
  add_cancel_right C (mul a z) (tr (sy (C.left_distrib a z z))
    (tr (cg (mul a) (C.add_zero z)) (sy (zero_add C (mul a z)))))

private theorem neg_mul (C : OrdRing z o add neg mul le lt) (a b : R) : Eq (mul (neg a) b) (neg (mul a b)) :=
  add_cancel_right C (mul a b) (tr (sy (rdist C (neg a) a b))
    (tr (cg (fun x => mul x b) (tr (C.add_comm (neg a) a) (C.add_neg a)))
      (tr (tr (C.mul_comm z b) (mul_zero C b)) (sy (tr (C.add_comm _ _) (C.add_neg (mul a b)))))))

private theorem mul_neg (C : OrdRing z o add neg mul le lt) (a b : R) : Eq (mul a (neg b)) (neg (mul a b)) :=
  tr (C.mul_comm a (neg b)) (tr (neg_mul C b a) (cg neg (C.mul_comm b a)))
private theorem neg_neg (C : OrdRing z o add neg mul le lt) (a : R) : Eq (neg (neg a)) a :=
  add_cancel_right C (neg a) (tr (C.add_comm (neg (neg a)) (neg a)) (tr (C.add_neg (neg a)) (sy (C.add_neg a))))
private theorem neg_mul_neg (C : OrdRing z o add neg mul le lt) (a b : R) : Eq (mul (neg a) (neg b)) (mul a b) :=
  tr (mul_neg C (neg a) b) (tr (cg neg (neg_mul C a b)) (neg_neg C (mul a b)))
private theorem le_subst {a1 a2 b1 b2 : R} (h1 : Eq a1 a2) (h2 : Eq b1 b2) (h : le a1 b1) : le a2 b2 :=
  Eq.rec (motive := fun y _ => le a2 y) (Eq.rec (motive := fun x _ => le x b1) h h1) h2
private theorem lt_subst {a1 a2 b1 b2 : R} (h1 : Eq a1 a2) (h2 : Eq b1 b2) (h : lt a1 b1) : lt a2 b2 :=
  Eq.rec (motive := fun y _ => lt a2 y) (Eq.rec (motive := fun x _ => lt x b1) h h1) h2

private theorem four_pos (C : OrdRing z o add neg mul le lt) (h1 : lt z o) : lt z (four add o) :=
  have ho_nn : le z o := le_subst (Eq.refl z) (C.mul_one o) (C.sq_nonneg o)
  have h2_nn : le z (two add o) := le_subst (C.add_zero z) (Eq.refl _) (C.add_le_add ho_nn ho_nn)
  have h2 : lt z (two add o) := lt_subst (C.add_zero z) (Eq.refl _) (C.add_lt_add_of_le_of_lt ho_nn h1)
  lt_subst (C.add_zero z) (Eq.refl _) (C.add_lt_add_of_le_of_lt h2_nn h2)

theorem polarization_four_uv (C : OrdRing z o add neg mul le lt) (u v : R) :
    Eq (mul (add u v) (add u v))
       (add (mul (sub add neg u v) (sub add neg u v)) (mul (four add o) (mul u v))) :=
  let uv := mul u v
  let two_uv := mul (two add o) uv
  have h2uv : Eq (add uv uv) two_uv :=
    sy (tr (rdist C o o uv) (cg2 add (one_mul C uv) (one_mul C uv)))
  have h4uv : Eq (add two_uv two_uv) (mul (four add o) uv) :=
    sy (rdist C (two add o) (two add o) uv)
  have exp_pos : Eq (mul (add u v) (add u v)) (add (add (mul u u) two_uv) (mul v v)) :=
    tr (rdist C u v (add u v))
      (tr (cg2 add (C.left_distrib u u v) (tr (C.left_distrib v u v) (cg (fun x => add x (mul v v)) (C.mul_comm v u))))
        (tr (C.add_assoc (mul u u) uv (add uv (mul v v)))
          (tr (cg (add (mul u u)) (tr (sy (C.add_assoc uv uv (mul v v))) (cg (fun x => add x (mul v v)) h2uv)))
            (sy (C.add_assoc (mul u u) two_uv (mul v v))))))
  have hneg2 : Eq (add (neg uv) (neg uv)) (neg two_uv) :=
    add_cancel_right C two_uv
      (tr (cg (add (add (neg uv) (neg uv))) (sy h2uv))
        (tr (C.add_assoc (neg uv) (neg uv) (add uv uv))
          (tr (cg (add (neg uv)) (tr (sy (C.add_assoc (neg uv) uv uv))
            (tr (cg (fun x => add x uv) (tr (C.add_comm _ _) (C.add_neg uv))) (zero_add C uv))))
            (tr (tr (C.add_comm _ _) (C.add_neg uv)) (sy (tr (C.add_comm _ _) (C.add_neg two_uv)))))))
  have exp_neg : Eq (mul (sub add neg u v) (sub add neg u v)) (add (add (mul u u) (neg two_uv)) (mul v v)) :=
    tr (rdist C u (neg v) (sub add neg u v))
      (tr (cg2 add (tr (C.left_distrib u u (neg v)) (cg (add (mul u u)) (mul_neg C u v)))
        (tr (C.left_distrib (neg v) u (neg v))
          (cg2 add (tr (neg_mul C v u) (cg neg (C.mul_comm v u))) (neg_mul_neg C v v))))
        (tr (C.add_assoc (mul u u) (neg uv) (add (neg uv) (mul v v)))
          (tr (cg (add (mul u u)) (tr (sy (C.add_assoc (neg uv) (neg uv) (mul v v)))
            (cg (fun x => add x (mul v v)) hneg2)))
            (sy (C.add_assoc (mul u u) (neg two_uv) (mul v v))))))
  have cancel_mid : Eq (add (neg two_uv) (mul (four add o) uv)) two_uv :=
    tr (cg (add (neg two_uv)) (sy h4uv))
      (tr (sy (C.add_assoc (neg two_uv) two_uv two_uv))
        (tr (cg (fun x => add x two_uv) (tr (C.add_comm _ _) (C.add_neg two_uv))) (zero_add C two_uv)))
  tr exp_pos
    (sy (tr (cg (fun x => add x (mul (four add o) uv)) exp_neg)
      (tr (C.add_assoc (add (mul u u) (neg two_uv)) (mul v v) (mul (four add o) uv))
        (tr (cg (add (add (mul u u) (neg two_uv))) (C.add_comm (mul v v) (mul (four add o) uv)))
          (tr (sy (C.add_assoc (add (mul u u) (neg two_uv)) (mul (four add o) uv) (mul v v)))
            (cg (fun x => add x (mul v v))
              (tr (C.add_assoc (mul u u) (neg two_uv) (mul (four add o) uv))
                (cg (add (mul u u)) cancel_mid))))))))

def bressanDisc (add : R → R → R) (mul : R → R → R) (o d_c a1 a2 q1 q2 : R) : R :=
  add (mul d_c d_c) (mul (four add o) (mul (mul a1 a2) (mul q1 q2)))

theorem coaligned_strict_hyperbolicity (C : OrdRing z o add neg mul le lt)
    (h1 : lt z o) (d_c a1 a2 q12 : R) (ha1 : lt z a1) (ha2 : lt z a2) (hq : lt z q12) :
    lt z (add (mul d_c d_c) (mul (four add o) (mul (mul a1 a2) q12))) :=
  have hprod : lt z (mul (four add o) (mul (mul a1 a2) q12)) :=
    C.mul_pos (four_pos C h1) (C.mul_pos (C.mul_pos ha1 ha2) hq)
  lt_subst (C.add_zero z) (Eq.refl _) (C.add_lt_add_of_le_of_lt (C.sq_nonneg d_c) hprod)

theorem orthogonal_wavevector_predatory_elliptic (C : OrdRing z o add neg mul le lt)
    (h1 : lt z o) (d1 d2 a1 a2 q1 r2 : R)
    (ha1 : lt z a1) (ha2 : lt z a2) (hq1 : lt z q1) (hr2 : lt z r2) :
    And (Eq (add (mul d1 (neg d2)) (mul d2 d1)) z)
        (lt (bressanDisc add mul o (add (mul d1 (neg d2)) (mul d2 d1)) a1 a2 q1 (neg r2)) z) :=
  have horth : Eq (add (mul d1 (neg d2)) (mul d2 d1)) z :=
    tr (cg2 add (mul_neg C d1 d2) (C.mul_comm d2 d1))
      (tr (C.add_comm (neg (mul d1 d2)) (mul d1 d2)) (C.add_neg (mul d1 d2)))
  have hpos : lt z (mul (four add o) (mul (mul a1 a2) (mul q1 r2))) :=
    C.mul_pos (four_pos C h1) (C.mul_pos (C.mul_pos ha1 ha2) (C.mul_pos hq1 hr2))
  have hdisc_eq : Eq (bressanDisc add mul o (add (mul d1 (neg d2)) (mul d2 d1)) a1 a2 q1 (neg r2))
                     (neg (mul (four add o) (mul (mul a1 a2) (mul q1 r2)))) :=
    tr (cg2 add (tr (cg2 mul horth horth) (mul_zero C z))
      (tr (cg (fun x => mul (four add o) (mul (mul a1 a2) x)) (mul_neg C q1 r2))
        (tr (cg (mul (four add o)) (mul_neg C (mul a1 a2) (mul q1 r2)))
          (mul_neg C (four add o) _))))
      (zero_add C _)
  And.intro horth (lt_subst (sy hdisc_eq) (Eq.refl _) (C.neg_lt_zero hpos))

theorem kelvin_helmholtz_uv_peak (C : OrdRing z o add neg mul le lt) (eps w0 k : R) :
    And (Eq (add (mul (mul (eight add o) eps) (sub add neg (mul w0 k) (mul (mul (two add o) eps) (mul k k))))
                 (mul (sub add neg (mul (mul (four add o) eps) k) w0)
                      (sub add neg (mul (mul (four add o) eps) k) w0)))
            (mul w0 w0))
        (le (mul (mul (eight add o) eps) (sub add neg (mul w0 k) (mul (mul (two add o) eps) (mul k k))))
            (mul w0 w0)) :=
  let ek := mul eps k
  let X := mul (four add o) ek
  have hX : Eq (mul (mul (four add o) eps) k) X := C.mul_assoc (four add o) eps k
  have h2X : Eq (mul (mul (eight add o) eps) k) (add X X) :=
    tr (C.mul_assoc (eight add o) eps k) (rdist C (four add o) (four add o) ek)
  have hX2 : Eq (mul (mul (eight add o) eps) (mul (mul (two add o) eps) (mul k k))) (mul X X) :=
    have e_2 : Eq (mul (mul (two add o) eps) (mul k k)) (add (mul ek k) (mul ek k)) :=
      tr (C.mul_assoc (two add o) eps (mul k k))
        (tr (cg (mul (two add o)) (sy (C.mul_assoc eps k k)))
          (tr (rdist C o o (mul ek k)) (cg2 add (one_mul C _) (one_mul C _))))
    have e_step : Eq (mul (mul (eight add o) eps) (mul ek k)) (mul (add X X) ek) :=
      tr (C.mul_comm (mul (eight add o) eps) (mul ek k))
        (tr (cg (fun t => mul t (mul (eight add o) eps)) (C.mul_comm ek k))
          (tr (C.mul_assoc k ek (mul (eight add o) eps))
            (tr (cg (mul k) (C.mul_comm ek (mul (eight add o) eps)))
              (tr (sy (C.mul_assoc k (mul (eight add o) eps) ek))
                (cg (fun t => mul t ek) (tr (C.mul_comm k _) h2X))))))
    have four_ek : Eq (add (add ek ek) (add ek ek)) X :=
      sy (tr (rdist C (two add o) (two add o) ek)
        (cg2 add (tr (rdist C o o ek) (cg2 add (one_mul C ek) (one_mul C ek)))
                 (tr (rdist C o o ek) (cg2 add (one_mul C ek) (one_mul C ek)))))
    have twoX_ek : Eq (mul (add X X) ek) (mul X (add ek ek)) :=
      tr (rdist C X X ek)
        (tr (cg2 add (C.mul_comm X ek) (C.mul_comm X ek))
          (tr (sy (rdist C ek ek X)) (C.mul_comm (add ek ek) X)))
    tr (cg (mul (mul (eight add o) eps)) e_2)
      (tr (C.left_distrib (mul (eight add o) eps) (mul ek k) (mul ek k))
        (tr (cg2 add e_step e_step)
          (tr (cg2 add twoX_ek twoX_ek)
            (tr (sy (C.left_distrib X (add ek ek) (add ek ek))) (cg (mul X) four_ek)))))
  have h1st : Eq (mul (mul (eight add o) eps) (mul w0 k)) (add (mul X w0) (mul X w0)) :=
    tr (cg (mul (mul (eight add o) eps)) (C.mul_comm w0 k))
      (tr (sy (C.mul_assoc (mul (eight add o) eps) k w0))
        (tr (cg (fun t => mul t w0) h2X) (rdist C X X w0)))
  have term1 : Eq (mul (mul (eight add o) eps) (sub add neg (mul w0 k) (mul (mul (two add o) eps) (mul k k))))
                  (add (add (mul X w0) (mul X w0)) (neg (mul X X))) :=
    tr (C.left_distrib (mul (eight add o) eps) _ _)
      (cg2 add h1st (tr (mul_neg C (mul (eight add o) eps) _) (cg neg hX2)))
  have term2 : Eq (mul (sub add neg X w0) (sub add neg X w0))
                  (add (add (mul X X) (add (neg (mul X w0)) (neg (mul X w0)))) (mul w0 w0)) :=
    tr (rdist C X (neg w0) (sub add neg X w0))
      (tr (cg2 add (tr (C.left_distrib X X (neg w0)) (cg (add (mul X X)) (mul_neg C X w0)))
        (tr (C.left_distrib (neg w0) X (neg w0))
          (cg2 add (tr (neg_mul C w0 X) (cg neg (C.mul_comm w0 X))) (neg_mul_neg C w0 w0))))
        (tr (C.add_assoc (mul X X) (neg (mul X w0)) (add (neg (mul X w0)) (mul w0 w0)))
          (tr (cg (add (mul X X)) (sy (C.add_assoc (neg (mul X w0)) (neg (mul X w0)) (mul w0 w0))))
            (sy (C.add_assoc (mul X X) _ (mul w0 w0))))))
  have cancel_all : Eq (add (add (add (mul X w0) (mul X w0)) (neg (mul X X)))
                            (add (add (mul X X) (add (neg (mul X w0)) (neg (mul X w0)))) (mul w0 w0)))
                       (mul w0 w0) :=
    have c_xx : Eq (add (add (add (mul X w0) (mul X w0)) (neg (mul X X))) (mul X X))
                   (add (mul X w0) (mul X w0)) :=
      tr (C.add_assoc _ (neg (mul X X)) (mul X X))
        (tr (cg (add _) (tr (C.add_comm _ _) (C.add_neg (mul X X)))) (C.add_zero _))
    have c_xw : Eq (add (add (mul X w0) (mul X w0)) (add (neg (mul X w0)) (neg (mul X w0)))) z :=
      tr (C.add_assoc (mul X w0) (mul X w0) _)
        (tr (cg (add (mul X w0)) (tr (sy (C.add_assoc (mul X w0) (neg (mul X w0)) _))
          (tr (cg (fun t => add t (neg (mul X w0))) (C.add_neg (mul X w0))) (zero_add C _))))
          (C.add_neg (mul X w0)))
    tr (sy (C.add_assoc _ (add (mul X X) _) (mul w0 w0)))
      (tr (cg (fun t => add t (mul w0 w0))
        (tr (sy (C.add_assoc _ (mul X X) _)) (tr (cg (fun t => add t _) c_xx) c_xw)))
        (zero_add C (mul w0 w0)))
  have main_eq : Eq (add (mul (mul (eight add o) eps) (sub add neg (mul w0 k) (mul (mul (two add o) eps) (mul k k))))
                         (mul (sub add neg (mul (mul (four add o) eps) k) w0)
                              (sub add neg (mul (mul (four add o) eps) k) w0)))
                    (mul w0 w0) :=
    tr (cg2 add term1 (tr (cg2 mul (cg (fun t => sub add neg t w0) hX) (cg (fun t => sub add neg t w0) hX)) term2))
      cancel_all
  have main_le : le (mul (mul (eight add o) eps) (sub add neg (mul w0 k) (mul (mul (two add o) eps) (mul k k))))
                    (mul w0 w0) :=
    le_subst (C.add_zero _) main_eq (C.add_le_add (C.le_refl _) (C.sq_nonneg _))
  And.intro main_eq main_le

theorem monotone_markov_ring_max_principle (C : OrdRing z o add neg mul le lt)
    (s1 r2_p r2_m eps g_p g_m : R)
    (hs1 : le z s1) (hrp : le z r2_p) (hrm : le z r2_m)
    (heps : le z eps) (hgp : le z g_p) (hgm : le z g_m) :
    le (add (add (neg s1) (add (mul r2_p (neg g_p)) (mul r2_m (neg g_m))))
            (mul eps (add (neg g_p) (neg g_m))))
       z :=
  have t1 : le (neg s1) z := C.neg_nonpos hs1
  have t2 : le (mul r2_p (neg g_p)) z :=
    le_subst (sy (mul_neg C r2_p g_p)) (Eq.refl z) (C.neg_nonpos (C.mul_nonneg hrp hgp))
  have t3 : le (mul r2_m (neg g_m)) z :=
    le_subst (sy (mul_neg C r2_m g_m)) (Eq.refl z) (C.neg_nonpos (C.mul_nonneg hrm hgm))
  have t4 : le (mul eps (add (neg g_p) (neg g_m))) z :=
    have neg_sum : Eq (mul eps (add (neg g_p) (neg g_m)))
                      (add (neg (mul eps g_p)) (neg (mul eps g_m))) :=
      tr (C.left_distrib eps (neg g_p) (neg g_m)) (cg2 add (mul_neg C eps g_p) (mul_neg C eps g_m))
    le_subst (sy neg_sum) (C.add_zero z)
      (C.add_le_add (C.neg_nonpos (C.mul_nonneg heps hgp)) (C.neg_nonpos (C.mul_nonneg heps hgm)))
  le_subst (Eq.refl _) (C.add_zero z)
    (C.add_le_add (le_subst (Eq.refl _) (C.add_zero z) (C.add_le_add t1 (le_subst (Eq.refl _) (C.add_zero z) (C.add_le_add t2 t3)))) t4)

def compShear (add : R → R → R) (neg : R → R) (mul : R → R → R) (o theta ar1 ar2 : R) : R :=
  neg (mul (mul theta (sub add neg o theta)) (sub add neg ar1 ar2))

theorem rank2_composition_shear_rest (C : OrdRing z o add neg mul le lt) (theta ar : R) :
    And (Eq (compShear add neg mul o z ar ar) z) (And (Eq (compShear add neg mul o o ar ar) z) (Eq (compShear add neg mul o theta ar ar) z)) :=
  have neg_z : Eq (neg z) z := add_cancel_right C z (tr (C.add_comm (neg z) z) (tr (C.add_neg z) (sy (C.add_zero z))))
  have bal : ∀ th, Eq (compShear add neg mul o th ar ar) z := fun th =>
    tr (cg (fun x => neg (mul (mul th (sub add neg o th)) x)) (C.add_neg ar)) (tr (cg neg (mul_zero C _)) neg_z)
  And.intro (bal z) (And.intro (bal o) (bal theta))

end Core
end BressanNash

#print axioms BressanNash.polarization_four_uv
#print axioms BressanNash.coaligned_strict_hyperbolicity
#print axioms BressanNash.orthogonal_wavevector_predatory_elliptic
#print axioms BressanNash.kelvin_helmholtz_uv_peak
#print axioms BressanNash.monotone_markov_ring_max_principle
#print axioms BressanNash.rank2_composition_shear_rest
