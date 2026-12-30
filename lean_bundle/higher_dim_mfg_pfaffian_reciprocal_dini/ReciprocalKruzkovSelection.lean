prelude
/-
  ReciprocalKruzkovSelection.lean
  Zero-import, zero-axiom ([]) Sernau-standard Lean 4.37.1 formalization of:
    1. reciprocal_multiplier_cancel: exact shifted-neighbor reciprocal-response cancellation.
    2. rank1_proportional_scaling: exact exit-rate invariance for rank-1 routing a_{2,j} = rho * a_{1,j}.
    3. kruzkov_local_step_contraction: exact discrete monotone Kruzkov L^1 inequality
       |u' - v'| <= |u - v| + w * (|X(y) - X(y')| - |X(u) - X(v)|) under CFL w * M <= 1.
    4. flux_telescope_step & simplex_boundary_flux_bound: exact discrete simplex-chain
       telescoping over 0..L with upper-face vanishing B_L = 0 and outflow dissipation -B_0 d_0 <= 0.
-/

noncomputable section
universe u

inductive Eq {α : Sort u} (a : α) : α → Prop where | refl : Eq a a
inductive And (P Q : Prop) : Prop where | intro : P → Q → And P Q
inductive Or (P Q : Prop) : Prop where | inl : P → Or P Q | inr : Q → Or P Q

theorem Eq.symm {α : Sort u} {a b : α} (h : Eq a b) : Eq b a :=
  Eq.rec (motive := fun x _ => Eq x a) Eq.refl h
theorem Eq.trans {α : Sort u} {a b c : α} (h1 : Eq a b) (h2 : Eq b c) : Eq a c :=
  Eq.rec (motive := fun x _ => Eq a x) h1 h2
theorem congrArg {α β : Sort u} (f : α → β) {a b : α} (h : Eq a b) : Eq (f a) (f b) :=
  Eq.rec (motive := fun x _ => Eq (f a) (f x)) Eq.refl h
theorem congrArg2 {α β γ : Sort u} (f : α → β → γ) {a1 a2 : α} {b1 b2 : β}
    (ha : Eq a1 a2) (hb : Eq b1 b2) : Eq (f a1 b1) (f a2 b2) :=
  Eq.trans (congrArg (fun x => f x b1) ha) (congrArg (f a2) hb)

structure OrdCRing {R : Type} (z o : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (le : R → R → Prop) (abs : R → R) : Prop where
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
  le_total : ∀ a b, Or (le a b) (le b a)
  add_le_add_left : ∀ {a b} c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le z a → le z b → le z (mul a b)
  abs_of_nonneg : ∀ {a}, le z a → Eq (abs a) a
  abs_of_nonpos : ∀ {a}, le a z → Eq (abs a) (neg a)

namespace ReciprocalSelection
section Theory
variable {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
variable {le : R → R → Prop} {abs : R → R}

def sub (add : R → R → R) (neg : R → R) (a b : R) : R := add a (neg b)
private abbrev tr := @Eq.trans R
private abbrev sy := @Eq.symm R
private abbrev cg := @congrArg R R
private abbrev cg2 := @congrArg2 R R R

private theorem zero_add (C : OrdCRing z o add neg mul le abs) (a : R) : Eq (add z a) a := tr (C.add_comm z a) (C.add_zero a)
private theorem neg_add (C : OrdCRing z o add neg mul le abs) (a : R) : Eq (add (neg a) a) z := tr (C.add_comm (neg a) a) (C.add_neg a)
private theorem one_mul (C : OrdCRing z o add neg mul le abs) (a : R) : Eq (mul o a) a := tr (C.mul_comm o a) (C.mul_one a)
private theorem rdist (C : OrdCRing z o add neg mul le abs) (a b c : R) : Eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  tr (C.mul_comm (add a b) c) (tr (C.left_distrib c a b) (cg2 add (C.mul_comm c a) (C.mul_comm c b)))
private theorem add_lcancel (C : OrdCRing z o add neg mul le abs) {a b c : R} (h : Eq (add a b) (add a c)) : Eq b c :=
  have l := tr (sy (C.add_assoc (neg a) a b)) (tr (cg (fun x => add x b) (neg_add C a)) (zero_add C b))
  have r := tr (sy (C.add_assoc (neg a) a c)) (tr (cg (fun x => add x c) (neg_add C a)) (zero_add C c))
  tr (sy l) (tr (cg (add (neg a)) h) r)
private theorem neg_uniq (C : OrdCRing z o add neg mul le abs) {a b : R} (h : Eq (add a b) z) : Eq b (neg a) :=
  add_lcancel C (tr h (sy (C.add_neg a)))
private theorem neg_zero (C : OrdCRing z o add neg mul le abs) : Eq (neg z) z := sy (neg_uniq C (C.add_zero z))
private theorem neg_neg (C : OrdCRing z o add neg mul le abs) (a : R) : Eq (neg (neg a)) a := sy (neg_uniq C (neg_add C a))
private theorem mul_zero (C : OrdCRing z o add neg mul le abs) (a : R) : Eq (mul a z) z :=
  add_lcancel C (tr (sy (C.left_distrib a z z)) (tr (cg (mul a) (C.add_zero z)) (sy (C.add_zero _))))
private theorem zero_mul (C : OrdCRing z o add neg mul le abs) (a : R) : Eq (mul z a) z := tr (C.mul_comm z a) (mul_zero C a)
private theorem mul_neg (C : OrdCRing z o add neg mul le abs) (a b : R) : Eq (mul a (neg b)) (neg (mul a b)) :=
  neg_uniq C (tr (sy (C.left_distrib a b (neg b))) (tr (cg (mul a) (C.add_neg b)) (mul_zero C a)))
private theorem neg_mul (C : OrdCRing z o add neg mul le abs) (a b : R) : Eq (mul (neg a) b) (neg (mul a b)) :=
  tr (C.mul_comm (neg a) b) (tr (mul_neg C b a) (cg neg (C.mul_comm b a)))
private theorem neg_add_d (C : OrdCRing z o add neg mul le abs) (a b : R) : Eq (neg (add a b)) (add (neg a) (neg b)) :=
  sy (neg_uniq C (tr (C.add_assoc a b _) (tr (cg (add a) (tr (sy (C.add_assoc b (neg a) (neg b)))
    (tr (cg (fun x => add x (neg b)) (C.add_comm b (neg a)))
      (tr (C.add_assoc (neg a) b (neg b)) (tr (cg (add (neg a)) (C.add_neg b)) (C.add_zero _)))))) (C.add_neg a))))
private theorem neg_sub (C : OrdCRing z o add neg mul le abs) (a b : R) : Eq (neg (sub add neg a b)) (sub add neg b a) :=
  tr (neg_add_d C a (neg b)) (tr (cg (add (neg a)) (neg_neg C b)) (C.add_comm (neg a) b))
private theorem add_sub_add (C : OrdCRing z o add neg mul le abs) (a b c d : R) :
    Eq (sub add neg (add a b) (add c d)) (add (sub add neg a c) (sub add neg b d)) :=
  tr (cg (add (add a b)) (neg_add_d C c d)) (tr (C.add_assoc a b _)
    (tr (cg (add a) (tr (sy (C.add_assoc b (neg c) (neg d))) (tr (cg (fun t => add t (neg d)) (C.add_comm b (neg c))) (C.add_assoc (neg c) b (neg d)))))
      (sy (C.add_assoc a (neg c) (sub add neg b d)))))
private theorem add_comm_mid (C : OrdCRing z o add neg mul le abs) (a b c : R) : Eq (add (add a b) c) (add (add a c) b) :=
  tr (C.add_assoc a b c) (tr (cg (add a) (C.add_comm b c)) (sy (C.add_assoc a c b)))
private theorem sub_cancel_right (C : OrdCRing z o add neg mul le abs) (a b c : R) : Eq (sub add neg (add a c) (add b c)) (sub add neg a b) :=
  tr (add_sub_add C a c b c) (tr (cg (add (sub add neg a b)) (C.add_neg c)) (C.add_zero _))

private theorem le_subst {a b a' b' : R} (ha : Eq a a') (hb : Eq b b') (h : le a b) : le a' b' :=
  Eq.rec (motive := fun x _ => le a' x) (Eq.rec (motive := fun x _ => le x b) h ha) hb
private theorem add_le_add (C : OrdCRing z o add neg mul le abs) {a b c d : R} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) :=
  C.le_trans (le_subst (C.add_comm c a) (C.add_comm c b) (C.add_le_add_left c h1)) (C.add_le_add_left b h2)
private theorem sub_nonneg_of_le (C : OrdCRing z o add neg mul le abs) {a b : R} (h : le a b) : le z (sub add neg b a) :=
  le_subst (neg_add C a) (C.add_comm (neg a) b) (C.add_le_add_left (neg a) h)
private theorem le_of_sub_nonneg (C : OrdCRing z o add neg mul le abs) {a b : R} (h : le z (sub add neg b a)) : le a b :=
  le_subst (C.add_zero a) (tr (C.add_comm a (sub add neg b a))
    (tr (C.add_assoc b (neg a) a) (tr (cg (add b) (neg_add C a)) (C.add_zero b)))) (C.add_le_add_left a h)
private theorem nonpos_of_nonneg_neg (C : OrdCRing z o add neg mul le abs) {a : R} (h : le z (neg a)) : le a z :=
  le_subst (C.add_zero a) (C.add_neg a) (C.add_le_add_left a h)
private theorem neg_le_neg (C : OrdCRing z o add neg mul le abs) {a b : R} (h : le a b) : le (neg b) (neg a) :=
  le_of_sub_nonneg C (le_subst Eq.refl (tr (C.add_comm b (neg a)) (cg (add (neg a)) (sy (neg_neg C b)))) (sub_nonneg_of_le C h))
private theorem mul_le_mul_nonneg (C : OrdCRing z o add neg mul le abs) {w a b : R} (hw : le z w) (hab : le a b) : le (mul w a) (mul w b) :=
  le_of_sub_nonneg C (le_subst Eq.refl (tr (C.left_distrib w b (neg a)) (cg (add (mul w b)) (mul_neg C w a)))
    (C.mul_nonneg hw (sub_nonneg_of_le C hab)))
private theorem le_abs_self (C : OrdCRing z o add neg mul le abs) (x : R) : le x (abs x) :=
  Or.rec (fun h => le_subst Eq.refl (sy (C.abs_of_nonneg h)) (C.le_refl x))
    (fun h => le_subst Eq.refl (sy (C.abs_of_nonpos h)) (C.le_trans h (le_subst (neg_zero C) Eq.refl (neg_le_neg C h)))) (C.le_total z x)
private theorem neg_le_abs (C : OrdCRing z o add neg mul le abs) (x : R) : le (neg x) (abs x) :=
  Or.rec (fun h => le_subst Eq.refl (sy (C.abs_of_nonneg h)) (C.le_trans (le_subst Eq.refl (neg_zero C) (neg_le_neg C h)) h))
    (fun h => le_subst Eq.refl (sy (C.abs_of_nonpos h)) (C.le_refl (neg x))) (C.le_total z x)
private theorem abs_triangle (C : OrdCRing z o add neg mul le abs) (x y : R) : le (abs (add x y)) (add (abs x) (abs y)) :=
  Or.rec (fun h => le_subst (sy (C.abs_of_nonneg h)) Eq.refl (add_le_add C (le_abs_self C x) (le_abs_self C y)))
    (fun h => le_subst (tr (sy (neg_add_d C x y)) (sy (C.abs_of_nonpos h))) Eq.refl
      (add_le_add C (neg_le_abs C x) (neg_le_abs C y))) (C.le_total z (add x y))
private theorem abs_mul_nonneg (C : OrdCRing z o add neg mul le abs) {w x : R} (hw : le z w) : Eq (abs (mul w x)) (mul w (abs x)) :=
  Or.rec (fun hx => tr (C.abs_of_nonneg (C.mul_nonneg hw hx)) (cg (mul w) (sy (C.abs_of_nonneg hx))))
    (fun hx =>
      have hwx : le (mul w x) z := nonpos_of_nonneg_neg C (le_subst Eq.refl (mul_neg C w x) (C.mul_nonneg hw (le_subst (neg_zero C) Eq.refl (neg_le_neg C hx))))
      tr (C.abs_of_nonpos hwx) (tr (sy (mul_neg C w x)) (cg (mul w) (sy (C.abs_of_nonpos hx))))) (C.le_total z x)

-- 1. Reciprocal-Multiplier Cancellation & Rank-1 Proportional Routing Invariance
theorem reciprocal_multiplier_cancel (C : OrdCRing z o add neg mul le abs)
    {r r_inv s : R} (hinv : Eq (mul r_inv r) o) : Eq (mul r_inv (mul r s)) s :=
  tr (sy (C.mul_assoc r_inv r s)) (tr (cg (fun x => mul x s) hinv) (one_mul C s))

theorem rank1_proportional_scaling (C : OrdCRing z o add neg mul le abs)
    {rho cp a rx : R} (hscale : Eq (mul rho cp) o) :
    Eq (mul (mul rho a) (mul cp rx)) (mul a rx) :=
  have step : Eq (mul (mul rho a) (mul cp rx)) (mul (mul rho cp) (mul a rx)) :=
    tr (sy (C.mul_assoc (mul rho a) cp rx))
      (tr (cg (fun x => mul x rx) (tr (C.mul_assoc rho a cp) (tr (cg (mul rho) (C.mul_comm a cp)) (sy (C.mul_assoc rho cp a)))))
        (C.mul_assoc (mul rho cp) a rx))
  tr step (tr (cg (fun x => mul x (mul a rx)) hscale) (one_mul C (mul a rx)))

-- 2. Discrete Monotone Kruzkov Local Step L^1-Contraction
theorem kruzkov_local_step_contraction (C : OrdCRing z o add neg mul le abs)
    (X : R → R) (M w u v y y' : R)
    (hX : ∀ a b, le b a → And (le (X b) (X a)) (le (sub add neg (X a) (X b)) (mul M (sub add neg a b))))
    (hw : le z w) (hcfl : le (mul w M) o) :
    le (abs (sub add neg (add u (mul w (sub add neg (X y) (X u))))
                         (add v (mul w (sub add neg (X y') (X v))))))
       (add (abs (sub add neg u v)) (mul w (sub add neg (abs (sub add neg (X y) (X y')))
                                                        (abs (sub add neg (X u) (X v)))))) :=
  let du := sub add neg u v; let dX := sub add neg (X u) (X v); let dy := sub add neg (X y) (X y')
  let inner := sub add neg du (mul w dX)
  have hsplit : Eq (sub add neg (add u (mul w (sub add neg (X y) (X u))))
                                (add v (mul w (sub add neg (X y') (X v))))) (add inner (mul w dy)) :=
    have h1 : Eq (sub add neg (sub add neg (X y) (X u)) (sub add neg (X y') (X v))) (sub add neg dy dX) :=
      tr (add_sub_add C (X y) (neg (X u)) (X y') (neg (X v)))
        (cg (add dy) (tr (cg (add (neg (X u))) (neg_neg C (X v))) (tr (C.add_comm (neg (X u)) (X v)) (sy (neg_sub C (X u) (X v))))))
    have h2 : Eq (sub add neg (mul w (sub add neg (X y) (X u))) (mul w (sub add neg (X y') (X v))))
                 (sub add neg (mul w dy) (mul w dX)) :=
      tr (cg (add _) (sy (mul_neg C w _))) (tr (sy (C.left_distrib w _ _))
        (tr (cg (mul w) h1) (tr (C.left_distrib w dy (neg dX)) (cg (add (mul w dy)) (mul_neg C w dX)))))
    tr (add_sub_add C u (mul w (sub add neg (X y) (X u))) v (mul w (sub add neg (X y') (X v))))
      (tr (cg (add du) h2) (tr (cg (add du) (C.add_comm (mul w dy) (neg (mul w dX)))) (sy (C.add_assoc du _ (mul w dy)))))
  have hinner : Eq (abs inner) (sub add neg (abs du) (mul w (abs dX))) :=
    Or.rec
      (fun hvu => And.rec (fun hXle hXlip =>
        have hdu0 := sub_nonneg_of_le C hvu; have hdX0 := sub_nonneg_of_le C hXle
        have hstep : le (mul w dX) du := C.le_trans (mul_le_mul_nonneg C hw hXlip)
          (le_subst (C.mul_assoc w M du) (one_mul C du)
            (le_subst (C.mul_comm du (mul w M)) (C.mul_comm du o) (mul_le_mul_nonneg C hdu0 hcfl)))
        tr (C.abs_of_nonneg (sub_nonneg_of_le C hstep))
          (cg2 add (sy (C.abs_of_nonneg hdu0)) (cg neg (cg (mul w) (sy (C.abs_of_nonneg hdX0)))))) (hX u v hvu))
      (fun huv => And.rec (fun hXle hXlip =>
        have hdu0 := nonpos_of_nonneg_neg C (le_subst Eq.refl (sy (neg_sub C u v)) (sub_nonneg_of_le C huv))
        have hdX0 := nonpos_of_nonneg_neg C (le_subst Eq.refl (sy (neg_sub C (X u) (X v))) (sub_nonneg_of_le C hXle))
        have hstep := C.le_trans (mul_le_mul_nonneg C hw hXlip)
          (le_subst (C.mul_assoc w M (sub add neg v u)) (one_mul C (sub add neg v u))
            (le_subst (C.mul_comm (sub add neg v u) (mul w M)) (C.mul_comm (sub add neg v u) o)
              (mul_le_mul_nonneg C (sub_nonneg_of_le C huv) hcfl)))
        have hneg_in : Eq (neg inner) (sub add neg (sub add neg v u) (mul w (sub add neg (X v) (X u)))) :=
          tr (neg_add_d C du (neg (mul w dX))) (cg2 add (neg_sub C u v)
            (tr (neg_neg C _) (tr (sy (neg_neg C _)) (cg neg (tr (sy (mul_neg C w dX)) (cg (mul w) (neg_sub C (X u) (X v))))))))
        tr (C.abs_of_nonpos (nonpos_of_nonneg_neg C (le_subst Eq.refl (sy hneg_in) (sub_nonneg_of_le C hstep))))
          (tr hneg_in (cg2 add (tr (sy (neg_sub C u v)) (sy (C.abs_of_nonpos hdu0)))
            (cg neg (cg (mul w) (tr (sy (neg_sub C (X u) (X v))) (sy (C.abs_of_nonpos hdX0)))))))) (hX v u huv))
      (C.le_total v u)
  le_subst (cg abs (sy hsplit))
    (tr (cg2 add hinner (abs_mul_nonneg C hw))
      (tr (C.add_assoc (abs du) (neg (mul w (abs dX))) (mul w (abs dy)))
        (cg (add (abs du)) (tr (C.add_comm (neg (mul w (abs dX))) (mul w (abs dy)))
          (tr (cg (add (mul w (abs dy))) (sy (mul_neg C w (abs dX)))) (sy (C.left_distrib w (abs dy) (neg (abs dX)))))))))
    (abs_triangle C inner (mul w dy))

-- 3. Discrete Simplex-Lattice Flux Telescoping & Upper-Face Boundary Dissipation
structure PeanoSum {N : Type} (add : R → R → R) (zN : N) (sN : N → N) (fsum : (N → R) → N → R) : Prop where
  ind : ∀ P : N → Prop, P zN → (∀ k, P k → P (sN k)) → ∀ k, P k
  sum_zero : ∀ f, Eq (fsum f zN) (f zN)
  sum_succ : ∀ f k, Eq (fsum f (sN k)) (add (fsum f k) (f (sN k)))

theorem flux_telescope_step (C : OrdCRing z o add neg mul le abs)
    {N : Type} {zN : N} {sN : N → N} {fsum : (N → R) → N → R}
    (P : PeanoSum add zN sN fsum) (B d : N → R) :
    ∀ L : N, Eq (fsum (fun k => mul (B k) (sub add neg (d (sN k)) (d k))) L)
      (sub add neg (add (mul (B L) (d (sN L)))
        (fsum (fun k => mul (sub add neg (B k) (B (sN k))) (d (sN k))) L))
        (add (mul (B zN) (d zN)) (mul (sub add neg (B L) (B (sN L))) (d (sN L))))) :=
  P.ind (fun L => Eq (fsum (fun k => mul (B k) (sub add neg (d (sN k)) (d k))) L)
      (sub add neg (add (mul (B L) (d (sN L)))
        (fsum (fun k => mul (sub add neg (B k) (B (sN k))) (d (sN k))) L))
        (add (mul (B zN) (d zN)) (mul (sub add neg (B L) (B (sN L))) (d (sN L))))))
    (have hs1 := P.sum_zero (fun k => mul (B k) (sub add neg (d (sN k)) (d k)))
     have hs2 := P.sum_zero (fun k => mul (sub add neg (B k) (B (sN k))) (d (sN k)))
     let x := mul (B zN) (d (sN zN)); let y := mul (sub add neg (B zN) (B (sN zN))) (d (sN zN)); let w0 := mul (B zN) (d zN)
     tr hs1 (tr (tr (C.left_distrib (B zN) (d (sN zN)) (neg (d zN))) (cg (add x) (mul_neg C (B zN) (d zN))))
       (tr (sy (sub_cancel_right C x w0 y)) (cg (fun t => sub add neg (add x t) (add w0 y)) (sy hs2)))))
    (fun k ih =>
      let Bk := B k; let Bs := B (sN k); let Bs2 := B (sN (sN k)); let d1 := d (sN k); let d2 := d (sN (sN k))
      let S := fsum (fun j => mul (sub add neg (B j) (B (sN j))) (d (sN j))) k
      let T0 := mul (B zN) (d zN); let Tk := mul (sub add neg Bk Bs) d1; let Ts := mul (sub add neg Bs Bs2) d2
      have h_b : Eq (sub add neg (mul Bk d1) Tk) (mul Bs d1) :=
        tr (cg (add (mul Bk d1)) (tr (cg neg (tr (rdist C Bk (neg Bs) d1) (cg (add (mul Bk d1)) (neg_mul C Bs d1))))
          (tr (neg_add_d C (mul Bk d1) (neg (mul Bs d1))) (cg (add (neg (mul Bk d1))) (neg_neg C _)))))
          (tr (sy (C.add_assoc (mul Bk d1) (neg (mul Bk d1)) (mul Bs d1))) (tr (cg (fun t => add t (mul Bs d1)) (C.add_neg _)) (zero_add C _)))
      have stepA : Eq (sub add neg (add (mul Bk d1) S) (add T0 Tk)) (add (add (mul Bs d1) S) (neg T0)) :=
        tr (cg (add _) (cg neg (C.add_comm T0 Tk))) (tr (add_sub_add C (mul Bk d1) S Tk T0)
          (tr (cg (fun t => add t (sub add neg S T0)) h_b) (sy (C.add_assoc (mul Bs d1) S (neg T0)))))
      have h_lhs : Eq (add (sub add neg (add (mul Bk d1) S) (add T0 Tk)) (mul Bs (sub add neg d2 d1)))
                      (sub add neg (add (mul Bs d2) S) T0) :=
        tr (cg2 add stepA (tr (C.left_distrib Bs d2 (neg d1)) (cg (add _) (mul_neg C Bs d1))))
          (tr (add_comm_mid C (add (mul Bs d1) S) (neg T0) (sub add neg (mul Bs d2) (mul Bs d1)))
            (cg (fun t => add t (neg T0)) (tr (add_comm_mid C (mul Bs d1) S (sub add neg (mul Bs d2) (mul Bs d1)))
              (cg (fun t => add t S) (tr (C.add_comm (mul Bs d1) _)
                (tr (C.add_assoc (mul Bs d2) (neg (mul Bs d1)) (mul Bs d1)) (tr (cg (add (mul Bs d2)) (neg_add C (mul Bs d1))) (C.add_zero _))))))))
      have h_rhs : Eq (sub add neg (add (mul Bs d2) (add S Ts)) (add T0 Ts)) (sub add neg (add (mul Bs d2) S) T0) :=
        tr (cg (fun t => sub add neg t (add T0 Ts)) (sy (C.add_assoc (mul Bs d2) S Ts))) (sub_cancel_right C (add (mul Bs d2) S) T0 Ts)
      tr (P.sum_succ (fun j => mul (B j) (sub add neg (d (sN j)) (d j))) k)
        (tr (cg (fun t => add t (mul Bs (sub add neg d2 d1))) ih)
          (tr (tr h_lhs (sy h_rhs)) (cg (fun t => sub add neg (add (mul Bs d2) t) (add T0 Ts))
            (sy (P.sum_succ (fun j => mul (sub add neg (B j) (B (sN j))) (d (sN j))) k))))))

theorem simplex_boundary_flux_bound (C : OrdCRing z o add neg mul le abs)
    {N : Type} {zN : N} {sN : N → N} {fsum : (N → R) → N → R}
    (P : PeanoSum add zN sN fsum) (B d : N → R) (L : N)
    (hBL : Eq (B L) z) (hBL1 : Eq (B (sN L)) z) (hB0 : le z (B zN)) (hd0 : le z (d zN)) :
    le (fsum (fun k => mul (B k) (sub add neg (d (sN k)) (d k))) L)
       (fsum (fun k => mul (sub add neg (B k) (B (sN k))) (d (sN k))) L) :=
  let S := fsum (fun k => mul (sub add neg (B k) (B (sN k))) (d (sN k))) L
  have h1 : Eq (mul (B L) (d (sN L))) z := tr (cg (fun t => mul t _) hBL) (zero_mul C _)
  have h2 : Eq (mul (sub add neg (B L) (B (sN L))) (d (sN L))) z :=
    tr (cg (fun t => mul t _) (tr (cg2 add hBL (tr (cg neg hBL1) (neg_zero C))) (C.add_zero z))) (zero_mul C _)
  have htel : Eq (fsum (fun k => mul (B k) (sub add neg (d (sN k)) (d k))) L) (sub add neg S (mul (B zN) (d zN))) :=
    tr (flux_telescope_step C P B d L)
      (cg2 add (tr (cg (fun t => add t S) h1) (zero_add C S)) (cg neg (tr (cg (add _) h2) (C.add_zero _))))
  le_subst (sy htel) (C.add_zero S) (C.add_le_add_left S (le_subst Eq.refl (neg_zero C) (neg_le_neg C (C.mul_nonneg hB0 hd0))))

end Theory
end ReciprocalSelection
end

#print axioms ReciprocalSelection.reciprocal_multiplier_cancel
#print axioms ReciprocalSelection.rank1_proportional_scaling
#print axioms ReciprocalSelection.kruzkov_local_step_contraction
#print axioms ReciprocalSelection.flux_telescope_step
#print axioms ReciprocalSelection.simplex_boundary_flux_bound
