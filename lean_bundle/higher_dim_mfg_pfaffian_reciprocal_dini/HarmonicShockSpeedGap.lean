prelude
/-
  HarmonicShockSpeedGap.lean
  Zero-import, zero-axiom ([]) Sernau-standard Lean 4.37.1 formalization of
  strict harmonic-vs-arithmetic shock-speed separation for nonlinear exit responses:
    1. speed_gap_p2_eq & speed_gap_p2_strict:
       (u^2 + u*v + v^2) - 3*u*v = (u - v)^2 > 0 for all u != v.
    2. speed_gap_p3_eq & speed_gap_p3_strict_8 (exact sharp p = 3 separation):
       (u^3 + u^2*v + u*v^2 + v^3)*(u + v) - 8*u^2*v^2 = (u - v)^2 * ((u - v)^2 + 6*u*v) > 0.
    3. speed_gap_p3_strict_4:
       (u^3 + u^2*v + u*v^2 + v^3)*(u + v) > 4*u^2*v^2 for all u != v > 0.
-/

noncomputable section
universe u

inductive Eq {α : Sort u} (a : α) : α → Prop where
  | refl : Eq a a

inductive False : Prop where
def Not (P : Prop) : Prop := P → False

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

structure OrdRing {R : Type} (z o : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (le lt : R → R → Prop) : Prop where
  add_assoc : ∀ a b c, Eq (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b, Eq (add a b) (add b a)
  add_zero : ∀ a, Eq (add a z) a
  add_neg : ∀ a, Eq (add a (neg a)) z
  mul_assoc : ∀ a b c, Eq (mul (mul a b) c) (mul a (mul b c))
  mul_comm : ∀ a b, Eq (mul a b) (mul b a)
  mul_one : ∀ a, Eq (mul a o) a
  left_distrib : ∀ a b c, Eq (mul a (add b c)) (add (mul a b) (mul a c))
  le_total : ∀ a b, Or (le a b) (le b a)
  add_le_add_left : ∀ {a b} c, le a b → le (add c a) (add c b)
  add_lt_add_left : ∀ {a b} c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ {a b}, lt z a → lt z b → lt z (mul a b)
  lt_of_le_of_ne : ∀ {a b}, le a b → Not (Eq a b) → lt a b
  le_of_lt : ∀ {a b}, lt a b → le a b
  lt_of_lt_of_le : ∀ {a b c}, lt a b → le b c → lt a c

namespace ShockSpeedGap
section Gap
variable {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R} {le lt : R → R → Prop}

def sub (add : R → R → R) (neg : R → R) (a b : R) : R := add a (neg b)
def two (add : R → R → R) (o : R) : R := add o o
def three (add : R → R → R) (o : R) : R := add (two add o) o
def four (add : R → R → R) (o : R) : R := add (two add o) (two add o)
def eight (add : R → R → R) (o : R) : R := add (four add o) (four add o)

private abbrev tr := @Eq.trans R
private abbrev sy := @Eq.symm R
private abbrev cg := @congrArg R R
private abbrev cg2 := @congrArg2 R R R

private theorem zero_add (C : OrdRing z o add neg mul le lt) (a : R) : Eq (add z a) a :=
  tr (C.add_comm z a) (C.add_zero a)
private theorem neg_add (C : OrdRing z o add neg mul le lt) (a : R) : Eq (add (neg a) a) z :=
  tr (C.add_comm (neg a) a) (C.add_neg a)
private theorem one_mul (C : OrdRing z o add neg mul le lt) (a : R) : Eq (mul o a) a :=
  tr (C.mul_comm o a) (C.mul_one a)
private theorem rdist (C : OrdRing z o add neg mul le lt) (a b c : R) :
    Eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  tr (C.mul_comm (add a b) c) (tr (C.left_distrib c a b) (cg2 add (C.mul_comm c a) (C.mul_comm c b)))
private theorem add_lcancel (C : OrdRing z o add neg mul le lt) {a b c : R}
    (h : Eq (add a b) (add a c)) : Eq b c :=
  have l := tr (sy (C.add_assoc (neg a) a b)) (tr (cg (fun x => add x b) (neg_add C a)) (zero_add C b))
  have r := tr (sy (C.add_assoc (neg a) a c)) (tr (cg (fun x => add x c) (neg_add C a)) (zero_add C c))
  tr (sy l) (tr (cg (add (neg a)) h) r)
private theorem neg_uniq (C : OrdRing z o add neg mul le lt) {a b : R} (h : Eq (add a b) z) : Eq b (neg a) :=
  add_lcancel C (tr h (sy (C.add_neg a)))
private theorem neg_zero (C : OrdRing z o add neg mul le lt) : Eq (neg z) z := sy (neg_uniq C (C.add_zero z))
private theorem neg_neg (C : OrdRing z o add neg mul le lt) (a : R) : Eq (neg (neg a)) a := sy (neg_uniq C (neg_add C a))
private theorem mul_zero (C : OrdRing z o add neg mul le lt) (a : R) : Eq (mul a z) z :=
  add_lcancel C (tr (sy (C.left_distrib a z z)) (tr (cg (mul a) (C.add_zero z)) (sy (C.add_zero _))))
private theorem mul_neg (C : OrdRing z o add neg mul le lt) (a b : R) : Eq (mul a (neg b)) (neg (mul a b)) :=
  neg_uniq C (tr (sy (C.left_distrib a b (neg b))) (tr (cg (mul a) (C.add_neg b)) (mul_zero C a)))
private theorem neg_mul (C : OrdRing z o add neg mul le lt) (a b : R) : Eq (mul (neg a) b) (neg (mul a b)) :=
  tr (C.mul_comm (neg a) b) (tr (mul_neg C b a) (cg neg (C.mul_comm b a)))
private theorem neg_mul_neg (C : OrdRing z o add neg mul le lt) (a b : R) : Eq (mul (neg a) (neg b)) (mul a b) :=
  tr (neg_mul C a (neg b)) (tr (cg neg (mul_neg C a b)) (neg_neg C _))
private theorem neg_add_d (C : OrdRing z o add neg mul le lt) (a b : R) : Eq (neg (add a b)) (add (neg a) (neg b)) :=
  sy (neg_uniq C (tr (C.add_assoc a b _) (tr (cg (add a) (tr (sy (C.add_assoc b (neg a) (neg b)))
    (tr (cg (fun x => add x (neg b)) (C.add_comm b (neg a)))
      (tr (C.add_assoc (neg a) b (neg b)) (tr (cg (add (neg a)) (C.add_neg b)) (C.add_zero _)))))) (C.add_neg a))))

private theorem le_subst {a b a' b' : R} (ha : Eq a a') (hb : Eq b b') (h : le a b) : le a' b' :=
  Eq.rec (motive := fun x _ => le a' x) (Eq.rec (motive := fun x _ => le x b) h ha) hb
private theorem lt_subst {a b a' b' : R} (ha : Eq a a') (hb : Eq b b') (h : lt a b) : lt a' b' :=
  Eq.rec (motive := fun x _ => lt a' x) (Eq.rec (motive := fun x _ => lt x b) h ha) hb
private theorem nonneg_neg_of_nonpos (C : OrdRing z o add neg mul le lt) {a : R} (h : le a z) : le z (neg a) :=
  le_subst (neg_add C a) (C.add_zero (neg a)) (C.add_le_add_left (neg a) h)
private theorem sq_pos (C : OrdRing z o add neg mul le lt) {x : R} (hne : Not (Eq x z)) : lt z (mul x x) :=
  Or.rec
    (fun h => C.mul_pos (C.lt_of_le_of_ne h (fun e => hne (sy e))) (C.lt_of_le_of_ne h (fun e => hne (sy e))))
    (fun h =>
      have hnx : lt z (neg x) :=
        C.lt_of_le_of_ne (nonneg_neg_of_nonpos C h) (fun e => hne (tr (sy (neg_neg C x)) (tr (cg neg (sy e)) (neg_zero C))))
      lt_subst Eq.refl (neg_mul_neg C x x) (C.mul_pos hnx hnx)) (C.le_total z x)
private theorem pos_add_pos (C : OrdRing z o add neg mul le lt) {a b : R} (ha : lt z a) (hb : lt z b) : lt z (add a b) :=
  C.lt_of_lt_of_le ha (le_subst (C.add_zero a) Eq.refl (C.add_le_add_left a (C.le_of_lt hb)))
private theorem sub_ne_zero (C : OrdRing z o add neg mul le lt) {u v : R} (hne : Not (Eq u v)) :
    Not (Eq (sub add neg u v) z) := fun h =>
  hne (tr (sy (C.add_zero u)) (tr (cg (add u) (sy (neg_add C v)))
    (tr (sy (C.add_assoc u (neg v) v)) (tr (cg (fun t => add t v) h) (zero_add C v)))))

-- 1. Quadratic Response (p = 2): (u^2 + u*v + v^2) - 3*u*v = (u - v)^2 > 0
theorem speed_gap_p2_eq (C : OrdRing z o add neg mul le lt) (u v : R) :
    Eq (sub add neg (add (add (mul u u) (mul u v)) (mul v v)) (mul (three add o) (mul u v)))
       (mul (sub add neg u v) (sub add neg u v)) :=
  let uv := mul u v; let u2 := mul u u; let v2 := mul v v
  have h3 := tr (rdist C (two add o) o uv) (cg2 add (tr (rdist C o o uv) (cg2 add (one_mul C uv) (one_mul C uv))) (one_mul C uv))
  have hlhs : Eq (sub add neg (add (add u2 uv) v2) (mul (three add o) uv)) (add (add u2 (neg (add uv uv))) v2) :=
    tr (cg (add _) (tr (cg neg h3) (neg_add_d C (add uv uv) uv)))
      (tr (C.add_assoc (add u2 uv) v2 (add (neg (add uv uv)) (neg uv)))
        (tr (cg (add (add u2 uv)) (tr (C.add_comm v2 _) (C.add_assoc (neg (add uv uv)) (neg uv) v2)))
          (tr (sy (C.add_assoc (add u2 uv) (neg (add uv uv)) (add (neg uv) v2)))
            (tr (cg (fun t => add t (add (neg uv) v2)) (tr (C.add_assoc u2 uv (neg (add uv uv))) (cg (add u2) (C.add_comm uv _))))
              (tr (C.add_assoc u2 (add (neg (add uv uv)) uv) (add (neg uv) v2))
                (tr (cg (add u2) (tr (C.add_assoc (neg (add uv uv)) uv (add (neg uv) v2))
                  (cg (add (neg (add uv uv))) (tr (sy (C.add_assoc uv (neg uv) v2))
                    (tr (cg (fun t => add t v2) (C.add_neg uv)) (zero_add C v2))))))
                  (sy (C.add_assoc u2 (neg (add uv uv)) v2))))))))
  have hrhs : Eq (mul (sub add neg u v) (sub add neg u v)) (add (add u2 (neg (add uv uv))) v2) :=
    tr (C.left_distrib (sub add neg u v) u (neg v))
      (tr (cg2 add (tr (rdist C u (neg v) u) (cg (add u2) (tr (neg_mul C v u) (cg neg (C.mul_comm v u)))))
        (tr (rdist C u (neg v) (neg v)) (cg2 add (mul_neg C u v) (neg_mul_neg C v v))))
        (tr (C.add_assoc u2 (neg uv) (add (neg uv) v2))
          (tr (cg (add u2) (tr (sy (C.add_assoc (neg uv) (neg uv) v2)) (cg (fun t => add t v2) (sy (neg_add_d C uv uv)))))
            (sy (C.add_assoc u2 (neg (add uv uv)) v2)))))
  tr hlhs (sy hrhs)

theorem speed_gap_p2_strict (C : OrdRing z o add neg mul le lt) {u v : R} (hne : Not (Eq u v)) :
    lt (mul (three add o) (mul u v)) (add (add (mul u u) (mul u v)) (mul v v)) :=
  have hpos := lt_subst Eq.refl (sy (speed_gap_p2_eq C u v)) (sq_pos C (sub_ne_zero C hne))
  lt_subst (C.add_zero _) (tr (C.add_comm _ _) (tr (C.add_assoc _ _ _)
    (tr (cg (add _) (neg_add C _)) (C.add_zero _)))) (C.add_lt_add_left (mul (three add o) (mul u v)) hpos)

-- 2. Cubic Response (p = 3): (u^3+u^2v+uv^2+v^3)(u+v) = (u-v)^2*((u-v)^2 + 6*u*v) + 8*u^2*v^2
theorem speed_gap_p3_eq (C : OrdRing z o add neg mul le lt) (u v : R) :
    Eq (mul (add (add (mul (mul u u) u) (mul (mul u u) v))
                 (add (mul u (mul v v)) (mul (mul v v) v))) (add u v))
       (add (mul (mul (sub add neg u v) (sub add neg u v))
                 (add (mul (sub add neg u v) (sub add neg u v))
                      (add (mul (four add o) (mul u v)) (mul (two add o) (mul u v)))))
            (mul (eight add o) (mul (mul u u) (mul v v)))) :=
  let u2 := mul u u; let v2 := mul v v; let uv := mul u v; let d := sub add neg u v
  have hfac1 : Eq (add (add (mul u2 u) (mul u2 v)) (add (mul u v2) (mul v2 v))) (mul (add u2 v2) (add u v)) :=
    tr (cg2 add (sy (C.left_distrib u2 u v))
      (tr (cg (fun t => add t (mul v2 v)) (C.mul_comm u v2)) (sy (C.left_distrib v2 u v)))) (sy (rdist C u2 v2 (add u v)))
  have h3 := tr (rdist C (two add o) o uv) (cg (add _) (one_mul C uv))
  have hdd : Eq (mul d d) (sub add neg (add u2 v2) (mul (two add o) uv)) :=
    tr (sy (speed_gap_p2_eq C u v)) (tr (cg2 add (tr (C.add_assoc u2 uv v2) (tr (cg (add u2) (C.add_comm uv v2)) (sy (C.add_assoc u2 v2 uv))))
      (tr (cg neg h3) (neg_add_d C (mul (two add o) uv) uv)))
      (tr (C.add_assoc (add u2 v2) uv _) (cg (add (add u2 v2)) (tr (C.add_comm uv _)
        (tr (C.add_assoc (neg (mul (two add o) uv)) (neg uv) uv) (tr (cg (add _) (neg_add C uv)) (C.add_zero _)))))))
  have hsq : Eq (add u2 v2) (add (mul d d) (mul (two add o) uv)) :=
    tr (sy (C.add_zero (add u2 v2))) (tr (cg (add (add u2 v2)) (sy (neg_add C (mul (two add o) uv))))
      (tr (sy (C.add_assoc (add u2 v2) (neg (mul (two add o) uv)) (mul (two add o) uv)))
        (cg (fun t => add t (mul (two add o) uv)) (sy hdd))))
  have hsum2 : Eq (mul (add u v) (add u v)) (add (mul d d) (mul (four add o) uv)) :=
    have hexp : Eq (mul (add u v) (add u v)) (add (add u2 v2) (mul (two add o) uv)) :=
      tr (C.left_distrib (add u v) u v) (tr (cg2 add (tr (rdist C u v u) (cg (add u2) (C.mul_comm v u))) (rdist C u v v))
        (tr (C.add_assoc u2 uv (add uv v2)) (tr (cg (add u2) (tr (sy (C.add_assoc uv uv v2)) (C.add_comm (add uv uv) v2)))
          (tr (sy (C.add_assoc u2 v2 (add uv uv))) (cg (add (add u2 v2)) (sy (tr (rdist C o o uv) (cg2 add (one_mul C uv) (one_mul C uv)))))))))
    tr hexp (tr (cg (fun t => add t (mul (two add o) uv)) hsq)
      (tr (C.add_assoc (mul d d) (mul (two add o) uv) (mul (two add o) uv)) (cg (add (mul d d)) (sy (rdist C (two add o) (two add o) uv)))))
  have h8 : Eq (mul (mul (two add o) uv) (mul (four add o) uv)) (mul (eight add o) (mul u2 v2)) :=
    have h24 : Eq (mul (two add o) (four add o)) (eight add o) := tr (rdist C o o (four add o)) (cg2 add (one_mul C _) (one_mul C _))
    have huv2 : Eq (mul uv uv) (mul u2 v2) :=
      tr (sy (C.mul_assoc (mul u v) u v)) (tr (cg (fun t => mul t v)
        (tr (C.mul_assoc u v u) (tr (cg (mul u) (C.mul_comm v u)) (sy (C.mul_assoc u u v))))) (C.mul_assoc u2 v v))
    tr (sy (C.mul_assoc (mul (two add o) uv) (four add o) uv))
      (tr (cg (fun t => mul t uv) (tr (C.mul_assoc (two add o) uv (four add o))
        (tr (cg (mul (two add o)) (C.mul_comm uv (four add o))) (sy (C.mul_assoc (two add o) (four add o) uv)))))
        (tr (C.mul_assoc (mul (two add o) (four add o)) uv uv) (cg2 mul h24 huv2)))
  tr (cg (fun t => mul t (add u v)) hfac1) (tr (C.mul_assoc (add u2 v2) (add u v) (add u v))
    (tr (cg2 mul hsq hsum2) (tr (rdist C (mul d d) (mul (two add o) uv) (add (mul d d) (mul (four add o) uv)))
      (tr (cg (add _) (tr (C.left_distrib (mul (two add o) uv) (mul d d) (mul (four add o) uv))
        (cg2 add (C.mul_comm (mul (two add o) uv) (mul d d)) h8)))
        (tr (sy (C.add_assoc _ _ (mul (eight add o) (mul u2 v2))))
          (cg (fun t => add t (mul (eight add o) (mul u2 v2)))
            (tr (sy (C.left_distrib (mul d d) (add (mul d d) (mul (four add o) uv)) (mul (two add o) uv)))
              (cg (mul (mul d d)) (C.add_assoc (mul d d) (mul (four add o) uv) (mul (two add o) uv))))))))))

theorem speed_gap_p3_strict_8 (C : OrdRing z o add neg mul le lt) {u v : R}
    (hu : lt z u) (hv : lt z v) (hne : Not (Eq u v)) :
    lt (mul (eight add o) (mul (mul u u) (mul v v)))
       (mul (add (add (mul (mul u u) u) (mul (mul u u) v))
                 (add (mul u (mul v v)) (mul (mul v v) v))) (add u v)) :=
  let uv := mul u v
  have hd2p := sq_pos C (sub_ne_zero C hne)
  have huvp := C.mul_pos hu hv
  have h2uvp := lt_subst Eq.refl (sy (tr (rdist C o o uv) (cg2 add (one_mul C uv) (one_mul C uv)))) (pos_add_pos C huvp huvp)
  have h4uvp := lt_subst Eq.refl (sy (rdist C (two add o) (two add o) uv)) (pos_add_pos C h2uvp h2uvp)
  have hgap := C.mul_pos hd2p (pos_add_pos C hd2p (pos_add_pos C h4uvp h2uvp))
  lt_subst (C.add_zero _) (tr (C.add_comm _ _) (sy (speed_gap_p3_eq C u v)))
    (C.add_lt_add_left (mul (eight add o) (mul (mul u u) (mul v v))) hgap)

theorem speed_gap_p3_strict_4 (C : OrdRing z o add neg mul le lt) {u v : R}
    (hu : lt z u) (hv : lt z v) (hne : Not (Eq u v)) :
    lt (mul (four add o) (mul (mul u u) (mul v v)))
       (mul (add (add (mul (mul u u) u) (mul (mul u u) v))
                 (add (mul u (mul v v)) (mul (mul v v) v))) (add u v)) :=
  let u2v2 := mul (mul u u) (mul v v)
  have hp := C.mul_pos (C.mul_pos hu hu) (C.mul_pos hv hv)
  have h2p := lt_subst Eq.refl (sy (tr (rdist C o o u2v2) (cg2 add (one_mul C _) (one_mul C _)))) (pos_add_pos C hp hp)
  have h4p := lt_subst Eq.refl (sy (rdist C (two add o) (two add o) u2v2)) (pos_add_pos C h2p h2p)
  have h4lt8 := lt_subst (C.add_zero _) (sy (rdist C (four add o) (four add o) u2v2))
    (C.add_lt_add_left (mul (four add o) u2v2) h4p)
  C.lt_of_lt_of_le h4lt8 (C.le_of_lt (speed_gap_p3_strict_8 C hu hv hne))

end Gap
end ShockSpeedGap
end

#print axioms ShockSpeedGap.speed_gap_p2_eq
#print axioms ShockSpeedGap.speed_gap_p2_strict
#print axioms ShockSpeedGap.speed_gap_p3_eq
#print axioms ShockSpeedGap.speed_gap_p3_strict_8
#print axioms ShockSpeedGap.speed_gap_p3_strict_4
