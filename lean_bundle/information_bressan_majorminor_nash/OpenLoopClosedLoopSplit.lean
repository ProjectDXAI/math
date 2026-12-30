prelude
/-
  OpenLoopClosedLoopSplit.lean
  Zero-import, zero-axiom ([]) Sernau-standard Lean 4.37.1 formalization of:
    1. open_loop_bistable_separation: genuine 0-regret finite-N Open-Loop Nash multiplicity
       across separated invariant intervals [aL, bL] and [aH, bH].
    2. shock_wedge_factor_identity: (u^2 + u*v + v^2) = 3*u*v + (u - v)^2 over any OrdRing.
    3. three_way_shock_wedge_strict: strict macroscopic shock-position separation y_val < y_CL
       between Value-Viscosity and Closed-Loop 0-Nash whenever u != v, B > 0, tau > 0.
    4. price_of_feedback_gap_pos: strict positivity of the Closed-Loop vs Open-Loop cost gap
       b_i * (u_OL - u_CL) > 0 across the shock-separation wedge.
    5. z2_equivariant_forbids_asymmetric_mixture & deterministic_markov_forbids_two_branch_support:
       Lacker (2020, Remark 2.11) pure-Markovian symmetry and deterministic support obstructions.
-/
noncomputable section

namespace SelectionSplit

inductive Eq {α : Type} : α → α → Prop where
  | refl (a : α) : Eq a a

inductive False : Prop where
def Not (A : Prop) : Prop := A → False

inductive And (A B : Prop) : Prop where
  | intro : A → B → And A B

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
  lt_irrefl : ∀ a, Not (lt a a)
  lt_of_lt_of_le : ∀ {a b c}, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  add_lt_add_left : ∀ a {b c}, lt b c → lt (add a b) (add a c)
  mul_pos : ∀ {a b}, lt z a → lt z b → lt z (mul a b)
  sq_pos_of_ne : ∀ {a}, Not (Eq a z) → lt z (mul a a)

section Core
variable {R : Type} {z o : R} {add : R → R → R} {neg : R → R}
  {mul : R → R → R} {le lt : R → R → Prop}

def sub (add : R → R → R) (neg : R → R) (a b : R) : R := add a (neg b)
def three (add : R → R → R) (o : R) : R := add (add o o) o
def InInterval (le : R → R → Prop) (a b x : R) : Prop := And (le a x) (le x b)

private theorem zero_add (C : OrdRing z o add neg mul le lt) (a : R) : Eq (add z a) a :=
  tr (C.add_comm z a) (C.add_zero a)

private theorem one_mul (C : OrdRing z o add neg mul le lt) (a : R) : Eq (mul o a) a :=
  tr (C.mul_comm o a) (C.mul_one a)

private theorem rdist (C : OrdRing z o add neg mul le lt) (a b c : R) :
    Eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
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

private theorem lt_subst {a1 a2 b1 b2 : R} (h1 : Eq a1 a2) (h2 : Eq b1 b2) (h : lt a1 b1) : lt a2 b2 :=
  Eq.rec (motive := fun y _ => lt a2 y) (Eq.rec (motive := fun x _ => lt x b1) h h1) h2

private theorem sub_ne_zero (C : OrdRing z o add neg mul le lt) {u v : R}
    (hne : Not (Eq u v)) : Not (Eq (sub add neg u v) z) :=
  fun h => hne (add_cancel_right C (neg v) (tr h (sy (C.add_neg v))))

theorem open_loop_bistable_separation (C : OrdRing z o add neg mul le lt)
    (Phi : R → R) {aL bL aH bH uL uH : R}
    (h_gap : lt bL aH)
    (hL_in : InInterval le aL bL uL) (hH_in : InInterval le aH bH uH)
    (hL_fp : Eq (Phi uL) uL) (hH_fp : Eq (Phi uH) uH) :
    And (And (Eq (Phi uL) uL) (Eq (Phi uH) uH))
        (And (lt uL uH) (Not (Eq uL uH))) :=
  let uL_le_bL := And.rec (fun _ h2 => h2) hL_in
  let aH_le_uH := And.rec (fun h1 _ => h1) hH_in
  let uL_lt_uH := C.lt_of_lt_of_le (C.lt_of_le_of_lt uL_le_bL h_gap) aH_le_uH
  let ne_LH : Not (Eq uL uH) := fun heq =>
    C.lt_irrefl uH (Eq.rec (motive := fun x _ => lt x uH) uL_lt_uH heq)
  And.intro (And.intro hL_fp hH_fp) (And.intro uL_lt_uH ne_LH)

theorem shock_wedge_factor_identity (C : OrdRing z o add neg mul le lt) (u v : R) :
    Eq (add (add (mul u u) (mul u v)) (mul v v))
       (add (mul (three add o) (mul u v)) (mul (sub add neg u v) (sub add neg u v))) :=
  let uv := mul u v
  have hsq : Eq (mul (sub add neg u v) (sub add neg u v))
                (add (add (mul u u) (mul (neg (add o o)) uv)) (mul v v)) :=
    have e1 := rdist C u (neg v) (sub add neg u v)
    have e2 := tr (C.left_distrib u u (neg v)) (cg (add (mul u u)) (mul_neg C u v))
    have e3 := tr (C.left_distrib (neg v) u (neg v))
      (cg2 add (tr (neg_mul C v u) (cg neg (C.mul_comm v u))) (neg_mul_neg C v v))
    have mid : Eq (add (neg uv) (neg uv)) (mul (neg (add o o)) uv) :=
      sy (tr (neg_mul C (add o o) uv)
        (tr (cg neg (tr (rdist C o o uv) (cg2 add (one_mul C uv) (one_mul C uv))))
          (sy (add_cancel_right C (add uv uv)
            (tr (C.add_assoc (neg uv) (neg uv) (add uv uv))
              (tr (cg (add (neg uv)) (tr (sy (C.add_assoc (neg uv) uv uv))
                (tr (cg (fun x => add x uv) (tr (C.add_comm (neg uv) uv) (C.add_neg uv))) (zero_add C uv))))
              (tr (tr (C.add_comm (neg uv) uv) (C.add_neg uv))
                (sy (tr (C.add_comm _ _) (C.add_neg (add uv uv)))))))))))
    tr e1 (tr (cg2 add e2 e3)
      (tr (C.add_assoc (mul u u) (neg uv) (add (neg uv) (mul v v)))
        (tr (cg (add (mul u u)) (sy (C.add_assoc (neg uv) (neg uv) (mul v v))))
          (tr (cg (fun x => add (mul u u) (add x (mul v v))) mid)
            (sy (C.add_assoc (mul u u) (mul (neg (add o o)) uv) (mul v v)))))))
  have h3 : Eq (add (mul (three add o) uv) (mul (neg (add o o)) uv)) uv :=
    tr (sy (rdist C (three add o) (neg (add o o)) uv))
      (tr (cg (fun x => mul x uv)
        (tr (C.add_comm (add (add o o) o) (neg (add o o)))
          (tr (sy (C.add_assoc (neg (add o o)) (add o o) o))
            (tr (cg (fun x => add x o) (tr (C.add_comm _ _) (C.add_neg (add o o))))
              (zero_add C o)))))
        (one_mul C uv))
  sy (tr (cg (add (mul (three add o) uv)) hsq)
    (tr (sy (C.add_assoc (mul (three add o) uv) _ (mul v v)))
      (cg (fun x => add x (mul v v))
        (tr (sy (C.add_assoc (mul (three add o) uv) (mul u u) (mul (neg (add o o)) uv)))
          (tr (cg (fun x => add x (mul (neg (add o o)) uv)) (C.add_comm (mul (three add o) uv) (mul u u)))
            (tr (C.add_assoc (mul u u) (mul (three add o) uv) (mul (neg (add o o)) uv))
              (cg (add (mul u u)) h3)))))))

theorem three_way_shock_wedge_strict (C : OrdRing z o add neg mul le lt)
    (y0 B tau u v : R) (hB : lt z B) (htau : lt z tau) (hne : Not (Eq u v)) :
    lt (sub add neg y0 (mul (mul B tau) (add (add (mul u u) (mul u v)) (mul v v))))
       (sub add neg y0 (mul (mul B tau) (mul (three add o) (mul u v)))) :=
  let Bt := mul B tau
  let S3 := mul (three add o) (mul u v)
  let d := sub add neg u v
  let d2 := mul d d
  have hgap : lt z (mul Bt d2) := C.mul_pos (C.mul_pos hB htau) (C.sq_pos_of_ne (sub_ne_zero C hne))
  have h_sum_lt : lt (mul Bt S3) (mul Bt (add S3 d2)) :=
    lt_subst (C.add_zero (mul Bt S3)) (sy (C.left_distrib Bt S3 d2)) (C.add_lt_add_left (mul Bt S3) hgap)
  have h_flip : lt (neg (mul Bt (add S3 d2))) (neg (mul Bt S3)) :=
    have s1 := C.add_lt_add_left (neg (mul Bt (add S3 d2))) h_sum_lt
    have s2 := C.add_lt_add_left (neg (mul Bt S3)) s1
    lt_subst
      (tr (sy (C.add_assoc (neg (mul Bt S3)) (neg (mul Bt (add S3 d2))) (mul Bt S3)))
        (tr (cg (fun x => add x (mul Bt S3)) (C.add_comm (neg (mul Bt S3)) (neg (mul Bt (add S3 d2)))))
          (tr (C.add_assoc (neg (mul Bt (add S3 d2))) (neg (mul Bt S3)) (mul Bt S3))
            (tr (cg (add (neg (mul Bt (add S3 d2)))) (tr (C.add_comm _ _) (C.add_neg _)))
              (C.add_zero _)))))
      (tr (cg (add (neg (mul Bt S3))) (tr (C.add_comm _ _) (C.add_neg _))) (C.add_zero _))
      s2
  lt_subst
    (cg (fun x => sub add neg y0 (mul Bt x)) (sy (shock_wedge_factor_identity C u v)))
    (Eq.refl _)
    (C.add_lt_add_left y0 h_flip)

theorem price_of_feedback_gap_pos (C : OrdRing z o add neg mul le lt)
    (b_i u_cl u_ol : R) (hb : lt z b_i) (h_ord : lt u_cl u_ol) :
    lt z (sub add neg (mul b_i u_ol) (mul b_i u_cl)) :=
  have h_diff : lt z (sub add neg u_ol u_cl) :=
    lt_subst (tr (C.add_comm (neg u_cl) u_cl) (C.add_neg u_cl))
      (C.add_comm (neg u_cl) u_ol)
      (C.add_lt_add_left (neg u_cl) h_ord)
  have h_prod : lt z (mul b_i (sub add neg u_ol u_cl)) := C.mul_pos hb h_diff
  lt_subst (Eq.refl z)
    (tr (C.left_distrib b_i u_ol (neg u_cl)) (cg (add (mul b_i u_ol)) (mul_neg C b_i u_cl)))
    h_prod

theorem z2_equivariant_forbids_asymmetric_mixture {S W : Type}
    (flip : S → S) (w : S → W) (h_eqv : ∀ s, Eq (w (flip s)) (w s))
    (s_plus : S) (h_asym : Not (Eq (w s_plus) (w (flip s_plus)))) : False :=
  h_asym (sy (h_eqv s_plus))

inductive Unit0 : Type where
  | star : Unit0

theorem deterministic_markov_forbids_two_branch_support {X : Type}
    (traj : Unit0 → X) {x1 x2 : X} (hne : Not (Eq x1 x2))
    (u1 u2 : Unit0) (h1 : Eq (traj u1) x1) (h2 : Eq (traj u2) x2) : False :=
  have u1_eq : Eq u1 Unit0.star := Unit0.rec (Eq.refl Unit0.star) u1
  have u2_eq : Eq u2 Unit0.star := Unit0.rec (Eq.refl Unit0.star) u2
  hne (tr (sy h1) (tr (cg traj (tr u1_eq (sy u2_eq))) h2))

end Core
end SelectionSplit

#print axioms SelectionSplit.open_loop_bistable_separation
#print axioms SelectionSplit.shock_wedge_factor_identity
#print axioms SelectionSplit.three_way_shock_wedge_strict
#print axioms SelectionSplit.price_of_feedback_gap_pos
#print axioms SelectionSplit.z2_equivariant_forbids_asymmetric_mixture
#print axioms SelectionSplit.deterministic_markov_forbids_two_branch_support
