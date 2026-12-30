prelude
noncomputable section
namespace DirectedNetworkDini

-- Local identity and induction keep the environment independent of Init.
inductive Same {A : Type} (x : A) : A → Prop where
  | refl : Same x x
inductive Count where
  | zero : Count
  | next : Count → Count

def Normalize : Prop :=
  ∀ {R : Type} (add mul : R → R → R) (one : R),
    (∀ x y z, Same (mul (mul x y) z) (mul x (mul y z))) →
    (∀ x y z, Same (mul x (add y z)) (add (mul x y) (mul x z))) →
    (∀ x, Same (mul one x) x) →
    ∀ h r f e, Same (mul h r) one →
      Same (mul h (add f (mul r e))) (add (mul h f) e)

-- u=v+d. Three times the x-conservative speed minus three times uv is d².
def SpeedGap : Prop :=
  ∀ {R : Type} (add mul : R → R → R),
    (∀ x y z, Same (add (add x y) z) (add x (add y z))) →
    (∀ x y, Same (add x y) (add y x)) →
    (∀ x y, Same (mul x y) (mul y x)) →
    (∀ x y z, Same (mul x (add y z)) (add (mul x y) (mul x z))) →
    ∀ u v d, Same u (add v d) →
      Same (add (mul u u) (add (mul u v) (mul v v)))
           (add (add (mul u v) (add (mul u v) (mul u v))) (mul d d))

def TerminalBudget : Prop :=
  ∀ {R : Type} (le : R → R → Prop) (add : R → R → R) (zero : R),
    (∀ x y z, le x y → le y z → le x z) →
    (∀ x, le zero x) →
    (∀ x y, le x y → le y x → Same x y) →
    (∀ x, Same (add x zero) x) →
    (∀ x y z, le (add x y) (add x z) → le y z) →
    ∀ spent loss credit cap, le (add spent loss) credit → le credit cap →
      le cap spent → Same loss zero

-- On a graph, total i j sums over intermediaries, with a zero diagonal mask.
def step {I R : Type} (add mul : R → R → R) (cost : I → I → R)
    (inv gain : I → R) (total : I → I → (I → R) → R) (u : I → I → R) (i j : I) : R :=
  mul (inv j) (add (cost i j) (total i j (fun k => mul (u i k) (mul (gain k) (u k j)))))

def layer {I R : Type} (zero : R) (F : (I → I → R) → I → I → R) (d : Count) : I → I → R :=
  Count.rec (motive := fun _ => I → I → R) (fun _ _ => zero) (fun _ prev => F prev) d

def TreeBound : Prop :=
  ∀ {I R : Type} (le : R → R → Prop) (add mul : R → R → R) (zero : R)
    (cost : I → I → R) (inv gain : I → R) (total : I → I → (I → R) → R),
    (∀ x, le zero x) → (∀ x, le x x) →
    (∀ x y z, le x y → le y z → le x z) →
    (∀ x y z, le y z → le (add x y) (add x z)) →
    (∀ a b c d, le a b → le c d → le (mul a c) (mul b d)) →
    (∀ i j (f g : I → R), (∀ k, le (f k) (g k)) → le (total i j f) (total i j g)) →
    ∀ w, (∀ i j, le (step add mul cost inv gain total w i j) (w i j)) →
    ∀ d i j, le (layer zero (step add mul cost inv gain total) d i j) (w i j)

end DirectedNetworkDini

namespace DirectedNetworkDini
theorem chain {R : Type} {a b c : R} (p : Same a b) (q : Same b c) : Same a c :=
  Same.rec (motive := fun x _ => Same a x) p q

theorem flip {R : Type} {a b : R} (p : Same a b) : Same b a :=
  Same.rec (motive := fun x _ => Same x a) Same.refl p

theorem lift {R : Type} (f : R → R) {a b : R} (p : Same a b) : Same (f a) (f b) :=
  Same.rec (motive := fun x _ => Same (f a) (f x)) Same.refl p

theorem normalize : Normalize :=
  fun {_} add mul _one assoc dist unit h r f e inverse =>
    chain (dist h f (mul r e))
      (lift (add (mul h f))
        (chain (flip (assoc h r e))
          (chain (lift (fun x => mul x e) inverse) (unit e))))

-- Regroup the four terms in the expanded speed numerator.
theorem regroup {R : Type} (a : R → R → R)
    (assoc : ∀ x y z, Same (a (a x y) z) (a x (a y z)))
    (comm : ∀ x y, Same (a x y) (a y x))
    (p b c d : R) (h : Same (a b d) p) :
    Same (a (a p (a c b)) (a p d)) (a (a p (a p p)) c) :=
  let join := chain (lift (a b) (comm p d))
    (chain (flip (assoc b d p)) (lift (fun t => a t p) h))
  let tail := chain (assoc c b (a p d))
    (chain (lift (a c) join) (comm c (a p p)))
  chain (assoc p (a c b) (a p d))
    (chain (lift (a p) tail) (flip (assoc p (a p p) c)))

theorem speedGap : SpeedGap :=
  fun {_} a m assoc comm swap dist u v d h =>
    let expand := fun x => chain (lift (m x) h) (dist x v d)
    let uv := chain (swap u v) (expand v)
    let ud := chain (swap u d) (expand d)
    let square := chain (expand u) (lift (a (m u v)) (chain ud (comm (m d v) (m d d))))
    let cross := chain (lift (fun t => a t (m v v)) (swap d v))
      (chain (comm (m v d) (m v v)) (flip uv))
    chain (lift (fun t => a t (a (m u v) (m v v))) square)
      (regroup a assoc comm (m u v) (m d v) (m d d) (m v v) cross)

theorem terminalBudget : TerminalBudget :=
  fun {_} le a zero trans least antisym addZero cancel x y _z _w h k r =>
    let total := trans _ _ _ h (trans _ _ _ k r)
    let bound := Same.rec (motive := fun t _ => le (a x y) t) total (flip (addZero x))
    antisym y zero (cancel x y zero bound) (least y)

theorem treeBound : TreeBound :=
  fun {_I _R} le a m zero cost inv gain total least refl trans addMono mulMono sumMono w sup =>
    let F := step a m cost inv gain total
    let below := fun d => ∀ i j, le (layer zero F d i j) (w i j)
    Count.rec (motive := below)
      (fun i j => least (w i j))
      (fun _d ih i j =>
        let inner := fun k => mulMono _ _ _ _ (ih i k)
          (mulMono _ _ _ _ (refl (gain k)) (ih k j))
        let bound := sumMono i j _ _ inner
        trans _ (F w i j) _ (mulMono _ _ _ _ (refl (inv j))
          (addMono (cost i j) _ _ bound)) (sup i j))

#print axioms normalize
#print axioms speedGap
#print axioms terminalBudget
#print axioms treeBound
end DirectedNetworkDini
