/- A single cancellative calculation applies to dimensions under addition
and nonzero determinant factors under multiplication. We work with pairs,
without identifying types by extensionality or forming a quotient type. -/
namespace EulerTransport
universe u v

class Combine (V : Type u) where
  op : V → V → V
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  comm : ∀ a b, op a b = op b a
  right : ∀ {a b c}, op a c = op b c → a = b

open Combine
local infixl:68 " ◆ " => Combine.op

variable {V : Type u} [Combine V] {a b c d p q r s : V}

theorem exchange (x y z : V) : (x ◆ y) ◆ z = (x ◆ z) ◆ y :=
  (assoc _ _ _).trans ((congrArg (op x) (comm y z)).trans (assoc _ _ _).symm)

theorem shuffle (x y z w : V) :
    (x ◆ y) ◆ (z ◆ w) = (x ◆ z) ◆ (y ◆ w) := by
  rw [← assoc,exchange x y z,assoc]

def Balance (a b p q : V) : Prop := a ◆ q = p ◆ b

theorem refl (x y : V) : Balance x y x y := rfl

theorem symm (h : Balance a b p q) : Balance p q a b := Eq.symm h

theorem trans (h : Balance a b p q) (k : Balance p q r s) :
    Balance a b r s := by
  unfold Balance at *
  apply right (c := q)
  rw [exchange a s q,h,exchange p b s,k,exchange r q b]

theorem product (h : Balance a b p q) (k : Balance c d r s) :
    Balance (a ◆ c) (b ◆ d) (p ◆ r) (q ◆ s) := by
  unfold Balance at *
  rw [shuffle a c q s,h,k,shuffle p b r d]

theorem stabilize (x y z : V) : Balance (x ◆ z) (y ◆ z) x y :=
  (exchange x z y).trans (assoc x y z)

theorem cancel (x y z : V) : Balance (x ◆ z) (y ◆ z) p q ↔ Balance x y p q :=
  ⟨fun h => trans (symm (stabilize _ _ _)) h,fun h => trans (stabilize _ _ _) h⟩

theorem recover (h : Balance a b p b) : a = p := right h

/- The even and odd spaces consist of their cycles and outgoing boundaries.
Each cycle consists of homology and incoming boundaries. -/
theorem homology {ev od ce co he ho ins outs : V}
    (e : ev = ce ◆ outs) (o : od = co ◆ ins)
    (u : ce = he ◆ ins) (v : co = ho ◆ outs) :
    Balance ev od he ho := by
  rw [e,o,u,v,assoc,assoc,comm outs ins]
  exact stabilize _ _ _

theorem presentation {ev od ce co he ho ins outs x y : V}
    (e : ev = ce ◆ outs) (o : od = co ◆ ins)
    (u : ce = he ◆ ins) (v : co = ho ◆ outs) (heq : Balance he ho x y) :
    Balance ev od x y :=
  trans (homology e o u v) heq

theorem supersymmetric (h : Balance a b p q) (k : Balance b c q r) :
    Balance a c p r := by
  have m := product h k
  rw [comm b c,comm q r] at m
  exact trans (symm (stabilize a c b)) (trans m (stabilize p r q))

inductive Chain : V → V → V → V → Prop where
  | one {i j x y} : Balance i j x y → Chain i j x y
  | next {i j k x y z} : Chain i j x y → Balance j k y z → Chain i k x z

theorem telescope (h : Chain a b p q) : Balance a b p q := by
  induction h with
  | one e => exact e
  | next _ k ih => exact supersymmetric ih k

theorem normalize {v w z : V} (eq : (a ◆ z) ◆ w = (b ◆ z) ◆ v) :
    Balance a b v w :=
  (cancel a b z).mp (eq.trans (comm (b ◆ z) v))

theorem factor (h : Balance a b p q) (k : Balance p q r s)
    (x y : V) : Balance ((a ◆ x) ◆ y) ((b ◆ y) ◆ x) r s := by
  rw [assoc,assoc,comm y x]
  exact trans (stabilize _ _ _) (trans h k)

structure Jet (Order : Type u) (Unit : Type v) where
  order : Order
  coeff : Unit

variable {O : Type u} {U : Type v} [Combine O] [Combine U]

def times (x y : Jet O U) : Jet O U :=
  ⟨x.order ◆ y.order,x.coeff ◆ y.coeff⟩

def Relative (x y r s : Jet O U) :=
  Balance x.order y.order r.order s.order ∧ Balance x.coeff y.coeff r.coeff s.coeff

theorem common_unit (x y z : Jet O U) : Relative (times x z) (times y z) x y :=
  ⟨stabilize _ _ _,stabilize _ _ _⟩

theorem relative_product {x y p q z w f g : Jet O U}
    (h : Relative x y p q) (k : Relative z w f g) :
    Relative (times x z) (times y w) (times p f) (times q g) :=
  ⟨product h.1 k.1,product h.2 k.2⟩

theorem relative_cancel (x y z p q : Jet O U) :
    Relative (times x z) (times y z) p q ↔ Relative x y p q :=
  ⟨fun h => ⟨(cancel _ _ _).mp h.1,(cancel _ _ _).mp h.2⟩,
   fun h => ⟨(cancel _ _ _).mpr h.1,(cancel _ _ _).mpr h.2⟩⟩
end EulerTransport
