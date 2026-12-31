/- The scalar part of the marked highest-weight construction.
   A word models a Laurent monomial. An atom i denotes b_i. Its shifted
   lift represents lambda_i - N*d using the extra atom none. -/
set_option autoImplicit false
namespace CenterRecovery

structure Units (U : Type) where
  one : U
  mul : U → U → U
  inv : U → U
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  unit : ∀ a, mul a one = a
  leftInv : ∀ a, mul (inv a) a = one
  rightInv : ∀ a, mul a (inv a) = one
  cancel : ∀ a b c, mul a b = mul a c → b = c

inductive Word (I : Type) where
  | atom : I → Word I
  | unit : Word I
  | mul : Word I → Word I → Word I
  | inv : Word I → Word I

variable {U I J : Type} (R : Units U)

def power (a : U) : Nat → U
  | 0 => R.one
  | n+1 => R.mul a (power a n)

def eval (z : I → U) : Word I → U
  | .atom x => z x
  | .unit => R.one
  | .mul p q => R.mul (eval z p) (eval z q)
  | .inv p => R.inv (eval z p)

def copies (t : Word I) : Nat → Word I
  | 0 => .unit
  | n+1 => .mul t (copies t n)

def lift (N : Nat) : Word I → Word (Option I)
  | .atom x => .mul (.atom (some x)) (.inv (copies (.atom none) N))
  | .unit => .unit
  | .mul p q => .mul (lift N p) (lift N q)
  | .inv p => .inv (lift N p)

def recover (N : Nat) (u : Option I → U) (i : I) : U :=
  R.mul (u (some i)) (R.inv (power R (u none) N))

theorem eval_copies (z : I → U) (p : Word I) (N : Nat) :
    eval R z (copies p N) = power R (eval R z p) N := by
  induction N with
  | zero => rfl
  | succ n ih => exact congrArg (R.mul (eval R z p)) ih

theorem eval_lift (u : Option I → U) (N : Nat) (p : Word I) :
    eval R u (lift N p) = eval R (recover R N u) p := by
  induction p with
  | atom i =>
    exact congrArg (fun a => R.mul (u (some i)) (R.inv a))
      (eval_copies R u (.atom none) N)
  | unit => rfl
  | mul a b ha hb =>
    change R.mul (eval R u (lift N a)) (eval R u (lift N b)) = _
    rw [ha,hb]
    rfl
  | inv a ih => exact congrArg R.inv ih

theorem eval_ext (z y : I → U) (e : ∀ i, z i = y i) (p : Word I) :
    eval R z p = eval R y p := by
  induction p with
  | atom i => exact e i
  | unit => rfl
  | mul a b ha hb =>
    change R.mul (eval R z a) (eval R z b) = _
    rw [ha,hb]
    rfl
  | inv _ ih => exact congrArg R.inv ih

variable (N : Nat) (d : Word I) (root : J → Word I) (u : Option I → U) (q : J → U)

def Gates : Prop :=
  u none = eval R u (lift N d) ∧
  ∀ j, q j = R.mul (u none) (u none) ∧
    R.mul (q j) (eval R u (lift N (root j))) = R.mul (u none) (u none)

def Central (z : I → U) : Prop :=
  (∀ j, eval R z (root j) = R.one) ∧
  u none = eval R z d ∧
  (∀ i, u (some i) = R.mul (z i) (power R (u none) N)) ∧
  ∀ j, q j = R.mul (u none) (u none)

theorem recovered_unique {z : I → U} (h : Central R N d root u q z) (i : I) :
    recover R N u i = z i := by
  unfold recover
  rw [h.2.2.1 i, R.assoc, R.rightInv, R.unit]

theorem gates_iff_center : Gates R N d root u q ↔ ∃ z, Central R N d root u q z := by
  constructor
  · intro h
    refine ⟨recover R N u,?_,h.1.trans (eval_lift R u N d),?_,fun j => (h.2 j).1⟩
    · intro j
      have same := (h.2 j).2.trans (h.2 j).1.symm
      rw [eval_lift] at same
      exact R.cancel (q j) _ _ (same.trans (R.unit (q j)).symm)
    · intro i
      unfold recover
      rw [R.assoc,R.leftInv,R.unit]
  · rintro ⟨z,h⟩
    have mark (p : Word I) : eval R u (lift N p) = eval R z p :=
      (eval_lift R u N p).trans (eval_ext R _ _ (recovered_unique R N d root u q h) p)
    refine ⟨h.2.1.trans (mark d).symm, fun j => ⟨h.2.2.2 j,?_⟩⟩
    rw [mark, h.1 j, R.unit, h.2.2.2 j]

-- Every root-trivial tuple gives a compatible action on the marked blocks.
theorem realize (z : I → U) (kills : ∀ j, eval R z (root j) = R.one) :
    ∃ f e, Gates R N d root f e ∧ Central R N d root f e z := by
  let b := eval R z d
  let f : Option I → U := fun i => match i with
    | none => b
    | some j => R.mul (z j) (power R b N)
  let e : J → U := fun _ => R.mul b b
  have c : Central R N d root f e z := ⟨kills,rfl,fun _ => rfl,fun _ => rfl⟩
  exact ⟨f,e,(gates_iff_center R N d root f e).mpr ⟨z,c⟩,c⟩

-- The recovered coordinates are unique even when the center is disconnected.
theorem unique_coordinates {z y : I → U}
    (h : Central R N d root u q z) (k : Central R N d root u q y) (i : I) :
    z i = y i :=
  (recovered_unique R N d root u q h i).symm.trans (recovered_unique R N d root u q k i)

end CenterRecovery
