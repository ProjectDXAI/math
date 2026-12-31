/- Two tagged copies of a state. Once the two distinct row indices
   have been selected, there are two possible column assignments.
   State weights do not depend on tag. -/
namespace Tagged

structure Additive (K : Type) where
  zero : K
  add : K → K → K
  neg : K → K
  addZero : ∀ x, add x zero = x
  zeroAdd : ∀ x, add zero x = x
  cancel : ∀ x, add x (neg x) = zero
  cancelRev : ∀ x, add (neg x) x = zero

variable {C K : Type} [DecidableEq C] (g : Additive K)

/-- Opposite row signs annihilate a state appearing only once. -/
theorem singleton (w : K) : g.add w (g.neg w) = g.zero := g.cancel w

def choice (b d : C) (w : K) (i j : Bool) : K :=
  if i = j then (if b = d then g.zero else w) else g.neg w

def rowChoice (b d : C) (w : K) : K :=
  g.add (g.add (choice g b d w false false) (choice g b d w false true))
        (g.add (choice g b d w true false) (choice g b d w true true))

theorem distinct (b d : C) (h : b ≠ d) (w : K) :
    rowChoice g b d w = g.zero := by
  change g.add (g.add (if b=d then g.zero else w) (g.neg w))
    (g.add (g.neg w) (if b=d then g.zero else w)) = g.zero
  rw [ite_eq_right h, g.cancel, g.cancelRev, g.addZero]

theorem repeated (b : C) (w : K) :
    rowChoice g b b w = g.add (g.neg w) (g.neg w) := by
  change g.add (g.add (if b=b then g.zero else w) (g.neg w))
    (g.add (g.neg w) (if b=b then g.zero else w)) = _
  rw [ite_eq_left rfl, g.zeroAdd, g.addZero]

def assign (a b c d : C) (x : K) : K :=
  if a = b then (if c = d then x else g.zero) else g.zero

def localWeight (a b c d : C) (w : K) : K :=
  let x := rowChoice g b d w
  g.add (assign g a b c d x) (assign g a d c b x)

def minusFour (w : K) : K :=
  let y := g.add (g.neg w) (g.neg w)
  g.add y y

private theorem assignZero (a b c d : C) :
    assign g a b c d g.zero = g.zero := by
  unfold assign
  by_cases hab : a = b
  · rw [ite_eq_left hab]
    by_cases hcd : c = d
    · rw [ite_eq_left hcd]
    · rw [ite_eq_right hcd]
  · rw [ite_eq_right hab]

theorem fourWay (a b c d : C) (w : K) :
    localWeight g a b c d w =
      if a = b then
        if b = c then
          if c = d then minusFour g w else g.zero
        else g.zero
      else g.zero := by
  unfold localWeight
  by_cases h : b = d
  · subst d
    rw [repeated]
    dsimp only
    unfold assign
    by_cases f : a = b
    · rw [ite_eq_left f, ite_eq_left f]
      by_cases k : b = c
      · rw [ite_eq_left k, ite_eq_left k.symm, ite_eq_left k.symm]
        rfl
      · rw [ite_eq_right k, ite_eq_right (Ne.symm k), g.zeroAdd]
    · rw [ite_eq_right f, ite_eq_right f, g.zeroAdd]
  · rw [distinct g b d h]
    dsimp only
    rw [assignZero, assignZero, g.addZero]
    by_cases f : a = b
    · rw [ite_eq_left f]
      by_cases k : b = c
      · rw [ite_eq_left k, ite_eq_right (fun e => h (k.trans e))]
      · rw [ite_eq_right k]
    · rw [ite_eq_right f]

#print axioms singleton
#print axioms distinct
#print axioms repeated
#print axioms fourWay
end Tagged
