/- Read a common three-component state through A=(i), B=(i,j),
   C=(j,k), D=(k). Each edge becomes an ordinary equality wire. -/
namespace Wires

structure SumOps (K : Type) where
  zero : K
  add : K → K → K
  zeroAdd : ∀ x, add zero x = x
  addZero : ∀ x, add x zero = x

variable {K : Type} (g : SumOps K)

def sum (f : Nat → K) : Nat → K
  | 0 => g.zero
  | n+1 => g.add (sum f n) (f n)

def gated (a : Nat) (f : Nat → K) (i : Nat) : K :=
  if i = a then f i else g.zero

theorem absent (f : Nat → K) (a n : Nat) (hn : n ≤ a) :
    sum g (gated g a f) n = g.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < a := Nat.lt_of_succ_le hn
    rw [sum, ih (Nat.le_of_lt h), g.zeroAdd, gated, ite_eq_right (Nat.ne_of_lt h)]

theorem unique (f : Nat → K) (a n : Nat) (hn : a < n) :
    sum g (gated g a f) n = f a := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero a hn)
  | succ n ih =>
    rw [sum]
    cases Nat.lt_or_ge a n with
    | inl h =>
      rw [ih h, gated, ite_eq_right (Nat.ne_of_gt h), g.addZero]
    | inr h =>
      have k := Nat.le_antisymm (Nat.le_of_lt_succ hn) h
      subst a
      rw [absent g f n n (Nat.le_refl n), gated, ite_eq_left rfl, g.zeroAdd]

/-- Sum over all common states. The six gates are the six physical legs. -/
def project (q a b c d e f : Nat) (w : K) : K :=
  sum g (gated g a fun i =>
    if i = b then
      sum g (gated g c fun j =>
        if j = d then
          sum g (gated g e fun k => if k = f then w else g.zero) q
        else g.zero) q
    else g.zero) q

theorem path (q a b c d e f : Nat) (ha : a < q) (hc : c < q) (he : e < q) (w : K) :
    project g q a b c d e f w =
      (if a = b then (if c = d then (if e = f then w else g.zero) else g.zero) else g.zero) := by
  unfold project
  rw [unique g _ a q ha, unique g _ c q hc, unique g _ e q he]

#print axioms absent
#print axioms unique
#print axioms path
end Wires
