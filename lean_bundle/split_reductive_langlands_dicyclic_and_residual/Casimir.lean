/- The counting step in adjoint recognition. All Casimir eigenvalues
   have a common denominator d. The representation-theoretic inputs
   are made explicit, including coverage of short simple roots. -/
set_option autoImplicit false
namespace AdjointCount

variable {C F R : Type}

-- A root has a unique owner because its weight multiplicity is one.
-- The constituent containing the highest long root of a factor owns
-- every simple root of that factor.
structure Support (C F R : Type) where
  owner : R → C
  factor : R → F
  simple : R → Prop
  top : F → R
  raised : ∀ c, ∃ r, simple r ∧ owner r = c
  strings : ∀ r, simple r → owner r = owner (top (factor r))

theorem contains_top (S : Support C F R) (c : C) :
    ∃ j, S.owner (S.top j) = c := by
  obtain ⟨r,h,e⟩ := S.raised c
  exact ⟨S.factor r,(S.strings r h).symm.trans e⟩

-- Each occurrence of a constituent is weighted by its nonzero
-- zero-weight dimension. A repeated occurrence is allowed in the sum.
def weighted (dim value : C → Nat) : List C → Nat
  | [] => 0
  | c :: cs => value c * dim c + weighted dim value cs

theorem lower_total (dim value : C → Nat) (d : Nat) (lower : ∀ c, d ≤ value c)
    (cs : List C) :
    weighted dim (fun _ => d) cs ≤ weighted dim value cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih => exact Nat.add_le_add (Nat.mul_le_mul_right _ (lower c)) ih

theorem strict_total (dim value : C → Nat) (d : Nat) (lower : ∀ c, d ≤ value c)
    (pos : ∀ c, 0 < dim c) {c : C} {cs : List C} (present : c ∈ cs)
    (gap : d < value c) :
    weighted dim (fun _ => d) cs < weighted dim value cs := by
  induction present with
  | head tail =>
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right gap (pos c))
      (lower_total dim value d lower tail)
  | @tail a rest _ ih =>
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (dim a) (lower a)) ih

-- Dominance gives the lower bound at a highest-root weight. The
-- Freudenthal zero-weight trace equality is supplied as an input.
theorem casimir_forced (S : Support C F R) (dim value : C → Nat)
    (d : Nat) (pos : ∀ c, 0 < dim c)
    (dominance : ∀ j, d ≤ value (S.owner (S.top j)))
    (cs : List C) (full : ∀ c, c ∈ cs)
    (traceEq : weighted dim value cs = weighted dim (fun _ => d) cs) (c : C) :
    value c = d := by
  have lo (u : C) : d ≤ value u := by
    obtain ⟨j,e⟩ := contains_top S u
    rw [← e]
    exact dominance j
  cases Nat.lt_or_eq_of_le (lo c) with
  | inr eq => exact eq.symm
  | inl gap =>
    have q := strict_total dim value d lo pos (full c) gap
    rw [traceEq] at q
    exact False.elim (Nat.lt_irrefl _ q)

-- Strict dominance is a contradiction. Consequently the list of
-- constituents is exactly indexed by the simple factors.
theorem match_factors (S : Support C F R) (dim value : C → Nat)
    (d : Nat) (pos : ∀ c, 0 < dim c)
    (dominance : ∀ j, d ≤ value (S.owner (S.top j)))
    (cs : List C) (full : ∀ c, c ∈ cs)
    (traceEq : weighted dim value cs = weighted dim (fun _ => d) cs)
    (highest : C → R) (top_inj : ∀ i j, S.top i = S.top j → i = j)
    (strict : ∀ j, highest (S.owner (S.top j)) = S.top j ∨
      d < value (S.owner (S.top j))) :
    (∀ c, ∃ j, highest c = S.top j ∧ S.owner (S.top j) = c) ∧
    (∀ i j, S.owner (S.top i) = S.owner (S.top j) → i = j) := by
  have normalized := casimir_forced S dim value d pos dominance cs full traceEq
  have eq (j : F) : highest (S.owner (S.top j)) = S.top j := by
    cases strict j with
    | inl h => exact h
    | inr h =>
      rw [normalized] at h
      exact False.elim (Nat.lt_irrefl _ h)
  constructor
  · intro c
    obtain ⟨j,h⟩ := contains_top S c
    exact ⟨j,(congrArg highest h).symm.trans (eq j),h⟩
  · intro i j e
    exact top_inj i j ((eq i).symm.trans ((congrArg highest e).trans (eq j)))

end AdjointCount
