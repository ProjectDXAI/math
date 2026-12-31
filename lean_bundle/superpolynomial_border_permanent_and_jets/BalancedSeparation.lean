/- Each node has a fixed N-vector of coefficients. A one-step equation
   pulls a linear functional back to strictly smaller children of at least
   half the size. We merge *all* paths with the same terminal set.
   No choice of a witness for an infinite family is needed. -/
namespace Separation

structure Rules (K : Type) where
  zero : K
  add : K → K → K
  mul : K → K → K
  left : ∀ a, add zero a = a
  right : ∀ a, add a zero = a
  zeroMul : ∀ a, mul zero a = zero
  distr : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  shuffle : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)

abbrev Vec (K : Type) := Nat → K
variable {K I X : Type} (r : Rules K) (N d : Nat)

def total (f : Nat → K) : Nat → K
  | 0 => r.zero
  | n+1 => r.add (total f n) (f n)

def dot (u v : Vec K) := total r (fun j => r.mul (u j) (v j)) N

private theorem split (f g h : Nat → K) (e : ∀ j, h j = r.add (f j) (g j)) (n : Nat) :
    total r h n = r.add (total r f n) (total r g n) := by
  induction n with
  | zero => exact (r.left _).symm
  | succ n ih =>
    change r.add (total r h n) (h n) =
      r.add (r.add (total r f n) (f n)) (r.add (total r g n) (g n))
    rw [ih, e, r.shuffle]

private theorem zeros (f : Nat → K) (h : ∀ j, f j = r.zero) (n : Nat) :
    total r f n = r.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, h, r.left]

private theorem focus (f : Nat → K) (k : Nat) (h : ∀ j, j ≠ k → f j = r.zero)
    (n : Nat) (hn : k < n) : total r f n = f k := by
  have before (m : Nat) (hm : m ≤ k) : total r f m = r.zero := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have e := Nat.lt_of_succ_le hm
      rw [total, ih (Nat.le_of_lt e), h m (Nat.ne_of_lt e), r.right]
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hn)
  | succ n ih =>
    rw [total]
    cases Nat.lt_or_ge k n with
    | inl e => rw [ih e, h n (Nat.ne_of_gt e), r.right]
    | inr e =>
      have a := Nat.le_antisymm e (Nat.le_of_lt_succ hn)
      rw [before n e, r.left, a]

/-- I indexes subsets. The two relations on inputs mean agreement on the
    set and off the set. The branch index includes the choice of sibling. -/
structure Recurrence (K I X : Type) (r : Rules K) (N d : Nat) where
  size : I → Nat
  state : I → X → Vec K
  inside : I → X → X → Prop
  outside : I → X → X → Prop
  stateLocal : ∀ i x y, inside i x y → ∀ j, state i x j = state i y j
  slots : Nat
  slot : Nat → I
  index : I → Nat
  below : ∀ i, index i < slots
  back : ∀ i, slot (index i) = i
  branches : I → Nat
  child : I → Nat → I
  pull : I → Nat → X → Vec K → Vec K
  smaller : ∀ i a, a < branches i → size (child i a) < size i
  heavy : ∀ i a, a < branches i → size i ≤ size (child i a) + size (child i a)
  nested : ∀ i a, a < branches i → ∀ x y, outside (child i a) x y → outside i x y
  pullLocal : ∀ i a, a < branches i → ∀ x y, outside (child i a) x y →
    ∀ u v, (∀ j, u j = v j) → ∀ j, pull i a x u j = pull i a y v j
  step : ∀ i, 2*d < 3*size i → ∀ x u, dot r N u (state i x) =
    total r (fun a => dot r N (pull i a x u) (state (child i a) x)) (branches i)

variable (P : Recurrence K I X r N d) (i : I) (input : X → X) (w : X → Vec K)

/-- One functional per enumerated set, zero outside the balanced range.
    Even an incoming weight depending on the input is allowed. If it is
    constant then the new functional uses only the complementary input. -/
def Represents (f : X → K) : Prop :=
  ∃ C : Nat → X → Vec K,
    (∀ a x j, ¬ (d < 3*P.size (P.slot a) ∧ 3*P.size (P.slot a) ≤ 2*d) →
      C a x j = r.zero) ∧
    (∀ a x y, P.outside (P.slot a) (input x) (input y) →
      (P.outside i (input x) (input y) → ∀ j, w x j = w y j) →
      ∀ j, C a x j = C a y j) ∧
    (∀ x, f x = total r (fun a => dot r N (C a x) (P.state (P.slot a) (input x))) P.slots)

def Expanded := Represents r N d P i input w (fun x => dot r N (w x) (P.state i (input x)))

private theorem empty : Represents r N d P i input w (fun _ => r.zero) := by
  refine ⟨fun _ _ _ => r.zero, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, ?_⟩
  intro x
  exact (zeros r _ (fun _ => zeros r _ (fun _ => r.zeroMul _) _) _).symm

private theorem merge (f g : X → K)
    (hf : Represents r N d P i input w f) (hg : Represents r N d P i input w g) :
    Represents r N d P i input w (fun x => r.add (f x) (g x)) := by
  obtain ⟨A, a0, al, ae⟩ := hf
  obtain ⟨B, b0, bl, be⟩ := hg
  refine ⟨fun u x j => r.add (A u x j) (B u x j), ?_, ?_, ?_⟩
  · intro u x j h
    dsimp only
    rw [a0 u x j h, b0 u x j h, r.left]
  · intro u x y h k j
    dsimp only
    rw [al u x y h k j, bl u x y h k j]
  · intro x
    dsimp only
    rw [ae, be]
    apply Eq.symm
    apply split
    intro a
    apply split
    intro j
    exact r.distr _ _ _

private theorem stop (lo : d < 3*P.size i) (hi : 3*P.size i ≤ 2*d) :
    Expanded r N d P i input w := by
  let C := fun a x => if a = P.index i then w x else fun _ => r.zero
  refine ⟨C, ?_, ?_, ?_⟩
  · intro a x j h
    have mismatch : a ≠ P.index i := by
      intro e
      rw [e, P.back] at h
      exact h ⟨lo,hi⟩
    unfold C
    rw [ite_eq_right mismatch]
  · intro a x y h k j
    unfold C
    by_cases e : a = P.index i
    · rw [e, P.back] at h
      rw [ite_eq_left e, ite_eq_left e, k h j]
    · rw [ite_eq_right e, ite_eq_right e]
  · intro x
    let f := fun a => dot r N (C a x) (P.state (P.slot a) (input x))
    have one (a : Nat) (h : a ≠ P.index i) : f a = r.zero := by
      apply zeros
      intro j
      change r.mul (C a x j) _ = _
      unfold C
      rw [ite_eq_right h, r.zeroMul]
    change _ = total r f P.slots
    rw [focus r f (P.index i) one _ (P.below i)]
    unfold f
    rw [P.back]
    unfold C
    rw [ite_eq_left rfl]

-- The larger of two child sets cannot jump below the middle band.
theorem heavySize (s u : Nat) (hi : 2*d < 3*s) (hu : s ≤ u + u) : d < 3*u := by
  have h := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left 3 hu)
  rw [Nat.mul_add, ← Nat.two_mul] at h
  apply Nat.lt_of_not_le
  intro bad
  exact Nat.not_le_of_gt h (Nat.mul_le_mul_left 2 bad)

private theorem liftChild (a : Nat) (ha : a < P.branches i)
    (h : Expanded r N d P (P.child i a) input
      (fun x => P.pull i a (input x) (w x))) :
    Represents r N d P i input w
      (fun x => dot r N (P.pull i a (input x) (w x)) (P.state (P.child i a) (input x))) := by
  obtain ⟨C, h0, hl, he⟩ := h
  refine ⟨C,h0,?_,he⟩
  intro b x y off same
  apply hl b x y off
  intro sub
  exact P.pullLocal i a ha _ _ sub _ _ (same (P.nested i a ha _ _ sub))

theorem cut (input : X → X) (problem : Recurrence K I X r N d)
    (i : I) (w : X → Vec K) (large : d < 3 * problem.size i) :
    Expanded r N d problem i input w := by
  have descend (fuel : Nat) (i : I) (w : X → Vec K)
      (hf : problem.size i < fuel) (lo : d < 3 * problem.size i) :
      Expanded r N d problem i input w := by
    induction fuel generalizing i w with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ fuel ih =>
      cases Nat.lt_or_ge (2*d) (3*problem.size i) with
      | inr hi => exact stop r N d problem i input w lo hi
      | inl hi =>
        let term := fun x a =>
          dot r N (problem.pull i a (input x) (w x)) (problem.state (problem.child i a) (input x))
        have partialSum (b : Nat) (hb : b ≤ problem.branches i) :
            Represents r N d problem i input w (fun x => total r (term x) b) := by
          induction b with
          | zero => exact empty r N d problem i input w
          | succ b prior =>
            have h := Nat.lt_of_succ_le hb
            have hsmall := Nat.lt_of_lt_of_le (problem.smaller i b h) (Nat.le_of_lt_succ hf)
            have hlo := heavySize d _ _ hi (problem.heavy i b h)
            exact merge r N d problem i input w _ _ (prior (Nat.le_of_lt h))
              (liftChild r N d problem i input w b h (ih _ _ hsmall hlo))
        obtain ⟨C,h0,hl,he⟩ := partialSum _ (Nat.le_refl _)
        refine ⟨C,h0,hl,?_⟩
        intro x
        exact (problem.step i hi (input x) (w x)).trans (he x)
  exact descend _ i w (Nat.lt_succ_self _) large

-- Reuse the same induction for immediate scalar exits. Give every terminal
-- weight 161 and each live vector node of cardinality s weight 161+s.
-- The abstract band parameter is 322, independently of the actual order.
theorem live (s : Nat) (a : 81 ≤ s) (b : s ≤ 161) :
    2*322 < 3*(161+s) ∧ 161+s ≤ 161+161 := by
  have lo := Nat.mul_le_mul_left 3 (Nat.add_le_add_left a 161)
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) lo,
    Nat.add_le_add_left b _⟩

theorem exits : 322 < 3*161 ∧ 3*161 ≤ 2*322 :=
  ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl), Nat.le_of_ble_eq_true rfl⟩

#print axioms heavySize
#print axioms cut
#print axioms live
#print axioms exits
end Separation
