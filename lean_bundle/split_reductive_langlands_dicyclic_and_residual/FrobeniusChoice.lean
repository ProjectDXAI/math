/- Finite choice of a common Frobenius conjugation exponent.
   For each edge two four-frequency sums can each vanish at most
   three times. Each of two reciprocal pairs can vanish once or
   meet either of two specified nonzero values at most twice each.
   A zero-count premise is expressed by forbidden increasing
   subsequences, so no list cardinality library is required. -/
set_option autoImplicit false
namespace FrobeniusChoice

abbrev Flag := Nat → Bool

def count (p : Flag) : Nat → Nat
  | 0 => 0
  | n+1 => bif p n then (count p n)+1 else count p n

def hits (p : Flag) : Nat → Nat → Prop
  | 0,_ => True
  | k+1,n => ∃ j, j < n ∧ p j = true ∧ hits p k j

theorem witnesses (p : Flag) (n k : Nat) (h : k ≤ count p n) : hits p k n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact True.intro
    | succ k => exact False.elim (Nat.not_succ_le_zero k h)
  | succ n ih =>
    cases k with
    | zero => exact True.intro
    | succ k =>
      unfold count at h
      cases e : p n with
      | true =>
        rw [e] at h
        exact ⟨n,Nat.lt_succ_self n,e,ih k (Nat.le_of_succ_le_succ h)⟩
      | false =>
        rw [e] at h
        have g := ih (k+1) h
        unfold hits at g
        obtain ⟨j,lt,u,v⟩ := g
        exact ⟨j,Nat.lt_succ_of_lt lt,u,v⟩

theorem upper (p : Flag) (n k : Nat) (h : ¬hits p (k+1) n) :
    count p n ≤ k := by
  apply Nat.le_of_not_lt
  intro lt
  exact h (witnesses p n (k+1) lt)

def combine (p q : Flag) : Flag := fun i => p i || q i

theorem union (p q : Flag) (n : Nat) :
    count (combine p q) n ≤ count p n + count q n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [count,count,count]
    unfold combine
    cases e : p n <;> cases f : q n
    · exact ih
    · exact Nat.succ_le_succ ih
    · change (count (combine p q) n)+1 ≤ (count p n)+1 + count q n
      rw [Nat.succ_add]
      exact Nat.succ_le_succ ih
    · change (count (combine p q) n)+1 ≤ (count p n)+1 + (count q n + 1)
      rw [Nat.succ_add]
      exact Nat.le.step (Nat.succ_le_succ ih)

theorem bound (p q : Flag) (n a b : Nat) (x : count p n ≤ a) (y : count q n ≤ b) :
    count (combine p q) n ≤ a+b :=
  Nat.le_trans (union p q n) (Nat.add_le_add x y)

theorem free_index (p : Flag) (n : Nat) (h : count p n < n) :
    ∃ i, i < n ∧ p i = false := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih =>
    cases e : p n with
    | false => exact ⟨n,Nat.lt_succ_self n,e⟩
    | true =>
      rw [count,e] at h
      obtain ⟨i,l,v⟩ := ih (Nat.le_of_succ_le_succ h)
      exact ⟨i,Nat.lt_succ_of_lt l,v⟩

structure Recip where
  zero : Flag
  pos : Flag
  neg : Flag
  noTwo : ¬hits zero 2 65
  noTriplePos : ¬hits pos 3 65
  noTripleNeg : ¬hits neg 3 65

def critical (x : Recip) : Flag := combine x.zero (combine x.pos x.neg)

theorem five (x : Recip) : count (critical x) 65 ≤ 5 :=
  bound _ _ _ 1 4 (upper _ _ 1 x.noTwo)
    (bound _ _ _ 2 2 (upper _ _ 2 x.noTriplePos) (upper _ _ 2 x.noTripleNeg))

structure Edge where
  sum : Flag
  diff : Flag
  x : Recip
  y : Recip
  noFourSum : ¬hits sum 4 65
  noFourDiff : ¬hits diff 4 65

def fails (e : Edge) : Flag :=
  combine (combine e.sum e.diff) (combine (critical e.x) (critical e.y))

theorem sixteen (e : Edge) : count (fails e) 65 ≤ 16 :=
  bound _ _ _ 6 10
    (bound _ _ _ 3 3 (upper _ _ 3 e.noFourSum) (upper _ _ 3 e.noFourDiff))
    (bound _ _ _ 5 5 (five e.x) (five e.y))

theorem clear (p q : Flag) (i : Nat) (h : combine p q i = false) :
    p i = false ∧ q i = false := by
  unfold combine at h
  cases x : p i <;> cases y : q i
  · exact ⟨rfl,rfl⟩
  all_goals rw [x,y] at h
  all_goals cases h

theorem simultaneous (a b c d : Edge) :
    ∃ i, i < 65 ∧ fails a i = false ∧ fails b i = false ∧
      fails c i = false ∧ fails d i = false := by
  have u := bound _ _ 65 16 16 (sixteen a) (sixteen b)
  have v := bound _ _ 65 16 16 (sixteen c) (sixteen d)
  have w := bound _ _ 65 32 32 u v
  obtain ⟨i,h,ok⟩ := free_index _ 65 (Nat.succ_le_succ w)
  have xy := clear _ _ i ok
  have ab := clear _ _ i xy.1
  have cd := clear _ _ i xy.2
  exact ⟨i,h,ab.1,ab.2,cd.1,cd.2⟩
end FrobeniusChoice
