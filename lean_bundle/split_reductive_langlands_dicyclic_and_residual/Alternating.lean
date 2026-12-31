/- Dicyclic obstruction to a global orthogonal pairing.
   On a primitive sextic eigenspace U of a, b² acts by −1.
   The restricted pairing (x,y) ↦ K(x,by) must be alternating. -/
set_option autoImplicit false
namespace DicyclicForm

variable {K V I : Type}

def twisted (B : V → V → K) (b : V → V) (u : I → V) : I → I → K :=
  fun i j => B (u i) (b (u j))

theorem skew (B : V → V → K) (b : V → V) (u : I → V)
    (neg : V → V) (minus : K → K)
    (symm : ∀ x y, B x y = B y x)
    (inv : ∀ x y, B (b x) (b y) = B x y)
    (linear : ∀ x y, B (neg x) y = minus (B x y))
    (sq : ∀ i, b (b (u i)) = neg (u i)) :
    ∀ i j, twisted B b u j i = minus (twisted B b u i j) := by
  intro i j
  calc
    _ = B (b (u i)) (u j) := symm _ _
    _ = B (b (b (u i))) (b (u j)) := (inv _ _).symm
    _ = _ := by rw [sq,linear]; rfl

-- The two elementary determinant identities are explicit hypotheses
-- so this proof can use any determinant implementation.
def signPow (neg : K → K) (x : K) : Nat → K
  | 0 => x
  | n+1 => neg (signPow neg x n)

theorem odd_sign (neg : K → K) (twice : ∀ x, neg (neg x) = x)
    (x : K) (n : Nat) : signPow neg x (n+n+1) = neg x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_add]
    change neg (neg (signPow neg x (n+n+1))) = neg x
    rw [twice,ih]

structure Determinant (I K : Type) where
  zero : K
  minus : K → K
  twice : ∀ x, minus (minus x) = x
  char : ∀ x, x = minus x → x = zero
  dim : Nat
  det : (I → I → K) → K
  same : ∀ M N, (∀ i j, M i j = N i j) → det M = det N
  transpose : ∀ M, det (fun i j => M j i) = det M
  negative : ∀ M, det (fun i j => minus (M i j)) = signPow minus (det M) dim

theorem odd_skew_singular (D : Determinant I K) (M : I → I → K)
    (alt : ∀ i j, M j i = D.minus (M i j))
    (n : Nat) (odd : D.dim = n+n+1) : D.det M = D.zero := by
  apply D.char
  calc
    _ = D.det (fun i j => M j i) := (D.transpose M).symm
    _ = D.det (fun i j => D.minus (M i j)) := D.same _ _ alt
    _ = signPow D.minus (D.det M) D.dim := D.negative M
    _ = _ := by rw [odd,odd_sign D.minus D.twice]

-- Nondegeneracy of the full pairing gives a perfect pairing of the
-- mutually inverse, diagonalizable eigenspaces. b identifies them.
theorem no_perfect_twist (D : Determinant I K) (b neg : V → V) (u : I → V)
    (sq : ∀ i, b (b (u i)) = neg (u i)) (n : Nat) (odd : D.dim = n+n+1) :
    ¬ ∃ B : V → V → K,
       (∀ x y, B x y = B y x) ∧ (∀ x y, B (b x) (b y) = B x y) ∧
       (∀ x y, B (neg x) y = D.minus (B x y)) ∧
       D.det (twisted B b u) ≠ D.zero := by
  rintro ⟨B,p,q,l,h⟩
  exact h (odd_skew_singular D _ (skew B b u neg D.minus p q l sq) n odd)

-- Count primitive weights directly in the Euclidean D4 subsystem.
-- Signs of half roots use doubled numerators modulo twelve.
def hit (n : Nat) : Nat :=
  match Nat.beq (n%12) 2 with | true => 1 | false => 0

def edge (a b : Nat) :=
  hit (2*a+2*b) + hit (2*a+12-2*b) + hit (12-2*a+2*b) + hit (24-2*a-2*b)

def d4 (a b c d : Nat) :=
  edge a b + edge a c + edge a d + edge b c + edge b d + edge c d

def v (a : Nat) := hit (2*a) + hit (12-2*a)

def halves (a b c : Nat) :=
  hit (a+b+c) + hit (a+b+12-c) + hit (a+12-b+c) + hit (a+24-b-c) +
  hit (12-a+b+c) + hit (24-a+b-c) + hit (24-a-b+c) + hit (36-a-b-c)

-- Last coordinate zero. Each triple of signs has one extension
-- of each half-spin parity.
def outside (a b c : Nat) := v a + v b + v c + v 0 + 2 * halves a b c

theorem restriction_counts :
    d4 3 2 1 0 = 5 ∧ outside 3 2 1 = 3 ∧
    d4 3 1 0 0 = 4 ∧ outside 3 1 0 = 5 := ⟨rfl,rfl,rfl,rfl⟩

def eCount (m : Nat) := d4 3 2 1 0 + m * outside 3 2 1

theorem exceptional_odd :
    d4 3 1 0 0 + outside 3 1 0 = 4+4+1 ∧
    eCount 2 = 5+5+1 ∧ eCount 4 = 8+8+1 ∧ eCount 8 = 14+14+1 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem classical_odd (k : Nat) :
    d4 3 2 1 0 + k + k = (2+k)+(2+k)+1 := by
  rw [restriction_counts.1]
  induction k with
  | zero => rfl
  | succ k ih =>
    change (5+k).succ + k.succ = (2+k).succ+(2+k).succ+1
    rw [Nat.succ_add (5+k) k.succ, Nat.succ_add (2+k) (2+k).succ]
    exact congrArg Nat.succ (congrArg Nat.succ ih)

end DicyclicForm
