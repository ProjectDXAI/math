/- A triangle is the coefficient array of 2 by 2 matrix multiplication.
   Each of the four triples in a four-vertex clique supplies one such
   triangle. Every unordered edge occurs twice. -/
namespace Triangles

inductive Cell where
  | aa | ab | ba | bb
open Cell

def pick (p : Cell) (w x y z : Int) : Int :=
  match p with
  | aa => w
  | ab => x
  | ba => y
  | bb => z

def row : Cell → Bool
  | aa | ab => false
  | ba | bb => true

def col : Cell → Bool
  | aa | ba => false
  | ab | bb => true

def demand (a b c : Cell) : Int :=
  if row a == row c && col a == row b && col b == col c then 1 else 0

/-- The seven products are written as a coefficient identity.
    At the output leg use the row of the first and column of the second. -/
def supply (a b c : Cell) : Int :=
  pick a 1 0 0 1 * pick b 1 0 0 1 * pick c 1 0 0 1 +
  pick a 0 0 1 1 * pick b 1 0 0 0 * pick c 0 0 1 (-1) +
  pick a 1 0 0 0 * pick b 0 1 0 (-1) * pick c 0 1 0 1 +
  pick a 0 0 0 1 * pick b (-1) 0 1 0 * pick c 1 0 1 0 +
  pick a 1 1 0 0 * pick b 0 0 0 1 * pick c (-1) 1 0 0 +
  pick a (-1) 0 1 0 * pick b 1 1 0 0 * pick c 0 0 0 1 +
  pick a 0 1 0 (-1) * pick b 0 0 1 1 * pick c 1 0 0 0

theorem reconstruct (a b c : Cell) : supply a b c = demand a b c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem alphabet : 7^16 < 2^45 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

#print axioms reconstruct
#print axioms alphabet
end Triangles
