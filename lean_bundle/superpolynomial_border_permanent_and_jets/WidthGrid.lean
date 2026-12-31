/- Integer verification of the Gaussian Riemann sum in PORTS.md.
   term j i is scaled by a common multiple of 512^i i! (2i+1).
   Even and odd parts are summed separately. Natural subtraction clamps
   the Taylor integral at zero, which is still a valid lower bound. -/
namespace WidthGrid

def fac : Nat → Nat
  | 0 => 1
  | n+1 => fac n * (n+1)

def expSum : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * expSum n + 8^(n+1)

def den : Nat := 512^31 * fac 31 * fac 63

def term (j i : Nat) : Nat := j^(2*i) * (den / (512^i * fac i * (2*i+1)))

def part (j b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => part j b n + term j (2*n+b)

def scale : Nat := 100000000

def cdf (j : Nat) : Nat :=
  50000000 + (scale * 997 * j * (part j 0 16 - part j 1 16)) / (2500 * 16 * den)

def boxes : Nat → Nat
  | 0 => 0
  | j+1 => boxes j + (scale^110 - (cdf j)^110)

theorem gaussianLower : 997^2 * 44 < 2500^2 * 7 :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

theorem expLower : 2900 * fac 22 < expSum 22 :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

theorem tail : 110*41*1000 < 100*2900*16 :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

theorem last : cdf 63 = 99978052 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem grid : 100 * boxes 64 < 261 * 16 * scale^110 :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

theorem width : 4*22*2611^2*10^2 < 93^2*7*1000^2 :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

#print axioms gaussianLower
#print axioms expLower
#print axioms tail
#print axioms last
#print axioms grid
#print axioms width
end WidthGrid
