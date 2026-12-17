/-
  Selected independent certificates for notes 02, 03, 04, 05.
  No external imports. The statements below are the formal scope.
-/
namespace FoldCertificates

theorem derivative_numerator (x : Int) :
    (4*x^3 - 56)*(4*(x^3+7)) - (x^4-56*x)*(12*x^2) =
    4*(x^6+140*x^3-392) := by grind

theorem unramified_fiber_identity (x : Int) :
    (x^4-56*x)^3 + 7*(4*(x^3+7))^3 = (x^6+140*x^3-392)^2 := by grind

theorem two_torsion_evaluation (z u : Int) :
    (z-u)*(z^2+u*z+u^2) - (z^3+7) = -(u^3+7) := by grind

theorem kernel_even_part (x z y w : Int) :
    (y-w)^2+(-y-w)^2 - 2*((x-z)*(x^2+x*z+z^2)+2*w^2) =
    2*((y^2-x^3-7)-(w^2-z^3-7)) := by grind

theorem kernel_trace_split (x z y w : Int) :
    (y-w)^2 - (2*w^2 - 2*y*w + (x-z)*(x^2+x*z+z^2)) =
    (y^2-x^3-7)-(w^2-z^3-7) := by grind

/-- Unconditional residual identities, without assuming integer cubic roots. -/
theorem coset_reciprocal_moments (x a b c : Int) :
    21 + a*(x-a)^2+b*(x-b)^2+c*(x-c)^2 =
        x^2*(a+b+c)-2*x*(a^2+b^2+c^2)+(a^3+b^3+c^3+21) ∧
    21*x + a^2*(x-a)*(x+2*a) + b^2*(x-b)*(x+2*b) + c^2*(x-c)*(x+2*c) =
        x^2*(a^2+b^2+c^2)+x*(a^3+b^3+c^3+21)-2*(a^4+b^4+c^4) ∧
    3*x^2 - ((x+2*a)^2+(x+2*b)^2+(x+2*c)^2) =
        -(4*x*(a+b+c)+4*(a^2+b^2+c^2)) := by
  refine ⟨by grind,by grind,by grind⟩

/-- First two regular coefficients of 1/(as) - 1/(as+bs²+cs³+...). -/
theorem pair_regular_expansion (a b c s : Int) :
    (b*a+(a*c-b^2)*s)*(a+b*s+c*s^2) - a^2*(b+c*s) =
    s^2*(2*a*b*c-b^3+s*(a*c^2-b^2*c)) := by grind

/-- Weights of the successive inverse-image layers. -/
def layer : Nat → Nat
  | 0 => 1
  | n+1 => 3*4^n

def cost (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cost h n + layer n * h n

def freePairs : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n+2 => freePairs n + layer n

def endpoint : Nat → Nat
  | 0 => 0
  | n+1 => freePairs n + layer n

theorem layer_mono (n : Nat) : layer n ≤ layer (n+1) := by
  cases n with
  | zero => decide
  | succ k => simp only [layer,Nat.pow_succ]; omega

theorem pair_cost (a b x y : Nat) (hab : a ≤ b) (h : 1 ≤ x+y) :
    a ≤ a*x+b*y := by
  calc
    a = a*1 := by simp
    _ ≤ a*(x+y) := Nat.mul_le_mul_left a h
    _ = a*x+a*y := Nat.mul_add a x y
    _ ≤ a*x+b*y := Nat.add_le_add_left (Nat.mul_le_mul_right y hab) _

theorem free_pairs_bound (h : Nat → Nat) (cover : ∀ i, 1 ≤ h i + h (i+1)) :
    ∀ n, freePairs n ≤ cost h n
  | 0 => by simp [freePairs,cost]
  | 1 => by simp [freePairs]
  | n+2 => by
    have ih := free_pairs_bound h cover n
    have hp := pair_cost _ _ _ _ (layer_mono n) (cover n)
    simp only [freePairs,cost]
    omega

theorem endpoint_bound (n : Nat) (h : Nat → Nat) (cover : ∀ i, 1 ≤ h i + h (i+1))
    (last : 1 ≤ h n) : endpoint (n+1) ≤ cost h (n+1) := by
  have hp := free_pairs_bound h cover n
  have ht := Nat.mul_le_mul_left (layer n) last
  simp only [Nat.mul_one] at ht
  simp only [endpoint,cost]
  omega

theorem logarithmic_bound (n : Nat) (h : Nat → Nat) (cover : ∀ i, 1 ≤ h i + h (i+1))
    (last : 2 ≤ h n) : endpoint (n+1) + layer n ≤ cost h (n+1) := by
  have hp := free_pairs_bound h cover n
  have ht := Nat.mul_le_mul_left (layer n) last
  simp only [endpoint,cost]
  omega

theorem endpoint_rec (n : Nat) : endpoint (n+2) = endpoint n + 3*4^n := by
  cases n with
  | zero => decide
  | succ k => simp only [endpoint,freePairs,layer]

theorem endpoint_formula : ∀ n : Nat,
    5 * (endpoint n : Int) = (4:Int)^n - (-1:Int)^n
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    have ih := endpoint_formula n
    rw [endpoint_rec]
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.pow_succ]
    grind

def digitTail : Nat → Nat
  | 0 => 0
  | n+1 => digitTail n + 2*4^n

theorem signed_digit_dominance (n : Nat) : digitTail n < 4^n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [digitTail,Nat.pow_succ]
    omega

theorem nonlinear_label_gap (m : Nat) :
    2*4^m + 4*(m+1) - 3 < 4*4^m := by
  suffices h : 4*m+1 < 2*4^m by omega
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem signed_label_gap (m : Nat) :
    9*m+2 < 5*4^m := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem small_degrees :
    endpoint 3 = 13 ∧ endpoint 4 = 51 ∧
    endpoint 3 + layer 2 = 25 ∧ endpoint 4 + layer 3 = 99 ∧
    2*4^2+4*3-3 = (41:Nat) ∧ 2*4^3+4*4-3 = (141:Nat) := by decide

#print axioms derivative_numerator
#print axioms unramified_fiber_identity
#print axioms two_torsion_evaluation
#print axioms kernel_even_part
#print axioms kernel_trace_split
#print axioms coset_reciprocal_moments
#print axioms pair_regular_expansion
#print axioms layer_mono
#print axioms pair_cost
#print axioms free_pairs_bound
#print axioms endpoint_bound
#print axioms logarithmic_bound
#print axioms endpoint_rec
#print axioms endpoint_formula
#print axioms signed_digit_dominance
#print axioms nonlinear_label_gap
#print axioms signed_label_gap
#print axioms small_degrees

end FoldCertificates
