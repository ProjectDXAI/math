/-!
Paper XV (Leaf 3 of 4): Zero-Root Global Wronskian Linearization over Any
Differential Commutative Ring, Square/Shifted-Power Divisibility, and Uniqueness.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
<= 250 active LOC, literal empty axiom footprint `[]`.
-/

namespace PaperXV.WronskianLattes

/-- Abstract commutative unital ring equipped with a derivation `D`.
    Instantiates directly to `F_p[X]`, `F_p[E_7]`, `F_p[[t]]`, and `Z[X]`. -/
structure DiffCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  D : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  D_add : ∀ a b, D (add a b) = add (D a) (D b)
  D_mul : ∀ a b, D (mul a b) = add (mul (D a) b) (mul a (D b))
  D_one : D one = zero

namespace DiffCommRing

variable {R : Type} (C : DiffCommRing R)

def sub (a b : R) : R := C.add a (C.neg b)

def natMul : Nat → R → R
  | 0, _ => C.zero
  | n + 1, x => C.add (natMul n x) x

def pow (x : R) : Nat → R
  | 0 => C.one
  | n + 1 => C.mul (pow x n) x

private theorem zero_add (a : R) : C.add C.zero a = a := by rw [C.add_comm, C.add_zero]
private theorem neg_add (a : R) : C.add (C.neg a) a = C.zero := by rw [C.add_comm, C.add_neg]
private theorem one_mul (a : R) : C.mul C.one a = a := by rw [C.mul_comm, C.mul_one]
private theorem right_distrib (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
private theorem add_left_cancel {a b c : R} (h : C.add c a = C.add c b) : a = b := by
  have h1 := congrArg (C.add (C.neg c)) h
  rw [← C.add_assoc, ← C.add_assoc, C.neg_add, C.zero_add, C.zero_add] at h1; exact h1
private theorem mul_zero (a : R) : C.mul a C.zero = C.zero :=
  C.add_left_cancel (c := C.mul a C.zero) (by rw [← C.left_distrib, C.add_zero, C.add_zero])
private theorem zero_mul (a : R) : C.mul C.zero a = C.zero := by rw [C.mul_comm, C.mul_zero]
private theorem neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) :=
  C.add_left_cancel (by rw [← C.right_distrib, C.add_neg, C.zero_mul, C.add_neg])
private theorem mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  rw [C.mul_comm, C.neg_mul, C.mul_comm]
private theorem neg_add_distrib (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) :=
  C.add_left_cancel (by
    rw [C.add_neg, C.add_assoc a b, ← C.add_assoc b (C.neg a), C.add_comm b (C.neg a),
        C.add_assoc (C.neg a) b, C.add_neg, C.add_zero, C.add_neg])
private theorem neg_neg (a : R) : C.neg (C.neg a) = a := C.add_left_cancel (by rw [C.add_neg, C.neg_add])
private theorem neg_zero : C.neg C.zero = C.zero := C.add_left_cancel (by rw [C.add_neg, C.add_zero])
private theorem sub_mul_left (a b c : R) : C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := by
  dsimp [sub]; rw [C.left_distrib, C.mul_neg]
private theorem sub_add_cancel_left (a b c : R) : C.sub (C.add a b) (C.add a c) = C.sub b c := by
  dsimp [sub]
  rw [C.neg_add_distrib, C.add_assoc a b, ← C.add_assoc b (C.neg a), C.add_comm b (C.neg a),
      C.add_assoc (C.neg a) b, ← C.add_assoc a (C.neg a), C.add_neg, C.zero_add]
private theorem natMul_mul_left (n : Nat) (a b : R) : C.mul a (C.natMul n b) = C.natMul n (C.mul a b) := by
  induction n with
  | zero => exact C.mul_zero a
  | succ _ ih => dsimp [natMul]; rw [C.left_distrib, ih]
private theorem natMul_mul_right (n : Nat) (a b : R) : C.mul (C.natMul n a) b = C.natMul n (C.mul a b) := by
  rw [C.mul_comm, C.natMul_mul_left, C.mul_comm]
private theorem natMul_add (n : Nat) (a b : R) : C.natMul n (C.add a b) = C.add (C.natMul n a) (C.natMul n b) := by
  induction n with
  | zero => dsimp [natMul]; rw [C.add_zero]
  | succ k ih =>
      dsimp [natMul]; rw [ih]
      rw [C.add_assoc (C.natMul k a) (C.natMul k b), ← C.add_assoc (C.natMul k b) a b,
          C.add_comm (C.natMul k b) a, C.add_assoc a (C.natMul k b) b, ← C.add_assoc (C.natMul k a) a]
private theorem D_pow (x : R) (s : Nat) :
    C.mul (C.D (C.pow x s)) x = C.natMul s (C.mul (C.pow x s) (C.D x)) := by
  induction s with
  | zero => dsimp [pow, natMul]; rw [C.D_one, C.zero_mul]
  | succ k ih =>
      dsimp [pow, natMul]
      rw [C.D_mul, C.right_distrib, C.mul_assoc (C.D (C.pow x k)) x x,
          ← C.mul_assoc (C.D (C.pow x k)) x x, ih, C.natMul_mul_right]
      have hc : C.mul (C.mul (C.pow x k) (C.D x)) x = C.mul (C.mul (C.pow x k) x) (C.D x) := by
        rw [C.mul_assoc, C.mul_comm (C.D x) x, ← C.mul_assoc]
      rw [hc]
private theorem D_sq (v : R) : C.D (C.mul v v) = C.natMul 2 (C.mul v (C.D v)) := by
  dsimp [natMul]; rw [C.D_mul, C.zero_add, C.mul_comm (C.D v) v]
private theorem pow_add_one_mul_D (z : R) (k : Nat) :
    C.D (C.pow z (k + 1)) = C.mul (C.pow z k) (C.natMul (k + 1) (C.D z)) := by
  induction k with
  | zero => dsimp [pow, natMul]; rw [C.one_mul, C.zero_add, C.one_mul]
  | succ j ih =>
      show C.D (C.mul (C.pow z (j + 1)) z) = C.mul (C.mul (C.pow z j) z) (C.natMul (j + 2) (C.D z))
      rw [C.D_mul, ih]
      have h1 : C.mul (C.mul (C.pow z j) (C.natMul (j + 1) (C.D z))) z =
                C.mul (C.mul (C.pow z j) z) (C.natMul (j + 1) (C.D z)) := by
        rw [C.mul_assoc, C.mul_comm (C.natMul (j + 1) (C.D z)) z, ← C.mul_assoc]
      rw [h1]
      change C.add (C.mul (C.mul (C.pow z j) z) (C.natMul (j + 1) (C.D z)))
                   (C.mul (C.mul (C.pow z j) z) (C.D z)) =
             C.mul (C.mul (C.pow z j) z) (C.natMul (j + 2) (C.D z))
      rw [← C.left_distrib]; rfl
private theorem pow_add_law (z : R) (a b : Nat) : C.pow z (a + b) = C.mul (C.pow z a) (C.pow z b) := by
  induction b with
  | zero => dsimp [pow]; rw [C.mul_one]
  | succ _ ih => rw [← Nat.add_assoc]; dsimp [pow]; rw [ih, C.mul_assoc]

end DiffCommRing

/-- Theorem 1 (Zero-Root Global Wronskian Factorization Identity Over Any `DiffCommRing`). -/
theorem wronskian_global_factorization_identity
    {R : Type} (C : DiffCommRing R) (W v G : R) (s : Nat) :
    let F := C.add (C.pow W s) (C.mul (C.mul v v) G)
    C.sub (C.mul (C.D F) W) (C.natMul s (C.mul F (C.D W))) =
    C.mul v (C.add (C.natMul 2 (C.mul (C.D v) (C.mul W G)))
                   (C.mul v (C.sub (C.mul W (C.D G)) (C.natMul s (C.mul (C.D W) G))))) := by
  intro F; dsimp [F]
  rw [C.D_add, C.right_distrib, C.D_pow, C.right_distrib, C.natMul_add,
      C.sub_add_cancel_left, C.D_mul, C.D_sq, C.right_distrib]
  have ht1 : C.mul (C.mul (C.natMul 2 (C.mul v (C.D v))) G) W =
             C.mul v (C.natMul 2 (C.mul (C.D v) (C.mul W G))) := by
    rw [C.natMul_mul_right, C.natMul_mul_right, C.natMul_mul_left]
    apply congrArg (C.natMul 2)
    rw [C.mul_assoc v (C.D v) G, C.mul_assoc v (C.mul (C.D v) G) W, C.mul_assoc (C.D v) G W, C.mul_comm G W]
  have ht2 : C.mul (C.mul (C.mul v v) (C.D G)) W = C.mul v (C.mul v (C.mul W (C.D G))) := by
    rw [C.mul_assoc v v (C.D G), C.mul_assoc v (C.mul v (C.D G)) W, C.mul_assoc v (C.D G) W, C.mul_comm (C.D G) W]
  have ht3 : C.natMul s (C.mul (C.mul (C.mul v v) G) (C.D W)) = C.mul v (C.mul v (C.natMul s (C.mul (C.D W) G))) := by
    rw [C.natMul_mul_left, C.natMul_mul_left]
    apply congrArg (C.natMul s)
    rw [C.mul_assoc v v G, C.mul_assoc v (C.mul v G) (C.D W), C.mul_assoc v G (C.D W), C.mul_comm G (C.D W)]
  rw [ht1, ht2, ht3]; dsimp [DiffCommRing.sub]
  rw [C.add_assoc, C.left_distrib, C.left_distrib, C.left_distrib, C.mul_neg, C.mul_neg]

/-- Theorem 2 (Lattes Square-Denominator Cube Divisibility: `v = w^2 => w^3 | L_{F,s}(W)`). -/
theorem wronskian_square_denominator_cube_divisibility
    {R : Type} (C : DiffCommRing R) (W w G : R) (s : Nat) :
    let v := C.mul w w
    let F := C.add (C.pow W s) (C.mul (C.mul v v) G)
    C.sub (C.mul (C.D F) W) (C.natMul s (C.mul F (C.D W))) =
    C.mul (C.pow w 3)
      (C.add (C.natMul 4 (C.mul (C.D w) (C.mul W G)))
             (C.mul w (C.sub (C.mul W (C.D G)) (C.natMul s (C.mul (C.D W) G))))) := by
  intro v F
  have h1 := wronskian_global_factorization_identity C W v G s
  dsimp [v, F] at h1 ⊢; rw [h1, C.D_sq]
  have hw3 : C.pow w 3 = C.mul (C.mul w w) w := by dsimp [DiffCommRing.pow]; rw [C.one_mul]
  rw [hw3, C.left_distrib, C.left_distrib]
  have ht1 : C.mul (C.mul w w) (C.natMul 2 (C.mul (C.natMul 2 (C.mul w (C.D w))) (C.mul W G))) =
             C.mul (C.mul (C.mul w w) w) (C.natMul 4 (C.mul (C.D w) (C.mul W G))) := by
    rw [C.natMul_mul_right, C.natMul_mul_left, C.natMul_mul_left, C.natMul_mul_left]
    have h4 : ∀ x : R, C.natMul 2 (C.natMul 2 x) = C.natMul 4 x := by
      intro x; dsimp [DiffCommRing.natMul]; rw [C.zero_add, C.zero_add, ← C.add_assoc]
    rw [h4]; apply congrArg (C.natMul 4)
    rw [C.mul_assoc (C.mul w w) w (C.mul (C.D w) (C.mul W G)), C.mul_assoc w (C.D w) (C.mul W G)]
  have ht2 : ∀ X : R, C.mul (C.mul w w) (C.mul (C.mul w w) X) = C.mul (C.mul (C.mul w w) w) (C.mul w X) := by
    intro X; rw [C.mul_assoc (C.mul w w) w (C.mul w X), ← C.mul_assoc w w X]
  rw [ht1, ht2]

/-- Theorem 3 (Shifted High-Multiplicity Pole Divisibility: `v = z^{k+1} => z^{2k+1} | L_{F,s}(W)`). -/
theorem wronskian_shifted_power_divisibility
    {R : Type} (C : DiffCommRing R) (W z G : R) (k s : Nat) :
    let v := C.pow z (k + 1)
    let F := C.add (C.pow W s) (C.mul (C.mul v v) G)
    C.sub (C.mul (C.D F) W) (C.natMul s (C.mul F (C.D W))) =
    C.mul (C.pow z (k + k + 1))
      (C.add (C.natMul 2 (C.mul (C.natMul (k + 1) (C.D z)) (C.mul W G)))
             (C.mul z (C.sub (C.mul W (C.D G)) (C.natMul s (C.mul (C.D W) G))))) := by
  intro v F
  have h1 := wronskian_global_factorization_identity C W v G s
  dsimp [v, F] at h1 ⊢; rw [h1, C.pow_add_one_mul_D]
  have hpow1 : C.mul (C.pow z (k + 1)) (C.pow z k) = C.pow z (k + k + 1) := by
    rw [← C.pow_add_law z (k + 1) k]
    have heq : k + 1 + k = k + k + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
    rw [heq]
  have hpow2 : C.mul (C.pow z (k + 1)) (C.pow z (k + 1)) = C.mul (C.pow z (k + k + 1)) z := by
    rw [← C.pow_add_law z (k + 1) (k + 1)]
    have heq : k + 1 + (k + 1) = (k + k + 1) + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 (k + 1), ← Nat.add_assoc, ← Nat.add_assoc]
    rw [heq]; rfl
  rw [C.left_distrib, C.left_distrib]
  have ht1 : C.mul (C.pow z (k + 1)) (C.natMul 2 (C.mul (C.mul (C.pow z k) (C.natMul (k + 1) (C.D z))) (C.mul W G))) =
             C.mul (C.pow z (k + k + 1)) (C.natMul 2 (C.mul (C.natMul (k + 1) (C.D z)) (C.mul W G))) := by
    rw [C.natMul_mul_left (k + 1), C.natMul_mul_right (k + 1), C.natMul_mul_left 2,
        C.natMul_mul_left 2, C.natMul_mul_right (k + 1), C.natMul_mul_left (k + 1), C.natMul_mul_left (k + 1)]
    apply congrArg (C.natMul 2); apply congrArg (C.natMul (k + 1))
    rw [← C.mul_assoc (C.pow z (k + 1)), ← C.mul_assoc (C.pow z (k + 1)), hpow1, C.mul_assoc]
  have ht2 : ∀ X : R, C.mul (C.pow z (k + 1)) (C.mul (C.pow z (k + 1)) X) = C.mul (C.pow z (k + k + 1)) (C.mul z X) := by
    intro X; rw [← C.mul_assoc, hpow2, C.mul_assoc]
  rw [ht1, ht2]

/-- Theorem 4 (Global Wronskian Uniqueness Identity Over Any `DiffCommRing`). -/
theorem wronskian_uniqueness_identity
    {R : Type} (C : DiffCommRing R) (F W Wt : R) (s : Nat) :
    let LW  := C.sub (C.mul (C.D F) W)  (C.natMul s (C.mul F (C.D W)))
    let LWt := C.sub (C.mul (C.D F) Wt) (C.natMul s (C.mul F (C.D Wt)))
    C.natMul s (C.mul F (C.sub (C.mul (C.D W) Wt) (C.mul W (C.D Wt)))) =
    C.sub (C.mul W LWt) (C.mul Wt LW) := by
  intro LW LWt; dsimp [LW, LWt]; rw [C.sub_mul_left W, C.sub_mul_left Wt]
  have heq0 : C.mul W (C.mul (C.D F) Wt) = C.mul Wt (C.mul (C.D F) W) := by
    rw [← C.mul_assoc, C.mul_comm W (C.D F), C.mul_assoc, C.mul_comm W Wt,
        ← C.mul_assoc, C.mul_comm (C.D F) Wt, C.mul_assoc]
  rw [heq0]
  have hsub : ∀ A B C0 : R, C.sub (C.sub A B) (C.sub A C0) = C.sub C0 B := by
    intro A B C0; dsimp [DiffCommRing.sub]
    rw [C.neg_add_distrib, C.neg_neg, C.add_assoc A (C.neg B), ← C.add_assoc (C.neg B) (C.neg A),
        C.add_comm (C.neg B) (C.neg A), C.add_assoc (C.neg A) (C.neg B),
        ← C.add_assoc A (C.neg A), C.add_neg, C.zero_add, C.add_comm]
  rw [hsub, C.natMul_mul_left, C.natMul_mul_left]
  have hnatSub : ∀ n : Nat, ∀ X Y : R, C.natMul n (C.sub X Y) = C.sub (C.natMul n X) (C.natMul n Y) := by
    intro n X Y; dsimp [DiffCommRing.sub]
    induction n with
    | zero => dsimp [DiffCommRing.natMul]; rw [C.neg_zero, C.add_zero]
    | succ k ih =>
        dsimp [DiffCommRing.natMul]; rw [ih, C.neg_add_distrib]
        rw [C.add_assoc (C.natMul k X) (C.neg (C.natMul k Y)), ← C.add_assoc (C.neg (C.natMul k Y)) X,
            C.add_comm (C.neg (C.natMul k Y)) X, C.add_assoc X (C.neg (C.natMul k Y)), ← C.add_assoc (C.natMul k X) X]
  rw [C.sub_mul_left, hnatSub]
  have hL1 : C.mul Wt (C.mul F (C.D W)) = C.mul F (C.mul (C.D W) Wt) := by
    rw [C.mul_comm Wt, C.mul_assoc, C.mul_comm (C.D W) Wt, C.mul_comm Wt (C.D W)]
  have hL2 : C.mul W (C.mul F (C.D Wt)) = C.mul F (C.mul W (C.D Wt)) := by
    rw [← C.mul_assoc, C.mul_comm W F, C.mul_assoc]
  rw [hL1, hL2]

end PaperXV.WronskianLattes
