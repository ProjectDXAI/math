/-
  Paper XXXIX (Leaf 1): E8Char3ResidualHyperbola4512.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes Theorem 45.12 of `liuxiv:2612.0205`: split `E_8` inside-6 simple-pairing
  vanishing on `(omega_3, tau_3) <= 2 d_6`, characteristic-3 height-23 hyperbola relation
  `(-u_* v) + (-s^2) + (-v u_*) = 0 <-> u_* v = s^2`, and certified height-11 / height-23 roots.
-/

namespace PaperXXXIX.E8Char3ResidualHyperbola4512

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by cases a with | false => exact nomatch h | true => rfl
private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by cases a with | false => exact nomatch h | true => exact h
private theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)
private theorem nat_eq_zero_of_add_eq_zero : ∀ {a b : Nat}, a + b = 0 → a = 0 ∧ b = 0
  | 0, 0, _ => ⟨rfl, rfl⟩ | _ + 1, _, h => by rw [Nat.succ_add] at h; exact nomatch h | 0, _ + 1, h => by rw [Nat.zero_add] at h; exact nomatch h
private theorem nat_eq_zero_of_mul_succ : ∀ (c : Nat) {x : Nat}, (c + 1) * x = 0 → x = 0
  | _, 0, _ => rfl | c, x + 1, h => by rw [Nat.mul_succ] at h; exact nomatch h
private theorem nat_add_le_self_zero : ∀ {a b : Nat}, a + b ≤ b → a = 0
  | 0, _, _ => rfl | a + 1, 0, h => by rw [Nat.add_zero] at h; exact absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => by rw [Nat.add_succ] at h; exact nat_add_le_self_zero (Nat.le_of_succ_le_succ h)
private theorem nat_add_cancel_r : ∀ {a b : Nat} (c : Nat), a + c = b + c → a = b
  | _, _, 0, h => h | _, _, c + 1, h => nat_add_cancel_r c (Nat.succ.inj h)
private theorem nat_cancel_3 : ∀ {x y : Nat}, 3 * x = 3 * y → x = y
  | 0, 0, _ => rfl | 0, _ + 1, h => by rw [Nat.mul_zero, Nat.mul_succ] at h; exact nomatch h
  | _ + 1, 0, h => by rw [Nat.mul_succ, Nat.mul_zero] at h; exact nomatch h
  | x + 1, y + 1, h => by rw [Nat.mul_succ, Nat.mul_succ] at h; exact congrArg Nat.succ (nat_cancel_3 (nat_add_cancel_r 3 h))
private theorem nat_mul3_le : ∀ {a b : Nat}, a ≤ b → 3 * a ≤ 3 * b
  | _, _, .refl => .refl
  | a, b + 1, .step h => by have ih : 3 * a ≤ 3 * b := nat_mul3_le h; rw [Nat.mul_succ]; exact .step (.step (.step ih))

def zipDot : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | c :: cs, v :: vs => c * v + zipDot cs vs

private theorem nat_add_mul (a b : Nat) : ∀ c : Nat, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, nat_add_mul a b c]
    rw [Nat.add_assoc (a * c) a (b * c + b),
        ← Nat.add_assoc a (b * c) b,
        Nat.add_comm a (b * c),
        Nat.add_assoc (b * c) a b,
        ← Nat.add_assoc (a * c) (b * c) (a + b)]

private theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, nat_mul_assoc a b c, Nat.mul_add]

private def scaleList (k : Nat) : List Nat → List Nat | [] => [] | c :: cs => (k * c) :: scaleList k cs
private def addList : List Nat → List Nat → List Nat | [], bs => bs | as, [] => as | a :: as, b :: bs => (a + b) :: addList as bs

private theorem mul_zipDot (k : Nat) : ∀ (cs vs : List Nat),
    k * zipDot cs vs = zipDot (scaleList k cs) vs
  | [], _ => Nat.mul_zero k
  | _ :: _, [] => Nat.mul_zero k
  | c :: cs, v :: vs => by
    unfold scaleList zipDot
    rw [Nat.mul_add, nat_mul_assoc, mul_zipDot k cs vs]

private theorem add_zipDot : ∀ (as bs vs : List Nat),
    as.length = bs.length →
    zipDot as vs + zipDot bs vs = zipDot (addList as bs) vs
  | [], [], _, _ => Nat.add_zero 0
  | _ :: _, [], _, h => nomatch h
  | [], _ :: _, _, h => nomatch h
  | _ :: _, _ :: _, [], _ => Nat.add_zero 0
  | a :: as, b :: bs, v :: vs, h => by
    unfold addList zipDot
    rw [nat_add_mul, ← add_zipDot as bs vs (Nat.succ.inj h)]
    rw [Nat.add_assoc (a * v) (zipDot as vs) (b * v + zipDot bs vs),
        ← Nat.add_assoc (zipDot as vs) (b * v) (zipDot bs vs),
        Nat.add_comm (zipDot as vs) (b * v),
        Nat.add_assoc (b * v) (zipDot as vs) (zipDot bs vs),
        ← Nat.add_assoc]

def e8Omega3Dot (s0 s1 s2 s3 s4 s5 s6 s7 : Nat) : Nat :=
  zipDot [10, 5, 7, 4, 8, 6, 4, 2] [s0, s1, s2, s3, s4, s5, s6, s7]
def e8Omega6Dot (s0 s1 s2 s3 s4 s5 s6 s7 : Nat) : Nat :=
  zipDot [12, 6, 8, 4, 10, 8, 6, 3] [s0, s1, s2, s3, s4, s5, s6, s7]
def e8Omega7Dot (s0 s1 s2 s3 s4 s5 s6 s7 : Nat) : Nat :=
  zipDot [6, 3, 4, 2, 5, 4, 3, 2] [s0, s1, s2, s3, s4, s5, s6, s7]
def e8Inside6Defect (s0 s1 s2 s3 s4 s5 s6 s7 : Nat) : Nat :=
  zipDot [6, 3, 5, 4, 4, 2, 0, 0] [s0, s1, s2, s3, s4, s5, s6, s7]

/-- Theorem 1 (`liuxiv:2612.0205` Theorem 45.12(1)-(2), p. 2580).
    Because `3 * omega_3 - 2 * omega_6 = (6, 3, 5, 4, 4, 2, 0, 0)` cancels nodes `6` and `7`
    identically with strictly positive coefficients on nodes `0..5`, any dominant coweight
    slope with simple pairings `s0..s7 : Nat`, `(omega_6, tau_3) = 3 d_6`, `(omega_7, tau_3) = 3 d_7`,
    and `(omega_3, tau_3) <= 2 d_6` forces `s0 = s1 = s2 = s3 = s4 = s5 = 0` plus the exact
    outside simple-pairing equations `s6 + 3 d_7 = 2 d_6` and `s7 + 3 d_6 = 6 d_7`. -/
theorem e8_inside_six_simple_pairings_vanish
    (s0 s1 s2 s3 s4 s5 s6 s7 d6 d7 : Nat)
    (hOm6 : e8Omega6Dot s0 s1 s2 s3 s4 s5 s6 s7 = 3 * d6)
    (hOm7 : e8Omega7Dot s0 s1 s2 s3 s4 s5 s6 s7 = 3 * d7)
    (hOm3 : e8Omega3Dot s0 s1 s2 s3 s4 s5 s6 s7 ≤ 2 * d6) :
    s0 = 0 ∧ s1 = 0 ∧ s2 = 0 ∧ s3 = 0 ∧ s4 = 0 ∧ s5 = 0 ∧
    s6 + 3 * d7 = 2 * d6 ∧ s7 + 3 * d6 = 6 * d7 := by
  have hSplit :
      e8Inside6Defect s0 s1 s2 s3 s4 s5 s6 s7 + 2 * e8Omega6Dot s0 s1 s2 s3 s4 s5 s6 s7 =
      3 * e8Omega3Dot s0 s1 s2 s3 s4 s5 s6 s7 := by
    unfold e8Inside6Defect e8Omega6Dot e8Omega3Dot
    rw [mul_zipDot 2, mul_zipDot 3,
        add_zipDot [6, 3, 5, 4, 4, 2, 0, 0] (scaleList 2 [12, 6, 8, 4, 10, 8, 6, 3])
          [s0, s1, s2, s3, s4, s5, s6, s7] rfl]
    rfl
  have hLe3 : 3 * e8Omega3Dot s0 s1 s2 s3 s4 s5 s6 s7 ≤ 2 * e8Omega6Dot s0 s1 s2 s3 s4 s5 s6 s7 := by
    have hMul := nat_mul3_le hOm3
    have hSix : 3 * (2 * d6) = 2 * (3 * d6) := by
      rw [← nat_mul_assoc, ← nat_mul_assoc, Nat.mul_comm 3 2]
    rw [hSix, ← hOm6] at hMul; exact hMul
  rw [← hSplit] at hLe3
  have hDefZ : e8Inside6Defect s0 s1 s2 s3 s4 s5 s6 s7 = 0 := nat_add_le_self_zero hLe3
  have hDefExp : e8Inside6Defect s0 s1 s2 s3 s4 s5 s6 s7 =
      6 * s0 + (3 * s1 + (5 * s2 + (4 * s3 + (4 * s4 + 2 * s5)))) := by
    change 6 * s0 + (3 * s1 + (5 * s2 + (4 * s3 + (4 * s4 + (2 * s5 + (0 * s6 + (0 * s7 + 0))))))) =
      6 * s0 + (3 * s1 + (5 * s2 + (4 * s3 + (4 * s4 + 2 * s5))))
    rw [Nat.zero_mul, Nat.zero_mul]
    rfl
  rw [hDefExp] at hDefZ
  have z0 := nat_eq_zero_of_add_eq_zero hDefZ
  have z1 := nat_eq_zero_of_add_eq_zero z0.2
  have z2 := nat_eq_zero_of_add_eq_zero z1.2
  have z3 := nat_eq_zero_of_add_eq_zero z2.2
  have z4 := nat_eq_zero_of_add_eq_zero z3.2
  have hs0 : s0 = 0 := nat_eq_zero_of_mul_succ 5 z0.1
  have hs1 : s1 = 0 := nat_eq_zero_of_mul_succ 2 z1.1
  have hs2 : s2 = 0 := nat_eq_zero_of_mul_succ 4 z2.1
  have hs3 : s3 = 0 := nat_eq_zero_of_mul_succ 3 z3.1
  have hs4 : s4 = 0 := nat_eq_zero_of_mul_succ 3 z4.1
  have hs5 : s5 = 0 := nat_eq_zero_of_mul_succ 1 z4.2
  rw [hs0, hs1, hs2, hs3, hs4, hs5] at hOm6 hOm7
  have h6Clean : 6 * s6 + 3 * s7 = 3 * d6 := by
    have t : e8Omega6Dot 0 0 0 0 0 0 s6 s7 = 6 * s6 + 3 * s7 := by
      change 0 + (0 + (0 + (0 + (0 + (0 + (6 * s6 + (3 * s7 + 0))))))) = 6 * s6 + 3 * s7
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.add_zero]
    rw [t] at hOm6; exact hOm6
  have h7Clean : 3 * s6 + 2 * s7 = 3 * d7 := by
    have t : e8Omega7Dot 0 0 0 0 0 0 s6 s7 = 3 * s6 + 2 * s7 := by
      change 0 + (0 + (0 + (0 + (0 + (0 + (3 * s6 + (2 * s7 + 0))))))) = 3 * s6 + 2 * s7
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.add_zero]
    rw [t] at hOm7; exact hOm7
  have hEqS6 : 3 * (s6 + 3 * d7) = 3 * (2 * d6) := by
    rw [Nat.mul_add, ← h7Clean, Nat.mul_add]
    have m1 : 3 * (3 * s6) = (3 * 3) * s6 := (nat_mul_assoc 3 3 s6).symm
    have m2 : 3 * (2 * s7) = (3 * 2) * s7 := (nat_mul_assoc 3 2 s7).symm
    have m3 : 3 * s6 + (3 * 3) * s6 = (3 + 3 * 3) * s6 := (nat_add_mul 3 (3 * 3) s6).symm
    have m4 : (3 + 3 * 3) * s6 + (3 * 2) * s7 = 2 * (6 * s6 + 3 * s7) := by
      change (2 * 6) * s6 + (2 * 3) * s7 = 2 * (6 * s6 + 3 * s7)
      rw [nat_mul_assoc 2 6 s6, nat_mul_assoc 2 3 s7, ← Nat.mul_add]
    have m5 : 2 * (3 * d6) = 3 * (2 * d6) := by
      rw [← nat_mul_assoc, ← nat_mul_assoc, Nat.mul_comm 2 3]
    rw [m1, m2, ← Nat.add_assoc, m3, m4, h6Clean, m5]
  have hEqS7 : 3 * (s7 + 3 * d6) = 3 * (6 * d7) := by
    rw [Nat.mul_add, ← h6Clean]
    have m1 : 3 * (6 * s6 + 3 * s7) = (3 * 6) * s6 + (3 * 3) * s7 := by
      rw [Nat.mul_add, ← nat_mul_assoc, ← nat_mul_assoc]
    have m2 : 3 * s7 + ((3 * 6) * s6 + (3 * 3) * s7) = (3 * 6) * s6 + (3 + 3 * 3) * s7 := by
      rw [← Nat.add_assoc, Nat.add_comm (3 * s7) ((3 * 6) * s6), Nat.add_assoc, ← nat_add_mul]
    have m3 : (3 * 6) * s6 + (3 + 3 * 3) * s7 = 6 * (3 * s6 + 2 * s7) := by
      change (6 * 3) * s6 + (6 * 2) * s7 = 6 * (3 * s6 + 2 * s7)
      rw [nat_mul_assoc 6 3 s6, nat_mul_assoc 6 2 s7, ← Nat.mul_add]
    have m4 : 6 * (3 * d7) = 3 * (6 * d7) := by
      rw [← nat_mul_assoc, ← nat_mul_assoc, Nat.mul_comm 6 3]
    rw [m1, m2, m3, h7Clean, m4]
  exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, nat_cancel_3 hEqS6, nat_cancel_3 hEqS7⟩

class CRing (R : Type) where
  (zero one : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
  (add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c))
  (add_comm : ∀ a b : R, add a b = add b a) (zero_add : ∀ a : R, add zero a = a)
  (add_neg : ∀ a : R, add a (neg a) = zero)
  (mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c))
  (mul_comm : ∀ a b : R, mul a b = mul b a) (one_mul : ∀ a : R, mul one a = a)
  (left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c))

namespace CRing
section Hyperbola
variable {R : Type} [CRing R]
private theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
private theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
private theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
private theorem zero_mul (a : R) : mul zero a = zero :=
  add_left_cancel (a := mul zero a) (by rw [← right_distrib, zero_add, add_zero])
private theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) :=
  add_left_cancel (a := mul a b) (by rw [← right_distrib, add_neg, zero_mul, add_neg])

/-- Theorem 2 (`liuxiv:2612.0205` Theorem 45.12(3), Eq. (5), p. 2583).
    Over any commutative ring `R` of characteristic `3` (`1 + 1 + 1 = 0`), the height-23
    root-string bracket sum `(-u_* v) + (-s^2) + (-v u_*)` vanishes iff `u_* v = s^2`. -/
theorem char3_height23_hyperbola_iff (u_star v s : R)
    (hChar3 : add (add (one : R) one) one = zero) :
    (add (add (mul (neg u_star) v) (neg (mul s s))) (mul (neg v) u_star) = zero →
      mul u_star v = mul s s) ∧
    (mul u_star v = mul s s →
      add (add (mul (neg u_star) v) (neg (mul s s))) (mul (neg v) u_star) = zero) := by
  have hThree : add (add (mul u_star v) (mul u_star v)) (mul u_star v) = zero := by
    have hD : mul (add (add (one : R) one) one) (mul u_star v) =
        add (add (mul u_star v) (mul u_star v)) (mul u_star v) := by
      rw [right_distrib, right_distrib, one_mul]
    rw [← hD, hChar3, zero_mul]
  have hRew : add (add (mul (neg u_star) v) (neg (mul s s))) (mul (neg v) u_star) =
      add (add (neg (mul u_star v)) (neg (mul u_star v))) (neg (mul s s)) := by
    rw [neg_mul, neg_mul, mul_comm v u_star,
        add_assoc (neg (mul u_star v)) (neg (mul s s)) (neg (mul u_star v)),
        add_comm (neg (mul s s)) (neg (mul u_star v)), ← add_assoc]
  have hKey : add (add (add (mul u_star v) (mul u_star v)) (mul u_star v))
      (add (add (neg (mul u_star v)) (neg (mul u_star v))) (neg (mul s s))) =
      add (mul u_star v) (neg (mul s s)) := by
    rw [← add_assoc (add (add (mul u_star v) (mul u_star v)) (mul u_star v)),
        add_assoc (add (mul u_star v) (mul u_star v)) (mul u_star v),
        ← add_assoc (mul u_star v) (neg (mul u_star v)) (neg (mul u_star v)),
        add_neg, zero_add,
        add_assoc (mul u_star v) (mul u_star v) (neg (mul u_star v)),
        add_neg, add_zero]
  refine ⟨?_, ?_⟩
  · intro hSum; rw [hRew] at hSum
    have hSub : add (mul u_star v) (neg (mul s s)) = zero := by
      rw [← hKey, hThree, hSum, zero_add]
    have hAdd := congrArg (fun x => add x (mul s s)) hSub
    rw [add_assoc, neg_add, add_zero, zero_add] at hAdd; exact hAdd
  · intro hEq; rw [hRew]
    rw [hThree, zero_add] at hKey
    rw [hKey, hEq, add_neg]
end Hyperbola
end CRing

structure Root8 where (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
private def root8Height (g : Root8) : Nat := g.c0 + g.c1 + g.c2 + g.c3 + g.c4 + g.c5 + g.c6 + g.c7
private def root8NormPos (g : Root8) : Nat :=
  2 * (g.c0*g.c0 + g.c1*g.c1 + g.c2*g.c2 + g.c3*g.c3 + g.c4*g.c4 + g.c5*g.c5 + g.c6*g.c6 + g.c7*g.c7)
private def root8NormNeg (g : Root8) : Nat :=
  2 * (g.c0*g.c1 + g.c0*g.c2 + g.c2*g.c3 + g.c0*g.c4 + g.c4*g.c5 + g.c5*g.c6 + g.c6*g.c7)
private def isE8Root (g : Root8) : Bool := Nat.beq (root8NormPos g) (root8NormNeg g + 2)

def e8Height11Roots : List Root8 :=
  [⟨2,1,1,0,2,2,2,1⟩, ⟨2,1,1,1,2,2,1,1⟩, ⟨2,1,2,1,2,1,1,1⟩,
   ⟨2,1,2,1,2,2,1,0⟩, ⟨3,1,2,1,2,1,1,0⟩, ⟨3,2,2,1,2,1,0,0⟩]
def e8Height23Roots : List Root8 := [⟨5,2,4,2,4,3,2,1⟩, ⟨5,3,3,2,4,3,2,1⟩]

def checkE8Height11And23 : Bool :=
  e8Height11Roots.all (fun g => isE8Root g && Nat.beq (root8Height g) 11 &&
    ((!Nat.beq g.c6 0) || (Nat.beq g.c1 2 && Nat.beq g.c2 2)) &&
    ((!Nat.beq g.c2 1) || Nat.ble 1 g.c7)) &&
  e8Height23Roots.all (fun g => isE8Root g && Nat.beq (root8Height g) 23 && Nat.beq g.c3 2)

private theorem list_all_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = true → ∀ x ∈ xs, p x = true
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
    unfold List.all at h
    cases hx with
    | head => exact bool_and_left h
    | tail _ ht => exact list_all_mem p as (bool_and_right h) x ht

/-- Theorem 3 (`liuxiv:2612.0205` Theorem 45.12, p. 2580).
    Certified norm-2, height-11 / height-23, and node-avoidance properties for the six
    height-11 and two height-23 positive `E_8` roots governing the residual char-3 block. -/
theorem e8_height11_and_23_roots_certified :
    checkE8Height11And23 = true ∧
    (∀ g ∈ e8Height11Roots, root8NormPos g = root8NormNeg g + 2 ∧ root8Height g = 11) ∧
    (∀ g ∈ e8Height23Roots, root8NormPos g = root8NormNeg g + 2 ∧ root8Height g = 23 ∧ g.c3 = 2) := by
  have hc : checkE8Height11And23 = true := rfl
  refine ⟨hc, ?_, ?_⟩
  · intro g hg
    have hp := list_all_mem _ e8Height11Roots (bool_and_left hc) g hg
    have hp1 := bool_and_left (bool_and_left hp)
    exact ⟨nat_eq_of_beq _ _ (bool_and_left hp1), nat_eq_of_beq _ _ (bool_and_right hp1)⟩
  · intro g hg
    have hp := list_all_mem _ e8Height23Roots (bool_and_right hc) g hg
    have hp1 := bool_and_left hp
    exact ⟨nat_eq_of_beq _ _ (bool_and_left hp1),
           nat_eq_of_beq _ _ (bool_and_right hp1),
           nat_eq_of_beq _ _ (bool_and_right hp)⟩

end PaperXXXIX.E8Char3ResidualHyperbola4512
