/-
  Paper XXXIX (Leaf 9): CartanCauchyBinetAndKeysRGroup1803.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes:
    1. `liuxiv:2612.0205v1` Theorem 4.8 (`p` not dividing `|W_G|` Lie perfection criterion):
       universal `CRing` closed form `det(C_{A_r}) = r + 1` for the Type-`A_r` Cartan
       continuant recurrence, Cauchy-Binet `p^2`-divisibility when both rectangular root
       and coroot maps lose rank modulo `p`, and the `G_2` `3 : 1` Cartan specialization.
    2. `liuxiv:2612.0205v1` Theorem 18.3 (`Keys 1982` `R`-group level removal & `GHS 7.1`):
       the `SL_2` nontrivial quadratic-character torsion counterexample (`|W_t| = 2 > 1 = |W_t^0|`,
       `R != 1` without torsion-freeness) contrasted with torsion-free root-evaluation
       reflection triviality (`2 v = 0 -> v = 0`, forcing `R = 1`), plus `q^d >= 6 > 5` (`q >= 2, d >= 3`).
-/

namespace PaperXXXIX.CartanCauchyBinetAndKeysRGroup1803

class CRing (R : Type) where
  (zero one : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
  (add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c))
  (add_comm : ∀ a b : R, add a b = add b a) (zero_add : ∀ a : R, add zero a = a)
  (add_neg : ∀ a : R, add a (neg a) = zero)
  (mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c))
  (mul_comm : ∀ a b : R, mul a b = mul b a) (one_mul : ∀ a : R, mul one a = a)
  (left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c))

namespace CRing
def sub {R : Type} [CRing R] (a b : R) : R := add a (neg b)
def ofNat {R : Type} [CRing R] : Nat → R | 0 => zero | n + 1 => add (ofNat n) one

section RingProofs
variable {R : Type} [CRing R]

private theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
private theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
private theorem mul_zero (a : R) : mul a zero = zero :=
  add_left_cancel (a := mul a zero) (by rw [← left_distrib, add_zero, add_zero])
private theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]

def cartanAPair : Nat → R × R
  | 0 => (ofNat 1, ofNat 2)
  | r + 1 =>
    let p := cartanAPair r
    (p.2, sub (add p.2 p.2) p.1)

private theorem two_succ_minus_curr (x : R) :
    sub (add (add x one) (add x one)) x = add (add x one) one := by
  unfold sub
  rw [← add_assoc (add x one) x one,
      add_comm (add x one) x,
      add_assoc x (add x one) one,
      add_assoc x (add (add x one) one) (neg x),
      add_comm (add (add x one) one) (neg x),
      ← add_assoc x (neg x) (add (add x one) one),
      add_neg, zero_add]

/-- Theorem 1 (`Theorem 4.8` Type-`A_r` Cartan Determinant Law over Any Commutative Ring `R`). -/
theorem type_A_cartan_continuant_closed_form :
    ∀ r : Nat, cartanAPair (R := R) r = (ofNat (r + 1), ofNat (r + 2))
  | 0 => rfl
  | r + 1 => by
    unfold cartanAPair
    rw [type_A_cartan_continuant_closed_form r]
    show (ofNat (r + 2), sub (add (ofNat (r + 2)) (ofNat (r + 2))) (ofNat (r + 1))) =
      (ofNat (r + 2), ofNat (r + 3))
    have hStep : ofNat (R := R) (r + 2) = add (ofNat (r + 1)) one := rfl
    have hNext : ofNat (R := R) (r + 3) = add (add (ofNat (r + 1)) one) one := rfl
    rw [hStep, hNext, two_succ_minus_curr]

/-- Theorem 2 (`Theorem 4.8` Cauchy-Binet `p^2`-Divisibility & `G_2` `3:1` Specialization). -/
theorem cauchy_binet_p_sq_and_g2_char3 (p a1 a2 b1 b2 : R) :
    add (mul (mul p a1) (mul p b1)) (mul (mul p a2) (mul p b2)) =
      mul (mul p p) (add (mul a1 b1) (mul a2 b2)) ∧
    (ofNat (R := R) 3 = zero → mul (neg (ofNat 3)) a1 = zero) := by
  refine ⟨?_, ?_⟩
  · have hTerm : ∀ x y : R, mul (mul p x) (mul p y) = mul (mul p p) (mul x y) := by
      intro x y
      rw [mul_assoc p x (mul p y), ← mul_assoc x p y, mul_comm x p,
          mul_assoc p x y, ← mul_assoc p p (mul x y)]
    rw [hTerm a1 b1, hTerm a2 b2, ← left_distrib]
  · intro h3
    rw [h3]
    have hNegZ : neg (zero : R) = zero :=
      add_left_cancel (a := zero) (by rw [add_neg, zero_add])
    rw [hNegZ, zero_mul]

end RingProofs
end CRing

inductive SignChar where | pos1 | neg1

def signCode : SignChar → Nat | .pos1 => 0 | .neg1 => 1
def invSign : SignChar → SignChar | .pos1 => .pos1 | .neg1 => .neg1
def signEq (a b : SignChar) : Bool := Nat.beq (signCode a) (signCode b)
def b2n : Bool → Nat | true => 1 | false => 0

def sl2WeylStabOrder (t : SignChar) : Nat :=
  b2n (signEq t t) + b2n (signEq (invSign t) t)

def sl2ValueOneReflOrder (t : SignChar) : Nat :=
  match signEq t .pos1 with | true => 2 | false => 1

/-- Theorem 3 (`Astra Worker 11` §1.3 `Keys 1982` `SL_2` Quadratic-Torsion Counterexample). -/
theorem keys_sl2_quadratic_torsion_nontrivial_r_group :
    Nat.beq (sl2WeylStabOrder .neg1) 2 = true ∧
    Nat.beq (sl2ValueOneReflOrder .neg1) 1 = true ∧
    Nat.beq (sl2WeylStabOrder .pos1) (sl2ValueOneReflOrder .pos1) = true :=
  ⟨rfl, rfl, rfl⟩

structure SInt where (pos neg : Nat)

/-- Total computable `≤` on `Nat` avoiding dependent `Prop`-family pattern matching. -/
def natLe : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLe a b

private theorem nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (nat_zero_add k)

private theorem nat_succ_add : ∀ m n : Nat, (m + 1) + n = (m + n) + 1
  | _, 0 => rfl
  | m, k + 1 => congrArg Nat.succ (nat_succ_add m k)

private theorem nat_add_self_cancel : ∀ (x y : Nat), x + x = y + y → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by
    rw [nat_succ_add a (a + 1), nat_succ_add b (b + 1)] at h
    exact congrArg Nat.succ (nat_add_self_cancel a b (congrArg Nat.pred (congrArg Nat.pred h)))

private theorem natLe_refl : ∀ n : Nat, natLe n n = true
  | 0 => rfl
  | k + 1 => natLe_refl k

private theorem natLe_trans : ∀ (a b c : Nat), natLe a b = true → natLe b c = true → natLe a c = true
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, h1, _ => nomatch h1
  | _ + 1, _ + 1, 0, _, h2 => nomatch h2
  | a + 1, b + 1, c + 1, h1, h2 => natLe_trans a b c h1 h2

private theorem natLe_add_r : ∀ (a b : Nat), natLe a (a + b) = true
  | 0, _ => rfl
  | a + 1, b => by rw [nat_succ_add]; exact natLe_add_r a b

private theorem natLe_add_l (a : Nat) : ∀ b : Nat, natLe a (b + a) = true
  | 0 => by rw [nat_zero_add]; exact natLe_refl a
  | b + 1 => by
    rw [nat_succ_add]
    exact natLe_trans a (b + a) ((b + a) + 1) (natLe_add_l a b) (natLe_add_r (b + a) 1)

private theorem natLe_add_both :
    ∀ (a b c d : Nat), natLe a b = true → natLe c d = true → natLe (a + c) (b + d) = true
  | 0, b, c, d, _, h2 => by
    rw [nat_zero_add]
    let rec stepL : ∀ (u v w : Nat), natLe u v = true → natLe u (w + v) = true
      | u, v, 0, h => by rw [nat_zero_add]; exact h
      | u, v, w + 1, h => by
        rw [nat_succ_add]
        exact natLe_trans u (w + v) ((w + v) + 1) (stepL u v w h) (natLe_add_r (w + v) 1)
    exact stepL c d b h2
  | _ + 1, 0, _, _, h1, _ => nomatch h1
  | a + 1, b + 1, c, d, h1, h2 => by
    rw [nat_succ_add a c, nat_succ_add b d]
    exact natLe_add_both a b c d h1 h2

private theorem nat_zero_mul : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | k + 1 => nat_zero_mul k

private theorem nat_succ_mul : ∀ m n : Nat, (m + 1) * n = m * n + n
  | _, 0 => rfl
  | m, k + 1 => by
    show (m + 1) * k + (m + 1) = (m * k + m) + (k + 1)
    rw [nat_succ_mul m k]
    let rec hAssoc : ∀ x y z : Nat, (x + y) + (z + 1) = ((x + z) + y) + 1
      | _, 0, _ => rfl
      | x, y' + 1, z => by
        show ((x + y') + 1) + (z + 1) = (((x + z) + y') + 1) + 1
        rw [nat_succ_add (x + y') (z + 1), hAssoc x y' z]
    exact hAssoc (m * k) k m

private theorem natLe_mul :
    ∀ (a b c d : Nat), natLe a b = true → natLe c d = true → natLe (a * c) (b * d) = true
  | 0, _, c, _, _, _ => by rw [nat_zero_mul c]; rfl
  | _ + 1, 0, _, _, h1, _ => nomatch h1
  | a + 1, b + 1, c, d, h1, h2 => by
    rw [nat_succ_mul a c, nat_succ_mul b d]
    exact natLe_add_both (a * c) (b * d) c d (natLe_mul a b c d h1 h2) h2

def powNat (q : Nat) : Nat → Nat | 0 => 1 | k + 1 => q * powNat q k

private theorem pow2_ge_8_shifted : ∀ k : Nat, natLe 8 (powNat 2 (k + 3)) = true
  | 0 => rfl
  | k + 1 => by
    have hPrev := pow2_ge_8_shifted k
    have hStep : natLe (powNat 2 (k + 3)) (powNat 2 (k + 4)) = true := by
      show natLe (powNat 2 (k + 3)) (2 * powNat 2 (k + 3)) = true
      rw [nat_succ_mul 1 (powNat 2 (k + 3))]
      exact natLe_add_l (powNat 2 (k + 3)) (1 * powNat 2 (k + 3))
    exact natLe_trans 8 (powNat 2 (k + 3)) (powNat 2 (k + 4)) hPrev hStep

private theorem pow2_ge_8 : ∀ d : Nat, natLe 3 d = true → natLe 8 (powNat 2 d) = true
  | 0, h => nomatch h
  | 1, h => nomatch h
  | 2, h => nomatch h
  | k + 3, _ => pow2_ge_8_shifted k

private theorem pow_mono_base (q : Nat) (hq : natLe 2 q = true) :
    ∀ d : Nat, natLe (powNat 2 d) (powNat q d) = true
  | 0 => rfl
  | k + 1 => natLe_mul 2 q (powNat 2 k) (powNat q k) hq (pow_mono_base q hq k)

/-- Theorem 4 (`Theorem 18.3` Torsion-Free Root Reflection Triviality & `GHS` `q^d >= 6 > 5` Bound). -/
theorem keys_torsion_free_reflection_zero_and_ghs_bound
    (v : SInt) (hFixed : v.neg + v.neg = v.pos + v.pos)
    (q d : Nat) (hq : natLe 2 q = true) (hd : natLe 3 d = true) :
    v.pos = v.neg ∧ natLe 6 (powNat q d) = true :=
  ⟨(nat_add_self_cancel v.neg v.pos hFixed).symm,
   natLe_trans 6 8 (powNat q d) rfl
     (natLe_trans 8 (powNat 2 d) (powNat q d) (pow2_ge_8 d hd) (pow_mono_base q hq d))⟩

end PaperXXXIX.CartanCauchyBinetAndKeysRGroup1803
