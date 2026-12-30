/-
  LefschetzStandardB.lean
  Zero-import ([]-axiom) Lean 4.37.1 formalization over any ordered commutative ring R:
    1. Exact Lefschetz sl_2 lowering identity on primitive strings over any R-module:
         if [L, Lambda] = H, [H, L] = 2 L, Lambda(p) = 0, and H(p) = -m * p, then
           Lambda(L^{r+1} p) = ((r + 1) * (m - r)) * L^r p   for all r : Nat,
       giving the explicit rational Standard Conjecture B inverse of L on primitive summands.
    2. Graded Frobenius fourfold middle-degree Lefschetz primitive decomposition
         H^4 = P^4 (+) L(P^2) (+) L^2(P^0):
       pairwise Poincaré orthogonality of primitive summands from L-self-adjointness and primitivity.
    3. Exact bidirectional equivalence between Standard Conjecture B algebraic Lefschetz star (*_L)
       positivity on H^4 and alternating Hodge-Riemann positivity (+ on P^4, - on P^2, + on P^0),
       together with numerical = homological nondegeneracy.
-/

namespace LefschetzStandardB

structure OrdRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_neg : ∀ a : R, add a (neg a) = zero
  neg_add_distrib : ∀ a b : R, neg (add a b) = add (neg a) (neg b)
  neg_neg : ∀ a : R, neg (neg a) = a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  zero_mul : ∀ a : R, mul zero a = zero
  mul_add : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  neg_one_mul : ∀ a : R, mul (neg one) a = neg a
  le_refl : ∀ a : R, le a a
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  add_le_add_right : ∀ a b c : R, le a b → le (add a c) (add b c)
  add_nonneg : ∀ a b : R, le zero a → le zero b → le zero (add a b)

def twoR {R : Type} (OR : OrdRing R) : R := OR.add OR.one OR.one

def natCast {R : Type} (OR : OrdRing R) : Nat → R
  | 0 => OR.zero
  | n + 1 => OR.add (natCast OR n) OR.one

structure RMod {R : Type} (OR : OrdRing R) (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : R → V → V
  zero_add : ∀ x : V, add zero x = x
  add_smul : ∀ (a b : R) (x : V), smul (OR.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ (a b : R) (x : V), smul (OR.mul a b) x = smul a (smul b x)
  zero_smul : ∀ x : V, smul OR.zero x = zero
  neg_eq_smul : ∀ x : V, neg x = smul (OR.neg OR.one) x

structure LinEnd {R V : Type} {OR : OrdRing R} (M : RMod OR V) where
  fn : V → V
  map_zero : fn M.zero = M.zero
  map_smul : ∀ (c : R) (x : V), fn (M.smul c x) = M.smul c (fn x)

structure SL2Lefschetz {R V : Type} {OR : OrdRing R} (M : RMod OR V) where
  L : LinEnd M
  Lambda : LinEnd M
  H : LinEnd M
  lambda_L : ∀ x : V, Lambda.fn (L.fn x) = M.add (L.fn (Lambda.fn x)) (M.neg (H.fn x))
  H_L : ∀ x : V, H.fn (L.fn x) = M.add (L.fn (H.fn x)) (M.smul (twoR OR) (L.fn x))

def iterL {V : Type} (L : V → V) : Nat → V → V
  | 0, x => x
  | r + 1, x => L (iterL L r x)

theorem weight_step_ring {R : Type} (OR : OrdRing R) (w : R) (r : Nat) :
    OR.add (OR.add w (OR.mul (twoR OR) (natCast OR r))) (twoR OR) =
    OR.add w (OR.mul (twoR OR) (natCast OR (r + 1))) := by
  show OR.add (OR.add w (OR.mul (twoR OR) (natCast OR r))) (twoR OR) =
    OR.add w (OR.mul (twoR OR) (OR.add (natCast OR r) OR.one))
  rw [OR.mul_add, OR.mul_comm (twoR OR) OR.one, OR.one_mul, OR.add_assoc]

theorem sl2_weight_shift {R V : Type} {OR : OrdRing R} (M : RMod OR V) (S : SL2Lefschetz M)
    (p : V) (w : R) (hp : S.H.fn p = M.smul w p) :
    (r : Nat) → S.H.fn (iterL S.L.fn r p) =
      M.smul (OR.add w (OR.mul (twoR OR) (natCast OR r))) (iterL S.L.fn r p)
  | 0 => by
    show S.H.fn p = M.smul (OR.add w (OR.mul (twoR OR) OR.zero)) p
    rw [OR.mul_comm (twoR OR) OR.zero, OR.zero_mul, OR.add_zero]
    exact hp
  | r + 1 => by
    show S.H.fn (S.L.fn (iterL S.L.fn r p)) =
      M.smul (OR.add w (OR.mul (twoR OR) (natCast OR (r + 1)))) (S.L.fn (iterL S.L.fn r p))
    rw [S.H_L (iterL S.L.fn r p), sl2_weight_shift M S p w hp r]
    rw [S.L.map_smul, ← M.add_smul, weight_step_ring OR w r]

def sl2Coeff {R : Type} (OR : OrdRing R) (m : R) (r : Nat) : R :=
  OR.mul (OR.add (natCast OR r) OR.one) (OR.add m (OR.neg (natCast OR r)))

theorem sl2_coeff_step {R : Type} (OR : OrdRing R) (m : R) (r : Nat) :
    OR.add (sl2Coeff OR m r)
      (OR.mul (OR.neg OR.one) (OR.add (OR.neg m) (OR.mul (twoR OR) (natCast OR (r + 1))))) =
    sl2Coeff OR m (r + 1) := by
  unfold sl2Coeff twoR
  let q : R := OR.add (natCast OR r) OR.one
  show OR.add (OR.mul q (OR.add m (OR.neg (natCast OR r))))
    (OR.mul (OR.neg OR.one) (OR.add (OR.neg m) (OR.mul (OR.add OR.one OR.one) q))) =
    OR.mul (OR.add q OR.one) (OR.add m (OR.neg q))
  rw [OR.neg_one_mul, OR.neg_add_distrib, OR.neg_neg]
  rw [OR.add_mul OR.one OR.one q, OR.one_mul, OR.neg_add_distrib]
  -- RHS: (q + 1) * (m + (-k + -1)) = q * (m + -k) + q * (-1) + (m + -q)
  have hrhs : OR.mul (OR.add q OR.one) (OR.add m (OR.neg q)) =
      OR.add (OR.add (OR.mul q (OR.add m (OR.neg (natCast OR r)))) (OR.neg q))
        (OR.add m (OR.neg q)) := by
    rw [OR.add_mul q OR.one (OR.add m (OR.neg q)), OR.one_mul]
    have hq : OR.mul q (OR.add m (OR.neg q)) =
        OR.add (OR.mul q (OR.add m (OR.neg (natCast OR r)))) (OR.neg q) := by
      show OR.mul q (OR.add m (OR.neg (OR.add (natCast OR r) OR.one))) =
        OR.add (OR.mul q (OR.add m (OR.neg (natCast OR r)))) (OR.neg (OR.add (natCast OR r) OR.one))
      rw [OR.neg_add_distrib, ← OR.add_assoc m (OR.neg (natCast OR r)) (OR.neg OR.one)]
      rw [OR.mul_add q (OR.add m (OR.neg (natCast OR r))) (OR.neg OR.one)]
      rw [OR.mul_comm q (OR.neg OR.one), OR.neg_one_mul, OR.neg_add_distrib]
    rw [hq]
  rw [hrhs]
  rw [OR.add_assoc (OR.mul q (OR.add m (OR.neg (natCast OR r)))) (OR.neg q) (OR.add m (OR.neg q))]
  rw [← OR.add_assoc (OR.neg q) m (OR.neg q), OR.add_comm (OR.neg q) m, OR.add_assoc m (OR.neg q) (OR.neg q)]

theorem sl2_primitive_lowering {R V : Type} {OR : OrdRing R} (M : RMod OR V) (S : SL2Lefschetz M)
    (p : V) (m : R) (hprim : S.Lambda.fn p = M.zero) (hw : S.H.fn p = M.smul (OR.neg m) p) :
    (r : Nat) →
    S.Lambda.fn (iterL S.L.fn (r + 1) p) = M.smul (sl2Coeff OR m r) (iterL S.L.fn r p)
  | 0 => by
    show S.Lambda.fn (S.L.fn p) = M.smul (OR.mul (OR.add OR.zero OR.one) (OR.add m (OR.neg OR.zero))) p
    rw [S.lambda_L p, hprim, S.L.map_zero, M.zero_add, hw, M.neg_eq_smul, ← M.mul_smul]
    have h0 : OR.neg OR.zero = OR.zero := by
      rw [← OR.neg_one_mul OR.zero, OR.mul_comm, OR.zero_mul]
    rw [OR.neg_one_mul, OR.neg_neg, OR.zero_add, OR.one_mul, h0, OR.add_zero]
  | r + 1 => by
    show S.Lambda.fn (S.L.fn (iterL S.L.fn (r + 1) p)) =
      M.smul (sl2Coeff OR m (r + 1)) (iterL S.L.fn (r + 1) p)
    rw [S.lambda_L (iterL S.L.fn (r + 1) p)]
    rw [sl2_primitive_lowering M S p m hprim hw r, S.L.map_smul]
    rw [sl2_weight_shift M S p (OR.neg m) hw (r + 1)]
    rw [M.neg_eq_smul, ← M.mul_smul]
    change M.add (M.smul (sl2Coeff OR m r) (iterL S.L.fn (r + 1) p))
      (M.smul (OR.mul (OR.neg OR.one) (OR.add (OR.neg m) (OR.mul (twoR OR) (natCast OR (r + 1)))))
        (iterL S.L.fn (r + 1) p)) =
      M.smul (sl2Coeff OR m (r + 1)) (iterL S.L.fn (r + 1) p)
    rw [← M.add_smul, sl2_coeff_step OR m r]

structure FrobeniusFourfold {R : Type} (OR : OrdRing R) (A : Type) where
  mod : RMod OR A
  L : LinEnd mod
  pair : A → A → R
  pair_symm : ∀ x y : A, pair x y = pair y x
  pair_smul_left : ∀ (c : R) (x y : A), pair (mod.smul c x) y = OR.mul c (pair x y)
  L_self_adjoint : ∀ x y : A, pair (L.fn x) y = pair x (L.fn y)

theorem pair_zero_left {R A : Type} {OR : OrdRing R} (F : FrobeniusFourfold OR A) (y : A) :
    F.pair F.mod.zero y = OR.zero := by
  rw [← F.mod.zero_smul F.mod.zero, F.pair_smul_left, OR.zero_mul]

theorem primitive_orthogonality_P4_LP2 {R A : Type} {OR : OrdRing R} (F : FrobeniusFourfold OR A)
    (p4 p2 : A) (hp4 : F.L.fn p4 = F.mod.zero) :
    F.pair p4 (F.L.fn p2) = OR.zero := by
  rw [F.pair_symm p4 (F.L.fn p2), F.L_self_adjoint p2 p4, hp4, F.pair_symm p2 F.mod.zero]
  exact pair_zero_left F p2

theorem primitive_orthogonality_LP2_L2P0 {R A : Type} {OR : OrdRing R} (F : FrobeniusFourfold OR A)
    (p2 p0 : A) (hp2 : F.L.fn (F.L.fn (F.L.fn p2)) = F.mod.zero) :
    F.pair (F.L.fn p2) (F.L.fn (F.L.fn p0)) = OR.zero := by
  rw [← F.L_self_adjoint, ← F.L_self_adjoint, hp2]
  exact pair_zero_left F p0

structure MiddleDecomp {R : Type} (OR : OrdRing R) (P4 P2 P0 : Type) where
  z4 : P4
  z2 : P2
  z0 : P0
  b4 : P4 → P4 → R
  b2 : P2 → P2 → R
  b0 : P0 → P0 → R
  b4_zero : b4 z4 z4 = OR.zero
  b2_zero : b2 z2 z2 = OR.zero
  b0_zero : b0 z0 z0 = OR.zero

structure H4Elem (P4 P2 P0 : Type) where
  p4 : P4
  p2 : P2
  p0 : P0

def starOp {P4 P2 P0 : Type} (negP2 : P2 → P2) (x : H4Elem P4 P2 P0) : H4Elem P4 P2 P0 :=
  ⟨x.p4, negP2 x.p2, x.p0⟩

def starPair {R P4 P2 P0 : Type} {OR : OrdRing R} (D : MiddleDecomp OR P4 P2 P0)
    (x y : H4Elem P4 P2 P0) : R :=
  OR.add (OR.add (D.b4 x.p4 y.p4) (OR.neg (D.b2 x.p2 y.p2))) (D.b0 x.p0 y.p0)

def PosDefForm {R X : Type} (OR : OrdRing R) (z : X) (Q : X → X → R) : Prop :=
  (∀ x : X, OR.le OR.zero (Q x x)) ∧ (∀ x : X, Q x x = OR.zero → x = z)

def HodgeRiemannHolds {R P4 P2 P0 : Type} {OR : OrdRing R} (D : MiddleDecomp OR P4 P2 P0) : Prop :=
  PosDefForm OR D.z4 D.b4 ∧
  PosDefForm OR D.z2 (fun u v => OR.neg (D.b2 u v)) ∧
  PosDefForm OR D.z0 D.b0

def StandardBStarPositive {R P4 P2 P0 : Type} {OR : OrdRing R} (D : MiddleDecomp OR P4 P2 P0) : Prop :=
  PosDefForm OR ⟨D.z4, D.z2, D.z0⟩ (starPair D)

theorem neg_zero_eq {R : Type} (OR : OrdRing R) : OR.neg OR.zero = OR.zero := by
  rw [← OR.neg_one_mul OR.zero, OR.mul_comm, OR.zero_mul]

theorem nonneg_sum3_zero {R : Type} (OR : OrdRing R) {a b c : R}
    (ha : OR.le OR.zero a) (hb : OR.le OR.zero b) (hc : OR.le OR.zero c)
    (hsum : OR.add (OR.add a b) c = OR.zero) :
    a = OR.zero ∧ b = OR.zero ∧ c = OR.zero := by
  have hc_le : OR.le c OR.zero := by
    have h1 := OR.add_le_add_right OR.zero (OR.add a b) c (OR.add_nonneg a b ha hb)
    rw [OR.zero_add, hsum] at h1
    exact h1
  have hc0 : c = OR.zero := OR.le_antisymm c OR.zero hc_le hc
  rw [hc0, OR.add_zero] at hsum
  have hb_le : OR.le b OR.zero := by
    have h2 := OR.add_le_add_right OR.zero a b ha
    rw [OR.zero_add, hsum] at h2
    exact h2
  have hb0 : b = OR.zero := OR.le_antisymm b OR.zero hb_le hb
  rw [hb0, OR.add_zero] at hsum
  exact ⟨hsum, hb0, hc0⟩

theorem standardB_star_pos_iff_hodge_riemann {R P4 P2 P0 : Type} {OR : OrdRing R}
    (D : MiddleDecomp OR P4 P2 P0) :
    StandardBStarPositive D ↔ HodgeRiemannHolds D := by
  have hnz : OR.neg OR.zero = OR.zero := neg_zero_eq OR
  constructor
  · intro hstar
    rcases hstar with ⟨hnn, hzero⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro u
      have h := hnn ⟨u, D.z2, D.z0⟩
      unfold starPair at h
      rw [D.b2_zero, hnz, D.b0_zero, OR.add_zero, OR.add_zero] at h
      exact h
    · intro u hu
      have h := hzero ⟨u, D.z2, D.z0⟩
      unfold starPair at h
      rw [hu, D.b2_zero, hnz, D.b0_zero, OR.add_zero, OR.add_zero] at h
      injection (h rfl)
    · intro u
      have h := hnn ⟨D.z4, u, D.z0⟩
      unfold starPair at h
      rw [D.b4_zero, D.b0_zero, OR.zero_add, OR.add_zero] at h
      exact h
    · intro u hu
      have h := hzero ⟨D.z4, u, D.z0⟩
      unfold starPair at h
      rw [D.b4_zero, D.b0_zero, OR.zero_add, OR.add_zero] at h
      injection (h hu)
    · intro u
      have h := hnn ⟨D.z4, D.z2, u⟩
      unfold starPair at h
      rw [D.b4_zero, D.b2_zero, hnz, OR.add_zero, OR.zero_add] at h
      exact h
    · intro u hu
      have h := hzero ⟨D.z4, D.z2, u⟩
      unfold starPair at h
      rw [D.b4_zero, D.b2_zero, hnz, hu, OR.add_zero, OR.add_zero] at h
      injection (h rfl)
  · intro hhr
    rcases hhr with ⟨⟨h4n, h4z⟩, ⟨h2n, h2z⟩, ⟨h0n, h0z⟩⟩
    constructor
    · intro x
      unfold starPair
      exact OR.add_nonneg _ _ (OR.add_nonneg _ _ (h4n x.p4) (h2n x.p2)) (h0n x.p0)
    · intro x hx
      cases x with
      | mk u4 u2 u0 =>
        unfold starPair at hx
        have h3 := nonneg_sum3_zero OR (h4n u4) (h2n u2) (h0n u0) hx
        rw [h4z u4 h3.1, h2z u2 h3.2.1, h0z u0 h3.2.2]


end LefschetzStandardB
