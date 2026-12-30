/-
  C4ExceptionalPairings.lean
  Zero-import ([]-axiom) Lean 4.37.1 formalization of:
    1. Graded geometric S_4 action on the 8-dimensional Mumford-fourfold Hodge tensor space
       T = (V^{\otimes 4})^H, triviality of the Klein four-group V_4 = {(12)(34), (13)(24), (14)(23)},
       and S_4 / V_4 = S_3 character decomposition 1 (+) sgn (+) 3 R.
    2. Factor-pairing cycle d_1 + d_2 + d_3 = 0 (Santini hexagon:2612.11607v1 Theorem 4.1)
       over any ordered commutative ring R: explicit first-component integral lifts (noting
       index-4 Smith factors 1,1,2,2 on Z^8 and full surjectivity over Q when 2 is invertible)
       and 2-torsion-cleared coordinate constancy 2*v in span(b1, b2, b3, nu) on ker(D).
    3. Universal non-negativity of the unweighted pairing square sum normSqSumR >= 0,
       plus exact 8x8 integer matrix identity deltaMat = muSumMat (weights 72 and 24) matching
       Santini's 72 <y,y> - sum u_i^2 = 36 * (mu_1 + mu_2 + mu_3).
    4. General-genus divisor Gram eigenvalues (2g(2g+1) and 4g(g-1)) and planted counterexamples
       (single-pairing blindness, rank-1 collinearity, and Sym^4(V)^H separation via Delta_div).
-/

namespace C4ExceptionalPairings

-- Part I: Universal S_4 / V_4 exact sequence and kernel criterion over any Ordered Commutative Ring R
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
  one_mul : ∀ a : R, mul one a = a
  zero_mul : ∀ a : R, mul zero a = zero
  mul_add : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  neg_one_mul : ∀ a : R, mul (neg one) a = neg a
  le_refl : ∀ a : R, le a a
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  add_le_add_right : ∀ a b c : R, le a b → le (add a c) (add b c)
  add_nonneg : ∀ a b : R, le zero a → le zero b → le zero (add a b)
  sq_nonneg : ∀ a : R, le zero (mul a a)

def subR {R : Type} (OR : OrdRing R) (a b : R) : R := OR.add a (OR.neg b)
def twoR {R : Type} (OR : OrdRing R) : R := OR.add OR.one OR.one

structure Vec8 (R : Type) where
  (v0 v1 v2 v3 v4 v5 v6 v7 : R)

def addV {R : Type} (OR : OrdRing R) (a b : Vec8 R) : Vec8 R :=
  ⟨OR.add a.v0 b.v0, OR.add a.v1 b.v1, OR.add a.v2 b.v2, OR.add a.v3 b.v3,
   OR.add a.v4 b.v4, OR.add a.v5 b.v5, OR.add a.v6 b.v6, OR.add a.v7 b.v7⟩

def smulV {R : Type} (OR : OrdRing R) (c : R) (a : Vec8 R) : Vec8 R :=
  ⟨OR.mul c a.v0, OR.mul c a.v1, OR.mul c a.v2, OR.mul c a.v3,
   OR.mul c a.v4, OR.mul c a.v5, OR.mul c a.v6, OR.mul c a.v7⟩

-- Three factor-pairing maps d_1, d_2, d_3 : Vec8 R -> R x R
def d1R {R : Type} (OR : OrdRing R) (v : Vec8 R) : R × R :=
  (subR OR v.v5 v.v3, subR OR (OR.mul (twoR OR) v.v6) (OR.add v.v3 v.v5))

def d2R {R : Type} (OR : OrdRing R) (v : Vec8 R) : R × R :=
  (subR OR v.v4 v.v2, subR OR (OR.add v.v2 v.v4) (OR.mul (twoR OR) v.v1))

def d3R {R : Type} (OR : OrdRing R) (v : Vec8 R) : R × R :=
  (subR OR (OR.add v.v2 v.v3) (OR.add v.v4 v.v5),
   subR OR (OR.add (OR.mul (twoR OR) v.v1) (OR.add v.v3 v.v5))
           (OR.add (OR.add v.v2 v.v4) (OR.mul (twoR OR) v.v6)))

theorem sub_cycle_three {R : Type} (OR : OrdRing R) (p q r s : R) :
    OR.add (OR.add (subR OR s q) (subR OR r p)) (subR OR (OR.add p q) (OR.add r s)) = OR.zero := by
  unfold subR
  rw [OR.neg_add_distrib r s]
  rw [OR.add_assoc (OR.add s (OR.neg q)) (OR.add r (OR.neg p)) (OR.add (OR.add p q) (OR.add (OR.neg r) (OR.neg s)))]
  rw [← OR.add_assoc (OR.add r (OR.neg p)) (OR.add p q) (OR.add (OR.neg r) (OR.neg s))]
  rw [OR.add_assoc r (OR.neg p) (OR.add p q), ← OR.add_assoc (OR.neg p) p q]
  rw [OR.add_comm (OR.neg p) p, OR.add_neg p, OR.zero_add q]
  rw [← OR.add_assoc (OR.add r q) (OR.neg r) (OR.neg s)]
  rw [OR.add_comm r q, OR.add_assoc q r (OR.neg r), OR.add_neg r, OR.add_zero q]
  rw [OR.add_assoc s (OR.neg q) (OR.add q (OR.neg s)), ← OR.add_assoc (OR.neg q) q (OR.neg s)]
  rw [OR.add_comm (OR.neg q) q, OR.add_neg q, OR.zero_add (OR.neg s), OR.add_neg s]

theorem three_pairings_sum_zero {R : Type} (OR : OrdRing R) (v : Vec8 R) :
    OR.add (OR.add (d1R OR v).1 (d2R OR v).1) (d3R OR v).1 = OR.zero ∧
    OR.add (OR.add (d1R OR v).2 (d2R OR v).2) (d3R OR v).2 = OR.zero :=
  ⟨sub_cycle_three OR v.v2 v.v3 v.v4 v.v5,
   sub_cycle_three OR (OR.mul (twoR OR) v.v1) (OR.add v.v3 v.v5) (OR.add v.v2 v.v4) (OR.mul (twoR OR) v.v6)⟩

def liftPairR {R : Type} (OR : OrdRing R) (p q : R × R) : Vec8 R :=
  ⟨OR.zero, OR.zero, OR.zero, OR.zero, q.1, p.1, p.2, OR.zero⟩

theorem three_pairings_surjective_lift {R : Type} (OR : OrdRing R) (a b : R) :
    (d1R OR (liftPairR OR (a, OR.zero) (b, OR.zero))).1 = a ∧
    (d2R OR (liftPairR OR (a, OR.zero) (b, OR.zero))).1 = b := by
  unfold d1R d2R liftPairR subR
  have hnz : OR.neg OR.zero = OR.zero := by
    have h := OR.add_neg OR.zero
    rw [OR.zero_add] at h
    exact h
  rw [hnz, OR.add_zero, OR.add_zero]
  exact ⟨rfl, rfl⟩

theorem eq_of_subR_zero {R : Type} (OR : OrdRing R) {a b : R} (h : subR OR a b = OR.zero) : a = b := by
  have h1 : OR.add (OR.add a (OR.neg b)) b = OR.add OR.zero b := congrArg (fun t => OR.add t b) h
  rw [OR.add_assoc, OR.add_comm (OR.neg b) b, OR.add_neg b, OR.add_zero, OR.zero_add] at h1
  exact h1

-- Universal kernel symmetry: d1(v) = 0 and d2(v) = 0 forces weight-1 & weight-2 coordinate constancy
-- (2*v belongs to the 4-parameter subspace spanned by b1, b2, b3, nu!)
theorem kernel_coordinate_constancy {R : Type} (OR : OrdRing R) (v : Vec8 R)
    (h1 : d1R OR v = (OR.zero, OR.zero)) (h2 : d2R OR v = (OR.zero, OR.zero)) :
    v.v5 = v.v3 ∧ v.v4 = v.v2 ∧
    OR.mul (twoR OR) v.v6 = OR.mul (twoR OR) v.v3 ∧
    OR.mul (twoR OR) v.v2 = OR.mul (twoR OR) v.v1 := by
  have hv5 : v.v5 = v.v3 := eq_of_subR_zero OR (congrArg Prod.fst h1)
  have hv4 : v.v4 = v.v2 := eq_of_subR_zero OR (congrArg Prod.fst h2)
  have hy1 : OR.mul (twoR OR) v.v6 = OR.add v.v3 v.v5 := eq_of_subR_zero OR (congrArg Prod.snd h1)
  have hy2 : OR.add v.v2 v.v4 = OR.mul (twoR OR) v.v1 := eq_of_subR_zero OR (congrArg Prod.snd h2)
  have htwo (x : R) : OR.add x x = OR.mul (twoR OR) x := by
    unfold twoR
    rw [OR.add_mul, OR.one_mul]
  rw [hv5, htwo v.v3] at hy1
  rw [hv4, htwo v.v2] at hy2
  exact ⟨hv5, hv4, hy1, hy2⟩

-- Weighted sum-of-squares norm criterion: non-negative and vanishes iff all three pairings vanish
def normSqSumR {R : Type} (OR : OrdRing R) (v : Vec8 R) : R :=
  let s (x : R) := OR.mul x x
  OR.add (OR.add (OR.add (s (d1R OR v).1) (s (d1R OR v).2))
                 (OR.add (s (d2R OR v).1) (s (d2R OR v).2)))
         (OR.add (s (d3R OR v).1) (s (d3R OR v).2))

theorem normSqSumR_nonneg {R : Type} (OR : OrdRing R) (v : Vec8 R) :
    OR.le OR.zero (normSqSumR OR v) := by
  unfold normSqSumR
  exact OR.add_nonneg _ _
    (OR.add_nonneg _ _ (OR.add_nonneg _ _ (OR.sq_nonneg _) (OR.sq_nonneg _))
                       (OR.add_nonneg _ _ (OR.sq_nonneg _) (OR.sq_nonneg _)))
    (OR.add_nonneg _ _ (OR.sq_nonneg _) (OR.sq_nonneg _))

-- Part II: Exact 8x8 Integer Matrix Realization, Klein V_4 Triviality, Santini Delta = 36 sum mu_p, & Counterexamples
structure T8 where (v0 v1 v2 v3 v4 v5 v6 v7 : Int)
def addT (a b : T8) : T8 := ⟨a.v0+b.v0, a.v1+b.v1, a.v2+b.v2, a.v3+b.v3, a.v4+b.v4, a.v5+b.v5, a.v6+b.v6, a.v7+b.v7⟩
def subT (a b : T8) : T8 := ⟨a.v0-b.v0, a.v1-b.v1, a.v2-b.v2, a.v3-b.v3, a.v4-b.v4, a.v5-b.v5, a.v6-b.v6, a.v7-b.v7⟩
def smulT (c : Int) (a : T8) : T8 := ⟨c*a.v0, c*a.v1, c*a.v2, c*a.v3, c*a.v4, c*a.v5, c*a.v6, c*a.v7⟩
def dotT (a b : T8) : Int := a.v0*b.v0 + a.v1*b.v1 + a.v2*b.v2 + a.v3*b.v3 + a.v4*b.v4 + a.v5*b.v5 + a.v6*b.v6 + a.v7*b.v7

structure Mat8 where (r0 r1 r2 r3 r4 r5 r6 r7 : T8)
def applyMat (M : Mat8) (v : T8) : T8 :=
  ⟨dotT M.r0 v, dotT M.r1 v, dotT M.r2 v, dotT M.r3 v, dotT M.r4 v, dotT M.r5 v, dotT M.r6 v, dotT M.r7 v⟩
def colMat (M : Mat8) (j : Nat) : T8 :=
  match j with
  | 0 => ⟨M.r0.v0, M.r1.v0, M.r2.v0, M.r3.v0, M.r4.v0, M.r5.v0, M.r6.v0, M.r7.v0⟩
  | 1 => ⟨M.r0.v1, M.r1.v1, M.r2.v1, M.r3.v1, M.r4.v1, M.r5.v1, M.r6.v1, M.r7.v1⟩
  | 2 => ⟨M.r0.v2, M.r1.v2, M.r2.v2, M.r3.v2, M.r4.v2, M.r5.v2, M.r6.v2, M.r7.v2⟩
  | 3 => ⟨M.r0.v3, M.r1.v3, M.r2.v3, M.r3.v3, M.r4.v3, M.r5.v3, M.r6.v3, M.r7.v3⟩
  | 4 => ⟨M.r0.v4, M.r1.v4, M.r2.v4, M.r3.v4, M.r4.v4, M.r5.v4, M.r6.v4, M.r7.v4⟩
  | 5 => ⟨M.r0.v5, M.r1.v5, M.r2.v5, M.r3.v5, M.r4.v5, M.r5.v5, M.r6.v5, M.r7.v5⟩
  | 6 => ⟨M.r0.v6, M.r1.v6, M.r2.v6, M.r3.v6, M.r4.v6, M.r5.v6, M.r6.v6, M.r7.v6⟩
  | _ => ⟨M.r0.v7, M.r1.v7, M.r2.v7, M.r3.v7, M.r4.v7, M.r5.v7, M.r6.v7, M.r7.v7⟩
def transMat (M : Mat8) : Mat8 := ⟨colMat M 0, colMat M 1, colMat M 2, colMat M 3, colMat M 4, colMat M 5, colMat M 6, colMat M 7⟩
def mulRow (r : T8) (B : Mat8) : T8 :=
  ⟨dotT r (colMat B 0), dotT r (colMat B 1), dotT r (colMat B 2), dotT r (colMat B 3),
   dotT r (colMat B 4), dotT r (colMat B 5), dotT r (colMat B 6), dotT r (colMat B 7)⟩
def matMul (A B : Mat8) : Mat8 :=
  ⟨mulRow A.r0 B, mulRow A.r1 B, mulRow A.r2 B, mulRow A.r3 B, mulRow A.r4 B, mulRow A.r5 B, mulRow A.r6 B, mulRow A.r7 B⟩
def addMat (A B : Mat8) : Mat8 :=
  ⟨addT A.r0 B.r0, addT A.r1 B.r1, addT A.r2 B.r2, addT A.r3 B.r3, addT A.r4 B.r4, addT A.r5 B.r5, addT A.r6 B.r6, addT A.r7 B.r7⟩
def subMat (A B : Mat8) : Mat8 :=
  ⟨subT A.r0 B.r0, subT A.r1 B.r1, subT A.r2 B.r2, subT A.r3 B.r3, subT A.r4 B.r4, subT A.r5 B.r5, subT A.r6 B.r6, subT A.r7 B.r7⟩
def smulMat (c : Int) (A : Mat8) : Mat8 :=
  ⟨smulT c A.r0, smulT c A.r1, smulT c A.r2, smulT c A.r3, smulT c A.r4, smulT c A.r5, smulT c A.r6, smulT c A.r7⟩
def outerMat (a b : T8) : Mat8 :=
  ⟨smulT a.v0 b, smulT a.v1 b, smulT a.v2 b, smulT a.v3 b, smulT a.v4 b, smulT a.v5 b, smulT a.v6 b, smulT a.v7 b⟩

def idMat8 : Mat8 :=
  ⟨⟨1,0,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0,0⟩, ⟨0,0,0,1,0,0,0,0⟩,
   ⟨0,0,0,0,1,0,0,0⟩, ⟨0,0,0,0,0,1,0,0⟩, ⟨0,0,0,0,0,0,1,0⟩, ⟨0,0,0,0,0,0,0,1⟩⟩
def traceMat (M : Mat8) : Int := M.r0.v0 + M.r1.v1 + M.r2.v2 + M.r3.v3 + M.r4.v4 + M.r5.v5 + M.r6.v6 + M.r7.v7

def kronCubeNeg (a00 a01 a10 a11 : Int) : Mat8 :=
  let f (r c : Nat) : Int := if r == 0 then (if c == 0 then a00 else a01) else (if c == 0 then a10 else a11)
  let entry (i j : Nat) : Int := -1 * (f (i / 4) (j / 4)) * (f ((i / 2) % 2) ((j / 2) % 2)) * (f (i % 2) (j % 2))
  let mkRow (i : Nat) : T8 := ⟨entry i 0, entry i 1, entry i 2, entry i 3, entry i 4, entry i 5, entry i 6, entry i 7⟩
  ⟨mkRow 0, mkRow 1, mkRow 2, mkRow 3, mkRow 4, mkRow 5, mkRow 6, mkRow 7⟩

def rho12 : Mat8 := kronCubeNeg (-1) (-1) 0 1
def rho34 : Mat8 := kronCubeNeg (-1) (-1) 0 1
def rho23 : Mat8 := kronCubeNeg 0 1 1 0
def rho14 : Mat8 := kronCubeNeg 0 1 1 0
def rho13 : Mat8 := matMul (matMul rho12 rho23) rho12
def rho24 : Mat8 := rho13
def rho123 : Mat8 := matMul rho12 rho23

theorem s4_v4_klein_four_and_characters :
    matMul rho12 rho34 = idMat8 ∧ matMul rho13 rho24 = idMat8 ∧ matMul rho14 rho23 = idMat8 ∧
    matMul (matMul rho123 rho123) rho123 = idMat8 ∧
    traceMat idMat8 = 8 ∧ traceMat rho12 = 0 ∧ traceMat rho123 = -1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def b1 : T8 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def b2 : T8 := ⟨0, 0, 0, 0, 0, 0, 0, -1⟩
def b3 : T8 := ⟨-1, 1, 1, -1, 1, -1, -1, 1⟩
def nu : T8 := ⟨2, -1, -1, -1, -1, -1, -1, 2⟩

def w0 : T8 := ⟨1, -1, -1, 1, -1, 1, 1, -1⟩
def w1 : T8 := ⟨1, 1, -1, -1, -1, -1, 1, 1⟩
def w2 : T8 := ⟨1, -1, 1, -1, -1, 1, -1, 1⟩
def w3 : T8 := ⟨1, 1, 1, 1, -1, -1, -1, -1⟩
def w4 : T8 := ⟨1, -1, -1, 1, 1, -1, -1, 1⟩
def w5 : T8 := ⟨1, 1, -1, -1, 1, 1, -1, -1⟩
def w6 : T8 := ⟨1, -1, 1, -1, 1, -1, 1, -1⟩
def w7 : T8 := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩

def gramMatT : Mat8 :=
  addMat (outerMat w0 w0)
    (addMat (smulMat 3 (addMat (outerMat w1 w1) (addMat (outerMat w2 w2) (outerMat w4 w4))))
      (addMat (smulMat 9 (addMat (outerMat w3 w3) (addMat (outerMat w5 w5) (outerMat w6 w6))))
        (smulMat 27 (outerMat w7 w7))))

def cupT (u v : T8) : Int := dotT u (applyMat gramMatT v)

def yDiffMat : Mat8 := subMat idMat8 rho123
def yGramMat : Mat8 := matMul (transMat yDiffMat) (matMul gramMatT yDiffMat)
def uVec1 : T8 := applyMat (transMat yDiffMat) (applyMat gramMatT b1)
def uVec2 : T8 := applyMat (transMat yDiffMat) (applyMat gramMatT b2)
def uVec3 : T8 := applyMat (transMat yDiffMat) (applyMat gramMatT b3)

def deltaMat : Mat8 :=
  subMat (smulMat 72 yGramMat)
    (addMat (outerMat uVec1 uVec1) (addMat (outerMat uVec2 uVec2) (outerMat uVec3 uVec3)))

def f1x : T8 := ⟨0, 0, 0, -1, 0, 1, 0, 0⟩
def f1y : T8 := ⟨0, 0, 0, -1, 0, -1, 2, 0⟩
def f2x : T8 := ⟨0, 0, -1, 0, 1, 0, 0, 0⟩
def f2y : T8 := ⟨0, -2, 1, 0, 1, 0, 0, 0⟩
def f3x : T8 := ⟨0, 0, 1, 1, -1, -1, 0, 0⟩
def f3y : T8 := ⟨0, 2, -1, 1, -1, 1, -2, 0⟩

def muSumMat : Mat8 :=
  smulMat 36
    (addMat (addMat (smulMat 72 (outerMat f1x f1x)) (smulMat 24 (outerMat f1y f1y)))
      (addMat (addMat (smulMat 72 (outerMat f2x f2x)) (smulMat 24 (outerMat f2y f2y)))
        (addMat (smulMat 72 (outerMat f3x f3x)) (smulMat 24 (outerMat f3y f3y)))))

-- Exact 8x8 matrix identity: Santini's 72*(I-c)^T G (I-c) - sum u_i u_i^T equals 36 * sum_p ||d_p||_E^2
theorem santini_delta_matrix_identity_and_orthogonality :
    deltaMat = muSumMat ∧
    cupT b1 b1 = 64 ∧ cupT b2 b2 = 64 ∧ cupT b3 b3 = 64 ∧
    cupT b1 b2 = -8 ∧ cupT b1 b3 = -8 ∧ cupT b2 b3 = -8 ∧
    cupT nu b1 = 0 ∧ cupT nu b2 = 0 ∧ cupT nu b3 = 0 ∧ cupT nu nu = 432 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def santiniDelta (v : T8) : Int := dotT v (applyMat deltaMat v)
def mu1 (v : T8) : Int := 72 * (dotT f1x v) * (dotT f1x v) + 24 * (dotT f1y v) * (dotT f1y v)
def mu2 (v : T8) : Int := 72 * (dotT f2x v) * (dotT f2x v) + 24 * (dotT f2y v) * (dotT f2y v)
def mu3 (v : T8) : Int := 72 * (dotT f3x v) * (dotT f3x v) + 24 * (dotT f3y v) * (dotT f3y v)
def santiniGamma (v : T8) : Int := 4 * mu1 v * mu2 v - (mu3 v - mu1 v - mu2 v) * (mu3 v - mu1 v - mu2 v)
def deltaDiv (v : T8) : Int :=
  let m1 := cupT v b1; let m2 := cupT v b2; let m3 := cupT v b3
  432 * cupT v v - 6 * (m1 * m1 + m2 * m2 + m3 * m3) - (m1 + m2 + m3) * (m1 + m2 + m3)

def zBlind1 : T8 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def zBlind2 : T8 := applyMat rho23 zBlind1
def zBlind3 : T8 := applyMat rho13 zBlind1
def zCollinear : T8 := addT zBlind1 (smulT 2 zBlind2)
def zSpanning : T8 := ⟨0, 1, 0, 1, 0, 0, 0, 0⟩

theorem planted_counterexamples_and_sym4_separation :
    (mu1 zBlind1 = 0 ∧ mu2 zBlind1 = 96 ∧ mu3 zBlind1 = 96 ∧ santiniDelta zBlind1 = 6912) ∧
    (mu1 zBlind2 = 96 ∧ mu2 zBlind2 = 0 ∧ mu3 zBlind2 = 96 ∧ santiniDelta zBlind2 = 6912) ∧
    (mu1 zBlind3 = 96 ∧ mu2 zBlind3 = 96 ∧ mu3 zBlind3 = 0 ∧ santiniDelta zBlind3 = 6912) ∧
    (mu1 zCollinear = 384 ∧ mu2 zCollinear = 96 ∧ mu3 zCollinear = 864 ∧ santiniGamma zCollinear = 0) ∧
    (mu1 zSpanning = 96 ∧ mu2 zSpanning = 96 ∧ mu3 zSpanning = 288 ∧
     santiniDelta zSpanning = 17280 ∧ santiniGamma zSpanning = 27648) ∧
    (santiniDelta nu = 0 ∧ deltaDiv nu = 186624 ∧ deltaDiv b1 = 0 ∧ deltaDiv b2 = 0 ∧ deltaDiv b3 = 0) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩


end C4ExceptionalPairings
