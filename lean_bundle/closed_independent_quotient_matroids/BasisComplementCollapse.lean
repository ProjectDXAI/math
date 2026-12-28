/-
Paper XXV Leaf 7 of 13: Max-Degree-First Shell Edge & Odd-Cycle Budgets,
Complementary M0 & Edmonds Cancellation, 5-Line Basis-Complement Submodular
Collapse, and Exact 3-Shell Nested Filtration & Independent-Union Conservation.

Standalone zero-explicit-import (implicit Init), <= 250 active LOC,
literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXV.BasisComplementCollapse

private theorem zero_le_p (n : Nat) : 0 <= n := by induction n with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
private theorem add_le_add_left_p (k : Nat) {a b : Nat} (h : a <= b) : k + a <= k + b := by induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (k : Nat) : a + k <= b + k := by rw [Nat.add_comm a k, Nat.add_comm b k]; exact add_le_add_left_p k h
private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := Nat.le_trans (add_le_add_right_p h1 c) (add_le_add_left_p b h2)
private theorem le_add_right_p (a b : Nat) : a <= a + b := by induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem le_add_left_p (a b : Nat) : b <= a + b := by rw [Nat.add_comm]; exact le_add_right_p b a
private theorem le_of_add_le_add_right_p : ∀ {a b c : Nat}, a + c <= b + c -> a <= b
  | _, _, 0, h => by rw [Nat.add_zero, Nat.add_zero] at h; exact h | _, _, _ + 1, h => le_of_add_le_add_right_p (Nat.le_of_succ_le_succ h)
private theorem le_of_add_le_add_left_p {a b c : Nat} (h : c + a <= c + b) : a <= b := by rw [Nat.add_comm c a, Nat.add_comm c b] at h; exact le_of_add_le_add_right_p h
private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : ∃ d, a + d = b := by
  induction h with | refl => exact ⟨0, Nat.add_zero a⟩ | step _ ih => cases ih with | intro d hd => exact ⟨d + 1, by rw [← Nat.add_assoc, hd]⟩
private theorem mul_le_mul_left_p (k : Nat) {a b : Nat} (h : a <= b) : k * a <= k * b := by
  induction k with | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact add_le_add_p ih h
private theorem mul_le_mul_right_p {a b : Nat} (h : a <= b) (k : Nat) : a * k <= b * k := by rw [Nat.mul_comm a k, Nat.mul_comm b k]; exact mul_le_mul_left_p k h
private theorem mul_le_mul_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a * c <= b * d := Nat.le_trans (mul_le_mul_right_p h1 c) (mul_le_mul_left_p b h2)
private theorem le_of_mul_le_mul_left_p {k a b : Nat} (hk : 1 <= k) (h : k * a <= k * b) : a <= b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
      cases exists_add_of_le_p hba with
      | intro d hd =>
          cases d with
          | zero => rw [Nat.add_zero] at hd; rw [← hd]; exact Nat.le.refl
          | succ d' =>
              rw [← hd, Nat.left_distrib] at h
              have h2 : k * b + k * (d' + 1) <= k * b + 0 := by rw [Nat.add_zero]; exact h
              have hpos : 1 <= k * (d' + 1) := by have h1 := mul_le_mul_p hk (succ_le_succ_p (zero_le_p d')); rw [Nat.one_mul] at h1; exact h1
              exact absurd (Nat.le_trans hpos (le_of_add_le_add_left_p h2)) (Nat.not_succ_le_zero 0)
private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction a with | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul] | succ _ ih => rw [Nat.succ_mul, right_distrib_p, Nat.succ_mul, ih]
private theorem mul_left_comm_p (a b c : Nat) : a * (b * c) = b * (a * c) := by rw [← mul_assoc_p, Nat.mul_comm a b, mul_assoc_p]
private theorem add_right_comm_p (a b c : Nat) : a + b + c = a + c + b := by rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]
private theorem two_mul_p (a : Nat) : 2 * a = a + a := by rw [Nat.succ_mul 1 a, Nat.one_mul a]
private theorem nat_eq_of_beq_true : ∀ {a b : Nat}, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => by cases h | _ + 1, 0, h => by cases h | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq_true h)
private theorem nat_le_of_ble_true : ∀ {a b : Nat}, Nat.ble a b = true -> a <= b
  | 0, b, _ => zero_le_p b | _ + 1, 0, h => by cases h | _ + 1, _ + 1, h => succ_le_succ_p (nat_le_of_ble_true h)

namespace Internal
inductive PExpr where | c : Nat -> PExpr | v : Nat -> PExpr | add : PExpr -> PExpr -> PExpr | mul : PExpr -> PExpr -> PExpr
instance : Add PExpr := ⟨PExpr.add⟩
instance : Mul PExpr := ⟨PExpr.mul⟩
instance (n : Nat) : OfNat PExpr n := ⟨PExpr.c n⟩
def PExpr.eval (env : Nat -> Nat) : PExpr -> Nat
  | .c k => k | .v i => env i | .add a b => a.eval env + b.eval env | .mul a b => a.eval env * b.eval env
abbrev Mono := List Nat
abbrev Poly := List (Nat × Mono)
def insertVar (x : Nat) : Mono -> Mono | [] => [x] | y :: ys => match Nat.ble x y with | true => x :: y :: ys | false => y :: insertVar x ys
def mergeVars : Mono -> Mono -> Mono | [], ys => ys | x :: xs, ys => insertVar x (mergeVars xs ys)
def eqVars : Mono -> Mono -> Bool
  | [], [] => true | [], _ :: _ => false | _ :: _, [] => false | x :: xs, y :: ys => match Nat.beq x y with | true => eqVars xs ys | false => false
def ltVars : Mono -> Mono -> Bool
  | [], [] => false | [], _ :: _ => true | _ :: _, [] => false | x :: xs, y :: ys => match Nat.beq x y with | true => ltVars xs ys | false => Nat.ble x y
def insertTermPos (k : Nat) (vs : Mono) : Poly -> Poly
  | [] => [(k, vs)]
  | (k2, vs2) :: tl => match eqVars vs vs2 with | true => (k + k2, vs2) :: tl | false => match ltVars vs vs2 with | true => (k, vs) :: (k2, vs2) :: tl | false => (k2, vs2) :: insertTermPos k vs tl
def insertTerm : Nat -> Mono -> Poly -> Poly | 0, _, p => p | k + 1, vs, p => insertTermPos (k + 1) vs p
def addPoly : Poly -> Poly -> Poly | [], q => q | (k, vs) :: p, q => insertTerm k vs (addPoly p q)
def mulTermPoly (k : Nat) (vs : Mono) : Poly -> Poly | [] => [] | (k2, vs2) :: tl => insertTerm (k * k2) (mergeVars vs vs2) (mulTermPoly k vs tl)
def mulPoly : Poly -> Poly -> Poly | [], _ => [] | (k, vs) :: p, q => addPoly (mulTermPoly k vs q) (mulPoly p q)
def normExpr : PExpr -> Poly
  | .c 0 => [] | .c (k + 1) => [(k + 1, [])] | .v i => [(1, [i])] | .add a b => addPoly (normExpr a) (normExpr b) | .mul a b => mulPoly (normExpr a) (normExpr b)
def evalVars (env : Nat -> Nat) : Mono -> Nat | [] => 1 | x :: xs => env x * evalVars env xs
def evalPoly (env : Nat -> Nat) : Poly -> Nat | [] => 0 | (k, vs) :: tl => k * evalVars env vs + evalPoly env tl
def polyLeAux : Poly -> Poly -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | (k2, vs2) :: qtl, p =>
      match p with
      | [] => true
      | (k1, vs1) :: ptl =>
          match eqVars vs1 vs2 with
          | true => match Nat.ble k1 k2 with | true => polyLeAux qtl ptl | false => false
          | false => match ltVars vs2 vs1 with | true => polyLeAux qtl ((k1, vs1) :: ptl) | false => false
def polyLe (p q : Poly) : Bool := polyLeAux q p

private theorem eqVars_sound : ∀ {xs ys : Mono}, eqVars xs ys = true -> xs = ys
  | [], [], _ => rfl | [], _ :: _, h => by cases h | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by dsimp [eqVars] at h; cases hxy : Nat.beq x y with | false => rw [hxy] at h; cases h | true => rw [hxy] at h; rw [nat_eq_of_beq_true hxy, eqVars_sound h]
private theorem evalVars_insertVar (env : Nat -> Nat) (x : Nat) (ys : Mono) : evalVars env (insertVar x ys) = env x * evalVars env ys := by
  induction ys with | nil => rfl | cons y ys ih => dsimp [insertVar]; cases Nat.ble x y with | true => rfl | false => dsimp [evalVars]; rw [ih, mul_left_comm_p]
private theorem evalVars_mergeVars (env : Nat -> Nat) (xs ys : Mono) : evalVars env (mergeVars xs ys) = evalVars env xs * evalVars env ys := by
  induction xs with | nil => dsimp [mergeVars, evalVars]; rw [Nat.one_mul] | cons x xs ih => dsimp [mergeVars, evalVars]; rw [evalVars_insertVar, ih, mul_assoc_p]
private theorem evalPoly_insertTermPos (env : Nat -> Nat) (k : Nat) (vs : Mono) (p : Poly) :
    evalPoly env (insertTermPos k vs p) = k * evalVars env vs + evalPoly env p := by
  induction p with | nil => rfl | cons hd tl ih => cases hd with | mk k2 vs2 =>
    dsimp [insertTermPos]; cases heq : eqVars vs vs2 with
    | true => dsimp [evalPoly]; rw [eqVars_sound heq, right_distrib_p, Nat.add_assoc]
    | false => cases ltVars vs vs2 with | true => rfl | false => dsimp [evalPoly]; rw [ih, ← Nat.add_assoc, Nat.add_comm (k2 * evalVars env vs2), Nat.add_assoc]
private theorem evalPoly_insertTerm (env : Nat -> Nat) (k : Nat) (vs : Mono) (p : Poly) :
    evalPoly env (insertTerm k vs p) = k * evalVars env vs + evalPoly env p := by
  cases k with | zero => dsimp [insertTerm]; rw [Nat.zero_mul, Nat.zero_add] | succ k' => exact evalPoly_insertTermPos env (k' + 1) vs p
private theorem evalPoly_addPoly (env : Nat -> Nat) (p q : Poly) : evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with | nil => dsimp [addPoly, evalPoly]; rw [Nat.zero_add] | cons hd tl ih => cases hd with | mk k vs => dsimp [addPoly, evalPoly]; rw [evalPoly_insertTerm, ih, Nat.add_assoc]
private theorem evalPoly_mulTermPoly (env : Nat -> Nat) (k : Nat) (vs : Mono) (q : Poly) :
    evalPoly env (mulTermPoly k vs q) = (k * evalVars env vs) * evalPoly env q := by
  induction q with | nil => rfl | cons hd tl ih => cases hd with | mk k2 vs2 =>
    dsimp [mulTermPoly, evalPoly]; rw [evalPoly_insertTerm, evalVars_mergeVars, ih, Nat.left_distrib]
    rw [mul_assoc_p k k2, ← mul_assoc_p k2 (evalVars env vs), Nat.mul_comm k2 (evalVars env vs), mul_assoc_p, ← mul_assoc_p]
private theorem evalPoly_mulPoly (env : Nat -> Nat) (p q : Poly) : evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with | nil => dsimp [mulPoly, evalPoly]; rw [Nat.zero_mul] | cons hd tl ih => cases hd with | mk k vs => dsimp [mulPoly, evalPoly]; rw [evalPoly_addPoly, evalPoly_mulTermPoly, ih, right_distrib_p]
private theorem evalPoly_normExpr (env : Nat -> Nat) (e : PExpr) : evalPoly env (normExpr e) = e.eval env := by
  induction e with
  | c k => cases k with | zero => rfl | succ _ => dsimp [normExpr, evalPoly, evalVars, PExpr.eval]; rw [Nat.mul_one, Nat.add_zero]
  | v _ => dsimp [normExpr, evalPoly, evalVars, PExpr.eval]; rw [Nat.one_mul, Nat.mul_one]
  | add _ _ iha ihb => dsimp [normExpr, PExpr.eval]; rw [evalPoly_addPoly, iha, ihb]
  | mul _ _ iha ihb => dsimp [normExpr, PExpr.eval]; rw [evalPoly_mulPoly, iha, ihb]
private theorem polyLe_sound (env : Nat -> Nat) (p q : Poly) (h : polyLe p q = true) : evalPoly env p <= evalPoly env q := by
  dsimp [polyLe] at h; induction q generalizing p with
  | nil => cases p with | nil => exact Nat.le.refl | cons _ _ => dsimp [polyLeAux] at h; cases h
  | cons qhd qtl ihq => cases p with | nil => exact zero_le_p _ | cons phd ptl =>
      cases phd with | mk k1 vs1 => cases qhd with | mk k2 vs2 =>
        dsimp [polyLeAux] at h; cases heq : eqVars vs1 vs2 with
        | true => rw [heq] at h; cases hble : Nat.ble k1 k2 with | false => rw [hble] at h; cases h | true => rw [hble] at h; dsimp [evalPoly]; rw [eqVars_sound heq]; exact add_le_add_p (mul_le_mul_right_p (nat_le_of_ble_true hble) _) (ihq ptl h)
        | false => rw [heq] at h; cases hlt : ltVars vs2 vs1 with | false => rw [hlt] at h; cases h | true => rw [hlt] at h; dsimp [evalPoly]; exact Nat.le_trans (ihq _ h) (le_add_left_p _ _)
private theorem pexpr_eq_of_norm (env : Nat -> Nat) (a b : PExpr) (h : normExpr a = normExpr b) : PExpr.eval env a = PExpr.eval env b := by
  rw [← evalPoly_normExpr env a, ← evalPoly_normExpr env b, h]
private theorem pexpr_le_of_norm (env : Nat -> Nat) (a b : PExpr) (h : polyLe (normExpr a) (normExpr b) = true) : PExpr.eval env a <= PExpr.eval env b := by
  rw [← evalPoly_normExpr env a, ← evalPoly_normExpr env b]; exact polyLe_sound env _ _ h
end Internal

open Internal
private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def p10_core_pair : PExpr × PExpr :=
  let pS := pv 0; let pDU := pv 1; let pHF := pv 2; let pHZ := pv 3; let pWG := pv 4
  let pR := pS + pDU + pHF + pHZ + pWG; let pRG := pS + pHF + pHZ
  let pB0 := pR * pR + pR * pS + pDU * (pR + pDU)
  (pB0 + 2 * pR * (pHZ + pWG) + pR * pHF, (2 * pR * pR + pDU * (pDU + pHZ + pWG) + pWG * (pHZ + pWG)) + (pHZ + pWG) * pRG)
private theorem p10_core_ok : normExpr p10_core_pair.1 = normExpr p10_core_pair.2 := rfl

private def p10_neg_pair : PExpr × PExpr :=
  let pRall := pv 0; let pH2 := pv 1; let pH3 := pv 2; let pH4 := pv 3
  let pD2 := pv 4; let pD3 := pv 5; let pD4 := pv 6; let pWG := pv 7
  let pR2 := pRall + pH2; let pR3 := pR2 + pH3; let pRG := pR3 + pH4; let pHZ := pH2 + pH3 + pH4
  let pDef := pH2 * (pD2 + pD3 + pD4) + pH3 * (pD3 + pD4) + pH4 * pD4
  (pH2 * ((pH2 + pD2) + (pH3 + pD3) + (pH4 + pD4) + pRall) + pH3 * ((pH3 + pD3) + (pH4 + pD4) + pR2) + pH4 * ((pH4 + pD4) + pR3) + pWG * pRG,
   (pHZ + pWG) * pRG + pDef)
private theorem p10_neg_ok : normExpr p10_neg_pair.1 = normExpr p10_neg_pair.2 := rfl

private def p11_neg_pair : PExpr × PExpr :=
  let pRall := pv 0; let pX2 := pv 1; let pX3 := pv 2; let pX4 := pv 3
  let pD2 := pv 4; let pD3 := pv 5; let pD4 := pv 6; let pG := pv 7; let pDB := pv 8; let pWG := pv 9
  let pXZ := pX2 + pX3 + pX4; let pHZ := pXZ + pG
  let pR2s := pRall + pX2; let pR3s := pR2s + pX3; let pR4s := pR3s + pX4; let pRG := pR4s + pG; let pBc := pG + pDB
  let pDef := pX2 * (pD2 + pD3 + pD4) + pX3 * (pD3 + pD4) + pX4 * pD4 + pHZ * pDB
  (pX2 * (pXZ + pBc + pD2 + pD3 + pD4 + pRall) + pX3 * (pX3 + pX4 + pBc + pD3 + pD4 + pR2s) + pX4 * (pX4 + pBc + pD4 + pR3s) + pG * (pBc + pR4s) + pWG * pRG,
   (pHZ + pWG) * pRG + pDef)
private theorem p11_neg_ok : normExpr p11_neg_pair.1 = normExpr p11_neg_pair.2 := rfl

/-- Theorem 1 (Max-Degree-First Shell Edge Budget & Odd-Cycle Rank Bounds). -/
theorem maxdeg_shell_edge_and_odd_cycle_bounds
    (z2 zge3 ege3 ef dL Np R0 s hF h2 Rall : Nat)
    (h_bud : 2 * z2 + ef + ege3 <= dL) (h_3zge3 : 3 * zge3 <= ege3)
    (h_2z2 : 2 * z2 <= Np) (h_Np : Np <= 2 * ef)
    (h_Rall_ub : Rall <= R0 + Np) (h_Rall_eq : Rall = s + hF) (h_V0Z2 : R0 + h2 <= s) :
    z2 <= ef /\ 3 * (z2 + zge3) <= dL /\ 2 * (z2 + zge3) + ef <= dL /\
    3 * (z2 + zge3) + 2 * ef <= 2 * dL /\ s + hF <= R0 + Np /\ R0 + h2 <= s := by
  have hz2 : z2 <= ef := le_of_mul_le_mul_left_p (Nat.le.step Nat.le.refl) (Nat.le_trans h_2z2 h_Np)
  let env : Nat -> Nat | 0 => z2 | 1 => zge3 | 2 => ef | _ => ege3
  have h1 : 3 * (z2 + zge3) <= (2 * z2 + z2) + 3 * zge3 := pexpr_le_of_norm env (3 * (pv 0 + pv 1)) ((2 * pv 0 + pv 0) + 3 * pv 1) rfl
  have h2z : 2 * zge3 <= ege3 := Nat.le_trans (mul_le_mul_right_p (Nat.le.step Nat.le.refl) zge3) h_3zge3
  have h2 : 2 * (z2 + zge3) + ef <= 2 * z2 + ef + 2 * zge3 := pexpr_le_of_norm env (2 * (pv 0 + pv 1) + pv 2) (2 * pv 0 + pv 2 + 2 * pv 1) rfl
  have h3 : 3 * (z2 + zge3) + 2 * ef <= 2 * (2 * z2 + ef + 3 * zge3) := pexpr_le_of_norm env (3 * (pv 0 + pv 1) + 2 * pv 2) (2 * (2 * pv 0 + pv 2 + 3 * pv 1)) rfl
  have hbud3 : 2 * z2 + ef + 3 * zge3 <= dL := Nat.le_trans (add_le_add_left_p _ h_3zge3) h_bud
  exact ⟨hz2, Nat.le_trans h1 (Nat.le_trans (add_le_add_p (add_le_add_left_p (2 * z2) hz2) h_3zge3) h_bud),
         Nat.le_trans h2 (Nat.le_trans (add_le_add_left_p (2 * z2 + ef) h2z) h_bud),
         Nat.le_trans h3 (mul_le_mul_left_p 2 hbud3), by rw [← h_Rall_eq]; exact h_Rall_ub, h_V0Z2⟩

/-- Theorem 2 (Complementary M0 & Edmonds Np-Cancellation: 2*b_s + b_ed <= 3*z + 3*s + 2*e_f + t). -/
theorem complementary_M0_and_edmonds_cancellation
    (bs bed z mAB Np s ef t : Nat)
    (h_bs : bs <= z + mAB + s) (h_mAB : 2 * mAB <= Np) (h_ed : bed + Np <= z + s + 2 * ef + t) :
    2 * bs + bed <= 3 * z + 3 * s + 2 * ef + t := by
  have h2bs : 2 * bs <= 2 * z + Np + 2 * s := by
    have h1 := mul_le_mul_left_p 2 h_bs; rw [Nat.left_distrib 2 (z + mAB) s, Nat.left_distrib 2 z mAB] at h1
    exact Nat.le_trans h1 (add_le_add_right_p (add_le_add_left_p (2 * z) h_mAB) (2 * s))
  have hsum := add_le_add_p h2bs h_ed
  let env : Nat -> Nat | 0 => z | 1 => Np | 2 => s | 3 => ef | _ => t
  have hrhs : (2 * z + Np + 2 * s) + (z + s + 2 * ef + t) = (3 * z + 3 * s + 2 * ef + t) + Np :=
    pexpr_eq_of_norm env ((2 * pv 0 + pv 1 + 2 * pv 2) + (pv 0 + pv 2 + 2 * pv 3 + pv 4)) ((3 * pv 0 + 3 * pv 2 + 2 * pv 3 + pv 4) + pv 1) rfl
  rw [← Nat.add_assoc (2 * bs) bed Np, hrhs] at hsum; exact le_of_add_le_add_right_p hsum

/-- Theorem 3 (5-Line Basis-Complement Submodular Collapse & Slope-1 / Slope-2 Drops). -/
theorem basis_complement_collapse_and_slopes
    (RI q RW s b_sq z mAB R0 : Nat)
    (h_submod : (RI + q) + RW <= RI + s) (h_m1 : b_sq <= z + mAB + 2 * q + RW) (h_m2 : b_sq + R0 <= z + s + 3 * q + RW) :
    RW + q <= s /\ b_sq <= z + mAB + s + q /\ b_sq + R0 <= z + 2 * s + 2 * q := by
  have h_RW : RW + q <= s := le_of_add_le_add_left_p (c := RI) (by rw [Nat.add_comm RW q, ← Nat.add_assoc]; exact h_submod)
  have h1 : b_sq <= z + mAB + s + q := by
    rw [two_mul_p q, ← Nat.add_assoc (z + mAB) q q, Nat.add_assoc (z + mAB + q) q RW, Nat.add_comm q RW] at h_m1
    have hb := add_le_add_left_p (z + mAB + q) h_RW; rw [add_right_comm_p (z + mAB) q s] at hb; exact Nat.le_trans h_m1 hb
  have h2 : b_sq + R0 <= z + 2 * s + 2 * q := by
    rw [Nat.succ_mul 2 q, ← Nat.add_assoc (z + s) (2 * q) q, Nat.add_assoc (z + s + 2 * q) q RW, Nat.add_comm q RW] at h_m2
    have hb := add_le_add_left_p (z + s + 2 * q) h_RW
    rw [add_right_comm_p (z + s) (2 * q) s, Nat.add_assoc z s s, ← two_mul_p s] at hb; exact Nat.le_trans h_m2 hb
  exact ⟨h_RW, h1, h2⟩

/-- Theorem 4 (Exact 3-Shell Nested Filtration Conservation Identity). -/
theorem exact_nested_filtration_3shell_identity (s dU hF h2 h3 h4 d2 d3 d4 wG : Nat) :
    let hZ := h2 + h3 + h4; let r := s + dU + hF + hZ + wG
    let Rall := s + hF; let R2 := Rall + h2; let R3 := R2 + h3; let RG := R3 + h4
    let B0 := r * r + r * s + dU * (r + dU); let def_f := h2 * (d2 + d3 + d4) + h3 * (d3 + d4) + h4 * d4
    let lhs_neg := h2 * ((h2 + d2) + (h3 + d3) + (h4 + d4) + Rall) + h3 * ((h3 + d3) + (h4 + d4) + R2) + h4 * ((h4 + d4) + R3) + wG * RG
    B0 + 2 * r * (hZ + wG) + def_f + r * hF = (2 * r * r + dU * (dU + hZ + wG) + wG * (hZ + wG)) + lhs_neg := by
  intro hZ r Rall R2 R3 RG B0 def_f lhs_neg
  let env_neg : Nat -> Nat | 0 => Rall | 1 => h2 | 2 => h3 | 3 => h4 | 4 => d2 | 5 => d3 | 6 => d4 | _ => wG
  have hneg : lhs_neg = (hZ + wG) * RG + def_f := pexpr_eq_of_norm env_neg p10_neg_pair.1 p10_neg_pair.2 p10_neg_ok
  have hRG_eq : RG = s + hF + hZ := by change (((s + hF) + h2) + h3) + h4 = s + hF + (h2 + h3 + h4); rw [Nat.add_assoc (s + hF) h2 h3, Nat.add_assoc (s + hF) (h2 + h3) h4]
  let env_core : Nat -> Nat | 0 => s | 1 => dU | 2 => hF | 3 => hZ | _ => wG
  have hcore : B0 + 2 * r * (hZ + wG) + r * hF = (2 * r * r + dU * (dU + hZ + wG) + wG * (hZ + wG)) + (hZ + wG) * (s + hF + hZ) :=
    pexpr_eq_of_norm env_core p10_core_pair.1 p10_core_pair.2 p10_core_ok
  change B0 + 2 * r * (hZ + wG) + def_f + r * hF = (2 * r * r + dU * (dU + hZ + wG) + wG * (hZ + wG)) + lhs_neg
  rw [hneg, hRG_eq, add_right_comm_p (B0 + 2 * r * (hZ + wG)) def_f (r * hF), ← Nat.add_assoc _ ((hZ + wG) * (s + hF + hZ)) def_f, hcore]

/-- Theorem 5 (Exact 3-Shell U0 = F Independent-Union + Full-Graph Conservation Identity). -/
theorem exact_indep_union_full_graph_3shell_identity
    (s dU hF x2 x3 x4 B3 B4 d2 d3 d4 gam dB wG : Nat) (h_Bcum : B3 + B4 = gam + dB) :
    let XZ := x2 + x3 + x4; let hZ := XZ + gam; let r := s + dU + hF + hZ + wG
    let Rall := s + hF; let R2s := Rall + x2; let R3s := R2s + x3; let R4s := R3s + x4; let RG := R4s + gam
    let B0 := r * r + r * s + dU * (r + dU); let def_iu := x2 * (d2 + d3 + d4) + x3 * (d3 + d4) + x4 * d4 + hZ * dB
    let lhs_neg := x2 * ((x2 + d2) + (x3 + B3 + d3) + (x4 + B4 + d4) + Rall) + x3 * ((x3 + B3 + d3) + (x4 + B4 + d4) + R2s) +
                   x4 * ((x4 + B4 + d4) + B3 + R3s) + gam * (B3 + B4 + R4s) + wG * RG
    B0 + 2 * r * (hZ + wG) + def_iu + r * hF = (2 * r * r + dU * (dU + hZ + wG) + wG * (hZ + wG)) + lhs_neg := by
  intro XZ hZ r Rall R2s R3s R4s RG B0 def_iu lhs_neg
  have h1 : (x2 + d2) + (x3 + B3 + d3) + (x4 + B4 + d4) + Rall = XZ + (B3 + B4) + d2 + d3 + d4 + Rall := by
    let e0 : Nat -> Nat | 0 => x2 | 1 => x3 | 2 => x4 | 3 => B3 | 4 => B4 | 5 => d2 | 6 => d3 | 7 => d4 | _ => Rall
    exact pexpr_eq_of_norm e0 ((pv 0 + pv 5) + (pv 1 + pv 3 + pv 6) + (pv 2 + pv 4 + pv 7) + pv 8) ((pv 0 + pv 1 + pv 2) + (pv 3 + pv 4) + pv 5 + pv 6 + pv 7 + pv 8) rfl
  have h2 : (x3 + B3 + d3) + (x4 + B4 + d4) + R2s = x3 + x4 + (B3 + B4) + d3 + d4 + R2s := by
    let e0 : Nat -> Nat | 0 => x3 | 1 => x4 | 2 => B3 | 3 => B4 | 4 => d3 | 5 => d4 | _ => R2s
    exact pexpr_eq_of_norm e0 ((pv 0 + pv 2 + pv 4) + (pv 1 + pv 3 + pv 5) + pv 6) (pv 0 + pv 1 + (pv 2 + pv 3) + pv 4 + pv 5 + pv 6) rfl
  have h3 : (x4 + B4 + d4) + B3 + R3s = x4 + (B3 + B4) + d4 + R3s := by
    let e0 : Nat -> Nat | 0 => x4 | 1 => B3 | 2 => B4 | 3 => d4 | _ => R3s
    exact pexpr_eq_of_norm e0 ((pv 0 + pv 2 + pv 3) + pv 1 + pv 4) (pv 0 + (pv 1 + pv 2) + pv 3 + pv 4) rfl
  have hneg : lhs_neg = (hZ + wG) * RG + def_iu := by
    have hstep : lhs_neg = x2 * (XZ + (gam + dB) + d2 + d3 + d4 + Rall) + x3 * (x3 + x4 + (gam + dB) + d3 + d4 + R2s) +
                           x4 * (x4 + (gam + dB) + d4 + R3s) + gam * ((gam + dB) + R4s) + wG * RG := by
      change x2 * ((x2 + d2) + (x3 + B3 + d3) + (x4 + B4 + d4) + Rall) + x3 * ((x3 + B3 + d3) + (x4 + B4 + d4) + R2s) +
             x4 * ((x4 + B4 + d4) + B3 + R3s) + gam * (B3 + B4 + R4s) + wG * RG = _
      rw [h1, h2, h3, h_Bcum]
    rw [hstep]; let env_neg : Nat -> Nat | 0 => Rall | 1 => x2 | 2 => x3 | 3 => x4 | 4 => d2 | 5 => d3 | 6 => d4 | 7 => gam | 8 => dB | _ => wG
    exact pexpr_eq_of_norm env_neg p11_neg_pair.1 p11_neg_pair.2 p11_neg_ok
  have hRG_eq : RG = s + hF + hZ := by
    change ((((s + hF) + x2) + x3) + x4) + gam = s + hF + ((x2 + x3 + x4) + gam)
    rw [Nat.add_assoc (s + hF) x2 x3, Nat.add_assoc (s + hF) (x2 + x3) x4, Nat.add_assoc (s + hF) (x2 + x3 + x4) gam]
  let env_core : Nat -> Nat | 0 => s | 1 => dU | 2 => hF | 3 => hZ | _ => wG
  have hcore : B0 + 2 * r * (hZ + wG) + r * hF = (2 * r * r + dU * (dU + hZ + wG) + wG * (hZ + wG)) + (hZ + wG) * (s + hF + hZ) :=
    pexpr_eq_of_norm env_core p10_core_pair.1 p10_core_pair.2 p10_core_ok
  change B0 + 2 * r * (hZ + wG) + def_iu + r * hF = (2 * r * r + dU * (dU + hZ + wG) + wG * (hZ + wG)) + lhs_neg
  rw [hneg, hRG_eq, add_right_comm_p (B0 + 2 * r * (hZ + wG)) def_iu (r * hF), ← Nat.add_assoc _ ((hZ + wG) * (s + hF + hZ)) def_iu, hcore]

end PaperXXV.BasisComplementCollapse
