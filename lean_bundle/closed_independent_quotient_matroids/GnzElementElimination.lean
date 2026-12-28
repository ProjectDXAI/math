/-
Paper XXV Leaf 9 of 13: Unclamped Quadratic Cancellation on Sharp Independent-Set
Sums (Exact -h^2 + h^2 = 0 Linear-in-h Law) and Pure-Nat Zero-Division (d_L, e_0)
Elimination Laws for B_ac, B_clo, and B_ed Under 2*h <= s1.

Standalone zero-explicit-import (implicit Init), <= 250 active LOC,
literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXV.GnzElementElimination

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
private theorem add_right_cancel_p : ∀ {a b c : Nat}, a + c = b + c -> a = b
  | _, _, 0, h => by rw [Nat.add_zero, Nat.add_zero] at h; exact h | _, _, _ + 1, h => add_right_cancel_p (Nat.succ.inj h)
private theorem add_left_cancel_p {a b c : Nat} (h : c + a = c + b) : a = b := by rw [Nat.add_comm c a, Nat.add_comm c b] at h; exact add_right_cancel_p h
private theorem exists_add_of_le_p {a b : Nat} (h : a <= b) : ∃ d, a + d = b := by
  induction h with | refl => exact ⟨0, Nat.add_zero a⟩ | step _ ih => cases ih with | intro d hd => exact ⟨d + 1, by rw [← Nat.add_assoc, hd]⟩
private theorem mul_le_mul_left_p (k : Nat) {a b : Nat} (h : a <= b) : k * a <= k * b := by
  induction k with | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le.refl | succ _ ih => rw [Nat.succ_mul, Nat.succ_mul]; exact add_le_add_p ih h
private theorem mul_le_mul_right_p {a b : Nat} (h : a <= b) (k : Nat) : a * k <= b * k := by rw [Nat.mul_comm a k, Nat.mul_comm b k]; exact mul_le_mul_left_p k h
private theorem right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem mul_assoc_p (a b c : Nat) : a * b * c = a * (b * c) := by
  induction a with | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul] | succ _ ih => rw [Nat.succ_mul, right_distrib_p, Nat.succ_mul, ih]
private theorem mul_left_comm_p (a b c : Nat) : a * (b * c) = b * (a * c) := by rw [← mul_assoc_p, Nat.mul_comm a b, mul_assoc_p]
private theorem nat_eq_of_beq_true : ∀ {a b : Nat}, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => by cases h | _ + 1, 0, h => by cases h | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq_true h)
private theorem nat_le_of_ble_true : ∀ {a b : Nat}, Nat.ble a b = true -> a <= b
  | 0, b, _ => zero_le_p b | _ + 1, 0, h => by cases h | _ + 1, _ + 1, h => succ_le_succ_p (nat_le_of_ble_true h)
private theorem succ_sub_succ_p (u v : Nat) : (u + 1) - (v + 1) = u - v := by
  induction v with | zero => rfl | succ _ ih => show Nat.pred ((u + 1) - (_ + 1)) = Nat.pred (u - _); rw [ih]
private theorem add_sub_cancel_p (a b : Nat) : (a + b) - b = a := by
  induction b with | zero => exact Nat.add_zero a | succ _ ih => rw [← Nat.add_assoc, succ_sub_succ_p]; exact ih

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

private def sq2_lin_pair : PExpr × PExpr :=
  let pAG := pv 0 + pv 2; let pRU := pv 3 + pAG; let pU0 := pv 1 + pRU
  ((pAG * (pv 1 + pAG) + pv 2 * (2 * pU0)) + pv 2 * (2 * pv 4 + 3 * pv 3 + pv 5 + pv 2),
   (pv 2 * (3 * pU0) + pv 0 * (pv 1 + pv 0)) + pv 2 * (2 * pv 4 + pv 3 + pv 5 + pRU))
private theorem sq2_lin_ok : normExpr sq2_lin_pair.1 = normExpr sq2_lin_pair.2 := rfl

/-- Theorem 1 (Unclamped Quadratic Identity on Sharp Independent-Set Sums & Linear-in-h Cancellation). -/
theorem unclamped_square_ac_sum_linear_h
    (b h K ag_rem u_rem s1 dL t : Nat) (hbK : b <= K) :
    (2 * h <= b -> 4 * h * K <= 2 * h * (2 * b - 2 * h) + 4 * h * (K - b) + 4 * (h * h)) /\
    (b <= 2 * h -> 4 * h * K <= b * b + 4 * h * (K - b) + 4 * (h * h)) /\
    (let ag := ag_rem + h; let rU := s1 + ag; let u0 := u_rem + rU
     (ag * (u_rem + ag) + h * (2 * u0)) + h * (2 * dL + 3 * s1 + t + h) =
     (h * (3 * u0) + ag_rem * (u_rem + ag_rem)) + h * (2 * dL + s1 + t + rU)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    cases exists_add_of_le_p hle with | intro d1 hd1 => cases exists_add_of_le_p hbK with | intro d2 hd2 =>
      have hsub1 : 2 * b - 2 * h = b + d1 := by
        have h2b : 2 * b = (b + d1) + 2 * h := by
          rw [← hd1]; let e : Nat -> Nat | 0 => h | _ => d1
          exact pexpr_eq_of_norm e (2 * (2 * pv 0 + pv 1)) ((2 * pv 0 + pv 1 + pv 1) + 2 * pv 0) rfl
        rw [h2b, add_sub_cancel_p]
      rw [hsub1, (by rw [← hd2, Nat.add_comm b d2, add_sub_cancel_p] : K - b = d2), ← hd2, ← hd1]
      let e : Nat -> Nat | 0 => h | 1 => d1 | _ => d2
      exact pexpr_le_of_norm e (4 * pv 0 * ((2 * pv 0 + pv 1) + pv 2)) (2 * pv 0 * ((2 * pv 0 + pv 1) + pv 1) + 4 * pv 0 * pv 2 + 4 * (pv 0 * pv 0)) rfl
  · intro hge
    cases exists_add_of_le_p hge with | intro d1 hd1 => cases exists_add_of_le_p hbK with | intro d2 hd2 =>
      rw [(by rw [← hd2, Nat.add_comm b d2, add_sub_cancel_p] : K - b = d2), ← hd2]
      have h4h : 4 * h = 2 * (b + d1) := by rw [hd1]; let e0 : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e0 (4 * pv 0) (2 * (2 * pv 0)) rfl
      have h4h2 : 4 * (h * h) = (b + d1) * (b + d1) := by rw [hd1]; let e0 : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e0 (4 * (pv 0 * pv 0)) ((2 * pv 0) * (2 * pv 0)) rfl
      rw [h4h, h4h2]; let e : Nat -> Nat | 0 => b | 1 => d1 | _ => d2
      exact pexpr_le_of_norm e (2 * (pv 0 + pv 1) * (pv 0 + pv 2)) (pv 0 * pv 0 + 2 * (pv 0 + pv 1) * pv 2 + (pv 0 + pv 1) * (pv 0 + pv 1)) rfl
  · intro ag rU u0
    let e : Nat -> Nat | 0 => ag_rem | 1 => u_rem | 2 => h | 3 => s1 | 4 => dL | _ => t
    exact pexpr_eq_of_norm e sq2_lin_pair.1 sq2_lin_pair.2 sq2_lin_ok

/-- Theorem 2 (Zero-Division (d_L, e_0) Elimination Law for Closure-Peeling Bound B_clo). -/
theorem zero_division_e0_elimination_clo
    (s1 h m u0 dL e0 phi A_clo : Nat)
    (h2h : 2 * h <= s1) (he0 : dL + u0 <= m + e0) (hphi_clo : A_clo + 2 * e0 * (s1 - h) <= 2 * phi + h * dL) :
    A_clo + h * u0 <= 2 * phi + h * m := by
  cases exists_add_of_le_p h2h with
  | intro d hd =>
      have hsh : s1 - h = h + d := by
        have hs : s1 = (h + d) + h := by rw [← hd]; let e : Nat -> Nat | 0 => h | _ => d; exact pexpr_eq_of_norm e (2 * pv 0 + pv 1) ((pv 0 + pv 1) + pv 0) rfl
        rw [hs, add_sub_cancel_p]
      have htot := add_le_add_p hphi_clo (mul_le_mul_left_p h he0); rw [hsh] at htot
      let e : Nat -> Nat | 0 => A_clo | 1 => h | 2 => u0 | 3 => e0 | 4 => dL | 5 => phi | 6 => m | _ => d
      have hL : (A_clo + h * u0) + (h * e0 + h * dL) <= (A_clo + 2 * e0 * (h + d)) + h * (dL + u0) :=
        pexpr_le_of_norm e ((pv 0 + pv 1 * pv 2) + (pv 1 * pv 3 + pv 1 * pv 4)) ((pv 0 + 2 * pv 3 * (pv 1 + pv 7)) + pv 1 * (pv 4 + pv 2)) rfl
      have hR : (2 * phi + h * dL) + h * (m + e0) = (2 * phi + h * m) + (h * e0 + h * dL) :=
        pexpr_eq_of_norm e ((2 * pv 5 + pv 1 * pv 4) + pv 1 * (pv 6 + pv 3)) ((2 * pv 5 + pv 1 * pv 6) + (pv 1 * pv 3 + pv 1 * pv 4)) rfl
      exact le_of_add_le_add_right_p (Nat.le_trans hL (by rw [← hR]; exact htot))

/-- Theorem 3 (Zero-Division (d_L, e_0) Elimination Law for Sharp Anti-Clique Bound B_ac). -/
theorem zero_division_e0_elimination_ac
    (rU s1 h m u0 dL e0 phi A_ac : Nat)
    (h2h : 2 * h <= s1) (he0 : dL + u0 <= m + e0) (hphi_e0 : rU * e0 <= phi)
    (hphi_ac : A_ac + (s1 - 2 * h) * e0 <= phi + 2 * h * dL) :
    (4 * h <= s1 -> A_ac + 2 * h * u0 <= phi + 2 * h * m) /\
    (s1 <= 4 * h -> rU * (A_ac + 2 * h * u0) <= (rU + (4 * h - s1)) * phi + rU * (2 * h * m)) := by
  have hsub_s2h : (s1 - 2 * h) + 2 * h = s1 := by
    cases exists_add_of_le_p h2h with | intro d hd => rw [← hd, Nat.add_comm (2 * h) d, add_sub_cancel_p, Nat.add_comm]
  apply And.intro
  · intro h4; have htot := add_le_add_p hphi_ac (mul_le_mul_left_p (2 * h) he0)
    cases exists_add_of_le_p h4 with | intro d hd =>
      have hs2 : s1 - 2 * h = 2 * h + d := by
        have hEq : s1 = (2 * h + d) + 2 * h := by rw [← hd]; let e : Nat -> Nat | 0 => h | _ => d; exact pexpr_eq_of_norm e (4 * pv 0 + pv 1) ((2 * pv 0 + pv 1) + 2 * pv 0) rfl
        rw [hEq, add_sub_cancel_p]
      rw [hs2] at htot
      let e : Nat -> Nat | 0 => A_ac | 1 => h | 2 => u0 | 3 => e0 | 4 => dL | 5 => phi | 6 => m | _ => d
      have hL : (A_ac + 2 * h * u0) + (2 * h * e0 + 2 * h * dL) <= (A_ac + (2 * h + d) * e0) + 2 * h * (dL + u0) :=
        pexpr_le_of_norm e ((pv 0 + 2 * pv 1 * pv 2) + (2 * pv 1 * pv 3 + 2 * pv 1 * pv 4)) ((pv 0 + (2 * pv 1 + pv 7) * pv 3) + 2 * pv 1 * (pv 4 + pv 2)) rfl
      have hR : (phi + 2 * h * dL) + 2 * h * (m + e0) = (phi + 2 * h * m) + (2 * h * e0 + 2 * h * dL) :=
        pexpr_eq_of_norm e ((pv 5 + 2 * pv 1 * pv 4) + 2 * pv 1 * (pv 6 + pv 3)) ((pv 5 + 2 * pv 1 * pv 6) + (2 * pv 1 * pv 3 + 2 * pv 1 * pv 4)) rfl
      exact le_of_add_le_add_right_p (Nat.le_trans hL (by rw [← hR]; exact htot))
  · intro h4; cases exists_add_of_le_p h4 with | intro d hd =>
      rw [(by rw [← hd, Nat.add_comm s1 d, add_sub_cancel_p] : 4 * h - s1 = d)]
      have hcomb := add_le_add_p (mul_le_mul_left_p rU (add_le_add_p hphi_ac (mul_le_mul_left_p (2 * h) he0))) (mul_le_mul_left_p d hphi_e0)
      have hs_rel : (s1 - 2 * h) + d = 2 * h := add_right_cancel_p (c := 2 * h) (by
        rw [Nat.add_assoc, Nat.add_comm d (2 * h), ← Nat.add_assoc, hsub_s2h, hd]
        let e0 : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e0 (4 * pv 0) (2 * pv 0 + 2 * pv 0) rfl)
      have h2he : 2 * h * e0 = (s1 - 2 * h) * e0 + d * e0 := Eq.trans (congrArg (fun z => z * e0) hs_rel.symm) (right_distrib_p _ d e0)
      let e : Nat -> Nat | 0 => rU | 1 => A_ac | 2 => h | 3 => u0 | 4 => e0 | 5 => dL | 6 => s1 - 2 * h | 7 => d | 8 => phi | _ => m
      have hL : rU * (A_ac + 2 * h * u0) + rU * (2 * h * e0 + 2 * h * dL) = rU * ((A_ac + (s1 - 2 * h) * e0) + 2 * h * (dL + u0)) + d * (rU * e0) := by
        rw [h2he]; exact pexpr_eq_of_norm e (pv 0 * (pv 1 + 2 * pv 2 * pv 3) + pv 0 * ((pv 6 * pv 4 + pv 7 * pv 4) + 2 * pv 2 * pv 5))
          (pv 0 * ((pv 1 + pv 6 * pv 4) + 2 * pv 2 * (pv 5 + pv 3)) + pv 7 * (pv 0 * pv 4)) rfl
      have hR : rU * ((phi + 2 * h * dL) + 2 * h * (m + e0)) + d * phi = ((rU + d) * phi + rU * (2 * h * m)) + rU * (2 * h * e0 + 2 * h * dL) :=
        pexpr_eq_of_norm e (pv 0 * ((pv 8 + 2 * pv 2 * pv 5) + 2 * pv 2 * (pv 9 + pv 4)) + pv 7 * pv 8)
          (((pv 0 + pv 7) * pv 8 + pv 0 * (2 * pv 2 * pv 9)) + pv 0 * (2 * pv 2 * pv 4 + 2 * pv 2 * pv 5)) rfl
      exact le_of_add_le_add_right_p (by rw [hL, ← hR]; exact hcomb)

/-- Theorem 4 (Zero-Division (d_L, e_0) Elimination Law for Excess-Coupled Edmonds Bound B_ed). -/
theorem zero_division_e0_elimination_ed
    (rU s1 h t m u0 dL e0 phi A_ed : Nat)
    (hts : t <= s1) (he0 : dL + u0 <= m + e0) (hphi_e0 : rU * e0 <= phi)
    (hphi_ed : A_ed + 2 * e0 * (s1 - t) <= 2 * phi + (t + h) * dL) :
    (3 * t + h <= 2 * s1 -> A_ed + (t + h) * u0 <= 2 * phi + (t + h) * m) /\
    (2 * s1 <= 3 * t + h -> rU * (A_ed + (t + h) * u0) <= (2 * rU + (3 * t + h - 2 * s1)) * phi + rU * ((t + h) * m)) := by
  cases exists_add_of_le_p hts with
  | intro ds hds =>
      have hst : s1 - t = ds := by rw [← hds, Nat.add_comm t ds, add_sub_cancel_p]
      apply And.intro
      · intro h3t
        have hth_2ds : t + h <= 2 * ds := by
          have h2s : 2 * s1 = 2 * t + 2 * ds := by rw [← hds]; exact Nat.left_distrib 2 t ds
          have h3eq : 3 * t + h = 2 * t + (t + h) := by let e0 : Nat -> Nat | 0 => t | _ => h; exact pexpr_eq_of_norm e0 (3 * pv 0 + pv 1) (2 * pv 0 + (pv 0 + pv 1)) rfl
          rw [h2s, h3eq] at h3t; exact le_of_add_le_add_left_p h3t
        cases exists_add_of_le_p hth_2ds with | intro q hq =>
          have htot := add_le_add_p hphi_ed (mul_le_mul_left_p (t + h) he0)
          have h2ds_eq : 2 * e0 * ds = (t + h + q) * e0 := by rw [hq]; let e0' : Nat -> Nat | 0 => e0 | _ => ds; exact pexpr_eq_of_norm e0' (2 * pv 0 * pv 1) ((2 * pv 1) * pv 0) rfl
          rw [hst, h2ds_eq] at htot
          let e : Nat -> Nat | 0 => A_ed | 1 => t + h | 2 => u0 | 3 => e0 | 4 => dL | 5 => phi | 6 => m | _ => q
          have hL : (A_ed + (t + h) * u0) + ((t + h) * e0 + (t + h) * dL) <= (A_ed + (t + h + q) * e0) + (t + h) * (dL + u0) :=
            pexpr_le_of_norm e ((pv 0 + pv 1 * pv 2) + (pv 1 * pv 3 + pv 1 * pv 4)) ((pv 0 + (pv 1 + pv 7) * pv 3) + pv 1 * (pv 4 + pv 2)) rfl
          have hR : (2 * phi + (t + h) * dL) + (t + h) * (m + e0) = (2 * phi + (t + h) * m) + ((t + h) * e0 + (t + h) * dL) :=
            pexpr_eq_of_norm e ((2 * pv 5 + pv 1 * pv 4) + pv 1 * (pv 6 + pv 3)) ((2 * pv 5 + pv 1 * pv 6) + (pv 1 * pv 3 + pv 1 * pv 4)) rfl
          exact le_of_add_le_add_right_p (Nat.le_trans hL (by rw [← hR]; exact htot))
      · intro h3t; cases exists_add_of_le_p h3t with | intro d hd =>
          rw [(by rw [← hd, Nat.add_comm (2 * s1) d, add_sub_cancel_p] : 3 * t + h - 2 * s1 = d)]
          have hth_eq : t + h = 2 * ds + d := add_left_cancel_p (c := 2 * t) (by
            rw [← Nat.add_assoc (2 * t) (2 * ds) d, ← Nat.left_distrib 2 t ds, hds, hd]
            let e0 : Nat -> Nat | 0 => t | _ => h; exact pexpr_eq_of_norm e0 (2 * pv 0 + (pv 0 + pv 1)) (3 * pv 0 + pv 1) rfl)
          have hcomb := add_le_add_p (mul_le_mul_left_p rU (add_le_add_p hphi_ed (mul_le_mul_left_p (t + h) he0))) (mul_le_mul_left_p d hphi_e0)
          rw [hst] at hcomb
          let e : Nat -> Nat | 0 => rU | 1 => A_ed | 2 => ds | 3 => d | 4 => u0 | 5 => e0 | _ => dL
          have hL : rU * (A_ed + (t + h) * u0) + rU * ((t + h) * e0 + (t + h) * dL) = rU * ((A_ed + 2 * e0 * ds) + (t + h) * (dL + u0)) + d * (rU * e0) := by
            rw [hth_eq]; exact pexpr_eq_of_norm e (pv 0 * (pv 1 + (2 * pv 2 + pv 3) * pv 4) + pv 0 * ((2 * pv 2 + pv 3) * pv 5 + (2 * pv 2 + pv 3) * pv 6))
              (pv 0 * ((pv 1 + 2 * pv 5 * pv 2) + (2 * pv 2 + pv 3) * (pv 6 + pv 4)) + pv 3 * (pv 0 * pv 5)) rfl
          let e3 : Nat -> Nat | 0 => rU | 1 => phi | 2 => t + h | 3 => dL | 4 => m | 5 => e0 | _ => d
          have hR : rU * ((2 * phi + (t + h) * dL) + (t + h) * (m + e0)) + d * phi = ((2 * rU + d) * phi + rU * ((t + h) * m)) + rU * ((t + h) * e0 + (t + h) * dL) :=
            pexpr_eq_of_norm e3 (pv 0 * ((2 * pv 1 + pv 2 * pv 3) + pv 2 * (pv 4 + pv 5)) + pv 6 * pv 1)
              (((2 * pv 0 + pv 6) * pv 1 + pv 0 * (pv 2 * pv 4)) + pv 0 * (pv 2 * pv 5 + pv 2 * pv 3)) rfl
          exact le_of_add_le_add_right_p (by rw [hL, ← hR]; exact hcomb)

end PaperXXV.GnzElementElimination
