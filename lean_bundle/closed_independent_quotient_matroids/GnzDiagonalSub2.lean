/-
Paper XXV Leaf 12 of 13: Balanced m = 3*r, R = r Representable Matroid Filtration
Branch B Subcase 2 (s1 <= 4*h) Closure Across t_cut = r/8 and s1_cut = 5*r/7
for All r >= 1 and All t <= s1.

Standalone zero-explicit-import (implicit Init), <= 250 active LOC,
literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXV.GnzDiagonalSub2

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
private theorem mul_le_mul_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a * c <= b * d := Nat.le_trans (mul_le_mul_right_p h1 c) (mul_le_mul_left_p b h2)
private theorem le_of_mul_le_mul_left_p {k a b : Nat} (hk : 1 <= k) (h : k * a <= k * b) : a <= b := by
  cases Nat.le_total a b with
  | inl hab => exact hab
  | inr hba =>
      cases exists_add_of_le_p hba with | intro d hd => cases d with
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

private def cq_lhs_pair : PExpr × PExpr :=
  let vt := pv 1 + pv 2; let vth := vt + pv 3
  ((pv 2 + pv 3) * (pv 0 + vt * vt), pv 3 * (pv 0 + pv 1 * pv 1) + pv 2 * (pv 0 + vth * vth))
private theorem cq_lhs_ok : polyLe (normExpr cq_lhs_pair.1) (normExpr cq_lhs_pair.2) = true := rfl
private def cq_rhs_pair : PExpr × PExpr :=
  let vt := pv 2 + pv 3; let vth := vt + pv 4
  (pv 4 * (pv 0 + pv 1 * pv 2) + pv 3 * (pv 0 + pv 1 * vth), (pv 3 + pv 4) * (pv 0 + pv 1 * vt))
private theorem cq_rhs_ok : normExpr cq_rhs_pair.1 = normExpr cq_rhs_pair.2 := rfl
private def sub2_hi_pair : PExpr × PExpr :=
  let pag := pv 0 + pv 1; let ps1 := 2 * pag + pv 2; let pr := ps1 + pag; let ptk := 3 * pv 0 + 4 * pv 1 + 2 * pv 2
  ((1152 * pr * pag + (8 * ptk) * (8 * ptk)) + 24 * pv 0 * (8 * ptk),
   (24 * pv 0 * (24 * pr + 48 * pag) + 1152 * pv 1 * (pr + pv 1)) + (24 * pr + 48 * pag) * (8 * ptk))
private theorem sub2_hi_ok : polyLe (normExpr sub2_hi_pair.1) (normExpr sub2_hi_pair.2) = true := rfl
private def sub2_r8_pair : PExpr × PExpr :=
  let p2h := 2 * pv 1 + pv 0 + pv 2; let p2ag := p2h + 2 * pv 1; let p2s1 := 2 * p2ag + 2 * pv 0; let p2r := p2s1 + p2ag
  (128 * p2r * p2ag, (p2r + 8 * p2h) * (7 * p2r + 16 * p2ag) + 128 * (2 * pv 1) * (p2r + 2 * pv 1))
private theorem sub2_r8_ok : polyLe (normExpr sub2_r8_pair.1) (normExpr sub2_r8_pair.2) = true := rfl
private def sub2_clo_pair : PExpr × PExpr :=
  let pag := pv 1 + pv 2; let pr := pv 0 + pag
  (16 * (2 * pr * pag) + 18 * pv 1 * pag + 9 * pv 1 * (5 * pag), 16 * (2 * pag * (pr + pag) + pv 1 * (2 * pag)))
private theorem sub2_clo_ok : polyLe (normExpr sub2_clo_pair.1) (normExpr sub2_clo_pair.2) = true := rfl
private def sub2_ac_pair : PExpr × PExpr :=
  let pag := pv 1 + pv 2; let pr := pv 0 + pag
  (16 * ((pr + 4 * pv 1) * pag) + 2 * pv 1 * pr, (16 * (pag * (pr + pag) + pv 1 * pag) + 2 * (pv 0 * pag)) + 7 * pag * (5 * pag))
private theorem sub2_ac_ok : polyLe (normExpr sub2_ac_pair.1) (normExpr sub2_ac_pair.2) = true := rfl

private theorem concave_quad_add_le_p {A B C E t_lo t t_hi : Nat}
    (h1 : t_lo <= t) (h2 : t <= t_hi) (hEC : E <= C)
    (hlo : (A + t_lo * t_lo) + E * t_lo <= B + C * t_lo) (hhi : (A + t_hi * t_hi) + E * t_hi <= B + C * t_hi) :
    (A + t * t) + E * t <= B + C * t := by
  cases exists_add_of_le_p h1 with | intro d1 hd1 => cases exists_add_of_le_p h2 with | intro d2 hd2 =>
    cases exists_add_of_le_p hEC with | intro c1 hc1 => cases hsum : d1 + d2 with
    | zero => have hd0 : d1 = 0 := Nat.eq_zero_of_le_zero (by rw [← hsum]; exact le_add_right_p d1 d2); rw [hd0, Nat.add_zero] at hd1; rw [← hd1]; exact hlo
    | succ m =>
        rw [← hc1] at hlo hhi ⊢
        have hlo' : A + t_lo * t_lo <= B + c1 * t_lo := le_of_add_le_add_right_p (c := E * t_lo) (by rw [Nat.add_assoc B, ← right_distrib_p c1 E t_lo, Nat.add_comm c1 E]; exact hlo)
        have hhi' : A + t_hi * t_hi <= B + c1 * t_hi := le_of_add_le_add_right_p (c := E * t_hi) (by rw [Nat.add_assoc B, ← right_distrib_p c1 E t_hi, Nat.add_comm c1 E]; exact hhi)
        have hcomb := add_le_add_p (mul_le_mul_left_p d2 hlo') (mul_le_mul_left_p d1 hhi'); rw [← hd2, ← hd1] at hcomb
        let eL : Nat -> Nat | 0 => A | 1 => t_lo | 2 => d1 | _ => d2; let eR : Nat -> Nat | 0 => B | 1 => c1 | 2 => t_lo | 3 => d1 | _ => d2
        have hL : (d1 + d2) * (A + (t_lo + d1) * (t_lo + d1)) <= d2 * (A + t_lo * t_lo) + d1 * (A + (t_lo + d1 + d2) * (t_lo + d1 + d2)) := pexpr_le_of_norm eL cq_lhs_pair.1 cq_lhs_pair.2 cq_lhs_ok
        have hR : d2 * (B + c1 * t_lo) + d1 * (B + c1 * (t_lo + d1 + d2)) = (d1 + d2) * (B + c1 * (t_lo + d1)) := pexpr_eq_of_norm eR cq_rhs_pair.1 cq_rhs_pair.2 cq_rhs_ok
        have htot : (d1 + d2) * (A + t * t) <= (d1 + d2) * (B + c1 * t) := by rw [← hd1]; exact Nat.le_trans hL (by rw [← hR]; exact hcomb)
        have hmid := add_le_add_right_p (le_of_mul_le_mul_left_p (by rw [hsum]; exact succ_le_succ_p (zero_le_p m)) htot) (E * t)
        rw [Nat.add_assoc B, ← right_distrib_p c1 E t, Nat.add_comm c1 E] at hmid; exact hmid

/-- Theorem 1 (Balanced Slice Branch B Subcase 2: s1 <= 4*h Closure Across t_cut = r/8 and s1_cut = 5*r/7). -/
theorem balanced_branchB_sub2_4h_ge_s1_all_r (s1 h da t : Nat) (hs4h : s1 <= 4 * h) (hs2a : 2 * (h + da) <= s1) :
    let ag := h + da; let r := s1 + ag
    (8 * t <= r -> 7 * s1 <= 5 * r -> 2 * r * ag + h * (r + t) <= 2 * ag * (r + ag) + h * (2 * ag)) /\
    (8 * t <= r -> 5 * r <= 7 * s1 -> (r + (4 * h - s1)) * ag + h * t <= ag * (r + ag) + h * ag) /\
    (r <= 8 * t -> 3 * t + h <= 2 * s1 -> 2 * r * ag + (t + h) * t <= (t + h) * (r + 2 * ag) + 2 * da * (r + da)) := by
  intro ag r
  have h_r8 : 128 * r * ag <= (r + 8 * h) * (7 * r + 16 * ag) + 128 * da * (r + da) := by
    cases exists_add_of_le_p hs2a with | intro d1 hd1 => cases exists_add_of_le_p hs4h with | intro d3 hd3 =>
      have h2h_eq : 2 * h = 2 * da + d1 + d3 := add_left_cancel_p (c := 2 * h) (by
        have h4 : 2 * h + 2 * h = 4 * h := by let e0 : Nat -> Nat | _ => h; exact pexpr_eq_of_norm e0 (2 * pv 0 + 2 * pv 0) (4 * pv 0) rfl
        rw [h4, ← hd3, ← hd1]; let e0 : Nat -> Nat | 0 => h | 1 => da | 2 => d1 | _ => d3; exact pexpr_eq_of_norm e0 ((2 * (pv 0 + pv 1) + pv 2) + pv 3) (2 * pv 0 + (2 * pv 1 + pv 2 + pv 3)) rfl)
      apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 3))
      let e : Nat -> Nat | 0 => d1 | 1 => da | _ => d3
      have hraw : 128 * ((2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + ((2 * da + d1 + d3) + 2 * da)) * ((2 * da + d1 + d3) + 2 * da) <=
                  (((2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + ((2 * da + d1 + d3) + 2 * da)) + 8 * (2 * da + d1 + d3)) * (7 * ((2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + ((2 * da + d1 + d3) + 2 * da)) + 16 * ((2 * da + d1 + d3) + 2 * da)) +
                  128 * (2 * da) * (((2 * ((2 * da + d1 + d3) + 2 * da) + 2 * d1) + ((2 * da + d1 + d3) + 2 * da)) + 2 * da) := pexpr_le_of_norm e sub2_r8_pair.1 sub2_r8_pair.2 sub2_r8_ok
      rw [← h2h_eq, ← Nat.left_distrib 2 h da, ← Nat.left_distrib 2 (2 * ag) d1, hd1, ← Nat.left_distrib 2 s1 ag] at hraw
      let es : Nat -> Nat | 0 => r | 1 => ag | 2 => h | _ => da
      have hL : 128 * (2 * r) * (2 * ag) = 4 * (128 * r * ag) := pexpr_eq_of_norm es (128 * (2 * pv 0) * (2 * pv 1)) (4 * (128 * pv 0 * pv 1)) rfl
      have hR : (2 * r + 8 * (2 * h)) * (7 * (2 * r) + 16 * (2 * ag)) + 128 * (2 * da) * (2 * r + 2 * da) = 4 * ((r + 8 * h) * (7 * r + 16 * ag) + 128 * da * (r + da)) :=
        pexpr_eq_of_norm es ((2 * pv 0 + 8 * (2 * pv 2)) * (7 * (2 * pv 0) + 16 * (2 * pv 1)) + 128 * (2 * pv 3) * (2 * pv 0 + 2 * pv 3)) (4 * ((pv 0 + 8 * pv 2) * (7 * pv 0 + 16 * pv 1) + 128 * pv 3 * (pv 0 + pv 3))) rfl
      rw [hL, hR] at hraw; exact hraw
  refine ⟨?_, ?_, ?_⟩
  · intro h8t h7s
    have h2s5a : 2 * s1 <= 5 * ag := le_of_add_le_add_left_p (c := 5 * s1) (by
      let e0 : Nat -> Nat | 0 => s1 | _ => ag; have ha : 5 * s1 + 2 * s1 = 7 * s1 := pexpr_eq_of_norm e0 (5 * pv 0 + 2 * pv 0) (7 * pv 0) rfl
      have hb : 5 * s1 + 5 * ag = 5 * (s1 + ag) := pexpr_eq_of_norm e0 (5 * pv 0 + 5 * pv 1) (5 * (pv 0 + pv 1)) rfl; rw [ha, hb]; exact h7s)
    apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 15)); let eL : Nat -> Nat | 0 => r | 1 => ag | 2 => h | _ => t
    have hL : 16 * (2 * r * ag + h * (r + t)) = 16 * (2 * r * ag) + 16 * h * r + 2 * h * (8 * t) := pexpr_eq_of_norm eL (16 * (2 * pv 0 * pv 1 + pv 2 * (pv 0 + pv 3))) (16 * (2 * pv 0 * pv 1) + 16 * pv 2 * pv 0 + 2 * pv 2 * (8 * pv 3)) rfl
    let eM : Nat -> Nat | 0 => s1 | 1 => ag | _ => h; let e : Nat -> Nat | 0 => s1 | 1 => h | _ => da
    have hM : 16 * (2 * r * ag) + 16 * h * r + 2 * h * r = 16 * (2 * r * ag) + 18 * h * ag + 9 * h * (2 * s1) := pexpr_eq_of_norm eM (16 * (2 * (pv 0 + pv 1) * pv 1) + 16 * pv 2 * (pv 0 + pv 1) + 2 * pv 2 * (pv 0 + pv 1)) (16 * (2 * (pv 0 + pv 1) * pv 1) + 18 * pv 2 * pv 1 + 9 * pv 2 * (2 * pv 0)) rfl
    have hR : 16 * (2 * r * ag) + 18 * h * ag + 9 * h * (5 * ag) <= 16 * (2 * ag * (r + ag) + h * (2 * ag)) := pexpr_le_of_norm e sub2_clo_pair.1 sub2_clo_pair.2 sub2_clo_ok
    rw [hL]; exact Nat.le_trans (add_le_add_left_p _ (mul_le_mul_left_p (2 * h) h8t)) (by rw [hM]; exact Nat.le_trans (add_le_add_left_p _ (mul_le_mul_left_p (9 * h) h2s5a)) hR)
  · intro h8t h5r
    have h5a2s : 5 * ag <= 2 * s1 := le_of_add_le_add_left_p (c := 5 * s1) (by
      let e0 : Nat -> Nat | 0 => s1 | _ => ag; have ha : 5 * s1 + 5 * ag = 5 * (s1 + ag) := pexpr_eq_of_norm e0 (5 * pv 0 + 5 * pv 1) (5 * (pv 0 + pv 1)) rfl
      have hb : 5 * s1 + 2 * s1 = 7 * s1 := pexpr_eq_of_norm e0 (5 * pv 0 + 2 * pv 0) (7 * pv 0) rfl; rw [ha, hb]; exact h5r)
    have h4h_eq : (4 * h - s1) + s1 = 4 * h := by cases exists_add_of_le_p hs4h with | intro d hd => rw [← hd, Nat.add_comm s1 d, add_sub_cancel_p, Nat.add_comm]
    apply le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 15)); apply le_of_add_le_add_right_p (c := 16 * (s1 * ag))
    have hL : 16 * ((r + (4 * h - s1)) * ag + h * t) + 16 * (s1 * ag) = 16 * ((r + 4 * h) * ag) + 2 * h * (8 * t) := by
      have hsub : (r + (4 * h - s1)) * ag + s1 * ag = (r + 4 * h) * ag := by rw [← right_distrib_p, Nat.add_assoc, h4h_eq]
      let e0 : Nat -> Nat | 0 => (r + (4 * h - s1)) * ag | 1 => h | 2 => t | _ => s1 * ag
      have h0' : 16 * ((r + (4 * h - s1)) * ag + h * t) + 16 * (s1 * ag) = 16 * ((r + (4 * h - s1)) * ag + s1 * ag) + 2 * h * (8 * t) := pexpr_eq_of_norm e0 (16 * (pv 0 + pv 1 * pv 2) + 16 * pv 3) (16 * (pv 0 + pv 3) + 2 * pv 1 * (8 * pv 2)) rfl
      rw [h0', hsub]
    let e : Nat -> Nat | 0 => s1 | 1 => h | _ => da; let eR : Nat -> Nat | 0 => ag * (r + ag) + h * ag | 1 => s1 | _ => ag
    have hcore : 16 * ((r + 4 * h) * ag) + 2 * h * r <= (16 * (ag * (r + ag) + h * ag) + 2 * (s1 * ag)) + 7 * ag * (5 * ag) := pexpr_le_of_norm e sub2_ac_pair.1 sub2_ac_pair.2 sub2_ac_ok
    have hstep2 := Nat.le_trans hcore (add_le_add_left_p _ (mul_le_mul_left_p (7 * ag) h5a2s))
    have hR : (16 * (ag * (r + ag) + h * ag) + 2 * (s1 * ag)) + 7 * ag * (2 * s1) = 16 * (ag * (r + ag) + h * ag) + 16 * (s1 * ag) := pexpr_eq_of_norm eR ((16 * pv 0 + 2 * (pv 1 * pv 2)) + 7 * pv 2 * (2 * pv 1)) (16 * pv 0 + 16 * (pv 1 * pv 2)) rfl
    rw [hL]; rw [hR] at hstep2; exact Nat.le_trans (add_le_add_left_p _ (mul_le_mul_left_p (2 * h) h8t)) hstep2
  · intro hr8t h3t
    cases exists_add_of_le_p hs2a with | intro d1 hd1 =>
      have h2s : 2 * s1 = (3 * h + 4 * da + 2 * d1) + h := by rw [← hd1]; let e0 : Nat -> Nat | 0 => h | 1 => da | _ => d1; exact pexpr_eq_of_norm e0 (2 * (2 * (pv 0 + pv 1) + pv 2)) ((3 * pv 0 + 4 * pv 1 + 2 * pv 2) + pv 0) rfl
      have htk_eq : 2 * s1 - h = 3 * h + 4 * da + 2 * d1 := by rw [h2s, add_sub_cancel_p]
      have htk : (2 * s1 - h) + h = 2 * s1 := by rw [htk_eq, ← h2s]
      let tk := 2 * s1 - h
      have hEC : 24 * h <= 24 * r + 48 * ag := Nat.le_trans (mul_le_mul_left_p 24 (Nat.le_trans (le_add_right_p h da) (le_add_left_p s1 ag))) (le_add_right_p _ _)
      have hlo : (1152 * r * ag + (3 * r) * (3 * r)) + 24 * h * (3 * r) <= (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)) + (24 * r + 48 * ag) * (3 * r) := by
        let e : Nat -> Nat | 0 => r | 1 => ag | 2 => h | _ => da
        have hL : (1152 * r * ag + (3 * r) * (3 * r)) + 24 * h * (3 * r) = 9 * (128 * r * ag) + 9 * (r * (r + 8 * h)) := pexpr_eq_of_norm e ((1152 * pv 0 * pv 1 + (3 * pv 0) * (3 * pv 0)) + 24 * pv 2 * (3 * pv 0)) (9 * (128 * pv 0 * pv 1) + 9 * (pv 0 * (pv 0 + 8 * pv 2))) rfl
        have hR : (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)) + (24 * r + 48 * ag) * (3 * r) = 9 * ((r + 8 * h) * (7 * r + 16 * ag) + 128 * da * (r + da)) + 9 * (r * (r + 8 * h)) := pexpr_eq_of_norm e ((24 * pv 2 * (24 * pv 0 + 48 * pv 1) + 1152 * pv 3 * (pv 0 + pv 3)) + (24 * pv 0 + 48 * pv 1) * (3 * pv 0)) (9 * ((pv 0 + 8 * pv 2) * (7 * pv 0 + 16 * pv 1) + 128 * pv 3 * (pv 0 + pv 3)) + 9 * (pv 0 * (pv 0 + 8 * pv 2))) rfl
        rw [hL, hR]; exact add_le_add_right_p (mul_le_mul_left_p 9 h_r8) _
      have hhi : (1152 * r * ag + (8 * tk) * (8 * tk)) + 24 * h * (8 * tk) <= (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)) + (24 * r + 48 * ag) * (8 * tk) := by
        change (1152 * (s1 + (h + da)) * (h + da) + (8 * (2 * s1 - h)) * (8 * (2 * s1 - h))) + 24 * h * (8 * (2 * s1 - h)) <= (24 * h * (24 * (s1 + (h + da)) + 48 * (h + da)) + 1152 * da * ((s1 + (h + da)) + da)) + (24 * (s1 + (h + da)) + 48 * (h + da)) * (8 * (2 * s1 - h))
        rw [htk_eq, ← hd1]; let e : Nat -> Nat | 0 => h | 1 => da | _ => d1; exact pexpr_le_of_norm e sub2_hi_pair.1 sub2_hi_pair.2 sub2_hi_ok
      have hT_lo : 3 * r <= 24 * t := by have hm := mul_le_mul_left_p 3 hr8t; rw [← mul_assoc_p 3 8 t] at hm; exact hm
      have hT_hi : 24 * t <= 8 * tk := by
        have h3t' : 3 * t + h <= (2 * s1 - h) + h := by rw [htk]; exact h3t
        have hm := mul_le_mul_left_p 8 (le_of_add_le_add_right_p h3t'); rw [← mul_assoc_p 8 3 t] at hm; exact hm
      have hmid := concave_quad_add_le_p hT_lo hT_hi hEC hlo hhi
      let e : Nat -> Nat | 0 => r | 1 => ag | 2 => t | 3 => h | _ => da
      have hL : 576 * (2 * r * ag + (t + h) * t) = (1152 * r * ag + (24 * t) * (24 * t)) + 24 * h * (24 * t) := pexpr_eq_of_norm e (576 * (2 * pv 0 * pv 1 + (pv 2 + pv 3) * pv 2)) ((1152 * pv 0 * pv 1 + (24 * pv 2) * (24 * pv 2)) + 24 * pv 3 * (24 * pv 2)) rfl
      have hR : (24 * h * (24 * r + 48 * ag) + 1152 * da * (r + da)) + (24 * r + 48 * ag) * (24 * t) = 576 * ((t + h) * (r + 2 * ag) + 2 * da * (r + da)) := pexpr_eq_of_norm e ((24 * pv 3 * (24 * pv 0 + 48 * pv 1) + 1152 * pv 4 * (pv 0 + pv 4)) + (24 * pv 0 + 48 * pv 1) * (24 * pv 2)) (576 * ((pv 2 + pv 3) * (pv 0 + 2 * pv 1) + 2 * pv 4 * (pv 0 + pv 4))) rfl
      exact le_of_mul_le_mul_left_p (succ_le_succ_p (zero_le_p 575)) (by rw [hL, ← hR]; exact hmid)

end PaperXXV.GnzDiagonalSub2
