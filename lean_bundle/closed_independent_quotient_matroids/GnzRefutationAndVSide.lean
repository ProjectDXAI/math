/-
Paper XXV Leaf 8 of 13: Exact Refutation of Linear-in-h Nominal Truncation
(-r^2 / 12 Asymptotic Deficit), Pure-Turan All-z Diagonal -r^2 / 6 Deficit, and
Unrestricted Universal V-Side Bracket & Canonical U/V Bipartite Reduction.

Standalone zero-explicit-import (implicit Init), <= 250 active LOC,
literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXV.GnzRefutationAndVSide

private theorem zero_le_p (n : Nat) : 0 <= n := by induction n with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem succ_le_succ_p {a b : Nat} (h : a <= b) : a + 1 <= b + 1 := by induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
private theorem add_le_add_left_p (k : Nat) {a b : Nat} (h : a <= b) : k + a <= k + b := by induction h with | refl => exact Nat.le.refl | step _ ih => exact Nat.le.step ih
private theorem add_le_add_right_p {a b : Nat} (h : a <= b) (k : Nat) : a + k <= b + k := by rw [Nat.add_comm a k, Nat.add_comm b k]; exact add_le_add_left_p k h
private theorem add_le_add_p {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := Nat.le_trans (add_le_add_right_p h1 c) (add_le_add_left_p b h2)
private theorem le_add_right_p (a b : Nat) : a <= a + b := by induction b with | zero => exact Nat.le.refl | succ _ ih => exact Nat.le.step ih
private theorem le_add_left_p (a b : Nat) : b <= a + b := by rw [Nat.add_comm]; exact le_add_right_p b a
private theorem le_of_add_le_add_right_p : ∀ {a b c : Nat}, a + c <= b + c -> a <= b
  | _, _, 0, h => by rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | _, _, _ + 1, h => le_of_add_le_add_right_p (Nat.le_of_succ_le_succ h)
private theorem add_right_cancel_p : ∀ {a b c : Nat}, a + c = b + c -> a = b
  | _, _, 0, h => by rw [Nat.add_zero, Nat.add_zero] at h; exact h
  | _, _, _ + 1, h => add_right_cancel_p (Nat.succ.inj h)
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

private inductive PExpr where | c : Nat -> PExpr | v : Nat -> PExpr | add : PExpr -> PExpr -> PExpr | mul : PExpr -> PExpr -> PExpr
private instance : Add PExpr := ⟨PExpr.add⟩
private instance : Mul PExpr := ⟨PExpr.mul⟩
private instance (n : Nat) : OfNat PExpr n := ⟨PExpr.c n⟩
private abbrev pv (i : Nat) : PExpr := PExpr.v i

private def PExpr.eval (env : Nat -> Nat) : PExpr -> Nat
  | .c k => k | .v i => env i | .add a b => a.eval env + b.eval env | .mul a b => a.eval env * b.eval env
private abbrev Mono := List Nat
private abbrev Poly := List (Nat × Mono)
private def insertVar (x : Nat) : Mono -> Mono
  | [] => [x] | y :: ys => match Nat.ble x y with | true => x :: y :: ys | false => y :: insertVar x ys
private def mergeVars : Mono -> Mono -> Mono | [], ys => ys | x :: xs, ys => insertVar x (mergeVars xs ys)
private def eqVars : Mono -> Mono -> Bool
  | [], [] => true | [], _ :: _ => false | _ :: _, [] => false
  | x :: xs, y :: ys => match Nat.beq x y with | true => eqVars xs ys | false => false
private def ltVars : Mono -> Mono -> Bool
  | [], [] => false | [], _ :: _ => true | _ :: _, [] => false
  | x :: xs, y :: ys => match Nat.beq x y with | true => ltVars xs ys | false => Nat.ble x y
private def insertTermPos (k : Nat) (vs : Mono) : Poly -> Poly
  | [] => [(k, vs)]
  | (k2, vs2) :: tl =>
      match eqVars vs vs2 with
      | true => (k + k2, vs2) :: tl
      | false => match ltVars vs vs2 with | true => (k, vs) :: (k2, vs2) :: tl | false => (k2, vs2) :: insertTermPos k vs tl
private def insertTerm : Nat -> Mono -> Poly -> Poly | 0, _, p => p | k + 1, vs, p => insertTermPos (k + 1) vs p
private def addPoly : Poly -> Poly -> Poly | [], q => q | (k, vs) :: p, q => insertTerm k vs (addPoly p q)
private def mulTermPoly (k : Nat) (vs : Mono) : Poly -> Poly
  | [] => [] | (k2, vs2) :: tl => insertTerm (k * k2) (mergeVars vs vs2) (mulTermPoly k vs tl)
private def mulPoly : Poly -> Poly -> Poly | [], _ => [] | (k, vs) :: p, q => addPoly (mulTermPoly k vs q) (mulPoly p q)
private def normExpr : PExpr -> Poly
  | .c 0 => [] | .c (k + 1) => [(k + 1, [])] | .v i => [(1, [i])]
  | .add a b => addPoly (normExpr a) (normExpr b) | .mul a b => mulPoly (normExpr a) (normExpr b)
private def evalVars (env : Nat -> Nat) : Mono -> Nat | [] => 1 | x :: xs => env x * evalVars env xs
private def evalPoly (env : Nat -> Nat) : Poly -> Nat | [] => 0 | (k, vs) :: tl => k * evalVars env vs + evalPoly env tl
private def polyLeAux : Poly -> Poly -> Bool
  | [], [] => true | [], _ :: _ => false
  | (k2, vs2) :: qtl, p =>
      match p with
      | [] => true
      | (k1, vs1) :: ptl =>
          match eqVars vs1 vs2 with
          | true => match Nat.ble k1 k2 with | true => polyLeAux qtl ptl | false => false
          | false => match ltVars vs2 vs1 with | true => polyLeAux qtl ((k1, vs1) :: ptl) | false => false
private def polyLe (p q : Poly) : Bool := polyLeAux q p

private theorem eqVars_sound : ∀ {xs ys : Mono}, eqVars xs ys = true -> xs = ys
  | [], [], _ => rfl | [], _ :: _, h => by cases h | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      dsimp [eqVars] at h
      cases hxy : Nat.beq x y with | false => rw [hxy] at h; cases h | true => rw [hxy] at h; rw [nat_eq_of_beq_true hxy, eqVars_sound h]
private theorem evalVars_insertVar (env : Nat -> Nat) (x : Nat) (ys : Mono) : evalVars env (insertVar x ys) = env x * evalVars env ys := by
  induction ys with | nil => rfl | cons y ys ih => dsimp [insertVar]; cases Nat.ble x y with | true => rfl | false => dsimp [evalVars]; rw [ih, mul_left_comm_p]
private theorem evalVars_mergeVars (env : Nat -> Nat) (xs ys : Mono) : evalVars env (mergeVars xs ys) = evalVars env xs * evalVars env ys := by
  induction xs with | nil => dsimp [mergeVars, evalVars]; rw [Nat.one_mul] | cons x xs ih => dsimp [mergeVars, evalVars]; rw [evalVars_insertVar, ih, mul_assoc_p]
private theorem evalPoly_insertTermPos (env : Nat -> Nat) (k : Nat) (vs : Mono) (p : Poly) :
    evalPoly env (insertTermPos k vs p) = k * evalVars env vs + evalPoly env p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with
      | mk k2 vs2 =>
          dsimp [insertTermPos]
          cases heq : eqVars vs vs2 with
          | true => dsimp [evalPoly]; rw [eqVars_sound heq, right_distrib_p, Nat.add_assoc]
          | false => cases ltVars vs vs2 with | true => rfl | false => dsimp [evalPoly]; rw [ih, ← Nat.add_assoc, Nat.add_comm (k2 * evalVars env vs2), Nat.add_assoc]
private theorem evalPoly_insertTerm (env : Nat -> Nat) (k : Nat) (vs : Mono) (p : Poly) :
    evalPoly env (insertTerm k vs p) = k * evalVars env vs + evalPoly env p := by
  cases k with | zero => dsimp [insertTerm]; rw [Nat.zero_mul, Nat.zero_add] | succ k' => exact evalPoly_insertTermPos env (k' + 1) vs p
private theorem evalPoly_addPoly (env : Nat -> Nat) (p q : Poly) : evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with | nil => dsimp [addPoly, evalPoly]; rw [Nat.zero_add] | cons hd tl ih => cases hd with | mk k vs => dsimp [addPoly, evalPoly]; rw [evalPoly_insertTerm, ih, Nat.add_assoc]
private theorem evalPoly_mulTermPoly (env : Nat -> Nat) (k : Nat) (vs : Mono) (q : Poly) :
    evalPoly env (mulTermPoly k vs q) = (k * evalVars env vs) * evalPoly env q := by
  induction q with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with
      | mk k2 vs2 =>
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
  dsimp [polyLe] at h
  induction q generalizing p with
  | nil => cases p with | nil => exact Nat.le.refl | cons _ _ => dsimp [polyLeAux] at h; cases h
  | cons qhd qtl ihq =>
      cases p with
      | nil => exact zero_le_p _
      | cons phd ptl =>
          cases phd with | mk k1 vs1 => cases qhd with | mk k2 vs2 =>
            dsimp [polyLeAux] at h
            cases heq : eqVars vs1 vs2 with
            | true =>
                rw [heq] at h; cases hble : Nat.ble k1 k2 with
                | false => rw [hble] at h; cases h
                | true => rw [hble] at h; dsimp [evalPoly]; rw [eqVars_sound heq]; exact add_le_add_p (mul_le_mul_right_p (nat_le_of_ble_true hble) _) (ihq ptl h)
            | false =>
                rw [heq] at h; cases hlt : ltVars vs2 vs1 with
                | false => rw [hlt] at h; cases h
                | true => rw [hlt] at h; dsimp [evalPoly]; exact Nat.le_trans (ihq _ h) (le_add_left_p _ _)
private theorem pexpr_eq_of_norm (env : Nat -> Nat) (a b : PExpr) (h : normExpr a = normExpr b) : PExpr.eval env a = PExpr.eval env b := by
  rw [← evalPoly_normExpr env a, ← evalPoly_normExpr env b, h]
private theorem pexpr_le_of_norm (env : Nat -> Nat) (a b : PExpr) (h : polyLe (normExpr a) (normExpr b) = true) : PExpr.eval env a <= PExpr.eval env b := by
  rw [← evalPoly_normExpr env a, ← evalPoly_normExpr env b]; exact polyLe_sound env _ _ h

/-- Naive linear-in-h nominal truncation formula whose asymptotic deficit is -r^2 / 12. -/
def nominalLinearTrunc (u0 rU s1 r : Nat) : Nat :=
  let tail := (r - rU) * (u0 - rU)
  let ag := rU - s1
  let hmax := if ag <= s1 then ag else s1
  let b0 := u0 - 2 * s1
  let v0 := ag * (u0 - s1)
  let v1 := (v0 + hmax * (2 * b0 + 2 * s1)) - hmax * (u0 + rU)
  tail + (if v0 <= v1 then v0 else v1)

/-- Theorem 1 (Exact Refutation of Naive Linear-in-h Nominal Truncation & -r^2 / 12 Deficit). -/
theorem nominal_linear_truncation_refutation_and_1_12_deficit (k : Nat) :
    (nominalLinearTrunc 8 4 3 4 + 4 * 7 + 2 * (4 * 4) + 1 = 4 * (2 * 8 + 2 * 8 - 16)) /\
    (nominalLinearTrunc 50 25 21 25 + 25 * 46 + 2 * (25 * 25) + 2 = 25 * (2 * 50 + 2 * 50 - 102)) /\
    (nominalLinearTrunc 60 30 25 30 + 30 * 55 + 2 * (30 * 30) + 15 = 30 * (2 * 60 + 2 * 60 - 122)) /\
    (let r := 6 * k; let sE := 11 * k; let LU := 3 * (k * k)
     12 * (LU + r * sE + 2 * (r * r)) + r * r = 12 * (r * (4 * r))) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  let e : Nat -> Nat | _ => k
  exact pexpr_eq_of_norm e
    (12 * (3 * (pv 0 * pv 0) + (6 * pv 0) * (11 * pv 0) + 2 * ((6 * pv 0) * (6 * pv 0))) + (6 * pv 0) * (6 * pv 0))
    (12 * ((6 * pv 0) * (4 * (6 * pv 0)))) rfl

/-- Theorem 2 (Exact Pure-Turan All-z Balanced Slice -r^2 / 6 Quadratic Deficit at r = 3*k, s1 = 2*k). -/
theorem pure_turan_allz_diagonal_1_6_deficit (k : Nat) :
    let r := 3 * k; let ag := k
    6 * ((2 * ag) * k) + 2 * (r * r) <= 12 * (r * ag) /\
    2 * ((3 * ag) * (3 * k)) + 2 * (r * r) = 12 * (r * ag) /\
    (4 * ag) * (3 * k) + 2 * (r * r) <= 12 * (r * ag) := by
  let e : Nat -> Nat | _ => k
  refine ⟨?_, ?_, ?_⟩
  · exact pexpr_le_of_norm e (6 * ((2 * pv 0) * pv 0) + 2 * ((3 * pv 0) * (3 * pv 0))) (12 * ((3 * pv 0) * pv 0)) rfl
  · exact pexpr_eq_of_norm e (2 * ((3 * pv 0) * (3 * pv 0)) + 2 * ((3 * pv 0) * (3 * pv 0))) (12 * ((3 * pv 0) * pv 0)) rfl
  · exact pexpr_le_of_norm e ((4 * pv 0) * (3 * pv 0) + 2 * ((3 * pv 0) * (3 * pv 0))) (12 * ((3 * pv 0) * pv 0)) rfl

private def vside_hi_pair : PExpr × PExpr :=
  let psv := pv 0; let pds := pv 1; let pq := pv 2; let pg := pv 3
  let prV := psv + pds; let pr := prV + (pq + pg)
  (pr * (pr + prV + pq), (pr + pq) * (pds + (pq + pg)) + pr * psv + pr * pr)

private theorem vside_hi_ok : polyLe (normExpr vside_hi_pair.1) (normExpr vside_hi_pair.2) = true := rfl

/-- Theorem 3 (Restricted V-Bracket Counterexample & Unrestricted Universal V-Side Bipartite Reduction). -/
theorem restricted_vside_counterexample_and_unrestricted_repair
    (r u0 v0 e rV dv sv dsv s1 sE phiU : Nat)
    (hv : v0 = rV + dv) (hr : r = sv + dsv) (hsv_rV : sv <= rV) (hrV_r : rV <= r)
    (hv_2r : v0 <= 2 * r) (he_uv : u0 + v0 <= e) (hsE : s1 + sv <= sE)
    (hU : r * u0 <= phiU + r * s1 + r * r) :
    ((48 - 15) * (25 - 13) + 25 * 13 + 25 * 15 + 2 * (25 * 25) + 54 = 2 * 25 * 48) /\
    (r * v0 <= dv * dsv + r * sv + r * r) /\
    (r * (2 * u0 + 2 * v0) <= dv * dsv + phiU + r * sE + 2 * (r * r) + r * e) := by
  have hV : r * v0 <= dv * dsv + r * sv + r * r := by
    cases Nat.le_total v0 (r + rV) with
    | inl hle =>
        cases exists_add_of_le_p hle with
        | intro g hg =>
            cases exists_add_of_le_p hrV_r with
            | intro drV hdrV =>
                have hdv_g : dv + g = r := add_left_cancel_p (by rw [← Nat.add_assoc, ← hv, hg, Nat.add_comm])
                apply le_of_add_le_add_right_p (c := dv * sv)
                have h1 : (dv * dsv + r * sv + r * r) + dv * sv = dv * r + r * sv + r * r := by
                  rw [hr]; let e1 : Nat -> Nat | 0 => dv | 1 => sv | _ => dsv
                  exact pexpr_eq_of_norm e1 ((pv 0 * pv 2 + (pv 1 + pv 2) * pv 1 + (pv 1 + pv 2) * (pv 1 + pv 2)) + pv 0 * pv 1)
                    (pv 0 * (pv 1 + pv 2) + (pv 1 + pv 2) * pv 1 + (pv 1 + pv 2) * (pv 1 + pv 2)) rfl
                rw [h1, hv, ← hdrV]
                have hreq : rV + drV = dv + g := by rw [hdrV, hdv_g]
                let e2 : Nat -> Nat | 0 => rV | 1 => drV | 2 => dv | 3 => g | _ => sv
                have hstep : (rV + drV) * (rV + dv) + dv * sv <=
                             dv * (rV + drV) + (dv + g) * sv + (rV + drV) * (rV + drV) :=
                  pexpr_le_of_norm e2 ((pv 0 + pv 1) * (pv 0 + pv 2) + pv 2 * pv 4)
                    (pv 2 * (pv 0 + pv 1) + (pv 2 + pv 3) * pv 4 + (pv 0 + pv 1) * (pv 0 + pv 1)) rfl
                rw [← hreq] at hstep; exact hstep
    | inr hge =>
        cases exists_add_of_le_p hge with
        | intro q hq =>
            cases exists_add_of_le_p hsv_rV with
            | intro ds hds =>
                cases exists_add_of_le_p hrV_r with
                | intro drV hdrV =>
                    cases exists_add_of_le_p hv_2r with
                    | intro gap hgap =>
                        have hdv_eq : dv = r + q := add_left_cancel_p (c := rV) (by rw [← hv, ← hq, Nat.add_comm r rV, Nat.add_assoc])
                        have hds_eq : dsv = ds + drV := add_left_cancel_p (c := sv) (by rw [← hr, ← hdrV, ← hds, Nat.add_assoc])
                        have hq_gap : q + gap = drV := by
                          have h1 : (r + rV + q) + gap = (r + rV) + drV := by
                            rw [hq, hgap, ← hdrV]; let e0 : Nat -> Nat | 0 => rV | _ => drV
                            exact pexpr_eq_of_norm e0 (2 * (pv 0 + pv 1)) (((pv 0 + pv 1) + pv 0) + pv 1) rfl
                          rw [Nat.add_assoc] at h1; exact add_left_cancel_p h1
                        rw [hdv_eq, hds_eq, ← hq, ← hdrV, ← hds, ← hq_gap]
                        let e3 : Nat -> Nat | 0 => sv | 1 => ds | 2 => q | _ => gap
                        exact pexpr_le_of_norm e3 vside_hi_pair.1 vside_hi_pair.2 vside_hi_ok
  refine ⟨rfl, hV, ?_⟩
  have hsum := add_le_add_p (add_le_add_p hU hV) (mul_le_mul_left_p r he_uv)
  have hsEm := mul_le_mul_left_p r hsE; rw [Nat.left_distrib r s1 sv] at hsEm
  let eL : Nat -> Nat | 0 => r | 1 => u0 | _ => v0
  have hL : r * u0 + r * v0 + r * (u0 + v0) = r * (2 * u0 + 2 * v0) :=
    pexpr_eq_of_norm eL (pv 0 * pv 1 + pv 0 * pv 2 + pv 0 * (pv 1 + pv 2)) (pv 0 * (2 * pv 1 + 2 * pv 2)) rfl
  let eR : Nat -> Nat | 0 => dv * dsv | 1 => phiU | 2 => r * s1 | 3 => r * sv | 4 => r * r | _ => r * e
  have hR : (phiU + r * s1 + r * r) + (dv * dsv + r * sv + r * r) + r * e =
            dv * dsv + phiU + (r * s1 + r * sv) + 2 * (r * r) + r * e :=
    pexpr_eq_of_norm eR ((pv 1 + pv 2 + pv 4) + (pv 0 + pv 3 + pv 4) + pv 5)
      (pv 0 + pv 1 + (pv 2 + pv 3) + 2 * pv 4 + pv 5) rfl
  rw [hL, hR] at hsum
  exact Nat.le_trans hsum
    (add_le_add_right_p (add_le_add_right_p (add_le_add_left_p (dv * dsv + phiU) hsEm) (2 * (r * r))) (r * e))

end PaperXXV.GnzRefutationAndVSide
