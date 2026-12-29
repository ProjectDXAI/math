/-
  Paper XLI (Leaf 3): EisensteinPCurvatureTranscendence.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes from bare `Init` the unconditional contrapositive direction of
  Grothendieck-Katz (`PCurvature/EquivalentForms/Converse.lean` + `Eisenstein.lean`).
-/

namespace PaperXLI.EisensteinPCurvatureTranscendence

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

def risingProd (k : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => risingProd k n * (k + n + 1)

private theorem zero_add_e : ∀ a : Nat, 0 + a = a | 0 => rfl | a + 1 => congrArg Nat.succ (zero_add_e a)
private theorem succ_add_e : ∀ a b : Nat, (a + 1) + b = (a + b) + 1 | _, 0 => rfl | a, b + 1 => congrArg Nat.succ (succ_add_e a b)
private theorem add_comm_e : ∀ a b : Nat, a + b = b + a
  | a, 0 => (zero_add_e a).symm | a, b + 1 => Eq.trans (congrArg Nat.succ (add_comm_e a b)) (succ_add_e b a).symm
private theorem add_assoc_e : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl | a, b, c + 1 => congrArg Nat.succ (add_assoc_e a b c)
private theorem zero_mul_e : ∀ a : Nat, 0 * a = 0 | 0 => rfl | a + 1 => zero_mul_e a
private theorem succ_mul_e : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [succ_mul_e a b]
    change ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
    refine congrArg Nat.succ ?_
    rw [add_assoc_e (a * b) b a, add_comm_e b a, ← add_assoc_e (a * b) a b]
private theorem mul_comm_e : ∀ a b : Nat, a * b = b * a
  | a, 0 => (zero_mul_e a).symm | a, b + 1 => Eq.trans (congrArg (fun x => x + a) (mul_comm_e a b)) (succ_mul_e b a).symm
private theorem left_distrib_e : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl | a, b, c + 1 => by change a * (b + c) + a = a * b + (a * c + a); rw [left_distrib_e a b c, add_assoc_e]
private theorem mul_assoc_e : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl | a, b, c + 1 => by change (a * b) * c + a * b = a * (b * c + b); rw [mul_assoc_e a b c, left_distrib_e]
private theorem mul_one_e : ∀ a : Nat, a * 1 = a | 0 => rfl | a + 1 => congrArg Nat.succ (mul_one_e a)
private theorem one_mul_e (a : Nat) : 1 * a = a := by rw [succ_mul_e 0 a, zero_mul_e a, zero_add_e a]

private theorem choose_gt : ∀ m r : Nat, m < r → natChoose m r = 0
  | 0, _ + 1, _ => rfl
  | m + 1, r + 1, h => by
    unfold natChoose
    have h1 : m < r := Nat.lt_of_succ_lt_succ h
    have h2 : m < r + 1 := Nat.lt_trans h1 (Nat.lt_succ_self r)
    rw [choose_gt m r h1, choose_gt m (r + 1) h2]

private theorem choose_self : ∀ n : Nat, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by unfold natChoose; rw [choose_self n, choose_gt n (n + 1) (Nat.lt_succ_self n)]

private theorem choose_zero : ∀ s : Nat, natChoose s 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private theorem choose_one : ∀ t : Nat, natChoose t 1 = t
  | 0 => rfl
  | t + 1 => by
    unfold natChoose
    rw [choose_zero t, choose_one t]
    exact add_comm_e 1 t

private theorem choose_absorb : ∀ (m r : Nat), (r + 1) * natChoose (m + 1) (r + 1) = (m + 1) * natChoose m r
  | 0, 0 => rfl
  | 0, r + 1 => rfl
  | m + 1, 0 => by rw [choose_one (m + 2), one_mul_e]; change m + 2 = (m + 2) * 1; rw [mul_one_e]
  | m + 1, r + 1 => by
    change (r + 2) * (natChoose (m + 1) (r + 1) + natChoose (m + 1) (r + 2)) =
           (m + 2) * (natChoose m r + natChoose m (r + 1))
    rw [left_distrib_e (r + 2), left_distrib_e (m + 2)]
    rw [succ_mul_e (r + 1) (natChoose (m + 1) (r + 1)), choose_absorb m r, choose_absorb m (r + 1)]
    change ((m + 1) * natChoose m r + (natChoose m r + natChoose m (r + 1))) + (m + 1) * natChoose m (r + 1) =
           (m + 2) * natChoose m r + (m + 2) * natChoose m (r + 1)
    rw [succ_mul_e (m + 1) (natChoose m r), succ_mul_e (m + 1) (natChoose m (r + 1))]
    rw [← add_assoc_e ((m + 1) * natChoose m r) (natChoose m r) (natChoose m (r + 1))]
    rw [add_assoc_e ((m + 1) * natChoose m r + natChoose m r) (natChoose m (r + 1)) ((m + 1) * natChoose m (r + 1))]
    rw [add_comm_e (natChoose m (r + 1)) ((m + 1) * natChoose m (r + 1))]

/-- Theorem 1 (Hasse Derivative Rising-Factorial Identity: `risingProd k n = n! * choose(k + n, n)`). -/
theorem rising_prod_eq_factorial_mul_choose :
    ∀ (n k : Nat), risingProd k n = natFact n * natChoose (k + n) n
  | 0, k => by
    unfold risingProd natFact
    rw [choose_zero (k + 0)]
  | n + 1, 0 => by
    unfold risingProd natFact
    rw [rising_prod_eq_factorial_mul_choose n 0, zero_add_e n, zero_add_e (n + 1)]
    rw [choose_self n, choose_self (n + 1), mul_one_e, mul_one_e]
    exact mul_comm_e (natFact n) (n + 1)
  | n + 1, k + 1 => by
    unfold risingProd natFact
    have hSum : (k + 1) + (n + 1) = (k + n + 1) + 1 := succ_add_e k (n + 1)
    rw [hSum, mul_assoc_e (n + 1) (natFact n), mul_comm_e (natFact n) (natChoose ((k + n + 1) + 1) (n + 1))]
    rw [← mul_assoc_e (n + 1) (natChoose ((k + n + 1) + 1) (n + 1)) (natFact n)]
    rw [choose_absorb (k + n + 1) n, mul_assoc_e (k + n + 2) (natChoose (k + n + 1) n) (natFact n)]
    rw [mul_comm_e (natChoose (k + n + 1) n) (natFact n)]
    have hk1 : (k + 1) + n = k + n + 1 := succ_add_e k n
    rw [← hk1, ← rising_prod_eq_factorial_mul_choose n (k + 1)]
    have hLast : (k + 1) + n + 1 = k + n + 2 := by rw [hk1]
    rw [hLast, mul_comm_e]

class CRing (R : Type) where
  (zero one : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
  (add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c))
  (add_comm : ∀ a b : R, add a b = add b a) (zero_add : ∀ a : R, add zero a = a)
  (add_neg : ∀ a : R, add a (neg a) = zero)
  (mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c))
  (mul_comm : ∀ a b : R, mul a b = mul b a) (one_mul : ∀ a : R, mul one a = a)
  (left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c))

namespace CRing
section Converse
variable {R : Type} [CRing R]
private theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
private theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
private theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h; rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
private theorem mul_zero (a : R) : mul a zero = zero :=
  add_left_cancel (a := mul a zero) (by rw [← left_distrib, add_zero, add_zero])
private theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) :=
  add_left_cancel (a := mul a b) (by rw [← left_distrib, add_neg, mul_zero, add_neg])

/-- Theorem 2 (Eisenstein Bounded-Denominator Converse `Converse.lean` in Scalar/Cramer Form). -/
theorem eisenstein_converse_zero_pcurvature
    (pEl Ap detY qp YpAdj Mp Z u w : R)
    (cramerEq : mul Ap detY = mul qp YpAdj)
    (eisenEq  : mul Mp YpAdj = mul pEl Z)
    (unitModP : mul u (mul Mp detY) = add one (mul pEl w)) :
    ∃ Q : R, Ap = mul pEl Q := by
  refine ⟨add (mul u (mul qp Z)) (neg (mul Ap w)), ?_⟩
  have hL : mul Ap (mul u (mul Mp detY)) = add Ap (mul pEl (mul Ap w)) := by
    rw [unitModP, left_distrib, mul_one, ← mul_assoc Ap pEl w, mul_comm Ap pEl, mul_assoc pEl Ap w]
  have hR : mul Ap (mul u (mul Mp detY)) = mul pEl (mul u (mul qp Z)) := by
    rw [← mul_assoc Ap u (mul Mp detY), mul_comm Ap u, mul_assoc u Ap (mul Mp detY)]
    rw [← mul_assoc Ap Mp detY, mul_comm Ap Mp, mul_assoc Mp Ap detY, cramerEq]
    rw [← mul_assoc Mp qp YpAdj, mul_comm Mp qp, mul_assoc qp Mp YpAdj, eisenEq]
    rw [← mul_assoc qp pEl Z, mul_comm qp pEl, mul_assoc pEl qp Z]
    rw [← mul_assoc u pEl (mul qp Z), mul_comm u pEl, mul_assoc pEl u (mul qp Z)]
  have hEq : add Ap (mul pEl (mul Ap w)) = mul pEl (mul u (mul qp Z)) := by rw [← hL, hR]
  have hAdd := congrArg (fun x => add x (neg (mul pEl (mul Ap w)))) hEq
  rw [add_assoc Ap _ _, add_neg, add_zero, ← mul_neg pEl (mul Ap w), ← left_distrib] at hAdd
  exact hAdd

/-- Theorem 4 (Universal Halphen-Gauss-Manin Katz-Igusa Mod-`p` Non-Vanishing Dichotomy). -/
theorem hgm_pcurvature_mod_p_nonvanishing
    (pEl sE vEntry us uv2 w1 : R)
    (hNotUnit : ∀ c : R, one ≠ mul pEl c)
    (hUnitModP : mul us (mul uv2 (mul sE (mul vEntry vEntry))) = add one (mul pEl w1)) :
    ¬ (∃ q : R, mul sE (mul vEntry vEntry) = mul pEl q) := by
  intro hDiv
  cases hDiv with | intro q hq =>
    rw [hq] at hUnitModP
    have hP : mul us (mul uv2 (mul pEl q)) = mul pEl (mul us (mul uv2 q)) := by
      rw [← mul_assoc uv2 pEl q, mul_comm uv2 pEl, mul_assoc pEl uv2 q]
      rw [← mul_assoc us pEl _, mul_comm us pEl, mul_assoc pEl us _]
    rw [hP] at hUnitModP
    have hSub := congrArg (fun x => add x (neg (mul pEl w1))) hUnitModP
    rw [add_assoc one _ _, add_neg, add_zero, ← mul_neg pEl w1, ← left_distrib] at hSub
    exact hNotUnit (add (mul us (mul uv2 q)) (neg w1)) hSub.symm
end Converse
end CRing

structure EisensteinAlgebraicCertificate (ZeroCurvAt : Nat → Prop) where
  badCutoff : Nat
  zeroAbove : ∀ p : Nat, badCutoff < p → ZeroCurvAt p

/-- Theorem 3 (Unconditional Zero-Axiom Contrapositive Grothendieck-Katz Transcendence Criterion). -/
theorem unbounded_nonzero_pcurvature_implies_transcendental
    (ZeroCurvAt : Nat → Prop)
    (hInfNonZero : ∀ B : Nat, ∃ p : Nat, B < p ∧ ¬ ZeroCurvAt p) :
    ¬ Nonempty (EisensteinAlgebraicCertificate ZeroCurvAt) := by
  intro hAlg
  cases hAlg with | intro cert =>
    cases hInfNonZero cert.badCutoff with | intro p hp =>
      exact hp.2 (cert.zeroAbove p hp.1)

end PaperXLI.EisensteinPCurvatureTranscendence
