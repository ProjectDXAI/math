/-!
Paper XX (Leaf 1 of 6): Division-Free Height-2 Atkinson Nilpotent Polynomial
Convolution over Arbitrary Commutative Rings, Hasse Idempotent Projectors,
Square-Zero Prony Jets, Hamming-Ball Threshold Pulses, and Sparse Cut Isolation.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
<= 250 active non-comment lines, zero `decide`, literal empty axiom footprint `[]`.
-/

namespace PaperXX.AtkinsonNilpotent

structure CRing (A : Type) where
  zero : A
  one  : A
  add  : A → A → A
  neg  : A → A
  mul  : A → A → A
  add_comm  : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero  : ∀ x, add x zero = x
  add_neg   : ∀ x, add x (neg x) = zero
  mul_comm  : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_one   : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

def CRing.sub {A : Type} (R : CRing A) (x y : A) : A := R.add x (R.neg y)

structure IDomain (A : Type) extends CRing A where
  domain : ∀ x y, mul x y = zero → x = zero ∨ y = zero

section GeneralRingAtkinson
variable {A : Type} (R : CRing A)

private theorem zero_add_r (x : A) : R.add R.zero x = x :=
  Eq.trans (R.add_comm R.zero x) (R.add_zero x)

private theorem neg_add_r (x : A) : R.add (R.neg x) x = R.zero :=
  Eq.trans (R.add_comm (R.neg x) x) (R.add_neg x)

private theorem add_right_cancel {x y t : A} (h : R.add x t = R.add y t) : x = y := by
  have h1 : R.add (R.add x t) (R.neg t) = R.add (R.add y t) (R.neg t) :=
    congrArg (fun u => R.add u (R.neg t)) h
  rw [R.add_assoc, R.add_assoc, R.add_neg, R.add_zero, R.add_zero] at h1; exact h1

private theorem mul_zero_r (x : A) : R.mul x R.zero = R.zero :=
  add_right_cancel R (t := R.mul x R.zero) (by rw [← R.left_distrib, R.add_zero, zero_add_r])

private theorem zero_mul_r (x : A) : R.mul R.zero x = R.zero :=
  Eq.trans (R.mul_comm R.zero x) (mul_zero_r R x)

private theorem right_distrib_r (x y z : A) :
    R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
  rw [R.mul_comm (R.add x y) z, R.left_distrib, R.mul_comm z x, R.mul_comm z y]

private theorem sub_add_cancel (x y : A) : R.add (R.sub x y) y = x := by
  dsimp [CRing.sub]; rw [R.add_assoc, neg_add_r, R.add_zero]

private theorem add_sub_cancel (x y : A) : R.sub (R.add x y) y = x := by
  dsimp [CRing.sub]; rw [R.add_assoc, R.add_neg, R.add_zero]

private theorem sub_self_r (x : A) : R.sub x x = R.zero := R.add_neg x

def polyEval (z : A) : List A → A
  | [] => R.zero
  | c :: cs => R.add c (R.mul z (polyEval z cs))

def mulLinearAux (a b prev : A) : List A → List A
  | [] => [R.mul b prev]
  | c :: cs => R.add (R.mul a c) (R.mul b prev) :: mulLinearAux a b c cs

def mulLinear (a b : A) (cs : List A) : List A := mulLinearAux R a b R.zero cs

private theorem polyEval_mulLinearAux (a b z prev : A) (cs : List A) :
    polyEval R z (mulLinearAux R a b prev cs) =
      R.add (R.mul b prev) (R.mul (R.add a (R.mul z b)) (polyEval R z cs)) := by
  induction cs generalizing prev with
  | nil => dsimp [mulLinearAux, polyEval]; rw [mul_zero_r, R.add_zero, mul_zero_r, R.add_zero]
  | cons c rest ih =>
    dsimp [mulLinearAux, polyEval]
    rw [ih c, R.left_distrib z (R.mul b c), ← R.mul_assoc z b c]
    have h1 : R.mul (R.add a (R.mul z b)) (R.add c (R.mul z (polyEval R z rest))) =
        R.add (R.add (R.mul a c) (R.mul (R.mul z b) c))
              (R.mul (R.add a (R.mul z b)) (R.mul z (polyEval R z rest))) := by
      rw [R.left_distrib, right_distrib_r R a (R.mul z b) c]
    have h2 : R.mul z (R.mul (R.add a (R.mul z b)) (polyEval R z rest)) =
        R.mul (R.add a (R.mul z b)) (R.mul z (polyEval R z rest)) := by
      rw [← R.mul_assoc z, R.mul_comm z (R.add a (R.mul z b)), R.mul_assoc]
    rw [h2, h1, ← R.add_assoc (R.add (R.mul a c) (R.mul b prev)),
        R.add_assoc (R.mul a c) (R.mul b prev) (R.mul (R.mul z b) c),
        R.add_comm (R.mul b prev) (R.mul (R.mul z b) c),
        ← R.add_assoc (R.mul a c) (R.mul (R.mul z b) c) (R.mul b prev),
        R.add_comm (R.add (R.mul a c) (R.mul (R.mul z b) c)) (R.mul b prev),
        R.add_assoc (R.mul b prev)]

theorem polyEval_mulLinear (a b z : A) (cs : List A) :
    polyEval R z (mulLinear R a b cs) = R.mul (R.add a (R.mul z b)) (polyEval R z cs) := by
  dsimp [mulLinear]; rw [polyEval_mulLinearAux, mul_zero_r, zero_add_r]

def atkinsonHist : List (A × A × A) → List A
  | [] => [R.one]
  | (x, y, w) :: rest => mulLinear R (R.sub y x) (R.sub w y) (atkinsonHist rest)

def atkinsonProdEval (z : A) : List (A × A × A) → A
  | [] => R.one
  | (x, y, w) :: rest => R.mul (R.add (R.sub y x) (R.mul z (R.sub w y))) (atkinsonProdEval z rest)

/-- Torsion-free height-2 Atkinson polynomial convolution theorem over every `CRing`. -/
theorem atkinsonHist_eval_factorization (z : A) (slots : List (A × A × A)) :
    polyEval R z (atkinsonHist R slots) = atkinsonProdEval R z slots := by
  induction slots with
  | nil => dsimp [atkinsonHist, atkinsonProdEval, polyEval]; rw [mul_zero_r, R.add_zero]
  | cons s rest ih =>
    cases s with | mk x yw => cases yw with | mk y w =>
      dsimp [atkinsonHist, atkinsonProdEval]; rw [polyEval_mulLinear, ih]

def twoR (x : A) : A := R.add x x
def threeR (x : A) : A := R.add x (twoR R x)
def sixR (x : A) : A := twoR R (threeR R x)

/-- Hasse `k = 2` idempotent derivative elimination over any `CRing`. -/
theorem hasse_idempotent_k2_cring (m : A) (hidem : R.mul m m = m) :
    R.sub (threeR R (R.mul m m)) (twoR R (R.mul m (R.mul m m))) = m ∧
    R.sub (sixR R m) (sixR R (R.mul m m)) = R.zero := by
  refine ⟨?_, ?_⟩
  · rw [hidem, hidem]; exact add_sub_cancel R m (twoR R m)
  · rw [hidem]; exact sub_self_r R (sixR R m)

def jetMul (x y : A × A) : A × A :=
  (R.mul x.1 y.1, R.add (R.mul x.1 y.2) (R.mul x.2 y.1))

/-- Square-zero nilpotency and slot inversion `(1 + v lambda)(1 - v lambda) = 1` over `CRing`. -/
theorem square_zero_jet_nilpotent_and_inv (u v : A) :
    jetMul R (R.zero, u) (R.zero, v) = (R.zero, R.zero) ∧
    jetMul R (R.one, v) (R.one, R.neg v) = (R.one, R.zero) := by
  refine ⟨?_, ?_⟩
  · dsimp [jetMul]; rw [zero_mul_r, zero_mul_r, mul_zero_r, R.add_zero]
  · dsimp [jetMul]
    have h1 : R.mul R.one R.one = R.one := R.mul_one R.one
    have h2 : R.mul R.one (R.neg v) = R.neg v := Eq.trans (R.mul_comm R.one (R.neg v)) (R.mul_one (R.neg v))
    rw [h1, h2, R.mul_one, neg_add_r]

end GeneralRingAtkinson

abbrev Bits := List Bool

def hammingWeight : Bits → Nat
  | [] => 0
  | false :: xs => hammingWeight xs
  | true  :: xs => (hammingWeight xs).succ

def histCoeff : Bits → Nat → Nat
  | [], 0 => 1
  | [], _ + 1 => 0
  | false :: xs, j => histCoeff xs j
  | true  :: _, 0 => 0
  | true  :: xs, r + 1 => histCoeff xs r

def kroneckerPulse : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 => kroneckerPulse i j

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | b + 1 => prefixSum f b + f (b + 1)

theorem atkinson_hamming_pulse_exact (xs : Bits) (j : Nat) :
    histCoeff xs j = kroneckerPulse (hammingWeight xs) j := by
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons b rest ih => cases b with | false => exact ih j | true => cases j with | zero => rfl | succ r => exact ih r

private theorem pulse_diag (n : Nat) : kroneckerPulse n n = 1 := by
  induction n with | zero => rfl | succ _ ih => exact ih

private theorem pulse_offdiag (n m : Nat) (h : n ≠ m) : kroneckerPulse n m = 0 := by
  induction n generalizing m with
  | zero => cases m with | zero => exact False.elim (h rfl) | succ _ => rfl
  | succ _ ih => cases m with | zero => rfl | succ j => exact ih j (fun e => h (congrArg Nat.succ e))

private theorem sum_pulse_lt (t b : Nat) (h : b < t) : prefixSum (kroneckerPulse t) b = 0 := by
  induction b with
  | zero => exact pulse_offdiag t 0 (fun e => Nat.lt_irrefl t (by rw [← e] at h; exact h))
  | succ k ih =>
    have hlt : k < t := Nat.lt_trans (Nat.lt_succ_self k) h
    have hne : t ≠ k + 1 := fun e => Nat.lt_irrefl t (by rw [← e] at h; exact h)
    dsimp [prefixSum]; rw [ih hlt, pulse_offdiag t (k + 1) hne]

private theorem sum_pulse_ge (t b : Nat) (h : t ≤ b) : prefixSum (kroneckerPulse t) b = 1 := by
  induction h with
  | refl =>
    cases t with
    | zero => rfl
    | succ i => dsimp [prefixSum]; rw [sum_pulse_lt (i + 1) i (Nat.lt_succ_self i), pulse_diag]
  | @step j hj ih =>
    have hne : t ≠ j + 1 := fun e => by rw [e] at hj; exact Nat.not_succ_le_self j hj
    dsimp [prefixSum]; rw [ih, pulse_offdiag t (j + 1) hne]

private theorem prefixSum_hist_eq (xs : Bits) (b : Nat) :
    prefixSum (histCoeff xs) b = prefixSum (kroneckerPulse (hammingWeight xs)) b := by
  induction b with
  | zero => exact atkinson_hamming_pulse_exact xs 0
  | succ k ih => dsimp [prefixSum]; rw [ih, atkinson_hamming_pulse_exact]

theorem atkinson_hamming_threshold_indicator (xs : Bits) (b : Nat) :
    (hammingWeight xs ≤ b → prefixSum (histCoeff xs) b = 1) ∧
    (b < hammingWeight xs → prefixSum (histCoeff xs) b = 0) :=
  ⟨fun h => Eq.trans (prefixSum_hist_eq xs b) (sum_pulse_ge (hammingWeight xs) b h),
   fun h => Eq.trans (prefixSum_hist_eq xs b) (sum_pulse_lt (hammingWeight xs) b h)⟩

section SparseSensors
variable {A : Type} (D : IDomain A)

abbrev Measure (T : Type) := List (T × T)

def powDom (x : A) : Nat → A
  | 0 => D.one
  | i + 1 => D.mul x (powDom x i)

def momentDom (i : Nat) : Measure A → A
  | [] => D.zero
  | (x, u) :: xs => D.add (D.mul u (powDom D x i)) (momentDom i xs)

def cutDom (y : A) : Measure A → Measure A
  | [] => []
  | (x, u) :: xs => (x, D.mul u (D.toCRing.sub x y)) :: cutDom y xs

def apartDom (x : A) : Measure A → Prop
  | [] => True
  | (y, _) :: xs => x ≠ y ∧ apartDom x xs

theorem sparse_cut_moment_shift (i : Nat) (xs : Measure A) (y : A) :
    D.add (momentDom D i (cutDom D y xs)) (D.mul y (momentDom D i xs)) = momentDom D (i + 1) xs := by
  let R := D.toCRing
  induction xs with
  | nil => dsimp [cutDom, momentDom]; rw [zero_add_r R, mul_zero_r R]
  | cons p l ih =>
    cases p with
    | mk x u =>
      dsimp [cutDom, momentDom, powDom]
      rw [R.left_distrib y, R.add_assoc, ← R.add_assoc (momentDom D i (cutDom D y l)),
          R.add_comm (momentDom D i (cutDom D y l)) (D.mul y (D.mul u (powDom D x i))),
          R.add_assoc (D.mul y (D.mul u (powDom D x i))), ih, ← R.add_assoc]
      have hc : D.add (D.mul (D.mul u (R.sub x y)) (powDom D x i)) (D.mul y (D.mul u (powDom D x i))) =
                D.mul u (D.mul x (powDom D x i)) := by
        rw [← R.mul_assoc y u, R.mul_comm y u, ← R.mul_assoc u x,
            ← right_distrib_r R (D.mul u (R.sub x y)) (D.mul u y),
            ← R.left_distrib u (R.sub x y) y, sub_add_cancel R]
      rw [hc]

theorem sparse_support_weight_isolation (l : Measure A) (x a : A)
    (hapart : apartDom x l)
    (hvan : ∀ i, i ≤ l.length → momentDom D i ((x, a) :: l) = D.zero) : a = D.zero := by
  let R := D.toCRing
  have gen : ∀ n (v : Measure A), v.length = n → ∀ b, apartDom x v →
      (∀ i, i ≤ n → momentDom D i ((x, b) :: v) = D.zero) → b = D.zero := by
    intro n
    induction n with
    | zero =>
      intro v heq b _ hv
      cases v with
      | nil => have z := hv 0 (Nat.le_refl 0); dsimp [momentDom, powDom] at z; rw [R.mul_one, R.add_zero] at z; exact z
      | cons _ _ => exact False.elim (Nat.noConfusion heq)
    | succ k ih =>
      intro v heq b hsep hv
      cases v with
      | nil => exact False.elim (Nat.noConfusion heq)
      | cons p xs =>
        cases p with
        | mk y t =>
          have hlen : (cutDom D y xs).length = k := by
            have hl : ∀ m : Measure A, (cutDom D y m).length = m.length := by
              intro m; induction m with | nil => rfl | cons q r ihr => cases q; exact congrArg Nat.succ ihr
            exact Eq.trans (hl xs) (Nat.succ.inj heq)
          have hap : apartDom x (cutDom D y xs) := by
            have ha : ∀ m : Measure A, apartDom x m → apartDom x (cutDom D y m) := by
              intro m hm; induction m with | nil => exact True.intro | cons q r ihr => cases q; exact ⟨hm.1, ihr hm.2⟩
            exact ha xs hsep.2
          have hcut : ∀ i, i ≤ k → momentDom D i ((x, D.mul b (R.sub x y)) :: cutDom D y xs) = D.zero := by
            intro i hi
            have sh := sparse_cut_moment_shift D i ((x, b) :: (y, t) :: xs) y
            rw [hv i (Nat.le_trans hi (Nat.le_succ k)), hv (i + 1) (Nat.succ_le_succ hi), mul_zero_r R, R.add_zero] at sh
            dsimp [cutDom, momentDom] at sh; rw [sub_self_r R y, mul_zero_r R, zero_mul_r R, zero_add_r R] at sh; exact sh
          cases D.domain b (R.sub x y) (ih (cutDom D y xs) hlen _ hap hcut) with
          | inl hb0 => exact hb0
          | inr hxy0 =>
            have hc := sub_add_cancel R x y; rw [hxy0, zero_add_r R] at hc
            exact False.elim (hsep.1 hc.symm)
  exact gen l.length l rfl a hapart hvan

end SparseSensors
end PaperXX.AtkinsonNilpotent
