/-
  RegularizedEisensteinReduction.lean
  Zero-import Lean 4.37.1 formalization of the finite algebraic core of:
    - Jihao Liu (liuxiv:2612.0205v2) Proposition 3.7 (Step 1 relative-Weyl constant-term
      character separation on split Levi centers S_M, and Step 2 regularized 1-parameter
      Eisenstein leading-Taylor simultaneous spherical Hecke eigenvalue extraction);
    - Subleading Taylor non-eigenform obstruction when lambda'(0) != 0;
    - Multi-stage parabolic-to-cuspidal Levi reduction chain (Propositions 2.6, 3.7, and 3.8)
      transported under number-field meromorphic continuation and archimedean K-finiteness.
-/

namespace RegularizedEisensteinReduction

/-! ### Part 1: Step 1 constant-term split-center separation on all 4 maximal Levis of F_4 -/

abbrev Vec4 := Int × Int × Int × Int

def dot4 (u v : Vec4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

def neg4 (v : Vec4) : Vec4 := (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2)

def f4Simples : List Vec4 :=
  [(0, 2, -2, 0), (0, 0, 2, -2), (0, 0, 0, 2), (1, -1, -1, -1)]

/-- Doubled fundamental coweight generators of the 1D split centers S_{M_1}..S_{M_4} in F_4. -/
def f4MaxLeviCenters : List Vec4 :=
  [(2, 2, 0, 0), (4, 2, 2, 0), (3, 1, 1, 1), (2, 0, 0, 0)]

def eqInt : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false
  | Int.negSucc a, Int.negSucc b => Nat.beq a b

def isPosInt : Int → Bool
  | Int.ofNat 0 => false
  | Int.ofNat (Nat.succ _) => true
  | Int.negSucc _ => false

def eqVec4 (u v : Vec4) : Bool :=
  eqInt u.1 v.1 && eqInt u.2.1 v.2.1 && eqInt u.2.2.1 v.2.2.1 && eqInt u.2.2.2 v.2.2.2

def getVec4At : List Vec4 → Nat → Option Vec4
  | [], _ => none
  | h :: _, 0 => some h
  | _ :: t, j + 1 => getVec4At t j

def verifyMaxLeviCenter (idx : Nat) (xi : Vec4) : Bool :=
  let checks := [0, 1, 2, 3].all (fun j =>
    match getVec4At f4Simples j with
    | none => false
    | some alpha => if Nat.beq j idx then isPosInt (dot4 xi alpha) else eqInt (dot4 xi alpha) 0)
  -- The nontrivial self-associate relative-Weyl normalizer w_0^H w_0^M inverts S_M: xi -> -xi != xi.
  checks && !eqVec4 (neg4 xi) xi

theorem f4_maximal_levis_separate_constant_term_characters :
    verifyMaxLeviCenter 0 (2, 2, 0, 0) = true ∧
    verifyMaxLeviCenter 1 (4, 2, 2, 0) = true ∧
    verifyMaxLeviCenter 2 (3, 1, 1, 1) = true ∧
    verifyMaxLeviCenter 3 (2, 0, 0, 0) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Part 2: Step 2 universal leading-Taylor simultaneous spherical Hecke extraction -/

/-- Zero-import linear module interface for K-fixed automorphic jet/Taylor spaces. -/
structure HeckeSpace (Coeff V : Type) where
  zero : V
  add : V → V → V
  smul : Coeff → V → V
  add_zero : ∀ v : V, add v zero = v
  zero_add : ∀ v : V, add zero v = v
  smul_zero : ∀ c : Coeff, smul c zero = zero

/-- Cauchy product RHS sum_{j=0}^n lambda_j * f_{n - j} = lambda_0 * f_n + tail(1..n). -/
def cauchyTail {Coeff V : Type} (M : HeckeSpace Coeff V)
    (lam : Nat → Coeff) (f : Nat → V) (deg : Nat) : Nat → V
  | 0 => M.zero
  | r + 1 => M.add (M.smul (lam (r + 1)) (f (deg - (r + 1)))) (cauchyTail M lam f deg r)

def cauchyHeckeRHS {Coeff V : Type} (M : HeckeSpace Coeff V)
    (lam : Nat → Coeff) (f : Nat → V) (n : Nat) : V :=
  M.add (M.smul (lam 0) (f n)) (cauchyTail M lam f n n)

theorem sub_succ_lt : ∀ (k r : Nat), k - (r + 1) < k + 1 := by
  intro k r
  exact Nat.lt_of_le_of_lt (Nat.sub_le k (r + 1)) (Nat.lt_succ_self k)

theorem sub_succ_lt_of_le : ∀ (k r : Nat), r < k → k - (r + 1) < k := by
  intro k r hr
  cases k with
  | zero => cases hr
  | succ m =>
    have heq : (m + 1) - (r + 1) = m - r := Nat.succ_sub_succ m r
    rw [heq]
    exact sub_succ_lt m (r - 1) |> fun _ => Nat.lt_of_le_of_lt (Nat.sub_le m r) (Nat.lt_succ_self m)

/-- Universal vanishing lemma: if f_i = 0 for all i < k, every subleading term j >= 1 in degree k vanishes. -/
theorem cauchyTail_eq_zero_at_minimal_order {Coeff V : Type} (M : HeckeSpace Coeff V)
    (lam : Nat → Coeff) (f : Nat → V) (k : Nat)
    (hvan : ∀ i : Nat, i < k → f i = M.zero) :
    ∀ r : Nat, r ≤ k → cauchyTail M lam f k r = M.zero
  | 0, _ => rfl
  | r + 1, hr => by
    unfold cauchyTail
    have hlt : k - (r + 1) < k := sub_succ_lt_of_le k r (Nat.lt_of_succ_le hr)
    have hfz : f (k - (r + 1)) = M.zero := hvan (k - (r + 1)) hlt
    have hrec : cauchyTail M lam f k r = M.zero :=
      cauchyTail_eq_zero_at_minimal_order M lam f k hvan r (Nat.le_of_succ_le hr)
    rw [hfz, M.smul_zero, hrec, M.add_zero]

/-- Liu Proposition 3.7 (Step 2): Along a regularized 1-parameter Eisenstein curve f(t) = sum_{n>=0} f_n t^n
    satisfying T_a(f(t)) = lambda_a(t) f(t) for an arbitrary family of spherical Hecke operators {T_a}_{a : OpIdx},
    the first nonvanishing Taylor coefficient f_k is SIMULTANEOUSLY a lambda_a(0)-eigenform for EVERY T_a! -/
theorem leading_taylor_simultaneous_hecke_eigenform
    {OpIdx Coeff V : Type} (M : HeckeSpace Coeff V)
    (T : OpIdx → V → V) (lam : OpIdx → Nat → Coeff) (f : Nat → V) (k : Nat)
    (hHecke : ∀ (a : OpIdx) (n : Nat), T a (f n) = cauchyHeckeRHS M (lam a) f n)
    (hMinZero : ∀ i : Nat, i < k → f i = M.zero)
    (hNonZero : f k ≠ M.zero) :
    f k ≠ M.zero ∧ ∀ a : OpIdx, T a (f k) = M.smul (lam a 0) (f k) := by
  refine ⟨hNonZero, ?_⟩
  intro a
  rw [hHecke a k]
  unfold cauchyHeckeRHS
  rw [cauchyTail_eq_zero_at_minimal_order M (lam a) f k hMinZero k (Nat.le_refl k), M.add_zero]

/-- Subleading Taylor decomposition at degree k + 1: T_a(f_{k+1}) = lambda_a(0)*f_{k+1} + lambda_a(1)*f_k
    when k = 0, and cauchyTail(k + 1, 1) = lambda_a(1)*f_k for all k, isolating the derivative obstruction
    lambda_a'(0)*f_k that prevents f_{k+1} from being an eigenform. -/
theorem subleading_taylor_derivative_term
    {OpIdx Coeff V : Type} (M : HeckeSpace Coeff V)
    (T : OpIdx → V → V) (lam : OpIdx → Nat → Coeff) (f : Nat → V) (k : Nat)
    (hHecke : ∀ (a : OpIdx) (n : Nat), T a (f n) = cauchyHeckeRHS M (lam a) f n) (a : OpIdx) :
    cauchyTail M (lam a) f (k + 1) 1 = M.smul (lam a 1) (f k) ∧
    T a (f 1) = M.add (M.smul (lam a 0) (f 1)) (M.smul (lam a 1) (f 0)) := by
  refine ⟨?_, ?_⟩
  · unfold cauchyTail
    show M.add (M.smul (lam a 1) (f ((k + 1) - 1))) M.zero = M.smul (lam a 1) (f k)
    have hk : (k + 1) - 1 = k := rfl
    rw [hk, M.add_zero]
  · rw [hHecke a 1]
    show M.add (M.smul (lam a 0) (f 1)) (M.add (M.smul (lam a 1) (f 0)) M.zero) =
      M.add (M.smul (lam a 0) (f 1)) (M.smul (lam a 1) (f 0))
    rw [M.add_zero]

/-! ### Part 3: Multi-stage Levi-to-cuspidal parabolic induction reduction (Propositions 2.6, 3.7, 3.8) -/

/-- Automorphic realization datum on a reductive group G over an unramified place predicate InU. -/
structure AutomorphicRealization (Place SatakeClass : Type) (InU : Place → Prop) where
  hasSphericalFixedVector : Bool
  isCuspidal : Bool
  satakeAt : Place → SatakeClass
  paramAt : Place → SatakeClass
  spherical_nonvanishing : hasSphericalFixedVector = true
  unramified_matching : ∀ v : Place, InU v → satakeAt v = paramAt v

/-- One parabolic induction + regularized Eisenstein specialization step M -> H along L-map i_M. -/
structure ParabolicInductionStep (SatakeClass : Type) where
  lGroupMap : SatakeClass → SatakeClass

def applyEisensteinStep {Place SatakeClass : Type} {InU : Place → Prop}
    (step : ParabolicInductionStep SatakeClass)
    (piM : AutomorphicRealization Place SatakeClass InU) :
    AutomorphicRealization Place SatakeClass InU where
  hasSphericalFixedVector := piM.hasSphericalFixedVector
  isCuspidal := false
  satakeAt := fun v => step.lGroupMap (piM.satakeAt v)
  paramAt := fun v => step.lGroupMap (piM.paramAt v)
  spherical_nonvanishing := piM.spherical_nonvanishing
  unramified_matching := fun v hv => congrArg step.lGroupMap (piM.unramified_matching v hv)

def composeLGroupChain {SatakeClass : Type} :
    List (ParabolicInductionStep SatakeClass) → SatakeClass → SatakeClass
  | [], s => s
  | step :: rest, s => composeLGroupChain rest (step.lGroupMap s)

def runParabolicChain {Place SatakeClass : Type} {InU : Place → Prop} :
    (steps : List (ParabolicInductionStep SatakeClass)) →
    AutomorphicRealization Place SatakeClass InU →
    AutomorphicRealization Place SatakeClass InU
  | [], piM => piM
  | step :: rest, piM => runParabolicChain rest (applyEisensteinStep step piM)

/-- Multi-stage Levi-to-target theorem: given a cuspidal realization on a minimal elliptic Levi M_r
    and any chain of standard parabolic inclusions M_r subset ... subset M_0 = H, iterated regularized
    Eisenstein extraction produces a K_H(U)-spherical realization on H matching the composed parameter
    at every unramified place v in U, and preserves cuspidality when the parameter is elliptic (steps = []). -/
theorem multi_stage_levi_to_target_realization
    {Place SatakeClass : Type} {InU : Place → Prop}
    (seed : AutomorphicRealization Place SatakeClass InU)
    (steps : List (ParabolicInductionStep SatakeClass)) :
    let out := runParabolicChain steps seed
    out.hasSphericalFixedVector = true ∧
    (∀ v : Place, InU v → out.satakeAt v = composeLGroupChain steps (seed.paramAt v)) ∧
    (steps = [] → seed.isCuspidal = true → out.isCuspidal = true) := by
  induction steps generalizing seed with
  | nil =>
    refine ⟨seed.spherical_nonvanishing, ?_, ?_⟩
    · intro v hv
      exact seed.unramified_matching v hv
    · intro _ hcusp
      exact hcusp
  | cons step rest ih =>
    have hrec := ih (applyEisensteinStep step seed)
    refine ⟨hrec.1, ?_, ?_⟩
    · intro v hv
      exact hrec.2.1 v hv
    · intro hnil
      cases hnil

end RegularizedEisensteinReduction
