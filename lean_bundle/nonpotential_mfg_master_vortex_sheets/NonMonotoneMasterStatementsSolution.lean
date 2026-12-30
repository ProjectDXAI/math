namespace Z
/-! ### 1. Axiom-free commutative ring laws of `Int` (the core library versions depend on `propext`) -/
/-- Integer induction: a property of `0` transported by `x ↦ x + 1` in both directions holds everywhere. -/
theorem ind {P : Int → Prop} (h0 : P 0) (up : ∀ x, P x → P (x + 1)) (dn : ∀ x, P (x + 1) → P x) : ∀ x, P x
  | .ofNat n => Nat.rec (motive := fun n => P (.ofNat n)) h0 (fun n => up (.ofNat n)) n
  | .negSucc n => Nat.rec (motive := fun n => P (.negSucc n)) (dn (.negSucc 0) h0) (fun n => dn (.negSucc (n + 1))) n
theorem sub_shift (m n : Nat) : Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
  unfold Int.subNatNat; rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
theorem sub_zero (m : Nat) : Int.subNatNat m 0 = .ofNat m := by unfold Int.subNatNat; rw [Nat.zero_sub]; rfl
theorem sub_step : ∀ m n : Nat, Int.subNatNat m (n + 1) + 1 = Int.subNatNat m n
  | 0, 0 | 0, _ + 1 => rfl
  | m + 1, 0 => by rw [sub_shift, sub_zero, sub_zero]; rfl
  | m + 1, n + 1 => by rw [sub_shift, sub_shift, sub_step m n]
theorem add_succ : ∀ x y : Int, x + (y + 1) = (x + y) + 1
  | .ofNat _, .ofNat _ | .negSucc _, .negSucc 0 | .negSucc _, .negSucc (_ + 1) => rfl
  | .ofNat m, .negSucc 0 => (sub_zero m).symm.trans (sub_step m 0).symm
  | .ofNat m, .negSucc (n + 1) => (sub_step m (n + 1)).symm
  | .negSucc m, .ofNat n => (sub_shift n m).trans (sub_step n m).symm
theorem succ_pred : ∀ x : Int, (x + 1) + -1 = x
  | .ofNat n => (sub_shift n 0).trans (sub_zero n)
  | .negSucc 0 | .negSucc (_ + 1) => rfl
theorem cancel {a b : Int} : ∀ c, a + c = b + c → a = b :=
  ind (fun h => by rw [← Int.add_zero a, h, Int.add_zero])
    (fun c ih h => ih (by rw [← succ_pred (a + c), ← add_succ, h, add_succ, succ_pred]))
    (fun c ih h => ih (by rw [add_succ, h, add_succ]))
/-- Two maps with the same value at `0` and the same increment `c` agree everywhere. -/
theorem agree {f g : Int → Int} (c : Int) (h0 : f 0 = g 0) (hf : ∀ x, f (x + 1) = f x + c)
    (hg : ∀ x, g (x + 1) = g x + c) : ∀ x, f x = g x :=
  ind h0 (fun x h => by rw [hf, hg, h]) (fun x h => cancel c (by rw [← hf, ← hg, h]))
theorem zero_add : ∀ x : Int, 0 + x = x := agree 1 rfl (add_succ 0) (fun _ => rfl)
theorem add_assoc (x y : Int) : ∀ z, x + y + z = x + (y + z) :=
  agree 1 (by rw [Int.add_zero, Int.add_zero]) (add_succ _) (fun z => by rw [add_succ, add_succ])
theorem succ_add (x : Int) : ∀ y, (x + 1) + y = (x + y) + 1 :=
  agree 1 (by rw [Int.add_zero, Int.add_zero]) (add_succ _) (fun y => by rw [add_succ])
theorem add_comm (x : Int) : ∀ y, x + y = y + x :=
  agree 1 (by rw [Int.add_zero, zero_add]) (add_succ x) (fun y => succ_add y x)
theorem add_neg : ∀ m : Nat, Int.ofNat m + Int.negOfNat m = 0
  | 0 => rfl
  | m + 1 => Int.subNatNat_self (m + 1)
theorem mul_succ : ∀ x y : Int, x * (y + 1) = x * y + x
  | .ofNat _, .ofNat _ => rfl
  | .ofNat m, .negSucc n => by
      rw [show Int.ofNat m * (.negSucc n + 1) = Int.negOfNat (m * n) by cases n <;> rfl,
        show Int.ofNat m * .negSucc n = Int.negOfNat (m * n + m) from rfl, ← Int.negOfNat_add,
        add_assoc, add_comm (Int.negOfNat m), add_neg, Int.add_zero]
  | .negSucc m, .ofNat n => (Int.negOfNat_add ((m + 1) * n) (m + 1)).symm
  | .negSucc m, .negSucc n => by
      rw [show Int.negSucc m * (.negSucc n + 1) = .ofNat ((m + 1) * n) by cases n <;> rfl,
        show Int.negSucc m * .negSucc n + .negSucc m = .ofNat ((m + 1) * n) + .ofNat (m + 1)
          + Int.negOfNat (m + 1) from rfl, add_assoc, add_neg, Int.add_zero]
theorem zero_mul : ∀ x : Int, 0 * x = 0 := agree 0 rfl (mul_succ 0) (fun _ => rfl)
theorem succ_mul (x : Int) : ∀ y, (x + 1) * y = x * y + y :=
  agree (x + 1) (by rw [Int.mul_zero, Int.mul_zero]; rfl) (mul_succ _) (fun y => by
    rw [mul_succ, add_succ, add_assoc (x * y), add_comm x y, ← add_assoc, add_succ])
theorem mul_comm (x : Int) : ∀ y, x * y = y * x :=
  agree x (by rw [Int.mul_zero, zero_mul]) (mul_succ x) (fun y => succ_mul y x)
theorem mul_add (x y : Int) : ∀ z, x * (y + z) = x * y + x * z :=
  agree x (by rw [Int.add_zero, Int.mul_zero, Int.add_zero]) (fun z => by rw [add_succ, mul_succ])
    (fun z => by rw [mul_succ, add_assoc])
theorem mul_assoc (x y : Int) : ∀ z, x * y * z = x * (y * z) :=
  agree (x * y) (by rw [Int.mul_zero, Int.mul_zero, Int.mul_zero]) (mul_succ _) (fun z => by rw [mul_succ, mul_add])
theorem add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by rw [mul_comm, mul_add, mul_comm z, mul_comm z]

/-! ### 2. Polynomial identities by reflection: closed data, one variable adjoined at a time -/
/-- Closed data `α` with an integer semantics `e` (under an assignment `ρ`) respecting constants, `+`, `*`. -/
structure Alg (α : Type) where
  (e : List Int → α → Int) (c : Int → α) (add mul : α → α → α)
  ec : ∀ ρ k, e ρ (c k) = k
  ea : ∀ ρ a b, e ρ (add a b) = e ρ a + e ρ b
  em : ∀ ρ a b, e ρ (mul a b) = e ρ a * e ρ b
section
variable {α : Type} (A : Alg α)
/-- `[a₀, a₁, …]` denotes `a₀ + x * (a₁ + x * …)`. -/
def ev (x : Int) (ρ : List Int) (p : List α) : Int := p.foldr (fun a s => A.e ρ a + x * s) 0
def addL : List α → List α → List α
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => A.add a b :: addL p q
def mulL : List α → List α → List α
  | [], _ => []
  | a :: p, q => addL A (q.map (A.mul a)) (A.c 0 :: mulL p q)
variable (x : Int) (ρ : List Int)
theorem ev_cons (a : α) (p : List α) : ev A x ρ (a :: p) = A.e ρ a + x * ev A x ρ p := rfl
theorem ev_one (a : α) : ev A x ρ [a] = A.e ρ a := (congrArg _ (Int.mul_zero x)).trans (Int.add_zero _)
theorem ev_add : ∀ p q, ev A x ρ (addL A p q) = ev A x ρ p + ev A x ρ q
  | [], _ => (zero_add _).symm
  | _ :: _, [] => (Int.add_zero _).symm
  | a :: p, b :: q => by
      rw [addL, ev_cons, ev_cons, ev_cons, A.ea, ev_add p q, mul_add, add_assoc, add_assoc, ← add_assoc (A.e ρ b),
        ← add_assoc (x * _), add_comm (A.e ρ b)]
theorem ev_map (a : α) : ∀ q, ev A x ρ (q.map (A.mul a)) = A.e ρ a * ev A x ρ q
  | [] => (Int.mul_zero _).symm
  | b :: q => by rw [List.map, ev_cons, ev_cons, A.em, ev_map a q, mul_add, ← mul_assoc, ← mul_assoc, mul_comm x]
theorem ev_mul : ∀ p q, ev A x ρ (mulL A p q) = ev A x ρ p * ev A x ρ q
  | [], _ => (zero_mul _).symm
  | a :: p, q => (ev_add A x ρ _ (A.c 0 :: mulL A p q)).trans (by
      rw [ev_map, ev_cons, ev_cons, A.ec, zero_add, ev_mul p q, add_mul, mul_assoc])
def adjoin : Alg (List α) := ⟨fun ρ => ev A (ρ.headD 0) ρ.tail, fun k => [A.c k], addL A, mulL A,
  fun _ k => (ev_one A _ _ _).trans (A.ec _ k), fun _ => ev_add A _ _, fun _ => ev_mul A _ _⟩
end
def base : Alg Int := ⟨fun _ k => k, id, Int.add, Int.mul, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
class Ctx (ρ : List Int) (α : outParam Type) (A : outParam (Alg α)) where
instance : Ctx [] Int base := ⟨⟩
instance {x ρ α A} [Ctx ρ α A] : Ctx (x :: ρ) (List α) (adjoin A) := ⟨⟩
/-- `Rep A ρ x p`: the polynomial `p` evaluates to `x` under `ρ`; `p` is found by instance search. -/
class Rep {α : Type} (A : Alg α) (ρ : List Int) (x : Int) (p : outParam α) : Prop where
  eq : A.e ρ p = x
section
variable {α : Type} {A : Alg α} {ρ : List Int} {a b x : Int} {p q : α} {m n : Nat}
instance (priority := 50) : Rep A ρ (no_index (@OfNat.ofNat Int n instOfNat)) (A.c (.ofNat n)) := ⟨A.ec _ _⟩
instance (priority := 100) [h : Rep A ρ a p] : Rep (adjoin A) (x :: ρ) a [p] := ⟨(ev_one A x ρ p).trans h.eq⟩
instance : Rep (adjoin A) (x :: ρ) x [A.c 0, A.c 1] := ⟨by
  show A.e ρ _ + x * (A.e ρ _ + x * 0) = x
  rw [A.ec, A.ec, Int.mul_zero, Int.add_zero, zero_add, mul_comm, Int.one_mul]⟩
instance : Rep A ρ ((1 : Nat) : Int) (A.c 1) := ⟨A.ec _ _⟩
instance [h : Rep A ρ (m + n) p] : Rep A ρ ((m + n : Nat) : Int) p := ⟨h.eq⟩
instance [h : Rep A ρ (m * n) p] : Rep A ρ ((m * n : Nat) : Int) p := ⟨h.eq⟩
instance [h : Rep A ρ a p] [k : Rep A ρ b q] : Rep A ρ (a + b) (A.add p q) := ⟨by rw [A.ea, h.eq, k.eq]⟩
instance [h : Rep A ρ a p] [k : Rep A ρ b q] : Rep A ρ (a * b) (A.mul p q) := ⟨by rw [A.em, h.eq, k.eq]⟩
instance [h : Rep A ρ a p] : Rep A ρ (-a) (A.mul (A.c (-1)) p) :=
  ⟨by rw [A.em, A.ec, h.eq]; exact (Int.neg_eq_neg_one_mul a).symm⟩
instance [h : Rep A ρ (a + -b) p] : Rep A ρ (a - b) p := ⟨h.eq⟩
end
/-- A polynomial identity holds as soon as both sides, padded to a common shape by `0 * _`, are the same data. -/
theorem ring (ρ : List Int) {α A} [Ctx ρ α A] {a b : Int} {p q : α} [h : Rep A ρ a p] [k : Rep A ρ b q]
    (e : A.add p (A.mul (A.c 0) q) = A.add (A.mul (A.c 0) p) q) : a = b := by
  have := congrArg (A.e ρ) e
  rwa [A.ea, A.ea, A.em, A.em, A.ec, zero_mul, zero_mul, Int.add_zero, zero_add, h.eq, k.eq] at this
/-- `a ≤ b` from an explicit natural gap (and `a < b` is `a + 1 ≤ b` by definition). -/
theorem le_of {a b : Int} (n : Nat) (h : b = a + n) : a ≤ b := by
  show Int.NonNeg (b - a); rw [show b - a = n by rw [h]; exact ring [a, n] rfl]; exact .mk n
theorem le_ex {a b : Int} (h : a ≤ b) : ∃ n : Nat, b = a + n :=
  have ⟨n, e⟩ := Int.le.dest_sub h
  ⟨n, by rw [← e]; exact ring [a, b] rfl⟩
end Z
open Z
set_option synthInstance.maxSize 2000

namespace NonMonotoneMasterEq

structure Vec3 where
  x1 : Int
  x2 : Int
  x3 : Int
deriving DecidableEq

def dot3 (u v : Vec3) : Int := u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

def normSq3 (u : Vec3) : Int := dot3 u u

def sub3 (u v : Vec3) : Vec3 := { x1 := u.x1 - v.x1, x2 := u.x2 - v.x2, x3 := u.x3 - v.x3 }

def scale3 (c : Int) (u : Vec3) : Vec3 := { x1 := c * u.x1, x2 := c * u.x2, x3 := c * u.x3 }

def add3 (u v : Vec3) : Vec3 := { x1 := u.x1 + v.x1, x2 := u.x2 + v.x2, x3 := u.x3 + v.x3 }

def isTangent (eta : Vec3) : Prop := eta.x1 + eta.x2 + eta.x3 = 0

/-- Cyclic antisymmetric lead-lag operator J_3 on 3-state simplex measures. -/
def J3 (u : Vec3) : Vec3 := { x1 := u.x2 - u.x3, x2 := u.x3 - u.x1, x3 := u.x1 - u.x2 }

/-- Mean-field reward operator f(mu) = alpha * mu + gamma * J_3(mu); cost is c(mu) = -f(mu). -/
def mfgReward (alpha gamma : Int) (mu : Vec3) : Vec3 := add3 (scale3 alpha mu) (scale3 gamma (J3 mu))

def mfgCost (alpha gamma : Int) (mu : Vec3) : Vec3 := scale3 (-1) (mfgReward alpha gamma mu)

/-- Midpoint-exact discrete line integral of <f(mu), dmu> around oriented boundary e1 -> e2 -> e3 -> e1
    (scaled by 2 so midpoint evaluations stay in Int without rational division). -/
def scaledBoundaryCirculation (alpha gamma : Int) : Int :=
  let mid12 : Vec3 := { x1 := 1, x2 := 1, x3 := 0 }
  let d12   : Vec3 := { x1 := -1, x2 := 1, x3 := 0 }
  let mid23 : Vec3 := { x1 := 0, x2 := 1, x3 := 1 }
  let d23   : Vec3 := { x1 := 0, x2 := -1, x3 := 1 }
  let mid31 : Vec3 := { x1 := 1, x2 := 0, x3 := 1 }
  let d31   : Vec3 := { x1 := 1, x2 := 0, x3 := -1 }
  dot3 (mfgReward alpha gamma mid12) d12 +
  dot3 (mfgReward alpha gamma mid23) d23 +
  dot3 (mfgReward alpha gamma mid31) d31

/-- Potential integrability around the boundary triangle e1 -> e2 -> e3 -> e1:
    if edge line integrals equal potential differences 2*(F(e_{k+1}) - F(e_k)), their cyclic sum vanishes. -/
def admitsBoundaryPotential (alpha gamma : Int) : Prop :=
  ∃ (F1 F2 F3 : Int),
    let mid12 : Vec3 := { x1 := 1, x2 := 1, x3 := 0 }
    let d12   : Vec3 := { x1 := -1, x2 := 1, x3 := 0 }
    let mid23 : Vec3 := { x1 := 0, x2 := 1, x3 := 1 }
    let d23   : Vec3 := { x1 := 0, x2 := -1, x3 := 1 }
    let mid31 : Vec3 := { x1 := 1, x2 := 0, x3 := 1 }
    let d31   : Vec3 := { x1 := 1, x2 := 0, x3 := -1 }
    dot3 (mfgReward alpha gamma mid12) d12 = F2 - F1 ∧
    dot3 (mfgReward alpha gamma mid23) d23 = F3 - F2 ∧
    dot3 (mfgReward alpha gamma mid31) d31 = F1 - F3

/-- Number of empirical 3-state configurations {(n1, n2, n3) : n1 + n2 + n3 = N}. -/
def simplexEmpiricalCount : Nat → Nat
  | 0 => 1
  | n + 1 => simplexEmpiricalCount n + (n + 2)

/-- Measure-gradient Lyapunov drift rate under herding gain alpha, switching damping sigmaDamp,
    and common-noise parabolic dissipation betaDiss: d/dt ||D_mu U||^2 <= 2 * lyapunovRate * ||D_mu U||^2. -/
def gradientLyapunovRate (alpha sigmaDamp betaDiss : Int) : Int := alpha - sigmaDamp - betaDiss

theorem j3_skew_orthogonality (u : Vec3) :
    dot3 (J3 u) u = 0 :=
  (ring [u.x1, u.x2, u.x3] rfl : (u.x2 - u.x3) * u.x1 + (u.x3 - u.x1) * u.x2 + (u.x1 - u.x2) * u.x3 = 0)

theorem Vec3.ext {u v : Vec3} (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2) (h3 : u.x3 = v.x3) : u = v := by
  cases u; cases v; cases h1; cases h2; cases h3; rfl

/-- On the tangent plane each component of `J² η + 3 η` is the total mass `x + y + z`, which vanishes. -/
theorem j3_squared_minus_three_on_tangent (eta : Vec3) (hT : isTangent eta) :
    J3 (J3 eta) = scale3 (-3) eta := by
  have key : ∀ x y z : Int, x + y + z = 0 → (z - x) - (x - y) = -3 * x := fun x y z h =>
    (ring [x, y, z] rfl : (z - x) - (x - y) = (x + y + z) + -3 * x).trans (by rw [h, zero_add])
  have rot : ∀ x y z : Int, x + y + z = 0 → y + z + x = 0 := fun x y z h => (ring [x, y, z] rfl).trans h
  exact Vec3.ext (key _ _ _ hT) (key _ _ _ (rot _ _ _ hT)) (key _ _ _ (rot _ _ _ (rot _ _ _ hT)))

/-- The cost operator is linear, so only the difference `mu1 - mu2` matters, and `J3` drops out by skewness. -/
theorem lasry_lions_bilinear_independent_of_curl (alpha gamma : Int) (mu1 mu2 : Vec3) :
    dot3 (sub3 (mfgCost alpha gamma mu1) (mfgCost alpha gamma mu2)) (sub3 mu1 mu2) =
    (-alpha) * normSq3 (sub3 mu1 mu2) := by
  have lin : sub3 (mfgCost alpha gamma mu1) (mfgCost alpha gamma mu2) = mfgCost alpha gamma (sub3 mu1 mu2) := by
    have c : ∀ a g x x' y y' z z' : Int, -1 * (a * x + g * (y - z)) - -1 * (a * x' + g * (y' - z'))
        = -1 * (a * (x - x') + g * ((y - y') - (z - z'))) := fun a g x x' y y' z z' => ring [a, g, x, x', y, y', z, z'] rfl
    exact Vec3.ext (c ..) (c ..) (c ..)
  have diag : ∀ a g x y z : Int, -1 * (a * x + g * (y - z)) * x + -1 * (a * y + g * (z - x)) * y
      + -1 * (a * z + g * (x - y)) * z = -a * (x * x + y * y + z * z) := fun a g x y z => ring [a, g, x, y, z] rfl
  rw [lin]; exact diag ..

theorem closed_loop_circulation_law (alpha gamma : Int) :
    scaledBoundaryCirculation alpha gamma = (-6) * gamma := by
  simp only [scaledBoundaryCirculation, dot3, mfgReward, add3, scale3, J3]; exact ring [alpha, gamma] rfl

/-- The three edge equations telescope, so a potential forces zero circulation; for `gamma = 0` constants work. -/
theorem admits_boundary_potential_iff_gamma_zero (alpha gamma : Int) :
    admitsBoundaryPotential alpha gamma ↔ gamma = 0 := by
  constructor
  · intro ⟨F1, F2, F3, h12, h23, h31⟩
    have loop : (-6) * gamma = (F2 - F1) + (F3 - F2) + (F1 - F3) := by
      rw [← closed_loop_circulation_law alpha gamma, ← h12, ← h23, ← h31]; rfl
    have zero : (-6) * gamma = 0 := loop.trans (ring [F1, F2, F3] rfl)
    exact match gamma, zero with
      | .ofNat 0, _ => rfl
      | .ofNat (_ + 1), h => nomatch h
      | .negSucc _, h => nomatch h
  · intro h; subst h; refine ⟨0, 0, 0, ?_, ?_, ?_⟩ <;>
      (simp only [dot3, mfgReward, add3, scale3, J3]; exact ring [alpha] rfl)

theorem simplex_empirical_state_collapse (N : Nat) :
    2 * simplexEmpiricalCount N = (N + 1) * (N + 2) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    show 2 * (simplexEmpiricalCount n + (n + 2)) = (n + 2) * ((n + 1) + 2)
    rw [Nat.mul_add, ih, Nat.mul_comm (n + 1), Nat.mul_comm 2, ← Nat.mul_add]

theorem common_noise_restores_gradient_contraction
    (alpha sigmaDamp betaDiss : Int) (gSq : Int)
    (hBeta : alpha - sigmaDamp < betaDiss) (hPos : 0 < gSq) :
    gradientLyapunovRate alpha sigmaDamp betaDiss * gSq < 0 := by
  have ⟨m, hm⟩ := le_ex hBeta
  have ⟨n, hn⟩ := le_ex hPos
  rw [hm, hn]
  exact le_of (m * n + m + n) (ring [alpha, sigmaDamp, m, n] rfl :
    0 = (alpha - sigmaDamp - (alpha - sigmaDamp + 1 + m)) * (0 + 1 + n) + 1 + (m * n + m + n : Nat))

/-- Target 7 fires on concrete data: herding 3, switching damping 1, noise 4, gradient energy 5. -/
theorem common_noise_contraction_witness : gradientLyapunovRate 3 1 4 * 5 < 0 :=
  common_noise_restores_gradient_contraction 3 1 4 5 (le_of 1 rfl) (le_of 4 rfl)

theorem nonvacuous_nonmonotone_master_witness :
    ∃ (alpha gamma sigmaDamp betaDiss : Int) (eta : Vec3),
      0 < alpha ∧
      gamma ≠ 0 ∧
      isTangent eta ∧
      eta ≠ { x1 := 0, x2 := 0, x3 := 0 } ∧
      J3 (J3 eta) = scale3 (-3) eta ∧
      ¬ admitsBoundaryPotential alpha gamma ∧
      gradientLyapunovRate alpha sigmaDamp betaDiss < 0 :=
  ⟨1, 1, 0, 2, ⟨1, -1, 0⟩, le_of 0 rfl, Int.one_ne_zero, (rfl : (1 + -1 + 0 : Int) = 0),
    fun h => Int.one_ne_zero (congrArg Vec3.x1 h),
    j3_squared_minus_three_on_tangent _ (rfl : (1 + -1 + 0 : Int) = 0),
    fun h => Int.one_ne_zero ((admits_boundary_potential_iff_gamma_zero 1 1).mp h), le_of 0 rfl⟩

end NonMonotoneMasterEq
#print axioms NonMonotoneMasterEq.j3_skew_orthogonality
#print axioms NonMonotoneMasterEq.j3_squared_minus_three_on_tangent
#print axioms NonMonotoneMasterEq.lasry_lions_bilinear_independent_of_curl
#print axioms NonMonotoneMasterEq.closed_loop_circulation_law
#print axioms NonMonotoneMasterEq.admits_boundary_potential_iff_gamma_zero
#print axioms NonMonotoneMasterEq.simplex_empirical_state_collapse
#print axioms NonMonotoneMasterEq.common_noise_restores_gradient_contraction
#print axioms NonMonotoneMasterEq.nonvacuous_nonmonotone_master_witness
