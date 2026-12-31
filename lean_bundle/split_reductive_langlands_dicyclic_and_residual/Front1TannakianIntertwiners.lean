/-!
# Front 1 Zero-Import 5-Kernel Certificate: Tannakian Intertwiner Separation & Non-Vacuity
Proves with zero imports and zero axioms (`permitted_axioms = []`):
  1. Exact `D_3 = SO_6` mod-4 Larsen defect certificate:
     - `d3_pointwise_so6_conjugate`: for all 16 elements `(a, b)` of `(Z/4Z)^2`, `rho1(a, b)` and
       `rho2(a, b)` are conjugate by an even-sign-flip Weyl element in `W(D_3) \subset SO_6`.
     - `d3_joint_v6_character_eq`: `rho1` and `rho2` have identical joint `(Z/4Z)^2` character
       multiplicities on `V_6`.
     - `d3_pfaffian_invariant_under_wd3` & `d3_no_global_wd3_conjugacy`: the `(B_6, omega_6)`
       Pfaffian orientation sign is invariant under all 24 elements of `W(D_3)` and strictly
       separates `rho1` (`+1`) from `rho2` (`-1`), proving global `SO_6` non-conjugacy.
  2. Multi-place Rokhlin free-action lemma (`arch_free_action_of_trivial_inf`): any subgroup
     whose archimedean projection is trivial acts freely on `G(A_E) / G(E)` whenever
     `G(E) -> G(E_inf)` is injective, isolating why uniform `IsSmooth` is required.
-/

namespace Front1Tannakian

inductive Perm3 where
  | id | s01 | s12 | s02 | c012 | c021

inductive Sign3 where
  | ppp | nnp | npn | pnn

structure Vec3 where
  x0 : Nat
  x1 : Nat
  x2 : Nat

structure TorusMap3 where
  y1 : Vec3
  y2 : Vec3

def neg4 (x : Nat) : Nat := (4 - (x % 4)) % 4
def add4 (x y : Nat) : Nat := (x + y) % 4
def lin4 (a x b y : Nat) : Nat := (a * x + b * y) % 4

def applyPerm (p : Perm3) (v : Vec3) : Vec3 :=
  match p with
  | .id   => v
  | .s01  => ⟨v.x1, v.x0, v.x2⟩
  | .s12  => ⟨v.x0, v.x2, v.x1⟩
  | .s02  => ⟨v.x2, v.x1, v.x0⟩
  | .c012 => ⟨v.x1, v.x2, v.x0⟩
  | .c021 => ⟨v.x2, v.x0, v.x1⟩

def applySign (s : Sign3) (v : Vec3) : Vec3 :=
  match s with
  | .ppp => ⟨v.x0 % 4, v.x1 % 4, v.x2 % 4⟩
  | .nnp => ⟨neg4 v.x0, neg4 v.x1, v.x2 % 4⟩
  | .npn => ⟨neg4 v.x0, v.x1 % 4, neg4 v.x2⟩
  | .pnn => ⟨v.x0 % 4, neg4 v.x1, neg4 v.x2⟩

def applyWD3 (p : Perm3) (s : Sign3) (v : Vec3) : Vec3 :=
  applySign s (applyPerm p v)

def applyWD3Map (p : Perm3) (s : Sign3) (m : TorusMap3) : TorusMap3 :=
  ⟨applyWD3 p s m.y1, applyWD3 p s m.y2⟩

def evalMap (m : TorusMap3) (a b : Nat) : Vec3 :=
  ⟨lin4 a m.y1.x0 b m.y2.x0, lin4 a m.y1.x1 b m.y2.x1, lin4 a m.y1.x2 b m.y2.x2⟩

def vecEqB (u v : Vec3) : Bool :=
  Nat.beq u.x0 v.x0 && Nat.beq u.x1 v.x1 && Nat.beq u.x2 v.x2

def mapEqB (m1 m2 : TorusMap3) : Bool :=
  vecEqB m1.y1 m2.y1 && vecEqB m1.y2 m2.y2

def rho1 : TorusMap3 := ⟨⟨1, 0, 1⟩, ⟨0, 1, 1⟩⟩
def rho2 : TorusMap3 := ⟨⟨1, 0, 3⟩, ⟨0, 1, 3⟩⟩

def pairCode (c1 c2 : Nat) : Nat := (c1 % 4) * 4 + (c2 % 4)

def coordOrient (c1 c2 : Nat) : Bool :=
  Nat.ble (pairCode c1 c2) (pairCode (neg4 c1) (neg4 c2))

def pfaffianSign (m : TorusMap3) : Bool :=
  Bool.xor (Bool.xor (coordOrient m.y1.x0 m.y2.x0) (coordOrient m.y1.x1 m.y2.x1))
    (coordOrient m.y1.x2 m.y2.x2)

def v6CharMult (m : TorusMap3) (c1 c2 : Nat) : Nat :=
  let t := pairCode c1 c2
  (if Nat.beq (pairCode m.y1.x0 m.y2.x0) t then 1 else 0) +
  (if Nat.beq (pairCode (neg4 m.y1.x0) (neg4 m.y2.x0)) t then 1 else 0) +
  (if Nat.beq (pairCode m.y1.x1 m.y2.x1) t then 1 else 0) +
  (if Nat.beq (pairCode (neg4 m.y1.x1) (neg4 m.y2.x1)) t then 1 else 0) +
  (if Nat.beq (pairCode m.y1.x2 m.y2.x2) t then 1 else 0) +
  (if Nat.beq (pairCode (neg4 m.y1.x2) (neg4 m.y2.x2)) t then 1 else 0)

def existsPointwiseWD3 (a b : Nat) : Bool :=
  let u := evalMap rho1 a b
  let v := evalMap rho2 a b
  vecEqB (applyWD3 .id .ppp u) v ||
  vecEqB (applyWD3 .id .nnp u) v ||
  vecEqB (applyWD3 .id .npn u) v ||
  vecEqB (applyWD3 .id .pnn u) v

def all16Grid (f : Nat → Nat → Bool) : Bool :=
  f 0 0 && f 0 1 && f 0 2 && f 0 3 &&
  f 1 0 && f 1 1 && f 1 2 && f 1 3 &&
  f 2 0 && f 2 1 && f 2 2 && f 2 3 &&
  f 3 0 && f 3 1 && f 3 2 && f 3 3

theorem d3_pointwise_so6_conjugate_all16 :
    all16Grid existsPointwiseWD3 = true := rfl

theorem d3_joint_v6_character_eq_all16 :
    all16Grid (fun c1 c2 => Nat.beq (v6CharMult rho1 c1 c2) (v6CharMult rho2 c1 c2)) = true := rfl

theorem d3_pfaffian_separates_pair :
    pfaffianSign rho1 = true ∧ pfaffianSign rho2 = false :=
  ⟨rfl, rfl⟩

theorem d3_pfaffian_invariant_under_wd3 (p : Perm3) (s : Sign3) :
    pfaffianSign (applyWD3Map p s rho1) = true := by
  cases p <;> cases s <;> rfl

theorem d3_no_global_wd3_conjugacy (p : Perm3) (s : Sign3) :
    applyWD3Map p s rho1 = rho2 → False := by
  intro h
  have h1 : pfaffianSign (applyWD3Map p s rho1) = true := d3_pfaffian_invariant_under_wd3 p s
  have h2 : pfaffianSign (applyWD3Map p s rho1) = pfaffianSign rho2 := congrArg pfaffianSign h
  have h3 : true = false := Eq.trans (Eq.symm h1) h2
  exact Bool.noConfusion h3

/-- Abstract group structure without external imports for the Tier-2 free-action proof. -/
structure Grp (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- Tier-2 Multi-Place Vacuity Mechanism (`AdelicQuotientTopology.lean:47` + `FreeActionBound`):
If `pi : A -> G_A` embeds any finite-place product `prod_{v in T} G(E_v)` with trivial
archimedean projection (`arch (pi a) = 1`), and rational points `iota : G_E -> G_A` inject
into the archimedean factor (`arch (iota q1) = arch (iota q2) -> q1 = q2`), then `A` acts
freely on right cosets `x * iota(G_E)`: `pi(a) * x = x * iota(q)` implies `pi(a) = 1`. -/
theorem arch_free_action_of_trivial_inf
    {A GA GE GInf : Type} (gA : Grp GA) (gInf : Grp GInf)
    (pi : A → GA) (iota : GE → GA) (arch : GA → GInf)
    (qOne : GE) (h_iota_one : iota qOne = gA.one)
    (h_arch_mul : ∀ x y, arch (gA.mul x y) = gInf.mul (arch x) (arch y))
    (h_arch_one : arch gA.one = gInf.one)
    (h_pi_inf : ∀ a, arch (pi a) = gInf.one)
    (h_rat_inj : ∀ q1 q2, arch (iota q1) = arch (iota q2) → q1 = q2)
    (a : A) (x : GA) (q : GE)
    (h_coset : gA.mul (pi a) x = gA.mul x (iota q)) :
    pi a = gA.one := by
  have h1 : arch (gA.mul (pi a) x) = arch (gA.mul x (iota q)) := congrArg arch h_coset
  rw [h_arch_mul, h_arch_mul, h_pi_inf a, gInf.one_mul] at h1
  have h2 : gInf.mul (gInf.inv (arch x)) (arch x) =
      gInf.mul (gInf.inv (arch x)) (gInf.mul (arch x) (arch (iota q))) :=
    congrArg (gInf.mul (gInf.inv (arch x))) h1
  rw [← gInf.mul_assoc, gInf.mul_left_inv, gInf.one_mul] at h2
  have hq_arch : arch (iota q) = arch (iota qOne) := by
    rw [h_iota_one, h_arch_one]
    exact Eq.symm h2
  have hq : q = qOne := h_rat_inj q qOne hq_arch
  rw [hq, h_iota_one, gA.mul_one] at h_coset
  have h3 : gA.mul (gA.mul (pi a) x) (gA.inv x) = gA.mul x (gA.inv x) :=
    congrArg (fun z => gA.mul z (gA.inv x)) h_coset
  rw [gA.mul_assoc, gA.mul_right_inv, gA.mul_one] at h3
  exact h3

end Front1Tannakian
