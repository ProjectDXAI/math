/-!
Paper XX (Leaf 2 of 6): Unreduced Projective-RNS Homomorphism Commutation,
Recursive Curve-Normal-Form Tree Folding, Single-Equation Partial-RNS
Surjection Threshold (`Q_l <= 2 K_max + 1`), and Memory-Capped Page-Rescan Law.

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
<= 250 active non-comment lines, zero `decide`, literal empty axiom footprint `[]`.
-/

namespace PaperXX.ProjectiveRNS

/-- Abstract commutative unital ring for unreduced integer and RNS coordinates. -/
structure CRing (A : Type) where
  zero : A
  one  : A
  add  : A → A → A
  sub  : A → A → A
  mul  : A → A → A
  add_comm  : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero  : ∀ x, add x zero = x
  sub_def   : ∀ x y, add (sub x y) y = x
  sub_self  : ∀ x, sub x x = zero
  mul_comm  : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_one   : ∀ x, mul x one = x
  mul_zero  : ∀ x, mul x zero = zero
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

/-- Unital ring homomorphism `phi : R_A -> R_B` (instantiating `Z -> Z / q_i Z`). -/
structure RingHom {A B : Type} (RA : CRing A) (RB : CRing B) where
  toFun   : A → B
  map_one : toFun RA.one = RB.one
  map_add : ∀ x y, toFun (RA.add x y) = RB.add (toFun x) (toFun y)
  map_sub : ∀ x y, toFun (RA.sub x y) = RB.sub (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (RA.mul x y) = RB.mul (toFun x) (toFun y)

/-- Projective Jacobian coordinate triple `(X : Y : Z)` representing `(X/Z^2, Y/Z^3)`. -/
structure Proj3 (A : Type) where
  x : A
  y : A
  z : A

def twoOf {A : Type} (R : CRing A) (v : A) : A := R.add v v

def powR {A : Type} (R : CRing A) (x : A) : Nat → A
  | 0 => R.one
  | n + 1 => R.mul x (powR R x n)

theorem powR_hom {A B : Type} {RA : CRing A} {RB : CRing B} (phi : RingHom RA RB)
    (x : A) (n : Nat) : phi.toFun (powR RA x n) = powR RB (phi.toFun x) n := by
  induction n with
  | zero => exact phi.map_one
  | succ k ih => dsimp [powR]; rw [phi.map_mul, ih]

/-- Division-free unreduced projective Jacobian point merge over `CRing`. -/
def unreducedJacMerge {A : Type} (R : CRing A) (p1 p2 : Proj3 A) : Proj3 A :=
  let z1_2 := R.mul p1.z p1.z
  let z2_2 := R.mul p2.z p2.z
  let u1   := R.mul p1.x z2_2
  let u2   := R.mul p2.x z1_2
  let h    := R.sub u2 u1
  let s1   := R.mul p1.y (R.mul z2_2 p2.z)
  let s2   := R.mul p2.y (R.mul z1_2 p1.z)
  let r    := R.sub s2 s1
  let h2   := R.mul h h
  let h3   := R.mul h2 h
  let u1h2 := R.mul u1 h2
  let x3   := R.sub (R.sub (R.mul r r) h3) (twoOf R u1h2)
  let y3   := R.sub (R.mul r (R.sub u1h2 x3)) (R.mul s1 h3)
  let z3   := R.mul (R.mul h p1.z) p2.z
  { x := x3, y := y3, z := z3 }

def mapProj3 {A B : Type} (f : A → B) (p : Proj3 A) : Proj3 B :=
  { x := f p.x, y := f p.y, z := f p.z }

def crossArmResidual {A : Type} (R : CRing A) (pL pR : Proj3 A) : A :=
  R.sub (R.mul pL.x (R.mul pR.z pR.z)) (R.mul pR.x (R.mul pL.z pL.z))

/-- Unreduced projective Jacobian merges commute identically with every `RingHom` (`0` wrap defect). -/
theorem unreduced_jac_merge_commutes_hom
    {A B : Type} (RA : CRing A) (RB : CRing B) (phi : RingHom RA RB)
    (p1 p2 : Proj3 A) :
    mapProj3 phi.toFun (unreducedJacMerge RA p1 p2) =
      unreducedJacMerge RB (mapProj3 phi.toFun p1) (mapProj3 phi.toFun p2) := by
  dsimp only [mapProj3, unreducedJacMerge, twoOf]
  repeat first | rw [phi.map_mul] | rw [phi.map_sub] | rw [phi.map_add]

/-- Symmetric signed leaf lifts `(x_i, s_i * y_i, 1)` render Level-1 `Z_12` spin-invariant. -/
theorem symmetric_leaf_level1_z_spin_invariant
    {A : Type} (R : CRing A) (x1 y1 x2 y2 s1 s2 t1 t2 : A) :
    (unreducedJacMerge R { x := x1, y := R.mul s1 y1, z := R.one }
                         { x := x2, y := R.mul s2 y2, z := R.one }).z =
    (unreducedJacMerge R { x := x1, y := R.mul t1 y1, z := R.one }
                         { x := x2, y := R.mul t2 y2, z := R.one }).z := rfl

/-- Cross-arm projective abscissa residual commutes across subtree merges under every `RingHom`. -/
theorem cross_arm_residual_commutes_hom
    {A B : Type} (RA : CRing A) (RB : CRing B) (phi : RingHom RA RB)
    (a b c d : Proj3 A) :
    phi.toFun (crossArmResidual RA (unreducedJacMerge RA a b) (unreducedJacMerge RA c d)) =
      crossArmResidual RB
        (unreducedJacMerge RB (mapProj3 phi.toFun a) (mapProj3 phi.toFun b))
        (unreducedJacMerge RB (mapProj3 phi.toFun c) (mapProj3 phi.toFun d)) := by
  rw [← unreduced_jac_merge_commutes_hom RA RB phi a b,
      ← unreduced_jac_merge_commutes_hom RA RB phi c d]
  dsimp only [crossArmResidual, mapProj3]
  rw [phi.map_sub, phi.map_mul, phi.map_mul, phi.map_mul, phi.map_mul]

/-- Recursive parent-power curve normal form `Y^(2k) = (X^3 + b_E Z^6)^k` over any `CRing`. -/
theorem recursive_curve_even_power_reduction
    {A : Type} (R : CRing A) (Y X Z bE : A)
    (hcurve : R.mul Y Y = R.add (powR R X 3) (R.mul bE (powR R Z 6))) (k : Nat) :
    powR R Y (2 * k) = powR R (R.add (powR R X 3) (R.mul bE (powR R Z 6))) k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ]
    change R.mul Y (R.mul Y (powR R Y (2 * m))) = _
    rw [← R.mul_assoc, hcurve, ih]; rfl

/-- Curve-projected Jacobian merge collapsing `Y^2 -> X^3 + b_E Z^6` without `mod p` reduction. -/
def projectedJacMerge {A : Type} (R : CRing A) (bE : A) (P Q : Proj3 A) : Proj3 A :=
  let u := R.mul P.x (powR R Q.z 2)
  let v := R.mul Q.x (powR R P.z 2)
  let s := R.mul P.y (powR R Q.z 3)
  let t := R.mul Q.y (powR R P.z 3)
  let D := R.mul bE (powR R (R.mul P.z Q.z) 6)
  let F := twoOf R (twoOf R D)
  let X := R.sub (R.add (R.mul (R.mul u v) (R.add u v)) (twoOf R D)) (twoOf R (R.mul s t))
  let L := R.add (R.mul (powR R v 2) (R.add v (R.add u (twoOf R u)))) F
  let G := R.add (R.mul (powR R u 2) (R.add u (R.add v (twoOf R v)))) F
  ⟨X, R.sub (R.mul s L) (R.mul t G), R.mul (R.sub v u) (R.mul P.z Q.z)⟩

inductive BinaryTree (A : Type) where
  | leaf : A → BinaryTree A
  | join : BinaryTree A → BinaryTree A → BinaryTree A

def mapTree {A B : Type} (h : A → B) : BinaryTree A → BinaryTree B
  | .leaf x => .leaf (h x)
  | .join l r => .join (mapTree h l) (mapTree h r)

def foldTree {A : Type} (f : A → A → A) : BinaryTree A → A
  | .leaf x => x
  | .join l r => f (foldTree f l) (foldTree f r)

/-- Arbitrary binary-tree fold of curve-projected Jacobian merges commutes with every `RingHom`. -/
theorem projected_tree_fold_commutes_hom
    {A B : Type} {RA : CRing A} {RB : CRing B} (phi : RingHom RA RB)
    (bE : A) (t : BinaryTree (Proj3 A)) :
    mapProj3 phi.toFun (foldTree (projectedJacMerge RA bE) t) =
      foldTree (projectedJacMerge RB (phi.toFun bE)) (mapTree (mapProj3 phi.toFun) t) := by
  have step : ∀ P Q : Proj3 A,
      mapProj3 phi.toFun (projectedJacMerge RA bE P Q) =
        projectedJacMerge RB (phi.toFun bE) (mapProj3 phi.toFun P) (mapProj3 phi.toFun Q) := by
    intro P Q
    dsimp only [projectedJacMerge, mapProj3, twoOf]
    repeat first | rw [phi.map_sub] | rw [phi.map_add] | rw [phi.map_mul] | rw [powR_hom phi]
  induction t with
  | leaf _ => rfl
  | join u v ihu ihv => dsimp [foldTree, mapTree]; rw [step, ihu, ihv]

/-! ### Single-Equation Partial-RNS Surjection IFF Law (`Q_l <= 2 K_max + 1`) -/

def CongMod (q a b : Nat) : Prop := ∃ h k : Nat, a + q * h = b + q * k

def FitsQuotientBox (q p K r t : Nat) : Prop :=
  t < 2 * K + 1 ∧ CongMod q (p * t) (r + p * K)

private theorem mul_assoc_n (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rfl | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

private theorem mul_swap_n (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc_n, Nat.mul_comm a b, mul_assoc_n]

private theorem div_mod_split (a q : Nat) (hq : 0 < q) :
    ∃ t d : Nat, t < q ∧ a = t + q * d := by
  induction a with
  | zero => exact ⟨0, 0, hq, rfl⟩
  | succ a ih =>
    obtain ⟨t, d, hlt, he⟩ := ih
    have step : a.succ = t.succ + q * d := by rw [he, Nat.succ_add]
    cases Nat.eq_or_lt_of_le hlt with
    | inl hit =>
      refine ⟨0, d.succ, hq, Eq.trans step ?_⟩
      rw [hit, Nat.zero_add, Nat.mul_succ, Nat.add_comm]
    | inr stay => exact ⟨t.succ, d, stay, step⟩

private theorem add_cancel_r (a b k : Nat) (e : a + k = b + k) : a = b := by
  induction k with | zero => exact e | succ _ ih => exact ih (Nat.succ.inj e)

private theorem cong_small_eq {q a b : Nat} (ha : a < q) (hb : b < q) (h : CongMod q a b) : a = b := by
  obtain ⟨i, j, e⟩ := h
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact e
    | succ j =>
      have he : a = (b + q * j) + q := by rw [Nat.add_assoc, ← Nat.mul_succ]; exact e
      exact False.elim (Nat.not_le_of_lt ha (he ▸ Nat.le_add_left q (b + q * j)))
  | succ i ih =>
    cases j with
    | zero =>
      have he : b = (a + q * i) + q := by rw [Nat.add_assoc, ← Nat.mul_succ]; exact e.symm
      exact False.elim (Nat.not_le_of_lt hb (he ▸ Nat.le_add_left q (a + q * i)))
    | succ j =>
      rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc] at e
      exact ih j (add_cancel_r _ _ q e)

private theorem unit_cancel_mod {q a b p u v : Nat} (hu : p * u = 1 + q * v)
    (h : CongMod q (p * a) (p * b)) : CongMod q a b := by
  obtain ⟨i, j, e⟩ := h
  have es : u * (p * a + q * i) = u * (p * b + q * j) := congrArg (Nat.mul u) e
  rw [Nat.mul_add, Nat.mul_add, ← mul_assoc_n u p, ← mul_assoc_n u p, Nat.mul_comm u p, hu,
      Nat.mul_comm (1 + q * v) a, Nat.mul_comm (1 + q * v) b, Nat.mul_add a, Nat.mul_add b,
      Nat.mul_one, Nat.mul_one, mul_swap_n a q v, mul_swap_n b q v, mul_swap_n u q i,
      mul_swap_n u q j, Nat.add_assoc a, Nat.add_assoc b, ← Nat.mul_add q, ← Nat.mul_add q] at es
  exact ⟨a * v + u * i, b * v + u * j, es⟩

/-- Sharp single-equation partial-RNS surjection equivalence: multiplication by `p` (coprime to `q`)
    maps `[-K, K]` onto `Z / q Z` if and only if `q <= 2 K + 1`. -/
theorem partial_rns_surjection_iff {q p u v K : Nat} (hq : 0 < q) (hu : p * u = 1 + q * v) :
    (∀ r, ∃ t, FitsQuotientBox q p K r t) ↔ q ≤ 2 * K + 1 := by
  constructor
  · intro hAll
    cases Nat.lt_or_ge (2 * K + 1) q with
    | inr hle => exact hle
    | inl hlt =>
      obtain ⟨t, htlt, hc⟩ := hAll (p * (K + 1))
      have hsum : K + 1 + K = 2 * K + 1 := by
        rw [Nat.add_right_comm, Nat.mul_comm 2 K, Nat.mul_succ K 1, Nat.mul_one]
      rw [← Nat.mul_add, hsum] at hc
      have heq := cong_small_eq (Nat.lt_trans htlt hlt) hlt (unit_cancel_mod hu hc)
      exact False.elim (Nat.ne_of_lt htlt heq)
  · intro hw r
    obtain ⟨t, d, hlt, hsize⟩ := div_mod_split (u * r + K) q hq
    refine ⟨t, Nat.lt_of_lt_of_le hlt hw, p * d, r * v, ?_⟩
    calc
      p * t + q * (p * d) = p * (t + q * d) := by rw [mul_swap_n q p d, Nat.mul_add]
      _ = p * (u * r + K) := congrArg (Nat.mul p) hsize.symm
      _ = r * (p * u) + p * K := by rw [Nat.mul_add, ← mul_assoc_n, Nat.mul_comm (p * u)]
      _ = (r + p * K) + q * (r * v) := by
        rw [hu, Nat.mul_add, Nat.mul_one, mul_swap_n r q v, Nat.add_right_comm]

/-! ### Parametric Memory-Capped Two-Stream Page-Rescan Law (`a/d` Cap -> `(d-a)/d` Scans) -/

private theorem pow_add_n (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih => rw [← Nat.add_assoc, Nat.pow_succ, ih, Nat.pow_succ a k, mul_assoc_n]

private theorem pow_mul_n (a m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with | zero => rfl | succ k ih => rw [Nat.mul_succ, pow_add_n, ih, Nat.pow_succ]

private theorem mul_pow_n (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, ih, Nat.pow_succ a, Nat.pow_succ b, mul_assoc_n, mul_swap_n (b ^ k) a b, ← mul_assoc_n]

private theorem pow2_pos_n (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => exact Nat.succ_pos 0
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih (Nat.succ_pos 1)

/-- Parametric memory-capped page-rescan lower bound: under `C^d <= 2^(a * n)` and full pair
    coverage `2^n <= C * (2 * scans)` with `a + b = d`, `(2 * scans)^d >= 2^(b * n)`
    (instantiating `(a, b, d) = (19, 31, 50)` for `0.38 n` memory -> `0.62 n` rescans). -/
theorem memory_capped_page_rescan_law {c n scans a b d : Nat}
    (hpart : a + b = d)
    (hspace : c ^ d ≤ 2 ^ (a * n))
    (hwork : 2 ^ n ≤ c * (2 * scans)) :
    2 ^ (b * n) ≤ (2 * scans) ^ d := by
  have pmono : ∀ {x y : Nat}, x ≤ y → ∀ m : Nat, x ^ m ≤ y ^ m := by
    intro x y hxy m
    induction m with
    | zero => exact Nat.le_refl 1
    | succ r ihr =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.le_trans (Nat.mul_le_mul_right x ihr) (Nat.mul_le_mul_left (y ^ r) hxy)
  have h1 : (2 ^ n) ^ d ≤ (c * (2 * scans)) ^ d := pmono hwork d
  rw [mul_pow_n, ← pow_mul_n, Nat.mul_comm n d, ← hpart] at h1
  rw [← hpart] at hspace
  have hdistr : (a + b) * n = a * n + b * n := by
    rw [Nat.mul_comm (a + b) n, Nat.mul_add, Nat.mul_comm n a, Nat.mul_comm n b]
  rw [hdistr, pow_add_n] at h1
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul_right ((2 * scans) ^ (a + b)) hspace)
  rw [← hpart]
  exact Nat.le_of_mul_le_mul_left h2 (pow2_pos_n (a * n))

end PaperXX.ProjectiveRNS
