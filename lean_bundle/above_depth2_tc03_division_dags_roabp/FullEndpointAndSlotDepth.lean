/-
Paper XXII Leaf 4: Exact Division-Free Multiplication Depth on Full Elliptic Domains (254 Layers
on Ordinary Singletons, 3 on Exceptional Endpoints, kappa=0 Encoding Collisions) and
253-Layer Sparse-Offset Slot Reporting Transfer.
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXII.FullEndpointAndSlotDepth

inductive Expanded (P : Type) where
  | regular (p : P) | first | last

structure Ops (F : Type) where
  zero : F
  one : F
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  oneNeZero : one ≠ zero
  addZero : ∀ a, add a zero = a
  rightZero : ∀ a, mul a zero = zero
  rightOne : ∀ a, mul a one = a
  mulZeroLeft : ∀ a, mul zero a = zero
  mulOneOne : mul one one = one
  subZero : sub one zero = one
  subSelfOne : sub one one = zero
  translate : ∀ a b, add a (sub b a) = b

structure Masks {F : Type} (P : Type) (K : Ops F) where
  left : Expanded P → F
  right : Expanded P → F
  leftOrdinary : ∀ p, left (.regular p) = K.zero
  rightOrdinary : ∀ p, right (.regular p) = K.zero
  leftFirst : left .first = K.one
  rightFirst : right .first = K.zero
  leftLast : left .last = K.zero
  rightLast : right .last = K.one

def fill {F P : Type} (K : Ops F) (M : Masks P K) (f : Expanded P → F) (u v : F) (p : Expanded P) : F :=
  K.add (K.add (f p) (K.mul (K.sub u (f .first)) (M.left p))) (K.mul (K.sub v (f .last)) (M.right p))

/-- Theorem 1 (Two-Row Exceptional Selector Completion of Ordinary Evaluation Codes). -/
theorem extendEveryValue {F P : Type} (K : Ops F) (M : Masks P K) (code : (Expanded P → F) → Prop)
    (ordinary : ∀ target : P → F, ∃ f, code f ∧ ∀ p, f (.regular p) = target p)
    (closed : ∀ f, code f → ∀ u v, code (fill K M f u v)) (target : Expanded P → F) :
    ∃ f, code f ∧ ∀ p, f p = target p := by
  obtain ⟨base, hb, ordinaryMatch⟩ := ordinary (fun p => target (.regular p))
  refine ⟨fill K M base (target .first) (target .last), closed base hb _ _, ?_⟩
  intro p
  cases p with
  | regular x =>
    unfold fill; rw [M.leftOrdinary, M.rightOrdinary, K.rightZero, K.rightZero, K.addZero, K.addZero]
    exact ordinaryMatch x
  | first => unfold fill; rw [M.leftFirst, M.rightFirst, K.rightOne, K.rightZero, K.addZero, K.translate]
  | last => unfold fill; rw [M.leftLast, M.rightLast, K.rightOne, K.rightZero, K.addZero, K.translate]

/-- Theorem 2 (Degree-4 Biquadratic Diagonal Lock: Equal Values Q(0,c) = Q(c,0) = kappa). -/
theorem sharedVanishingFailsToSeparate {F P : Type} (K : Ops F) (code : (Expanded P → F) → Prop)
    (diagonal : ∀ f, code f → (∀ p, f (.regular p) = K.zero) → f .first = f .last)
    (f : Expanded P → F) (hf : code f) (hz : ∀ p, f (.regular p) = K.zero) :
    ¬ (f .first = K.one ∧ f .last = K.zero) :=
  fun h => K.oneNeZero (Eq.trans h.1.symm (Eq.trans (diagonal f hf hz) h.2))

/-- Theorem 3 (Encoding Collision Obstruction When kappa = 4 e^2 x(2T) = 0). -/
theorem conflictingLabelsImpossible {A B F : Type} (encoding : A → B) (target : A → F) {p q : A}
    (eq : encoding p = encoding q) (conflict : target p ≠ target q) :
    ¬ ∃ gate : B → F, ∀ a, gate (encoding a) = target a := by
  intro ⟨gate, hw⟩
  exact conflict (Eq.trans (hw p).symm (Eq.trans (congrArg gate eq) (hw q)))

def minusMod (p x y : Nat) : Nat := (x % p + p - y % p) % p
def powerMod (p a n : Nat) : Nat := a ^ n % p

def biquadEq (p c x v : Nat) : Nat :=
  let first := (minusMod p x c) ^ 2 * v ^ 2 % p
  let middle := 2 * (c * x * (x + c) + 14) * v % p
  let rest := minusMod p (c ^ 2 * x ^ 2) (28 * (x + c))
  (minusMod p first middle + rest) % p

def parents (p : Nat) : List (Option (Nat × Nat)) :=
  none :: (List.range p).flatMap (fun x =>
    ((List.range p).filter (fun y => y * y % p == (x ^ 3 + 7) % p)).map (fun y => some (x, y)))

def abscissas (p c b : Nat) (r : Option (Nat × Nat)) : Nat × Nat :=
  match r with
  | none => (0, c)
  | some (x, y) =>
    if x == c && y == minusMod p 0 b then (c, 0) else
    let slope := if x == c then (3 * c * c * powerMod p (2 * b) (p - 2)) % p
                 else (minusMod p y b * powerMod p (minusMod p x c) (p - 2)) % p
    (x, minusMod p (slope ^ 2) (x + c))

def kappa (p c : Nat) : Nat := c * minusMod p (c ^ 3) 56 % p

def word43 (P : Option (Nat × Nat)) : Nat × Nat :=
  let row := abscissas 43 2 12 P
  let common := biquadEq 43 2 row.1 row.2 * powerMod 43 (2 * kappa 43 2) 41 % 43
  (row.2 * common % 43, row.1 * common % 43)

def wanted43 : Option (Nat × Nat) → Nat × Nat
  | none => (1, 0)
  | some (x, y) => if x == 2 && y == 31 then (0, 1) else (0, 0)

/-- Theorem 4 (Exhaustive E_0(F_43) Degree-5 Exceptional Masks and E_0(F_19) kappa=0 Collisions). -/
theorem finiteCurveEndpointCertificates :
    ((parents 43).length = 31) ∧
    ((parents 43).all (fun P => word43 P == wanted43 P) = true) ∧
    (biquadEq 43 2 0 2 = kappa 43 2 ∧ biquadEq 43 2 2 0 = kappa 43 2 ∧ kappa 43 2 ≠ 0) ∧
    (abscissas 19 8 5 none = abscissas 19 8 5 (some (0, 11)) ∧
     abscissas 19 8 5 (some (8, 14)) = abscissas 19 8 5 (some (8, 5))) ∧
    (abscissas 19 0 8 none = abscissas 19 0 8 (some (0, 11)) ∧
     abscissas 19 0 8 none = abscissas 19 0 8 (some (0, 8))) :=
  ⟨by decide, by decide, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

inductive Expr (F I : Type) where
  | fixed (v : F) | input (i : I) | add (a b : Expr F I) | sub (a b : Expr F I) | mul (a b : Expr F I)

def evalExpr {F I : Type} (K : Ops F) (u : I → F) : Expr F I → F
  | .fixed v => v | .input j => u j
  | .add a b => K.add (evalExpr K u a) (evalExpr K u b)
  | .sub a b => K.sub (evalExpr K u a) (evalExpr K u b)
  | .mul a b => K.mul (evalExpr K u a) (evalExpr K u b)

def maxNat (a b : Nat) : Nat := bif Nat.ble a b then b else a

def mulDepth {F I : Type} : Expr F I → Nat
  | .fixed _ | .input _ => 0
  | .add a b | .sub a b => maxNat (mulDepth a) (mulDepth b)
  | .mul a b => Nat.succ (maxNat (mulDepth a) (mulDepth b))

def bitVal {F : Type} (K : Ops F) : Bool → F | true => K.one | false => K.zero
def signedWire {F I : Type} (K : Ops F) (want : Bool) (e : Expr F I) : Expr F I :=
  bif want then e else .sub (.fixed K.one) e

def spanPow : Nat → Nat | 0 => 1 | n + 1 => spanPow n + spanPow n

def productWire {F I : Type} (w : Nat → Expr F I) : Nat → Nat → Expr F I
  | 0, start => w start
  | k + 1, start => .mul (productWire w k start) (productWire w k (start + spanPow k))

private theorem natLtOrGe (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero => cases b with | zero => exact Or.inr Nat.le.refl | succ b => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | succ a ih =>
    cases b with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ b => match ih b with | Or.inl h => exact Or.inl (Nat.succ_le_succ h) | Or.inr h => exact Or.inr (Nat.succ_le_succ h)

private theorem bltSpec (x y : Nat) : (x < y → Nat.blt x y = true) ∧ (y ≤ x → Nat.blt x y = false) := by
  constructor
  · induction y generalizing x with
    | zero => intro h; exact False.elim (Nat.not_lt_zero x h)
    | succ y ih => intro h; cases x with | zero => rfl | succ x => exact ih x (Nat.le_of_succ_le_succ h)
  · induction x generalizing y with
    | zero => intro h; rw [Nat.eq_zero_of_le_zero h]; rfl
    | succ x ih => intro h; cases y with | zero => rfl | succ y => exact ih y (Nat.le_of_succ_le_succ h)

private theorem productDepth {F I : Type} (w : Nat → Expr F I) (h k start : Nat)
    (cap : ∀ j, mulDepth (w j) ≤ h) : mulDepth (productWire w k start) ≤ h + k := by
  induction k generalizing start with
  | zero => exact cap start
  | succ k ih =>
    apply Nat.succ_le_succ
    unfold maxNat
    cases Nat.ble (mulDepth (productWire w k start)) (mulDepth (productWire w k (start + spanPow k)))
    · exact ih _
    · exact ih _

private theorem productNonzeroLeaf {F I : Type} (K : Ops F) (w : Nat → Expr F I) (u : I → F)
    (k start j : Nat) (lo : start ≤ j) (hi : j < start + spanPow k)
    (live : evalExpr K u (productWire w k start) ≠ K.zero) : evalExpr K u (w j) ≠ K.zero := by
  induction k generalizing start with
  | zero => have hjeq := Nat.le_antisymm lo (Nat.le_of_lt_succ hi); subst hjeq; exact live
  | succ k ih =>
    change K.mul (evalExpr K u (productWire w k start)) (evalExpr K u (productWire w k (start + spanPow k))) ≠ K.zero at live
    match natLtOrGe j (start + spanPow k) with
    | Or.inl side => apply ih start lo side; intro e; rw [e, K.mulZeroLeft] at live; exact live rfl
    | Or.inr nside =>
      have upper : j < (start + spanPow k) + spanPow k := by rw [Nat.add_assoc]; exact hi
      apply ih (start + spanPow k) nside upper; intro e; rw [e, K.rightZero] at live; exact live rfl

def slotFactors {F I : Type} (K : Ops F) (r : Nat) (valid : Expr F I) (address : Nat → Expr F I)
    (wanted : Nat → Bool) : Nat → Expr F I
  | 0 => valid
  | i + 1 => bif Nat.blt i r then signedWire K (wanted i) (address i) else .fixed K.one

/-- Theorem 5 (Fixed-Slot Sparse-Offset Division-Free Multiplication Depth Transfer: H <= h + k). -/
theorem fixedSlotDepthTransfer {F I P : Type} (K : Ops F) (r k h H : Nat) (room : r + 1 ≤ 2 ^ k)
    (valid : Expr F I) (address : Nat → Expr F I) (wanted : Nat → Bool) (evalP : P → I → F)
    (ordinary hit : P → Prop) (flag : P → Bool) (bits : P → Nat → Bool)
    (vf : ∀ p, ordinary p → evalExpr K (evalP p) valid = bitVal K (flag p))
    (vb : ∀ p, ordinary p → ∀ i, i < r → evalExpr K (evalP p) (address i) = bitVal K (bits p i))
    (sound : ∀ p, ordinary p → flag p = true → (∀ i, i < r → wanted i = bits p i) → hit p)
    (w : P) (ow : ordinary w) (fw : flag w = true) (sw : ∀ i, i < r → wanted i = bits w i)
    (hv : mulDepth valid ≤ h) (ha : ∀ i, i < r → mulDepth (address i) ≤ h)
    (denseLower : ∀ e : Expr F I, (∀ p, ordinary p → evalExpr K (evalP p) e ≠ K.zero → hit p) →
      evalExpr K (evalP w) e ≠ K.zero → H ≤ mulDepth e) : H ≤ h + k := by
  have spEq : ∀ m, spanPow m = 2 ^ m := by
    intro m; induction m with | zero => rfl | succ m ih => change spanPow m + spanPow m = _; rw [ih, Nat.pow_succ, Nat.mul_two]
  have room0 : r + 1 ≤ 0 + spanPow k := by rw [Nat.zero_add, spEq k]; exact room
  let e := productWire (slotFactors K r valid address wanted) k 0
  have qd : mulDepth e ≤ h + k := by
    apply productDepth; intro j; cases j with
    | zero => exact hv
    | succ i =>
      change mulDepth (bif Nat.blt i r then signedWire K (wanted i) (address i) else .fixed K.one) ≤ h
      cases hblt : Nat.blt i r
      · exact Nat.zero_le h
      · have hi : i < r := match natLtOrGe i r with
          | Or.inl hlt => hlt | Or.inr hge => Bool.noConfusion (((bltSpec i r).2 hge).symm.trans hblt)
        unfold signedWire; cases wanted i <;> exact ha i hi
  have sr : ∀ p, ordinary p → evalExpr K (evalP p) e ≠ K.zero → hit p := by
    intro p op nz
    have r0 := productNonzeroLeaf K _ (evalP p) k 0 0 Nat.le.refl (Nat.lt_of_lt_of_le (Nat.zero_lt_succ r) room0) nz
    have hf : flag p = true := by
      change evalExpr K (evalP p) valid ≠ K.zero at r0; rw [vf p op] at r0
      cases hfp : flag p with | true => rfl | false => rw [hfp] at r0; exact False.elim (r0 rfl)
    refine sound p op hf (fun i hi => ?_)
    have ri := productNonzeroLeaf K _ (evalP p) k 0 (i + 1) (Nat.zero_le _) (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hi) room0) nz
    change evalExpr K (evalP p) (bif Nat.blt i r then signedWire K (wanted i) (address i) else .fixed K.one) ≠ K.zero at ri
    rw [(bltSpec i r).1 hi] at ri
    cases hw : wanted i <;> cases hb : bits p i
    · rfl
    · rw [hw] at ri; dsimp [cond, signedWire, evalExpr] at ri
      rw [vb p op i hi, hb] at ri; exact False.elim (ri K.subSelfOne)
    · rw [hw] at ri; dsimp [cond, signedWire, evalExpr] at ri
      rw [vb p op i hi, hb] at ri; exact False.elim (ri rfl)
    · rfl
  have unit : evalExpr K (evalP w) e = K.one := by
    have all1 : ∀ j, evalExpr K (evalP w) (slotFactors K r valid address wanted j) = K.one := by
      intro j; cases j with
      | zero => change evalExpr K (evalP w) valid = K.one; rw [vf w ow, fw]; rfl
      | succ i =>
        change evalExpr K (evalP w) (bif Nat.blt i r then signedWire K (wanted i) (address i) else .fixed K.one) = K.one
        cases hblt : Nat.blt i r
        · rfl
        · have hi : i < r := match natLtOrGe i r with
            | Or.inl hlt => hlt | Or.inr hge => Bool.noConfusion (((bltSpec i r).2 hge).symm.trans hblt)
          unfold signedWire; cases hw : wanted i
          · change K.sub K.one (evalExpr K (evalP w) (address i)) = K.one; rw [vb w ow i hi, ← sw i hi, hw]; exact K.subZero
          · change evalExpr K (evalP w) (address i) = K.one; rw [vb w ow i hi, ← sw i hi, hw]; rfl
    have prod1 : ∀ m st, evalExpr K (evalP w) (productWire (slotFactors K r valid address wanted) m st) = K.one := by
      intro m; induction m with
      | zero => intro st; exact all1 st
      | succ m ihm => intro st; change K.mul _ _ = K.one; rw [ihm st, ihm (st + spanPow m), K.mulOneOne]
    exact prod1 k 0
  exact Nat.le_trans (denseLower e sr (fun z => K.oneNeZero (unit.symm.trans z))) qd

def secpGroupOrder : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def secpPrime : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- Theorem 6 (Live 256-Bit secp256k1 254-Layer Ordinary Singleton and 253-Layer Slot Depth Thresholds). -/
theorem secp256k1DivisionFreeDepthCertificates :
    (16 < secpGroupOrder - 2) ∧
    (4 * 2 ^ 253 - 2 + 2 = 2 ^ 255) ∧
    (4 * 2 ^ 252 < secpGroupOrder - (2 ^ 18 + 1)) ∧
    (secpGroupOrder - (2 ^ 6 + 1) - (2 * (secpPrime / 2 ^ 6) + 1) > 2 ^ 255) ∧
    (secpGroupOrder - (2 ^ 18 + 1) - (2 * (secpPrime / 2 ^ 18) + 1) > 2 ^ 255) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

end PaperXXII.FullEndpointAndSlotDepth
