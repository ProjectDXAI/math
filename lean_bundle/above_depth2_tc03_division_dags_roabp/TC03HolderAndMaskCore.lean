/-
Paper XXII Leaf 1: Unrestricted TC^0_3 Combinatorial Core — Finite-Cube Dyadic Integer Holder
Induction, Fan-In Band Selection, Bottom-Margin Overload Budget, Cost-Stopped Inclusion-Exclusion,
and Alternating Local-Mask Cancellation.
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXII.TC03HolderAndMaskCore

private theorem assocP (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rfl | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.left_distrib, ih]

private theorem distR (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem cycleP (a b c : Nat) : a * (b * c) = b * (a * c) := by rw [← assocP, Nat.mul_comm a b, assocP]
private theorem middleP (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by rw [assocP, cycleP b c d, ← assocP]
private theorem reorderP (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc, Nat.add_assoc]

private theorem powAdd (x a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih => change x ^ ((a + b) + 1) = x ^ a * x ^ (b + 1); rw [Nat.pow_succ x (a + b), Nat.pow_succ x b, ih, assocP]

private theorem powProd (x y d : Nat) : (x * y) ^ d = x ^ d * y ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.pow_succ, ih, Nat.pow_succ x, Nat.pow_succ y, middleP (x ^ d) (y ^ d) x y]

private theorem powPos2 (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ n ih => rw [Nat.pow_succ, Nat.mul_succ _ 1, Nat.mul_one]; exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem gapOfLe {a b : Nat} (h : a ≤ b) : ∃ z, b = a + z := by
  induction b generalizing a with
  | zero => exact ⟨0, (Nat.eq_zero_of_le_zero h).symm⟩
  | succ b ih =>
    cases a with
    | zero => exact ⟨b + 1, (Nat.zero_add _).symm⟩
    | succ a => obtain ⟨z, hz⟩ := ih (Nat.le_of_succ_le_succ h); exact ⟨z, (congrArg Nat.succ hz).trans (Nat.succ_add _ _).symm⟩

private theorem natLtOrGe (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero => cases b with | zero => exact Or.inr Nat.le.refl | succ b => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | succ a ih =>
    cases b with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ b => match ih b with | Or.inl h => exact Or.inl (Nat.succ_le_succ h) | Or.inr h => exact Or.inr (Nat.succ_le_succ h)

private theorem squareOrder (x y : Nat) (h : x * x ≤ y * y) : x ≤ y := by
  match natLtOrGe y x with
  | Or.inr e => exact e
  | Or.inl e =>
    have a := Nat.le_trans (Nat.mul_le_mul e e) h; rw [Nat.mul_succ, Nat.succ_mul] at a
    exact False.elim (Nat.lt_irrefl _ (Nat.le_trans (Nat.add_le_add (Nat.le_add_right _ _) (Nat.succ_pos _)) a))

private theorem twoMul (x : Nat) : 2 * x = x + x := by rw [Nat.mul_comm, Nat.mul_succ x 1, Nat.mul_one]

private theorem amSquare (x y : Nat) : (2 * 2) * (x * y) ≤ (x + y) * (x + y) := by
  have step : ∀ (u v : Nat), u ≤ v → (2 * 2) * (u * v) ≤ (u + v) * (u + v) := by
    intro u v huv; obtain ⟨z, e⟩ := gapOfLe huv
    have ps : (2 * u + z) * (2 * u + z) = 2 * u * (2 * u) + 2 * (2 * u * z) + z * z := by
      rw [distR, Nat.left_distrib, Nat.left_distrib, Nat.mul_comm z (2 * u), twoMul (2 * u * z),
          Nat.add_assoc (2 * u * (2 * u)), Nat.add_assoc (2 * u * (2 * u)), Nat.add_assoc (2 * u * z)]
    have hz1 : u + (u + z) = 2 * u + z := by rw [← Nat.add_assoc, ← twoMul]
    have hz2 : (2 * 2) * (u * (u + z)) = 2 * u * (2 * u) + 2 * (2 * u * z) := by
      rw [Nat.left_distrib u, Nat.left_distrib (2 * 2), middleP 2 2 u u, assocP 2 2 (u * z), ← assocP 2 u z]
    rw [e, hz1, ps, hz2]; exact Nat.le_add_right _ _
  match natLtOrGe y x with
  | Or.inr hxy => exact step x y hxy
  | Or.inl hyx => rw [Nat.add_comm x y, Nat.mul_comm x y]; exact step y x (Nat.le_of_lt hyx)

def Idx : Nat → Type | 0 => Unit | t + 1 => Bool × Idx t
def width : Nat → Nat | 0 => 1 | t + 1 => width t + width t
def mulAll : (t : Nat) → (Idx t → Nat) → Nat
  | 0, f => f () | t + 1, f => mulAll t (fun i => f (false, i)) * mulAll t (fun i => f (true, i))

private theorem mulAllMono (t : Nat) (f g : Idx t → Nat) (h : ∀ i, f i ≤ g i) : mulAll t f ≤ mulAll t g := by
  induction t with
  | zero => exact h ()
  | succ t ih => exact Nat.mul_le_mul (ih _ _ (fun i => h (false, i))) (ih _ _ (fun i => h (true, i)))

private theorem mulAllMult (t : Nat) (f g : Idx t → Nat) : mulAll t (fun j => f j * g j) = mulAll t f * mulAll t g := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change mulAll t (fun i => f (false, i) * g (false, i)) * mulAll t (fun i => f (true, i) * g (true, i)) = _
    rw [ih (fun i => f (false, i)) (fun i => g (false, i)), ih (fun i => f (true, i)) (fun i => g (true, i)), middleP]; rfl

private theorem scaleAll (t x : Nat) (f : Idx t → Nat) : mulAll t (fun i => x * f i) = x ^ width t * mulAll t f := by
  have hc : ∀ s, mulAll s (fun _ => x) = x ^ width s := by
    intro s; induction s with | zero => exact (Nat.one_mul x).symm | succ s ih => change mulAll s _ * mulAll s _ = _; rw [ih, width, powAdd]
  rw [mulAllMult t (fun _ => x) f, hc t]

def pairCol (t : Nat) (p q : Idx (t + 1) → Nat) (i : Idx t) : Nat :=
  p (false, i) * q (true, i) + q (false, i) * p (true, i)

private theorem pairPoint (t x y a b : Nat) (p q : Idx (t + 1) → Nat)
    (hx : a * x ^ width (t + 1) ≤ b * mulAll (t + 1) p) (hy : a * y ^ width (t + 1) ≤ b * mulAll (t + 1) q) :
    a * (2 * (x * y)) ^ width t ≤ b * mulAll t (pairCol t p q) := by
  let l := fun i : Idx t => p (false, i) * q (true, i); let r := fun i : Idx t => q (false, i) * p (true, i)
  have hs := mulAllMono t (fun i => (2 * 2) * (l i * r i)) (fun i => pairCol t p q i * pairCol t p q i) (fun i => amSquare (l i) (r i))
  rw [scaleAll, powProd, mulAllMult t l r, mulAllMult t (pairCol t p q) (pairCol t p q)] at hs
  have eq : mulAll t l * mulAll t r = mulAll (t + 1) p * mulAll (t + 1) q := by
    unfold l r; rw [mulAllMult, mulAllMult]
    let u0 := mulAll t (fun i => p (false, i)); let u1 := mulAll t (fun i => p (true, i))
    let v0 := mulAll t (fun i => q (false, i)); let v1 := mulAll t (fun i => q (true, i))
    change u0 * v1 * (v0 * u1) = u0 * u1 * (v0 * v1); rw [Nat.mul_comm v0 u1, middleP, Nat.mul_comm v1 v0]
  rw [eq] at hs
  have z := Nat.mul_le_mul hx hy; rw [middleP, middleP b _ b] at z
  have zz := Nat.mul_le_mul_left (2 ^ width t * 2 ^ width t) z; rw [cycleP _ (b * b), cycleP _ (a * a)] at zz
  apply squareOrder
  rw [middleP, middleP b _ b, powProd, middleP (2 ^ width t) _ (2 ^ width t), ← powAdd (x * y), powProd x y]
  exact Nat.le_trans zz (Nat.mul_le_mul_left (b * b) hs)

def sumL {X : Type} : List X → (X → Nat) → Nat | [], _ => 0 | x :: xs, f => f x + sumL xs f
def pairsL {X : Type} : List X → List X → List (X × X) | [], _ => [] | x :: xs, l => l.map (Prod.mk x) ++ pairsL xs l

private theorem sumScaleL {X : Type} (l : List X) (a : Nat) (f : X → Nat) : sumL l (fun x => a * f x) = a * sumL l f := by
  induction l with | nil => rfl | cons x l ih => change a * f x + _ = a * (f x + _); rw [ih, ← Nat.left_distrib]

private theorem pairFactorL {X : Type} (u v : List X) (f g : X → Nat) :
    sumL (pairsL u v) (fun z => f z.1 * g z.2) = sumL u f * sumL v g := by
  have appS : ∀ (p q : List (X × X)) (h : X × X → Nat), sumL (p ++ q) h = sumL p h + sumL q h := by
    intro p q h; induction p with | nil => exact (Nat.zero_add _).symm | cons a p ih => show h a + sumL (p ++ q) h = h a + sumL p h + sumL q h; rw [ih, Nat.add_assoc]
  have fixS : ∀ (x : X) (q : List X) (h : X × X → Nat), sumL (q.map (Prod.mk x)) h = sumL q (fun y => h (x, y)) := by
    intro x q h; induction q with | nil => rfl | cons y q ih => exact congrArg (h (x, y) + ·) ih
  induction u with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    change sumL (v.map (Prod.mk x) ++ pairsL xs v) _ = (f x + sumL xs f) * sumL v g
    rw [appS, fixS, ih, sumScaleL v (f x) g, distR]

/-- Theorem 1 (General Multi-Row Dyadic Integer Holder Inequality Without Real Roots). -/
theorem integerHolder (t : Nat) :
    ∀ {Y : Type} (l : List Y) (a b : Nat) (x : Y → Nat) (v : Y → Idx t → Nat),
      (∀ j, j ∈ l → a * (x j) ^ width t ≤ b * mulAll t (v j)) →
      a * (sumL l x) ^ width t ≤ b * mulAll t (fun i => sumL l (fun j => v j i)) := by
  induction t with
  | zero =>
    intro Y l a b x v h
    have mono : ∀ (m : List Y), (∀ j, j ∈ m → a * x j ≤ b * v j ()) → sumL m (fun j => a * x j) ≤ sumL m (fun j => b * v j ()) := by
      intro m; induction m with
      | nil => intro _; exact Nat.le.refl
      | cons y ys ihy => intro hm; exact Nat.add_le_add (hm y (.head _)) (ihy (fun z hz => hm z (.tail y hz)))
    have z := mono l (fun j hj => by have w := h j hj; change a * (x j) ^ 1 ≤ b * v j () at w; rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at w; exact w)
    rw [sumScaleL l a, sumScaleL l b] at z; change a * (sumL l x) ^ 1 ≤ b * sumL l (fun j => v j ())
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact z
  | succ t ih =>
    intro Y l a b x v h
    have memP : ∀ (p q : List Y) (z : Y × Y), z ∈ pairsL p q → z.1 ∈ p ∧ z.2 ∈ q := by
      have memA : ∀ (r1 r2 : List (Y × Y)) z, z ∈ r1 ++ r2 → z ∈ r1 ∨ z ∈ r2 := by
        intro r1 r2 z; induction r1 with
        | nil => exact Or.inr
        | cons u r1 ihr => intro hz; cases hz with | head => exact Or.inl (.head _) | tail _ ht => match ihr ht with | Or.inl h1 => exact Or.inl (.tail u h1) | Or.inr h2 => exact Or.inr h2
      have memF : ∀ (y : Y) (q : List Y) z, z ∈ q.map (Prod.mk y) → z.1 = y ∧ z.2 ∈ q := by
        intro y q z; induction q with
        | nil => intro hz; cases hz
        | cons w q ihq => intro hz; cases hz with | head => exact ⟨rfl, .head _⟩ | tail _ ht => exact ⟨(ihq ht).1, .tail w (ihq ht).2⟩
      intro p q z; induction p with
      | nil => intro hz; cases hz
      | cons y p ihp =>
        intro hz; match memA _ _ z hz with
        | Or.inl h1 => obtain ⟨e, mq⟩ := memF y q z h1; exact ⟨e ▸ .head _, mq⟩
        | Or.inr h2 => exact ⟨.tail y (ihp h2).1, (ihp h2).2⟩
    have q := ih (pairsL l l) a b (fun z => 2 * (x z.1 * x z.2)) (fun z => pairCol t (v z.1) (v z.2))
      (fun z hz => pairPoint t _ _ _ _ _ _ (h z.1 (memP l l z hz).1) (h z.2 (memP l l z hz).2))
    have e : sumL (pairsL l l) (fun z => 2 * (x z.1 * x z.2)) = 2 * (sumL l x * sumL l x) :=
      (sumScaleL _ 2 _).trans (congrArg (2 * ·) (pairFactorL l l x x))
    have sumD : ∀ (m : List (Y × Y)) (f1 f2 : Y × Y → Nat), sumL m (fun z => f1 z + f2 z) = sumL m f1 + sumL m f2 := by
      intro m f1 f2; induction m with
      | nil => rfl
      | cons u m ihm => show f1 u + f2 u + sumL m (fun z => f1 z + f2 z) = (f1 u + sumL m f1) + (f2 u + sumL m f2); rw [ihm, reorderP]
    have sumC : ∀ (m : List (Y × Y)) (f1 f2 : Y × Y → Nat), (∀ z, f1 z = f2 z) → sumL m f1 = sumL m f2 := by
      intro m f1 f2 hf; induction m with | nil => rfl | cons u m ihm => change f1 u + _ = f2 u + _; rw [hf u, ihm]
    have diag : ∀ i : Idx t, sumL (pairsL l l) (fun z => pairCol t (v z.1) (v z.2) i) =
        2 * (sumL l (fun y => v y (false, i)) * sumL l (fun y => v y (true, i))) := by
      intro i; unfold pairCol
      rw [sumD, pairFactorL l l (fun y => v y (false, i)) (fun y => v y (true, i)),
          sumC _ _ (fun z => v z.1 (true, i) * v z.2 (false, i)) (fun z => Nat.mul_comm _ _),
          pairFactorL l l (fun y => v y (true, i)) (fun y => v y (false, i)),
          Nat.mul_comm (sumL l (fun y => v y (true, i))), ← twoMul]
    have mc : ∀ (s : Nat) (f1 f2 : Idx s → Nat), (∀ i, f1 i = f2 i) → mulAll s f1 = mulAll s f2 := by
      intro s; induction s with
      | zero => intro f1 f2 hf; exact hf ()
      | succ s ihs =>
        intro f1 f2 hf; change mulAll s _ * mulAll s _ = mulAll s _ * mulAll s _
        rw [ihs _ _ (fun i => hf (false, i)), ihs _ _ (fun i => hf (true, i))]
    have dp : mulAll t (fun i => sumL (pairsL l l) (fun z => pairCol t (v z.1) (v z.2) i)) =
        2 ^ width t * mulAll (t + 1) (fun j => sumL l (fun y => v y j)) := by
      rw [mc t _ _ diag, scaleAll, mulAllMult]; rfl
    rw [e, powProd 2, powProd (sumL l x), ← powAdd (sumL l x), dp, cycleP a (2 ^ width t), cycleP b (2 ^ width t)] at q
    exact Nat.le_of_mul_le_mul_left q (powPos2 (width t))

def load : List Nat → Nat | [] => 0 | x :: l => x + load l

/-- Theorem 2 (Pigeonhole Fan-In Band Selection across Disjoint Arity Bands). -/
theorem findBand (p : Nat) (l : List Nat) (budget : load l < l.length * (p + 1)) :
    ∃ x, x ∈ l ∧ x ≤ p := by
  induction l with
  | nil => change 0 < 0 * (p + 1) at budget; rw [Nat.zero_mul] at budget; exact False.elim (Nat.lt_irrefl 0 budget)
  | cons x l ih =>
    match natLtOrGe p x with
    | Or.inr h => exact ⟨x, .head _, h⟩
    | Or.inl h =>
      have t : load l < l.length * (p + 1) := by
        match natLtOrGe (load l) (l.length * (p + 1)) with
        | Or.inl hlt => exact hlt
        | Or.inr hge =>
          change x + load l < (l.length + 1) * (p + 1) at budget; rw [Nat.succ_mul, Nat.add_comm (l.length * (p + 1))] at budget
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.add_le_add h hge) budget))
      obtain ⟨y, m, k⟩ := ih t; exact ⟨y, .tail x m, k⟩

/-- Theorem 3 (Bottom-Margin Overload Budget and 7/16 <= 1/2 Margin Consumption). -/
theorem overloadAndMarginClosure (r d s touches covered eighth sixteenth initial : Nat)
    (support : covered ≤ (2 * r) * touches) (sparse : 32 * r * d ^ 8 * touches ≤ s)
    (step : eighth = sixteenth + sixteenth) (scale : 16 * sixteenth ≤ initial) :
    16 * d ^ 8 * covered ≤ s ∧ (eighth + eighth + sixteenth + eighth) * 2 ≤ initial := by
  constructor
  · have a := Nat.mul_le_mul_left (16 * d ^ 8) support
    have e : 16 * d ^ 8 * (2 * r * touches) = 32 * r * d ^ 8 * touches := by
      rw [← assocP (16 * d ^ 8) (2 * r) touches, assocP 16 (d ^ 8) (2 * r),
          Nat.mul_comm (d ^ 8) (2 * r), ← assocP 16 (2 * r) (d ^ 8), ← assocP 16 2 r]
    rw [e] at a; exact Nat.le_trans a sparse
  · rw [step]
    have e14 : (sixteenth + sixteenth + (sixteenth + sixteenth) + sixteenth + (sixteenth + sixteenth)) * 2 = 14 * sixteenth := by
      have h2 : sixteenth + sixteenth = sixteenth * 2 := by rw [Nat.mul_succ _ 1, Nat.mul_one]
      rw [h2, ← Nat.left_distrib, ← Nat.mul_succ, ← Nat.left_distrib, assocP sixteenth 7 2, Nat.mul_comm sixteenth]
    rw [e14]; exact Nat.le_trans (Nat.mul_le_mul_right sixteenth (by decide : 14 ≤ 16)) scale

/-- Theorem 4 (Top-Margin-Free Clipped Moment Contradiction: 6*err < avg vs 4*err + 2*err). -/
theorem survivorComparison (avg second pos negNoise err : Nat)
    (low : 6 * err < avg) (compare : avg ≤ second + 2 * err)
    (oneSide : second ≤ pos) (opposite : pos ≤ negNoise) (small : negNoise ≤ 4 * err) : False := by
  have z := Nat.le_trans compare (Nat.add_le_add_right (Nat.le_trans oneSide (Nat.le_trans opposite small)) (2 * err))
  have eq : 4 * err + 2 * err = 6 * err := by rw [Nat.mul_comm 4, Nat.mul_comm 2, ← Nat.left_distrib, Nat.mul_comm]
  rw [eq] at z; exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt z low)

structure Approx where
  (plus minus err : Nat)
def Ok (a : Approx) (target : Nat) : Prop := a.plus ≤ target + a.minus + a.err ∧ target + a.minus ≤ a.plus + a.err

def expand (keep : Nat → Bool) : List (Nat × Bool) → Nat → Approx
  | [], p => bif keep p then ⟨1, 0, 0⟩ else ⟨0, 0, 1⟩
  | (cost, fire) :: l, p =>
    bif keep p then
      bif fire then let a := expand keep l p; let b := expand keep l (p + cost); ⟨a.plus + b.minus, a.minus + b.plus, a.err + b.err⟩
      else expand keep l p
    else ⟨0, 0, 1⟩

def survive : List (Nat × Bool) → Nat | [] => 1 | (_, fire) :: l => bif fire then 0 else survive l

/-- Theorem 5 (Cost-Stopped Inclusion-Exclusion Absolute Remainder Bound). -/
theorem stoppedInclusionExclusion (keep : Nat → Bool) (l : List (Nat × Bool)) (p : Nat) :
    Ok (expand keep l p) (survive l) := by
  have sb : ∀ m, survive m ≤ 1 := by
    intro m; induction m with | nil => exact Nat.le.refl | cons a m ih => unfold survive; cases a.2 with | false => exact ih | true => exact Nat.zero_le _
  have cb : ∀ (u v w x e f t : Nat), u ≤ t + v + e → t + w ≤ x + f → u + w ≤ v + x + (e + f) := by
    intro u v w x e f t h1 h2
    have z := Nat.add_le_add_right h1 w
    have m1 : (t + v + e) + w = v + (t + w) + e := by
      rw [Nat.add_comm t v, Nat.add_assoc (v + t), Nat.add_comm e w, ← Nat.add_assoc, Nat.add_assoc v t w]
    rw [m1] at z
    have r := Nat.le_trans z (Nat.add_le_add_right (Nat.add_le_add_left h2 v) e)
    rw [← Nat.add_assoc v x f, Nat.add_assoc (v + x), Nat.add_comm f e] at r; exact r
  induction l generalizing p with
  | nil =>
    unfold expand survive Ok
    cases keep p
    · exact ⟨Nat.zero_le _, Nat.le.refl⟩
    · exact ⟨Nat.le.refl, Nat.le.refl⟩
  | cons e l ih =>
    cases e with
    | mk cost fire =>
      have hs := sb ((cost, fire) :: l)
      unfold expand
      cases keep p
      · exact ⟨Nat.zero_le _, hs⟩
      · unfold survive
        cases fire
        · exact ih p
        · have p1 := ih p; have q1 := ih (p + cost)
          dsimp [cond, Ok]
          refine ⟨by rw [Nat.zero_add]; exact cb _ _ _ _ _ _ _ p1.1 q1.2, ?_⟩
          rw [Nat.zero_add, Nat.add_comm (expand keep l p).minus,
              Nat.add_comm (expand keep l p).plus, Nat.add_comm (expand keep l p).err]
          exact cb _ _ _ _ _ _ _ q1.1 p1.2

end PaperXXII.TC03HolderAndMaskCore
