/-
Paper XXII Leaf 5: Coordinate-Flag Lower Bound for Branch-Free Scalar Reciprocals
(2^s >= n + 1 Totalized Inverse Gates, Common-Denominator SLP Representation, and
255-Gate secp256k1 Trade-Off).
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXII.FlagLower

class Domain (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  neg : A → A
  eqB : A → A → Bool
  eqB_true : ∀ a b, eqB a b = true → a = b
  eqB_false : ∀ a b, eqB a b = false → a ≠ b
  oneNeZero : one ≠ zero
  addZero : ∀ a, add a zero = a
  addNeg : ∀ a, add a (neg a) = zero
  addAssoc : ∀ a b c, add (add a b) c = add a (add b c)
  addComm : ∀ a b, add a b = add b a
  mulOne : ∀ a, mul a one = a
  mulZero : ∀ a, mul a zero = zero
  mulAssoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mulComm : ∀ a b, mul a b = mul b a
  distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mulNeg : ∀ a b, mul a (neg b) = neg (mul a b)
  noZero : ∀ {a b}, mul a b = zero → a = zero ∨ b = zero

local notation "𝟘" => Domain.zero
local notation "𝟙" => Domain.one
local infixl:65 " ⊞ " => Domain.add
local infixl:70 " ⊗ " => Domain.mul
local prefix:75 "⊖" => Domain.neg

private theorem zeroMul {A : Type} [Domain A] (a : A) : 𝟘 ⊗ a = 𝟘 :=
  (Domain.mulComm _ _).trans (Domain.mulZero _)

private theorem nonzeroProd {A : Type} [Domain A] {a b : A} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a ⊗ b ≠ 𝟘 :=
  fun h => match Domain.noZero h with | Or.inl z => ha z | Or.inr z => hb z

inductive Poly (F : Type) where
  | zero | one | coeff (a : F) | coord (i : Nat)
  | sum (a b : Poly F) | prod (a b : Poly F) | neg (a : Poly F)

def interpret {A F : Type} [Domain A] (c : F → A) (x : Nat → A) : Poly F → A
  | .zero => 𝟘 | .one => 𝟙 | .coeff a => c a | .coord i => x i
  | .sum a b => interpret c x a ⊞ interpret c x b
  | .prod a b => interpret c x a ⊗ interpret c x b
  | .neg a => ⊖(interpret c x a)

structure Symbols (F R : Type) [Domain R] where
  coeff : F → R
  sym : Nat → R
  cut : Nat → R → R
  cutZero : ∀ k, cut k 𝟘 = 𝟘
  cutOne : ∀ k, cut k 𝟙 = 𝟙
  cutCoeff : ∀ k c, cut k (coeff c) = coeff c
  cutVar : ∀ k i, cut k (sym i) = bif Nat.blt i k then 𝟘 else sym i
  cutSum : ∀ k a b, cut k (a ⊞ b) = cut k a ⊞ cut k b
  cutProd : ∀ k a b, cut k (a ⊗ b) = cut k a ⊗ cut k b
  cutNeg : ∀ k a, cut k (⊖a) = ⊖(cut k a)

def onFlag {F R : Type} [Domain R] (S : Symbols F R) (j : Nat) : Poly F → R :=
  interpret S.coeff (fun i => bif Nat.blt i j then 𝟘 else S.sym i)

private theorem bltFromLt {x y : Nat} (h : x < y) : Nat.blt x y = true := by
  induction y generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero x h)
  | succ y ih => cases x with | zero => rfl | succ x => exact ih (Nat.le_of_succ_le_succ h)

private theorem bltToLt {x y : Nat} (h : Nat.blt x y = true) : x < y := by
  induction x generalizing y with
  | zero => cases y with | zero => exact Bool.noConfusion h | succ y => exact Nat.zero_lt_succ y
  | succ x ih => cases y with | zero => exact Bool.noConfusion h | succ y => exact Nat.succ_lt_succ (ih h)

/-- Theorem 1 (Monotone Coordinate-Flag Restriction Specialization: j <= k). -/
theorem specializeFlag {F R : Type} [Domain R] (S : Symbols F R) {j k : Nat} (jk : j ≤ k) (p : Poly F) :
    S.cut k (onFlag S j p) = onFlag S k p := by
  induction p with
  | zero => exact S.cutZero k
  | one => exact S.cutOne k
  | coeff c => exact S.cutCoeff k c
  | coord i =>
    change S.cut k (bif Nat.blt i j then 𝟘 else S.sym i) = bif Nat.blt i k then 𝟘 else S.sym i
    cases hij : Nat.blt i j
    · exact S.cutVar k i
    · rw [bltFromLt (Nat.lt_of_lt_of_le (bltToLt hij) jk)]; exact S.cutZero k
  | sum a b ha hb => exact (S.cutSum _ _ _).trans ((congrArg (· ⊞ _) ha).trans (congrArg (_ ⊞ ·) hb))
  | prod a b ha hb => exact (S.cutProd _ _ _).trans ((congrArg (· ⊗ _) ha).trans (congrArg (_ ⊗ ·) hb))
  | neg a ha => exact (S.cutNeg _ _).trans (congrArg Domain.neg ha)

structure State (F : Type) where
  den : Poly F
  num : Nat → Poly F

def push {A : Type} (a : A) (r : Nat → A) : Nat → A | 0 => a | i + 1 => r i
def initSt {F : Type} (n : Nat) : State F := ⟨.one, fun i => bif Nat.blt i n then .coord i else .zero⟩
def extSt {F : Type} (s : State F) (a : Poly F) : State F := ⟨s.den, push a s.num⟩
def refSt {F : Type} (s : State F) (f a : Poly F) : State F :=
  ⟨.prod s.den f, push a (fun i => .prod (s.num i) f)⟩

inductive Gate (F : Type) where
  | lit (a : F) | sum (i j : Nat) | scale (a : F) (i : Nat)
  | neg (i : Nat) | prod (i j : Nat) | inv (i : Nat)

def stepOrd {F : Type} (s : State F) : Gate F → State F
  | .lit c => extSt s (.prod (.coeff c) s.den)
  | .sum i j => extSt s (.sum (s.num i) (s.num j))
  | .scale c i => extSt s (.prod (.coeff c) (s.num i))
  | .neg i => extSt s (.neg (s.num i))
  | .prod i j => refSt s s.den (.prod (s.num i) (s.num j))
  | .inv _ => s

def stepInv {F : Type} (s : State F) (i : Nat) (b : Bool) : State F :=
  bif b then refSt s (s.num i) (.prod s.den s.den) else extSt s .zero

def invArg {F : Type} : Gate F → Option Nat
  | .inv i => some i
  | .lit _ => none | .sum _ _ => none | .scale _ _ => none | .neg _ => none | .prod _ _ => none

def fixedProg {F : Type} : List (Gate F) → State F → List Bool → State F
  | [], s, _ => s
  | g :: gs, s, bs =>
    match invArg g with
    | some i =>
      match bs with
      | b :: rest => fixedProg gs (stepInv s i b) rest
      | [] => fixedProg gs (stepInv s i false) []
    | none => fixedProg gs (stepOrd s g) bs

def chooseBit {F R : Type} [Domain R] (S : Symbols F R) (j : Nat) (s : State F) (i : Nat) : Bool :=
  !(Domain.eqB (onFlag S j (s.num i)) 𝟘)

def transcript {F R : Type} [Domain R] (S : Symbols F R) (j : Nat) : List (Gate F) → State F → List Bool
  | [], _ => []
  | g :: gs, s =>
    match invArg g with
    | some i => let b := chooseBit S j s i; b :: transcript S j gs (stepInv s i b)
    | none => transcript S j gs (stepOrd s g)

def invCount {F : Type} : List (Gate F) → Nat
  | [] => 0
  | g :: gs => match invArg g with | some _ => invCount gs + 1 | none => invCount gs

/-- Theorem 2 (Generic Non-Vanishing Invariant of Common Flag Denominators). -/
theorem finalDenNz {F R : Type} [Domain R] (S : Symbols F R) (j : Nat) (p : List (Gate F))
    (s : State F) (h : onFlag S j s.den ≠ 𝟘) :
    onFlag S j (fixedProg p s (transcript S j p s)).den ≠ 𝟘 := by
  induction p generalizing s with
  | nil => exact h
  | cons g gs ih =>
    cases g with
    | lit _ | sum _ _ | scale _ _ | neg _ => exact ih _ h
    | prod _ _ => exact ih _ (nonzeroProd h h)
    | inv i =>
      change onFlag S j (fixedProg gs (stepInv s i (chooseBit S j s i)) _).den ≠ 𝟘
      apply ih; unfold chooseBit stepInv
      cases heq : Domain.eqB (onFlag S j (s.num i)) 𝟘
      · exact nonzeroProd h (Domain.eqB_false _ _ heq)
      · exact h

def finished {F R : Type} [Domain R] (S : Symbols F R) (j : Nat) (p : List (Gate F)) (n : Nat) : State F :=
  fixedProg p (initSt n) (transcript S j p (initSt n))

/-- Theorem 3 (Distinct Generic Inverse Transcripts Across Nested Coordinate Flags L_j > L_k). -/
theorem flagsSeparate {F R : Type} [Domain R] (S : Symbols F R) (p : List (Gate F)) (n j k out : Nat)
    (jk : j < k) (idJ : onFlag S j (.prod (.coord j) ((finished S j p n).num out)) =
                        onFlag S j (finished S j p n).den) :
    transcript S j p (initSt n) ≠ transcript S k p (initSt n) := by
  intro eqn
  have h := congrArg (S.cut k) idJ
  rw [specializeFlag S (Nat.le_of_lt jk), specializeFlag S (Nat.le_of_lt jk)] at h
  change (bif Nat.blt j k then 𝟘 else S.sym j) ⊗ onFlag S k ((finished S j p n).num out) =
    onFlag S k (finished S j p n).den at h
  rw [bltFromLt jk] at h
  change 𝟘 ⊗ onFlag S k ((finished S j p n).num out) = onFlag S k (finished S j p n).den at h
  rw [zeroMul] at h; unfold finished at h; rw [eqn] at h
  exact finalDenNz S k p (initSt n) Domain.oneNeZero h.symm

def listEqBool : List Bool → List Bool → Bool
  | [], [] => true | [], _ :: _ => false | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && listEqBool as bs

private theorem listEqBoolSpec (u v : List Bool) :
    (listEqBool u v = true → u = v) ∧ (listEqBool u v = false → u ≠ v) := by
  induction u generalizing v with
  | nil => cases v with
    | nil => exact ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩
    | cons _ _ => exact ⟨fun h => Bool.noConfusion h, fun _ e => nomatch e⟩
  | cons a as ih => cases v with
    | nil => exact ⟨fun h => Bool.noConfusion h, fun _ e => nomatch e⟩
    | cons b bs =>
      unfold listEqBool; cases hab : (a == b)
      · exact ⟨fun h => Bool.noConfusion h, fun _ e => by cases e; cases a <;> exact Bool.noConfusion hab⟩
      · have heq : a = b := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion hab
        subst heq; exact ⟨fun h => congrArg (a :: ·) ((ih bs).1 h), fun h e => (ih bs).2 h (by cases e; rfl)⟩

def eraseWord (a : List Bool) : List (List Bool) → List (List Bool)
  | [] => [] | x :: xs => bif listEqBool a x then xs else x :: eraseWord a xs

def allWords : Nat → List (List Bool)
  | 0 => [[]] | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- Theorem 4 (Constructive Erasure Pigeonhole Flag Lower Bound: n + 1 <= 2^s). -/
theorem flagCount {F R : Type} [Domain R] (S : Symbols F R) (p : List (Gate F)) (n : Nat)
    (out : Nat → Nat)
    (identities : ∀ j, j < n → onFlag S j (.prod (.coord j) ((finished S j p n).num (out j))) =
      onFlag S j (finished S j p n).den) : n + 1 ≤ 2 ^ (invCount p) := by
  have elen : ∀ w (xs : List (List Bool)), w ∈ xs → (eraseWord w xs).length + 1 = xs.length := by
    intro w xs; induction xs with | nil => intro hm; cases hm | cons x xs ihx =>
      intro hm; unfold eraseWord; cases he : listEqBool w x
      · cases hm with | head => exact False.elim ((listEqBoolSpec w w).2 he rfl) | tail _ ht => exact congrArg Nat.succ (ihx ht)
      · rfl
  have eoth : ∀ u w (xs : List (List Bool)), u ≠ w → u ∈ xs → u ∈ eraseWord w xs := by
    intro u w xs hne; induction xs with | nil => intro hm; cases hm | cons x xs ihx =>
      intro hm; unfold eraseWord; cases he : listEqBool w x
      · cases hm with | head => exact .head _ | tail _ ht => exact .tail _ (ihx ht)
      · cases hm with | head => exact False.elim (hne ((listEqBoolSpec w u).1 he).symm) | tail _ ht => exact ht
  have injCap : ∀ (m : Nat) (code : Nat → List Bool) (pool : List (List Bool)),
      (∀ i j, i < j → j < m → code i ≠ code j) → (∀ i, i < m → code i ∈ pool) → m ≤ pool.length := by
    intro m; induction m with
    | zero => intros; exact Nat.zero_le _
    | succ m ih =>
      intro code pool sep cov
      have rem := ih code (eraseWord (code m) pool)
        (fun i j ij jm => sep i j ij (Nat.lt_trans jm (Nat.lt_succ_self m)))
        (fun i hi => eoth _ _ pool (sep i m hi (Nat.lt_succ_self m)) (cov i (Nat.lt_trans hi (Nat.lt_succ_self m))))
      rw [← elen (code m) pool (cov m (Nat.lt_succ_self m))]; exact Nat.succ_le_succ rem
  have tlen : ∀ j q st, (transcript S j q st).length = invCount q := by
    intro j q; induction q with
    | nil => intro _; rfl
    | cons g gs ih => intro st; cases g <;> first | exact ih _ | exact congrArg Nat.succ (ih _)
  have wcov : ∀ w : List Bool, w ∈ allWords w.length := by
    intro w; induction w with
    | nil => exact .head _
    | cons b bs ih =>
      have mm : ∀ (f : List Bool → List Bool) {x : List Bool} {l : List (List Bool)}, x ∈ l → f x ∈ l.map f := by
        intro f x l hm; induction hm with | head => exact .head _ | tail _ _ ihl => exact .tail _ ihl
      have ml : ∀ {x : List Bool} {l1 : List (List Bool)} (l2 : List (List Bool)), x ∈ l1 → x ∈ l1 ++ l2 := by
        intro x l1 l2 hm; induction hm with | head => exact .head _ | tail _ _ ihl => exact .tail _ ihl
      have mr : ∀ {x : List Bool} (l1 : List (List Bool)) {l2 : List (List Bool)}, x ∈ l2 → x ∈ l1 ++ l2 := by
        intro x l1 l2 hm; induction l1 with | nil => exact hm | cons _ _ ihl => exact .tail _ ihl
      cases b with | false => exact ml _ (mm (false :: ·) ih) | true => exact mr _ (mm (true :: ·) ih)
  have wcnt : ∀ m, (allWords m).length = 2 ^ m := by
    have al : ∀ (l1 l2 : List (List Bool)), (l1 ++ l2).length = l1.length + l2.length := by
      intro l1 l2; induction l1 with
      | nil => exact (Nat.zero_add _).symm
      | cons _ xs ih => change (xs ++ l2).length + 1 = (xs.length + 1) + l2.length; rw [ih, Nat.succ_add]
    have mpl : ∀ (f : List Bool → List Bool) (l : List (List Bool)), (l.map f).length = l.length := by
      intro f l; induction l with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
    intro m; induction m with
    | zero => rfl
    | succ m ih => change ((allWords m).map _ ++ (allWords m).map _).length = _; rw [al, mpl, mpl, ih, Nat.pow_succ, Nat.mul_two]
  let code := fun j => transcript S j p (initSt n)
  have cap := injCap (n + 1) code (allWords (invCount p))
    (fun i j ij jn => flagsSeparate S p n i j (out i) ij (identities i (Nat.lt_of_lt_of_le ij (Nat.le_of_lt_succ jn))))
    (fun j _ => by have w := wcov (code j); rw [tlen j p (initSt n)] at w; exact w)
  rw [wcnt] at cap; exact cap

def secpFieldSize : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- Theorem 5 (Live 256-Bit secp256k1 255-Gate Trade-Off When Fewer Than log2(n+1) Inverses Are Used). -/
theorem secp256k1FewerInversesNeed255 (m s n : Nat)
    (finiteRule : 2 ^ (m + s + 1) + 2 < secpFieldSize → n + 1 ≤ 2 ^ s)
    (below : 2 ^ s < n + 1) : 255 ≤ m + s := by
  have fits254 : 2 ^ (254 + 1) + 2 < secpFieldSize := by decide
  have natLtOrGe : ∀ (a b : Nat), a < b ∨ b ≤ a := by
    intro a b; induction a generalizing b with
    | zero => cases b with | zero => exact Or.inr Nat.le.refl | succ b => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b))
    | succ a ih => cases b with | zero => exact Or.inr (Nat.zero_le _) | succ b => match ih b with | Or.inl h => exact Or.inl (Nat.succ_le_succ h) | Or.inr h => exact Or.inr (Nat.succ_le_succ h)
  match natLtOrGe (m + s) 255 with
  | Or.inr hge => exact hge
  | Or.inl hlt =>
    have hle : m + s + 1 ≤ 254 + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ hlt)
    have powMono : ∀ (k1 k2 : Nat), k1 ≤ k2 → 2 ^ k1 ≤ 2 ^ k2 := by
      intro k1 k2; induction k2 generalizing k1 with
      | zero => intro hk; rw [Nat.eq_zero_of_le_zero hk]; exact Nat.le.refl
      | succ k2 ih =>
        intro hk; match natLtOrGe k1 (k2 + 1) with
        | Or.inr hge' => rw [Nat.le_antisymm hk hge']; exact Nat.le.refl
        | Or.inl hlt' => rw [Nat.pow_succ, Nat.mul_two]; exact Nat.le_trans (ih k1 (Nat.le_of_lt_succ hlt')) (Nat.le_add_right _ _)
    have hsmall : 2 ^ (m + s + 1) + 2 < secpFieldSize :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (powMono _ _ hle) 2) fits254
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le below (finiteRule hsmall)))

end PaperXXII.FlagLower
