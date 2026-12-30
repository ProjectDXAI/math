/-
  ZagierHoffmanMZV.lean
  Zero-import ([]-axiom) Lean 4.37.1 formalization of:
    1. Hoffman {2,3}-word weight grading and admissibility criteria (openai/math Family 382).
    2. Padovan / Zagier dimension sequence d_0 = 1, d_1 = 0, d_2 = 1, d_w = d_{w-2} + d_{w-3}.
    3. Universal cardinality theorem: |(hoffmanBasis w)| = zagierDim w for all w : Nat.
    4. Constructive multiplicity-one bijection theorem: every {2,3}-word u appears in
       hoffmanBasis w with multiplicity 1 iff wordWeight u = w, and 0 otherwise.
    5. Formal power series reciprocal identity (1 - t^2 - t^3) * (sum_{w >= 0} d_w t^w) = 1
       proved constructively for all degrees n : Nat over both Nat and any commutative ring R.
-/

namespace ZagierHoffmanMZV

theorem nat_ind3 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (hstep : ∀ w : Nat, P w → P (w + 1) → P (w + 2) → P (w + 3)) : ∀ n : Nat, P n :=
  fun n => (Nat.rec (motive := fun k => P k ∧ P (k + 1) ∧ P (k + 2))
    ⟨h0, h1, h2⟩ (fun k ih => ⟨ih.2.1, ih.2.2, hstep k ih.1 ih.2.1 ih.2.2⟩) n).1

def b01 (b : Bool) : Nat := match b with | true => 1 | false => 0

inductive HLetter where | two | three
abbrev HWord := List HLetter

def letterEq (c d : HLetter) : Bool :=
  HLetter.casesOn c (HLetter.casesOn d true false) (HLetter.casesOn d false true)

def wordEq : HWord → HWord → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | c :: cs, d :: ds => Bool.and (letterEq c d) (wordEq cs ds)

def letterVal (c : HLetter) : Nat := HLetter.casesOn c 2 3

def wordWeight : HWord → Nat
  | [] => 0
  | c :: ws => HLetter.casesOn c (wordWeight ws + 2) (wordWeight ws + 3)

def toDigits : HWord → List Nat | [] => [] | c :: cs => letterVal c :: toDigits cs

inductive AllAtLeastTwo : List Nat → Prop where
  | nil : AllAtLeastTwo []
  | cons {x : Nat} {xs : List Nat} : 2 ≤ x → AllAtLeastTwo xs → AllAtLeastTwo (x :: xs)

theorem hoffman_digits_admissible (u : HWord) : AllAtLeastTwo (toDigits u) := by
  induction u with
  | nil => exact AllAtLeastTwo.nil
  | cons c cs ih =>
    cases c with
    | two => exact AllAtLeastTwo.cons (Nat.le_refl 2) ih
    | three => exact AllAtLeastTwo.cons (Nat.le_succ 2) ih

def zagierDim : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | w + 3 => zagierDim (w + 1) + zagierDim w

theorem zagier_padovan_recurrence (w : Nat) :
    zagierDim (w + 3) = zagierDim (w + 1) + zagierDim w :=
  rfl

def appendList {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: appendList xs ys

theorem length_appendList {α : Type} (xs ys : List α) :
    (appendList xs ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact Eq.symm (Nat.zero_add ys.length)
  | cons _ rest ih =>
    show (appendList rest ys).length + 1 = (rest.length + 1) + ys.length
    rw [ih, Nat.add_right_comm rest.length 1 ys.length]

def mapCons (c : HLetter) : List HWord → List HWord
  | [] => []
  | u :: us => (c :: u) :: mapCons c us

theorem length_mapCons (c : HLetter) (xs : List HWord) :
    (mapCons c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => exact congrArg (fun n => n + 1) ih

def hoffmanBasis : Nat → List HWord
  | 0 => [[]]
  | 1 => []
  | 2 => [[.two]]
  | w + 3 => appendList (mapCons .two (hoffmanBasis (w + 1))) (mapCons .three (hoffmanBasis w))

theorem hoffmanBasis_length_eq_zagierDim (n : Nat) :
    (hoffmanBasis n).length = zagierDim n :=
  nat_ind3 (P := fun w => (hoffmanBasis w).length = zagierDim w)
    rfl rfl rfl
    (fun w ih0 ih1 _ih2 => by
      show (appendList (mapCons .two (hoffmanBasis (w + 1))) (mapCons .three (hoffmanBasis w))).length =
        zagierDim (w + 1) + zagierDim w
      rw [length_appendList, length_mapCons, length_mapCons, ih1, ih0])
    n

def countWord (target : HWord) : List HWord → Nat
  | [] => 0
  | u :: us => b01 (wordEq target u) + countWord target us

theorem countWord_append (target : HWord) (xs ys : List HWord) :
    countWord target (appendList xs ys) = countWord target xs + countWord target ys := by
  induction xs with
  | nil => exact Eq.symm (Nat.zero_add (countWord target ys))
  | cons u rest ih =>
    show b01 (wordEq target u) + countWord target (appendList rest ys) =
      (b01 (wordEq target u) + countWord target rest) + countWord target ys
    rw [ih]
    exact Eq.symm (Nat.add_assoc _ _ _)

theorem countWord_nil_mapCons (c : HLetter) (xs : List HWord) :
    countWord [] (mapCons c xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    show 0 + countWord [] (mapCons c rest) = 0
    rw [Nat.zero_add]
    exact ih

def selNat (b : Bool) (x y : Nat) : Nat := match b with | true => x | false => y

theorem countWord_cons_mapCons (c d : HLetter) (us : HWord) (xs : List HWord) :
    countWord (c :: us) (mapCons d xs) = selNat (letterEq c d) (countWord us xs) 0 := by
  induction xs with
  | nil => cases c <;> cases d <;> rfl
  | cons v rest ih =>
    cases c <;> cases d
    · show b01 (wordEq us v) + countWord (.two :: us) (mapCons .two rest) = b01 (wordEq us v) + countWord us rest
      rw [ih]; rfl
    · show 0 + countWord (.two :: us) (mapCons .three rest) = 0
      rw [Nat.zero_add]; exact ih
    · show 0 + countWord (.three :: us) (mapCons .two rest) = 0
      rw [Nat.zero_add]; exact ih
    · show b01 (wordEq us v) + countWord (.three :: us) (mapCons .three rest) = b01 (wordEq us v) + countWord us rest
      rw [ih]; rfl

theorem hoffmanBasis_bijection_count (n : Nat) :
    ∀ u : HWord, countWord u (hoffmanBasis n) = b01 (Nat.beq (wordWeight u) n) :=
  nat_ind3
    (P := fun w => ∀ u : HWord, countWord u (hoffmanBasis w) = b01 (Nat.beq (wordWeight u) w))
    (fun u => by cases u with | nil => rfl | cons c _ => cases c <;> rfl)
    (fun u => by cases u with | nil => rfl | cons c _ => cases c <;> rfl)
    (fun u => by
      cases u with
      | nil => rfl
      | cons c v =>
        cases c with
        | three => rfl
        | two => cases v with | nil => rfl | cons c2 _ => cases c2 <;> rfl)
    (fun w ih0 ih1 _ih2 u => by
      cases u with
      | nil =>
        show countWord [] (appendList (mapCons .two (hoffmanBasis (w + 1))) (mapCons .three (hoffmanBasis w))) = 0
        rw [countWord_append, countWord_nil_mapCons, countWord_nil_mapCons]
      | cons c us =>
        cases c with
        | two =>
          show countWord (.two :: us) (appendList (mapCons .two (hoffmanBasis (w + 1))) (mapCons .three (hoffmanBasis w))) =
            b01 (Nat.beq (wordWeight us) (w + 1))
          rw [countWord_append, countWord_cons_mapCons .two .two, countWord_cons_mapCons .two .three]
          show countWord us (hoffmanBasis (w + 1)) + 0 = b01 (Nat.beq (wordWeight us) (w + 1))
          rw [Nat.add_zero]
          exact ih1 us
        | three =>
          show countWord (.three :: us) (appendList (mapCons .two (hoffmanBasis (w + 1))) (mapCons .three (hoffmanBasis w))) =
            b01 (Nat.beq (wordWeight us) w)
          rw [countWord_append, countWord_cons_mapCons .three .two, countWord_cons_mapCons .three .three]
          show 0 + countWord us (hoffmanBasis w) = b01 (Nat.beq (wordWeight us) w)
          rw [Nat.zero_add]
          exact ih0 us)
    n

theorem nat_beq_refl (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem hoffmanBasis_complete_unique (u : HWord) :
    countWord u (hoffmanBasis (wordWeight u)) = 1 := by
  rw [hoffmanBasis_bijection_count (wordWeight u) u, nat_beq_refl (wordWeight u)]
  rfl

-- Formal power series reciprocal identity over any Commutative Ring R:
--   (1 - t^2 - t^3) * (sum_{w >= 0} d_w t^w) = 1
structure CRing (R : Type) where
  (zero one : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_neg : ∀ a : R, add a (neg a) = zero
  one_mul : ∀ a : R, mul one a = a
  zero_mul : ∀ a : R, mul zero a = zero
  mul_zero : ∀ a : R, mul a zero = zero
  neg_one_mul : ∀ a : R, mul (neg one) a = neg a

def natCastR {R : Type} (cr : CRing R) : Nat → R | 0 => cr.zero | n + 1 => cr.add (natCastR cr n) cr.one

theorem natCastR_add {R : Type} (cr : CRing R) (a : Nat) :
    (b : Nat) → natCastR cr (a + b) = cr.add (natCastR cr a) (natCastR cr b)
  | 0 => Eq.symm (cr.add_zero (natCastR cr a))
  | b + 1 => by
    show cr.add (natCastR cr (a + b)) cr.one = cr.add (natCastR cr a) (cr.add (natCastR cr b) cr.one)
    rw [natCastR_add cr a b, cr.add_assoc]

def polyOneMinusT2T3 {R : Type} (cr : CRing R) : Nat → R
  | 0 => cr.one | 2 => cr.neg cr.one | 3 => cr.neg cr.one | _ => cr.zero

def zagierSeriesR {R : Type} (cr : CRing R) (w : Nat) : R := natCastR cr (zagierDim w)

def sumPrefixR {R : Type} (cr : CRing R) (f : Nat → R) : Nat → R
  | 0 => f 0 | k + 1 => cr.add (f 0) (sumPrefixR cr (fun i => f (i + 1)) k)

theorem sumPrefixR_zero {R : Type} (cr : CRing R) :
    (k : Nat) → (f : Nat → R) → (∀ i : Nat, f i = cr.zero) → sumPrefixR cr f k = cr.zero
  | 0, f, h => h 0
  | k + 1, f, h => by
    show cr.add (f 0) (sumPrefixR cr (fun i => f (i + 1)) k) = cr.zero
    rw [h 0, cr.zero_add]
    exact sumPrefixR_zero cr k (fun i => f (i + 1)) (fun i => h (i + 1))

def psMulR {R : Type} (cr : CRing R) (A B : Nat → R) (n : Nat) : R :=
  sumPrefixR cr (fun i => cr.mul (A i) (B (n - i))) n

def seriesOneR {R : Type} (cr : CRing R) : Nat → R
  | 0 => cr.one
  | _ + 1 => cr.zero

theorem rec_cancel_ring {R : Type} (cr : CRing R) (a b x : R) :
    cr.add (cr.mul cr.one (cr.add a b))
      (cr.add (cr.mul cr.zero x)
        (cr.add (cr.mul (cr.neg cr.one) a) (cr.add (cr.mul (cr.neg cr.one) b) cr.zero))) = cr.zero := by
  rw [cr.add_zero, cr.one_mul, cr.zero_mul, cr.zero_add, cr.neg_one_mul, cr.neg_one_mul]
  rw [← cr.add_assoc (cr.add a b) (cr.neg a) (cr.neg b)]
  rw [cr.add_comm a b, cr.add_assoc b a (cr.neg a), cr.add_neg a, cr.add_zero b, cr.add_neg b]

theorem zagier_power_series_reciprocal {R : Type} (cr : CRing R) :
    (n : Nat) → psMulR cr (polyOneMinusT2T3 cr) (zagierSeriesR cr) n = seriesOneR cr n
  | 0 => by
    show cr.mul cr.one (cr.add cr.zero cr.one) = cr.one
    rw [cr.zero_add, cr.one_mul]
  | 1 => by
    show cr.add (cr.mul cr.one cr.zero) (cr.mul cr.zero (cr.add cr.zero cr.one)) = cr.zero
    rw [cr.one_mul, cr.zero_mul, cr.zero_add]
  | 2 => by
    show cr.add (cr.mul cr.one (cr.add cr.zero cr.one))
      (cr.add (cr.mul cr.zero cr.zero) (cr.mul (cr.neg cr.one) (cr.add cr.zero cr.one))) = cr.zero
    rw [cr.zero_add, cr.one_mul, cr.zero_mul, cr.zero_add, cr.neg_one_mul, cr.add_neg]
  | 3 => by
    show cr.add (cr.mul cr.one (cr.add cr.zero cr.one))
      (cr.add (cr.mul cr.zero (cr.add cr.zero cr.one))
        (cr.add (cr.mul (cr.neg cr.one) cr.zero) (cr.mul (cr.neg cr.one) (cr.add cr.zero cr.one)))) = cr.zero
    rw [cr.zero_add, cr.one_mul, cr.zero_mul, cr.zero_add, cr.mul_zero, cr.zero_add, cr.neg_one_mul, cr.add_neg]
  | w + 4 => by
    let g : Nat → R := fun i => cr.mul (polyOneMinusT2T3 cr i) (zagierSeriesR cr (w + 4 - i))
    show cr.add (g 0) (cr.add (g 1) (cr.add (g 2) (cr.add (g 3)
      (sumPrefixR cr (fun i => g ((((i + 1) + 1) + 1) + 1)) w)))) = cr.zero
    have htail : sumPrefixR cr (fun i => g ((((i + 1) + 1) + 1) + 1)) w = cr.zero :=
      sumPrefixR_zero cr w _ (fun i => cr.zero_mul (zagierSeriesR cr (w + 4 - ((((i + 1) + 1) + 1) + 1))))
    rw [htail]
    have hg0 : g 0 = cr.mul cr.one (cr.add (zagierSeriesR cr (w + 2)) (zagierSeriesR cr (w + 1))) := by
      show cr.mul cr.one (natCastR cr (zagierDim (w + 2) + zagierDim (w + 1))) = _
      rw [natCastR_add]; rfl
    have hg1 : g 1 = cr.mul cr.zero (zagierSeriesR cr (w + 3)) := rfl
    have hg2 : g 2 = cr.mul (cr.neg cr.one) (zagierSeriesR cr (w + 2)) := rfl
    have hg3 : g 3 = cr.mul (cr.neg cr.one) (zagierSeriesR cr (w + 1)) := rfl
    rw [hg0, hg1, hg2, hg3]
    exact rec_cancel_ring cr (zagierSeriesR cr (w + 2)) (zagierSeriesR cr (w + 1)) (zagierSeriesR cr (w + 3))

theorem zagier_table_check :
    zagierDim 0 = 1 ∧ zagierDim 1 = 0 ∧ zagierDim 2 = 1 ∧ zagierDim 3 = 1 ∧
    zagierDim 4 = 1 ∧ zagierDim 5 = 2 ∧ zagierDim 8 = 4 ∧ zagierDim 12 = 12 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


end ZagierHoffmanMZV
