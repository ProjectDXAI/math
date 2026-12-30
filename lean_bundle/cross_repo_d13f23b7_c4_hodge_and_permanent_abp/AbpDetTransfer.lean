/-!
# Algebraic branching programs are affine determinants (Valiant 1979 path-to-determinant transfer)

Zero-import, zero-axiom Lean 4 leaf (`<= 250` active lines). Formalizes Valiant's (1979)
`|V| - 1` cofactor determinant representation of acyclic s-t path sums (complementing Mahajan-Vinay
1997 for the reverse clow-sequence determinant simulation) over any commutative ring `CRing α`,
proving `pathSum R w t = det R t (abpMat R w)` and `pathSum_seq_eq_det_seq`.
-/
namespace AbpDet

structure CRing (α : Type) where
  (add mul : α → α → α) (neg : α → α) (zero one : α)
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  neg_mul : ∀ a b, mul (neg a) b = neg (mul a b)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_neg : ∀ a, neg (neg a) = a

variable {α : Type} (R : CRing α)

theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) {x y : α} :
    (if p then x else y) = (if q then x else y) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

theorem neg_one_mul_neg_one : R.mul (R.neg R.one) (R.neg R.one) = R.one := by
  rw [R.neg_mul, R.one_mul, R.neg_neg]

def sumBelow (f : Nat → α) : Nat → α
  | 0 => R.zero
  | n+1 => R.add (f 0) (sumBelow (fun i => f (i+1)) n)

theorem sumBelow_congr (f g : Nat → α) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumBelow R f n = sumBelow R g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    show R.add (f 0) (sumBelow R (fun i => f (i+1)) n) = R.add (g 0) (sumBelow R (fun i => g (i+1)) n)
    rw [h 0 (Nat.zero_lt_succ n), ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => h (i+1) (Nat.succ_lt_succ hi))]

theorem sumBelow_zero (f : Nat → α) (n : Nat) (h : ∀ i, i < n → f i = R.zero) :
    sumBelow R f n = R.zero := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    show R.add (f 0) (sumBelow R (fun i => f (i+1)) n) = R.zero
    rw [h 0 (Nat.zero_lt_succ n), ih (fun i => f (i+1)) (fun i hi => h (i+1) (Nat.succ_lt_succ hi)), R.zero_add]

def pf (w : Nat → Nat → α) (t : Nat) : Nat → Nat → α
  | 0, i => if i = t then R.one else R.zero
  | fuel+1, i => if i = t then R.one else sumBelow R (fun j => R.mul (w i (i+j+1)) (pf w t fuel (i+j+1))) (t - i)

def pathSum (w : Nat → Nat → α) (t : Nat) : α := pf R w t t 0

theorem pf_self (w : Nat → Nat → α) (t fuel : Nat) : pf R w t fuel t = R.one := by
  cases fuel <;> exact ite_eq_left rfl

def sign : Nat → α | 0 => R.one | n+1 => R.neg (sign n)

def minor (M : Nat → Nat → α) (i : Nat) : Nat → Nat → α :=
  fun r c => M (if r < i then r else r+1) (c+1)

def det : Nat → (Nat → Nat → α) → α
  | 0, _ => R.one
  | n+1, M => sumBelow R (fun i => R.mul (R.mul (sign R i) (M i 0)) (det n (minor M i))) (n+1)

def abpMat (w : Nat → Nat → α) : Nat → Nat → α :=
  fun r c => R.add (if r < c+1 then w r (c+1) else R.zero) (if r = c+1 then R.neg R.one else R.zero)

def shift (w : Nat → Nat → α) : Nat → Nat → α := fun i j => w (i+1) (j+1)

def skip1 : Nat → Nat | 0 => 0 | k+1 => k+1+1

def del1 (w : Nat → Nat → α) : Nat → Nat → α := fun i j => w (skip1 i) (skip1 j)

theorem abpMat_entry_cases (w : Nat → Nat → α) (r c : Nat) :
    abpMat R w r c = w r (c+1) ∨ abpMat R w r c = R.neg R.one ∨ abpMat R w r c = R.zero := by
  have e : abpMat R w r c = R.add (if r < c+1 then w r (c+1) else R.zero) (if r = c+1 then R.neg R.one else R.zero) := rfl
  rw [e]
  by_cases h1 : r < c+1
  · rw [ite_eq_left h1, ite_eq_right (Nat.ne_of_lt h1), R.add_zero]; exact Or.inl rfl
  · rw [ite_eq_right h1]
    by_cases h2 : r = c+1
    · rw [ite_eq_left h2, R.zero_add]; exact Or.inr (Or.inl rfl)
    · rw [ite_eq_right h2, R.zero_add]; exact Or.inr (Or.inr rfl)

theorem det_congr (n : Nat) (M M' : Nat → Nat → α) (h : ∀ r c, r < n → c < n → M r c = M' r c) :
    det R n M = det R n M' := by
  induction n generalizing M M' with
  | zero => rfl
  | succ n ih =>
    apply sumBelow_congr; intro i hi
    have hm : det R n (minor M i) = det R n (minor M' i) := by
      apply ih; intro r c hr hc; apply h
      · by_cases hri : r < i
        · rw [ite_eq_left hri]; exact Nat.lt_succ_of_lt hr
        · rw [ite_eq_right hri]; exact Nat.succ_lt_succ hr
      · exact Nat.succ_lt_succ hc
    rw [h i 0 hi (Nat.zero_lt_succ n), hm]

theorem minor_abpMat_zero (w : Nat → Nat → α) (r c : Nat) :
    minor (abpMat R w) 0 r c = abpMat R (shift w) r c := by
  show abpMat R w (if r < 0 then r else r+1) (c+1) = abpMat R (shift w) r c
  rw [ite_eq_right (Nat.not_lt_zero r)]
  show R.add (if r+1 < c+1+1 then w (r+1) (c+1+1) else R.zero) (if r+1 = c+1+1 then R.neg R.one else R.zero) =
    R.add (if r < c+1 then w (r+1) (c+1+1) else R.zero) (if r = c+1 then R.neg R.one else R.zero)
  rw [ite_iff ⟨Nat.lt_of_succ_lt_succ, Nat.succ_lt_succ⟩, ite_iff ⟨Nat.succ.inj, congrArg (· + 1)⟩]

theorem minor_abpMat_one (w : Nat → Nat → α) (r c : Nat) :
    minor (abpMat R w) 1 r c = abpMat R (del1 w) r c := by
  show abpMat R w (if r < 1 then r else r+1) (c+1) = abpMat R (del1 w) r c
  cases r with
  | zero =>
    rw [ite_eq_left (Nat.zero_lt_succ 0)]
    show R.add (if 0 < c+1+1 then w 0 (c+1+1) else R.zero) (if 0 = c+1+1 then R.neg R.one else R.zero) =
      R.add (if 0 < c+1 then w 0 (c+1+1) else R.zero) (if 0 = c+1 then R.neg R.one else R.zero)
    rw [ite_eq_left (Nat.zero_lt_succ _), ite_eq_left (Nat.zero_lt_succ _),
      ite_eq_right (fun h => Nat.noConfusion h), ite_eq_right (fun h => Nat.noConfusion h)]
  | succ k =>
    rw [ite_eq_right (Nat.lt_irrefl (k+1) ∘ fun h => Nat.lt_of_lt_of_le h (Nat.succ_le_succ (Nat.zero_le k)))]
    show R.add (if k+1+1 < c+1+1 then w (k+1+1) (c+1+1) else R.zero) (if k+1+1 = c+1+1 then R.neg R.one else R.zero) =
      R.add (if k+1 < c+1 then w (k+1+1) (c+1+1) else R.zero) (if k+1 = c+1 then R.neg R.one else R.zero)
    rw [ite_iff ⟨Nat.lt_of_succ_lt_succ, Nat.succ_lt_succ⟩, ite_iff ⟨Nat.succ.inj, congrArg (· + 1)⟩]

theorem pf_shift (w : Nat → Nat → α) (s fuel i : Nat) :
    pf R w (s+1) fuel (i+1) = pf R (shift w) s fuel i := by
  induction fuel generalizing i with
  | zero => exact ite_iff ⟨Nat.succ.inj, congrArg (· + 1)⟩
  | succ fuel ih =>
    show (if i+1 = s+1 then R.one else sumBelow R (fun j => R.mul (w (i+1) (i+1+j+1)) (pf R w (s+1) fuel (i+1+j+1))) (s+1-(i+1))) =
      (if i = s then R.one else sumBelow R (fun j => R.mul (w (i+1) (i+j+1+1)) (pf R (shift w) s fuel (i+j+1))) (s-i))
    rw [ite_iff ⟨Nat.succ.inj, congrArg (· + 1)⟩, Nat.succ_sub_succ_eq_sub]
    by_cases h : i = s
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]; apply sumBelow_congr; intro j _
      show R.mul (w (i+1) (i+1+j+1)) (pf R w (s+1) fuel (i+1+j+1)) = R.mul (w (i+1) (i+j+1+1)) (pf R (shift w) s fuel (i+j+1))
      rw [← ih (i+j+1), Nat.add_right_comm i 1 j]

theorem pf_del1 (w : Nat → Nat → α) (s fuel i : Nat) :
    pf R w (s+1+1) fuel (i+1+1) = pf R (del1 w) (s+1) fuel (i+1) := by
  induction fuel generalizing i with
  | zero => exact ite_iff ⟨Nat.succ.inj, congrArg (· + 1)⟩
  | succ fuel ih =>
    show (if i+1+1 = s+1+1 then R.one else sumBelow R (fun j => R.mul (w (i+1+1) (i+1+1+j+1)) (pf R w (s+1+1) fuel (i+1+1+j+1))) (s+1+1-(i+1+1))) =
      (if i+1 = s+1 then R.one else sumBelow R (fun j => R.mul (w (i+1+1) (i+1+j+1+1)) (pf R (del1 w) (s+1) fuel (i+1+j+1))) (s+1-(i+1)))
    rw [ite_iff ⟨Nat.succ.inj, congrArg (· + 1)⟩, Nat.succ_sub_succ_eq_sub]
    by_cases h : i+1 = s+1
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]; apply sumBelow_congr; intro j _
      show R.mul (w (i+1+1) (i+1+1+j+1)) (pf R w (s+1+1) fuel (i+1+1+j+1)) = R.mul (w (i+1+1) (i+1+j+1+1)) (pf R (del1 w) (s+1) fuel (i+1+j+1))
      rw [Nat.add_right_comm i 1 j, ← ih (i+j+1), Nat.add_right_comm (i+1) 1 j, Nat.add_right_comm i 1 j]

theorem pf_rec (w : Nat → Nat → α) (s fuel : Nat) :
    pf R w (s+1+1) (fuel+1) 0 = R.add (R.mul (w 0 1) (pf R (shift w) (s+1) fuel 0)) (pf R (del1 w) (s+1) (fuel+1) 0) := by
  show (if 0 = s+1+1 then R.one else sumBelow R (fun j => R.mul (w 0 (0+j+1)) (pf R w (s+1+1) fuel (0+j+1))) (s+1+1-0)) =
    R.add (R.mul (w 0 1) (pf R (shift w) (s+1) fuel 0)) (if 0 = s+1 then R.one else sumBelow R (fun j => R.mul (w 0 (0+j+1+1)) (pf R (del1 w) (s+1) fuel (0+j+1))) (s+1-0))
  rw [ite_eq_right (fun h => Nat.noConfusion h), ite_eq_right (fun h => Nat.noConfusion h)]
  have e1 : R.mul (w 0 (0+0+1)) (pf R w (s+1+1) fuel (0+0+1)) = R.mul (w 0 1) (pf R (shift w) (s+1) fuel 0) := by
    rw [← pf_shift R w (s+1) fuel 0]
  have e2 : sumBelow R (fun j => R.mul (w 0 (0+(j+1)+1)) (pf R w (s+1+1) fuel (0+(j+1)+1))) (s+1) =
      sumBelow R (fun j => R.mul (w 0 (0+j+1+1)) (pf R (del1 w) (s+1) fuel (0+j+1))) (s+1) := by
    apply sumBelow_congr; intro j _
    show R.mul (w 0 (0+(j+1)+1)) (pf R w (s+1+1) fuel (0+(j+1)+1)) = R.mul (w 0 (0+j+1+1)) (pf R (del1 w) (s+1) fuel (0+j+1))
    rw [Nat.zero_add, Nat.zero_add, pf_del1 R w s fuel j]
  exact congr (congrArg R.add e1) e2

theorem abpMat_zero_zero (w : Nat → Nat → α) : abpMat R w 0 0 = w 0 1 := by
  show R.add (if 0 < 0+1 then w 0 (0+1) else R.zero) (if 0 = 0+1 then R.neg R.one else R.zero) = w 0 1
  rw [ite_eq_left (Nat.zero_lt_succ 0), ite_eq_right (fun h => Nat.noConfusion h), R.add_zero]

theorem det_abpMat_rec (w : Nat → Nat → α) (s : Nat) :
    det R (s+1+1) (abpMat R w) = R.add (R.mul (w 0 1) (det R (s+1) (abpMat R (shift w)))) (det R (s+1) (abpMat R (del1 w))) := by
  have h10 : abpMat R w 1 0 = R.neg R.one := by
    show R.add (if 1 < 0+1 then w 1 (0+1) else R.zero) (if 1 = 0+1 then R.neg R.one else R.zero) = R.neg R.one
    rw [ite_eq_right (Nat.lt_irrefl 1), ite_eq_left rfl, R.zero_add]
  have hi0 : ∀ i, abpMat R w (i+1+1) 0 = R.zero := fun i => by
    show R.add (if i+1+1 < 0+1 then w (i+1+1) (0+1) else R.zero) (if i+1+1 = 0+1 then R.neg R.one else R.zero) = R.zero
    rw [ite_eq_right (fun h => Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h)), ite_eq_right (fun h => Nat.noConfusion (Nat.succ.inj h)), R.add_zero]
  have hD0 : det R (s+1) (minor (abpMat R w) 0) = det R (s+1) (abpMat R (shift w)) := det_congr R (s+1) _ _ (fun r c _ _ => minor_abpMat_zero R w r c)
  have hD1 : det R (s+1) (minor (abpMat R w) 1) = det R (s+1) (abpMat R (del1 w)) := det_congr R (s+1) _ _ (fun r c _ _ => minor_abpMat_one R w r c)
  have htail : sumBelow R (fun i => R.mul (R.mul (sign R (i+1+1)) (abpMat R w (i+1+1) 0)) (det R (s+1) (minor (abpMat R w) (i+1+1)))) s = R.zero := by
    apply sumBelow_zero; intro i _; show R.mul (R.mul (sign R (i+1+1)) (abpMat R w (i+1+1) 0)) (det R (s+1) (minor (abpMat R w) (i+1+1))) = R.zero
    rw [hi0 i, R.mul_zero, R.zero_mul]
  show R.add (R.mul (R.mul (sign R 0) (abpMat R w 0 0)) (det R (s+1) (minor (abpMat R w) 0)))
    (R.add (R.mul (R.mul (sign R 1) (abpMat R w 1 0)) (det R (s+1) (minor (abpMat R w) 1)))
      (sumBelow R (fun i => R.mul (R.mul (sign R (i+1+1)) (abpMat R w (i+1+1) 0)) (det R (s+1) (minor (abpMat R w) (i+1+1)))) s)) = _
  rw [abpMat_zero_zero, h10, hD0, hD1, htail]
  show R.add (R.mul (R.mul R.one (w 0 1)) (det R (s+1) (abpMat R (shift w)))) (R.add (R.mul (R.mul (R.neg R.one) (R.neg R.one)) (det R (s+1) (abpMat R (del1 w)))) R.zero) = _
  rw [R.one_mul, neg_one_mul_neg_one R, R.one_mul, R.add_zero]

theorem pf_eq_det (t : Nat) : ∀ (w : Nat → Nat → α) (fuel : Nat), t ≤ fuel → pf R w t fuel 0 = det R t (abpMat R w) := by
  induction t with
  | zero => intro w fuel _; cases fuel <;> exact ite_eq_left rfl
  | succ t ih =>
    intro w fuel hfuel; cases fuel with
    | zero => exact absurd hfuel (Nat.not_succ_le_zero t)
    | succ f =>
      cases t with
      | zero =>
        show (if 0 = 1 then R.one else sumBelow R (fun j => R.mul (w 0 (0+j+1)) (pf R w 1 f (0+j+1))) (1-0)) =
          sumBelow R (fun i => R.mul (R.mul (sign R i) (abpMat R w i 0)) (det R 0 (minor (abpMat R w) i))) 1
        rw [ite_eq_right (fun h => Nat.noConfusion h)]
        show R.add (R.mul (w 0 (0+0+1)) (pf R w 1 f (0+0+1))) R.zero = R.add (R.mul (R.mul R.one (abpMat R w 0 0)) R.one) R.zero
        rw [abpMat_zero_zero, R.one_mul, R.mul_one, R.add_zero, R.add_zero]
        exact congrArg (R.mul (w 0 1)) (pf_self R w 1 f) |>.trans (R.mul_one _)
      | succ s =>
        rw [pf_rec R w s f, det_abpMat_rec R w s, ih (shift w) f (Nat.le_of_succ_le_succ hfuel),
          ih (del1 w) (f+1) (Nat.le_succ_of_le (Nat.le_of_succ_le_succ hfuel))]

theorem pathSum_eq_det (w : Nat → Nat → α) (t : Nat) : pathSum R w t = det R t (abpMat R w) :=
  pf_eq_det R t w t (Nat.le_refl t)

theorem pathSum_seq_eq_det_seq (w : Nat → Nat → Nat → α) (t : Nat) : ∀ j, pathSum R (w j) t = det R t (abpMat R (w j)) :=
  fun j => pathSum_eq_det R (w j) t

def boolRing : CRing Bool where
  add := xor; mul := and; neg := id; zero := false; one := true
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_neg := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  zero_mul := fun a => by cases a <;> rfl
  mul_zero := fun a => by cases a <;> rfl
  mul_add := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_mul := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  neg_mul := fun a b => by cases a <;> cases b <;> rfl
  mul_neg := fun a b => by cases a <;> cases b <;> rfl
  neg_neg := fun a => by cases a <;> rfl

theorem boolRing_nonvacuous : pathSum boolRing (fun i j => decide (i < j)) 2 = false := rfl

end AbpDet
