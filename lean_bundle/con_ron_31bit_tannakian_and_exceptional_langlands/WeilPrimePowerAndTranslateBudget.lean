/-
  Track 1 Core B: Prime-Power Orbit Budget & Compact-Translate `O(X)` Weight Bound.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes the two remaining discrete steps of `Orbits/WeilInequality.lean`:
    (a) Injective prime-power orbit assignment (`eq_of_powers`) + period halving
        (`j ≥ 2` and `j * pos_p ≤ L` implies `2 * pos_p ≤ L` and `pos_p ≤ ⌊L / 2⌋`),
        isolating prime squares and higher powers into the `2 C · X^{1/2}` remainder.
    (b) Finite compact-support translate covering: corrected bump evaluations
        `f(val) - err ≥ f₁ / 4 > 0` force participating weight `f₁ * W ≤ 4 * U`
        (`W ≤ 4 * U / f₁`), subadditive over any finite cover, absorbing `O(X^{-1/2})`
        per-orbit losses into `(C + D * C) * √X`.
-/

namespace OvernightDualTrack.WeilPrimePowerAndTranslateBudget

structure OrdRing (R : Type) where
  (zero one : R)
  (add sub mul : R → R → R)
  le : R → R → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  mul_le_mul_left : ∀ {c a b}, le zero c → le a b → le (mul c a) (mul c b)
  mul_le_mul_right : ∀ {c a b}, le zero c → le a b → le (mul a c) (mul b c)
  le_of_add_right : ∀ {a b c}, le (add a c) (add b c) → le a b
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  mul_zero : ∀ a, mul a zero = zero
  mul_one : ∀ a, mul a one = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  sub_add_cancel : ∀ a b, add (sub a b) b = a

def Mem {α : Type} (x : α) : List α → Prop | [] => False | h :: t => x = h ∨ Mem x t
inductive Nodup {α : Type} : List α → Prop where
  | nil : Nodup [] | cons {a : α} {t : List α} : (Mem a t → False) → Nodup t → Nodup (a :: t)
def listLen {α : Type} : List α → Nat | [] => 0 | _ :: t => listLen t + 1
def listMap {α β : Type} (f : α → β) : List α → List β | [] => [] | a :: t => f a :: listMap f t
def filterBool {α : Type} (p : α → Bool) : List α → List α
  | [] => [] | a :: t => match p a with | true => a :: filterBool p t | false => filterBool p t
def natMul {R : Type} (O : OrdRing R) : Nat → R → R | 0, _ => O.zero | n + 1, x => O.add (natMul O n x) x
def sumList {R I : Type} (O : OrdRing R) (g : I → R) : List I → R | [] => O.zero | i :: t => O.add (g i) (sumList O g t)
def floorHalf : Nat → Nat | 0 => 0 | 1 => 0 | n + 2 => floorHalf n + 1

private theorem listLen_map {α β : Type} (f : α → β) : ∀ l : List α, listLen (listMap f l) = listLen l
  | [] => rfl | _ :: t => congrArg Nat.succ (listLen_map f t)

private theorem mem_map_inv {α β : Type} (f : α → β) :
    ∀ {l : List α} {b : β}, Mem b (listMap f l) → ∃ a, Mem a l ∧ f a = b
  | [], _, h => False.elim h | a :: _, _, Or.inl h => ⟨a, Or.inl rfl, h.symm⟩
  | _ :: _, _, Or.inr h => match mem_map_inv f h with | ⟨x, hx, he⟩ => ⟨x, Or.inr hx, he⟩

private theorem nodup_map {α β : Type} (f : α → β) (hInj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, Nodup l → Nodup (listMap f l)
  | [], Nodup.nil => Nodup.nil
  | a :: _, Nodup.cons hNot hNd =>
    Nodup.cons (fun hm => match mem_map_inv f hm with | ⟨x, hx, hEq⟩ => hNot (hInj x a hEq ▸ hx)) (nodup_map f hInj hNd)

private theorem natAdd_le_l {a b : Nat} (hab : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
  | 0 => hab | c + 1 => Nat.succ_le_succ (natAdd_le_l hab c)

private theorem natAdd_le_add {a b : Nat} (hab : a ≤ b) : ∀ {c d : Nat}, c ≤ d → a + c ≤ b + d
  | c, _, Nat.le.refl => natAdd_le_l hab c
  | _, _, Nat.le.step hcd => Nat.le.step (natAdd_le_add hab hcd)

private theorem natMul_le_l {a b : Nat} (hab : a ≤ b) : ∀ c, a * c ≤ b * c
  | 0 => Nat.le.refl | c + 1 => natAdd_le_add (natMul_le_l hab c) hab

private theorem natDouble_le_floorHalf : ∀ (pos L : Nat), 2 * pos ≤ L → pos ≤ floorHalf L
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, 1, h => False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
  | p + 1, L' + 2, h => Nat.succ_le_succ (natDouble_le_floorHalf p L' (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

private theorem natMul_mono_n {R : Type} (O : OrdRing R) {x : R} (hx : O.le O.zero x) :
    ∀ {j k : Nat}, j ≤ k → O.le (natMul O j x) (natMul O k x)
  | _, _, Nat.le.refl => O.le_refl _
  | _, k + 1, Nat.le.step h => O.le_trans (natMul_mono_n O hx h) (by
      have := O.add_le_add (O.le_refl (natMul O k x)) hx; rw [O.add_zero] at this; exact this)

private theorem natMul_add {R : Type} (O : OrdRing R) (n : Nat) (a b : R) :
    natMul O n (O.add a b) = O.add (natMul O n a) (natMul O n b) := by
  induction n with
  | zero => exact (O.add_zero O.zero).symm
  | succ n ih =>
    change O.add (natMul O n (O.add a b)) (O.add a b) = O.add (O.add (natMul O n a) a) (O.add (natMul O n b) b)
    rw [ih, O.add_assoc, O.add_assoc]; refine congrArg (O.add (natMul O n a)) ?_
    rw [← O.add_assoc (natMul O n b) a b, O.add_comm (natMul O n b) a, O.add_assoc]

private theorem natMul_two_eq {R : Type} (O : OrdRing R) (x : R) : natMul O 2 x = O.add x x := by
  change O.add (O.add O.zero x) x = O.add x x; rw [O.zero_add]

private theorem natMul_four_eq {R : Type} (O : OrdRing R) (x : R) :
    natMul O 4 x = O.add (O.add x x) (O.add x x) := by
  change O.add (O.add (O.add (O.add O.zero x) x) x) x = _; rw [O.zero_add, O.add_assoc]

structure PrimeOrbitSystem (R Z P Γ : Type) (O : OrdRing R) where
  pow : Z → Nat → Z
  pow_right_comm : ∀ z k l, pow (pow z k) l = pow (pow z l) k
  cls : P → Z
  orb : Γ → Z
  pos : Z → R
  pos_pow : ∀ z k, pos (pow z k) = natMul O k (pos z)
  pos_cls_ne_zero : ∀ p, pos (cls p) ≠ O.zero
  pos_orb_nonneg : ∀ g, O.le O.zero (pos (orb g))
  independent : ∀ p q k l, 1 ≤ k → pow (cls p) k = pow (cls q) l → p = q

theorem eq_of_powers {R Z P Γ : Type} {O : OrdRing R} (S : PrimeOrbitSystem R Z P Γ O)
    {p q : P} {z : Z} {k l : Nat} (hl : 1 ≤ l)
    (hp : S.cls p = S.pow z k) (hq : S.cls q = S.pow z l) : p = q := by
  apply S.independent p q l k hl; rw [hp, hq, S.pow_right_comm]

theorem prime_power_orbit_injective {R Z P Γ : Type} {O : OrdRing R}
    (S : PrimeOrbitSystem R Z P Γ O) (γ : P → Γ) (k : P → Nat)
    (hPow : ∀ p, S.cls p = S.pow (S.orb (γ p)) (k p)) (hPos : ∀ p, 1 ≤ k p) :
    (∀ p q, γ p = γ q → p = q) ∧
    (∀ ps : List P, Nodup ps → Nodup (listMap γ ps) ∧ listLen (listMap γ ps) = listLen ps) := by
  have hInj : ∀ p q, γ p = γ q → p = q := fun p q hEq => by
    have hq := hPow q; rw [← hEq] at hq; exact eq_of_powers S (hPos q) (hPow p) hq
  exact ⟨hInj, fun ps hNd => ⟨nodup_map γ hInj hNd, listLen_map γ ps⟩⟩

theorem period_halving_ord {R : Type} (O : OrdRing R) {j : Nat} {x L : R}
    (hj : 2 ≤ j) (hx : O.le O.zero x) (hLe : O.le (natMul O j x) L) : O.le (natMul O 2 x) L :=
  O.le_trans (natMul_mono_n O hx hj) hLe

theorem period_halving_nat {j pos_p L : Nat} (hj : 2 ≤ j) (hLe : j * pos_p ≤ L) :
    2 * pos_p ≤ L ∧ pos_p ≤ floorHalf L := by
  have h2 : 2 * pos_p ≤ L := Nat.le_trans (natMul_le_l hj pos_p) hLe
  exact ⟨h2, natDouble_le_floorHalf pos_p L h2⟩

theorem floorHalf_exact_spec : ∀ L : Nat, 2 * floorHalf L ≤ L ∧ L ≤ 2 * floorHalf L + 1
  | 0 => ⟨Nat.le.refl, Nat.le.step Nat.le.refl⟩
  | 1 => ⟨Nat.zero_le _, Nat.le.refl⟩
  | n + 2 => match floorHalf_exact_spec n with
    | ⟨hLo, hHi⟩ => ⟨Nat.succ_le_succ (Nat.succ_le_succ hLo), Nat.succ_le_succ (Nat.succ_le_succ hHi)⟩

theorem prime_power_sparse_sqrt_budget {R Z P Γ : Type} {O : OrdRing R}
    (S : PrimeOrbitSystem R Z P Γ O) (γ : P → Γ) (k : P → Nat) (L halfL boundHalf : R)
    (hHalf : natMul O 2 halfL = L)
    (hHalfCancel : ∀ a b, O.le (natMul O 2 a) (natMul O 2 b) → O.le a b)
    (hPow : ∀ p, S.cls p = S.pow (S.orb (γ p)) (k p)) (hTwo : ∀ p, 2 ≤ k p)
    (hCardHalf : ∀ gs : List Γ, Nodup gs →
      (∀ g, Mem g gs → O.le (S.pos (S.orb g)) halfL) → O.le (natMul O (listLen gs) halfL) boundHalf)
    (ps : List P) (hNd : Nodup ps) (hBound : ∀ p, Mem p ps → O.le (S.pos (S.cls p)) L) :
    O.le (natMul O (listLen ps) L) (natMul O 2 boundHalf) := by
  have hMap := (prime_power_orbit_injective S γ k hPow (fun p => Nat.le_trans (Nat.le.step Nat.le.refl) (hTwo p))).2 ps hNd
  have hC := hCardHalf (listMap γ ps) hMap.1 fun g hg =>
    match mem_map_inv γ hg with
    | ⟨p, hp, hEq⟩ => by
      rw [← hEq]
      have h2 := period_halving_ord O (hTwo p) (S.pos_orb_nonneg (γ p)) (by rw [← S.pos_pow, ← hPow p]; exact hBound p hp)
      rw [← hHalf] at h2; exact hHalfCancel _ _ h2
  rw [hMap.2] at hC
  rw [← hHalf, natMul_two_eq O halfL, natMul_add O (listLen ps) halfL halfL, natMul_two_eq O boundHalf]
  exact O.add_le_add hC hC

theorem prime_exponent_trichotomy {R Z P Γ : Type} {O : OrdRing R}
    (S : PrimeOrbitSystem R Z P Γ O) (p : P) (z : Z) (k : Nat) (hEq : S.cls p = S.pow z k) :
    k = 1 ∨ 2 ≤ k := by
  cases k with
  | zero => exact False.elim (S.pos_cls_ne_zero p (by rw [hEq, S.pos_pow]; rfl))
  | succ k' => cases k' with
    | zero => exact Or.inl rfl | succ m => exact Or.inr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)))

private theorem sumList_mono {R I : Type} (O : OrdRing R) {f g : I → R} :
    ∀ {s : List I}, (∀ x, Mem x s → O.le (f x) (g x)) → O.le (sumList O f s) (sumList O g s)
  | [], _ => O.le_refl O.zero
  | a :: _, h => O.add_le_add (h a (Or.inl rfl)) (sumList_mono O (fun x hx => h x (Or.inr hx)))

private theorem sumList_mul_left {R I : Type} (O : OrdRing R) (c : R) (f : I → R) :
    ∀ s : List I, O.mul c (sumList O f s) = sumList O (fun x => O.mul c (f x)) s
  | [] => O.mul_zero c
  | a :: t => by
    change O.mul c (O.add (f a) (sumList O f t)) = O.add (O.mul c (f a)) (sumList O (fun x => O.mul c (f x)) t)
    rw [O.mul_add, sumList_mul_left O c f t]

private theorem sumList_filter_split {R I : Type} (O : OrdRing R) (p : I → Bool) (f : I → R) :
    ∀ s : List I, O.add (sumList O f (filterBool p s)) (sumList O f (filterBool (fun x => !p x) s)) = sumList O f s
  | [] => O.add_zero O.zero
  | a :: t => by
    have ih := sumList_filter_split O p f t
    cases hp : p a with
    | true =>
      have h1 : filterBool p (a :: t) = a :: filterBool p t := by change (match p a with | true => _ | false => _) = _; rw [hp]
      have h2 : filterBool (fun x => !p x) (a :: t) = filterBool (fun x => !p x) t := by change (match !p a with | true => _ | false => _) = _; rw [hp]; rfl
      rw [h1, h2]; change O.add (O.add (f a) _) _ = _; rw [O.add_assoc, ih]; rfl
    | false =>
      have h1 : filterBool p (a :: t) = filterBool p t := by change (match p a with | true => _ | false => _) = _; rw [hp]
      have h2 : filterBool (fun x => !p x) (a :: t) = a :: filterBool (fun x => !p x) t := by change (match !p a with | true => _ | false => _) = _; rw [hp]; rfl
      rw [h1, h2]; change O.add _ (O.add (f a) _) = _; rw [← O.add_assoc, O.add_comm (sumList O f (filterBool p t)) (f a), O.add_assoc, ih]; rfl

private theorem mem_filterBool {α : Type} (p : α → Bool) :
    ∀ {s : List α} {x : α}, Mem x (filterBool p s) → Mem x s ∧ p x = true
  | [], _, h => False.elim h
  | a :: t, x, h => by
    change Mem x (match p a with | true => a :: filterBool p t | false => filterBool p t) at h
    cases hp : p a with
    | true => rw [hp] at h; cases h with | inl hEq => rw [hEq]; exact ⟨Or.inl rfl, hp⟩ | inr hIn => exact ⟨Or.inr (mem_filterBool p hIn).1, (mem_filterBool p hIn).2⟩
    | false => rw [hp] at h; exact ⟨Or.inr (mem_filterBool p h).1, (mem_filterBool p h).2⟩

theorem corrected_bump_quarter_lower_bound {R : Type} (O : OrdRing R) {f₁ f_val err : R}
    (hHalf : O.le f₁ (natMul O 2 f_val)) (hErr : O.le (natMul O 4 err) f₁) :
    O.le f₁ (natMul O 4 (O.sub f_val err)) := by
  refine O.le_of_add_right (c := natMul O 4 err) ?_
  rw [← natMul_add O 4, O.sub_add_cancel, natMul_four_eq O f_val, ← natMul_two_eq O f_val]
  exact O.add_le_add hHalf (O.le_trans hErr hHalf)

theorem single_translate_weight_bound {R Γ : Type} (O : OrdRing R)
    (w f_val : Γ → R) (f₁ err U : R) (s : List Γ)
    (hW : ∀ γ, Mem γ s → O.le O.zero (w γ))
    (hBump : ∀ γ, Mem γ s → O.le f₁ (natMul O 4 (O.sub (f_val γ) err)))
    (hCross : O.le (sumList O (fun γ => O.mul (w γ) (O.sub (f_val γ) err)) s) U) :
    O.le (O.mul f₁ (sumList O w s)) (natMul O 4 U) := by
  have hFourMul : ∀ a b, O.mul a (natMul O 4 b) = natMul O 4 (O.mul a b) := fun a b => by
    rw [natMul_four_eq, natMul_four_eq, O.mul_add, O.mul_add]
  have hSumFour : ∀ t : List Γ, sumList O (fun γ => natMul O 4 (O.mul (w γ) (O.sub (f_val γ) err))) t =
      natMul O 4 (sumList O (fun γ => O.mul (w γ) (O.sub (f_val γ) err)) t) := fun t => by
    induction t with
    | nil => change O.zero = natMul O 4 O.zero; rw [natMul_four_eq, O.add_zero, O.add_zero]
    | cons _ _ ih => change O.add _ _ = natMul O 4 (O.add _ _); rw [ih, natMul_add O 4]
  have hTerm := sumList_mono O (s := s) (f := fun γ => O.mul f₁ (w γ))
    (g := fun γ => natMul O 4 (O.mul (w γ) (O.sub (f_val γ) err))) fun γ hγ => by
      rw [O.mul_comm f₁ (w γ), ← hFourMul]; exact O.mul_le_mul_left (hW γ hγ) (hBump γ hγ)
  rw [← sumList_mul_left O f₁ w s, hSumFour s] at hTerm
  refine O.le_trans hTerm ?_
  rw [natMul_four_eq, natMul_four_eq]; exact O.add_le_add (O.add_le_add hCross hCross) (O.add_le_add hCross hCross)

theorem weight_bound_div_form {R : Type} (O : OrdRing R) {f₁ inv_f1 W U : R}
    (hInvNonneg : O.le O.zero inv_f1) (hInv : O.mul inv_f1 f₁ = O.one)
    (hBound : O.le (O.mul f₁ W) (natMul O 4 U)) : O.le W (O.mul (natMul O 4 U) inv_f1) := by
  have h1 := O.mul_le_mul_left hInvNonneg hBound
  rw [← O.mul_assoc, hInv, O.mul_comm O.one W, O.mul_one, O.mul_comm inv_f1 _] at h1; exact h1

private theorem nodup_filterBool {α : Type} (p : α → Bool) :
    ∀ {s : List α}, Nodup s → Nodup (filterBool p s)
  | [], Nodup.nil => Nodup.nil
  | a :: t, Nodup.cons hNot hNd => by
    change Nodup (match p a with | true => a :: filterBool p t | false => filterBool p t)
    cases p a with
    | true => exact Nodup.cons (fun hm => hNot (mem_filterBool p hm).1) (nodup_filterBool p hNd)
    | false => exact nodup_filterBool p hNd

theorem compact_translate_cover_weight_bound {R A Γ : Type} (O : OrdRing R)
    (w : Γ → R) (f₁ : R) (U : A → R) (hits : A → Γ → Bool) :
    ∀ (translates : List A) (s : List Γ), Nodup s →
      (∀ γ, Mem γ s → ∃ a, Mem a translates ∧ hits a γ = true) →
      (∀ a, Mem a translates → ∀ t : List Γ, Nodup t →
        (∀ γ, Mem γ t → hits a γ = true) → O.le (O.mul f₁ (sumList O w t)) (natMul O 4 (U a))) →
      O.le (O.mul f₁ (sumList O w s)) (natMul O 4 (sumList O U translates))
  | [], [], _, _, _ => by
    change O.le (O.mul f₁ O.zero) (natMul O 4 O.zero)
    rw [O.mul_zero, natMul_four_eq, O.add_zero, O.add_zero]; exact O.le_refl O.zero
  | [], γ :: _, _, hCov, _ => match hCov γ (Or.inl rfl) with | ⟨_, hA, _⟩ => False.elim hA
  | a :: rest, s, hNd, hCov, hEach => by
    have hHit := hEach a (Or.inl rfl) (filterBool (hits a) s) (nodup_filterBool (hits a) hNd)
      (fun γ hγ => (mem_filterBool (hits a) hγ).2)
    have hRemCov : ∀ γ, Mem γ (filterBool (fun x => !hits a x) s) → ∃ b, Mem b rest ∧ hits b γ = true := by
      intro γ hγ; have hInfo := mem_filterBool (fun x => !hits a x) hγ
      match hCov γ hInfo.1 with
      | ⟨b, Or.inl hEq, hb⟩ => rw [hEq] at hb; rw [hb] at hInfo; cases hInfo.2
      | ⟨b, Or.inr hRest, hb⟩ => exact ⟨b, hRest, hb⟩
    have hRem := compact_translate_cover_weight_bound O w f₁ U hits rest _
      (nodup_filterBool (fun x => !hits a x) hNd) hRemCov (fun b hb => hEach b (Or.inr hb))
    have hSum := O.add_le_add hHit hRem
    rw [← O.mul_add, sumList_filter_split O (hits a) w s, ← natMul_add O 4] at hSum; exact hSum

theorem weil_loss_absorption_sqrt_bound {R Γ : Type} (O : OrdRing R)
    (w f_val : Γ → R) (m C D X sqrtX err : R) (s : List Γ)
    (hErrNonneg : O.le O.zero err) (hSq : X = O.mul sqrtX sqrtX) (hErrEq : O.mul err sqrtX = C)
    (hWeight : O.le (sumList O w s) (O.mul D X))
    (hCross : O.le (sumList O (fun γ => O.mul (w γ) (O.sub (f_val γ) err)) s)
      (O.add (O.mul m X) (O.mul C sqrtX))) :
    O.le (sumList O (fun γ => O.mul (w γ) (f_val γ)) s)
      (O.add (O.mul m X) (O.mul (O.add C (O.mul D C)) sqrtX)) := by
  have hSplit : ∀ t : List Γ, O.add (sumList O (fun γ => O.mul (w γ) (O.sub (f_val γ) err)) t)
      (O.mul (sumList O w t) err) = sumList O (fun γ => O.mul (w γ) (f_val γ)) t := fun t => by
    induction t with
    | nil => change O.add O.zero (O.mul O.zero err) = O.zero; rw [O.mul_comm, O.mul_zero, O.zero_add]
    | cons a r ih =>
      change O.add (O.add (O.mul (w a) (O.sub (f_val a) err)) _) (O.mul (O.add (w a) (sumList O w r)) err) =
        O.add (O.mul (w a) (f_val a)) _
      rw [O.add_mul, O.add_assoc, ← O.add_assoc _ (O.mul (w a) err), O.add_comm _ (O.mul (w a) err),
        O.add_assoc, ih, ← O.add_assoc, ← O.mul_add, O.sub_add_cancel]
  have hLoss : O.le (O.mul (sumList O w s) err) (O.mul (O.mul D C) sqrtX) := by
    have h1 := O.mul_le_mul_right hErrNonneg hWeight
    rw [hSq, O.mul_assoc D (O.mul sqrtX sqrtX) err, O.mul_assoc sqrtX sqrtX err,
      O.mul_comm sqrtX err, hErrEq, O.mul_comm sqrtX C, ← O.mul_assoc D C sqrtX] at h1; exact h1
  have hTot := O.add_le_add hCross hLoss
  rw [hSplit s, O.add_assoc, ← O.add_mul] at hTot; exact hTot

end OvernightDualTrack.WeilPrimePowerAndTranslateBudget
