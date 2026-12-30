/-
  Track 1 Core A: Finite 4-Wire Planar Crossing Rank & `l_∞` Separation.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes the concrete finite algebraic core behind `PlanarCrossing/Defs.lean`:
    1. Flattening `Swap(x₀, x₁, x₂, x₃) = 1[x₀ = x₂ ∧ x₁ = x₃]` across `(x₀, x₁) | (x₂, x₃)`
       yields the exact `N² × N²` identity matrix on `Fin N × Fin N` (`allPairs N`, `Nodup`).
    2. Any planar square contraction (`IsPlanarSquare`) with side cut widths `W₁ = bc, W₂ = da`
       and diagonal widths `D₁ = ac, D₂ = bd` has planar flattening rank `≤ W₁ * W₂ * D₁ * D₂`,
       and factor rank is subadditive under sums and invariant under scaling.
    3. Division-free integral-domain nullspace elimination proves full rank `N²` of `Swap`
       and the quantitative `l_∞` separation `denom ≤ N² * err ≤ 2 * N² * err`
       (`err / denom ≥ 1 / N² ≥ 1 / (2 * N²)`) whenever total planar flattening rank `< N²`.
-/

namespace OvernightDualTrack.PlanarCrossingFourWireObstruction

structure IntDomain (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  ofNat : Nat → R
  abs : R → Nat
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  abs_zero : abs zero = 0
  abs_one : abs one = 1
  ofNat_one : ofNat 1 = one
  abs_ofNat : ∀ n, abs (ofNat n) = n
  abs_eq_zero : ∀ a, abs a = 0 → a = zero
  abs_add : ∀ a b, abs (add a b) ≤ abs a + abs b
  abs_mul : ∀ a b, abs (mul a b) = abs a * abs b

def sub {R : Type} (D : IntDomain R) (a b : R) : R := D.add a (D.neg b)
def natEq : Nat → Nat → Bool | 0, b => (match b with | 0 => true | _ + 1 => false) | a + 1, b => (match b with | 0 => false | b' + 1 => natEq a b')
def natLeB : Nat → Nat → Bool | 0, _ => true | a + 1, b => (match b with | 0 => false | b' + 1 => natLeB a b')
def Mem {α : Type} (x : α) : List α → Prop | [] => False | h :: t => x = h ∨ Mem x t
inductive Nodup {α : Type} : List α → Prop where | nil : Nodup [] | cons {a : α} {t : List α} : (Mem a t → False) → Nodup t → Nodup (a :: t)
def lLen {α : Type} : List α → Nat | [] => 0 | _ :: t => lLen t + 1
def lApp {α : Type} : List α → List α → List α | [], ys => ys | x :: xs, ys => x :: lApp xs ys
def lMap {α β : Type} (f : α → β) : List α → List β | [] => [] | x :: xs => f x :: lMap f xs
def prodL {α β : Type} : List α → List β → List (α × β) | [], _ => [] | a :: as, bs => lApp (lMap (fun b => (a, b)) bs) (prodL as bs)
def enumF : ∀ n : Nat, List (Fin n) | 0 => [] | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: lMap Fin.succ (enumF n)
def sumL {R α : Type} (D : IntDomain R) (f : α → R) : List α → R | [] => D.zero | x :: xs => D.add (f x) (sumL D f xs)
def sumN {α : Type} (f : α → Nat) : List α → Nat | [] => 0 | x :: xs => f x + sumN f xs
structure DecEq (α : Type) where
  beq : α → α → Bool
  beq_refl : ∀ x, beq x x = true
  beq_eq : ∀ {x y}, beq x y = true → x = y
def deltaEq {R α : Type} (D : IntDomain R) (E : DecEq α) (x y : α) : R := match E.beq x y with | true => D.one | false => D.zero

private theorem natEq_refl : ∀ n, natEq n n = true | 0 => rfl | n + 1 => natEq_refl n
private theorem natEq_true : ∀ {a b}, natEq a b = true → a = b | 0, 0, _ => rfl | 0, _ + 1, h => by cases h | _ + 1, 0, h => by cases h | _ + 1, _ + 1, h => congrArg Nat.succ (natEq_true h)
private theorem natLeB_true : ∀ {a b}, natLeB a b = true → a ≤ b | 0, _, _ => Nat.zero_le _ | _ + 1, 0, h => by cases h | _ + 1, _ + 1, h => Nat.succ_le_succ (natLeB_true h)
private theorem natLeB_false : ∀ {a b}, natLeB a b = false → b < a | 0, _, h => by cases h | _ + 1, 0, _ => Nat.zero_lt_succ _ | _ + 1, _ + 1, h => Nat.succ_lt_succ (natLeB_false h)
private theorem neg_eq {R : Type} (D : IntDomain R) {a b : R} (h : D.add a b = D.zero) : b = D.neg a := by
  have h1 := congrArg (D.add (D.neg a)) h; rw [← D.add_assoc, D.add_comm (D.neg a) a, D.add_neg, D.zero_add, D.add_zero] at h1; exact h1
private theorem neg_mul_l {R : Type} (D : IntDomain R) (a b : R) : D.mul (D.neg a) b = D.neg (D.mul a b) := neg_eq D (by rw [← D.add_mul, D.add_neg, D.zero_mul])
private theorem mul_neg_r {R : Type} (D : IntDomain R) (a b : R) : D.mul a (D.neg b) = D.neg (D.mul a b) := by rw [D.mul_comm, neg_mul_l, D.mul_comm]
private theorem natAdd_le_l {a b : Nat} (hab : a ≤ b) : ∀ c, a + c ≤ b + c | 0 => hab | c + 1 => Nat.succ_le_succ (natAdd_le_l hab c)
private theorem natAdd_le_add {a b : Nat} (hab : a ≤ b) : ∀ {c d : Nat}, c ≤ d → a + c ≤ b + d | c, _, Nat.le.refl => natAdd_le_l hab c | _, _, Nat.le.step h => Nat.le.step (natAdd_le_add hab h)
private theorem natAdd_le_cancel_r : ∀ {a b k : Nat}, a + k ≤ b + k → a ≤ b | _, _, 0, h => h | _, _, _ + 1, h => natAdd_le_cancel_r (Nat.le_of_succ_le_succ h)
private theorem natMul_add_r : ∀ a b c : Nat, a * (b + c) = a * b + a * c | _, _, 0 => rfl | a, b, c + 1 => by change a * (b + c) + a = a * b + (a * c + a); rw [natMul_add_r a b c, Nat.add_assoc]
private theorem natMul_assoc_z : ∀ a b c : Nat, (a * b) * c = a * (b * c) | _, _, 0 => rfl | a, b, c + 1 => by change (a * b) * c + a * b = a * (b * c + b); rw [natMul_assoc_z a b c, natMul_add_r]
private theorem natMul_le_l {a b : Nat} (hab : a ≤ b) : ∀ c, a * c ≤ b * c | 0 => Nat.le.refl | c + 1 => natAdd_le_add (natMul_le_l hab c) hab
private theorem natMul_cancel_pos {k : Nat} (hk : 1 ≤ k) : ∀ {a b : Nat}, a * k ≤ b * k → a ≤ b
  | 0, _, _ => Nat.zero_le _ | a + 1, 0, h => False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hk (Nat.le_trans (Nat.le_add_left k (k * a)) (by rw [Nat.mul_comm (a + 1), Nat.zero_mul] at h; exact h))))
  | a + 1, b + 1, h => Nat.succ_le_succ (natMul_cancel_pos hk (natAdd_le_cancel_r (k := k) (by have hs : ∀ x, (x + 1) * k = x * k + k := fun x => (by rw [Nat.mul_comm (x + 1) k, Nat.mul_comm x k]; rfl); rw [hs a, hs b] at h; exact h)))
private theorem lLen_app {α : Type} : ∀ xs ys : List α, lLen (lApp xs ys) = lLen xs + lLen ys | [], _ => (Nat.zero_add _).symm | _ :: xs, ys => by change lLen (lApp xs ys) + 1 = (lLen xs + 1) + lLen ys; rw [lLen_app xs ys, Nat.succ_add]
private theorem lLen_map {α β : Type} (f : α → β) : ∀ xs : List α, lLen (lMap f xs) = lLen xs | [] => rfl | _ :: xs => congrArg Nat.succ (lLen_map f xs)
private theorem lLen_prod {α β : Type} : ∀ (xs : List α) (ys : List β), lLen (prodL xs ys) = lLen xs * lLen ys | [], _ => by change 0 = 0 * _; rw [Nat.zero_mul] | _ :: xs, ys => by change lLen (lApp (lMap _ ys) (prodL xs ys)) = (lLen xs + 1) * lLen ys; rw [lLen_app, lLen_map, lLen_prod xs ys, Nat.mul_comm (lLen xs + 1), Nat.mul_comm (lLen xs)]; change _ = lLen ys * lLen xs + lLen ys; rw [Nat.add_comm]
private theorem lLen_enumF : ∀ n, lLen (enumF n) = n | 0 => rfl | n + 1 => by change lLen (lMap Fin.succ (enumF n)) + 1 = n + 1; rw [lLen_map, lLen_enumF n]
private theorem mem_map_inv {α β : Type} (f : α → β) : ∀ {xs : List α} {b : β}, Mem b (lMap f xs) → ∃ a, Mem a xs ∧ f a = b | [], _, h => False.elim h | a :: _, _, Or.inl h => ⟨a, Or.inl rfl, h.symm⟩ | _ :: _, _, Or.inr h => match mem_map_inv f h with | ⟨x, hx, he⟩ => ⟨x, Or.inr hx, he⟩
private theorem mem_map {α β : Type} (f : α → β) : ∀ {xs : List α} {a : α}, Mem a xs → Mem (f a) (lMap f xs) | [], _, h => False.elim h | _ :: _, _, Or.inl h => h ▸ Or.inl rfl | _ :: _, _, Or.inr h => Or.inr (mem_map f h)
private theorem mem_app {α : Type} : ∀ {xs ys : List α} {x : α}, Mem x (lApp xs ys) → Mem x xs ∨ Mem x ys | [], _, _, h => Or.inr h | _ :: _, _, _, Or.inl h => Or.inl (Or.inl h) | _ :: _, _, _, Or.inr h => match mem_app h with | Or.inl hx => Or.inl (Or.inr hx) | Or.inr hy => Or.inr hy
private theorem mem_app_l {α : Type} : ∀ {xs ys : List α} {x : α}, Mem x xs → Mem x (lApp xs ys) | [], _, _, h => False.elim h | _ :: _, _, _, Or.inl h => Or.inl h | _ :: _, _, _, Or.inr h => Or.inr (mem_app_l h)
private theorem mem_app_r {α : Type} : ∀ {xs ys : List α} {x : α}, Mem x ys → Mem x (lApp xs ys) | [], _, _, h => h | _ :: _, _, _, h => Or.inr (mem_app_r h)
private theorem mem_enumF : ∀ {n : Nat} (i : Fin n), Mem i (enumF n) | 0, i => Fin.elim0 i | _ + 1, ⟨0, _⟩ => Or.inl rfl | _ + 1, ⟨m + 1, hm⟩ => Or.inr (mem_map Fin.succ (mem_enumF ⟨m, Nat.lt_of_succ_lt_succ hm⟩))
private theorem mem_prod {α β : Type} : ∀ {xs : List α} {ys : List β} {a : α} {b : β}, Mem a xs → Mem b ys → Mem (a, b) (prodL xs ys) | [], _, _, _, h, _ => False.elim h | _ :: _, _, _, _, Or.inl h, hb => h ▸ mem_app_l (mem_map _ hb) | _ :: _, _, _, _, Or.inr h, hb => mem_app_r (mem_prod h hb)
private theorem mem_prod_fst {α β : Type} : ∀ {xs : List α} {ys : List β} {q : α × β}, Mem q (prodL xs ys) → Mem q.1 xs | [], _, _, h => False.elim h | _ :: _, _, _, h => match mem_app h with | Or.inl hL => (match mem_map_inv _ hL with | ⟨_, _, e⟩ => by rw [← congrArg Prod.fst e]; exact Or.inl rfl) | Or.inr hR => Or.inr (mem_prod_fst hR)
private theorem nodup_map {α β : Type} (f : α → β) (hI : ∀ x y, f x = f y → x = y) : ∀ {xs : List α}, Nodup xs → Nodup (lMap f xs) | [], Nodup.nil => Nodup.nil | a :: _, Nodup.cons hN hT => Nodup.cons (fun hm => match mem_map_inv f hm with | ⟨x, hx, he⟩ => hN (hI x a he ▸ hx)) (nodup_map f hI hT)
private theorem nodup_app {α : Type} : ∀ {xs ys : List α}, Nodup xs → Nodup ys → (∀ x, Mem x xs → Mem x ys → False) → Nodup (lApp xs ys) | [], _, _, hy, _ => hy | a :: _, _, Nodup.cons hN hT, hy, hD => Nodup.cons (fun hm => match mem_app hm with | Or.inl h1 => hN h1 | Or.inr h2 => hD a (Or.inl rfl) h2) (nodup_app hT hy (fun x hx => hD x (Or.inr hx)))
private theorem nodup_enumF : ∀ n, Nodup (enumF n) | 0 => Nodup.nil | n + 1 => Nodup.cons (fun hm => match mem_map_inv Fin.succ hm with | ⟨_, _, he⟩ => by cases (congrArg Fin.val he)) (nodup_map Fin.succ (fun _ _ h => Fin.eq_of_val_eq (Nat.succ.inj (congrArg Fin.val h))) (nodup_enumF n))
private theorem nodup_prod {α β : Type} : ∀ {xs : List α} {ys : List β}, Nodup xs → Nodup ys → Nodup (prodL xs ys) | [], _, _, _ => Nodup.nil | a :: _, ys, Nodup.cons hN hT, hy => nodup_app (nodup_map (fun b => (a, b)) (fun _ _ h => congrArg Prod.snd h) hy) (nodup_prod hT hy) fun _ h1 h2 => match mem_map_inv _ h1 with | ⟨_, _, he⟩ => by have hf := mem_prod_fst h2; rw [← he] at hf; exact hN hf

private theorem sumL_congr {R α : Type} (D : IntDomain R) : ∀ {xs : List α} {f g : α → R}, (∀ x, Mem x xs → f x = g x) → sumL D f xs = sumL D g xs | [], _, _, _ => rfl | a :: _, _, _, h => by change D.add _ _ = D.add _ _; rw [h a (Or.inl rfl), sumL_congr D (fun x hx => h x (Or.inr hx))]
private theorem sumL_zero {R α : Type} (D : IntDomain R) : ∀ {xs : List α} {f : α → R}, (∀ x, Mem x xs → f x = D.zero) → sumL D f xs = D.zero | [], _, _ => rfl | a :: _, _, h => by change D.add _ _ = D.zero; rw [h a (Or.inl rfl), sumL_zero D (fun x hx => h x (Or.inr hx)), D.add_zero]
private theorem sumL_add {R α : Type} (D : IntDomain R) : ∀ (xs : List α) (f g : α → R), sumL D (fun x => D.add (f x) (g x)) xs = D.add (sumL D f xs) (sumL D g xs)
  | [], _, _ => (D.add_zero D.zero).symm | a :: t, f, g => by change D.add (D.add _ _) _ = D.add (D.add _ _) (D.add _ _); rw [sumL_add D t f g, D.add_assoc, D.add_assoc]; refine congrArg (D.add _) ?_; rw [← D.add_assoc (g a), D.add_comm (g a), D.add_assoc]
private theorem sumL_neg {R α : Type} (D : IntDomain R) (xs : List α) (f : α → R) : sumL D (fun x => D.neg (f x)) xs = D.neg (sumL D f xs) := neg_eq D (by rw [← sumL_add]; exact sumL_zero D (fun x _ => D.add_neg (f x)))
private theorem sumL_mul_l {R α : Type} (D : IntDomain R) (c : R) : ∀ (xs : List α) (f : α → R), D.mul c (sumL D f xs) = sumL D (fun x => D.mul c (f x)) xs | [], _ => D.mul_zero c | _ :: t, f => by change D.mul c (D.add _ _) = D.add _ _; rw [D.mul_add, sumL_mul_l D c t f]
private theorem sumL_mul_r {R α : Type} (D : IntDomain R) (c : R) (xs : List α) (f : α → R) : D.mul (sumL D f xs) c = sumL D (fun x => D.mul (f x) c) xs := by rw [D.mul_comm, sumL_mul_l]; exact sumL_congr D (fun x _ => D.mul_comm c (f x))
private theorem sumL_app {R α : Type} (D : IntDomain R) (f : α → R) : ∀ xs ys : List α, sumL D f (lApp xs ys) = D.add (sumL D f xs) (sumL D f ys) | [], _ => (D.zero_add _).symm | _ :: t, ys => by change D.add _ _ = D.add (D.add _ _) _; rw [sumL_app D f t ys, D.add_assoc]
private theorem sumL_map {R α β : Type} (D : IntDomain R) (g : α → β) (f : β → R) : ∀ xs : List α, sumL D f (lMap g xs) = sumL D (fun x => f (g x)) xs | [] => rfl | _ :: t => congrArg (D.add _) (sumL_map D g f t)
private theorem sumL_prod {R α β : Type} (D : IntDomain R) (F : α → β → R) : ∀ (xs : List α) (ys : List β), sumL D (fun p => F p.1 p.2) (prodL xs ys) = sumL D (fun a => sumL D (fun b => F a b) ys) xs | [], _ => rfl | _ :: xs, ys => by change sumL D _ (lApp (lMap _ ys) (prodL xs ys)) = D.add _ _; rw [sumL_app, sumL_map, sumL_prod D F xs ys]
private theorem sumL_comm {R α β : Type} (D : IntDomain R) : ∀ (xs : List α) (ys : List β) (F : α → β → R), sumL D (fun a => sumL D (fun b => F a b) ys) xs = sumL D (fun b => sumL D (fun a => F a b) xs) ys | [], _, _ => (sumL_zero D (fun _ _ => rfl)).symm | _ :: xs, ys, F => by change D.add _ _ = _; rw [sumL_comm D xs ys F, ← sumL_add]; rfl
private theorem sumL_delta {R α : Type} (D : IntDomain R) (E : DecEq α) (f : α → R) : ∀ {xs : List α}, Nodup xs → ∀ x, Mem x xs → sumL D (fun y => D.mul (deltaEq D E x y) (f y)) xs = f x
  | [], _, _, h => False.elim h
  | a :: t, Nodup.cons hN _, x, Or.inl he => by
    rw [he]; change D.add (D.mul (deltaEq D E a a) (f a)) _ = f a; have h1 : deltaEq D E a a = D.one := by unfold deltaEq; rw [E.beq_refl]
    have hZ : sumL D (fun y => D.mul (deltaEq D E a y) (f y)) t = D.zero := sumL_zero D fun y hy => by unfold deltaEq; cases hb : E.beq a y with | false => exact D.zero_mul (f y) | true => exact False.elim (hN (E.beq_eq hb ▸ hy))
    rw [h1, D.one_mul, hZ, D.add_zero]
  | a :: _, Nodup.cons hN hT, x, Or.inr hx => by
    change D.add (D.mul (deltaEq D E x a) (f a)) _ = f x; have h0 : deltaEq D E x a = D.zero := by unfold deltaEq; cases hb : E.beq x a with | false => rfl | true => exact False.elim (hN (E.beq_eq hb ▸ hx))
    rw [h0, D.zero_mul, D.zero_add]; exact sumL_delta D E f hT x hx

def pairDecEq (N : Nat) : DecEq (Fin N × Fin N) where
  beq p q := natEq p.1.val q.1.val && natEq p.2.val q.2.val
  beq_refl p := by rw [natEq_refl, natEq_refl]; rfl
  beq_eq {p q} h := by cases p with | mk p1 p2 => cases q with | mk q1 q2 => cases h1 : natEq p1.val q1.val with | false => dsimp only at h; rw [h1] at h; cases h | true => dsimp only at h; rw [h1] at h; rw [Fin.eq_of_val_eq (natEq_true h1), Fin.eq_of_val_eq (natEq_true h)]

abbrev Tensor4 (R : Type) (N : Nat) := Fin N → Fin N → Fin N → Fin N → R
def allPairs (N : Nat) : List (Fin N × Fin N) := prodL (enumF N) (enumF N)
def swapTensor {R : Type} (D : IntDomain R) (N : Nat) : Tensor4 R N := fun x0 x1 x2 x3 => deltaEq D (pairDecEq N) (x0, x1) (x2, x3)
def flattenCut {R : Type} {N : Nat} (T : Tensor4 R N) (p q : Fin N × Fin N) : R := T p.1 p.2 q.1 q.2
def HasFactorRank {R I J : Type} (D : IntDomain R) (M : I → J → R) (r : Nat) : Prop :=
  ∃ (K : Type) (ts : List K) (U : I → K → R) (V : K → J → R), lLen ts ≤ r ∧ ∀ i j, M i j = sumL D (fun t => D.mul (U i t) (V t j)) ts
def IsPlanarSquare {R : Type} (D : IntDomain R) {N : Nat} (ab bc cd da ac bd : Nat) (F : Tensor4 R N) : Prop :=
  ∃ (A : Fin N → Fin da → Fin ab → Fin ac → R) (B : Fin N → Fin ab → Fin bc → Fin bd → R)
    (C : Fin N → Fin bc → Fin cd → Fin ac → R) (Dc : Fin N → Fin cd → Fin da → Fin bd → R),
    ∀ x0 x1 x2 x3, F x0 x1 x2 x3 = sumL D (fun j => sumL D (fun l => sumL D (fun p => sumL D (fun q =>
      sumL D (fun i => sumL D (fun k => D.mul (D.mul (A x0 l i p) (B x1 i j q)) (D.mul (C x2 j k p) (Dc x3 k l q))) (enumF cd)) (enumF ab))
      (enumF bd)) (enumF ac)) (enumF da)) (enumF bc)

theorem swap_flattening_is_identity {R : Type} (D : IntDomain R) (N : Nat) :
    lLen (allPairs N) = N * N ∧ Nodup (allPairs N) ∧ ∀ p q : Fin N × Fin N, flattenCut (swapTensor D N) p q = deltaEq D (pairDecEq N) p q :=
  ⟨by unfold allPairs; rw [lLen_prod, lLen_enumF], nodup_prod (nodup_enumF N) (nodup_enumF N), fun _ _ => rfl⟩

theorem planar_square_flattening_rank_le {R : Type} (D : IntDomain R) {N ab bc cd da ac bd : Nat}
    {F : Tensor4 R N} (hSq : IsPlanarSquare D ab bc cd da ac bd F) : HasFactorRank D (flattenCut F) (bc * (da * (ac * bd))) := by
  match hSq with
  | ⟨A, B, C, Dc, hF⟩ =>
    refine ⟨Fin bc × (Fin da × (Fin ac × Fin bd)), prodL (enumF bc) (prodL (enumF da) (prodL (enumF ac) (enumF bd))),
      fun p t => sumL D (fun i => D.mul (A p.1 t.2.1 i t.2.2.1) (B p.2 i t.1 t.2.2.2)) (enumF ab),
      fun t q => sumL D (fun k => D.mul (C q.1 t.1 k t.2.2.1) (Dc q.2 k t.2.1 t.2.2.2)) (enumF cd),
      by rw [lLen_prod, lLen_prod, lLen_prod, lLen_enumF, lLen_enumF, lLen_enumF, lLen_enumF]; exact Nat.le.refl, fun p q => ?_⟩
    let G : Fin bc → Fin da → Fin ac → Fin bd → R := fun j l p1 q1 =>
      D.mul (sumL D (fun i => D.mul (A p.1 l i p1) (B p.2 i j q1)) (enumF ab)) (sumL D (fun k => D.mul (C q.1 j k p1) (Dc q.2 k l q1)) (enumF cd))
    rw [flattenCut, hF]; change _ = sumL D (fun t => G t.1 t.2.1 t.2.2.1 t.2.2.2) (prodL (enumF bc) (prodL (enumF da) (prodL (enumF ac) (enumF bd))))
    rw [sumL_prod D (fun j (t1 : Fin da × Fin ac × Fin bd) => G j t1.1 t1.2.1 t1.2.2)]; refine sumL_congr D fun j _ => ?_
    rw [sumL_prod D (fun l (t2 : Fin ac × Fin bd) => G j l t2.1 t2.2)]; refine sumL_congr D fun l _ => ?_
    rw [sumL_prod D (fun p1 q1 => G j l p1 q1)]; refine sumL_congr D fun p1 _ => sumL_congr D fun q1 _ => ?_
    dsimp only [G]; rw [sumL_mul_r]; exact (sumL_congr D fun i _ => sumL_mul_l D _ _ _).symm

theorem factorRank_add_and_scale {R I J : Type} (D : IntDomain R) {r1 r2 : Nat}
    {F G : I → J → R} (h1 : HasFactorRank D F r1) (h2 : HasFactorRank D G r2) (c : R) :
    HasFactorRank D (fun i j => D.add (F i j) (G i j)) (r1 + r2) ∧ HasFactorRank D (fun i j => D.mul c (F i j)) r1 := by
  match h1, h2 with
  | ⟨K1, ts1, U1, V1, hl1, hF⟩, ⟨K2, ts2, U2, V2, hl2, hG⟩ =>
    refine ⟨⟨K1 ⊕ K2, lApp (lMap Sum.inl ts1) (lMap Sum.inr ts2),
      fun i s => match s with | Sum.inl a => U1 i a | Sum.inr b => U2 i b,
      fun s j => match s with | Sum.inl a => V1 a j | Sum.inr b => V2 b j,
      by rw [lLen_app, lLen_map, lLen_map]; exact natAdd_le_add hl1 hl2, fun i j => by rw [sumL_app, sumL_map, sumL_map]; dsimp only; rw [hF, hG]⟩,
      ⟨K1, ts1, fun i t => D.mul c (U1 i t), V1, hl1, fun i j => by dsimp only; rw [hF i j, sumL_mul_l]; exact sumL_congr D (fun t _ => (D.mul_assoc _ _ _).symm)⟩⟩

private def remFirst {α : Type} (E : DecEq α) (p : α) : List α → List α | [] => [] | a :: t => match E.beq p a with | true => t | false => a :: remFirst E p t
private theorem remFirst_props {R α : Type} (D : IntDomain R) (E : DecEq α) (p : α) :
    ∀ {xs : List α}, Nodup xs → Mem p xs → lLen xs = lLen (remFirst E p xs) + 1 ∧ Nodup (remFirst E p xs) ∧
      (∀ x, Mem x (remFirst E p xs) → Mem x xs ∧ E.beq p x = false) ∧ ∀ f : α → R, sumL D f xs = D.add (f p) (sumL D f (remFirst E p xs))
  | [], _, h => False.elim h
  | a :: t, Nodup.cons hN hT, hp => by
    cases hb : E.beq p a with
    | true =>
      have hrm : remFirst E p (a :: t) = t := by change (match E.beq p a with | true => t | false => _) = t; rw [hb]
      rw [hrm]; cases (E.beq_eq hb); exact ⟨rfl, hT, fun x hx => ⟨Or.inr hx, by cases hpx : E.beq p x with | false => rfl | true => exact False.elim (hN (E.beq_eq hpx ▸ hx))⟩, fun _ => rfl⟩
    | false =>
      have hrm : remFirst E p (a :: t) = a :: remFirst E p t := by change (match E.beq p a with | true => t | false => _) = _; rw [hb]
      rw [hrm]; have ih := remFirst_props D E p hT (match hp with | Or.inl he => by rw [he, E.beq_refl] at hb; cases hb | Or.inr ht => ht)
      exact ⟨congrArg Nat.succ ih.1, Nodup.cons (fun hm => hN (ih.2.2.1 a hm).1) ih.2.1,
        fun x hx => match hx with | Or.inl hxa => ⟨Or.inl hxa, hxa ▸ hb⟩ | Or.inr hxt => ⟨Or.inr (ih.2.2.1 x hxt).1, (ih.2.2.1 x hxt).2⟩,
        fun f => by change D.add (f a) (sumL D f t) = D.add (f p) (D.add (f a) _); rw [ih.2.2.2 f, ← D.add_assoc, D.add_comm (f a) (f p), D.add_assoc]⟩

private def findPiv {R α : Type} (D : IntDomain R) (w : α → R) : List α → Option α | [] => none | a :: t => match natEq (D.abs (w a)) 0 with | false => some a | true => findPiv D w t
private theorem findPiv_spec {R α : Type} (D : IntDomain R) (w : α → R) : ∀ xs : List α, match findPiv D w xs with | none => ∀ x, Mem x xs → w x = D.zero | some p => Mem p xs ∧ 1 ≤ D.abs (w p)
  | [] => fun _ h => False.elim h | a :: t => by
    unfold findPiv; cases h0 : natEq (D.abs (w a)) 0 with
    | false => exact ⟨Or.inl rfl, by cases ha : D.abs (w a) with | zero => rw [ha] at h0; cases h0 | succ k => exact Nat.succ_le_succ (Nat.zero_le k)⟩
    | true => have ih := findPiv_spec D w t; cases hf : findPiv D w t with | some p => rw [hf] at ih; exact ⟨Or.inr ih.1, ih.2⟩ | none => rw [hf] at ih; exact fun x hx => match hx with | Or.inl he => he ▸ D.abs_eq_zero _ (natEq_true h0) | Or.inr ht => ih x ht

theorem homogeneous_nullspace_of_lt_rank {R K J : Type} (D : IntDomain R) (E : DecEq J) :
    ∀ (rows : List K) (cols : List J), Nodup cols → lLen rows < lLen cols → ∀ (V : K → J → R),
      ∃ v : J → R, (∃ j, Mem j cols ∧ 1 ≤ D.abs (v j)) ∧ ∀ a, Mem a rows → sumL D (fun j => D.mul (V a j) (v j)) cols = D.zero
  | [], cols, _, hlt, _ => match cols, hlt with
    | [], h => False.elim (Nat.lt_irrefl 0 h)
    | c0 :: _, _ => ⟨fun j => deltaEq D E c0 j, ⟨c0, Or.inl rfl, by dsimp only; unfold deltaEq; rw [E.beq_refl, D.abs_one]; exact Nat.le.refl⟩, fun _ h => False.elim h⟩
  | a0 :: rest, cols, hNd, hlt, V => by
    have hSpec := findPiv_spec D (V a0) cols
    cases hp : findPiv D (V a0) cols with
    | none => rw [hp] at hSpec; match homogeneous_nullspace_of_lt_rank D E rest cols hNd (Nat.lt_of_succ_lt hlt) V with
      | ⟨v, hnz, hV⟩ => exact ⟨v, hnz, fun a ha => match ha with | Or.inl he => he ▸ sumL_zero D (fun j hj => by rw [hSpec j hj, D.zero_mul]) | Or.inr hr => hV a hr⟩
    | some p =>
      rw [hp] at hSpec; have hRem := remFirst_props D E p hNd hSpec.1; let cols' := remFirst E p cols
      let V' : K → J → R := fun a j => sub D (D.mul (V a0 p) (V a j)) (D.mul (V a p) (V a0 j))
      match homogeneous_nullspace_of_lt_rank D E rest cols' hRem.2.1 (Nat.lt_of_succ_lt_succ (by rw [hRem.1] at hlt; exact hlt)) V' with
      | ⟨u, ⟨j0, hj0m, hj0p⟩, hU⟩ =>
        let vp : R := D.neg (sumL D (fun j => D.mul (V a0 j) (u j)) cols')
        let v : J → R := fun j => match E.beq p j with | true => vp | false => D.mul (V a0 p) (u j)
        have hvp : v p = vp := by unfold v; rw [E.beq_refl]
        have hvR : ∀ j, Mem j cols' → v j = D.mul (V a0 p) (u j) := fun j hj => by unfold v; rw [(hRem.2.2.1 j hj).2]
        refine ⟨v, ⟨j0, (hRem.2.2.1 j0 hj0m).1, by rw [hvR j0 hj0m, D.abs_mul]; exact Nat.le_trans hSpec.2 (by have h := natMul_le_l hj0p (D.abs (V a0 p)); rw [Nat.mul_comm 1, Nat.mul_one, Nat.mul_comm] at h; exact h)⟩, fun a ha => ?_⟩
        rw [hRem.2.2.2 (fun j => D.mul (V a j) (v j)), hvp, sumL_congr D (fun j hj => by rw [hvR j hj])]
        cases ha with
        | inl he =>
          have hP : sumL D (fun j => D.mul (V a0 j) (D.mul (V a0 p) (u j))) cols' = D.mul (V a0 p) (sumL D (fun j => D.mul (V a0 j) (u j)) cols') := by
            rw [sumL_mul_l]; exact sumL_congr D (fun j _ => by rw [← D.mul_assoc, D.mul_comm (V a0 j) (V a0 p), D.mul_assoc])
          rw [he, hP]; unfold vp; rw [mul_neg_r, D.add_comm, D.add_neg]
        | inr hr =>
          have hEq : sumL D (fun j => D.mul (V' a j) (u j)) cols' = D.add (D.mul (V a p) vp) (sumL D (fun j => D.mul (V a j) (D.mul (V a0 p) (u j))) cols') := by
            unfold V' sub vp; rw [sumL_congr D (fun j _ => by rw [D.add_mul, neg_mul_l, D.mul_comm (V a0 p) (V a j), D.mul_assoc (V a j) (V a0 p) (u j), D.mul_assoc (V a p) (V a0 j) (u j)]), sumL_add, sumL_neg, ← sumL_mul_l, ← mul_neg_r, D.add_comm]
          rw [← hEq]; exact hU a hr

private theorem abs_sumL_le {R α : Type} (D : IntDomain R) : ∀ (xs : List α) (f : α → R), D.abs (sumL D f xs) ≤ sumN (fun x => D.abs (f x)) xs
  | [], _ => by change D.abs D.zero ≤ 0; rw [D.abs_zero]; exact Nat.le.refl | _ :: t, f => Nat.le_trans (D.abs_add _ _) (natAdd_le_add Nat.le.refl (abs_sumL_le D t f))
private theorem sumN_le_const {α : Type} : ∀ (xs : List α) (f : α → Nat) (B : Nat), (∀ x, Mem x xs → f x ≤ B) → sumN f xs ≤ lLen xs * B
  | [], _, _, _ => by change 0 ≤ 0 * _; rw [Nat.zero_mul]; exact Nat.le.refl
  | a :: t, f, B, h => by change f a + sumN f t ≤ (lLen t + 1) * B; rw [Nat.mul_comm (lLen t + 1) B]; change f a + sumN f t ≤ B * lLen t + B; rw [Nat.mul_comm B (lLen t), Nat.add_comm (lLen t * B) B]; exact natAdd_le_add (h a (Or.inl rfl)) (sumN_le_const t f B (fun x hx => h x (Or.inr hx)))
private theorem exists_max_cons {α : Type} (f : α → Nat) : ∀ (a : α) (t : List α), ∃ i, Mem i (a :: t) ∧ ∀ j, Mem j (a :: t) → f j ≤ f i
  | a, [] => ⟨a, Or.inl rfl, fun _ h => match h with | Or.inl he => he ▸ Nat.le.refl | Or.inr h => False.elim h⟩
  | a, b :: t => match exists_max_cons f b t with
    | ⟨i, hi, hM⟩ => by cases hc : natLeB (f a) (f i) with
      | true => exact ⟨i, Or.inr hi, fun x hx => match hx with | Or.inl he => he ▸ natLeB_true hc | Or.inr hr => hM x hr⟩
      | false => exact ⟨a, Or.inl rfl, fun x hx => match hx with | Or.inl he => he ▸ Nat.le.refl | Or.inr hr => Nat.le_trans (hM x hr) (Nat.le_of_lt (natLeB_false hc))⟩

theorem low_rank_identity_linfty_lower_bound {R J : Type} (D : IntDomain R) (E : DecEq J)
    {cols : List J} {r denom err : Nat} {A : J → J → R} (hNd : Nodup cols) (hr : r < lLen cols) (hRank : HasFactorRank D A r)
    (hErr : ∀ i j, Mem i cols → Mem j cols → D.abs (sub D (D.mul (D.ofNat denom) (deltaEq D E i j)) (A i j)) ≤ err) :
    denom ≤ lLen cols * err ∧ denom ≤ 2 * (lLen cols * err) := by
  match hRank with
  | ⟨_, ts, U, V, hlen, hA⟩ => match homogeneous_nullspace_of_lt_rank D E ts cols hNd (Nat.lt_of_le_of_lt hlen hr) V with
    | ⟨v, ⟨j0, hj0m, hj0p⟩, hVv⟩ => cases cols with
      | nil => exact False.elim hj0m
      | cons c0 ct => match exists_max_cons (fun j => D.abs (v j)) c0 ct with
        | ⟨iStar, hiMem, hMmax⟩ =>
          have hMpos : 1 ≤ D.abs (v iStar) := Nat.le_trans hj0p (hMmax j0 hj0m)
          have hAv0 : sumL D (fun j => D.mul (A iStar j) (v j)) (c0 :: ct) = D.zero := by
            rw [sumL_congr D (fun j _ => by rw [hA iStar j, sumL_mul_r]), sumL_comm]
            exact sumL_zero D fun t ht => by rw [sumL_congr D (fun j _ => D.mul_assoc _ _ _), ← sumL_mul_l, hVv t ht, D.mul_zero]
          have hEq : D.mul (D.ofNat denom) (v iStar) = sumL D (fun j => D.mul (sub D (D.mul (D.ofNat denom) (deltaEq D E iStar j)) (A iStar j)) (v j)) (c0 :: ct) := by
            unfold sub; rw [sumL_congr D (fun j _ => by rw [D.add_mul, neg_mul_l, D.mul_assoc]), sumL_add, ← sumL_mul_l,
              sumL_delta D E v hNd iStar hiMem, sumL_neg, hAv0, ← neg_eq D (D.add_zero D.zero), D.add_zero]
          have hAbs : denom * D.abs (v iStar) ≤ (lLen (c0 :: ct) * err) * D.abs (v iStar) := by
            rw [natMul_assoc_z, ← D.abs_ofNat denom, ← D.abs_mul, hEq]
            refine Nat.le_trans (abs_sumL_le D (c0 :: ct) _) (sumN_le_const (c0 :: ct) _ (err * D.abs (v iStar)) fun j hj => ?_)
            rw [D.abs_mul]; exact Nat.le_trans (natMul_le_l (hErr iStar j hiMem hj) (D.abs (v j))) (by rw [Nat.mul_comm err, Nat.mul_comm err]; exact natMul_le_l (hMmax j hj) err)
          have hTight := natMul_cancel_pos hMpos hAbs
          exact ⟨hTight, Nat.le_trans hTight (by have h2 : ∀ x : Nat, x ≤ 2 * x := fun x => (by rw [Nat.mul_comm 2 x]; change x ≤ (0 + x) + x; rw [Nat.zero_add]; exact Nat.le_add_right x x); exact h2 _)⟩

theorem planar_crossing_four_wire_obstruction {R : Type} (D : IntDomain R) {N : Nat} (_hN : 2 ≤ N) :
    (HasFactorRank D (flattenCut (swapTensor D N)) (N * N) ∧ ∀ r, HasFactorRank D (flattenCut (swapTensor D N)) r → N * N ≤ r) ∧
    (∀ (r denom err : Nat) (A : Tensor4 R N), 1 ≤ denom → r < N * N → HasFactorRank D (flattenCut A) r →
      (∀ x0 x1 x2 x3, D.abs (sub D (D.mul (D.ofNat denom) (swapTensor D N x0 x1 x2 x3)) (A x0 x1 x2 x3)) ≤ err) →
      denom ≤ (N * N) * err ∧ denom ≤ 2 * ((N * N) * err) ∧ (err = 0 → False)) := by
  have hS := swap_flattening_is_identity D N
  refine ⟨⟨⟨Fin N × Fin N, allPairs N, deltaEq D (pairDecEq N), deltaEq D (pairDecEq N), by rw [hS.1]; exact Nat.le.refl,
      fun p q => by rw [hS.2.2 p q, sumL_delta D (pairDecEq N) (fun t => deltaEq D (pairDecEq N) t q) hS.2.1 p (mem_prod (mem_enumF p.1) (mem_enumF p.2))]⟩,
    fun r hR => by cases hc : natLeB (N * N) r with
      | true => exact natLeB_true hc
      | false =>
        have hB := (low_rank_identity_linfty_lower_bound D (pairDecEq N) hS.2.1 (by rw [hS.1]; exact natLeB_false hc) hR (denom := 1) (err := 0) fun p q _ _ => by
          rw [hS.2.2 p q, D.ofNat_one, D.one_mul]; unfold sub; rw [D.add_neg, D.abs_zero]; exact Nat.le.refl).1
        rw [Nat.mul_zero] at hB; exact False.elim (Nat.not_succ_le_zero 0 hB)⟩, ?_⟩
  intro r denom err A hDen hr hRank hErr
  have hB := low_rank_identity_linfty_lower_bound D (pairDecEq N) hS.2.1 (by rw [hS.1]; exact hr) hRank (fun p q _ _ => hErr p.1 p.2 q.1 q.2)
  rw [hS.1] at hB; exact ⟨hB.1, hB.2, fun h0 => by have h1 := hB.1; rw [h0, Nat.mul_zero] at h1; exact Nat.not_succ_le_zero 0 (Nat.le_trans hDen h1)⟩

end OvernightDualTrack.PlanarCrossingFourWireObstruction
