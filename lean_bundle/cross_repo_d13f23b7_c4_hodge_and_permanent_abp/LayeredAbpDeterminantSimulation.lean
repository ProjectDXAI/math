/-
  Track 2 Core C: Nilpotent Layered ABP `(I - N)` Determinant Simulation & Border Closure.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Over any commutative ring `R`:
    1. Strictly upper-triangular `(k + 1) × (k + 1)` matrix `N` is nilpotent (`N^{k+1} = 0`)
       and satisfies `(I - N)(I + N + ... + N^k) = I` and `(I + N + ... + N^k)(I - N) = I`.
    2. Exact `k × k` affine Hessenberg determinant simulation (`dc(ABP) ≤ |V| - 1`):
       `det(abpDetMatrix N) = (N + N^2 + ... + N^k)_{0,k}` for all `k ≥ 1`.
    3. Border closure: `det` and the ABP-to-determinant simulation preserve any
       ring-compatible sequence convergence (coefficientwise and `ε → 0` border limits).
-/

namespace OvernightDualTrack.LayeredAbpDeterminantSimulation

structure CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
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

def sub {R : Type} (C : CommRing R) (a b : R) : R := C.add a (C.neg b)
def natEq : Nat → Nat → Bool
  | 0, b => match b with | 0 => true | _ + 1 => false
  | n + 1, b => match b with | 0 => false | m + 1 => natEq n m
def delta {R : Type} (C : CommRing R) (i j : Nat) : R := match natEq i j with | true => C.one | false => C.zero
def finSum {R : Type} (C : CommRing R) : ∀ {n : Nat}, (Fin n → R) → R
  | 0, _ => C.zero | _ + 1, f => C.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum C (fun i => f i.succ))

private theorem neg_eq {R : Type} (C : CommRing R) {a b : R} (h : C.add a b = C.zero) : b = C.neg a := by
  have h1 := congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, C.add_comm (C.neg a) a, C.add_neg, C.zero_add, C.add_zero] at h1; exact h1
private theorem neg_mul_l {R : Type} (C : CommRing R) (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) :=
  neg_eq C (by rw [← C.add_mul, C.add_neg, C.zero_mul])
private theorem neg_neg_id {R : Type} (C : CommRing R) (a : R) : C.neg (C.neg a) = a :=
  (neg_eq C (by rw [C.add_comm, C.add_neg])).symm
private theorem add_sub_cancel {R : Type} (C : CommRing R) (a b : R) : C.add (sub C a b) b = a := by
  unfold sub; rw [C.add_assoc, C.add_comm (C.neg b) b, C.add_neg, C.add_zero]
private theorem natEq_true : ∀ {a b}, natEq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => by cases h | _ + 1, 0, h => by cases h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEq_true h)
private theorem natEq_ne {a b : Nat} (hne : a ≠ b) : natEq a b = false := by
  cases h : natEq a b with | false => rfl | true => exact False.elim (hne (natEq_true h))

private theorem finSum_congr {R : Type} (C : CommRing R) : ∀ {n : Nat} {f g : Fin n → R}, (∀ i, f i = g i) → finSum C f = finSum C g
  | 0, _, _, _ => rfl | _ + 1, _, _, h => by change C.add _ _ = C.add _ _; rw [h ⟨0, _⟩, finSum_congr C (fun i => h i.succ)]
private theorem finSum_zero {R : Type} (C : CommRing R) : ∀ {n : Nat} {f : Fin n → R}, (∀ i, f i = C.zero) → finSum C f = C.zero
  | 0, _, _ => rfl | _ + 1, _, h => by change C.add _ _ = C.zero; rw [h ⟨0, _⟩, finSum_zero C (fun i => h i.succ), C.add_zero]
private theorem finSum_add {R : Type} (C : CommRing R) : ∀ {n : Nat} (f g : Fin n → R), finSum C (fun i => C.add (f i) (g i)) = C.add (finSum C f) (finSum C g)
  | 0, _, _ => (C.add_zero C.zero).symm
  | _ + 1, f, g => by
    change C.add (C.add _ _) _ = C.add (C.add _ _) (C.add _ _); rw [finSum_add C (fun i => f i.succ) (fun i => g i.succ), C.add_assoc, C.add_assoc]
    refine congrArg (C.add _) ?_; rw [← C.add_assoc (g ⟨0, _⟩), C.add_comm (g ⟨0, _⟩), C.add_assoc]
private theorem finSum_neg {R : Type} (C : CommRing R) {n : Nat} (f : Fin n → R) : finSum C (fun i => C.neg (f i)) = C.neg (finSum C f) :=
  neg_eq C (by rw [← finSum_add]; exact finSum_zero C (fun i => C.add_neg (f i)))
private theorem finSum_mul_l {R : Type} (C : CommRing R) (a : R) : ∀ {n : Nat} (f : Fin n → R), C.mul a (finSum C f) = finSum C (fun i => C.mul a (f i))
  | 0, _ => C.mul_zero a | _ + 1, f => by change C.mul a (C.add _ _) = C.add _ _; rw [C.mul_add, finSum_mul_l C a (fun i => f i.succ)]
private theorem finSum_mul_r {R : Type} (C : CommRing R) (a : R) {n : Nat} (f : Fin n → R) : C.mul (finSum C f) a = finSum C (fun i => C.mul (f i) a) := by
  rw [C.mul_comm, finSum_mul_l]; exact finSum_congr C (fun i => C.mul_comm a (f i))
private theorem finSum_comm {R : Type} (C : CommRing R) : ∀ {m n : Nat} (F : Fin m → Fin n → R), finSum C (fun i => finSum C (fun j => F i j)) = finSum C (fun j => finSum C (fun i => F i j))
  | 0, _, _ => (finSum_zero C (fun _ => rfl)).symm | _ + 1, _, F => by change C.add _ _ = _; rw [finSum_comm C (fun i j => F i.succ j), ← finSum_add]; rfl
private theorem finSum_delta_l {R : Type} (C : CommRing R) : ∀ {n : Nat} (i : Fin n) (f : Fin n → R), finSum C (fun t => C.mul (delta C i.val t.val) (f t)) = f i
  | 0, i, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, f => by change C.add (C.mul C.one (f ⟨0, _⟩)) (finSum C (fun t => C.mul C.zero (f t.succ))) = _; rw [C.one_mul, finSum_zero C (fun t => C.zero_mul (f t.succ)), C.add_zero]
  | _ + 1, ⟨k + 1, hk⟩, f => by change C.add (C.mul C.zero (f ⟨0, _⟩)) _ = _; rw [C.zero_mul, C.zero_add]; exact finSum_delta_l C ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun t => f t.succ)
private theorem finSum_delta_r {R : Type} (C : CommRing R) : ∀ {n : Nat} (j : Fin n) (f : Fin n → R), finSum C (fun t => C.mul (f t) (delta C t.val j.val)) = f j
  | 0, j, _ => Fin.elim0 j
  | _ + 1, ⟨0, _⟩, f => by change C.add (C.mul (f ⟨0, _⟩) C.one) (finSum C (fun t => C.mul (f t.succ) C.zero)) = _; rw [C.mul_one, finSum_zero C (fun t => C.mul_zero (f t.succ)), C.add_zero]
  | _ + 1, ⟨k + 1, hk⟩, f => by change C.add (C.mul (f ⟨0, _⟩) C.zero) _ = _; rw [C.mul_zero, C.zero_add]; exact finSum_delta_r C ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun t => f t.succ)

abbrev Mat (R : Type) (n : Nat) := Fin n → Fin n → R
def matId {R : Type} (C : CommRing R) (n : Nat) : Mat R n := fun i j => delta C i.val j.val
def matAdd {R : Type} (C : CommRing R) {n : Nat} (A B : Mat R n) : Mat R n := fun i j => C.add (A i j) (B i j)
def matSub {R : Type} (C : CommRing R) {n : Nat} (A B : Mat R n) : Mat R n := fun i j => sub C (A i j) (B i j)
def matMul {R : Type} (C : CommRing R) {n : Nat} (A B : Mat R n) : Mat R n := fun i j => finSum C (fun t => C.mul (A i t) (B t j))
def matPow {R : Type} (C : CommRing R) {n : Nat} (N : Mat R n) : Nat → Mat R n | 0 => matId C n | m + 1 => matMul C (matPow C N m) N
def neumannSum {R : Type} (C : CommRing R) {n : Nat} (N : Mat R n) : Nat → Mat R n | 0 => matId C n | m + 1 => matAdd C (neumannSum C N m) (matPow C N (m + 1))
def pathSum {R : Type} (C : CommRing R) {n : Nat} (N : Mat R n) : Nat → Mat R n | 0 => fun _ _ => C.zero | m + 1 => matAdd C (pathSum C N m) (matPow C N (m + 1))
def StrictUpper {R : Type} (C : CommRing R) {n : Nat} (N : Mat R n) : Prop := ∀ i j : Fin n, j.val ≤ i.val → N i j = C.zero

private theorem subId_vec {R : Type} (C : CommRing R) {n : Nat} (N : Mat R n) (i : Fin n) (v : Fin n → R) : finSum C (fun t => C.mul (matSub C (matId C n) N i t) (v t)) = sub C (v i) (finSum C (fun t => C.mul (N i t) (v t))) := by
  unfold matSub matId sub; rw [finSum_congr C (fun _ => C.add_mul _ _ _), finSum_add, finSum_delta_l, finSum_congr C (fun _ => neg_mul_l C _ _), finSum_neg]
private theorem subId_mul_r {R : Type} (C : CommRing R) {n : Nat} (B N : Mat R n) (i j : Fin n) : matMul C B (matSub C (matId C n) N) i j = sub C (B i j) (matMul C B N i j) := by
  unfold matMul matSub matId sub; rw [finSum_congr C (fun _ => C.mul_add _ _ _), finSum_add, finSum_delta_r, finSum_congr C (fun _ => by rw [C.mul_comm, neg_mul_l, C.mul_comm]), finSum_neg]
private theorem matMul_assoc {R : Type} (C : CommRing R) {n : Nat} (A B D : Mat R n) (i j : Fin n) : matMul C (matMul C A B) D i j = matMul C A (matMul C B D) i j := by
  unfold matMul; rw [finSum_congr C (fun t => finSum_mul_r C (D t j) _), finSum_comm]; exact finSum_congr C (fun _ => by rw [finSum_mul_l]; exact finSum_congr C (fun _ => C.mul_assoc _ _ _))
private theorem matPow_comm_step {R : Type} (C : CommRing R) {n : Nat} (N : Mat R n) : ∀ m i j, matMul C N (matPow C N m) i j = matPow C N (m + 1) i j
  | 0, i, j => by change finSum C (fun t => C.mul (N i t) (delta C t.val j.val)) = finSum C (fun t => C.mul (delta C i.val t.val) (N t j)); rw [finSum_delta_r, finSum_delta_l]
  | m + 1, i, j => by change matMul C N (matMul C (matPow C N m) N) i j = _; rw [← matMul_assoc]; exact finSum_congr C (fun t => by rw [matPow_comm_step C N m i t])

theorem strict_upper_pow_zero {R : Type} (C : CommRing R) {n : Nat} {N : Mat R n}
    (hU : StrictUpper C N) : ∀ m (i j : Fin n), j.val < i.val + m → matPow C N m i j = C.zero
  | 0, i, j, hlt => by change delta C i.val j.val = C.zero; unfold delta; exact congrArg (fun b => match b with | true => C.one | false => C.zero) (natEq_ne (Nat.ne_of_gt hlt))
  | m + 1, i, j, hlt => finSum_zero C fun t => match Nat.lt_or_ge t.val (i.val + m) with
    | Or.inl ht => by rw [strict_upper_pow_zero C hU m i t ht, C.zero_mul]
    | Or.inr ht => by rw [hU t j (Nat.le_trans (Nat.le_of_lt_succ hlt) ht), C.mul_zero]

theorem nilpotent_strict_upper {R : Type} (C : CommRing R) {k : Nat} {N : Mat R (k + 1)}
    (hU : StrictUpper C N) (i j : Fin (k + 1)) : matPow C N (k + 1) i j = C.zero :=
  strict_upper_pow_zero C hU (k + 1) i j (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left (k + 1) i.val))

private theorem neumann_telescope {R : Type} (C : CommRing R) {n : Nat} (N : Mat R n) :
    ∀ m i j, matMul C (matSub C (matId C n) N) (neumannSum C N m) i j = sub C (matId C n i j) (matPow C N (m + 1) i j) ∧
      matMul C (neumannSum C N m) (matSub C (matId C n) N) i j = sub C (matId C n i j) (matPow C N (m + 1) i j)
  | 0, i, j => by have h1 : matPow C N 1 i j = N i j := finSum_delta_l C i (fun t => N t j); rw [h1]; exact ⟨finSum_delta_r C j _, finSum_delta_l C i _⟩
  | m + 1, i, j => by
    have ih := neumann_telescope C N m i j
    have hSt : ∀ a b c : R, C.add (sub C a b) (sub C b c) = sub C a c := fun a b c => by
      change C.add (sub C a b) (C.add b (C.neg c)) = _; rw [← C.add_assoc, add_sub_cancel]; rfl
    refine ⟨?_, ?_⟩
    · change finSum C (fun t => C.mul (matSub C (matId C n) N i t) (C.add (neumannSum C N m t j) (matPow C N (m + 1) t j))) = _
      rw [finSum_congr C (fun _ => C.mul_add _ _ _), finSum_add]
      change C.add (matMul C (matSub C (matId C n) N) (neumannSum C N m) i j) _ = _
      rw [ih.1, subId_vec]; change C.add _ (sub C _ (matMul C N (matPow C N (m + 1)) i j)) = _
      rw [matPow_comm_step C N (m + 1) i j]; exact hSt _ _ _
    · change finSum C (fun t => C.mul (C.add (neumannSum C N m i t) (matPow C N (m + 1) i t)) (matSub C (matId C n) N t j)) = _
      rw [finSum_congr C (fun _ => C.add_mul _ _ _), finSum_add]
      change C.add (matMul C (neumannSum C N m) (matSub C (matId C n) N) i j) (matMul C (matPow C N (m + 1)) (matSub C (matId C n) N) i j) = _
      rw [ih.2, subId_mul_r]; exact hSt _ _ _

theorem neumann_inverse {R : Type} (C : CommRing R) {k : Nat} {N : Mat R (k + 1)}
    (hU : StrictUpper C N) (i j : Fin (k + 1)) :
    matMul C (matSub C (matId C (k + 1)) N) (neumannSum C N k) i j = matId C (k + 1) i j ∧
    matMul C (neumannSum C N k) (matSub C (matId C (k + 1)) N) i j = matId C (k + 1) i j := by
  have ht := neumann_telescope C N k i j; rw [nilpotent_strict_upper C hU i j] at ht
  have hSub0 : ∀ a, sub C a C.zero = a := fun a => by unfold sub; rw [← neg_eq C (C.add_zero C.zero), C.add_zero]
  rw [hSub0] at ht; exact ht

theorem neumann_eq_id_add_pathSum {R : Type} (C : CommRing R) {n : Nat} (N : Mat R n) :
    ∀ m i j, neumannSum C N m i j = C.add (matId C n i j) (pathSum C N m i j)
  | 0, _, _ => (C.add_zero _).symm
  | m + 1, i, j => by change C.add (neumannSum C N m i j) _ = C.add _ (C.add _ _); rw [neumann_eq_id_add_pathSum C N m i j, C.add_assoc]

def altSign {R : Type} (C : CommRing R) : Nat → R | 0 => C.one | n + 1 => C.neg (altSign C n)
def skipRow : ∀ {n : Nat}, Fin (n + 1) → Fin n → Fin (n + 1)
  | _, ⟨0, _⟩, i => i.succ | _ + 1, ⟨_ + 1, _⟩, ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | _ + 1, ⟨r + 1, hr⟩, ⟨i + 1, hi⟩ => (skipRow ⟨r, Nat.lt_of_succ_lt_succ hr⟩ ⟨i, Nat.lt_of_succ_lt_succ hi⟩).succ
private theorem skipRow_zero : ∀ {n : Nat} (i : Fin n), skipRow ⟨0, Nat.zero_lt_succ n⟩ i = i.succ
  | 0, i => Fin.elim0 i | _ + 1, _ => rfl
def minorCol0 {R : Type} {n : Nat} (M : Mat R (n + 1)) (row : Fin (n + 1)) : Mat R n := fun r c => M (skipRow row r) c.succ
def det {R : Type} (C : CommRing R) : ∀ {n : Nat}, Mat R n → R
  | 0, _ => C.one | _ + 1, M => finSum C (fun r => C.mul (altSign C r.val) (C.mul (M r ⟨0, Nat.zero_lt_succ _⟩) (det C (minorCol0 M r))))
def abpDetMatrix {R : Type} (C : CommRing R) {k : Nat} (N : Mat R (k + 1)) : Mat R k :=
  fun r c => match natEq r.val (c.val + 1) with | true => C.neg C.one | false => N ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ c.succ
def shift1 {R : Type} {k : Nat} (N : Mat R (k + 1)) : Mat R k := fun i j => N i.succ j.succ
def skip1 {R : Type} {k : Nat} (N : Mat R (k + 2)) : Mat R (k + 1) :=
  fun i j => N (skipRow ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ i) (skipRow ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ j)

private theorem det_congr {R : Type} (C : CommRing R) :
    ∀ {n : Nat} {A B : Mat R n}, (∀ r c, A r c = B r c) → det C A = det C B
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => finSum_congr C (fun r => by
      rw [h r ⟨0, Nat.zero_lt_succ _⟩]; exact congrArg (fun x => C.mul (altSign C r.val) (C.mul _ x)) (det_congr C (fun a b => h (skipRow r a) b.succ)))

private theorem inv_vec_unique {R : Type} (C : CommRing R) {k : Nat} {N : Mat R (k + 1)}
    (hU : StrictUpper C N) (v : Fin (k + 1) → R)
    (hv : ∀ i, sub C (v i) (finSum C (fun t => C.mul (N i t) (v t))) = delta C i.val k) :
    ∀ i, v i = neumannSum C N k i ⟨k, Nat.lt_succ_self k⟩ := fun i => by
  have hL : finSum C (fun r => C.mul (neumannSum C N k i r) (sub C (v r) (finSum C (fun t => C.mul (N r t) (v t))))) = v i := by
    rw [finSum_congr C (fun r => by rw [← subId_vec C N r v, finSum_mul_l]), finSum_comm]
    refine Eq.trans (finSum_congr C fun t => ?_) (finSum_delta_l C i v)
    rw [finSum_congr C (fun r => (C.mul_assoc _ _ _).symm), ← finSum_mul_r]
    exact congrArg (fun x => C.mul x (v t)) ((neumann_inverse C hU i t).2)
  rw [← hL, finSum_congr C (fun r => by rw [hv r])]
  exact finSum_delta_r C ⟨k, Nat.lt_succ_self k⟩ (fun r => neumannSum C N k i r)

theorem abp_determinant_simulation {R : Type} (C : CommRing R) :
    ∀ (m : Nat) (N : Mat R (m + 2)), StrictUpper C N →
      det C (abpDetMatrix C N) = neumannSum C N (m + 1) ⟨0, Nat.zero_lt_succ _⟩ ⟨m + 1, Nat.lt_succ_self _⟩ ∧
      det C (abpDetMatrix C N) = pathSum C N (m + 1) ⟨0, Nat.zero_lt_succ _⟩ ⟨m + 1, Nat.lt_succ_self _⟩
  | 0, N, _ => by
    have hDet : det C (abpDetMatrix C N) = N ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ := by
      change C.add (C.mul C.one (C.mul (N ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) C.one)) C.zero = _; rw [C.mul_one, C.one_mul, C.add_zero]
    have hP : pathSum C N 1 ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = N ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ := by
      change C.add C.zero (matPow C N 1 ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩) = _; rw [C.zero_add]; exact finSum_delta_l C ⟨0, Nat.zero_lt_succ 1⟩ (fun t => N t ⟨1, Nat.lt_succ_self 1⟩)
    have hN : neumannSum C N 1 ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ = N ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ := by
      rw [neumann_eq_id_add_pathSum, hP]; change C.add C.zero _ = _; rw [C.zero_add]
    rw [hDet, hP, hN]; exact ⟨rfl, rfl⟩
  | m + 1, N, hU => by
    have hShU : StrictUpper C (shift1 N) := fun i j hle => hU i.succ j.succ (Nat.succ_le_succ hle)
    have hSkU : StrictUpper C (skip1 N) := fun ⟨iv, _⟩ ⟨jv, _⟩ hle => by
      cases iv with
      | zero => cases jv with | zero => exact hU _ _ Nat.le.refl | succ _ => exact False.elim (Nat.not_succ_le_zero _ hle)
      | succ _ => cases jv with | zero => exact hU _ _ (Nat.zero_le _) | succ _ => exact hU _ _ (Nat.succ_le_succ hle)
    have ihSh := (abp_determinant_simulation C m (shift1 N) hShU).1
    have ihSk := (abp_determinant_simulation C m (skip1 N) hSkU).1
    let z0 : Fin (m + 3) := ⟨0, Nat.zero_lt_succ _⟩; let z1 : Fin (m + 3) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩; let zk : Fin (m + 3) := ⟨m + 2, Nat.lt_succ_self _⟩
    have hDetRec : det C (abpDetMatrix C N) = C.add (C.mul (N z0 z1) (det C (abpDetMatrix C (shift1 N)))) (det C (abpDetMatrix C (skip1 N))) := by
      have hRest : finSum C (fun r : Fin m => C.mul (altSign C r.succ.succ.val) (C.mul (abpDetMatrix C N r.succ.succ ⟨0, Nat.zero_lt_succ _⟩) (det C (minorCol0 (abpDetMatrix C N) r.succ.succ)))) = C.zero :=
        finSum_zero C fun r => by
          have hZ : abpDetMatrix C N r.succ.succ ⟨0, Nat.zero_lt_succ _⟩ = C.zero := hU ⟨r.val + 2, Nat.lt_succ_of_lt r.succ.succ.isLt⟩ z1 (Nat.succ_le_succ (Nat.zero_le _))
          rw [hZ, C.zero_mul, C.mul_zero]
      have hMin1 : det C (minorCol0 (abpDetMatrix C N) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) = det C (abpDetMatrix C (skip1 N)) :=
        det_congr C fun ⟨rv, hr⟩ c => by
          cases rv with
          | zero => rfl
          | succ r' =>
            have hSr : skipRow ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ⟨r' + 1, hr⟩ = ⟨r' + 2, Nat.succ_lt_succ hr⟩ :=
              congrArg Fin.succ (skipRow_zero ⟨r', Nat.lt_of_succ_lt_succ hr⟩)
            unfold minorCol0; rw [hSr]; rfl
      change C.add (C.mul C.one (C.mul (N z0 z1) (det C (abpDetMatrix C (shift1 N)))))
        (C.add (C.mul (C.neg C.one) (C.mul (C.neg C.one) (det C (minorCol0 (abpDetMatrix C N) ⟨1, _⟩))))
          (finSum C (fun r : Fin m => C.mul (altSign C r.succ.succ.val) (C.mul (abpDetMatrix C N r.succ.succ ⟨0, Nat.zero_lt_succ _⟩) (det C (minorCol0 (abpDetMatrix C N) r.succ.succ)))))) = _
      rw [hRest, C.add_zero, C.one_mul, ← C.mul_assoc, neg_mul_l, C.one_mul, neg_neg_id, C.one_mul, hMin1]
    have hS0 : neumannSum C N (m + 2) z0 zk = C.add (C.mul (N z0 z1) (neumannSum C N (m + 2) z1 zk))
        (finSum C (fun t : Fin (m + 1) => C.mul (N z0 t.succ.succ) (neumannSum C N (m + 2) t.succ.succ zk))) := by
      have hInv0 := (neumann_inverse C hU z0 zk).1
      change finSum C (fun t => C.mul (matSub C (matId C (m + 3)) N z0 t) (neumannSum C N (m + 2) t zk)) = C.zero at hInv0
      rw [subId_vec] at hInv0
      have hEq := congrArg (fun x => C.add x (finSum C (fun t => C.mul (N z0 t) (neumannSum C N (m + 2) t zk)))) hInv0
      rw [add_sub_cancel, C.zero_add] at hEq; change _ = C.add (C.mul (N z0 z0) _) _ at hEq
      rw [hU z0 z0 Nat.le.refl, C.zero_mul, C.zero_add] at hEq; exact hEq
    have hVSh : neumannSum C N (m + 2) z1 zk = neumannSum C (shift1 N) (m + 1) ⟨0, Nat.zero_lt_succ _⟩ ⟨m + 1, Nat.lt_succ_self _⟩ :=
      inv_vec_unique C hShU (fun i => neumannSum C N (m + 2) i.succ zk) (fun i => by
        have hInv := (neumann_inverse C hU i.succ zk).1
        change finSum C (fun t => C.mul (matSub C (matId C (m + 3)) N i.succ t) (neumannSum C N (m + 2) t zk)) = delta C i.val (m + 1) at hInv
        rw [subId_vec] at hInv
        have h0 : finSum C (fun t => C.mul (N i.succ t) (neumannSum C N (m + 2) t zk)) = finSum C (fun t : Fin (m + 2) => C.mul (shift1 N i t) (neumannSum C N (m + 2) t.succ zk)) := by
          change C.add (C.mul (N i.succ z0) _) _ = _; rw [hU i.succ z0 (Nat.zero_le _), C.zero_mul, C.zero_add]; rfl
        rw [h0] at hInv; exact hInv) ⟨0, Nat.zero_lt_succ _⟩
    let u0 : R := finSum C (fun t : Fin (m + 1) => C.mul (N z0 t.succ.succ) (neumannSum C N (m + 2) t.succ.succ zk))
    let uVec : Fin (m + 2) → R := fun i => match i with | ⟨0, _⟩ => u0 | ⟨r + 1, hr⟩ => neumannSum C N (m + 2) ⟨r + 2, Nat.succ_lt_succ hr⟩ zk
    have hVSk : u0 = neumannSum C (skip1 N) (m + 1) ⟨0, Nat.zero_lt_succ _⟩ ⟨m + 1, Nat.lt_succ_self _⟩ :=
      inv_vec_unique C hSkU uVec (fun ⟨iv, hi⟩ => by
        cases iv with
        | zero => change sub C u0 (C.add (C.mul (N z0 z0) u0) u0) = C.zero; rw [hU z0 z0 Nat.le.refl, C.zero_mul, C.zero_add]; exact C.add_neg u0
        | succ r =>
          have hInv := (neumann_inverse C hU ⟨r + 2, Nat.succ_lt_succ hi⟩ zk).1
          change finSum C (fun t => C.mul (matSub C (matId C (m + 3)) N ⟨r + 2, Nat.succ_lt_succ hi⟩ t) (neumannSum C N (m + 2) t zk)) = delta C (r + 1) (m + 1) at hInv
          rw [subId_vec] at hInv
          have h0 : finSum C (fun t => C.mul (N ⟨r + 2, Nat.succ_lt_succ hi⟩ t) (neumannSum C N (m + 2) t zk)) = finSum C (fun t : Fin (m + 2) => C.mul (skip1 N ⟨r + 1, hi⟩ t) (uVec t)) := by
            change C.add (C.mul (N ⟨r + 2, _⟩ z0) _) (C.add (C.mul (N ⟨r + 2, _⟩ z1) _) _) = C.add (C.mul (N ⟨r + 2, _⟩ z0) u0) _
            rw [hU ⟨r + 2, _⟩ z0 (Nat.zero_le _), hU ⟨r + 2, _⟩ z1 (Nat.succ_le_succ (Nat.zero_le _)), C.zero_mul, C.zero_mul, C.zero_mul, C.zero_add, C.zero_add, C.zero_add]; rfl
          rw [h0] at hInv; exact hInv) ⟨0, Nat.zero_lt_succ _⟩
    have hMain : det C (abpDetMatrix C N) = neumannSum C N (m + 2) z0 zk := by rw [hDetRec, ihSh, ihSk, hS0, hVSh, ← hVSk]
    refine ⟨hMain, ?_⟩; rw [hMain, neumann_eq_id_add_pathSum]; change C.add C.zero _ = _; rw [C.zero_add]
structure RingLimit {R : Type} (C : CommRing R) where
  Conv : (Nat → R) → R → Prop
  const : ∀ c, Conv (fun _ => c) c
  add : ∀ {a b x y}, Conv a x → Conv b y → Conv (fun m => C.add (a m) (b m)) (C.add x y)
  mul : ∀ {a b x y}, Conv a x → Conv b y → Conv (fun m => C.mul (a m) (b m)) (C.mul x y)
  congr : ∀ {a b x}, (∀ m, a m = b m) → Conv a x → Conv b x
private theorem finSum_preserves_conv {R : Type} {C : CommRing R} (L : RingLimit C) :
    ∀ {n : Nat} {f : Nat → Fin n → R} {g : Fin n → R}, (∀ i, L.Conv (fun m => f m i) (g i)) → L.Conv (fun m => finSum C (f m)) (finSum C g)
  | 0, _, _, _ => L.const C.zero | _ + 1, _, _, h => L.add (h ⟨0, Nat.zero_lt_succ _⟩) (finSum_preserves_conv L (fun i => h i.succ))
theorem det_preserves_conv {R : Type} {C : CommRing R} (L : RingLimit C) :
    ∀ {n : Nat} {M : Nat → Mat R n} {M_lim : Mat R n}, (∀ r c, L.Conv (fun m => M m r c) (M_lim r c)) → L.Conv (fun m => det C (M m)) (det C M_lim)
  | 0, _, _, _ => L.const C.one | _ + 1, _, _, h => finSum_preserves_conv L fun r => L.mul (L.const (altSign C r.val)) (L.mul (h r ⟨0, _⟩) (det_preserves_conv L (fun _ _ => h _ _)))

theorem abp_border_det_closure {R : Type} {C : CommRing R} (L : RingLimit C) {m : Nat}
    (N : Nat → Mat R (m + 2)) (hU : ∀ t, StrictUpper C (N t)) :
    (∀ target, L.Conv (fun t => pathSum C (N t) (m + 1) ⟨0, Nat.zero_lt_succ _⟩ ⟨m + 1, Nat.lt_succ_self _⟩) target →
      L.Conv (fun t => det C (abpDetMatrix C (N t))) target) ∧
    (∀ N_lim, StrictUpper C N_lim → (∀ i j, L.Conv (fun t => N t i j) (N_lim i j)) →
      L.Conv (fun t => det C (abpDetMatrix C (N t))) (pathSum C N_lim (m + 1) ⟨0, Nat.zero_lt_succ _⟩ ⟨m + 1, Nat.lt_succ_self _⟩)) := by
  refine ⟨fun target hConv => L.congr (fun t => ((abp_determinant_simulation C m (N t) (hU t)).2).symm) hConv, ?_⟩
  intro N_lim hULim hEntry; rw [← (abp_determinant_simulation C m N_lim hULim).2]
  exact det_preserves_conv L fun r c => by
    unfold abpDetMatrix; cases natEq r.val (c.val + 1) with | true => exact L.const (C.neg C.one) | false => exact hEntry _ _

end OvernightDualTrack.LayeredAbpDeterminantSimulation
