/- Standalone field calculations. The first three namespaces are extracts
   of the staged Round 67 sources. New results start in SignedCentroid. -/
namespace TreeCarry
theorem cancel {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

theorem cancelLeft {a b c : Nat} (h : c+a ≤ c+b) : a ≤ b := by
  rw [Nat.add_comm c a,Nat.add_comm c b] at h
  exact cancel h

theorem radixLt {i j m n : Nat} (a : i < m) (b : j < n) : i*n+j < m*n := by
  have u := Nat.mul_le_mul_right n (show i+1 ≤ m from a)
  rw [Nat.succ_mul] at u
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left b _) u

theorem radixUnique {i j u v n : Nat} (a : j < n) (b : v < n)
    (h : i*n+j=u*n+v) : i=u ∧ j=v := by
  have e : i=u := by
    cases Nat.lt_or_ge i u with
    | inl lt =>
      have x := radixLt lt a
      rw [h] at x
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) x)
    | inr le =>
      cases Nat.lt_or_ge u i with
      | inl lt =>
        have x := radixLt lt b
        rw [← h] at x
        exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) x)
      | inr ge => exact Nat.le_antisymm ge le
  rw [e] at h
  exact ⟨e,Nat.le_antisymm (cancelLeft (Nat.le_of_eq h)) (cancelLeft (Nat.le_of_eq h.symm))⟩

end TreeCarry

namespace OrderCounting
abbrev V := Nat → Nat
abbrev M := Nat → V

def mass (v : V) : Nat → Nat
  | 0 => 0
  | n+1 => mass v n + v n

theorem assoc (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ n ih => exact (congrArg (· + a*b) ih).trans (Nat.mul_add a (b*n) b).symm

theorem swap (a b c : Nat) : a*(b*c)=b*(a*c) := by rw [← assoc,Nat.mul_comm a b,assoc]

theorem remove {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ n ih => exact ih (Nat.le_of_succ_le_succ h)

theorem compare {n : Nat} {f g : V} (h : ∀ i, i<n → f i≤g i) : mass f n≤mass g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.add_le_add (ih fun i u => h i (Nat.lt_trans u (Nat.lt_succ_self _))) (h _ (Nat.lt_succ_self _))

theorem flat (n x : Nat) : mass (fun _ => x) n=n*x := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ k ih =>
    change mass (fun _ => x) k+x=(k+1)*x
    rw [ih,Nat.succ_mul]

theorem scale (n x : Nat) (f : V) :
    mass (fun i => x*f i) n=x*mass f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change mass (fun i => x*f i) k+x*f k=x*(mass f k+f k)
    rw [ih,Nat.mul_add]

theorem together (n : Nat) (f g : V) :
    mass (fun i => f i + g i) n=mass f n+mass g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change mass (fun i => f i+g i) k+(f k+g k)=mass f k+f k+(mass g k+g k)
    rw [ih,Nat.add_assoc,Nat.add_left_comm (mass g k),← Nat.add_assoc]

theorem transpose (A : M) (k n : Nat) :
    mass (fun i => mass (A i) n) k=mass (fun j => mass (fun i => A i j) k) n := by
  induction k with
  | zero =>
    change 0=mass (fun _ => 0) n
    rw [flat,Nat.mul_zero]
  | succ k ih =>
    change mass (fun i => mass (A i) n) k+mass (A k) n=
      mass (fun j => mass (fun i => A i j) k + A k j) n
    rw [ih,together]

def two : Nat → Nat
  | 0 => 1
  | n+1 => two n * 2

theorem product (a b : Nat) : two (a+b)=two a*two b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ k ih =>
    change two (a+k)*2=two a*(two k*2)
    rw [ih,assoc]

theorem pos (n : Nat) : 0<two n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (by decide : 0<2)

theorem increasing {a b : Nat} (p : a≤b) : two a≤two b := by
  induction p with
  | refl => exact Nat.le_refl _
  | step _ u =>
    apply Nat.le_trans u
    change _ ≤ _*2
    rw [Nat.mul_two]
    exact Nat.le_add_right _ _

end OrderCounting

namespace FiberRank

def Into (n d : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, i < n → f i < d) ∧
  (∀ i j, i < n → j < n → f i = f j → i = j)

theorem finitePick (n : Nat) (P : Nat → Nat → Prop) (h : ∀ i, i < n → ∃ c, P i c) :
    ∃ f : Nat → Nat, ∀ i, i < n → P i (f i) := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun _ u => nomatch u⟩
  | succ n ih =>
    obtain ⟨g,a⟩ := ih (fun i u => h i (Nat.lt_trans u (Nat.lt_succ_self _)))
    obtain ⟨c,b⟩ := h n (Nat.lt_succ_self _)
    refine ⟨fun i => if i = n then c else g i, ?_⟩
    intro i hi
    change P i (if i = n then c else g i)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl lt => rw [ite_eq_right (Nat.ne_of_lt lt)]; exact a i lt
    | inr eq => rw [eq,ite_eq_left rfl]; exact b

variable {X Y K : Type} {r d : Nat} {L : X → K} {R : Y → K}

def exch (i j z : Nat) := if z = i then j else if z = j then i else z

theorem twice (i j z : Nat) : exch i j (exch i j z) = z := by
  have p : exch i j i = j := ite_eq_left rfl
  have q : exch i j j = i := by
    unfold exch
    by_cases a : j = i
    · rw [a,ite_eq_left rfl]
    · rw [ite_eq_right a,ite_eq_left rfl]
  by_cases u : z = i
  · rw [u,p,q]
  by_cases v : z = j
  · rw [v,q,p]
  have b : exch i j z = z := by unfold exch; rw [ite_eq_right u,ite_eq_right v]
  rw [b,b]

theorem swapInto {i j n : Nat} (a : i < n) (b : j < n) : Into n n (exch i j) := by
  constructor
  · intro z u
    unfold exch
    split
    · exact b
    split
    · exact a
    · exact u
  · intro z t _ _ e
    have s := congrArg (exch i j) e
    rw [twice,twice] at s
    exact s

structure Scalars (F : Type) where
  z : F
  o : F
  add : F → F → F
  mul : F → F → F
  neg : F → F
  inv : F → F
  nz : z ≠ o
  test : ∀ x, Decidable (x = z)
  aa : ∀ a b c, add (add a b) c = add a (add b c)
  ac : ∀ a b, add a b = add b a
  az : ∀ a, add a z = a
  an : ∀ a, add a (neg a) = z
  ma : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mc : ∀ a b, mul a b = mul b a
  mz : ∀ a, mul a z = z
  mo : ∀ a, mul a o = a
  mi : ∀ a, a ≠ z → mul (inv a) a = o
  dist : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

variable {F : Type} (S : Scalars F)

def dot (a b : Nat → F) : Nat → F
  | 0 => S.z
  | m+1 => S.add (dot a b m) (S.mul (a m) (b m))

theorem groupFour (a b c e : F) :
    S.add (S.add a b) (S.add c e) = S.add (S.add a c) (S.add b e) := by
  rw [S.aa, ← S.aa b c, S.ac b c,S.aa c b,← S.aa]

theorem axpy (a b v : Nat → F) (c : F) (n : Nat) :
    dot S (fun i => S.add (a i) (S.mul c (b i))) v n =
    S.add (dot S a v n) (S.mul c (dot S b v n)) := by
  induction n with
  | zero =>
    change S.z = S.add S.z (S.mul c S.z)
    rw [S.mz,S.az]
  | succ n ih =>
    rw [dot,dot,dot,ih,S.mc (S.add (a n) _),S.dist (v n),S.mc (v n) (a n),
        S.mc (v n),S.ma,S.dist c (dot S b v n),groupFour]

theorem dropLast {a b : Nat → F} {n : Nat} (h : a n = S.z) :
    dot S a b n = dot S a b (n+1) := by
  change dot S a b n = S.add (dot S a b n) (S.mul (a n) (b n))
  rw [h,S.mc,S.mz,S.az]

theorem pivot (a : Nat → F) (n : Nat) :
    (∀ i, i < n → a i = S.z) ∨ ∃ i, i < n ∧ a i ≠ S.z := by
  induction n with
  | zero => exact Or.inl fun _ t => nomatch t
  | succ n ih =>
    cases ih with
    | inr u =>
      obtain ⟨i,h,p⟩ := u
      exact Or.inr ⟨i,Nat.lt_trans h (Nat.lt_succ_self _),p⟩
    | inl u =>
      cases S.test (a n) with
      | isFalse ne => exact Or.inr ⟨n,Nat.lt_succ_self _,ne⟩
      | isTrue e =>
        left
        intro i h
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
        | inl t => exact u i t
        | inr t => rw [t]; exact e

theorem independent (A B : Nat → Nat → F)
    (yes : ∀ i, i < r → dot S (A i) (B i) d = S.o)
    (no : ∀ i j, i < r → j < r → i ≠ j → dot S (A i) (B j) d = S.z) :
    r ≤ d := by
  induction d generalizing A B r with
  | zero =>
    cases r with
    | zero => exact Nat.zero_le _
    | succ k => exact False.elim (S.nz (yes k (Nat.lt_succ_self _)))
  | succ d ih =>
    cases r with
    | zero => exact Nat.zero_le _
    | succ k =>
      cases pivot S (fun i => A i d) (k+1) with
      | inl u =>
        have e : k+1 ≤ d := ih A B
          (fun i h => (dropLast S (u i h)).trans (yes i h))
          (fun i j l t ne => (dropLast S (u i l)).trans (no i j l t ne))
        exact Nat.le_trans e (Nat.le_succ _)
      | inr found =>
        obtain ⟨p,hp,hneq⟩ := found
        let f := exch p k
        have inj : Into (k+1) (k+1) f := swapInto hp (Nat.lt_succ_self _)
        have widen : ∀ i, i < k → i < k+1 := fun _ t => Nat.lt_trans t (Nat.lt_succ_self _)
        have keep : ∀ i, i < k → f i < k+1 := fun i u => inj.1 i (widen i u)
        have avoid : ∀ i, i < k → p ≠ f i := by
          intro i hi e
          have e0 : f p = k := ite_eq_left rfl
          have h : i = k := by
            have t := twice p k i
            change f (f i) = i at t
            rw [← e,e0] at t
            exact t.symm
          exact Nat.ne_of_lt hi h
        let c := fun i => S.mul (S.neg (A (f i) d)) (S.inv (A p d))
        let U := fun i j => S.add (A (f i) j) (S.mul (c i) (A p j))
        let V := fun j => B (f j)
        have zero : ∀ i, U i d = S.z := by
          intro i
          unfold U c
          rw [S.ma,S.mi _ hneq,S.mo,S.an]
        have reduction : ∀ i j, j < k → dot S (U i) (V j) d =
            dot S (A (f i)) (B (f j)) (d+1) := by
          intro i j hj
          rw [dropLast S (zero i)]
          unfold U V
          rw [axpy,no p (f j) hp (keep j hj) (avoid j hj),S.mz,S.az]
        apply Nat.succ_le_succ
        apply ih U V
        · intro i hi
          rw [reduction i i hi, yes _ (keep i hi)]
        · intro i j hi hj ne
          rw [reduction i j hj]
          exact no _ _ (keep i hi) (keep j hj)
            (fun e => ne (inj.2 i j (widen i hi) (widen j hj) e))

def delta {D : Type} [DecidableEq D] (x y : D) := if x=y then S.o else S.z

theorem allZero (u v : Nat → F) (n : Nat) (h : ∀ i, i < n → S.mul (u i) (v i) = S.z) :
    dot S u v n = S.z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,ih (fun i t => h i (Nat.lt_trans t (Nat.lt_succ_self _))),
       h n (Nat.lt_succ_self _),S.az]

theorem oneTerm (u v : Nat → F) (i n : Nat) (hi : i < n)
    (a : S.mul (u i) (v i) = S.o) (b : ∀ j, j < n → j ≠ i → S.mul (u j) (v j) = S.z) :
    dot S u v n = S.o := by
  induction n with
  | zero => nomatch hi
  | succ n ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl h =>
      rw [dot,ih h (fun j t => b j (Nat.lt_trans t (Nat.lt_succ_self _))),
        b n (Nat.lt_succ_self _) (Ne.symm (Nat.ne_of_lt h)),S.az]
    | inr h =>
      rw [h] at a b
      rw [dot,allZero S u v n (fun j t => b j (Nat.lt_trans t (Nat.lt_succ_self _))
        (Nat.ne_of_lt t)),a,S.ac,S.az]

def reduceRow (A B : Nat → Nat → F) (d : Nat) : Nat → (Nat → F) → Nat → F
  | 0, u => u
  | k+1, u => reduceRow A B d k
      (fun l => S.add (u l) (S.mul (S.neg (dot S u (B k) d)) (A k l)))

theorem lowerClear (A B : Nat → Nat → F)
    (diag : ∀ i, i<r → dot S (A i) (B i) d=S.o)
    (above : ∀ i j, i<j → j<r → dot S (A i) (B j) d=S.z)
    (u : Nat → F) (k j : Nat) (small : k≤r) (hj : j<r) :
    (j<k → dot S (reduceRow S A B d k u) (B j) d=S.z) ∧
    (k≤j → dot S (reduceRow S A B d k u) (B j) d=dot S u (B j) d) := by
  induction k generalizing u with
  | zero => exact ⟨(fun h => nomatch h),fun _ => rfl⟩
  | succ k ih =>
    let v:=fun l => S.add (u l) (S.mul (S.neg (dot S u (B k) d)) (A k l))
    have h:=ih v (Nat.le_trans (Nat.le_succ k) small)
    change (j<k+1 → dot S (reduceRow S A B d k v) (B j) d=S.z) ∧
      (k+1≤j → dot S (reduceRow S A B d k v) (B j) d=dot S u (B j) d)
    constructor
    · intro t
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with
      | inl lt => exact h.1 lt
      | inr e =>
        rw [h.2 (Nat.le_of_eq e.symm),e]
        unfold v
        rw [axpy,diag k small,S.mo,S.an]
    · intro t
      rw [h.2 (Nat.le_trans (Nat.le_succ _) t)]
      unfold v
      rw [axpy,above k j t hj,S.mz,S.az]

theorem triangleBound (A B : Nat → Nat → F)
    (diag : ∀ i, i<r → dot S (A i) (B i) d=S.o)
    (above : ∀ i j, i<j → j<r → dot S (A i) (B j) d=S.z) :
    r≤d := by
  apply independent S (fun i => reduceRow S A B d i (A i)) B
  · intro i hi
    exact ((lowerClear S A B diag above _ _ i (Nat.le_of_lt hi) hi).2 (Nat.le_refl i)).trans (diag i hi)
  · intro i j hi hj ne
    have g:=lowerClear S A B diag above (A i) i j (Nat.le_of_lt hi) hj
    cases Nat.lt_or_ge j i with
    | inl lt => exact g.1 lt
    | inr le =>
      have lt: i<j := (Nat.lt_or_eq_of_le le).resolve_right ne
      exact (g.2 le).trans (above i j lt hj)

def LinearCost (E : X → Y → Prop) (d : Nat) :=
  ∃ A : X → Nat → F, ∃ B : Y → Nat → F, ∀ x y,
    (E x y → dot S (A x) (B y) d = S.o) ∧ (¬ E x y → dot S (A x) (B y) d = S.z)

theorem dotDelta (a : Nat → F) (i n : Nat) (u : i<n) :
    dot S a (delta S i) n = a i := by
  induction n with
  | zero => nomatch u
  | succ k ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with
    | inl h =>
      rw [dot,ih h,delta,ite_eq_right (Nat.ne_of_lt h),S.mz,S.az]
    | inr h =>
      rw [h,dot,allZero S a (delta S k) k (by
        intro l hl
        rw [delta,ite_eq_right (Ne.symm (Nat.ne_of_lt hl)),S.mz])]
      rw [delta,ite_eq_left rfl,S.mo,S.ac,S.az]

theorem dotRightPlus (a b c : Nat → F) (n : Nat) :
    dot S a (fun k => S.add (b k) (c k)) n = S.add (dot S a b n) (dot S a c n) := by
  induction n with
  | zero => exact (S.az _).symm
  | succ k ih => rw [dot,dot,dot,ih,S.dist,groupFour]

end FiberRank

namespace SignedCentroid
open FiberRank OrderCounting
variable {F X Y Z : Type} (S : Scalars F) {d r k n M : Nat}

def Linear (T : X → Y → F) (d : Nat) : Prop :=
  ∃ A : X → Nat → F, ∃ B : Y → Nat → F, ∀ x y, dot S (A x) (B y) d = T x y

def Exact (T : X → Y → F) (E : X → Y → Prop) :=
  ∀ x y, (E x y → T x y = S.o) ∧ (¬ E x y → T x y = S.z)

theorem dotRestrict (a b c e : Nat → F) (d : Nat)
    (same : ∀ i, i<d → S.mul (a i) (b i) = S.mul (c i) (e i)) :
    dot S a b d = dot S c e d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [dot,dot,ih (fun i t => same i (Nat.lt_trans t (Nat.lt_succ_self _))),
        same _ (Nat.lt_succ_self _)]

theorem dotComm (a b : Nat → F) (d : Nat) : dot S a b d = dot S b a d :=
  dotRestrict S _ _ _ _ _ (fun _ _ => S.mc _ _)

theorem dotScaled (a b : Nat → F) (u : F) (d : Nat) :
    dot S (fun i => S.mul u (a i)) b d = S.mul u (dot S a b d) := by
  induction d with
  | zero => exact (S.mz _).symm
  | succ d ih => rw [dot,dot,ih,S.ma,S.dist]

theorem zeroAdd (u : F) : S.add S.z u = u := (S.ac _ _).trans (S.az _)
theorem oneMul (u : F) : S.mul S.o u = u := (S.mc _ _).trans (S.mo _)
theorem zeroMul (u : F) : S.mul S.z u = S.z := (S.mc _ _).trans (S.mz _)

theorem negMul (u v : F) : S.mul (S.neg u) v = S.neg (S.mul u v) := by
  have h : S.add (S.mul u v) (S.mul (S.neg u) v) = S.z := by
    rw [S.mc u v,S.mc (S.neg u) v,← S.dist,S.an,S.mz]
  calc
    S.mul (S.neg u) v = S.add S.z (S.mul (S.neg u) v) := (zeroAdd S _).symm
    _ = S.add (S.add (S.neg (S.mul u v)) (S.mul u v)) (S.mul (S.neg u) v) := by
      rw [S.ac (S.neg _),S.an]
    _ = S.neg (S.mul u v) := by rw [S.aa,h,S.az]

theorem negZero : S.neg S.z = S.z := (zeroAdd S _).symm.trans (S.an _)

theorem difference (a b c : Nat → F) (d : Nat) :
    dot S a (fun j => S.add (b j) (S.neg (c j))) d =
      S.add (dot S a b d) (S.neg (dot S a c d)) := by
  rw [dotRightPlus]
  apply congrArg (S.add _)
  rw [dotComm S a, dotComm S a]
  have g := dotScaled S c a (S.neg S.o) d
  rw [negMul,oneMul] at g
  refine Eq.trans ?_ g
  apply dotRestrict
  intro i _
  rw [negMul S S.o,oneMul]

def put (u : Nat → F) (a : F) (d i : Nat) := if i=d then a else u i

theorem growDot (u v : Nat → F) (x y : F) (d : Nat) :
    dot S (put u x d) (put v y d) (d+1) = S.add (dot S u v d) (S.mul x y) := by
  rw [dot]
  have h : dot S (put u x d) (put v y d) d = dot S u v d := by
    apply dotRestrict
    intro i hi
    unfold put
    rw [ite_eq_right (Nat.ne_of_lt hi),ite_eq_right (Nat.ne_of_lt hi)]
  rw [h,put,put,ite_eq_left rfl,ite_eq_left rfl]

theorem plusChannel {T : X → Y → F} (H : Linear S T d) (u : X → F) (v : Y → F) :
    Linear S (fun x y => S.add (T x y) (S.mul (u x) (v y))) (d+1) := by
  obtain ⟨A,B,e⟩ := H
  refine ⟨fun x => put (A x) (u x) d,fun y => put (B y) (v y) d,?_⟩
  intro x y
  rw [growDot,e]

theorem zeroLinear : Linear S (fun (_ : X) (_ : Y) => S.z) 0 :=
  ⟨fun _ _ => S.z,fun _ _ => S.z,fun _ _ => rfl⟩

theorem oneLinear (u : X → F) (v : Y → F) :
    Linear S (fun x y => S.mul (u x) (v y)) 1 :=
  ⟨fun x _ => u x, fun y _ => v y,fun _ _ => zeroAdd S _⟩

theorem replaceLinear {T U : X → Y → F} (h : Linear S T d)
    (u : ∀ x y, T x y = U x y) : Linear S U d := by
  obtain ⟨A,B,w⟩:=h
  exact ⟨A,B,fun x y => (w x y).trans (u x y)⟩

theorem plusLinear {T U : X → Y → F} (ht : Linear S T d) (hu : Linear S U r) :
    Linear S (fun x y => S.add (T x y) (U x y)) (d+r) := by
  obtain ⟨A,B,e⟩ := hu
  have step : ∀ s, Linear S (fun x y => S.add (T x y) (dot S (A x) (B y) s)) (d+s) := by
    intro s
    induction s with
    | zero => exact replaceLinear S ht (fun _ _ => (S.az _).symm)
    | succ s ih =>
      apply replaceLinear S (plusChannel S ih (fun x => A x s) (fun y => B y s))
      exact fun _ _ => S.aa _ _ _
  apply replaceLinear S (step r)
  intro x y
  rw [e]

theorem linearScale {T : X → Y → F} (h : Linear S T d) (u : X → F) (v : Y → F) :
    Linear S (fun x y => S.mul (T x y) (S.mul (u x) (v y))) d := by
  obtain ⟨A,B,e⟩:=h
  refine ⟨fun x j => S.mul (u x) (A x j), fun y j => S.mul (v y) (B y j),?_⟩
  intro x y
  rw [dotScaled,dotComm,dotScaled,dotComm S (B y),e,← S.ma,S.mc (S.mul _ _)]

theorem timesLinear {T U : X → Y → F} (ht : Linear S T d) (hu : Linear S U r) :
    Linear S (fun x y => S.mul (T x y) (U x y)) (d*r) := by
  obtain ⟨A,B,e⟩:=hu
  have step : ∀ s, Linear S (fun x y => S.mul (T x y) (dot S (A x) (B y) s)) (d*s) := by
    intro s
    induction s with
    | zero => exact replaceLinear S (zeroLinear S) (fun _ _ => (S.mz _).symm)
    | succ s ih =>
      rw [Nat.mul_succ]
      apply replaceLinear S (plusLinear S ih (linearScale S ht (fun x => A x s) (fun y => B y s)))
      exact fun _ _ => (S.dist _ _ _).symm
  apply replaceLinear S (step r)
  intro x y
  rw [e]

def window (M n x y : Nat) := ∃ q i j, q<n ∧ i*M+x=j*M+(y+q)

theorem acceptsEndpoint (hn : 0<n) (a : Nat) : window M n a a :=
  ⟨0,0,0,hn,rfl⟩

theorem strictMiss {x y : Nat} (lt : x<y) (cap : y+n≤M) : ¬window M n x y := by
  rintro ⟨q,i,j,hq,e⟩
  have a := Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_add_right _ _) cap)
  have b := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq y) cap
  have t := (TreeCarry.radixUnique a b e).2
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_add_right y q)) t

structure Endpoints (L : X → Nat) (R : Y → Nat) (M n k : Nat) where
  left : Nat → X
  right : Nat → Y
  same : ∀ i, i<k → L (left i) = R (right i)
  sorted : ∀ i j, i<j → j<k → L (left i)<L (left j)
  guard : ∀ i, i<k → R (right i)+n ≤ M

theorem endpointRank {L : X → Nat} {R : Y → Nat} {T : X → Y → F}
    (hn : 0<n) (C : Endpoints L R M n k)
    (e : Exact S T (fun x y => window M n (L x) (R y))) (h : Linear S T d) :
    k ≤ d := by
  obtain ⟨A,B,v⟩ := h
  apply triangleBound S (fun i => A (C.left i)) (fun j => B (C.right j))
  · intro i hi
    rw [v]
    apply (e _ _).1
    rw [C.same _ hi]
    exact acceptsEndpoint hn _
  · intro i j hi hj
    rw [v]
    apply (e _ _).2
    apply strictMiss _ (C.guard _ hj)
    rw [← C.same _ hj]
    exact C.sorted _ _ hi hj

def series (T : Nat → X → Y → F) : Nat → X → Y → F
  | 0, _, _ => S.z
  | s+1,x,y => S.add (series T s x y) (T s x y)

theorem sumLinear (T : Nat → X → Y → F) (cost : Nat → Nat)
    (h : ∀ i, i<r → Linear S (T i) (cost i)) :
    Linear S (series S T r) (mass cost r) := by
  induction r with
  | zero => exact zeroLinear S
  | succ j ih =>
    exact plusLinear S (ih (fun i u => h i (Nat.lt_trans u (Nat.lt_succ_self _))))
      (h j (Nat.lt_succ_self _))

def terms (A B C : Nat → X → Y → F) (r : Nat) :=
  series S (fun i x y => S.mul (S.mul (A i x y) (B i x y)) (C i x y)) r

/-- Each of three factors may itself be a signed sum across a transverse cut.
    The two sides can each use all three of their subcubes. -/
theorem transverse {L : X → Nat} {R : Y → Nat}
    (hn : 0<n) (w : Endpoints L R M n k)
    (A B C : Nat → X → Y → F) (a b c : Nat → Nat)
    (hA : ∀ i, i<r → Linear S (A i) (a i))
    (hB : ∀ i, i<r → Linear S (B i) (b i))
    (hC : ∀ i, i<r → Linear S (C i) (c i))
    (right : Exact S (terms S A B C r) (fun x y => window M n (L x) (R y))) :
    k ≤ mass (fun i => a i * b i * c i) r :=
  endpointRank S hn w right (sumLinear S _ _ (fun i u =>
    timesLinear S (timesLinear S (hA i u) (hB i u)) (hC i u)))

theorem sixSignedRank {L : X → Nat} {R : Y → Nat}
    (hn : 0<n) (w : Endpoints L R M n k)
    (a b c : Nat → X → F) (a' b' c' : Nat → Y → F)
    (right : Exact S (terms S (fun i x y => S.mul (a i x) (a' i y))
      (fun i x y => S.mul (b i x) (b' i y)) (fun i x y => S.mul (c i x) (c' i y)) r)
      (fun x y => window M n (L x) (R y))) : k ≤ r := by
  have t:=transverse S hn w _ _ _ (fun _=>1) (fun _=>1) (fun _=>1)
    (fun i _ => oneLinear S (a i) (a' i)) (fun i _ => oneLinear S (b i) (b' i))
    (fun i _ => oneLinear S (c i) (c' i)) right
  rw [flat,Nat.mul_one] at t
  exact t

/-- Full coverage of the attainable sums suffices for a rank bound on
    any common dictionary for every translate. The generating maps may
    depend arbitrarily on the fixed instance. -/
theorem translated {L : X → Nat} {T : X → Nat → F}
    (hn : 0<n) (sz : k+n=M+1) (repr : Nat → X)
    (cover : ∀ i, i<k → L (repr i)=i)
    (e : Exact S T (fun x t => window M n (L x) t)) (h : Linear S T d) : k≤d := by
  apply endpointRank S hn (L:=L) (R:=fun i => i) _ e h
  refine ⟨repr,fun i => i,cover,?_,?_⟩
  · intro i j ij hj
    rw [cover i (Nat.lt_trans ij hj),cover j hj]
    exact ij
  · intro i hi
    have p := Nat.add_lt_add_right hi n
    rw [sz] at p
    exact Nat.le_of_lt_succ p

/-- Alignment at any quotient, with a residue class chosen so that
    the representatives are spaced by at least n. -/
theorem spacedRank {L : X → Nat} {R : Y → Nat} {T : X → Y → F} {q : Nat}
    (hq : q<n) (C : Endpoints L R M n k)
    (spaced : ∀ i j, i<j → j<k → L (C.left i)+n ≤ L (C.left j))
    (e : Exact S T (fun x y => window M n (L x + q) (R y))) (h : Linear S T d) :
    k ≤ d := by
  obtain ⟨A,B,v⟩ := h
  apply triangleBound S (fun i => A (C.left i)) (fun j => B (C.right j))
  · intro i hi
    rw [v]
    apply (e _ _).1
    rw [C.same _ hi]
    exact ⟨q,0,0,hq,rfl⟩
  · intro i j hi hj
    rw [v]
    apply (e _ _).2
    apply strictMiss _ (C.guard _ hj)
    rw [← C.same _ hj]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (spaced i j hi hj)

/-- A signed trilinear expansion. Every coefficient may depend on the
    target, and there is no sign, magnitude or disjointness restriction. -/
def cp (A : Nat → Nat → F) (B : Y → Nat → F) (C : Z → Nat → F) (r i : Nat) (y : Y) (z : Z) :=
  dot S (fun j => S.mul (A i j) (B y j)) (C z) r

def paid (u : F) := @ite Nat (u=S.z) (S.test u) 0 1

def sends (A : Nat → Nat → F) (r i : Nat) := mass (fun j => paid S (A i j)) r

theorem activeLinear (A : Nat → Nat → F) (B : Y → Nat → F) (C : Z → Nat → F) (r i : Nat) :
    Linear S (cp S A B C r i) (sends S A r i) := by
  induction r with
  | zero => exact zeroLinear S
  | succ j ih =>
    change Linear S _ (sends S A j i + paid S (A i j))
    unfold paid
    cases S.test (A i j) with
    | isTrue h =>
      rw [ite_eq_left h]
      apply replaceLinear S ih
      intro y z
      unfold cp
      rw [dot,h,zeroMul,zeroMul,S.az]
    | isFalse h =>
      rw [ite_eq_right h]
      exact plusChannel S ih (fun y => S.mul (A i j) (B y j)) (fun z => C z j)

def Charge (A : Nat → Nat → F) (r v : Nat) := mass (sends S A r) v

theorem supportCount (A : Nat → Nat → F) (r v : Nat) :
    Charge S A r v = mass (fun j => mass (fun i => paid S (A i j)) v) r :=
  transpose (fun i j => paid S (A i j)) v r

theorem supportTrade {A : Nat → Nat → F} {v b : Nat}
    (small : ∀ j, j<r → mass (fun i => paid S (A i j)) v ≤ b) :
    Charge S A r v ≤ r*b := by
  rw [supportCount,← flat r b]
  exact compare small

/-- A row indexed implementation can use arbitrary independent signed
    bilinear protocols after the first arm is fixed. -/
def RoutedSlices (T : Nat → Y → Z → F) (v : Nat) (cost : Nat → Nat) :=
  ∀ i, i<v → Linear S (T i) (cost i)

def IndicatorMinor (T : Y → Z → F) (r : Nat) :=
  ∃ a : Nat → Y, ∃ b : Nat → Z, (∀ i, i<r → T (a i) (b i) = S.o) ∧
    (∀ i j, i<j → j<r → T (a i) (b j) = S.z)

theorem sliceLower {T : Nat → Y → Z → F} {v : Nat} {cost K : Nat → Nat}
    (m : ∀ i, i<v → IndicatorMinor S (T i) (K i)) (h : RoutedSlices S T v cost) :
    mass K v ≤ mass cost v := by
  apply OrderCounting.compare
  intro i hi
  obtain ⟨a,b,p,q⟩ := m i hi
  obtain ⟨A,B,g⟩ := h i hi
  apply triangleBound S (fun j => A (a j)) (fun j => B (b j))
  · intro j hj
    rw [g,p j hj]
  · intro j l jl hl
    rw [g,q j l jl hl]

theorem cpWires (A : Nat → Nat → F) (B : Y → Nat → F) (C : Z → Nat → F)
    {v : Nat} {K : Nat → Nat}
    (m : ∀ i, i<v → IndicatorMinor S (cp S A B C r i) (K i)) :
    mass K v ≤ Charge S A r v :=
  sliceLower S m (fun i _ => activeLinear S A B C r i)

theorem supportBound (A : Nat → Nat → F) (B : Y → Nat → F) (C : Z → Nat → F)
    {v b : Nat} {K : Nat → Nat}
    (m : ∀ i, i<v → IndicatorMinor S (cp S A B C r i) (K i))
    (small : ∀ j, j<r → mass (fun i => paid S (A i j)) v ≤ b) :
    mass K v ≤ r*b :=
  Nat.le_trans (cpWires S A B C m) (supportTrade S small)

/-- Each of g residue classes can have a different minor in each slice.
    H counts distinct hits at a single allowed quotient. -/
theorem classCost {T : Nat → Y → Z → F} {v g H : Nat} {cost : Nat → Nat}
    (K : Nat → Nat → Nat)
    (m : ∀ j, j<g → ∀ i, i<v → IndicatorMinor S (T i) (K j i))
    (hits : H = mass (fun j => mass (K j) v) g)
    (h : RoutedSlices S T v cost) : H ≤ g * mass cost v := by
  rw [hits,← flat]
  exact compare (fun j hj => sliceLower S (m j hj) h)

/-- Multiply by the three input multiplicities only once. This extends
    the occupied color argument to signed sparse communication. -/
theorem signedExponent (A : Nat → Nat → F) (B : Y → Nat → F) (C : Z → Nat → F)
    {v e h hits H : Nat} (K : Nat → Nat → Nat)
    (m : ∀ j, j<two e → ∀ i, i<v → IndicatorMinor S (cp S A B C r i) (K j i))
    (classes : H = mass (fun j => mass (K j) v) (two e))
    (placed : two (k+e+(h+h+h)) ≤ hits)
    (mult : hits ≤ H * (two h * two h * two h)) : two k ≤ Charge S A r v := by
  have t : H ≤ two e * Charge S A r v :=
    classCost S K m classes (fun i _ => activeLinear S A B C r i)
  have w := Nat.le_trans placed (Nat.le_trans mult (Nat.mul_le_mul_right _ t))
  rw [product (k+e),product (h+h),product h,product k,Nat.mul_comm (two e) (Charge _ _ _ _)] at w
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right w (Nat.mul_pos (Nat.mul_pos (pos _) (pos _)) (pos _))) (pos _)

/- Exact interval slice rank via an oriented spanning forest. -/
def sub (a b : F) := S.add a (S.neg b)

theorem negAdd (u v : F) : S.neg (S.add u v) = S.add (S.neg u) (S.neg v) := by
  have z : ∀ x, S.mul (S.neg S.o) x = S.neg x :=
    fun x => (negMul S S.o x).trans (congrArg S.neg (oneMul S x))
  rw [← z,S.dist,z,z]

theorem flipNeg (u : F) : S.neg (S.neg u) = u := by
  calc
    S.neg (S.neg u) = S.add (S.neg (S.neg u)) (S.add (S.neg u) u) := by
      rw [S.ac (S.neg u),S.an,S.az]
    _ = u := by rw [← S.aa,S.ac _ (S.neg u),S.an,zeroAdd]

theorem subRev (a b : F) : S.neg (sub S a b) = sub S b a := by
  unfold sub
  rw [negAdd,flipNeg,S.ac]

theorem subChain (a b c : F) : S.add (sub S a b) (sub S b c) = sub S a c := by
  unfold sub
  rw [S.aa,← S.aa (S.neg b),S.ac (S.neg b),S.an,zeroAdd]

theorem subSquare (a b c d : F) :
    sub S (sub S a b) (sub S c d) = sub S (sub S a c) (sub S b d) := by
  unfold sub
  rw [negAdd,negAdd,groupFour S a]

theorem subZero (a : F) : sub S a S.z = a := by rw [sub,negZero,S.az]

def val (a : Y → F) : Option Y → F
  | none => S.z
  | some y => a y

def atVec (B : Y → Nat → F) (u : Option Y) (i : Nat) := val S (fun y => B y i) u

theorem dotAt (A : Nat → F) (B : Y → Nat → F) (d : Nat) (u : Option Y) :
    dot S A (atVec S B u) d = val S (fun y => dot S A (B y) d) u := by
  cases u with
  | none => exact allZero S _ _ _ (fun _ _ => S.mz _)
  | some _ => rfl

def contrast (T : Y → F) (p q : Option Y) := sub S (val S T p) (val S T q)

theorem dotContrast {T : X → Y → F} {A : X → Nat → F} {B : Y → Nat → F}
    (e : ∀ x y, dot S (A x) (B y) d = T x y) (x : X) (p q : Option Y) :
    dot S (A x) (fun j => sub S (atVec S B p j) (atVec S B q j)) d = contrast S (T x) p q := by
  have atEq : ∀ v, dot S (A x) (atVec S B v) d = val S (T x) v := by
    intro v
    rw [dotAt]
    cases v with
    | none => rfl
    | some y => exact e x y
  unfold sub contrast
  rw [difference,atEq,atEq]
  rfl

inductive Path (l u : Nat → Nat) (r : Nat) : Nat → Nat → Type where
  | loop (v : Nat) : Path l u r v v
  | edge (i : Nat) (hi : i<r) : Path l u r (l i) (u i)
  | back {a b : Nat} : Path l u r a b → Path l u r b a
  | join {a b c : Nat} : Path l u r a b → Path l u r b c → Path l u r a c

variable {l u : Nat → Nat} {a b : Nat}

def weights : {x y : Nat} → Path l u r x y → Nat → F
  | _,_,.loop _ => fun _ => S.z
  | _,_,.edge i _ => delta S i
  | _,_,.back p => fun k => S.neg (weights p k)
  | _,_,.join p q => fun k => S.add (weights p k) (weights q k)

theorem pathDot (H : Nat → F) (P : Path l u r a b) :
    dot S (weights S P) (fun i => sub S (H (l i)) (H (u i))) r = sub S (H a) (H b) := by
  induction P with
  | loop v =>
    rw [sub,S.an]
    exact allZero S _ _ _ (fun _ _ => zeroMul S _)
  | edge i hi =>
    rw [dotComm]
    exact dotDelta S _ i _ hi
  | back p ih =>
    have neg : ∀ x, S.mul (S.neg S.o) x = S.neg x := by
      intro x
      rw [negMul,oneMul]
    have g:=dotScaled S (weights S p) (fun i => sub S (H (l i)) (H (u i))) (S.neg S.o) r
    rw [ih,neg,subRev] at g
    apply Eq.trans _ g
    apply dotRestrict
    intro i _
    rw [neg]
    rfl
  | join p q ih jh =>
    rw [dotComm]
    rw [dotComm] at ih jh
    exact (dotRightPlus S _ (weights S p) (weights S q) r).trans (by rw [ih,jh,subChain])

/-- A row x is the difference between two potentials. The selected rows
    span all paths. In the selected order each row has a fresh endpoint
    exposed by one column difference. Either column may be a zero column. -/
structure EdgeChart (T : X → Y → F) (r : Nat) where
  H : Nat → Y → F
  lo : X → Nat
  hi : X → Nat
  f : Nat → X
  rule : ∀ x y, T x y = sub S (H (lo x) y) (H (hi x) y)
  reach : ∀ x, Path (fun i => lo (f i)) (fun i => hi (f i)) r (lo x) (hi x)
  pivot : Nat → Nat
  pos : Nat → Option Y
  prev : Nat → Option Y
  unit : ∀ j, j<r → ∀ v, contrast S (H v) (pos j) (prev j) = delta S v (pivot j)
  tip : ∀ i, i<r → (lo (f i)=pivot i ∧ hi (f i)≠pivot i) ∨
    (hi (f i)=pivot i ∧ lo (f i)≠pivot i)
  fresh : ∀ i j, i<j → j<r → lo (f i)≠pivot j ∧ hi (f i)≠pivot j

theorem edgeUpper {T : X → Y → F} (C : EdgeChart S T r) : Linear S T r := by
  refine ⟨fun x => weights S (C.reach x),
    fun y j => sub S (C.H (C.lo (C.f j)) y) (C.H (C.hi (C.f j)) y),?_⟩
  intro x y
  rw [C.rule]
  exact pathDot S (fun v => C.H v y) (C.reach x)

theorem edgeProbe {T : X → Y → F} (C : EdgeChart S T r) (x : X) (j : Nat) (hj : j<r) :
    contrast S (T x) (C.pos j) (C.prev j) =
      sub S (delta S (C.lo x) (C.pivot j)) (delta S (C.hi x) (C.pivot j)) := by
  have read : ∀ o, val S (T x) o = sub S (val S (C.H (C.lo x)) o) (val S (C.H (C.hi x)) o) := by
    intro o
    cases o with
    | none => exact (S.an _).symm
    | some y => exact C.rule x y
  rw [← C.unit j hj,← C.unit j hj,contrast,read,read,subSquare]
  rfl

theorem edgeLower {T : X → Y → F} (C : EdgeChart S T r) (h : Linear S T d) :
    r≤d := by
  obtain ⟨A,B,eq⟩:=h
  let v := fun j i => sub S (atVec S B (C.pos j) i) (atVec S B (C.prev j) i)
  let w := fun j i => sub S (atVec S B (C.prev j) i) (atVec S B (C.pos j) i)
  let D := fun j => if C.lo (C.f j) = C.pivot j then v j else w j
  have forward : ∀ x j, j<r → dot S (A x) (v j) d =
      sub S (delta S (C.lo x) (C.pivot j)) (delta S (C.hi x) (C.pivot j)) :=
    fun x j hj => (dotContrast S eq _ _ _).trans (edgeProbe S C x j hj)
  have reverse : ∀ x j, j<r → dot S (A x) (w j) d =
      sub S (delta S (C.hi x) (C.pivot j)) (delta S (C.lo x) (C.pivot j)) := by
    intro x j hj
    unfold w
    rw [dotContrast S eq,contrast,← subRev]
    change S.neg (contrast S (T x) (C.pos j) (C.prev j)) = _
    rw [edgeProbe S C x j hj,subRev]
  apply triangleBound S (fun i => A (C.f i)) D
  · intro i hi
    unfold D
    cases C.tip i hi with
    | inl p =>
      rw [ite_eq_left p.1,forward _ i hi,delta,delta,ite_eq_left p.1,ite_eq_right p.2,subZero]
    | inr p =>
      rw [ite_eq_right p.2,reverse _ i hi,delta,delta,ite_eq_left p.1,ite_eq_right p.2,subZero]
  · intro i j ij hj
    obtain ⟨z,u0⟩:=C.fresh i j ij hj
    unfold D
    split
    · rw [forward _ j hj,delta,delta,ite_eq_right z,ite_eq_right u0,subZero]
    · rw [reverse _ j hj,delta,delta,ite_eq_right z,ite_eq_right u0,subZero]

theorem exactSliceCommunication {T : Nat → Y → Z → F} {v : Nat} {K : Nat → Nat}
    (C : ∀ i, i<v → EdgeChart S (T i) (K i)) :
    RoutedSlices S T v K ∧ ∀ cost, RoutedSlices S T v cost → mass K v ≤ mass cost v :=
  ⟨fun i u => edgeUpper S (C i u),
   fun _ h => OrderCounting.compare (fun i u => edgeLower S (C i u) (h i u))⟩

theorem intervalWires (A : Nat → Nat → F) (B : Y → Nat → F) (C : Z → Nat → F)
    {v : Nat} {K : Nat → Nat}
    (f : ∀ i, i<v → EdgeChart S (cp S A B C r i) (K i)) :
    mass K v ≤ Charge S A r v :=
  (exactSliceCommunication S f).2 _ (fun i _ => activeLinear S A B C r i)

def prefixVal (v j : Nat) := if v≤j then S.o else S.z

theorem prefixInterval (x y j : Nat) (ord : x≤y) :
    sub S (prefixVal S x j) (prefixVal S y j) =
      if x≤j ∧ j<y then S.o else S.z := by
  unfold prefixVal
  cases Nat.lt_or_ge j y with
  | inl g =>
    rw [ite_eq_right (Nat.not_le_of_gt g),subZero]
    cases Nat.lt_or_ge j x with
    | inl h =>
      have no : ¬ (x≤j ∧ j<y) := fun e => Nat.not_le_of_gt h e.1
      rw [ite_eq_right (Nat.not_le_of_gt h),ite_eq_right no]
    | inr h => rw [ite_eq_left h,ite_eq_left (show x≤j ∧ j<y from ⟨h,g⟩)]
  | inr g =>
    have no : ¬ (x≤j ∧ j<y) := fun e => Nat.not_lt_of_ge g e.2
    rw [ite_eq_left (Nat.le_trans ord g),ite_eq_left g,ite_eq_right no,sub,S.an]

def previous (y : Nat → Y) : Nat → Option Y
  | 0 => none
  | j+1 => some (y j)

theorem prefixPivot {m : Nat} (y : Nat → Y) (index : Y → Nat)
    (all : ∀ j, j<m → index (y j)=j) (v j : Nat) (hj : j<m) :
    contrast S (fun z => prefixVal S v (index z)) (some (y j)) (previous y j) = delta S v j := by
  cases j with
  | zero =>
    change sub S (prefixVal S v (index (y 0))) S.z = _
    rw [all _ hj,subZero]
    cases v with
    | zero => rfl
    | succ v => rfl
  | succ j =>
    change sub S (prefixVal S v (index (y (j+1)))) (prefixVal S v (index (y j))) = _
    rw [all _ hj,all _ (Nat.lt_trans (Nat.lt_succ_self _) hj)]
    unfold prefixVal delta
    cases Nat.lt_or_ge j v with
    | inr le =>
      rw [ite_eq_left (Nat.le_trans le (Nat.le_succ _)),ite_eq_left le,
        ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le le)),sub,S.an]
    | inl lt =>
      rw [ite_eq_right (Nat.not_le_of_gt lt),subZero]
      cases Nat.lt_or_eq_of_le lt with
      | inl u => rw [ite_eq_right (Nat.not_le_of_gt u),ite_eq_right (Ne.symm (Nat.ne_of_lt u))]
      | inr u => rw [ite_eq_left (Nat.le_of_eq u.symm),ite_eq_left u.symm]

/-- Only combinatorial data are needed to apply the exact rank statement.
    Orient the forest away from an arbitrary root in each component.
    In the component containing the last endpoint, use that endpoint as root. -/
structure IntervalForest (X Y : Type) (m r : Nat) where
  y : Nat → Y
  index : Y → Nat
  all : ∀ i, i<m → index (y i)=i
  valid : ∀ j, index j < m
  start : X → Nat
  stop : X → Nat
  le : ∀ x, start x ≤ stop x
  bounded : ∀ x, stop x ≤ m
  f : Nat → X
  path : ∀ x, Path (fun i => start (f i)) (fun i => stop (f i)) r (start x) (stop x)
  pivot : Nat → Nat
  limit : ∀ i, i<r → pivot i<m
  tip : ∀ i, i<r → (start (f i)=pivot i ∧ stop (f i)≠pivot i) ∨
    (stop (f i)=pivot i ∧ start (f i)≠pivot i)
  fresh : ∀ i j, i<j → j<r → start (f i)≠pivot j ∧ stop (f i)≠pivot j

def intervalChart {m : Nat} (C : IntervalForest X Y m r) {T : X → Y → F}
    (labels : ∀ x y, T x y = if C.start x≤C.index y ∧ C.index y<C.stop x then S.o else S.z) :
    EdgeChart S T r :=
  ⟨fun v y => prefixVal S v (C.index y),C.start,C.stop,C.f,
   fun x y => (labels x y).trans (prefixInterval S _ _ _ (C.le x)).symm,
   C.path,C.pivot,fun i => some (C.y (C.pivot i)),fun i => previous C.y (C.pivot i),
   fun i hi v => prefixPivot S _ _ C.all v _ (C.limit i hi),C.tip,C.fresh⟩

theorem preciseIntervalRank {m : Nat} (C : IntervalForest X Y m r) {T : X → Y → F}
    (labels : ∀ x y, T x y = if C.start x≤C.index y ∧ C.index y<C.stop x then S.o else S.z) :
    Linear S T r ∧ ∀ d, Linear S T d → r≤d :=
  ⟨edgeUpper S (intervalChart S C labels),fun _ => edgeLower S (intervalChart S C labels)⟩

/- A signed five product identity for the 3 by 3 alternating form.
   This is a statement about the residual, before any zero test. -/
theorem leftComm (x y z : F) :
    S.add x (S.add y z) = S.add y (S.add x z) := by rw [← S.aa,S.ac x,S.aa]

theorem rightDist (x y z : F) :
    S.mul (S.add x y) z = S.add (S.mul x z) (S.mul y z) := by
  rw [S.mc,S.dist,S.mc z x,S.mc z y]

theorem mulNeg (x y : F) : S.mul x (S.neg y) = S.neg (S.mul x y) := by
  rw [S.mc,negMul,S.mc]

theorem crossed (b c u v : F) :
    S.mul (sub S b c) (S.add u v) =
      S.add (sub S (S.mul b u) (S.mul c v)) (sub S (S.mul b v) (S.mul c u)) ∧
    S.mul (S.add b c) (sub S u v) =
      sub S (sub S (S.mul b u) (S.mul c v)) (sub S (S.mul b v) (S.mul c u)) := by
  constructor <;>
    simp only [sub,rightDist,S.dist,negMul,mulNeg,negAdd,flipNeg,S.aa,S.ac,leftComm,-eq_self] <;>
    rfl

theorem pairIdentities (b c u v : F) :
    sub S (S.mul (sub S b c) (S.add u v)) (S.mul (S.add b c) (sub S u v)) =
      S.add (sub S (S.mul b v) (S.mul c u)) (sub S (S.mul b v) (S.mul c u)) ∧
    S.add (S.mul (sub S b c) (S.add u v)) (S.mul (S.add b c) (sub S u v)) =
      S.add (sub S (S.mul b u) (S.mul c v)) (sub S (S.mul b u) (S.mul c v)) := by
  rw [(crossed S b c u v).1,(crossed S b c u v).2]
  generalize sub S (S.mul b u) (S.mul c v) = p
  generalize sub S (S.mul b v) (S.mul c u) = q
  constructor
  · change S.add (S.add p q) (S.neg (S.add p (S.neg q)))=_
    rw [negAdd,flipNeg,groupFour,S.an,zeroAdd]
  · change S.add (S.add p q) (S.add p (S.neg q))=_
    rw [groupFour,S.an,S.az]

theorem cyclicSub (a b c : F) : S.add (S.add (sub S a b) (sub S b c)) (sub S c a)=S.z := by
  rw [subChain,subChain,sub,S.an]

theorem missingSixth (x y z t h j : F)
    (eq : S.add (S.add (S.add x y) (S.add z t)) (S.add h j) = S.z) :
    S.neg j = S.add (S.add (S.add x y) (S.add z t)) h := by
  rw [← S.aa _ h] at eq
  exact ((zeroAdd S (S.neg j)).symm.trans (by
    rw [← eq,S.aa _ j,S.an,S.az]))

def alt (a b c d e f g h i : F) :=
  S.add (S.add (S.mul a (sub S (S.mul e i) (S.mul f h)))
    (S.mul b (sub S (S.mul f g) (S.mul d i)))) (S.mul c (sub S (S.mul d h) (S.mul e g)))

def five (a b c d e f g h i : F) :=
  S.add (S.add (S.add
    (S.mul (S.add a c) (S.mul (sub S e f) (S.add h i)))
    (S.mul (sub S c a) (S.mul (S.add e f) (sub S h i))))
    (S.add
    (S.mul (S.add b c) (S.mul (sub S f d) (S.add i g)))
    (S.mul (sub S c b) (S.mul (S.add f d) (sub S i g)))))
    (S.mul (S.add c c) (S.mul (sub S d e) (S.add g h)))

theorem combineFive (a b c U V W D H J : F)
    (elim : S.neg J = S.add (S.add (S.add U V) (S.add W D)) H) :
    S.add (S.add (S.add (S.mul (S.add a c) U) (S.mul (sub S c a) V))
      (S.add (S.mul (S.add b c) W) (S.mul (sub S c b) D))) (S.mul (S.add c c) H) =
    S.add (S.add (S.mul a (sub S U V)) (S.mul b (sub S W D))) (S.mul c (sub S H J)) := by
  unfold sub
  rw [elim]
  simp only [rightDist,S.dist,negMul,mulNeg,S.aa,S.ac,leftComm,-eq_self]
  rfl

theorem signedFive (a b c d e f g h i : F) :
    five S a b c d e f g h i = S.add (alt S a b c d e f g h i) (alt S a b c d e f g h i) := by
  unfold five alt
  rw [combineFive S]
  · rw [(pairIdentities S e f h i).1,(pairIdentities S f d i g).1,(pairIdentities S d e g h).1,
        S.dist,S.dist,S.dist,groupFour S (S.mul a _) (S.mul a _),groupFour S (S.add _ _) (S.add _ _)]
  · apply missingSixth
    rw [(pairIdentities S e f h i).2,(pairIdentities S f d i g).2,(pairIdentities S d e g h).2,
        groupFour S (sub S _ _) (sub S _ _),groupFour,cyclicSub,S.az]

inductive Axis where
  | x | y | z

open Axis

def turn : Axis → Axis
  | x => y
  | y => z
  | z => x

def skew (a : Axis → F) : Axis → Axis → F
  | x,y => a z
  | y,z => a x
  | z,x => a y
  | y,x => S.neg (a z)
  | z,y => S.neg (a x)
  | x,z => S.neg (a y)
  | x,x => S.z
  | y,y => S.z
  | z,z => S.z

theorem skewTurn (a : Axis → F) (i j : Axis) :
    skew S (fun k => a (turn k)) i j = skew S a (turn i) (turn j) := by
  cases i <;> cases j <;> rfl

theorem skewAdd (a b : Axis → F) (i j : Axis) :
    skew S (fun k => S.add (a k) (b k)) i j = S.add (skew S a i j) (skew S b i j) := by
  cases i <;> cases j <;> first | rfl | exact (S.az _).symm | exact negAdd S _ _

theorem skewMul (a : Axis → F) (b : F) (i j : Axis) :
    skew S (fun k => S.mul (a k) b) i j = S.mul (skew S a i j) b := by
  cases i <;> cases j <;> first | rfl | exact (zeroMul S _).symm | exact (negMul S _ _).symm

theorem skewZero (a : Axis → F) (h : ∀ i, a i = S.z) (i j : Axis) :
    skew S a i j = S.z := by
  cases i <;> cases j <;> first | rfl | exact h _ | exact (congrArg S.neg (h _)).trans (negZero S)

theorem skewFirst (a : Axis → F) (h : a x ≠ S.z) : Linear S (skew S a) 2 := by
  let t := fun i => S.neg (S.mul (a i) (S.inv (a x)))
  let f : Axis → F := fun i => match i with
    | x => t y
    | y => S.o
    | z => S.z
  let g : Axis → F := fun i => match i with
    | x => t z
    | y => S.z
    | z => S.o
  have an : ∀ i, S.mul (t i) (a x) = S.neg (a i) := by
    intro i
    unfold t
    rw [negMul,S.ma,S.mi _ h,S.mo]
  apply replaceLinear S (plusLinear S (oneLinear S f (skew S a y)) (oneLinear S g (skew S a z)))
  intro i j
  cases i with
  | y =>
    change S.add (S.mul S.o _) (S.mul S.z _) = _
    rw [oneMul,zeroMul,S.az]
  | z =>
    change S.add (S.mul S.z _) (S.mul S.o _) = _
    rw [oneMul,zeroMul,zeroAdd]
  | x =>
    change S.add (S.mul (t y) _) (S.mul (t z) _) = _
    cases j with
    | y =>
      change S.add (S.mul (t y) S.z) (S.mul (t z) (S.neg (a x))) = a z
      rw [S.mz,mulNeg,an,flipNeg,zeroAdd]
    | z =>
      change S.add (S.mul (t y) (a x)) (S.mul (t z) S.z) = S.neg (a y)
      rw [an,S.mz,S.az]
    | x =>
      change S.add (S.mul (t y) (S.neg (a z))) (S.mul (t z) (a y)) = S.z
      unfold t
      rw [mulNeg,negMul,flipNeg,negMul,
        S.ma (a y),S.mc (S.inv _) (a z),← S.ma (a y),S.mc (a y) (a z),S.ma (a z),
        S.mc (a y) (S.inv _),← S.ma (a z),S.an]

theorem skewPull (a : Axis → F) (h : Linear S (skew S (fun i => a (turn i))) 2) :
    Linear S (skew S a) 2 := by
  obtain ⟨A,B,H⟩:=h
  refine ⟨fun i => A (turn (turn i)),fun i => B (turn (turn i)),?_⟩
  intro i j
  rw [H,skewTurn]
  cases i <;> cases j <;> rfl

theorem skewTwo (a : Axis → F) : Linear S (skew S a) 2 := by
  cases S.test (a x) with
  | isFalse h => exact skewFirst S a h
  | isTrue hx =>
    cases S.test (a y) with
    | isFalse h => exact skewPull S a (skewFirst S _ h)
    | isTrue hy =>
      cases S.test (a z) with
      | isFalse h => exact skewPull S a (skewPull S _ (skewFirst S _ h))
      | isTrue hz =>
        have all : ∀ i, a i = S.z := fun i => by cases i <;> assumption
        exact ⟨fun _ _ => S.z, fun _ _ => S.z,fun i j =>
          (allZero S _ _ _ (fun _ _ => S.mz _)).trans (skewZero S a all i j).symm⟩

def block (T : Axis → Y → Z → F) (p : Axis × Y) (q : Axis × Z) :=
  skew S (fun a => T a p.2 q.2) p.1 q.1

def three (a : Nat → Axis → F) (b : Nat → Y → F) (c : Nat → Z → F) :
    Nat → Axis → Y → Z → F
  | 0,_,_,_ => S.z
  | i+1,j,s,t => S.add (three a b c i j s t) (S.mul (a i j) (S.mul (b i s) (c i t)))

theorem blockChannel (a : Axis → F) (b : Y → F) (c : Z → F) :
    Linear S (block S (fun i s t => S.mul (a i) (S.mul (b s) (c t)))) 2 := by
  obtain ⟨U,V,h⟩:=skewTwo S a
  have base : Linear S (fun (p : Axis × Y) (q : Axis × Z) => skew S a p.1 q.1) 2 :=
    ⟨fun p => U p.1,fun q => V q.1,fun _ _ => h _ _⟩
  apply replaceLinear S (linearScale S base (fun p => b p.2) (fun q => c q.2))
  exact fun _ _ => (skewMul S _ _ _ _).symm

theorem blockCost (a : Nat → Axis → F) (b : Nat → Y → F) (c : Nat → Z → F) (d : Nat) :
    Linear S (block S (three S a b c d)) (2*d) := by
  induction d with
  | zero =>
    apply replaceLinear S (zeroLinear S)
    intro p q
    exact (skewZero S (fun _ => S.z) (fun _ => rfl) p.1 q.1).symm
  | succ j ih =>
    apply replaceLinear S (plusLinear S ih (blockChannel S (a j) (b j) (c j)))
    exact fun p q => (skewAdd S (fun i => three S a b c j i p.2 q.2)
      (fun i => S.mul (a j i) (S.mul (b j p.2) (c j q.2))) p.1 q.1).symm


abbrev Pair := Axis × Axis

def diag : Pair → Bool
  | (x,x) | (y,y) | (z,z) => true
  | (x,y) | (y,x) | (x,z) | (z,x) | (y,z) | (z,y) => false

def choose (l r : F) : Bool → F
  | true => l
  | false => r

def basis (i j : Axis) := choose S.o S.z (diag (i,j))

def levi (i j k : Axis) := skew S (basis S i) j k

def code : Pair → Nat
  | (x,x) => 0
  | (x,y) => 1
  | (x,z) => 2
  | (y,x) => 3
  | (y,y) => 4
  | (y,z) => 5
  | (z,x) => 6
  | (z,y) => 7
  | (z,z) => 8

def listPair : Nat → Pair
  | 0 => (x,x)
  | 1 => (x,y)
  | 2 => (x,z)
  | 3 => (y,x)
  | 4 => (y,y)
  | 5 => (y,z)
  | 6 => (z,x)
  | 7 => (z,y)
  | _+8 => (z,z)

theorem listCode (i : Nat) (u : i<9) : code (listPair i)=i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ i =>
            cases i with
            | zero => rfl
            | succ i =>
              cases i with
              | zero => rfl
              | succ i =>
                cases i with
                | zero => rfl
                | succ i =>
                  cases i with
                  | zero => rfl
                  | succ i =>
                    have a : 9≤i+9 := Nat.le_add_left _ _
                    exact False.elim (Nat.not_lt_of_ge a u)

def off (p : Pair) : Pair := (turn p.1,turn p.1)

def mix (v : Pair → F) (p : Pair) :=
  choose (sub S (S.add (v (off p)) (v (off (off p)))) (v p)) (S.neg (S.add (v p) (v p))) (diag p)

theorem dotMixed (A : Pair → Nat → F) (v : Nat → F) (p : Pair) (d : Nat) :
    dot S (fun j => mix S (fun q => A q j) p) v d = mix S (fun q => dot S (A q) v d) p := by
  rw [dotComm]
  unfold mix
  cases diag p with
  | true =>
    change dot S v (fun j => S.add (S.add _ _) (S.neg _)) d = _
    rw [difference,dotRightPlus,dotComm S v (A (off p)),dotComm S v (A (off (off p))),dotComm S v (A p)]
    rfl
  | false =>
    change dot S v (fun j => S.neg (S.add (A p j) (A p j))) d = S.neg (S.add _ _)
    have g:=difference S v (fun _ => S.z) (fun j => S.add (A p j) (A p j)) d
    rw [dotRightPlus S v (A p) (A p),allZero S v (fun _ => S.z) d (fun _ _ => S.mz _),zeroAdd,dotComm S v (A p)] at g
    apply Eq.trans _ g
    apply dotRestrict
    intro i _
    rw [zeroAdd]

set_option maxHeartbeats 2200000 in
theorem leviTable (i j u v : Axis) :
    mix S (fun r => block S (levi S) r (v,u)) (i,j) =
      if code (i,j) = code (u,v) then S.add S.o S.o else S.z := by
  cases i <;> cases j <;> cases u <;> cases v <;>
    simp only [mix,off,turn,diag,block,levi,skew,basis,sub,
      choose,negZero,negAdd,flipNeg,S.an,S.az,zeroAdd,-eq_self] <;>
    rfl

theorem mixCongr (f g : Pair → F) (e : ∀ p, f p=g p) (p : Pair) : mix S f p=mix S g p := by
  unfold mix
  rw [e,e,e]

theorem leviNonsingular (twoNZ : S.add S.o S.o ≠ S.z)
    (h : Linear S (block S (levi S)) d) : 9≤d := by
  obtain ⟨A,B,e⟩:=h
  let a := fun i j => S.mul (S.inv (S.add S.o S.o)) (mix S (fun r => A r j) (listPair i))
  let b := fun i => B (Prod.swap (listPair i))
  have tb : ∀ p q : Pair, mix S (fun r => block S (levi S) r (Prod.swap q)) p =
      if code p = code q then S.add S.o S.o else S.z := by
    rintro ⟨i,j⟩ ⟨u,v⟩
    exact leviTable S i j u v
  have test : ∀ i j, i<9 → j<9 → dot S (a i) (b j) d =
      S.mul (S.inv (S.add S.o S.o)) (if i=j then S.add S.o S.o else S.z) := by
    intro i j hi hj
    unfold a b
    rw [dotScaled,dotMixed,mixCongr S _ _ (fun r => e r (Prod.swap (listPair j))),tb,
        listCode i hi,listCode j hj]
  apply independent S a b
  · intro i h
    rw [test i i h h,ite_eq_left rfl,S.mi _ twoNZ]
  · intro i j u v ne
    rw [test i j u v,ite_eq_right ne,S.mz]

theorem skewPointwise {a b : Axis → F} (h : ∀ i, a i=b i) (i j : Axis) :
    skew S a i j=skew S b i j := by
  cases i <;> cases j <;> first | rfl | exact h _ | exact congrArg S.neg (h _)

theorem alternatingLower (twoNZ : S.add S.o S.o ≠ S.z)
    (a b c : Nat → Axis → F)
    (e : ∀ i j k, three S a b c d i j k = levi S i j k) : 5 ≤ d := by
  have rank := blockCost S a b c d
  have h : Linear S (block S (levi S)) (2*d) :=
    replaceLinear S rank (fun p q => skewPointwise S (fun i => e i p.2 q.2) p.1 q.1)
  have t:=leviNonsingular S twoNZ h
  cases Nat.lt_or_ge d 5 with
  | inr ok => exact ok
  | inl no =>
    have z : 9≤8 := Nat.le_trans t (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ no))
    exact False.elim (Nat.not_succ_le_self 8 z)

theorem basisValue (i j k : Axis) :
    alt S (basis S i x) (basis S i y) (basis S i z)
      (basis S j x) (basis S j y) (basis S j z)
      (basis S k x) (basis S k y) (basis S k z) = levi S i j k := by
  cases i <;> cases j <;> cases k <;>
    simp only [alt,basis,diag,choose,levi,skew,sub,oneMul,zeroMul,S.mz,S.mo,
      S.az,zeroAdd,negZero,-eq_self] <;> rfl

def vec (p q r t v : F) : Nat → F
  | 0 => p
  | 1 => q
  | 2 => r
  | 3 => t
  | _+4 => v

def arm1 (n : Nat) (i : Axis) :=
  let a := basis S i x
  let b := basis S i y
  let c := basis S i z
  vec (S.add a c) (sub S c a) (S.add b c) (sub S c b) (S.add c c) n

def arm2 (n : Nat) (i : Axis) :=
  let d := basis S i x
  let e := basis S i y
  let f := basis S i z
  vec (sub S e f) (S.add e f) (sub S f d) (S.add f d) (sub S d e) n

def arm3 (n : Nat) (i : Axis) :=
  let g := basis S i x
  let h := basis S i y
  let j := basis S i z
  vec (S.add h j) (sub S h j) (S.add j g) (sub S j g) (S.add g h) n

theorem halfDouble (h : S.add S.o S.o ≠ S.z) (a : F) :
    S.mul (S.inv (S.add S.o S.o)) (S.add a a) = a := by
  have v : S.add a a = S.mul (S.add S.o S.o) a := by rw [rightDist,oneMul]
  rw [v,← S.ma,S.mi _ h,oneMul]

theorem normalized (u : F) (a b c : Nat → Axis → F) (d : Nat) (i j k : Axis) :
    three S (fun r w => S.mul u (a r w)) b c d i j k =
    S.mul u (three S a b c d i j k) := by
  induction d with
  | zero => exact (S.mz _).symm
  | succ d ih => rw [three,three,ih,S.ma,S.dist]

theorem alternatingUpper (h : S.add S.o S.o ≠ S.z) :
    ∃ a b c : Nat → Axis → F, ∀ i j k, three S a b c 5 i j k = levi S i j k := by
  refine ⟨fun r i => S.mul (S.inv (S.add S.o S.o)) (arm1 S r i),arm2 S,arm3 S,?_⟩
  intro i j k
  have v : three S (arm1 S) (arm2 S) (arm3 S) 5 i j k =
      five S (basis S i x) (basis S i y) (basis S i z)
        (basis S j x) (basis S j y) (basis S j z)
        (basis S k x) (basis S k y) (basis S k z) := by
    unfold five
    let T := fun r => S.mul (arm1 S r i) (S.mul (arm2 S r j) (arm3 S r k))
    change S.add (S.add (S.add (S.add (S.add S.z (T 0)) (T 1)) (T 2)) (T 3)) (T 4) =
      S.add (S.add (S.add (T 0) (T 1)) (S.add (T 2) (T 3))) (T 4)
    rw [zeroAdd,S.aa (S.add _ _) (T 2)]
  rw [normalized,v,signedFive,basisValue,halfDouble S h]

theorem alternatingRankFive (h : S.add S.o S.o ≠ S.z) :
    (∃ a b c : Nat → Axis → F, ∀ i j k, three S a b c 5 i j k = levi S i j k) ∧
    (∀ d (a b c : Nat → Axis → F), (∀ i j k, three S a b c d i j k = levi S i j k) → 5≤d) :=
  ⟨alternatingUpper S h, fun _ a b c => alternatingLower S h a b c⟩

/- A genuine trilinear term bound for one fixed target. Project the
   first label space to three rows, then use the skew block directly.
   There is no sparsity assumption on any of the three factor arrays. -/
def compress (T : Nat → Y → Z → F) (U : Axis → Nat → F) (m : Nat)
    (i : Axis) (b : Y) (c : Z) :=
  dot S (U i) (fun a => T a b c) m

theorem absorb (u a : Nat → F) (b c : F) (m : Nat) :
    dot S u (fun j => S.mul (S.mul (a j) b) c) m =
      S.mul (dot S u a m) (S.mul b c) := by
  rw [dotComm S u, dotComm S u a, S.mc (dot _ _ _ _),← dotScaled]
  apply dotRestrict
  intro i _
  rw [S.ma (a i),S.mc (a i)]

theorem compressCP (A : Nat → Nat → F) (B : Y → Nat → F) (C : Z → Nat → F)
    (d m : Nat) (U : Axis → Nat → F) (i : Axis) (b : Y) (c : Z) :
    compress S (cp S A B C d) U m i b c =
    three S (fun j k => dot S (U k) (fun a => A a j) m)
      (fun j y => B y j) (fun j z => C z j) d i b c := by
  induction d with
  | zero => exact allZero S _ _ _ (fun _ _ => S.mz _)
  | succ d ih =>
    change dot S (U i) (fun x => S.add (cp S A B C d x b c)
      (S.mul (S.mul (A x d) (B b d)) (C c d))) m = _
    unfold compress at ih
    rw [dotRightPlus,ih,absorb,three]

inductive Row (X F : Type) where
  | raw (i : X)
  | plus (a b : Row X F)
  | times (k : F) (a : Row X F)

def rowEval (T : X → Y → F) : Row X F → Y → F
  | .raw i, arg => T i arg
  | .plus a b,arg => S.add (rowEval T a arg) (rowEval T b arg)
  | .times k a,arg => S.mul k (rowEval T a arg)

theorem rowDot {T : X → Y → F} {A : X → Nat → F} {B : Y → Nat → F}
    (h : ∀ i j, dot S (A i) (B j) d = T i j) (w : Row X F) (j : Y) :
    dot S (rowEval S A w) (B j) d = rowEval S T w j := by
  induction w with
  | raw i => exact h _ _
  | plus a b ha hb =>
    rw [dotComm]
    rw [dotComm] at ha hb
    exact (dotRightPlus S _ _ _ _).trans (by rw [ha,hb];rfl)
  | times k a ha => exact (dotScaled S _ _ _ _).trans (congrArg (S.mul k) ha)

theorem eliminationBound {T : X → Y → F} (w : Nat → Row X F) (v : Nat → Y)
    (yes : ∀ i, i<k → rowEval S T (w i) (v i)=S.o)
    (no : ∀ i j, i<j → j<k → rowEval S T (w i) (v j)=S.z)
    (h : Linear S T d) : k≤d := by
  obtain ⟨A,B,q⟩:=h
  apply triangleBound S (fun i => rowEval S A (w i)) (fun j => B (v j))
  · intro i hi
    rw [rowDot S q,yes _ hi]
  · intro i j lt hj
    rw [rowDot S q,no _ _ lt hj]

theorem unrestrictedSigned (A : Nat → Nat → F) (B : Y → Nat → F) (C : Z → Nat → F)
    (d m : Nat) (U : Axis → Nat → F)
    (w : Nat → Row (Axis × Y) F) (v : Nat → (Axis × Z))
    (yes : ∀ i, i<k → rowEval S (block S (compress S (cp S A B C d) U m)) (w i) (v i)=S.o)
    (no : ∀ i j, i<j → j<k →
      rowEval S (block S (compress S (cp S A B C d) U m)) (w i) (v j)=S.z) :
    k ≤ 2*d := by
  apply eliminationBound S w v yes no
  have h:=blockCost S (fun j k => dot S (U k) (fun a => A a j) m)
    (fun j y => B y j) (fun j z => C z j) d
  apply replaceLinear S h
  intro p q
  exact skewPointwise S (fun i => (compressCP S A B C d m U i p.2 q.2).symm) p.1 q.1

/- Pack independent row factorizations into a single CP decomposition.
   Consequently the one sided nonzero entry bound is attained exactly,
   even though the optimal choices on different sides may differ. -/
def concat (u v : Nat → F) (a i : Nat) := if i<a then u i else v (i-a)

theorem removeIndex (a b : Nat) : (a+b)-a=b := by
  rw [Nat.add_comm]
  induction a with
  | zero => rfl
  | succ j ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih

theorem lastIndex (u v : Nat → F) (a b : Nat) : concat u v a (a+b)=v b := by
  rw [concat,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),removeIndex]

theorem pairDot (a b : Nat) (u v e f : Nat → F) :
    dot S (concat u v a) (concat e f a) (a+b) = S.add (dot S u e a) (dot S v f b) := by
  induction b with
  | zero =>
    change _ = S.add _ S.z
    rw [S.az]
    apply dotRestrict
    intro i g
    change i<a at g
    rw [concat,concat,ite_eq_left g,ite_eq_left g]
  | succ b ih =>
    rw [← Nat.add_assoc,dot,ih]
    rw [lastIndex,lastIndex,S.aa]
    rfl

theorem catActive (a b : Nat) (u v : Nat → F) :
    mass (fun j => paid S (concat u v a j)) (a+b) =
    mass (fun j => paid S (u j)) a + mass (fun j => paid S (v j)) b := by
  induction b with
  | zero =>
    have both : ∀ i, i<a → paid S (concat u v a i)=paid S (u i) :=
      fun i h => congrArg (paid S) (ite_eq_left h)
    exact Nat.le_antisymm (OrderCounting.compare (fun i u0 => Nat.le_of_eq (both i u0)))
      (OrderCounting.compare (fun i u0 => Nat.le_of_eq (both i u0).symm))
  | succ b ih =>
    rw [← Nat.add_assoc,mass,ih,Nat.add_assoc]
    rw [lastIndex]
    rfl

theorem catJoin (a b : Nat) (u v e f z0 w : Nat → F) :
    dot S (fun j => S.mul (concat u v a j) (concat e f a j)) (concat z0 w a) (a+b) =
      S.add (dot S (fun j => S.mul (u j) (e j)) z0 a)
        (dot S (fun j => S.mul (v j) (f j)) w b) := by
  rw [← pairDot]
  apply dotRestrict
  intro i _
  unfold concat
  split <;> rfl

theorem zeroActive (b : Nat) : mass (fun _ => paid S S.z) b=0 := by
  rw [flat,paid,ite_eq_left rfl,Nat.mul_zero]

theorem unitActive (b : Nat) : mass (fun _ => paid S S.o) b=b := by
  rw [flat,paid,ite_eq_right (Ne.symm S.nz),Nat.mul_one]

theorem packRows {T : Nat → Y → Z → F} {K : Nat → Nat} {v : Nat}
    (h : RoutedSlices S T v K) :
    ∃ (A : Nat → Nat → F) (B : Y → Nat → F) (C : Z → Nat → F),
      ∀ i, i<v → sends S A (mass K v) i = K i ∧
        ∀ y z, cp S A B C (mass K v) i y z=T i y z := by
  induction v with
  | zero => exact ⟨fun _ _ => S.z,fun _ _ => S.z,fun _ _ => S.z,fun _ a => nomatch a⟩
  | succ v ih =>
    obtain ⟨A,B,C,eq⟩:=ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _)))
    obtain ⟨U,V,fac⟩:=h v (Nat.lt_succ_self _)
    let m:=mass K v
    let z0:=fun _ : Nat => S.z
    let o:=fun _ : Nat => S.o
    let A' := fun i => if i=v then concat z0 o m else concat (A i) z0 m
    let B' := fun y => concat (B y) (U y) m
    let C' := fun z => concat (C z) (V z) m
    refine ⟨A',B',C',?_⟩
    intro i hi
    change sends S A' (m+K v) i = K i ∧ ∀ y z, cp S A' B' C' (m+K v) i y z=T i y z
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl lt =>
      constructor
      · unfold sends A'
        rw [ite_eq_right (Nat.ne_of_lt lt),catActive,zeroActive]
        exact (eq i lt).1
      · intro y z
        unfold cp A' B' C'
        rw [ite_eq_right (Nat.ne_of_lt lt),catJoin]
        have zero : dot S (fun j => S.mul (z0 j) (U y j)) (V z) (K v) = S.z :=
          allZero S _ _ _ (by intro j _;unfold z0;rw [zeroMul,zeroMul])
        rw [zero,S.az]
        exact (eq i lt).2 y z
    | inr same =>
      rw [same]
      constructor
      · unfold sends A'
        rw [ite_eq_left rfl,catActive]
        unfold z0 o
        rw [zeroActive,unitActive,Nat.zero_add]
      · intro y z
        unfold cp A' B' C'
        rw [ite_eq_left rfl,catJoin]
        have zero : dot S (fun j => S.mul (z0 j) (B y j)) (C z) m = S.z :=
          allZero S _ _ _ (by intro j _;unfold z0;rw [zeroMul,zeroMul])
        rw [zero,zeroAdd,← fac]
        apply dotRestrict
        intro j _
        unfold o
        rw [oneMul]

def Realizes (T : Nat → Y → Z → F) (v r : Nat) (A : Nat → Nat → F)
    (B : Y → Nat → F) (C : Z → Nat → F) :=
  ∀ i, i<v → ∀ y z, cp S A B C r i y z=T i y z

theorem exactCPCommunication {T : Nat → Y → Z → F} {K : Nat → Nat} {v : Nat}
    (chart : ∀ i, i<v → EdgeChart S (T i) (K i)) :
    (∃ A B C, Realizes S T v (mass K v) A B C ∧ Charge S A (mass K v) v=mass K v) ∧
    (∀ r A B C, Realizes S T v r A B C → mass K v ≤ Charge S A r v) := by
  obtain ⟨upper,lower⟩:=exactSliceCommunication S chart
  constructor
  · obtain ⟨A,B,C,fac⟩:=packRows S upper
    refine ⟨A,B,C,fun i hi => (fac i hi).2,?_⟩
    exact Nat.le_antisymm (OrderCounting.compare (fun i u => Nat.le_of_eq (fac i u).1))
      (OrderCounting.compare (fun i u => Nat.le_of_eq (fac i u).1.symm))
  · intro s A B C h
    apply lower
    exact fun i u => replaceLinear S (activeLinear S A B C s i) (h i u)

/- Substitution for a full flag of triangular slices. All coefficients
   may cancel. Eliminating the last slice consumes one live channel,
   even if an arbitrary number of other channels have zero coefficients. -/
theorem cpAssoc (A B C : Nat → Nat → F) (d i j k : Nat) :
    cp S A B C d i j k = dot S (A i) (fun t => S.mul (B j t) (C k t)) d :=
  dotRestrict S _ _ _ _ _ (fun _ _ => S.ma _ _ _)

theorem vanishes (A B C : Nat → Nat → F) (i j k : Nat)
    (empty : ∀ a, a<d → A i a = S.z) : cp S A B C d i j k = S.z := by
  rw [cpAssoc]
  apply allZero
  intro a ha
  rw [empty _ ha,zeroMul]

theorem countMark {i d : Nat} (h : i<d) :
    mass (fun j => if j=i then 1 else 0) d=1 := by
  induction d with
  | zero => nomatch h
  | succ d ih =>
    rw [mass]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl lt => rw [ih lt,ite_eq_right (Ne.symm (Nat.ne_of_lt lt))]
    | inr eq =>
      rw [eq,ite_eq_left rfl]
      have z : mass (fun j => if j=d then 1 else 0) d=0 := by
        apply Nat.le_antisymm _ (Nat.zero_le _)
        apply Nat.le_trans _ (Nat.le_of_eq (show mass (fun _ => 0) d=0 by rw [flat,Nat.mul_zero]))
        apply OrderCounting.compare
        intro j hj
        rw [ite_eq_right (Nat.ne_of_lt hj)]
        exact Nat.le_refl _
      rw [z]

theorem dropCost (budget : Nat → Nat) {i d : Nat} (h : i<d) (active : 1≤budget i) :
    mass (fun j => if j=i then 0 else budget j) d + 1 ≤ mass budget d := by
  have g := OrderCounting.compare (n:=d)
    (f:=fun j => (if j=i then 0 else budget j) + (if j=i then 1 else 0))
    (g:=budget) (by
      intro j _
      by_cases e : j=i
      · rw [e,ite_eq_left rfl,ite_eq_left rfl]; exact active
      · rw [ite_eq_right e,ite_eq_right e];exact Nat.le_refl _)
  rw [together,countMark h] at g
  exact g

def Flag (T : Nat → Nat → Nat → F) (m n : Nat) :=
  ∀ i j k, i≤m →
    (i+(j+k)=n → T i j k=S.o) ∧ (n<i+(j+k) → T i j k=S.z)

theorem plusBack {i n : Nat} (u : i≤n) : (n-i)+i=n := by
  obtain ⟨a,ha⟩:=Nat.le.dest u
  rw [← ha,removeIndex,Nat.add_comm]

theorem firstSlice {A B C : Nat → Nat → F}
    (h : Flag S (cp S A B C d) 0 n) : n+1≤sends S A d 0 := by
  obtain ⟨U,V,e⟩:=activeLinear S A B C d 0
  apply triangleBound S (fun i => U (n-i)) V
  · intro i hi
    rw [e]
    apply (h _ _ _ (Nat.le_refl _)).1
    rw [Nat.zero_add,plusBack (Nat.le_of_lt_succ hi)]
  · intro i j lt hj
    rw [e]
    apply (h _ _ _ (Nat.le_refl _)).2
    rw [Nat.zero_add]
    have z:=Nat.add_lt_add_left lt (n-i)
    rw [plusBack (Nat.le_of_lt_succ (Nat.lt_trans lt hj))] at z
    exact z

theorem paidAt (a : F) : paid S a ≤ 1 := by
  unfold paid
  cases S.test a with
  | isTrue h => rw [ite_eq_left h];exact Nat.zero_le _
  | isFalse h => rw [ite_eq_right h];exact Nat.le_refl _

theorem paidNZ (a : F) (h : a≠S.z) : paid S a=1 := by rw [paid,ite_eq_right h]

theorem paidZ : paid S S.z=0 := by rw [paid,ite_eq_left rfl]

theorem flagged (A B C : Nat → Nat → F) (budget : Nat → Nat) (m : Nat)
    (le : m≤n)
    (h : Flag S (cp S A B C d) m n)
    (pays : ∀ i, i≤m → ∀ j, j<d → paid S (A i j) ≤ budget j) :
    n+1+m ≤ mass budget d := by
  induction m generalizing A budget with
  | zero =>
    exact Nat.le_trans (firstSlice S h) (OrderCounting.compare (pays 0 (Nat.le_refl _)))
  | succ m ih =>
    have mm:=Nat.le_refl (m+1)
    have extend : ∀ i, i≤m → i≤m+1 := fun i u => Nat.le_trans u (Nat.le_succ _)
    cases FiberRank.pivot S (A (m+1)) d with
    | inl empty =>
      have g:=vanishes S A B C (m+1) (n-(m+1)) 0 empty
      have a0 := (h _ (n-(m+1)) 0 mm).1
        ((Nat.add_comm _ _).trans (plusBack le))
      exact False.elim (S.nz (g.symm.trans a0))
    | inr found =>
      obtain ⟨p,hp,nz⟩:=found
      let c:=fun i => S.mul (S.neg (A i p)) (S.inv (A (m+1) p))
      let D:=fun i j => S.add (A i j) (S.mul (c i) (A (m+1) j))
      have zero : ∀ i, D i p=S.z := by
        intro i
        unfold D c
        rw [S.ma,S.mi _ nz,S.mo,S.an]
      have eq : ∀ i j k, i≤m → n≤i+(j+k) →
          cp S D B C d i j k=cp S A B C d i j k := by
        intro i j k hi g
        have lt:=Nat.lt_of_le_of_lt g (Nat.add_lt_add_right (show i<m+1 from Nat.succ_le_succ hi) (j+k))
        have e:=(h _ _ _ mm).2 lt
        rw [cpAssoc] at e
        rw [cpAssoc,cpAssoc]
        unfold D
        rw [axpy,e,S.mz,S.az]
      have newFlag : Flag S (cp S D B C d) m n := by
        intro i j k u
        constructor
        · intro e
          rw [eq i j k u (Nat.le_of_eq e.symm)]
          exact (h _ _ _ (extend _ u)).1 e
        · intro v
          rw [eq i j k u (Nat.le_of_lt v)]
          exact (h _ _ _ (extend _ u)).2 v
      let R:=fun j => if j=p then 0 else budget j
      have newCost : ∀ i, i≤m → ∀ j, j<d → paid S (D i j) ≤ R j := by
        intro i hi j hj
        unfold R
        by_cases e : j=p
        · rw [e,ite_eq_left rfl,zero,paidZ];exact Nat.le_refl _
        rw [ite_eq_right e]
        cases S.test (A (m+1) j) with
        | isFalse live =>
          have g:=pays _ mm j hj
          rw [paidNZ S _ live] at g
          exact Nat.le_trans (paidAt S _) g
        | isTrue dead =>
          unfold D
          rw [dead,S.mz,S.az]
          exact pays _ (extend _ hi) _ hj
      have live:=pays _ mm _ hp
      rw [paidNZ S _ nz] at live
      exact Nat.le_trans
        (Nat.succ_le_succ (ih D R (Nat.le_trans (Nat.le_succ _) le) newFlag newCost))
        (dropCost budget hp live)

theorem flagRank (A B C : Nat → Nat → F) (h : Flag S (cp S A B C d) n n) :
    n+1+n ≤ d := by
  have g:=flagged S A B C (fun _=>1) n (Nat.le_refl _) h (fun _ _ _ _ => paidAt S _)
  rw [flat,Nat.mul_one] at g
  exact g

/- Apply the same finite difference basis separately to all three
   inputs. There is no cost assumption on the factors in this argument. -/
def steps (f : Nat → F) : Nat → Nat → F
  | 0,t => f t
  | k+1,t => S.add (steps f k t) (steps f k (t+1))

def changeBasis (A : Nat → Nat → F) (i l j : Nat) :=
  steps S (fun k => A k j) i l

def tri (a b c : Nat → F) (d : Nat) := dot S (fun j => S.mul (a j) (b j)) c d

theorem rotate (a b c : Nat → F) (d : Nat) : tri S a b c d=tri S b c a d := by
  apply dotRestrict
  intro i _
  rw [S.ma,S.mc (a i)]

theorem sumFirst (a a' b c : Nat → F) (d : Nat) :
    tri S (fun i => S.add (a i) (a' i)) b c d = S.add (tri S a b c d) (tri S a' b c d) := by
  rw [rotate,rotate S a b c,rotate S a' b c]
  exact dotRightPlus S _ _ _ _

theorem sumSecond (a b b' c : Nat → F) (d : Nat) :
    tri S a (fun i => S.add (b i) (b' i)) c d = S.add (tri S a b c d) (tri S a b' c d) := by
  rw [rotate,sumFirst,rotate S a b c,rotate S a b' c]

theorem sumThird (a b c c' : Nat → F) (d : Nat) :
    tri S a b (fun i => S.add (c i) (c' i)) d = S.add (tri S a b c d) (tri S a b c' d) :=
  dotRightPlus S _ _ _ _

theorem threeChanges (f : Nat → F) (A B C : Nat → Nat → F)
    (expr : ∀ a b c, cp S A B C d a b c=f (a+(b+c))) (i j k : Nat) :
    ∀ l r t, tri S (changeBasis S A i l) (changeBasis S B j r) (changeBasis S C k t) d =
      steps S f (i+(j+k)) (l+(r+t)) := by
  induction i with
  | zero =>
    induction j with
    | zero =>
      induction k with
      | zero =>
        intro l r t
        exact expr _ _ _
      | succ k ih =>
        intro l r t
        rw [Nat.zero_add,Nat.zero_add]
        change tri S _ _ (fun u => S.add (changeBasis S C k t u) (changeBasis S C k (t+1) u)) d = _
        rw [sumThird,ih,ih,Nat.zero_add,Nat.zero_add,steps]
        rfl
    | succ j ih =>
      intro l r t
      change tri S _ (fun u => S.add (changeBasis S B j r u) (changeBasis S B j (r+1) u)) _ d=_
      rw [sumSecond,ih,ih,Nat.zero_add,Nat.zero_add,Nat.succ_add j k,Nat.succ_add r t,steps]
      rfl
  | succ i ih =>
    intro l r t
    change tri S (fun u => S.add (changeBasis S A i l u) (changeBasis S A i (l+1) u)) _ _ d=_
    rw [sumFirst,ih,ih,Nat.succ_add i,Nat.succ_add l,steps]

theorem twoZero (binary : S.add S.o S.o=S.z) (a : F) : S.add a a = S.z := by
  have h:=S.dist a S.o S.o
  rw [binary,S.mz,S.mo] at h
  exact h.symm

theorem composeSteps (f : Nat → F) (m n x : Nat) :
    steps S f (m+n) x = steps S (steps S f m) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,steps,ih,ih]
    rfl

theorem plusTwo (n : Nat) : two (n+1)=two n+two n := Nat.mul_two _

theorem dyadicStep (binary : S.add S.o S.o=S.z) (f : Nat → F) (n x : Nat) :
    steps S f (two n) x = S.add (f x) (f (x+two n)) := by
  induction n generalizing x f with
  | zero => rfl
  | succ n ih =>
    rw [plusTwo,composeSteps,ih,ih,ih,← Nat.add_assoc x (two n) (two n)]
    rw [S.aa,← S.aa (f (x+two n)),twoZero S binary,zeroAdd]

def orbit (f : Nat → F) (g s : Nat) : Nat → F
  | 0 => S.z
  | n+1 => S.add (orbit f g s n) (f (s+g*n))

theorem appendOrbit (f : Nat → F) (g s n m : Nat) :
    orbit S f g s (n+m) = S.add (orbit S f g s n) (orbit S f g (s+g*n) m) := by
  induction m with
  | zero => exact (S.az _).symm
  | succ j ih =>
    rw [← Nat.add_assoc,orbit,ih,orbit, S.aa,Nat.mul_add, Nat.add_assoc s]

def order (g : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => order g r + g * two r

theorem orderSize (g r : Nat) : order g r + g = g * two r := by
  induction r with
  | zero =>
    change 0+g=g*1
    rw [Nat.zero_add,Nat.mul_one]
  | succ j ih =>
    change order g j + g * two j + g = _
    rw [plusTwo,Nat.mul_add,Nat.add_right_comm,ih]

theorem orbitStep (binary : S.add S.o S.o=S.z) (f : Nat → F) (b m s : Nat) :
    steps S f (order (two b) m) s = orbit S f (two b) s (two m) := by
  induction m generalizing s with
  | zero =>
    change f s = S.add S.z (f (s+two b*0))
    rw [Nat.mul_zero,Nat.add_zero,zeroAdd]
  | succ m ih =>
    rw [order,plusTwo,composeSteps,← OrderCounting.product,dyadicStep S binary,
        OrderCounting.product,ih,ih,appendOrbit]

theorem cancelF (a b c : F) (eq : S.add a c=S.add b c) : a=b := by
  have e:=congrArg (fun v => S.add v (S.neg c)) eq
  change S.add (S.add a c) _ = S.add (S.add b c) _ at e
  rw [S.aa,S.aa,S.an,S.az,S.az] at e
  exact e

theorem firstOrbit (f : Nat → F) (g s n : Nat) :
    S.add (orbit S f g (s+g) n) (f s) = orbit S f g s (n+1) := by
  have l:=appendOrbit S f g s 1 n
  rw [Nat.add_comm 1 n,Nat.mul_one] at l
  have w : orbit S f g s 1=f s := by
    change S.add S.z (f (s+g*0))=_
    rw [Nat.mul_zero,Nat.add_zero,zeroAdd]
  rw [l,w,S.ac]

theorem orbitMove (f : Nat → F) (g s n : Nat) (period : ∀ i, f (i+g*n) = f i) :
    orbit S f g (s+g) n = orbit S f g s n := by
  apply cancelF S _ _ (f s)
  rw [firstOrbit,orbit,period]

theorem radix (g : Nat) (pos0 : 0<g) (x0 : Nat) :
    ∃ a t, t<g ∧ x0=a*g+t := by
  induction x0 with
  | zero => exact ⟨0,0,pos0,by rw [Nat.zero_mul]⟩
  | succ j ih =>
    obtain ⟨a,t,lt,e⟩:=ih
    cases Nat.lt_or_eq_of_le lt with
    | inl t1 => exact ⟨a,t+1,t1,by rw [e,Nat.add_assoc]⟩
    | inr t1 =>
      refine ⟨a+1,0,pos0,?_⟩
      rw [e,Nat.succ_mul,Nat.add_zero,Nat.add_assoc]
      exact congrArg (a*g+·) t1

def BinaryWindow (f : Nat → F) (g h t : Nat) :=
    (∀ i, f (i+g*h)=f i) ∧ (∀ i, i<g*t → f i=S.o) ∧
    (∀ i, g*t≤i → i<g*h → f i=S.z)

theorem oddTotal (binary : S.add S.o S.o=S.z) (f : Nat → F) (g s t : Nat)
    (ones : ∀ j, j<t+t+1 → f (s+g*j)=S.o) : orbit S f g s (t+t+1)=S.o := by
  induction t with
  | zero =>
    rw [orbit,ones _ (Nat.lt_succ_self _)]
    exact zeroAdd S _
  | succ t ih =>
    have e : t+1+(t+1)+1 = t+t+1+1+1 := by rw [Nat.succ_add];rfl
    rw [e] at ones ⊢
    have h:=ih (fun i v=>ones _ (Nat.lt_trans v (Nat.lt_succ_of_le (Nat.le_succ _))))
    rw [orbit,orbit,h,ones _ (Nat.lt_succ_of_le (Nat.le_succ _)),ones _ (Nat.lt_succ_self _),
       twoZero S binary,zeroAdd]

theorem binaryOrbit (binary : S.add S.o S.o=S.z) (f : Nat → F) {g h t : Nat}
    (size : t+t+1≤h) (pos0 : 0<g)
    (test : BinaryWindow S f g h (t+t+1)) (i : Nat) : orbit S f g i h=S.o := by
  have short : ∀ s, s<g → orbit S f g s h=S.o := by
    intro s hi
    have ones : ∀ j, j<t+t+1 → f (s+g*j)=S.o := by
      intro j hj
      apply test.2.1
      rw [Nat.add_comm,Nat.mul_comm g j,Nat.mul_comm g (t+t+1)]
      exact TreeCarry.radixLt hj hi
    have constant : ∀ k, t+t+1≤k → k≤h → orbit S f g s k=S.o := by
      intro k le
      induction le with
      | refl => exact fun _ => oddTotal S binary f g s t ones
      | @step k le ih =>
        intro bound
        have zero : f (s+g*k)=S.z := by
          apply test.2.2
          · exact Nat.le_trans (Nat.mul_le_mul_left g le) (Nat.le_add_left _ _)
          · rw [Nat.add_comm,Nat.mul_comm g k,Nat.mul_comm g h]
            exact TreeCarry.radixLt bound hi
        rw [orbit,zero,S.az]
        exact ih (Nat.le_trans (Nat.le_succ _) bound)
    exact constant _ size (Nat.le_refl _)
  obtain ⟨a,s,less,eq⟩:=radix g pos0 i
  rw [eq]
  clear eq
  induction a with
  | zero => rw [Nat.zero_mul,Nat.zero_add];exact short _ less
  | succ a ih =>
    rw [Nat.succ_mul,Nat.add_right_comm,orbitMove S f g _ h test.1]
    exact ih

theorem dies (binary : S.add S.o S.o=S.z) (f : Nat → F) (r : Nat)
    (last : ∀ x, steps S f r x=S.o)
    (j : Nat) (later : r<j) (x : Nat) : steps S f j x=S.z := by
  induction later generalizing x with
  | refl =>
    change steps S f (r+1) x=S.z
    rw [steps,last,last,binary]
  | step u ih =>
    rw [steps,ih,ih,S.az]

/-- In characteristic two put M = g times H, with both factors powers
    of two. The window has length g times an odd number. On the entire
    cyclic group every signed trilinear decomposition needs at least
    2(M-g)+1 terms. No Fourier splitting assumption is made. -/
theorem binaryCyclicSignedRank (binary : S.add S.o S.o=S.z)
    (b m t : Nat) (f : Nat → F) (A B C : Nat → Nat → F)
    (size : t+t+1≤two m)
    (test : BinaryWindow S f (two b) (two m) (t+t+1))
    (e : ∀ i j k, cp S A B C d i j k=f (i+(j+k))) :
    let r0:=order (two b) m
    r0+1+r0≤d := by
  let r0:=order (two b) m
  have last : ∀ i, steps S f r0 i = S.o :=
    fun i => (orbitStep S binary f b m i).trans (binaryOrbit S binary f size (pos _) test i)
  apply flagRank S (fun i => changeBasis S A i 0) (fun j => changeBasis S B j 0)
    (fun k => changeBasis S C k 0)
  intro i j k _
  have g:=threeChanges S f A B C e i j k 0 0 0
  change (i+(j+k)=r0 → tri S _ _ _ d=S.o) ∧ (r0<i+(j+k) → tri S _ _ _ d=S.z)
  constructor
  · intro z0
    rw [g,z0]
    exact last _
  · intro lt
    rw [g]
    exact dies S binary f _ last _ lt _

/-- Only the total coordinate must be attainable. The three arms need
    not cover any individual residue set. The extra hypothesis is that
    the whole proposed decomposition is a function of the sum even
    outside the supported triples. -/
theorem invariantExtensionRank (binary : S.add S.o S.o=S.z) (b m t : Nat)
    (f v : Nat → F) (A B C : Nat → Nat → F) (E : Nat → Nat → Nat → Prop)
    (size : t+t+1≤two m)
    (test : BinaryWindow S f (two b) (two m) (t+t+1))
    (coverage : ∀ x, ∃ i j k, E i j k ∧ f x=f (i+(j+k)) ∧ v x=v (i+(j+k)))
    (global : ∀ i j k, cp S A B C d i j k=v (i+(j+k)))
    (localFit : ∀ i j k, E i j k → cp S A B C d i j k=f (i+(j+k))) :
    let r0:=order (two b) m
    r0+1+r0≤d := by
  have same : ∀ x, v x=f x := by
    intro w
    obtain ⟨i,j,k,h,u,z0⟩:=coverage w
    exact z0.trans ((global i j k).symm.trans ((localFit i j k h).trans u.symm))
  exact binaryCyclicSignedRank S binary b m t f A B C size test
    (fun i j k => (global i j k).trans (same _))

/- Interpolation in the other direction. Each elimination removes one
   node from a finite moment problem. This constructs all the coefficients
   as functions of the input sequence and uses no choice principle. -/
theorem subCancel (a b : F) : S.add (sub S a b) b = a := by
  rw [sub,S.aa,S.ac (S.neg b),S.an,S.az]

theorem subNonzero {a b : F} (h : a ≠ b) : sub S a b ≠ S.z := by
  intro e
  have v:=subCancel S a b
  rw [e,zeroAdd] at v
  exact h v.symm

theorem subEq {a b c : F} (h : sub S a c=sub S b c) : a=b :=
  cancelF S a b (S.neg c) h

def mon (x0 : F) : Nat → F
  | 0 => S.o
  | i+1 => S.mul x0 (mon x0 i)

def moment (nodes coeff : Nat → F) (j d : Nat) :=
  dot S coeff (fun i => mon S (nodes i) j) d

def zeroAt (nodes coeff : Nat → F) (u : F) (i : Nat) :=
  S.mul (sub S (nodes i) u) (coeff i)

theorem moveMoment (nodes coeff : Nat → F) (u : F) (j d : Nat) :
    sub S (moment S nodes coeff (j+1) d) (S.mul u (moment S nodes coeff j d)) =
      moment S nodes (zeroAt S nodes coeff u) j d := by
  unfold moment sub
  have moved : S.mul u (dot S coeff (fun i => mon S (nodes i) j) d) =
      dot S coeff (fun i => S.mul u (mon S (nodes i) j)) d := by
    rw [dotComm S coeff,dotComm S coeff, dotScaled]
  rw [moved,← difference]
  apply dotRestrict
  intro i _
  unfold zeroAt sub
  rw [mon,S.mc (S.add _ _) (coeff i),S.ma (coeff i),rightDist,negMul]

def reduced (f : Nat → F) (u : F) (j : Nat) := sub S (f (j+1)) (S.mul u (f j))

def divided (nodes : Nat → F) (u : F) (c : Nat → F) (i : Nat) :=
  S.mul (S.inv (sub S (nodes i) u)) (c i)

def interpolate (nodes : Nat → F) : Nat → (Nat → F) → Nat → F
  | 0,_ => fun _ => S.z
  | d+1,f =>
    let c:=interpolate nodes d (reduced S f (nodes d))
    let b:=divided S nodes (nodes d) c
    put b (sub S (f 0) (moment S nodes b 0 d)) d

def Different (nodes : Nat → F) (d : Nat) :=
  ∀ i j, i<j → j<d → nodes i≠nodes j

theorem firstMoment (nodes f : Nat → F) (d : Nat) :
    moment S nodes (interpolate S nodes (d+1) f) 0 (d+1) = f 0 := by
  let c:=interpolate S nodes d (reduced S f (nodes d))
  let b:=divided S nodes (nodes d) c
  let a:=sub S (f 0) (moment S nodes b 0 d)
  have e : moment S nodes (put b a d) 0 d = moment S nodes b 0 d := by
    apply dotRestrict
    intro i hi
    rw [put,ite_eq_right (Nat.ne_of_lt hi)]
  change S.add (moment S nodes (put b a d) 0 d) (S.mul (put b a d d) S.o)=f 0
  rw [e,put,ite_eq_left rfl,S.mo,S.ac]
  exact subCancel S _ _

theorem lowerMoment (nodes f : Nat → F) (d j : Nat) (distinct : Different nodes (d+1)) :
    moment S nodes (zeroAt S nodes (interpolate S nodes (d+1) f) (nodes d)) j (d+1) =
    moment S nodes (interpolate S nodes d (reduced S f (nodes d))) j d := by
  unfold moment
  have vanish : zeroAt S nodes (interpolate S nodes (d+1) f) (nodes d) d = S.z := by
    rw [zeroAt,sub,S.an,zeroMul]
  rw [← dropLast S vanish]
  apply dotRestrict
  intro i hi
  have nz:=subNonzero S (distinct i d hi (Nat.lt_succ_self _))
  rw [zeroAt,interpolate,put,ite_eq_right (Nat.ne_of_lt hi),divided,
      ← S.ma,S.mc (sub S _ _) (S.inv _),S.mi _ nz,oneMul]

theorem interpolation (nodes f : Nat → F) (d : Nat) (distinct : Different nodes d)
    (j : Nat) (hj : j<d) : moment S nodes (interpolate S nodes d f) j d = f j := by
  induction d generalizing f j with
  | zero => nomatch hj
  | succ d ih =>
    have old : Different nodes d :=
      fun a b ab bd => distinct a b ab (Nat.lt_trans bd (Nat.lt_succ_self d))
    induction j with
    | zero => exact firstMoment S nodes f d
    | succ j prev =>
      have jj : j<d := Nat.le_of_succ_le_succ hj
      apply subEq S (c:=S.mul (nodes d) (moment S nodes (interpolate S nodes (d+1) f) j (d+1)))
      rw [moveMoment,lowerMoment S nodes f d j distinct,ih _ old _ jj,prev (Nat.lt_trans jj (Nat.lt_succ_self _))]
      rfl

theorem monPlus (a : F) (i j : Nat) : mon S a (i+j) = S.mul (mon S a i) (mon S a j) := by
  induction j with
  | zero => exact (S.mo _).symm
  | succ j ih =>
    rw [← Nat.add_assoc,mon,ih,mon,← S.ma,S.mc a (mon S a i),S.ma]

def extendNode (a : F) (r : Nat) : Nat → Nat → F
  | 0,i => if i≤r then mon S a i else S.z
  | t+1,i => S.add (extendNode a r t i) (extendNode a r t (i+1))

def liftNode (nodes : Nat → F) (r t i k : Nat) := extendNode S (nodes k) r t i

def dualNode (nodes : Nat → F) (r : Nat) (f : Nat → F) (k : Nat) :=
  interpolate S nodes (r+r+1) (fun j => steps S f j k)

theorem atOrigin (nodes : Nat → F) (f : Nat → F)
    (distinct : Different nodes (r+r+1)) (zero : ∀ m, r<m → ∀ x, steps S f m x = S.z)
    (i j k : Nat) :
    tri S (liftNode S nodes r 0 i) (liftNode S nodes r 0 j) (dualNode S nodes r f k) (r+r+1) =
      steps S f (i+j) k := by
  cases Nat.lt_or_ge r i with
  | inl lt =>
    rw [zero (i+j) (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _))]
    apply allZero
    intro h _
    rw [liftNode,extendNode,ite_eq_right (Nat.not_le_of_gt lt),zeroMul,zeroMul]
  | inr le =>
    cases Nat.lt_or_ge r j with
    | inl lt =>
      rw [zero (i+j) (Nat.lt_of_lt_of_le lt (Nat.le_add_left _ _))]
      apply allZero
      intro h _
      unfold liftNode
      rw [extendNode,extendNode,ite_eq_right (Nat.not_le_of_gt lt),S.mz,zeroMul]
    | inr le' =>
      have m:=interpolation S nodes (fun h => steps S f h k) (r+r+1) distinct (i+j)
        (Nat.lt_succ_of_le (Nat.add_le_add le le'))
      apply Eq.trans _ m
      unfold moment
      rw [dotComm]
      apply dotRestrict
      intro h _
      unfold liftNode
      rw [extendNode,extendNode,ite_eq_left le,ite_eq_left le',monPlus]
      rfl

theorem reconstruct (binary : S.add S.o S.o=S.z)
    (f : Nat → F) (m a : Nat) :
    S.add (steps S f m a) (steps S f (m+1) a)=steps S f m (a+1) := by
  rw [steps,← S.aa,twoZero S binary,zeroAdd]

theorem finiteInterpolation (binary : S.add S.o S.o=S.z) (nodes : Nat → F) (f : Nat → F)
    (distinct : Different nodes (r+r+1)) (zero : ∀ m, r<m → ∀ x, steps S f m x=S.z)
    (a b i j k : Nat) :
    tri S (liftNode S nodes r a i) (liftNode S nodes r b j) (dualNode S nodes r f k) (r+r+1) =
      steps S f (i+j) (a+(b+k)) := by
  induction a generalizing i with
  | zero =>
    rw [Nat.zero_add]
    induction b generalizing j with
    | zero =>
      rw [Nat.zero_add]
      exact atOrigin S nodes f distinct zero i j k
    | succ b ih =>
      change tri S _ (fun h => S.add (liftNode S nodes r b j h) (liftNode S nodes r b (j+1) h)) _ _=_
      rw [sumSecond,ih,ih,← Nat.add_assoc i j 1,reconstruct S binary,Nat.succ_add]
  | succ a ih =>
    change tri S (fun h => S.add (liftNode S nodes r a i h) (liftNode S nodes r a (i+1) h)) _ _ _=_
    rw [sumFirst,ih,ih,Nat.succ_add i j,Nat.succ_add a]
    exact reconstruct S binary f (i+j) (a+(b+k))

def FullRankAtMost (f : Nat → F) (d : Nat) :=
  ∃ A B C, ∀ i j k, cp S A B C d i j k=f (i+(j+k))

/-- Exact CP rank over any binary field having enough interpolation
    nodes. The lower bound also holds over the two element field. -/
theorem binaryCyclicExact (binary : S.add S.o S.o=S.z)
    (b m t : Nat) (f : Nat → F)
    (size : t+t+1≤two m)
    (test : BinaryWindow S f (two b) (two m) (t+t+1))
    (nodes : Nat → F) (different : Different nodes (order (two b) m+order (two b) m+1)) :
    let r0:=order (two b) m
    r0+two b=two (b+m) ∧ FullRankAtMost S f (r0+r0+1) ∧
      ∀ d, FullRankAtMost S f d → r0+r0+1≤d := by
  let r0:=order (two b) m
  have last : ∀ i, steps S f r0 i=S.o :=
    fun i => (orbitStep S binary f _ _ i).trans (binaryOrbit S binary f size (pos _) test i)
  refine ⟨(orderSize _ _).trans (OrderCounting.product _ _).symm,?_,?_⟩
  · refine ⟨fun a => liftNode S nodes r0 a 0,fun a => liftNode S nodes r0 a 0,
      dualNode S nodes r0 f,?_⟩
    exact fun i j k => finiteInterpolation S binary nodes f different (dies S binary f r0 last) i j 0 0 k
  · rintro q0 ⟨A,B,C,e⟩
    have z0:=binaryCyclicSignedRank S binary b m t f A B C size test e
    change r0+1+r0≤q0 at z0
    rw [Nat.add_right_comm] at z0
    exact z0

/- The other characteristic. A band here uses the reverse orientation
   of the same circular window. The coordinate change is a translation
   and reflection on each input separately. -/
structure Pulse (p : Nat → F) (M : Nat) : Prop where
  period : ∀ i, p (i+M)=p i
  top : p 0 = S.o
  off : ∀ i, 0<i → i<M → p i = S.z

def repeatVal (a : F) : Nat → F
  | 0 => S.z
  | k+1 => S.add (repeatVal a k) a

def band (p : Nat → F) (n x : Nat) := orbit S p 1 x n

variable {p0 : Nat → F} {h g L : Nat}

theorem orbitEq {f u : Nat → F} (g s n : Nat)
    (same : ∀ j, j<n → f (s+g*j)=u (s+g*j)) :
    orbit S f g s n=orbit S u g s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit,orbit,ih (fun i hi => same i (Nat.lt_trans hi (Nat.lt_succ_self _))),
        same _ (Nat.lt_succ_self _)]

theorem orbitPlus (f u : Nat → F) (g s n : Nat) :
    orbit S (fun i => S.add (f i) (u i)) g s n =
      S.add (orbit S f g s n) (orbit S u g s n) := by
  induction n with
  | zero => exact (S.az _).symm
  | succ n ih => rw [orbit,orbit,orbit,ih,groupFour]

theorem orbitTranslate (f : Nat → F) (g s n v : Nat) :
    orbit S (fun i => f (i+v)) g s n = orbit S f g (s+v) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit,orbit,ih,Nat.add_right_comm s]

theorem orbitConstant (a : F) (g s n : Nat) :
    orbit S (fun _ => a) g s n=repeatVal S a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit,ih];rfl

theorem pulseFull (c : Pulse S p0 M) (pos0 : 0<M) (s : Nat) :
    orbit S p0 1 s M=S.o := by
  induction s with
  | zero =>
    have k : ∀ i, 0<i → i≤M → orbit S p0 1 0 i = S.o := by
      intro i hi
      induction hi with
      | refl =>
        intro _
        change S.add S.z (p0 0) = S.o
        rw [c.top,zeroAdd]
      | @step j posj ih =>
        intro le
        rw [orbit,ih (Nat.le_trans (Nat.le_succ _) le),Nat.one_mul,Nat.zero_add,c.off j posj le,S.az]
    exact k _ pos0 (Nat.le_refl _)
  | succ s ih =>
    rw [orbitMove S p0 1 s M (by intro j; rw [Nat.one_mul,c.period])]
    exact ih

theorem blocksOfPulse (p0 : Nat → F) (g s h : Nat) :
    orbit S (band S p0 g) g s h = orbit S p0 1 s (g*h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [orbit,ih,Nat.mul_succ,appendOrbit,Nat.one_mul]
    rfl

theorem bandSplit (p0 : Nat → F) (a b s : Nat) :
    band S p0 (a+b) s=S.add (band S p0 a s) (band S p0 b (s+a)) := by
  unfold band
  rw [appendOrbit,Nat.one_mul]

theorem bandMean (c : Pulse S p0 (g*h)) (sz : 0<g*h) (L s : Nat) :
    orbit S (band S p0 (g*L)) g s h = repeatVal S S.o L := by
  induction L with
  | zero =>
    have zz : ∀ k, repeatVal S S.z k=S.z := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [repeatVal,S.az,ih]
    exact (orbitConstant S S.z g s h).trans (zz _)
  | succ L ih =>
    rw [Nat.mul_succ]
    have e := orbitEq S (f:=band S p0 (g*L+g))
      (u:=fun i => S.add (band S p0 (g*L) i) (band S p0 g (i+g*L)))
      g s h (fun _ _ => bandSplit S p0 _ _ _)
    rw [e,orbitPlus,ih,orbitTranslate,blocksOfPulse,pulseFull S c sz]
    rfl

theorem bandDerivative (p0 : Nat → F) (n s : Nat) :
    sub S (band S p0 n s) (band S p0 n (s+1))=sub S (p0 s) (p0 (s+n)) := by
  have e:=firstOrbit S p0 1 s n
  rw [orbit,Nat.one_mul] at e
  have t : S.add (p0 s) (band S p0 n (s+1)) = S.add (band S p0 n s) (p0 (s+n)) :=
    (S.ac _ _).trans e
  apply cancelF S _ _ (S.add (band S p0 n (s+1)) (p0 (s+n)))
  rw [← S.aa,subCancel,S.ac (band S p0 n (s+1)),← S.aa,subCancel,t]

theorem manyPeriods (f : Nat → F) (period : ∀ i, f (i+M)=f i) (s k : Nat) :
    f (s+M*k) = f s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,period,ih]

theorem stepInverse (m t : Nat) : ∃ a j, (t+t+1)*a=1+two m*j := by
  induction m with
  | zero =>
    refine ⟨1,t+t,?_⟩
    change _=1+1*(t+t)
    rw [Nat.one_mul,Nat.mul_one,Nat.add_comm]
  | succ m ih =>
    obtain ⟨a,j,e⟩:=ih
    obtain ⟨k,v,lt,s⟩:=radix 2 (by decide) j
    rw [s,Nat.mul_add (two m),Nat.mul_comm k 2,← OrderCounting.assoc] at e
    have t2 : two m*2 = two (m+1) := rfl
    rw [t2] at e
    cases v with
    | zero => exact ⟨a,k,e⟩
    | succ v =>
      have z0:=Nat.le_of_succ_le_succ lt
      have z1:=Nat.le_of_succ_le_succ z0
      have vz : v=0 := Nat.le_antisymm z1 (Nat.zero_le _)
      rw [vz,Nat.mul_one] at e
      refine ⟨a+two m,k+(t+1),?_⟩
      rw [Nat.mul_add,e,Nat.mul_comm (t+t+1),Nat.mul_add (two (m+1)),Nat.mul_succ (two (m+1)) t,
          Nat.mul_succ (two m) (t+t),Nat.mul_add (two m) t t,plusTwo,Nat.mul_comm (two m+two m) t,
          Nat.mul_add t,Nat.mul_comm t (two m)]
      simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,-eq_self]
      rfl

def columnSum (B : Nat → Nat → F) (g h i : Nat) :=
  orbit S (fun x => B x i) g 0 h

theorem dotAggregate (a : Nat → F) (B : Nat → Nat → F) (g h d : Nat) :
    dot S a (columnSum S B g h) d =
      orbit S (fun x => dot S a (B x) d) g 0 h := by
  induction h with
  | zero => exact allZero S _ _ _ (fun _ _ => S.mz _)
  | succ h ih =>
    change dot S a (fun i => S.add (columnSum S B g h i) (B (0+g*h) i)) d = _
    rw [dotRightPlus,ih]
    rfl

def pathDiff (A : Nat → Nat → F) (N s : Nat) : Nat → Nat → F
  | 0,_ => S.z
  | k+1,i => S.add (pathDiff A N s k i) (sub S (A (s+N*k+1) i) (A (s+N*k) i))

theorem differenceDot (v a b : Nat → F) (d : Nat) :
    dot S v (fun i => sub S (a i) (b i)) d = sub S (dot S v a d) (dot S v b d) :=
  difference S v a b d

theorem pathDiffDot (A : Nat → Nat → F) (b : Nat → F) (p0 : Nat → F)
    (N t s k d : Nat)
    (h : ∀ i, dot S (A i) b d = band S p0 N (t+i)) :
    dot S (pathDiff S A N s k) b d = sub S (p0 (t+s+N*k)) (p0 (t+s)) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,sub,S.an]
    exact allZero S _ _ _ (fun _ _ => zeroMul S _)
  | succ k ih =>
    have e : ∀ i,
        dot S (fun l => sub S (A (i+1) l) (A i l)) b d =
        sub S (p0 (t+i+N)) (p0 (t+i)) := by
      intro i
      rw [dotComm,differenceDot,dotComm S b (A (i+1)),dotComm S b (A i),h,h]
      rw [← subRev S (p0 (t+i)) (p0 (t+i+N)),← bandDerivative]
      unfold sub
      rw [negAdd,flipNeg,S.ac]
      rfl
    rw [dotComm]
    change dot S b (fun i => S.add (pathDiff S A N s k i)
      (sub S (A (s+N*k+1) i) (A (s+N*k) i))) d=_
    rw [dotRightPlus,dotComm S b,dotComm S b,ih,e,← Nat.add_assoc t s,S.ac,subChain,Nat.mul_succ,
        Nat.add_assoc (t+s)]

theorem pathZero (A : Nat → Nat → F) (b : Nat → F) (N s k d : Nat)
    (const : ∀ i, dot S (A i) b d = dot S (A 0) b d) :
    dot S (pathDiff S A N s k) b d=S.z := by
  induction k with
  | zero => exact allZero S _ _ _ (fun _ _ => zeroMul S _)
  | succ k ih =>
    rw [dotComm]
    change dot S b (fun i => S.add (pathDiff S A N s k i)
      (sub S (A (s+N*k+1) i) (A (s+N*k) i))) d=_
    rw [dotRightPlus,dotComm S b,ih,differenceDot,dotComm S b,dotComm S b,
        const (s+N*k+1),const (s+N*k),sub,S.an,S.az]

theorem pulseBack (c : Pulse S p0 M) {i j : Nat} (a : i≤j) (b : j<M) :
    p0 (M-j+i) = delta S i j := by
  have w := plusBack (Nat.le_of_lt b)
  cases Nat.lt_or_eq_of_le a with
  | inr eq =>
    have end0 : p0 M=p0 0 := by
      have u0:=c.period 0
      rw [Nat.zero_add] at u0
      exact u0
    rw [eq,w,end0,c.top,delta,ite_eq_left rfl]
  | inl lt =>
    have h0 : 0 < M-j := by
      apply Nat.lt_of_add_lt_add_right (show 0+j<M-j+j from ?_)
      rw [w,Nat.zero_add]
      exact b
    have e:=Nat.add_lt_add_left lt (M-j)
    rw [w] at e
    rw [c.off _ (Nat.lt_of_lt_of_le h0 (Nat.le_add_right _ _)) e,delta,
      ite_eq_right (Nat.ne_of_lt lt)]

/-- A minor of length M minus g. An extra column is zero against these
    rows and records the sum on one entire residue class mod g. -/
theorem quotientMinor (p0 : Nat → F) (g m t : Nat)
    (size : 0<g) (sp : Pulse S p0 (g*two m)) (A B : Nat → Nat → F)
    (expr : ∀ i j, dot S (A i) (B j) d=band S p0 (g*(t+t+1)) (j+i)) :
    let r0:=order g m
    ∃ U V : Nat → Nat → F, ∃ w : Nat → F,
      (∀ i, i<r0 → dot S (U i) (V i) d=S.o) ∧
      (∀ i j, i<j → j<r0 → dot S (U i) (V j) d=S.z) ∧
      (∀ i, dot S (U i) w d=S.z) ∧ dot S (A 0) w d=repeatVal S S.o (t+t+1) := by
  let N:=g*(t+t+1)
  let M0:=g*two m
  let w:=columnSum S B g (two m)
  have constant : ∀ i, dot S (A i) w d=repeatVal S S.o (t+t+1) := by
    intro i
    unfold w
    rw [dotAggregate]
    have eq:=orbitEq S (f:=fun j => dot S (A i) (B j) d)
      (u:=fun j => band S p0 N (j+i)) g 0 (two m) (fun _ _ => expr _ _)
    rw [eq,orbitTranslate]
    exact bandMean S sp (Nat.mul_pos size (pos m)) _ _
  obtain ⟨k,j,e⟩:=stepInverse m t
  have shift : N*k = g+M0*j := by
    unfold N M0
    rw [OrderCounting.assoc,e,Nat.mul_add,Nat.mul_one,← OrderCounting.assoc]
  let U:=fun i => pathDiff S A N i k
  let V:=fun l => B (M0-(l+g))
  have entry : ∀ i l, i≤l → l<order g m → dot S (U i) (V l) d=delta S i l := by
    intro i l le small
    have t0:=Nat.add_lt_add_right small g
    rw [orderSize] at t0
    have lt:=Nat.lt_of_le_of_lt le (Nat.lt_add_of_pos_right size)
    have h1:=Nat.add_le_add_right le g
    unfold U V
    rw [pathDiffDot S _ _ p0 N (M0-(l+g)) i k d (fun _ => expr _ _),shift,← Nat.add_assoc,
        manyPeriods _ sp.period,Nat.add_assoc (M0-_),
        pulseBack S sp h1 t0,pulseBack S sp (Nat.le_of_lt lt) t0]
    rw [delta,delta,ite_eq_right (Nat.ne_of_lt lt),subZero]
    cases Nat.lt_or_eq_of_le le with
    | inl u => rw [ite_eq_right (Nat.ne_of_lt (Nat.add_lt_add_right u g)),delta,ite_eq_right (Nat.ne_of_lt u)]
    | inr u => rw [u,ite_eq_left rfl,delta,ite_eq_left rfl]
  refine ⟨U,V,w,?_,?_,fun i => pathZero S _ _ _ _ _ _ (fun j => (constant j).trans (constant 0).symm),
    constant 0⟩
  · intro i hi
    rw [entry _ _ (Nat.le_refl _) hi,delta,ite_eq_left rfl]
  · intro i j lt hj
    rw [entry _ _ (Nat.le_of_lt lt) hj,delta,ite_eq_right (Nat.ne_of_lt lt)]

theorem plusMinor (U V : Nat → Nat → F) (a b : Nat → F)
    (diagonal : ∀ i, i<r → dot S (U i) (V i) d=S.o)
    (above : ∀ i j, i<j → j<r → dot S (U i) (V j) d=S.z)
    (zero : ∀ i, dot S (U i) b d=S.z)
    (nz : dot S a b d≠S.z) : r+1≤d := by
  let W:=fun i => if i=r then (fun l => S.mul (S.inv (dot S a b d)) (a l)) else U i
  let Z:=fun i => if i=r then b else V i
  apply triangleBound S W Z
  · intro i hi
    unfold W Z
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl lt =>
      rw [ite_eq_right (Nat.ne_of_lt lt),ite_eq_right (Nat.ne_of_lt lt)]
      exact diagonal _ lt
    | inr eq =>
      rw [ite_eq_left eq,ite_eq_left eq,dotScaled,S.mi _ nz]
  · intro i j lt hj
    have h0:=Nat.le_of_lt_succ hj
    unfold W Z
    rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt h0))]
    cases Nat.lt_or_eq_of_le h0 with
    | inl u0 => rw [ite_eq_right (Nat.ne_of_lt u0)]; exact above _ _ lt u0
    | inr eq => rw [ite_eq_left eq];exact zero _

theorem cyclicEveryField {g m t : Nat} (size : 0<g) (sp : Pulse S p0 (g*two m))
    (fac : FullRankAtMost S (band S p0 (g*(t+t+1))) d) :
    order g m ≤ d ∧ (repeatVal S S.o (t+t+1) ≠ S.z → order g m+1≤d) := by
  obtain ⟨A,B,C,e⟩:=fac
  let row:=fun i j => S.mul (A i j) (B 0 j)
  have eq : ∀ i j, dot S (row i) (C j) d=band S p0 (g*(t+t+1)) (j+i) := by
    intro i j
    have v:=e i 0 j
    rw [Nat.zero_add,Nat.add_comm i j] at v
    exact v
  obtain ⟨U,V,w,x0,y0,z0,test⟩:=quotientMinor S p0 g m t size sp row C eq
  exact ⟨triangleBound S U V x0 y0,
    fun nz=>plusMinor S U V (row 0) w x0 y0 z0 (fun bad=>nz (test.symm.trans bad))⟩

/-- Recover a sequence from one shortened prefix and all its orbit sums. -/
theorem completePrefix {f u : Nat → F} {g h : Nat} (pos0 : 0<g)
    (base : ∀ i, i<g*h → f i=u i)
    (same : ∀ s, orbit S f g s (h+1) = orbit S u g s (h+1)) :
    ∀ j, f j=u j := by
  have full : ∀ m, ∀ j, j<m → f j=u j := by
    intro m
    induction m with
    | zero => exact fun _ h => nomatch h
    | succ m ih =>
      intro j hj
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl x0 => exact ih _ x0
      | inr e =>
        rw [e]
        cases Nat.lt_or_ge m (g*h) with
        | inl lt => exact base m lt
        | inr ge =>
          obtain ⟨s,hs⟩:=Nat.le.dest ge
          rw [Nat.add_comm] at hs
          have p:=orbitEq S (f:=f) (u:=u) g s h (by
            intro l hl
            apply ih
            rw [← hs]
            exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hl pos0) s)
          have q:=same s
          rw [orbit,orbit,p,hs,S.ac,S.ac (orbit S u _ _ _)] at q
          exact cancelF S _ _ _ q
  exact fun i => full _ _ (Nat.lt_succ_self i)

theorem orbitScale (f : Nat → F) (a : F) (g s h : Nat) :
    orbit S (fun i => S.mul a (f i)) g s h = S.mul a (orbit S f g s h) := by
  induction h with
  | zero => exact (S.mz _).symm
  | succ h ih => rw [orbit,orbit,ih,S.dist]

theorem orbitSub (f u : Nat → F) (g s h : Nat) :
    orbit S (fun i => sub S (f i) (u i)) g s h =
    sub S (orbit S f g s h) (orbit S u g s h) := by
  induction h with
  | zero => exact (S.an _).symm
  | succ h ih =>
    rw [orbit,orbit,orbit,ih]
    unfold sub
    rw [negAdd,groupFour]

theorem cancelProduct {a v : F} (nz : a≠S.z) (e : S.mul a v=S.z) : v=S.z := by
  have h0:=congrArg (S.mul (S.inv a)) e
  rw [← S.ma,S.mi _ nz,oneMul,S.mz] at h0
  exact h0

theorem orbitMon {a : F} {g h : Nat} (cycle : mon S a (g*h)=S.o)
    (nz : mon S a g ≠ S.o) (s : Nat) : orbit S (mon S a) g s h = S.z := by
  have period : ∀ i, mon S a (i+g*h)=mon S a i := by
    intro i
    rw [monPlus,cycle,S.mo]
  have e : S.mul (mon S a g) (orbit S (mon S a) g s h) = orbit S (mon S a) g s h := by
    rw [← orbitScale,← orbitMove S _ g s h period]
    rw [← orbitTranslate]
    apply orbitEq
    intro j _
    rw [Nat.add_comm (s+g*j) g,monPlus S a g (s+g*j)]
  apply cancelProduct S (subNonzero S nz)
  rw [sub,rightDist,e,negMul,oneMul,S.an]

theorem annihilateModes (nodes coeff : Nat → F) {g h : Nat}
    (per : ∀ i, i<r → mon S (nodes i) (g*h)=S.o)
    (moved : ∀ i, i<r → mon S (nodes i) g ≠ S.o) (s : Nat) :
    orbit S (fun j => moment S nodes coeff j r) g s h=S.z := by
  induction r with
  | zero =>
    have z : ∀ t, repeatVal S S.z t=S.z := by
      intro t
      induction t with
      | zero => rfl
      | succ _ ih => rw [repeatVal,ih,S.az]
    exact (orbitConstant S S.z g s h).trans (z _)
  | succ r ih =>
    change orbit S (fun j => S.add (moment S nodes coeff j r)
      (S.mul (coeff r) (mon S (nodes r) j))) g s h=S.z
    have u:=Nat.lt_succ_self r
    rw [orbitPlus,orbitScale,orbitMon S (per r u) (moved r u),S.mz,S.az]
    exact ih (fun i a => per i (Nat.lt_trans a u)) (fun i a => moved i (Nat.lt_trans a u))

theorem momentCP (nodes coeff : Nat → F) (f : Nat → F)
    (e : ∀ t, moment S nodes coeff t r=f t) : FullRankAtMost S f r := by
  let U:=fun i k=> mon S (nodes k) i
  refine ⟨U,U,fun i k => S.mul (coeff k) (U i k),?_⟩
  intro i j k
  rw [← e]
  apply dotRestrict
  intro l _
  unfold U
  rw [monPlus,monPlus,← S.ma _ (mon _ _ j)]
  dsimp only
  rw [← S.ma, S.mc _ (coeff l),S.ma]

theorem repeatScale (a : F) (m : Nat) : repeatVal S a m = S.mul a (repeatVal S S.o m) := by
  induction m with
  | zero => exact (S.mz _).symm
  | succ m ih => rw [repeatVal,repeatVal,ih,S.dist,S.mo]

theorem repeatPlus (u : F) (a b : Nat) :
    repeatVal S u (a+b)=S.add (repeatVal S u a) (repeatVal S u b) := by
  induction b with
  | zero => exact (S.az _).symm
  | succ j ih =>
    rw [← Nat.add_assoc,repeatVal,ih,S.aa]
    rfl

theorem repeatPow (nz : S.add S.o S.o ≠ S.z) (m : Nat) :
    repeatVal S S.o (two m)≠S.z := by
  induction m with
  | zero =>
    change S.add S.z S.o ≠ S.z
    rw [zeroAdd]
    exact Ne.symm S.nz
  | succ m ih =>
    intro e
    apply ih
    apply cancelProduct S nz
    rw [rightDist,oneMul,← repeatPlus,← plusTwo]
    exact e

structure SplitNodes (nodes : Nat → F) (g m : Nat) : Prop where
  distinct : Different nodes (order g m)
  roots : ∀ i, i<order g m → mon S (nodes i) (g*two m)=S.o
  active : ∀ i, i<order g m → mon S (nodes i) g≠S.o

theorem prefixCP {nodes : Nat → F} (ok : SplitNodes S nodes g h)
    (f : Nat → F) (positive : 0<g) (balanced : ∀ s, orbit S f g s (two h)=S.z) :
    FullRankAtMost S f (order g h) := by
  let coeff:=interpolate S nodes (order g h) f
  let u:=fun i=>moment S nodes coeff i (order g h)
  have same : ∀ s, orbit S u g s (two h)=orbit S f g s (two h) := by
    intro s
    rw [balanced]
    exact annihilateModes S _ _ ok.roots ok.active s
  obtain ⟨k,e⟩:=Nat.le.dest (pos h)
  change 1+k=two h at e
  rw [Nat.add_comm] at e
  have eq : order g h=g*k := by
    have v:=orderSize g h
    rw [← e,Nat.mul_succ] at v
    exact Nat.le_antisymm (OrderCounting.remove (Nat.le_of_eq v))
      (OrderCounting.remove (Nat.le_of_eq v.symm))
  apply momentCP S nodes coeff
  apply completePrefix S (f:=u) (h:=k) positive
  · intro j hj
    rw [← eq] at hj
    exact interpolation S _ _ _ ok.distinct _ hj
  · rw [e]
    exact same

theorem addConstant {f : Nat → F} (a : F)
    (h0 : FullRankAtMost S (fun i => sub S (f i) a) r) : FullRankAtMost S f (r+1) := by
  obtain ⟨A,B,C,e⟩:=h0
  refine ⟨fun i => put (A i) a r,fun j => put (B j) S.o r,fun k => put (C k) S.o r,?_⟩
  intro i j k
  have t0:=growDot S (fun u => S.mul (A i u) (B j u)) (C k) (S.mul a S.o) S.o r
  change _=S.add (cp S A B C r i j k) _ at t0
  rw [e,S.mo,S.mo,subCancel] at t0
  apply Eq.trans _ t0
  apply dotRestrict
  intro l _
  unfold put
  dsimp only
  split
  · rw [S.mo]
  · rfl

/-- Exact signed rank on a splitting field of odd characteristic.
    The DC channel is present precisely when the odd window quotient
    is nonzero in the coefficient field. -/
theorem splitCyclicExact {g m t : Nat} (size : 0<g) (sp : Pulse S p0 (g*two m))
    (nz : S.add S.o S.o≠S.z)
    {nodes : Nat → F} (ok : SplitNodes S nodes g m) :
    let f:=band S p0 (g*(t+t+1))
    let r0:=order g m
    let dc:=repeatVal S S.o (t+t+1)
    (dc=S.z → FullRankAtMost S f r0 ∧ (∀ d, FullRankAtMost S f d → r0≤d)) ∧
    (dc≠S.z → FullRankAtMost S f (r0+1) ∧ (∀ d, FullRankAtMost S f d → r0+1≤d)) := by
  let dc:=repeatVal S S.o (t+t+1)
  have const:=bandMean S sp (Nat.mul_pos size (pos _)) (t+t+1)
  constructor
  · intro zero
    refine ⟨prefixCP S ok _ size (fun s => (const s).trans zero),?_⟩
    exact fun _ e => (cyclicEveryField S size sp e).1
  · intro live
    constructor
    · let v:=S.mul dc (S.inv (repeatVal S S.o (two m)))
      apply addConstant S v
      apply prefixCP S ok _ size
      intro s
      rw [orbitSub,orbitConstant,repeatScale]
      unfold v
      rw [S.ma,S.mi _ (repeatPow S nz _),S.mo,const]
      exact S.an _
    · exact fun _ e => (cyclicEveryField S size sp e).2 live

/- Specialization through an arbitrary coefficient computation. Neither
   inverses nor a decision procedure are required in the source ring. -/
structure Coeff (R : Type) where
  zero : R
  plus : R → R → R
  times : R → R → R

variable {R W : Type} (D0 : Coeff R)

structure AtField (P : R → F) : Prop where
  base : P D0.zero = S.z
  add : ∀ a b, P (D0.plus a b)=S.add (P a) (P b)
  mul : ∀ a b, P (D0.times a b)=S.mul (P a) (P b)

def ringSeries (A B C : Nat → R) : Nat → R
  | 0 => D0.zero
  | j+1 => D0.plus (ringSeries A B C j) (D0.times (D0.times (A j) (B j)) (C j))

variable {P : R → F}

theorem specialize (h : AtField S D0 P) (a b c : Nat → R) (m : Nat) :
    P (ringSeries D0 a b c m)=tri S (fun i=>P (a i)) (fun i=>P (b i)) (fun i=>P (c i)) m := by
  induction m with
  | zero => exact h.base
  | succ m ih =>
    rw [ringSeries,h.add,h.mul,h.mul,ih]
    rfl

theorem projectedCharge (h : AtField S D0 P) (A : Nat → Nat → R) {v : Nat}
    (cost : Nat → Nat → Nat)
    (live : ∀ i j, i<v → j<d → cost i j=0 → A i j=D0.zero) :
    Charge S (fun i j=>P (A i j)) d v ≤ mass (fun i=>mass (cost i) d) v := by
  apply OrderCounting.compare
  intro i hi
  apply OrderCounting.compare
  intro j hj
  cases z : cost i j with
  | zero =>
    change paid S (P (A i j)) ≤ 0
    rw [live i j hi hj z,h.base,paidZ]
    exact Nat.le_refl _
  | succ a => exact Nat.le_trans (paidAt S _) (Nat.succ_le_succ (Nat.zero_le _))

theorem specializedCommunication {v : Nat} {K : Nat → Nat} {T : Nat → Y → Z → F}
    (h : AtField S D0 P) (A : Nat → Nat → R) (B : Y → Nat → R) (C : Z → Nat → R)
    (chart : ∀ i, i<v → EdgeChart S (T i) (K i))
    (rep : ∀ i, i<v → ∀ j k, P (ringSeries D0 (A i) (B j) (C k) d) = T i j k)
    (cost : Nat → Nat → Nat) (live : ∀ i j, i<v → j<d → cost i j=0 → A i j=D0.zero) :
    mass K v ≤ mass (fun i=>mass (cost i) d) v := by
  apply Nat.le_trans _ (projectedCharge S D0 h A cost live)
  apply (exactCPCommunication S chart).2 d _ (fun j l=>P (B j l)) (fun k l=>P (C k l))
  intro i hi j k
  exact (specialize S D0 h (A i) (B j) (C k) d).symm.trans (rep i hi j k)

theorem specializedCyclic (h : AtField S D0 P) (A B C : Nat → Nat → R)
    {f : Nat → F}
    (rep : ∀ i j k, P (ringSeries D0 (A i) (B j) (C k) d)=f (i+(j+k))) :
    FullRankAtMost S f d := by
  refine ⟨fun i l=>P (A i l), fun j l=>P (B j l),fun k l=>P (C k l),?_⟩
  intro i j k
  exact (specialize S D0 h (A i) (B j) (C k) d).symm.trans (rep i j k)

def powerSeries : Coeff (Nat → F) where
  zero := fun _=>S.z
  plus := fun a b i=>S.add (a i) (b i)
  times := fun a b i=>dot S a (fun j=>b (i-j)) (i+1)

theorem constantCoefficient : AtField S (powerSeries S) (fun a=>a 0) := by
  refine ⟨rfl,fun _ _=>rfl,?_⟩
  intro a b
  exact zeroAdd S _

def laneProduct : Coeff (F × R) where
  zero := (S.z,D0.zero)
  plus := fun a b=>(S.add a.1 b.1,D0.plus a.2 b.2)
  times := fun a b=>(S.mul a.1 b.1,D0.times a.2 b.2)

theorem coordinate : AtField S (laneProduct S D0) Prod.fst :=
  ⟨rfl,fun _ _=>rfl,fun _ _=>rfl⟩

theorem binaryRing (h : AtField S D0 P) (binary : S.add S.o S.o=S.z)
    (b m t : Nat) (f : Nat → F) (A B C : Nat → Nat → R) (size : t+t+1≤two m)
    (test : BinaryWindow S f (two b) (two m) (t+t+1))
    (rep : ∀ i j k, P (ringSeries D0 (A i) (B j) (C k) d)=f (i+(j+k))) :
    let a:=order (two b) m
    a+1+a≤d := by
  obtain ⟨a,b0,c,e⟩:=specializedCyclic S D0 h A B C rep
  exact binaryCyclicSignedRank S binary b m t f a b0 c size test e

def SameResidue (period i j : Nat) := ∃ a b, i+period*a=j+period*b

/-- The projected value need only be constant on all sums. The signed
    representation may be fitted only on the designated restrictions. -/
theorem invariantExtensionAll {m g t : Nat} (size : 0<g) (sp : Pulse S p0 (g*two m))
    (v : Nat → F) (A B C : Nat → Nat → F) (E : Nat → Nat → Nat → Prop)
    (cover : ∀ x, ∃ i j k, E i j k ∧ SameResidue (g*two m) x (i+(j+k)))
    (period : ∀ x, v (x+g*two m)=v x)
    (global : ∀ i j k, cp S A B C d i j k=v (i+(j+k)))
    (localFit : ∀ i j k, E i j k → cp S A B C d i j k=band S p0 (g*(t+t+1)) (i+(j+k))) :
    order g m≤d ∧ (repeatVal S S.o (t+t+1)≠S.z → order g m+1≤d) := by
  apply cyclicEveryField S size sp
  refine ⟨A,B,C,?_⟩
  intro x y z
  obtain ⟨i,j,k,e,a,b,h⟩:=cover (x+(y+z))
  have move : ∀ f : Nat → F, (∀ u, f (u+g*two m)=f u) → f (x+(y+z))=f (i+(j+k)) := by
    intro f per
    rw [← manyPeriods f per (x+(y+z)) a,h,manyPeriods f per (i+(j+k)) b]
  have periods : ∀ s, band S p0 (g*(t+t+1)) (s+g*two m)=band S p0 (g*(t+t+1)) s := by
    intro s
    unfold band
    rw [← orbitTranslate]
    apply orbitEq
    intro l _
    exact sp.period _
  exact (global x y z).trans ((move v period).trans
    ((global i j k).symm.trans ((localFit i j k e).trans (move _ periods).symm)))

end SignedCentroid

-- Dependency reports
#print axioms TreeCarry.cancel
#print axioms TreeCarry.cancelLeft
#print axioms TreeCarry.radixLt
#print axioms TreeCarry.radixUnique
#print axioms OrderCounting.assoc
#print axioms OrderCounting.swap
#print axioms OrderCounting.remove
#print axioms OrderCounting.compare
#print axioms OrderCounting.flat
#print axioms OrderCounting.scale
#print axioms OrderCounting.together
#print axioms OrderCounting.transpose
#print axioms OrderCounting.product
#print axioms OrderCounting.pos
#print axioms OrderCounting.increasing
#print axioms FiberRank.finitePick
#print axioms FiberRank.twice
#print axioms FiberRank.swapInto
#print axioms FiberRank.groupFour
#print axioms FiberRank.axpy
#print axioms FiberRank.dropLast
#print axioms FiberRank.pivot
#print axioms FiberRank.independent
#print axioms FiberRank.allZero
#print axioms FiberRank.oneTerm
#print axioms FiberRank.lowerClear
#print axioms FiberRank.triangleBound
#print axioms FiberRank.dotDelta
#print axioms FiberRank.dotRightPlus
#print axioms SignedCentroid.dotRestrict
#print axioms SignedCentroid.dotComm
#print axioms SignedCentroid.dotScaled
#print axioms SignedCentroid.zeroAdd
#print axioms SignedCentroid.oneMul
#print axioms SignedCentroid.zeroMul
#print axioms SignedCentroid.negMul
#print axioms SignedCentroid.negZero
#print axioms SignedCentroid.difference
#print axioms SignedCentroid.growDot
#print axioms SignedCentroid.plusChannel
#print axioms SignedCentroid.zeroLinear
#print axioms SignedCentroid.oneLinear
#print axioms SignedCentroid.replaceLinear
#print axioms SignedCentroid.plusLinear
#print axioms SignedCentroid.linearScale
#print axioms SignedCentroid.timesLinear
#print axioms SignedCentroid.acceptsEndpoint
#print axioms SignedCentroid.strictMiss
#print axioms SignedCentroid.endpointRank
#print axioms SignedCentroid.sumLinear
#print axioms SignedCentroid.transverse
#print axioms SignedCentroid.sixSignedRank
#print axioms SignedCentroid.translated
#print axioms SignedCentroid.spacedRank
#print axioms SignedCentroid.activeLinear
#print axioms SignedCentroid.supportCount
#print axioms SignedCentroid.supportTrade
#print axioms SignedCentroid.sliceLower
#print axioms SignedCentroid.cpWires
#print axioms SignedCentroid.supportBound
#print axioms SignedCentroid.classCost
#print axioms SignedCentroid.signedExponent
#print axioms SignedCentroid.negAdd
#print axioms SignedCentroid.flipNeg
#print axioms SignedCentroid.subRev
#print axioms SignedCentroid.subChain
#print axioms SignedCentroid.subSquare
#print axioms SignedCentroid.subZero
#print axioms SignedCentroid.dotAt
#print axioms SignedCentroid.dotContrast
#print axioms SignedCentroid.pathDot
#print axioms SignedCentroid.edgeUpper
#print axioms SignedCentroid.edgeProbe
#print axioms SignedCentroid.edgeLower
#print axioms SignedCentroid.exactSliceCommunication
#print axioms SignedCentroid.intervalWires
#print axioms SignedCentroid.prefixInterval
#print axioms SignedCentroid.prefixPivot
#print axioms SignedCentroid.preciseIntervalRank
#print axioms SignedCentroid.leftComm
#print axioms SignedCentroid.rightDist
#print axioms SignedCentroid.mulNeg
#print axioms SignedCentroid.crossed
#print axioms SignedCentroid.pairIdentities
#print axioms SignedCentroid.cyclicSub
#print axioms SignedCentroid.missingSixth
#print axioms SignedCentroid.combineFive
#print axioms SignedCentroid.signedFive
#print axioms SignedCentroid.skewTurn
#print axioms SignedCentroid.skewAdd
#print axioms SignedCentroid.skewMul
#print axioms SignedCentroid.skewZero
#print axioms SignedCentroid.skewFirst
#print axioms SignedCentroid.skewPull
#print axioms SignedCentroid.skewTwo
#print axioms SignedCentroid.blockChannel
#print axioms SignedCentroid.blockCost
#print axioms SignedCentroid.listCode
#print axioms SignedCentroid.dotMixed
#print axioms SignedCentroid.leviTable
#print axioms SignedCentroid.mixCongr
#print axioms SignedCentroid.leviNonsingular
#print axioms SignedCentroid.skewPointwise
#print axioms SignedCentroid.alternatingLower
#print axioms SignedCentroid.basisValue
#print axioms SignedCentroid.halfDouble
#print axioms SignedCentroid.normalized
#print axioms SignedCentroid.alternatingUpper
#print axioms SignedCentroid.alternatingRankFive
#print axioms SignedCentroid.absorb
#print axioms SignedCentroid.compressCP
#print axioms SignedCentroid.rowDot
#print axioms SignedCentroid.eliminationBound
#print axioms SignedCentroid.unrestrictedSigned
#print axioms SignedCentroid.removeIndex
#print axioms SignedCentroid.lastIndex
#print axioms SignedCentroid.pairDot
#print axioms SignedCentroid.catActive
#print axioms SignedCentroid.catJoin
#print axioms SignedCentroid.zeroActive
#print axioms SignedCentroid.unitActive
#print axioms SignedCentroid.packRows
#print axioms SignedCentroid.exactCPCommunication
#print axioms SignedCentroid.cpAssoc
#print axioms SignedCentroid.vanishes
#print axioms SignedCentroid.countMark
#print axioms SignedCentroid.dropCost
#print axioms SignedCentroid.plusBack
#print axioms SignedCentroid.firstSlice
#print axioms SignedCentroid.paidAt
#print axioms SignedCentroid.paidNZ
#print axioms SignedCentroid.paidZ
#print axioms SignedCentroid.flagged
#print axioms SignedCentroid.flagRank
#print axioms SignedCentroid.rotate
#print axioms SignedCentroid.sumFirst
#print axioms SignedCentroid.sumSecond
#print axioms SignedCentroid.sumThird
#print axioms SignedCentroid.threeChanges
#print axioms SignedCentroid.twoZero
#print axioms SignedCentroid.composeSteps
#print axioms SignedCentroid.plusTwo
#print axioms SignedCentroid.dyadicStep
#print axioms SignedCentroid.appendOrbit
#print axioms SignedCentroid.orderSize
#print axioms SignedCentroid.orbitStep
#print axioms SignedCentroid.cancelF
#print axioms SignedCentroid.firstOrbit
#print axioms SignedCentroid.orbitMove
#print axioms SignedCentroid.radix
#print axioms SignedCentroid.oddTotal
#print axioms SignedCentroid.binaryOrbit
#print axioms SignedCentroid.dies
#print axioms SignedCentroid.binaryCyclicSignedRank
#print axioms SignedCentroid.invariantExtensionRank
#print axioms SignedCentroid.subCancel
#print axioms SignedCentroid.subNonzero
#print axioms SignedCentroid.subEq
#print axioms SignedCentroid.moveMoment
#print axioms SignedCentroid.firstMoment
#print axioms SignedCentroid.lowerMoment
#print axioms SignedCentroid.interpolation
#print axioms SignedCentroid.monPlus
#print axioms SignedCentroid.atOrigin
#print axioms SignedCentroid.reconstruct
#print axioms SignedCentroid.finiteInterpolation
#print axioms SignedCentroid.binaryCyclicExact
#print axioms SignedCentroid.orbitEq
#print axioms SignedCentroid.orbitPlus
#print axioms SignedCentroid.orbitTranslate
#print axioms SignedCentroid.orbitConstant
#print axioms SignedCentroid.pulseFull
#print axioms SignedCentroid.blocksOfPulse
#print axioms SignedCentroid.bandSplit
#print axioms SignedCentroid.bandMean
#print axioms SignedCentroid.bandDerivative
#print axioms SignedCentroid.manyPeriods
#print axioms SignedCentroid.stepInverse
#print axioms SignedCentroid.dotAggregate
#print axioms SignedCentroid.differenceDot
#print axioms SignedCentroid.pathDiffDot
#print axioms SignedCentroid.pathZero
#print axioms SignedCentroid.pulseBack
#print axioms SignedCentroid.quotientMinor
#print axioms SignedCentroid.plusMinor
#print axioms SignedCentroid.cyclicEveryField
#print axioms SignedCentroid.completePrefix
#print axioms SignedCentroid.orbitScale
#print axioms SignedCentroid.orbitSub
#print axioms SignedCentroid.cancelProduct
#print axioms SignedCentroid.orbitMon
#print axioms SignedCentroid.annihilateModes
#print axioms SignedCentroid.momentCP
#print axioms SignedCentroid.repeatScale
#print axioms SignedCentroid.repeatPlus
#print axioms SignedCentroid.repeatPow
#print axioms SignedCentroid.prefixCP
#print axioms SignedCentroid.addConstant
#print axioms SignedCentroid.splitCyclicExact
#print axioms SignedCentroid.specialize
#print axioms SignedCentroid.projectedCharge
#print axioms SignedCentroid.specializedCommunication
#print axioms SignedCentroid.specializedCyclic
#print axioms SignedCentroid.constantCoefficient
#print axioms SignedCentroid.coordinate
#print axioms SignedCentroid.binaryRing
#print axioms SignedCentroid.invariantExtensionAll
