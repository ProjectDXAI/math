/-
  Formal polynomials are represented by Horner certificates, including the
  highest coefficient. No principle identifying functions from pointwise
  equalities is needed. The scalar laws suffice for any decidable integral
  domain. Curve samples need only be distinct as ordered pairs.
-/
namespace Astra69Sections

structure Domain (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  unit : one ≠ zero
  aa : ∀ a b c, add (add a b) c = add a (add b c)
  ac : ∀ a b, add a b = add b a
  az : ∀ a, add a zero = a
  an : ∀ a, add a (neg a) = zero
  ma : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mc : ∀ a b, mul a b = mul b a
  mz : ∀ a, mul a zero = zero
  mo : ∀ a, mul a one = a
  ld : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  regular : ∀ a b, a ≠ zero → mul a b = zero → b = zero

variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

theorem za (x : F) : 𝟘 ⊞ x=x := (K.ac _ _).trans (K.az _)
theorem zm (x : F) : 𝟘 ⊠ x=𝟘 := (K.mc _ _).trans (K.mz _)
theorem om (x : F) : 𝟙 ⊠ x=x := (K.mc _ _).trans (K.mo _)
theorem na (x : F) : ∼x ⊞ x=𝟘 := (K.ac _ _).trans (K.an _)

theorem acancel {a b c : F} (e : a ⊞ b=a ⊞ c) : b=c := by
  have p:=congrArg (K.add (∼a)) e
  rw [← K.aa,← K.aa,na,za,za] at p
  exact p

theorem nzero : ∼𝟘=𝟘 := (za K _).symm.trans (K.an _)

theorem nneg (x : F) : ∼(∼x)=x :=
  acancel K ((K.an (∼x)).trans (na K x).symm)

theorem addSwap (x y z : F) : x ⊞ (y ⊞ z)=y ⊞ (x ⊞ z) := by
  rw [← K.aa,K.ac x y,K.aa]

theorem mulSwap (x y z : F) : x ⊠ (y ⊠ z)=y ⊠ (x ⊠ z) := by
  rw [← K.ma,K.mc x y,K.ma]

theorem rd (x y z : F) : (x ⊞ y) ⊠ z=x ⊠ z ⊞ y ⊠ z := by
  rw [K.mc,K.ld,K.mc z x,K.mc z y]

theorem nprod (x y : F) : ∼(x ⊠ y)=x ⊠ (∼y) := by
  apply acancel K (a:=x ⊠ y)
  rw [K.an,← K.ld,K.an,K.mz]

theorem nm (x y : F) : (∼x) ⊠ y= ∼(x ⊠ y) := by
  rw [K.mc,← nprod,K.mc]

theorem negNZ {x : F} (hx : x ≠ 𝟘) : ∼x ≠ 𝟘 := by
  intro e
  have a:=K.an x
  rw [e,K.az] at a
  exact hx a

theorem prodNZ {a b : F} (ha : a≠𝟘) (hb : b≠𝟘) : a ⊠ b≠𝟘 :=
  fun h=>hb (K.regular a b ha h)

theorem diffNZ {a b : F} (h : a≠b) : a ⊞ ∼b≠𝟘 := by
  intro e
  exact h (acancel K ((K.ac _ _).trans (e.trans (na K b).symm)))

theorem mcancel {a b c : F} (u : a≠𝟘) (eq : a ⊠ b=a ⊠ c) : b=c := by
  have e : a ⊠ (b ⊞ ∼c)=𝟘 := by rw [K.ld,← nprod,eq,K.an]
  exact acancel K ((K.ac _ _).trans ((K.regular _ _ u e).trans (na K c).symm))

theorem scalarPair (a b c d : F) : a ⊞ b ⊞ (c ⊞ d)=a ⊞ c ⊞ (b ⊞ d) := by
  rw [K.aa,addSwap K b c,← K.aa]

abbrev Uni (F : Type) := F → F

def Lead : Nat → Uni F → F → Prop
  | 0,f,a => ∀ x, f x=a
  | d+1,f,a => ∃ c g, Lead d g a ∧ ∀ x, f x=c ⊞ x ⊠ g x

def Poly (d : Nat) (f : Uni F) := ∃ a, Lead K d f a
def Exact (d : Nat) (f : Uni F) := ∃ a, a≠𝟘 ∧ Lead K d f a
def Vanish (f : Uni F) := ∀ x, f x=𝟘

variable {f g u v : Uni F} {a b r : F} {d e : Nat}

theorem copyLead (p : Lead K d f a) (h : ∀ x, u x=f x) : Lead K d u a := by
  cases d with
  | zero => exact fun x=>(h x).trans (p x)
  | succ d =>
    obtain ⟨c,g,q,z⟩:=p
    exact ⟨c,g,q,fun x=>(h x).trans (z x)⟩

theorem sumLead (p : Lead K d f a) (q : Lead K d g b) :
    Lead K d (fun x=> f x ⊞ g x) (a ⊞ b) := by
  induction d generalizing f g with
  | zero =>
    intro x
    change f x ⊞ g x=a ⊞ b
    rw [p x,q x]
  | succ d ih =>
    obtain ⟨c,u,m,h⟩:=p
    obtain ⟨l,v,n,k⟩:=q
    refine ⟨c ⊞ l,_,ih m n,?_⟩
    intro x
    dsimp only
    rw [h,k,scalarPair,K.ld]

theorem scaleLead (p : Lead K d f a) (t : F) :
    Lead K d (fun x=>t ⊠ f x) (t ⊠ a) := by
  induction d generalizing f with
  | zero => exact fun x=>congrArg (K.mul t) (p x)
  | succ d ih =>
    obtain ⟨c,g,q,z⟩:=p
    refine ⟨t ⊠ c,_,ih q,?_⟩
    intro x
    dsimp only
    rw [z,K.ld,mulSwap K t x]

theorem negateLead (p : Lead K d f a) : Lead K d (fun x=> ∼(f x)) (∼a) := by
  have h:=scaleLead K p (∼𝟙)
  rw [nm,om] at h
  apply copyLead K h
  intro x
  rw [nm,om]

theorem padLead (p : Poly K d f) : Lead K (d+1) f 𝟘 := by
  obtain ⟨a,p⟩:=p
  induction d generalizing f with
  | zero => exact ⟨a,fun _=>𝟘,(fun _=>rfl),fun x=>by rw [p x,K.mz,K.az]⟩
  | succ d ih =>
    obtain ⟨c,g,q,h⟩:=p
    exact ⟨c,g,ih q,h⟩

theorem padU (p : Poly K d f) (le : d≤e) : Poly K e f := by
  induction le with
  | refl => exact p
  | step _ ih => exact ⟨_,padLead K ih⟩

theorem lowerLead (p : Lead K (d+1) f 𝟘) : Poly K d f := by
  induction d generalizing f with
  | zero =>
    obtain ⟨c,g,q,h⟩:=p
    exact ⟨c,fun x=>by rw [h x,q x,K.mz,K.az]⟩
  | succ d ih =>
    obtain ⟨c,g,q,h⟩:=p
    obtain ⟨a,r⟩:=ih q
    exact ⟨a,c,g,r,h⟩

theorem prodLead (p : Lead K d f a) (q : Lead K e g b) :
    Lead K (d+e) (fun x=>f x ⊠ g x) (a ⊠ b) := by
  induction d generalizing f with
  | zero =>
    rw [Nat.zero_add]
    exact copyLead K (scaleLead K q a) (fun x=>congrArg (fun t=> t ⊠ g x) (p x))
  | succ d ih =>
    obtain ⟨c,w,l,h⟩:=p
    have low : Poly K (d+e) (fun x=>c ⊠ g x) :=
      padU K ⟨_,scaleLead K q c⟩ (Nat.le_add_left _ _)
    have high : Lead K (d+e+1) (fun x=>x ⊠ (w x ⊠ g x)) (a ⊠ b) :=
      ⟨𝟘,_,ih l,fun _=>(za K _).symm⟩
    have z:=sumLead K (padLead K low) high
    rw [za] at z
    rw [Nat.succ_add]
    apply copyLead K z
    intro x
    rw [h,rd,K.ma]

theorem keepLead (p : Lead K d f a) (q : Poly K e g) (lt : e<d) :
    Lead K d (fun x=>f x ⊞ g x) a := by
  cases d with
  | zero => nomatch lt
  | succ d =>
    have t:=sumLead K p (padLead K (padU K q (Nat.le_of_lt_succ lt)))
    rw [K.az] at t
    exact t

theorem classify [DecidableEq F] (p : Poly K d f) :
    Vanish K f ∨ ∃ n,n≤d ∧ Exact K n f := by
  induction d with
  | zero =>
    obtain ⟨a,h⟩:=p
    cases decEq a 𝟘 with
    | isTrue e => exact .inl fun x=>(h x).trans e
    | isFalse ne => exact .inr ⟨0,Nat.le_refl _,a,ne,h⟩
  | succ d ih =>
    obtain ⟨a,h⟩:=p
    cases decEq a 𝟘 with
    | isFalse ne => exact .inr ⟨_,Nat.le_refl _,a,ne,h⟩
    | isTrue e =>
      rw [e] at h
      cases ih (lowerLead K h) with
      | inl z => exact .inl z
      | inr k =>
        obtain ⟨n,t,a0⟩:=k
        exact .inr ⟨n,Nat.le_trans t (Nat.le_succ _),a0⟩

theorem hornerQuotient (p : Lead K (d+1) f a) (r : F) :
    ∃ q, Lead K d q a ∧ ∀ x, f x=f r ⊞ (x ⊞ ∼r) ⊠ q x := by
  induction d generalizing f with
  | zero =>
    obtain ⟨c,w,h,g⟩:=p
    refine ⟨w,h,?_⟩
    intro x
    rw [g,g,h x,h r,rd,nm,K.ac (x ⊠ a),K.aa,← K.aa (r ⊠ a),K.an,za]
  | succ d ih =>
    obtain ⟨c,w,h,g⟩:=p
    obtain ⟨q,m,div⟩:=ih h
    have l:=keepLead K h (show Poly K d (fun x=>r ⊠ q x) from ⟨_,scaleLead K m r⟩)
      (Nat.lt_succ_self d)
    refine ⟨_,l,?_⟩
    intro x
    have eq : r ⊠ w x=r ⊠ w r ⊞ (x ⊞ ∼r) ⊠ (r ⊠ q x) := by
      rw [div x,K.ld,mulSwap K r (x ⊞ ∼r)]
    rw [g,g,K.ld,K.ac ((x ⊞ ∼r) ⊠ w x),K.aa c,
        ← K.aa (r ⊠ w r),← eq,rd,nm,K.ac (x ⊠ w x),
        ← K.aa (r ⊠ w x),K.an,za]

theorem deflate (p : Poly K (d+1) f) (h : f r=𝟘) :
    ∃ g, Poly K d g ∧ ∀ x,f x=(x ⊞ ∼r) ⊠ g x := by
  obtain ⟨a,q⟩:=p
  obtain ⟨g,w,e⟩:=hornerQuotient K q r
  exact ⟨g,⟨a,w⟩,fun x=>by rw [e x,h,za]⟩

theorem idLead : Lead K 1 (fun x=>x) 𝟙 := by
  refine ⟨𝟘,fun _=>𝟙,(fun _=>rfl),?_⟩
  intro x
  rw [K.mo,za]

def cubic (b x : F) := (x ⊠ x) ⊠ x ⊞ b

theorem cubicLead (b : F) : Lead K 3 (cubic K b) 𝟙 := by
  have i:=idLead K
  have t:=prodLead K (prodLead K i i) i
  rw [K.mo,K.mo] at t
  exact keepLead K t (show Poly K 0 (fun _=>b) from ⟨b,fun _=>rfl⟩) (by decide)

theorem forgetDegree (p : Exact K d f) : Poly K d f := by
  obtain ⟨a,_,t⟩:=p
  exact ⟨a,t⟩

theorem signedTop (p : Exact K d f) : Exact K d (fun x=> ∼(f x)) := by
  obtain ⟨a,z,t⟩:=p
  exact ⟨_,negNZ K z,negateLead K t⟩

theorem timesTop (p : Exact K d f) (q : Exact K e g) :
    Exact K (d+e) (fun x=> f x ⊠ g x) := by
  obtain ⟨a,ha,t⟩:=p
  obtain ⟨b,hb,z⟩:=q
  exact ⟨_,prodNZ K ha hb,prodLead K t z⟩

theorem topWithTail (p : Exact K d f) (q : Exact K e g) (lt : e<d) :
    Exact K d (fun x=> f x ⊞ g x) := by
  obtain ⟨a,z,t⟩:=p
  exact ⟨_,z,keepLead K t (forgetDegree K q) lt⟩

theorem moveTop (p : Exact K d f) (same : ∀ x, u x=f x) : Exact K d u := by
  obtain ⟨a,z,t⟩:=p
  exact ⟨_,z,copyLead K t same⟩

abbrev Mark := Nat → Bool

def tally (m : Mark) : Nat → Nat
  | 0 => 0
  | n+1 => tally m n + (if m n then 1 else 0)

variable {N W : Nat} {m l k : Mark}

theorem subTally (h : ∀ i,i<N → m i=true → l i=true) : tally m N≤tally l N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tally,tally]
    refine Nat.add_le_add (ih (fun i a=>h i (Nat.lt_succ_of_le (Nat.le_of_lt a)))) ?_
    cases eq : m n with
    | false => exact Nat.zero_le _
    | true => rw [h n (Nat.lt_succ_self _) eq]; exact Nat.le_refl _

theorem emptyTally (z : ∀ i,i<N → m i≠true) : tally m N=0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [tally,ite_eq_right (z n (Nat.lt_succ_self _))]
    exact ih fun i a=>z i (Nat.lt_trans a (Nat.lt_succ_self _))

theorem fullTally (y : ∀ i,i<N → m i=true) : tally m N=N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [tally,ite_eq_left (y n (Nat.lt_succ_self _)),ih (fun i a=>y i (Nat.lt_trans a (Nat.lt_succ_self _)))]

theorem tallyWitness (m : Mark) (n : Nat) :
    (∀ i,i<n → m i ≠ true) ∨ ∃ i,i<n ∧ m i=true := by
  induction n with
  | zero => exact .inl (fun _ h=>nomatch h)
  | succ n ih =>
    cases h:m n with
    | true => exact .inr ⟨n,Nat.lt_succ_self _,h⟩
    | false =>
      cases ih with
      | inr e =>
        obtain ⟨i,t,v⟩:=e
        exact .inr ⟨i,Nat.lt_trans t (Nat.lt_succ_self _),v⟩
      | inl z =>
        left
        intro i hi
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl t => exact z i t
        | inr t => rw [t,h]; intro e; contradiction

theorem oneIndex (h : ∀ i j,i<N → j<N → m i=true → m j=true → i=j) :
    tally m N≤1 := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [tally]
    cases y:m n with
    | false =>
      exact ih fun i j x z => h i j (Nat.lt_trans x (Nat.lt_succ_self _)) (Nat.lt_trans z (Nat.lt_succ_self _))
    | true =>
      have t : ∀ i,i<n → m i≠true :=
        fun i a c=> Nat.ne_of_lt a (h i n (Nat.lt_trans a (Nat.lt_succ_self _)) (Nat.lt_succ_self _) c y)
      rw [emptyTally t]
      exact Nat.le_refl _

theorem tallyUnion (h : ∀ i,i<N → m i=true → l i=true ∨ k i=true) :
    tally m N≤tally l N+tally k N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tally,tally,tally, Nat.add_assoc (tally l n), Nat.add_left_comm _ (tally k n), ← Nat.add_assoc]
    refine Nat.add_le_add (ih fun i a=>h i (Nat.lt_trans a (Nat.lt_succ_self _))) ?_
    cases eq:m n with
    | false => exact Nat.zero_le _
    | true =>
      cases h n (Nat.lt_succ_self _) eq with
      | inl e => rw [e];exact Nat.le_add_right _ _
      | inr e => rw [e];exact Nat.le_add_left _ _

section
variable [DecidableEq F]

def inside (U : Nat → F) (r : F) (m : Mark) (i : Nat) := if U i=r then m i else false
def outside (U : Nat → F) (r : F) (m : Mark) (i : Nat) := if U i=r then false else m i

theorem splitTally (U : Nat → F) (r : F) (m : Mark) (n : Nat) :
    tally m n ≤ tally (outside U r m) n+tally (inside U r m) n := by
  apply tallyUnion
  intro i _ h
  unfold inside outside
  cases decEq (U i) r with
  | isTrue e => exact Or.inr ((ite_eq_left e).trans h)
  | isFalse e => exact Or.inl ((ite_eq_right e).trans h)

theorem insideLaw {U : Nat → F} {i : Nat} (h : inside U r m i=true) :
    m i=true ∧ U i=r := by
  unfold inside at h
  split at h
  · exact ⟨h,by assumption⟩
  · contradiction

theorem outsideLaw {U : Nat → F} {i : Nat} (h : outside U r m i=true) :
    m i=true ∧ U i≠r := by
  unfold outside at h
  split at h
  · contradiction
  · exact ⟨h,by assumption⟩

def InjectiveOn (U : Nat → F) (N : Nat) (m : Mark) :=
  ∀ i j,i<N → j<N → m i=true → m j=true → U i=U j → i=j

theorem rootsOn (p : Exact K d f) {U : Nat → F}
    (uniq : InjectiveOn U N m) (hit : ∀ i,i<N → m i=true → f (U i)=𝟘) :
    tally m N ≤ d := by
  obtain ⟨a,ha,L⟩:=p
  induction d generalizing f m with
  | zero =>
    have z : ∀ i,i<N → m i≠true :=
      fun i hi h=> ha ((L (U i)).symm.trans (hit _ hi h))
    exact Nat.le_of_eq (emptyTally z)
  | succ d ih =>
    cases tallyWitness m N with
    | inl z => rw [emptyTally z];exact Nat.zero_le _
    | inr h =>
      obtain ⟨j,hj,t⟩:=h
      obtain ⟨q,w,fact⟩:=hornerQuotient K L (U j)
      apply Nat.le_trans (splitTally U (U j) m N)
      refine Nat.add_le_add (ih (f:=q) ?_ ?_ w) (oneIndex ?_)
      · intro i s hi hs e k0
        exact uniq i s hi hs (outsideLaw e).1 (outsideLaw k0).1
      · intro i hi e
        have v:=hit i hi (outsideLaw e).1
        rw [fact,hit _ hj t,za] at v
        exact K.regular _ _ (diffNZ K (outsideLaw e).2) v
      · intro i s hi hs e k0
        exact uniq i s hi hs (insideLaw e).1 (insideLaw k0).1
          ((insideLaw e).2.trans (insideLaw k0).2.symm)

end

/- A coefficient of Y^s of degree d is allowed when s + 2d fits.
   Here s is already measured in units of pole order. -/
def Fits (w s : Nat) (f : Uni F) :=
  Vanish K f ∨ ∃ d, s+(d+d)≤w ∧ Poly K d f

structure Section (F : Type) where
  u : Uni F
  v : Uni F

variable {s t w : Nat} {P Q : Section F}

def Bounded (w : Nat) (P : Section F) := Fits K w 0 P.u ∧ Fits K w 3 P.v

def value (P : Section F) (x y : F) := P.u x ⊞ y ⊠ P.v x
def norm (b : F) (P : Section F) (x : F) :=
  P.u x ⊠ P.u x ⊞ ∼(cubic K b x ⊠ (P.v x ⊠ P.v x))

def sectionAdd (P Q : Section F) : Section F :=
  ⟨fun x=>P.u x ⊞ Q.u x,fun x=>P.v x ⊞ Q.v x⟩
def sectionNeg (P : Section F) : Section F :=
  ⟨fun x=> ∼(P.u x),fun x=> ∼(P.v x)⟩
def sectionMul (b : F) (P Q : Section F) : Section F :=
  ⟨fun x=>P.u x ⊠ Q.u x ⊞ cubic K b x ⊠ (P.v x ⊠ Q.v x),
   fun x=>P.u x ⊠ Q.v x ⊞ P.v x ⊠ Q.u x⟩

theorem combineValue (P Q : Section F) (x y : F) :
    value K (sectionAdd K P Q) x y=value K P x y ⊞ value K Q x y := by
  unfold value sectionAdd
  dsimp only
  rw [K.ld,scalarPair]

theorem turnValue (P : Section F) (x y : F) :
    value K (sectionNeg K P) x y= ∼(value K P x y) := by
  apply acancel K (a:=value K P x y)
  unfold value sectionNeg
  dsimp only
  rw [← nprod,scalarPair,K.an,K.an,K.an,K.az]

theorem pairValue (P Q : Section F) (x y : F) (curve : y ⊠ y=cubic K b x) :
    value K (sectionMul K b P Q) x y=value K P x y ⊠ value K Q x y := by
  unfold value sectionMul
  dsimp only
  rw [← curve,rd K (P.u x),K.ld (P.u x),K.ld (y ⊠ P.v x),
      K.ld y (P.u x ⊠ Q.v x),mulSwap K (P.u x) y,K.ma y (P.v x),
      K.ma y (P.v x),mulSwap K (P.v x) y,← K.ma y y,
      K.ac (y ⊠ (P.v x ⊠ Q.u x)),scalarPair]

theorem liftFits (p : Fits K w s f) (le : w≤W) : Fits K W s f := by
  cases p with
  | inl z => exact .inl z
  | inr q =>
    obtain ⟨d,h,r⟩:=q
    exact .inr ⟨d,Nat.le_trans h le,r⟩

theorem liftBound (p : Bounded K w P) (le : w≤W) : Bounded K W P :=
  ⟨liftFits K p.1 le,liftFits K p.2 le⟩

theorem replaceFits (p : Fits K w s f) (e : ∀ x, g x=f x) : Fits K w s g := by
  cases p with
  | inl z => exact .inl fun x=>(e x).trans (z x)
  | inr q =>
    obtain ⟨d,h,a,t⟩:=q
    exact .inr ⟨d,h,a,copyLead K t e⟩

theorem negFits (p : Fits K w s f) : Fits K w s (fun x=> ∼(f x)) := by
  cases p with
  | inl z => exact .inl fun x=>(congrArg K.neg (z x)).trans (nzero K)
  | inr q =>
    obtain ⟨d,h,a,t⟩:=q
    exact .inr ⟨d,h,_,negateLead K t⟩

theorem addFits (p : Fits K w s f) (q : Fits K w s g) :
    Fits K w s (fun x=> f x ⊞ g x) := by
  cases p with
  | inl z =>
    exact replaceFits K q fun x=>by rw [z,za]
  | inr p =>
    cases q with
    | inl z => exact replaceFits K (.inr p) fun x=>by rw [z,K.az]
    | inr q =>
      obtain ⟨d,h,p⟩:=p
      obtain ⟨e,l,q⟩:=q
      cases Nat.le_total d e with
      | inl le =>
        obtain ⟨a,u⟩:=padU K p le
        obtain ⟨b,v⟩:=q
        exact .inr ⟨e,l,_,sumLead K u v⟩
      | inr le =>
        obtain ⟨a,u⟩:=p
        obtain ⟨b,v⟩:=padU K q le
        exact .inr ⟨d,h,_,sumLead K u v⟩

theorem addWidth (p : Fits K w s f) (q : Fits K W t g) :
    Fits K (w+W) (s+t) (fun x=> f x ⊠ g x) := by
  cases p with
  | inl z => exact .inl fun x=>by dsimp only; rw [z x,zm]
  | inr p =>
    cases q with
    | inl z => exact .inl fun x=>by dsimp only; rw [z x,K.mz]
    | inr q =>
      obtain ⟨d,h,a,u⟩:=p
      obtain ⟨e,l,b,v⟩:=q
      right
      refine ⟨_,?_,_,prodLead K u v⟩
      have eq : s+t+(d+e+(d+e))=(s+(d+d))+(t+(e+e)) := by
        simp only [Nat.add_left_comm,Nat.add_comm,-eq_self]
        rfl
      rw [eq]
      exact Nat.add_le_add h l

theorem reduceSquare (p : Fits K w 6 f) (b : F) :
    Fits K w 0 (fun x=>cubic K b x ⊠ f x) := by
  cases p with
  | inl z => exact .inl fun x=>by dsimp only; rw [z,K.mz]
  | inr p =>
    obtain ⟨d,h,a,u⟩:=p
    right
    refine ⟨_,?_,_,prodLead K (cubicLead K b) u⟩
    rw [Nat.zero_add,Nat.add_assoc,Nat.add_left_comm d 3,← Nat.add_assoc 3 3]
    exact h

theorem addBound (p : Bounded K w P) (q : Bounded K w Q) :
    Bounded K w (sectionAdd K P Q) := ⟨addFits K p.1 q.1,addFits K p.2 q.2⟩

theorem negBound (p : Bounded K w P) :
    Bounded K w (sectionNeg K P) := ⟨negFits K p.1,negFits K p.2⟩

theorem productBound (b : F) (p : Bounded K w P) (q : Bounded K W Q) :
    Bounded K (w+W) (sectionMul K b P Q) :=
  ⟨addFits K (addWidth K p.1 q.1) (reduceSquare K (addWidth K p.2 q.2) b),
   addFits K (addWidth K p.1 q.2) (addWidth K p.2 q.1)⟩

theorem actualWidth [DecidableEq F] (p : Fits K w s f) :
    Vanish K f ∨ ∃ d,s+(d+d)≤w ∧ Exact K d f := by
  cases p with
  | inl z => exact .inl z
  | inr p =>
    obtain ⟨d,h,p⟩:=p
    cases classify K p with
    | inl z => exact .inl z
    | inr q =>
      obtain ⟨e,l,q⟩:=q
      exact .inr ⟨e,Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add l l) _) h,q⟩

theorem unequalWeights (d e : Nat) : d+d ≠ 3+(e+e) := by
  intro h
  have mix (j : Nat) : e+j+(e+j)=(j+j)+(e+e) := by
    rw [Nat.add_assoc,Nat.add_left_comm j e,← Nat.add_assoc,Nat.add_comm]
  cases Nat.lt_or_ge (e+1) d with
  | inl l =>
    have z : e+2+(e+2)≤d+d:=Nat.add_le_add l l
    rw [mix,h] at z
    exact Nat.not_lt_of_ge z (Nat.add_lt_add_right (by decide) _)
  | inr l =>
    have z:=Nat.add_le_add l l
    rw [mix,h] at z
    exact Nat.not_lt_of_ge z (Nat.add_lt_add_right (by decide) _)

theorem squareTerm (h : Exact K e g) (b : F) :
    Exact K (3+(e+e)) (fun x=> ∼(cubic K b x ⊠ (g x ⊠ g x))) :=
  signedTop K (timesTop K ⟨𝟙,K.unit,cubicLead K b⟩ (timesTop K h h))

theorem normGreater (u : Exact K d P.u) (v : Exact K e P.v) (b : F) :
    (d+d<3+(e+e) ∧ Exact K (3+(e+e)) (norm K b P)) ∨
    (3+(e+e)<d+d ∧ Exact K (d+d) (norm K b P)) := by
  have z:=timesTop K u u
  have t:=squareTerm K v b
  cases Nat.lt_or_ge (d+d) (3+(e+e)) with
  | inl lt => exact .inl ⟨lt,moveTop K (topWithTail K t z lt) (fun _=>K.ac _ _)⟩
  | inr ge =>
    have lt:=(Nat.lt_or_eq_of_le ge).resolve_right (Ne.symm (unequalWeights d e))
    exact .inr ⟨lt,topWithTail K z t lt⟩

def Active (P : Section F) := Vanish K P.u → Vanish K P.v → False

theorem normDegree [DecidableEq F] (b : F) (h : Bounded K w P) (nz : Active K P) :
    ∃ d,d≤w ∧ Exact K d (norm K b P) := by
  cases actualWidth K h.1 with
  | inl zu =>
    cases actualWidth K h.2 with
    | inl zv => exact False.elim (nz zu zv)
    | inr t =>
      obtain ⟨e,he,v⟩:=t
      refine ⟨_,he,moveTop K (squareTerm K v b) ?_⟩
      intro x
      rw [norm,zu,K.mz,za]
  | inr t =>
    obtain ⟨d,hd,u⟩:=t
    rw [Nat.zero_add] at hd
    cases actualWidth K h.2 with
    | inl zv =>
      refine ⟨_,hd,moveTop K (timesTop K u u) ?_⟩
      intro x
      rw [norm,zv,K.mz,K.mz,nzero,K.az]
    | inr t =>
      obtain ⟨e,he,v⟩:=t
      cases normGreater K u v b with
      | inl z => exact ⟨_,he,z.2⟩
      | inr z => exact ⟨_,hd,z.2⟩

theorem normVanishes {x y : F} (curve : y ⊠ y=cubic K b x) (zero : value K P x y=𝟘) :
    norm K b P x=𝟘 := by
  have eq : P.u x= ∼(y ⊠ P.v x) := by
    apply acancel K (a:=y ⊠ P.v x)
    rw [K.ac, K.an]
    exact zero
  rw [norm,eq,nm,← nprod,nneg,← curve,K.ma,mulSwap K (P.v x) y,← K.ma,K.an]

theorem capConstant (h : Fits K w s f) (z : f r=𝟘) :
    Vanish K f ∨ 2≤w := by
  cases h with
  | inl zero => exact .inl zero
  | inr v =>
    obtain ⟨d,hd,a,top⟩:=v
    cases d with
    | zero => exact .inl fun x=>(top x).trans ((top r).symm.trans z)
    | succ d =>
      have le : 2 ≤ d+1+(d+1) := Nat.add_le_add (Nat.succ_pos _) (Nat.succ_pos _)
      exact .inr (Nat.le_trans le (Nat.le_trans (Nat.le_add_left _ _) hd))

theorem dropTwo (h : Fits K (w+2) s f) (z : f r=𝟘) :
    ∃ g,Fits K w s g ∧ ∀ x,f x=(x ⊞ ∼r) ⊠ g x := by
  have done (h0 : Vanish K f) : ∃ g,Fits K w s g ∧ ∀ x,f x=(x ⊞ ∼r) ⊠ g x :=
    ⟨f,.inl h0,fun x=>by rw [h0,K.mz]⟩
  cases h with
  | inl zero => exact done zero
  | inr v =>
    obtain ⟨d,hd,p⟩:=v
    cases d with
    | zero =>
      obtain ⟨a,t⟩:=p
      exact done fun x=>(t x).trans ((t r).symm.trans z)
    | succ d =>
      obtain ⟨g,u,q⟩:=deflate K p z
      rw [Nat.succ_add,← Nat.add_assoc] at hd
      exact ⟨g,.inr ⟨d,Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hd),u⟩,q⟩

theorem fiberDivision (nz : Active K P) (h : Bounded K (w+2) P) (u : P.u r=𝟘) (v : P.v r=𝟘) :
    ∃ Q, Bounded K w Q ∧ Active K Q ∧ ∀ x y, value K P x y=(x ⊞ ∼r) ⊠ value K Q x y := by
  obtain ⟨f,fu,p⟩:=dropTwo K h.1 u
  obtain ⟨g,gv,q⟩:=dropTwo K h.2 v
  refine ⟨⟨f,g⟩,⟨fu,gv⟩,?_,?_⟩
  · intro hf hg
    change Vanish K f at hf
    change Vanish K g at hg
    exact nz (fun x=>by rw [p,hf,K.mz]) (fun x=>by rw [q,hg,K.mz])
  · intro x y
    rw [value,value,p,q,K.ld,mulSwap K y (x ⊞ ∼r)]

structure Chart (b : F) (N : Nat) where
  x : Nat → F
  y : Nat → F
  curve : ∀ i,i<N → y i ⊠ y i=cubic K b (x i)
  distinct : ∀ i j,i<N → j<N → x i=x j → y i=y j → i=j

def VanishesOn (C : Chart K b N) (P : Section F) (m : Mark) :=
  ∀ i,i<N → m i=true → value K P (C.x i) (C.y i)=𝟘

theorem fiberUnique (C : Chart K b N) (hit : VanishesOn K C P m)
    (ok : ∀ i,i<N → m i=true → P.v (C.x i)≠𝟘) :
    InjectiveOn C.x N m := by
  intro i j hi hj e1 e2 eq
  apply C.distinct _ _ hi hj eq
  have h:=hit j hj e2
  rw [← eq] at h
  have v:=acancel K ((hit i hi e1).trans h.symm)
  rw [K.mc,K.mc (C.y j)] at v
  exact mcancel K (ok _ hi e1) v

theorem singleRoots [DecidableEq F] (C : Chart K b N) (nz : Active K P)
    (degree : Bounded K w P) (hit : VanishesOn K C P m)
    (unique : InjectiveOn C.x N m) : tally m N≤w := by
  obtain ⟨d,h,p⟩:=normDegree K b degree nz
  exact Nat.le_trans (rootsOn K p unique fun i hi m0=>
    normVanishes K (C.curve i hi) (hit i hi m0)) h

theorem verticalCount [DecidableEq F] (C : Chart K b N) (r : F) (m : Mark) :
    tally (inside C.x r m) N≤2 := by
  have top:=timesTop K (show Exact K 1 (fun x=>x) from ⟨𝟙,K.unit,idLead K⟩)
    (show Exact K 1 (fun x=>x) from ⟨𝟙,K.unit,idLead K⟩)
  obtain ⟨a,nz,q⟩:=top
  have p:=keepLead K q (show Poly K 0 (fun _=> ∼(cubic K b r)) from
      ⟨_,fun _=>rfl⟩) (by decide)
  apply rootsOn K ⟨a,nz,p⟩ (U:=C.y)
  · intro i j hi hj e1 e2
    exact C.distinct i j hi hj ((insideLaw e1).2.trans (insideLaw e2).2.symm)
  · intro i hi e
    rw [C.curve i hi,(insideLaw e).2,K.an]

/- Two points above a shared x spend exactly two units of pole order.
   The other case needs the norm only once. -/
theorem curveBezout [DecidableEq F] (C : Chart K b N) (nz : Active K P)
    (degree : Bounded K w P) (hit : VanishesOn K C P m) : tally m N≤w := by
  induction w using Nat.strongRecOn generalizing P m with
  | ind w ih =>
    let bad := fun i=>if P.v (C.x i)=𝟘 then m i else false
    cases tallyWitness bad N with
    | inl clean =>
      apply singleRoots K C nz degree hit
      apply fiberUnique K C hit
      intro i hi v eq
      exact clean _ hi ((ite_eq_left eq).trans v)
    | inr someBad =>
      obtain ⟨j,hj,z⟩:=someBad
      have q : m j=true ∧ P.v (C.x j)=𝟘 := by
        unfold bad at z
        split at z
        · exact ⟨z,by assumption⟩
        · contradiction
      have y:=hit _ hj q.1
      rw [value,q.2,K.mz,K.az] at y
      have enough : 2≤w := by
        cases capConstant K degree.1 y with
        | inr t => exact t
        | inl n => exact (capConstant K degree.2 q.2).resolve_left (nz n)
      obtain ⟨s,hs⟩:=Nat.le.dest enough
      rw [Nat.add_comm] at hs
      rw [← hs] at degree ⊢
      obtain ⟨Q,hq,live,fact⟩:=fiberDivision K nz degree y q.2
      apply Nat.le_trans (splitTally C.x (C.x j) m N)
      refine Nat.add_le_add (ih s ?_ live hq ?_) (verticalCount K C _ _)
      · rw [← hs]; exact Nat.le_succ _
      · intro i hi e
        have u:=hit i hi (outsideLaw e).1
        rw [fact] at u
        exact K.regular _ _ (diffNZ K (outsideLaw e).2) u

theorem nonzeroSection {x y : F} (live : value K P x y≠𝟘) : Active K P := by
  intro u v
  exact live (by rw [value,u,v,K.mz,K.az])

theorem interpolateUnique [DecidableEq F] (C : Chart K b N)
    (room : w<N) (p : Bounded K w P) (q : Bounded K w Q)
    (eq : ∀ i,i<N → value K P (C.x i) (C.y i)=value K Q (C.x i) (C.y i)) :
    ∀ x y,value K P x y=value K Q x y := by
  let H:=sectionAdd K P (sectionNeg K Q)
  have onCurve : VanishesOn K C H (fun _=>true) := by
    intro i hi _
    unfold H
    rw [combineValue,turnValue,eq _ hi,K.an]
  intro x y
  cases decEq (value K P x y) (value K Q x y) with
  | isTrue h => exact h
  | isFalse h =>
    have live : value K H x y≠𝟘 := by
      unfold H
      rw [combineValue,turnValue]
      exact diffNZ K h
    have bad:=curveBezout K C (nonzeroSection K live) (addBound K p (negBound K q)) onCurve
    rw [fullTally (m:=fun _=>true) (fun _ _=>rfl)] at bad
    exact False.elim (Nat.not_lt_of_ge bad room)

/- Dimension in the affine coordinate ring with prescribed pole order.
   A column is counted only when its monomial has small enough weight. -/
def evenSlots : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n+2 => evenSlots n + 1

def oddSlots : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n+3 => evenSlots n

theorem evenColumn (w d : Nat) : d<evenSlots w ↔ d+d≤w := by
  induction w using Nat.strongRecOn generalizing d with
  | ind w ih =>
    cases w with
    | zero =>
      cases d with
      | zero => exact ⟨fun _=>Nat.le_refl _,fun _=>Nat.le_refl _⟩
      | succ d =>
        constructor
        · intro a;exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ a))
        · intro a;exact False.elim (Nat.not_succ_le_zero _ a)
    | succ w =>
      cases w with
      | zero =>
        cases d with
        | zero => exact ⟨fun _=>Nat.zero_le _,fun _=>Nat.le_refl _⟩
        | succ d =>
          have big : 2≤d+1+(d+1) := Nat.add_le_add (Nat.succ_pos _) (Nat.succ_pos _)
          exact ⟨fun a=>False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ a)),
            fun a=>False.elim (Nat.not_succ_le_self _ (Nat.le_trans big a))⟩
      | succ w =>
        cases d with
        | zero => exact ⟨fun _=>Nat.zero_le _,fun _=>Nat.zero_lt_succ _⟩
        | succ d =>
          have step:=ih w (Nat.le_succ _) d
          constructor
          · intro a
            rw [Nat.succ_add]
            exact Nat.succ_le_succ (Nat.succ_le_succ (step.mp (Nat.le_of_succ_le_succ a)))
          · intro a
            rw [Nat.succ_add] at a
            exact Nat.succ_le_succ (step.mpr (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ a)))

theorem oddColumn (w d : Nat) : d<oddSlots w ↔ 3+(d+d)≤w := by
  have h (t : Nat) (lt : t<3) (e : oddSlots t=0) : d<oddSlots t ↔ 3+(d+d)≤t := by
    rw [e]
    exact ⟨(fun x=>nomatch x),fun x=>False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) x) lt)⟩
  cases w with
  | zero => exact h 0 (by decide) rfl
  | succ w =>
    cases w with
    | zero => exact h 1 (by decide) rfl
    | succ w =>
      cases w with
      | zero => exact h 2 (by decide) rfl
      | succ w =>
        rw [Nat.add_comm 3]
        exact ⟨fun a=>Nat.add_le_add_right ((evenColumn w d).mp a) 3,
          fun a=>(evenColumn w d).mpr (Nat.le_of_succ_le_succ
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ a)))⟩

theorem rrColumns (w : Nat) : evenSlots (w+1)+oddSlots (w+1)=w+1 := by
  have halves (n : Nat) : evenSlots (n+1)+evenSlots n=n+2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (evenSlots n+1)+evenSlots (n+1)=n+1+2
      rw [Nat.add_comm (evenSlots n+1),← Nat.add_assoc,ih]
  cases w with
  | zero => rfl
  | succ w =>
    cases w with
    | zero => rfl
    | succ w =>
      change (evenSlots (w+1)+1)+evenSlots w=w+3
      rw [Nat.add_right_comm,halves]

def Span (slots : Nat) (f : Uni F) :=
  Vanish K f ∨ ∃ d,d<slots ∧ Poly K d f

theorem rrSpanning (w : Nat) (P : Section F) :
    Bounded K w P ↔ Span K (evenSlots w) P.u ∧ Span K (oddSlots w) P.v := by
  have toSpan {z r : Nat} {f : Uni F} (spec : ∀ d,d<r ↔ z+(d+d)≤w) :
      Fits K w z f ↔ Span K r f := by
    constructor
    · intro h
      cases h with
      | inl v => exact .inl v
      | inr v =>
        obtain ⟨d,e,u⟩:=v
        exact .inr ⟨d,(spec d).mpr e,u⟩
    · intro h
      cases h with
      | inl v => exact .inl v
      | inr v =>
        obtain ⟨d,e,u⟩:=v
        exact .inr ⟨d,(spec d).mp e,u⟩
  have h (d : Nat) : d<evenSlots w ↔ 0+(d+d)≤w := by rw [Nat.zero_add];exact evenColumn _ _
  exact ⟨fun m=>⟨(toSpan h).mp m.1,(toSpan (oddColumn w)).mp m.2⟩,
    fun m=>⟨(toSpan h).mpr m.1,(toSpan (oddColumn w)).mpr m.2⟩⟩

theorem xRootCount [DecidableEq F] (C : Chart K b N) (p : Exact K d f)
    (hit : ∀ i,i<N → m i=true → f (C.x i)=𝟘) : tally m N≤d+d := by
  obtain ⟨a,ha,L⟩:=p
  induction d generalizing f m with
  | zero =>
    have z : ∀ i,i<N → m i≠true := fun i hi h=>ha ((L _).symm.trans (hit _ hi h))
    exact Nat.le_of_eq (emptyTally z)
  | succ d ih =>
    cases tallyWitness m N with
    | inl z => rw [emptyTally z];exact Nat.zero_le _
    | inr h =>
      obtain ⟨j,hj,t⟩:=h
      obtain ⟨q,w,fact⟩:=hornerQuotient K L (C.x j)
      have step : d+1+(d+1)=d+d+2 := by rw [Nat.succ_add];rfl
      rw [step]
      apply Nat.le_trans (splitTally C.x (C.x j) m N)
      refine Nat.add_le_add (ih (f:=q) ?_ w) (verticalCount K C _ _)
      intro i hi e
      have v:=hit i hi (outsideLaw e).1
      rw [fact,hit _ hj t,za] at v
      exact K.regular _ _ (diffNZ K (outsideLaw e).2) v

theorem rrIndependent [DecidableEq F] (C : Chart K b N) (room : w<N)
    (bound : Bounded K w P)
    (nz : (∃ d,d<evenSlots w ∧ Exact K d P.u) ∨ (∃ e,e<oddSlots w ∧ Exact K e P.v)) :
    ∃ i, i<N ∧ value K P (C.x i) (C.y i)≠𝟘 := by
  have active : Active K P := by
    have impossible {d : Nat} {f : Uni F} (lt : d+d≤w) (p : Exact K d f) (z : Vanish K f) : False := by
      have t:=xRootCount K C p (m:=fun _=>true) (fun _ _ _=>z _)
      rw [fullTally (m:=fun _=>true) (fun _ _=>rfl)] at t
      exact Nat.not_lt_of_ge (Nat.le_trans t lt) room
    intro zu zv
    cases nz with
    | inl yes =>
      obtain ⟨d,lo,t⟩:=yes
      exact impossible ((evenColumn w d).mp lo) t zu
    | inr yes =>
      obtain ⟨e,lo,t⟩:=yes
      exact impossible (Nat.le_trans (Nat.le_add_left _ _) ((oddColumn w e).mp lo)) t zv
  let live:=fun i=>if value K P (C.x i) (C.y i)=𝟘 then false else true
  cases tallyWitness live N with
  | inl z =>
    have hits : VanishesOn K C P (fun _=>true) := by
      intro i hi _
      cases decEq (value K P (C.x i) (C.y i)) 𝟘 with
      | isTrue e => exact e
      | isFalse e => exact False.elim (z _ hi (ite_eq_right e))
    have bad:=curveBezout K C active bound hits
    rw [fullTally (m:=fun _=>true) (fun _ _=>rfl)] at bad
    exact False.elim (Nat.not_lt_of_ge bad room)
  | inr v =>
    obtain ⟨i,hi,e⟩:=v
    refine ⟨i,hi,?_⟩
    intro eq
    unfold live at e
    rw [ite_eq_left eq] at e
    contradiction

/- An adaptive arithmetic program. Each new register is a reduced section.
   Registers persist. On a branch one can inspect a computed zero bit in
   any injective chart, including a different chart for the same expression. -/
structure Register (K : Domain F) where
  form : Section F
  order : Nat
  fits : Bounded K order form

abbrev Registers (K : Domain F) := Nat → Register K

def literal (c : F) : Register K :=
  ⟨⟨fun _=>c,fun _=>𝟘⟩,0,⟨.inr ⟨0,Nat.le_refl _,c,fun _=>rfl⟩,.inl fun _=>rfl⟩⟩

def abscissa : Register K :=
  ⟨⟨fun x=>x,fun _=>𝟘⟩,2,⟨.inr ⟨1,Nat.le_refl _,_,idLead K⟩,.inl fun _=>rfl⟩⟩

def ordinate : Register K :=
  ⟨⟨fun _=>𝟘,fun _=>𝟙⟩,3,⟨.inl fun _=>rfl,.inr ⟨0,Nat.le_refl _,𝟙,fun _=>rfl⟩⟩⟩

def regPlus (A B : Register K) : Register K :=
  if h : A.order≤B.order then
    ⟨sectionAdd K A.form B.form,B.order,addBound K (liftBound K A.fits h) B.fits⟩
  else
    ⟨sectionAdd K A.form B.form,A.order,
      addBound K A.fits (liftBound K B.fits (Nat.le_of_lt (Nat.lt_of_not_ge h)))⟩

inductive Gate (F : Type) where
  | fixed (a : F)
  | X
  | Y
  | read (i : Nat)
  | neg (i : Nat)
  | plus (i j : Nat)
  | times (i j : Nat)

def nextReg (b : F) (R : Registers K) : Gate F → Register K
  | .fixed a => literal K a
  | .X => abscissa K
  | .Y => ordinate K
  | .read i => R i
  | .neg i => ⟨sectionNeg K (R i).form,(R i).order,negBound K (R i).fits⟩
  | .plus i j => regPlus K (R i) (R j)
  | .times i j => ⟨sectionMul K b (R i).form (R j).form,(R i).order+(R j).order,
      productBound K b (R i).fits (R j).fits⟩

def shift (R : Registers K) (A : Register K) : Registers K
  | 0 => A
  | i+1 => R i

def toll (R : Registers K) : Gate F → Nat
  | .X => 2
  | .Y => 3
  | .times i j => if (R i).order≤(R j).order then (R i).order else (R j).order
  | .fixed _ => 0
  | .read _ => 0
  | .neg _ => 0
  | .plus _ _ => 0

def Within (R : Registers K) (n : Nat) := ∀ i,(R i).order≤n

theorem gateOrder {R : Registers K} (h : Within K R w) (b : F) (g : Gate F) :
    (nextReg K b R g).order≤w+toll K R g := by
  cases g with
  | fixed => exact Nat.zero_le _
  | X => exact Nat.le_add_left _ _
  | Y => exact Nat.le_add_left _ _
  | read i => exact h i
  | neg i => exact h i
  | plus i j =>
    rw [nextReg,regPlus]
    split
    · exact h j
    · exact h i
  | times i j =>
    change (R i).order+(R j).order≤w+(if (R i).order≤(R j).order then (R i).order else (R j).order)
    split
    · rw [Nat.add_comm (R i).order]; exact Nat.add_le_add_right (h j) _
    · exact Nat.add_le_add_right (h i) _

theorem nextWithin {R : Registers K} (h : Within K R w) (b : F) (g : Gate F) :
    Within K (shift K R (nextReg K b R g)) (w+toll K R g) := by
  intro i
  cases i with
  | zero => exact gateOrder K h b g
  | succ i => exact Nat.le_trans (h i) (Nat.le_add_right _ _)

inductive Machine (K : Domain F) (b : F) (N : Nat) where
  | stop (guess : Nat)
  | step (C : Chart K b N) (gate : Gate F) (branch : Bool → Machine K b N)

structure Result where
  guess : Nat
  gates : Nat
  increase : Nat
  heavy : Nat

def extendBill (u : Nat) (r : Result) : Result :=
  ⟨r.guess, r.gates+1,u+r.increase,if u≤3 then r.heavy else r.heavy+1⟩

section
variable [DecidableEq F]

def bit (C : Chart K b N) (D : Register K) (i : Nat) :=
  if value K D.form (C.x i) (C.y i)=𝟘 then true else false

def execute (i : Nat) : Machine K b N → Registers K → Result
  | .stop x,_ => ⟨x,0,0,0⟩
  | .step C g go,R =>
    let z:=nextReg K b R g
    extendBill (toll K R g) (execute i (go (bit K C z i)) (shift K R z))

theorem chartExceptions (C : Chart K b N) (D : Register K) :
    ∃ a : Bool, ∀ l : Mark,(∀ i,i<N → l i=true → bit K C D i≠a) → tally l N≤D.order := by
  cases tallyWitness (fun i=>!(bit K C D i)) N with
  | inl z =>
    refine ⟨true,?_⟩
    intro l h
    have no : ∀ i,i<N → l i≠true := by
      intro i hi e
      apply z i hi
      have u:=h _ hi e
      cases eq:bit K C D i with
      | false => rfl
      | true => exact False.elim (u eq)
    rw [emptyTally no]
    exact Nat.zero_le _
  | inr z =>
    obtain ⟨i,_,ne⟩:=z
    have live : value K D.form (C.x i) (C.y i)≠𝟘 := by
      intro e
      unfold bit at ne
      rw [ite_eq_left e] at ne
      contradiction
    refine ⟨false,?_⟩
    intro l h
    apply curveBezout K C (nonzeroSection K live) D.fits
    intro j hj t
    have z:=h j hj t
    unfold bit at z
    split at z
    · assumption
    · exact False.elim (z rfl)

def selects (m u : Mark) (a : Bool) (i : Nat) := if u i=a then m i else false
def exceptions (m u : Mark) (a : Bool) (i : Nat) := if u i=a then false else m i

theorem selected {u : Mark} {a : Bool} {i : Nat} (e : selects m u a i=true) : m i=true ∧ u i=a := by
  unfold selects at e
  split at e
  · exact ⟨e,by assumption⟩
  · contradiction

theorem exception {u : Mark} {a : Bool} {i : Nat} (e : exceptions m u a i=true) : u i≠a := by
  unfold exceptions at e
  split at e
  · contradiction
  · assumption

theorem splitOn (m u : Mark) (a : Bool) (N : Nat) :
    tally m N≤tally (selects m u a) N+tally (exceptions m u a) N := by
  apply tallyUnion
  intro i _ e
  cases decEq (u i) a with
  | isTrue h => exact .inl ((ite_eq_left h).trans e)
  | isFalse h => exact .inr ((ite_eq_right h).trans e)

def Rewarded (wins : Nat → Nat → Prop) (prog : Machine K b N) (R : Registers K) (w L D : Nat) (m : Mark) :=
  ∀ i,i<N → m i=true →
    let r:=execute K i prog R
    wins r.guess i ∧ r.gates≤L ∧ w+r.increase≤D

theorem adaptiveWithLeaves (wins : Nat → Nat → Prop) {B : Nat}
    (cap : ∀ a v,(∀ i,i<N → v i=true → wins a i) → tally v N≤B)
    {R : Registers K} (prog : Machine K b N) {L D : Nat}
    (bounds : Within K R w) (good : Rewarded K wins prog R w L D m) :
    tally m N≤L*D+B := by
  induction prog generalizing R w m L with
  | stop a =>
    have one : tally m N≤B := cap a m fun i hi e=>(good i hi e).1
    exact Nat.le_trans one (Nat.le_add_left _ _)
  | step C g go ih =>
    cases tallyWitness m N with
    | inl z => rw [emptyTally z];exact Nat.zero_le _
    | inr hit =>
      obtain ⟨j,hj,t⟩:=hit
      have h:=good j hj t
      dsimp only [execute,extendBill] at h
      cases L with
      | zero => exact False.elim (Nat.not_succ_le_zero _ h.2.1)
      | succ L =>
        let z:=nextReg K b R g
        let u:=bit K C z
        obtain ⟨a,diff⟩:=chartExceptions K C z
        have limit : w+toll K R g≤D := by
          rw [← Nat.add_assoc] at h
          exact Nat.le_trans (Nat.le_add_right _ _) h.2.2
        have rare : tally (exceptions m u a) N≤D :=
          Nat.le_trans (diff _ (fun _ _ e=>exception e)) (Nat.le_trans (gateOrder K bounds b g) limit)
        have next : Rewarded K wins (go a) (shift K R z) (w+toll K R g) L D (selects m u a) := by
          intro i hi e
          obtain ⟨live,path⟩:=selected e
          have y:=good i hi live
          dsimp only [execute,extendBill] at y
          unfold u z at path
          rw [path,← Nat.add_assoc] at y
          exact ⟨y.1,Nat.le_of_succ_le_succ y.2.1,y.2.2⟩
        rw [Nat.succ_mul,Nat.add_right_comm (L*D) D]
        exact Nat.le_trans (splitOn m u a N)
          (Nat.add_le_add (ih a (nextWithin K bounds b g) next) rare)


def Success (prog : Machine K b N) (R : Registers K) (w L D : Nat) (m : Mark) :=
  ∀ i,i<N → m i=true →
    let r:=execute K i prog R
    r.guess=i ∧ r.gates≤L ∧ w+r.increase≤D

theorem adaptiveRing {R : Registers K} (prog : Machine K b N) {L D : Nat}
    (bounds : Within K R w) (good : Success K prog R w L D m) :
    tally m N≤L*D+1 := by
  apply adaptiveWithLeaves K (fun a i=>a=i) _ prog bounds good
  intro a l eq
  exact oneIndex fun i j hi hj e t=>(eq i hi e).symm.trans (eq j hj t)

end

theorem smallSide {R : Registers K} (h : Within K R w) (g : Gate F) :
    toll K R g≤3 ∨ toll K R g≤w := by
  cases g with
  | X => exact .inl (by decide : 2≤3)
  | Y => exact .inl (Nat.le_refl _)
  | times i j =>
    right
    rw [toll]
    split
    · exact h i
    · exact h j
  | fixed => exact .inl (Nat.zero_le _)
  | plus => exact .inl (Nat.zero_le _)
  | neg => exact .inl (Nat.zero_le _)
  | read => exact .inl (Nat.zero_le _)

theorem doubleRight (n k : Nat) : (n+n)*k=n*k+n*k := by
  rw [Nat.mul_comm (n+n),Nat.mul_add,Nat.mul_comm k]

theorem billStep {u : Nat} (r : Result) (side : u≤3 ∨ u≤w)
    (old : (w+u)+r.increase≤((w+u)+3*r.gates)*2^r.heavy) :
    w+(extendBill u r).increase ≤ (w+3*(extendBill u r).gates)*2^(extendBill u r).heavy := by
  dsimp only [extendBill]
  rw [← Nat.add_assoc,Nat.mul_succ,← Nat.add_assoc w (3*r.gates)]
  rw [Nat.add_right_comm w u (3*r.gates)] at old
  cases Nat.lt_or_ge 3 u with
  | inr le =>
    rw [ite_eq_left le]
    exact Nat.le_trans old (Nat.mul_le_mul_right _ (Nat.add_le_add_left le _))
  | inl lt =>
    have hi:=side.resolve_left (Nat.not_le_of_gt lt)
    rw [ite_eq_right (Nat.not_le_of_gt lt),Nat.pow_succ,Nat.mul_two,Nat.mul_add,← doubleRight]
    exact Nat.le_trans old (Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.le_add_right _ _) (Nat.le_trans hi (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))

section
variable [DecidableEq F]

theorem growth {R : Registers K} (h : Within K R w) (i : Nat) (prog : Machine K b N) :
    let r:=execute K i prog R
    w+r.increase ≤ (w+3*r.gates)*2^r.heavy := by
  induction prog generalizing R w with
  | stop a =>
    change w+0 ≤ (w+3*0)*1
    rw [Nat.mul_one]
    exact Nat.le_refl _
  | step C g go ih =>
    exact billStep _ (smallSide K h g) (ih (bit K C (nextReg K b R g) i) (nextWithin K h b g))

def start (a : Nat → F) : Registers K := fun i=>literal K (a i)
def outcome (a : Nat → F) (prog : Machine K b N) (i : Nat) :=
  execute K i prog (start K a)

omit [DecidableEq F] in
theorem starting (a : Nat → F) : Within K (start K a) 0 := fun _=>Nat.le_refl _

/-- The restriction is only on marked successful runs. A heavy step multiplies
    two registers of pole weight strictly greater than three. -/
theorem heavyBound (a : Nat → F) (prog : Machine K b N) {L H : Nat}
    (good : ∀ i,i<N → m i=true →
      let r:=outcome K a prog i
      r.guess=i ∧ r.gates≤L ∧ r.heavy≤H) :
    tally m N≤L*(3*L*2^H)+1 := by
  apply adaptiveRing K prog (starting K a)
  intro i hi e
  have q:=good i hi e
  have t:=growth K (starting K a) i prog
  dsimp only at t q
  rw [Nat.zero_add (3*_)] at t
  exact ⟨q.1,q.2.1,Nat.le_trans t (Nat.mul_le_mul (Nat.mul_le_mul_left _ q.2.1)
    (Nat.pow_le_pow_right (by decide) q.2.2))⟩

theorem skewBound (a : Nat → F) (prog : Machine K b N) {L : Nat}
    (good : ∀ i,i<N → m i=true →
      let r:=outcome K a prog i
      r.guess=i ∧ r.gates≤L ∧ r.heavy=0) :
    tally m N≤L*(3*L)+1 := by
  have t:=heavyBound K a prog (m:=m) (L:=L) (H:=0) (by
    intro i hi e
    have h:=good i hi e
    exact ⟨h.1,h.2.1,Nat.le_of_eq h.2.2⟩)
  rw [Nat.pow_zero,Nat.mul_one] at t
  exact t

theorem fullDomainTrade (a : Nat → F) (prog : Machine K b N) {L H : Nat}
    (all : ∀ i,i<N →
      let r:=outcome K a prog i
      r.guess=i ∧ r.gates≤L ∧ r.heavy≤H) :
    N≤L*(3*L*2^H)+1 := by
  have q:=heavyBound K a prog (m:=fun _=>true) (L:=L) (H:=H) (fun i hi _=>all i hi)
  rw [fullTally (m:=fun _=>true) (fun _ _=>rfl)] at q
  exact q

end

/- Reflection for small identities. An expanded term is a list of variable
   indices. Both lists of terms are positive. Equality is cross addition.
   The sorting routines are justified by their evaluation laws below. -/
abbrev Factors := List Nat
abbrev Sums := List Factors
abbrev PairOfSums := Sums × Sums

def putIndex (i : Nat) : Factors → Factors
  | [] => [i]
  | j::js => if i≤j then i::j::js else j::putIndex i js
def interleave : Factors → Factors → Factors
  | [],l => l
  | i::r,l => putIndex i (interleave r l)
def before : Factors → Factors → Bool
  | [],_ => true
  | _::_,[] => false
  | i::is,j::js => if i=j then before is js else decide (i<j)
def putTerms (m : Factors) : Sums → Sums
  | [] => [m]
  | t::ts => if before m t then m::t::ts else t::putTerms m ts
def joinTerms : Sums → Sums → Sums
  | [],q => q
  | t::ts,q => putTerms t (joinTerms ts q)
def byTerm (m : Factors) : Sums → Sums
  | [] => []
  | t::ts => putTerms (interleave m t) (byTerm m ts)
def allTerms : Sums → Sums → Sums
  | [],_ => []
  | t::ts,q => joinTerms (byTerm t q) (allTerms ts q)

variable (env : Nat → F)

def monValue : Factors → F
  | [] => 𝟙
  | i::is => env i ⊠ monValue is

def sumValue : Sums → F
  | [] => 𝟘
  | t::ts => monValue K env t ⊞ sumValue ts

theorem putIndexLaw (i : Nat) (r : Factors) :
    monValue K env (putIndex i r)=env i ⊠ monValue K env r := by
  induction r with
  | nil => rfl
  | cons j l ih =>
    rw [putIndex]
    split
    · rfl
    · rw [monValue,ih,mulSwap];rfl

theorem interleaveLaw (a b : Factors) :
    monValue K env (interleave a b)=monValue K env a ⊠ monValue K env b := by
  induction a with
  | nil => exact (om K _).symm
  | cons i r ih => rw [interleave,putIndexLaw,ih,monValue,K.ma]

theorem putTermsLaw (m : Factors) (r : Sums) :
    sumValue K env (putTerms m r)=monValue K env m ⊞ sumValue K env r := by
  induction r with
  | nil => rfl
  | cons j l ih =>
    rw [putTerms]
    split
    · rfl
    · rw [sumValue,ih,addSwap];rfl

theorem joinTermsLaw (p q : Sums) :
    sumValue K env (joinTerms p q)=sumValue K env p ⊞ sumValue K env q := by
  induction p with
  | nil => exact (za K _).symm
  | cons i r ih => rw [joinTerms,putTermsLaw,ih,sumValue,K.aa]

theorem byTermLaw (m : Factors) (q : Sums) :
    sumValue K env (byTerm m q)=monValue K env m ⊠ sumValue K env q := by
  induction q with
  | nil => exact (K.mz _).symm
  | cons i r ih => rw [byTerm,putTermsLaw,ih,interleaveLaw,sumValue,K.ld]

theorem allTermsLaw (p q : Sums) :
    sumValue K env (allTerms p q)=sumValue K env p ⊠ sumValue K env q := by
  induction p with
  | nil => exact (zm K _).symm
  | cons i r ih => rw [allTerms,joinTermsLaw,ih,byTermLaw,sumValue,rd]

inductive Expr where
  | idx (i : Nat)
  | zero
  | one
  | add (l r : Expr)
  | neg (q : Expr)
  | mul (l r : Expr)
instance : Add Expr := ⟨Expr.add⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun x y=>x + -y⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : OfNat Expr 0 := ⟨.zero⟩
instance : OfNat Expr 1 := ⟨.one⟩

def evaluate : Expr → F
  | .idx i => env i
  | .zero => 𝟘
  | .one => 𝟙
  | .add x y => evaluate x ⊞ evaluate y
  | .neg x => ∼(evaluate x)
  | .mul x y => evaluate x ⊠ evaluate y

def expand : Expr → PairOfSums
  | .idx i => ([[i]],[])
  | .zero => ([],[])
  | .one => ([[]],[])
  | .add a b =>
    let (x,y):=expand a
    let (u,v):=expand b
    (joinTerms x u,joinTerms y v)
  | .neg a =>
    let (x,y):=expand a
    (y,x)
  | .mul a b =>
    let (x,y):=expand a
    let (u,v):=expand b
    (joinTerms (allTerms x u) (allTerms y v),joinTerms (allTerms x v) (allTerms y u))

theorem evalExpansion (q : Expr) :
    evaluate K env q ⊞ sumValue K env (expand q).2=sumValue K env (expand q).1 := by
  induction q with
  | zero => exact K.az _
  | one => rfl
  | idx i =>
    change env i ⊞ 𝟘=env i ⊠ 𝟙 ⊞ 𝟘
    rw [K.mo]
  | neg f ih =>
    dsimp only [evaluate,expand]
    rw [← ih,← K.aa,na,za]
  | add f g u v =>
    dsimp only [evaluate,expand]
    rw [joinTermsLaw,joinTermsLaw,scalarPair,u,v]
  | mul f g u v =>
    dsimp only [evaluate,expand]
    rw [joinTermsLaw,joinTermsLaw,allTermsLaw,allTermsLaw,allTermsLaw,allTermsLaw,← u,← v]
    simp only [rd,K.ld,K.aa,addSwap,-eq_self]
    rfl

def crossTerms (q r : Expr) := joinTerms (expand q).1 (expand r).2

theorem identity (q r : Expr) (ok : crossTerms q r=crossTerms r q) :
    evaluate K env q=evaluate K env r := by
  have t:=congrArg (sumValue K env) ok
  unfold crossTerms at t
  rw [joinTermsLaw,joinTermsLaw,← evalExpansion,← evalExpansion,K.aa,K.aa,
      K.ac (sumValue K env (expand r).2) (sumValue K env (expand q).2)] at t
  rw [K.ac (evaluate K env q),K.ac (evaluate K env r)] at t
  exact acancel K t

def vars (a b c d e f g h : F) : Nat → F
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _+7 => h

def two (x : F) := x ⊞ x
def four (x : F) := two K (two K x)
def sq (x : F) := x ⊠ x
def sub (x y : F) := x ⊞ ∼y

def gapSq (u v : F) := sq K (sub K u v)
def middle (b u v : F) := u ⊠ v ⊠ (u ⊞ v) ⊞ two K b
def constantTerm (b u v : F) := sub K (sq K (u ⊠ v)) (four K b ⊠ (u ⊞ v))
def semaev (b u v z : F) :=
  sub K (gapSq K u v ⊠ sq K z ⊞ constantTerm K b u v) (two K (middle K b u v) ⊠ z)
def partialZ (b u v z : F) := two K (sub K (gapSq K u v ⊠ z) (middle K b u v))

def twiceE (x : Expr) := x+x
def fourE (x : Expr) := twiceE (twiceE x)
def qE (x : Expr) := x*x
def cubE (b u : Expr) := u*u*u+b
def midE (b u v : Expr) := u*v*(u+v)+twiceE b
def conE (b u v : Expr) := qE (u*v)-fourE b*(u+v)
def fE (b u v z : Expr) := qE (u-v)*qE z+conE b u v-twiceE (midE b u v)*z

theorem symmetricCycle (b u v z : F) : semaev K b u v z=semaev K b v z u := by
  let B:=Expr.idx 0
  let U:=Expr.idx 1
  let V:=Expr.idx 2
  let Z:=Expr.idx 3
  exact identity K (vars b u v z 𝟘 𝟘 𝟘 𝟘) (fE B U V Z) (fE B V Z U) rfl

set_option maxHeartbeats 600000 in
theorem squareCompletion (b u v z : F) :
    gapSq K u v ⊠ semaev K b u v z =
      sub K (sq K (sub K (gapSq K u v ⊠ z) (middle K b u v)))
        (four K (cubic K b u ⊠ cubic K b v)) := by
  let B:=Expr.idx 0
  let U:=Expr.idx 1
  let V:=Expr.idx 2
  let Z:=Expr.idx 3
  exact identity K (vars b u v z 𝟘 𝟘 𝟘 𝟘)
    (qE (U-V)*fE B U V Z) (qE (qE (U-V)*Z-midE B U V)-fourE (cubE B U*cubE B V)) (by decide +kernel +revert)

theorem squareOfDouble (a b : F) : sq K (two K (a ⊠ b))=four K (sq K a ⊠ sq K b) := by
  let X:=Expr.idx 0
  let Y:=Expr.idx 1
  exact identity K (vars a b 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘)
    (qE (twiceE (X*Y))) (fourE (qE X*qE Y)) rfl

theorem minusSquare (x : F) : sq K (∼x)=sq K x := by
  rw [sq,nm,← nprod,nneg]
  rfl

theorem prodGap (x y : F) :
    (x ⊞ y) ⊠ sub K x y=sub K (sq K x) (sq K y) := by
  let X:=Expr.idx 0
  let Y:=Expr.idx 1
  exact identity K (vars x y 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) ((X+Y)*(X-Y)) (qE X-qE Y) rfl

def linearRes (x y u v w t : F) :=
  sub K (sub K u x ⊠ sub K y t) (sub K w x ⊠ sub K y v)

def chordSection (u v w t : F) : Section F :=
  ⟨fun x=> sub K (w ⊠ v) (u ⊠ t) ⊞ sub K t v ⊠ x,fun _=>sub K u w⟩

theorem lineValue (x y u v w t : F) :
    value K (chordSection K u v w t) x y=linearRes K x y u v w t := by
  let X:=Expr.idx 0
  let Y:=Expr.idx 1
  let U:=Expr.idx 2
  let V:=Expr.idx 3
  let W:=Expr.idx 4
  let T:=Expr.idx 5
  exact identity K (vars x y u v w t 𝟘 𝟘)
    (W*V-U*T+(T-V)*X+Y*(U-W)) ((U-X)*(Y-T)-(W-X)*(Y-V)) (by decide +kernel +revert)

theorem lineBound (u v w t : F) : Bounded K 3 (chordSection K u v w t) := by
  constructor
  · refine .inr ⟨1,by decide,sub K t v,sub K (w ⊠ v) (u ⊠ t),fun _=>sub K t v,
        fun _=>rfl,?_⟩
    intro x
    exact congrArg (K.add _) (K.mc _ _)
  · exact .inr ⟨0,Nat.le_refl _,sub K u w,fun _=>rfl⟩

theorem exactLine (b u v w t : F) (ne : u≠w) :
    Exact K 3 (norm K b (chordSection K u v w t)) := by
  have h : Poly K 1 (chordSection K u v w t).u := by
    exact ⟨sub K t v,sub K (w ⊠ v) (u ⊠ t),fun _=>sub K t v,fun _=>rfl,
      fun x=>congrArg (K.add _) (K.mc _ _)⟩
  have z : Exact K 0 (chordSection K u v w t).v := ⟨sub K u w,diffNZ K ne,fun _=>rfl⟩
  obtain ⟨a,x⟩:=h
  obtain ⟨r,nr,l⟩:=squareTerm K z b
  exact ⟨r,nr,copyLead K (keepLead K l ⟨_,prodLead K x x⟩ (by decide)) (fun _=>K.ac _ _)⟩

theorem normMultiplicative (b : F) (P Q : Section F) (x : F) :
    norm K b (sectionMul K b P Q) x=norm K b P x ⊠ norm K b Q x := by
  let U:=Expr.idx 0
  let V:=Expr.idx 1
  let L:=Expr.idx 2
  let M:=Expr.idx 3
  let R:=Expr.idx 4
  exact identity K (vars (P.u x) (P.v x) (Q.u x) (Q.v x) (cubic K b x) 𝟘 𝟘 𝟘)
    (qE (U*L+R*(V*M))-R*qE (U*M+V*L)) ((qE U-R*qE V)*(qE L-R*qE M))
    (by decide +kernel +revert)

abbrev Endpoints (F : Type) := (F × F) × (F × F)
def affineLine (L : Endpoints F) := chordSection K L.1.1 L.1.2 L.2.1 L.2.2
def bundle (b : F) : List (Endpoints F) → Section F
  | [] => ⟨fun _=>𝟙,fun _=>𝟘⟩
  | L::ls => sectionMul K b (bundle b ls) (affineLine K L)

def resProduct (x y : F) : List (Endpoints F) → F
  | [] => 𝟙
  | L::ls => resProduct x y ls ⊠ linearRes K x y L.1.1 L.1.2 L.2.1 L.2.2

theorem reducedResultant (ls : List (Endpoints F)) (x y : F) (curve : sq K y=cubic K b x) :
    value K (bundle K b ls) x y=resProduct K x y ls := by
  induction ls with
  | nil =>
    change 𝟙 ⊞ y ⊠ 𝟘=𝟙
    rw [K.mz,K.az]
  | cons L ls ih => rw [bundle,pairValue K _ _ _ _ curve,ih,affineLine,lineValue,resProduct]

theorem bundleDegree (b : F) (ls : List (Endpoints F))
    (clean : ∀ L,L∈ls → L.1.1≠L.2.1) :
    Bounded K (3*ls.length) (bundle K b ls) ∧
    Exact K (3*ls.length) (norm K b (bundle K b ls)) := by
  induction ls with
  | nil =>
    refine ⟨(literal K 𝟙).fits,𝟙,K.unit,?_⟩
    intro x
    change 𝟙 ⊠ 𝟙 ⊞ ∼(cubic K b x ⊠ (𝟘 ⊠ 𝟘))=𝟙
    rw [K.mo,K.mz,K.mz,nzero,K.az]
  | cons L ls ih =>
    have t:=ih (fun v h=>clean v (.tail _ h))
    change Bounded K (3*(ls.length+1)) _ ∧ Exact K (3*(ls.length+1)) _
    rw [Nat.mul_succ,bundle]
    exact ⟨productBound K _ t.1 (lineBound K _ _ _ _),moveTop K
      (timesTop K t.2 (exactLine K b _ _ _ _ (clean L (.head _)))) (normMultiplicative K _ _ _)⟩

def ends (x u w : F) := sub K w x ⊠ sub K u x
def pairLine (x y u v w t : F) :=
  linearRes K x y u v w t ⊠ linearRes K x y u (∼v) w (∼t)
def difference (b u v z : F) := sub K (gapSq K u v ⊠ z) (middle K b u v)

set_option maxHeartbeats 600000 in
theorem pairExpansion (x y u v w t : F) :
    pairLine K x y u v w t=
     sub K (sub K (gapSq K u w ⊠ sq K y) (gapSq K w x ⊠ sq K v)) (gapSq K u x ⊠ sq K t)
      ⊞ ends K x u w ⊠ two K (v ⊠ t) := by
  let X:=Expr.idx 0
  let Y:=Expr.idx 1
  let U:=Expr.idx 2
  let V:=Expr.idx 3
  let W:=Expr.idx 4
  let T:=Expr.idx 5
  let L:=(U-X)*(Y-T)-(W-X)*(Y-V)
  let R:=(U-X)*(Y- -T)-(W-X)*(Y- -V)
  exact identity K (vars x y u v w t 𝟘 𝟘) (L*R)
    (qE (U-W)*qE Y-qE (W-X)*qE V-qE (U-X)*qE T+(W-X)*(U-X)*twiceE (V*T))
    (by decide +kernel +revert)

set_option maxHeartbeats 600000 in
theorem endpointsFactor (b x u w : F) :
    sub K (sub K (gapSq K u w ⊠ cubic K b x) (gapSq K w x ⊠ cubic K b u))
       (gapSq K u x ⊠ cubic K b w)=ends K x u w ⊠ difference K b u w x := by
  let B:=Expr.idx 0
  let X:=Expr.idx 1
  let U:=Expr.idx 2
  let W:=Expr.idx 3
  exact identity K (vars b x u w 𝟘 𝟘 𝟘 𝟘)
    (qE (U-W)*cubE B X-qE (W-X)*cubE B U-qE (U-X)*cubE B W)
    ((W-X)*(U-X)*(qE (U-W)*X-midE B U W)) (by decide +kernel +revert)

variable {x y o i j t0 v0 : F}
theorem oppositeLines (px : sq K y=cubic K b x) (pu : sq K v0=cubic K b i)
    (pw : sq K t0=cubic K b j) :
    pairLine K x y i v0 j t0=ends K x i j ⊠ (difference K b i j x ⊞ two K (v0 ⊠ t0)) := by
  rw [pairExpansion,px,pu,pw,endpointsFactor,← K.ld]

theorem twoNeg (x : F) : two K (∼x)= ∼(two K x) := by
  apply acancel K (a:=two K x)
  unfold two
  rw [scalarPair,K.an,K.an,K.az]

theorem timesCross (x y u v : F) : x ⊠ y ⊠ (u ⊠ v)=x ⊠ u ⊠ (y ⊠ v) := by
  rw [K.ma,mulSwap K y u,← K.ma]

/-- Four signed ordered pairs leave a quadratic after removing endpoints.
    No division is used, even at an endpoint of a chord. -/
theorem fourSignFactor (px : sq K y=cubic K b x) (pu : sq K v0=cubic K b i)
    (pw : sq K t0=cubic K b j) :
    pairLine K x y i v0 j t0 ⊠ pairLine K x y i v0 j (∼t0) =
    sq K (ends K x i j) ⊠ (gapSq K i j ⊠ semaev K b i j x) := by
  rw [oppositeLines K px pu pw,oppositeLines K px pu ((minusSquare K t0).trans pw),← nprod,twoNeg,timesCross]
  change sq K (ends K x i j) ⊠
    ((difference K b i j x ⊞ two K (v0 ⊠ t0)) ⊠
    sub K (difference K b i j x) (two K (v0 ⊠ t0)))=_
  rw [prodGap,squareOfDouble,pu,pw,squareCompletion]
  rfl

theorem semaevDegree (b u v : F) (ne : u≠v) : Exact K 2 (semaev K b u v) := by
  let c:=constantTerm K b u v
  let l:=two K (middle K b u v)
  let r:=gapSq K u v
  refine ⟨r,prodNZ K (diffNZ K ne) (diffNZ K ne),c,fun x=> ∼l ⊞ x ⊠ r,
    ⟨∼l,fun _=>r,fun _=>rfl,fun _=>rfl⟩,?_⟩
  intro z
  let R:=Expr.idx 0
  let L:=Expr.idx 1
  let C:=Expr.idx 2
  let Z:=Expr.idx 3
  exact identity K (vars r l c z 𝟘 𝟘 𝟘 𝟘)
    (R*qE Z+C-L*Z) (C+Z*(-L+Z*R)) rfl

theorem diffZero {u v : F} : sub K u v=𝟘 ↔ u=v := by
  constructor
  · intro h
    exact acancel K ((K.ac _ _).trans (h.trans (na K v).symm))
  · intro h
    rw [sub,h,K.an]

def lineY (l c x : F) := l ⊠ x ⊞ c

theorem lineEquation (l c u v z y : F) :
    linearRes K z y u (lineY K l c u) v (lineY K l c v)=
      sub K u v ⊠ sub K y (lineY K l c z) := by
  let L:=Expr.idx 0
  let C:=Expr.idx 1
  let U:=Expr.idx 2
  let V:=Expr.idx 3
  let Z:=Expr.idx 4
  let Y:=Expr.idx 5
  exact identity K (vars l c u v z y 𝟘 𝟘)
    ((U-Z)*(Y-(L*V+C))-(V-Z)*(Y-(L*U+C))) ((U-V)*(Y-(L*Z+C))) (by decide +kernel +revert)

theorem decodeLine {l c u v z y : F} (ne : u≠v) :
    linearRes K z y u (lineY K l c u) v (lineY K l c v)=𝟘 ↔ y=lineY K l c z := by
  rw [lineEquation]
  constructor
  · intro a
    exact (diffZero K).mp (K.regular _ _ (diffNZ K ne) a)
  · intro e
    rw [(diffZero K).mpr e,K.mz]

def secant (u v : F) := sq K u ⊞ u ⊠ v ⊞ sq K v

theorem cubicGap (b u v : F) :
    sub K (cubic K b u) (cubic K b v)=sub K u v ⊠ secant K u v := by
  let B:=Expr.idx 0
  let U:=Expr.idx 1
  let V:=Expr.idx 2
  exact identity K (vars b u v 𝟘 𝟘 𝟘 𝟘 𝟘)
    (cubE B U-cubE B V) ((U-V)*(qE U+U*V+qE V)) rfl

def lineSecant (l c u v : F) := sq K l ⊠ (u ⊞ v) ⊞ two K (l ⊠ c)

theorem squareLineGap (l c u v : F) :
    sub K (sq K (lineY K l c u)) (sq K (lineY K l c v)) =
    sub K u v ⊠ lineSecant K l c u v := by
  let L:=Expr.idx 0
  let C:=Expr.idx 1
  let U:=Expr.idx 2
  let V:=Expr.idx 3
  exact identity K (vars l c u v 𝟘 𝟘 𝟘 𝟘)
    (qE (L*U+C)-qE (L*V+C)) ((U-V)*(qE L*(U+V)+twiceE (L*C))) (by decide +kernel +revert)

theorem lineAtTwo {l c u v : F} (u0 : sq K (lineY K l c u)=cubic K b u)
    (v0 : sq K (lineY K l c v)=cubic K b v) (ne : u≠v) :
    secant K u v=lineSecant K l c u v := by
  apply mcancel K (a:=sub K u v) (diffNZ K ne)
  rw [← cubicGap K b,← squareLineGap,u0,v0]

theorem dividedSecants (u v z : F) :
    sub K (secant K u v) (secant K u z)=sub K v z ⊠ (u ⊞ v ⊞ z) := by
  let U:=Expr.idx 0
  let V:=Expr.idx 1
  let Z:=Expr.idx 2
  exact identity K (vars u v z 𝟘 𝟘 𝟘 𝟘 𝟘)
    (qE U+U*V+qE V-(qE U+U*Z+qE Z)) ((V-Z)*(U+V+Z)) rfl

theorem dividedLines (l c u v z : F) :
    sub K (lineSecant K l c u v) (lineSecant K l c u z)=sub K v z ⊠ sq K l := by
  let L:=Expr.idx 0
  let C:=Expr.idx 1
  let U:=Expr.idx 2
  let V:=Expr.idx 3
  let Z:=Expr.idx 4
  exact identity K (vars l c u v z 𝟘 𝟘 𝟘)
    (qE L*(U+V)+twiceE (L*C)-(qE L*(U+Z)+twiceE (L*C))) ((V-Z)*qE L) rfl

theorem vietaFromCurve {l c u v z : F}
    (u0 : sq K (lineY K l c u)=cubic K b u)
    (v0 : sq K (lineY K l c v)=cubic K b v)
    (z0 : sq K (lineY K l c z)=cubic K b z)
    (uv : u≠v) (uz : u≠z) (vz : v≠z) :
    u ⊞ v ⊞ z=sq K l := by
  apply mcancel K (a:=sub K v z) (diffNZ K vz)
  rw [← dividedSecants K u,← dividedLines K l c u,lineAtTwo K u0 v0 uv,lineAtTwo K u0 z0 uz]

theorem gapCubic (b u v : F) :
    cubic K b u ⊞ cubic K b v=gapSq K u v ⊠ (u ⊞ v) ⊞ middle K b u v := by
  let B:=Expr.idx 0
  let U:=Expr.idx 1
  let V:=Expr.idx 2
  exact identity K (vars b u v 𝟘 𝟘 𝟘 𝟘 𝟘)
    (cubE B U+cubE B V) (qE (U-V)*(U+V)+midE B U V) rfl

theorem gapY (p q : F) :
    sq K (sub K p q) ⊞ two K (p ⊠ q)=sq K p ⊞ sq K q := by
  let P0:=Expr.idx 0
  let Q0:=Expr.idx 1
  exact identity K (vars p q 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘)
    (qE (P0-Q0)+twiceE (P0*Q0)) (qE P0+qE Q0) rfl

theorem lineDifference (l c u v : F) :
    sq K (sub K (lineY K l c u) (lineY K l c v))=gapSq K u v ⊠ sq K l := by
  let L:=Expr.idx 0
  let C:=Expr.idx 1
  let U:=Expr.idx 2
  let V:=Expr.idx 3
  exact identity K (vars l c u v 𝟘 𝟘 𝟘 𝟘)
    (qE (L*U+C-(L*V+C))) (qE (U-V)*qE L) (by decide +kernel +revert)

theorem chordDifference {l c u v z : F}
    (u0 : sq K (lineY K l c u)=cubic K b u)
    (v0 : sq K (lineY K l c v)=cubic K b v)
    (sum : u ⊞ v ⊞ z=sq K l) :
    difference K b u v z= ∼(two K (lineY K l c u ⊠ lineY K l c v)) := by
  have h:=gapY K (lineY K l c u) (lineY K l c v)
  rw [u0,v0,gapCubic,lineDifference,← sum,K.ld (gapSq K u v) (u ⊞ v),K.aa] at h
  have a:=acancel K h
  apply acancel K (a:=two K (lineY K l c u ⊠ lineY K l c v))
  rw [difference,sub,← K.aa,K.ac _ (gapSq K u v ⊠ z),a,K.an,K.an]

theorem chordZero {l c u v z : F}
    (u0 : sq K (lineY K l c u)=cubic K b u)
    (v0 : sq K (lineY K l c v)=cubic K b v)
    (sum : u ⊞ v ⊞ z=sq K l) (ne : u≠v) :
    semaev K b u v z=𝟘 := by
  apply K.regular (gapSq K u v) _ (prodNZ K (diffNZ K ne) (diffNZ K ne))
  rw [squareCompletion]
  apply (diffZero K).mpr
  change sq K (difference K b u v z)=_
  rw [chordDifference K u0 v0 sum,minusSquare,squareOfDouble,u0,v0]

/- Translated rational outputs. -/

abbrev Coord (F : Type) := F → F → F
def Realizes (b : F) (w : Nat) (f : Coord F) :=
  ∃ P,Bounded K w P ∧ ∀ x y,y ⊠ y=cubic K b x → value K P x y=f x y

variable {U V : Coord F}

theorem fromForm (b : F) (h : Bounded K w P) : Realizes K b w (value K P) :=
  ⟨P,h,fun _ _ _=>rfl⟩

theorem constForm (b u : F) : Realizes K b 0 (fun _ _=>u) := by
  refine ⟨(literal K u).form,(literal K u).fits,?_⟩
  intro x y _
  change u ⊞ y ⊠ 𝟘=u
  rw [K.mz,K.az]

theorem xForm (b : F) : Realizes K b 2 (fun x _=>x) := by
  refine ⟨(abscissa K).form,(abscissa K).fits,?_⟩
  intro x y _
  change x ⊞ y ⊠ 𝟘=x
  rw [K.mz,K.az]

theorem yForm (b : F) : Realizes K b 3 (fun _ y=>y) := by
  refine ⟨(ordinate K).form,(ordinate K).fits,?_⟩
  intro x y _
  change 𝟘 ⊞ y ⊠ 𝟙=y
  rw [K.mo,za]

theorem largerForm (h : Realizes K b w U) (le : w≤W) : Realizes K b W U := by
  obtain ⟨P,a,t⟩:=h
  exact ⟨P,liftBound K a le,t⟩

theorem addingForm (f : Realizes K b w U) (g : Realizes K b w V) :
    Realizes K b w (fun x y=> U x y ⊞ V x y) := by
  obtain ⟨P,h,t⟩:=f
  obtain ⟨Q,k,s0⟩:=g
  refine ⟨_,addBound K h k,?_⟩
  intro x y z
  rw [combineValue,t _ _ z,s0 _ _ z]

theorem minusForm (f : Realizes K b w U) :
    Realizes K b w (fun x y=> ∼(U x y)) := by
  obtain ⟨P,h,t⟩:=f
  refine ⟨_,negBound K h,?_⟩
  intro x y z
  rw [turnValue,t _ _ z]

theorem productForm (f : Realizes K b w U) (g : Realizes K b W V) :
    Realizes K b (w+W) (fun x y=> U x y ⊠ V x y) := by
  obtain ⟨P,h,t⟩:=f
  obtain ⟨Q,k,s0⟩:=g
  refine ⟨_,productBound K b h k,?_⟩
  intro x y z
  rw [pairValue K _ _ _ _ z,t _ _ z,s0 _ _ z]

theorem constLeft (c : F) (f : Realizes K b w U) :
    Realizes K b w (fun x y=> c ⊠ U x y) := by
  have t:=productForm K (constForm K b c) f
  rw [Nat.zero_add] at t
  exact t

theorem paddedConstant (c : F) (b : F) (w : Nat) : Realizes K b w (fun _ _=>c) :=
  largerForm K (constForm K b c) (Nat.zero_le _)

def Zlin (u : F) : Coord F := fun x _=> x ⊞ ∼u

def Ax (b u v : F) : Coord F := fun x y=>
    u ⊠ (x ⊠ (x ⊞ u)) ⊞ (b ⊞ b) ⊞ ∼((v ⊞ v) ⊠ y)

def Alin (b u v : F) : Coord F := fun x y=>
    (u ⊠ u ⊠ u ⊞ ∼(b ⊞ b)) ⊞ ∼((u ⊠ u ⊞ u ⊠ u ⊞ u ⊠ u) ⊠ x) ⊞ (v ⊞ v) ⊠ y

def By (b u v : F) : Coord F := fun x y=>
    (y ⊞ ∼v) ⊠ Alin K b u v x y ⊞ ∼(v ⊠ (Zlin K u x y ⊠ (Zlin K u x y ⊠ Zlin K u x y)))

theorem zForm (b u : F) : Realizes K b 2 (Zlin K u) :=
  addingForm K (xForm K b) (paddedConstant K (∼u) b _)

theorem aForm (b u v : F) : Realizes K b 4 (Ax K b u v) :=
  addingForm K (addingForm K (constLeft K u (productForm K (xForm K b)
    (addingForm K (xForm K b) (paddedConstant K u b 2)))) (paddedConstant K (b ⊞ b) b 4))
    (minusForm K (constLeft K _ (largerForm K (yForm K b) (by decide : 3≤4))))

theorem linForm (b u v : F) : Realizes K b 3 (Alin K b u v) :=
  addingForm K (addingForm K (paddedConstant K _ b 3)
    (minusForm K (constLeft K _ (largerForm K (xForm K b) (by decide : 2≤3)))))
    (constLeft K _ (yForm K b))

theorem bForm (b u v : F) : Realizes K b 6 (By K b u v) := by
  have z:=zForm K b u
  exact addingForm K (productForm K (addingForm K (yForm K b) (paddedConstant K (∼v) b 3))
    (linForm K b u v)) (minusForm K (constLeft K v (productForm K z (productForm K z z))))

def power (a : F) : Nat → F
  | 0 => 𝟙
  | d+1 => power a d ⊠ a

theorem powerTogether (x : F) (i j : Nat) :
    power K x (i+j)=power K x i ⊠ power K x j := by
  induction j with
  | zero => exact (K.mo _).symm
  | succ j ih =>
    rw [← Nat.add_assoc,power,ih,power,K.ma]

theorem powerLive {x : F} (a0 : x≠𝟘) (n : Nat) : power K x n≠𝟘 := by
  induction n with
  | zero => exact K.unit
  | succ n ih => exact prodNZ K ih a0

theorem powerForm (b u : F) (d : Nat) :
    Realizes K b (2*d) (fun x y=>power K (Zlin K u x y) d) := by
  induction d with
  | zero => exact constForm K b _
  | succ d ih =>
    rw [Nat.mul_succ]
    exact productForm K ih (zForm K b u)

def Moves (b u v x y s t : F) :=
  Ax K b u v x y=power K (Zlin K u x y) 2 ⊠ s ∧
  By K b u v x y=power K (Zlin K u x y) 3 ⊠ t

def Pull (b u v : F) (d : Nat) (U : Coord F) :=
  ∃ P, Bounded K (2*d) P ∧
    ∀ x y s t, y ⊠ y=cubic K b x → Moves K b u v x y s t →
      value K P x y=power K (Zlin K u x y) d ⊠ U s t

variable {a0 a1 : F}

theorem pullSame (p : Pull K b a0 a1 d U) (same : ∀ x y,V x y=U x y) :
    Pull K b a0 a1 d V := by
  obtain ⟨P,w,q⟩:=p
  exact ⟨P,w,fun x y s t z m=>by rw [same,q x y s t z m]⟩

theorem pullConst (b u v c : F) (d : Nat) : Pull K b u v d (fun _ _=>c) := by
  obtain ⟨P,p,h⟩:=constLeft K c (powerForm K b u d)
  exact ⟨P,p,fun x y _ _ z _=>(h _ _ z).trans (K.mc _ _)⟩

theorem pullX (b u v : F) : Pull K b u v 2 (fun x _=>x) := by
  obtain ⟨P,p,h⟩:=aForm K b u v
  exact ⟨P,p,fun x y _ _ z m=>(h x y z).trans m.1⟩

theorem pullY (b u v : F) : Pull K b u v 3 (fun _ y=>y) := by
  obtain ⟨P,p,h⟩:=bForm K b u v
  exact ⟨P,p,fun x y _ _ z m=>(h x y z).trans m.2⟩

theorem pullProduct (p : Pull K b a0 a1 d U) (q : Pull K b a0 a1 e V) :
    Pull K b a0 a1 (d+e) (fun x y=>U x y ⊠ V x y) := by
  obtain ⟨P,p,l⟩:=p
  obtain ⟨Q,q,r⟩:=q
  refine ⟨sectionMul K b P Q,?_,?_⟩
  · rw [Nat.mul_add]
    exact productBound K b p q
  · intro x y s t h c
    dsimp only
    rw [pairValue K _ _ _ _ h,l _ _ _ _ h c,r _ _ _ _ h c,powerTogether]
    rw [K.ma,mulSwap K (U s t),← K.ma]

theorem pullSum (p : Pull K b a0 a1 d U) (q : Pull K b a0 a1 d V) :
    Pull K b a0 a1 d (fun x y=>U x y ⊞ V x y) := by
  obtain ⟨P,p,l⟩:=p
  obtain ⟨Q,q,r⟩:=q
  refine ⟨_,addBound K p q,?_⟩
  intro x y s t h c
  rw [combineValue,l _ _ _ _ h c,r _ _ _ _ h c,K.ld]

theorem enlargePull (p : Pull K b a0 a1 d U) (le : d≤e) : Pull K b a0 a1 e U := by
  obtain ⟨k,q⟩:=Nat.le.dest le
  rw [← q]
  exact pullSame K (pullProduct K p (pullConst K _ _ _ 𝟙 k)) fun x y=>(K.mo _).symm

theorem pullHorner (b u v : F) (p : Poly K d f) :
    Pull K b u v (d+d) (fun x _=>f x) := by
  induction d generalizing f with
  | zero =>
    obtain ⟨a,q⟩:=p
    exact pullSame K (pullConst K _ _ _ a 0) fun x _=>q x
  | succ d ih =>
    obtain ⟨a,c,g,q,h⟩:=p
    have eq : d+1+(d+1)=2+(d+d) := by rw [Nat.succ_add,Nat.add_comm 2];rfl
    rw [eq]
    exact pullSame K (pullSum K (pullConst K _ _ _ c _) (pullProduct K (pullX K _ _ _) (ih ⟨a,q⟩)))
      fun x _=>h x

theorem pullSlot (u v : F) (p : Fits K w s f) (q : Pull K b u v s U) :
    Pull K b u v w (fun x y=>U x y ⊠ f x) := by
  cases p with
  | inl z =>
    apply pullSame K (pullConst K _ _ _ 𝟘 _)
    intro x y
    rw [z,K.mz]
  | inr a =>
    obtain ⟨d,h,r⟩:=a
    exact enlargePull K (pullProduct K q (pullHorner K _ _ _ r)) h

theorem pullSection (b u v : F) (h : Bounded K d P) :
    Pull K b u v d (value K P) := by
  have p:=pullSlot K u v h.1 (pullConst K b u v 𝟙 0)
  have q:=pullSlot K u v h.2 (pullY K b u v)
  apply pullSame K (pullSum K p q)
  intro x y
  dsimp only [value]
  rw [om]

structure Fraction (K : Domain F) (d : Nat) where
  top : Section F
  bot : Section F
  numerator : Bounded K d top
  denominator : Bounded K d bot

def Defined (R : Fraction K d) (x y z : F) :=
  value K R.bot x y≠𝟘 ∧ value K R.top x y=value K R.bot x y ⊠ z

theorem numeratorTest (q m n a b c : F) (hq : q≠𝟘) (hm : m≠𝟘) (hn : n≠𝟘) :
    (q ⊠ (n ⊠ b)) ⊠ m ⊞ ∼((q ⊠ n) ⊠ (m ⊠ a ⊞ c ⊠ m))=𝟘 ↔ b=a ⊞ c := by
  rw [K.mc c m,← K.ld m,← K.ma q n,K.ma (q ⊠ n),K.mc b m]
  have h : q ⊠ n≠𝟘 := prodNZ K hq hn
  constructor
  · intro t
    have s:=acancel K ((K.ac _ _).trans (t.trans (na K _).symm))
    exact mcancel K hm (mcancel K h s)
  · intro s
    rw [s,K.an]

/-- Uniform order for the equality after translating a quotient.
    The number of shifts used to specify the translation does not occur. -/
theorem differenceTest (R : Fraction K d) (b u v c : F) :
    ∃ J, Bounded K (3*d) J ∧
      ∀ x y s t a a', y ⊠ y=cubic K b x → Moves K b u v x y s t → x≠u →
      Defined K R x y a → Defined K R s t a' →
      (value K J x y=𝟘 ↔ a'=a ⊞ c) := by
  obtain ⟨P,p,h⟩:=pullSection K b u v R.numerator
  obtain ⟨Q,q,g⟩:=pullSection K b u v R.denominator
  have forms:=addingForm K (productForm K (fromForm K b p) (fromForm K b R.denominator))
    (minusForm K (productForm K (fromForm K b q)
      (addingForm K (fromForm K b R.numerator) (constLeft K c (fromForm K b R.denominator)))))
  obtain ⟨J,z,f⟩:=forms
  rw [← Nat.succ_mul] at z
  refine ⟨J,z,?_⟩
  intro x y s t a a' h0 m ne w0 w1
  rw [f _ _ h0]
  dsimp only
  rw [h x y s t h0 m,g x y s t h0 m,w0.2,w1.2]
  exact numeratorTest K _ _ _ _ _ _ (powerLive K (diffNZ K ne) d) w0.1 w1.1

theorem headTally (m : Mark) (n : Nat) :
    tally m (n+1)=(if m 0 then 1 else 0)+tally (fun j=>m (j+1)) n := by
  induction n with
  | zero => exact Nat.zero_add _
  | succ n ih =>
    rw [tally.eq_2 m (n+1),ih,tally.eq_2 (fun j=>m (j+1)) n,Nat.add_assoc]

theorem rotateTally (m : Mark) (cyclic : ∀ j,m (j+(N+1))=m j) (s : Nat) :
    tally (fun i=>m (i+s)) (N+1)=tally m (N+1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← ih,headTally (fun i=>m (i+s)) N,tally]
    have a : m (N+(s+1))=m (0+s) := by
      rw [← Nat.add_assoc,Nat.add_comm N s,Nat.add_assoc,cyclic,Nat.zero_add]
    rw [a,Nat.add_comm (if m (0+s) then 1 else 0)]
    apply congrArg (fun q=>q+(if m (0+s) then 1 else 0))
    apply Nat.le_antisymm <;> apply subTally
    · intro i _ h
      rw [← Nat.add_assoc,Nat.add_right_comm i s 1] at h
      exact h
    · intro i _ h
      rw [Nat.add_right_comm i 1 s] at h
      exact h

theorem tallyShift (m : Mark) (cyclic : ∀ j,m (j+(N+1))=m j)
    (small : tally m N≤d) (s : Nat) : tally (fun i=>m (i+s)) N≤d+1 := by
  have top:=rotateTally m cyclic s
  apply Nat.le_trans (Nat.le_add_right _ (if m (N+s) then 1 else 0))
  apply Nat.le_trans (Nat.le_of_eq top)
  rw [tally]
  apply Nat.add_le_add small
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

def eitherMark (f g : Mark) : Mark := fun i=>f i || g i

theorem tallyEither {u v : Nat} (l0 : tally l N≤u) (k0 : tally k N≤v) :
    tally (eitherMark l k) N≤u+v := by
  apply Nat.le_trans _ (Nat.add_le_add l0 k0)
  apply tallyUnion
  intro i _ e
  unfold eitherMark at e
  cases a:l i with
  | true => exact .inl rfl
  | false => rw [a] at e;exact .inr e

theorem eitherOff {i : Nat} (h : eitherMark l k i=false) : l i=false ∧ k i=false := by
  unfold eitherMark at h
  revert h
  cases l i <;> cases k i <;> intro h <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem tallyComplements (m : Mark) (N : Nat) :
    tally m N+tally (fun i=> !(m i)) N=N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [tally.eq_2 m n,tally.eq_2 (fun i=> !(m i)) n,Nat.add_assoc,Nat.add_left_comm _ (tally (fun i=> !(m i)) n),
        ← Nat.add_assoc,ih]
    cases m n <;> rfl

theorem complementLarge {a : Nat} (bound : tally m N≤a) (room : d+a<N) :
    d<tally (fun i=> !(m i)) N := by
  cases Nat.lt_or_ge d (tally (fun i=> !(m i)) N) with
  | inl lt => exact lt
  | inr le =>
    have z:=Nat.add_le_add bound le
    rw [tallyComplements,Nat.add_comm] at z
    exact False.elim (Nat.not_lt_of_ge z room)

/-- The first N positions are distinct affine points. Position N is
    infinite. Later positions repeat with period N+1. Translation by
    any positive number of steps up to N has one pair of parameters.
    Only the explicit coordinate equations are required. -/
structure Cycle (K : Domain F) (b : F) (N : Nat) where
  C : Chart K b N
  affine : Mark
  initial : ∀ i,i<N → affine i=true
  atEnd : affine N=false
  repeats : ∀ i,affine (i+(N+1))=affine i
  xp : ∀ i,C.x (i+(N+1))=C.x i
  yp : ∀ i,C.y (i+(N+1))=C.y i
  u : Nat → F
  v : Nat → F
  step : ∀ i k,i<N → 1≤k → k≤N → affine (i+k)=true → C.x i≠u k →
    Moves K b (u k) (v k) (C.x i) (C.y i) (C.x (i+k)) (C.y (i+k))

structure Evaluated (T : Cycle K b N) (d : Nat) where
  f : Fraction K d
  active : Active K f.bot
  result : Nat → F
  periodic : ∀ i,result (i+(N+1))=result i
  agrees : ∀ i,T.affine i=true → value K f.bot (T.C.x i) (T.C.y i)≠𝟘 →
    Defined K f (T.C.x i) (T.C.y i) (result i)

variable {T : Cycle K b N} (R : Evaluated K T d)

section
variable [DecidableEq F]

def missing : Mark := fun i=>if T.affine i then
  (if value K R.f.bot (T.C.x i) (T.C.y i)=𝟘 then true else false) else true

theorem canRead {i : Nat} (ok : missing K R i=false) :
    T.affine i=true ∧ Defined K R.f (T.C.x i) (T.C.y i) (R.result i) := by
  unfold missing at ok
  split at ok
  · next live =>
    refine ⟨live,R.agrees _ live ?_⟩
    intro z
    rw [ite_eq_left z] at ok
    contradiction
  · contradiction

theorem fewPoles : tally (missing K R) N≤d := by
  apply curveBezout K T.C R.active R.f.denominator
  intro i hi e
  unfold missing at e
  rw [ite_eq_left (T.initial _ hi)] at e
  split at e
  · assumption
  · contradiction

theorem rotatedPoles (s : Nat) : tally (fun i=>missing K R (i+s)) N≤d+1 :=
  tallyShift _ (fun i=>by unfold missing;rw [T.repeats,T.xp,T.yp]) (fewPoles K R) s

def vertical (T : Cycle K b N) (s : Nat) := inside T.C.x (T.u s) (fun _=>true)

theorem verticalSmall (T : Cycle K b N) (s : Nat) :
    tally (vertical K T s) N≤2 := verticalCount K T.C _ _

theorem verticalShift (T : Cycle K b N) (k s : Nat) :
    tally (fun i=>vertical K T k (i+s)) N≤3 :=
  tallyShift _ (fun i=>by unfold vertical inside;rw [T.xp]) (verticalSmall K T k) s

theorem safeX {i s : Nat} (ok : vertical K T s i=false) : T.C.x i≠T.u s := by
  intro e
  unfold vertical inside at ok
  rw [ite_eq_left e] at ok
  contradiction

end

structure RegularAt (i s : Nat) : Prop where
  below : i<N
  target : T.affine (i+s)=true
  distinctX : T.C.x i≠T.u s
  sourceValue : Defined K R.f (T.C.x i) (T.C.y i) (R.result i)
  targetValue : Defined K R.f (T.C.x (i+s)) (T.C.y (i+s)) (R.result (i+s))

def Increment (s : Nat) (c : F) :=
  ∀ i,RegularAt K R i s → R.result (i+s)=R.result i ⊞ c

def repeated (c : F) : Nat → F
  | 0 => 𝟘
  | k+1 => repeated c k ⊞ c

theorem enoughCycle {d N : Nat} (room : 6*d+9<N) :
    3*d+(d+(d+1)+(d+1)+(2+(3+2)))<N := by
  have z : 6*d=3*d+3*d := by
    change (3+3)*d=_
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm d]
  rw [z,Nat.succ_mul 2,Nat.two_mul] at room
  have g (w : Nat) : w+(d+(d+1)+(d+1)+(2+(3+2)))=w+(d+d+d)+9 := by
    rw [← Nat.add_assoc d d 1,Nat.add_assoc (d+d),Nat.add_comm 1 (d+1),
        Nat.add_assoc d 1 1,← Nat.add_assoc (d+d) d,Nat.add_assoc (d+d+d),
        ← Nat.add_assoc w]
  rw [g,Nat.succ_mul 2,Nat.two_mul]
  exact room

section
variable [DecidableEq F]

def obstruction (k : Nat) :=
  eitherMark (eitherMark (eitherMark (missing K R) (fun i=>missing K R (i+1)))
    (fun i=>missing K R (i+(k+1)))) (eitherMark (vertical K T 1)
      (eitherMark (fun i=>vertical K T k (i+1)) (vertical K T (k+1))))

theorem overlapRoom (room : 6*d+9<N) (k : Nat) :
    3*d<tally (fun i=> !(obstruction K R k i)) N :=
  complementLarge (tallyEither
    (tallyEither (tallyEither (fewPoles K R) (rotatedPoles K R 1)) (rotatedPoles K R (k+1)))
    (tallyEither (verticalSmall K T 1) (tallyEither (verticalShift K T k 1) (verticalSmall K T (k+1)))))
    (enoughCycle room)

theorem tripleRegular {i k : Nat} (hi : i<N) (e : (!obstruction K R k i)=true) :
    RegularAt K R i 1 ∧ RegularAt K R (i+1) k ∧ RegularAt K R i (k+1) := by
  have off : obstruction K R k i=false := by
    cases q:obstruction K R k i with
    | false => rfl
    | true => rw [q] at e; contradiction
  obtain ⟨miss,bad⟩:=eitherOff off
  obtain ⟨pair,u⟩:=eitherOff miss
  obtain ⟨a,b⟩:=eitherOff pair
  obtain ⟨x,y⟩:=eitherOff bad
  obtain ⟨v,w0⟩:=eitherOff y
  have first:=canRead K R a
  have next:=canRead K R b
  have last:=canRead K R u
  have nextIndex : i+1<N := by
    cases Nat.lt_or_eq_of_le hi with
    | inl t => exact t
    | inr eq =>
      have z:=next.1
      change i+1=N at eq
      rw [eq,T.atEnd] at z
      contradiction
  have both : i+(k+1)=i+1+k := by rw [← Nat.add_assoc,Nat.add_right_comm]
  refine ⟨⟨hi,next.1,safeX K x,first.2,next.2⟩,?_,
    ⟨hi,last.1,safeX K w0,first.2,last.2⟩⟩
  rw [both] at last
  exact ⟨nextIndex,last.1,safeX K v,next.2,last.2⟩

theorem forceIncrement {s : Nat} {c : F} (pos : 1≤s) (le : s≤N)
    (big : 3*d<tally m N)
    (local0 : ∀ i,i<N → m i=true → RegularAt K R i s ∧ R.result (i+s)=R.result i ⊞ c) :
    Increment K R s c := by
  obtain ⟨J,w,test⟩:=differenceTest K R.f b (T.u s) (T.v s) c
  have link (i : Nat) (reg : RegularAt K R i s) :
      value K J (T.C.x i) (T.C.y i)=𝟘 ↔ R.result (i+s)=R.result i ⊞ c :=
    test _ _ _ _ _ _ (T.C.curve _ reg.below)
      (T.step i s reg.below pos le reg.target reg.distinctX)
      reg.distinctX reg.sourceValue reg.targetValue
  intro i reg
  apply (link i reg).mp
  cases decEq (value K J (T.C.x i) (T.C.y i)) 𝟘 with
  | isTrue eq => exact eq
  | isFalse ne =>
    have all : VanishesOn K T.C J m := by
      intro j hj e
      have h:=local0 j hj e
      exact (link j h.1).mpr h.2
    exact False.elim (Nat.not_lt_of_ge (curveBezout K T.C (nonzeroSection K ne) w all) big)

theorem joinIncrement {k : Nat} {c u : F} (first : Increment K R 1 c)
    (step : Increment K R k u) {i : Nat} (hi : i<N) (e : (!obstruction K R k i)=true) :
    RegularAt K R i (k+1) ∧ R.result (i+(k+1))=R.result i ⊞ (u ⊞ c) := by
  obtain ⟨a,b0,z⟩:=tripleRegular K R hi e
  refine ⟨z,?_⟩
  rw [← Nat.add_assoc,Nat.add_right_comm i k 1,step _ b0,first _ a,K.aa,K.ac c u]

theorem incrementChain {c : F} (room : 6*d+9<N) (law : Increment K R 1 c)
    (k : Nat) (lo : 1≤k) (hi : k≤N) : Increment K R k (repeated K c k) := by
  induction lo with
  | refl =>
    change Increment K R 1 (𝟘 ⊞ c)
    rw [za]
    exact law
  | @step k hk ih =>
    apply forceIncrement K R (Nat.le_trans hk (Nat.le_succ _)) hi (overlapRoom K R room k)
    exact fun _ a e=>joinIncrement K R law (ih (Nat.le_trans (Nat.le_succ _) hi)) a e

theorem incrementPeriod {c : F} (room : 6*d+9<N) (law : Increment K R 1 c) :
    repeated K c (N+1)=𝟘 := by
  have hN : 1≤N := Nat.le_trans (Nat.zero_lt_succ _) room
  have k:=incrementChain K R room law N hN (Nat.le_refl _)
  have many:=overlapRoom K R room N
  cases tallyWitness (fun i=> !(obstruction K R N i)) N with
  | inl empty =>
    rw [emptyTally empty] at many
    exact False.elim (Nat.not_succ_le_zero _ many)
  | inr yes =>
    obtain ⟨i,hi,h⟩:=yes
    have a:=(joinIncrement K R law k hi h).2
    rw [R.periodic] at a
    exact acancel K (a.symm.trans (K.az _).symm)

/-- A bounded pole quotient cannot have too many exact differences by
    a step incompatible with the period, even with arbitrary poles. -/
theorem periodicDifferenceBound {c : F} (room : 6*d+9<N)
    (incompatible : repeated K c (N+1)≠𝟘)
    (hits : ∀ i,i<N → m i=true → RegularAt K R i 1 ∧ R.result (i+1)=R.result i ⊞ c) :
    tally m N≤3*d := by
  cases Nat.lt_or_ge (3*d) (tally m N) with
  | inr le => exact le
  | inl gt =>
    have hN : 1≤N := Nat.le_trans (Nat.zero_lt_succ _) room
    exact False.elim (incompatible (incrementPeriod K R room
      (forceIncrement K R (Nat.le_refl _) hN gt hits)))

end

structure Division where
  inv : F → F
  left : ∀ a,a≠𝟘 → a ⊠ inv a=𝟙

def asValue (D : Division K) (P : Fraction K d) (x y : F) :=
  D.inv (value K P.bot x y) ⊠ value K P.top x y

theorem valueDefined (D : Division K) (P : Fraction K d) (x y : F)
    (nz : value K P.bot x y≠𝟘) : Defined K P x y (asValue K D P x y) := by
  refine ⟨nz,?_⟩
  rw [asValue,← K.ma,D.left _ nz,om]

def onCycle (D : Division K) (T : Cycle K b N) (P : Fraction K d)
    (live : Active K P.bot) : Evaluated K T d where
  f:=P
  active:=live
  result:=fun i=>asValue K D P (T.C.x i) (T.C.y i)
  periodic:=fun i=>by rw [T.xp,T.yp]
  agrees:=fun _ _ nz=>valueDefined K D P _ _ nz

variable {M L H : Nat}

/- A separate input chart need not be contained in the auxiliary cycle.
   A failure anywhere on the cycle certifies that the test is nonzero. -/
theorem offCycleBound [DecidableEq F] (D : Division K) (P : Fraction K d)
    (C : Chart K b M) (T : Cycle K b N) (c : F)
    (room : 6*d+9<N) (incompatible : repeated K c (N+1)≠𝟘)
    (hits : ∀ i,i<M → m i=true →
      ∃ x y w,Moves K b (T.u 1) (T.v 1) (C.x i) (C.y i) x y ∧ C.x i≠T.u 1 ∧
        Defined K P (C.x i) (C.y i) w ∧ Defined K P x y (w ⊞ c)) :
    tally m M≤3*d := by
  obtain ⟨J,degree,iff0⟩:=differenceTest K P b (T.u 1) (T.v 1) c
  have van : VanishesOn K C J m := by
    intro i h e
    obtain ⟨_,_,_,move,dx,f,g⟩:=hits i h e
    exact (iff0 _ _ _ _ _ _ (C.curve i h) move dx f g).mpr rfl
  cases Nat.lt_or_ge (3*d) (tally m M) with
  | inr ok => exact ok
  | inl high =>
    have present : Active K P.bot := by
      cases tallyWitness m M with
      | inl no => rw [emptyTally no] at high;nomatch high
      | inr y =>
        obtain ⟨i,hi,e⟩:=y
        obtain ⟨_,_,_,_,_,w,_⟩:=hits i hi e
        exact nonzeroSection K w.1
    let V:=onCycle K D T P present
    apply False.elim
    apply incompatible
    apply incrementPeriod K V room
    intro i reg
    have ok : 1≤N:=Nat.le_trans (Nat.zero_lt_succ _) room
    apply (iff0 _ _ _ _ _ _ (T.C.curve i reg.below)
      (T.step i 1 reg.below (Nat.le_refl _) ok reg.target reg.distinctX)
      reg.distinctX reg.sourceValue reg.targetValue).mp
    cases decEq (value K J (T.C.x i) (T.C.y i)) 𝟘 with
    | isTrue z => exact z
    | isFalse z =>
      exact False.elim (Nat.not_lt_of_ge (curveBezout K C (nonzeroSection K z) degree van) high)

def intersection (m l : Mark) : Mark := fun i=>m i && l i

theorem bothLive {i : Nat} (eq : intersection m l i=true) : m i=true ∧ l i=true := by
  unfold intersection at eq
  revert eq
  cases m i <;> cases l i <;> intro h <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem twoTallies (m l : Mark) (n : Nat) :
    tally m n+tally l n=tally (eitherMark m l) n+tally (intersection m l) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have switch (x y a b : Nat) : x+y+(a+b)=x+a+(y+b) := by
      rw [Nat.add_assoc,Nat.add_left_comm y a,← Nat.add_assoc]
    rw [tally.eq_2 m,tally.eq_2 l,tally.eq_2 (eitherMark m l),
        tally.eq_2 (intersection m l),switch,switch (tally (eitherMark m l) n),ih]
    unfold eitherMark intersection
    cases m n <;> cases l n <;> rfl

def unionRows (rows : Nat → Mark) : Nat → Mark
  | 0 => fun _=>false
  | k+1 => eitherMark (unionRows rows k) (rows k)

def incidence (rows : Nat → Mark) (M : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => incidence rows M k + tally (rows k) M

def pairCount : Nat → Nat
  | 0 => 0
  | k+1 => pairCount k+k

theorem joinPast (rows : Nat → Mark) (right : Mark) {j cap : Nat}
    (bound : ∀ i,i<j → tally (intersection (rows i) right) M≤cap) :
    tally (intersection (unionRows rows j) right) M≤j*cap := by
  induction j with
  | zero =>
    have z : ∀ i,i<M → intersection (unionRows rows 0) right i≠true := fun i _ e=>nomatch e
    rw [emptyTally z]
    exact Nat.zero_le _
  | succ j ih =>
    rw [Nat.succ_mul]
    apply Nat.le_trans _ (Nat.add_le_add (ih (fun i hi=>bound i (Nat.lt_trans hi (Nat.lt_succ_self _))))
      (bound j (Nat.lt_succ_self _)))
    apply tallyUnion
    intro i _ e
    unfold intersection at *
    rw [unionRows,eitherMark] at e
    revert e
    cases unionRows rows j i <;> cases rows j i <;> cases right i <;> intro a <;>
      first | exact Or.inl rfl | exact Or.inr rfl | contradiction

theorem incidenceCap (rows : Nat → Mark) {B cap : Nat}
    (bound : ∀ i j,i<j → j<B → tally (intersection (rows i) (rows j)) M≤cap) :
    incidence rows M B≤tally (unionRows rows B) M+pairCount B*cap := by
  induction B with
  | zero => exact Nat.zero_le _
  | succ B ih =>
    have t:=joinPast rows (rows B) (j:=B)
      (fun i hi=>bound i B hi (Nat.lt_succ_self _))
    rw [incidence]
    apply Nat.le_trans (Nat.add_le_add_right
      (ih (fun i j hi hj=>bound i j hi (Nat.lt_trans hj (Nat.lt_succ_self _)))) _)
    rw [Nat.add_right_comm (tally _ _),twoTallies,unionRows,pairCount]
    rw [Nat.mul_comm (pairCount B+B) cap,Nat.mul_add,Nat.mul_comm cap (pairCount B),Nat.mul_comm cap B,
        Nat.add_comm (pairCount B*cap) (B*cap),← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add_left t _) _

theorem absoluteCap (m : Mark) (n : Nat) : tally m n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tally]
    apply Nat.add_le_add ih
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

def column (m : Mark) (M j i : Nat) := m (j*M+i)

theorem afterPrefix (m : Mark) (a b : Nat) :
    tally m (a+b)=tally m a+tally (fun i=>m (a+i)) b := by
  induction b with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,tally.eq_2 m (a+j),ih,tally.eq_2 (fun i=>m (a+i)) j,Nat.add_assoc]

theorem blockMass (m : Mark) (B M : Nat) :
    tally m (B*M)=incidence (column m M) M B := by
  induction B with
  | zero => rw [Nat.zero_mul];rfl
  | succ j ih => rw [Nat.succ_mul,afterPrefix,ih];rfl

theorem blockIndex {i j B M : Nat} (small : i<M) (col : j<B) : j*M+i<B*M := by
  have bound:=Nat.mul_le_mul_right M (show j+1≤B from col)
  rw [Nat.succ_mul] at bound
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left small _) bound

structure Layout (K : Domain F) (b : F) (M B d : Nat) where
  samples : Nat → Chart K b M
  label : Nat → F
  boundedStep : ∀ j l,j<l → l<B →
    ∃ N,6*d+9<N ∧ ∃ T : Cycle K b N, ∃ c,
      repeated K c (N+1)≠K.zero ∧ ∀ i,i<M →
        label (l*M+i)=K.add (label (j*M+i)) c ∧
        ((samples j).x i≠T.u 1 → Moves K b (T.u 1) (T.v 1)
         ((samples j).x i) ((samples j).y i) ((samples l).x i) ((samples l).y i))

variable {B : Nat} (G : Layout K b M B d)

def Correct (P : Fraction K d) (q : Nat) :=
  ∀ j i,j<B → i<M → j*M+i=q →
    Defined K P ((G.samples j).x i) ((G.samples j).y i) (G.label q)

theorem pairLimit [DecidableEq F] (D : Division K) (P : Fraction K d)
    (fits : ∀ i,i<B*M → m i=true → Correct K G P i)
    (j l : Nat) (jl : j<l) (lt : l<B) :
    tally (intersection (column m M j) (column m M l)) M≤3*d+2 := by
  obtain ⟨N,room,T,c,bad,point⟩:=G.boundedStep j l jl lt
  let C:=G.samples j
  let hits:=intersection (column m M j) (column m M l)
  apply Nat.le_trans (splitTally C.x (T.u 1) hits M)
  refine Nat.add_le_add (offCycleBound K D P C T c room bad ?_) (verticalCount K C _ hits)
  intro i hi e
  obtain ⟨ok,ne⟩:=outsideLaw e
  obtain ⟨l1,l2⟩:=bothLive ok
  have jt:=Nat.lt_trans jl lt
  have v:=fits _ (blockIndex hi lt) l2 l i lt hi rfl
  rw [(point i hi).1] at v
  exact ⟨_,_,_,(point i hi).2 ne,ne,fits _ (blockIndex hi jt) l1 j i jt hi rfl,v⟩

theorem packedLabelCapacity [DecidableEq F] (D : Division K) (P : Fraction K d)
    (fits : ∀ i,i<B*M → m i=true → Correct K G P i) :
    tally m (B*M) ≤ M+pairCount B*(3*d+2) := by
  rw [blockMass]
  exact Nat.le_trans (incidenceCap _ (pairLimit K G D P fits))
    (Nat.add_le_add_right (absoluteCap _ _) _)

theorem adaptiveQuotient [DecidableEq F] (D : Division K) (output : Nat → Fraction K d)
    (prog : Machine K b (B*M)) (constants : Nat → F)
    (good : ∀ i,i<B*M → m i=true →
      let r:=outcome K constants prog i
      Correct K G (output r.guess) i ∧ r.gates≤L ∧ r.heavy≤H) :
    tally m (B*M)≤L*(3*L*2^H)+(M+pairCount B*(3*d+2)) := by
  apply adaptiveWithLeaves K (fun j=>Correct K G (output j))
    (fun j _=>packedLabelCapacity K G D (output j)) prog (starting K constants)
  intro i hi e
  have g:=good i hi e
  have t:=growth K (starting K constants) i prog
  dsimp only at t g
  rw [Nat.zero_add (3*_)] at t
  exact ⟨g.1,g.2.1,Nat.le_trans t (Nat.mul_le_mul (Nat.mul_le_mul_left _ g.2.1)
    (Nat.pow_le_pow_right (by decide) g.2.2))⟩

/- Signed tangents and the first order common root rule. -/
theorem rotateSum (u v w : F) : v ⊞ w ⊞ u=u ⊞ v ⊞ w := by
  rw [K.ac _ u,K.aa]

theorem pairGradient {l c u v z : F}
    (u0 : sq K (lineY K l c u)=cubic K b u)
    (v0 : sq K (lineY K l c v)=cubic K b v)
    (sum : u ⊞ v ⊞ z=sq K l) :
    partialZ K b u v z= ∼(four K (lineY K l c u ⊠ lineY K l c v)) := by
  change two K (difference K b u v z)=_
  rw [chordDifference K u0 v0 sum,twoNeg]
  rfl

theorem semaevGradient {l c u v z : F}
    (u0 : sq K (lineY K l c u)=cubic K b u)
    (v0 : sq K (lineY K l c v)=cubic K b v)
    (z0 : sq K (lineY K l c z)=cubic K b z)
    (uv : u≠v) (uz : u≠z) (vz : v≠z) :
    let p:=lineY K l c u
    let q:=lineY K l c v
    let r:=lineY K l c z
    semaev K b u v z=𝟘 ∧
    partialZ K b v z u= ∼(four K (q ⊠ r)) ∧
    partialZ K b z u v= ∼(four K (r ⊠ p)) ∧
    partialZ K b u v z= ∼(four K (p ⊠ q)) := by
  have a:=vietaFromCurve K u0 v0 z0 uv uz vz
  have e:=(rotateSum K _ _ _).trans a
  exact ⟨chordZero K u0 v0 a uv,pairGradient K v0 z0 e,
     pairGradient K z0 u0 ((rotateSum K _ _ _).trans e),pairGradient K u0 v0 a⟩

theorem multiplyTwo (a : F) : two K a = two K 𝟙 ⊠ a := by
  rw [two,two,rd,om]
theorem multiplyFour (a : F) : four K a=(two K 𝟙 ⊠ two K 𝟙) ⊠ a := by
  rw [four,multiplyTwo,multiplyTwo K a,K.ma]

def gradScale (p q r : F) := ∼(four K (q ⊠ r)) ⊠ two K p

theorem sameGradient (p q r : F) :
    gradScale K p q r=gradScale K q r p := by
  unfold gradScale
  rw [multiplyFour,multiplyFour,multiplyTwo K p,multiplyTwo K q,nm,nm]
  simp only [K.ma,mulSwap,K.mc,-eq_self]
  rfl

theorem gradientNonzero {p q r : F} (twoNZ : two K 𝟙≠𝟘)
    (hp : p≠𝟘) (hq : q≠𝟘) (hr : r≠𝟘) : gradScale K p q r≠𝟘 := by
  rw [gradScale,multiplyFour,multiplyTwo K p]
  exact prodNZ K (negNZ K (prodNZ K (prodNZ K twoNZ twoNZ) (prodNZ K hq hr)))
    (prodNZ K twoNZ hp)

def differential (b u v z du dv dz : F) :=
  partialZ K b v z u ⊠ du ⊞ partialZ K b z u v ⊠ dv ⊞ partialZ K b u v z ⊠ dz

theorem addTags {l c u v z : F}
    (u0 : sq K (lineY K l c u)=cubic K b u)
    (v0 : sq K (lineY K l c v)=cubic K b v)
    (z0 : sq K (lineY K l c z)=cubic K b z)
    (uv : u≠v) (uz : u≠z) (vz : v≠z)
    (twoNZ : two K 𝟙≠𝟘) (hp : lineY K l c u≠𝟘) (hq : lineY K l c v≠𝟘)
    (hr : lineY K l c z≠𝟘) (a0 a1 total : F) :
    let p:=lineY K l c u
    let q:=lineY K l c v
    let r:=lineY K l c z
    differential K b u v z (two K p ⊠ a0) (two K q ⊠ a1) (two K r ⊠ ∼total) = 𝟘 ↔
       a0 ⊞ a1=total := by
  obtain ⟨_,i1,i2,i3⟩:=semaevGradient K u0 v0 z0 uv uz vz
  let p:=lineY K l c u
  let q:=lineY K l c v
  let r:=lineY K l c z
  dsimp only
  rw [differential,i1,i2,i3,← K.ma _ _ a0,← K.ma _ _ a1,← K.ma _ _ (∼total)]
  change gradScale K p q r ⊠ a0 ⊞ gradScale K q r p ⊠ a1 ⊞ gradScale K r p q ⊠ ∼total=𝟘 ↔ _
  rw [sameGradient K p q r,sameGradient K q r p,← K.ld,← K.ld]
  constructor
  · intro eq
    exact (diffZero K).mp (K.regular _ _ (gradientNonzero K twoNZ hr hp hq) eq)
  · intro eq
    rw [eq,K.an,K.mz]

structure Jet (F : Type) where
  base : F
  input : F
  label : F

def multiplyJet (P Q : Jet F) : Jet F :=
  ⟨P.base ⊠ Q.base,P.input ⊠ Q.base ⊞ P.base ⊠ Q.input,
   P.label ⊠ Q.base ⊞ P.base ⊠ Q.label⟩

def Decodes (J : Jet F) (c : F) :=
  J.base=𝟘 ∧ J.input≠𝟘 ∧ J.label ⊞ J.input ⊠ c=𝟘

theorem uniqueTag {J : Jet F} {c a : F} (h : Decodes K J c) (e : Decodes K J a) : c=a :=
  mcancel K h.2.1 (acancel K (h.2.2.trans e.2.2.symm))

theorem tagUnaffected {J : Jet F} {c : F} (h : Decodes K J c)
    (f : Jet F) (live : f.base≠𝟘) : Decodes K (multiplyJet K J f) c := by
  unfold Decodes
  dsimp only [multiplyJet]
  rw [h.1,zm,zm,zm,K.az,K.az]
  refine ⟨rfl,prodNZ K h.2.1 live,?_⟩
  rw [K.ma,K.mc f.base c,← K.ma,← rd,h.2.2,zm]

theorem repeatedJet {J Q : Jet F} (e : J.base=𝟘) (h : Q.base=𝟘) :
    (multiplyJet K J Q).input=𝟘 ∧ (multiplyJet K J Q).label=𝟘 := by
  dsimp only [multiplyJet]
  rw [e,h,K.mz,K.mz,zm,zm,K.az]
  exact ⟨rfl,rfl⟩

def cofactorIdentity (Hder Htag Gy Gtag Gq c : F) :=
  sub K (Gy ⊠ Htag) (Gtag ⊠ Hder)=Gq ⊠ Hder ⊠ c

/-- Eliminate the motion v of the single common root. No division of a
    higher order term is required. -/
theorem commonRootTag (Hder Htag Gy Gtag Gq c v : F)
    (first : Htag ⊞ Hder ⊠ v=𝟘)
    (second : Gtag ⊞ Gy ⊠ v ⊞ Gq ⊠ c=𝟘) :
    cofactorIdentity K Hder Htag Gy Gtag Gq c := by
  have eq : Gy ⊠ Htag=Gtag ⊠ Hder ⊞ Gq ⊠ Hder ⊠ c := by
    have p:=congrArg (K.mul Gy) first
    have q:=congrArg (K.mul Hder) second
    rw [K.ld,K.mz,mulSwap K Gy Hder] at p
    rw [K.ld,K.ld,K.mz,K.aa,K.ac (Hder ⊠ (Gy ⊠ v)),← K.aa] at q
    have tmp:=acancel K ((K.ac _ _).trans (p.trans (q.symm.trans (K.ac _ _))))
    rw [K.mc Hder Gtag,← K.ma,K.mc Hder Gq] at tmp
    exact tmp
  rw [cofactorIdentity,sub,eq,K.ac (Gtag ⊠ Hder),K.aa,K.an,K.az]

theorem commonRootUnique {Hd Ht Gy Gt Gq c k : F} (dh : Hd≠𝟘) (dq : Gq≠𝟘)
    (p : cofactorIdentity K Hd Ht Gy Gt Gq c) (q : cofactorIdentity K Hd Ht Gy Gt Gq k) :
    c=k := mcancel K (prodNZ K dq dh) (p.symm.trans q)

/- Division polynomial towers. -/
def cube (x : F) := (x ⊠ x) ⊠ x
def fourth (x : F) := x ⊠ cube K x
def eight (x : F) := two K (four K x)
def nStep (b p q : F) := p ⊠ (cube K p ⊞ (∼(eight K b)) ⊠ cube K q)
def dStep (b p q : F) := four K q ⊠ (cube K p ⊞ b ⊠ cube K q)

def tower (b : F) : Nat → F → F × F
  | 0,x => (x,𝟙)
  | k+1,x =>
    let z:=tower b k x
    (nStep K b z.1 z.2,dStep K b z.1 z.2)

def denomIndex : Nat → Nat
  | 0 => 0
  | n+1 => denomIndex n + 3*(denomIndex n+1)

def topCoeff : Nat → F
  | 0 => 𝟙
  | n+1 => four K (topCoeff n)

theorem denomSize (n : Nat) : denomIndex n+1=4^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [denomIndex,Nat.add_right_comm,ih,Nat.pow_succ,Nat.mul_comm (4^n),
        Nat.succ_mul 3,Nat.add_comm]

theorem cubeLeading (h : Lead K d f a) :
    Lead K (3*d) (fun x=>cube K (f x)) (cube K a) := by
  rw [Nat.succ_mul 2,Nat.two_mul]
  exact prodLead K (prodLead K h h) h

theorem stepLeading (h : Lead K (d+1) f 𝟙) (l : Lead K d g a) (c : F) :
    Lead K (3*(d+1)) (fun x=>cube K (f x) ⊞ c ⊠ cube K (g x)) 𝟙 := by
  have u:=cubeLeading K h
  have v : cube K 𝟙=𝟙 := by rw [cube,K.mo,K.mo]
  rw [v] at u
  exact keepLead K u ⟨_,scaleLead K (cubeLeading K l) c⟩
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by decide))

theorem fourLead (h : Lead K d f a) :
    Lead K d (fun x=>four K (f x)) (four K a) :=
  sumLead K (sumLead K h h) (sumLead K h h)

theorem towerHead (b : F) (n : Nat) :
    Lead K (denomIndex n+1) (fun x=>(tower K b n x).1) 𝟙 ∧
    Lead K (denomIndex n) (fun x=>(tower K b n x).2) (topCoeff K n) := by
  induction n with
  | zero => exact ⟨idLead K,fun _=>rfl⟩
  | succ n ih =>
    have p:=prodLead K ih.1 (stepLeading K ih.1 ih.2 (∼(eight K b)))
    have q:=prodLead K (fourLead K ih.2) (stepLeading K ih.1 ih.2 b)
    rw [K.mo,Nat.add_right_comm (denomIndex n) 1] at p
    rw [K.mo] at q
    exact ⟨p,q⟩

theorem fourNZ (ok : two K 𝟙≠𝟘) {u : F} (h : u≠𝟘) : four K u≠𝟘 := by
  rw [multiplyFour]
  exact prodNZ K (prodNZ K ok ok) h

theorem towerNonzero (ok : two K 𝟙≠𝟘) (n : Nat) : topCoeff K n≠𝟘 := by
  induction n with
  | zero => exact K.unit
  | succ n ih => exact fourNZ K ok ih

theorem doublingDegrees (ok : two K 𝟙≠𝟘) (b : F) (n : Nat) :
    Exact K (4^n) (fun x=>(tower K b n x).1) ∧
    ∃ d,d+1=4^n ∧ Exact K d (fun x=>(tower K b n x).2) := by
  obtain ⟨p,q⟩:=towerHead K b n
  exact ⟨⟨𝟙,K.unit,by rw [← denomSize];exact p⟩,denomIndex n,denomSize n,_,
    towerNonzero K ok n,q⟩

theorem cubeNZ {x : F} (h : x≠𝟘) : cube K x≠𝟘 := prodNZ K (prodNZ K h h) h

theorem cubeAtZero : cube K 𝟘=𝟘 := K.mz _

theorem preserveCoprime [DecidableEq F] (ok : two K 𝟙≠𝟘)
    (bn : b≠𝟘) (good : ∼(eight K b)≠b)
    (p q : F) (free : p=𝟘 → q=𝟘 → False)
    (left : nStep K b p q=𝟘) (right : dStep K b p q=𝟘) : False := by
  unfold nStep at left
  unfold dStep at right
  cases decEq q 𝟘 with
  | isTrue h =>
    rw [h,cubeAtZero,K.mz,K.az] at left
    have hp : p≠𝟘:=fun t=>free t h
    exact prodNZ K hp (cubeNZ K hp) left
  | isFalse h =>
    have qr:=K.regular _ _ (fourNZ K ok h) right
    have hp : p≠𝟘 := by
      intro z
      rw [z,cubeAtZero,za] at qr
      exact prodNZ K bn (cubeNZ K h) qr
    have eq:=acancel K ((K.regular _ _ hp left).trans qr.symm)
    rw [K.mc _ (cube K q),K.mc b (cube K q)] at eq
    exact good (mcancel K (cubeNZ K h) eq)

theorem towerBaseFree [DecidableEq F] (ok : two K 𝟙≠𝟘)
    (bn : b≠𝟘) (good : ∼(eight K b)≠b) (n : Nat) (x : F) :
    (tower K b n x).1=𝟘 → (tower K b n x).2=𝟘 → False := by
  induction n with
  | zero => exact fun _ h=>K.unit h
  | succ n ih => exact preserveCoprime K ok bn good _ _ ih

theorem cubeTimes (x y : F) : cube K (x ⊠ y)=cube K x ⊠ cube K y := by
  rw [cube,timesCross K x y x y,timesCross K (x ⊠ x) (y ⊠ y) x y]
  rfl

theorem fourthTimes (x y : F) : fourth K (x ⊠ y)=fourth K x ⊠ fourth K y := by
  rw [fourth,cubeTimes,timesCross]
  rfl

theorem fourthSquare (x : F) : sq K (fourth K x)=fourth K (sq K x) :=
  (fourthTimes K x x).symm

theorem factorCubicScale (q x c : F) :
    cube K (q ⊠ x) ⊞ c ⊠ cube K q=cube K q ⊠ (cube K x ⊞ c) := by
  rw [K.ld,cubeTimes,K.mc c (cube K q)]

theorem homogeneousNumerator (b q x : F) :
    nStep K b (q ⊠ x) q=fourth K q ⊠ (x ⊠ (cube K x ⊞ ∼(eight K b))) := by
  rw [nStep,factorCubicScale,timesCross];rfl

theorem homogeneousDenominator (b q x : F) :
    dStep K b (q ⊠ x) q=fourth K q ⊠ four K (cubic K b x) := by
  rw [dStep,factorCubicScale,multiplyFour,multiplyFour,K.ma (two K 𝟙 ⊠ two K 𝟙),
     ← K.ma q (cube K q),mulSwap K (two K 𝟙 ⊠ two K 𝟙)]
  rfl

theorem doubledSquare (x : F) : sq K (two K x)=four K (sq K x) := by
  rw [sq,two,rd,K.ld]
  rfl

def psi (Y : Nat → F) : Nat → F
  | 0 => 𝟙
  | n+1 => two K (Y n) ⊠ fourth K (psi Y n)

theorem psiRecurrence (Y : Nat → F) (n : Nat) :
    sq K (psi K Y (n+1))=fourth K (sq K (psi K Y n)) ⊠ four K (sq K (Y n)) := by
  rw [psi,sq,timesCross,K.mc (two K _ ⊠ two K _)]
  exact (congrArg (fun t=>t ⊠ (two K (Y n) ⊠ two K (Y n))) (fourthSquare K _)).trans
    (congrArg (fun t=>fourth K (sq K (psi K Y n)) ⊠ t) (doubledSquare K _))

def recurrence (b x x2 : F) :=
  x ⊠ (cube K x ⊞ ∼(eight K b))=four K (cubic K b x) ⊠ x2

theorem chainEvaluation (b : F) (X Y : Nat → F)
    (curve : ∀ j,sq K (Y j)=cubic K b (X j))
    (chain : ∀ j,recurrence K b (X j) (X (j+1))) (n : Nat) :
    (tower K b n (X 0)).1=(tower K b n (X 0)).2 ⊠ X n ∧
    (tower K b n (X 0)).2=sq K (psi K Y n) := by
  induction n with
  | zero => exact ⟨(om K _).symm,(K.mo _).symm⟩
  | succ n ih =>
    dsimp only [tower]
    rw [ih.1,homogeneousNumerator,homogeneousDenominator,ih.2,
        psiRecurrence,curve,K.ma _ _ (X (n+1))]
    exact ⟨congrArg (K.mul _) (chain n),rfl⟩

theorem chainDenominatorLive (ok : two K 𝟙≠𝟘) (Y : Nat → F) (n : Nat)
    (off : ∀ j,j<n → Y j≠𝟘) : sq K (psi K Y n)≠𝟘 := by
  induction n with
  | zero =>
    change 𝟙 ⊠ 𝟙≠𝟘
    exact prodNZ K K.unit K.unit
  | succ n ih =>
    have a:=ih (fun i hi=>off _ (Nat.lt_trans hi (Nat.lt_succ_self _)))
    have u:=off n (Nat.lt_succ_self _)
    rw [psiRecurrence]
    exact prodNZ K (prodNZ K a (cubeNZ K a)) (fourNZ K ok (prodNZ K u u))

/- Leading terms with a square zero direction. -/
abbrev Coeff (F : Type) := Nat → F

def diagonal (f g : Coeff F) : Nat → F
  | 0 => f 0 ⊠ g 0
  | j+1 => f 0 ⊠ g (j+1) ⊞ diagonal (fun i=>f (i+1)) g j

def Low (f : Coeff F) (i : Nat) := ∀ k,k<i → f k=𝟘

variable {f₁ g₁ : Coeff F} {i₁ j₁ : Nat}

theorem lowTail (f : Low K f₁ (i₁+1)) : Low K (fun k=>f₁ (k+1)) i₁ :=
  fun k hk=>f (k+1) (Nat.succ_lt_succ hk)

theorem lowDiagonal (f : Low K f₁ i₁) (g : Low K g₁ j₁) :
    Low K (diagonal K f₁ g₁) (i₁+j₁) := by
  intro k
  induction k generalizing i₁ f₁ with
  | zero =>
    cases i₁ with
    | zero =>
      rw [Nat.zero_add]
      intro h
      rw [diagonal,g 0 h,K.mz]
    | succ i =>
      intro _
      rw [diagonal,f 0 (Nat.succ_pos _),zm]
  | succ k ih =>
    cases i₁ with
    | zero =>
      rw [Nat.zero_add]
      intro h
      rw [diagonal,g _ h,K.mz,za]
      apply ih (i₁:=0)
      · exact fun z hz=>False.elim (Nat.not_succ_le_zero z hz)
      · rw [Nat.zero_add]
        exact Nat.lt_trans (Nat.lt_succ_self _) h
    | succ i =>
      rw [Nat.succ_add]
      intro h
      rw [diagonal,f 0 (Nat.succ_pos _),zm,za]
      exact ih (lowTail K f) (Nat.le_of_succ_le_succ h)

theorem headDiagonal (f : Low K f₁ i₁) (g : Low K g₁ j₁) :
    diagonal K f₁ g₁ (i₁+j₁)=f₁ i₁ ⊠ g₁ j₁ := by
  induction i₁ generalizing f₁ with
  | zero =>
    rw [Nat.zero_add]
    cases j₁ with
    | zero => rfl
    | succ j =>
      have l : Low K (fun i=>f₁ (i+1)) 0 := fun z hz=>False.elim (Nat.not_succ_le_zero z hz)
      have a:=lowDiagonal K l g
      rw [Nat.zero_add] at a
      rw [diagonal,a j (Nat.lt_succ_self _),K.az]
  | succ i ih =>
    rw [Nat.succ_add,diagonal,f 0 (Nat.succ_pos _),zm,za]
    exact ih (lowTail K f)

/-- An entry at degree j stands for a_j T^j + e b_j T^(j-1).
    The second channel at degree zero is required to vanish on input. -/
structure Germ (F : Type) where
  main : Coeff F
  mark : Coeff F

def timesGerm (A B : Germ F) : Germ F :=
  ⟨diagonal K A.main B.main,
   fun j=>diagonal K A.mark B.main j ⊞ diagonal K A.main B.mark j⟩

structure Initial (A : Germ F) (i : Nat) (a b : F) : Prop where
  early : Low K A.main i
  earlyMark : Low K A.mark i
  hit : A.main i=a
  marker : A.mark i=b
  nz : a ≠ 𝟘

theorem initialProduct {A B : Germ F} {i j : Nat} {a b c d : F}
    (h : Initial K A i a b) (g : Initial K B j c d) :
    Initial K (timesGerm K A B) (i+j) (a ⊠ c) (b ⊠ c ⊞ a ⊠ d) := by
  refine ⟨lowDiagonal K h.early g.early,?_,?_,?_,prodNZ K h.nz g.nz⟩
  · intro k hk
    dsimp only [timesGerm]
    rw [lowDiagonal K h.earlyMark g.early k hk,lowDiagonal K h.early g.earlyMark k hk,K.az]
  · dsimp only [timesGerm]
    rw [headDiagonal K h.early g.early,h.hit,g.hit]
  · dsimp only [timesGerm]
    rw [headDiagonal K h.earlyMark g.early,headDiagonal K h.early g.earlyMark,
      h.marker,g.marker,h.hit,g.hit]

def Carries (A : Germ F) (i : Nat) (tag : F) :=
  ∃ a,Initial K A i a (a ⊠ repeated K (∼tag) i)

theorem repeatSum (x : F) (i j : Nat) :
    repeated K x (i+j)=repeated K x i ⊞ repeated K x j := by
  induction j with
  | zero => exact (K.az _).symm
  | succ k ih =>
    rw [← Nat.add_assoc,repeated,ih,repeated,K.aa]

theorem carriesProduct {A B : Germ F} {i j : Nat} {tag : F}
    (p : Carries K A i tag) (q : Carries K B j tag) :
    Carries K (timesGerm K A B) (i+j) tag := by
  obtain ⟨a,h⟩:=p
  obtain ⟨b,g⟩:=q
  have s:=initialProduct K h g
  refine ⟨a ⊠ b,?_⟩
  rw [repeatSum,K.ld,K.ma a b (repeated K _ j),K.ma a b (repeated K _ i),
    K.mc b (repeated K _ i),← K.ma]
  exact s

theorem orderZeroCarries {A : Germ F} (unit : A.main 0≠𝟘) (mark : A.mark 0=𝟘) (tag : F) :
    Carries K A 0 tag := by
  refine ⟨A.main 0,fun k h=>False.elim (Nat.not_succ_le_zero k h),
    fun k h=>False.elim (Nat.not_succ_le_zero k h),rfl,?_,unit⟩
  rw [repeated,K.mz,mark]

theorem ordinaryInvisible {A : Germ F} {i : Nat} {c : F}
    (p : Carries K A i c) (many : 2≤i) :
    A.main 0=𝟘 ∧ A.main 1=𝟘 ∧ A.mark 1=𝟘 := by
  obtain ⟨a,h⟩:=p
  exact ⟨h.early 0 (Nat.le_trans (by decide : 1≤2) many),h.early 1 many,h.earlyMark 1 many⟩

theorem repeatUnit (c : F) (n : Nat) : repeated K c n=repeated K 𝟙 n ⊠ c := by
  induction n with
  | zero => exact (zm K _).symm
  | succ n ih => rw [repeated,repeated,rd,om,ih]

theorem leadingRatio {A : Germ F} {i : Nat} {c : F} (p : Carries K A i c) :
    A.main i≠𝟘 ∧ A.mark i ⊞ (A.main i ⊠ repeated K 𝟙 i) ⊠ c=𝟘 := by
  obtain ⟨a,h⟩:=p
  rw [h.hit,h.marker,repeatUnit,K.ma a _ c,← nprod,← nprod]
  exact ⟨h.nz,na K _⟩

theorem leadingUnique {A : Germ F} {i : Nat} {c k : F}
    (p : Carries K A i c) (nz : repeated K 𝟙 i≠𝟘)
    (q : A.mark i ⊞ (A.main i ⊠ repeated K 𝟙 i) ⊠ k=𝟘) :
    c=k := by
  have s:=leadingRatio K p
  exact mcancel K (prodNZ K s.1 nz) (acancel K (s.2.trans q.symm))

def squareGerm (A : Germ F) : Nat → Germ F
  | 0 => A
  | k+1 => timesGerm K (squareGerm A k) (squareGerm A k)

theorem powerCarried {A : Germ F} {c : F} (p : Carries K A 1 c) (s : Nat) :
    Carries K (squareGerm K A s) (2^s) c := by
  induction s with
  | zero => exact p
  | succ s ih => rw [squareGerm,Nat.pow_succ,Nat.mul_two];exact carriesProduct K ih ih

theorem oddMultiplicity (nz : 𝟙 ⊞ 𝟙≠𝟘) (k : Nat) :
    repeated K 𝟙 (2^k)≠𝟘 := by
  induction k with
  | zero =>
    change 𝟘 ⊞ 𝟙≠𝟘
    rw [za]
    exact K.unit
  | succ k ih =>
    have h:=prodNZ K ih nz
    rw [K.ld,K.mo] at h
    rw [Nat.pow_succ,Nat.mul_two,repeatSum]
    exact h

theorem dyadicRatio {A : Germ F} {c k : F} (nz : 𝟙 ⊞ 𝟙≠𝟘) (p : Carries K A 1 c) (s : Nat) :
    let B:=squareGerm K A s
    let i:=2^s
    B.mark i ⊞ (B.main i ⊠ repeated K 𝟙 i) ⊠ k=𝟘 ↔ c=k := by
  have g:=powerCarried K p s
  exact ⟨leadingUnique K g (oddMultiplicity K nz s),fun e=>e ▸ (leadingRatio K g).2⟩

/- Coordinate equations for translation and doubling. -/

theorem xNumerator (b x y u v : F) :
    Ax K b u v x y ⊞ two K (y ⊠ v)=middle K b x u := by
  let B:=Expr.idx 0
  let X:=Expr.idx 1
  let Y:=Expr.idx 2
  let U:=Expr.idx 3
  let V:=Expr.idx 4
  exact identity K (vars b x y u v 𝟘 𝟘 𝟘)
    (U*(X*(X+U))+twiceE B-twiceE V*Y+twiceE (Y*V)) (midE B X U) rfl

theorem translatedX {x y u v l s : F}
    (p0 : sq K y=cubic K b x) (q0 : sq K v=cubic K b u)
    (slope : sub K y v=Zlin K u x y ⊠ l)
    (third : x ⊞ u ⊞ s=sq K l) :
    Ax K b u v x y=power K (Zlin K u x y) 2 ⊠ s := by
  have gap:=gapY K y v
  rw [p0,q0,gapCubic,slope,sq,timesCross] at gap
  change gapSq K x u ⊠ sq K l ⊞ two K (y ⊠ v)=_ at gap
  rw [← third,K.ld,K.aa,← xNumerator K b x y u v] at gap
  have r:=acancel K gap
  rw [K.ac,K.ac (Ax _ _ _ _ _ _)] at r
  have t:=(acancel K r).symm
  rw [power,power,power,om]
  exact t

theorem translateLin (b u v x y : F) :
    Alin K b u v x y=sub K (gapSq K x u ⊠ u) (Ax K b u v x y) := by
  let B:=Expr.idx 0
  let X:=Expr.idx 1
  let Y:=Expr.idx 2
  let U:=Expr.idx 3
  let V:=Expr.idx 4
  exact identity K (vars b x y u v 𝟘 𝟘 𝟘)
    (U*U*U-twiceE B-(U*U+U*U+U*U)*X+twiceE V*Y)
    (qE (X-U)*U-(U*(X*(X+U))+twiceE B-twiceE V*Y)) (by decide +kernel +revert)

theorem translateChord {x y u v l s t : F}
    (p0 : sq K y=cubic K b x) (q0 : sq K v=cubic K b u)
    (slope : sub K y v=Zlin K u x y ⊠ l)
    (third : x ⊞ u ⊞ s=sq K l)
    (sign : t=sub K (l ⊠ sub K u s) v) :
    Moves K b u v x y s t := by
  have hx:=translatedX K p0 q0 slope third
  refine ⟨hx,?_⟩
  let z:=Zlin K u x y
  rw [By,translateLin,hx]
  change sub K y v ⊠ sub K (z ⊠ z ⊠ u) (power K z 2 ⊠ s) ⊞ ∼(v ⊠ (z ⊠ (z ⊠ z))) =
    power K z 3 ⊠ t
  rw [slope,sign,power,power,power,power,power,power,power,om]
  change z ⊠ l ⊠ sub K (z ⊠ z ⊠ u) (z ⊠ z ⊠ s) ⊞ ∼(v ⊠ (z ⊠ (z ⊠ z))) =
    z ⊠ z ⊠ z ⊠ sub K (l ⊠ sub K u s) v
  let Z:=Expr.idx 0
  let L:=Expr.idx 1
  let U:=Expr.idx 2
  let S:=Expr.idx 3
  let V:=Expr.idx 4
  exact identity K (vars z l u s v 𝟘 𝟘 𝟘)
    (Z*L*(Z*Z*U-Z*Z*S)-V*(Z*(Z*Z))) (Z*Z*Z*(L*(U-S)-V)) rfl

def threeTerms (a : F) := two K a ⊞ a

theorem tangentDifference (b x : F) :
    sq K (threeTerms K (sq K x)) =
      four K (cubic K b x) ⊠ two K x ⊞ x ⊠ (cube K x ⊞ ∼(eight K b)) := by
  let X:=Expr.idx 0
  let B:=Expr.idx 1
  exact identity K (vars x b 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘)
    (qE (twiceE (qE X)+qE X)) (fourE (cubE B X)*twiceE X+X*(X*X*X-twiceE (fourE B)))
    (by decide +kernel +revert)

theorem tangentRecurrence {b x y l s : F}
    (onCurve : sq K y=cubic K b x)
    (tangent : two K y ⊠ l=threeTerms K (sq K x))
    (third : two K x ⊞ s=sq K l) :
    recurrence K b x s := by
  have u:=tangentDifference K b x
  rw [← tangent,sq,timesCross] at u
  change sq K (two K y) ⊠ sq K l=_ at u
  rw [doubledSquare,onCurve,← third,K.ld] at u
  exact (acancel K u).symm

/- Mixed windows of the doubling chain. -/

abbrev Samples (F : Type) := Nat → F

def Represents (C : Chart K b N) (w : Nat) (f : Samples F) :=
  ∃ P,Bounded K w P ∧ ∀ i,i<N → value K P (C.x i) (C.y i)=f i

variable {C₀ : Chart K b N} {α β γ : Samples F} {q j₀ : Nat}

theorem sampleMap (p : Represents K C₀ w α) (h : ∀ i,i<N → β i=α i) :
    Represents K C₀ w β := by
  obtain ⟨P,u,t⟩:=p
  exact ⟨P,u,fun i hi=>(t i hi).trans (h i hi).symm⟩

theorem sampleForm (C : Chart K b N) (p : Realizes K b w U) :
    Represents K C w (fun i=>U (C.x i) (C.y i)) := by
  obtain ⟨P,h,e⟩:=p
  exact ⟨P,h,fun i hi=>e _ _ (C.curve i hi)⟩

theorem sampleConst (C : Chart K b N) (a : F) (d : Nat) :
    Represents K C d (fun _=>a) := sampleForm K C (paddedConstant K _ _ _)

theorem sampleAdd (p : Represents K C₀ w α) (r : Represents K C₀ w β) :
    Represents K C₀ w (fun i=>α i ⊞ β i) := by
  obtain ⟨P,u,f⟩:=p
  obtain ⟨Q,v,g⟩:=r
  refine ⟨_,addBound K u v,?_⟩
  intro i h
  rw [combineValue,f i h,g i h]

theorem sampleMinus (p : Represents K C₀ w α) :
    Represents K C₀ w (fun i=> ∼(α i)) := by
  obtain ⟨P,u,f⟩:=p
  refine ⟨_,negBound K u,?_⟩
  intro i h
  rw [turnValue,f i h]

theorem sampleTimes (p : Represents K C₀ w α) (r : Represents K C₀ W β) :
    Represents K C₀ (w+W) (fun i=>α i ⊠ β i) := by
  obtain ⟨P,u,f⟩:=p
  obtain ⟨Q,v,g⟩:=r
  refine ⟨_,productBound K b u v,?_⟩
  intro i h
  rw [pairValue K _ _ _ _ (C₀.curve i h),f i h,g i h]

theorem sampleScale (c : F) (p : Represents K C₀ w α) :
    Represents K C₀ w (fun i=>c ⊠ α i) := by
  have z:=sampleTimes K (sampleConst K C₀ c 0) p
  rw [Nat.zero_add] at z
  exact z

theorem samplePower (p : Represents K C₀ q α) (j : Nat) :
    Represents K C₀ (q*j) (fun i=>power K (α i) j) := by
  induction j with
  | zero => exact sampleConst K C₀ _ _
  | succ j g =>
    rw [Nat.mul_succ]
    exact sampleTimes K g p

def Scaled (C : Chart K b N) (z : Samples F) (q d : Nat) (f : Samples F) :=
  Represents K C (q*d) (fun i=>power K (z i) d ⊠ f i)

theorem scaledConst (C : Chart K b N) (z : Samples F) (q : Nat) (c : F) :
    Scaled K C z q 0 (fun _=>c) := by
  apply sampleMap K (sampleConst K C c _)
  exact fun _ _=>om K _

theorem scaledMore (z : Represents K C₀ q γ) (p : Scaled K C₀ γ q w α)
    (le : w≤W) : Scaled K C₀ γ q W α := by
  obtain ⟨k,h⟩:=Nat.le.dest le
  rw [← h,Scaled,Nat.mul_add]
  apply sampleMap K (sampleTimes K p (samplePower K z k))
  intro i _
  rw [powerTogether,K.ma,K.ma,K.mc (α i)]

theorem scaledPair (p : Scaled K C₀ γ q w α) (r : Scaled K C₀ γ q w β) :
    Scaled K C₀ γ q w (fun i=>α i ⊞ β i) := by
  apply sampleMap K (sampleAdd K p r)
  exact fun _ _=>K.ld _ _ _

theorem scaledNeg (p : Scaled K C₀ γ q w α) :
    Scaled K C₀ γ q w (fun i=> ∼(α i)) := by
  apply sampleMap K (sampleMinus K p)
  exact fun _ _=>(nprod K _ _).symm

theorem scaledMul (p : Scaled K C₀ γ q w α) (r : Scaled K C₀ γ q W β) :
    Scaled K C₀ γ q (w+W) (fun i=>α i ⊠ β i) := by
  rw [Scaled,Nat.mul_add]
  apply sampleMap K (sampleTimes K p r)
  intro i _
  rw [powerTogether,timesCross]

theorem powerProduct (a b : F) (n : Nat) :
    power K (a ⊠ b) n=power K a n ⊠ power K b n := by
  induction n with
  | zero => exact (K.mo _).symm
  | succ k ih => rw [power,ih,timesCross];rfl

theorem scaleExtended (p : Scaled K C₀ γ q w α) (extra : Represents K C₀ j₀ β) :
    Scaled K C₀ (fun i=>γ i ⊠ β i) (q+j₀) w α := by
  rw [Scaled,Nat.mul_comm,Nat.mul_add,Nat.mul_comm w q,Nat.mul_comm w j₀]
  apply sampleMap K (sampleTimes K p (samplePower K extra w))
  intro i _
  rw [powerProduct,K.ma,K.ma,K.mc (α i)]

/-- One fixed scale covers all coordinates selected within an inspection.
    Representatives and the scale are charged at their actual degree cap. -/
structure Frame (K : Domain F) (b : F) (N q : Nat) where
  chart : Chart K b N
  z : Samples F
  live : ∀ i,i<N → z i≠K.zero
  scale : Represents K chart q z
  xs : Nat → Samples F
  ys : Nat → Samples F
  xcert : ∀ j,Scaled K chart z q 2 (xs j)
  ycert : ∀ j,Scaled K chart z q 3 (ys j)

def shiftScale (z y : F) := two K (power K z 3 ⊠ y)
def yStep (X Y V R : F) :=
  sub K (threeTerms K (sq K X) ⊠ sub K (sq K V ⊠ X) R) (cube K V ⊠ Y)

theorem throughDouble (z y : F) : two K (z ⊠ y)=z ⊠ two K y := (K.ld z y y).symm

theorem squarePower (x : F) : power K x 2=sq K x := by
  rw [power,power,power,om];rfl

theorem cubePower (x : F) : power K x 3=cube K x := by
  rw [power,squarePower];rfl

theorem powerFour (x : F) : power K x 4=fourth K x := by
  rw [power,cubePower,K.mc];rfl

theorem scaleSquare (a b : F) :
    sq K (a ⊠ b)=sq K a ⊠ sq K b := timesCross K a b a b

theorem adjacentScale (z y : F) :
    z ⊠ shiftScale K z y=fourth K z ⊠ two K y := by
  rw [shiftScale,throughDouble,cubePower,← K.ma];rfl

theorem scaleAbscissa {x y s : F} (z : F) (h : sq K y=cubic K b x) (rec : recurrence K b x s) :
    nStep K b (power K z 2 ⊠ x) (power K z 2)=power K (z ⊠ shiftScale K z y) 2 ⊠ s := by
  rw [homogeneousNumerator,adjacentScale,squarePower,squarePower,scaleSquare,
    fourthSquare,doubledSquare,h,K.ma,rec]

theorem throughTriple (u v : F) :
    threeTerms K (u ⊠ v)=u ⊠ threeTerms K v := by
  rw [threeTerms,throughDouble,← K.ld];rfl

theorem scaleYZ (z y : F) :
    sq K (z ⊠ shiftScale K z y) ⊠ fourth K z ⊠ (two K y ⊠ y) =
      cube K (shiftScale K z y) ⊠ (power K z 3 ⊠ y) := by
  rw [shiftScale,throughDouble,cubePower]
  unfold fourth sq cube
  simp only [K.ma,mulSwap,K.mc,-eq_self]
  rfl

theorem scaleMiddle (z v x r : F) :
    sub K (sq K v ⊠ (power K z 2 ⊠ x)) (power K (z ⊠ v) 2 ⊠ r) =
      sq K (z ⊠ v) ⊠ sub K x r := by
  rw [squarePower,squarePower,scaleSquare,← K.ma (sq K v),K.mc (sq K v),sub,nprod,← K.ld]
  rfl

theorem scaleOrdinate {x y s t : F} (z : F)
    (h : sq K y=cubic K b x) (rec : recurrence K b x s)
    (ty : threeTerms K (sq K x) ⊠ sub K x s=two K y ⊠ (t ⊞ y)) :
    yStep K (power K z 2 ⊠ x) (power K z 3 ⊠ y) (shiftScale K z y)
      (nStep K b (power K z 2 ⊠ x) (power K z 2)) = power K (z ⊠ shiftScale K z y) 3 ⊠ t := by
  let w:=z ⊠ shiftScale K z y
  have basic : sq K (power K z 2)=fourth K z := by
    change power K z 2 ⊠ power K z 2=_
    rw [← powerTogether];exact powerFour K z
  rw [yStep,scaleAbscissa K z h rec,scaleMiddle,scaleSquare K (power K z 2),basic,throughTriple,
    timesCross,ty,← scaleYZ,K.mc (fourth K z) (sq K w)]
  rw [sub,K.ld (two K y),K.ld (sq K w ⊠ fourth K z),K.aa,K.an,K.az,cubePower]
  change sq K w ⊠ fourth K z ⊠ (two K y ⊠ t)=sq K w ⊠ w ⊠ t
  rw [← K.ma,K.ma (sq K w),← adjacentScale]

end Astra69Sections

-- Dependencies follow.
#print axioms Astra69Sections.za
#print axioms Astra69Sections.zm
#print axioms Astra69Sections.om
#print axioms Astra69Sections.na
#print axioms Astra69Sections.acancel
#print axioms Astra69Sections.nzero
#print axioms Astra69Sections.nneg
#print axioms Astra69Sections.addSwap
#print axioms Astra69Sections.mulSwap
#print axioms Astra69Sections.rd
#print axioms Astra69Sections.nprod
#print axioms Astra69Sections.nm
#print axioms Astra69Sections.negNZ
#print axioms Astra69Sections.prodNZ
#print axioms Astra69Sections.diffNZ
#print axioms Astra69Sections.mcancel
#print axioms Astra69Sections.scalarPair
#print axioms Astra69Sections.copyLead
#print axioms Astra69Sections.sumLead
#print axioms Astra69Sections.scaleLead
#print axioms Astra69Sections.negateLead
#print axioms Astra69Sections.padLead
#print axioms Astra69Sections.padU
#print axioms Astra69Sections.lowerLead
#print axioms Astra69Sections.prodLead
#print axioms Astra69Sections.keepLead
#print axioms Astra69Sections.classify
#print axioms Astra69Sections.hornerQuotient
#print axioms Astra69Sections.deflate
#print axioms Astra69Sections.idLead
#print axioms Astra69Sections.cubicLead
#print axioms Astra69Sections.forgetDegree
#print axioms Astra69Sections.signedTop
#print axioms Astra69Sections.timesTop
#print axioms Astra69Sections.topWithTail
#print axioms Astra69Sections.moveTop
#print axioms Astra69Sections.subTally
#print axioms Astra69Sections.emptyTally
#print axioms Astra69Sections.fullTally
#print axioms Astra69Sections.tallyWitness
#print axioms Astra69Sections.oneIndex
#print axioms Astra69Sections.tallyUnion
#print axioms Astra69Sections.splitTally
#print axioms Astra69Sections.insideLaw
#print axioms Astra69Sections.outsideLaw
#print axioms Astra69Sections.rootsOn
#print axioms Astra69Sections.combineValue
#print axioms Astra69Sections.turnValue
#print axioms Astra69Sections.pairValue
#print axioms Astra69Sections.liftFits
#print axioms Astra69Sections.liftBound
#print axioms Astra69Sections.replaceFits
#print axioms Astra69Sections.negFits
#print axioms Astra69Sections.addFits
#print axioms Astra69Sections.addWidth
#print axioms Astra69Sections.reduceSquare
#print axioms Astra69Sections.addBound
#print axioms Astra69Sections.negBound
#print axioms Astra69Sections.productBound
#print axioms Astra69Sections.actualWidth
#print axioms Astra69Sections.unequalWeights
#print axioms Astra69Sections.squareTerm
#print axioms Astra69Sections.normGreater
#print axioms Astra69Sections.normDegree
#print axioms Astra69Sections.normVanishes
#print axioms Astra69Sections.capConstant
#print axioms Astra69Sections.dropTwo
#print axioms Astra69Sections.fiberDivision
#print axioms Astra69Sections.fiberUnique
#print axioms Astra69Sections.singleRoots
#print axioms Astra69Sections.verticalCount
#print axioms Astra69Sections.curveBezout
#print axioms Astra69Sections.nonzeroSection
#print axioms Astra69Sections.interpolateUnique
#print axioms Astra69Sections.evenColumn
#print axioms Astra69Sections.oddColumn
#print axioms Astra69Sections.rrColumns
#print axioms Astra69Sections.rrSpanning
#print axioms Astra69Sections.xRootCount
#print axioms Astra69Sections.rrIndependent
#print axioms Astra69Sections.gateOrder
#print axioms Astra69Sections.nextWithin
#print axioms Astra69Sections.chartExceptions
#print axioms Astra69Sections.selected
#print axioms Astra69Sections.exception
#print axioms Astra69Sections.splitOn
#print axioms Astra69Sections.adaptiveWithLeaves
#print axioms Astra69Sections.adaptiveRing
#print axioms Astra69Sections.smallSide
#print axioms Astra69Sections.doubleRight
#print axioms Astra69Sections.billStep
#print axioms Astra69Sections.growth
#print axioms Astra69Sections.starting
#print axioms Astra69Sections.heavyBound
#print axioms Astra69Sections.skewBound
#print axioms Astra69Sections.fullDomainTrade
#print axioms Astra69Sections.putIndexLaw
#print axioms Astra69Sections.interleaveLaw
#print axioms Astra69Sections.putTermsLaw
#print axioms Astra69Sections.joinTermsLaw
#print axioms Astra69Sections.byTermLaw
#print axioms Astra69Sections.allTermsLaw
#print axioms Astra69Sections.evalExpansion
#print axioms Astra69Sections.identity
#print axioms Astra69Sections.symmetricCycle
#print axioms Astra69Sections.squareCompletion
#print axioms Astra69Sections.squareOfDouble
#print axioms Astra69Sections.minusSquare
#print axioms Astra69Sections.prodGap
#print axioms Astra69Sections.lineValue
#print axioms Astra69Sections.lineBound
#print axioms Astra69Sections.exactLine
#print axioms Astra69Sections.normMultiplicative
#print axioms Astra69Sections.reducedResultant
#print axioms Astra69Sections.bundleDegree
#print axioms Astra69Sections.pairExpansion
#print axioms Astra69Sections.endpointsFactor
#print axioms Astra69Sections.oppositeLines
#print axioms Astra69Sections.twoNeg
#print axioms Astra69Sections.timesCross
#print axioms Astra69Sections.fourSignFactor
#print axioms Astra69Sections.semaevDegree
#print axioms Astra69Sections.diffZero
#print axioms Astra69Sections.lineEquation
#print axioms Astra69Sections.decodeLine
#print axioms Astra69Sections.cubicGap
#print axioms Astra69Sections.squareLineGap
#print axioms Astra69Sections.lineAtTwo
#print axioms Astra69Sections.dividedSecants
#print axioms Astra69Sections.dividedLines
#print axioms Astra69Sections.vietaFromCurve
#print axioms Astra69Sections.gapCubic
#print axioms Astra69Sections.gapY
#print axioms Astra69Sections.lineDifference
#print axioms Astra69Sections.chordDifference
#print axioms Astra69Sections.chordZero
#print axioms Astra69Sections.fromForm
#print axioms Astra69Sections.constForm
#print axioms Astra69Sections.xForm
#print axioms Astra69Sections.yForm
#print axioms Astra69Sections.largerForm
#print axioms Astra69Sections.addingForm
#print axioms Astra69Sections.minusForm
#print axioms Astra69Sections.productForm
#print axioms Astra69Sections.constLeft
#print axioms Astra69Sections.paddedConstant
#print axioms Astra69Sections.zForm
#print axioms Astra69Sections.aForm
#print axioms Astra69Sections.linForm
#print axioms Astra69Sections.bForm
#print axioms Astra69Sections.powerTogether
#print axioms Astra69Sections.powerLive
#print axioms Astra69Sections.powerForm
#print axioms Astra69Sections.pullSame
#print axioms Astra69Sections.pullConst
#print axioms Astra69Sections.pullX
#print axioms Astra69Sections.pullY
#print axioms Astra69Sections.pullProduct
#print axioms Astra69Sections.pullSum
#print axioms Astra69Sections.enlargePull
#print axioms Astra69Sections.pullHorner
#print axioms Astra69Sections.pullSlot
#print axioms Astra69Sections.pullSection
#print axioms Astra69Sections.numeratorTest
#print axioms Astra69Sections.differenceTest
#print axioms Astra69Sections.headTally
#print axioms Astra69Sections.rotateTally
#print axioms Astra69Sections.tallyShift
#print axioms Astra69Sections.tallyEither
#print axioms Astra69Sections.eitherOff
#print axioms Astra69Sections.tallyComplements
#print axioms Astra69Sections.complementLarge
#print axioms Astra69Sections.canRead
#print axioms Astra69Sections.fewPoles
#print axioms Astra69Sections.rotatedPoles
#print axioms Astra69Sections.verticalSmall
#print axioms Astra69Sections.verticalShift
#print axioms Astra69Sections.safeX
#print axioms Astra69Sections.enoughCycle
#print axioms Astra69Sections.overlapRoom
#print axioms Astra69Sections.tripleRegular
#print axioms Astra69Sections.forceIncrement
#print axioms Astra69Sections.joinIncrement
#print axioms Astra69Sections.incrementChain
#print axioms Astra69Sections.incrementPeriod
#print axioms Astra69Sections.periodicDifferenceBound
#print axioms Astra69Sections.valueDefined
#print axioms Astra69Sections.offCycleBound
#print axioms Astra69Sections.bothLive
#print axioms Astra69Sections.twoTallies
#print axioms Astra69Sections.joinPast
#print axioms Astra69Sections.incidenceCap
#print axioms Astra69Sections.absoluteCap
#print axioms Astra69Sections.afterPrefix
#print axioms Astra69Sections.blockMass
#print axioms Astra69Sections.blockIndex
#print axioms Astra69Sections.pairLimit
#print axioms Astra69Sections.packedLabelCapacity
#print axioms Astra69Sections.adaptiveQuotient
#print axioms Astra69Sections.rotateSum
#print axioms Astra69Sections.pairGradient
#print axioms Astra69Sections.semaevGradient
#print axioms Astra69Sections.multiplyTwo
#print axioms Astra69Sections.multiplyFour
#print axioms Astra69Sections.sameGradient
#print axioms Astra69Sections.gradientNonzero
#print axioms Astra69Sections.addTags
#print axioms Astra69Sections.uniqueTag
#print axioms Astra69Sections.tagUnaffected
#print axioms Astra69Sections.repeatedJet
#print axioms Astra69Sections.commonRootTag
#print axioms Astra69Sections.commonRootUnique
#print axioms Astra69Sections.denomSize
#print axioms Astra69Sections.cubeLeading
#print axioms Astra69Sections.stepLeading
#print axioms Astra69Sections.fourLead
#print axioms Astra69Sections.towerHead
#print axioms Astra69Sections.fourNZ
#print axioms Astra69Sections.towerNonzero
#print axioms Astra69Sections.doublingDegrees
#print axioms Astra69Sections.cubeNZ
#print axioms Astra69Sections.cubeAtZero
#print axioms Astra69Sections.preserveCoprime
#print axioms Astra69Sections.towerBaseFree
#print axioms Astra69Sections.cubeTimes
#print axioms Astra69Sections.fourthTimes
#print axioms Astra69Sections.fourthSquare
#print axioms Astra69Sections.factorCubicScale
#print axioms Astra69Sections.homogeneousNumerator
#print axioms Astra69Sections.homogeneousDenominator
#print axioms Astra69Sections.doubledSquare
#print axioms Astra69Sections.psiRecurrence
#print axioms Astra69Sections.chainEvaluation
#print axioms Astra69Sections.chainDenominatorLive
#print axioms Astra69Sections.lowTail
#print axioms Astra69Sections.lowDiagonal
#print axioms Astra69Sections.headDiagonal
#print axioms Astra69Sections.initialProduct
#print axioms Astra69Sections.repeatSum
#print axioms Astra69Sections.carriesProduct
#print axioms Astra69Sections.orderZeroCarries
#print axioms Astra69Sections.ordinaryInvisible
#print axioms Astra69Sections.repeatUnit
#print axioms Astra69Sections.leadingRatio
#print axioms Astra69Sections.leadingUnique
#print axioms Astra69Sections.powerCarried
#print axioms Astra69Sections.oddMultiplicity
#print axioms Astra69Sections.dyadicRatio
#print axioms Astra69Sections.xNumerator
#print axioms Astra69Sections.translatedX
#print axioms Astra69Sections.translateLin
#print axioms Astra69Sections.translateChord
#print axioms Astra69Sections.tangentDifference
#print axioms Astra69Sections.tangentRecurrence
#print axioms Astra69Sections.sampleMap
#print axioms Astra69Sections.sampleForm
#print axioms Astra69Sections.sampleConst
#print axioms Astra69Sections.sampleAdd
#print axioms Astra69Sections.sampleMinus
#print axioms Astra69Sections.sampleTimes
#print axioms Astra69Sections.sampleScale
#print axioms Astra69Sections.samplePower
#print axioms Astra69Sections.scaledConst
#print axioms Astra69Sections.scaledMore
#print axioms Astra69Sections.scaledPair
#print axioms Astra69Sections.scaledNeg
#print axioms Astra69Sections.scaledMul
#print axioms Astra69Sections.powerProduct
#print axioms Astra69Sections.scaleExtended
#print axioms Astra69Sections.throughDouble
#print axioms Astra69Sections.squarePower
#print axioms Astra69Sections.cubePower
#print axioms Astra69Sections.powerFour
#print axioms Astra69Sections.scaleSquare
#print axioms Astra69Sections.adjacentScale
#print axioms Astra69Sections.scaleAbscissa
#print axioms Astra69Sections.throughTriple
#print axioms Astra69Sections.scaleYZ
#print axioms Astra69Sections.scaleMiddle
#print axioms Astra69Sections.scaleOrdinate
