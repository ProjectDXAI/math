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

/- A query picks a subset of rows and returns the XOR of their sign words.
   Words have fixed length. Each next subset may depend on all earlier
   answers. The promise distinguishes an empty bucket from a singleton. -/
namespace Astra69Parity

abbrev Mask := Nat → Bool
abbrev Table := Nat → Mask
def dot (q z : Mask) : Nat → Bool
  | 0 => false
  | n+1 => dot q z n ^^ (q n && z n)

def combine (q z : Mask) (b : Bool) : Mask := fun i=>q i ^^ (b && z i)
def put (z : Mask) (n : Nat) (b : Bool) := fun i=>if i=n then b else z i

theorem mixBit (p q c x y z : Bool) :
    ((p ^^ (c && q)) ^^ ((x ^^ (c && y)) && z)) =
    ((p ^^ (x && z)) ^^ (c && (q ^^ (y && z)))) := by
  cases p <;> cases q <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl

theorem dotMix (q r z : Mask) (b : Bool) (n : Nat) :
    dot (combine q r b) z n = (dot q z n ^^ (b && dot r z n)) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [dot,ih,dot,dot]
    exact mixBit _ _ _ _ _ _

theorem sameDot (q a b : Mask) (n : Nat) (same : ∀ i,i<n → a i=b i) :
    dot q a n=dot q b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,dot,ih (fun i hi=>same i (Nat.lt_trans hi (Nat.lt_succ_self _))),
      same n (Nat.lt_succ_self _)]

theorem dotPut (q z : Mask) (n : Nat) (b : Bool) :
    dot q (put z n b) (n+1)=(dot q z n ^^ (q n && b)) := by
  rw [dot,sameDot q (put z n b) z n (fun i hi=>ite_eq_right (Nat.ne_of_lt hi)),
    put,ite_eq_left rfl]

theorem dotSwap (q z : Mask) (n : Nat) : dot q z n=dot z q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,dot,ih]
    cases q n <;> cases z n <;> rfl

theorem dotClear (q : Mask) (n : Nat) : dot q (fun _=>false) n=false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot,ih];cases q n <;> rfl

theorem seek (q : Mask) (n : Nat) :
    (∀ i,i<n → q i=false) ∨ ∃ i,i<n ∧ q i=true := by
  induction n with
  | zero => exact .inl fun _ h=>nomatch h
  | succ n ih =>
    cases h:q n with
    | true => exact .inr ⟨n,Nat.lt_succ_self _,h⟩
    | false =>
      cases ih with
      | inr e =>
        obtain ⟨j,hj,u⟩:=e
        exact .inr ⟨j,Nat.lt_trans hj (Nat.lt_succ_self _),u⟩
      | inl off =>
        left
        intro i hi
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl lt => exact off _ lt
        | inr eq => rw [eq,h]

def Nonempty (z : Mask) (n : Nat) := ∃ i,i<n ∧ z i=true
def Kernel (A : Table) (z : Mask) (k n : Nat) :=
  Nonempty z n ∧ ∀ j,j<k → dot (A j) z n=false
def skip (p k i : Nat) := if i=p then k else i

theorem skipped {p k j : Nat} (hj : j<k+1) (ne : j≠p) (hp : p<k+1) :
    ∃ i,i<k ∧ skip p k i=j := by
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
  | inl lt => exact ⟨j,lt,ite_eq_right ne⟩
  | inr eq =>
    have lt:=(Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp)).resolve_right
      (fun e=>ne (eq.trans e.symm))
    exact ⟨p,lt,(ite_eq_left rfl).trans eq.symm⟩

theorem freeColumn (A : Table) (n k : Nat) (cold : ∀ i,i<k → A i n=false) :
    ∃ z,Kernel A z k (n+1) := by
  refine ⟨put (fun _=>false) n true,⟨n,Nat.lt_succ_self _,ite_eq_left rfl⟩,?_⟩
  intro j hj
  rw [dotPut,cold _ hj,dotClear]
  rfl

theorem nullMask (A : Table) (n k : Nat) (lt : k<n) : ∃ z,Kernel A z k n := by
  induction n generalizing k A with
  | zero => nomatch lt
  | succ n ih =>
    cases k with
    | zero => exact freeColumn A n 0 (fun _ h=>nomatch h)
    | succ k =>
      cases seek (fun j=>A j n) (k+1) with
      | inl cold => exact freeColumn _ _ _ cold
      | inr hit =>
        obtain ⟨p,hp,pivot⟩:=hit
        let B := fun i => let q:=A (skip p k i);combine q (A p) (q n)
        obtain ⟨w,⟨r,hr,live⟩,eq⟩:=ih B k (Nat.le_of_succ_le_succ lt)
        let a:=dot (A p) w n
        refine ⟨put w n a,⟨r,Nat.lt_trans hr (Nat.lt_succ_self _),
          (ite_eq_right (Nat.ne_of_lt hr)).trans live⟩,?_⟩
        intro j hj
        rw [dotPut]
        cases Nat.decEq j p with
        | isTrue e =>
          rw [e,pivot]
          change (a ^^ (true && a))=false
          cases a <;> rfl
        | isFalse ne =>
          obtain ⟨i,hi,s⟩:=skipped hj ne hp
          have v:=eq i hi
          dsimp only [B] at v
          rw [s,dotMix] at v
          exact v

def Packing : Nat → Type
  | 0 => Unit
  | k+1 => Packing k × Bool

def pack (m : Mask) : (k : Nat) → Packing k
  | 0 => ()
  | k+1 => (pack m k,m k)

theorem samePack (f g : Mask) (k : Nat) (eq : ∀ i,i<k → f i=g i) :
    pack f k=pack g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (pack f k,f k)=(pack g k,g k)
    rw [ih (fun i hi=>eq i (Nat.lt_trans hi (Nat.lt_succ_self _))),eq k (Nat.lt_succ_self _)]

def see (T : Table) (q : Mask) (n w : Nat) :=
  pack (fun b=>dot q (fun i=>T i b) n) w

inductive Plan (width : Nat) where
  | stop (hit : Bool)
  | ask (q : Mask) (next : Packing width → Plan width)

variable {w n k : Nat}
def run (T : Table) (n : Nat) : Plan w → Bool
  | .stop h => h
  | .ask q next => run T n (next (see T q n w))

def count (T : Table) (n : Nat) : Plan w → Nat
  | .stop _ => 0
  | .ask q next => count T n (next (see T q n w))+1

def requests (T : Table) (n : Nat) : Plan w → Table
  | .stop _ => fun _ _=>false
  | .ask q next =>
    let tail := next (see T q n w)
    fun i=>if i=count T n tail then q else requests T n tail i

theorem replayPlan (T U : Table) (P : Plan w)
    (same : ∀ j,j<count T n P →
      see T (requests T n P j) n w=see U (requests T n P j) n w) :
    run T n P=run U n P := by
  induction P with
  | stop h => rfl
  | ask q f ih =>
    let r:=f (see T q n w)
    have last:=same (count T n r) (Nat.lt_succ_self _)
    dsimp only [requests] at last
    rw [ite_eq_left rfl] at last
    rw [run,run,← last]
    apply ih
    intro j hj
    have prev:=same j (Nat.lt_trans hj (Nat.lt_succ_self _))
    dsimp only [requests] at prev
    rw [ite_eq_right (Nat.ne_of_lt hj)] at prev
    exact prev

def disturb (T : Table) (z u : Mask) (i j : Nat) :=
  T i j ^^ (u j && z i)

theorem blind (T : Table) (z u q : Mask) (e : dot q z n=false) :
    see T q n w=see (disturb T z u) q n w := by
  apply samePack
  intro i _
  change dot q (fun y=>T y i) n=dot q (combine (fun y=>T y i) z (u i)) n
  rw [dotSwap q (combine _ _ _),dotMix,dotSwap z,e,dotSwap q]
  cases u i <;> cases dot (fun y=>T y i) q n <;> rfl

def ZeroRow (T : Table) (w i : Nat) := ∀ b,b<w → T i b=false
def Empty (T : Table) (n w : Nat) := ∀ i, i<n → ¬ZeroRow T w i
def Single (T : Table) (n w : Nat) :=
  ∃ i,i<n ∧ ZeroRow T w i ∧ ∀ j,j<n → ZeroRow T w j → j=i
def Different (T : Table) (n w : Nat) :=
  ∀ i j,i<n → j<n → (∀ b,b<w → T i b=T j b) → i=j

theorem xorSame {a b : Bool} (h : (a ^^ (b && true))=false) : a=b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem oneChanged (T : Table) (no : Empty T n w) (distinct : Different T n w)
    (z : Mask) (live : Nonempty z n) :
    ∃ u,Single (disturb T z u) n w := by
  obtain ⟨i,hi,a⟩:=live
  refine ⟨T i,i,hi,?_,?_⟩
  · intro b _
    rw [disturb,a]
    cases T i b <;> rfl
  · intro j hj yes
    cases y:z j with
    | false =>
      apply False.elim
      apply no j hj
      intro b hb
      have h:=yes b hb
      rw [disturb,y] at h
      have undo (x y : Bool) : (x ^^ (y && false))=x := by cases x <;> cases y <;> rfl
      exact (undo _ _).symm.trans h
    | true =>
      apply distinct _ _ hj hi
      intro b hb
      have h:=yes b hb
      rw [disturb,y] at h
      exact xorSame h

theorem adaptiveCollision (T : Table) (P : Plan w) (no : Empty T n w)
    (distinct : Different T n w) (few : count T n P<n) :
    ∃ U,Single U n w ∧ run T n P=run U n P ∧
      ∀ j,j<count T n P → see T (requests T n P j) n w=see U (requests T n P j) n w := by
  obtain ⟨z,live,zero⟩:=nullMask (requests T n P) n (count T n P) few
  obtain ⟨u,good⟩:=oneChanged T no distinct z live
  have same : ∀ j,j<count T n P →
      see T (requests T n P j) n w=see (disturb T z u) (requests T n P j) n w :=
    fun j hj=>blind T z u _ (zero j hj)
  exact ⟨_,good,replayPlan _ _ _ same,same⟩

theorem adaptiveCost (T : Table) (P : Plan w) (no : Empty T n w)
    (distinct : Different T n w) (reject : run T n P=false)
    (accept : ∀ U,Single U n w → run U n P=true) :
    n≤count T n P := by
  cases Nat.lt_or_ge (count T n P) n with
  | inr done => exact done
  | inl few =>
    obtain ⟨U,yes,hit,_⟩:=adaptiveCollision T P no distinct few
    rw [reject,accept U yes] at hit
    contradiction

def rowMask (i j : Nat) := if j=i then true else false

theorem rowBefore (u : Mask) {i n : Nat} (le : n≤i) :
    dot (rowMask i) u n=false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,ih (Nat.le_trans (Nat.le_succ _) le),rowMask,ite_eq_right (Nat.ne_of_lt le)]
    rfl

theorem rowRead (u : Mask) {i n : Nat} (lt : i<n) :
    dot (rowMask i) u n=u i := by
  induction lt with
  | refl =>
    rw [dot,rowBefore _ (Nat.le_refl _),rowMask,ite_eq_left rfl]
    cases u i <;> rfl
  | @step j h ih =>
    rw [dot,ih,rowMask,ite_eq_right (Ne.symm (Nat.ne_of_lt h))]
    cases u i <;> rfl

def isEmpty : (w : Nat) → Packing w → Bool
  | 0,_ => true
  | k+1,b => if b.2 then false else isEmpty k b.1

theorem emptyIff (u : Mask) (w : Nat) :
    isEmpty w (pack u w)=true ↔ ∀ j,j<w → u j=false := by
  induction w with
  | zero => exact ⟨(fun _ _ h=>nomatch h),fun _=>rfl⟩
  | succ k ih =>
    change (if u k then false else isEmpty k (pack u k))=true ↔ _
    cases h:u k with
    | true =>
      constructor
      · intro e;contradiction
      · intro z
        have bad:=(z k (Nat.lt_succ_self _)).symm.trans h
        contradiction
    | false =>
      constructor
      · intro e i hi
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl t => exact ih.mp e i t
        | inr t => rw [t,h]
      · intro z
        exact ih.mpr fun i hi=>z i (Nat.lt_trans hi (Nat.lt_succ_self _))

theorem rowZero (T : Table) {i : Nat} (lt : i<n) :
    isEmpty w (see T (rowMask i) n w)=true ↔ ZeroRow T w i := by
  have same : see T (rowMask i) n w=pack (T i) w :=
    samePack _ _ w (fun b _=>rowRead (fun j=>T j b) lt)
  rw [same]
  exact emptyIff _ _

def scan (w : Nat) : Nat → Plan w
  | 0 => .stop false
  | k+1 => .ask (rowMask k) fun v=> if isEmpty w v then .stop true else scan w k

theorem scanCost (T : Table) (n w k : Nat) : count T n (scan w k)≤k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [scan,count]
    apply Nat.succ_le_succ
    split
    · exact Nat.zero_le _
    · exact ih

theorem scanCorrect (T : Table) (le : k≤n) :
    run T n (scan w k)=true ↔ ∃ i,i<k ∧ ZeroRow T w i := by
  induction k with
  | zero =>
    constructor
    · intro e; contradiction
    · rintro ⟨_,h,_⟩;nomatch h
  | succ k ih =>
    rw [scan,run]
    split
    · next h => exact ⟨fun _=>⟨k,Nat.lt_succ_self _,(rowZero T le).mp h⟩,fun _=>rfl⟩
    · next h =>
      have old:=ih (Nat.le_trans (Nat.le_succ _) le)
      constructor
      · intro yes
        obtain ⟨i,lt,z⟩:=old.mp yes
        exact ⟨i,Nat.lt_trans lt (Nat.lt_succ_self _),z⟩
      · rintro ⟨i,lt,z⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
        | inl p => exact old.mpr ⟨i,p,z⟩
        | inr p =>
          rw [p] at z
          exact False.elim (h ((rowZero T le).mpr z))

theorem parityOptimum (T : Table) (no : Empty T n w) (distinct : Different T n w) :
    count T n (scan w n)=n ∧
    (∀ U,count U n (scan w n)≤n ∧
      (run U n (scan w n)=true ↔ ∃ i,i<n ∧ ZeroRow U w i)) ∧
    ∀ P : Plan w,run T n P=false → (∀ U, Single U n w → run U n P=true) → n≤count T n P := by
  refine ⟨Nat.le_antisymm (scanCost _ _ _ _) ?_,fun U=>⟨scanCost _ _ _ _,scanCorrect U (Nat.le_refl _)⟩,
    fun P=>adaptiveCost T P no distinct⟩
  apply adaptiveCost T _ no distinct
  · cases h:run T n (scan w n) with
    | false => rfl
    | true =>
      obtain ⟨i,u,v⟩:=(scanCorrect T (Nat.le_refl _)).mp h
      exact False.elim (no _ u v)
  · rintro U ⟨i,l,p,_⟩
    exact (scanCorrect U (Nat.le_refl _)).mpr ⟨i,l,p⟩

end Astra69Parity

-- Dependencies follow.
#print axioms Astra69Parity.mixBit
#print axioms Astra69Parity.dotMix
#print axioms Astra69Parity.sameDot
#print axioms Astra69Parity.dotPut
#print axioms Astra69Parity.dotSwap
#print axioms Astra69Parity.dotClear
#print axioms Astra69Parity.seek
#print axioms Astra69Parity.skipped
#print axioms Astra69Parity.freeColumn
#print axioms Astra69Parity.nullMask
#print axioms Astra69Parity.samePack
#print axioms Astra69Parity.replayPlan
#print axioms Astra69Parity.blind
#print axioms Astra69Parity.xorSame
#print axioms Astra69Parity.oneChanged
#print axioms Astra69Parity.adaptiveCollision
#print axioms Astra69Parity.adaptiveCost
#print axioms Astra69Parity.rowBefore
#print axioms Astra69Parity.rowRead
#print axioms Astra69Parity.emptyIff
#print axioms Astra69Parity.rowZero
#print axioms Astra69Parity.scanCost
#print axioms Astra69Parity.scanCorrect
#print axioms Astra69Parity.parityOptimum

/-
  The norm has to work over first order coefficients. In particular
  it cannot cancel an arbitrary nonzero element. Only ring laws follow.
-/
namespace R70Norm
structure Ring (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  aa : ∀ a b c, add (add a b) c = add a (add b c)
  ac : ∀ a b, add a b = add b a
  az : ∀ a, add a zero = a
  an : ∀ a, add a (neg a) = zero
  ma : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mc : ∀ a b, mul a b = mul b a
  mz : ∀ a, mul a zero = zero
  mo : ∀ a, mul a one = a
  ld : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

variable {F : Type} (K : Ring F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

def fieldRing (D : Astra69Sections.Domain F) : Ring F :=
  ⟨D.zero,D.one,D.add,D.neg,D.mul,D.aa,D.ac,D.az,D.an,D.ma,D.mc,D.mz,D.mo,D.ld⟩

theorem zeroSum (a : F) : 𝟘 ⊞ a=a := (K.ac _ _).trans (K.az _)
theorem zeroMul (a : F) : 𝟘 ⊠ a=𝟘 := (K.mc _ _).trans (K.mz _)
theorem unitMul (a : F) : 𝟙 ⊠ a=a := (K.mc _ _).trans (K.mo _)
theorem negSum (a : F) : ∼a ⊞ a=𝟘 := (K.ac _ _).trans (K.an _)
theorem removeSum {a b c : F} (h : a ⊞ b=a ⊞ c) : b=c := by
  have q:=congrArg (K.add (∼a)) h
  rw [← K.aa,← K.aa,negSum,zeroSum,zeroSum] at q
  exact q
theorem exchangeAdd (a b c : F) : a ⊞ (b ⊞ c)=b ⊞ (a ⊞ c) := by
  rw [← K.aa,K.ac a b,K.aa]
theorem exchangeMul (a b c : F) : a ⊠ (b ⊠ c)=b ⊠ (a ⊠ c) := by
  rw [← K.ma,K.mc a b,K.ma]
theorem distribute (a b c : F) : (a ⊞ b) ⊠ c=a ⊠ c ⊞ b ⊠ c := by
  rw [K.mc,K.ld,K.mc c a,K.mc c b]
theorem additiveZero : ∼𝟘=𝟘 := (zeroSum K _).symm.trans (K.an _)
theorem negateMul (x y : F) : (∼x) ⊠ y= ∼(x ⊠ y) := by
  apply removeSum K (a:=x ⊠ y)
  rw [← distribute,K.an,zeroMul,K.an]
theorem timesNeg (x y : F) : x ⊠ ∼y= ∼(x ⊠ y) := by
  rw [K.mc,negateMul,K.mc]
theorem negateTwice (x : F) : ∼(∼x)=x :=
  removeSum K ((K.an (∼x)).trans (negSum K x).symm)
theorem moveNeg (x y : F) : ∼(x ⊞ y)= ∼x ⊞ ∼y := by
  have h (a : F) : (∼𝟙) ⊠ a= ∼a := (negateMul K _ _).trans (congrArg K.neg (unitMul K _))
  rw [← h,K.ld,h,h]
theorem diffEq {x y : F} : x ⊞ ∼y=𝟘 ↔ x=y := by
  constructor
  · intro e
    exact removeSum K ((K.ac _ _).trans (e.trans (negSum K _).symm))
  · intro e
    rw [e,K.an]

-- A concrete coefficient sequence, stored low coefficient first.
inductive Coefs (F : Type) where
  | last (c : F)
  | more (c : F) (tail : Coefs F)

def deg : Coefs F → Nat
  | .last _ => 0
  | .more _ f => deg f+1

def eval (x : F) : Coefs F → F
  | .last c => c
  | .more c f => c ⊞ x ⊠ eval x f

def plusC : Coefs F → Coefs F → Coefs F
  | .last c, .last d => .last (c ⊞ d)
  | .last c, .more d g => .more (c ⊞ d) g
  | .more c f, .last d => .more (c ⊞ d) f
  | .more c f, .more d g => .more (c ⊞ d) (plusC f g)

def negC : Coefs F → Coefs F
  | .last c => .last (∼c)
  | .more c f => .more (∼c) (negC f)
def scaleC (a : F) : Coefs F → Coefs F
  | .last c => .last (a ⊠ c)
  | .more c f => .more (a ⊠ c) (scaleC a f)
def timesC (g : Coefs F) : Coefs F → Coefs F
  | .last a => scaleC K a g
  | .more a f => plusC K (scaleC K a g) (.more 𝟘 (timesC g f))

theorem evalPlus (x : F) (f g : Coefs F) :
    eval K x (plusC K f g)=eval K x f ⊞ eval K x g := by
  induction f generalizing g with
  | last c =>
    cases g with
    | last d => rfl
    | more d v => exact K.aa _ _ _
  | more c f ih =>
    cases g with
    | last d =>
      change (c ⊞ d) ⊞ (x ⊠ eval K x f)=c ⊞ x ⊠ eval K x f ⊞ d
      rw [K.aa,K.ac d,← K.aa]
    | more d v =>
      dsimp only [plusC,eval]
      rw [ih,K.ld,K.aa,exchangeAdd K d,← K.aa]
theorem evalNeg (x : F) (f : Coefs F) : eval K x (negC K f)= ∼(eval K x f) := by
  induction f with
  | last => rfl
  | more u f ih => rw [negC,eval,ih,timesNeg,eval,moveNeg]
theorem evalScale (a x : F) (f : Coefs F) :
    eval K x (scaleC K a f)=a ⊠ eval K x f := by
  induction f with
  | last => rfl
  | more u f ih => rw [scaleC,eval,ih,exchangeMul K x a,eval,K.ld]
theorem evalTimes (x : F) (f g : Coefs F) :
    eval K x (timesC K g f)=eval K x f ⊠ eval K x g := by
  induction f with
  | last a => exact evalScale K a x g
  | more u f ih => rw [timesC,evalPlus,evalScale,eval,zeroSum,ih,eval,distribute,K.ma]

-- A single straight line program interpreted over scalars or coefficient sequences.
structure Ops (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F

def ops : Ops F := ⟨𝟘,𝟙,K.add,K.neg,K.mul⟩
def polyOps : Ops (Coefs F) :=
  ⟨.last 𝟘,.last 𝟙,plusC K,negC K,fun a b=>timesC K b a⟩

structure Map {A B : Type} (S : Ops A) (T : Ops B) (f : A → B) : Prop where
  z : f S.zero=T.zero
  o : f S.one=T.one
  add : ∀ a b,f (S.add a b)=T.add (f a) (f b)
  neg : ∀ a,f (S.neg a)=T.neg (f a)
  mul : ∀ a b,f (S.mul a b)=T.mul (f a) (f b)

theorem evalMap (x : F) : Map (polyOps K) (ops K) (eval K x) :=
  ⟨rfl,rfl,evalPlus K x,evalNeg K x,evalTimes K x⟩

end R70Norm


namespace R70Norm
variable {F A B : Type}
-- a U^2 - m U + c. In the scaled basis Y = a U, Y^2 = m Y - a c.
structure Quad (F : Type) where
  a : F
  m : F
  c : F

structure State (F : Type) where
  scale : F
  v : F
  u : F
  res : F

def mapState (f : A → B) (s : State A) : State B :=
  ⟨f s.scale,f s.v,f s.u,f s.res⟩
def mapQuad (f : A → B) (q : Quad A) : Quad B := ⟨f q.a,f q.m,f q.c⟩

section
variable (O : Ops F)
local infixl:65 " ⊞ " => O.add
local infixl:70 " ⊠ " => O.mul
local prefix:max "∼" => O.neg

def atQuadratic (q : Quad F) (r : F) :=
  q.a ⊠ (r ⊠ r) ⊞ q.c ⊞ ∼(q.m ⊠ r)
def sec (b s z : F) : Quad F :=
  let t:=s ⊞ ∼z
  let w:=s ⊠ z
  let m:=w ⊠ (s ⊞ z) ⊞ (b ⊞ b)
  ⟨t ⊠ t,m ⊞ m,w ⊠ w ⊞ ∼(((b ⊞ b) ⊞ (b ⊞ b)) ⊠ (s ⊞ z))⟩

def grow (q : Quad F) (d : F) (h : State F) : State F :=
  let s:=q.a ⊠ h.scale
  let v:= ∼(q.c ⊠ (q.a ⊠ h.u))
  let u:=h.v ⊞ q.m ⊠ h.u
  ⟨s,s ⊠ d ⊞ v,u,s ⊠ (d ⊠ d) ⊞ d ⊠ (v ⊞ v ⊞ q.m ⊠ u) ⊞ q.c ⊠ h.res⟩

def program (coef : A → F) (q : Quad F) : Coefs A → State F
  | .last d => ⟨O.one,coef d,O.zero,coef d ⊠ coef d⟩
  | .more d f => grow O q (coef d) (program coef q f)
end

variable {S : Ops A} {T : Ops B} {f : A → B}
theorem mapSec (p : Map S T f) (b s z : A) :
    mapQuad f (sec S b s z)=sec T (f b) (f s) (f z) := by
  simp only [mapQuad,sec,p.mul,p.add,p.neg,-eq_self]
  rfl
theorem mapGrow (p : Map S T f) (q : Quad A) (d : A) (h : State A) :
    mapState f (grow S q d h)=grow T (mapQuad f q) (f d) (mapState f h) := by
  simp only [grow,mapState,mapQuad,p.mul,p.add,p.neg,-eq_self]
  rfl
theorem mapProgram (p : Map S T f) (coef : F → A) (coef' : F → B)
    (same : ∀ d,f (coef d)=coef' d) (q : Quad A) (g : Coefs F) :
    mapState f (program S coef q g)=program T coef' (mapQuad f q) g := by
  induction g with
  | last d =>
    simp only [program,mapState,p.mul,p.o,p.z,same,-eq_self]
    rfl
  | more d g ih => rw [program,mapGrow p,same,ih,program]

variable (K : Ring F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

def transport (b s : F) (g : Coefs F) : Coefs F :=
  (program (polyOps K) Coefs.last
    (sec (polyOps K) (.last b) (.last s) (.more 𝟘 (.last 𝟙))) g).res

def run (q : Quad F) (g : Coefs F) := program (ops K) id q g

theorem transportAt (b s z : F) (g : Coefs F) :
    eval K z (transport K b s g)=(run K (sec (ops K) b s z) g).res := by
  have h:=mapProgram (evalMap K z) Coefs.last id (fun _=>rfl)
    (sec (polyOps K) (.last b) (.last s) (.more 𝟘 (.last 𝟙))) g
  have i : eval K z (.more 𝟘 (.last 𝟙))=z := by
    change 𝟘 ⊞ z ⊠ 𝟙=z
    rw [K.mo,zeroSum]
  rw [mapSec (evalMap K z),i] at h
  exact congrArg State.res h

def quadraticNorm (q : Quad F) (v u : F) :=
  v ⊠ v ⊞ q.m ⊠ (v ⊠ u) ⊞ q.c ⊠ (q.a ⊠ (u ⊠ u))
def valPair (x : F) (h : State F) := h.v ⊞ x ⊠ h.u
def powA (a : F) : Nat → F
  | 0 => 𝟙
  | n+1 => a ⊠ powA a n

theorem programScale (q : Quad F) (g : Coefs F) :
    (run K q g).scale=powA K q.a (deg g) := by
  induction g with
  | last => rfl
  | more d f ih => exact congrArg (K.mul q.a) ih

theorem distributeFour (a b c d : F) :
    (a ⊞ b) ⊞ (c ⊞ d)=(a ⊞ c) ⊞ (b ⊞ d) := by
  rw [K.aa,exchangeAdd K b,← K.aa]
theorem cleanSum (a b c : F) : (a ⊞ ∼b) ⊞ (b ⊞ c)=a ⊞ c := by
  rw [K.aa,← K.aa (∼b),negSum,zeroSum]
theorem normTimesY (q : Quad F) (v u : F) :
    quadraticNorm K q (∼(q.c ⊠ (q.a ⊠ u))) (v ⊞ q.m ⊠ u)=
    q.a ⊠ (q.c ⊠ quadraticNorm K q v u) := by
  let p:=q.c ⊠ (q.a ⊠ u)
  let t:=v ⊞ q.m ⊠ u
  have e : q.m ⊠ ((∼p) ⊠ t) ⊞ q.c ⊠ (q.a ⊠ (t ⊠ t)) = q.c ⊠ (q.a ⊠ (v ⊠ t)) := by
    have eq : q.m ⊠ ((∼p) ⊠ t)= ∼(q.c ⊠ (q.a ⊠ ((q.m ⊠ u) ⊠ t))) := by
      unfold p
      rw [negateMul,timesNeg,K.ma,K.ma,exchangeMul K q.m q.c,exchangeMul K q.m q.a,K.ma]
    rw [eq]
    have h : t ⊠ t=v ⊠ t ⊞ (q.m ⊠ u) ⊠ t := distribute K v (q.m ⊠ u) t
    rw [h,K.ld q.a,K.ld q.c,K.ac (q.c ⊠ (q.a ⊠ (v ⊠ t))),← K.aa,negSum,zeroSum]
  change (∼p) ⊠ ∼p ⊞ q.m ⊠ ((∼p) ⊠ t) ⊞ q.c ⊠ (q.a ⊠ (t ⊠ t))=_
  rw [K.aa,e,negateMul,timesNeg,negateTwice]
  have h : p ⊠ p=q.c ⊠ (q.a ⊠ (q.c ⊠ (q.a ⊠ (u ⊠ u)))) := by
    unfold p
    rw [K.ma,K.ma,exchangeMul K u q.c,exchangeMul K u q.a]
  rw [h,K.ac,← K.ld,← K.ld]
  unfold t quadraticNorm
  rw [K.ld v,exchangeMul K v q.m,exchangeMul K q.a q.c]

theorem normPlusScalar (q : Quad F) (v u x : F) :
    quadraticNorm K q (x ⊞ v) u=
    x ⊠ x ⊞ x ⊠ (v ⊞ v ⊞ q.m ⊠ u) ⊞ quadraticNorm K q v u := by
  unfold quadraticNorm
  simp only [K.ld,exchangeMul,K.mc,K.aa,K.ac,exchangeAdd,-eq_self]
  rfl

theorem homogeneousNorm (q : Quad F) (g : Coefs F) :
    let h:=run K q g
    quadraticNorm K q h.v h.u=h.scale ⊠ h.res := by
  induction g with
  | last a =>
    change quadraticNorm K q a 𝟘=𝟙 ⊠ (a ⊠ a)
    rw [quadraticNorm,K.mz,K.mz,K.mz,K.mz,K.mz,K.az,K.az,unitMul]
  | more d f ih =>
    let h:=run K q f
    let s:=q.a ⊠ h.scale
    let v:= ∼(q.c ⊠ (q.a ⊠ h.u))
    let u:=h.v ⊞ q.m ⊠ h.u
    change quadraticNorm K q (s ⊠ d ⊞ v) u=
      s ⊠ (s ⊠ (d ⊠ d) ⊞ d ⊠ (v ⊞ v ⊞ q.m ⊠ u) ⊞ q.c ⊠ h.res)
    have x : quadraticNorm K q v u=s ⊠ (q.c ⊠ h.res) := by
      change quadraticNorm K q h.v h.u=h.scale ⊠ h.res at ih
      unfold v u s
      rw [normTimesY,ih,exchangeMul K q.c h.scale,← K.ma]
    rw [normPlusScalar,x,K.ld s,K.ld s (s ⊠ _),K.ma s d,K.ma s d,exchangeMul K d s]

theorem quadraticNormRecurrence (q : Quad F) (g : Coefs F) :
    let h:=run K q g
    quadraticNorm K q h.v h.u=powA K q.a (deg g) ⊠ h.res := by
  rw [← programScale K q g]
  exact homogeneousNorm K q g

end R70Norm


namespace R70Norm
variable {F : Type} (K : Ring F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

def companion (q : Quad F) (r : F) := q.m ⊞ ∼(q.a ⊠ r)

theorem splitCoefficients {q : Quad F} {r : F} (h : atQuadratic (ops K) q r=𝟘) :
    q.m=q.a ⊠ r ⊞ companion K q r ∧ q.c=r ⊠ companion K q r := by
  have m : q.m=q.a ⊠ r ⊞ companion K q r := by
    rw [companion,exchangeAdd,K.an,K.az]
  have e:= (diffEq K (x:=q.a ⊠ (r ⊠ r) ⊞ q.c) (y:=q.m ⊠ r)).mp h
  rw [m,distribute,K.ma,K.mc (companion _ _ _)] at e
  exact ⟨m,removeSum K e⟩

theorem timesRoot {q : Quad F} {x y : F} (u v : F)
    (tr : q.m=x ⊞ y) (prod : q.c ⊠ q.a=x ⊠ y) :
    ∼(q.c ⊠ (q.a ⊠ u)) ⊞ x ⊠ (v ⊞ q.m ⊠ u)=x ⊠ (v ⊞ x ⊠ u) := by
  rw [← K.ma,prod,K.ma,tr,distribute K x y u]
  rw [K.ld x v,K.ld x (x ⊠ u),K.ac (x ⊠ (x ⊠ u)),exchangeAdd K (x ⊠ v),
      ← K.aa,negSum,zeroSum,K.ld]

theorem pairStep {q : Quad F} {x y : F} (d : F) (h : State F)
    (tr : q.m=x ⊞ y) (prod : q.c ⊠ q.a=x ⊠ y) :
    valPair K x (grow (ops K) q d h)=q.a ⊠ h.scale ⊠ d ⊞ x ⊠ valPair K x h := by
  change (q.a ⊠ h.scale ⊠ d ⊞ ∼(q.c ⊠ (q.a ⊠ h.u))) ⊞ x ⊠ (h.v ⊞ q.m ⊠ h.u)=_
  rw [K.aa,timesRoot K h.u h.v tr prod]
  rfl

theorem tracePair {q : Quad F} {x y : F} (h : State F)
    (tr : q.m=x ⊞ y) (prod : q.c ⊠ q.a=x ⊠ y) :
    let v:= ∼(q.c ⊠ (q.a ⊠ h.u))
    let u:=h.v ⊞ q.m ⊠ h.u
    v ⊞ v ⊞ q.m ⊠ u=x ⊠ valPair K x h ⊞ y ⊠ valPair K y h := by
  have k:=timesRoot K h.u h.v (tr.trans (K.ac x y)) (prod.trans (K.mc x y))
  dsimp only [valPair]
  rw [← timesRoot K h.u h.v tr prod,← k,distributeFour K _ (x ⊠ _),← distribute,← tr]

theorem tiedProduct (a b c r d k : F) :
    a ⊠ (d ⊠ d) ⊞ d ⊠ (r ⊠ (a ⊠ b) ⊞ c ⊠ k) ⊞ (r ⊠ c) ⊠ (b ⊠ k)=
      (d ⊞ r ⊠ b) ⊠ (a ⊠ d ⊞ c ⊠ k) := by
  simp only [K.ld,K.ma,exchangeMul,K.mc,K.aa,K.ac,exchangeAdd,-eq_self]
  rfl

/-- Normalized resultant at a root. No inversion of the leading
    coefficient is needed, even over a ring with zero divisors. -/
theorem rootFactor {q : Quad F} {r : F} (h : atQuadratic (ops K) q r=𝟘) (f : Coefs F) :
    let s:=run K q f
    valPair K (q.a ⊠ r) s=s.scale ⊠ eval K r f ∧
    s.res=eval K r f ⊠ valPair K (companion K q r) s := by
  let x:=q.a ⊠ r
  let y:=companion K q r
  obtain ⟨tr,c⟩:=splitCoefficients K h
  have prod : q.c ⊠ q.a=x ⊠ y := by
    unfold x y
    rw [c,K.mc _ q.a,← K.ma]
  induction f with
  | last d =>
    change d ⊞ x ⊠ 𝟘=𝟙 ⊠ d ∧ d ⊠ d=d ⊠ (d ⊞ y ⊠ 𝟘)
    rw [K.mz,K.mz,K.az,unitMul]
    exact ⟨rfl,rfl⟩
  | more d f ih =>
    let s:=run K q f
    let a:=q.a ⊠ s.scale
    let g:=eval K r f
    change valPair K x s=s.scale ⊠ g ∧ s.res=g ⊠ valPair K y s at ih
    change valPair K x (grow (ops K) q d s)=a ⊠ (d ⊞ r ⊠ g) ∧
      (grow (ops K) q d s).res=(d ⊞ r ⊠ g) ⊠ valPair K y (grow (ops K) q d s)
    have step : x ⊠ valPair K x s=r ⊠ (a ⊠ g) := by
      rw [ih.1]
      unfold x a
      rw [K.ma,K.ma q.a s.scale,exchangeMul K q.a r]
    constructor
    · rw [pairStep K d s tr prod,step,K.ld a d,exchangeMul K r a]
    · rw [pairStep K d s (tr.trans (K.ac _ _)) (prod.trans (K.mc _ _))]
      change a ⊠ (d ⊠ d) ⊞ d ⊠
        ((∼(q.c ⊠ (q.a ⊠ s.u))) ⊞ ∼(q.c ⊠ (q.a ⊠ s.u)) ⊞ q.m ⊠ (s.v ⊞ q.m ⊠ s.u)) ⊞
        q.c ⊠ s.res=_
      have z:=tracePair K s tr prod
      dsimp only at z
      rw [z,step,c,ih.2]
      exact tiedProduct K _ _ _ _ _ _

theorem zeroAtRoot {q : Quad F} {r : F} (h : atQuadratic (ops K) q r=𝟘)
    {f : Coefs F} (z : eval K r f=𝟘) : (run K q f).res=𝟘 := by
  rw [(rootFactor K h f).2,z,zeroMul]

theorem transportedZero {b s z r : F} (h : atQuadratic (ops K) (sec (ops K) b s z) r=𝟘)
    {f : Coefs F} (u : eval K r f=𝟘) : eval K z (transport K b s f)=𝟘 := by
  rw [transportAt]
  exact zeroAtRoot K h u

theorem secLinear (b s z r : F) :
    eval K z (transport K b s (.more (∼r) (.last 𝟙)))=
      atQuadratic (ops K) (sec (ops K) b s z) r := by
  rw [transportAt]
  generalize sec (ops K) b s z=q
  change (q.a ⊠ 𝟙) ⊠ (∼r ⊠ ∼r) ⊞
    ∼r ⊠ (∼(q.c ⊠ (q.a ⊠ 𝟘)) ⊞ ∼(q.c ⊠ (q.a ⊠ 𝟘)) ⊞ q.m ⊠ (𝟙 ⊞ q.m ⊠ 𝟘)) ⊞
    q.c ⊠ (𝟙 ⊠ 𝟙)=q.a ⊠ (r ⊠ r) ⊞ q.c ⊞ ∼(q.m ⊠ r)
  have rr : ∼r ⊠ ∼r=r ⊠ r := by rw [negateMul K r,timesNeg K r,negateTwice]
  rw [K.mo,rr,K.mz,K.mz,additiveZero,K.az,
      K.mz,K.az,K.mo,zeroSum,K.mo,K.mo,negateMul,K.mc r q.m,K.aa,K.aa,K.ac q.c]
end R70Norm


namespace R70Degree
open Astra69Sections
open R70Norm (Coefs Quad State fieldRing ops sec grow run eval transport deg)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

def params (b s z : F) := sec (ops (fieldRing K)) b s z
def coeffState (b s : F) (g : Coefs F) (z : F) := run (fieldRing K) (params K b s z) g
def aw (b s : F) (g : Coefs F) (z : F) := (params K b s z).a ⊠ (coeffState K b s g z).u
def nextU (b s : F) (g : Coefs F) (z : F) :=
  (coeffState K b s g z).v ⊞ (params K b s z).m ⊠ (coeffState K b s g z).u

theorem highA (b s : F) : Lead K 2 (fun z=>(params K b s z).a) 𝟙 := by
  have p : Lead K 1 (fun z=>s ⊞ ∼z) (∼𝟙) := by
    exact ⟨s,fun _=> ∼𝟙,fun _=>rfl,fun z=>by rw [← nprod,K.mo]⟩
  have m:=prodLead K p p
  rw [nm,← nprod,nneg,K.mo] at m
  exact m

theorem highM (b s : F) : Lead K 2 (fun z=>(params K b s z).m) (two K s) := by
  have p : Lead K 1 (fun z=>s ⊞ z) 𝟙 :=
    ⟨s,fun _=>𝟙,fun _=>rfl,fun z=>by rw [K.mo]⟩
  have a:=prodLead K (scaleLead K (idLead K) s) p
  rw [K.mo,K.mo] at a
  have t:=keepLead K a (show Poly K 0 (fun _=>two K b) from ⟨_,fun _=>rfl⟩) (by decide)
  exact sumLead K t t

theorem highC (b s : F) : Lead K 2 (fun z=>(params K b s z).c) (sq K s) := by
  have p : Lead K 1 (fun z=>s ⊞ z) 𝟙 :=
    ⟨s,fun _=>𝟙,fun _=>rfl,fun z=>by rw [K.mo]⟩
  have a:=scaleLead K (idLead K) s
  rw [K.mo] at a
  exact keepLead K (prodLead K a a) ⟨_,negateLead K (scaleLead K p (four K b))⟩ (by decide)

def Cap (b s : F) (g : Coefs F) (w k : F) :=
  let d:=2*deg g
  let h:=coeffState K b s g
  Lead K d (fun z=>(h z).scale) 𝟙 ∧
  Lead K d (aw K b s g) w ∧
  Lead K d (nextU K b s g) k ∧
  Lead K d (fun z=>(h z).res) (sq K (eval (fieldRing K) s g)) ∧
  sub K k (s ⊠ w)=eval (fieldRing K) s g

theorem nextHead (s x k w : F) :
    sub K (x ⊞ ∼(sq K s ⊠ w) ⊞ two K s ⊠ k) (s ⊠ k)=
      x ⊞ s ⊠ sub K k (s ⊠ w) := by
  let S:=Expr.idx 0
  let X:=Expr.idx 1
  let T:=Expr.idx 2
  let W:=Expr.idx 3
  exact identity K (vars s x k w 𝟘 𝟘 𝟘 𝟘)
    (X-qE S*W+twiceE S*T-S*T) (X+S*(T-S*W)) rfl

theorem normHead (s x k w : F) :
    (x ⊠ x ⊞ x ⊠ (∼(sq K s ⊠ w) ⊞ ∼(sq K s ⊠ w) ⊞ two K s ⊠ k) ⊞
      sq K s ⊠ sq K (sub K k (s ⊠ w)))=sq K (x ⊞ s ⊠ sub K k (s ⊠ w)) := by
  let S:=Expr.idx 0
  let X:=Expr.idx 1
  let T:=Expr.idx 2
  let W:=Expr.idx 3
  exact identity K (vars s x k w 𝟘 𝟘 𝟘 𝟘)
    (X*X+X*(-(qE S*W)+ -(qE S*W)+twiceE S*T)+qE S*qE (T-S*W)) (qE (X+S*(T-S*W))) rfl

theorem capStep {b s w k : F} {g : Coefs F} (p : Cap K b s g w k) (x : F) :
    Cap K b s (.more x g) k (x ⊞ ∼(sq K s ⊠ w) ⊞ two K s ⊠ k) := by
  obtain ⟨sc,wa,kn,rr,eq⟩:=p
  have sa:=prodLead K (highA K b s) sc
  have wb:=prodLead K (highA K b s) kn
  have neg:=negateLead K (prodLead K (highC K b s) wa)
  have mt:=prodLead K (highM K b s) kn
  rw [K.mo] at sa
  rw [om] at wb
  have const (c : F) : Lead K (2+2*deg g)
      (fun z=>(params K b s z).a ⊠ (coeffState K b s g z).scale ⊠ c) c := by
    have a:=scaleLead K sa c
    rw [K.mo] at a
    exact copyLead K a (fun _=>K.mc _ _)
  have co:=sumLead K (sumLead K (const x) neg) mt
  have res:=sumLead K (sumLead K (const (x ⊠ x))
    (scaleLead K (sumLead K (sumLead K neg neg) mt) x)) (prodLead K (highC K b s) rr)
  have e : eval (fieldRing K) s (.more x g)=x ⊞ s ⊠ sub K k (s ⊠ w) := by
    rw [eq];rfl
  unfold Cap
  dsimp only
  rw [e,deg,Nat.mul_succ,Nat.add_comm (2*deg g),← normHead]
  rw [← eq] at res
  exact ⟨sa,wb,co,res,nextHead K _ _ _ _⟩

theorem allHeads (b s : F) (g : Coefs F) : ∃ w k,Cap K b s g w k := by
  induction g with
  | last x =>
    refine ⟨𝟘,x,fun _=>rfl,?_,?_,fun _=>rfl,?_⟩
    · exact fun z=>K.mz _
    · intro z
      change x ⊞ (params K b s z).m ⊠ 𝟘=x
      rw [K.mz,K.az]
    · change sub K x (s ⊠ 𝟘)=x
      rw [sub,K.mz,nzero,K.az]
  | more x g ih =>
    obtain ⟨w,k,p⟩:=ih
    exact ⟨_,_,capStep K p x⟩

theorem exactLeadingTerm (b s : F) (g : Coefs F) :
    Lead K (2*deg g) (fun z=>eval (fieldRing K) z (transport (fieldRing K) b s g))
      (sq K (eval (fieldRing K) s g)) := by
  obtain ⟨_,_,p⟩:=allHeads K b s g
  exact copyLead K p.2.2.2.1 (fun z=>R70Norm.transportAt (fieldRing K) b s z g)

theorem degreeDoubles {s : F} (b : F) (g : Coefs F) (live : eval (fieldRing K) s g≠𝟘) :
    Exact K (2*deg g) (fun z=>eval (fieldRing K) z (transport (fieldRing K) b s g)) :=
  ⟨_,prodNZ K live live,exactLeadingTerm K b s g⟩

theorem dropAtEndpoint {s : F} (b : F) (g : Coefs F) (hit : eval (fieldRing K) s g=𝟘)
    {j : Nat} (sz : 2*deg g=j+1) :
    Poly K j (fun z=>eval (fieldRing K) z (transport (fieldRing K) b s g)) := by
  have h:=exactLeadingTerm K b s g
  rw [sz,hit,sq,K.mz] at h
  exact lowerLead K h
end R70Degree


namespace R70Norm
variable {F A : Type} (K : Ring F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

-- Materialize a U and V + m U. Both have the same storage width as V.
-- In particular the zero U in the constant case needs no negative degree.
def encode (q : Quad F) (h : State F) : State F :=
  ⟨h.scale,q.a ⊠ h.u,h.v ⊞ q.m ⊠ h.u,h.res⟩

def step (O : Ops F) (q : Quad F) (d : F) (h : State F) : State F :=
  let s:=O.mul q.a h.scale
  let v:=O.neg (O.mul q.c h.v)
  let k:=O.mul q.m h.u
  ⟨s,O.mul q.a h.u,O.add (O.add (O.mul s d) v) k,
    O.add (O.add (O.mul s (O.mul d d)) (O.mul d (O.add (O.add v v) k))) (O.mul q.c h.res)⟩

def compact (O : Ops F) (embed : A → F) (q : Quad F) : Coefs A → State F
  | .last d => ⟨O.one,O.zero,embed d,O.mul (embed d) (embed d)⟩
  | .more d g => step O q (embed d) (compact O embed q g)

theorem compactCorrect (q : Quad F) (f : Coefs F) :
    compact (ops K) id q f=encode K q (run K q f) := by
  induction f with
  | last d =>
    change State.mk 𝟙 𝟘 d (d ⊠ d)=State.mk 𝟙 (q.a ⊠ 𝟘) (d ⊞ q.m ⊠ 𝟘) (d ⊠ d)
    rw [K.mz,K.mz,K.az]
  | more d f ih =>
    rw [compact,ih]
    rfl

theorem mapStep {S : Ops A} {T : Ops F} {f : A → F} (p : Map S T f)
    (q : Quad A) (d : A) (h : State A) :
    mapState f (step S q d h)=step T (mapQuad f q) (f d) (mapState f h) := by
  simp only [step,mapState,mapQuad,p.mul,p.add,p.neg,-eq_self]
  rfl

theorem mapCompact {B : Type} {S : Ops A} {T : Ops F} {f : A → F} (p : Map S T f)
    (coef : B → A) (coef' : B → F) (same : ∀ d,f (coef d)=coef' d)
    (q : Quad A) (g : Coefs B) :
    mapState f (compact S coef q g)=compact T coef' (mapQuad f q) g := by
  induction g with
  | last d =>
    simp only [compact,mapState,p.mul,p.o,p.z,same,-eq_self]
    rfl
  | more d g ih => rw [compact,mapStep p,same,ih,compact]

def shape (b s : F) := sec (polyOps K) (.last b) (.last s) (.more 𝟘 (.last 𝟙))
def stage (b s : F) (f : Coefs F) :=
  (compact (polyOps K) Coefs.last (shape K b s) f).res

theorem stageAt (b s z : F) (f : Coefs F) :
    eval K z (stage K b s f)=(run K (sec (ops K) b s z) f).res := by
  have h:=mapCompact (evalMap K z) Coefs.last id (fun _=>rfl) (shape K b s) f
  have i : eval K z (.more 𝟘 (.last 𝟙))=z := (congrArg (K.add 𝟘) (K.mo z)).trans (zeroSum K _)
  unfold shape at h
  rw [mapSec (evalMap K z),i,compactCorrect] at h
  exact congrArg State.res h

theorem stageZero {b s z r : F} (h : atQuadratic (ops K) (sec (ops K) b s z) r=𝟘)
    {f : Coefs F} (u : eval K r f=𝟘) : eval K z (stage K b s f)=𝟘 := by
  rw [stageAt]
  exact zeroAtRoot K h u

theorem degreeNegC (f : Coefs F) : deg (negC K f)=deg f := by
  induction f with
  | last => rfl
  | more d f ih => exact congrArg Nat.succ ih

theorem degreeScaleC (x : F) (f : Coefs F) : deg (scaleC K x f)=deg f := by
  induction f with
  | last => rfl
  | more d f ih => exact congrArg Nat.succ ih

theorem plusLeft {f g : Coefs F} (h : deg g≤deg f) : deg (plusC K f g)=deg f := by
  induction f generalizing g with
  | last d =>
    cases g with
    | last => rfl
    | more c v => exact False.elim (Nat.not_succ_le_zero _ h)
  | more c f ih =>
    cases g with
    | last => rfl
    | more d g => exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem plusRight {f g : Coefs F} (h : deg f≤deg g) : deg (plusC K f g)=deg g := by
  induction g generalizing f with
  | last d =>
    cases f with
    | last => rfl
    | more c v => exact False.elim (Nat.not_succ_le_zero _ h)
  | more c g ih =>
    cases f with
    | last => rfl
    | more d f => exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem degreeTimesC (g f : Coefs F) : deg (timesC K g f)=deg g+deg f := by
  induction f with
  | last d => exact degreeScaleC K d g
  | more d f ih =>
    rw [timesC,plusRight,deg,deg,ih,Nat.add_assoc]
    rw [degreeScaleC,deg,ih]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)

def Balanced (h : State (Coefs F)) (d : Nat) :=
  deg h.scale=d ∧ deg h.v=d ∧ deg h.u=d ∧ deg h.res=d

theorem widthAdd {f g : Coefs F} {n : Nat} (a : deg f=n) (b : deg g=n) :
    deg ((polyOps K).add f g)=n :=
  (plusLeft K (Nat.le_of_eq (b.trans a.symm))).trans a

theorem widthMul {f g : Coefs F} {n m : Nat} (a : deg f=n) (b : deg g=m) :
    deg ((polyOps K).mul f g)=m+n := by
  change deg (timesC K g f)=_
  rw [degreeTimesC,b,a]

theorem stepBalanced {h : State (Coefs F)} {d : Nat} (b s x : F)
    (good : Balanced h d) :
    Balanced (step (polyOps K) (shape K b s) (.last x) h) (d+2) := by
  obtain ⟨a,w,u,r⟩:=good
  have A : deg (shape K b s).a=2 := rfl
  have M : deg (shape K b s).m=2 := rfl
  have C : deg (shape K b s).c=2 := rfl
  have X : deg (Coefs.last x)=0 := rfl
  have p:=widthMul K A a
  have v:=(degreeNegC K _).trans (widthMul K C w)
  have k:=widthMul K M u
  have c:=widthMul K p X
  have e:=widthMul K p (widthMul K X X)
  rw [Nat.zero_add] at c e
  have m:=widthMul K X (widthAdd K (widthAdd K v v) k)
  rw [Nat.add_zero] at m
  exact ⟨p,widthMul K A u,widthAdd K (widthAdd K c v) k,
    widthAdd K (widthAdd K e m) (widthMul K C r)⟩

theorem stageBalanced (b s : F) (g : Coefs F) :
    Balanced (compact (polyOps K) Coefs.last (shape K b s) g) (2*deg g) := by
  induction g with
  | last d => exact ⟨rfl,rfl,rfl,rfl⟩
  | more d g ih => rw [deg,Nat.mul_succ];exact stepBalanced K _ _ _ ih

theorem stageWidth (b s : F) (g : Coefs F) : deg (stage K b s g)=2*deg g :=
  (stageBalanced K b s g).2.2.2

end R70Norm


namespace R70Motion
open Astra69Sections
open R70Norm (Ring Coefs Quad State ops sec atQuadratic run stage)
structure Dual (F : Type) where
  x : F
  d : F

variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

def fixed (x : F) : Dual F := ⟨x,𝟘⟩
def da (a b : Dual F) : Dual F := ⟨a.x ⊞ b.x,a.d ⊞ b.d⟩
def dn (a : Dual F) : Dual F := ⟨∼a.x,∼a.d⟩
def dm (a b : Dual F) : Dual F := ⟨a.x ⊠ b.x,a.d ⊠ b.x ⊞ a.x ⊠ b.d⟩

theorem dualEq {a b : Dual F} (u : a.x=b.x) (v : a.d=b.d) : a=b := by
  cases a;cases b
  dsimp only at u v
  cases u;cases v;rfl

theorem dualAssoc (a b c : Dual F) : dm K (dm K a b) c=dm K a (dm K b c) := by
  apply dualEq (K.ma _ _ _)
  dsimp only [dm]
  rw [rd,K.ld,K.ma,K.ma,K.ma,K.aa]

def dualRing : Ring (Dual F) where
  zero:=fixed K 𝟘
  one:=fixed K 𝟙
  add:=da K
  neg:=dn K
  mul:=dm K
  aa:=fun _ _ _=>dualEq (K.aa _ _ _) (K.aa _ _ _)
  ac:=fun _ _=>dualEq (K.ac _ _) (K.ac _ _)
  az:=fun _=>dualEq (K.az _) (K.az _)
  an:=fun _=>dualEq (K.an _) (K.an _)
  ma:=dualAssoc K
  mc:=by
    intro a b
    apply dualEq (K.mc _ _)
    dsimp only [dm]
    rw [K.mc a.d,K.mc a.x,K.ac]
  mz:=by
    intro a
    apply dualEq (K.mz _)
    dsimp only [dm,fixed]
    rw [K.mz,K.mz,K.az]
  mo:=by
    intro a
    apply dualEq (K.mo _)
    dsimp only [dm,fixed]
    rw [K.mo,K.mz,K.az]
  ld:=by
    intro a b c
    apply dualEq (K.ld _ _ _)
    dsimp only [dm,da]
    rw [K.ld,K.ld,scalarPair]

theorem dualZero {a : Dual F} : a=fixed K 𝟘 ↔ a.x=𝟘 ∧ a.d=𝟘 :=
  ⟨fun e=>⟨congrArg Dual.x e,congrArg Dual.d e⟩,fun e=>dualEq e.1 e.2⟩

-- A two dimensional input change, with an independent coefficient tag.
abbrev Plane (F : Type) := F → F → Dual F
def LinearJet (u : Plane F) :=
  ∃ x a b c : F,∀ h k,u h k=⟨x,a ⊞ b ⊠ h ⊞ c ⊠ k⟩

variable {u v : Plane F}
theorem fixedPlane (a : Dual F) : LinearJet K (fun _ _=>a) := by
  refine ⟨a.x,a.d,𝟘,𝟘,?_⟩
  intro h k
  rw [zm,zm,K.az,K.az]
theorem leftPlane (x : F) : LinearJet K (fun h _=>⟨x,h⟩) := by
  refine ⟨x,𝟘,𝟙,𝟘,?_⟩
  intro h k
  rw [om,za,zm,K.az]
theorem rightPlane (x t : F) : LinearJet K (fun _ k=>⟨x,t ⊠ k⟩) := by
  refine ⟨x,𝟘,𝟘,t,?_⟩
  intro h k
  rw [zm,K.az,za]

theorem planePlus (p : LinearJet K u) (q : LinearJet K v) :
    LinearJet K (fun h k=>da K (u h k) (v h k)) := by
  obtain ⟨x,a,b,c,P⟩:=p
  obtain ⟨y,d,e,f,Q⟩:=q
  refine ⟨x ⊞ y,a ⊞ d,b ⊞ e,c ⊞ f,?_⟩
  intro h k
  dsimp only
  rw [P,Q]
  refine dualEq ?_ ?_
  · rfl
  dsimp only [da]
  rw [scalarPair,scalarPair K a,rd,rd]
theorem planeNeg (p : LinearJet K u) :
    LinearJet K (fun h k=>dn K (u h k)) := by
  obtain ⟨x,a,b,c,P⟩:=p
  refine ⟨∼x,∼a,∼b,∼c,?_⟩
  intro h k
  dsimp only
  rw [P]
  refine dualEq ?_ ?_
  · rfl
  dsimp only [dn]
  have neg (r s : F) : ∼(r ⊞ s)= ∼r ⊞ ∼s := R70Norm.moveNeg (R70Norm.fieldRing K) r s
  rw [neg,neg,nm,nm]

theorem planeTimes (p : LinearJet K u) (q : LinearJet K v) :
    LinearJet K (fun h k=>dm K (u h k) (v h k)) := by
  obtain ⟨x,a,b,c,P⟩:=p
  obtain ⟨y,d,e,f,Q⟩:=q
  refine ⟨x ⊠ y,a ⊠ y ⊞ x ⊠ d,b ⊠ y ⊞ x ⊠ e,c ⊠ y ⊞ x ⊠ f,?_⟩
  intro h k
  dsimp only
  rw [P,Q]
  refine dualEq ?_ ?_
  · rfl
  dsimp only [dm]
  rw [rd,rd,K.ld,K.ld,scalarPair,scalarPair K (a ⊠ y),rd,rd,K.ma b,K.ma c,
      K.mc h y,K.mc k y,← K.ma b,← K.ma c,K.ma x e,K.ma x f]

def v0 (u : Plane F) := (u 𝟘 𝟘).x
def tag (u : Plane F) := (u 𝟘 𝟘).d
def dY (u : Plane F) := sub K (u 𝟙 𝟘).d (tag K u)
def dQ (u : Plane F) := sub K (u 𝟘 𝟙).d (tag K u)
theorem cancelRight (a b : F) : sub K (a ⊞ b) a=b := by
  rw [sub,K.ac a b,K.aa,K.an,K.az]

theorem actualPlane (p : LinearJet K u) (h k : F) :
    u h k=⟨v0 K u,tag K u ⊞ dY K u ⊠ h ⊞ dQ K u ⊠ k⟩ := by
  obtain ⟨x,a,b,c,P⟩:=p
  have t : u 𝟘 𝟘=⟨x,a⟩ := by rw [P,K.mz,K.mz,K.az,K.az]
  have l : u 𝟙 𝟘=⟨x,a ⊞ b⟩ := by rw [P,K.mo,K.mz,K.az]
  have r : u 𝟘 𝟙=⟨x,a ⊞ c⟩ := by rw [P,K.mo,K.mz,K.az]
  unfold dY dQ v0 tag
  rw [P h k,l,r,t]
  dsimp only
  rw [cancelRight,cancelRight]

theorem fromZero (p : LinearJet K u) {h k : F} (e : u h k=fixed K 𝟘) :
    v0 K u=𝟘 ∧ tag K u ⊞ dY K u ⊠ h ⊞ dQ K u ⊠ k=𝟘 := by
  rw [actualPlane K p] at e
  exact (dualZero K).mp e
end R70Motion


namespace R70Motion
open Astra69Sections
open R70Norm (Ring Coefs Quad State ops sec atQuadratic run stage)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

-- Derivative of the given syntax tree using the product rule.
def speed : Nat → Expr
  | 0 => 0
  | 1 => .idx 4
  | 2 => .idx 5
  | 3 => .idx 6
  | _+4 => 0

def tangentE : Expr → Expr
  | .zero => 0
  | .one => 0
  | .idx i => speed i
  | .neg a => -(tangentE a)
  | .add a b => tangentE a+tangentE b
  | .mul a b => tangentE a*b+a*tangentE b
def partialE (b u v z : Expr) := twiceE (qE (u-v)*z-midE b u v)

def equation (b : F) (p q r : Dual F) : Dual F :=
  atQuadratic (ops (dualRing K)) (sec (ops (dualRing K)) (fixed K b) p q) r

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem exactDifferential (b u v z du dv dz : F) :
    equation K b ⟨u,du⟩ ⟨v,dv⟩ ⟨z,dz⟩=
      ⟨semaev K b u v z,differential K b u v z du dv dz⟩ := by
  refine dualEq ?_ ?_
  · rfl
  let B:=Expr.idx 0
  let U:=Expr.idx 1
  let V:=Expr.idx 2
  let Z:=Expr.idx 3
  exact identity K (vars b u v z du dv dz 𝟘)
    (tangentE (fE B U V Z))
    (partialE B V Z U*(Expr.idx 4)+partialE B Z U V*(Expr.idx 5)+partialE B U V Z*(Expr.idx 6))
    (by decide +kernel +revert)

theorem rotateEquation (b : F) (p q r : Dual F) :
    equation K b p q r=equation K b q r p := by
  rw [exactDifferential K b p.x q.x r.x p.d q.d r.d,
    exactDifferential K b q.x r.x p.x q.d r.d p.d,symmetricCycle]
  refine dualEq ?_ ?_
  · rfl
  dsimp only [differential]
  exact (rotateSum K _ _ _).symm

def evalAt (f : Coefs (Dual F)) (x : F) : Plane F :=
  fun h _=>R70Norm.eval (dualRing K) ⟨x,h⟩ f

theorem formPlane (f : Coefs (Dual F)) (x : F) : LinearJet K (evalAt K f x) := by
  induction f with
  | last c => exact fixedPlane K c
  | more d f ih => exact planePlus K (fixedPlane K d) (planeTimes K (leftPlane K x) ih)

theorem oneChange (f : Coefs (Dual F)) (x h : F) :
    R70Norm.eval (dualRing K) ⟨x,h⟩ f=
      ⟨v0 K (evalAt K f x),tag K (evalAt K f x) ⊞ dY K (evalAt K f x) ⊠ h⟩ := by
  have m:=actualPlane K (formPlane K f x) h 𝟘
  rw [K.mz,K.az] at m
  exact m

def targetPlane (b : F) (f : Coefs (Dual F)) (z x y : F) : Plane F :=
  fun h k=>(run (dualRing K)
    (sec (ops (dualRing K)) (fixed K b) ⟨x,two K y ⊠ k⟩ ⟨z,h⟩) f).res

def QuadPlane (q : F → F → Quad (Dual F)) :=
  LinearJet K (fun h k=>(q h k).a) ∧ LinearJet K (fun h k=>(q h k).m) ∧
  LinearJet K (fun h k=>(q h k).c)
def StatePlane (q : F → F → State (Dual F)) :=
  LinearJet K (fun h k=>(q h k).scale) ∧ LinearJet K (fun h k=>(q h k).v) ∧
  LinearJet K (fun h k=>(q h k).u) ∧ LinearJet K (fun h k=>(q h k).res)

theorem fromSec (b x y z : F) :
    QuadPlane K (fun h k=>sec (ops (dualRing K)) (fixed K b) ⟨x,two K y ⊠ k⟩ ⟨z,h⟩) := by
  have s:=rightPlane K x (two K y)
  have w:=leftPlane K z
  have t:=planePlus K s (planeNeg K w)
  have sw:=planeTimes K s w
  have sm:=planePlus K s w
  have B:=fixedPlane K (fixed K b)
  have B2:=planePlus K B B
  have m:=planePlus K (planeTimes K sw sm) B2
  exact ⟨planeTimes K t t,planePlus K m m,
    planePlus K (planeTimes K sw sw) (planeNeg K (planeTimes K (planePlus K B2 B2) sm))⟩

theorem fromProgram {q : F → F → Quad (Dual F)} (p : QuadPlane K q) (f : Coefs (Dual F)) :
    StatePlane K (fun h k=>run (dualRing K) (q h k) f) := by
  induction f with
  | last c =>
    exact ⟨fixedPlane K (fixed K 𝟙),fixedPlane K c,fixedPlane K (fixed K 𝟘),
           fixedPlane K (dm K c c)⟩
  | more d g ih =>
    obtain ⟨a,m,c⟩:=p
    obtain ⟨s,v,u,r⟩:=ih
    have sa:=planeTimes K a s
    have l:=planeNeg K (planeTimes K c (planeTimes K a u))
    have w:=planePlus K v (planeTimes K m u)
    have D:=fixedPlane K d
    exact ⟨sa,planePlus K (planeTimes K sa D) l,w,
      planePlus K (planePlus K (planeTimes K sa (planeTimes K D D))
        (planeTimes K D (planePlus K (planePlus K l l) (planeTimes K m w)))) (planeTimes K c r)⟩

theorem resultPlane (b : F) (f : Coefs (Dual F)) (z x y : F) :
    LinearJet K (targetPlane K b f z x y) := (fromProgram K (fromSec K b x y z) f).2.2.2

end R70Motion


namespace R70Motion
open Astra69Sections
open R70Norm (Coefs ops sec atQuadratic run stage)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

structure Point (F : Type) where
  x : F
  y : F

def On (b : F) (P : Point F) := sq K P.y=cubic K b P.x
def input (P : Point F) (a : F) : Dual F := ⟨P.x,two K P.y ⊠ a⟩
def flip (P : Point F) : Point F := ⟨P.x,∼P.y⟩

theorem flipInput (P : Point F) (a : F) : input K (flip K P) (∼a)=input K P a := by
  refine dualEq ?_ ?_
  · rfl
  change two K (∼P.y) ⊠ ∼a=two K P.y ⊠ a
  rw [twoNeg,nm,← nprod,nneg]

variable {b u v z l c : F} {P Q R : Point F}

theorem reverseDiff {a b c : F} (eq : sub K a b=sub K a c) : b=c := by
  have h:=congrArg K.neg (acancel K eq)
  rw [nneg,nneg] at h
  exact h

theorem onThird (p : sq K (lineY K l c u)=cubic K b u)
    (sect : secant K u v=lineSecant K l c u v) (sum : u ⊞ v ⊞ z=sq K l) :
    sq K (lineY K l c z)=cubic K b z := by
  have e:=dividedSecants K u v z
  rw [sect,sum,← dividedLines K l c u v z] at e
  have k:=reverseDiff K e
  have h:=squareLineGap K l c u z
  rw [p,← k,← cubicGap K b] at h
  exact reverseDiff K h

theorem thirdDifferential (p : sq K (lineY K l c u)=cubic K b u)
    (q : sq K (lineY K l c v)=cubic K b v)
    (r : sq K (lineY K l c z)=cubic K b z)
    (sum : u ⊞ v ⊞ z=sq K l) (a d : F) :
    let i:=lineY K l c u
    let j:=lineY K l c v
    let k:=lineY K l c z
    differential K b u v z (two K i ⊠ a) (two K j ⊠ d) (two K (∼k) ⊠ (a ⊞ d))=𝟘 := by
  let i:=lineY K l c u
  let j:=lineY K l c v
  let k:=lineY K l c z
  have e:=(rotateSum K _ _ _).trans sum
  have h:=(rotateSum K _ _ _).trans e
  have neg : two K (∼k) ⊠ (a ⊞ d)=two K k ⊠ ∼(a ⊞ d) := by
    rw [twoNeg,nm,← nprod]
  dsimp only
  rw [neg,differential,pairGradient K q r e,pairGradient K r p h,pairGradient K p q sum,
    ← K.ma _ _ a,← K.ma _ _ d,← K.ma _ _ (∼(a ⊞ d))]
  change gradScale K i j k ⊠ a ⊞ gradScale K j k i ⊠ d ⊞ gradScale K k i j ⊠ ∼(a ⊞ d)=𝟘
  rw [sameGradient K i j k,sameGradient K j k i,← K.ld,← K.ld,K.an,K.mz]

def Line (P Q R : Point F) :=
  ∃ l c,P.y=lineY K l c P.x ∧ Q.y=lineY K l c Q.x ∧ R.y= ∼(lineY K l c R.x) ∧
      P.x ⊞ Q.x ⊞ R.x=sq K l

def Chord (P Q R : Point F) := P.x≠Q.x ∧ Line K P Q R

theorem onInverse (p : On K b P) : On K b (flip K P) := (minusSquare K P.y).trans p

theorem chordLifts (p : On K b P) (q : On K b Q) (join : Chord K P Q R) (a d : F) :
    On K b R ∧ equation K b (input K P a) (input K Q d) (input K R (a ⊞ d))=fixed K 𝟘 := by
  obtain ⟨ne,l,c,hp,hq,hr,w⟩:=join
  unfold On at p q ⊢
  rw [hp] at p
  rw [hq] at q
  have r:=onThird K p (lineAtTwo K p q ne) w
  refine ⟨by rw [hr,minusSquare,r],?_⟩
  unfold input
  rw [hp,hq,hr,exactDifferential,chordZero K p q w ne,thirdDifferential K p q r w a d]
  rfl

theorem interceptLaw (x y l : F) : lineY K l (sub K y (l ⊠ x)) x=y := by
  rw [lineY,sub,addSwap,K.an,K.az]

def plusPoint (P Q : Point F) (l : F) : Point F :=
  let z:=sub K (sq K l) (P.x ⊞ Q.x)
  ⟨z,∼(lineY K l (sub K P.y (l ⊠ P.x)) z)⟩

theorem newX (P Q : Point F) (l : F) : P.x ⊞ Q.x ⊞ (plusPoint K P Q l).x=sq K l := by
  change P.x ⊞ Q.x ⊞ (sq K l ⊞ ∼(P.x ⊞ Q.x))=_
  rw [addSwap,K.an,K.az]

theorem fromSlope (P Q : Point F) (l : F)
    (slope : sub K Q.y P.y=l ⊠ sub K Q.x P.x) :
    Line K P Q (plusPoint K P Q l) := by
  refine ⟨l,sub K P.y (l ⊠ P.x),(interceptLaw K _ _ _).symm,?_,rfl,newX K P Q l⟩
  have t:=congrArg (fun a=>a ⊞ P.y) slope
  dsimp only [sub] at t
  rw [K.aa,na,K.az,K.ld,← nprod,K.aa,K.ac (∼(l ⊠ P.x))] at t
  exact t

theorem tangentSecant (t : two K (lineY K l c u) ⊠ l=threeTerms K (sq K u)) :
    secant K u u=lineSecant K l c u u := by
  have h : lineSecant K l c u u=two K (lineY K l c u) ⊠ l := by
    let L:=Expr.idx 0
    let C:=Expr.idx 1
    let X:=Expr.idx 2
    exact identity K (vars l c u 𝟘 𝟘 𝟘 𝟘 𝟘)
      (qE L*(X+X)+twiceE (L*C)) (twiceE (L*X+C)*L) rfl
  rw [h,t]
  rfl

theorem tangentSemaev {x s : F} (e : recurrence K b x s) : semaev K b x x s=𝟘 := by
  apply (diffZero K).mpr
  have z : gapSq K x x=𝟘 := by rw [gapSq,(diffZero K).mpr rfl,sq,K.mz]
  rw [z,zm,za]
  have a : constantTerm K b x x=x ⊠ (cube K x ⊞ ∼(eight K b)) := by
    let X:=Expr.idx 0
    let B:=Expr.idx 1
    exact identity K (vars x b 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘)
      (conE B X X) (X*(X*X*X-twiceE (fourE B))) rfl
  have m : two K (middle K b x x)=four K (cubic K b x) := by
    let X:=Expr.idx 0
    let B:=Expr.idx 1
    exact identity K (vars x b 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘)
      (twiceE (midE B X X)) (fourE (cubE B X)) rfl
  rw [a,m]
  exact e

def slope2 (D : Division K) (P : Point F) := D.inv (two K P.y) ⊠ threeTerms K (sq K P.x)
def twice (D : Division K) (P : Point F) := plusPoint K P P (slope2 K D P)

theorem doubleLifts (D : Division K) (p : On K b P) (ok : two K P.y≠𝟘) (a : F) :
    let T:=twice K D P
    On K b T ∧ recurrence K b P.x T.x ∧
    threeTerms K (sq K P.x) ⊠ sub K P.x T.x=two K P.y ⊠ (T.y ⊞ P.y) ∧
    equation K b (input K P a) (input K P a) (input K T (a ⊞ a))=fixed K 𝟘 := by
  let l:=slope2 K D P
  let T:=twice K D P
  let c:=sub K P.y (l ⊠ P.x)
  have y : lineY K l c P.x=P.y := interceptLaw K _ _ _
  have t : two K P.y ⊠ l=threeTerms K (sq K P.x) := by
    unfold l slope2
    rw [← K.ma,D.left _ ok,om]
  have sum : P.x ⊞ P.x ⊞ T.x=sq K l:=newX K _ _ _
  have rec0:=tangentRecurrence K p t sum
  have p0 : sq K (lineY K l c P.x)=cubic K b P.x := by rw [y];exact p
  have r:=onThird K p0 (tangentSecant K (by rw [y,t])) sum
  have ty : T.y= ∼(lineY K l c T.x) := rfl
  have move : T.y ⊞ P.y=l ⊠ sub K P.x T.x := by
    rw [ty]
    unfold lineY c sub
    let L:=Expr.idx 0
    let X:=Expr.idx 1
    let Y:=Expr.idx 2
    let Z:=Expr.idx 3
    have k : ∼(l ⊠ T.x ⊞ (P.y ⊞ ∼(l ⊠ P.x))) ⊞ P.y=
        l ⊠ (P.x ⊞ ∼T.x) ⊞ (P.y ⊞ ∼P.y) :=
      identity K (vars l P.x P.y T.x 𝟘 𝟘 𝟘 𝟘)
        (-(L*Z+(Y-L*X))+Y) (L*(X-Z)+(Y-Y)) rfl
    rw [k,K.an,K.az]
  refine ⟨(minusSquare K _).trans r,rec0,?_,?_⟩
  · rw [← t,move,K.ma]
  · have h:=thirdDifferential K p0 p0 r sum a a
    rw [y] at h
    change equation K b (input K P a) (input K P a) (input K T (a ⊞ a))=_
    unfold input
    rw [ty,exactDifferential,tangentSemaev K rec0,h]
    rfl

theorem actualNormStep (D : Division K) (p : On K b P) (ok : two K P.y≠𝟘)
    (a : F) (f : Coefs (Dual F)) (z : Dual F) :
    let T:=twice K D P
    let s:=input K T a
    let O:=dualRing K
    let q:=sec (ops O) (fixed K b) s z
    let h:=run O q f
    On K b T ∧ recurrence K b P.x T.x ∧
      R70Norm.deg (stage O (fixed K b) s f)=2*R70Norm.deg f ∧
      R70Norm.quadraticNorm O q h.v h.u=
        O.mul (R70Norm.powA O q.a (R70Norm.deg f)) (R70Norm.eval O z (stage O (fixed K b) s f)) := by
  have step0:=doubleLifts K D p ok a
  refine ⟨step0.1,step0.2.1,R70Norm.stageWidth _ _ _ _,?_⟩
  rw [R70Norm.stageAt]
  exact R70Norm.quadraticNormRecurrence _ _ _
end R70Motion


namespace R70Motion
open Astra69Sections
open R70Norm (Coefs ops sec atQuadratic run stage)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

-- An arm is a nonempty sequence of points with independently chosen weights.
-- The head of the bit list is the last generator added to this arm.
inductive Arm (F : Type) where
  | one (p : Point F) (w : F)
  | push (prev : Arm F) (p : Point F) (w : F)

def steps : Arm F → Nat
  | .one _ _ => 0
  | .push v _ _ => steps v+1
def lastP : Arm F → Point F
  | .one p _ => p
  | .push _ p _ => p
def reprPoly (b : F) : Arm F → Coefs (Dual F)
  | .one p w => .more (dn K (input K p w)) (.last (fixed K 𝟙))
  | .push v p w => stage (dualRing K) (fixed K b) (input K p w) (reprPoly b v)

theorem armWidth (b : F) (L : Arm F) : R70Norm.deg (reprPoly K b L)=2^steps L := by
  induction L with
  | one => rfl
  | push v p w ih => rw [reprPoly,R70Norm.stageWidth,ih,steps,Nat.pow_succ,Nat.mul_comm]

def addDouble (D : Division K) (v : Arm F) (w : F) := Arm.push v (twice K D (lastP v)) w

theorem towerStep (D : Division K) (b : F) (v : Arm F) (w : F)
    (p : On K b (lastP v)) (off : two K (lastP v).y≠𝟘) (z : Dual F) :
    let L:=addDouble K D v w
    let O:=dualRing K
    let q:=sec (ops O) (fixed K b) (input K (lastP L) w) z
    let h:=run O q (reprPoly K b v)
    On K b (lastP L) ∧ recurrence K b (lastP v).x (lastP L).x ∧
      R70Norm.deg (reprPoly K b L)=2*R70Norm.deg (reprPoly K b v) ∧
      R70Norm.quadraticNorm O q h.v h.u=
        O.mul (R70Norm.powA O q.a (R70Norm.deg (reprPoly K b v))) (R70Norm.eval O z (reprPoly K b L)) :=
  actualNormStep K D p off w _ z

def signedP (P : Point F) : Bool → Point F
  | true => P
  | false => flip K P
def signedW (w : F) : Bool → F
  | true => w
  | false => ∼w

variable {b : F} {P Q R : Point F} {a d : F}
theorem onSigned (p : On K b P) (s : Bool) : On K b (signedP K P s) := by
  cases s with
  | true => exact p
  | false => exact onInverse K p

theorem signedInput (P : Point F) (a : F) (s : Bool) :
    input K (signedP K P s) (signedW K a s)=input K P a := by
  cases s with
  | true => rfl
  | false => exact flipInput K _ _

inductive Signed (b : F) : Arm F → List Bool → Point F → F → Prop where
  | one {P : Point F} (w : F) (s : Bool) (valid : On K b P) :
      Signed b (.one P w) [s] (signedP K P s) (signedW K w s)
  | push {L : Arm F} {bits : List Bool} {P Q R : Point F} {a : F}
      (w : F) (s : Bool) (prev : Signed b L bits P a) (valid : On K b Q)
      (sum : Chord K P (signedP K Q s) R) :
      Signed b (.push L Q w) (s::bits) R (a ⊞ signedW K w s)

variable {L H : Arm F} {bits more : List Bool}

theorem exactRoot (p : Signed K b L bits P a) :
    On K b P ∧ R70Norm.eval (dualRing K) (input K P a) (reprPoly K b L)=fixed K 𝟘 := by
  induction p with
  | @one P w s valid =>
    refine ⟨onSigned K valid s,?_⟩
    rw [signedInput]
    let O:=dualRing K
    change O.add (O.neg (input K P w)) (O.mul (input K P w) O.one)=O.zero
    rw [O.mo,R70Norm.negSum]
  | @push L bits P Q R a w s prev valid sum ih =>
    obtain ⟨onR,h⟩:=chordLifts K ih.1 (onSigned K valid s) sum a (signedW K w s)
    rw [rotateEquation,signedInput K Q w s] at h
    exact ⟨onR,R70Norm.stageZero (dualRing K) h ih.2⟩

def high (b : F) (H : Arm F) (z : F) := evalAt K (reprPoly K b H) z
def low (b : F) (L : Arm F) (R : Point F) (z : F) :=
  targetPlane K b (reprPoly K b L) z R.x R.y

theorem highResponse (q : Signed K b H more Q d) :
    let h:=high K b H Q.x
    v0 K h=𝟘 ∧ tag K h ⊞ dY K h ⊠ (two K Q.y ⊠ d)=𝟘 := by
  have z:=(exactRoot K q).2
  unfold input at z
  rw [oneChange] at z
  exact (dualZero K).mp z

theorem lowResponse (p : Signed K b L bits P a) (q : On K b Q) (join : Chord K Q P R) (d : F) :
    let g:=low K b L R Q.x
    v0 K g=𝟘 ∧ tag K g ⊞ dY K g ⊠ (two K Q.y ⊠ d) ⊞ dQ K g ⊠ (d ⊞ a)=𝟘 := by
  have e:=exactRoot K p
  have j:=(chordLifts K q e.1 join d a).2
  rw [rotateEquation,rotateEquation] at j
  have r:=R70Norm.zeroAtRoot (dualRing K) j e.2
  exact fromZero K (resultPlane K b (reprPoly K b L) Q.x R.x R.y)
    (h:=two K Q.y ⊠ d) (k:=d ⊞ a) r

theorem targetDerivative (p : Signed K b L bits P a) (q : On K b Q) (join : Chord K Q P R) :
    let g:=low K b L R Q.x
    dY K g ⊠ two K Q.y ⊞ dQ K g=𝟘 := by
  let g:=low K b L R Q.x
  have x:= (lowResponse K p q join 𝟘).2
  have y:= (lowResponse K p q join 𝟙).2
  rw [K.mz,K.mz,K.az,za] at x
  rw [K.mo,K.ld (dQ K g),K.mo,K.aa,← K.aa (dY K g ⊠ two K Q.y),
      K.ac (dY K g ⊠ two K Q.y ⊞ dQ K g),← K.aa,x,za] at y
  exact y

/-- All derivative equations follow from the two ordinary signed sums
    and the final chord. This cross multiplication holds at multiple roots too. -/
theorem extractionIdentity (p : Signed K b L bits P a) (q : Signed K b H more Q d)
    (join : Chord K Q P R) :
    let h:=high K b H Q.x
    let g:=low K b L R Q.x
    v0 K h=𝟘 ∧ v0 K g=𝟘 ∧
    sub K (dY K g ⊠ tag K h) (tag K g ⊠ dY K h)=dQ K g ⊠ dY K h ⊠ (a ⊞ d) := by
  have x:=highResponse K q
  have y:=lowResponse K p (exactRoot K q).1 join d
  have z:=y.2
  rw [K.ac d a] at z
  exact ⟨x.1,y.1,commonRootTag K _ _ _ _ _ _ _ x.2 z⟩

def extract (D : Division K) (g h : Plane F) :=
  D.inv (dQ K g ⊠ dY K h) ⊠ sub K (dY K g ⊠ tag K h) (tag K g ⊠ dY K h)

theorem singleRootLabel (D : Division K)
    (p : Signed K b L bits P a) (q : Signed K b H more Q d)
    (join : Chord K Q P R) (off : two K Q.y≠𝟘)
    (simpleH : dY K (high K b H Q.x)≠𝟘) (simpleG : dY K (low K b L R Q.x)≠𝟘) :
    let h:=high K b H Q.x
    let g:=low K b L R Q.x
    v0 K h=𝟘 ∧ v0 K g=𝟘 ∧ dQ K g ⊠ dY K h≠𝟘 ∧ extract K D g h=a ⊞ d := by
  let h:=high K b H Q.x
  let g:=low K b L R Q.x
  have ok : dQ K g≠𝟘 := by
    intro bad
    have e:=targetDerivative K p (exactRoot K q).1 join
    change dY K g ⊠ two K Q.y ⊞ dQ K g=𝟘 at e
    rw [bad,K.az] at e
    exact prodNZ K simpleG off e
  have both:=prodNZ K ok simpleH
  have r:=extractionIdentity K p q join
  refine ⟨r.1,r.2.1,both,?_⟩
  unfold extract
  rw [r.2.2,← K.ma,K.mc (D.inv _),D.left _ both,om]

-- A degree one certificate for the common zero. The two cofactors
-- can be arbitrary functions. The witness need not supply the root.
structure LinearGCD (g h : F → Plane F) (z : F) where
  s : F → F
  t : F → F
  gx : v0 K (g z)=𝟘
  hx : v0 K (h z)=𝟘
  relation : ∀ x,s x ⊠ v0 K (g x) ⊞ t x ⊠ v0 K (h x)=sub K x z

theorem gcdLabel (D : Division K) {z : F}
    (p : Signed K b L bits P a) (q : Signed K b H more Q d)
    (join : Chord K Q P R) (off : two K Q.y≠𝟘)
    (gcd : LinearGCD K (low K b L R) (high K b H) z)
    (simpleH : dY K (high K b H z)≠𝟘) (simpleG : dY K (low K b L R z)≠𝟘) :
    z=Q.x ∧ extract K D (low K b L R z) (high K b H z)=a ⊞ d := by
  have e:=gcd.relation Q.x
  have r:=extractionIdentity K p q join
  rw [r.1,r.2.1,K.mz,K.mz,K.az] at e
  have same:=(diffZero K).mp e.symm
  rw [← same] at simpleH simpleG ⊢
  exact ⟨rfl,(singleRootLabel K D p q join off simpleH simpleG).2.2.2⟩
end R70Motion


namespace R70Word
open Astra69Sections
open R70Motion (Point Arm Signed signedW high low extract LinearGCD Chord)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

def WeightSpec : Nat → Arm F → Prop
  | j,.one _ w => w=repeated K 𝟙 (2^j)
  | j,.push v _ w => w=repeated K 𝟙 (2^j) ∧ WeightSpec (j+1) v

def digit : Bool → Nat
  | false => 0
  | true => 1
def raw : List Bool → Nat
  | [] => 0
  | a::t => 2*raw t+digit a
def span : Nat → List Bool → Nat
  | _,[] => 0
  | j,_::t => span (j+1) t+2^j
def unsigned : Nat → List Bool → Nat
  | _,[] => 0
  | j,a::t => unsigned (j+1) t+2^j*digit a

theorem rawScale (j : Nat) (v : List Bool) : unsigned j v=2^j*raw v := by
  induction v generalizing j with
  | nil => rfl
  | cons a t ih =>
    rw [unsigned,ih,raw,Nat.mul_add,Nat.pow_succ]
    have m (a b : Nat) : a*2*b=a*(2*b) := by
      rw [Nat.mul_comm (a*2) b,Nat.mul_two, Nat.mul_add,Nat.mul_comm b a,Nat.two_mul b,Nat.mul_add]
    rw [m]

theorem wordSize (j : Nat) (v : List Bool) :
    span j v+2^j=2^(j+v.length) := by
  induction v generalizing j with
  | nil => rw [span,Nat.zero_add];rfl
  | cons a t ih =>
    rw [span,Nat.add_assoc,← Nat.mul_two,← Nat.pow_succ,ih,
      List.length_cons,Nat.add_right_comm j 1 t.length,Nat.add_assoc]

theorem splitUnsigned (u v : List Bool) (j : Nat) :
    unsigned j (u++v)=unsigned (j+u.length) v+unsigned j u := by
  induction u generalizing j with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,unsigned,ih,unsigned,List.length_cons,
        Nat.add_right_comm j 1 u.length,Nat.add_assoc,Nat.add_assoc]
theorem splitSpan (u v : List Bool) (j : Nat) :
    span j (u++v)=span (j+u.length) v+span j u := by
  induction u generalizing j with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,span,ih,span,List.length_cons,
        Nat.add_right_comm j 1 u.length,Nat.add_assoc,Nat.add_assoc]

theorem digitBound (a : Bool) : digit a<2 := by cases a <;> decide
theorem rawBound (v : List Bool) : raw v<2^v.length := by
  induction v with
  | nil => exact Nat.zero_lt_one
  | cons a v ih =>
    have upper:=Nat.mul_le_mul_left 2 (show raw v+1≤2^v.length from ih)
    rw [Nat.mul_succ] at upper
    rw [raw,List.length_cons,Nat.pow_succ,Nat.mul_comm (2^_)]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (digitBound a) _) upper

theorem digitLess {a b : Nat} (lt : a<b) (i j : Bool) : 2*a+digit i<2*b+digit j := by
  have top:=Nat.mul_le_mul_left 2 (show a+1≤b from lt)
  rw [Nat.mul_succ] at top
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (digitBound i) _)
    (Nat.le_trans top (Nat.le_add_right _ _))

theorem trimAdd {a b c : Nat} (p : a+c=b+c) : a=b := by
  induction c with
  | zero => exact p
  | succ c ih => exact ih (congrArg Nat.pred p)

theorem rawUnique {v w : List Bool} (len : v.length=w.length) (eq : raw v=raw w) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons => nomatch len
  | cons a v ih =>
    cases w with
    | nil => nomatch len
    | cons b w =>
      have same : raw v=raw w := by
        cases Nat.lt_or_ge (raw v) (raw w) with
        | inl lt => exact False.elim (Nat.ne_of_lt (digitLess lt a b) eq)
        | inr m =>
          cases Nat.lt_or_eq_of_le m with
          | inl lt => exact False.elim (Nat.ne_of_lt (digitLess lt b a) eq.symm)
          | inr e => exact e.symm
      have tail:=ih (congrArg Nat.pred len) same
      rw [raw,raw,same] at eq
      rw [Nat.add_comm (2*raw w) _,Nat.add_comm (2*raw w) _] at eq
      have digitEq:=trimAdd eq
      rw [tail]
      cases a <;> cases b <;> first | rfl | contradiction

theorem singleDigit (j : Nat) (s : Bool) :
    signedW K (repeated K 𝟙 (2^j)) s ⊞ repeated K 𝟙 (2^j)=
    repeated K 𝟙 (2^j*digit s+2^j*digit s) := by
  cases s with
  | false => exact na K _
  | true =>
    rw [digit,Nat.mul_one,repeatSum]
    rfl

theorem nodalCode {b c : F} {A : Arm F} {v : List Bool} {P : Point F}
    (h : Signed K b A v P c) (j : Nat) (weights : WeightSpec K j A) :
    c ⊞ repeated K 𝟙 (span j v)=repeated K 𝟙 (unsigned j v+unsigned j v) := by
  induction h generalizing j with
  | one w s valid =>
    change w=repeated K 𝟙 (2^j) at weights
    rw [weights,span,span,unsigned,unsigned,Nat.zero_add,Nat.zero_add]
    exact singleDigit K j s
  | push w s prev valid sum ih =>
    obtain ⟨e,earlier⟩:=weights
    rw [e,span,unsigned,repeatSum,scalarPair,ih _ earlier,singleDigit,← repeatSum]
    have m (x y : Nat) : x+x+(y+y)=(x+y)+(x+y) := by
      rw [Nat.add_assoc,Nat.add_left_comm x y,← Nat.add_assoc]
    rw [m]

def ReadWord (w : List Bool) (a : F) :=
  a ⊞ repeated K 𝟙 (span 0 w)=repeated K 𝟙 (raw w+raw w)

theorem combineWords {b c d : F} {L H : Arm F} {u v : List Bool} {P Q : Point F}
    (p : Signed K b L u P c) (q : Signed K b H v Q d)
    (lower : WeightSpec K v.length L) (upper : WeightSpec K 0 H) :
    ReadWord K (v++u) (c ⊞ d) := by
  have w:=nodalCode K p _ lower
  have t:=nodalCode K q _ upper
  have r : raw (v++u)=unsigned v.length u+unsigned 0 v := by
    have h:=splitUnsigned v u 0
    rw [rawScale 0 (v++u),Nat.pow_zero,Nat.one_mul,Nat.zero_add] at h
    exact h
  rw [ReadWord,splitSpan,Nat.zero_add,repeatSum,scalarPair,w,t,← repeatSum,r,
      Nat.add_assoc (unsigned v.length u) (unsigned v.length u),
      Nat.add_left_comm (unsigned v.length u) (unsigned 0 v),← Nat.add_assoc]

def NoWrap (n : Nat) := ∀ x y,x<2^n → y<2^n → repeated K 𝟙 x=repeated K 𝟙 y → x=y

theorem uniqueRead {w v : List Bool} {c : F} (char : two K 𝟙≠𝟘)
    (len : w.length=v.length) (range : NoWrap K v.length)
    (p : ReadWord K w c) (q : ReadWord K v c) : w=v := by
  have s : span 0 w=span 0 v := by
    have e:=wordSize 0 w
    rw [len,← wordSize 0 v] at e
    exact trimAdd e
  unfold ReadWord at p q
  rw [s,repeatSum] at p
  rw [repeatSum] at q
  have e:=p.symm.trans q
  have t : two K 𝟙 ⊠ repeated K 𝟙 (raw w)=two K 𝟙 ⊠ repeated K 𝟙 (raw v) := by
    rw [← multiplyTwo,← multiplyTwo]
    exact e
  apply rawUnique len
  exact range _ _ (by rw [← len];exact rawBound _) (rawBound _) (mcancel K char t)

theorem wordFromGCD {b a d z : F} {L H : Arm F} {u v : List Bool} {P Q R : Point F}
    (D : Division K) (p : Signed K b L u P a) (q : Signed K b H v Q d)
    (lower : WeightSpec K v.length L) (upper : WeightSpec K 0 H)
    (join : Chord K Q P R) (off : two K Q.y≠𝟘)
    (cert : LinearGCD K (low K b L R) (high K b H) z)
    (sh : R70Motion.dY K (high K b H z)≠𝟘) (sg : R70Motion.dY K (low K b L R z)≠𝟘)
    (char : two K 𝟙≠𝟘) (range : NoWrap K (v++u).length) :
    let code:=extract K D (low K b L R z) (high K b H z)
    ReadWord K (v++u) code ∧
    ∀ w : List Bool,w.length=(v++u).length → ReadWord K w code → w=v++u := by
  have r:=combineWords K p q lower upper
  rw [← (R70Motion.gcdLabel K D p q join off cert sh sg).2] at r
  exact ⟨r,fun _ len eq=>uniqueRead K char len range eq r⟩
end R70Word


namespace R70Tower
open Astra69Sections
open R70Motion (Point On twice)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {N q w u : Nat} {b : F} {C : Chart K b N} {α β : Samples F}

def rotate (β : F) (P : Point F) : Point F := ⟨β ⊠ P.x,P.y⟩
theorem glvCurve {β : F} (root : cube K β=𝟙) {P : Point F} (p : On K b P) :
    On K b (rotate K β P) := by
  change sq K P.y=cube K (β ⊠ P.x) ⊞ b
  rw [cubeTimes,root,om]
  exact p
theorem glvCube {β : F} (root : cube K β=𝟙) (P : Point F) :
    rotate K β (rotate K β (rotate K β P))=P := by
  change Point.mk (β ⊠ (β ⊠ (β ⊠ P.x))) P.y=P
  rw [← K.ma,← K.ma,show β ⊠ β ⊠ β=𝟙 from root,om]

theorem glvDouble {β : F} (root : cube K β=𝟙) (D : Division K)
    {P : Point F} (p : On K b P) (off : two K P.y≠𝟘) :
    twice K D (rotate K β P)=rotate K β (twice K D P) := by
  have a:=R70Motion.doubleLifts K D p off 𝟘
  have c:=R70Motion.doubleLifts K D (glvCurve K root p) off 𝟘
  let X:=twice K D P
  let Y:=twice K D (rotate K β P)
  have d : four K (cubic K b P.x)≠𝟘 := by
    rw [← p,← doubledSquare]
    exact prodNZ K off off
  have x : Y.x=β ⊠ X.x := by
    apply mcancel K d
    have t:=c.2.1
    change β ⊠ P.x ⊠ (cube K (β ⊠ P.x) ⊞ ∼(eight K b))=
        four K (cube K (β ⊠ P.x) ⊞ b) ⊠ Y.x at t
    rw [cubeTimes,root,om,K.ma,a.2.1,mulSwap K β (four K _)] at t
    exact t.symm
  have y : Y.y=X.y := by
    have s:=c.2.2.1
    change threeTerms K (sq K (β ⊠ P.x)) ⊠ sub K (β ⊠ P.x) Y.x=two K P.y ⊠ (Y.y ⊞ P.y) at s
    have g : sub K (β ⊠ P.x) (β ⊠ X.x)=β ⊠ sub K P.x X.x := by rw [sub,nprod,← K.ld];rfl
    rw [x,g,scaleSquare,throughTriple,timesCross,show sq K β ⊠ β=𝟙 from root,om,a.2.2.1] at s
    have e:=mcancel K off s
    rw [K.ac,K.ac Y.y] at e
    exact (acancel K e).symm
  change Y=Point.mk (β ⊠ X.x) X.y
  rw [← x,← y]

def Seen (C : Chart K b N) (t : Samples F) (q : Nat) (P : Nat → Point F) :=
  Scaled K C t q 2 (fun i=>(P i).x) ∧ Scaled K C t q 3 (fun i=>(P i).y)
def Live (C : Chart K b N) (t : Samples F) (q : Nat) :=
  Represents K C q t ∧ ∀ i,i<N → t i≠𝟘
variable {t : Samples F} {P : Nat → Point F}

theorem seeingGLV (h : Seen K C t q P) (r : F) : Seen K C t q (fun i=>rotate K r (P i)) := by
  refine ⟨sampleMap K (sampleScale K r h.1) ?_,h.2⟩
  intro i hi
  exact mulSwap K _ _ _

theorem extraAxis (h : Seen K C t q P) :
    Represents K C (q*3) (fun i=>shiftScale K (t i) (P i).y) := sampleAdd K h.2 h.2

theorem sameOld {U : Nat → Point F} (h : Seen K C t q P) (old : Seen K C t q U) :
    Seen K C (fun i=>t i ⊠ shiftScale K (t i) (P i).y) (q*4) U :=
  ⟨by rw [Nat.mul_succ,Nat.add_comm];exact scaleExtended K old.1 (extraAxis K h),
   by rw [Nat.mul_succ,Nat.add_comm];exact scaleExtended K old.2 (extraAxis K h)⟩

theorem newLive (h : Seen K C t q P) (l : Live K C t q)
    (off : ∀ i,i<N → two K (P i).y≠𝟘) :
    Live K C (fun i=>t i ⊠ shiftScale K (t i) (P i).y) (q*4) := by
  constructor
  · rw [Nat.mul_succ,Nat.add_comm]
    exact sampleTimes K l.1 (extraAxis K h)
  · intro i hi
    dsimp only
    rw [adjacentScale]
    exact prodNZ K (prodNZ K (l.2 i hi) (cubeNZ K (l.2 i hi))) (off i hi)

theorem cubicAxis (h : Represents K C w α) :
    Represents K C (w+w+w) (fun i=>cube K (α i)) :=
  sampleTimes K (sampleTimes K h h) h

theorem numerator (h : Seen K C t q P) (l : Live K C t q) :
    Represents K C (q*4*2) (fun i=>nStep K b (power K (t i) 2 ⊠ (P i).x) (power K (t i) 2)) := by
  have z:=samplePower K l.1 2
  have eq : q*4*2=q*2+(q*2+q*2+q*2) := by
    rw [Nat.mul_two (q*4),show q*4=q*2+q*2 from Nat.mul_add q 2 2]
    rw [Nat.add_assoc,Nat.add_assoc]
  rw [eq]
  exact sampleTimes K h.1 (sampleAdd K (cubicAxis K h.1)
    (sampleScale K (∼(eight K b)) (cubicAxis K z)))

theorem ordinateOrder (q : Nat) :
    q*3+q*3+q*2=q*4*2 ∧ q*2+q*2+q*4*2=q*4*3 ∧ q*3+q*3+q*3+q*3=q*4*3 := by
  rw [← Nat.mul_add,← Nat.mul_add,Nat.mul_two (q*4),← Nat.mul_add]
  have t : q*4*3=q*12 := by
    rw [Nat.mul_succ (q*4) 2,Nat.mul_two,← Nat.mul_add,← Nat.mul_add]
  rw [t,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add]
  exact ⟨rfl,rfl,rfl⟩

theorem ordinateAxis (h : Seen K C t q P) (l : Live K C t q) :
    Represents K C (q*4*3) (fun i=>
      let X:=power K (t i) 2 ⊠ (P i).x
      let Y:=power K (t i) 3 ⊠ (P i).y
      let V:=shiftScale K (t i) (P i).y
      yStep K X Y V (nStep K b X (power K (t i) 2))) := by
  obtain ⟨a,c,d⟩:=ordinateOrder q
  have v:=extraAxis K h
  have x:=sampleTimes K h.1 h.1
  have s:=sampleTimes K (sampleTimes K v v) h.1
  rw [a] at s
  have u:=sampleTimes K (sampleAdd K (sampleAdd K x x) x)
    (sampleAdd K s (sampleMinus K (numerator K h l)))
  have w:=sampleTimes K (cubicAxis K v) h.2
  rw [c] at u
  rw [d] at w
  exact sampleAdd K u (sampleMinus K w)

theorem newSeen (D : Division K) (h : Seen K C t q P) (l : Live K C t q)
    (on : ∀ i,i<N → On K b (P i)) (off : ∀ i,i<N → two K (P i).y≠𝟘) :
    Seen K C (fun i=>t i ⊠ shiftScale K (t i) (P i).y) (q*4)
      (fun i=>twice K D (P i)) := by
  constructor
  · apply sampleMap K (numerator K h l)
    intro i hi
    exact (scaleAbscissa K (t i) (on i hi) (R70Motion.doubleLifts K D (on i hi) (off i hi) 𝟘).2.1).symm
  · apply sampleMap K (ordinateAxis K h l)
    intro i hi
    have a:=R70Motion.doubleLifts K D (on i hi) (off i hi) 𝟘
    exact (scaleOrdinate K (t i) (on i hi) a.2.1 a.2.2.1).symm

def orbit (D : Division K) (C : Chart K b N) : Nat → Nat → Point F
  | 0,i => ⟨C.x i,C.y i⟩
  | j+1,i => twice K D (orbit D C j i)

theorem onePower (a : Nat) : power K 𝟙 a=𝟙 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [power,K.mo,ih]

theorem baseSeen (D : Division K) (C : Chart K b N) :
    Seen K C (fun _=>𝟙) 1 (orbit K D C 0) := by
  constructor
  · apply sampleMap K (sampleForm K C (xForm K b))
    intro i _
    rw [onePower,om]
    rfl
  · apply sampleMap K (sampleForm K C (yForm K b))
    intro i _
    rw [onePower,om]
    rfl

theorem scaledWindow (D : Division K) (C : Chart K b N) (d : Nat)
    (off : ∀ j,j<d → ∀ i,i<N → two K (orbit K D C j i).y≠𝟘) :
    ∃ t,Live K C t (4^d) ∧ ∀ j,j≤d →
      Seen K C t (4^d) (orbit K D C j) ∧ ∀ i,i<N → On K b (orbit K D C j i) := by
  induction d with
  | zero =>
    refine ⟨fun _=>𝟙,⟨sampleConst K C 𝟙 _,fun _ _=>K.unit⟩,?_⟩
    intro j hj
    have e:=Nat.le_antisymm hj (Nat.zero_le _)
    rw [e]
    exact ⟨baseSeen K D C,C.curve⟩
  | succ d ih =>
    obtain ⟨z,l,h⟩:=ih (fun j hj=>off j (Nat.lt_trans hj (Nat.lt_succ_self _)))
    obtain ⟨last,on⟩:=h d (Nat.le_refl _)
    have valid:=off d (Nat.lt_succ_self _)
    rw [Nat.pow_succ]
    refine ⟨_,newLive K last l valid,?_⟩
    intro j hj
    cases Nat.lt_or_eq_of_le hj with
    | inl lt =>
      have old:=h j (Nat.le_of_lt_succ lt)
      exact ⟨sameOld K last old.1,old.2⟩
    | inr eq =>
      rw [eq]
      exact ⟨newSeen K D last l on valid,fun i hi=>(R70Motion.doubleLifts K D (on i hi) (valid i hi) 𝟘).1⟩

theorem towerFrame (D : Division K) (C : Chart K b N) (d : Nat) (k : Nat → Nat) (r : Nat → F)
    (off : ∀ j,j<d → ∀ i,i<N → two K (orbit K D C j i).y≠𝟘)
    (within : ∀ j,k j≤d) (roots : ∀ j,cube K (r j)=𝟙) :
    ∃ W : Frame K b N (4^d),W.chart=C ∧
      ∀ j i,W.xs j i=r j ⊠ (orbit K D C (k j) i).x ∧
        W.ys j i=(orbit K D C (k j) i).y ∧
        (i<N → On K b ⟨W.xs j i,W.ys j i⟩) := by
  obtain ⟨z,l,h⟩:=scaledWindow K D C d off
  let pts:=fun j i=>rotate K (r j) (orbit K D C (k j) i)
  have p (j : Nat) : Seen K C z (4^d) (pts j):=seeingGLV K (h _ (within j)).1 (r j)
  exact ⟨⟨C,z,l.2,l.1,fun j i=>(pts j i).x,fun j i=>(pts j i).y,
     fun j=>(p j).1,fun j=>(p j).2⟩,rfl,fun j i=>⟨rfl,rfl,
       fun hi=>glvCurve K (roots j) ((h _ (within j)).2 i hi)⟩⟩
end R70Tower


namespace R70Mixed
open Astra69Sections
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {N M B q r d e : Nat} {b : F} {m : Mark} {f g : Samples F}

theorem regroup (i j k : Nat) : i*j*k=i*(j*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,ih,Nat.mul_succ j,Nat.mul_add]
theorem spread (i j k : Nat) : (i+j)*k=i*k+j*k := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm k i,Nat.mul_comm k j]
theorem exchange (i j k : Nat) : i*(j*k)=j*(i*k) := by
  rw [← regroup,Nat.mul_comm i j,regroup]

def Nonzero (K : Domain F) (n : Nat) (v : Samples F) := ∃ i,i<n ∧ v i≠K.zero

-- A budget consists of a ring filtration and an exceptional set estimate.
-- A product below gives this structure again, so the construction iterates.
structure Law (K : Domain F) (n cost : Nat) where
  cert : Nat → Samples F → Prop
  lit : ∀ c,cert 0 (fun _=>c)
  raise : ∀ {a b f},cert a f → a≤b → cert b f
  sum : ∀ {a f g},cert a f → cert a g → cert a (fun i=>K.add (f i) (g i))
  neg : ∀ {a f},cert a f → cert a (fun i=>K.neg (f i))
  prod : ∀ {a b f g},cert a f → cert b g → cert (a+b) (fun i=>K.mul (f i) (g i))
  restrict : ∀ {a f g},cert a f → (∀ i,i<n → g i=f i) → cert a g
  zeros : ∀ {a f},cert a f → Nonzero K n f → ∀ m : Mark,
    (∀ i,i<n → m i=true → f i=K.zero) → tally m n≤cost*a

theorem scaledZeros [DecidableEq F] (W : Frame K b N q)
    (p : Scaled K W.chart W.z q d f) (live : Nonzero K N f)
    (hit : ∀ i,i<N → m i=true → f i=𝟘) : tally m N≤q*d := by
  obtain ⟨P,t,h⟩:=p
  obtain ⟨i,hi,z⟩:=live
  have nz : value K P (W.chart.x i) (W.chart.y i)≠𝟘 := by
    rw [h _ hi]
    exact prodNZ K (powerLive K (W.live _ hi) d) z
  apply curveBezout K W.chart (nonzeroSection K nz) t
  intro j hj e
  rw [h _ hj]
  dsimp only
  rw [hit j hj e,K.mz]

def graph [DecidableEq F] (W : Frame K b N q) : Law K N q where
  cert:=Scaled K W.chart W.z q
  lit:=scaledConst K _ _ _
  raise:=scaledMore K W.scale
  sum:=scaledPair K
  neg:=scaledNeg K
  prod:=scaledMul K
  restrict:=by
    intro a f g h y
    exact sampleMap K h (fun i hi=>congrArg (K.mul _) (y i hi))
  zeros:=fun p live _ hit=>scaledZeros K W p live hit

def row (M : Nat) (f : Samples F) (j i : Nat) := f (j*M+i)
def col (M : Nat) (f : Samples F) (i j : Nat) := f (j*M+i)
def Box (A : Law K M q) (Z : Law K B r) (d e : Nat) (f : Samples F) :=
  (∀ j,j<B → A.cert d (row M f j)) ∧ ∀ i,i<M → Z.cert e (col M f i)

theorem radix (i j M B : Nat) (u : i<M) (v : j<B) : j*M+i<B*M := blockIndex u v

theorem coords {u : Nat} (h : u<B*M) : ∃ j i,j<B ∧ i<M ∧ j*M+i=u := by
  induction B with
  | zero => rw [Nat.zero_mul] at h;nomatch h
  | succ j ih =>
    cases Nat.lt_or_ge u (j*M) with
    | inl lt =>
      obtain ⟨k,i,sk,si,a⟩:=ih lt
      exact ⟨k,i,Nat.lt_trans sk (Nat.lt_succ_self _),si,a⟩
    | inr ge =>
      obtain ⟨i,w⟩:=Nat.le.dest ge
      rw [Nat.succ_mul,← w] at h
      exact ⟨j,i,Nat.lt_succ_self _,Nat.lt_of_add_lt_add_left h,w⟩

theorem incidenceBound {rows : Nat → Mark} {bad : Mark} {u v : Nat}
    (t : tally bad B≤v) (g : ∀ j,j<B → bad j=false → tally (rows j) M≤u) :
    incidence rows M B≤B*u+v*M := by
  suffices incidence rows M B≤B*u+tally bad B*M from
    Nat.le_trans this (Nat.add_le_add_left (Nat.mul_le_mul_right M t) _)
  clear t
  induction B with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have z:=ih (fun k hk=>g k (Nat.lt_trans hk (Nat.lt_succ_self _)))
    rw [incidence,Nat.succ_mul,tally,spread (tally bad j),
        Nat.add_assoc (j*u),Nat.add_left_comm u,← Nat.add_assoc]
    apply Nat.add_le_add z
    cases eq:bad j with
    | false =>
      exact Nat.le_trans (g j (Nat.lt_succ_self _) eq) (Nat.le_add_right _ _)
    | true =>
      change _≤u+1*M
      rw [Nat.one_mul]
      exact Nat.le_trans (absoluteCap _ _) (Nat.le_add_left _ _)

theorem boxZeros [DecidableEq F] {A : Law K M q} {Z : Law K B r}
    (p : Box K A Z d e f) (live : Nonzero K (B*M) f)
    (hit : ∀ i,i<B*M → m i=true → f i=𝟘) :
    tally m (B*M)≤B*(q*d)+(r*e)*M := by
  obtain ⟨x,hx,nx⟩:=live
  obtain ⟨j,i,hj,hi,eq⟩:=coords hx
  let bad:=fun k=>if f (k*M+i)=𝟘 then true else false
  have good : Nonzero K B (col M f i) := ⟨j,hj,by rw [col,eq];exact nx⟩
  have t : tally bad B≤r*e := by
    apply Z.zeros (p.2 i hi) good
    intro k hk h
    unfold bad at h
    split at h
    · assumption
    · contradiction
  rw [blockMass]
  apply incidenceBound t
  intro k hk e
  have nz : Nonzero K M (row M f k) := by
    refine ⟨i,hi,?_⟩
    intro h
    unfold bad at e
    unfold row at h
    rw [ite_eq_left h] at e
    contradiction
  exact A.zeros (p.1 k hk) nz _ (fun s hs=>hit _ (blockIndex hs hk))

theorem productCost (M B q r d : Nat) :
    B*(q*d)+(r*d)*M=(B*q+M*r)*d := by
  rw [spread,regroup B q d,regroup M r d,Nat.mul_comm (r*d)]

def tensor [DecidableEq F] (A : Law K M q) (Z : Law K B r) :
    Law K (B*M) (B*q+M*r) where
  cert:=fun d f=>Box K A Z d d f
  lit:=fun c=>⟨fun _ _=>A.lit c,fun _ _=>Z.lit c⟩
  raise:=fun p le=>⟨fun j h=>A.raise (p.1 j h) le,fun i h=>Z.raise (p.2 i h) le⟩
  sum:=fun p u=>⟨fun j h=>A.sum (p.1 j h) (u.1 j h),fun i h=>Z.sum (p.2 i h) (u.2 i h)⟩
  neg:=fun p=>⟨fun j h=>A.neg (p.1 j h),fun i h=>Z.neg (p.2 i h)⟩
  prod:=fun p u=>⟨fun j h=>A.prod (p.1 j h) (u.1 j h),fun i h=>Z.prod (p.2 i h) (u.2 i h)⟩
  restrict:=fun p e=>⟨fun j h=>A.restrict (p.1 j h) (fun _ t=>e _ (blockIndex t h)),
    fun i h=>Z.restrict (p.2 i h) (fun _ t=>e _ (blockIndex h t))⟩
  zeros:=fun p h _ z=>Nat.le_trans (boxZeros K p h z) (Nat.le_of_eq (productCost _ _ _ _ _))

-- Construct the flattened values without division on natural numbers.
def pack (M : Nat) (v : Nat → Nat → F) : Nat → Nat → F
  | 0,_ => 𝟘
  | j+1,s => if s<j*M then pack M v j s else v j (s-j*M)

theorem subPrefix (a b : Nat) : a+b-a=b := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub,ih]

theorem readPacked (v : Nat → Nat → F) {j i : Nat} (hj : j<B) (hi : i<M) :
    pack K M v B (j*M+i)=v j i := by
  induction B with
  | zero => nomatch hj
  | succ k ih =>
    rw [pack]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl t => rw [ite_eq_left (blockIndex hi t)];exact ih t
    | inr t =>
      rw [t,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),subPrefix]

theorem tensorLeft [DecidableEq F] (A : Law K M q) (Z : Law K B r) (p : A.cert d f) :
    (tensor K A Z).cert d (pack K M (fun _=>f) B) :=
  ⟨fun _ h=>A.restrict p (fun _ t=>readPacked K _ h t),
    fun i h=>Z.restrict (Z.raise (Z.lit (f i)) (Nat.zero_le _)) (fun _ t=>readPacked K _ t h)⟩

theorem tensorRight [DecidableEq F] (A : Law K M q) (Z : Law K B r) (p : Z.cert d f) :
    (tensor K A Z).cert d (pack K M (fun j _=>f j) B) :=
  ⟨fun j h=>A.restrict (A.raise (A.lit (f j)) (Nat.zero_le _)) (fun _ t=>readPacked K _ h t),
    fun _ h=>Z.restrict p (fun _ t=>readPacked K _ t h)⟩
end R70Mixed


namespace R70Mixed
open Astra69Sections
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {N M B q r d e w L H : Nat} {b : F} {m : Mark}
variable (A : Law K N q)

-- The chart address is chosen at the load. Every later register keeps
-- its value, including when the next input comes from another chart.
structure Cell (A : Law K N q) where
  data : Samples F
  weight : Nat
  proof : A.cert weight data
abbrev Memory (A : Law K N q) := Nat → Cell K A

structure Inputs (A : Law K N q) where
  x : Nat → Samples F
  y : Nat → Samples F
  xok : ∀ j,A.cert 2 (x j)
  yok : ∀ j,A.cert 3 (y j)

def window [DecidableEq F] (W : Frame K b N q) : Inputs K (graph K W) :=
  ⟨W.xs,W.ys,W.xcert,W.ycert⟩
def axis [DecidableEq F] (U : Law K M q) (V : Law K B r) (a : Inputs K U) (c : Inputs K V) :
    Inputs K (tensor K U V) where
  x j:=if j%2=0 then pack K M (fun _=>a.x (j/2)) B else pack K M (fun k _=>c.x (j/2) k) B
  y j:=if j%2=0 then pack K M (fun _=>a.y (j/2)) B else pack K M (fun k _=>c.y (j/2) k) B
  xok:=by
    intro j
    split
    · exact tensorLeft K _ _ (a.xok _)
    · exact tensorRight K _ _ (c.xok _)
  yok:=by
    intro j
    split
    · exact tensorLeft K _ _ (a.yok _)
    · exact tensorRight K _ _ (c.yok _)

inductive Op (F : Type) where
  | loadX (j : Nat)
  | loadY (j : Nat)
  | number (v : F)
  | copy (i : Nat)
  | neg (i : Nat)
  | add (i j : Nat)
  | mul (i j : Nat)

def mixCell (p t : Cell K A) : Cell K A :=
  if h : p.weight≤t.weight then
    ⟨fun i=>p.data i ⊞ t.data i,t.weight,A.sum (A.raise p.proof h) t.proof⟩
  else
    ⟨fun i=>p.data i ⊞ t.data i,p.weight,
      A.sum p.proof (A.raise t.proof (Nat.le_of_lt (Nat.lt_of_not_ge h)))⟩
def literalCell (c : F) : Cell K A := ⟨fun _=>c,0,A.lit c⟩

variable (I : Inputs K A)
def cell (mem : Memory K A) : Op F → Cell K A
  | .loadX j => ⟨I.x j,2,I.xok j⟩
  | .loadY j => ⟨I.y j,3,I.yok j⟩
  | .number c => literalCell K A c
  | .copy i => mem i
  | .neg i => ⟨fun k=> ∼((mem i).data k),(mem i).weight,A.neg (mem i).proof⟩
  | .add i j => mixCell K A (mem i) (mem j)
  | .mul i j => ⟨fun k=>(mem i).data k ⊠ (mem j).data k,(mem i).weight+(mem j).weight,
      A.prod (mem i).proof (mem j).proof⟩
def pay (mem : Memory K A) : Op F → Nat
  | .loadX _ => 2
  | .loadY _ => 3
  | .number _ => 0
  | .copy _ => 0
  | .neg _ => 0
  | .add _ _ => 0
  | .mul i j => if (mem i).weight≤(mem j).weight then (mem i).weight else (mem j).weight
def store (mem : Memory K A) (c : Cell K A) : Memory K A
  | 0 => c
  | i+1 => mem i

def Below (mem : Memory K A) (w : Nat) := ∀ i,(mem i).weight≤w
variable {mem : Memory K A}

theorem weightNext (h : Below K A mem w) (g : Op F) :
    (cell K A I mem g).weight≤w+pay K A mem g := by
  cases g with
  | number => exact Nat.zero_le _
  | loadX => exact Nat.le_add_left _ _
  | loadY => exact Nat.le_add_left _ _
  | copy i => exact h i
  | neg i => exact h i
  | add i j =>
    rw [cell,mixCell]
    split
    · exact h j
    · exact h i
  | mul i j =>
    rw [cell,pay]
    split
    · change (mem i).weight+(mem j).weight≤_
      rw [Nat.add_comm (mem i).weight]
      exact Nat.add_le_add_right (h j) _
    · exact Nat.add_le_add_right (h i) _

theorem nextBelow (h : Below K A mem w) (g : Op F) :
    Below K A (store K A mem (cell K A I mem g)) (w+pay K A mem g) := by
  intro j
  cases j with
  | zero => exact weightNext K A I h g
  | succ i => exact Nat.le_trans (h i) (Nat.le_add_right _ _)

theorem payLimit (h : Below K A mem w) (g : Op F) :
    pay K A mem g≤3 ∨ pay K A mem g≤w := by
  cases g with
  | number => exact .inl (Nat.zero_le _)
  | copy => exact .inl (Nat.zero_le _)
  | add => exact .inl (Nat.zero_le _)
  | neg => exact .inl (Nat.zero_le _)
  | loadX => exact .inl (by decide : 2≤3)
  | loadY => exact .inl (Nat.le_refl _)
  | mul i j =>
    right
    rw [pay]
    split
    · exact h i
    · exact h j

inductive Program (F : Type) where
  | finish (a : Nat)
  | push (g : Op F) (go : Bool → Program F)

section
variable [DecidableEq F]
def test (c : Cell K A) (i : Nat) := if c.data i=𝟘 then true else false

def result (i : Nat) : Program F → Memory K A → Result
  | .finish a,_ => ⟨a,0,0,0⟩
  | .push g go,R =>
    let c:=cell K A I R g
    extendBill (pay K A R g) (result i (go (test K A c i)) (store K A R c))

def exposure (i : Nat) : Program F → Memory K A → Nat
  | .finish _,_ => 0
  | .push g go,R =>
    let c:=cell K A I R g
    c.weight+exposure i (go (test K A c i)) (store K A R c)

theorem finiteExceptions (c : Cell K A) :
    ∃ z : Bool, ∀ v : Mark,(∀ i,i<N → v i=true → test K A c i≠z) → tally v N≤q*c.weight := by
  cases tallyWitness (fun i=> !(test K A c i)) N with
  | inl none =>
    refine ⟨true,?_⟩
    intro l h
    have no : ∀ i,i<N → l i≠true := by
      intro i hi e
      apply none i hi
      cases eq:test K A c i with
      | true => exact False.elim (h i hi e eq)
      | false => rfl
    rw [emptyTally no]
    exact Nat.zero_le _
  | inr live =>
    obtain ⟨j,hj,hit⟩:=live
    have p : Nonzero K N c.data := by
      refine ⟨j,hj,?_⟩
      intro z
      unfold test at hit
      rw [ite_eq_left z] at hit
      contradiction
    refine ⟨false,?_⟩
    intro l h
    apply A.zeros c.proof p
    intro i hi e
    have t:=h i hi e
    unfold test at t
    split at t
    · assumption
    · exact False.elim (t rfl)

omit [DecidableEq F] in
theorem peelLeft {c x y : Nat} (e : c+x≤c+y) : x≤y := by
  induction c with
  | zero => rw [Nat.zero_add,Nat.zero_add] at e;exact e
  | succ c ih =>
    rw [Nat.succ_add,Nat.succ_add] at e
    exact ih (Nat.le_of_succ_le_succ e)

theorem exposedLeaves (wins : Nat → Nat → Prop)
    (cap : ∀ a v,(∀ i,i<N → v i=true → wins a i) → tally v N≤B)
    (P : Program F)
    (good : ∀ i,i<N → m i=true →
      wins (result K A I i P mem).guess i ∧ exposure K A I i P mem≤d) :
    tally m N≤q*d+B := by
  induction P generalizing mem m d with
  | finish a =>
    exact Nat.le_trans (cap a m (fun i h e=>(good i h e).1)) (Nat.le_add_left _ _)
  | push g go ih =>
    cases tallyWitness m N with
    | inl none => rw [emptyTally none];exact Nat.zero_le _
    | inr yes =>
      obtain ⟨j,hj,t⟩:=yes
      let c:=cell K A I mem g
      let v:=test K A c
      obtain ⟨a,h⟩:=finiteExceptions K A c
      have lim : c.weight≤d:=Nat.le_trans (Nat.le_add_right _ _) (good j hj t).2
      obtain ⟨d',eq⟩:=Nat.le.dest lim
      have tail : ∀ i,i<N → selects m v a i=true →
          wins (result K A I i (go a) (store K A mem c)).guess i ∧
          exposure K A I i (go a) (store K A mem c)≤d' := by
        intro i hi e
        obtain ⟨sel,path⟩:=selected e
        have z:=good i hi sel
        dsimp only [result,exposure,extendBill] at z
        unfold v c at path
        rw [path,← eq] at z
        exact ⟨z.1,peelLeft z.2⟩
      have exc:=h (exceptions m v a) (fun _ _ e=>exception e)
      rw [← eq,Nat.mul_add,Nat.add_comm (q*c.weight),Nat.add_right_comm]
      exact Nat.le_trans (splitOn m v a N) (Nat.add_le_add (ih a tail) exc)

theorem mixedGrowth (h : Below K A mem w) (i : Nat) (P : Program F) :
    let v:=result K A I i P mem
    w+v.increase≤(w+3*v.gates)*2^v.heavy := by
  induction P generalizing w mem with
  | finish =>
    change w+0≤(w+3*0)*1
    rw [Nat.mul_one];exact Nat.le_refl _
  | push g go ih =>
    exact billStep _ (payLimit K A h g) (ih (test K A (cell K A I mem g) i) (nextBelow K A I h g))

theorem totalExposure (h : Below K A mem w) (i : Nat) (P : Program F) :
    let v:=result K A I i P mem
    exposure K A I i P mem≤v.gates*(w+v.increase) := by
  induction P generalizing w mem with
  | finish => exact Nat.zero_le _
  | push g go ih =>
    let c:=cell K A I mem g
    let a:=test K A c i
    let r:=result K A I i (go a) (store K A mem c)
    let u:=pay K A mem g
    change c.weight+exposure K A I i (go a) (store K A mem c)≤(r.gates+1)*(w+(u+r.increase))
    rw [← Nat.add_assoc w u r.increase,Nat.succ_mul,Nat.add_comm (r.gates*_)]
    exact Nat.add_le_add (Nat.le_trans (weightNext K A I h g) (Nat.le_add_right _ _))
      (ih a (nextBelow K A I h g))

def startCells (init : Nat → F) : Memory K A := fun i=>literalCell K A (init i)
omit [DecidableEq F] in
theorem startBelow (init : Nat → F) : Below K A (startCells K A init) 0 := fun _=>Nat.le_refl _

theorem mixedAdaptiveRing (P : Program F) (h : Below K A mem w)
    (good : ∀ i,i<N → m i=true →
      let v:=result K A I i P mem
      v.guess=i ∧ v.gates≤L ∧ w+v.increase≤d) :
    tally m N≤q*(L*d)+1 := by
  apply exposedLeaves K A I (fun j i=>j=i) _ P (mem:=mem)
  · intro i hi e
    have t:=good i hi e
    exact ⟨t.1,Nat.le_trans (totalExposure K A I h i P) (Nat.mul_le_mul t.2.1 t.2.2)⟩
  · intro j v z
    exact oneIndex fun i k hi hk a c=>(z i hi a).symm.trans (z k hk c)

theorem heavyLeaves (wins : Nat → Nat → Prop)
    (cap : ∀ a v,(∀ i,i<N → v i=true → wins a i) → tally v N≤B)
    (init : Nat → F) (P : Program F)
    (good : ∀ i,i<N → m i=true →
      let v:=result K A I i P (startCells K A init)
      wins v.guess i ∧ v.gates≤L ∧ v.heavy≤H) :
    tally m N≤q*(L*(3*L*2^H))+B := by
  apply exposedLeaves K A I wins cap P (mem:=startCells K A init)
  intro i hi e
  have t:=good i hi e
  have h:=startBelow K A init
  have z:=mixedGrowth K A I h i P
  dsimp only at z
  rw [Nat.zero_add (3*_)] at z
  exact ⟨t.1,Nat.le_trans (totalExposure K A I h i P)
    (Nat.mul_le_mul t.2.1 (Nat.le_trans z
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ t.2.1) (Nat.pow_le_pow_right (by decide) t.2.2))))⟩

theorem mixedHeavyBound (init : Nat → F) (P : Program F)
    (good : ∀ i,i<N → m i=true →
      let v:=result K A I i P (startCells K A init)
      v.guess=i ∧ v.gates≤L ∧ v.heavy≤H) :
    tally m N≤q*(L*(3*L*2^H))+1 := by
  apply heavyLeaves K A I (fun j i=>j=i) _ init P good
  intro a v z
  exact oneIndex fun i k hi hk u c=>(z i hi u).symm.trans (z k hk c)

theorem independentWindows (U : Frame K b M q) (V : Frame K b B r)
    (init : Nat → F) (P : Program F)
    (good : ∀ i,i<B*M → m i=true →
      let A0:=tensor K (graph K U) (graph K V)
      let src:=axis K (graph K U) (graph K V) (window K U) (window K V)
      let v:=result K A0 src i P (startCells K A0 init)
      v.guess=i ∧ v.gates≤L ∧ v.heavy≤H) :
    tally m (B*M)≤(B*q+M*r)*(L*(3*L*2^H))+1 :=
  mixedHeavyBound K _ (axis K _ _ (window K U) (window K V)) init P good
end
end R70Mixed


namespace R70Mixed
open Astra69Sections
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {N M B q d L H : Nat} {b : F} {m : Mark}

structure Ratio (W : Frame K b N q) (d : Nat) where
  top : Samples F
  bot : Samples F
  topFit : Scaled K W.chart W.z q d top
  botFit : Scaled K W.chart W.z q d bot

def Gives {W : Frame K b N q} (P : Ratio K W d) (v : F) (i : Nat) :=
  P.bot i≠𝟘 ∧ P.top i=P.bot i ⊠ v

theorem asFraction {W : Frame K b N q} (P : Ratio K W d) :
    ∃ T : Fraction K (q*d),∀ i,i<N → ∀ v,Gives K P v i →
      Defined K T (W.chart.x i) (W.chart.y i) v := by
  obtain ⟨U,p,e⟩:=P.topFit
  obtain ⟨V,r,k⟩:=P.botFit
  refine ⟨⟨U,V,p,r⟩,?_⟩
  intro i hi v h
  change value K V _ _≠𝟘 ∧ value K U _ _=value K V _ _ ⊠ v
  rw [e _ hi,k _ hi]
  dsimp only
  rw [h.2,K.ma]
  exact ⟨prodNZ K (powerLive K (W.live _ hi) _) h.1,rfl⟩

def Aligned (W : Frame K b (B*M) q) (G : Layout K b M B (q*d)) :=
  ∀ j i,j<B → i<M → W.chart.x (j*M+i)=(G.samples j).x i ∧ W.chart.y (j*M+i)=(G.samples j).y i

variable [DecidableEq F] (W : Frame K b (B*M) q) (G : Layout K b M B (q*d))

theorem mixedLeaf (D : Division K) (link : Aligned K W G) (P : Ratio K W d)
    (fits : ∀ i,i<B*M → m i=true → Gives K P (G.label i) i) :
    tally m (B*M) ≤ M+pairCount B*(3*(q*d)+2) := by
  obtain ⟨T,h⟩:=asFraction K P
  apply packedLabelCapacity K G D T
  intro i hi e j k hj hk eq
  have t:=h i hi _ (fits i hi e)
  rw [← eq,(link j k hj hk).1,(link j k hj hk).2] at t
  rw [← eq]
  exact t

theorem mixedAdaptiveQuotient (D : Division K) (link : Aligned K W G)
    (out : Nat → Ratio K W d) (P : Program F) (init : Nat → F)
    (good : ∀ i,i<B*M → m i=true →
      let v:=result K (graph K W) (window K W) i P (startCells K (graph K W) init)
      Gives K (out v.guess) (G.label i) i ∧ v.gates≤L ∧ v.heavy≤H) :
    tally m (B*M)≤q*(L*(3*L*2^H))+(M+pairCount B*(3*(q*d)+2)) :=
  heavyLeaves K (graph K W) (window K W) (fun j i=>Gives K (out j) (G.label i) i)
    (fun j _=>mixedLeaf K W G D link (out j)) init P good

theorem twoCells {U : Frame K b N q}
    (a c : Cell K (graph K U)) (p : a.weight≤d) (h : c.weight≤d) :
    ∃ V : Ratio K U d,∀ i,V.top i=a.data i ∧ V.bot i=c.data i :=
  ⟨⟨a.data,c.data,(graph K U).raise a.proof p,(graph K U).raise c.proof h⟩,fun _=>⟨rfl,rfl⟩⟩
end R70Mixed


namespace R70Tensor
open Astra69Sections
open R70Mixed (Law Box row col tensor graph)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {N M B d e q r k j : Nat} {b : F} {f : Samples F}

def head {A : Type} (a : A) (v : Nat → A) : Nat → A
  | 0 => a
  | k+1 => v k
def tail {A : Type} (v : Nat → A) (k : Nat) := v (k+1)
def cat {A : Type} : Nat → (Nat → A) → (Nat → A) → (Nat → A)
  | 0,_,v => v
  | k+1,u,v => head (u 0) (cat k (tail u) v)

def dot : Nat → Samples F → Samples F → F
  | 0,_,_ => 𝟘
  | j+1,a,c => a 0 ⊠ c 0 ⊞ dot j (tail a) (tail c)

theorem dotSame {a b c d : Samples F}
    (same : ∀ i,i<k → a i ⊠ b i=c i ⊠ d i) :
    dot K k a b=dot K k c d := by
  induction k generalizing a b c d with
  | zero => rfl
  | succ k ih =>
    rw [dot,dot,same _ (Nat.zero_lt_succ _)]
    exact congrArg (K.add _) (ih (fun i h=>same (i+1) (Nat.succ_lt_succ h)))

theorem dotNull (v : Samples F) (k : Nat) :
    dot K k (fun _=>𝟘) v=𝟘 := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    change 𝟘 ⊠ v 0 ⊞ dot K k (fun _=>𝟘) (tail v)=𝟘
    rw [zm,ih,K.az]

theorem dotScale (a b : Samples F) (s : F) (k : Nat) :
    dot K k a (fun i=>s ⊠ b i)=s ⊠ dot K k a b := by
  induction k generalizing a b with
  | zero => exact (K.mz _).symm
  | succ k ih =>
    change a 0 ⊠ (s ⊠ b 0) ⊞ dot K k (tail a) (fun i=>s ⊠ tail b i)=_
    rw [ih,dot,mulSwap K (a 0),K.ld]

theorem dotDiff (a b c : Samples F) (s : F) (k : Nat) :
    dot K k a (fun i=>sub K (b i) (s ⊠ c i))=
      sub K (dot K k a b) (s ⊠ dot K k a c) := by
  induction k generalizing a b c with
  | zero =>
    change 𝟘=sub K 𝟘 (s ⊠ 𝟘)
    rw [sub,K.mz,nzero,K.az]
  | succ k ih =>
    change a 0 ⊠ sub K (b 0) (s ⊠ c 0) ⊞ dot K k (tail a)
      (fun i=>sub K (tail b i) (s ⊠ tail c i))=_
    rw [ih,dot,dot,sub,sub,sub,K.ld,← nprod,mulSwap K (a 0) s,
        K.ld s,scalarPair]
    exact congrArg (K.add _) (R70Norm.moveNeg (R70Norm.fieldRing K) _ _).symm

theorem dotCat (a b c d : Samples F) (k j : Nat) :
    dot K (k+j) (cat k a c) (cat k b d)=dot K k a b ⊞ dot K j c d := by
  induction k generalizing a b with
  | zero => rw [Nat.zero_add];exact (za K _).symm
  | succ k ih =>
    rw [Nat.succ_add]
    change a 0 ⊠ b 0 ⊞ dot K (k+j) (cat k (tail a) c) (cat k (tail b) d)=_
    rw [ih,dot,K.aa]

theorem hornerColumns {f : Uni F} (p : Poly K d f) :
    ∃ a,∀ x,dot K (d+1) a (power K x)=f x := by
  induction d generalizing f with
  | zero =>
    obtain ⟨a,h⟩:=p
    refine ⟨fun _=>a,?_⟩
    intro x
    change a ⊠ 𝟙 ⊞ 𝟘=f x
    rw [K.az,K.mo,h x]
  | succ d ih =>
    obtain ⟨t,c,g,u,h⟩:=p
    obtain ⟨a,l⟩:=ih (f:=g) ⟨t,u⟩
    refine ⟨head c a,?_⟩
    intro x
    change c ⊠ 𝟙 ⊞ dot K (d+1) a (tail (power K x))=f x
    have s : dot K (d+1) a (tail (power K x))=dot K (d+1) a (fun i=>x ⊠ power K x i) :=
      dotSame K (fun i _=>congrArg (K.mul _) (K.mc (power K x i) x))
    rw [s,dotScale,l,K.mo,h]

theorem fromSpan {f : Uni F} (p : Span K k f) :
    ∃ a,∀ x,dot K k a (power K x)=f x := by
  cases p with
  | inl h => exact ⟨fun _=>𝟘,fun x=>(dotNull K _ _).trans (h x).symm⟩
  | inr h =>
    obtain ⟨d,e,r⟩:=h
    cases k with
    | zero => nomatch e
    | succ k => exact hornerColumns K (padU K r (Nat.le_of_lt_succ e))

def slots (w : Nat) := evenSlots w+oddSlots w
def basis (w : Nat) (x y : F) :=
  cat (evenSlots w) (power K x) (fun j=>y ⊠ power K x j)
theorem slotCount (w : Nat) : slots w=(if w=0 then 1 else w) := by
  cases w with
  | zero => rfl
  | succ w => exact rrColumns w

theorem curveBasis {P : Section F} (p : Bounded K d P) :
    ∃ a,∀ x y,dot K (slots d) a (basis K d x y)=value K P x y := by
  obtain ⟨h,g⟩:=(rrSpanning K _ _).mp p
  obtain ⟨a,u⟩:=fromSpan K h
  obtain ⟨c,v⟩:=fromSpan K g
  refine ⟨cat (evenSlots d) a c,?_⟩
  intro x y
  rw [slots,basis,dotCat,dotScale,u,v];rfl

abbrev Rows (F : Type) := Nat → Samples F
def InSpan (N k : Nat) (v : Rows F) (f : Samples F) :=
  ∃ a,∀ i,i<N → dot K k a (v i)=f i
def Covers (A : Law K N q) (d k : Nat) (v : Rows F) :=
  ∀ f,A.cert d f → InSpan K N k v f

def scaledBasis (D : Division K) (W : Frame K b N q) (d : Nat) (i j : Nat) :=
  D.inv (power K (W.z i) d) ⊠ basis K (q*d) (W.chart.x i) (W.chart.y i) j

theorem scaledCovers [DecidableEq F] (D : Division K) (W : Frame K b N q) (d : Nat) :
    Covers K (graph K W) d (slots (q*d)) (scaledBasis K D W d) := by
  intro f a
  obtain ⟨P,h,e⟩:=a
  obtain ⟨v,u⟩:=curveBasis K h
  refine ⟨v,?_⟩
  intro i hi
  unfold scaledBasis
  rw [dotScale,u,e i hi]
  dsimp only
  rw [← K.ma,K.mc (D.inv _),D.left _ (powerLive K (W.live _ hi) _),om]

-- A finite flattening has a bilinear factorization of the stated length.
def Rank (B M k : Nat) (T : Nat → Nat → F) :=
  ∃ U V : Rows F,∀ j i,j<B → i<M → dot K k (U j) (V i)=T j i

theorem finiteRows {T : Nat → Nat → F} {v : Rows F}
    (p : ∀ j,j<B → InSpan K M k v (T j)) :
    ∃ U : Rows F,∀ j i,j<B → i<M → dot K k (U j) (v i)=T j i := by
  induction B with
  | zero => exact ⟨fun _ _=>𝟘,fun _ _ h=>nomatch h⟩
  | succ B ih =>
    obtain ⟨U,g⟩:=ih (fun j hj=>p _ (Nat.lt_trans hj (Nat.lt_succ_self _)))
    obtain ⟨a,e⟩:=p B (Nat.lt_succ_self _)
    refine ⟨fun j=>if j=B then a else U j,?_⟩
    intro j i hj hi
    dsimp only
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl lt => rw [ite_eq_right (Nat.ne_of_lt lt)];exact g _ _ lt hi
    | inr eq => rw [eq,ite_eq_left rfl];exact e _ hi

theorem rankRows {T : Nat → Nat → F} {v : Rows F}
    (p : ∀ j,j<B → InSpan K M k v (T j)) : Rank K B M k T := by
  obtain ⟨u,h⟩:=finiteRows K p
  exact ⟨u,v,h⟩

theorem biRank [DecidableEq F] (D : Division K)
    (U : Frame K b M q) (V : Frame K b B r)
    (p : Box K (graph K U) (graph K V) d e f) :
    Rank K B M (slots (q*d)) (row M f) ∧ Rank K B M (slots (r*e)) (row M f) := by
  constructor
  · exact rankRows K (fun i hi=>scaledCovers K D U d _ (p.1 i hi))
  · obtain ⟨a,v,h⟩:=rankRows K (T:=col M f) (fun i hi=>scaledCovers K D V e _ (p.2 i hi))
    refine ⟨v,a,?_⟩
    intro i j hi hj
    exact (dotSame K (fun _ _=>K.mc _ _)).trans (h j i hj hi)
end R70Tensor


namespace R70Tensor
open Astra69Sections
open R70Mixed (Law Box row col tensor graph)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {M B d e q r k j : Nat} {b : F}

-- Eliminate one column of a fixed spanning family. No independence
-- of the evaluations is needed, including inside a small chart.
theorem chooseSample [DecidableEq F] (D : Division K) (v : Rows F) (pos : 0<M) :
    ∃ p,p<M ∧ ∀ i,i<M → v i 0 ⊠ (D.inv (v p 0) ⊠ v p 0)=v i 0 := by
  let live:=fun i=>if v i 0=𝟘 then false else true
  cases tallyWitness live M with
  | inl empty =>
    refine ⟨0,pos,?_⟩
    intro i hi
    cases decEq (v i 0) 𝟘 with
    | isTrue h => rw [h,zm]
    | isFalse h => exact False.elim (empty i hi (ite_eq_right h))
  | inr found =>
    obtain ⟨p,hp,u⟩:=found
    have z : v p 0≠𝟘 := by
      intro t
      unfold live at u
      rw [ite_eq_left t] at u
      contradiction
    exact ⟨p,hp,fun i _=>by rw [K.mc (D.inv _),D.left _ z,K.mo]⟩

theorem removeHead (a x y t b c : F) (eq : x ⊠ (t ⊠ y)=x) :
    sub K (a ⊠ x ⊞ b) (x ⊠ (t ⊠ (a ⊠ y ⊞ c)))=sub K b (x ⊠ t ⊠ c) := by
  have h : x ⊠ (t ⊠ (a ⊠ y))=a ⊠ x := by
    rw [mulSwap K t a,mulSwap K x a,eq]
  have z (u v : F) : ∼(u ⊞ v)= ∼u ⊞ ∼v := R70Norm.moveNeg (R70Norm.fieldRing K) _ _
  rw [K.ld t,K.ld x,h,← K.ma x t c,sub,z,
       scalarPair,K.an,za]
  rfl

def rest (v : Rows F) (p : Nat) (t : F) (i j : Nat) :=
  sub K (tail (v i) j) (v i 0 ⊠ t ⊠ tail (v p) j)

theorem remainderSpan {v : Rows F} {p : Nat} (hp : p<M) {t : F}
    (e : ∀ i,i<M → v i 0 ⊠ (t ⊠ v p 0)=v i 0)
    {f : Samples F} (h : InSpan K M (k+1) v f) :
    InSpan K M k (rest K v p t) (fun i=>sub K (f i) (v i 0 ⊠ (t ⊠ f p))) := by
  obtain ⟨a,u⟩:=h
  refine ⟨tail a,?_⟩
  intro i hi
  change dot K k (tail a) (fun j=>sub K (tail (v i) j) (v i 0 ⊠ t ⊠ tail (v p) j))=sub K (f i) (v i 0 ⊠ (t ⊠ f p))
  rw [dotDiff K (tail a) (tail (v i)) (tail (v p)) (v i 0 ⊠ t),← u i hi,← u p hp,dot,dot,removeHead K _ _ _ _ _ _ (e i hi)]

theorem balance (a b : F) : b ⊞ sub K a b=a := by
  rw [sub,addSwap,K.an,K.az]

theorem lawScalar (Z : Law K B r) {v : Samples F} (h : Z.cert e v) (t : F) :
    Z.cert e (fun i=>t ⊠ v i) := by
  have p:=Z.prod (Z.lit t) h
  rw [Nat.zero_add] at p
  exact p

-- One new feature block for each left basis vector. The same feature
-- table is constructed before any input matrix is chosen.
theorem tensorColumns [DecidableEq F] (D : Division K) (M k : Nat)
    (v : Rows F) (Z : Law K B r) {w : Rows F} (right : Covers K Z e j w) :
    ∃ V : Nat → Rows F,∀ T : Nat → Nat → F,
      (∀ y,y<B → InSpan K M k v (T y)) →
      (∀ i,i<M → Z.cert e (fun y=>T y i)) →
      ∃ c : Samples F,∀ y i,y<B → i<M → dot K (k*j) c (V y i)=T y i := by
  cases Nat.eq_zero_or_pos M with
  | inl empty =>
    rw [empty]
    exact ⟨fun _ _ _=>𝟘,fun _ _ _=>⟨fun _=>𝟘,fun _ _ _ h=>nomatch h⟩⟩
  | inr pos =>
    induction k generalizing v with
    | zero =>
      refine ⟨fun _ _ _=>𝟘,?_⟩
      intro T a _
      refine ⟨fun _=>𝟘,?_⟩
      intro y i hy hi
      obtain ⟨c,t⟩:=a _ hy
      rw [Nat.zero_mul]
      exact t i hi
    | succ k ih =>
      obtain ⟨p,hp,comm⟩:=chooseSample K D v pos
      let t:=D.inv (v p 0)
      obtain ⟨V,works⟩:=ih (rest K v p t)
      refine ⟨fun y i=>cat j (fun s=>v i 0 ⊠ w y s) (V y i),?_⟩
      intro T a c
      let z:=fun y=>t ⊠ T y p
      have ok : Z.cert e z:=lawScalar K Z (c p hp) t
      obtain ⟨l,first⟩:=right z ok
      let U:=fun y i=>sub K (T y i) (v i 0 ⊠ z y)
      have inside : ∀ i,i<M → Z.cert e (fun y=>U y i) :=
        fun i hi=>Z.sum (c i hi) (Z.neg (lawScalar K Z ok _))
      obtain ⟨h,last⟩:=works U (fun y hy=>remainderSpan K hp comm (a y hy)) inside
      refine ⟨cat j l h,?_⟩
      intro y i hy hi
      dsimp only
      rw [Nat.succ_mul,Nat.add_comm (k*j),dotCat,dotScale,first y hy,last y i hy hi]
      exact balance K _ _

theorem tensorCovers [DecidableEq F] (D : Division K)
    (A : Law K M q) (Z : Law K B r) {v w : Rows F}
    (left : Covers K A d k v) (right : Covers K Z d j w) :
    ∃ u,Covers K (tensor K A Z) d (k*j) u := by
  obtain ⟨V,fit⟩:=tensorColumns K D M k v Z right
  let u:=fun i l=>R70Mixed.pack K M (fun y x=>V y x l) B i
  refine ⟨u,?_⟩
  intro f h
  change Box K A Z d d f at h
  obtain ⟨a,t⟩:=fit (row M f) (fun y hy=>left _ (h.1 y hy)) h.2
  refine ⟨a,?_⟩
  intro s hs
  obtain ⟨y,i,hy,hi,eq⟩:=R70Mixed.coords hs
  rw [← eq]
  apply Eq.trans _ (t y i hy hi)
  apply dotSame
  exact fun l _=>congrArg (K.mul (a l)) (R70Mixed.readPacked K _ hy hi)

theorem boxColumns [DecidableEq F] (D : Division K)
    (A : Frame K b M q) (Z : Frame K b B r) (d : Nat) :
    ∃ u,Covers K (tensor K (graph K A) (graph K Z)) d (slots (q*d)*slots (r*d)) u :=
  tensorCovers K D _ _ (scaledCovers K D A d) (scaledCovers K D Z d)

theorem tripleColumns [DecidableEq F] (D : Division K) {N s : Nat}
    (U : Frame K b M q) (V : Frame K b B r) (W : Frame K b N s) (d : Nat) :
    ∃ x,Covers K (tensor K (tensor K (graph K U) (graph K V)) (graph K W)) d
      (slots (q*d)*slots (r*d)*slots (s*d)) x := by
  obtain ⟨v,h⟩:=boxColumns K D U V d
  exact tensorCovers K D _ _ h (scaledCovers K D W d)
end R70Tensor


namespace R70Sign
open Astra69Parity
open Astra69Sections (Domain Division power powerProduct powerTogether prodNZ two nm nneg om za zm sub)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

def sign : Bool → F
  | false => 𝟙
  | true => ∼𝟙
def oddBit : Nat → Bool
  | 0 => false
  | k+1 => !(oddBit k)

theorem signTimes (a b : Bool) : sign K a ⊠ sign K b=sign K (a ^^ b) := by
  cases a <;> cases b
  · exact K.mo _
  · exact om K _
  · exact K.mo _
  · change ∼𝟙 ⊠ ∼𝟙=𝟙
    rw [nm,om,nneg]
theorem oddDouble (j : Nat) : oddBit (j+j)=false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : j+1+(j+1)=j+j+1+1 := by rw [Nat.succ_add];rfl
    rw [e,oddBit,oddBit,ih];rfl
theorem signPower (s : Bool) (n : Nat) :
    power K (sign K s) n=sign K (oddBit n && s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,ih,signTimes,oddBit]
    cases oddBit n <;> cases s <;> rfl
theorem allPatterns (s : Bool) (j : Nat) :
    power K (sign K s) (j+j+1)=sign K s := by
  rw [signPower,oddBit,oddDouble];rfl

theorem powerOrder (x : F) (d e : Nat) : power K (power K x d) e=power K x (d*e) := by
  induction e with
  | zero => rfl
  | succ e ih => rw [power,ih,Nat.mul_succ,powerTogether]

def monomial (x : Nat → F) (e : Nat → Nat) : Nat → F
  | 0 => 𝟙
  | j+1 => monomial x e j ⊠ power K (x j) (e j)
def oddRow (e : Nat → Nat) : Mask := fun j=>oddBit (e j)

theorem monomialCharacter (x : Nat → F) (e : Nat → Nat) (s : Mask) (half n : Nat)
    (values : ∀ i,i<n → power K (x i) half=sign K (s i)) :
    power K (monomial K x e n) half=sign K (dot (oddRow e) s n) := by
  induction n with
  | zero => exact R70Tower.onePower K _
  | succ n ih =>
    rw [monomial,powerProduct,ih (fun i hi=>values _ (Nat.lt_trans hi (Nat.lt_succ_self _))),
      powerOrder K (x n) (e n),Nat.mul_comm (e n),← powerOrder,values _ (Nat.lt_succ_self _),
      signPower,signTimes,dot]
    rfl

theorem evenPowerLosesSign (s : Bool) (j : Nat) :
    power K (sign K s) (j+j)=𝟙 := by rw [signPower,oddDouble];rfl

theorem fieldCharacter [DecidableEq F] {x : F} {h : Nat}
    (fermat : power K x (h+h)=𝟙) :
    power K x h=sign K (if power K x h=𝟙 then false else true) := by
  let a:=power K x h
  cases decEq (power K x h) 𝟙 with
  | isTrue eq => rw [ite_eq_left eq];exact eq
  | isFalse ne =>
    rw [ite_eq_right ne]
    have pair:=Astra69Sections.prodGap K a 𝟙
    have h1 : Astra69Sections.sq K a=𝟙 := (powerTogether K x h h).symm.trans fermat
    rw [h1,show Astra69Sections.sq K 𝟙=𝟙 from K.mo _,show sub K 𝟙 𝟙=𝟘 from K.an _,K.mc] at pair
    have t:=K.regular _ _ (Astra69Sections.diffNZ K ne) pair
    change a= ∼𝟙
    exact Astra69Sections.acancel K ((K.ac _ _).trans (t.trans (K.an _).symm))

-- Linear combinations of masks may be chosen after seeing earlier answers.
inductive Generated (U : Table) (r : Nat) : Mask → Prop where
  | clear : Generated U r (fun _=>false)
  | basic (i : Nat) (hi : i<r) : Generated U r (U i)
  | add {q v : Mask} (a : Generated U r q) (b : Generated U r v) (take : Bool) :
      Generated U r (combine q v take)

variable {T U : Table} {n w r : Nat} {s z : Mask}

theorem annihilated (h : Generated U r s) (k : Kernel U z r n) : dot s z n=false := by
  induction h with
  | clear => rw [dotSwap,dotClear]
  | basic i hi => exact k.2 i hi
  | add a b take l g => rw [dotMix,l,g];cases take <;> rfl

theorem rankNeeded (P : Plan w) (no : Empty T n w) (distinct : Different T n w)
    (miss : Astra69Parity.run T n P=false) (find : ∀ V,Single V n w → Astra69Parity.run V n P=true)
    (spans : ∀ i,i<count T n P → Generated U r (requests T n P i)) : n≤r := by
  cases Nat.lt_or_ge r n with
  | inr ge => exact ge
  | inl lt =>
    obtain ⟨z,k⟩:=nullMask U n r lt
    obtain ⟨u,yes⟩:=oneChanged T no distinct z k.1
    have same:=replayPlan (n:=n) T (disturb T z u) P
      (fun j hj=>blind T z u _ (annihilated (spans j hj) k))
    rw [miss,find _ yes] at same
    contradiction

abbrev Powers := Nat → Nat
inductive Batch (w : Nat) where
  | finish (yes : Bool)
  | ask (lines : List Powers) (next : List (Packing w) → Batch w)
def reads (T : Table) (n w : Nat) : List Powers → List (Packing w)
  | [] => []
  | x::xs => see T (oddRow x) n w :: reads T n w xs
def answer (T : Table) (n : Nat) : Batch w → Bool
  | .finish y => y
  | .ask rows next => answer T n (next (reads T n w rows))
def depth (T : Table) (n : Nat) : Batch w → Nat
  | .finish _ => 0
  | .ask rows next => depth T n (next (reads T n w rows))+1
def lanes (T : Table) (n : Nat) : Batch w → Nat
  | .finish _ => 0
  | .ask rows next => rows.length+lanes T n (next (reads T n w rows))
def issue : List Powers → (List (Packing w) → Plan w) → Plan w
  | [],k => k []
  | x::xs,k => .ask (oddRow x) (fun a=>issue xs (fun l=>k (a::l)))
def serial : Batch w → Plan w
  | .finish y => .stop y
  | .ask rows next => issue rows (fun x=>serial (next x))
def narrow (a : Nat) : Batch w → Prop
  | .finish _ => True
  | .ask rows next => rows.length≤a ∧ ∀ x,narrow a (next x)

theorem chargeBatch (T : Table) (n : Nat) (lines : List Powers) (k : List (Packing w) → Plan w) :
    Astra69Parity.run T n (issue lines k)=Astra69Parity.run T n (k (reads T n w lines)) ∧
    count T n (issue lines k)=lines.length+count T n (k (reads T n w lines)) := by
  induction lines generalizing k with
  | nil => rw [List.length_nil,Nat.zero_add];exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have a:=ih (fun l=>k (see T (oddRow x) n w::l))
    refine ⟨a.1,?_⟩
    rw [issue,count,a.2,List.length_cons,Nat.succ_add];rfl

theorem exactSerial (T : Table) (n : Nat) (P : Batch w) :
    Astra69Parity.run T n (serial P)=answer T n P ∧ count T n (serial P)=lanes T n P := by
  induction P with
  | finish => exact ⟨rfl,rfl⟩
  | ask rows next ih =>
    obtain ⟨f,c⟩:=chargeBatch T n rows (fun x=>serial (next x))
    rw [serial,f,c,answer,lanes,(ih _).1,(ih _).2]
    exact ⟨rfl,rfl⟩

theorem batchVolume (T : Table) (n a : Nat) (P : Batch w) (h : narrow a P) :
    lanes T n P≤depth T n P*a := by
  induction P with
  | finish => exact Nat.zero_le _
  | ask rows next ih =>
    rw [lanes,depth,Nat.succ_mul,Nat.add_comm rows.length]
    exact Nat.add_le_add (ih _ (h.2 _)) h.1

theorem batchedFloor (P : Batch w) (no : Empty T n w) (different : Different T n w)
    (miss : answer T n P=false) (find : ∀ V,Single V n w → answer V n P=true)
    (a : Nat) (h : narrow a P) :
    n≤lanes T n P ∧ n≤depth T n P*a := by
  have r:=adaptiveCost T (serial P) no different ((exactSerial T n P).1.trans miss)
    (fun V e=>(exactSerial V n P).1.trans (find V e))
  rw [(exactSerial T n P).2] at r
  exact ⟨r,Nat.le_trans r (batchVolume _ _ _ P h)⟩
end R70Sign


namespace R70DegreeTest
open Astra69Sections
open R70Tensor (head tail)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {a : F} {ts : List F} {w h d : Nat}

-- A divided difference at a distinguished good input and a list of bad inputs.
def Clean (a : F) : List F → Prop
  | [] => True
  | t::xs => a≠t ∧ (∀ x,x∈xs → x≠t) ∧ Clean a xs
def apart (D : Division K) (t : F) (f : Uni F) (x : F) :=
  D.inv (sub K x t) ⊠ sub K (f x) (f t)

variable (D : Division K)
def diff (a : F) : List F → Uni F → F
  | [],f => f a
  | t::l,f => diff a l (apart K D t f)

theorem diffSame {f g : Uni F} (u : f a=g a) (p : ∀ x,x∈ts → f x=g x) :
    diff K D a ts f=diff K D a ts g := by
  induction ts generalizing f g with
  | nil => exact u
  | cons t ts ih =>
    rw [diff,diff]
    apply ih
    · rw [apart,apart,u,p t (.head _)]
    · intro x hx
      rw [apart,apart,p x (.tail _ hx),p t (.head _)]

theorem sub0 (a : F) : sub K a 𝟘=a := by rw [sub,nzero,K.az]
theorem diffZeroFun {f : Uni F} (z : ∀ x,f x=𝟘) : diff K D a ts f=𝟘 := by
  induction ts generalizing f with
  | nil => exact z a
  | cons t ts ih =>
    rw [diff]
    apply ih
    intro x
    rw [apart,z,z,sub0,K.mz]

theorem diffLive {f : Uni F} (clean : Clean a ts) (live : f a≠𝟘) (z : ∀ t,t∈ts → f t=𝟘) :
    diff K D a ts f≠𝟘 := by
  induction ts generalizing f with
  | nil => exact live
  | cons t ts ih =>
    rw [diff]
    apply ih clean.2.2
    · rw [apart,z t (.head _),sub0]
      apply prodNZ K _ live
      intro eq
      have h:=D.left (sub K a t) (diffNZ K clean.1)
      rw [eq,K.mz] at h
      exact K.unit h.symm
    · intro x hx
      rw [apart,z x (.tail _ hx),z t (.head _),sub0,K.mz]

theorem diffAdd (f g : Uni F) :
    diff K D a ts (fun x=>f x ⊞ g x)=diff K D a ts f ⊞ diff K D a ts g := by
  induction ts generalizing f g with
  | nil => rfl
  | cons t ts ih =>
    rw [diff,diff,diff,← ih]
    have eq (x : F) : apart K D t (fun y=>f y ⊞ g y) x=apart K D t f x ⊞ apart K D t g x := by
      have r (v w : F) : ∼(v ⊞ w)= ∼v ⊞ ∼w := R70Norm.moveNeg (R70Norm.fieldRing K) _ _
      dsimp only [apart,sub]
      rw [r,scalarPair,← K.ld]
    exact diffSame K D (eq a) (fun x _=>eq x)

theorem diffScale (c : F) (f : Uni F) :
    diff K D a ts (fun x=>c ⊠ f x)=c ⊠ diff K D a ts f := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    rw [diff,diff,← ih]
    have eq (x : F) : apart K D t (fun y=>c ⊠ f y) x=c ⊠ apart K D t f x := by
      dsimp only [apart,sub]
      rw [nprod,← K.ld,mulSwap K _ c]
    exact diffSame K D (eq a) (fun x _=>eq x)

theorem vanishDegree {f : Uni F} (clean : Clean a ts)
    (cap : Poly K d f) (short : d<ts.length) : diff K D a ts f=𝟘 := by
  induction ts generalizing d f with
  | nil => nomatch short
  | cons t l ih =>
    rw [diff]
    cases d with
    | zero =>
      obtain ⟨c,h⟩:=cap
      apply diffZeroFun K D
      intro x
      rw [apart,h x,h t,(diffZero K).mpr rfl,K.mz]
    | succ d =>
      obtain ⟨c,h⟩:=cap
      obtain ⟨g,u,e⟩:=hornerQuotient K h t
      have eq (x : F) (ne : x≠t) : apart K D t f x=g x := by
        have z : sub K (f x) (f t)=sub K x t ⊠ g x := by
          rw [e x,R70Motion.cancelRight]
          rfl
        rw [apart,z,← K.ma,K.mc (D.inv _),D.left (sub K x t) (diffNZ K ne),om]
      rw [diffSame K D (eq a clean.1) (fun x hx=>eq x (clean.2.1 _ hx))]
      exact ih clean.2.2 ⟨c,u⟩ (Nat.le_of_succ_le_succ short)

theorem exponentPoly (d : Nat) : Poly K d (fun x=>power K x d) := by
  induction d with
  | zero => exact ⟨𝟙,fun _=>rfl⟩
  | succ d ih =>
    obtain ⟨a,h⟩:=ih
    exact ⟨_,prodLead K h (idLead K)⟩

abbrev Detector (F : Type) := Samples F → F
def slice (f : Detector F) (x : F) (v : Samples F) := f (head x v)
def form (a : F) (ts : List F) : Nat → Detector F → F
  | 0,f => f (fun _=>𝟘)
  | w+1,f => diff K D a ts (fun x=>form a ts w (slice f x))
def Off (a : F) (ts : List F) : Nat → Detector F → Prop
  | 0,f => f (fun _=>𝟘)=𝟘
  | w+1,f => Off a ts w (slice f a) ∧ ∀ x,x∈ts → Off a ts w (slice f x)
def Detect (a : F) (ts : List F) : Nat → Detector F → Prop
  | 0,f => f (fun _=>𝟘)≠𝟘
  | w+1,f => Detect a ts w (slice f a) ∧ ∀ x,x∈ts → Off K a ts w (slice f x)

variable {P Q : Detector F}
theorem formSame (eq : ∀ s,P s=Q s) : form K D a ts w P=form K D a ts w Q := by
  induction w generalizing P Q with
  | zero => exact eq _
  | succ w ih =>
    rw [form,form]
    exact diffSame K D (ih (fun _=>eq _)) (fun _ _=>ih (fun _=>eq _))

theorem formAdd (P Q : Detector F) (a : F) (ts : List F) (w : Nat) :
    form K D a ts w (fun v=>P v ⊞ Q v)=form K D a ts w P ⊞ form K D a ts w Q := by
  induction w generalizing P Q with
  | zero => rfl
  | succ w ih =>
    rw [form,form,form,← diffAdd]
    exact diffSame K D (ih _ _) (fun _ _=>ih _ _)

theorem formScale (c : F) (P : Detector F) (a : F) (ts : List F) (w : Nat) :
    form K D a ts w (fun v=>c ⊠ P v)=c ⊠ form K D a ts w P := by
  induction w generalizing P with
  | zero => rfl
  | succ w ih =>
    rw [form,form,← diffScale]
    exact diffSame K D (ih _) (fun _ _=>ih _)

theorem offZero (h : Off K a ts w P) : form K D a ts w P=𝟘 := by
  induction w generalizing P with
  | zero => exact h
  | succ w ih =>
    rw [form]
    exact (diffSame K D (g:=fun _=>𝟘) (ih h.1) (fun x hx=>ih (h.2 x hx))).trans
      (diffZeroFun K D (fun _=>rfl))

theorem detectorLive (clean : Clean a ts) (h : Detect K a ts w P) :
    form K D a ts w P≠𝟘 := by
  induction w generalizing P with
  | zero => exact h
  | succ w ih =>
    rw [form]
    exact diffLive K D clean (ih h.1) (fun x hx=>offZero K D (h.2 x hx))
end R70DegreeTest


namespace R70DegreeTest
open Astra69Sections
open R70Tensor (head tail)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {a : F} {ts : List F} {w h d e : Nat} {P Q : Detector F}

abbrev Powers := Nat → Nat
def total : Nat → Powers → Nat
  | 0,_ => 0
  | n+1,r => r 0+total n (tail r)
def mon : Nat → Powers → Samples F → F
  | 0,_,_ => 𝟙
  | n+1,r,v => power K (v 0) (r 0) ⊠ mon n (tail r) (tail v)

-- Finite sums of scalar monomials with arbitrary coefficient cancellation.
inductive Degree (w d : Nat) : Detector F → Prop where
  | term (c : F) (r : Powers) (small : total w r≤d) :
      Degree w d (fun v=>c ⊠ mon K w r v)
  | add {P Q : Detector F} (p : Degree w d P) (q : Degree w d Q) :
      Degree w d (fun v=>P v ⊞ Q v)
  | same {P Q : Detector F} (p : Degree w d P) (eq : ∀ v,P v=Q v) :
      Degree w d Q

variable (D : Division K)
theorem monomialMiss (w : Nat) (r : Powers) (clean : Clean a ts)
    (low : total w r<w*ts.length) : form K D a ts w (mon K w r)=𝟘 := by
  induction w generalizing r with
  | zero => rw [Nat.zero_mul] at low;nomatch low
  | succ w ih =>
    let m:=form K D a ts w (mon K w (tail r))
    have eq (x : F) : form K D a ts w (slice (mon K (w+1) r) x)=m ⊠ power K x (r 0) :=
      (formScale K D (power K x (r 0)) (mon K w (tail r)) a ts w).trans (K.mc _ _)
    rw [form,diffSame K D (g:=fun x=>m ⊠ power K x (r 0)) (eq a) (fun x _=>eq x),diffScale]
    cases Nat.lt_or_ge (r 0) ts.length with
    | inl lt =>
      rw [vanishDegree K D clean (exponentPoly K _) lt,K.mz]
    | inr le =>
      have l : total w (tail r)<w*ts.length := by
        cases Nat.lt_or_ge (total w (tail r)) (w*ts.length) with
        | inl t => exact t
        | inr z =>
          rw [total,Nat.succ_mul,Nat.add_comm (w*ts.length)] at low
          exact False.elim (Nat.not_lt_of_ge (Nat.add_le_add le z) low)
      unfold m
      rw [ih _ l,zm]

theorem degreeMiss (clean : Clean a ts) (p : Degree K w d P) (low : d<w*ts.length) :
    form K D a ts w P=𝟘 := by
  induction p with
  | term c r small =>
    rw [formScale,monomialMiss K D w r clean (Nat.lt_of_le_of_lt small low),K.mz]
  | add p q ih jh => rw [formAdd,ih,jh,K.az]
  | same p eq ih => rw [← formSame K D eq,ih]

include D in
theorem detectorFloor (clean : Clean a ts) (p : Degree K w d P)
    (test : Detect K a ts w P) : w*ts.length≤d := by
  cases Nat.lt_or_ge d (w*ts.length) with
  | inr h => exact h
  | inl h => exact False.elim (detectorLive K D clean test (degreeMiss K D clean p h))

def rowScore (h : Nat) : Nat → Detector F
  | 0,_ => 𝟙
  | w+1,v => (𝟙 ⊞ power K (v 0) h) ⊠ rowScore h w (tail v)

theorem prefixDegree (h : Nat) (p : Degree K w d P) :
    Degree K (w+1) (d+h) (fun v=>(𝟙 ⊞ power K (v 0) h) ⊠ P (tail v)) := by
  induction p with
  | term c r u =>
    have ok (i : Nat) (le : i≤h) : total (w+1) (head i r)≤d+h := by
      change i+total w r≤d+h
      rw [Nat.add_comm i]
      exact Nat.add_le_add u le
    apply Degree.same (Degree.add (Degree.term c _ (ok 0 (Nat.zero_le _))) (Degree.term c _ (ok h (Nat.le_refl _))))
    intro v
    change c ⊠ (𝟙 ⊠ mon K w r (tail v)) ⊞ c ⊠ (power K (v 0) h ⊠ mon K w r (tail v))=_
    rw [om,mulSwap K c (power K _ _),rd,om]
  | add p q ih jh =>
    apply Degree.same (Degree.add ih jh)
    exact fun _=>(K.ld _ _ _).symm
  | same p eq ih =>
    exact Degree.same ih (fun v=>congrArg (K.mul _) (eq (tail v)))

theorem scoreDegree (h w : Nat) : Degree K w (w*h) (rowScore K h w) := by
  induction w with
  | zero =>
    exact Degree.same (Degree.term 𝟙 (fun _=>0) (Nat.zero_le _)) (fun _=>K.mo _)
  | succ w ih => rw [Nat.succ_mul];exact prefixDegree K h ih

theorem allOff {P : Detector F} (z : ∀ v,P v=𝟘) : Off K a ts w P := by
  induction w generalizing P with
  | zero => exact z _
  | succ w ih => exact ⟨ih (fun _=>z _),fun _ _=>ih (fun _=>z _)⟩

theorem scaleOff {P : Detector F} (s : F) (p : Off K a ts w P) :
    Off K a ts w (fun v=>s ⊠ P v) := by
  induction w generalizing P with
  | zero =>
    change P (fun _=>𝟘)=𝟘 at p
    change s ⊠ P (fun _=>𝟘)=𝟘
    rw [p,K.mz]
  | succ w ih => exact ⟨ih p.1,fun x hx=>ih (p.2 x hx)⟩

theorem scaleDetect {P : Detector F} {s : F} (live : s≠𝟘) (p : Detect K a ts w P) :
    Detect K a ts w (fun v=>s ⊠ P v) := by
  induction w generalizing P with
  | zero => exact prodNZ K live p
  | succ w ih => exact ⟨ih p.1,fun x hx=>scaleOff K s (p.2 x hx)⟩

theorem scoreDetect (w : Nat) (char : two K 𝟙≠𝟘) (good : power K a h=𝟙)
    (bad : ∀ x,x∈ts → power K x h= ∼𝟙) :
    Detect K a ts w (rowScore K h w) := by
  induction w with
  | zero => exact K.unit
  | succ w ih =>
    constructor
    · have nz : 𝟙 ⊞ power K a h≠𝟘 := by rw [good];exact char
      exact scaleDetect K nz ih
    · intro x hx
      apply allOff
      intro v
      change (𝟙 ⊞ power K x h) ⊠ rowScore K h w v=𝟘
      rw [bad _ hx,K.an,zm]

include D in
theorem sharpRawDegree (w : Nat) (char : two K 𝟙≠𝟘) (clean : Clean a ts)
    (size : ts.length=h) (good : power K a h=𝟙) (bad : ∀ x,x∈ts → power K x h= ∼𝟙) :
    (Degree K w (w*h) (rowScore K h w) ∧ Detect K a ts w (rowScore K h w)) ∧
    ∀ P d,Degree K w d P → Detect K a ts w P → w*h≤d := by
  refine ⟨⟨scoreDegree K h w,scoreDetect K w char good bad⟩,?_⟩
  intro P d cap test
  rw [← size]
  exact detectorFloor K D clean cap test
end R70DegreeTest


namespace R70DegreeTest
open Astra69Sections
open R70Tensor (head tail)
open Astra69Parity (Mask Table ZeroRow Empty Single)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {a : F} {ts : List F} {w h d e n : Nat} {P Q : Detector F}

theorem exponentsTogether (r s : Powers) (w : Nat) :
    total w (fun i=>r i+s i)=total w r+total w s := by
  induction w generalizing r s with
  | zero => rfl
  | succ w ih =>
    change (r 0+s 0)+total w (fun i=>tail r i+tail s i)=_
    rw [ih,total,total,Nat.add_assoc,Nat.add_left_comm (s 0),← Nat.add_assoc]

theorem monTimes (r s : Powers) (w : Nat) (v : Samples F) :
    mon K w (fun i=>r i+s i) v=mon K w r v ⊠ mon K w s v := by
  induction w generalizing r s v with
  | zero => exact (K.mo _).symm
  | succ w ih =>
    change power K (v 0) (r 0+s 0) ⊠ mon K w (fun i=>tail r i+tail s i) (tail v)=_
    rw [ih,powerTogether,timesCross]
    rfl

theorem degreeMul (p : Degree K w d P) (q : Degree K w e Q) :
    Degree K w (d+e) (fun v=>P v ⊠ Q v) := by
  induction p with
  | add p r ih jh =>
    exact Degree.same (Degree.add ih jh) (fun _=>(rd K _ _ _).symm)
  | same h eq ih =>
    exact Degree.same ih (fun v=>congrArg (fun a=>a ⊠ Q v) (eq v))
  | term a r u =>
    induction q with
    | add q m ih jh => exact Degree.same (Degree.add ih jh) (fun _=>(K.ld _ _ _).symm)
    | same h eq ih => exact Degree.same ih (fun v=>congrArg (K.mul _) (eq v))
    | term b s l =>
      have t:=Nat.add_le_add u l
      rw [← exponentsTogether] at t
      apply Degree.same (Degree.term (a ⊠ b) _ t)
      intro v
      dsimp only
      rw [monTimes,timesCross]

theorem constantDegree (a : F) (w d : Nat) : Degree K w d (fun _=>a) := by
  have e : total w (fun _=>0)=0 := by
    induction w with
    | zero => rfl
    | succ w ih =>
      change 0+total w (fun _=>0)=0
      rw [ih]
  have q : ∀ v,mon K w (fun _=>0) v=𝟙 := by
    clear e
    induction w with
    | zero => exact fun _=>rfl
    | succ w ih =>
      intro v
      change 𝟙 ⊠ mon K w (fun _=>0) (tail v)=𝟙
      rw [ih,K.mo]
  exact Degree.same (Degree.term a (fun _=>0) (by rw [e];exact Nat.zero_le d))
    (fun v=>by rw [q v,K.mo])

theorem degreePower (p : Degree K w d P) (e : Nat) :
    Degree K w (d*e) (fun v=>power K (P v) e) := by
  induction e with
  | zero => exact constantDegree K _ _ _
  | succ e ih =>
    rw [Nat.mul_succ]
    exact degreeMul K ih p

theorem characterFloor (D : Division K) (clean : Clean a ts) (size : ts.length=h)
    (pos : 0<h) (p : Degree K w d P)
    (detect : Detect K a ts w (fun v=>𝟙 ⊞ power K (P v) h)) : w≤d := by
  have s:=detectorFloor K D clean (Degree.add (constantDegree K 𝟙 w (d*h)) (degreePower K p h)) detect
  rw [size] at s
  exact Nat.le_of_mul_le_mul_right s pos

theorem powerZero [DecidableEq F] {x : F} (k : Nat) : power K x (k+1)=𝟘 ↔ x=𝟘 := by
  constructor
  · intro e
    cases decEq x 𝟘 with
    | isTrue t => exact t
    | isFalse ne => exact False.elim (powerLive K ne _ e)
  · intro eq
    rw [power,eq,K.mz]

def Marked (h w : Nat) (v : Samples F) (s : Mask) :=
  ∀ j,j<w → power K (v j) h=R70Sign.sign K (s j)
def Matches (w : Nat) (s : Mask) := ∀ j,j<w → s j=false

theorem rowHit {v : Samples F} {s : Mask} (p : Marked K h w v s) (m : Matches w s) :
    rowScore K h w v=power K (two K 𝟙) w := by
  induction w generalizing v s with
  | zero => rfl
  | succ w ih =>
    have x:=p _ (Nat.zero_lt_succ _)
    rw [m _ (Nat.zero_lt_succ _)] at x
    have g:=ih (v:=tail v) (s:=tail s) (fun j hj=>p _ (Nat.succ_lt_succ hj))
      (fun j hj=>m _ (Nat.succ_lt_succ hj))
    rw [rowScore,x,g,power.eq_2 K (two K 𝟙) w,K.mc]
    rfl

theorem rowMiss {v : Samples F} {s : Mask} (p : Marked K h w v s) (m : ¬ Matches w s) :
    rowScore K h w v=𝟘 := by
  induction w generalizing v s with
  | zero => exact False.elim (m (fun _ e=>nomatch e))
  | succ w ih =>
    cases eq:s 0 with
    | true =>
      have t:=p 0 (Nat.zero_lt_succ _)
      rw [eq] at t
      rw [rowScore,t,R70Sign.sign,K.an,zm]
    | false =>
      have fail : ¬Matches w (tail s) := by
        intro ok
        apply m
        intro i hi
        cases i with
        | zero => exact eq
        | succ i => exact ok i (Nat.le_of_succ_le_succ hi)
      rw [rowScore,ih (v:=tail v) (s:=tail s) (fun j hj=>p _ (Nat.succ_lt_succ hj)) fail,K.mz]

def combined (weights : Nat → F) (V : Nat → Samples F) (h w : Nat) : Nat → F
  | 0 => 𝟘
  | n+1 => combined weights V h w n ⊞ weights n ⊠ rowScore K h w (V n)

variable {V : Nat → Samples F} {T : Table}
theorem combinedEmpty (weights : Nat → F) (p : ∀ i,i<n → Marked K h w (V i) (T i))
    (no : Empty T n w) : combined K weights V h w n=𝟘 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [combined,rowMiss K (p n (Nat.lt_succ_self _)) (no _ (Nat.lt_succ_self _)),K.mz,K.az]
    exact ih (fun i hi=>p _ (Nat.lt_trans hi (Nat.lt_succ_self _)))
      (fun i hi=>no _ (Nat.lt_trans hi (Nat.lt_succ_self _)))

theorem combinedOne (weights : Nat → F) (p : ∀ i,i<n → Marked K h w (V i) (T i))
    {i : Nat} (hi : i<n) (hit : ZeroRow T w i) (only : ∀ j,j<n → ZeroRow T w j → j=i) :
    combined K weights V h w n=weights i ⊠ power K (two K 𝟙) w := by
  induction n with
  | zero => nomatch hi
  | succ n ih =>
    have prior : ∀ j,j<n → Marked K h w (V j) (T j):=fun j u=>p _ (Nat.lt_trans u (Nat.lt_succ_self _))
    rw [combined]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl lt =>
      have miss : ¬ZeroRow T w n := fun t=>Nat.ne_of_lt lt (only _ (Nat.lt_succ_self _) t).symm
      rw [rowMiss K (p _ (Nat.lt_succ_self _)) miss,K.mz,K.az]
      exact ih prior lt (fun j hj=>only _ (Nat.lt_trans hj (Nat.lt_succ_self _)))
    | inr eq =>
      rw [eq] at hit only ⊢
      have no : Empty T n w:=fun j hj z=>Nat.ne_of_lt hj (only j (Nat.lt_trans hj (Nat.lt_succ_self _)) z)
      rw [combinedEmpty K weights prior no,za,rowHit K (p _ (Nat.lt_succ_self _)) hit]

theorem additiveSignTest (char : two K 𝟙≠𝟘)
    (p : ∀ i,i<n → Marked K h w (V i) (T i)) :
    (Empty T n w → combined K (fun _=>𝟙) V h w n=𝟘) ∧
    (Single T n w → combined K (fun _=>𝟙) V h w n≠𝟘) := by
  refine ⟨combinedEmpty K _ p,?_⟩
  rintro ⟨i,hi,hit,only⟩
  rw [combinedOne K _ p hi hit only,om]
  exact powerLive K char _
end R70DegreeTest


namespace R70Freedom
open Astra69Sections
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {b : F} {N : Nat}

-- Separate injectivity of chart maps is insufficient on a common index.
def recode (C : Chart K b N) (xsep : ∀ i j,i<N → j<N → C.x i=C.x j → i=j)
    (m : Mark) : Chart K b N where
  x:=C.x
  y:=fun i=>if m i then C.y i else ∼(C.y i)
  curve:=by
    intro i hi
    cases m i with
    | true => exact C.curve i hi
    | false => exact (minusSquare K _).trans (C.curve i hi)
  distinct:=fun i j hi hj e _=>xsep i j hi hj e

theorem arbitraryTest (C : Chart K b N)
    (xsep : ∀ i j,i<N → j<N → C.x i=C.x j → i=j) (off : ∀ i,i<N → two K (C.y i)≠𝟘)
    (m : Mark) (i : Nat) (hi : i<N) :
    sub K (C.y i) ((recode K C xsep m).y i)=𝟘 ↔ m i=true := by
  apply Iff.trans (diffZero K)
  change C.y i=(if m i then C.y i else ∼(C.y i)) ↔ _
  cases h:m i with
  | true => exact ⟨fun _=>rfl,fun _=>rfl⟩
  | false =>
    constructor
    · intro e
      have t:=K.an (C.y i)
      change C.y i= ∼(C.y i) at e
      rw [← e] at t
      exact False.elim (off _ hi t)
    · intro e;contradiction

theorem arbitraryFamily (C : Chart K b N)
    (xsep : ∀ i j,i<N → j<N → C.x i=C.x j → i=j) (off : ∀ i,i<N → two K (C.y i)≠𝟘)
    (m : Nat → Mark) :
    ∃ D : Nat → Chart K b N,∀ j i,i<N → (D j).x i=C.x i ∧
      (sub K (C.y i) ((D j).y i)=𝟘 ↔ m j i=true) :=
  ⟨fun j=>recode K C xsep (m j),fun j i hi=>⟨rfl,arbitraryTest K C xsep off (m j) i hi⟩⟩
end R70Freedom


namespace R70Fiber
open Astra69Sections
open R70Norm (Coefs ops fieldRing sec run atQuadratic valPair companion)
open R70Motion (Dual Point fixed input dualRing Arm reprPoly Chord On flip)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {x y u v b : F}

theorem factorAtTwo [DecidableEq F] {q : R70Norm.Quad F} {g : Coefs F}
    (a : q.a≠𝟘) (r₁ : atQuadratic (ops (fieldRing K)) q x=𝟘)
    (r₂ : atQuadratic (ops (fieldRing K)) q y=𝟘)
    (sum : q.m=q.a ⊠ x ⊞ q.a ⊠ y)
    (z : (run (fieldRing K) q g).res=𝟘) :
    R70Norm.eval (fieldRing K) x g=𝟘 ∨ R70Norm.eval (fieldRing K) y g=𝟘 := by
  let O:=fieldRing K
  change (run O q g).res=𝟘 at z
  have h : companion O q x=O.mul q.a y := by
    change q.m ⊞ ∼(q.a ⊠ x)=q.a ⊠ y
    rw [sum,K.ac (q.a ⊠ x),K.aa,K.an,K.az]
  have e:=(R70Norm.rootFactor O r₁ g).2
  rw [h,(R70Norm.rootFactor O r₂ g).1,R70Norm.programScale,z] at e
  have live (k : Nat) : R70Norm.powA O q.a k≠𝟘 := by
    induction k with
    | zero => exact K.unit
    | succ k ih => exact prodNZ K a ih
  cases decEq (R70Norm.eval O x g) 𝟘 with
  | isTrue p => exact .inl p
  | isFalse p => exact .inr (K.regular _ _ (live _) (K.regular _ _ p e.symm))

def project : Coefs (Dual F) → Coefs F
  | .last d => .last d.x
  | .more d g => .more d.x (project g)
def base (g : Coefs (Dual F)) (x : F) := R70Norm.eval (fieldRing K) x (project g)
theorem baseValue (g : Coefs (Dual F)) (r : Dual F) :
    (R70Norm.eval (dualRing K) r g).x=base K g r.x := by
  induction g with
  | last => rfl
  | more d g ih => exact congrArg (fun z=>d.x ⊞ r.x ⊠ z) ih

theorem projectMap : R70Norm.Map (ops (dualRing K)) (ops (fieldRing K)) Dual.x :=
  ⟨rfl,rfl,fun _ _=>rfl,fun _=>rfl,fun _ _=>rfl⟩

theorem projectRun (q : R70Norm.Quad (Dual F)) (g : Coefs (Dual F)) :
    R70Norm.mapState Dual.x (run (dualRing K) q g)=
      run (fieldRing K) (R70Norm.mapQuad Dual.x q) (project g) := by
  induction g with
  | last => rfl
  | more d g ih =>
    unfold run at ih ⊢
    rw [R70Norm.program,R70Norm.mapGrow (projectMap K),ih,project,R70Norm.program]
    rfl

def residual (b s z : F) (g : Coefs (Dual F)) :=
  (run (fieldRing K) (sec (ops (fieldRing K)) b s z) (project g)).res

theorem exposedResidual (b : F) (s z : Dual F) (g : Coefs (Dual F)) :
    (run (dualRing K) (sec (ops (dualRing K)) (fixed K b) s z) g).res.x=
      residual K b s.x z.x g := by
  have h:=projectRun K (sec (ops (dualRing K)) (fixed K b) s z) g
  rw [R70Norm.mapSec (projectMap K)] at h
  exact congrArg R70Norm.State.res h

theorem baseStage (b : F) (s : Dual F) (z : F) (g : Coefs (Dual F)) :
    base K (R70Norm.stage (dualRing K) (fixed K b) s g) z=
      residual K b s.x z g := by
  have h:=baseValue K (R70Norm.stage (dualRing K) (fixed K b) s g) (fixed K z)
  rw [R70Norm.stageAt,exposedResidual] at h
  exact h.symm

theorem residualSwap (b s z : F) (g : Coefs (Dual F)) :
    residual K b s z g=residual K b z s g := by
  have gap : gapSq K s z=gapSq K z s := by
    let S:=Expr.idx 0
    let Z:=Expr.idx 1
    exact identity K (vars s z 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) (qE (S-Z)) (qE (Z-S)) rfl
  have m : middle K b s z=middle K b z s := by rw [middle,middle,K.mc s z,K.ac s z]
  have c : constantTerm K b s z=constantTerm K b z s := by
    rw [constantTerm,constantTerm,K.mc s z,K.ac s z]
  have e : sec (ops (fieldRing K)) b s z=sec (ops (fieldRing K)) b z s := by
    change R70Norm.Quad.mk (gapSq K s z) (two K (middle K b s z)) (constantTerm K b s z)=_
    rw [gap,m,c];rfl
  rw [residual,residual,e]

variable {S T P Q : Point F}
def third (D : Division K) (S T : Point F) :=
  R70Motion.plusPoint K S T (sub K T.y S.y ⊠ D.inv (sub K T.x S.x))

theorem thirdLine (D : Division K) (ne : S.x≠T.x) : Chord K S T (third K D S T) := by
  refine ⟨ne,R70Motion.fromSlope K _ _ _ ?_⟩
  rw [K.ma,K.mc (D.inv _),D.left (sub K T.x S.x) (diffNZ K (Ne.symm ne)),K.mo]

theorem reverseLine (p : Chord K S T P) (ne : S.x≠P.x) : Chord K (flip K S) P T := by
  obtain ⟨_,l,c,s,t,z,h⟩:=p
  have line (x : F) : lineY K (∼l) (∼c) x= ∼(lineY K l c x) := by
    rw [lineY,nm]
    exact (R70Norm.moveNeg (fieldRing K) (l ⊠ x) c).symm
  refine ⟨ne,∼l,∼c,?_,?_,?_,?_⟩
  · change ∼S.y=lineY K (∼l) (∼c) S.x
    rw [line,s]
  · rw [line,z]
  · rw [line,nneg,t]
  · change S.x ⊞ P.x ⊞ T.x=sq K (∼l)
    rw [minusSquare,← h,K.aa,K.aa,K.ac P.x]

theorem xRule (s : On K b S) (t : On K b T) (p : Chord K S T P) :
    semaev K b S.x T.x P.x=𝟘 ∧
    difference K b S.x T.x P.x= ∼(two K (S.y ⊠ T.y)) := by
  obtain ⟨ne,l,c,h,k,_,u⟩:=p
  unfold On at s t
  rw [h] at s
  rw [k] at t
  rw [h,k]
  exact ⟨chordZero K s t u ne,chordDifference K s t u⟩

theorem sumRule (s : On K b S) (t : On K b T) (p : Chord K S T P)
    (q : Chord K (flip K S) T Q) :
    two K (middle K b S.x T.x)=gapSq K S.x T.x ⊠ P.x ⊞ gapSq K S.x T.x ⊠ Q.x := by
  have x:=(xRule K s t p).2
  have y:=(xRule K (R70Motion.onInverse K s) t q).2
  change difference K b S.x T.x Q.x= ∼(two K (∼S.y ⊠ T.y)) at y
  rw [nm,twoNeg,nneg] at y
  have h : difference K b S.x T.x P.x ⊞ difference K b S.x T.x Q.x=𝟘 := by
    rw [x,y,na]
  rw [difference,difference,sub,sub,scalarPair] at h
  have eq : ∀ a : F,(a ⊞ a) ⊞ (∼a ⊞ ∼a)=𝟘 := by
    intro a
    rw [scalarPair,K.an,K.az]
  exact acancel K ((K.ac _ _).trans ((eq _).trans (h.symm.trans (K.ac _ _))))

theorem splitFiber [DecidableEq F] (s : On K b S) (t : On K b T)
    (p : Chord K S T P) (q : Chord K (flip K S) T Q)
    {g : Coefs (Dual F)} (z : residual K b S.x T.x g=𝟘) :
    base K g P.x=𝟘 ∨ base K g Q.x=𝟘 :=
  factorAtTwo K (q:=sec (ops (fieldRing K)) b S.x T.x)
    (prodNZ K (diffNZ K p.1) (diffNZ K p.1)) (xRule K s t p).1
    (xRule K (R70Motion.onInverse K s) t q).1 (sumRule K s t p q) z

theorem fromRoot [DecidableEq F] (D : Division K) (s : On K b S) (t : On K b T)
    (ne : S.x≠T.x) {g : Coefs (Dual F)} (off : base K g S.x≠𝟘)
    (z : residual K b S.x T.x g=𝟘) :
    ∃ P,On K b P ∧ base K g P.x=𝟘 ∧ (Chord K S P T ∨ Chord K (flip K S) P T) := by
  have p:=thirdLine K D ne
  have q:=thirdLine K D (S:=flip K S) (T:=T) ne
  have distinct (u : Point F) (zero : base K g u.x=𝟘) : S.x≠u.x :=
    fun e=>off ((congrArg (base K g) e).trans zero)
  cases splitFiber K s t p q z with
  | inl hit =>
    exact ⟨_,(R70Motion.chordLifts K s t p 𝟘 𝟘).1,hit,.inr (reverseLine K p (distinct _ hit))⟩
  | inr hit =>
    have u:=reverseLine K q (distinct _ hit)
    have e : flip K (flip K S)=S := by
      change Point.mk S.x (∼(∼S.y))=S
      rw [nneg]
    rw [e] at u
    exact ⟨_,(R70Motion.chordLifts K (R70Motion.onInverse K s) t q 𝟘 𝟘).1,hit,.inl u⟩
end R70Fiber


namespace R70Fiber
open Astra69Sections
open R70Norm (Coefs ops fieldRing sec run)
open R70Motion (Dual Point fixed input dualRing Arm reprPoly Chord On flip Signed LinearGCD
  high low dY extract v0)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {b : F} {P Q R : Point F} {L H : Arm F}

-- The exclusions here are evaluations at the next generator only. No
-- signed word, derivative, or knowledge of the target root enters them.
inductive Regular (b : F) : Arm F → Prop where
  | one {P : Point F} (w : F) (on : On K b P) : Regular b (.one P w)
  | push {L : Arm F} {P : Point F} (w : F) (previous : Regular b L)
      (on : On K b P) (before : base K (reprPoly K b L) P.x≠𝟘)
      (after : base K (reprPoly K b (.push L P w)) P.x≠𝟘) :
      Regular b (.push L P w)

theorem switchChord (p : Chord K P Q R) : Chord K Q P R := by
  obtain ⟨ne,l,c,h,g,z,s⟩:=p
  exact ⟨Ne.symm ne,l,c,g,h,z,by rw [K.ac Q.x P.x];exact s⟩

theorem equalX [DecidableEq F] (u : On K b P) (v : On K b Q) (e : P.x=Q.x) :
    Q=P ∨ Q=flip K P := by
  have d:=prodGap K Q.y P.y
  rw [v,u,← e,(diffZero K).mpr rfl] at d
  cases decEq Q.y P.y with
  | isTrue h =>
    left
    change Point.mk Q.x Q.y=P
    rw [← e,h]
  | isFalse h =>
    rw [K.mc] at d
    have z:=K.regular _ _ (diffNZ K h) d
    have t : Q.y= ∼P.y := acancel K ((K.ac _ _).trans (z.trans (K.an _).symm))
    right
    change Point.mk Q.x Q.y=Point.mk P.x (∼P.y)
    rw [← e,t]

theorem signedFromRoot [DecidableEq F] (D : Division K) (ok : Regular K b L)
    (on : On K b R) (z : base K (reprPoly K b L) R.x=𝟘) :
    ∃ u a,Signed K b L u R a := by
  induction ok generalizing R with
  | @one P w p =>
    change ∼P.x ⊞ R.x ⊠ 𝟙=𝟘 at z
    rw [K.mo,K.ac] at z
    have e : R.x=P.x := (diffZero K).mp z
    cases equalX K p on e.symm with
    | inl a => rw [a];exact ⟨_,_,.one w true p⟩
    | inr a => rw [a];exact ⟨_,_,.one w false p⟩
  | @push L S w prev s before after ih =>
    have ne : S.x≠R.x:=fun e=>after ((congrArg (base K (reprPoly K b (.push L S w))) e).trans z)
    rw [reprPoly,baseStage] at z
    obtain ⟨U,u,zero,choice⟩:=fromRoot K D s on ne before z
    obtain ⟨v,a,t⟩:=ih u zero
    cases choice with
    | inl j => exact ⟨_,_,.push w true t s (switchChord K j)⟩
    | inr j => exact ⟨_,_,.push w false t s (switchChord K j)⟩

theorem originH (b : F) (H : Arm F) (r : F) :
    v0 K (high K b H r)=base K (reprPoly K b H) r :=
  baseValue K _ (fixed K r)
theorem originG (b : F) (L : Arm F) (T : Point F) (r : F) :
    v0 K (low K b L T r)=residual K b r T.x (reprPoly K b L) :=
  (exposedResidual K b (input K T 𝟘) (fixed K r) (reprPoly K b L)).trans (residualSwap K _ _ _ _)

theorem genuineSum [DecidableEq F] (D : Division K)
    (A : Regular K b L) (B : Regular K b H) (tar : On K b R) (point : On K b Q)
    (sep : Q.x≠R.x) (different : base K (reprPoly K b L) Q.x≠𝟘)
    (hh : v0 K (high K b H Q.x)=𝟘) (gg : v0 K (low K b L R Q.x)=𝟘) :
    ∃ P U a d u v,U.x=Q.x ∧ (U=Q ∨ U=flip K Q) ∧
      Signed K b L u P a ∧ Signed K b H v U d ∧ Chord K U P R := by
  rw [originH] at hh
  rw [originG] at gg
  obtain ⟨P,op,hit,j⟩:=fromRoot K D point tar sep different gg
  obtain ⟨u,a,p⟩:=signedFromRoot K D A op hit
  cases j with
  | inl first =>
    obtain ⟨v,d,q⟩:=signedFromRoot K D B point hh
    exact ⟨P,Q,a,d,u,v,rfl,.inl rfl,p,q,first⟩
  | inr second =>
    obtain ⟨v,d,q⟩:=signedFromRoot K D B (R70Motion.onInverse K point) hh
    exact ⟨P,flip K Q,a,d,u,v,rfl,.inr rfl,p,q,second⟩

theorem signedLength {u : List Bool} {a : F} (p : Signed K b L u P a) :
    u.length=R70Motion.steps L+1 := by
  induction p with
  | one => rfl
  | push w s p q t ih => rw [List.length_cons,ih,R70Motion.steps]

theorem bitLength (u v : List Bool) :
    (u++v).length=u.length+v.length := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons a t ih =>
    rw [List.cons_append,List.length_cons,ih,List.length_cons,Nat.succ_add]

/-- The only supplied point on the high side is either ordinate at the
    scalar GCD root. The theorem produces both signed words. -/
theorem recoverFromGCD [DecidableEq F] (D : Division K)
    (A : Regular K b L) (B : Regular K b H)
    (lower : R70Word.WeightSpec K (R70Motion.steps H+1) L) (upper : R70Word.WeightSpec K 0 H)
    (tar : On K b R) (point : On K b Q) (off : two K Q.y≠𝟘)
    (sep : Q.x≠R.x) (different : base K (reprPoly K b L) Q.x≠𝟘)
    (cert : LinearGCD K (low K b L R) (high K b H) Q.x)
    (sh : dY K (high K b H Q.x)≠𝟘) (sg : dY K (low K b L R Q.x)≠𝟘)
    (char : two K 𝟙≠𝟘) (range : R70Word.NoWrap K (R70Motion.steps H+1+(R70Motion.steps L+1))) :
    let code:=extract K D (low K b L R Q.x) (high K b H Q.x)
    ∃ P U a d u v, Signed K b L u P a ∧ Signed K b H v U d ∧ Chord K U P R ∧
      U.x=Q.x ∧ code=a ⊞ d ∧ R70Word.ReadWord K (v++u) code ∧
      ∀ w : List Bool,w.length=(v++u).length → R70Word.ReadWord K w code → w=v++u := by
  obtain ⟨P,U,a,d,u,v,same,choice,p,q,join⟩:=
    genuineSum K D A B tar point sep different cert.hx cert.gx
  have live : two K U.y≠𝟘 := by
    cases choice with
    | inl e => rw [e];exact off
    | inr e =>
      rw [e]
      change two K (∼Q.y)≠𝟘
      rw [twoNeg]
      exact negNZ K off
  have w0 : R70Word.WeightSpec K v.length L := by rw [signedLength K q];exact lower
  have w1 : R70Word.NoWrap K (v++u).length := by
    rw [bitLength,signedLength K q,signedLength K p];exact range
  have eq:=(R70Motion.gcdLabel K D p q join live cert sh sg).2
  have read:=R70Word.wordFromGCD K D p q w0 upper join live cert sh sg char w1
  exact ⟨P,U,a,d,u,v,p,q,join,same,eq,read⟩
end R70Fiber


namespace R70Scalar
open Astra69Sections
open R70Norm (Coefs ops fieldRing sec run quadraticNorm)
open R70Motion (Dual dualRing fixed targetPlane Point On Arm reprPoly low high v0 dQ dY)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

-- A simultaneous zero of the two remainder coefficients kills every
-- first derivative of the norm, even over first order coefficients.
theorem doubleZero (q : R70Norm.Quad (Dual F)) (f : Coefs (Dual F))
    (s : (run (dualRing K) q f).scale.x≠𝟘)
    (v : (run (dualRing K) q f).v.x=𝟘)
    (u : (run (dualRing K) q f).u.x=𝟘)
    (g : (run (dualRing K) q f).res.x=𝟘) :
    (run (dualRing K) q f).res.d=𝟘 := by
  let h:=run (dualRing K) q f
  have z : (quadraticNorm (dualRing K) q h.v h.u).d=𝟘 := by
    change h.v.x=𝟘 at v
    change h.u.x=𝟘 at u
    dsimp only [quadraticNorm,dualRing,R70Motion.dm,R70Motion.da]
    simp only [v,u,K.mz,zm,K.az,-eq_self]
    rfl
  have e:=R70Norm.homogeneousNorm (dualRing K) q f
  change quadraticNorm (dualRing K) q h.v h.u=(dualRing K).mul h.scale h.res at e
  rw [e] at z
  change h.scale.d ⊠ h.res.x ⊞ h.scale.x ⊠ h.res.d=𝟘 at z
  change h.res.x=𝟘 at g
  rw [g,K.mz,za] at z
  exact K.regular _ _ s z

def ordinary (b x z : F) (f : Coefs (Dual F)) :=
  run (fieldRing K) (sec (ops (fieldRing K)) b x z) (R70Fiber.project f)

theorem plain (b x y z k : F) (f : Coefs (Dual F)) :
    let q:=sec (ops (dualRing K)) (fixed K b) ⟨x,two K y ⊠ k⟩ (fixed K z)
    R70Norm.mapState Dual.x (run (dualRing K) q f)=ordinary K b x z f := by
  let q:=sec (ops (dualRing K)) (fixed K b) ⟨x,two K y ⊠ k⟩ (fixed K z)
  have e:=R70Fiber.projectRun K q f
  unfold q at e
  rw [R70Norm.mapSec (R70Fiber.projectMap K)] at e
  exact e

variable {b x y z : F} {f : Coefs (Dual F)}

theorem normBaseZero (zero : v0 K (targetPlane K b f z x y)=𝟘) :
    (ordinary K b x z f).res=𝟘 :=
  (congrArg R70Norm.State.res (plain K b x y z 𝟘 f)).symm.trans zero

theorem normalZero (zero : v0 K (targetPlane K b f z x y)=𝟘) :
    let h:=ordinary K b x z f
    sq K h.v ⊞ two K (middle K b x z) ⊠ (h.v ⊠ h.u) ⊞
      constantTerm K b x z ⊠ (gapSq K x z ⊠ sq K h.u)=𝟘 := by
  have eq:=R70Norm.homogeneousNorm (fieldRing K) (sec (ops (fieldRing K)) b x z)
    (R70Fiber.project f)
  exact eq.trans ((congrArg (K.mul (ordinary K b x z f).scale) (normBaseZero K zero)).trans (K.mz _))

theorem secondLive [DecidableEq F] (sep : x≠z) (zero : v0 K (targetPlane K b f z x y)=𝟘)
    (live : dQ K (targetPlane K b f z x y)≠𝟘) :
    (ordinary K b x z f).u≠𝟘 := by
  intro u
  have eq:=normalZero K zero
  dsimp only [sq] at eq
  rw [u,K.mz,K.mz,K.mz,K.mz,K.mz,K.az,K.az] at eq
  have v : (ordinary K b x z f).v=𝟘 := by
    cases decEq (ordinary K b x z f).v 𝟘 with
    | isTrue h => exact h
    | isFalse h => exact K.regular _ _ h eq
  have scale : (ordinary K b x z f).scale≠𝟘 := by
      unfold ordinary
      rw [R70Norm.programScale]
      have p (n : Nat) : R70Norm.powA (fieldRing K) (gapSq K x z) n≠𝟘 := by
        induction n with
        | zero => exact K.unit
        | succ j ih => exact prodNZ K (prodNZ K (diffNZ K sep) (diffNZ K sep)) ih
      exact p _
  have kill (k : F) : (targetPlane K b f z x y 𝟘 k).d=𝟘 := by
      have e:=plain K b x y z k f
      exact doubleZero K _ f
        (fun bad=>scale ((congrArg R70Norm.State.scale e).symm.trans bad))
        ((congrArg R70Norm.State.v e).trans v)
        ((congrArg R70Norm.State.u e).trans u)
        ((congrArg R70Norm.State.res e).trans (normBaseZero K zero))
  exact live ((diffZero K).mpr ((kill 𝟙).trans (kill 𝟘).symm))

theorem targetLive (live : dQ K (targetPlane K b f z x y)≠𝟘) : two K y≠𝟘 := by
  intro h
  apply live
  apply (diffZero K).mpr
  unfold R70Motion.tag targetPlane
  rw [h,zm,zm]

set_option maxHeartbeats 800000 in
theorem discriminant (b x z : F) :
    sq K (middle K b x z)=gapSq K x z ⊠ constantTerm K b x z ⊞
      four K (cubic K b x ⊠ cubic K b z) := by
  let B:=Expr.idx 0
  let X:=Expr.idx 1
  let Z:=Expr.idx 2
  exact identity K (vars b x z 𝟘 𝟘 𝟘 𝟘 𝟘)
    (qE (midE B X Z)) (qE (X-Z)*conE B X Z+fourE (cubE B X*cubE B Z))
    (by decide +kernel +revert)

theorem complete (v u a c m : F) :
    sq K (v ⊞ m ⊠ u)=(sq K v ⊞ two K m ⊠ (v ⊠ u) ⊞ c ⊠ (a ⊠ sq K u)) ⊞
      sub K (sq K m) (a ⊠ c) ⊠ sq K u := by
  let V:=Expr.idx 0
  let U:=Expr.idx 1
  let A:=Expr.idx 2
  let C:=Expr.idx 3
  let M:=Expr.idx 4
  exact identity K (vars v u a c m 𝟘 𝟘 𝟘)
    (qE (V+M*U)) (qE V+twiceE M*(V*U)+C*(A*qE U)+(qE M-A*C)*qE U) rfl

theorem numerator (on : sq K y=cubic K b x) (zero : v0 K (targetPlane K b f z x y)=𝟘) :
    let h:=ordinary K b x z f
    sq K (h.v ⊞ middle K b x z ⊠ h.u)=sq K (two K y ⊠ h.u) ⊠ cubic K b z := by
  let h:=ordinary K b x z f
  change sq K (h.v ⊞ middle K b x z ⊠ h.u)=_
  rw [complete K _ _ (gapSq K x z) (constantTerm K b x z),normalZero K zero,za,
    discriminant,R70Motion.cancelRight,← on]
  let Y:=Expr.idx 0
  let U:=Expr.idx 1
  let C:=Expr.idx 2
  exact identity K (vars y h.u (cubic K b z) 𝟘 𝟘 𝟘 𝟘 𝟘)
    (fourE (qE Y*C)*qE U) (qE (twiceE Y*U)*C) rfl

def liftY (D : Division K) (b x y z : F) (f : Coefs (Dual F)) :=
  let h:=ordinary K b x z f
  D.inv (two K y ⊠ h.u) ⊠ (h.v ⊞ middle K b x z ⊠ h.u)

theorem lifted [DecidableEq F] (D : Division K) (on : sq K y=cubic K b x) (sep : x≠z)
    (zero : v0 K (targetPlane K b f z x y)=𝟘)
    (live : dQ K (targetPlane K b f z x y)≠𝟘) :
    sq K (liftY K D b x y z f)=cubic K b z := by
  let h:=ordinary K b x z f
  let r:=two K y ⊠ h.u
  let t:=h.v ⊞ middle K b x z ⊠ h.u
  have nr : r≠𝟘 := prodNZ K (targetLive K live) (secondLive K sep zero live)
  have eq : sq K t=sq K r ⊠ cubic K b z := numerator K on zero
  change (D.inv r ⊠ t) ⊠ (D.inv r ⊠ t)=_
  rw [timesCross,show t ⊠ t=sq K r ⊠ cubic K b z from eq,sq,← K.ma,
    timesCross K (D.inv r) (D.inv r) r r,K.mc (D.inv r),D.left _ nr,K.mo,om]

end R70Scalar


namespace R70Scalar
open Astra69Sections
open R70Norm (Coefs ops fieldRing sec run)
open R70Motion (Dual Point fixed input dualRing Arm reprPoly Chord On flip Signed LinearGCD
  high low dY dQ extract v0)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

-- The GCD root is a scalar. No lift to a point or choice of sign,
-- derivative equation or list of solutions is supplied to this theorem.
theorem scalarRootRead [DecidableEq F] (D : Division K)
    {L H : Arm F} {b z : F} {R : Point F}
    (A : R70Fiber.Regular K b L) (B : R70Fiber.Regular K b H)
    (lower : R70Word.WeightSpec K (R70Motion.steps H+1) L) (upper : R70Word.WeightSpec K 0 H)
    (tar : On K b R) (sep : z≠R.x) (different : R70Fiber.base K (reprPoly K b L) z≠𝟘)
    (hh : v0 K (high K b H z)=𝟘) (gg : v0 K (low K b L R z)=𝟘)
    (den : dQ K (low K b L R z) ⊠ dY K (high K b H z)≠𝟘)
    (range : R70Word.NoWrap K (R70Motion.steps H+1+(R70Motion.steps L+1))) :
    let code:=extract K D (low K b L R z) (high K b H z)
    ∃ P U a d u v, Signed K b L u P a ∧ Signed K b H v U d ∧ Chord K U P R ∧
      U.x=z ∧ dY K (low K b L R z) ⊠ two K U.y ⊞ dQ K (low K b L R z)=𝟘 ∧
      code=a ⊞ d ∧ R70Word.ReadWord K (v++u) code ∧
      ∀ w : List Bool,w.length=(v++u).length → R70Word.ReadWord K w code → w=v++u := by
  have live : dQ K (low K b L R z)≠𝟘 := by
    intro e
    apply den
    rw [e,zm]
  let Q : Point F:=⟨z,liftY K D b R.x R.y z (reprPoly K b L)⟩
  have q : On K b Q := lifted K D tar (Ne.symm sep) gg live
  obtain ⟨P,U,a,d,u,v,same,_,p,t,j⟩:=R70Fiber.genuineSum K D A B tar q sep different hh gg
  change U.x=z at same
  have resp:=R70Motion.targetDerivative K p (R70Motion.exactRoot K t).1 j
  have eq:=(R70Motion.extractionIdentity K p t j).2.2
  rw [same] at resp eq
  have read : extract K D (low K b L R z) (high K b H z)=a ⊞ d := by
    rw [extract,eq,← K.ma,K.mc (D.inv _),D.left _ den,om]
  have char : two K 𝟙≠𝟘 := by
    intro e
    apply targetLive K (b:=b) (x:=R.x) (y:=R.y) (z:=z) (f:=reprPoly K b L) live
    rw [multiplyTwo,e,zm]
  have w0 : R70Word.WeightSpec K v.length L := by rw [R70Fiber.signedLength K t];exact lower
  have w1 : R70Word.NoWrap K (v++u).length := by
    rw [R70Fiber.bitLength,R70Fiber.signedLength K t,R70Fiber.signedLength K p];exact range
  have word:=R70Word.combineWords K p t w0 upper
  rw [← read] at word
  exact ⟨P,U,a,d,u,v,p,t,j,same,resp,read,word,
    fun _ e w=>R70Word.uniqueRead K char e w1 w word⟩
end R70Scalar


namespace R70Filtered
open Astra69Sections
open R70Mixed (Law Nonzero regroup spread row col)
open R70Tensor (lawScalar)
abbrev Grid (F : Type) := Nat → Nat → F
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {M B q r d e k n l a b w : Nat}
variable {U T S : Grid F} {u v : Samples F}
variable (A : Law K M q) (Z : Law K B r)

-- Terms are sorted by the left weight. Each term has total weight at most d.
def Blank (B M : Nat) (T : Grid F) := ∀ j i,j<B → i<M → T j i=𝟘
inductive Sum (d : Nat) : Nat → Nat → Grid F → Prop where
  | nil {l : Nat} {T : Grid F} (zero : Blank K B M T) : Sum d l 0 T
  | cons {a b l k : Nat} {u v : Samples F} {T S : Grid F}
      (bound : a+b≤d) (lower : l≤a) (left : A.cert a u) (right : Z.cert b v)
      (rest : Sum d a k S)
      (eval : ∀ j i,j<B → i<M → T j i=u i ⊠ v j ⊞ S j i) : Sum d l (k+1) T

def Total (d : Nat) (T : Grid F) := ∃ k,Sum K A Z d 0 k T

variable {A Z}
theorem changeGrid (p : Sum K A Z d l k T)
    (eq : ∀ j i,j<B → i<M → U j i=T j i) : Sum K A Z d l k U := by
  cases p with
  | nil z => exact .nil fun j i hj hi=>(eq j i hj hi).trans (z j i hj hi)
  | cons h low f g t e =>
    exact .cons h low f g t (fun j i hj hi=>(eq j i hj hi).trans (e j i hj hi))

theorem lowerFirst (p : Sum K A Z d l k T) (h : w≤l) : Sum K A Z d w k T := by
  cases p with
  | nil z => exact .nil z
  | cons u lo f g t e => exact .cons u (Nat.le_trans h lo) f g t e
theorem larger (p : Sum K A Z d l k T) (h : d≤e) : Sum K A Z e l k T := by
  induction p with
  | nil z => exact .nil z
  | cons u lo f g _ eq ih => exact .cons (Nat.le_trans u h) lo f g ih eq

theorem insertTerm (h : a+b≤d) (lo : l≤a) (x : A.cert a u) (y : Z.cert b v)
    (p : Sum K A Z d l k T) :
    Sum K A Z d l (k+1) (fun j i=>u i ⊠ v j ⊞ T j i) := by
  induction p with
  | nil z => exact .cons h lo x y (.nil z) (fun _ _ _ _=>rfl)
  | @cons a' b' l k u' v' T S bound low f g rest eq ih =>
    cases Nat.le_total a a' with
    | inl z =>
      exact .cons h lo x y (.cons bound z f g rest eq) (fun _ _ _ _=>rfl)
    | inr z =>
      refine .cons bound low f g (ih z) ?_
      intro j i hj hi
      rw [eq j i hj hi,addSwap]

theorem addUnder (p : Sum K A Z d l k T) (le : w≤l) (t : Sum K A Z d w n S) :
    Sum K A Z d w (k+n) (fun j i=>T j i ⊞ S j i) := by
  induction p with
  | nil z =>
    rw [Nat.zero_add]
    exact changeGrid K t fun j i hj hi=>by rw [z j i hj hi,za]
  | cons bound low f g rest eq ih =>
    have small:=Nat.le_trans le low
    rw [Nat.succ_add]
    apply changeGrid K (insertTerm K bound small f g (ih small))
    intro j i hj hi
    rw [eq j i hj hi,K.aa]

theorem combine (p : Sum K A Z d l k T) (t : Sum K A Z d l n S) :
    Sum K A Z d l (k+n) (fun j i=>T j i ⊞ S j i) :=
  addUnder K p (Nat.le_refl _) t

theorem negative (p : Sum K A Z d l k T) :
    Sum K A Z d l k (fun j i=> ∼(T j i)) := by
  induction p with
  | nil z => exact .nil fun j i hj hi=>by rw [z j i hj hi,nzero]
  | cons u lo f g _ eq ih =>
    refine .cons u lo (A.neg f) g ih ?_
    intro j i hj hi
    rw [eq j i hj hi,nm]
    exact R70Norm.moveNeg (R70Norm.fieldRing K) _ _

theorem scaleTerm (h : a+b≤d) (x : A.cert a u) (y : Z.cert b v)
    (p : Sum K A Z e l k T) :
    Sum K A Z (d+e) (a+l) k (fun j i=>(u i ⊠ v j) ⊠ T j i) := by
  induction p with
  | nil z => exact .nil fun j i hj hi=>by rw [z _ _ hj hi,K.mz]
  | @cons m n l k u' v' T S bound low f g rest eq ih =>
    have full : a+m+(b+n)≤d+e := by
      rw [Nat.add_assoc,Nat.add_left_comm m b,← Nat.add_assoc]
      exact Nat.add_le_add h bound
    refine .cons full (Nat.add_le_add_left low _) (A.prod x f) (Z.prod y g) ih ?_
    intro j i hj hi
    rw [eq j i hj hi,K.ld,timesCross]

theorem multiply (p : Sum K A Z d l k T) (t : Sum K A Z e 0 n S) :
    Sum K A Z (d+e) 0 (k*n) (fun j i=>T j i ⊠ S j i) := by
  induction p with
  | nil z =>
    rw [Nat.zero_mul]
    exact .nil fun j i hj hi=>by rw [z _ _ hj hi,zm]
  | cons h _ f g _ eq ih =>
    rw [Nat.succ_mul,Nat.add_comm (_*n) n]
    apply changeGrid K (combine K (lowerFirst K (scaleTerm K h f g t) (Nat.zero_le _)) ih)
    intro j i hj hi
    rw [eq j i hj hi,rd]

theorem separated (x : A.cert a u) (y : Z.cert b v) (h : a+b≤d) :
    Total K A Z d (fun j i=>u i ⊠ v j) :=
  ⟨1,.cons h (Nat.zero_le _) x y (.nil (T:=fun _ _=>𝟘) (fun _ _ _ _=>rfl))
    (fun _ _ _ _=>(K.az _).symm)⟩

theorem leftWeight (p : Sum K A Z d l k T) (hj : n<B) :
    A.cert d (T n) := by
  induction p with
  | nil z => exact A.restrict (A.raise (A.lit 𝟘) (Nat.zero_le _)) (fun i hi=>z n i hj hi)
  | @cons a b l k u v T S bound low f g rest eq ih =>
    have z:=lawScalar K A (A.raise f (Nat.le_trans (Nat.le_add_right _ _) bound)) (v n)
    apply A.restrict (A.sum z ih)
    intro i hi
    rw [eq _ _ hj hi,K.mc (u i)]

theorem rightWeight (p : Sum K A Z d l k T) (h : d≤l+e) (hi : n<M) :
    Z.cert e (fun j=>T j n) := by
  induction p with
  | nil z => exact Z.restrict (Z.raise (Z.lit 𝟘) (Nat.zero_le _)) (fun j hj=>z j n hj hi)
  | @cons a b l k u v T S bound low f g rest eq ih =>
    have t:=Nat.le_trans h (Nat.add_le_add_right low e)
    have z:=lawScalar K Z (Z.raise g (R70Mixed.peelLeft (Nat.le_trans bound t))) (u n)
    exact Z.restrict (Z.sum z (ih t)) (fun j hj=>eq j n hj hi)
end R70Filtered


namespace R70Filtered
open Astra69Sections
open R70Mixed (Law Nonzero)
open R70Tensor (lawScalar)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {M B q r d e k n l a b w : Nat}
variable {U T S : Grid F} {u v : Samples F}
variable {A : Law K M q} {Z : Law K B r}

def erase (f : Samples F) (n : Nat) (T : Grid F) (j i : Nat) :=
  sub K (T j i) (f i ⊠ T j n)

theorem eraseOne (x y b u v t : F) :
    sub K (x ⊠ v ⊞ u) (t ⊠ (y ⊠ v ⊞ b))=
      sub K x (t ⊠ y) ⊠ v ⊞ sub K u (t ⊠ b) := by
  have z (r s : F) : ∼(r ⊞ s)= ∼r ⊞ ∼s:=R70Norm.moveNeg (R70Norm.fieldRing K) r s
  rw [sub,sub,sub,K.ld t,z,scalarPair,rd K x,nm,K.ma]

theorem eraseSum (p : Sum K A Z d l k T) (h : A.cert w u) (sm : w≤l) (pos : n<M) :
    Sum K A Z d l k (erase K u n T) := by
  induction p with
  | nil z =>
    exact .nil (fun j i hj hi=>by rw [erase,z j i hj hi,z j n hj pos,K.mz,(diffZero K).mpr rfl])
  | @cons a b l k x y T S bound low f g rest eq ih =>
    have l1:=Nat.le_trans sm low
    have fx : A.cert a (fun i=>sub K (x i) (u i ⊠ x n)) :=
      A.sum f (A.neg (A.restrict (lawScalar K A (A.raise h l1) (x n)) (fun i _=>K.mc _ _)))
    refine .cons bound low fx g (ih l1) ?_
    intro j i hj hi
    rw [erase,eq j i hj hi,eq j n hj pos,eraseOne]
    rfl

theorem eliminate (f : A.cert a u)
    (rest : Sum K A Z d a k S)
    (eq : ∀ j i,j<B → i<M → T j i=u i ⊠ v j ⊞ S j i)
    (pos : n<M) (t : F) (cancel : ∀ i,i<M → (t ⊠ u i) ⊠ u n=u i) :
    Sum K A Z d a k (erase K (fun i=>t ⊠ u i) n T) := by
  apply changeGrid K (eraseSum K rest (lawScalar K A f t) (Nat.le_refl _) pos)
  intro j i hj hi
  rw [erase,eq _ _ hj hi,eq _ _ hj pos,eraseOne,cancel _ hi,(diffZero K).mpr rfl,zm,za]
  rfl

def Outside (A : Law K M q) (Z : Law K B r) (d l : Nat) (T : Grid F) :=
  ∃ a b v,l≤a ∧ a+b≤d ∧ (∀ j,j<B → A.cert a (T j)) ∧ Z.cert b v ∧
    Nonzero K B v ∧ ∀ j,j<B → (∀ i,i<M → T j i=𝟘) → v j=𝟘

theorem liftWitness (h : Outside K A Z d a (erase K u n T)) (lo : l≤a)
    (f : A.cert a u) (pos : n<M) : Outside K A Z d l T := by
  obtain ⟨w,c,v,le,bound,p,g,nz,hz⟩:=h
  refine ⟨w,c,v,Nat.le_trans lo le,bound,?_,g,nz,?_⟩
  · intro j hj
    have b:=lawScalar K A (A.raise f le) (T j n)
    apply A.restrict (A.sum b (p j hj))
    intro i _
    rw [K.mc (T j n),erase,R70Tensor.balance]
  · intro j hj z
    exact hz j hj fun i hi=>by rw [erase,z i hi,z n pos,K.mz,(diffZero K).mpr rfl]

theorem columnTest [DecidableEq F] (v : Samples F) (B : Nat) :
    (∀ j,j<B → v j=𝟘) ∨ Nonzero K B v := by
  let nz:=fun j=>if v j=𝟘 then false else true
  cases tallyWitness nz B with
  | inl z =>
    left
    intro j hj
    cases decEq (v j) 𝟘 with
    | isTrue t => exact t
    | isFalse t => exact False.elim (z _ hj (ite_eq_right t))
  | inr hit =>
    obtain ⟨j,hj,yes⟩:=hit
    right
    refine ⟨j,hj,?_⟩
    intro eq
    unfold nz at yes
    rw [ite_eq_left eq] at yes
    contradiction

-- Project away the lightest left factor. If this kills the whole table,
-- one column witnesses its nonempty rows. Otherwise use the smaller table.
theorem splitBudget [DecidableEq F] (D : Division K) (p : Sum K A Z d l k T) :
    Blank K B M T ∨ Outside K A Z d l T := by
  induction k using Nat.strongRecOn generalizing l T with
  | ind k ih =>
    cases p with
    | nil z => exact .inl z
    | @cons a b l k u v T S bound low f g rest eq =>
      cases columnTest K u M with
      | inl none =>
        have same : ∀ j i,j<B → i<M → T j i=S j i := by
          intro j i hj hi
          rw [eq j i hj hi,none i hi,zm,za]
        exact ih k (Nat.lt_succ_self _) (lowerFirst K (changeGrid K rest same) low)
      | inr live =>
        obtain ⟨n,pos,nz⟩:=live
        let w:=fun i=>D.inv (u n) ⊠ u i
        have fw : A.cert a w:=lawScalar K A f _
        have iden : ∀ i,i<M → w i ⊠ u n=u i := by
          intro i _
          unfold w
          rw [K.mc _ (u n),← K.ma,D.left _ nz,om]
        have red : Sum K A Z d a k (erase K w n T):=eliminate K f rest eq pos _ iden
        cases ih k (Nat.lt_succ_self _) red with
        | inr next => exact .inr (liftWitness K next low fw pos)
        | inl z =>
          have same (j i : Nat) (hj : j<B) (hi : i<M) : T j i=w i ⊠ T j n :=
            (diffZero K).mp (z j i hj hi)
          cases columnTest K (fun j=>T j n) B with
          | inl empty => exact .inl fun j i hj hi=>by rw [same j i hj hi,empty j hj,K.mz]
          | inr act =>
            obtain ⟨s,h⟩:=Nat.le.dest (Nat.le_trans (Nat.le_add_right _ _) bound)
            right
            have full : Sum K A Z d a (k+1) T:=.cons bound (Nat.le_refl _) f g rest eq
            refine ⟨a,s,_,low,Nat.le_of_eq h,?_,rightWeight K full (Nat.le_of_eq h.symm) pos,act,
              fun _ _ e=>e n pos⟩
            intro j hj
            apply A.restrict (lawScalar K A fw (T j n))
            intro i hi
            exact (same j i hj hi).trans (K.mc _ _)
end R70Filtered


namespace R70Filtered
open Astra69Sections
open R70Mixed (Law Nonzero row col incidenceBound pack readPacked graph Inputs)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {M B q r d e k n c l a b w : Nat}
variable {m : Mark} {f : Samples F}
variable {A : Law K M q} {Z : Law K B r}
theorem tightCount {rows : Nat → Mark} {bad : Mark} {u t : Nat}
    (size : M=u+t) (g : ∀ j,j<B → bad j=false → tally (rows j) M≤u) :
    incidence rows M B≤B*u+tally bad B*t := by
  induction B with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have z:=ih (fun k hk=>g k (Nat.lt_trans hk (Nat.lt_succ_self _)))
    rw [incidence,Nat.succ_mul,tally,R70Mixed.spread (tally bad j),
        Nat.add_assoc (j*u),Nat.add_left_comm u,← Nat.add_assoc]
    apply Nat.add_le_add z
    cases eq:bad j with
    | false =>
      exact Nat.le_trans (g j (Nat.lt_succ_self _) eq) (Nat.le_add_right _ _)
    | true =>
      change _≤u+1*t
      rw [Nat.one_mul,← size]
      exact absoluteCap _ _

theorem rowsPay [DecidableEq F] {v : Samples F}
    (p : ∀ j,j<B → A.cert a (row M f j)) (h : Z.cert b v) (nz : Nonzero K B v)
    (isZero : ∀ j,j<B → (∀ i,i<M → f (j*M+i)=𝟘) → v j=𝟘)
    (hit : ∀ i,i<B*M → m i=true → f i=𝟘) :
    tally m (B*M)≤B*(q*a)+(r*b)*M ∧
    ∀ t,M=q*a+t → tally m (B*M)≤B*(q*a)+(r*b)*t := by
  let bad:=fun j=>if v j=𝟘 then true else false
  have cap : tally bad B≤r*b := by
    apply Z.zeros h nz
    intro j _ hj
    unfold bad at hj
    split at hj
    · assumption
    · contradiction
  have good (j : Nat) (hj : j<B) (ok : bad j=false) : tally (column m M j) M≤q*a := by
    cases columnTest K (row M f j) M with
    | inl none =>
      unfold bad at ok
      rw [ite_eq_left (isZero j hj none)] at ok
      contradiction
    | inr live => exact A.zeros (p j hj) live _ (fun i hi=>hit _ (blockIndex hi hj))
  rw [blockMass]
  refine ⟨incidenceBound cap good,?_⟩
  intro t size
  exact Nat.le_trans (tightCount size good) (Nat.add_le_add_left (Nat.mul_le_mul_right t cap) _)

theorem gridSplit [DecidableEq F] (D : Division K) (p : Total K A Z d (row M f))
    (live : Nonzero K (B*M) f) (hit : ∀ i,i<B*M → m i=true → f i=𝟘) :
    ∃ a b,a+b≤d ∧ tally m (B*M)≤B*(q*a)+(r*b)*M ∧
    ∀ t,M=q*a+t → tally m (B*M)≤B*(q*a)+(r*b)*t := by
  obtain ⟨k,t⟩:=p
  cases splitBudget K D t with
  | inl none =>
    obtain ⟨s,hs,live⟩:=live
    obtain ⟨j,i,hj,hi,eq⟩:=R70Mixed.coords hs
    rw [← eq] at live
    exact False.elim (live (none j i hj hi))
  | inr some =>
    obtain ⟨a,b,v,_,small,fit,h,nz,zero⟩:=some
    exact ⟨a,b,small,rowsPay K fit h nz zero hit⟩

theorem maxPrice [DecidableEq F] (D : Division K) (lft : B*q≤c) (rgt : M*r≤c)
    (p : Total K A Z d (row M f))
    (live : Nonzero K (B*M) f) (hit : ∀ i,i<B*M → m i=true → f i=𝟘) :
    tally m (B*M)≤c*d := by
  obtain ⟨a,b,low,cap,_⟩:=gridSplit K D p live hit
  rw [Nat.mul_comm (r*b),← R70Mixed.regroup,← R70Mixed.regroup] at cap
  apply Nat.le_trans cap
  apply Nat.le_trans _ (Nat.mul_le_mul_left c low)
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ lft) (Nat.mul_le_mul_right _ rgt)

def both [DecidableEq F] (D : Division K) (A : Law K M q) (Z : Law K B r)
    (lft : B*q≤c) (rgt : M*r≤c) : Law K (B*M) c where
  cert:=fun d f=>Total K A Z d (row M f)
  lit:=by
    intro x
    obtain ⟨k,p⟩:=separated K (A.lit x) (Z.lit 𝟙) (Nat.le_refl _)
    exact ⟨k,changeGrid K p (fun _ _ _ _=>(K.mo x).symm)⟩
  raise:=by
    rintro a b f ⟨k,p⟩ le
    exact ⟨k,larger K p le⟩
  neg:=by
    rintro a f ⟨k,p⟩
    exact ⟨k,negative K p⟩
  sum:=by
    rintro a f g ⟨k,p⟩ ⟨n,t⟩
    exact ⟨_,combine K p t⟩
  prod:=by
    rintro a b f g ⟨k,p⟩ ⟨n,t⟩
    exact ⟨_,multiply K p t⟩
  restrict:=by
    rintro a f g ⟨k,p⟩ e
    exact ⟨k,changeGrid K p (fun _ _ hj hi=>e _ (blockIndex hi hj))⟩
  zeros:=fun p live _ hit=>maxPrice K D lft rgt p live hit

theorem toBox (p : Total K A Z d (row M f)) : R70Mixed.Box K A Z d d f := by
  obtain ⟨k,t⟩:=p
  exact ⟨fun _ h=>leftWeight K t h,
    fun _ h=>rightWeight K t (Nat.le_of_eq (Nat.zero_add d).symm) h⟩

section
variable [DecidableEq F] (D : Division K) (A : Law K M q) (Z : Law K B r)
  (lft : B*q≤c) (rgt : M*r≤c)

theorem fromLeft (p : A.cert d f) :
    (both K D A Z lft rgt).cert d (pack K M (fun _=>f) B) := by
  obtain ⟨k,t⟩:=separated K p (Z.lit 𝟙) (Nat.le_refl _)
  exact ⟨k,changeGrid K t (fun _ _ hj hi=>(readPacked K _ hj hi).trans (K.mo _).symm)⟩
theorem fromRight (p : Z.cert d f) :
    (both K D A Z lft rgt).cert d (pack K M (fun j _=>f j) B) := by
  obtain ⟨k,t⟩:=separated K (A.lit 𝟙) p (Nat.le_of_eq (Nat.zero_add _))
  exact ⟨k,changeGrid K t (fun _ _ hj hi=>(readPacked K _ hj hi).trans (om K _).symm)⟩

def inputs (a : Inputs K A) (z : Inputs K Z) : Inputs K (both K D A Z lft rgt) where
  x j:=if j%2=0 then pack K M (fun _=>a.x (j/2)) B else pack K M (fun k _=>z.x (j/2) k) B
  y j:=if j%2=0 then pack K M (fun _=>a.y (j/2)) B else pack K M (fun k _=>z.y (j/2) k) B
  xok:=by
    intro j
    split
    · exact fromLeft K D A Z lft rgt (a.xok _)
    · exact fromRight K D A Z lft rgt (z.xok _)
  yok:=by
    intro j
    split
    · exact fromLeft K D A Z lft rgt (a.yok _)
    · exact fromRight K D A Z lft rgt (z.yok _)

theorem sharpProgram (a : Inputs K A) (z : Inputs K Z)
    (init : Nat → F) (P : R70Mixed.Program F) {L H : Nat}
    (good : ∀ i,i<B*M → m i=true →
      let W:=both K D A Z lft rgt
      let v:=R70Mixed.result K W (inputs K D A Z lft rgt a z) i P (R70Mixed.startCells K W init)
      v.guess=i ∧ v.gates≤L ∧ v.heavy≤H) :
    tally m (B*M)≤c*(L*(3*L*2^H))+1 :=
  R70Mixed.mixedHeavyBound K _ (inputs K D A Z lft rgt a z) init P good
end
end R70Filtered


namespace R70Filtered
open Astra69Sections
open R70Mixed (Law Nonzero row col graph)
open R70Tensor (lawScalar Rank Covers dot cat)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {M B q r d e k n l a b w : Nat}
variable {U T S : Grid F} {u v : Samples F}
variable {A : Law K M q} {Z : Law K B r}

-- Each term fits at least one of the two cut budgets.
theorem cut (p : Sum K A Z d l k T) (h : d≤a+b+1) :
    ∃ U V : Grid F,
      (∀ j,j<B → A.cert a (U j)) ∧ (∀ i,i<M → Z.cert b (fun j=>V j i)) ∧
      ∀ j i,j<B → i<M → T j i=U j i ⊞ V j i := by
  induction p with
  | nil z =>
    refine ⟨fun _ _=>𝟘,fun _ _=>𝟘,fun _ _=>A.raise (A.lit 𝟘) (Nat.zero_le _),
      fun _ _=>Z.raise (Z.lit 𝟘) (Nat.zero_le _),?_⟩
    intro j i hj hi
    rw [z j i hj hi,K.az]
  | @cons m n l k x y T S bound low f g rest eq ih =>
    obtain ⟨U,V,c,t,joint⟩:=ih
    cases Nat.lt_or_ge a m with
    | inr le =>
      refine ⟨fun j i=>y j ⊠ x i ⊞ U j i,V,
        fun j hj=>A.sum (lawScalar K A (A.raise f le) _) (c j hj),t,?_⟩
      intro j i hj hi
      rw [eq j i hj hi,joint _ _ hj hi,K.mc (x i),K.aa]
    | inl gt =>
      have z:=Nat.le_trans (Nat.add_le_add_right gt n) (Nat.le_trans bound h)
      rw [Nat.succ_add] at z
      have le:=R70Mixed.peelLeft (Nat.le_of_succ_le_succ z)
      refine ⟨U,fun j i=>x i ⊠ y j ⊞ V j i,c,
        fun i hi=>Z.sum (lawScalar K Z (Z.raise g le) _) (t i hi),?_⟩
      intro j i hj hi
      rw [eq j i hj hi,joint _ _ hj hi,addSwap]

theorem cutRank {a1 b1 : R70Tensor.Rows F}
    (p : Total K A Z d T) (h : d≤a+b+1)
    (x : Covers K A a k a1) (y : Covers K Z b n b1) :
    Rank K B M (k+n) T := by
  obtain ⟨m,pos⟩:=p
  obtain ⟨U,V,c,t,eq⟩:=cut K pos h
  obtain ⟨l,r,left⟩:=R70Tensor.rankRows K (T:=U) (fun j hj=>x _ (c _ hj))
  obtain ⟨z,w,right⟩:=R70Tensor.rankRows K (T:=fun i j=>V j i) (fun i hi=>y _ (t _ hi))
  refine ⟨fun j=>cat k (l j) (w j),fun i=>cat k (r i) (z i),?_⟩
  intro j i hj hi
  rw [R70Tensor.dotCat,left j i hj hi,eq j i hj hi]
  exact congrArg (K.add _) ((R70Tensor.dotSame K (fun _ _=>K.mc _ _)).trans (right i j hi hj))

theorem graphCut [DecidableEq F] {c : F} (D : Division K)
    (L : Frame K c M q) (R : Frame K c B r)
    (p : Total K (graph K L) (graph K R) d T) (h : d≤a+b+1) :
    Rank K B M (R70Tensor.slots (q*a)+R70Tensor.slots (r*b)) T :=
  cutRank K p h (R70Tensor.scaledCovers K D L a) (R70Tensor.scaledCovers K D R b)

theorem twoPlain [DecidableEq F] {c : F} (D : Division K)
    (L : Frame K c M 1) (R : Frame K c B 1)
    (p : Total K (graph K L) (graph K R) (d+3) T) : Rank K B M (d+2) T := by
  have e : d+3≤1+(d+1)+1 := by rw [Nat.add_comm 1];exact Nat.le_refl _
  have t:=graphCut K D L R p e
  have count (n : Nat) : R70Tensor.slots (n+1)=n+1:=rrColumns n
  rw [Nat.one_mul,Nat.one_mul,count 0,count d,Nat.add_comm 1] at t
  exact t
end R70Filtered


namespace R70BitMix
open Astra69Parity
variable {w n k : Nat} {T U Q R : Table}

-- One answer bit may use a different subset of columns on every row.
def parity (Q T : Table) (w : Nat) : Nat → Bool
  | 0 => false
  | n+1 => parity Q T w n ^^ dot (Q n) (T n) w

def mix (Q R : Table) (a : Bool) : Table := fun i=>combine (Q i) (R i) a

theorem mixParity (Q R T : Table) (a : Bool) (w n : Nat) :
    parity (mix Q R a) T w n=(parity Q T w n ^^ (a && parity R T w n)) := by
  induction n with
  | zero => cases a <;> rfl
  | succ n ih =>
    have eq (x y z t h : Bool) :
        ((x ^^ (h && y)) ^^ (z ^^ (h && t)))=((x ^^ z) ^^ (h && (y ^^ t))) := by
      cases x <;> cases y <;> cases z <;> cases t <;> cases h <;> rfl
    rw [parity,parity,parity,ih,mix,dotMix,eq]

def lastRow (T : Table) (n : Nat) (s : Mask) : Table :=
  fun i=>if i=n then s else T i

theorem earlier (T : Table) (s : Mask) {i : Nat} (hi : i<n) :
    lastRow T n s i=T i := ite_eq_right (Nat.ne_of_lt hi)
theorem here (T : Table) (s : Mask) (n : Nat) :
    lastRow T n s n=s := ite_eq_left rfl

theorem sameParity (same : ∀ i,i<n → T i=U i) (Q : Table) (w : Nat) :
    parity Q T w n=parity Q U w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity,parity,ih (fun i hi=>same i (Nat.lt_trans hi (Nat.lt_succ_self _))),
        same _ (Nat.lt_succ_self _)]

theorem extendParity (Q T : Table) (s : Mask) (w n : Nat) :
    parity Q (lastRow T n s) w (n+1)=(parity Q T w n ^^ dot (Q n) s w) := by
  rw [parity,sameParity (fun i hi=>earlier T s hi) Q w,here]

theorem extendSingle (one : Single U n w) {s : Mask} (off : ¬∀ j,j<w → s j=false) :
    Single (lastRow U n s) (n+1) w := by
  obtain ⟨i,hi,yes,only⟩:=one
  refine ⟨i,Nat.lt_trans hi (Nat.lt_succ_self _),?_,?_⟩
  · intro b hb
    rw [earlier _ _ hi]
    exact yes _ hb
  · intro j hj z
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl t =>
      apply only _ t
      intro b hb
      rw [← earlier U s t]
      exact z _ hb
    | inr e =>
      rw [e] at z
      apply False.elim
      apply off
      intro b hb
      rw [← here U s n]
      exact z _ hb

theorem makeLast (no : Empty T n w) : Single (lastRow T n (fun _=>false)) (n+1) w := by
  refine ⟨n,Nat.lt_succ_self _,fun i _=>by rw [here],?_⟩
  intro j hj z
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
  | inr e => exact e
  | inl lt =>
    apply False.elim
    apply no j lt
    intro b hb
    rw [← earlier T (fun _=>false) lt]
    exact z _ hb

theorem safeRow (q : Mask) (width : 2≤w) :
    ∃ z : Mask,(¬∀ i,i<w → z i=false) ∧ dot q z w=false := by
  have h0 : 0<w:=Nat.lt_of_lt_of_le (by decide : 0<2) width
  have h1 : 1<w:=width
  cases a:q 0 with
  | false =>
    refine ⟨rowMask 0,fun z=>?_,?_⟩
    · have e:=z 0 h0
      change true=false at e
      contradiction
    · rw [dotSwap,rowRead _ h0,a]
  | true =>
    cases b:q 1 with
    | false =>
      refine ⟨rowMask 1,fun z=>?_,?_⟩
      · have e:=z 1 h1
        change true=false at e
        contradiction
      · rw [dotSwap,rowRead _ h1,b]
    | true =>
      refine ⟨combine (rowMask 0) (rowMask 1) true,fun z=>?_,?_⟩
      · have e:=z 0 h0
        change true=false at e
        contradiction
      · rw [dotSwap,dotMix,rowRead _ h0,rowRead _ h1,a,b]
        rfl

def choose (c : Bool) (s t : Mask) := if c then t else s
theorem restore (a b x y : Bool) (q s t : Mask)
    (eq : (a ^^ ((dot q s w ^^ dot q t w) && x))=(b ^^ ((dot q s w ^^ dot q t w) && y))) :
    (a ^^ dot q s w)=(b ^^ dot q (choose (x ^^ y) s t) w) := by
  have law (A B X Y C D : Bool)
      (h : (A ^^ ((C ^^ D) && X))=(B ^^ ((C ^^ D) && Y))) :
      (A ^^ C)=(B ^^ (if X ^^ Y then D else C)) := by
    cases A <;> cases B <;> cases X <;> cases Y <;> cases C <;> cases D <;>
      first | rfl | contradiction
  cases x <;> cases y <;> exact law _ _ _ _ _ _ eq

theorem oneBitCollision (width : 2≤w) (A : Nat → Table)
    (no : Empty T n w) (few : k<n) :
    ∃ U,Single U n w ∧ ∀ j,j<k → parity (A j) T w n=parity (A j) U w n := by
  induction n generalizing k T A with
  | zero => nomatch few
  | succ n ih =>
    have before : Empty T n w:=fun i hi=>no _ (Nat.lt_trans hi (Nat.lt_succ_self _))
    cases seek (fun i=>dot (A i n) (T n) w) k with
    | inl cold =>
      refine ⟨_,makeLast before,?_⟩
      intro j hj
      rw [extendParity,parity,dotClear,cold _ hj]
    | inr found =>
      obtain ⟨i,hi,pick⟩:=found
      cases k with
      | zero => nomatch hi
      | succ k =>
        obtain ⟨z,valid,off⟩:=safeRow (A i n) width
        let r:=fun j=>dot (A j n) (T n) w ^^ dot (A j n) z w
        let ask:=fun j=>mix (A j) (A i) (r j)
        let small:=fun j=>ask (skip i k j)
        obtain ⟨U,yes,same⟩:=ih small before (Nat.le_of_succ_le_succ few)
        let x:=parity (A i) T w n
        let y:=parity (A i) U w n
        let last:=choose (x ^^ y) (T n) z
        have good : ¬∀ b,b<w → last b=false := by
          unfold last
          cases x ^^ y with
          | true => exact valid
          | false => exact no n (Nat.lt_succ_self _)
        have all (j : Nat) (hj : j<k+1) : parity (ask j) T w n=parity (ask j) U w n := by
          cases decEq j i with
          | isTrue e =>
            have one : r i=true:=by unfold r;rw [pick,off];rfl
            have zero (V : Table) : parity (ask i) V w n=false := by
              unfold ask
              rw [one,mixParity]
              cases parity (A i) V w n <;> rfl
            rw [e,zero,zero]
          | isFalse e =>
            obtain ⟨q,hq,h⟩:=skipped hj e hi
            have eq:=same q hq
            unfold small at eq
            rw [h] at eq
            exact eq
        refine ⟨_,extendSingle yes good,?_⟩
        intro j hj
        have e:=all j hj
        unfold ask at e
        rw [mixParity,mixParity] at e
        rw [extendParity,parity]
        exact restore _ _ x y _ _ _ e
end R70BitMix


namespace R70BitMix
open Astra69Parity
variable {w n k : Nat} {T U Q R : Table}

inductive Tree where
  | done (v : Bool)
  | step (q : Table) (next : Bool → Tree)
def answer (T : Table) (n w : Nat) : Tree → Bool
  | .done v => v
  | .step q f => answer T n w (f (parity q T w n))
def count (T : Table) (n w : Nat) : Tree → Nat
  | .done _ => 0
  | .step q f => count T n w (f (parity q T w n))+1
def path (T : Table) (n w : Nat) : Tree → Nat → Table
  | .done _,_ => fun _ _=>false
  | .step q f,j =>
    let y:=f (parity q T w n)
    if j=count T n w y then q else path T n w y j

theorem replay (P : Tree)
    (eq : ∀ j,j<count T n w P →
      parity (path T n w P j) T w n=parity (path T n w P j) U w n) :
    answer T n w P=answer U n w P := by
  induction P with
  | done => rfl
  | step q f ih =>
    let y:=f (parity q T w n)
    have e:=eq (count T n w y) (Nat.lt_succ_self _)
    dsimp only [path] at e
    rw [ite_eq_left rfl] at e
    rw [answer,answer,← e]
    apply ih
    intro j hj
    have t:=eq j (Nat.lt_trans hj (Nat.lt_succ_self _))
    dsimp only [path] at t
    rw [ite_eq_right (Nat.ne_of_lt hj)] at t
    exact t

theorem adaptiveScalarBits (P : Tree) (width : 2≤w)
    (no : Empty T n w) (reject : answer T n w P=false)
    (accept : ∀ V,Single V n w → answer V n w P=true) :
    n≤count T n w P := by
  cases Nat.lt_or_ge (count T n w P) n with
  | inr h => exact h
  | inl lt =>
    obtain ⟨V,yes,e⟩:=oneBitCollision width (path T n w P) no lt
    have h:=replay P e
    rw [reject,accept V yes] at h
    contradiction

-- At width one the parity of the whole column already separates the promise.
def allRows : Table:=fun _ _=>true
def parityOf : Nat → Bool
  | 0 => false
  | j+1 => !(parityOf j)

theorem onlyBit (i : Nat) (p : ¬ZeroRow T 1 i) : T i 0=true := by
  cases h:T i 0 with
  | true => rfl
  | false =>
    apply False.elim
    apply p
    intro j hj
    have e:=Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.zero_le _)
    rw [e,h]

theorem allLive (no : Empty T n 1) : parity allRows T 1 n=parityOf n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (parity allRows T 1 n ^^ (false ^^ (true && T n 0)))=_
    rw [onlyBit n (no n (Nat.lt_succ_self _)),ih (fun i h=>no i (Nat.lt_trans h (Nat.lt_succ_self _))),parityOf]
    cases parityOf n <;> rfl

theorem oneDead (yes : Single T n 1) : parity allRows T 1 n= !(parityOf n) := by
  obtain ⟨i,hi,hit,only⟩:=yes
  induction n with
  | zero => nomatch hi
  | succ n ih =>
    change (parity allRows T 1 n ^^ (false ^^ (true && T n 0)))= !(parityOf (n+1))
    rw [parityOf]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl t =>
      have miss : ¬ZeroRow T 1 n:=fun eq=>Nat.ne_of_lt t (only _ (Nat.lt_succ_self _) eq).symm
      rw [onlyBit n miss,ih t (fun j hj=>only j (Nat.lt_trans hj (Nat.lt_succ_self _)))]
      cases parityOf n <;> rfl
    | inr e =>
      rw [e] at only hit
      have no : Empty T n 1:=fun j hj z=>Nat.ne_of_lt hj (only _ (Nat.lt_trans hj (Nat.lt_succ_self _)) z)
      rw [allLive no,hit 0 (Nat.zero_lt_succ _)]
      cases parityOf n <;> rfl
end R70BitMix


namespace R70BitMix
open Astra69Parity
open Astra69Sections (Domain power powerProduct)
open R70Sign (sign oddBit monomial)
variable {F : Type} (K : Domain F)
local infixl:70 " ⊠ " => K.mul
local notation "𝟙" => K.one
abbrev Powers := Nat → Nat → Nat
abbrev Values (F : Type) := Nat → Nat → F
variable {n w k h : Nat} {T : Table} {X : Values F}

def signed (T : Table) : Values F := fun j i=>sign K (T j i)
def exponents (A : Powers) : Table := fun i j=>oddBit (A i j)
def value (A : Powers) (X : Values F) (w : Nat) : Nat → F
  | 0 => 𝟙
  | n+1 => value A X w n ⊠ monomial K (X n) (A n) w
def caption (X : Values F) (T : Table) (n w h : Nat) :=
  ∀ i,i<n → ∀ j,j<w → power K (X i j) h=sign K (T i j)

theorem signedCaption (T : Table) (n w k : Nat) :
    caption K (signed K T) T n w (k+k+1) :=
  fun _ _ _ _=>R70Sign.allPatterns K _ _

theorem parityPower (A : Powers) (p : caption K X T n w h) :
    power K (value K A X w n) h=sign K (parity (exponents A) T w n) := by
  induction n with
  | zero => exact R70Tower.onePower K _
  | succ n ih =>
    rw [value,powerProduct,ih (fun i hi=>p i (Nat.lt_trans hi (Nat.lt_succ_self _))),
      R70Sign.monomialCharacter K (X n) (A n) (T n) h w (p _ (Nat.lt_succ_self _)),
      R70Sign.signTimes,parity]
    rfl

theorem actualPower (A : Powers) (T : Table) (n w : Nat) :
    value K A (signed K T) w n=sign K (parity (exponents A) T w n) := by
  have a:=parityPower K A (signedCaption K T n w 0)
  change 𝟙 ⊠ value K A (signed K T) w n=_ at a
  rw [Astra69Sections.om] at a
  exact a

-- The reply is now a field element, without a final character projection.
inductive Reader (F : Type) where
  | done (b : Bool)
  | read (e : Powers) (next : F → Reader F)
def eval (X : Values F) (n w : Nat) : Reader F → Bool
  | .done b => b
  | .read e next => eval X n w (next (value K e X w n))
def spent (X : Values F) (n w : Nat) : Reader F → Nat
  | .done _ => 0
  | .read e next => spent X n w (next (value K e X w n))+1
def simulate : Reader F → Tree
  | .done b => .done b
  | .read e next => .step (exponents e) (fun b=>simulate (next (sign K b)))

theorem transcript (T : Table) (n w : Nat) (P : Reader F) :
    answer T n w (simulate K P)=eval K (signed K T) n w P ∧
      count T n w (simulate K P)=spent K (signed K T) n w P := by
  induction P with
  | done => exact ⟨rfl,rfl⟩
  | read e next ih =>
    rw [simulate,answer,count,eval,spent,actualPower]
    exact ⟨(ih _).1,congrArg Nat.succ (ih _).2⟩

theorem fullPowers (P : Reader F) (width : 2≤w) (odd : h=k+k+1) (no : Empty T n w)
    (reject : ∀ X U,caption K X U n w h → Empty U n w → eval K X n w P=false)
    (accept : ∀ X U,caption K X U n w h → Single U n w → eval K X n w P=true) :
    n≤spent K (signed K T) n w P := by
  rw [odd] at reject accept
  rw [← (transcript K T n w P).2]
  apply adaptiveScalarBits (simulate K P) width no
  · exact (transcript K T n w P).1.trans (reject _ _ (signedCaption K T n w k) no)
  · intro V yes
    exact (transcript K V n w P).1.trans (accept _ _ (signedCaption K V n w k) yes)
end R70BitMix


namespace R70Semaev
open Astra69Sections
open R70Norm (Quad sec ops fieldRing atQuadratic)
open R70Motion (Point On Chord flip)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
variable {a b x y z t : F} {q g : Quad F}

def eqn (q : Quad F) (x : F) := atQuadratic (ops (fieldRing K)) q x
def minors (q g : Quad F) : Quad F :=
  ⟨sub K (q.a ⊠ g.m) (q.m ⊠ g.a),
   sub K (q.a ⊠ g.c) (q.c ⊠ g.a),
   sub K (q.m ⊠ g.c) (q.c ⊠ g.m)⟩
def det (q g : Quad F) :=
  let u:=minors K q g
  sub K (sq K u.m) (u.a ⊠ u.c)
def triple (b x y : F) := sec (ops (fieldRing K)) b x y
def fourPoint (b x y z t : F) := det K (triple K b x y) (triple K b z t)

theorem symmetricForm (b x y z : F) :
    eqn K (triple K b x y) z=
      sub K (sub K (sq K (x ⊠ y ⊞ x ⊠ z ⊞ y ⊠ z))
        (four K (x ⊠ y ⊠ z) ⊠ (x ⊞ y ⊞ z))) (four K b ⊠ (x ⊞ y ⊞ z)) := by
  let B:=Expr.idx 0
  let X:=Expr.idx 1
  let Y:=Expr.idx 2
  let Z:=Expr.idx 3
  exact identity K (vars b x y z 𝟘 𝟘 𝟘 𝟘)
    (fE B X Y Z) (qE (X*Y+X*Z+Y*Z)-fourE (X*Y*Z)*(X+Y+Z)-fourE B*(X+Y+Z))
    (by decide +kernel +revert)

theorem intercept (h : eqn K q x=𝟘) : q.c=sub K (q.m ⊠ x) (q.a ⊠ sq K x) := by
  have e : q.a ⊠ sq K x ⊞ q.c=q.m ⊠ x := (diffZero K).mp h
  rw [← e,R70Motion.cancelRight]

theorem commonRoot (p : eqn K q x=𝟘) (r : eqn K g x=𝟘) : det K q g=𝟘 := by
  let A:=Expr.idx 0
  let B:=Expr.idx 1
  let D:=Expr.idx 2
  let E:=Expr.idx 3
  let X:=Expr.idx 4
  let C:=B*X-A*qE X
  let Y:=E*X-D*qE X
  unfold det minors
  dsimp only
  rw [intercept K p,intercept K r]
  exact identity K (vars q.a q.m g.a g.m x 𝟘 𝟘 𝟘)
    (qE (A*Y-C*D)-(A*E-B*D)*(B*Y-C*E)) 0 (by decide +kernel +revert)

theorem atInfinity (u : q.a=𝟘) (v : g.a=𝟘) : det K q g=𝟘 := by
  unfold det minors
  dsimp only
  rw [u,v,zm,zm,K.mz,K.mz,(diffZero K).mpr rfl,zm,sq,K.mz,(diffZero K).mpr rfl]

theorem secondCoefficient (p : eqn K q x=𝟘) (s : q.m=q.a ⊠ x ⊞ q.a ⊠ y) :
    q.c=q.a ⊠ x ⊠ y := by
  have e : q.a ⊠ sq K x ⊞ q.c=q.m ⊠ x := (diffZero K).mp p
  rw [s,rd,K.ma,K.ma,K.mc y x,← K.ma q.a x y] at e
  exact acancel K e

set_option maxHeartbeats 1200000 in
theorem splitDet (g : Quad F) (p : eqn K q x=𝟘) (s : q.m=q.a ⊠ x ⊞ q.a ⊠ y) :
    det K q g=sq K q.a ⊠ (eqn K g x ⊠ eqn K g y) := by
  let A:=Expr.idx 0
  let X:=Expr.idx 1
  let Y:=Expr.idx 2
  let D:=Expr.idx 3
  let E:=Expr.idx 4
  let T:=Expr.idx 5
  let B:=A*X+A*Y
  let C:=A*X*Y
  unfold det minors
  dsimp only
  rw [secondCoefficient K p s,s]
  exact identity K (vars q.a x y g.a g.m g.c 𝟘 𝟘)
    (qE (A*T-C*D)-(A*E-B*D)*(B*T-C*E))
    (qE A*((D*qE X+T-E*X)*(D*qE Y+T-E*Y))) (by decide +kernel +revert)

variable {P Q R S T U V : Point F}
theorem chordPair (a : On K b P) (c : On K b Q) (d : On K b R) (e : On K b S)
    (j : Chord K P Q T) (h : Chord K R S U) (same : T.x=U.x) :
    fourPoint K b P.x Q.x R.x S.x=𝟘 := by
  have u:=(R70Fiber.xRule K a c j).1
  rw [same] at u
  exact commonRoot K (x:=U.x) u (R70Fiber.xRule K d e h).1

theorem twoBranches (a : On K b P) (c : On K b Q)
    (sum : Chord K P Q T) (diff : Chord K (flip K P) Q U) (x y : F) :
    fourPoint K b P.x Q.x x y=sq K (gapSq K P.x Q.x) ⊠
        (semaev K b x y T.x ⊠ semaev K b x y U.x) :=
  splitDet K (triple K b x y) (q:=triple K b P.x Q.x) (x:=T.x) (y:=U.x)
    (R70Fiber.xRule K a c sum).1 (R70Fiber.sumRule K a c sum diff)

theorem eitherBranch [DecidableEq F] (a : On K b P) (c : On K b Q)
    (sum : Chord K P Q T) (diff : Chord K (flip K P) Q U) (x y : F) :
    fourPoint K b P.x Q.x x y=𝟘 ↔
      semaev K b x y T.x=𝟘 ∨ semaev K b x y U.x=𝟘 := by
  rw [twoBranches K a c sum diff]
  have nz:=diffNZ K sum.1
  have h:=prodNZ K nz nz
  constructor
  · intro e
    have r:=K.regular _ _ (prodNZ K h h) e
    cases decEq (semaev K b x y T.x) 𝟘 with
    | isTrue z => exact .inl z
    | isFalse z => exact .inr (K.regular _ _ z r)
  · intro e
    cases e with
    | inl z => rw [z,zm,K.mz]
    | inr z => rw [z,K.mz,K.mz]
end R70Semaev


-- Extend the polynomial reflection in the supplied sections to rings
-- without cancellation. In particular the coefficient ring may contain
-- first order tags. Reuse the expression type and its normalizer.
namespace R70Calc
open Astra69Sections (Factors Sums Expr expand crossTerms putIndex interleave putTerms joinTerms byTerm allTerms)
open R70Norm
variable {F : Type} (K : Ring F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

variable (env : Nat → F)

def atom : Factors → F
  | [] => 𝟙
  | i::is => env i ⊠ atom is

def terms : Sums → F
  | [] => 𝟘
  | t::ts => atom K env t ⊞ terms ts

theorem indexSound (i : Nat) (r : Factors) :
    atom K env (putIndex i r)=env i ⊠ atom K env r := by
  induction r with
  | nil => rfl
  | cons j l ih =>
    rw [putIndex]
    split
    · rfl
    · rw [atom,ih,exchangeMul];rfl

theorem mergeSound (a b : Factors) :
    atom K env (interleave a b)=atom K env a ⊠ atom K env b := by
  induction a with
  | nil => exact (unitMul K _).symm
  | cons i r ih => rw [interleave,indexSound,ih,atom,K.ma]

theorem insertSound (m : Factors) (r : Sums) :
    terms K env (putTerms m r)=atom K env m ⊞ terms K env r := by
  induction r with
  | nil => rfl
  | cons j l ih =>
    rw [putTerms]
    split
    · rfl
    · rw [terms,ih,exchangeAdd];rfl

theorem joinSound (p q : Sums) :
    terms K env (joinTerms p q)=terms K env p ⊞ terms K env q := by
  induction p with
  | nil => exact (zeroSum K _).symm
  | cons i r ih => rw [joinTerms,insertSound,ih,terms,K.aa]

theorem oneProductSound (m : Factors) (q : Sums) :
    terms K env (byTerm m q)=atom K env m ⊠ terms K env q := by
  induction q with
  | nil => exact (K.mz _).symm
  | cons i r ih => rw [byTerm,insertSound,ih,mergeSound,terms,K.ld]

theorem allProductsSound (p q : Sums) :
    terms K env (allTerms p q)=terms K env p ⊠ terms K env q := by
  induction p with
  | nil => exact (zeroMul K _).symm
  | cons i r ih => rw [allTerms,joinSound,ih,oneProductSound,terms,distribute]

def interp : Expr → F
  | .idx i => env i
  | .zero => 𝟘
  | .one => 𝟙
  | .add x y => interp x ⊞ interp y
  | .neg x => ∼(interp x)
  | .mul x y => interp x ⊠ interp y

theorem soundExpansion (q : Expr) :
    interp K env q ⊞ terms K env (expand q).2=terms K env (expand q).1 := by
  induction q with
  | zero => exact K.az _
  | one => rfl
  | idx i =>
    change env i ⊞ 𝟘=env i ⊠ 𝟙 ⊞ 𝟘
    rw [K.mo]
  | neg f ih =>
    dsimp only [interp,expand]
    rw [← ih,← K.aa,negSum,zeroSum]
  | add f g u v =>
    dsimp only [interp,expand]
    rw [joinSound,joinSound,distributeFour,u,v]
  | mul f g u v =>
    dsimp only [interp,expand]
    rw [joinSound,joinSound,allProductsSound,allProductsSound,allProductsSound,allProductsSound,← u,← v]
    simp only [distribute,K.ld,K.aa,exchangeAdd,-eq_self]
    rfl

theorem ringEq (q r : Expr) (ok : crossTerms q r=crossTerms r q) :
    interp K env q=interp K env r := by
  have t:=congrArg (terms K env) ok
  unfold crossTerms at t
  rw [joinSound,joinSound,← soundExpansion,← soundExpansion,K.aa,K.aa,
      K.ac (terms K env (expand r).2) (terms K env (expand q).2)] at t
  rw [K.ac (interp K env q),K.ac (interp K env r)] at t
  exact removeSum K t

end R70Calc


namespace R70Center
open R70Norm
open Astra69Sections (Expr qE twiceE fourE vars)
open R70Calc (ringEq)
variable {F : Type} (K : Ring F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one

structure Pair (F : Type) where
  v : F
  w : F
def stepPair (l r c : F) (P : Pair F) : Pair F :=
  ⟨c ⊞ (l ⊠ P.v ⊞ r ⊠ P.w),P.v ⊞ l ⊠ P.w⟩
def reduce (l r : F) : Coefs F → Pair F
  | .last c => ⟨c,𝟘⟩
  | .more c g => stepPair K l r c (reduce l r g)

def pairNorm (r : F) (P : Pair F) := P.v ⊠ P.v ⊞ ∼(r ⊠ (P.w ⊠ P.w))
def model (a l r : F) : Quad F := ⟨a,a ⊠ (l ⊞ l),a ⊠ (l ⊠ l ⊞ ∼r)⟩

theorem stepNorm (l r c : F) (P : Pair F) :
    pairNorm K r (stepPair K l r c P)=
      c ⊠ c ⊞ c ⊠ ((l ⊠ P.v ⊞ r ⊠ P.w) ⊞ (l ⊠ P.v ⊞ r ⊠ P.w)) ⊞
      (l ⊠ l ⊞ ∼r) ⊠ pairNorm K r P := by
  let L:=Expr.idx 0
  let R:=Expr.idx 1
  let C:=Expr.idx 2
  let V:=Expr.idx 3
  let W:=Expr.idx 4
  exact ringEq K (vars l r c P.v P.w 𝟘 𝟘 𝟘)
    (qE (C+(L*V+R*W))-R*qE (V+L*W))
    (qE C+C*twiceE (L*V+R*W)+(qE L-R)*(qE V-R*qE W)) (by decide +kernel +revert)

def Corresponds (a l r : F) (h : State F) (P : Pair F) :=
  h.v=h.scale ⊠ (P.v ⊞ ∼(l ⊠ P.w)) ∧
  a ⊠ h.u=h.scale ⊠ P.w ∧ h.res=h.scale ⊠ pairNorm K r P

theorem newColumn (l v w : F) :
    v ⊞ ∼(l ⊠ w) ⊞ (l ⊞ l) ⊠ w=v ⊞ l ⊠ w := by
  rw [distribute,K.aa,← K.aa (∼(l ⊠ w)),negSum,zeroSum]

theorem newConstant (a l r c s v w : F) :
    a ⊠ s ⊠ c ⊞ ∼((a ⊠ (l ⊠ l ⊞ ∼r)) ⊠ (s ⊠ w))=
      a ⊠ s ⊠ (c ⊞ (l ⊠ v ⊞ r ⊠ w) ⊞ ∼(l ⊠ (v ⊞ l ⊠ w))) := by
  let A:=Expr.idx 0
  let L:=Expr.idx 1
  let R:=Expr.idx 2
  let C:=Expr.idx 3
  let S:=Expr.idx 4
  let V:=Expr.idx 5
  let W:=Expr.idx 6
  exact ringEq K (vars a l r c s v w 𝟘)
    (A*S*C-((A*(L*L-R))*(S*W))) (A*S*(C+(L*V+R*W)-L*(V+L*W))) rfl

theorem newTrace (a l r s v w : F) :
    let x:= ∼((a ⊠ (l ⊠ l ⊞ ∼r)) ⊠ (s ⊠ w))
    x ⊞ x ⊞ (a ⊠ (l ⊞ l)) ⊠ (s ⊠ (v ⊞ l ⊠ w))=
      a ⊠ s ⊠ ((l ⊠ v ⊞ r ⊠ w) ⊞ (l ⊠ v ⊞ r ⊠ w)) := by
  let A:=Expr.idx 0
  let L:=Expr.idx 1
  let R:=Expr.idx 2
  let S:=Expr.idx 3
  let V:=Expr.idx 4
  let W:=Expr.idx 5
  exact ringEq K (vars a l r s v w 𝟘 𝟘)
    (twiceE (-(A*(L*L-R)*(S*W)))+(A*twiceE L)*(S*(V+L*W)))
    (A*S*twiceE (L*V+R*W)) (by decide +kernel +revert)

theorem next {a l r : F} {h : State F} {P : Pair F} (c : F) (p : Corresponds K a l r h P) :
    Corresponds K a l r (grow (ops K) (model K a l r) c h) (stepPair K l r c P) := by
  obtain ⟨v,w,n⟩:=p
  have u : h.v ⊞ (a ⊠ (l ⊞ l)) ⊠ h.u=h.scale ⊠ (P.v ⊞ l ⊠ P.w) := by
    rw [v,K.mc a (l ⊞ l),K.ma (l ⊞ l),w,exchangeMul K (l ⊞ l) h.scale,← K.ld,newColumn]
  refine ⟨?_,?_,?_⟩
  · change a ⊠ h.scale ⊠ c ⊞ ∼((a ⊠ (l ⊠ l ⊞ ∼r)) ⊠ (a ⊠ h.u))=_
    rw [w]
    exact newConstant K a l r c h.scale P.v P.w
  · change a ⊠ (h.v ⊞ (a ⊠ (l ⊞ l)) ⊠ h.u)=(a ⊠ h.scale) ⊠ (P.v ⊞ l ⊠ P.w)
    rw [u,K.ma]
  · let m:= ∼((a ⊠ (l ⊠ l ⊞ ∼r)) ⊠ (a ⊠ h.u))
    change a ⊠ h.scale ⊠ (c ⊠ c) ⊞
        c ⊠ (m ⊞ m ⊞ (a ⊠ (l ⊞ l)) ⊠ (h.v ⊞ (a ⊠ (l ⊞ l)) ⊠ h.u)) ⊞
        (a ⊠ (l ⊠ l ⊞ ∼r)) ⊠ h.res=a ⊠ h.scale ⊠ pairNorm K r (stepPair K l r c P)
    unfold m
    rw [u,w,n,newTrace,stepNorm,K.ld (a ⊠ h.scale) (c ⊠ c ⊞ _),K.ld (a ⊠ h.scale) (c ⊠ c),
        exchangeMul K c (a ⊠ h.scale)]
    exact congrArg (K.add _) (by rw [K.ma,K.ma,exchangeMul K (l ⊠ l ⊞ ∼r) h.scale])

theorem matchRun (a l r : F) (g : Coefs F) :
    Corresponds K a l r (run K (model K a l r) g) (reduce K l r g) := by
  induction g with
  | last c =>
    change c=𝟙 ⊠ (c ⊞ ∼(l ⊠ 𝟘)) ∧ a ⊠ 𝟘=𝟙 ⊠ 𝟘 ∧
      c ⊠ c=𝟙 ⊠ (c ⊠ c ⊞ ∼(r ⊠ (𝟘 ⊠ 𝟘)))
    rw [K.mz,K.mz,K.mz,K.mz,K.mz,additiveZero,K.az,K.az,unitMul,unitMul]
    exact ⟨rfl,rfl,rfl⟩
  | more c g ih => exact next K c ih

theorem centeredNorm (a l r : F) (g : Coefs F) :
    (run K (model K a l r) g).res=powA K a (deg g) ⊠ pairNorm K r (reduce K l r g) := by
  have t:=(matchRun K a l r g).2.2
  rw [programScale] at t
  exact t
end R70Center


namespace R70Center
open R70Norm
open Astra69Sections (Expr qE twiceE fourE vars)
open R70Calc (ringEq)
variable {F : Type} (K : Ring F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
def twice (x : F) := x ⊞ x
def thrice (x : F) := x ⊞ x ⊞ x
def fourfold (x : F) := twice K (twice K x)
def eightfold (x : F) := twice K (fourfold K x)
def curve (s b : F) := s ⊠ s ⊠ s ⊞ b
def mean (s c t : F) := s ⊞ t ⊠ (thrice K (s ⊠ s) ⊞ t ⊠ twice K c)
def short (s c t : F) :=
  t ⊠ (𝟙 ⊞ t ⊠ (thrice K s ⊞ t ⊠ (thrice K (s ⊠ s) ⊞ t ⊠ c)))
def rad (s c t : F) := fourfold K c ⊠ short K s c t
def lowCoeff (s b : F) := twice K (s ⊠ s ⊠ s) ⊞ ∼(fourfold K b)
def topCoeff (s b : F) := s ⊠ (s ⊠ s ⊠ s ⊞ ∼(eightfold K b))
def product (s b t : F) := s ⊠ s ⊞ t ⊠ (lowCoeff K s b ⊞ t ⊠ topCoeff K s b)
def triE (u : Expr) := u+u+u
def meanE (s c t : Expr) := s+t*(triE (s*s)+t*twiceE c)
def shortE (s c t : Expr) := t*(1+t*(triE s+t*(triE (s*s)+t*c)))
def radE (s c t : Expr) := fourE c*shortE s c t
def lowE (s b : Expr) := twiceE (s*s*s)-fourE b
def highE (s b : Expr) := s*(s*s*s-twiceE (fourE b))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12000 in
theorem meanSquare (s b t : F) :
    let c:=curve K s b
    mean K s c t ⊠ mean K s c t ⊞ ∼(rad K s c t)=product K s b t := by
  let S:=Expr.idx 0
  let B:=Expr.idx 1
  let T:=Expr.idx 2
  let C:=S*S*S+B
  exact ringEq K (vars s b t 𝟘 𝟘 𝟘 𝟘 𝟘)
    (qE (meanE S C T)-radE S C T) (S*S+T*(lowE S B+T*highE S B)) (by decide +kernel +revert)

theorem antiGap (s z : F) :
    (s ⊞ ∼z) ⊠ (s ⊞ ∼z)=(z ⊞ ∼s) ⊠ (z ⊞ ∼s) := by
  let S:=Expr.idx 0
  let Z:=Expr.idx 1
  exact ringEq K (vars s z 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) (qE (S-Z)) (qE (Z-S)) rfl

theorem gapMean (s b u : F) :
    u ⊠ u ⊠ s ⊞ (u ⊠ thrice K (s ⊠ s) ⊞ twice K (curve K s b))=
      (s ⊠ (s ⊞ u)) ⊠ (s ⊞ (s ⊞ u)) ⊞ twice K b := by
  let S:=Expr.idx 0
  let B:=Expr.idx 1
  let U:=Expr.idx 2
  exact ringEq K (vars s b u 𝟘 𝟘 𝟘 𝟘 𝟘)
    (U*U*S+(U*triE (S*S)+twiceE (S*S*S+B))) ((S*(S+U))*(S+(S+U))+twiceE B) rfl

theorem gapProduct (s b u : F) :
    u ⊠ u ⊠ (s ⊠ s) ⊞ (u ⊠ lowCoeff K s b ⊞ topCoeff K s b)=
      s ⊠ (s ⊞ u) ⊠ (s ⊠ (s ⊞ u)) ⊞ ∼(fourfold K b ⊠ (s ⊞ (s ⊞ u))) := by
  let S:=Expr.idx 0
  let B:=Expr.idx 1
  let U:=Expr.idx 2
  exact ringEq K (vars s b u 𝟘 𝟘 𝟘 𝟘 𝟘)
    (U*U*(S*S)+(U*lowE S B+highE S B)) (qE (S*(S+U))-fourE B*(S+(S+U))) (by decide +kernel +revert)

theorem clear2 (a b c : F) {u t : F} (iv : u ⊠ t=𝟙) :
    u ⊠ u ⊠ (a ⊞ t ⊠ (b ⊞ t ⊠ c))=u ⊠ u ⊠ a ⊞ (u ⊠ b ⊞ c) := by
  have h (x : F) : u ⊠ (t ⊠ x)=x := by rw [← K.ma,iv,unitMul]
  rw [K.ld,K.ma u u (t ⊠ _),h,K.ld u b,h]

theorem gapSum (s z : F) : s ⊞ (z ⊞ ∼s)=z := by rw [exchangeAdd,K.an,K.az]

theorem actualModel (s z b t : F) (iv : (z ⊞ ∼s) ⊠ t=𝟙) :
    let u:=z ⊞ ∼s
    let c:=curve K s b
    sec (ops K) b s z=model K (u ⊠ u) (mean K s c t) (rad K s c t) := by
  let u:=z ⊞ ∼s
  let a:=u ⊠ u
  let c:=curve K s b
  have e : a ⊠ mean K s c t=(s ⊠ z) ⊠ (s ⊞ z) ⊞ twice K b := by
    unfold a u mean c
    rw [clear2 K _ _ _ iv,gapMean,gapSum]
  have v : a ⊠ product K s b t=s ⊠ z ⊠ (s ⊠ z) ⊞ ∼(fourfold K b ⊠ (s ⊞ z)) := by
    unfold a u product
    rw [clear2 K _ _ _ iv,gapProduct,gapSum]
  change Quad.mk ((s ⊞ ∼z) ⊠ (s ⊞ ∼z))
    (twice K (s ⊠ z ⊠ (s ⊞ z) ⊞ twice K b)) (s ⊠ z ⊠ (s ⊠ z) ⊞ ∼(fourfold K b ⊠ (s ⊞ z)))=
    model K a (mean K s (curve K s b) t) (rad K s (curve K s b) t)
  rw [model,meanSquare,v,K.ld a,e,antiGap]
  rfl

theorem reciprocalNorm (s z b t : F) (iv : (z ⊞ ∼s) ⊠ t=𝟙) (f : Coefs F) :
    let u:=z ⊞ ∼s
    let c:=curve K s b
    let r:=rad K s c t
    (run K (sec (ops K) b s z) f).res=
      powA K (u ⊠ u) (deg f) ⊠ pairNorm K r (reduce K (mean K s c t) r f) := by
  rw [actualModel K s z b t iv]
  exact centeredNorm K _ _ _ _
end R70Center


namespace R70CenterJet
open Astra69Sections
open R70Motion (Dual fixed da dn dm dualEq dualRing tangentE)
open R70Norm (Coefs fieldRing)
open R70Center (Pair mean rad short curve thrice meanE shortE radE triE)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
local notation "κ" => fieldRing K
local notation "δ" => dualRing K

def slope (s c t : F) := thrice κ (sq K s) ⊞ four K (c ⊠ t)
def tangent (s c t : F) :=
  𝟙 ⊞ t ⊠ (two K (thrice κ s) ⊞ t ⊠ (thrice κ (thrice κ (sq K s)) ⊞ t ⊠ four K c))
def halfRad (s c t : F) := two K c ⊠ tangent K s c t
def slopeE (s c t : Expr) := triE (qE s)+fourE (c*t)
def tangentCode (s c t : Expr) :=
  1+t*(twiceE (triE s)+t*(triE (triE (qE s))+t*fourE c))

theorem curveJet (s b h : F) :
    curve δ ⟨s,h⟩ (fixed K b)=⟨curve κ s b,h ⊠ thrice κ (sq K s)⟩ := by
  refine dualEq ?_ ?_
  · rfl
  let S:=Expr.idx 0
  let H:=Expr.idx 1
  exact identity K (vars s h 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘)
    ((H*S+S*H)*S+(S*S)*H+0) (H*triE (qE S)) rfl

theorem meanT (s c t : F) :
    mean δ (fixed K s) (fixed K c) ⟨t,𝟙⟩=⟨mean κ s c t,slope K s c t⟩ := by
  refine dualEq ?_ ?_
  · rfl
  let S:=Expr.idx 0
  let C:=Expr.idx 1
  let T:=Expr.idx 2
  exact identity K (vars s c t 𝟘 𝟘 𝟘 𝟘 𝟘)
    (0+(1*(triE (qE S)+T*twiceE C)+T*(triE (0*S+S*0)+(1*twiceE C+T*twiceE 0))))
    (slopeE S C T) (by decide +kernel +revert)

set_option maxHeartbeats 1600000 in
theorem meanS (s c t h : F) :
    mean δ ⟨s,h⟩ ⟨c,h ⊠ thrice κ (sq K s)⟩ ⟨t,h ⊠ sq K t⟩=
      ⟨mean κ s c t,h ⊠ tangent K s c t⟩ := by
  refine dualEq ?_ ?_
  · rfl
  let S:=Expr.idx 0
  let C:=Expr.idx 1
  let T:=Expr.idx 2
  let H:=Expr.idx 3
  let ds:=H
  let dc:=H*triE (qE S)
  let dt:=H*qE T
  exact identity K (vars s c t h 𝟘 𝟘 𝟘 𝟘)
    (ds+(dt*(triE (qE S)+T*twiceE C)+T*(triE (ds*S+S*ds)+(dt*twiceE C+T*twiceE dc))))
    (H*tangentCode S C T) (by decide +kernel +revert)

set_option maxHeartbeats 2200000 in
theorem shortS (s c t h : F) :
    short δ ⟨s,h⟩ ⟨c,h ⊠ thrice κ (sq K s)⟩ ⟨t,h ⊠ sq K t⟩=
      ⟨short κ s c t,h ⊠ (four K t ⊠ short κ s c t)⟩ := by
  refine dualEq ?_ ?_
  · rfl
  let S:=Expr.idx 0
  let C:=Expr.idx 1
  let T:=Expr.idx 2
  let H:=Expr.idx 3
  let dc:=H*triE (qE S)
  let dt:=H*qE T
  let A:=triE (qE S)+T*C
  let V:=triE S+T*A
  let da:=triE (H*S+S*H)+(dt*C+T*dc)
  let dv:=triE H+(dt*A+T*da)
  exact identity K (vars s c t h 𝟘 𝟘 𝟘 𝟘)
    (dt*(1+T*V)+T*(0+(dt*V+T*dv))) (H*(fourE T*shortE S C T)) (by decide +kernel +revert)

set_option maxHeartbeats 1200000 in
theorem shortT (s c t : F) :
    short δ (fixed K s) (fixed K c) ⟨t,𝟙⟩=⟨short κ s c t,tangent K s c t⟩ := by
  refine dualEq ?_ ?_
  · rfl
  let S:=Expr.idx 0
  let C:=Expr.idx 1
  let T:=Expr.idx 2
  let A:=triE (qE S)+T*C
  let V:=triE S+T*A
  let da:=triE (0*S+S*0)+(1*C+T*0)
  let dv:=triE 0+(1*A+T*da)
  exact identity K (vars s c t 𝟘 𝟘 𝟘 𝟘 𝟘)
    (1*(1+T*V)+T*(0+(1*V+T*dv))) (tangentCode S C T) (by decide +kernel +revert)

theorem radT (s c t : F) :
    rad δ (fixed K s) (fixed K c) ⟨t,𝟙⟩=⟨rad κ s c t,two K (halfRad K s c t)⟩ := by
  rw [rad,shortT]
  refine dualEq ?_ ?_
  · rfl
  change four K 𝟘 ⊠ short κ s c t ⊞ four K c ⊠ tangent K s c t=_
  rw [four,two,two,K.az,K.az,zm,za,four,two,rd]
  rfl

theorem fourChange (c a u v r : F) :
    four K ((r ⊠ two K c) ⊠ a) ⊠ u ⊞ four K c ⊠ ((r ⊠ two K c) ⊠ (four K v ⊠ u))=
      r ⊠ two K ((a ⊞ four K (c ⊠ v)) ⊠ (four K c ⊠ u)) := by
  have z (x : F) : two K x=two K 𝟙 ⊠ x:=by rw [two,two,rd,om]
  have h (x : F) : four K x=four K 𝟙 ⊠ x:=by rw [four,four,z (two K x),z x,z (two K 𝟙),K.ma]
  rw [h ((r ⊠ two K c) ⊠ a),h c,h v,h (c ⊠ v),z c,z ((a ⊞ _) ⊠ _)]
  let C:=Expr.idx 0
  let A:=Expr.idx 1
  let U:=Expr.idx 2
  let V:=Expr.idx 3
  let R:=Expr.idx 4
  let T:=Expr.idx 5
  let W:=Expr.idx 6
  exact identity K (vars c a u v r (two K 𝟙) (four K 𝟙) 𝟘)
    (W*(R*(T*C)*A)*U+(W*C)*(R*(T*C)*((W*V)*U)))
    (R*(T*((A+W*(C*V))*(W*C*U)))) rfl

theorem radS (s c t r : F) :
    let h:=r ⊠ two K c
    rad δ ⟨s,h⟩ ⟨c,h ⊠ thrice κ (sq K s)⟩ ⟨t,h ⊠ sq K t⟩=
      ⟨rad κ s c t,r ⊠ two K (slope K s c t ⊠ rad κ s c t)⟩ := by
  dsimp only
  rw [rad,shortS]
  refine dualEq ?_ ?_
  · rfl
  exact fourChange K c (thrice κ (sq K s)) (short κ s c t) t r
end R70CenterJet


namespace R70CenterJet
open Astra69Sections
open R70Motion (Dual fixed da dn dm dualEq dualRing)
open R70Norm (Coefs fieldRing)
open R70Center (Pair reduce stepPair pairNorm)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
local notation "κ" => fieldRing K
local notation "δ" => dualRing K

def clean : Coefs (Dual F) → Coefs (Dual F)
  | .last a => .last (fixed K a.x)
  | .more a f => .more (fixed K a.x) (clean f)
def ink : Coefs (Dual F) → Coefs F
  | .last a => .last a.d
  | .more a f => .more a.d (ink f)
def columns (l r a b rho v w vt wt m n : F) : Nat → F
  | 0 => l
  | 1 => r
  | 2 => a
  | 3 => b
  | 4 => rho
  | 5 => v
  | 6 => w
  | 7 => vt
  | 8 => wt
  | 9 => m
  | _+10 => n

def Rules (r a b rho : F) (M T : Pair (Dual F)) (I : Pair F) :=
  M.v.x=T.v.x ∧ M.w.x=T.w.x ∧
  M.v.d=I.v ⊞ rho ⊠ (r ⊠ T.w.d ⊞ b ⊠ T.w.x) ∧
  M.w.d=I.w ⊞ rho ⊠ sub K T.v.d (a ⊠ T.w.x)

set_option maxHeartbeats 1100000 in
theorem goLeft (l r a b rho v w vt wt m n : F) :
    (rho ⊠ b ⊠ v ⊞ l ⊠ (m ⊞ rho ⊠ (r ⊠ wt ⊞ b ⊠ w))) ⊞
    (rho ⊠ two K (a ⊠ r) ⊠ w ⊞ r ⊠ (n ⊞ rho ⊠ sub K vt (a ⊠ w)))=
      (l ⊠ m ⊞ r ⊠ n) ⊞ rho ⊠ (r ⊠ (vt ⊞ (a ⊠ w ⊞ l ⊠ wt)) ⊞ b ⊠ (v ⊞ l ⊠ w)) := by
  let L:=Expr.idx 0
  let R:=Expr.idx 1
  let A:=Expr.idx 2
  let B:=Expr.idx 3
  let Q:=Expr.idx 4
  let V:=Expr.idx 5
  let W:=Expr.idx 6
  let X:=Expr.idx 7
  let Y:=Expr.idx 8
  let H:=Expr.idx 9
  let D:=Expr.idx 10
  exact identity K (columns l r a b rho v w vt wt m n)
    ((Q*B*V+L*(H+Q*(R*Y+B*W)))+(Q*twiceE (A*R)*W+R*(D+Q*(X-A*W))))
    ((L*H+R*D)+Q*(R*(X+(A*W+L*Y))+B*(V+L*W))) (by decide +kernel +revert)

set_option maxHeartbeats 1100000 in
theorem goRight (l r a b rho v w vt wt m n : F) :
    m ⊞ rho ⊠ (r ⊠ wt ⊞ b ⊠ w) ⊞
      (rho ⊠ b ⊠ w ⊞ l ⊠ (n ⊞ rho ⊠ sub K vt (a ⊠ w)))=
      (m ⊞ l ⊠ n) ⊞ rho ⊠ sub K
        ((a ⊠ v ⊞ l ⊠ vt) ⊞ (two K b ⊠ w ⊞ r ⊠ wt)) (a ⊠ (v ⊞ l ⊠ w)) := by
  let L:=Expr.idx 0
  let R:=Expr.idx 1
  let A:=Expr.idx 2
  let B:=Expr.idx 3
  let Q:=Expr.idx 4
  let V:=Expr.idx 5
  let W:=Expr.idx 6
  let X:=Expr.idx 7
  let Y:=Expr.idx 8
  let H:=Expr.idx 9
  let D:=Expr.idx 10
  exact identity K (columns l r a b rho v w vt wt m n)
    ((H+Q*(R*Y+B*W))+(Q*B*W+L*(D+Q*(X-A*W))))
    ((H+L*D)+Q*((A*V+L*X+(twiceE B*W+R*Y))-A*(V+L*W))) (by decide +kernel +revert)

theorem differentiate (l r a b rho : F) (f : Coefs (Dual F)) :
    Rules K r a b rho
      (reduce δ ⟨l,rho ⊠ b⟩ ⟨r,rho ⊠ two K (a ⊠ r)⟩ f)
      (reduce δ ⟨l,a⟩ ⟨r,two K b⟩ (clean K f)) (reduce κ l r (ink f)) := by
  induction f with
  | last d =>
    refine ⟨rfl,rfl,?_,?_⟩
    · change d.d=d.d ⊞ rho ⊠ (r ⊠ 𝟘 ⊞ b ⊠ 𝟘)
      rw [K.mz,K.mz,K.az,K.mz,K.az]
    · change 𝟘=𝟘 ⊞ rho ⊠ sub K 𝟘 (a ⊠ 𝟘)
      rw [K.mz,sub,K.an 𝟘,K.mz,K.az]
  | more d f ih =>
    let M:=reduce δ ⟨l,rho ⊠ b⟩ ⟨r,rho ⊠ two K (a ⊠ r)⟩ f
    let T:=reduce δ ⟨l,a⟩ ⟨r,two K b⟩ (clean K f)
    let I:=reduce κ l r (ink f)
    change Rules K r a b rho M T I at ih
    obtain ⟨v,w,sv,sw⟩:=ih
    change Rules K r a b rho
      (stepPair δ ⟨l,rho ⊠ b⟩ ⟨r,rho ⊠ two K (a ⊠ r)⟩ d M)
      (stepPair δ ⟨l,a⟩ ⟨r,two K b⟩ (fixed K d.x) T) (stepPair κ l r d.d I)
    simp only [Rules,stepPair,dualRing,da,dm,fixed,fieldRing,v,w,sv,sw,-eq_self]
    refine ⟨rfl,rfl,?_,?_⟩
    · rw [goLeft,← K.aa d.d]
    · rw [za,goRight]

def value0 (T : Pair (Dual F)) : Pair F := ⟨T.v.x,T.w.x⟩
def wronskian (r b : F) (T : Pair (Dual F)) :=
  two K r ⊠ sub K (T.v.x ⊠ T.w.d) (T.w.x ⊠ T.v.d) ⊞ two K b ⊠ (T.v.x ⊠ T.w.x)
def tagPart (r : F) (T : Pair (Dual F)) (I : Pair F) :=
  two K (sub K (T.v.x ⊠ I.v) (r ⊠ (T.w.x ⊠ I.w)))

set_option maxHeartbeats 1800000 in
theorem wronskianLaw {r a b rho : F} {M T : Pair (Dual F)} {I : Pair F}
    (h : Rules K r a b rho M T I) :
    pairNorm δ ⟨r,rho ⊠ two K (a ⊠ r)⟩ M =
      ⟨pairNorm κ r (value0 T),tagPart K r T I ⊞ rho ⊠ wronskian K r b T⟩ := by
  obtain ⟨v,w,sv,sw⟩:=h
  apply dualEq
  · change M.v.x ⊠ M.v.x ⊞ ∼(r ⊠ (M.w.x ⊠ M.w.x))=_
    rw [v,w];rfl
  · change M.v.d ⊠ M.v.x ⊞ M.v.x ⊠ M.v.d ⊞
      ∼(rho ⊠ two K (a ⊠ r) ⊠ (M.w.x ⊠ M.w.x) ⊞
      r ⊠ (M.w.d ⊠ M.w.x ⊞ M.w.x ⊠ M.w.d))=_
    rw [sv,sw,v,w]
    let R:=Expr.idx 1
    let A:=Expr.idx 2
    let B:=Expr.idx 3
    let Q:=Expr.idx 4
    let V:=Expr.idx 5
    let W:=Expr.idx 6
    let X:=Expr.idx 7
    let Y:=Expr.idx 8
    let U:=Expr.idx 9
    let L:=Expr.idx 10
    let f:=U+Q*(R*Y+B*W)
    let g:=L+Q*(X-A*W)
    exact identity K (columns 𝟘 r a b rho T.v.x T.w.x T.v.d T.w.d I.v I.w)
      (f*V+V*f-(Q*twiceE (A*R)*qE W+R*(g*W+W*g)))
      (twiceE (V*U-R*(W*L))+Q*(twiceE R*(V*Y-W*X)+twiceE B*(V*W)))
      (by decide +kernel +revert)
end R70CenterJet


namespace R70CenterJet
open Astra69Sections
open R70Motion (Dual fixed da dn dm dualEq dualRing)
open R70Norm (Coefs ops sec run powA deg fieldRing)
open R70Center (Pair reduce stepPair pairNorm mean rad curve)
variable {F : Type} (K : Domain F)
local infixl:65 " ⊞ " => K.add
local infixl:70 " ⊠ " => K.mul
local prefix:max "∼" => K.neg
local notation "𝟘" => K.zero
local notation "𝟙" => K.one
local notation "κ" => fieldRing K
local notation "δ" => dualRing K
variable {u t : F}

theorem dualInv (h : F) (iv : u ⊠ t=𝟙) :
    dm K ⟨u,∼h⟩ ⟨t,h ⊠ sq K t⟩=fixed K 𝟙 := by
  refine dualEq iv ?_
  change ∼h ⊠ t ⊞ u ⊠ (h ⊠ (t ⊠ t))=𝟘
  rw [nm,mulSwap K u h,← K.ma u t,iv,om,na]

theorem gapSquared (h : F) (iv : u ⊠ t=𝟙) :
    dm K ⟨u,∼h⟩ ⟨u,∼h⟩=⟨sq K u,∼(sq K u ⊠ (two K h ⊠ t))⟩ := by
  refine dualEq ?_ ?_
  · rfl
  change ∼h ⊠ u ⊞ u ⊠ ∼h= ∼(u ⊠ u ⊠ (two K h ⊠ t))
  have v : u ⊠ (two K h ⊠ t)=two K h := by rw [mulSwap,iv,K.mo]
  rw [K.ma u u,v,K.mc (∼h),← nprod,two,K.ld]
  exact (R70Norm.moveNeg κ _ _).symm

theorem extendOutside (x y a b : F) :
    ∼(x ⊠ a) ⊠ y ⊞ x ⊠ ∼(y ⊠ b)= ∼((x ⊠ y) ⊠ (b ⊞ a)) := by
  rw [nm,← nprod,K.ma,K.mc a y,K.ac _ (∼_),K.ma x y,K.ld y,K.ld]
  exact (R70Norm.moveNeg κ _ _).symm

theorem outsidePower (x a : F) (n : Nat) :
    powA δ ⟨x,∼(x ⊠ a)⟩ n=
      ⟨powA κ x n,∼(powA κ x n ⊠ repeated K a n)⟩ := by
  induction n with
  | zero =>
    change fixed K 𝟙=Dual.mk 𝟙 (∼(𝟙 ⊠ 𝟘))
    rw [K.mz,nzero];rfl
  | succ n ih =>
    rw [powA,ih,repeated]
    refine dualEq ?_ ?_
    · rfl
    exact extendOutside K x (powA κ x n) a (repeated K a n)

theorem finalProduct (x a v b : F) :
    dm K ⟨x,∼(x ⊠ a)⟩ ⟨v,b⟩=⟨x ⊠ v,x ⊠ sub K b (a ⊠ v)⟩ := by
  refine dualEq ?_ ?_
  · rfl
  change ∼(x ⊠ a) ⊠ v ⊞ x ⊠ b=x ⊠ sub K b (a ⊠ v)
  rw [nm,K.ma,K.ac,sub,K.ld,← nprod]

-- Substituting a dual t with derivative 1 differentiates the two
-- actual polynomials returned by the centered Horner calculation.
def differentiated (s c t : F) (f : Coefs (Dual F)) :=
  reduce δ (mean δ (fixed K s) (fixed K c) ⟨t,𝟙⟩)
    (rad δ (fixed K s) (fixed K c) ⟨t,𝟙⟩) (clean K f)

theorem meanScaled (s c t rho : F) :
    let h:=rho ⊠ two K c
    mean δ ⟨s,h⟩ ⟨c,h ⊠ R70Center.thrice κ (sq K s)⟩ ⟨t,h ⊠ sq K t⟩=
      ⟨mean κ s c t,rho ⊠ halfRad K s c t⟩ := by
  dsimp only
  rw [meanS,halfRad,K.ma rho]

def withScale (s z b t h rho : F) (f : Coefs (Dual F)) :=
  let c:=curve κ s b
  let l:=mean κ s c t
  let r:=rad κ s c t
  let B:=halfRad K s c t
  let T:=differentiated K s c t f
  let I:=reduce κ l r (ink f)
  let N:=pairNorm κ r (value0 T)
  let J:=tagPart K r T I ⊞ rho ⊠ wronskian K r B T
  let m:=powA κ (sq K (sub K z s)) (deg f)
  Dual.mk (m ⊠ N) (m ⊠ sub K J (repeated K (two K h ⊠ t) (deg f) ⊠ N))

theorem scaledComputation (s z b t rho : F) (iv : sub K z s ⊠ t=𝟙) (f : Coefs (Dual F)) :
    let h:=rho ⊠ two K (curve κ s b)
    (run δ (sec (ops δ) (fixed K b) ⟨s,h⟩ (fixed K z)) f).res=withScale K s z b t h rho f := by
  let c:=curve κ s b
  let h:=rho ⊠ two K c
  let a:=slope K s c t
  let l:=mean κ s c t
  let r:=rad κ s c t
  let k:=halfRad K s c t
  let w : Dual F:=⟨t,h ⊠ sq K t⟩
  have u : (dualRing K).add (fixed K z) ((dualRing K).neg ⟨s,h⟩)=Dual.mk (sub K z s) (∼h) := by
    refine dualEq ?_ ?_
    · rfl
    exact za K _
  have live : (dualRing K).mul ((dualRing K).add (fixed K z) ((dualRing K).neg ⟨s,h⟩)) w=(dualRing K).one := by
    rw [u]
    exact dualInv K h iv
  change (run δ (sec (ops δ) (fixed K b) ⟨s,h⟩ (fixed K z)) f).res=_
  rw [R70Center.reciprocalNorm δ _ _ _ w live,u,curveJet]
  have sqr : (dualRing K).mul ⟨sub K z s,∼h⟩ ⟨sub K z s,∼h⟩=
      Dual.mk (sq K (sub K z s)) (∼(sq K (sub K z s) ⊠ (two K h ⊠ t))) := gapSquared K h iv
  have first : mean δ ⟨s,h⟩ ⟨c,h ⊠ R70Center.thrice κ (sq K s)⟩ w=⟨l,rho ⊠ k⟩ :=
    meanScaled K s c t rho
  have second : rad δ ⟨s,h⟩ ⟨c,h ⊠ R70Center.thrice κ (sq K s)⟩ w=⟨r,rho ⊠ two K (a ⊠ r)⟩ :=
    radS K s c t rho
  rw [sqr,outsidePower,first,second,wronskianLaw K (differentiate K l r a k rho f)]
  dsimp only [withScale,differentiated]
  rw [meanT,radT]
  exact finalProduct K _ _ _ _

theorem reciprocalJet (D : Division K) (s z b t h : F)
    (iv : sub K z s ⊠ t=𝟙) (live : two K (curve κ s b)≠𝟘) (f : Coefs (Dual F)) :
    let rho:=h ⊠ D.inv (two K (curve κ s b))
    (run δ (sec (ops δ) (fixed K b) ⟨s,h⟩ (fixed K z)) f).res=withScale K s z b t h rho f := by
  have r:=scaledComputation K s z b t (h ⊠ D.inv (two K (curve κ s b))) iv f
  have e : h ⊠ D.inv (two K (curve κ s b)) ⊠ two K (curve κ s b)=h := by
    rw [K.ma,K.mc (D.inv _),D.left _ live,K.mo]
  rw [e] at r
  exact r
end R70CenterJet

#print axioms R70Norm.zeroSum
#print axioms R70Norm.zeroMul
#print axioms R70Norm.unitMul
#print axioms R70Norm.negSum
#print axioms R70Norm.removeSum
#print axioms R70Norm.exchangeAdd
#print axioms R70Norm.exchangeMul
#print axioms R70Norm.distribute
#print axioms R70Norm.additiveZero
#print axioms R70Norm.negateMul
#print axioms R70Norm.timesNeg
#print axioms R70Norm.negateTwice
#print axioms R70Norm.moveNeg
#print axioms R70Norm.diffEq
#print axioms R70Norm.evalPlus
#print axioms R70Norm.evalNeg
#print axioms R70Norm.evalScale
#print axioms R70Norm.evalTimes
#print axioms R70Norm.evalMap
#print axioms R70Norm.mapSec
#print axioms R70Norm.mapGrow
#print axioms R70Norm.mapProgram
#print axioms R70Norm.transportAt
#print axioms R70Norm.programScale
#print axioms R70Norm.distributeFour
#print axioms R70Norm.cleanSum
#print axioms R70Norm.normTimesY
#print axioms R70Norm.normPlusScalar
#print axioms R70Norm.homogeneousNorm
#print axioms R70Norm.quadraticNormRecurrence
#print axioms R70Norm.splitCoefficients
#print axioms R70Norm.timesRoot
#print axioms R70Norm.pairStep
#print axioms R70Norm.tracePair
#print axioms R70Norm.tiedProduct
#print axioms R70Norm.rootFactor
#print axioms R70Norm.zeroAtRoot
#print axioms R70Norm.transportedZero
#print axioms R70Norm.secLinear
#print axioms R70Degree.highA
#print axioms R70Degree.highM
#print axioms R70Degree.highC
#print axioms R70Degree.nextHead
#print axioms R70Degree.normHead
#print axioms R70Degree.capStep
#print axioms R70Degree.allHeads
#print axioms R70Degree.exactLeadingTerm
#print axioms R70Degree.degreeDoubles
#print axioms R70Degree.dropAtEndpoint
#print axioms R70Norm.compactCorrect
#print axioms R70Norm.mapStep
#print axioms R70Norm.mapCompact
#print axioms R70Norm.stageAt
#print axioms R70Norm.stageZero
#print axioms R70Norm.degreeNegC
#print axioms R70Norm.degreeScaleC
#print axioms R70Norm.plusLeft
#print axioms R70Norm.plusRight
#print axioms R70Norm.degreeTimesC
#print axioms R70Norm.widthAdd
#print axioms R70Norm.widthMul
#print axioms R70Norm.stepBalanced
#print axioms R70Norm.stageBalanced
#print axioms R70Norm.stageWidth
#print axioms R70Motion.dualEq
#print axioms R70Motion.dualAssoc
#print axioms R70Motion.dualZero
#print axioms R70Motion.fixedPlane
#print axioms R70Motion.leftPlane
#print axioms R70Motion.rightPlane
#print axioms R70Motion.planePlus
#print axioms R70Motion.planeNeg
#print axioms R70Motion.planeTimes
#print axioms R70Motion.cancelRight
#print axioms R70Motion.actualPlane
#print axioms R70Motion.fromZero
#print axioms R70Motion.exactDifferential
#print axioms R70Motion.rotateEquation
#print axioms R70Motion.formPlane
#print axioms R70Motion.oneChange
#print axioms R70Motion.fromSec
#print axioms R70Motion.fromProgram
#print axioms R70Motion.resultPlane
#print axioms R70Motion.flipInput
#print axioms R70Motion.reverseDiff
#print axioms R70Motion.onThird
#print axioms R70Motion.thirdDifferential
#print axioms R70Motion.onInverse
#print axioms R70Motion.chordLifts
#print axioms R70Motion.interceptLaw
#print axioms R70Motion.newX
#print axioms R70Motion.fromSlope
#print axioms R70Motion.tangentSecant
#print axioms R70Motion.tangentSemaev
#print axioms R70Motion.doubleLifts
#print axioms R70Motion.actualNormStep
#print axioms R70Motion.armWidth
#print axioms R70Motion.towerStep
#print axioms R70Motion.onSigned
#print axioms R70Motion.signedInput
#print axioms R70Motion.exactRoot
#print axioms R70Motion.highResponse
#print axioms R70Motion.lowResponse
#print axioms R70Motion.targetDerivative
#print axioms R70Motion.extractionIdentity
#print axioms R70Motion.singleRootLabel
#print axioms R70Motion.gcdLabel
#print axioms R70Word.rawScale
#print axioms R70Word.wordSize
#print axioms R70Word.splitUnsigned
#print axioms R70Word.splitSpan
#print axioms R70Word.digitBound
#print axioms R70Word.rawBound
#print axioms R70Word.digitLess
#print axioms R70Word.trimAdd
#print axioms R70Word.rawUnique
#print axioms R70Word.singleDigit
#print axioms R70Word.nodalCode
#print axioms R70Word.combineWords
#print axioms R70Word.uniqueRead
#print axioms R70Word.wordFromGCD
#print axioms R70Tower.glvCurve
#print axioms R70Tower.glvCube
#print axioms R70Tower.glvDouble
#print axioms R70Tower.seeingGLV
#print axioms R70Tower.extraAxis
#print axioms R70Tower.sameOld
#print axioms R70Tower.newLive
#print axioms R70Tower.cubicAxis
#print axioms R70Tower.numerator
#print axioms R70Tower.ordinateOrder
#print axioms R70Tower.ordinateAxis
#print axioms R70Tower.newSeen
#print axioms R70Tower.onePower
#print axioms R70Tower.baseSeen
#print axioms R70Tower.scaledWindow
#print axioms R70Tower.towerFrame
#print axioms R70Mixed.regroup
#print axioms R70Mixed.spread
#print axioms R70Mixed.exchange
#print axioms R70Mixed.scaledZeros
#print axioms R70Mixed.radix
#print axioms R70Mixed.coords
#print axioms R70Mixed.incidenceBound
#print axioms R70Mixed.boxZeros
#print axioms R70Mixed.productCost
#print axioms R70Mixed.subPrefix
#print axioms R70Mixed.readPacked
#print axioms R70Mixed.tensorLeft
#print axioms R70Mixed.tensorRight
#print axioms R70Mixed.weightNext
#print axioms R70Mixed.nextBelow
#print axioms R70Mixed.payLimit
#print axioms R70Mixed.finiteExceptions
#print axioms R70Mixed.peelLeft
#print axioms R70Mixed.exposedLeaves
#print axioms R70Mixed.mixedGrowth
#print axioms R70Mixed.totalExposure
#print axioms R70Mixed.startBelow
#print axioms R70Mixed.mixedAdaptiveRing
#print axioms R70Mixed.heavyLeaves
#print axioms R70Mixed.mixedHeavyBound
#print axioms R70Mixed.independentWindows
#print axioms R70Mixed.asFraction
#print axioms R70Mixed.mixedLeaf
#print axioms R70Mixed.mixedAdaptiveQuotient
#print axioms R70Mixed.twoCells
#print axioms R70Tensor.dotSame
#print axioms R70Tensor.dotNull
#print axioms R70Tensor.dotScale
#print axioms R70Tensor.dotDiff
#print axioms R70Tensor.dotCat
#print axioms R70Tensor.hornerColumns
#print axioms R70Tensor.fromSpan
#print axioms R70Tensor.slotCount
#print axioms R70Tensor.curveBasis
#print axioms R70Tensor.scaledCovers
#print axioms R70Tensor.finiteRows
#print axioms R70Tensor.rankRows
#print axioms R70Tensor.biRank
#print axioms R70Tensor.chooseSample
#print axioms R70Tensor.removeHead
#print axioms R70Tensor.remainderSpan
#print axioms R70Tensor.balance
#print axioms R70Tensor.lawScalar
#print axioms R70Tensor.tensorColumns
#print axioms R70Tensor.tensorCovers
#print axioms R70Tensor.boxColumns
#print axioms R70Tensor.tripleColumns
#print axioms R70Sign.signTimes
#print axioms R70Sign.oddDouble
#print axioms R70Sign.signPower
#print axioms R70Sign.allPatterns
#print axioms R70Sign.powerOrder
#print axioms R70Sign.monomialCharacter
#print axioms R70Sign.evenPowerLosesSign
#print axioms R70Sign.fieldCharacter
#print axioms R70Sign.annihilated
#print axioms R70Sign.rankNeeded
#print axioms R70Sign.chargeBatch
#print axioms R70Sign.exactSerial
#print axioms R70Sign.batchVolume
#print axioms R70Sign.batchedFloor
#print axioms R70DegreeTest.diffSame
#print axioms R70DegreeTest.sub0
#print axioms R70DegreeTest.diffZeroFun
#print axioms R70DegreeTest.diffLive
#print axioms R70DegreeTest.diffAdd
#print axioms R70DegreeTest.diffScale
#print axioms R70DegreeTest.vanishDegree
#print axioms R70DegreeTest.exponentPoly
#print axioms R70DegreeTest.formSame
#print axioms R70DegreeTest.formAdd
#print axioms R70DegreeTest.formScale
#print axioms R70DegreeTest.offZero
#print axioms R70DegreeTest.detectorLive
#print axioms R70DegreeTest.monomialMiss
#print axioms R70DegreeTest.degreeMiss
#print axioms R70DegreeTest.detectorFloor
#print axioms R70DegreeTest.prefixDegree
#print axioms R70DegreeTest.scoreDegree
#print axioms R70DegreeTest.allOff
#print axioms R70DegreeTest.scaleOff
#print axioms R70DegreeTest.scaleDetect
#print axioms R70DegreeTest.scoreDetect
#print axioms R70DegreeTest.sharpRawDegree
#print axioms R70DegreeTest.exponentsTogether
#print axioms R70DegreeTest.monTimes
#print axioms R70DegreeTest.degreeMul
#print axioms R70DegreeTest.constantDegree
#print axioms R70DegreeTest.degreePower
#print axioms R70DegreeTest.characterFloor
#print axioms R70DegreeTest.powerZero
#print axioms R70DegreeTest.rowHit
#print axioms R70DegreeTest.rowMiss
#print axioms R70DegreeTest.combinedEmpty
#print axioms R70DegreeTest.combinedOne
#print axioms R70DegreeTest.additiveSignTest
#print axioms R70Freedom.arbitraryTest
#print axioms R70Freedom.arbitraryFamily
#print axioms R70Fiber.factorAtTwo
#print axioms R70Fiber.baseValue
#print axioms R70Fiber.projectMap
#print axioms R70Fiber.projectRun
#print axioms R70Fiber.exposedResidual
#print axioms R70Fiber.baseStage
#print axioms R70Fiber.residualSwap
#print axioms R70Fiber.thirdLine
#print axioms R70Fiber.reverseLine
#print axioms R70Fiber.xRule
#print axioms R70Fiber.sumRule
#print axioms R70Fiber.splitFiber
#print axioms R70Fiber.fromRoot
#print axioms R70Fiber.switchChord
#print axioms R70Fiber.equalX
#print axioms R70Fiber.signedFromRoot
#print axioms R70Fiber.originH
#print axioms R70Fiber.originG
#print axioms R70Fiber.genuineSum
#print axioms R70Fiber.signedLength
#print axioms R70Fiber.bitLength
#print axioms R70Fiber.recoverFromGCD
#print axioms R70Scalar.doubleZero
#print axioms R70Scalar.plain
#print axioms R70Scalar.normBaseZero
#print axioms R70Scalar.normalZero
#print axioms R70Scalar.secondLive
#print axioms R70Scalar.targetLive
#print axioms R70Scalar.discriminant
#print axioms R70Scalar.complete
#print axioms R70Scalar.numerator
#print axioms R70Scalar.lifted
#print axioms R70Scalar.scalarRootRead
#print axioms R70Filtered.changeGrid
#print axioms R70Filtered.lowerFirst
#print axioms R70Filtered.larger
#print axioms R70Filtered.insertTerm
#print axioms R70Filtered.addUnder
#print axioms R70Filtered.combine
#print axioms R70Filtered.negative
#print axioms R70Filtered.scaleTerm
#print axioms R70Filtered.multiply
#print axioms R70Filtered.separated
#print axioms R70Filtered.leftWeight
#print axioms R70Filtered.rightWeight
#print axioms R70Filtered.eraseOne
#print axioms R70Filtered.eraseSum
#print axioms R70Filtered.eliminate
#print axioms R70Filtered.liftWitness
#print axioms R70Filtered.columnTest
#print axioms R70Filtered.splitBudget
#print axioms R70Filtered.tightCount
#print axioms R70Filtered.rowsPay
#print axioms R70Filtered.gridSplit
#print axioms R70Filtered.maxPrice
#print axioms R70Filtered.toBox
#print axioms R70Filtered.fromLeft
#print axioms R70Filtered.fromRight
#print axioms R70Filtered.sharpProgram
#print axioms R70Filtered.cut
#print axioms R70Filtered.cutRank
#print axioms R70Filtered.graphCut
#print axioms R70Filtered.twoPlain
#print axioms R70BitMix.mixParity
#print axioms R70BitMix.earlier
#print axioms R70BitMix.here
#print axioms R70BitMix.sameParity
#print axioms R70BitMix.extendParity
#print axioms R70BitMix.extendSingle
#print axioms R70BitMix.makeLast
#print axioms R70BitMix.safeRow
#print axioms R70BitMix.restore
#print axioms R70BitMix.oneBitCollision
#print axioms R70BitMix.replay
#print axioms R70BitMix.adaptiveScalarBits
#print axioms R70BitMix.onlyBit
#print axioms R70BitMix.allLive
#print axioms R70BitMix.oneDead
#print axioms R70BitMix.signedCaption
#print axioms R70BitMix.parityPower
#print axioms R70BitMix.actualPower
#print axioms R70BitMix.transcript
#print axioms R70BitMix.fullPowers
#print axioms R70Semaev.symmetricForm
#print axioms R70Semaev.intercept
#print axioms R70Semaev.commonRoot
#print axioms R70Semaev.atInfinity
#print axioms R70Semaev.secondCoefficient
#print axioms R70Semaev.splitDet
#print axioms R70Semaev.chordPair
#print axioms R70Semaev.twoBranches
#print axioms R70Semaev.eitherBranch
#print axioms R70Calc.indexSound
#print axioms R70Calc.mergeSound
#print axioms R70Calc.insertSound
#print axioms R70Calc.joinSound
#print axioms R70Calc.oneProductSound
#print axioms R70Calc.allProductsSound
#print axioms R70Calc.soundExpansion
#print axioms R70Calc.ringEq
#print axioms R70Center.stepNorm
#print axioms R70Center.newColumn
#print axioms R70Center.newConstant
#print axioms R70Center.newTrace
#print axioms R70Center.next
#print axioms R70Center.matchRun
#print axioms R70Center.centeredNorm
#print axioms R70Center.meanSquare
#print axioms R70Center.antiGap
#print axioms R70Center.gapMean
#print axioms R70Center.gapProduct
#print axioms R70Center.clear2
#print axioms R70Center.gapSum
#print axioms R70Center.actualModel
#print axioms R70Center.reciprocalNorm
#print axioms R70CenterJet.curveJet
#print axioms R70CenterJet.meanT
#print axioms R70CenterJet.meanS
#print axioms R70CenterJet.shortS
#print axioms R70CenterJet.shortT
#print axioms R70CenterJet.radT
#print axioms R70CenterJet.fourChange
#print axioms R70CenterJet.radS
#print axioms R70CenterJet.goLeft
#print axioms R70CenterJet.goRight
#print axioms R70CenterJet.differentiate
#print axioms R70CenterJet.wronskianLaw
#print axioms R70CenterJet.dualInv
#print axioms R70CenterJet.gapSquared
#print axioms R70CenterJet.extendOutside
#print axioms R70CenterJet.outsidePower
#print axioms R70CenterJet.finalProduct
#print axioms R70CenterJet.meanScaled
#print axioms R70CenterJet.scaledComputation
#print axioms R70CenterJet.reciprocalJet
