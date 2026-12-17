/- All arithmetic here uses nonnegative indices. A missing phase and an
   unbalanced pair of sides have separate contributions to the defect. -/
namespace CoverBalance72

theorem scaleSum (x y z : Nat) : (x+y)*z=x*z+y*z := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm z x,Nat.mul_comm z y]

theorem productChain (x y z : Nat) : x*y*z=x*(y*z) := by
  induction z with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,ih,Nat.mul_succ y,Nat.mul_add]

theorem switchInner (x y z : Nat) : x*(y*z)=y*(x*z) := by
  rw [← productChain,Nat.mul_comm x y,productChain]

theorem doubleSquare (x : Nat) : (2*x)*(2*x)=4*(x*x) := by
  rw [productChain,switchInner x 2,← productChain 2 2]

theorem offsetSquare (u t : Nat) :
    (u+t)*(u+t)=u*u+2*(u*t)+t*t := by
  rw [scaleSum,Nat.mul_add,Nat.mul_add,Nat.mul_comm t u,Nat.two_mul,
      Nat.add_assoc (u*u) (u*t),Nat.add_assoc (u*u) (u*t+u*t),Nat.add_assoc (u*t)]

theorem defect (x t : Nat) :
    (x+(x+t))*(x+(x+t))=4*(x*(x+t))+t*t := by
  rw [← Nat.add_assoc,← Nat.two_mul,offsetSquare,doubleSquare,productChain 2 x t,
      ← productChain 2 2,Nat.mul_add x x t,Nat.mul_add 4]

theorem exactSlack (x t w h : Nat) (full : w+h=x*(x+t)) :
    (x+(x+t))*(x+(x+t))=4*w+(4*h+t*t) := by
  rw [defect,← full,Nat.mul_add,Nat.add_assoc]

theorem balancedBound (q b : Nat) : 4*(q*b)≤(q+b)*(q+b) := by
  have ordered (u v : Nat) (h : u≤v) : 4*(u*v)≤(u+v)*(u+v) := by
    obtain ⟨t,e⟩:=Nat.le.dest h
    rw [← e,defect]
    exact Nat.le_add_right _ _
  cases Nat.le_total q b with
  | inl h => exact ordered _ _ h
  | inr h => rw [Nat.mul_comm q b,Nat.add_comm q b]; exact ordered _ _ h

theorem unequalStrict {q b : Nat} (ne : q≠b) : 4*(q*b)<(q+b)*(q+b) := by
  have ordered (u v : Nat) (h : u<v) : 4*(u*v)<(u+v)*(u+v) := by
    obtain ⟨t,e⟩:=Nat.le.dest (Nat.le_of_lt h)
    have p : 0<t := by
      cases Nat.eq_zero_or_pos t with
      | inr ok => exact ok
      | inl z => exact False.elim ((Nat.ne_of_lt h) ((congrArg (u+·) z.symm).trans e))
    rw [← e,defect]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos p p)
  cases Nat.lt_trichotomy q b with
  | inl h => exact ordered _ _ h
  | inr h =>
    cases h with
    | inl h => exact False.elim (ne h)
    | inr h => rw [Nat.mul_comm q b,Nat.add_comm q b];exact ordered _ _ h

theorem sharpCover {q b w : Nat} (h : w≤q*b) :
    4*w=(q+b)*(q+b) ↔ w=q*b ∧ q=b := by
  constructor
  · intro e
    constructor
    · cases Nat.lt_or_eq_of_le h with
      | inr same => exact same
      | inl lt =>
        exact False.elim ((Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_left lt (by decide : 0<4)) (balancedBound _ _))) e)
    · cases decEq q b with
      | isTrue eq => exact eq
      | isFalse ne =>
        exact False.elim ((Nat.ne_of_lt (Nat.lt_of_le_of_lt
          (Nat.mul_le_mul_left _ h) (unequalStrict ne))) e)
  · rintro ⟨a,bq⟩
    rw [a,bq,← Nat.two_mul,doubleSquare]

theorem coefficientGap (a c m : Nat) :
    (2*a+4*c)*m=(a+4*c)*m+a*m := by
  rw [Nat.two_mul,Nat.add_right_comm,scaleSum]

end CoverBalance72

namespace CanonicalUnit72
open CoverBalance72

theorem equalTail {a b c : Nat} (eq : a+c=b+c) : a=b := by
  induction c with
  | zero => exact eq
  | succ k ih => exact ih (Nat.succ.inj eq)

theorem nextBand {x n : Nat} (hx : x<n) (q : Nat) :
    x+q*n < (q+1)*n := by
  rw [Nat.succ_mul,Nat.add_comm x]
  exact Nat.add_lt_add_left hx _

theorem disjointBands {x n q t : Nat} (hx : x<n) (h : q<t) (y : Nat) :
    x+q*n<y+t*n :=
  Nat.lt_of_lt_of_le (nextBand hx q)
    (Nat.le_trans (Nat.mul_le_mul_right n h) (Nat.le_add_left _ _))

theorem bandUnique {x y n q t : Nat} (hx : x<n) (hy : y<n)
    (h : x+q*n=y+t*n) : q=t := by
  cases Nat.lt_trichotomy q t with
  | inl lt => exact False.elim (Nat.ne_of_lt (disjointBands hx lt y) h)
  | inr g =>
    cases g with
    | inl eq => exact eq
    | inr gt => exact False.elim (Nat.ne_of_lt (disjointBands hy gt x) h.symm)

theorem residueUnique {x y n q t : Nat} (hx : x<n) (hy : y<n)
    (h : x+q*n=y+t*n) : x=y := by
  have eq:=bandUnique hx hy h
  exact equalTail (h.trans (congrArg (fun u=>y+u*n) eq.symm))

theorem clearInverse {u v n r : Nat} (hu : u*v=r*n+1) (x q : Nat) :
    (u*x+q*n)*v=x+(r*x+q*v)*n := by
  rw [scaleSum,productChain,Nat.mul_comm x v,← productChain,hu,Nat.succ_mul,
      productChain r n,Nat.mul_comm n x,← productChain,
      productChain q n,Nat.mul_comm n v,← productChain,
      scaleSum (r*x),Nat.add_comm (r*x*n),Nat.add_assoc]

theorem inverseLift {u v n r q t x y : Nat} (hu : u*v=r*n+1)
    (h : u*x+q*n=u*y+t*n) :
    x+(r*x+q*v)*n=y+(r*y+t*v)*n :=
  (clearInverse hu x q).symm.trans ((congrArg (·*v) h).trans (clearInverse hu y t))

end CanonicalUnit72

namespace Round72Target

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

end Round72Target

namespace RadicalDegree72
open CoverBalance72 Round72Target

theorem dyadicPositive (k : Nat) : 0<pow2 k := by
  induction k with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih => exact Nat.mul_pos (by decide : 0<2) ih

theorem dyadicJoin (s t : Nat) : pow2 (s+t)=pow2 s*pow2 t := by
  induction s with
  | zero => rw [Nat.zero_add,pow2,Nat.mul_comm 1,Nat.mul_one]
  | succ s ih => rw [Nat.succ_add,pow2,ih,pow2,productChain]

theorem dyadicMonotone {s t : Nat} (h : s≤t) : pow2 s≤pow2 t := by
  obtain ⟨d,e⟩:=Nat.le.dest h
  rw [← e,dyadicJoin]
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
    (Nat.mul_le_mul_left _ (dyadicPositive d))

theorem dyadicStep (k : Nat) : pow2 k<pow2 (k+1) := by
  rw [pow2,Nat.two_mul]
  exact Nat.lt_add_of_pos_right (dyadicPositive _)

theorem dyadicStrict {s t : Nat} (h : s<t) : pow2 s<pow2 t :=
  Nat.lt_of_lt_of_le (dyadicStep s) (dyadicMonotone h)

theorem dyadicReflect {s t : Nat} (h : pow2 s<pow2 t) : s<t := by
  cases Nat.lt_or_ge s t with
  | inl lt => exact lt
  | inr ge => exact False.elim (Nat.not_lt_of_ge (dyadicMonotone ge) h)

theorem endCorrection (a b : Nat) :
    (a+1)*(b+1)+1=((a+1)+(b+1))+a*b := by
  rw [Nat.succ_mul,Nat.mul_succ,Nat.add_assoc (a*b),Nat.add_assoc (a*b),
      Nat.add_comm (a*b),Nat.succ_add,Nat.succ_add a (b+1),Nat.succ_add]

theorem strictCompression {d r : Nat} (hd : 2≤d) (hr : 2≤r) : d+r<d*r+1 := by
  cases d with
  | zero => nomatch hd
  | succ a =>
    cases r with
    | zero => nomatch hr
    | succ b =>
      rw [endCorrection]
      exact Nat.lt_add_of_pos_right
        (Nat.mul_pos (Nat.le_of_succ_le_succ hd) (Nat.le_of_succ_le_succ hr))

theorem boxIdentity (k : Nat) :
    pow2 (4*k)+pow2 (2*k)*pow2 (2*k)=pow2 (4*k+1) := by
  rw [← dyadicJoin,← scaleSum,← Nat.two_mul]
  rfl

theorem boxIff (k : Nat) :
    pow2 (4*k)+pow2 (2*k)*pow2 (2*k)<pow2 (5*k) ↔ 2≤k := by
  rw [boxIdentity,Nat.succ_mul 4]
  exact ⟨fun h=>Nat.lt_of_add_lt_add_left (dyadicReflect h),
    fun h=>dyadicStrict (Nat.add_lt_add_left h _)⟩

end RadicalDegree72

namespace Round72Target
open CoverBalance72 CanonicalUnit72 RadicalDegree72

theorem kingman_rhohalf_improves_rhothird
    (a c m : Nat) (ha : 1 ≤ a) (hm : 1 ≤ m) :
    (a + 4 * c) * m < (2 * a + 4 * c) * m := by
  rw [coefficientGap]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos ha hm)

theorem difference_cover_orbit_lower_bound
    (q b w : Nat) (hcover : w ≤ q * b) :
    4 * w ≤ (q + b) * (q + b) := by
  exact Nat.le_trans (Nat.mul_le_mul_left _ hcover) (balancedBound _ _)

theorem additive_radical_progression_sumset_bound
    (d m : Nat) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    d + pow2 m < d * pow2 m + 1 := by
  exact strictCompression hd (dyadicMonotone hm)

theorem two_dim_box_radical_improves_sqrt_dD
    (k : Nat) (hk : 2 ≤ k) :
    pow2 (4 * k) + pow2 (2 * k) * pow2 (2 * k) < pow2 (5 * k) := by
  exact (boxIff k).mpr hk

theorem coprime_endomorphism_injective_witness
    (u v n q_inv q1 q2 x1 x2 : Nat)
    (hinv : u * v = q_inv * n + 1)
    (hx1 : x1 < n)
    (hx2 : x2 < n)
    (heq : u * x1 + q1 * n = u * x2 + q2 * n) :
    x1 = x2 := by
  exact residueUnique hx1 hx2 (inverseLift hinv heq)

end Round72Target

/- Incidences of indexed pairs with a set of distinct phases.
   Multiplicities are retained even if several slots carry the same label. -/
namespace Incidence72

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n+f n

theorem slab (a n : Nat) : total (fun _=>a) n=n*a := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [total,ih,Nat.succ_mul]

theorem splitTotal (f g : Nat → Nat) (n : Nat) :
    total (fun t=>f t+g t) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih,Nat.add_assoc,Nat.add_left_comm (total g n),← Nat.add_assoc]

theorem scaleTotal (c : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i=>c*f i) n=c*total f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih,Nat.mul_add]

theorem sumBound {f g : Nat → Nat} {n : Nat}
    (h : ∀ i,i<n → f i≤g i) : total f n≤total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi=>h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem sumAgree {f g : Nat → Nat} {n : Nat}
    (h : ∀ i,i<n → f i=g i) : total f n=total g n :=
  Nat.le_antisymm (sumBound fun i hi=>Nat.le_of_eq (h i hi))
    (sumBound fun i hi=>Nat.le_of_eq (h i hi).symm)

theorem strictSite {f g : Nat → Nat} {n k : Nat} (hk : k<n)
    (h : ∀ i,i<n → f i≤g i) (lt : f k<g k) : total f n<total g n := by
  induction n with
  | zero => nomatch hk
  | succ n ih =>
    have rest:=fun i hi=>h i (Nat.lt_succ_of_lt (show i<n from hi))
    have last:=h n (Nat.lt_succ_self n)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl before => exact Nat.add_lt_add_of_lt_of_le (ih before rest) last
    | inr e =>
      exact Nat.add_lt_add_of_le_of_lt (sumBound rest) (e ▸ lt)

theorem tightEverywhere {f g : Nat → Nat} {n : Nat} (h : ∀ i,i<n → f i≤g i)
    (eq : total f n=total g n) {k : Nat} (hk : k<n) : f k=g k := by
  cases Nat.lt_or_eq_of_le (h k hk) with
  | inr same => exact same
  | inl lt => exact False.elim ((Nat.ne_of_lt (strictSite hk h lt)) eq)

theorem entryCost (f : Nat → Nat) {n i : Nat} (hi : i<n) : f i≤total f n := by
  induction n with
  | zero => nomatch hi
  | succ n ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inr e => rw [e,total]; exact Nat.le_add_left _ _
    | inl lt => exact Nat.le_trans (ih lt) (Nat.le_add_right _ _)

theorem totalSwap (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i=>total (f i) n) m=total (fun j=>total (fun i=>f i j) m) n := by
  induction m with
  | zero =>
    change 0=total (fun _=>0) n
    rw [slab,Nat.mul_zero]
  | succ m ih =>
    rw [total,ih,← splitTotal]
    rfl

def cell (a b : Nat) := if a=b then 1 else 0

theorem cellSelf (x : Nat) : cell x x=1 := ite_eq_left rfl

theorem cellOff {x y : Nat} (h : x≠y) : cell x y=0 := ite_eq_right h

theorem noLabel {n x : Nat} (hx : n≤x) : total (fun i=>cell i x) n=0 := by
  rw [← Nat.mul_zero n,← slab]
  exact sumAgree (fun i hi=>cellOff (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hx)))

theorem singleLabel {n x : Nat} (hx : x<n) : total (fun i=>cell i x) n=1 := by
  induction n with
  | zero => nomatch hx
  | succ n ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
    | inr e => rw [e,total,noLabel (Nat.le_refl _),cellSelf]
    | inl lt => rw [total,ih lt,cellOff (Nat.ne_of_gt lt)]

theorem cellCap (x n : Nat) : total (fun i=>cell i x) n≤1 := by
  cases Nat.lt_or_ge x n with
  | inl lt => exact Nat.le_of_eq (singleLabel lt)
  | inr ge => rw [noLabel ge]; exact Nat.zero_le _

abbrev Label := Nat → Nat → Nat
def mult (d : Label) (q b k : Nat) :=
  total (fun i=>total (fun j=>cell k (d i j)) b) q

def Covered (d : Label) (q b w : Nat) :=
  ∀ k,k<w → ∃ i,i<q ∧ ∃ j,j<b ∧ d i j=k

theorem usedPair {d : Label} {q b i j : Nat} (hi : i<q) (hj : j<b) :
    1≤mult d q b (d i j) := by
  have pos : 1≤cell (d i j) (d i j):=Nat.le_of_eq (cellSelf _).symm
  exact Nat.le_trans (Nat.le_trans pos (entryCost (fun t=>cell (d i j) (d i t)) hj))
    (entryCost (fun u=>total (fun t=>cell (d i j) (d u t)) b) hi)

theorem firstCharge {d : Label} {q b w : Nat} (c : Covered d q b w) :
    ∀ k,k<w → 1≤mult d q b k := by
  intro k hk
  obtain ⟨i,hi,j,hj,e⟩:=c k hk
  rw [← e]
  exact usedPair hi hj

theorem countByPair (d : Label) (q b w : Nat) :
    total (mult d q b) w=
    total (fun i=>total (fun j=>total (fun k=>cell k (d i j)) w) b) q := by
  unfold mult
  rw [totalSwap (fun k i=>total (fun j=>cell k (d i j)) b) w q]
  exact sumAgree fun i _=>totalSwap (fun k j=>cell k (d i j)) w b

theorem phaseCap (d : Label) (q b w : Nat) : total (mult d q b) w≤q*b := by
  rw [countByPair,← slab]
  apply sumBound
  intro i _
  have tab : total (fun _=>1) b=b := (slab 1 b).trans (Nat.mul_one _)
  exact Nat.le_trans (sumBound (fun j _=>cellCap (d i j) w)) (Nat.le_of_eq tab)

theorem allInRange {d : Label} {q b w : Nat}
    (h : ∀ i,i<q → ∀ j,j<b → d i j<w) : total (mult d q b) w=q*b := by
  rw [countByPair,← slab]
  apply sumAgree
  intro i hi
  have tab : total (fun _=>1) b=b := (slab 1 b).trans (Nat.mul_one _)
  exact (sumAgree (g:=fun _=>1) (fun j hj=>singleLabel (h i hi j hj))).trans tab

theorem loadCap {d : Label} {q b w : Nat} {demand : Nat → Nat}
    (h : ∀ k,k<w → demand k≤mult d q b k) : total demand w≤q*b :=
  Nat.le_trans (sumBound h) (phaseCap _ _ _ _)

theorem repeatedCover {d : Label} {q b w r : Nat}
    (h : ∀ k,k<w → r≤mult d q b k) : w*r≤q*b := by
  rw [← slab]
  exact loadCap h

theorem differenceCapacity {d : Label} {q b w : Nat} (c : Covered d q b w) :
    w≤q*b := by
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (repeatedCover (firstCharge c))

theorem equalityForcesSingle {d : Label} {q b w : Nat} (c : Covered d q b w)
    (eq : w=q*b) {k : Nat} (hk : k<w) : mult d q b k=1 := by
  have t:=firstCharge c
  have le : total (mult d q b) w≤total (fun _=>1) w := by
    rw [slab,Nat.mul_one]
    exact Nat.le_trans (phaseCap _ _ _ _) (Nat.le_of_eq eq.symm)
  exact (tightEverywhere t (Nat.le_antisymm (sumBound t) le) hk).symm

theorem duplicateLoss {d : Label} {q b w k : Nat} (c : Covered d q b w)
    (hk : k<w) (extra : 2≤mult d q b k) : w<q*b := by
  have lt:=strictSite hk (firstCharge c) extra
  have flat : total (fun _=>1) w=w := (slab _ _).trans (Nat.mul_one _)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq flat.symm) (Nat.lt_of_lt_of_le lt (phaseCap _ _ _ _))

theorem missingRectangle {d : Label} {q b w : Nat}
    (small : q*b<w) (c : Covered d q b w) : False :=
  Nat.not_lt_of_ge (differenceCapacity c) small

theorem sideBudget {d : Label} {q b w budget : Nat} (h : Covered d q b w)
    (limit : b≤budget) : w≤q*budget :=
  Nat.le_trans (differenceCapacity h) (Nat.mul_le_mul_left _ limit)

end Incidence72

/- A selector consisting of the final h residues on a circle.
   Multipliers are specified before the translate is chosen. -/
namespace UnitAdvice72

def Cong (n x y : Nat) := ∃ a b,x+a*n=y+b*n
def UnitAt (n u : Nat) := ∃ v,Cong n (u*v) 1

open CoverBalance72

theorem productBands (a b c d : Nat) : a*b*(c*d)=a*c*(b*d) := by
  rw [productChain,switchInner b c,← productChain]

variable {n x y z u v h k d : Nat}

theorem insideCong (n x : Nat) : Cong n x x := ⟨0,0,rfl⟩

theorem reverseCong (hx : Cong n x y) : Cong n y x := by
  obtain ⟨a,b,e⟩:=hx
  exact ⟨b,a,e.symm⟩

theorem joinCong (p : Cong n x y) (q : Cong n y z) : Cong n x z := by
  obtain ⟨a,b,e⟩:=p
  obtain ⟨c,t,g⟩:=q
  refine ⟨a+c,t+b,?_⟩
  rw [scaleSum,scaleSum,← Nat.add_assoc,← Nat.add_assoc,e,
      Nat.add_right_comm y,g]

theorem shiftCong (p : Cong n x y) (c : Nat) : Cong n (c+x) (c+y) := by
  obtain ⟨a,b,e⟩:=p
  exact ⟨a,b,by rw [Nat.add_assoc,Nat.add_assoc,e]⟩

theorem timesCong (p : Cong n x y) (c : Nat) : Cong n (c*x) (c*y) := by
  obtain ⟨a,b,e⟩:=p
  refine ⟨c*a,c*b,?_⟩
  rw [productChain,productChain,← Nat.mul_add,← Nat.mul_add,e]

theorem combineCong (p : Cong n x y) (q : Cong n u v) :
    Cong n (x*u) (y*v) := by
  have r : Cong n (x*u) (y*u) := by
    rw [Nat.mul_comm x,Nat.mul_comm y]
    exact timesCong p _
  exact joinCong r (timesCong q _)

theorem quotientOne (a : Nat) (eq : u*v=a*n+1) : Cong n (u*v) 1 := by
  refine ⟨0,a,?_⟩
  rw [Nat.zero_mul,Nat.add_zero,eq,Nat.add_comm]

theorem composeUnits (p : UnitAt n u) (q : UnitAt n v) : UnitAt n (u*v) := by
  obtain ⟨a,ha⟩:=p
  obtain ⟨b,hb⟩:=q
  refine ⟨a*b,?_⟩
  rw [productBands]
  exact combineCong ha hb

theorem powerUnit (p : UnitAt n u) (r : Nat) : UnitAt n (u^r) := by
  induction r with
  | zero => exact ⟨1,insideCong _ _⟩
  | succ r ih => rw [Nat.pow_succ]; exact composeUnits ih p

theorem inverseUnit (p : Cong n (d*v) 1) : UnitAt n v :=
  ⟨d,by rw [Nat.mul_comm]; exact p⟩

theorem strideUnit (p : Cong n (d*v) 1) (q : UnitAt n h) :
    UnitAt n (h*v) ∧ Cong n ((h*v)*d) h := by
  refine ⟨composeUnits q (inverseUnit p),?_⟩
  rw [productChain,Nat.mul_comm v d]
  exact joinCong (timesCong p h) (by rw [Nat.mul_one]; exact insideCong _ _)

theorem tileIndex {t : Nat} (ht : t<k*h) :
    ∃ r,r<k ∧ ∃ s,s<h ∧ t=r*h+s := by
  induction k with
  | zero =>
    have zero:=Nat.zero_mul h
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq zero) (Nat.zero_le _)) ht)
  | succ k ih =>
    cases Nat.lt_or_ge t (k*h) with
    | inl lt =>
      obtain ⟨r,l,s,m,e⟩:=ih lt
      exact ⟨r,Nat.lt_succ_of_lt l,s,m,e⟩
    | inr ge =>
      obtain ⟨s,e⟩:=Nat.le.dest ge
      have cap : k*h+s<k*h+h := by rw [e,← Nat.succ_mul]; exact ht
      exact ⟨k,Nat.lt_succ_self _,s,Nat.lt_of_add_lt_add_left cap,e.symm⟩

theorem tileContainment {r s : Nat} (hr : r<k) (hs : s<h) : r*h+s<k*h := by
  have e : r*h+s<(r+1)*h := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hs _
  exact Nat.lt_of_lt_of_le e (Nat.mul_le_mul_right h hr)

theorem tileCriterion (t k h : Nat) :
    t<k*h ↔ ∃ r,r<k ∧ ∃ s,s<h ∧ t=r*h+s := by
  constructor
  · exact tileIndex
  · rintro ⟨r,hr,s,hs,e⟩
    rw [e]
    exact tileContainment hr hs

theorem tileDisjoint {a b s t : Nat} (ab : a<b) (hs : s<h) :
    a*h+s<b*h+t :=
  Nat.lt_of_lt_of_le (tileContainment ab hs) (Nat.le_add_right _ _)

theorem tileUnique {a b s t : Nat} (hs : s<h) (ht : t<h)
    (e : a*h+s=b*h+t) : a=b ∧ s=t := by
  have eq : a=b := by
    cases Nat.lt_trichotomy a b with
    | inl l => exact False.elim ((Nat.ne_of_lt (tileDisjoint l hs)) e)
    | inr r =>
      cases r with
      | inl r => exact r
      | inr g => exact False.elim ((Nat.ne_of_lt (tileDisjoint g ht)) e.symm)
  refine ⟨eq,?_⟩
  have r : b*h+s=b*h+t := (congrArg (fun c=>c*h+s) eq.symm).trans e
  cases Nat.lt_trichotomy s t with
  | inl l => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left l _) r)
  | inr g =>
    cases g with
    | inl g => exact g
    | inr g => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left g _) r.symm)

def FinalBand (n h y : Nat) := y<n ∧ n≤y+h
def Meets (n h k d u z : Nat) :=
  ∃ r,r<k ∧ ∃ y,FinalBand n h y ∧ Cong n (z+u*(r*d)) y
def Universal (n h k d u : Nat) :=
  UnitAt n u ∧ ∀ z,z<n → Meets n h k d u z

theorem toLast (hz : z<n) : ∃ t,z+t+1=n := by
  obtain ⟨t,e⟩:=Nat.le.dest hz
  exact ⟨t,(Nat.succ_add z t).symm.trans e⟩

theorem lastInBand {r s : Nat} (e : z+r+s+1=n) (small : s<h) :
    FinalBand n h (z+r) := by
  rw [← e]
  exact ⟨Nat.lt_succ_of_le (Nat.le_add_right _ _), Nat.add_le_add_left small _⟩

theorem allTranslates {l : Nat} (unit : UnitAt n u) (step : Cong n (u*d) l)
    (short : l≤h) (enough : n≤k*l) : Universal n h k d u := by
  refine ⟨unit,?_⟩
  intro z hz
  obtain ⟨t,e⟩:=toLast hz
  have tlt : t<n := by rw [← e]; exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
  obtain ⟨r,hr,s,hs,f⟩:=tileIndex (Nat.lt_of_lt_of_le tlt enough)
  refine ⟨r,hr,z+r*l, lastInBand (s:=s) ?_ (Nat.lt_of_lt_of_le hs short),?_⟩
  · rw [Nat.add_assoc z,← f,e]
  · rw [switchInner u r d]
    exact shiftCong (timesCong step r) _

theorem singleUnitAdvice (p : Cong n (d*v) 1) (q : UnitAt n h)
    (enough : n≤k*h) : Universal n h k d (h*v) :=
  allTranslates (strideUnit p q).1 (strideUnit p q).2 (Nat.le_refl _) enough

theorem familyAdvice (steps inverses : Nat → Nat) (m : Nat)
    (p : ∀ i,i<m → Cong n (steps i*inverses i) 1) (q : UnitAt n h)
    (enough : n≤k*h) :
    ∃ table : Nat → Nat,∀ i,i<m → Universal n h k (steps i) (table i) :=
  ⟨fun i=>h*inverses i, fun i hi=>singleUnitAdvice (p i hi) q enough⟩

theorem doublingBand {a m : Nat} (small : d≤a+a) (high : a≤2^m*d) :
    ∃ r,r≤m ∧ a≤2^r*d ∧ 2^r*d≤a+a := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _,high,by rw [Nat.pow_zero,Nat.mul_comm 1,Nat.mul_one];exact small⟩
  | succ m ih =>
    cases Nat.lt_or_ge (2^m*d) a with
    | inr ge =>
      obtain ⟨r,hr,t,p⟩:=ih ge
      exact ⟨r,Nat.le_succ_of_le hr,t,p⟩
    | inl lt =>
      refine ⟨m+1,Nat.le_refl _,high,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm (2^m) 2,productChain,Nat.two_mul]
      exact Nat.add_le_add (Nat.le_of_lt lt) (Nat.le_of_lt lt)

theorem dyadicAdvice {a m : Nat} (two : UnitAt n 2) (enough : n≤k*a)
    (width : a+a≤h) (positive : 0<d) (small : d≤a+a) (depth : a≤2^m) :
    ∃ r,r≤m ∧ Universal n h k d (2^r) := by
  have high : a≤2^m*d := by
    apply Nat.le_trans depth
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ positive)
  obtain ⟨r,hr,lo,hi⟩:=doublingBand small high
  exact ⟨r,hr,allTranslates (powerUnit two r) (insideCong _ _)
    (Nat.le_trans hi width) (Nat.le_trans enough (Nat.mul_le_mul_left _ lo))⟩

theorem oddAdmitsTwo (m : Nat) : UnitAt (2*m+1) 2 := by
  refine ⟨m+1,quotientOne 1 ?_⟩
  rw [Nat.mul_succ,Nat.mul_comm 1,Nat.mul_one]

theorem shortTable (m k a e : Nat) (size : 2*m+1≤k*a) (depth : a≤2^e) :
    ∀ d,0<d → d≤2*a → ∃ i,i≤e ∧ Universal (2*m+1) (2*a) k d (2^i) := by
  rw [Nat.two_mul a]
  exact fun _ pos small=>dyadicAdvice (oddAdmitsTwo _) size (Nat.le_refl _) pos small depth

end UnitAdvice72


namespace DifferenceCover72
open Incidence72 CoverBalance72
variable {d : Label} {q b w k : Nat}

theorem fromIncidences (h : Covered d q b w) :
    4*w≤(q+b)*(q+b) :=
  Round72Target.difference_cover_orbit_lower_bound _ _ _ (differenceCapacity h)

theorem sharpIncidence (h : Covered d q b w) (eq : 4*w=(q+b)*(q+b)) :
    q=b ∧ w=q*b ∧ ∀ k,k<w → mult d q b k=1 := by
  obtain ⟨full,same⟩:=(sharpCover (differenceCapacity h)).mp eq
  exact ⟨same,full,fun _ hk=>equalityForcesSingle h full hk⟩

theorem redundantLowerBound (h : Covered d q b w) (hk : k<w)
    (extra : 2≤mult d q b k) : 4*w<(q+b)*(q+b) :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (duplicateLoss h hk extra) (by decide))
    (balancedBound _ _)

theorem repeatedLowerBound {r : Nat} (h : ∀ i,i<w → r≤mult d q b i) :
    4*(w*r)≤(q+b)*(q+b) :=
  Round72Target.difference_cover_orbit_lower_bound _ _ _ (repeatedCover h)

theorem belowSquare {n : Nat} (h : Covered d q b w) (small : q+b<2*n) : w<n*n := by
  have cap : (q+b)*(q+b)<2*n*(2*n) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt small))
      (Nat.mul_lt_mul_of_pos_left small (Nat.lt_of_le_of_lt (Nat.zero_le _) small))
  cases Nat.lt_or_ge w (n*n) with
  | inl lt => exact lt
  | inr ge =>
    have z : 4*(n*n)≤(q+b)*(q+b) := Nat.le_trans (Nat.mul_le_mul_left _ ge) (fromIncidences h)
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (doubleSquare n)) z)) cap)

theorem sideTotal {n : Nat} (h : Covered d q b w) (big : n*n≤w) : 2*n≤q+b := by
  cases Nat.lt_or_ge (q+b) (2*n) with
  | inr g => exact g
  | inl l => exact False.elim (Nat.not_lt_of_ge big (belowSquare h l))

def rectangle (b : Nat) : Label := fun i j=>i*b+j

theorem mixedCover (q b : Nat) : Covered (rectangle b) q b (q*b) := by
  intro k hk
  obtain ⟨i,hi,j,hj,e⟩:=UnitAdvice72.tileIndex hk
  exact ⟨i,hi,j,hj,e.symm⟩

theorem rectangularMultiplicity (q b t : Nat) (ht : t<q*b) :
    mult (rectangle b) q b t=1 :=
  equalityForcesSingle (mixedCover _ _) rfl ht

theorem perfectSquare (k : Nat) :
    Covered (rectangle k) k k (k*k) ∧ 4*(k*k)=(k+k)*(k+k) := by
  refine ⟨mixedCover _ _,?_⟩
  rw [← Nat.two_mul,doubleSquare]

theorem minimalSquare {n : Nat} (h : Covered d q b (n*n)) :
    n+n≤q+b := by rw [← Nat.two_mul];exact sideTotal h (Nat.le_refl _)

theorem truncatedCover (u : w≤q*b) : Covered (rectangle b) q b w :=
  fun _ hx=>mixedCover q b _ (Nat.lt_of_lt_of_le hx u)

theorem labelTransfer {a : Label} (h : Covered d q b w)
    (e : ∀ i,i<q → ∀ j,j<b → a i j=d i j) : Covered a q b w := by
  intro t ht
  obtain ⟨i,hi,j,hj,z⟩:=h t ht
  exact ⟨i,hi,j,hj,(e i hi j hj).trans z⟩

end DifferenceCover72

namespace HarmonicOrbit72
open Incidence72 CoverBalance72

theorem doublePair (x y : Nat) : x*y+x*y≤x*x+y*y := by
  have small (u v : Nat) (h : u≤v) : u*v+u*v≤u*u+v*v := by
    obtain ⟨d,e⟩:=Nat.le.dest h
    rw [← e,offsetSquare,Nat.mul_add,← Nat.two_mul,Nat.mul_add,
        Nat.two_mul (u*u),← Nat.add_assoc (u*u) (u*u+2*(u*d)),← Nat.add_assoc (u*u) (u*u)]
    exact Nat.le_add_right _ _
  cases Nat.le_total x y with
  | inl le => exact small _ _ le
  | inr ge => rw [Nat.mul_comm x y,Nat.add_comm (x*x)];exact small _ _ ge

def sq (f : Nat → Nat) := fun i=>f i*f i

theorem sumProduct (f : Nat → Nat) (a n : Nat) :
    total (fun i=>f i*a) n=total f n*a := by
  rw [Nat.mul_comm (total f n),← scaleTotal]
  exact sumAgree fun i _=>Nat.mul_comm _ _

theorem crossBound (f : Nat → Nat) (a n : Nat) :
    a*total f n+a*total f n≤n*(a*a)+total (sq f) n := by
  rw [← scaleTotal,← slab,← splitTotal,← splitTotal]
  exact sumBound fun i _=>doublePair a (f i)

theorem meanSquare (f : Nat → Nat) (n : Nat) :
    total f n*total f n≤n*total (sq f) n := by
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  rw [Nat.two_mul,Nat.two_mul]
  have step:=sumBound (n:=n) (fun i _=>crossBound f (f i) n)
  calc
    total f n * total f n + total f n * total f n =
        total (fun i=>f i*total f n + f i*total f n) n := by rw [splitTotal,sumProduct]
    _ ≤ total (fun i=>n*(f i*f i)+total (sq f) n) n := step
    _ = n*total (sq f) n+n*total (sq f) n := by rw [splitTotal,scaleTotal,slab]; rfl

def Drift (f : Nat → Nat) (c : Nat) :=
  ∀ i,f i*f i+c*f (i+1)≤c*f i

theorem liftDrift (x : Nat → Nat → Nat) (n q : Nat)
    (h : ∀ i,total (sq (x i)) n+q*total (x (i+1)) n≤q*total (x i) n) :
    Drift (fun i=>total (x i) n) (n*q) := by
  intro i
  rw [productChain,productChain]
  apply Nat.le_trans (Nat.add_le_add_right (meanSquare _ _) _)
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (h i)

variable {f : Nat → Nat} {c : Nat}

theorem driftDecreases (p : 0<c) (d : Drift f c) (t : Nat) : f (t+1)≤f t :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ _) (d t)) p

theorem reciprocalStep {x y m : Nat} (p : 0<c)
    (d : x*x+c*y≤c*x) (prior : m*x≤c) : (m+1)*y≤c := by
  have e : y≤x:=Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ _) d) p
  cases Nat.eq_zero_or_pos x with
  | inl zero =>
    have ey:=Nat.le_antisymm (Nat.le_trans e (Nat.le_of_eq zero)) (Nat.zero_le _)
    rw [ey,Nat.mul_zero]
    exact Nat.zero_le _
  | inr pos =>
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.succ_mul,scaleSum,productChain m,Nat.mul_comm y x,← productChain,
        Nat.add_comm (m*x*y)]
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ e) (Nat.mul_le_mul_right _ prior)) d

theorem reciprocalDecay {a : Nat} (p : 0<c) (d : Drift f c) (init : a*f 0≤c) (t : Nat) :
    (a+t)*f t≤c := by
  induction t with
  | zero => exact init
  | succ t ih => exact reciprocalStep p (d t) ih

theorem positiveTime (p : 0<c) (d : Drift f c) (t : Nat) : t*f t≤c := by
  rw [← Nat.zero_add t]
  have u : 0*f 0≤c:=by rw [Nat.zero_mul]; exact Nat.zero_le _
  have v:=reciprocalDecay p d u t
  have e : f (0+t)=f t:=congrArg f (Nat.zero_add _)
  rw [e]
  exact v

theorem intervalSplit (g : Nat → Nat) (a b : Nat) :
    total g (a+b)=total g a+total (fun i=>g (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,total,ih,Nat.add_assoc]; rfl

theorem intervalOrder {a b : Nat} (h : a≤b) (g : Nat → Nat) :
    total g a≤total g b := by
  obtain ⟨v,e⟩:=Nat.le.dest h
  rw [← e,intervalSplit]
  exact Nat.le_add_right _ _

theorem dyadicCharge (profile : ∀ i,i*f i≤c) {a : Nat} (p : 0<a) :
    total (fun i=>f (a+i)) a≤c := by
  have bound : total (fun i=>a*f (a+i)) a≤total (fun _=>c) a :=
    sumBound fun i _=>Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (profile _)
  apply Nat.le_of_mul_le_mul_left _ p
  rw [← scaleTotal,← slab c]
  exact bound

theorem harmonicUpper (profile : ∀ i,i*f i≤c) (e : Nat) :
    total f (2^e)≤f 0+e*c := by
  induction e with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact Nat.le_of_eq (Nat.zero_add _)
  | succ e ih =>
    rw [Nat.pow_succ,Nat.mul_two,intervalSplit,Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add ih (dyadicCharge profile (Nat.pow_pos (by decide)))

theorem driftUpper (p : 0<c) (d : Drift f c) {n e : Nat} (size : n≤2^e) :
    total f n≤f 0+e*c :=
  Nat.le_trans (intervalOrder size _) (harmonicUpper (positiveTime p d) _)

end HarmonicOrbit72


namespace HarmonicOrbit72
open Incidence72 CoverBalance72

/- Clearing the denominator 2j^3 in the overlap calculation.
   Write j = d + w. The spare term w²+d is nonnegative. -/
theorem overlapIdentity (d w : Nat) :
    2*((d+w)*w)+d*(d+1)=(d+w)*(d+w)+(w*w+d) := by
  rw [offsetSquare,scaleSum d w w,Nat.mul_add,Nat.mul_succ,
    Nat.two_mul (w*w),Nat.add_assoc (2*(d*w)),Nat.add_left_comm (w*w+w*w),
    Nat.add_left_comm (2*(d*w)),Nat.add_assoc (w*w),Nat.add_assoc (d*d+2*(d*w)),Nat.add_assoc (d*d)]
  
theorem nearCylinder {d j w : Nat} (span : d+w=j) :
    j*j≤2*(j*w)+d*(d+1) := by
  rw [← span,overlapIdentity]
  exact Nat.le_add_right _ _

theorem separateTwo {j d a b u : Nat} (positive : 0<j) (second : j≤b)
    (first : a=d+u) (again : a+b=d+u) : False :=
  (Nat.ne_of_lt (Nat.lt_add_of_pos_right (n:=a) (Nat.lt_of_lt_of_le positive second)))
    (first.trans again.symm)

theorem availableSecond {j x a b y u : Nat}
    (start : y<2*j) (width : u<2*j) (second : j≤b)
    (meet : x+a+b=y+u) : x+a<3*j := by
  have lt : x+a+j<3*j+j := by
    apply Nat.lt_of_le_of_lt (Nat.add_le_add_left second _)
    rw [meet,← Nat.succ_mul,show Nat.succ 3=2+2 from rfl,scaleSum]
    exact Nat.add_lt_add start width
  exact Nat.lt_of_add_lt_add_right lt

theorem removeSuffix {x y b : Nat} (h : x+b≤y+b) : x≤y := by
  induction b with
  | zero => exact h
  | succ b ih => exact ih (Nat.le_of_succ_le_succ h)

theorem halfUnion {m j z : Nat} (h : m≤j)
    (firstTwo : 2*(m*j)≤2*z+m*m) : m*j≤2*z := by
  apply removeSuffix (b:=m*j)
  rw [← Nat.two_mul]
  exact Nat.le_trans firstTwo (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

theorem creditSequence (i : Nat) :
    2*total (fun v=>v) (i+1)=i*(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [total,Nat.mul_add,ih,Nat.two_mul,Nat.succ_mul i (i+1+1),Nat.mul_succ i (i+1),
        Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,Nat.add_left_comm 1 i]

theorem mergeCredit {g : Nat → Nat} {n j r : Nat}
    (per : ∀ i,i<r+1 → i*n≤(4*j)*g i) :
    (r*(r+1))*n≤(8*j)*total g (r+1) := by
  have h:=sumBound per
  calc
    r*(r+1)*n = 2*total (fun i=>i*n) (r+1) := by rw [sumProduct,← productChain,creditSequence]
    _ ≤ 2*total (fun i=>(4*j)*g i) (r+1) := Nat.mul_le_mul_left _ h
    _ = (8*j)*total g (r+1) := by rw [scaleTotal,← productChain,← productChain]

theorem excessCredit {x y loss j n : Nat} (account : x*n=y+loss)
    (drain : x*(x+1)*n≤(8*j)*loss) :
    x*x*n+(8*j)*y≤(8*j)*(x*n) := by
  rw [account,Nat.mul_add,Nat.add_comm (8*j*y)]
  exact Nat.add_le_add_right (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))) drain) _

theorem finiteUpper {g : Nat → Nat → Nat} {N j T e : Nat}
    (pN : 0<N) (pj : 0<j) (time : T≤2^e)
    (loss : ∀ i,total (sq (g i)) N+8*j*total (g (i+1)) N≤8*j*total (g i) N) :
    total (fun i=>total (g i) N) T ≤ total (g 0) N+e*(N*(8*j)) :=
  driftUpper (Nat.mul_pos pN (Nat.mul_pos (by decide) pj)) (liftDrift g N _ loss) time

theorem threeSlabs {f visits : Nat → Nat} {N T e c : Nat}
    (p : 0<c) (time : T≤2^e) (drop : Drift f c)
    (width : ∀ t,t<T → visits t≤3*(N+f t)) :
    total visits T≤3*(T*N+(f 0+e*c)) := by
  apply Nat.le_trans (sumBound width)
  rw [scaleTotal,splitTotal,slab]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (driftUpper p drop time) _)

theorem harmonicInterval {f : Nat → Nat} {j a : Nat}
    (profile : ∀ i,j≤(i+1)*f i) (p : 0<a) :
    j≤2*total (fun i=>f (a+i)) a := by
  have h : total (fun _=>j) a≤total (fun i=>(a*2)*f (a+i)) a := by
    apply sumBound
    intro i hi
    apply Nat.le_trans (profile _)
    rw [Nat.mul_two,Nat.add_assoc]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hi _)
  apply Nat.le_of_mul_le_mul_left _ p
  rw [← productChain,← scaleTotal,← slab j]
  exact h

theorem harmonicLower {f : Nat → Nat} {j : Nat}
    (profile : ∀ i,j≤(i+1)*f i) (e : Nat) :
    e*j≤2*total f (2^e) := by
  induction e with
  | zero => rw [Nat.zero_mul];exact Nat.zero_le _
  | succ e ih =>
    rw [Nat.succ_mul,Nat.pow_succ,Nat.mul_two,intervalSplit,Nat.mul_add]
    exact Nat.add_le_add ih (harmonicInterval profile (Nat.pow_pos (by decide)))

theorem clusterProfile {r n visits energy cap : Nat}
    (positive : 0<r) (cs : r*r*n≤visits*energy) (control : energy≤r*cap) :
    r*n≤cap*visits := by
  apply Nat.le_of_mul_le_mul_left _ positive
  rw [← productChain,Nat.mul_comm cap visits,switchInner]
  exact Nat.le_trans cs (Nat.mul_le_mul_left _ control)

theorem rankLower {r n T : Nat} {active energy sites : Nat → Nat}
    (pos : 0<r)
    (pn : 0<n)
    (pairs : ∀ i,r*r*n*n≤active i*energy i)
    (collisions : ∀ i,energy i≤r*((i+1)*12)*n)
    (expose : ∀ i,i<2^T → active i≤sites i) :
    T*(r*n)≤24*total sites (2^T) := by
  have f : ∀ i,r*n≤(i+1)*(12*active i) := by
    intro i
    rw [← productChain]
    apply clusterProfile (energy:=r*((i+1)*12)) pos _ (Nat.le_refl _)
    apply Nat.le_of_mul_le_mul_right _ pn
    rw [productChain (active i)]
    exact Nat.le_trans (pairs i) (Nat.mul_le_mul_left _ (collisions i))
  apply Nat.le_trans (harmonicLower f T)
  rw [scaleTotal,← productChain]
  exact Nat.mul_le_mul_left _ (sumBound expose)

theorem allFresh {j blocks visits : Nat} (starts : 0<j)
    (one : blocks*j≤visits*(2*j)) : blocks≤2*visits := by
  apply Nat.le_of_mul_le_mul_right _ starts
  rw [productChain,switchInner]
  exact one

end HarmonicOrbit72


namespace TerminalSlab72
open Incidence72 HarmonicOrbit72

inductive Hits (f : Nat → Nat) : Nat → Nat → Prop where
  | atSite (x : Nat) : Hits f x x
  | before {x z : Nat} : Hits f (f x) z → Hits f x z

def RangeLaw (f : Nat → Nat) (j : Nat) :=
  ∀ x,x+j≤f x ∧ f x<x+(j+j)
def CoveredSite (f : Nat → Nat) (w L x : Nat) :=
  x<L ∧ ∃ a,a<w ∧ Hits f a x ∧ Hits f x L

variable {f : Nat → Nat} {x y z j L : Nat}

theorem concatenate (h : Hits f x y) (k : Hits f y z) : Hits f x z := by
  induction h with
  | atSite _ => exact k
  | before _ ih => exact .before (ih k)

theorem direct (f : Nat → Nat) (x : Nat) : Hits f x (f x) := .before (.atSite _)

theorem forward (p : RangeLaw f j) (h : Hits f x z) : x≤z := by
  induction h with
  | atSite _ => exact Nat.le_refl _
  | before _ ih => exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (p _).1) ih

theorem peel (h : Hits f x z) (lt : x<z) : Hits f (f x) z := by
  cases h with
  | atSite _ => exact False.elim ((Nat.lt_irrefl _) lt)
  | before h => exact h

theorem lastEligible (p : RangeLaw f j) (h : Hits f x z) (lt : x<z) :
    x+j≤z :=
  Nat.le_trans (p x).1 (forward p (peel h lt))

theorem siteUpper {w : Nat} (p : RangeLaw f j) (h : CoveredSite f w L x) :
    x+j≤L := by
  obtain ⟨lt,_,_,_,r⟩:=h
  exact lastEligible p r lt

def funnel (j L x : Nat) :=
  if x+(j+j)≤L then x+j else if x+j≤L then L else x+j

theorem funnelBounds (pj : 0<j) (L : Nat) : RangeLaw (funnel j L) j := by
  intro x
  have step : x+j<x+(j+j):=Nat.add_lt_add_left (Nat.lt_add_of_pos_right pj) _
  cases Nat.lt_or_ge L (x+(j+j)) with
  | inr long =>
    rw [funnel,ite_eq_left long]
    exact ⟨Nat.le_refl _,step⟩
  | inl short =>
    rw [funnel,ite_eq_right (Nat.not_le_of_lt short)]
    cases Nat.lt_or_ge L (x+j) with
    | inr h => rw [ite_eq_left h];exact ⟨h,short⟩
    | inl h => rw [ite_eq_right (Nat.not_le_of_lt h)];exact ⟨Nat.le_refl _,step⟩

theorem parallelStep (h : x+j+j≤L) : funnel j L x=x+j := by
  rw [funnel,ite_eq_left (show x+(j+j)≤L by rw [← Nat.add_assoc]; exact h)]

theorem terminalStep (h : x+j≤L) (t : L<x+j+j) :
    funnel j L x=L := by
  have short : L<x+(j+j) := by rw [← Nat.add_assoc];exact t
  rw [funnel,ite_eq_right (Nat.not_le_of_lt short),ite_eq_left h]

theorem drain (pj : 0<j) (d : Nat) (fit : x+j≤L) (left : L≤x+d) :
    Hits (funnel j L) x L := by
  induction d generalizing x with
  | zero =>
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans fit left)) (Nat.lt_add_of_pos_right pj))
  | succ d ih =>
    cases Nat.lt_or_ge L (x+j+j) with
    | inl t =>
      apply Hits.before
      rw [terminalStep fit t]
      exact .atSite _
    | inr u =>
      apply Hits.before
      rw [parallelStep u]
      apply ih u
      apply Nat.le_trans left
      rw [Nat.add_assoc,Nat.add_comm j d]
      exact Nat.add_le_add_left (Nat.add_le_add_left pj _) _

theorem allEligible (pj : 0<j) (fit : x+j≤L) : Hits (funnel j L) x L :=
  drain pj L fit (Nat.le_add_left _ _)

theorem reachesLane (s r : Nat) (bound : s+r*j+j≤L) :
    Hits (funnel j L) s (s+r*j) := by
  induction r with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact .atSite _
  | succ r ih =>
    have fit : s+r*j+j+j≤L := by rw [Nat.add_assoc s,← Nat.succ_mul];exact bound
    apply concatenate (ih (Nat.le_trans (Nat.le_add_right _ _) fit))
    rw [Nat.succ_mul,← Nat.add_assoc,← parallelStep fit]
    exact direct _ _

theorem laneOrigin (pj : 0<j) (fit : x+j≤L) :
    ∃ s,s<j ∧ Hits (funnel j L) s x := by
  have small : x<(x+1)*j := by
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ pj)
  obtain ⟨r,_,s,hs,e⟩:=UnitAdvice72.tileIndex small
  refine ⟨s,hs,?_⟩
  rw [e,Nat.mul_comm r j,Nat.add_comm (j*r),Nat.mul_comm j r]
  apply reachesLane
  rw [Nat.add_comm s,← e]
  exact fit

theorem fullSlab {w : Nat} (pj : 0<j) (hw : j≤w) :
    CoveredSite (funnel j L) w L x ↔ x+j≤L := by
  constructor
  · exact siteUpper (funnelBounds pj L)
  · intro e
    obtain ⟨s,hs,t⟩:=laneOrigin pj e
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pj) e,
      s,Nat.lt_of_lt_of_le hs hw,t,allEligible pj e⟩

theorem allStarts {w : Nat} (pj : 0<j) (hw : w+j≤L) :
    ∀ i,i≤w → Hits (funnel j L) i L :=
  fun _ hi=>allEligible pj (Nat.le_trans (Nat.add_le_add_right hi _) hw)

theorem orderIndependent (p q : Nat → Prop) (e : ∀ a,p a ↔ q a) :
    (∃ a,p a ∧ Hits f a x ∧ Hits f x L) ↔ (∃ a,q a ∧ Hits f a x ∧ Hits f x L) := by
  constructor
  · rintro ⟨a,h,t⟩
    exact ⟨a,(e a).mp h,t⟩
  · rintro ⟨a,h,t⟩
    exact ⟨a,(e a).mpr h,t⟩

theorem eligibleIff {t : Nat} (e : t+j=L) : x+j≤L ↔ x<t+1 := by
  rw [← e]
  constructor
  · intro h
    exact Nat.lt_succ_of_le (removeSuffix h)
  · intro h
    exact Nat.add_le_add_right (Nat.le_of_lt_succ h) _

theorem optimalCount {w t : Nat} (pj : 0<j) (hw : j≤w) (e : t+j=L)
    (count : Nat → Nat)
    (on : ∀ i,CoveredSite (funnel j L) w L i → count i=1)
    (off : ∀ i,(CoveredSite (funnel j L) w L i → False) → count i=0) :
    total count L=t+1 := by
  obtain ⟨d,hd⟩:=Nat.le.dest (show t+1≤L by rw [← e];exact Nat.add_le_add_left pj _)
  have lo : total count (t+1)=t+1 :=
    (sumAgree (g:=fun _=>1) (fun i hi=>on i ((fullSlab pj hw).mpr
      ((eligibleIff e).mpr hi)))).trans ((slab 1 _).trans (Nat.mul_one _))
  have tail : total (fun i=>count (t+1+i)) d=0 := by
    apply Eq.trans _ ((slab 0 d).trans (Nat.mul_zero _))
    apply sumAgree
    intro i _
    exact off _ (fun h=>Nat.not_lt_of_ge (Nat.le_add_right (t+1) i)
      ((eligibleIff e).mp ((fullSlab pj hw).mp h)))
  rw [← hd,intervalSplit,lo,tail]

end TerminalSlab72


namespace HybridWindow72
open Incidence72 HarmonicOrbit72 CoverBalance72

variable {P : Type}
structure Plane (P : Type) where
  sum : P → P → P
  zero : P
  opp : P → P
  assoc : ∀ a b c,sum (sum a b) c=sum a (sum b c)
  exchange : ∀ a b,sum a b=sum b a
  neutral : ∀ a,sum a zero=a
  opposite : ∀ a,sum a (opp a)=zero

def Diagonals (c : Nat → Nat → P) := ∀ i j,c (i+1) (j+1)=c i j
def Progresses (C : Plane P) (a : Nat → P) (d : P) :=
  ∀ i,a (i+1)=C.sum (a i) d
def tensor (C : Plane P) (a b : Nat → P) : Nat → Nat → P :=
  fun i j=>C.sum (a i) (b j)

variable {c : Nat → Nat → P} {i j k l : Nat}

theorem compensate (C : Plane P) (x y d : P) :
    C.sum (C.sum x d) (C.sum y (C.opp d))=C.sum x y := by
  rw [C.assoc,C.exchange y,← C.assoc d,C.opposite,C.exchange C.zero,C.neutral]

theorem validWindow (C : Plane P) {a b : Nat → P} {d : P}
    (ha : Progresses C a d) (hb : Progresses C b (C.opp d)) :
    Diagonals (tensor C a b) := by
  intro i j
  rw [tensor,ha,hb,compensate];rfl

theorem diagonalTranslate (p : Diagonals c) (i j s : Nat) :
    c (i+s) (j+s)=c i j := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Nat.add_succ,Nat.add_succ,p _ _,ih]

theorem offsetSound (p : Diagonals c) (e : i+l=k+j) : c i j=c k l := by
  rw [← diagonalTranslate p i j l,e,Nat.add_comm j l,diagonalTranslate p k l j]

theorem negativeArm (p : Diagonals c) (h : i≤j) :
    ∃ t,t≤j ∧ j=i+t ∧ c i j=c 0 t := by
  obtain ⟨t,e⟩:=Nat.le.dest h
  refine ⟨t, Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e),e.symm,?_⟩
  rw [← e,Nat.add_comm i t,← diagonalTranslate p 0 t i,Nat.zero_add]

theorem positiveArm (p : Diagonals c) (h : j<i) :
    ∃ t,t<i ∧ i=j+(t+1) ∧ c i j=c (t+1) 0 := by
  obtain ⟨t,e⟩:=Nat.le.dest h
  have z : j+(t+1)=i := (Nat.succ_add j t).symm.trans e
  refine ⟨t, Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq z),z.symm,?_⟩
  rw [← z,Nat.add_comm j (t+1),← diagonalTranslate p (t+1) 0 j,Nat.zero_add]

def OnEdges (c : Nat → Nat → P) (n : Nat) (x : P) :=
  (∃ t,t≤n ∧ c 0 t=x) ∨ (∃ t,t<n ∧ c (t+1) 0=x)

theorem edgesExactly (p : Diagonals c) (n : Nat) (x : P) :
    OnEdges c n x ↔ ∃ a,a≤n ∧ ∃ b,b≤n ∧ c a b=x := by
  constructor
  · intro h
    cases h with
    | inl h =>
      obtain ⟨t,u,v⟩:=h
      exact ⟨0,Nat.zero_le _,t,u,v⟩
    | inr h =>
      obtain ⟨t,u,v⟩:=h
      exact ⟨t+1,u,0,Nat.zero_le _,v⟩
  · rintro ⟨a,ha,b,hb,e⟩
    cases Nat.lt_or_ge b a with
    | inl lt =>
      obtain ⟨t,u,_,g⟩:=positiveArm p lt
      exact .inr ⟨t,Nat.lt_of_lt_of_le u ha,g.symm.trans e⟩
    | inr ge =>
      obtain ⟨t,u,_,g⟩:=negativeArm p ge
      exact .inl ⟨t,Nat.le_trans u hb,g.symm.trans e⟩

theorem transport (p : Diagonals c) (g : P → Nat) :
    Diagonals (fun i j=>g (c i j)) :=
  fun i j=>congrArg g (p i j)

def grid (n : Nat) (f : Nat → Nat → Nat) := total (fun i=>total (f i) n) n
def plusOffset (t : Nat) := fun i j=>cell i (j+t)
def minusOffset (t : Nat) := fun i j=>cell j (i+t)

theorem prefixMass (m t : Nat) :
    total (fun j=>total (fun i=>cell i (j+t)) (m+t)) m=m := by
  apply Eq.trans _ ((slab 1 m).trans (Nat.mul_one _))
  exact sumAgree (fun _ lt=>singleLabel (Nat.add_lt_add_right lt _))

theorem plusMultiplicity (m t : Nat) : grid (m+t) (plusOffset t)=m := by
  rw [grid,totalSwap]
  unfold plusOffset
  apply Eq.trans (intervalSplit (fun j=>total (fun i=>cell i (j+t)) (m+t)) m t)
  have tail : total (fun a=>total (fun i=>cell i (m+a+t)) (m+t)) t=0 := by
    apply Eq.trans _ ((slab 0 t).trans (Nat.mul_zero _))
    exact sumAgree (fun a _=>noLabel (Nat.add_le_add_right (Nat.le_add_right m a) _))
  rw [prefixMass,tail,Nat.add_zero]

theorem minusMultiplicity (m t : Nat) : grid (m+t) (minusOffset t)=m := by
  apply Eq.trans _ (plusMultiplicity m t)
  exact (totalSwap (plusOffset t) (m+t) (m+t)).symm

theorem diagonalMass (n : Nat) : grid n (plusOffset 0)=n := plusMultiplicity n 0

theorem nextSlice (f : Nat → Nat) (n : Nat) :
    total f (n+1)=f 0+total (fun i=>f (i+1)) n := by
  induction n with
  | zero => exact Nat.zero_add _
  | succ n ih =>
    rw [total,ih,Nat.add_assoc]
    rfl

def boundary (n : Nat) (f : Nat → Nat → Nat) :=
  total (f 0) (n+1)+total (fun i=>f (i+1) 0) n

theorem gridPeel (f : Nat → Nat → Nat) (p : Diagonals f) (n : Nat) :
    grid (n+1) f=boundary n f + grid n f := by
  have tail (i : Nat) : total (f (i+1)) (n+1)=f (i+1) 0+total (f i) n := by
    rw [nextSlice]
    exact congrArg (_+·) (sumAgree fun j _=>p i j)
  unfold grid boundary
  rw [nextSlice (fun i=>total (f i) (n+1)),sumAgree (n:=n) (fun i _=>tail i),
      splitTotal,Nat.add_assoc]

theorem sumEdges (f : Nat → Nat → Nat) (p : Diagonals f) (n : Nat) :
    grid n f=total (fun i=>boundary i f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gridPeel f p,ih,total,Nat.add_comm]

theorem chargeOnce (g : P → Nat) (n : Nat) (h : ∀ z,g z≤1) :
    boundary n (fun i j=>g (c i j))≤(n+1)+n := by
  have bound (f : Nat → P) (m : Nat) : total (fun i=>g (f i)) m≤m :=
    Nat.le_trans (sumBound (g:=fun _=>1) (fun i _=>h (f i)))
      (Nat.le_of_eq ((slab _ _).trans (Nat.mul_one _)))
  exact Nat.add_le_add (bound (c 0) _) (bound (fun i=>c (i+1) 0) _)

theorem edgeWidth (n : Nat) :
    boundary n (fun _ _=>1)=(n+1)+n := by
  rw [boundary,slab,slab,Nat.mul_one,Nat.mul_one]

theorem identicalCellCount (n : Nat) :
    total (fun i=>(i+1)+i) n=n*n := by
  have h:=sumEdges (fun _ _=>1) (fun _ _=>rfl) n
  have g : grid n (fun _ _=>1)=n*n := by
    rw [grid,slab,slab,Nat.mul_one]
  exact (sumAgree (n:=n) (fun i _=>(edgeWidth i).symm)).trans (h.symm.trans g)

theorem excessSquare (n : Nat) : (n+1)*(n+1)=((n+1)+n)+n*n := by
  rw [Nat.succ_mul,Nat.mul_succ,Nat.add_comm (n*n+n),Nat.add_comm (n*n) n,Nat.add_assoc (n+1) n (n*n)]

theorem segmentSavings (s n : Nat) :
    (s*(n+1))*(s*(n+1))=(s*s)*((n+1)+n)+(s*n)*(s*n) := by
  rw [UnitAdvice72.productBands s (n+1),excessSquare,Nat.mul_add,
      UnitAdvice72.productBands s n]

theorem sharedFilter (p : Diagonals c) (g : P → Nat) (n : Nat) :
    grid n (fun i j=>g (c i j))=total (fun i=>boundary i (fun a b=>g (c a b))) n :=
  sumEdges _ (transport p g) n

theorem equalPairSums (C : Plane P) {d : P} (u v w : P)
    (p : v=C.sum u d) (q : w=C.sum v d) :
    C.sum u w=C.sum v v := by
  rw [q,C.exchange v d,← C.assoc,← p]

theorem threeIrregular (C : Plane P) (a : Nat → P) (i : Nat)
    (uneven : C.sum (a i) (a (i+2))≠C.sum (a (i+1)) (a (i+1))) :
    ∀ d,Progresses C a d → False := by
  intro d h
  exact uneven (equalPairSums C _ _ _ (h i) (h (i+1)))

end HybridWindow72


namespace SharpBlock72
open CoverBalance72 Incidence72 HarmonicOrbit72 CanonicalUnit72

def tri (a : Nat) := a*(a+1)
def floorMass (j q s : Nat) := (s+2)*(j+q+1)
def options (q m : Nat) := total (fun i=>q+i+1) m

theorem advanceTri (n : Nat) : tri (n+1)=tri n+2*(n+1) := by
  rw [tri,tri,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1),Nat.two_mul,
      Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,Nat.add_left_comm 1 n]

theorem countSeconds (q m : Nat) :
    tri q+2*options q m=tri (q+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : options q (m+1)=options q m+(q+m+1):=rfl
    rw [e,Nat.mul_add,← Nat.add_assoc,ih]
    exact (advanceTri _).symm

theorem triSpan (q u : Nat) : tri (q+u)=tri q+u*((q+u)+q+1) := by
  have e : q*(q+u+1)=q*(q+1)+u*q := by
    rw [Nat.add_right_comm q u,Nat.mul_add q (q+1),Nat.mul_comm q u]
  have b : u*q+u*(q+u+1)=u*(q+u+q+1) := by
    rw [← Nat.mul_add,← Nat.add_assoc q (q+u),Nat.add_comm q (q+u)]
  rw [tri,tri,scaleSum q u,e,Nat.add_assoc,b]

variable {j d s q t m : Nat}

theorem spanMass (h : q+(s+2)=j) : tri q+floorMass j q s=tri j := by
  rw [← h,floorMass,triSpan]

theorem firstAndSecond (e : d+(t+1)=j) :
    2*(j*(t+1))+tri d=tri j+tri t := by
  have shift : (t+1)*(t+1)+d=(d+(t+1))+tri t := by
    rw [Nat.succ_mul t (t+1),Nat.add_comm _ d, Nat.add_comm (t*(t+1)),← Nat.add_assoc]
    rfl
  rw [← e,show tri d=d*(d+1) from rfl,overlapIdentity,shift,
      show tri (d+(t+1))=(d+(t+1))*(d+(t+1)+1) from rfl,Nat.mul_succ (d+(t+1)) (d+(t+1)),
      Nat.add_assoc _ (d+(t+1)) (tri t)]

theorem candidateGap (span : q+(s+2)=j) (width : d+(t+1)=j)
    (eligible : q+m=d) :
    2*(j*(t+1))+2*options q m=floorMass j q s+tri t := by
  apply equalTail (c:=tri q)
  rw [Nat.add_assoc,Nat.add_comm (2*options q m),countSeconds,eligible,
      firstAndSecond width,Nat.add_comm (floorMass j q s+tri t),
      ← Nat.add_assoc,spanMass span]

theorem candidateMinimum (span : q+(s+2)=j) (width : d+(t+1)=j)
    (eligible : q+m=d) :
    floorMass j q s≤2*(j*(t+1))+2*options q m := by
  rw [candidateGap span width eligible]
  exact Nat.le_add_right _ _

theorem extremalPair (h : q+(s+2)=j) :
    2*(j*1)+2*options q (s+1)=floorMass j q s := by
  have width : (q+(s+1))+1=j:=h
  exact candidateGap h width rfl

theorem coefficientSandwich (span : q+(s+2)=j) :
    (s+2)*j≤floorMass j q s ∧ floorMass j q s≤(s+2)*(2*j) := by
  have bound : q+1≤j := by
    rw [← span]
    exact Nat.add_le_add_left (Nat.zero_lt_succ _) _
  rw [floorMass,Nat.add_assoc,Nat.two_mul]
  exact ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _),
         Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)⟩

theorem firstEnough {w : Nat} (span : q+(s+2)=j) (width : d+w=j)
    (near : d≤q) : floorMass j q s≤2*(j*w) := by
  have bound : s+2≤w := by
    cases Nat.lt_or_ge w (s+2) with
    | inr le => exact le
    | inl lt =>
      have e:=Nat.add_lt_add_of_le_of_lt near lt
      exact False.elim ((Nat.ne_of_lt e) (width.trans span.symm))
  apply Nat.le_trans (coefficientSandwich span).2
  rw [← productChain 2 j w,Nat.mul_comm (2*j) w]
  exact Nat.mul_le_mul_right _ bound

theorem longEnough (span : q+(s+2)=j) : floorMass j q s≤2*(j*j) := by
  apply Nat.le_trans (coefficientSandwich span).2
  rw [← productChain 2 j j,Nat.mul_comm (2*j)]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq span))

theorem fullBlock (span : 0+(s+2)=j) : floorMass j 0 s=j*(j+1) := by
  have eq : s+2=j:=(Nat.zero_add _).symm.trans span
  rw [floorMass,eq,Nat.add_zero]

end SharpBlock72


/- A single dyadic table handles arbitrary directions of sufficiently
   large order. A return at the next scale must have twice the slope. -/
namespace CircleAdvice72
open CoverBalance72 CanonicalUnit72 UnitAdvice72 Incidence72

variable {n a b x y z r s d h u v e B m : Nat}

theorem sameResidue (hx : x<n) (hy : y<n) (p : Cong n x y) : x=y := by
  obtain ⟨_,_,eq⟩:=p
  exact residueUnique hx hy eq

theorem removeTranslate (p : Cong n (a+x) (a+y)) : Cong n x y := by
  obtain ⟨i,j,t⟩:=p
  refine ⟨i,j,?_⟩
  apply equalTail (c:=a)
  rw [Nat.add_comm _ a,Nat.add_comm (y+j*n) a,← Nat.add_assoc,← Nat.add_assoc]
  exact t

theorem suffixCong (p : Cong n x y) (a : Nat) : Cong n (x+a) (y+a) := by
  rw [Nat.add_comm x,Nat.add_comm y]
  exact shiftCong p a

theorem canonicalExists (pn : 0<n) (a : Nat) : ∃ x,x<n ∧ Cong n a x := by
  have ht : a<(a+1)*n :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ pn)
  obtain ⟨i,_,x,hx,t⟩:=tileIndex ht
  exact ⟨x,hx,0,i,by rw [Nat.zero_mul,Nat.add_zero,t,Nat.add_comm]⟩

theorem sameOrApart (pn : 0<n) (x y : Nat) :
    Cong n x y ∨ (Cong n x y → False) := by
  obtain ⟨u,hu,p⟩:=canonicalExists pn x
  obtain ⟨v,hv,q⟩:=canonicalExists pn y
  cases decEq u v with
  | isTrue ok =>
    exact .inl (joinCong p (by rw [ok];exact reverseCong q))
  | isFalse ne =>
    exact .inr fun t=>ne (sameResidue hu hv (joinCong (reverseCong p) (joinCong t q)))

def Unoriented (n x y : Nat) := Cong n x y ∨ Cong n (x+y) 0

theorem unorientedDecision (pn : 0<n) (x y : Nat) :
    Unoriented n x y ∨ (Unoriented n x y → False) := by
  cases sameOrApart pn x y with
  | inl p => exact .inl (.inl p)
  | inr no =>
    cases sameOrApart pn (x+y) 0 with
    | inl p => exact .inl (.inr p)
    | inr other => exact .inr fun t=>Or.elim t no other

theorem scaleUnoriented (p : Unoriented n x y) (s : Nat) :
    Unoriented n (s*x) (s*y) := by
  cases p with
  | inl e => exact .inl (timesCong e s)
  | inr e =>
    right
    rw [← Nat.mul_add]
    exact timesCong e s

theorem commonSource (p : Unoriented n x y) (q : Unoriented n x z) :
    Unoriented n y z := by
  cases p with
  | inl py =>
    cases q with
    | inl qz => exact .inl (joinCong (reverseCong py) qz)
    | inr qz => exact .inr (joinCong (suffixCong (reverseCong py) z) qz)
  | inr py =>
    cases q with
    | inl qz =>
      right
      rw [Nat.add_comm]
      exact joinCong (suffixCong (reverseCong qz) _) py
    | inr qz => exact .inl (removeTranslate (joinCong py (reverseCong qz)))

theorem narrowEquality (span : x+y<n) (p : Unoriented n x y) : x=y := by
  cases p with
  | inl eq =>
    exact sameResidue (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) span)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) span) eq
  | inr zero =>
    have h:=sameResidue span (Nat.lt_of_le_of_lt (Nat.zero_le _) span) zero
    exact Nat.le_antisymm (Nat.le_trans (Nat.le_add_right x y)
        (Nat.le_trans (Nat.le_of_eq h) (Nat.zero_le _)))
      (Nat.le_trans (Nat.le_add_left y x) (Nat.le_trans (Nat.le_of_eq h) (Nat.zero_le _)))

def ShortReturn (n h B d r e : Nat) :=
  0<r ∧ r≤B ∧ e<h ∧ Unoriented n (r*d) e
def Returns (n h B d : Nat) := ∃ r e,ShortReturn n h B d r e
def Spaced (n h B d : Nat) := Returns n h B d → False
def LargeOrder (n B d : Nat) := ∀ r,0<r → r≤B → Cong n (r*d) 0 → False

theorem finiteChoice (f : Nat → Prop) (dec : ∀ i,f i ∨ (f i → False)) (w : Nat) :
    (∃ i,i<w ∧ f i) ∨ (∀ i,i<w → f i → False) := by
  induction w with
  | zero => exact .inr (fun _ h=>nomatch h)
  | succ w ih =>
    cases ih with
    | inl found =>
      obtain ⟨i,lt,p⟩:=found
      exact .inl ⟨i,Nat.lt_succ_of_lt lt,p⟩
    | inr previous =>
      cases dec w with
      | inl yes => exact .inl ⟨w,Nat.lt_succ_self _,yes⟩
      | inr no =>
        right
        intro i hi
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl lt => exact previous i lt
        | inr e => rw [e];exact no

theorem distanceDecision (pn : 0<n) (h x : Nat) :
    (∃ e,e<h ∧ Unoriented n x e) ∨ ((∃ e,e<h ∧ Unoriented n x e) → False) := by
  cases finiteChoice (Unoriented n x) (unorientedDecision pn x) h with
  | inl p => exact .inl p
  | inr g =>
    right
    rintro ⟨e,t,p⟩
    exact g e t p

theorem returnsOrSpaced (pn : 0<n) (h B d : Nat) :
    Returns n h B d ∨ Spaced n h B d := by
  cases finiteChoice (fun i=>∃ z,z<h ∧ Unoriented n ((i+1)*d) z)
    (fun i=>distanceDecision pn h ((i+1)*d)) B with
  | inl t =>
    obtain ⟨i,hi,e,he,v⟩:=t
    exact .inl ⟨i+1,e,Nat.zero_lt_succ _,hi,he,v⟩
  | inr none =>
    right
    rintro ⟨r,e,pos,top,t,g⟩
    cases r with
    | zero => nomatch pos
    | succ i => exact none i top ⟨e,t,g⟩

theorem positiveError (order : LargeOrder n B d) (p : ShortReturn n h B d r e) :
    0<e := by
  cases Nat.eq_zero_or_pos e with
  | inr pos => exact pos
  | inl zero =>
    have a : Unoriented n (r*d) 0:=by rw [← zero];exact p.2.2.2
    exact False.elim (order r p.1 p.2.1 (Or.elim a (fun t=>t) (fun t=>t)))

theorem determinantSpan (fit : 3*B*h≤n) (ps : 0<s) (sr : s≤B)
    (rr : r≤B) (eh : e<h) (vh : v<h) : s*(2*e)+r*v<n := by
  have left : s*(2*e)<B*(2*h) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left eh
      (by decide : 0<2)) ps) (Nat.mul_le_mul_right _ sr)
  have width : B*(2*h)+B*h=3*B*h := by
    rw [switchInner B 2,← productChain 2 B h,← scaleSum,← Nat.succ_mul]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le left (Nat.mul_le_mul rr (Nat.le_of_lt vh)))
    (Nat.le_trans (Nat.le_of_eq width) fit)

theorem doubledSlope (fit : 3*B*h≤n) (p : ShortReturn n h B d r e)
    (q : ShortReturn n h B (2*d) s v) : s*(2*e)=r*v := by
  have span:=determinantSpan fit q.1 q.2.1 p.2.1 p.2.2.1 q.2.2.1
  apply narrowEquality span
  have first : Unoriented n (r*(s*(2*d))) (s*(2*e)) := by
    rw [← productChain s 2 d,← productChain s 2 e,switchInner r]
    exact scaleUnoriented p.2.2.2 _
  exact commonSource first (scaleUnoriented q.2.2.2 _)

theorem cancelScale {a x y : Nat} (pos : 0<a) (p : a*x=a*y) : x=y :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq p) pos)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq p.symm) pos)

theorem telescope {k : Nat} (pos : 0<s)
    (old : s*(2^k*e)=r*v) (next : u*(2*v)=s*y) :
    u*(2^(k+1)*e)=r*y := by
  apply cancelScale pos
  rw [Nat.pow_succ,Nat.mul_comm (2^k),productChain 2 (2^k) e,switchInner s u,
      switchInner s 2,old,switchInner 2 r,switchInner u r,next,switchInner r s]

end CircleAdvice72


namespace CircleAdvice72
open CoverBalance72 UnitAdvice72 Incidence72
variable {n d h B m r e s v i k a b z y x : Nat}

theorem consecutiveChain (fit : 3*B*h≤n) (first : ShortReturn n h B d r e)
    (all : ∀ i,i≤m → Returns n h B (2^i*d)) :
    ∃ s v,ShortReturn n h B (2^m*d) s v ∧ s*(2^m*e)=r*v := by
  induction m with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_comm 1 d,Nat.mul_one,Nat.mul_comm 1 e,Nat.mul_one]
    exact ⟨r,e,first,rfl⟩
  | succ m ih =>
    obtain ⟨s,v,old,t⟩:=ih (fun i hi=>all i (Nat.le_succ_of_le hi))
    obtain ⟨u,w,next⟩:=all (m+1) (Nat.le_refl _)
    have q : ShortReturn n h B (2*(2^m*d)) u w := by
      rw [← productChain,Nat.mul_comm 2 (2^m),← Nat.pow_succ]
      exact next
    exact ⟨u,w,next,telescope old.1 t (doubledSlope fit old q)⟩

theorem escapeContradiction (fit : 3*B*h≤n) (order : LargeOrder n B d)
    (bound : B*h≤2^m) (all : ∀ i,i≤m → Returns n h B (2^i*d)) : False := by
  have initial : Returns n h B d := by
    have eq : d=2^0*d := by rw [Nat.pow_zero,Nat.mul_comm 1,Nat.mul_one]
    rw [eq]
    exact all 0 (Nat.zero_le _)
  obtain ⟨r,e,first⟩:=initial
  obtain ⟨s,v,last,line⟩:=consecutiveChain fit first all
  have large : 2^m≤s*(2^m*e) := by
    have a : 2^m≤2^m*e:=Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ (positiveError order first))
    apply Nat.le_trans a
    rw [Nat.mul_comm s]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ last.1)
  have small : r*v<B*h := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left last.2.2.1 first.1) (Nat.mul_le_mul_right _ first.2.1)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans bound large) (Nat.le_of_eq line)) small

theorem dyadicSpacing (pn : 0<n) (fit : 3*B*h≤n) (order : LargeOrder n B d)
    (bound : B*h≤2^m) : ∃ i,i≤m ∧ Spaced n h B (2^i*d) := by
  have dec (i : Nat) : Spaced n h B (2^i*d) ∨ (Spaced n h B (2^i*d) → False) := by
    cases returnsOrSpaced pn h B (2^i*d) with
    | inl bad => exact .inr (fun good=>good bad)
    | inr ok => exact .inl ok
  cases finiteChoice _ dec (m+1) with
  | inl p =>
    obtain ⟨i,hi,g⟩:=p
    exact ⟨i,Nat.le_of_lt_succ hi,g⟩
  | inr never =>
    apply False.elim
    apply escapeContradiction fit order bound
    intro i hi
    cases returnsOrSpaced pn h B (2^i*d) with
    | inl g => exact g
    | inr no => exact False.elim (never i (Nat.lt_succ_of_le hi) no)

theorem firstShort {X : Nat} (a0 : a<h) (b0 : b<h)
    (p : Cong n (a+X) b) : ∃ e,e<h ∧ Unoriented n X e := by
  cases Nat.le_total a b with
  | inl hb =>
    obtain ⟨e,v⟩:=Nat.le.dest hb
    refine ⟨e,Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq v)) b0,?_⟩
    left
    apply removeTranslate (a:=a)
    rw [v]
    exact p
  | inr ha =>
    obtain ⟨e,v⟩:=Nat.le.dest ha
    refine ⟨e,Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq v)) a0,?_⟩
    right
    apply removeTranslate (a:=b)
    rw [Nat.add_zero,Nat.add_comm X e,← Nat.add_assoc,v]
    exact p

theorem noDouble {j : Nat} (sp : Spaced n h B d)
    (hi : i<j) (hj : j≤B) (ha : a<h) (hb : b<h)
    (pa : Cong n (z+i*d) a) (pb : Cong n (z+j*d) b) : False := by
  obtain ⟨r,e⟩:=Nat.le.dest (Nat.le_of_lt hi)
  have pos : 0<r := by
    cases Nat.eq_zero_or_pos r with
    | inr p => exact p
    | inl zero => exact False.elim ((Nat.ne_of_lt hi) ((congrArg (i+·) zero.symm).trans e))
  have top : r≤B:=Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_of_eq e) hj)
  have c : Cong n (a+r*d) b := by
    apply joinCong (suffixCong (reverseCong pa) _)
    rw [Nat.add_assoc,← scaleSum,e]
    exact pb
  obtain ⟨v,hv,r0⟩:=firstShort ha hb c
  exact sp ⟨r,v,pos,top,hv,r0⟩

theorem disjoint {j : Nat} (sp : Spaced n h B d) (width : h≤n)
    (hi : i≤B) (hj : j≤B) (ha : a<h) (hb : b<h)
    (pa : Cong n (z+i*d) a) (pb : Cong n (z+j*d) b) :
    i=j ∧ a=b := by
  cases Nat.lt_trichotomy i j with
  | inl lt => exact False.elim (noDouble sp lt hj ha hb pa pb)
  | inr t =>
    cases t with
    | inl eq =>
      have l : Cong n (z+i*d) b := by rw [eq];exact pb
      exact ⟨eq,sameResidue (Nat.lt_of_lt_of_le ha width) (Nat.lt_of_lt_of_le hb width)
        (joinCong (reverseCong pa) l)⟩
    | inr gt => exact False.elim (noDouble sp gt hi hb ha pb pa)

def canon (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if canon n i+1=n then 0 else canon n i+1

theorem canonSpec (pn : 0<n) (i : Nat) : canon n i<n ∧ Cong n (canon n i) i := by
  induction i with
  | zero => exact ⟨pn,insideCong _ _⟩
  | succ i ih =>
    have t:=suffixCong ih.2 1
    cases Nat.lt_or_eq_of_le ih.1 with
    | inl lt =>
      rw [canon,ite_eq_right (Nat.ne_of_lt lt)]
      exact ⟨lt,t⟩
    | inr eq =>
      rw [canon,ite_eq_left eq]
      refine ⟨pn,joinCong ?_ t⟩
      rw [show canon n i+1=n from eq]
      refine ⟨1,0,?_⟩
      rw [Nat.mul_comm 1,Nat.mul_one,Nat.zero_mul,Nat.zero_add,Nat.add_zero]

def shiftLabel (n d i y : Nat) := canon n (y+Nat.pred n*(i*d))

theorem shiftBelow (pn : 0<n) (d i a : Nat) : shiftLabel n d i a<n :=
  (canonSpec pn _).1

theorem shiftCorrect (pn : 0<n) (d i a : Nat) :
    Cong n (shiftLabel n d i a+i*d) a := by
  apply joinCong (suffixCong (canonSpec pn _).2 _)
  rw [Nat.add_assoc,← Nat.succ_mul]
  have s : Nat.succ (Nat.pred n)=n:=by cases n with
    | zero => nomatch pn
    | succ x => rfl
  rw [s,Nat.mul_comm n]
  refine ⟨0,i*d,?_⟩
  rw [Nat.zero_mul,Nat.add_zero]

end CircleAdvice72


namespace CircleAdvice72
open CoverBalance72 UnitAdvice72 Incidence72 HarmonicOrbit72
variable {n h k B d m s z i j a b : Nat}

theorem positiveSite {f : Nat → Nat} {u : Nat} (p : 0<total f u) :
    ∃ t,t<u ∧ 0<f t := by
  induction u with
  | zero => nomatch p
  | succ u ih =>
    cases Nat.eq_zero_or_pos (f u) with
    | inr pos => exact ⟨u,Nat.lt_succ_self _,pos⟩
    | inl eq =>
      have t : 0<total f u := by
        have e : total f (u+1)=total f u:=by rw [total,eq,Nat.add_zero]
        exact Nat.lt_of_lt_of_le p (Nat.le_of_eq e)
      obtain ⟨v,q,hv⟩:=ih t
      exact ⟨v,Nat.lt_succ_of_lt q,hv⟩

theorem positiveCell (p : 0<cell a b) : a=b := by
  cases decEq a b with
  | isTrue e => exact e
  | isFalse h => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq (cellOff h)) p)

theorem slotIff {f : Label} :
    0<mult f k h z ↔ ∃ i,i<k ∧ ∃ y,y<h ∧ z=f i y := by
  constructor
  · intro hit
    obtain ⟨u,hu,active⟩:=positiveSite hit
    obtain ⟨y,hy,yes⟩:=positiveSite active
    exact ⟨u,hu,y,hy,positiveCell yes⟩
  · rintro ⟨u,hu,y,hy,e⟩
    rw [e]
    exact usedPair hu hy

def Separate (f : Label) (k h : Nat) :=
  ∀ i,i<k → ∀ a,a<h → ∀ j,j<k → ∀ b,b<h → f i a=f j b → i=j ∧ a=b

theorem localized {f : Label} (sep : Separate f k h)
    (pi : i<k) (pa : a<h) (pj : j<k) (pb : b<h) :
    cell (f i a) (f j b)=cell j i*cell b a := by
  cases decEq (f i a) (f j b) with
  | isTrue e =>
    obtain ⟨u,v⟩:=sep i pi a pa j pj b pb e
    rw [u,v,cellSelf,cellSelf,cellSelf]
  | isFalse ne =>
    rw [cellOff ne]
    cases decEq j i with
    | isFalse nj => rw [cellOff nj,Nat.zero_mul]
    | isTrue t =>
      have q : b≠a:=fun e=>ne (by rw [e,t])
      rw [cellOff q,Nat.mul_zero]

theorem singleSlot {f : Label} (sep : Separate f k h) (pi : i<k) (pa : a<h) :
    mult f k h (f i a)=1 := by
  have line (j : Nat) (pj : j<k) :
      total (fun b=>cell (f i a) (f j b)) h=cell j i := by
    rw [sumAgree (n:=h) (fun b pb=>localized sep pi pa pj pb),
        scaleTotal,singleLabel pa,Nat.mul_one]
  exact (sumAgree (n:=k) line).trans (singleLabel pi)

theorem atMostOne {f : Label} (sep : Separate f k h) (z : Nat) : mult f k h z≤1 := by
  cases Nat.eq_zero_or_pos (mult f k h z) with
  | inl eq => rw [eq];exact Nat.zero_le _
  | inr p =>
    obtain ⟨i,pi,a,pa,e⟩:=slotIff.mp p
    rw [e,singleSlot sep pi pa]
    exact Nat.le_refl _

theorem distinctShifts (pn : 0<n) (width : h≤n) (p : Spaced n h B d) :
    Separate (shiftLabel n d) (B+1) h := by
  intro i hi a ha j hj b hb eq
  have q : Cong n (shiftLabel n d i a+j*d) b := by
    rw [eq]
    exact shiftCorrect pn d j b
  exact disjoint p width (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj) ha hb
    (shiftCorrect pn d i a) q

def wins (n h k d z : Nat) := if 0<mult (shiftLabel n d) k h z then 1 else 0
def Translates (n h k d z : Nat) :=
  ∃ i,i<k ∧ ∃ y,y<h ∧ Cong n (z+i*d) y

theorem winningLabel (pn : 0<n) (hz : z<n) :
    0<mult (shiftLabel n d) k h z ↔ Translates n h k d z := by
  constructor
  · intro hit
    obtain ⟨u,hu,y,hy,e⟩:=slotIff.mp hit
    exact ⟨u,hu,y,hy,by rw [e];exact shiftCorrect pn _ _ _⟩
  · rintro ⟨u,hu,y,hy,test⟩
    apply slotIff.mpr
    refine ⟨u,hu,y,hy,?_⟩
    apply sameResidue hz (shiftBelow pn _ _ _)
    apply removeTranslate (a:=u*d)
    rw [Nat.add_comm (u*d),Nat.add_comm (u*d)]
    exact joinCong test (reverseCong (shiftCorrect pn _ _ _))

theorem countsExactly (pn : 0<n) (hz : z<n) :
    wins n h k d z=1 ↔ Translates n h k d z := by
  constructor
  · intro one
    apply (winningLabel pn hz).mp
    cases Nat.eq_zero_or_pos (mult (shiftLabel n d) k h z) with
    | inr p => exact p
    | inl eq =>
      have bad : wins n h k d z=0:=by rw [wins,eq,ite_eq_right (Nat.lt_irrefl _)]
      nomatch bad.symm.trans one
  · intro hit
    rw [wins,ite_eq_left ((winningLabel pn hz).mpr hit)]

theorem bitCount (n h k d z : Nat) : wins n h k d z≤1 := by
  cases Nat.eq_zero_or_pos (mult (shiftLabel n d) k h z) with
  | inl zero =>
    rw [wins,zero,ite_eq_right (Nat.lt_irrefl _)]
    exact Nat.zero_le _
  | inr pos => rw [wins,ite_eq_left pos];exact Nat.le_refl _

theorem firstBandCount (pn : 0<n) (width : h≤n) (sp : Spaced n h B d) :
    total (wins n h (B+1) d) n=(B+1)*h := by
  apply Eq.trans _ (allInRange (d:=shiftLabel n d) (fun i _ y _=>shiftBelow pn d i y))
  apply sumAgree
  intro z _
  cases Nat.eq_zero_or_pos (mult (shiftLabel n d) (B+1) h z) with
  | inl eq => rw [wins,eq,ite_eq_right (Nat.lt_irrefl _)]
  | inr pos =>
    rw [wins,ite_eq_left pos]
    exact Nat.le_antisymm pos (atMostOne (distinctShifts pn width sp) z)

theorem longerList (enough : s≤k) (n h d z : Nat) :
    wins n h s d z≤wins n h k d z := by
  cases Nat.eq_zero_or_pos (mult (shiftLabel n d) s h z) with
  | inl eq =>
    rw [wins,eq,ite_eq_right (Nat.lt_irrefl _)]
    exact Nat.zero_le _
  | inr pos =>
    have bigger : 0<mult (shiftLabel n d) k h z:=Nat.lt_of_lt_of_le pos (intervalOrder enough _)
    rw [wins,wins,ite_eq_left pos,ite_eq_left bigger]
    exact Nat.le_refl _

theorem spacedFraction (pn : 0<n) (width : h≤n) (enough : B<k)
    (high : n<3*(B+1)*h) (sp : Spaced n h B d) :
    n<3*total (wins n h k d) n := by
  apply Nat.lt_of_lt_of_le high
  rw [productChain,← firstBandCount pn width sp]
  exact Nat.mul_le_mul_left _ (sumBound fun z _=>longerList enough n h d z)

theorem universalThird (pn : 0<n) (odd : UnitAt n 2) (width : h≤n)
    (low : 3*B*h≤n) (high : n<3*(B+1)*h) (enough : B<k) (depth : B*h≤2^m) :
    ∀ d,LargeOrder n B d →
      ∃ i,i≤m ∧ UnitAt n (2^i) ∧ Spaced n h B (2^i*d) ∧
        total (wins n h (B+1) (2^i*d)) n=(B+1)*h ∧
        n<3*total (wins n h k (2^i*d)) n := by
  intro d order
  obtain ⟨i,hi,sp⟩:=dyadicSpacing pn low order depth
  exact ⟨i,hi,powerUnit odd i,sp,firstBandCount pn width sp,
    spacedFraction pn width enough high sp⟩

end CircleAdvice72


namespace PullbackIndex72
open Round72Target RadicalDegree72 Incidence72 CoverBalance72

def Odd (k : Nat) := 2*k+1
inductive Layer : Nat → Nat → Prop where
  | initial : Layer 0 0
  | reflect {m i j : Nat} (source : Layer m i) (balance : i+j+1=pow2 m) : Layer (m+1) j
  | translate {m i : Nat} (source : Layer m i) : Layer (m+1) (pow2 m+i)

variable {m i j k l d r : Nat}

theorem oddStrict (p : i<j) : Odd i<Odd j :=
  Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left p (by decide : 0<2)) _

theorem oddUnique (e : Odd i=Odd j) : i=j :=
  CircleAdvice72.cancelScale (by decide : 0<2) (Nat.succ.inj e)

theorem reflectedOdd (h : i+j+1=pow2 m) : Odd i+Odd j=pow2 (m+1) := by
  rw [Odd,Odd,pow2,← h,Nat.mul_succ,Nat.mul_add,Nat.add_assoc (2*i) 1,
    Nat.add_left_comm 1,← Nat.add_assoc]

theorem translatedOdd (m i : Nat) : Odd (pow2 m+i)=pow2 (m+1)+Odd i := by
  rw [Odd,Odd,Nat.mul_add,pow2,Nat.add_assoc]

theorem lowBound (h : i+j+1=pow2 m) : j<pow2 m := by
  rw [← h]
  exact Nat.lt_succ_of_le (Nat.le_add_left _ _)

theorem highBound (h : i<pow2 m) : pow2 m+i<pow2 (m+1) := by
  rw [pow2,Nat.two_mul]
  exact Nat.add_lt_add_left h _

theorem stageBelow (m : Nat) : pow2 m≤pow2 (m+1) := Nat.le_of_lt (dyadicStep _)

theorem layerBound (p : Layer m i) : i<pow2 m := by
  induction p with
  | initial => exact Nat.zero_lt_succ _
  | reflect _ balance _ => exact Nat.lt_of_lt_of_le (lowBound balance) (stageBelow _)
  | translate _ ih => exact highBound ih

theorem partner (h : j<pow2 m) : ∃ i,i<pow2 m ∧ i+j+1=pow2 m := by
  obtain ⟨i,e⟩:=Nat.le.dest h
  have p : j+i+1=pow2 m:=(Nat.succ_add _ _).symm.trans e
  exact ⟨i,lowBound p,by rw [Nat.add_comm i,p]⟩

theorem layerComplete (h : i<pow2 m) : Layer m i := by
  induction m generalizing i with
  | zero =>
    have u : i=0:=Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le _)
    rw [u]
    exact .initial
  | succ m ih =>
    cases Nat.lt_or_ge i (pow2 m) with
    | inl lo =>
      obtain ⟨j,hj,balance⟩:=partner lo
      exact .reflect (ih hj) balance
    | inr hi =>
      obtain ⟨j,e⟩:=Nat.le.dest hi
      have small : pow2 m+j<pow2 m+pow2 m := by
        rw [e,← Nat.two_mul]
        exact h
      rw [← e]
      exact .translate (ih (Nat.lt_of_add_lt_add_left small))

theorem exactOddInterval (m i : Nat) : Layer m i ↔ i<pow2 m :=
  ⟨layerBound,layerComplete⟩

theorem factorReturns (p : Layer m i) : Layer (m+1) i :=
  layerComplete (Nat.lt_of_lt_of_le (layerBound p) (stageBelow _))

theorem reflectUnique (p : i+j+1=pow2 m) (q : k+j+1=pow2 m) : i=k :=
  CanonicalUnit72.equalTail (Nat.succ.inj (p.trans q.symm))

theorem branchesSeparate (p : i+j+1=pow2 m) (k : Nat) : j≠pow2 m+k :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (lowBound p) (Nat.le_add_right _ _))

theorem firstNew (m : Nat) : Layer (m+1) (pow2 m) ∧ (Layer m (pow2 m) → False) :=
  ⟨layerComplete (dyadicStep m),fun h=>Nat.lt_irrefl _ (layerBound h)⟩

theorem matchingDegrees (m : Nat) : 2*pow2 m=pow2 (m+1) := rfl

def SumIndex (d r z : Nat) := ∃ i,i≤d ∧ ∃ j,j≤r ∧ i+j=z

theorem sumUpper {z : Nat} (p : SumIndex d r z) : z≤d+r := by
  obtain ⟨a,ha,b,hb,e⟩:=p
  rw [← e]
  exact Nat.add_le_add ha hb

theorem realizeSum {z : Nat} (p : z≤d+r) : SumIndex d r z := by
  cases Nat.le_total z d with
  | inl lo => exact ⟨z,lo,0,Nat.zero_le _,rfl⟩
  | inr hi =>
    obtain ⟨b,e⟩:=Nat.le.dest hi
    have small : b≤r := by
      cases Nat.lt_or_ge r b with
      | inr le => exact le
      | inl gt =>
        have s : d+r<z:=by rw [← e];exact Nat.add_lt_add_left gt _
        exact False.elim (Nat.not_lt_of_ge p s)
    exact ⟨d,Nat.le_refl _,b,small,e⟩

theorem sumIff (d r z : Nat) : SumIndex d r z ↔ z<d+r+1 :=
  ⟨fun p=>Nat.lt_succ_of_le (sumUpper p),fun h=>realizeSum (Nat.le_of_lt_succ h)⟩

def Folded (d m z : Nat) := ∃ i,i≤d ∧ ∃ j,Layer m j ∧ i+j=z

theorem sumRawToFolded {w z : Nat} (depth : w+1=pow2 m) (p : SumIndex d w z) :
    Folded d m z := by
  obtain ⟨a,ha,b,hb,e⟩:=p
  exact ⟨a,ha,b,layerComplete (by rw [← depth];exact Nat.lt_succ_of_le hb),e⟩

theorem foldedInterval {z : Nat} : Folded d m z ↔ z<d+pow2 m := by
  constructor
  · rintro ⟨a,ha,b,hb,e⟩
    rw [← e]
    exact Nat.add_lt_add_of_le_of_lt ha (layerBound hb)
  · intro h
    obtain ⟨w,e⟩:=Nat.le.dest (dyadicPositive m)
    have eq : w+1=pow2 m := (Nat.add_comm _ _).trans e
    apply sumRawToFolded eq
    apply (sumIff _ _ _).mpr
    rw [Nat.add_assoc,eq]
    exact h

theorem lastFolded (d m : Nat) : Folded d m (d+pow2 m) → False :=
  fun h=>Nat.lt_irrefl _ (foldedInterval.mp h)

theorem foldedMass (d m : Nat) (g : Nat → Nat)
    (one : ∀ i,Folded d m i → g i=1) :
    total g (d+pow2 m)=d+pow2 m :=
  (sumAgree (g:=fun _=>1) (fun i h=>one i (foldedInterval.mpr h))).trans
    ((slab _ _).trans (Nat.mul_one _))

theorem savedSlots (d m : Nat) : (d+1)*pow2 m+1=(d+pow2 m)+1+d*(pow2 m-1) := by
  obtain ⟨w,e⟩:=Nat.le.dest (dyadicPositive m)
  have eq : w+1=pow2 m := (Nat.add_comm _ _).trans e
  rw [← eq,endCorrection,Nat.add_right_comm d 1];rfl

theorem collapsedBound {q : Nat} {f : Label} (h : Covered f (d+pow2 m) r q) :
    q≤(d+pow2 m)*r := differenceCapacity h

theorem twoAxisIndex (f : Label) (a b m : Nat) :
    total (mult f a (b+pow2 m)) (a*(b+pow2 m))≤a*(b+pow2 m) :=
  phaseCap _ _ _ _

theorem overlapSlots (a b c : Nat) :
    a*(b+c)+a*(b*c)=a*((b+1)*(c+1)-1) := by
  have p : (b+1)*(c+1)=(b+c+b*c)+1 := by
    rw [Nat.succ_mul,Nat.mul_succ,Nat.add_comm (b*c),Nat.add_assoc b,
        Nat.add_comm (b*c) (c+1),Nat.add_right_comm c 1 (b*c),← Nat.add_assoc b,← Nat.add_assoc]
  rw [p,← Nat.mul_add]
  rfl

end PullbackIndex72


namespace CombinadicWindows72
open Incidence72 CircleAdvice72 UnitAdvice72 CoverBalance72

def Positions (A : Nat → Nat) (k B : Nat) :=
  (∀ i,i<k → A i≤B) ∧ (∀ i,i<k → ∀ j,j<k → A i=A j → i=j)
def label (A : Nat → Nat) (n d i y : Nat) := shiftLabel n d (A i) y
def count (A : Nat → Nat) (n h k d : Nat) := mult (label A n d) k h
def Found (A : Nat → Nat) (n h k d z : Nat) :=
  ∃ i,i<k ∧ ∃ a,a<h ∧ Cong n (z+A i*d) a

variable {A : Nat → Nat} {n d h k B m w z : Nat}

theorem subsetSpacing (pn : 0<n) (width : h≤n) (p : Spaced n h B d)
    (a : Positions A k B) : Separate (label A n d) k h := by
  intro i hi x hx j hj y hy eq
  have root:=distinctShifts pn width p
  obtain ⟨left,right⟩:=root (A i) (Nat.lt_succ_of_le (a.1 i hi)) x hx
    (A j) (Nat.lt_succ_of_le (a.1 j hj)) y hy eq
  exact ⟨a.2 _ hi _ hj left,right⟩

theorem subsetCount (pn : 0<n) (A : Nat → Nat) (d h k : Nat) :
    total (count A n h k d) n=k*h :=
  allInRange (d:=label A n d) (fun i _ a _=>shiftBelow pn d (A i) a)

theorem represented (pn : 0<n) (hz : z<n) :
    0<count A n h k d z ↔ Found A n h k d z := by
  constructor
  · intro hit
    obtain ⟨i,hi,a,ha,e⟩:=slotIff.mp hit
    refine ⟨i,hi,a,ha,?_⟩
    rw [e]
    exact shiftCorrect pn _ _ _
  · rintro ⟨i,hi,a,ha,t⟩
    apply slotIff.mpr
    refine ⟨i,hi,a,ha,?_⟩
    apply sameResidue hz (shiftBelow pn _ _ _)
    apply removeTranslate (a:=A i*d)
    rw [Nat.add_comm (A i*d),Nat.add_comm (A i*d)]
    exact joinCong t (reverseCong (shiftCorrect pn _ _ _))

theorem distinctCount (pn : 0<n) (width : h≤n) (p : Spaced n h B d)
    (a : Positions A k B) (hz : z<n) :
    count A n h k d z≤1 ∧ (count A n h k d z=1 ↔ Found A n h k d z) := by
  have cap:=atMostOne (subsetSpacing pn width p a) z
  refine ⟨cap,?_,?_⟩
  · intro e
    exact (represented pn hz).mp (Nat.le_of_eq e.symm)
  · intro e
    exact Nat.le_antisymm cap ((represented pn hz).mpr e)

theorem commonForAllSubsets (pn : 0<n) (odd : UnitAt n 2) (width : h≤n)
    (fit : 3*B*h≤n) (depth : B*h≤2^m) (order : LargeOrder n B d) :
    ∃ i,i≤m ∧ UnitAt n (2^i) ∧
      ∀ A k,Positions A k B →
        total (count A n h k (2^i*d)) n=k*h ∧
        ∀ z,z<n → count A n h k (2^i*d) z≤1 ∧
          (count A n h k (2^i*d) z=1 ↔ Found A n h k (2^i*d) z) := by
  obtain ⟨i,hi,sp⟩:=dyadicSpacing pn fit order depth
  exact ⟨i,hi,powerUnit odd i,fun F k a=>⟨subsetCount pn _ _ _ _,
    fun _ hz=>distinctCount pn width sp a hz⟩⟩

/- The pair sums from 0,1,2,5 are 1,2,3,5,6,7. Subtracting their
   common initial shift leaves two three-window intervals. -/
def gapIndex (w i : Nat) := if i<3*w then i else i+w

theorem gapStep (w i : Nat) : gapIndex w i<gapIndex w (i+1) := by
  cases Nat.lt_or_ge i (3*w) with
  | inl lt =>
    rw [gapIndex,ite_eq_left lt,gapIndex]
    cases Nat.lt_or_ge (i+1) (3*w) with
    | inl h => rw [ite_eq_left h];exact Nat.lt_succ_self _
    | inr h => rw [ite_eq_right (Nat.not_lt_of_ge h)];exact Nat.le_add_right _ _
  | inr ge =>
    rw [gapIndex,ite_eq_right (Nat.not_lt_of_ge ge),gapIndex,
       ite_eq_right (Nat.not_lt_of_ge (Nat.le_succ_of_le ge))]
    exact Nat.add_lt_add_right (Nat.lt_succ_self _) _

theorem gapIncreasing {i j : Nat} (lt : i<j) (w : Nat) : gapIndex w i<gapIndex w j := by
  obtain ⟨s,t⟩:=Nat.le.dest lt
  rw [← t]
  clear t
  induction s with
  | zero => exact gapStep w i
  | succ s ih =>
    rw [Nat.add_succ]
    exact Nat.lt_trans ih (gapStep _ _)

theorem gapInjective {i j : Nat} (e : gapIndex w i=gapIndex w j) : i=j := by
  cases Nat.lt_trichotomy i j with
  | inl l => exact False.elim (Nat.ne_of_lt (gapIncreasing l _) e)
  | inr g =>
    cases g with
    | inl eq => exact eq
    | inr gt => exact False.elim (Nat.ne_of_lt (gapIncreasing gt _) e.symm)

theorem gapUpper (w i : Nat) : gapIndex w i≤i+w := by
  cases Nat.lt_or_ge i (3*w) with
  | inl lt => rw [gapIndex,ite_eq_left lt]; exact Nat.le_add_right _ _
  | inr ge => rw [gapIndex,ite_eq_right (Nat.not_lt_of_ge ge)];exact Nat.le_refl _

theorem gapPositions (w : Nat) : Positions (gapIndex w) (6*w) (7*w) := by
  constructor
  · intro i hi
    rw [Nat.succ_mul 6]
    exact Nat.le_trans (gapUpper _ _) (Nat.add_le_add_right (Nat.le_of_lt hi) _)
  · exact fun _ _ _ _ e=>gapInjective e

theorem omittedMiddle (w i : Nat) : gapIndex w i<3*w ∨ 4*w≤gapIndex w i := by
  cases Nat.lt_or_ge i (3*w) with
  | inl lt => left;rw [gapIndex,ite_eq_left lt];exact lt
  | inr ge =>
    right
    rw [gapIndex,ite_eq_right (Nat.not_lt_of_ge ge),Nat.succ_mul 3]
    exact Nat.add_le_add_right ge _

theorem twoBlocks {i : Nat} (lo : 4*w≤i) (hi : i<7*w) :
    ∃ j,j<6*w ∧ gapIndex w j=i := by
  have first : 3*w+w≤i := by rw [← Nat.succ_mul];exact lo
  obtain ⟨j,hj⟩:=Nat.le.dest (Nat.le_trans (Nat.le_add_left _ _) first)
  have e : j+w=i:=(Nat.add_comm _ _).trans hj
  have ge : 3*w≤j := HarmonicOrbit72.removeSuffix (by rw [e];exact first)
  refine ⟨j,Nat.lt_of_add_lt_add_right (n:=w) ?_,?_⟩
  · rw [e,← Nat.succ_mul];exact hi
  · rw [gapIndex,ite_eq_right (Nat.not_lt_of_ge ge),e]

theorem sixWindowAdvice (pn : 0<n) (odd : UnitAt n 2) (width : h≤n)
    (fit : 21*w*h≤n) (dense : n≤24*w*h) (depth : 7*w*h≤2^m)
    (order : LargeOrder n (7*w) d) :
    ∃ i,i≤m ∧ UnitAt n (2^i) ∧
     total (count (gapIndex w) n h (6*w) (2^i*d)) n=6*w*h ∧
     n≤4*total (count (gapIndex w) n h (6*w) (2^i*d)) n ∧
     ∀ z,z<n → count (gapIndex w) n h (6*w) (2^i*d) z≤1 ∧
       (count (gapIndex w) n h (6*w) (2^i*d) z=1 ↔ Found (gapIndex w) n h (6*w) (2^i*d) z) := by
  have bound : 3*(7*w)*h≤n:=by rw [← productChain];exact fit
  obtain ⟨i,hi,unit,all⟩:=commonForAllSubsets pn odd width bound depth order
  obtain ⟨mass,exactness⟩:=all _ _ (gapPositions w)
  refine ⟨i,hi,unit,mass,?_,exactness⟩
  rw [mass,← productChain,← productChain]
  exact dense

end CombinadicWindows72


namespace BinaryDifferences72
open Incidence72 CircleAdvice72 HybridWindow72
abbrev Indicators := List Bool
def digit : Bool → Nat
  | true => 1
  | false => 0

inductive Mid : Indicators → Indicators → Indicators → Prop where
  | empty : Mid [] [] []
  | next {a b c : Bool} {x y z : Indicators}
      (eq : digit a+digit c=digit b+digit b) (tail : Mid x y z) :
      Mid (a::x) (b::y) (c::z)

theorem bitRigid {a b c : Bool} (h : digit a+digit c=digit b+digit b) : a=b ∧ b=c := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

theorem midpointRigid {x y z : Indicators} (h : Mid x y z) : x=y ∧ y=z := by
  induction h with
  | empty => exact ⟨rfl,rfl⟩
  | next eq _ ih =>
    obtain ⟨l,r⟩:=bitRigid eq
    rw [l,r,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem midpointSelf (x : Indicators) : Mid x x x := by
  induction x with
  | nil => exact .empty
  | cons a x ih => exact .next rfl ih

theorem rigidIff (x y z : Indicators) : Mid x y z ↔ x=y ∧ y=z := by
  constructor
  · exact midpointRigid
  · rintro ⟨l,r⟩
    rw [l,r]
    exact midpointSelf _

variable {P : Type} {n q : Nat}

def Reflects (C : Plane P) (g : Indicators → P) (family : Nat → Indicators) (n : Nat) :=
  ∀ i j k,i<n → j<n → k<n →
    C.sum (g (family i)) (g (family k)) = C.sum (g (family j)) (g (family j)) →
    Mid (family i) (family j) (family k)

def Rigid (C : Plane P) (f : Nat → P) (n : Nat) :=
  ∀ i j k,i<n → j<n → k<n → C.sum (f i) (f k)=C.sum (f j) (f j) → i=j ∧ j=k

theorem transfer (C : Plane P) (g : Indicators → P) (family : Nat → Indicators)
    (inj : ∀ i j,i<n → j<n → family i=family j → i=j)
    (free : Reflects C g family n) :
    Rigid C (fun i=>g (family i)) n := by
  intro i j k hi hj hk e
  have t:=midpointRigid (free i j k hi hj hk e)
  exact ⟨inj _ _ hi hj t.1,inj _ _ hj hk t.2⟩

theorem noTwoSteps (C : Plane P) (f : Nat → P) (flat : Rigid C f n)
    {i j k : Nat} (hi : i<n) (hj : j<n) (hk : k<n) (ne : i≠j) (d : P)
    (p : f j=C.sum (f i) d) (t : f k=C.sum (f j) d) : False :=
  ne (flat _ _ _ hi hj hk (equalPairSums C _ _ _ p t)).1

theorem sumCancellation (C : Plane P) (a b d : P) (h : C.sum a d=C.sum b d) : a=b := by
  have inverse (x : P) : C.sum (C.sum x d) (C.opp d)=x := by
    rw [C.assoc,C.opposite,C.neutral]
  exact (inverse _).symm.trans ((congrArg (fun y=>C.sum y (C.opp d)) h).trans (inverse _))

structure Pairs (C : Plane P) (f : Nat → P) (d : P) (n q : Nat) where
  left : Nat → Nat
  right : Nat → Nat
  leftBound : ∀ i,i<q → left i<n
  rightBound : ∀ i,i<q → right i<n
  leftUnique : ∀ i j,i<q → j<q → left i=left j → i=j
  distinct : ∀ i,i<q → left i≠right i
  shifted : ∀ i,i<q → f (right i)=C.sum (f (left i)) d

variable {C : Plane P} {f : Nat → P} {d : P} (M : Pairs C f d n q)

theorem rightUnique (inj : ∀ i j,i<n → j<n → f i=f j → i=j)
    (i j : Nat) (hi : i<q) (hj : j<q) (e : M.right i=M.right j) : i=j := by
  apply M.leftUnique i j hi hj
  apply inj _ _ (M.leftBound _ hi) (M.leftBound _ hj)
  apply sumCancellation C _ _ d
  rw [← M.shifted i hi,← M.shifted j hj,e]

theorem edgeApart (flat : Rigid C f n) (i j : Nat) (hi : i<q) (hj : j<q) :
    M.right i≠M.left j := by
  intro h
  apply noTwoSteps C f flat (M.leftBound i hi) (M.rightBound i hi) (M.rightBound j hj)
    (M.distinct i hi) d (M.shifted i hi)
  rw [h]
  exact M.shifted j hj

def paired : Label := fun i j=>if j=0 then M.left i else M.right i

theorem pairRange (i : Nat) (hi : i<q) (a : Nat) : paired M i a<n := by
  cases a with
  | zero => exact M.leftBound i hi
  | succ t => exact M.rightBound i hi

theorem pairSeparated (flat : Rigid C f n)
    (inj : ∀ i j,i<n → j<n → f i=f j → i=j) :
    Separate (paired M) q 2 := by
  intro i hi a ha j hj b hb eq
  have two {u : Nat} (p : u<2) : u=0 ∨ u=1 := by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p) with
    | inl z => exact .inl (Nat.le_antisymm (Nat.le_of_lt_succ z) (Nat.zero_le _))
    | inr one => exact .inr one
  cases two ha with
  | inl a0 =>
    cases two hb with
    | inl b0 =>
      have l : M.left i=M.left j := by
        change paired M i 0=paired M j 0
        exact (congrArg (paired M i) a0.symm).trans (eq.trans (congrArg (paired M j) b0))
      exact ⟨M.leftUnique _ _ hi hj l,a0.trans b0.symm⟩
    | inr b1 =>
      apply False.elim
      apply edgeApart M flat j i hj hi
      change paired M j 1=paired M i 0
      rw [← a0,← b1];exact eq.symm
  | inr a1 =>
    cases two hb with
    | inl b0 =>
      apply False.elim
      apply edgeApart M flat i j hi hj
      change paired M i 1=paired M j 0
      rw [← b0,← a1];exact eq
    | inr b1 =>
      have l : M.right i=M.right j := by
        change paired M i 1=paired M j 1
        exact (congrArg (paired M i) a1.symm).trans (eq.trans (congrArg (paired M j) b1))
      exact ⟨rightUnique M inj i j hi hj l,a1.trans b1.symm⟩

theorem differenceMatching (flat : Rigid C f n)
    (inj : ∀ i j,i<n → j<n → f i=f j → i=j)
    (edges : Pairs C f d n q) : 2*q≤n := by
  have cap : total (mult (paired edges) q 2) n≤total (fun _=>1) n:=
    sumBound (fun i _=>atMostOne (pairSeparated edges flat inj) i)
  have fill : total (mult (paired edges) q 2) n=q*2 :=
    allInRange fun i hi j _=>pairRange edges i hi j
  rw [Nat.mul_comm,← fill]
  exact Nat.le_trans cap (Nat.le_of_eq ((slab 1 _).trans (Nat.mul_one _)))

end BinaryDifferences72

#print axioms CoverBalance72.scaleSum
#print axioms CoverBalance72.productChain
#print axioms CoverBalance72.switchInner
#print axioms CoverBalance72.doubleSquare
#print axioms CoverBalance72.offsetSquare
#print axioms CoverBalance72.defect
#print axioms CoverBalance72.exactSlack
#print axioms CoverBalance72.balancedBound
#print axioms CoverBalance72.unequalStrict
#print axioms CoverBalance72.sharpCover
#print axioms CoverBalance72.coefficientGap
#print axioms CanonicalUnit72.equalTail
#print axioms CanonicalUnit72.nextBand
#print axioms CanonicalUnit72.disjointBands
#print axioms CanonicalUnit72.bandUnique
#print axioms CanonicalUnit72.residueUnique
#print axioms CanonicalUnit72.clearInverse
#print axioms CanonicalUnit72.inverseLift
#print axioms RadicalDegree72.dyadicPositive
#print axioms RadicalDegree72.dyadicJoin
#print axioms RadicalDegree72.dyadicMonotone
#print axioms RadicalDegree72.dyadicStep
#print axioms RadicalDegree72.dyadicStrict
#print axioms RadicalDegree72.dyadicReflect
#print axioms RadicalDegree72.endCorrection
#print axioms RadicalDegree72.strictCompression
#print axioms RadicalDegree72.boxIdentity
#print axioms RadicalDegree72.boxIff
#print axioms Round72Target.kingman_rhohalf_improves_rhothird
#print axioms Round72Target.difference_cover_orbit_lower_bound
#print axioms Round72Target.additive_radical_progression_sumset_bound
#print axioms Round72Target.two_dim_box_radical_improves_sqrt_dD
#print axioms Round72Target.coprime_endomorphism_injective_witness
#print axioms Incidence72.slab
#print axioms Incidence72.splitTotal
#print axioms Incidence72.scaleTotal
#print axioms Incidence72.sumBound
#print axioms Incidence72.sumAgree
#print axioms Incidence72.strictSite
#print axioms Incidence72.tightEverywhere
#print axioms Incidence72.entryCost
#print axioms Incidence72.totalSwap
#print axioms Incidence72.cellSelf
#print axioms Incidence72.cellOff
#print axioms Incidence72.noLabel
#print axioms Incidence72.singleLabel
#print axioms Incidence72.cellCap
#print axioms Incidence72.usedPair
#print axioms Incidence72.firstCharge
#print axioms Incidence72.countByPair
#print axioms Incidence72.phaseCap
#print axioms Incidence72.allInRange
#print axioms Incidence72.loadCap
#print axioms Incidence72.repeatedCover
#print axioms Incidence72.differenceCapacity
#print axioms Incidence72.equalityForcesSingle
#print axioms Incidence72.duplicateLoss
#print axioms Incidence72.missingRectangle
#print axioms Incidence72.sideBudget
#print axioms UnitAdvice72.productBands
#print axioms UnitAdvice72.insideCong
#print axioms UnitAdvice72.reverseCong
#print axioms UnitAdvice72.joinCong
#print axioms UnitAdvice72.shiftCong
#print axioms UnitAdvice72.timesCong
#print axioms UnitAdvice72.combineCong
#print axioms UnitAdvice72.quotientOne
#print axioms UnitAdvice72.composeUnits
#print axioms UnitAdvice72.powerUnit
#print axioms UnitAdvice72.inverseUnit
#print axioms UnitAdvice72.strideUnit
#print axioms UnitAdvice72.tileIndex
#print axioms UnitAdvice72.tileContainment
#print axioms UnitAdvice72.tileCriterion
#print axioms UnitAdvice72.tileDisjoint
#print axioms UnitAdvice72.tileUnique
#print axioms UnitAdvice72.toLast
#print axioms UnitAdvice72.lastInBand
#print axioms UnitAdvice72.allTranslates
#print axioms UnitAdvice72.singleUnitAdvice
#print axioms UnitAdvice72.familyAdvice
#print axioms UnitAdvice72.doublingBand
#print axioms UnitAdvice72.dyadicAdvice
#print axioms UnitAdvice72.oddAdmitsTwo
#print axioms UnitAdvice72.shortTable
#print axioms DifferenceCover72.fromIncidences
#print axioms DifferenceCover72.sharpIncidence
#print axioms DifferenceCover72.redundantLowerBound
#print axioms DifferenceCover72.repeatedLowerBound
#print axioms DifferenceCover72.belowSquare
#print axioms DifferenceCover72.sideTotal
#print axioms DifferenceCover72.mixedCover
#print axioms DifferenceCover72.rectangularMultiplicity
#print axioms DifferenceCover72.perfectSquare
#print axioms DifferenceCover72.minimalSquare
#print axioms DifferenceCover72.truncatedCover
#print axioms DifferenceCover72.labelTransfer
#print axioms HarmonicOrbit72.doublePair
#print axioms HarmonicOrbit72.sumProduct
#print axioms HarmonicOrbit72.crossBound
#print axioms HarmonicOrbit72.meanSquare
#print axioms HarmonicOrbit72.liftDrift
#print axioms HarmonicOrbit72.driftDecreases
#print axioms HarmonicOrbit72.reciprocalStep
#print axioms HarmonicOrbit72.reciprocalDecay
#print axioms HarmonicOrbit72.positiveTime
#print axioms HarmonicOrbit72.intervalSplit
#print axioms HarmonicOrbit72.intervalOrder
#print axioms HarmonicOrbit72.dyadicCharge
#print axioms HarmonicOrbit72.harmonicUpper
#print axioms HarmonicOrbit72.driftUpper
#print axioms HarmonicOrbit72.overlapIdentity
#print axioms HarmonicOrbit72.nearCylinder
#print axioms HarmonicOrbit72.separateTwo
#print axioms HarmonicOrbit72.availableSecond
#print axioms HarmonicOrbit72.removeSuffix
#print axioms HarmonicOrbit72.halfUnion
#print axioms HarmonicOrbit72.creditSequence
#print axioms HarmonicOrbit72.mergeCredit
#print axioms HarmonicOrbit72.excessCredit
#print axioms HarmonicOrbit72.finiteUpper
#print axioms HarmonicOrbit72.threeSlabs
#print axioms HarmonicOrbit72.harmonicInterval
#print axioms HarmonicOrbit72.harmonicLower
#print axioms HarmonicOrbit72.clusterProfile
#print axioms HarmonicOrbit72.rankLower
#print axioms HarmonicOrbit72.allFresh
#print axioms TerminalSlab72.concatenate
#print axioms TerminalSlab72.direct
#print axioms TerminalSlab72.forward
#print axioms TerminalSlab72.peel
#print axioms TerminalSlab72.lastEligible
#print axioms TerminalSlab72.siteUpper
#print axioms TerminalSlab72.funnelBounds
#print axioms TerminalSlab72.parallelStep
#print axioms TerminalSlab72.terminalStep
#print axioms TerminalSlab72.drain
#print axioms TerminalSlab72.allEligible
#print axioms TerminalSlab72.reachesLane
#print axioms TerminalSlab72.laneOrigin
#print axioms TerminalSlab72.fullSlab
#print axioms TerminalSlab72.allStarts
#print axioms TerminalSlab72.orderIndependent
#print axioms TerminalSlab72.eligibleIff
#print axioms TerminalSlab72.optimalCount
#print axioms HybridWindow72.compensate
#print axioms HybridWindow72.validWindow
#print axioms HybridWindow72.diagonalTranslate
#print axioms HybridWindow72.offsetSound
#print axioms HybridWindow72.negativeArm
#print axioms HybridWindow72.positiveArm
#print axioms HybridWindow72.edgesExactly
#print axioms HybridWindow72.transport
#print axioms HybridWindow72.prefixMass
#print axioms HybridWindow72.plusMultiplicity
#print axioms HybridWindow72.minusMultiplicity
#print axioms HybridWindow72.diagonalMass
#print axioms HybridWindow72.nextSlice
#print axioms HybridWindow72.gridPeel
#print axioms HybridWindow72.sumEdges
#print axioms HybridWindow72.chargeOnce
#print axioms HybridWindow72.edgeWidth
#print axioms HybridWindow72.identicalCellCount
#print axioms HybridWindow72.excessSquare
#print axioms HybridWindow72.segmentSavings
#print axioms HybridWindow72.sharedFilter
#print axioms HybridWindow72.equalPairSums
#print axioms HybridWindow72.threeIrregular
#print axioms SharpBlock72.advanceTri
#print axioms SharpBlock72.countSeconds
#print axioms SharpBlock72.triSpan
#print axioms SharpBlock72.spanMass
#print axioms SharpBlock72.firstAndSecond
#print axioms SharpBlock72.candidateGap
#print axioms SharpBlock72.candidateMinimum
#print axioms SharpBlock72.extremalPair
#print axioms SharpBlock72.coefficientSandwich
#print axioms SharpBlock72.firstEnough
#print axioms SharpBlock72.longEnough
#print axioms SharpBlock72.fullBlock
#print axioms CircleAdvice72.sameResidue
#print axioms CircleAdvice72.removeTranslate
#print axioms CircleAdvice72.suffixCong
#print axioms CircleAdvice72.canonicalExists
#print axioms CircleAdvice72.sameOrApart
#print axioms CircleAdvice72.unorientedDecision
#print axioms CircleAdvice72.scaleUnoriented
#print axioms CircleAdvice72.commonSource
#print axioms CircleAdvice72.narrowEquality
#print axioms CircleAdvice72.finiteChoice
#print axioms CircleAdvice72.distanceDecision
#print axioms CircleAdvice72.returnsOrSpaced
#print axioms CircleAdvice72.positiveError
#print axioms CircleAdvice72.determinantSpan
#print axioms CircleAdvice72.doubledSlope
#print axioms CircleAdvice72.cancelScale
#print axioms CircleAdvice72.telescope
#print axioms CircleAdvice72.consecutiveChain
#print axioms CircleAdvice72.escapeContradiction
#print axioms CircleAdvice72.dyadicSpacing
#print axioms CircleAdvice72.firstShort
#print axioms CircleAdvice72.noDouble
#print axioms CircleAdvice72.disjoint
#print axioms CircleAdvice72.canonSpec
#print axioms CircleAdvice72.shiftBelow
#print axioms CircleAdvice72.shiftCorrect
#print axioms CircleAdvice72.positiveSite
#print axioms CircleAdvice72.positiveCell
#print axioms CircleAdvice72.slotIff
#print axioms CircleAdvice72.localized
#print axioms CircleAdvice72.singleSlot
#print axioms CircleAdvice72.atMostOne
#print axioms CircleAdvice72.distinctShifts
#print axioms CircleAdvice72.winningLabel
#print axioms CircleAdvice72.countsExactly
#print axioms CircleAdvice72.bitCount
#print axioms CircleAdvice72.firstBandCount
#print axioms CircleAdvice72.longerList
#print axioms CircleAdvice72.spacedFraction
#print axioms CircleAdvice72.universalThird
#print axioms PullbackIndex72.oddStrict
#print axioms PullbackIndex72.oddUnique
#print axioms PullbackIndex72.reflectedOdd
#print axioms PullbackIndex72.translatedOdd
#print axioms PullbackIndex72.lowBound
#print axioms PullbackIndex72.highBound
#print axioms PullbackIndex72.stageBelow
#print axioms PullbackIndex72.layerBound
#print axioms PullbackIndex72.partner
#print axioms PullbackIndex72.layerComplete
#print axioms PullbackIndex72.exactOddInterval
#print axioms PullbackIndex72.factorReturns
#print axioms PullbackIndex72.reflectUnique
#print axioms PullbackIndex72.branchesSeparate
#print axioms PullbackIndex72.firstNew
#print axioms PullbackIndex72.matchingDegrees
#print axioms PullbackIndex72.sumUpper
#print axioms PullbackIndex72.realizeSum
#print axioms PullbackIndex72.sumIff
#print axioms PullbackIndex72.sumRawToFolded
#print axioms PullbackIndex72.foldedInterval
#print axioms PullbackIndex72.lastFolded
#print axioms PullbackIndex72.foldedMass
#print axioms PullbackIndex72.savedSlots
#print axioms PullbackIndex72.collapsedBound
#print axioms PullbackIndex72.twoAxisIndex
#print axioms PullbackIndex72.overlapSlots
#print axioms CombinadicWindows72.subsetSpacing
#print axioms CombinadicWindows72.subsetCount
#print axioms CombinadicWindows72.represented
#print axioms CombinadicWindows72.distinctCount
#print axioms CombinadicWindows72.commonForAllSubsets
#print axioms CombinadicWindows72.gapStep
#print axioms CombinadicWindows72.gapIncreasing
#print axioms CombinadicWindows72.gapInjective
#print axioms CombinadicWindows72.gapUpper
#print axioms CombinadicWindows72.gapPositions
#print axioms CombinadicWindows72.omittedMiddle
#print axioms CombinadicWindows72.twoBlocks
#print axioms CombinadicWindows72.sixWindowAdvice
#print axioms BinaryDifferences72.bitRigid
#print axioms BinaryDifferences72.midpointRigid
#print axioms BinaryDifferences72.midpointSelf
#print axioms BinaryDifferences72.rigidIff
#print axioms BinaryDifferences72.transfer
#print axioms BinaryDifferences72.noTwoSteps
#print axioms BinaryDifferences72.sumCancellation
#print axioms BinaryDifferences72.rightUnique
#print axioms BinaryDifferences72.edgeApart
#print axioms BinaryDifferences72.pairRange
#print axioms BinaryDifferences72.pairSeparated
#print axioms BinaryDifferences72.differenceMatching
