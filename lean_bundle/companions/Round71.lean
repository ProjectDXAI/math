namespace Round71Target

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem slp_quadratic_norm_exponential_degree_gap (h : Nat) :
    h + 3 < pow2 (h + 2) := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    change (h+3)+1 < 2 * pow2 (h+2)
    rw [Nat.two_mul]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ih 1)
      (Nat.add_le_add_left (Nat.zero_lt_of_lt ih) _)

theorem three_level_eight_arm_voronoi_breaks_34n_and_386n (m : Nat) (hm : 1 ≤ m) :
    3400 * m < 3863 * m ∧
    3863 * m < 4000 * m ∧
    4000 * m < 4057 * m ∧
    4057 * m < 4500 * m := by
  exact ⟨Nat.mul_lt_mul_of_pos_right (by decide) hm,
         Nat.mul_lt_mul_of_pos_right (by decide) hm,
         Nat.mul_lt_mul_of_pos_right (by decide) hm,
         Nat.mul_lt_mul_of_pos_right (by decide) hm⟩

theorem three_level_four_offset_telescoping_cancellation
    (x1 x2 x3 x4 b1a b1b b2 b3 : Nat) :
    ((x1 + b1a) + (x2 + b2)) + ((x3 + b1b) + (x4 + b3)) =
      (x1 + x2 + x3 + x4 + b3) + (b1a + b1b + b2) := by
  have exchange (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
    rw [Nat.add_assoc,Nat.add_left_comm b c,← Nat.add_assoc]
  rw [exchange x1,exchange x3,exchange (x1+x2),Nat.add_assoc (x1+x2) x3 x4,
      exchange b1a b2 b1b b3,← Nat.add_assoc (b1a+b1b),Nat.add_comm _ b3,
      ← Nat.add_assoc]

end Round71Target

/- A tag is a finite mask extended by false beyond its last position. None
   of the disjointness arguments needs a bound on the position type. -/
namespace OctantDepth3_71
set_option maxRecDepth 4096
abbrev Mask := Nat → Bool
def merge (x y : Mask) : Mask := fun i => x i || y i
def Apart (x y : Mask) := ∀ i, x i = true → y i = true → False

variable {a b c d e f g h : Mask}
theorem union_true (a b : Mask) (i : Nat) :
    merge a b i = true ↔ a i = true ∨ b i = true := by
  unfold merge
  cases a i <;> cases b i <;> decide

theorem left_in_union (a b : Mask) {i : Nat} (hi : a i = true) :
    merge a b i = true := (union_true _ _ _).mpr (Or.inl hi)

theorem right_in_union (a b : Mask) {i : Nat} (hi : b i = true) :
    merge a b i = true := (union_true _ _ _).mpr (Or.inr hi)

theorem apart_flip (p : Apart a b) : Apart b a :=
  fun i hb ha => p i ha hb

theorem apart_left (p : Apart (merge a b) c) : Apart a c :=
  fun i ha => p i (left_in_union _ _ ha)

theorem apart_right (p : Apart (merge a b) c) : Apart b c :=
  fun i hb => p i (right_in_union _ _ hb)

theorem apart_join (x : Apart a c) (y : Apart b c) : Apart (merge a b) c := by
  intro i p q
  cases (union_true _ _ _).mp p with
  | inl t => exact x i t q
  | inr t => exact y i t q

theorem apart_union_l : Apart (merge a b) c ↔ Apart a c ∧ Apart b c :=
  ⟨fun p => ⟨apart_left p,apart_right p⟩,fun p => apart_join p.1 p.2⟩

theorem apart_union_r : Apart a (merge b c) ↔ Apart a b ∧ Apart a c :=
  ⟨fun p => ⟨apart_flip (apart_left (apart_flip p)),apart_flip (apart_right (apart_flip p))⟩,
   fun p => apart_flip (apart_join (apart_flip p.1) (apart_flip p.2))⟩

def Rect2 (a b c d : Mask) := (Apart a c ∧ Apart a d) ∧ (Apart b c ∧ Apart b d)
theorem cross_four : Apart (merge a b) (merge c d) ↔ Rect2 a b c d := by
  constructor
  · intro p
    exact ⟨apart_union_r.mp (apart_left p),apart_union_r.mp (apart_right p)⟩
  · intro p
    exact apart_join (apart_union_r.mpr p.1) (apart_union_r.mpr p.2)

def quarter (a b c d : Mask) := merge (merge a b) (merge c d)
def Six (a b c d : Mask) := Apart a b ∧ Apart c d ∧ Rect2 a b c d
def Sixteen (a b c d e f g h : Mask) :=
  (Rect2 a b e f ∧ Rect2 a b g h) ∧ (Rect2 c d e f ∧ Rect2 c d g h)
def TwentyEight (a b c d e f g h : Mask) :=
  Six a b c d ∧ Six e f g h ∧ Sixteen a b c d e f g h

theorem cross_sixteen :
    Apart (quarter a b c d) (quarter e f g h) ↔ Sixteen a b c d e f g h := by
  constructor
  · intro p
    have l := apart_union_r.mp (apart_left p)
    have r := apart_union_r.mp (apart_right p)
    exact ⟨⟨cross_four.mp l.1,cross_four.mp l.2⟩,⟨cross_four.mp r.1,cross_four.mp r.2⟩⟩
  · intro p
    exact apart_join (apart_union_r.mpr ⟨cross_four.mpr p.1.1,cross_four.mpr p.1.2⟩)
      (apart_union_r.mpr ⟨cross_four.mpr p.2.1,cross_four.mpr p.2.2⟩)

inductive Tree where
  | arm (tag : Mask)
  | fork (l r : Tree)

open Tree
def unionOf : Tree → Mask
  | arm x => x
  | fork l r => merge (unionOf l) (unionOf r)
def Local : Tree → Prop
  | arm _ => True
  | fork l r => Local l ∧ Local r ∧ Apart (unionOf l) (unionOf r)
def multiplicity : Tree → Nat → Nat
  | arm x,i => if x i then 1 else 0
  | fork l r,i => multiplicity l i + multiplicity r i
def tests : Tree → Nat
  | arm _ => 0
  | fork l r => tests l + tests r + 1
def arms : Tree → Nat
  | arm _ => 1
  | fork l r => arms l + arms r
def relations : Tree → Nat
  | arm _ => 0
  | fork l r => relations l + relations r + arms l * arms r
def quartet (a b c d : Mask) := fork (fork (arm a) (arm b)) (fork (arm c) (arm d))
def eight (a b c d e f g h : Mask) := fork (quartet a b c d) (quartet e f g h)

theorem quartet_local : Local (quartet a b c d) ↔ Six a b c d :=
  ⟨fun u => ⟨u.1.2.2,u.2.1.2.2,cross_four.mp u.2.2⟩,
   fun u => ⟨⟨True.intro,True.intro,u.1⟩,⟨True.intro,True.intro,u.2.1⟩,cross_four.mpr u.2.2⟩⟩

theorem seven_iff_twenty_eight : Local (eight a b c d e f g h) ↔ TwentyEight a b c d e f g h :=
  ⟨fun p => ⟨quartet_local.mp p.1,quartet_local.mp p.2.1,cross_sixteen.mp p.2.2⟩,
   fun p => ⟨quartet_local.mpr p.1,quartet_local.mpr p.2.1,cross_sixteen.mpr p.2.2⟩⟩

theorem tree_counts (a b c d e f g h : Mask) :
    arms (eight a b c d e f g h) = 8 ∧ tests (eight a b c d e f g h) = 7 ∧
    relations (eight a b c d e f g h) = 28 := ⟨rfl,rfl,rfl⟩

theorem tests_succ (t : Tree) : tests t + 1 = arms t := by
  induction t with
  | arm => rfl
  | fork l r hl hr =>
    change tests l + tests r + 1 + 1 = arms l + arms r
    rw [Nat.add_right_comm (tests l) (tests r) 1,hl,Nat.add_assoc,hr]

theorem count_relations (t : Tree) : relations t + relations t + arms t = arms t * arms t := by
  have distrib (a b c : Nat) : (a+b)*c=a*c+b*c := by
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]
  have twice (x y : Nat) : x+y+(x+y)=x+x+(y+y) := by
    rw [Nat.add_assoc,Nat.add_left_comm y,← Nat.add_assoc]
  have quad (x y z t : Nat) : (x+y)+(z+t)=(x+z)+(y+t) := by
    rw [Nat.add_assoc,Nat.add_left_comm y,← Nat.add_assoc]
  induction t with
  | arm => rfl
  | fork l r hl hr =>
    rw [relations,arms,twice,twice (relations l),Nat.add_right_comm _ (arms l*arms r+_),
      quad _ _ (arms l) (arms r),hl,hr,Nat.mul_add,distrib,distrib,Nat.mul_comm (arms r) (arms l),
      quad (arms l*arms l) (arms r*arms r) (arms l*arms r) (arms l*arms r),Nat.add_comm (arms r*arms r)]

theorem positive_sum {x y : Nat} : 0<x+y ↔ 0<x ∨ 0<y := by
  constructor
  · intro z
    cases x with
    | zero => rw [Nat.zero_add] at z;exact Or.inr z
    | succ x => exact Or.inl (Nat.zero_lt_succ _)
  · intro z
    cases z with
    | inl u => exact Nat.lt_of_lt_of_le u (Nat.le_add_right _ _)
    | inr u => exact Nat.lt_of_lt_of_le u (Nat.le_add_left _ _)

theorem present_iff (t : Tree) (i : Nat) : unionOf t i = true ↔ 0 < multiplicity t i := by
  induction t with
  | arm x =>
    rw [unionOf,multiplicity]
    cases x i <;> decide
  | fork l r hl hr =>
    constructor
    · intro u
      cases (union_true _ _ _).mp u with
      | inl a => exact positive_sum.mpr (Or.inl (hl.mp a))
      | inr a => exact positive_sum.mpr (Or.inr (hr.mp a))
    · intro u
      apply (union_true _ _ _).mpr
      cases positive_sum.mp u with
      | inl a => exact Or.inl (hl.mpr a)
      | inr a => exact Or.inr (hr.mpr a)

theorem empty_iff (t : Tree) (i : Nat) : unionOf t i = false ↔ multiplicity t i = 0 := by
  constructor
  · intro u
    cases Nat.eq_zero_or_pos (multiplicity t i) with
    | inl z => exact z
    | inr p =>
      have q := (present_iff _ _).mpr p
      rw [u] at q
      cases q
  · intro z
    cases h : unionOf t i with
    | false => rfl
    | true =>
      have p := (present_iff _ _).mp h
      rw [z] at p
      nomatch p

theorem local_count {t : Tree} (valid : Local t) (i : Nat) :
    multiplicity t i = if unionOf t i then 1 else 0 := by
  induction t with
  | arm => rfl
  | fork l r hl hr =>
    rw [Local] at valid
    rw [multiplicity,unionOf,merge,hl valid.1,hr valid.2.1]
    cases a : unionOf l i with
    | false => cases unionOf r i <;> rfl
    | true =>
      cases b : unionOf r i with
      | false => rfl
      | true => exact False.elim (valid.2.2 i a b)

theorem count_local {t : Tree} (thin : ∀ i, multiplicity t i ≤ 1) : Local t := by
  induction t with
  | arm => exact True.intro
  | fork l r hl hr =>
    refine ⟨hl (fun i => Nat.le_trans (Nat.le_add_right _ _) (thin i)),
            hr (fun i => Nat.le_trans (Nat.le_add_left _ _) (thin i)),?_⟩
    intro i x y
    have s : 2 ≤ 1 := Nat.le_trans
      (Nat.add_le_add ((present_iff _ _).mp x) ((present_iff _ _).mp y)) (thin i)
    nomatch s

theorem unique_support (t : Tree) : Local t ↔ ∀ i, multiplicity t i ≤ 1 := by
  constructor
  · intro h i
    rw [local_count h]
    cases unionOf t i <;> decide
  · exact count_local

theorem octant_no_reuse :
    TwentyEight a b c d e f g h ↔ ∀ i,multiplicity (eight a b c d e f g h) i ≤ 1 :=
  seven_iff_twenty_eight.symm.trans (unique_support _)

def integral : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => integral n f + f n
def maskSum (n : Nat) (w : Nat → Nat) (x : Mask) :=
  integral n (fun i => if x i then w i else 0)
def treeSum (n : Nat) (w : Nat → Nat) : Tree → Nat
  | arm x => maskSum n w x
  | fork l r => treeSum n w l + treeSum n w r

theorem point_sum {f g : Nat → Nat} {n : Nat} (p : ∀ i,i<n → f i=g i) :
    integral n f = integral n g := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [integral,integral,h (fun i v => p i (Nat.lt_trans v (Nat.lt_succ_self _))),p n (Nat.lt_succ_self _)]

theorem linear_sum (f g : Nat → Nat) (n : Nat) :
    integral n (fun i => f i + g i) = integral n f + integral n g := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [integral,h,integral,integral,Nat.add_assoc,Nat.add_left_comm (integral n g),
        ← Nat.add_assoc]

theorem point_merge (p : Apart a b) (i w : Nat) :
    (if merge a b i then w else 0) = (if a i then w else 0) + (if b i then w else 0) := by
  unfold merge
  cases hi : a i with
  | false =>
    cases b i with
    | false => rfl
    | true => exact (Nat.zero_add _).symm
  | true =>
    cases hj : b i with
    | false => rfl
    | true => exact False.elim (p i hi hj)

theorem union_sum (p : Apart a b) (w : Nat → Nat) (n : Nat) :
    maskSum n w (merge a b) = maskSum n w a + maskSum n w b := by
  unfold maskSum
  rw [← linear_sum]
  exact point_sum (fun i _ => point_merge p i (w i))

theorem sum_by_leaves {t : Tree} (valid : Local t) (n : Nat) (w : Nat → Nat) :
    treeSum n w t = maskSum n w (unionOf t) := by
  induction t with
  | arm => rfl
  | fork l r ih jl =>
    rw [Local] at valid
    rw [treeSum,unionOf,union_sum valid.2.2,ih valid.1,jl valid.2.1]

theorem octant_reconstruction (ok : TwentyEight a b c d e f g h) (n : Nat) (w : Nat → Nat) :
    treeSum n w (eight a b c d e f g h) =
    maskSum n w (merge (quarter a b c d) (quarter e f g h)) :=
  sum_by_leaves (seven_iff_twenty_eight.mpr ok) _ _
end OctantDepth3_71

namespace CountingTools71
set_option maxRecDepth 4096

theorem peel_le {a b : Nat} (s : Nat) (p : a+s≤b+s) : a≤b := by
  induction s with
  | zero => exact p
  | succ s step => exact step (Nat.le_of_succ_le_succ p)

theorem peel_eq {a b : Nat} (s : Nat) (p : a+s=b+s) : a=b :=
  Nat.le_antisymm (peel_le _ (Nat.le_of_eq p)) (peel_le _ (Nat.le_of_eq p.symm))

theorem prefix_le {a b s : Nat} (p : s+a≤s+b) : a≤b := by
  rw [Nat.add_comm s a,Nat.add_comm s b] at p
  exact peel_le _ p

theorem prefix_eq {a b s : Nat} (p : s+a=s+b) : a=b := by
  rw [Nat.add_comm s a,Nat.add_comm s b] at p
  exact peel_eq _ p

theorem exchange (x y z t : Nat) : x+y+(z+t)=x+z+(y+t) := by
  rw [Nat.add_assoc,Nat.add_left_comm y z,← Nat.add_assoc]

theorem group (a b c : Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a*b)*c+a*b=a*(b*c+b)
    rw [ih,Nat.mul_add]

theorem switch (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [← group,Nat.mul_comm a b,group]

theorem zip (a b c d : Nat) : a*b*(c*d)=a*c*(b*d) := by
  rw [group,switch b c,← group]

theorem columns (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem scale_sum (b i j : Nat) : b^(i+j)=b^i*b^j := by
  induction j with
  | zero => exact (Nat.mul_one _).symm
  | succ j step =>
    rw [Nat.add_succ,Nat.pow_succ,step,group,← Nat.pow_succ]

theorem scale_product (b i j : Nat) : b^(i*j)=(b^i)^j := by
  induction j with
  | zero => rfl
  | succ j step => rw [Nat.mul_succ,scale_sum,step,Nat.pow_succ]

theorem scale_factors (a b i : Nat) : (a*b)^i=a^i*b^i := by
  induction i with
  | zero => rfl
  | succ i step =>
    rw [Nat.pow_succ,step,zip,← Nat.pow_succ,← Nat.pow_succ]

theorem strict_power {a b m : Nat} (less : a<b) (pos : 0<m) : a^m<b^m := by
  cases m with
  | zero => nomatch pos
  | succ m =>
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt less) m))
      (Nat.mul_lt_mul_of_pos_left less (Nat.pow_pos (Nat.zero_lt_of_lt less)))

theorem strip_factor {a b c : Nat} (h : a*c<b*c) : a<b := by
  cases Nat.lt_or_ge a b with
  | inl s => exact s
  | inr z => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right _ z) h)

theorem square_nat (a : Nat) : a^2=a*a := by
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
end CountingTools71

/- Weighted Pascal triangles. For every column, a and b price the two
   alternatives. The parameter t tilts the unselected branch only. -/
namespace WeightedPascal71
open CountingTools71
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 200000

def ball (a b : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,0 => a * ball a b n 0
  | n+1,k+1 => a * ball a b n (k+1) + b * ball a b n k

def shell (a b : Nat) : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | n+1,0 => a * shell a b n 0
  | n+1,k+1 => a * shell a b n (k+1) + b * shell a b n k

abbrev layer := shell 1 1
abbrev atMost := ball 1 1

theorem constant_branch (a b n : Nat) : ball a b n 0=a^n := by
  induction n with
  | zero => rfl
  | succ n h => rw [ball,h,Nat.mul_comm,Nat.pow_succ]

theorem constant_layer (a b n : Nat) : shell a b n 0=a^n := by
  induction n with
  | zero => rfl
  | succ n h => rw [shell,h,Nat.mul_comm,Nat.pow_succ]

theorem one_origin (n : Nat) : layer n 0=1 := (constant_layer 1 1 n).trans (Nat.one_pow n)

theorem layer_step (n k : Nat) : layer (n+1) (k+1)=layer n (k+1)+layer n k := by
  rw [layer,shell,Nat.one_mul,Nat.one_mul]

theorem vacant_layer {n k : Nat} (a b : Nat) (h : n<k) : shell a b n k=0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => nomatch h
    | succ => rfl
  | succ n ih =>
    cases k with
    | zero => nomatch h
    | succ k =>
      rw [shell,ih (Nat.lt_trans (Nat.lt_succ_self n) h),ih (Nat.lt_of_succ_lt_succ h),
          Nat.mul_zero,Nat.mul_zero]

theorem boundary_layer (a b n : Nat) : shell a b n n=b^n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [shell,vacant_layer _ _ (Nat.lt_succ_self _),Nat.mul_zero,Nat.zero_add,h,
        Nat.mul_comm,Nat.pow_succ]

theorem loose_budget (a b n k : Nat) (h : n≤k) : ball a b n k=(a+b)^n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => nomatch h
    | succ k =>
      rw [ball,ih _ (Nat.le_trans (Nat.le_succ _) h),ih _ (Nat.le_of_succ_le_succ h),
          ← columns,Nat.mul_comm,Nat.pow_succ]

theorem add_layer (a b n k : Nat) :
    ball a b n (k+1) = ball a b n k + shell a b n (k+1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero =>
      change a*ball a b n (0+1)+b*ball a b n 0 =
        a*ball a b n 0+(a*shell a b n (0+1)+b*shell a b n 0)
      rw [ih 0,Nat.mul_add,constant_layer,constant_branch,Nat.add_assoc]
    | succ k =>
      change a*ball a b n (k+1+1)+b*ball a b n (k+1) =
        (a*ball a b n (k+1)+b*ball a b n k)+(a*shell a b n (k+1+1)+b*shell a b n (k+1))
      rw [exchange (a*ball a b n (k+1)),← Nat.mul_add,← Nat.mul_add,← ih (k+1),← ih k]

theorem ball_monotone (a b n : Nat) {k l : Nat} (h : k≤l) : ball a b n k≤ball a b n l := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [add_layer];exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem layer_bound (a b n k : Nat) : shell a b n k≤ball a b n k := by
  cases k with
  | zero => rw [constant_layer,constant_branch];exact Nat.le_refl _
  | succ k => rw [add_layer];exact Nat.le_add_left _ _

theorem ball_whole (a b n k : Nat) : ball a b n k≤(a+b)^n := by
  rw [← loose_budget a b n (k+n) (Nat.le_add_left _ _)]
  exact ball_monotone _ _ _ (Nat.le_add_right _ _)

theorem append_zero (a b n k : Nat) : a*ball a b n k≤ball a b (n+1) k := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k => exact Nat.le_add_right _ _

theorem append_one (a b n k : Nat) : b*ball a b n k≤ball a b (n+1) (k+1) :=
  Nat.le_add_left _ _

theorem tilt_step (a b t u v m n p : Nat)
    (l : u*m≤n*(p*t)) (r : v*m≤n*p) :
    (a*u+b*v)*(m*t) ≤ (a*t+b)*n*(p*t) := by
  have e:=Nat.add_le_add (Nat.mul_le_mul_left (a*t) l) (Nat.mul_le_mul_left (b*t) r)
  rw [Nat.mul_comm m t,columns,zip a u t m,zip b v t m,columns,columns,
      group (a*t),group b n]
  rw [group b t (n*p),Nat.mul_comm t (n*p),group n p t] at e
  exact e

end WeightedPascal71

namespace WeightedPascal71
open CountingTools71
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 200000

theorem weighted_tilt (a b t n k : Nat) (positive : 0<t) :
    ball a b n k*t^n ≤ (a*t+b)^n*t^k := by
  induction n generalizing k with
  | zero =>
    rw [ball,Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
    exact Nat.pow_pos positive
  | succ n ih =>
    cases k with
    | zero =>
      rw [constant_branch,← scale_factors,Nat.pow_zero,Nat.mul_one]
      exact Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    | succ k =>
      have p:=ih (k+1)
      rw [Nat.pow_succ t k] at p
      rw [ball,Nat.pow_succ t n,Nat.pow_succ (a*t+b),Nat.mul_comm _ (a*t+b),
        Nat.pow_succ t k]
      exact tilt_step _ _ _ _ _ _ _ _ p (ih k)

theorem layer_tilt (t n k : Nat) (positive : 0<t) :
    layer n k*t^n ≤ (t+1)^n*t^k := by
  have z:=weighted_tilt 1 1 t n k positive
  rw [Nat.one_mul] at z
  exact Nat.le_trans (Nat.mul_le_mul_right _ (layer_bound _ _ _ _)) z

theorem octant_tilt (n k : Nat) : atMost n k*15^n≤16^n*15^k :=
  weighted_tilt 1 1 15 n k (by decide)

theorem residual_tilt (n k : Nat) : atMost n k*7^n≤8^n*7^k :=
  weighted_tilt 1 1 7 n k (by decide)

theorem marked_branch (n k : Nat) : (k+1)*layer (n+1) (k+1)=(n+1)*layer n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [layer,vacant_layer 1 1 (Nat.succ_lt_succ (Nat.zero_lt_succ k)),
                    vacant_layer 1 1 (Nat.zero_lt_succ k),Nat.mul_zero,Nat.mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      have first:=ih 0
      rw [Nat.one_mul,one_origin,Nat.mul_one] at first
      rw [Nat.one_mul,layer_step (n+1) 0,first,one_origin,Nat.mul_one]
    | succ k =>
      rw [layer_step (n+1) (k+1),Nat.mul_add,ih (k+1),
          Nat.succ_mul (k+1) (layer (n+1) (k+1)),ih k,
          Nat.succ_mul (n+1) (layer (n+1) (k+1)),layer_step n k,
          Nat.mul_add (n+1),Nat.add_assoc]

def central (k : Nat) := layer (2*k) k

theorem doubled_index (k : Nat) : 2*(k+1)=2*k+1+1 := by rw [Nat.mul_succ]

theorem central_step (k : Nat) :
    (k+1)*central (k+1)=2*((2*k+1)*central k) := by
  have e:=marked_branch (2*k+1) k
  have h : 2*k+1+1=(k+1)+(k+1) := by rw [← doubled_index,Nat.two_mul]
  rw [layer_step (2*k+1) k,Nat.mul_add,h,columns (k+1) (k+1)] at e
  have same := peel_eq _ e
  rw [central,doubled_index,layer_step (2*k+1) k,Nat.mul_add,← same,
      ← Nat.two_mul,marked_branch]
  rfl

theorem central_mass (k : Nat) : 4^k ≤ (2*k+1)*central k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h:=Nat.mul_le_mul_left 4 ih
    change 4*4^k ≤ (2*2)*_ at h
    rw [group 2 2 ((2*k+1)*central k),← central_step,← group 2 (k+1)] at h
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem central_nonempty (k : Nat) : 0<central k := by
  cases Nat.eq_zero_or_pos (central k) with
  | inr p => exact p
  | inl e =>
    have h:=central_mass k
    rw [e,Nat.mul_zero] at h
    exact False.elim (Nat.not_lt_of_ge h (Nat.pow_pos (by decide)))

def owners (k : Nat) := central k * central (2*k)
def correction (k : Nat) := (2*k+1)*(2*(2*k)+1)

theorem two_scales (k : Nat) : (8^k)*(8^k) ≤ correction k * owners k := by
  have z:=Nat.mul_le_mul (central_mass k) (central_mass (2*k))
  rw [zip (2*k+1),scale_product 4 2,← scale_factors] at z
  rw [← scale_factors]
  exact z

theorem exact_pairs_with_overlaps (n k : Nat) :
    (layer n k * layer n k) * (8^n * 8^n) ≤ (9^n*9^n)*(correction k * owners k) := by
  have x:=layer_tilt 8 n k (by decide)
  have y:=Nat.mul_le_mul x x
  rw [zip (layer n k),zip (9^n)] at y
  exact Nat.le_trans y (Nat.mul_le_mul_left _ (two_scales k))

theorem positive_owners (k : Nat) : 0<owners k :=
  Nat.mul_pos (central_nonempty _) (central_nonempty _)

theorem positive_correction (k : Nat) : 0<correction k :=
  Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)

theorem correction_monotone {a b : Nat} (h : a≤b) : correction a≤correction b := by
  have z:=Nat.mul_le_mul_left 2 h
  exact Nat.mul_le_mul (Nat.succ_le_succ z) (Nat.succ_le_succ (Nat.mul_le_mul_left 2 z))

theorem product_payment {n k w u v : Nat} (small : w*(9^n*9^n)<u*(8^n*8^n))
    (room : correction k≤v) :
    w*(layer n k*layer n k) < u*(v*owners k) := by
  have t:=Nat.mul_le_mul_left w (exact_pairs_with_overlaps n k)
  rw [← group w (layer n k*layer n k),← group w (9^n*9^n)] at t
  have p:=Nat.mul_lt_mul_of_pos_right small
    (Nat.mul_pos (positive_correction k) (positive_owners k))
  rw [group u,Nat.mul_comm (8^n*8^n),← group u] at p
  exact Nat.lt_of_lt_of_le (strip_factor (Nat.lt_of_le_of_lt t p))
       (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ room))

def coreLength (m : Nat) := 16000*m
def budget (m : Nat) := 2^(5442*m)

theorem cubical_profile {m : Nat} (pos : 0<m) :
    2^(4*m)*(9^(coreLength m)*9^(coreLength m)) <
      budget m*(8^(coreLength m)*8^(coreLength m)) := by
  have base : 2^4*(9^16000*9^16000) < 2^5442*(8^16000*8^16000) := by decide
  have h:=strict_power base pos
  rw [scale_factors,scale_factors (9^16000),scale_factors (2^5442),scale_factors (8^16000),
      ← scale_product,← scale_product,← scale_product,← scale_product] at h
  exact h

theorem curve_of_scales {m : Nat} (pos : 0<m) :
    100000*(5442*m) < 33998*(8*m+coreLength m) ∧
    33998*(8*m+coreLength m) < 34000*(8*m+coreLength m) := by
  unfold coreLength
  rw [← columns,← group,← group,← group]
  exact ⟨Nat.mul_lt_mul_of_pos_right (by decide) pos,
         Nat.mul_lt_mul_of_pos_right (by decide) pos⟩

theorem octant_dictionary {m k : Nat} (pos : 0<m) (fit : 16*k≤coreLength m) :
    2^m*atMost (coreLength m) k < 2^(5398*m) := by
  have h : k≤1000*m := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<16)
    rw [← group]
    exact fit
  have b:=Nat.le_trans (octant_tilt (coreLength m) k)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
  have a:=strict_power (show 2*(16^16000*15^1000)<2^5398*15^16000 by decide) pos
  rw [scale_factors,scale_factors (16^16000),scale_factors (2^5398),
      ← scale_product,← scale_product,← scale_product,← scale_product] at a
  apply strip_factor (c:=15^(coreLength m))
  rw [group]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ b) a

theorem pair_of_quarters {m k : Nat} (pos : 0<m) (fit : k≤coreLength m) :
    (2^(2*m)*layer (coreLength m) k)^2 <
      budget m*(correction (coreLength m)*owners k) := by
  rw [square_nat,zip,← scale_sum,← Nat.two_mul,← group 2 2]
  exact product_payment (cubical_profile pos) (correction_monotone fit)

theorem pair_of_octants {m k : Nat} (pos : 0<m) (fit : k≤coreLength m) :
    (2^m*layer (coreLength m) k)^2 <
      budget m*(correction (coreLength m)*owners k) := by
  have h : m≤2*m := by rw [Nat.two_mul];exact Nat.le_add_right _ _
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)) 2)
    (pair_of_quarters pos fit)

theorem dictionary_margin {m k : Nat} (pos : 0<m) (fit : 16*k≤coreLength m) :
    2^m*atMost (coreLength m) k < budget m := by
  have h:=strict_power (show 2^5398<2^5442 by decide) pos
  rw [← scale_product,← scale_product] at h
  exact Nat.lt_trans (octant_dictionary pos fit) h

end WeightedPascal71

/- A permutation fixes the order in which the central-mask walk flips
   coordinates. The last endpoint can be omitted even at equality. -/
namespace BalanceWalk71
open CountingTools71
set_option maxHeartbeats 700000

def count : List Bool → Nat
  | [] => 0
  | false :: xs => count xs
  | true :: xs => count xs + 1

def turn : List Bool → Nat → List Bool
  | [],_ => []
  | a::xs,0 => a::xs
  | a::xs,k+1 => (!a)::turn xs k

def Nearby (a b : Nat) := a≤b+1 ∧ b≤a+1
def UnitSteps (f : Nat → Nat) := ∀ k, Nearby (f k) (f (k+1))

theorem nearby_mirror {a b : Nat} (h : Nearby a b) : Nearby b a := ⟨h.2,h.1⟩

theorem preserve_step {a b : Nat} (h : Nearby a b) : Nearby (a+1) (b+1) :=
  ⟨Nat.succ_le_succ h.1,Nat.succ_le_succ h.2⟩

theorem origin (x : List Bool) : turn x 0=x := by cases x <;> rfl

theorem conserve (x : List Bool) (k : Nat) : (turn x k).length=x.length := by
  induction x generalizing k with
  | nil => rfl
  | cons a x h =>
    cases k with
    | zero => rfl
    | succ k => exact congrArg Nat.succ (h k)

theorem retrace (x : List Bool) (k : Nat) : turn (turn x k) k = x := by
  induction x generalizing k with
  | nil => rfl
  | cons a x h =>
    cases k with
    | zero => rfl
    | succ k =>
      change (!(!a))::turn (turn x k) k = a::x
      rw [h]
      cases a <;> rfl

theorem endpoint (x : List Bool) : count x + count (turn x x.length)=x.length := by
  induction x with
  | nil => rfl
  | cons a x h =>
    cases a with
    | false => exact congrArg Nat.succ h
    | true =>
      change count x+1+count (turn x x.length)=x.length+1
      rw [Nat.add_right_comm,h]

theorem endpoint_zeros (x : List Bool) (h : count x=0) :
    count (turn x x.length)=x.length := by
  have z:=endpoint x
  rw [h,Nat.zero_add] at z
  exact z

theorem advance (x : List Bool) : UnitSteps (fun i => count (turn x i)) := by
  induction x with
  | nil => intro k;exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons a x h =>
    intro k
    cases k with
    | zero =>
      change Nearby (count (a::x)) (count ((!a)::turn x 0))
      rw [origin]
      have t : Nearby (count x) (count x + 1) :=
        ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_succ _),Nat.le_refl _⟩
      cases a with
      | false => exact t
      | true => exact nearby_mirror t
    | succ k =>
      cases a with
      | false => exact preserve_step (h k)
      | true => exact h k

theorem crossing_up {f : Nat → Nat} (step : UnitSteps f) {m n : Nat}
    (start : f 0≤m) (stop : m≤f n) : ∃ k,k≤n ∧ f k=m := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,Nat.le_antisymm start stop⟩
  | succ n h =>
    cases Nat.lt_or_ge (f n) m with
    | inl lt => exact ⟨n+1,Nat.le_refl _,Nat.le_antisymm (Nat.le_trans (step n).2 lt) stop⟩
    | inr ge =>
      obtain ⟨k,p,q⟩:=h ge
      exact ⟨k,Nat.le_trans p (Nat.le_succ _),q⟩

theorem crossing_down {f : Nat → Nat} (step : UnitSteps f) {m n : Nat}
    (start : m≤f 0) (stop : f n≤m) : ∃ k,k≤n ∧ f k=m := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,Nat.le_antisymm stop start⟩
  | succ n h =>
    cases Nat.lt_or_ge m (f n) with
    | inl lt =>
      have b:=Nat.le_trans lt (step n).1
      exact ⟨n+1,Nat.le_refl _,Nat.le_antisymm stop (Nat.le_of_succ_le_succ b)⟩
    | inr ge =>
      obtain ⟨k,p,q⟩:=h ge
      exact ⟨k,Nat.le_trans p (Nat.le_succ _),q⟩

theorem straddle {a b m : Nat} (p : a+b=m+m) :
    (a≤m ∧ m≤b) ∨ (m≤a ∧ b≤m) := by
  cases Nat.le_total a m with
  | inl le =>
    have v:=Nat.add_le_add_right le b
    rw [p] at v
    exact Or.inl ⟨le,prefix_le v⟩
  | inr le =>
    have v:=Nat.add_le_add_right le b
    rw [p] at v
    exact Or.inr ⟨le,prefix_le v⟩

theorem middle_reached (x : List Bool) (m : Nat) (p : x.length=m+m) :
    ∃ k,k≤x.length ∧ count (turn x k)=m := by
  cases straddle ((endpoint x).trans p) with
  | inl h => exact crossing_up (advance x) (by rw [origin];exact h.1) h.2
  | inr h => exact crossing_down (advance x) (by rw [origin];exact h.1) h.2

theorem prefix_suffices (x : List Bool) (m : Nat) (p : x.length=m+m) (v : 0<x.length) :
    ∃ k,k<x.length ∧ count (turn x k)=m := by
  obtain ⟨k,a,b⟩:=middle_reached x m p
  cases Nat.lt_or_eq_of_le a with
  | inl lt => exact ⟨k,lt,b⟩
  | inr z =>
    rw [z] at b
    have q:=endpoint x
    rw [b,p] at q
    exact ⟨0,v,by rw [origin];exact peel_eq _ q⟩

theorem balance_and_restore (x : List Bool) (m : Nat) (p : x.length=m+m) (v : 0<x.length) :
    ∃ y k,k<x.length ∧ y.length=x.length ∧ count y=m ∧ turn y k=x := by
  obtain ⟨k,a,b⟩:=prefix_suffices x m p v
  exact ⟨turn x k,k,a,conserve x k,b,retrace x k⟩

def SmallerChild (p z : Nat) := z+z≤p+1
def Balanced (p a b : Nat) := a+b=p ∧ Nearby a b

theorem children (n : Nat) : ∃ a b,Balanced n a b := by
  induction n with
  | zero => exact ⟨0,0,rfl,by decide,by decide⟩
  | succ n h =>
    obtain ⟨a,b,e,ab,ba⟩:=h
    cases Nat.le_total a b with
    | inl le =>
      exact ⟨a+1,b,by rw [Nat.succ_add,e],Nat.succ_le_succ le,Nat.le_trans ba (Nat.le_succ _)⟩
    | inr le =>
      exact ⟨a,b+1,congrArg Nat.succ e,Nat.le_trans ab (Nat.le_succ _),Nat.succ_le_succ le⟩

theorem both_fit {p a b : Nat} (t : Balanced p a b) : SmallerChild p a ∧ SmallerChild p b := by
  obtain ⟨e,ab,ba⟩:=t
  unfold SmallerChild
  rw [← e]
  exact ⟨Nat.add_le_add_left ab a,by rw [Nat.add_comm a b];exact Nat.add_le_add_left ba b⟩

theorem second_level {p a b : Nat} (x : SmallerChild p a) (y : SmallerChild a b) :
    4*b≤p+3 := by
  have z:=Nat.add_le_add y y
  rw [exchange a 1 a 1,← Nat.two_mul (b+b),← Nat.two_mul,← group 2 2] at z
  exact Nat.le_trans z (Nat.add_le_add_right x 2)

theorem third_level {p a b z : Nat} (x : SmallerChild p a) (y : SmallerChild a b)
    (w : SmallerChild b z) : 8*z≤p+7 := by
  have t:=Nat.mul_le_mul_left 4 w
  rw [← Nat.two_mul z,← group 4 2,Nat.mul_succ] at t
  exact Nat.le_trans t (Nat.add_le_add_right (second_level x y) 4)

theorem finite_eight {h p a b z : Nat} (layout : p+p+8=h)
    (x : SmallerChild p a) (y : SmallerChild a b) (w : SmallerChild b z) : 8*z≤h := by
  rw [← layout]
  exact Nat.le_trans (third_level x y w) (Nat.add_le_add (Nat.le_add_right _ _) (by decide))

theorem bounded_profile {p h : Nat} (layout : p+p+8=h) :
    ∃ a b,Balanced p a b ∧
    ∀ q r z,(q=a ∨ q=b) → SmallerChild q r → SmallerChild r z → 8*z≤h := by
  obtain ⟨a,b,s⟩:=children p
  refine ⟨a,b,s,?_⟩
  intro q r z eq x y
  cases eq with
  | inl t => exact finite_eight layout (by rw [t];exact (both_fit s).1) x y
  | inr t => exact finite_eight layout (by rw [t];exact (both_fit s).2) x y

end BalanceWalk71

/- Integer form of a partial orthogonal projection. The common denominator
   is D. A coordinate stores the absolute numerator and the agreement of
   the two signs. The input to the pricing lemma is the projected dot law. -/
namespace ResidualVoronoi71
open CountingTools71
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | h::t => f h + total f t

variable {α : Type}
theorem total_join (f : α → Nat) (a b : List α) : total f (a++b) = total f a + total f b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x a ih =>
    change f x + total f (a++b) = (f x + total f a) + total f b
    rw [ih,Nat.add_assoc]

theorem total_add (f g : α → Nat) (a : List α) :
    total (fun x => f x + g x) a = total f a + total g a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [total,ih,total,total,exchange]

theorem total_scale (f : α → Nat) (c : Nat) (a : List α) :
    total (fun x => c*f x) a = c*total f a := by
  induction a with
  | nil => exact (Nat.mul_zero _).symm
  | cons x a ih => rw [total,ih,total,Nat.mul_add]

theorem total_comparison (f g : α → Nat) (a : List α) (h : ∀ x, f x ≤ g x) :
    total f a ≤ total g a := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x a ih => exact Nat.add_le_add (h x) ih

theorem total_ext (f g : α → Nat) (a : List α) (h : ∀ x,f x = g x) : total f a = total g a :=
  Nat.le_antisymm (total_comparison _ _ _ (fun x=> Nat.le_of_eq (h x)))
    (total_comparison _ _ _ (fun x=> Nat.le_of_eq (h x).symm))

theorem member_cost (f : α → Nat) {a : List α} {x : α} (hit : x ∈ a) :
    f x ≤ total f a := by
  induction hit with
  | head => exact Nat.le_add_right _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

structure Coordinate where
  mag : Nat
  agrees : Bool

abbrev Word := List Coordinate
def kept (c : Coordinate) := if c.agrees then c.mag else 0
def lost (c : Coordinate) := if c.agrees then 0 else c.mag
def price (c : Coordinate) := lost c + lost c
def square (c : Coordinate) := c.mag*c.mag
def spent (xs : Word) := total price xs
def norm (xs : Word) := total square xs
def mass (xs : Word) := total Coordinate.mag xs
def Orthogonal (D : Nat) (xs : Word) :=
  D*total kept xs = (norm xs + norm xs) + D*total lost xs
def Budget (D : Nat) (xs : Word) (allowance : Nat) :=
  D*mass xs = (norm xs + norm xs) + D*allowance

theorem sign_partition (c : Coordinate) : c.mag=kept c+lost c := by
  cases c with
  | mk v h =>
    cases h with
    | false => exact (Nat.zero_add _).symm
    | true => rfl

theorem chosen_cost {c : Coordinate} (flip : c.agrees=false) : price c=c.mag+c.mag := by
  rw [price,lost,flip];rfl

theorem unchanged_free {c : Coordinate} (keep : c.agrees=true) : price c=0 := by
  rw [price,lost,keep];rfl

theorem mass_parts (xs : Word) : mass xs=total kept xs + total lost xs := by
  rw [mass,← total_add]
  exact total_ext _ _ _ sign_partition

theorem twice_missing (xs : Word) : spent xs=total lost xs+total lost xs :=
  total_add lost lost xs

theorem projection_iff (D : Nat) (xs : Word) :
    Orthogonal D xs ↔ Budget D xs (spent xs) := by
  unfold Orthogonal Budget
  rw [mass_parts,twice_missing,Nat.mul_add,Nat.mul_add,← Nat.add_assoc]
  exact ⟨fun h => congrArg (·+D*total lost xs) h,fun h => peel_eq _ h⟩

theorem unique_budget {D a b : Nat} {x : Word} (pos : 0<D) (u : Budget D x a) (v : Budget D x b) :
    a=b := by
  have h : D*a=D*b := prefix_eq (u.symm.trans v)
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) pos)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) pos)

theorem every_projection_paid {D v : Nat} {x : Word} (pos : 0<D)
    (law : Orthogonal D x) (fixed : Budget D x v) : spent x=v :=
  unique_budget pos ((projection_iff _ _).mp law) fixed

theorem negative_slack {D : Nat} {x : Word} (h : D*mass x < norm x+norm x) : ¬ Orthogonal D x := by
  intro orth
  have u:=(projection_iff _ _).mp orth
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq u.symm)) h

theorem forced_sign {D cap : Nat} {xs : Word} {x : Coordinate}
    (pos : 0<D) (orth : Orthogonal D xs) (eq : Budget D xs cap)
    (member : x ∈ xs) (large : cap < x.mag+x.mag) : x.agrees=true := by
  cases h:x.agrees with
  | true => rfl
  | false =>
    have z:=member_cost price member
    change price x≤spent xs at z
    rw [chosen_cost h,every_projection_paid pos orth eq] at z
    exact False.elim (Nat.not_lt_of_ge z large)

theorem spent_join (a b : Word) : spent (a++b)=spent a+spent b := total_join _ _ _

theorem spent_three (a b c : Word) : spent (a++b++c)=spent a+spent b+spent c := by
  rw [spent_join,spent_join,Nat.add_assoc]

theorem cheaper_side {a b r : Nat} (u : a+b≤r) : 2*a≤r ∨ 2*b≤r := by
  rw [Nat.two_mul,Nat.two_mul]
  cases Nat.le_total a b with
  | inl t => exact Or.inl (Nat.le_trans (Nat.add_le_add_left t _) u)
  | inr t => exact Or.inr (Nat.le_trans (Nat.add_le_add_right t _) u)

theorem cheaper_section {a b c cap : Nat} (u : a+b+c≤cap) :
    2*a+c≤cap ∨ 2*b+c≤cap := by
  cases cheaper_side (Nat.le_refl (a+b)) with
  | inl h => exact Or.inl (Nat.le_trans (Nat.add_le_add_right h _) u)
  | inr h => exact Or.inr (Nat.le_trans (Nat.add_le_add_right h _) u)

theorem partial_budget_reaches_query {a b c : Word} {D cap : Nat} (pos : 0<D)
    (h : Orthogonal D (a++b++c)) (eq : Budget D (a++b++c) cap) :
    2*spent a+spent c ≤ cap ∨ 2*spent b+spent c ≤ cap := by
  have e:=every_projection_paid pos h eq
  rw [spent_three] at e
  exact cheaper_section (Nat.le_of_eq e)

theorem strict_suffix {a b c r : Nat} (over : r<a+b) : r<a+(b+c) := by
  rw [← Nat.add_assoc]
  exact Nat.lt_of_lt_of_le over (Nat.le_add_right _ _)

theorem sorted_stop {a b c r : Nat} (over : r<a+b) (later : b≤c) : r<a+c :=
  Nat.lt_of_lt_of_le over (Nat.add_le_add_left later _)

/- Support functions for compressed integer windows. -/
structure Item where
  cost : Nat
  gain : Nat
  bit : Bool
def chosen (f : Item → Nat) (i : Item) := if i.bit then f i else 0
def excess (t : Nat) (i : Item) := i.gain - t*i.cost
def costOf (xs : List Item) := total (chosen Item.cost) xs
def profit (xs : List Item) := total (chosen Item.gain) xs
def ceiling (xs : List Item) (t q : Nat) := t*q + total (excess t) xs

theorem drop_prefix (a b : Nat) : (a+b)-a=b := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub,ih]

theorem marginal (x y : Nat) : x≤y+(x-y) := by
  cases Nat.le_total x y with
  | inl le => exact Nat.le_trans le (Nat.le_add_right _ _)
  | inr le =>
    obtain ⟨z,e⟩:=Nat.le.dest le
    rw [← e,drop_prefix]
    exact Nat.le_refl _

theorem item_price (t : Nat) (i : Item) :
    chosen Item.gain i ≤ t*chosen Item.cost i + excess t i := by
  unfold chosen
  cases i.bit with
  | false => exact Nat.zero_le _
  | true => exact marginal _ _

theorem price_all (xs : List Item) (t : Nat) : profit xs ≤ ceiling xs t (costOf xs) := by
  unfold profit ceiling costOf
  rw [← total_scale,← total_add]
  exact total_comparison _ _ _ (item_price t)

theorem price_cap {q : Nat} {xs : List Item} (h : costOf xs≤q) (t : Nat) :
    profit xs ≤ ceiling xs t q :=
  Nat.le_trans (price_all xs t) (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

theorem quantized_cap {q units cap : Nat} {xs : List Item}
    (positive : 0<units) (down : costOf xs * units≤cap) (up : cap≤q*units) (t : Nat) :
    profit xs ≤ ceiling xs t q :=
  price_cap (Nat.le_of_mul_le_mul_right (Nat.le_trans down up) positive) t

theorem signed_envelope {a b h k : Nat} (ha : a≤h) (hb : b≤k) :
    ∃ y,y≤h+k ∧ a+k=b+y := by
  obtain ⟨u,e⟩:=Nat.le.dest hb
  refine ⟨a+u,Nat.add_le_add ha (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)),?_⟩
  rw [← e,Nat.add_left_comm]

theorem knapsack_window {x y : List Item} {q : Nat} (hx : costOf x≤q) (hy : costOf y≤q)
    (t s : Nat) :
    ∃ v,v≤ceiling x t q + ceiling y s q ∧
    profit x + ceiling y s q = profit y + v :=
  signed_envelope (price_cap hx t) (price_cap hy s)

theorem two_part_cap {a b c d p q : Nat}
    (part : a+b≤p+q) (allocation : c+p≤d+a) (other : b≤c) : b+b≤d+q := by
  have x:=Nat.le_trans (Nat.add_le_add_left part c)
    (by rw [← Nat.add_assoc];exact Nat.add_le_add_right allocation _ : c+(p+q)≤d+a+q)
  rw [Nat.add_left_comm c a, Nat.add_comm d a,Nat.add_assoc] at x
  exact Nat.le_trans (Nat.add_le_add_right other _) (prefix_le x)

end ResidualVoronoi71

namespace ModularWindows71
open CountingTools71
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

def Same (p a b : Nat) := ∃ i j : Nat, a+p*i=b+p*j
variable {p a b c d e f x y z u v i j w : Nat}

theorem identity (a p : Nat) : Same p a a := ⟨0,0,rfl⟩

theorem opposite (s : Same p a b) : Same p b a := by
  obtain ⟨i,j,t⟩:=s
  exact ⟨j,i,t.symm⟩

theorem connect (h : Same p a b) (g : Same p b c) : Same p a c := by
  obtain ⟨i,j,s⟩:=h
  obtain ⟨k,l,t⟩:=g
  refine ⟨i+k,l+j,?_⟩
  rw [Nat.mul_add,Nat.mul_add,← Nat.add_assoc,s,Nat.add_right_comm b,t,Nat.add_assoc]

theorem parallel (h : Same p a b) (g : Same p c d) : Same p (a+c) (b+d) := by
  obtain ⟨i,j,s⟩:=h
  obtain ⟨k,l,t⟩:=g
  refine ⟨i+k,j+l,?_⟩
  rw [Nat.mul_add,Nat.mul_add,exchange a,exchange b,s,t]

theorem remove (h : Same p (a+c) (b+c)) : Same p a b := by
  obtain ⟨i,j,s⟩:=h
  rw [Nat.add_right_comm a,Nat.add_right_comm b] at s
  exact ⟨i,j,peel_eq _ s⟩

theorem discard_prefix (h : Same p (c+a) (c+b)) : Same p a b := by
  rw [Nat.add_comm c a,Nat.add_comm c b] at h
  exact remove h

theorem expand_by (h : Same p a b) (m : Nat) : Same p (m*a) (m*b) := by
  obtain ⟨i,j,s⟩:=h
  refine ⟨m*i,m*j,?_⟩
  rw [switch p m,switch p m j,← Nat.mul_add,← Nat.mul_add,s]

theorem period (p x k : Nat) : Same p (x+p*k) x := ⟨0,k,by rw [Nat.mul_zero,Nat.add_zero]⟩

theorem one_period (p x : Nat) : Same p (x+p) x := by
  have h:=period p x 1
  rw [Nat.mul_one] at h
  exact h

theorem period_gap (pa : a<p) (ij : i<j) (b : Nat) : a+p*i<b+p*j := by
  have t:=Nat.mul_le_mul_left p ij
  rw [Nat.mul_succ] at t
  rw [Nat.add_comm a]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left pa _)
    (Nat.le_trans t (Nat.le_add_left _ _))

theorem bounded_equal (pa : a<p) (pb : b<p) (same : Same p a b) : a=b := by
  obtain ⟨i,j,t⟩:=same
  cases Nat.lt_or_ge i j with
  | inl lt => exact False.elim (Nat.ne_of_lt (period_gap pa lt b) t)
  | inr le =>
    cases Nat.lt_or_eq_of_le le with
    | inl lt => exact False.elim (Nat.ne_of_lt (period_gap pb lt a) t.symm)
    | inr eq => rw [eq] at t;exact peel_eq _ t

theorem clear_multiplier (unit : Same p (v*u) 1) (h : Same p (u*a) (u*b)) : Same p a b := by
  have law (n : Nat) : Same p (v*(u*n)) n := by
    have z:=expand_by unit n
    rw [Nat.mul_one,Nat.mul_comm n,group] at z
    exact z
  exact connect (opposite (law a)) (connect (expand_by h v) (law b))

def Affine (p y raw credit debit : Nat) := Same p (y+debit) (raw+credit)

theorem release (l : Affine p x a c d) (r : Affine p y b e c) :
    Affine p (x+y) (a+b) e d := by
  have z:=parallel l r
  rw [exchange x,exchange a,← Nat.add_assoc,Nat.add_comm c e,← Nat.add_assoc] at z
  exact remove z

theorem deferred_debit (l : Affine p x a c 0) (r : Affine p y b e (c+d)) :
    Affine p (x+y) (a+b) e d := by
  have z:=parallel l r
  rw [Nat.add_zero,← Nat.add_assoc,exchange a,Nat.add_comm c d,Nat.add_comm c e,
      ← Nat.add_assoc,← Nat.add_assoc] at z
  exact remove z

theorem telescope {x1 x2 x3 x4 y1 y2 y3 y4 alpha beta gamma delta : Nat}
    (l1 : Affine p y1 x1 alpha 0)
    (l2 : Affine p y2 x2 gamma alpha)
    (l3 : Affine p y3 x3 beta 0)
    (l4 : Affine p y4 x4 delta (beta+gamma)) :
    Affine p ((y1+y2)+(y3+y4)) ((x1+x2)+(x3+x4)) delta 0 :=
  release (release l1 l2) (deferred_debit l3 l4)

theorem equal_roots {left right target q : Nat}
    (ha : Affine p x (u*left) q 0) (hb : Affine p y (u*target) q (u*right))
    (hit : Same p x y) (unit : Same p (v*u) 1) : Same p (left+right) target := by
  have common:=connect (opposite (parallel ha (identity (u*right) p)))
    (connect (parallel hit (identity (u*right) p)) hb)
  rw [Nat.add_right_comm (u*left),← Nat.mul_add] at common
  exact clear_multiplier unit (remove common)

theorem recover_root {left right target q : Nat}
    (ha : Affine p x (u*left) q 0) (hb : Affine p y (u*target) q (u*right))
    (goal : Same p (left+right) target) : Same p x y := by
  have z:=parallel (expand_by goal u) (identity q p)
  rw [Nat.mul_add,Nat.add_right_comm (u*left)] at z
  exact remove (connect (parallel ha (identity _ _)) (connect z (opposite hb)))

theorem collision_criterion {left right target q : Nat}
    (ha : Affine p x (u*left) q 0) (hb : Affine p y (u*target) q (u*right))
    (unit : Same p (v*u) 1) (px : x<p) (py : y<p) : x=y ↔ Same p (left+right) target :=
  ⟨fun h => equal_roots ha hb (by rw [h];exact identity _ _) unit,
   fun h => bounded_equal px py (recover_root ha hb h)⟩

def Gap (p x y z : Nat) := z<p ∧ (x=y+z ∨ x+p=y+z)
def Window (p w x y : Nat) := (y≤x ∧ x<y+w) ∨ (x<y ∧ x+p<y+w)

theorem gap_period (h : Gap p x y z) : Same p x (y+z) := by
  cases h.2 with
  | inl e => rw [e];exact identity _ _
  | inr e => rw [← e];exact opposite (one_period _ _)

theorem gap_unique (a : Gap p x y u) (b : Gap p x y v) : u=v :=
  bounded_equal a.1 b.1 (discard_prefix (connect (opposite (gap_period a)) (gap_period b)))

theorem add_lt_iff (x y z : Nat) : x+y<x+z ↔ y<z := by
  constructor
  · intro t
    exact prefix_le (show x+(y+1)≤x+z from t)
  · intro t
    exact Nat.add_lt_add_left t x

theorem wrap_before (a : z<p) (r : x+p=y+z) : x<y := by
  cases Nat.lt_or_ge x y with
  | inl h => exact h
  | inr h =>
    have t:=Nat.lt_of_le_of_lt (Nat.add_le_add_right h _) (Nat.add_lt_add_left a x)
    rw [r.symm] at t
    exact False.elim (Nat.lt_irrefl _ t)

theorem gap_test (g : Gap p x y z) (w : Nat) : Window p w x y ↔ z<w := by
  cases g.2 with
  | inl e =>
    rw [e]
    constructor
    · intro k
      cases k with
      | inl k => exact (add_lt_iff _ _ _).mp k.2
      | inr k => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) k.1)
    · intro k
      exact Or.inl ⟨Nat.le_add_right _ _,(add_lt_iff _ _ _).mpr k⟩
  | inr e =>
    have lt:=wrap_before g.1 e
    constructor
    · intro k
      cases k with
      | inl k => exact False.elim (Nat.not_lt_of_ge k.1 lt)
      | inr k =>
        have z:=k.2
        rw [e] at z
        exact (add_lt_iff _ _ _).mp z
    · intro k
      exact Or.inr ⟨lt,by rw [e];exact (add_lt_iff _ _ _).mpr k⟩

theorem gap_exists (px : x<p) (py : y<p) : ∃ z,Gap p x y z := by
  cases Nat.le_total y x with
  | inl h =>
    obtain ⟨z,e⟩:=Nat.le.dest h
    exact ⟨z,Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)) px,Or.inl e.symm⟩
  | inr h =>
    cases Nat.lt_or_eq_of_le h with
    | inr e => exact ⟨0,Nat.zero_lt_of_lt px,Or.inl e⟩
    | inl l =>
      have le:=Nat.le_trans (Nat.le_of_lt py) (Nat.le_add_left p x)
      obtain ⟨z,e⟩:=Nat.le.dest le
      have t:=Nat.add_lt_add_right l p
      rw [← e] at t
      exact ⟨z,(add_lt_iff _ _ _).mp t,Or.inr e.symm⟩

theorem full_circle (px : x<p) (py : y<p) : Window p p x y := by
  obtain ⟨z,h⟩:=gap_exists px py
  exact (gap_test h p).mpr h.1

theorem nested_arc {w W : Nat} (h : w≤W) (g : Window p w x y) : Window p W x y := by
  cases g with
  | inl a => exact Or.inl ⟨a.1,Nat.lt_of_lt_of_le a.2 (Nat.add_le_add_left h y)⟩
  | inr a => exact Or.inr ⟨a.1,Nat.lt_of_lt_of_le a.2 (Nat.add_le_add_left h y)⟩

theorem excludes_boundary {w : Nat} (g : Gap p x y w) : ¬ Window p w x y :=
  fun h => Nat.lt_irrefl _ ((gap_test g w).mp h)

theorem preimage_two_arcs {t h k : Nat} (in_left : x<h) (in_parent : y<k)
    (band : x+t=y ∨ x+t=y+p) : t<k ∨ p<t+h := by
  cases band with
  | inl e =>
    exact Or.inl (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)) in_parent)
  | inr e =>
    have q:=Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e.symm)
    rw [Nat.add_comm x t] at q
    exact Or.inr (Nat.lt_of_le_of_lt q (Nat.add_lt_add_left in_left _))

theorem joined_range {r lo hi : Nat} (h : r<hi) (l : lo≤r) :
    ∃ t, r=lo+t ∧ lo+t<hi := by
  obtain ⟨t,e⟩:=Nat.le.dest l
  exact ⟨t,e.symm,by rw [e];exact h⟩

theorem adjacent_pages {v lo mid hi : Nat} (a : lo≤v) (b : v<hi) :
    (lo≤v ∧ v<mid) ∨ (mid≤v ∧ v<hi) := by
  cases Nat.lt_or_ge v mid with
  | inl u => exact Or.inl ⟨a,u⟩
  | inr u => exact Or.inr ⟨u,b⟩

theorem separate_pages {x a b : Nat} (l : x<a) (h : b≤x) : ¬ a≤b :=
  fun le => Nat.not_lt_of_ge (Nat.le_trans le h) l

end ModularWindows71

/- Binary inversion of a matrix of signed lift rows. All matrix equalities
   below are pointwise. No extensionality principle is required. -/
namespace SharedParity71
open ModularWindows71
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

abbrev Bits := Nat → Bool
abbrev Matrix := Nat → Bits
def plus : Bool → Bool → Bool
  | false,b => b
  | true,b => !b
def odd : Nat → Bool
  | 0 => false
  | k+1 => !odd k

theorem plus_left (a : Bool) : plus false a = a := rfl
theorem plus_right (a : Bool) : plus a false = a := by cases a <;> rfl
theorem plus_self (a : Bool) : plus a a = false := by cases a <;> rfl
theorem plus_flip (a b : Bool) : plus a b = plus b a := by cases a <;> cases b <;> rfl

theorem plus_assoc (a b c : Bool) : plus (plus a b) c = plus a (plus b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem plus_grid (a b c d : Bool) : plus (plus a b) (plus c d)=plus (plus a c) (plus b d) := by
  rw [plus_assoc,← plus_assoc b,plus_flip b c,plus_assoc c,← plus_assoc]

theorem add_again (a b : Bool) : plus (plus a b) b=a := by
  rw [plus_assoc,plus_self,plus_right]

theorem product_right (a b c : Bool) : ((plus a b) && c)=plus (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem product_left (a b c : Bool) : (a && (plus b c))=plus (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem product_group (a b c : Bool) : ((a && b) && c)=(a && (b && c)) := by
  cases a <;> rfl

theorem successor_bit (n : Nat) : odd (n+1)=plus (odd n) true := by
  rw [odd]
  cases odd n <;> rfl

theorem bit_sum (n m : Nat) : odd (n+m)=plus (odd n) (odd m) := by
  induction m with
  | zero => exact (plus_right _).symm
  | succ m ih => rw [Nat.add_succ,successor_bit,ih,plus_assoc,← successor_bit]

theorem bit_product (n m : Nat) : odd (n*m)=(odd n && odd m) := by
  induction m with
  | zero => change false=(_ && false);cases odd n <;> rfl
  | succ m ih =>
    rw [Nat.mul_succ,bit_sum,ih,successor_bit,product_left]
    cases odd n <;> rfl

theorem twice_even (n : Nat) : odd (n+n)=false := by rw [bit_sum,plus_self]

theorem odd_boundary (n : Nat) : odd (n+n+1)=true := by rw [odd,twice_even];rfl

theorem shift_by_odd {p : Nat} (h : odd p=true) (a : Nat) : odd (a+p)= !(odd a) := by
  rw [bit_sum,h]
  cases odd a <;> rfl

theorem extraction {a b c d : Nat} (h : a+b=c+d) :
    plus (odd a) (odd c) = plus (odd b) (odd d) := by
  have z:=congrArg odd h
  rw [bit_sum,bit_sum] at z
  have t:=congrArg (fun u=>plus u (plus (odd b) (odd c))) z
  change plus (plus (odd a) (odd b)) (plus (odd b) (odd c)) =
    plus (plus (odd c) (odd d)) (plus (odd b) (odd c)) at t
  rw [← plus_assoc _ (odd b) (odd c),add_again,plus_flip (odd c) (odd d),
      plus_flip (odd b) (odd c),← plus_assoc _ (odd c) (odd b),add_again,plus_flip (odd d)] at t
  exact t

def sumBits (f : Bits) : Nat → Bool
  | 0 => false
  | n+1 => plus (sumBits f n) (f n)
def dot (f g : Bits) (n : Nat) := sumBits (fun j => f j && g j) n
def addRows (a b : Bits) : Bits := fun i => plus (a i) (b i)
def act (a : Matrix) (x : Bits) (n : Nat) : Bits := fun i => dot (a i) x n
def compose (a b : Matrix) (n : Nat) : Matrix :=
  fun i j => sumBits (fun t => a i t && b t j) n
def delta (i j : Nat) : Bool := if i=j then true else false

theorem sum_ext {u v : Bits} {n : Nat} (e : ∀ i,i<n → u i=v i) : sumBits u n=sumBits v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumBits,sumBits,ih (fun i p=>e i (Nat.lt_trans p (Nat.lt_succ_self _))),e n (Nat.lt_succ_self _)]

theorem sum_false (n : Nat) : sumBits (fun _=>false) n=false := by
  induction n with
  | zero => rfl
  | succ n h => rw [sumBits,h];rfl

theorem sum_both (f g : Bits) (n : Nat) :
    sumBits (fun i=>plus (f i) (g i)) n=plus (sumBits f n) (sumBits g n) := by
  induction n with
  | zero => rfl
  | succ n h => rw [sumBits,h,sumBits,sumBits,plus_grid]

theorem column_sum (a : Bool) (f : Bits) (n : Nat) :
    (sumBits f n && a)=sumBits (fun i=>f i && a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBits,product_right,ih,sumBits]

theorem row_sum (a : Bool) (f : Bits) (n : Nat) :
    (a && sumBits f n)=sumBits (fun i=>a && f i) n := by
  induction n with
  | zero => cases a <;> rfl
  | succ n ih => rw [sumBits,product_left,ih,sumBits]

theorem matrix_swap (f : Matrix) (k n : Nat) :
    sumBits (fun i=>sumBits (f i) n) k =
    sumBits (fun j=>sumBits (fun i=>f i j) k) n := by
  induction k with
  | zero => exact (sum_false n).symm
  | succ k h =>
    rw [sumBits,h,← sum_both]
    rfl

theorem dot_sum (f g x : Bits) (n : Nat) :
    dot (addRows f g) x n=plus (dot f x n) (dot g x n) := by
  unfold dot addRows
  rw [← sum_both]
  exact sum_ext (fun _ _=>product_right _ _ _)

theorem row_add_preserves {x a b : Bits} {u v : Bool} {n : Nat}
    (h : dot a x n=u) (k : dot b x n=v) : dot (addRows a b) x n=plus u v := by
  rw [dot_sum,h,k]

theorem row_add_reflects {x a b : Bits} {u v : Bool} {n : Nat}
    (h : dot (addRows a b) x n=plus u v) (k : dot b x n=v) : dot a x n=u := by
  rw [dot_sum,k] at h
  exact (add_again _ v).symm.trans ((congrArg (fun t=>plus t v) h).trans (add_again _ _))

theorem zero_outside {i n : Nat} (h : n≤i) (x : Bits) : dot (delta i) x n=false := by
  unfold dot
  rw [← sum_false n]
  apply sum_ext
  intro j k
  have u : delta i j=false := ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le k h))
  rw [u];rfl

theorem select_one {i n : Nat} (h : i<n) (x : Bits) : dot (delta i) x n=x i := by
  induction n with
  | zero => nomatch h
  | succ n ih =>
    change plus (dot (delta i) x n) (delta i n && x n)=x i
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl lt =>
      have u : delta i n=false:=ite_eq_right (Nat.ne_of_lt lt)
      rw [ih lt,u]
      exact plus_right _
    | inr eq =>
      rw [eq,zero_outside (Nat.le_refl n),show delta n n=true from ite_eq_left rfl]
      rfl

theorem act_compose (a b : Matrix) (x : Bits) (n i : Nat) :
    act a (act b x n) n i=act (compose a b n) x n i := by
  unfold act dot compose
  let f : Matrix := fun k j => a i k && (b k j && x j)
  apply Eq.trans _ (Eq.trans (matrix_swap f n n) _)
  · apply sum_ext
    intro k _
    exact row_sum _ _ _
  · apply sum_ext
    intro j _
    rw [column_sum]
    exact sum_ext (fun _ _=>(product_group _ _ _).symm)

def LeftInverse (inv a : Matrix) (n : Nat) :=
  ∀ i j,i<n → j<n → compose inv a n i j=delta i j

theorem inverse_recovers {inv a : Matrix} {n i : Nat} (h : LeftInverse inv a n) (x : Bits)
    (hi : i<n) : act inv (act a x n) n i=x i := by
  rw [act_compose]
  apply Eq.trans _ (select_one hi x)
  exact sum_ext (fun j hj => congrArg (fun b=>b && x j) (h i j hi hj))

theorem solve_rows {inv a : Matrix} {n : Nat} (h : LeftInverse inv a n) (x z : Bits)
    (rz : ∀ i,i<n → act a x n i=z i) (i : Nat) (hi : i<n) : act inv z n i=x i := by
  apply Eq.trans _ (inverse_recovers h x hi)
  exact sum_ext (fun j hj => congrArg (fun b=>inv i j && b) (rz j hj).symm)

theorem unique_binary {inv a : Matrix} {n : Nat} (h : LeftInverse inv a n)
    (x y : Bits) (eq : ∀ i,i<n → act a x n i=act a y n i)
    (i : Nat) (hi : i<n) : x i=y i :=
  (solve_rows h x _ eq i hi).symm.trans (inverse_recovers h y hi)

def sumNat (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumNat g n + g n
def picked (a : Nat → Nat) (x : Bits) (n : Nat) :=
  sumNat (fun j=>if x j then a j else 0) n

theorem reduce_sum (f : Nat → Nat) (n : Nat) :
    odd (sumNat f n)=sumBits (fun i=>odd (f i)) n := by
  induction n with
  | zero => rfl
  | succ n h => rw [sumNat,bit_sum,h,sumBits]

theorem reduce_pick (a : Nat → Nat) (x : Bits) (n : Nat) :
    odd (picked a x n)=dot (fun i=>odd (a i)) x n := by
  rw [picked,reduce_sum]
  apply sum_ext
  intro i _
  change odd (if x i then a i else 0)=(odd (a i) && x i)
  cases x i with
  | false => change false=(odd (a i) && false);cases odd (a i) <;> rfl
  | true => change odd (a i)=(odd (a i) && true);cases odd (a i) <;> rfl

theorem signed_row {n l r : Nat} {a b : Nat → Nat} {x : Bits}
    (balanced : picked a x n+l=picked b x n+r) :
    dot (fun i=>plus (odd (a i)) (odd (b i))) x n=plus (odd l) (odd r) := by
  have h:=extraction balanced
  rw [reduce_pick,reduce_pick,← dot_sum] at h
  exact h

abbrev Rows := Nat → Nat → Nat
def binaryMatrix (a b : Rows) : Matrix := fun i j=>plus (odd (a i j)) (odd (b i j))
def rhs (l r : Nat → Nat) : Bits := fun i=>plus (odd (l i)) (odd (r i))

theorem signed_decode {n : Nat} (a b : Rows) (inv : Matrix) (x : Bits) (l r : Nat → Nat)
    (pivots : LeftInverse inv (binaryMatrix a b) n)
    (eq : ∀ i,i<n → picked (a i) x n+l i=picked (b i) x n+r i) :
    ∀ i,i<n → act inv (rhs l r) n i=x i :=
  solve_rows pivots x _ (fun i hi=>signed_row (eq i hi))

theorem decode_from_windows {p n : Nat} (a b : Rows) (inv : Matrix) (x : Bits)
    (l r width : Nat → Nat) (pivots : LeftInverse inv (binaryMatrix a b) n)
    (proper : ∀ i,i<n → width i<p) (small : ∀ i,i<n → r i<p)
    (rows : ∀ i,i<n → ∃ k,k≤width i ∧ Same p k (r i) ∧
        picked (a i) x n+l i=picked (b i) x n+k) :
    ∀ i,i<n → act inv (rhs l r) n i=x i := by
  apply signed_decode _ _ _ _ _ _ pivots
  intro i hi
  obtain ⟨k,hz,rel,eq⟩:=rows i hi
  have e:=bounded_equal (Nat.lt_of_le_of_lt hz (proper i hi)) (small i hi) rel
  rw [e] at eq
  exact eq

theorem obstruction {n p t : Nat} {x : Bits} (a : Nat → Nat)
    (below : picked a x n<p) (pt : t<p) (even : ∀ j,j<n → odd (a j)=false)
    (target : odd t=true) : ¬ Same p (picked a x n) t := by
  intro h
  have k:=bounded_equal below pt h
  have t:=reduce_pick a x n
  rw [k,target] at t
  have z : dot (fun j=>odd (a j)) x n=false := by
    apply Eq.trans _ (sum_false n)
    exact sum_ext (fun j hj=>by change (odd (a j) && x j)=false;rw [even j hj];rfl)
  rw [z] at t
  cases t
end SharedParity71

/- Construct a locally disjoint balanced tree from an arbitrary support.
   A cut is chosen by counting occupied coordinates, without using an
   ordering of the weights. -/
namespace RoutedTree71
open OctantDepth3_71 OctantDepth3_71.Tree CountingTools71 BalanceWalk71
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

def size (n : Nat) (x : Mask) := maskSum n (fun _ => 1) x
def before (q : Nat) (x : Mask) : Mask := fun i=>if i<q then x i else false
def after (q : Nat) (x : Mask) : Mask := fun i=>if i<q then false else x i

theorem support_steps (x : Mask) : UnitSteps (fun i=>size i x) := by
  intro i
  change Nearby (size i x) (size i x+(if x i then 1 else 0))
  have p : (if x i then 1 else 0)≤1 := by cases x i <;> decide
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _),Nat.add_le_add_left p _⟩

theorem reach_size (x : Mask) {n k : Nat} (h : k≤size n x) :
    ∃ j,j≤n ∧ size j x=k :=
  crossing_up (support_steps x) (Nat.zero_le _) h

theorem separate (q : Nat) (x : Mask) : Apart (before q x) (after q x) := by
  intro i a b
  cases Nat.lt_or_ge i q with
  | inl t => rw [after,ite_eq_left t] at b;cases b
  | inr t => rw [before,ite_eq_right (Nat.not_lt_of_ge t)] at a;cases a

theorem restore (q : Nat) (x : Mask) (i : Nat) :
    merge (before q x) (after q x) i=x i := by
  unfold merge before after
  cases Nat.lt_or_ge i q with
  | inl t => rw [ite_eq_left t,ite_eq_left t];cases x i <;> rfl
  | inr t => rw [ite_eq_right (Nat.not_lt_of_ge t),ite_eq_right (Nat.not_lt_of_ge t)];rfl

theorem congruent_size {x y : Mask} (n : Nat) (h : ∀ i,i<n → x i=y i) :
    size n x=size n y := by
  apply point_sum
  intro i hi
  change (if x i then 1 else 0)=(if y i then 1 else 0)
  rw [h i hi]

theorem before_count {q n : Nat} (x : Mask) (le : q≤n) :
    size n (before q x)=size q x := by
  induction le with
  | refl => exact congruent_size _ (fun _ h=>ite_eq_left h)
  | @step i le ih =>
    change size i (before q x)+(if before q x i then 1 else 0)=size q x
    rw [ih,show before q x i=false from ite_eq_right (Nat.not_lt_of_ge le)]
    rfl

theorem cut_conservation (x : Mask) (q n : Nat) :
    size n (before q x)+size n (after q x)=size n x := by
  unfold size
  rw [← union_sum (separate q x)]
  exact congruent_size n (fun i _ => restore _ _ i)

theorem cut_exists {n a b : Nat} (x : Mask) (sum : a+b=size n x) :
    ∃ y z,Apart y z ∧ size n y=a ∧ size n z=b ∧ ∀ i,merge y z i=x i := by
  obtain ⟨j,h,r⟩:=reach_size x (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sum))
  have first:=(before_count x h).trans r
  have t:=cut_conservation x j n
  rw [first,← sum] at t
  exact ⟨before j x,after j x,separate _ _,first,prefix_eq t,restore j x⟩

def load (n : Nat) (t : Tree) := size n (unionOf t)
def Distributed (n : Nat) : Nat → Tree → Prop
  | 0,arm _ => True
  | 0,fork _ _ => False
  | _+1,arm _ => False
  | k+1,fork l r => Distributed n k l ∧ Distributed n k r ∧
      Balanced (load n (fork l r)) (load n l) (load n r)

inductive Appears (x : Mask) : Tree → Prop where
  | here : Appears x (arm x)
  | left {l r : Tree} : Appears x l → Appears x (fork l r)
  | right {l r : Tree} : Appears x r → Appears x (fork l r)

theorem merge_congruent {a b c d : Mask} (p : ∀ i,a i=c i) (q : ∀ i,b i=d i) (i : Nat) :
    merge a b i = merge c d i := by rw [merge,merge,p,q]

theorem transfer_apart {a b c d : Mask} (p : ∀ i,a i=c i) (q : ∀ i,b i=d i)
    (base : Apart c d) : Apart a b :=
  fun i l r => base i ((p i).symm.trans l) ((q i).symm.trans r)

theorem balanced_tree (n d : Nat) (x : Mask) :
    ∃ t,Local t ∧ Distributed n d t ∧ ∀ i,unionOf t i=x i := by
  induction d generalizing x with
  | zero => exact ⟨arm x,True.intro,True.intro,fun _=>rfl⟩
  | succ d ih =>
    obtain ⟨a,b,bal⟩:=children (size n x)
    obtain ⟨y,z,ok,sy,sz,both⟩:=cut_exists x bal.1
    obtain ⟨l,ll,dl,el⟩:=ih y
    obtain ⟨r,lr,dr,er⟩:=ih z
    have recon : ∀ i,unionOf (fork l r) i=x i :=
      fun i => (merge_congruent el er i).trans (both i)
    refine ⟨fork l r,⟨ll,lr,transfer_apart el er ok⟩,⟨dl,dr,?_⟩,recon⟩
    rw [load,load,load,congruent_size n (fun i _=>recon i),
        congruent_size n (fun i _=>el i),congruent_size n (fun i _=>er i),sy,sz]
    exact bal

theorem count_arms {n d : Nat} {t : Tree} (h : Distributed n d t) : arms t=2^d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | arm => rfl
    | fork => nomatch h
  | succ d ih =>
    cases t with
    | arm => nomatch h
    | fork l r =>
      rw [Distributed] at h
      rw [arms,ih h.1,ih h.2.1,← Nat.mul_two,Nat.pow_succ]

theorem doubling_price {c x a s : Nat} (ih : c*x+1≤a+c) (ha : a+a≤s+1) :
    c*2*x+1≤s+c*2 := by
  have h:=Nat.add_le_add ih ih
  rw [exchange (c*x),exchange a] at h
  have b:=Nat.le_trans h (Nat.add_le_add_right ha _)
  rw [Nat.add_right_comm s 1,← Nat.mul_two (c*x),group c x 2,Nat.mul_comm x 2,
      ← group,← Nat.mul_two c] at b
  exact peel_le 1 b

theorem from_leaf {n d : Nat} {t : Tree} {x : Mask}
    (dis : Distributed n d t) (toRoot : Appears x t) :
    2^d*size n x+1≤load n t+2^d := by
  induction toRoot generalizing d with
  | here =>
    cases d with
    | zero => rw [Nat.pow_zero,Nat.one_mul];exact Nat.le_refl _
    | succ => nomatch dis
  | left p ih =>
    cases d with
    | zero => nomatch dis
    | succ d =>
      rw [Distributed] at dis
      rw [Nat.pow_succ]
      exact doubling_price (ih dis.1) (both_fit dis.2.2).1
  | right p ih =>
    cases d with
    | zero => nomatch dis
    | succ d =>
      rw [Distributed] at dis
      rw [Nat.pow_succ]
      exact doubling_price (ih dis.2.1) (both_fit dis.2.2).2

theorem finite_octant_bound {n h : Nat} {t : Tree} {x : Mask}
    (dis : Distributed n 3 t) (geom : load n t + load n t + 8=h) (inTree : Appears x t) :
    8*size n x≤h := by
  have z:=from_leaf dis inTree
  rw [← geom]
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans z
    (Nat.add_le_add_right (Nat.le_add_right _ _) 8))

theorem octant_routing (n h : Nat) (x : Mask) (layout : size n x+size n x+8=h) :
    ∃ t,Local t ∧ Distributed n 3 t ∧ arms t=8 ∧ tests t=7 ∧ relations t=28 ∧
      (∀ y,Appears y t → 8*size n y≤h) ∧
      (∀ w,treeSum n w t=maskSum n w x) := by
  obtain ⟨t,loc,dis,restore⟩:=balanced_tree n 3 x
  have num : arms t=8 := count_arms dis
  have seen:=tests_succ t
  rw [num] at seen
  have rel:=count_relations t
  rw [num] at rel
  have dbl : relations t+relations t=28+28:=peel_eq 8 rel
  rw [← Nat.two_mul,← Nat.two_mul] at dbl
  have e:=Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq dbl) (by decide))
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq dbl.symm) (by decide))
  refine ⟨t,loc,dis,num,Nat.succ.inj seen,e,?_,?_⟩
  · intro y v
    apply finite_octant_bound dis _ v
    rw [load,congruent_size n (fun i _=>restore i)]
    exact layout
  · intro w
    rw [sum_by_leaves loc]
    apply point_sum
    intro i _
    change (if unionOf t i then w i else 0)=(if x i then w i else 0)
    rw [restore i]

end RoutedTree71

-- Dependency audit
#print axioms Round71Target.slp_quadratic_norm_exponential_degree_gap
#print axioms Round71Target.three_level_eight_arm_voronoi_breaks_34n_and_386n
#print axioms Round71Target.three_level_four_offset_telescoping_cancellation
#print axioms OctantDepth3_71.union_true
#print axioms OctantDepth3_71.left_in_union
#print axioms OctantDepth3_71.right_in_union
#print axioms OctantDepth3_71.apart_flip
#print axioms OctantDepth3_71.apart_left
#print axioms OctantDepth3_71.apart_right
#print axioms OctantDepth3_71.apart_join
#print axioms OctantDepth3_71.apart_union_l
#print axioms OctantDepth3_71.apart_union_r
#print axioms OctantDepth3_71.cross_four
#print axioms OctantDepth3_71.cross_sixteen
#print axioms OctantDepth3_71.quartet_local
#print axioms OctantDepth3_71.seven_iff_twenty_eight
#print axioms OctantDepth3_71.tree_counts
#print axioms OctantDepth3_71.tests_succ
#print axioms OctantDepth3_71.count_relations
#print axioms OctantDepth3_71.positive_sum
#print axioms OctantDepth3_71.present_iff
#print axioms OctantDepth3_71.empty_iff
#print axioms OctantDepth3_71.local_count
#print axioms OctantDepth3_71.count_local
#print axioms OctantDepth3_71.unique_support
#print axioms OctantDepth3_71.octant_no_reuse
#print axioms OctantDepth3_71.point_sum
#print axioms OctantDepth3_71.linear_sum
#print axioms OctantDepth3_71.point_merge
#print axioms OctantDepth3_71.union_sum
#print axioms OctantDepth3_71.sum_by_leaves
#print axioms OctantDepth3_71.octant_reconstruction
#print axioms CountingTools71.peel_le
#print axioms CountingTools71.peel_eq
#print axioms CountingTools71.prefix_le
#print axioms CountingTools71.prefix_eq
#print axioms CountingTools71.exchange
#print axioms CountingTools71.group
#print axioms CountingTools71.switch
#print axioms CountingTools71.zip
#print axioms CountingTools71.columns
#print axioms CountingTools71.scale_sum
#print axioms CountingTools71.scale_product
#print axioms CountingTools71.scale_factors
#print axioms CountingTools71.strict_power
#print axioms CountingTools71.strip_factor
#print axioms CountingTools71.square_nat
#print axioms WeightedPascal71.constant_branch
#print axioms WeightedPascal71.constant_layer
#print axioms WeightedPascal71.one_origin
#print axioms WeightedPascal71.layer_step
#print axioms WeightedPascal71.vacant_layer
#print axioms WeightedPascal71.boundary_layer
#print axioms WeightedPascal71.loose_budget
#print axioms WeightedPascal71.add_layer
#print axioms WeightedPascal71.ball_monotone
#print axioms WeightedPascal71.layer_bound
#print axioms WeightedPascal71.ball_whole
#print axioms WeightedPascal71.append_zero
#print axioms WeightedPascal71.append_one
#print axioms WeightedPascal71.tilt_step
#print axioms WeightedPascal71.weighted_tilt
#print axioms WeightedPascal71.layer_tilt
#print axioms WeightedPascal71.octant_tilt
#print axioms WeightedPascal71.residual_tilt
#print axioms WeightedPascal71.marked_branch
#print axioms WeightedPascal71.doubled_index
#print axioms WeightedPascal71.central_step
#print axioms WeightedPascal71.central_mass
#print axioms WeightedPascal71.central_nonempty
#print axioms WeightedPascal71.two_scales
#print axioms WeightedPascal71.exact_pairs_with_overlaps
#print axioms WeightedPascal71.positive_owners
#print axioms WeightedPascal71.positive_correction
#print axioms WeightedPascal71.correction_monotone
#print axioms WeightedPascal71.product_payment
#print axioms WeightedPascal71.cubical_profile
#print axioms WeightedPascal71.curve_of_scales
#print axioms WeightedPascal71.octant_dictionary
#print axioms WeightedPascal71.pair_of_quarters
#print axioms WeightedPascal71.pair_of_octants
#print axioms WeightedPascal71.dictionary_margin
#print axioms BalanceWalk71.nearby_mirror
#print axioms BalanceWalk71.preserve_step
#print axioms BalanceWalk71.origin
#print axioms BalanceWalk71.conserve
#print axioms BalanceWalk71.retrace
#print axioms BalanceWalk71.endpoint
#print axioms BalanceWalk71.endpoint_zeros
#print axioms BalanceWalk71.advance
#print axioms BalanceWalk71.crossing_up
#print axioms BalanceWalk71.crossing_down
#print axioms BalanceWalk71.straddle
#print axioms BalanceWalk71.middle_reached
#print axioms BalanceWalk71.prefix_suffices
#print axioms BalanceWalk71.balance_and_restore
#print axioms BalanceWalk71.children
#print axioms BalanceWalk71.both_fit
#print axioms BalanceWalk71.second_level
#print axioms BalanceWalk71.third_level
#print axioms BalanceWalk71.finite_eight
#print axioms BalanceWalk71.bounded_profile
#print axioms ResidualVoronoi71.total_join
#print axioms ResidualVoronoi71.total_add
#print axioms ResidualVoronoi71.total_scale
#print axioms ResidualVoronoi71.total_comparison
#print axioms ResidualVoronoi71.total_ext
#print axioms ResidualVoronoi71.member_cost
#print axioms ResidualVoronoi71.sign_partition
#print axioms ResidualVoronoi71.chosen_cost
#print axioms ResidualVoronoi71.unchanged_free
#print axioms ResidualVoronoi71.mass_parts
#print axioms ResidualVoronoi71.twice_missing
#print axioms ResidualVoronoi71.projection_iff
#print axioms ResidualVoronoi71.unique_budget
#print axioms ResidualVoronoi71.every_projection_paid
#print axioms ResidualVoronoi71.negative_slack
#print axioms ResidualVoronoi71.forced_sign
#print axioms ResidualVoronoi71.spent_join
#print axioms ResidualVoronoi71.spent_three
#print axioms ResidualVoronoi71.cheaper_side
#print axioms ResidualVoronoi71.cheaper_section
#print axioms ResidualVoronoi71.partial_budget_reaches_query
#print axioms ResidualVoronoi71.strict_suffix
#print axioms ResidualVoronoi71.sorted_stop
#print axioms ResidualVoronoi71.drop_prefix
#print axioms ResidualVoronoi71.marginal
#print axioms ResidualVoronoi71.item_price
#print axioms ResidualVoronoi71.price_all
#print axioms ResidualVoronoi71.price_cap
#print axioms ResidualVoronoi71.quantized_cap
#print axioms ResidualVoronoi71.signed_envelope
#print axioms ResidualVoronoi71.knapsack_window
#print axioms ResidualVoronoi71.two_part_cap
#print axioms ModularWindows71.identity
#print axioms ModularWindows71.opposite
#print axioms ModularWindows71.connect
#print axioms ModularWindows71.parallel
#print axioms ModularWindows71.remove
#print axioms ModularWindows71.discard_prefix
#print axioms ModularWindows71.expand_by
#print axioms ModularWindows71.period
#print axioms ModularWindows71.one_period
#print axioms ModularWindows71.period_gap
#print axioms ModularWindows71.bounded_equal
#print axioms ModularWindows71.clear_multiplier
#print axioms ModularWindows71.release
#print axioms ModularWindows71.deferred_debit
#print axioms ModularWindows71.telescope
#print axioms ModularWindows71.equal_roots
#print axioms ModularWindows71.recover_root
#print axioms ModularWindows71.collision_criterion
#print axioms ModularWindows71.gap_period
#print axioms ModularWindows71.gap_unique
#print axioms ModularWindows71.add_lt_iff
#print axioms ModularWindows71.wrap_before
#print axioms ModularWindows71.gap_test
#print axioms ModularWindows71.gap_exists
#print axioms ModularWindows71.full_circle
#print axioms ModularWindows71.nested_arc
#print axioms ModularWindows71.excludes_boundary
#print axioms ModularWindows71.preimage_two_arcs
#print axioms ModularWindows71.joined_range
#print axioms ModularWindows71.adjacent_pages
#print axioms ModularWindows71.separate_pages
#print axioms SharedParity71.plus_left
#print axioms SharedParity71.plus_right
#print axioms SharedParity71.plus_self
#print axioms SharedParity71.plus_flip
#print axioms SharedParity71.plus_assoc
#print axioms SharedParity71.plus_grid
#print axioms SharedParity71.add_again
#print axioms SharedParity71.product_right
#print axioms SharedParity71.product_left
#print axioms SharedParity71.product_group
#print axioms SharedParity71.successor_bit
#print axioms SharedParity71.bit_sum
#print axioms SharedParity71.bit_product
#print axioms SharedParity71.twice_even
#print axioms SharedParity71.odd_boundary
#print axioms SharedParity71.shift_by_odd
#print axioms SharedParity71.extraction
#print axioms SharedParity71.sum_ext
#print axioms SharedParity71.sum_false
#print axioms SharedParity71.sum_both
#print axioms SharedParity71.column_sum
#print axioms SharedParity71.row_sum
#print axioms SharedParity71.matrix_swap
#print axioms SharedParity71.dot_sum
#print axioms SharedParity71.row_add_preserves
#print axioms SharedParity71.row_add_reflects
#print axioms SharedParity71.zero_outside
#print axioms SharedParity71.select_one
#print axioms SharedParity71.act_compose
#print axioms SharedParity71.inverse_recovers
#print axioms SharedParity71.solve_rows
#print axioms SharedParity71.unique_binary
#print axioms SharedParity71.reduce_sum
#print axioms SharedParity71.reduce_pick
#print axioms SharedParity71.signed_row
#print axioms SharedParity71.signed_decode
#print axioms SharedParity71.decode_from_windows
#print axioms SharedParity71.obstruction
#print axioms RoutedTree71.support_steps
#print axioms RoutedTree71.reach_size
#print axioms RoutedTree71.separate
#print axioms RoutedTree71.restore
#print axioms RoutedTree71.congruent_size
#print axioms RoutedTree71.before_count
#print axioms RoutedTree71.cut_conservation
#print axioms RoutedTree71.cut_exists
#print axioms RoutedTree71.merge_congruent
#print axioms RoutedTree71.transfer_apart
#print axioms RoutedTree71.balanced_tree
#print axioms RoutedTree71.count_arms
#print axioms RoutedTree71.doubling_price
#print axioms RoutedTree71.from_leaf
#print axioms RoutedTree71.finite_octant_bound
#print axioms RoutedTree71.octant_routing
