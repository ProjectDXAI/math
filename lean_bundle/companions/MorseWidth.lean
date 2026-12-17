/- A direct finite-width theorem for the Thue--Morse word.
   Five consecutive signs identify the parity of their starting index. Comparing
   two translates of a monochromatic progression across dyadic blocks would
   force the same five signs at opposite parities. -/
namespace MorseWidth

structure Coloring where
  atN : Nat → Bool
  even : ∀ u, atN (u*2) = atN u
  odd : ∀ u, atN (u*2+1) = !(atN u)

theorem parity_split : ∀ n : Nat, (∃ u, n=u*2) ∨ (∃ u, n=u*2+1)
  | 0 => Or.inl ⟨0,rfl⟩
  | n+1 => by
    cases parity_split n with
    | inl h => obtain ⟨u,e⟩:=h; exact Or.inr ⟨u,congrArg Nat.succ e⟩
    | inr h => obtain ⟨u,e⟩:=h; exact Or.inl ⟨u+1,(congrArg Nat.succ e).trans (Nat.succ_mul u 2).symm⟩

theorem left_distrib (a b : Nat) : ∀ c, a*(b+c)=a*b+a*c
  | 0 => rfl
  | c+1 => Eq.trans (congrArg (·+a) (left_distrib a b c)) (Nat.add_assoc _ _ _)
theorem right_distrib (a b c : Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b),left_distrib,Nat.mul_comm c a,Nat.mul_comm c b]
theorem mul_assoc (a b : Nat) : ∀ c, a*b*c=a*(b*c)
  | 0 => rfl
  | c+1 => Eq.trans (congrArg (·+a*b) (mul_assoc a b c)) (left_distrib a (b*c) b).symm

theorem no_equal_flip (a : Bool) : a ≠ !a := by cases a <;> intro h <;> cases h
theorem triple (t : Coloring) (n : Nat) (h : t.atN n=t.atN (n+1)) (j : t.atN (n+1)=t.atN (n+2)) : False := by
  cases parity_split n with
  | inl he =>
    obtain ⟨a,ha⟩:=he
    rw [ha,t.even,t.odd] at h
    exact no_equal_flip _ h
  | inr ho =>
    obtain ⟨a,ha⟩:=ho
    rw [ha] at j
    have e : a*2+1+1=(a+1)*2 := (Nat.succ_mul a 2).symm
    change t.atN (a*2+1+1)=t.atN ((a*2+1+1)+1) at j
    rw [e,t.even,t.odd] at j
    exact no_equal_flip _ j

def segment5 (t : Coloring) (u : Nat) :=
  [t.atN u,t.atN (u+1),t.atN (u+2),t.atN (u+3),t.atN (u+4)]

theorem patterns {a b c u v w : Bool} (h : [a,!a,b,!b,c]=[!u,v,!v,w,!w]) :
    a=b ∧ b=c := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> cases h
  all_goals exact ⟨rfl,rfl⟩

theorem even_segment (t : Coloring) (u : Nat) :
    segment5 t (u*2)=[t.atN u,!t.atN u,t.atN (u+1),!t.atN (u+1),t.atN (u+2)] := by
  have a : u*2+2=(u+1)*2 := (Nat.succ_mul _ _).symm
  have b : u*2+4=(u+2)*2 := Eq.trans (congrArg (·+2) a) (Nat.succ_mul _ _).symm
  change [t.atN (u*2),t.atN (u*2+1),t.atN (u*2+2),t.atN ((u*2+2)+1),t.atN (u*2+4)]=_
  rw [a,b,t.even,t.odd,t.even,t.odd,t.even]

theorem odd_segment (t : Coloring) (v : Nat) :
    segment5 t (v*2+1)=[!t.atN v,t.atN (v+1),!t.atN (v+1),t.atN (v+2),!t.atN (v+2)] := by
  have a : v*2+2=(v+1)*2 := (Nat.succ_mul _ _).symm
  have b : v*2+4=(v+2)*2 := Eq.trans (congrArg (·+2) a) (Nat.succ_mul _ _).symm
  change [t.atN (v*2+1),t.atN (v*2+2),t.atN ((v*2+2)+1),t.atN (v*2+4),t.atN ((v*2+4)+1)]=_
  rw [a,b,t.odd,t.even,t.odd,t.even,t.odd]

theorem incompatible_phases (t : Coloring) (u v : Nat) : segment5 t (u*2) ≠ segment5 t (v*2+1) := by
  intro h
  rw [even_segment,odd_segment] at h
  have eq:=patterns h
  exact triple t u eq.1 eq.2

theorem odd_displacement (t : Coloring) (start r : Nat) :
    segment5 t start ≠ segment5 t (start+(r*2+1)) := by
  intro same
  cases parity_split start with
  | inl h =>
    obtain ⟨u,hu⟩:=h
    rw [hu,← Nat.add_assoc,← right_distrib] at same
    exact incompatible_phases t u (u+r) same
  | inr h =>
    obtain ⟨u,hu⟩:=h
    have eq : (u*2+1)+(r*2+1)=(u+r+1)*2 := by
      rw [Nat.succ_mul,right_distrib,Nat.succ_add,← Nat.add_assoc]
    rw [hu,eq] at same
    exact incompatible_phases t (u+r+1) u same.symm

-- Low digits do not affect equality between the same residue in two dyadic blocks.
theorem half_below {x m : Nat} (bound : x*2 < m*2) : x<m := by
  apply Nat.lt_of_not_ge
  intro bad
  exact Nat.not_le_of_gt bound (Nat.mul_le_mul_right 2 bad)

theorem dyadic_equal (t : Coloring) : ∀ e u v r : Nat, r<2^e →
    (t.atN (u*2^e+r)=t.atN (v*2^e+r) ↔ t.atN u=t.atN v)
  | 0,u,v,r,hr => by
    have zz : r=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
    rw [zz,Nat.pow_zero,Nat.mul_one,Nat.mul_one,Nat.add_zero,Nat.add_zero]
  | e+1,u,v,r,hr => by
    cases parity_split r with
    | inl h =>
      obtain ⟨s,eq⟩:=h
      rw [eq] at hr
      change t.atN (u*(2^e*2)+r)=t.atN (v*(2^e*2)+r) ↔ _
      rw [eq,← mul_assoc,← mul_assoc,← right_distrib,← right_distrib,t.even,t.even]
      exact dyadic_equal t e u v s (half_below hr)
    | inr h =>
      obtain ⟨s,eq⟩:=h
      rw [eq] at hr
      change t.atN (u*(2^e*2)+r)=t.atN (v*(2^e*2)+r) ↔ _
      rw [eq,← Nat.add_assoc,← Nat.add_assoc,← mul_assoc,← mul_assoc,
          ← right_distrib,← right_distrib,t.odd,t.odd]
      have flip_eq (a b : Bool) : ((!a)=(!b)) ↔ a=b := by
        constructor
        · intro h; exact (Bool.not_not a).symm.trans ((congrArg Bool.not h).trans (Bool.not_not b))
        · exact congrArg Bool.not
      exact Iff.trans (flip_eq _ _) (dyadic_equal t e u v s (half_below (Nat.lt_trans (Nat.lt_succ_self _) hr)))

theorem euclidean_blocks (m : Nat) (pos : 0<m) : ∀ d, ∃ u r, r<m ∧ d=u*m+r
  | 0 => ⟨0,0,pos,(Nat.zero_mul m).symm⟩
  | d+1 => by
    obtain ⟨u,r,small,repr⟩:=euclidean_blocks m pos d
    cases Nat.lt_or_ge (r+1) m with
    | inl lt => exact ⟨u,r+1,lt,congrArg Nat.succ repr⟩
    | inr ge =>
      have eq:=Nat.le_antisymm small ge
      exact ⟨u+1,0,pos,(congrArg Nat.succ repr).trans ((congrArg (u*m+·) eq).trans (Nat.succ_mul u m).symm)⟩

def Mono (t : Coloring) (d c l : Nat) := ∀ i, i<l → t.atN (d+i*c)=t.atN d

-- A walk with step at most m visits every intervening m-block.
theorem first_cross {d c m target : Nat} (width : c ≤ m) (start : d<target+m) :
    ∀ j, target ≤ d+j*c → ∃ i, i ≤ j ∧ target ≤ d+i*c ∧ d+i*c<target+m
  | 0,hi => ⟨0,Nat.le_refl _,hi,by rw [Nat.zero_mul,Nat.add_zero]; exact start⟩
  | j+1,hi => by
    cases Nat.lt_or_ge (d+j*c) target with
    | inr prev =>
      obtain ⟨i,le,lo,up⟩:=first_cross width start j prev
      exact ⟨i,Nat.le.step le,lo,up⟩
    | inl prev =>
      refine ⟨j+1,Nat.le_refl _,hi,?_⟩
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right prev c) (Nat.add_le_add_left width target)

theorem four_blocks : ∀ z : Nat, 4*(z+5) ≤ (z+4)*5
  | 0 => Nat.le_refl 20
  | z+1 => by
    change 4*((z+5)+1) ≤ ((z+4)+1)*5
    rw [Nat.mul_succ 4 (z+5),Nat.succ_mul (z+4) 5]
    exact Nat.add_le_add (four_blocks z) (Nat.le.step (Nat.le_refl 4))

theorem bound_remainder {x r m : Nat} (h : x+r<x+m) : r<m := by
  rw [Nat.add_comm x r,Nat.add_comm x m] at h
  exact Nat.lt_of_add_lt_add_right h

theorem odd_block_conflict {m c len last : Nat} (t : Coloring) (e d s : Nat) (dyadic : m=2^e)
    (isOdd : c=s*2+1) (high : c ≤ m) (pos : 0<m) (cover : 4*m ≤ last*c)
    (endRoom : last+m<len) : ¬ Mono t d c len := by
  intro mono
  obtain ⟨u,r,rsmall,base⟩:=euclidean_blocks m pos d
  have agreement (i : Nat) (hi : i≤4) : t.atN (u+i)=t.atN ((u+c)+i) := by
    have upper : u*m ≤ (u+i)*m := Nat.mul_le_mul_right m (Nat.le_add_right u i)
    have origin : d < (u+i)*m+m := by
      rw [base]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left rsmall _) (Nat.add_le_add_right upper m)
    have reaches : (u+i)*m ≤ d+last*c := by
      rw [right_distrib,base]
      exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_trans (Nat.mul_le_mul_right m hi) cover)
    obtain ⟨j,jle,hlo,hup⟩:=first_cross high origin last reaches
    obtain ⟨res,split⟩:=Nat.le.dest hlo
    rw [← split] at hup
    have small := bound_remainder hup
    have jmem := Nat.lt_of_le_of_lt (Nat.add_le_add_right jle m) endRoom
    have cmp := (mono j (Nat.lt_of_le_of_lt (Nat.le_add_right j m) jmem)).trans (mono (j+m) jmem).symm
    have shifted : d+(j+m)*c = ((u+i)+c)*m+res := by
      rw [right_distrib j m,← Nat.add_assoc,← split,right_distrib (u+i) c,
          Nat.add_right_comm ((u+i)*m) res, Nat.mul_comm m c]
    rw [← split,shifted,dyadic] at cmp
    rw [dyadic] at small
    rw [← Nat.add_right_comm u i c]
    exact (dyadic_equal t e (u+i) ((u+i)+c) res small).mp cmp
  have z0:=agreement 0 (Nat.zero_le 4)
  have z1:=agreement 1 (Nat.le_of_ble_eq_true rfl)
  have z2:=agreement 2 (Nat.le_of_ble_eq_true rfl)
  have z3:=agreement 3 (Nat.le_of_ble_eq_true rfl)
  have z4:=agreement 4 (Nat.le_refl 4)
  have same : segment5 t u=segment5 t (u+c) := by
    unfold segment5
    change t.atN u=t.atN (u+c) at z0
    rw [z0,z1,z2,z3,z4]
  rw [isOdd] at same
  exact odd_displacement t u s same

theorem large_odd {m c : Nat} (t : Coloring) (e d s : Nat) (dyadic : m=2^e)
    (isOdd : c=s*2+1) (low : 5 ≤ c) (high : c ≤ m) : ¬ Mono t d c (m+m) := by
  obtain ⟨z,repr⟩:=Nat.le.dest (Nat.le_trans low high)
  have mz : z+5=m := (Nat.add_comm z 5).trans repr
  have last : z+4<m := mz ▸ Nat.lt_succ_self (z+4)
  have cover : 4*m ≤ (z+4)*c := mz ▸ Nat.le_trans (four_blocks z) (Nat.mul_le_mul_left _ low)
  exact odd_block_conflict t e d s dyadic isOdd high
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 4) (Nat.le_trans low high)) cover (Nat.add_lt_add_right last m)

theorem halve_step (t : Coloring) (d s len : Nat) (mono : Mono t d (s*2) len) :
    ∃ u, Mono t u s len := by
  cases parity_split d with
  | inl he =>
    obtain ⟨u,eq⟩:=he
    refine ⟨u,?_⟩
    intro j hj
    have one:=mono j hj
    rw [eq,← mul_assoc,← right_distrib,t.even,t.even] at one
    exact one
  | inr ho =>
    obtain ⟨u,eq⟩:=ho
    refine ⟨u,?_⟩
    intro j hj
    have one:=mono j hj
    rw [eq,← mul_assoc,Nat.succ_add,← right_distrib,t.odd,t.odd] at one
    exact (Bool.not_not _).symm.trans ((congrArg Bool.not one).trans (Bool.not_not _))

theorem no_long_progression (t : Coloring) {m : Nat} (e : Nat) (dyadic : m=2^e) (room : 8≤m) :
    ∀ c, 0<c → c≤m → ∀ d, ¬ Mono t d c (m+m) := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro positive high d mono
    have length : 16≤m+m := Nat.add_le_add room room
    cases parity_split c with
    | inl h =>
      obtain ⟨s,eq⟩:=h
      cases s with
      | zero => rw [eq] at positive; exact Nat.not_lt_zero _ positive
      | succ a =>
        have smaller : a+1<c := by
          rw [eq,Nat.mul_two]
          exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ a)
        rw [eq] at mono
        obtain ⟨u,halved⟩:=halve_step t d (a+1) (m+m) mono
        exact ih (a+1) smaller (Nat.zero_lt_succ a) (Nat.le_trans (Nat.le_of_lt smaller) high) u halved
    | inr h =>
      obtain ⟨s,eq⟩:=h
      cases s with
      | zero =>
        rw [eq] at mono
        exact (odd_block_conflict (m:=1) (c:=1) (last:=4) t 0 d 0 rfl rfl
          (Nat.le_refl 1) (Nat.zero_lt_succ 0) (Nat.le_refl 4)
          (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true (rfl : Nat.ble 6 16=true)) length)) mono
      | succ s =>
        cases s with
        | zero =>
          rw [eq] at mono
          exact (odd_block_conflict (m:=4) (c:=3) (last:=6) t 2 d 1 rfl rfl
            (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ 3) (Nat.le_of_ble_eq_true rfl)
            (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true (rfl : Nat.ble 11 16=true)) length)) mono
        | succ a =>
          have step : 5≤c := by
            rw [eq,Nat.succ_mul,Nat.succ_mul]
            exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))
          exact large_odd t e d (a+2) dyadic eq step high mono

def inc : List Bool → List Bool
  | [] => [true]
  | false::tail => true::tail
  | true::tail => false::inc tail
def evenDigits : List Bool → List Bool
  | [] => []
  | b::tail => false::b::tail
def digits : Nat → List Bool
  | 0 => []
  | n+1 => inc (digits n)
def digitParity : List Bool → Bool
  | [] => false
  | false::tail => digitParity tail
  | true::tail => !(digitParity tail)

theorem inc_even (bits : List Bool) : inc (evenDigits bits)=true::bits := by cases bits <;> rfl
theorem inc_odd (bits : List Bool) : inc (true::bits)=evenDigits (inc bits) := by
  cases bits with
  | nil => rfl
  | cons b tail => cases b <;> rfl
theorem digits_double : ∀ n, digits (n*2)=evenDigits (digits n)
  | 0 => rfl
  | n+1 => by
    rw [Nat.succ_mul]
    change inc (inc (digits (n*2))) = evenDigits (inc (digits n))
    rw [digits_double n,inc_even,inc_odd]

def thue : Coloring where
  atN n := digitParity (digits n)
  even u := by
    rw [digits_double]
    cases digits u <;> rfl
  odd u := by
    change digitParity (inc (digits (u*2)))=_
    rw [digits_double,inc_even]
    rfl

theorem duplicate_integer_sheet (e b : Nat) (small : b<2^e) :
    thue.atN ((2^e+1)*b)=false := by
  rw [Nat.succ_mul,Nat.mul_comm (2^e) b]
  have h:=dyadic_equal thue e b 0 b small
  rw [Nat.zero_mul,Nat.zero_add] at h
  change (thue.atN (b*2^e+b)=thue.atN b ↔ thue.atN b=false) at h
  cases pb : thue.atN b with
  | false => exact (h.mpr pb).trans pb
  | true =>
    cases out : thue.atN (b*2^e+b) with
    | false => rfl
    | true => exact Bool.noConfusion (pb.symm.trans (h.mp (out.trans pb.symm)))

def bounded : Nat → (Nat → Bool) → Bool
  | 0,_ => true
  | n+1,f => bounded n f && f n

theorem all_bounded {f : Nat → Bool} : ∀ n, (∀ i, i<n → f i=true) → bounded n f=true
  | 0,_ => rfl
  | n+1,h => by
    change (bounded n f && f n)=true
    rw [all_bounded n (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))),h n (Nat.lt_succ_self n)]
    rfl

theorem and_parts {a b : Bool} (h : (a&&b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl,rfl⟩

theorem bounded_at {f : Nat → Bool} : ∀ n, bounded n f=true → ∀ i, i<n → f i=true
  | 0,_,i,hi => False.elim (Nat.not_lt_zero i hi)
  | n+1,h,i,hi => by
    have pair:=and_parts h
    cases Nat.lt_or_ge i n with
    | inl lt => exact bounded_at n pair.1 i lt
    | inr le => exact (Nat.le_antisymm (Nat.le_of_lt_succ hi) le).symm ▸ pair.2

def smallTest (m : Nat) :=
  let w:=m+m
  bounded (w*m) fun d => bounded m fun a =>
    Nat.ble (w*m) ((w-1)*(a+1)+d) ||
    !(bounded w (fun j => thue.atN (d+j*(a+1)) == thue.atN d))

theorem small_bounds : smallTest 1=true ∧ smallTest 2=true ∧ smallTest 4=true :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem affine_step_budget {m c d : Nat} (wpos : 0<m) (fit : (m+m-1)*c+d<(m+m)*m) :
    c ≤ m := by
  apply Nat.le_of_not_lt
  intro bigger
  cases m with
  | zero => exact Nat.not_lt_zero _ wpos
  | succ a =>
    have size : (a+1)+(a+1)-1 = (a+1)+a := rfl
    have h1 := Nat.mul_le_mul_left ((a+1)+a) bigger
    have comm : ((a+1)+a)*(a+1+1) = ((a+1)+a)*(a+1)+((a+1)+a) := rfl
    have h2 : ((a+1)+(a+1))*(a+1) ≤ ((a+1)+a)*(a+1+1) := by
      change (((a+1)+a)+1)*(a+1) ≤ _
      rw [Nat.succ_mul,comm]
      exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    rw [size] at fit
    exact Nat.not_le_of_gt fit (Nat.le_trans h2 (Nat.le_trans h1 (Nat.le_add_right _ _)))


theorem small_width (m : Nat) (positive : 0<m) (test : smallTest m=true) (c d : Nat)
    (stepPos : 0<c) (mc : Mono thue d c (m+m)) : (m+m)*m ≤ (m+m-1)*c+d := by
  apply Nat.le_of_not_lt
  intro fit
  have bound:=affine_step_budget positive fit
  cases c with
  | zero => exact Nat.not_lt_zero _ stepPos
  | succ a =>
    have dlt:=Nat.lt_of_le_of_lt (Nat.le_add_left d ((m+m-1)*(a+1))) fit
    have row:=bounded_at _ test d dlt
    have cell:=bounded_at _ row a bound
    have same : bounded (m+m) (fun j => thue.atN (d+j*(a+1)) == thue.atN d)=true := by
      apply all_bounded
      intro j hj
      rw [mc j hj]
      cases thue.atN d <;> rfl
    change (Nat.ble ((m+m)*m) ((m+m-1)*(a+1)+d) || !bounded (m+m) _) = true at cell
    rw [same] at cell
    cases h : Nat.ble ((m+m)*m) ((m+m-1)*(a+1)+d) with
    | false => rw [h] at cell; cases cell
    | true => exact Nat.not_le_of_gt fit (Nat.le_of_ble_eq_true h)

theorem affine_endpoint_optimal (e c d : Nat) (positive : 0<c)
    (mc : Mono thue d c (2^e+2^e)) : (2^e+2^e)*2^e ≤ (2^e+2^e-1)*c+d := by
  cases e with
  | zero => exact small_width 1 (Nat.zero_lt_succ 0) small_bounds.1 c d positive mc
  | succ e =>
    cases e with
    | zero => exact small_width 2 (Nat.zero_lt_succ 1) small_bounds.2.1 c d positive mc
    | succ e =>
      cases e with
      | zero => exact small_width 4 (Nat.zero_lt_succ 3) small_bounds.2.2 c d positive mc
      | succ u =>
        let m:=2^(u+3)
        have expLe : 3≤u+3 := Nat.le_add_left 3 u
        have room : 8≤m := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) expLe
        apply Nat.le_of_not_lt
        intro fit
        have small:=affine_step_budget (Nat.two_pow_pos (u+3)) fit
        exact no_long_progression thue (u+3) rfl room c positive small d mc

def wordValue : List Bool → Nat
  | [] => 0
  | false::xs => wordValue xs*2
  | true::xs => wordValue xs*2+1
theorem inc_value : ∀ xs, wordValue (inc xs)=wordValue xs+1
  | [] => rfl
  | false::_ => rfl
  | true::xs => by
    change wordValue (inc xs)*2=(wordValue xs*2+1)+1
    rw [inc_value xs,Nat.succ_mul]

theorem binary_value : ∀ n, wordValue (digits n)=n
  | 0 => rfl
  | n+1 => (inc_value (digits n)).trans (congrArg Nat.succ (binary_value n))

theorem powers_add (a e : Nat) : ∀ j, a^(e+j)=a^e*a^j
  | 0 => (Nat.mul_one _).symm
  | j+1 => (congrArg (·*a) (powers_add a e j)).trans (mul_assoc _ _ _)

theorem affine_binary_width (e c d : Nat) (positive : 0<c)
    (mono : Mono thue d c (2^(e+1))) :
    2^((e+1)+e) ≤ (2^(e+1)-1)*c+d := by
  rw [powers_add,Nat.pow_succ 2 e,Nat.mul_two] 
  rw [Nat.pow_succ 2 e,Nat.mul_two] at mono
  exact affine_endpoint_optimal e c d positive mono

theorem duplicate_fits (w b : Nat) (small : b<w) : (w+1)*b<w*w := by
  rw [Nat.succ_mul,Nat.mul_comm w b]
  have less := Nat.add_lt_add_left small (b*w)
  have next : b*w+w=(b+1)*w := (Nat.succ_mul b w).symm
  exact Nat.lt_of_lt_of_le less (next.symm ▸ Nat.mul_le_mul_right w small)


-- Exact minimum endpoint and least step for long monochromatic progressions.
def natBit : Bool → Nat | false => 0 | true => 1
def widthBit : Nat → Bool | 0 => false | n+1 => !(widthBit n)
def blockRest (m r : Nat) : Bool → Nat | false => r | true => m+r

theorem cancel_left_sum : ∀ a b c : Nat, a+b=a+c → b=c
  | 0,b,c,h => by rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | a+1,b,c,h => by rw [Nat.succ_add,Nat.succ_add] at h; exact cancel_left_sum a b c (Nat.succ.inj h)

theorem residue_unique {u v r s m : Nat} (small : r<m) (small' : s<m) (eq : u*m+r=v*m+s) : r=s := by
  have quotient_le (i j a b : Nat) (lo : a<m) (same : i*m+a=j*m+b) : j≤i := by
    apply Nat.le_of_not_lt
    intro lt
    have below : i*m+a < (i+1)*m := (Nat.succ_mul i m).symm ▸ Nat.add_lt_add_left lo (i*m)
    have above := Nat.le_trans (Nat.mul_le_mul_right m lt) (Nat.le_add_right (j*m) b)
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le below above) same
  have same := Nat.le_antisymm (quotient_le v u s r small' eq.symm) (quotient_le u v r s small eq)
  cases same
  exact cancel_left_sum _ _ _ eq

theorem parity_decomposition (n : Nat) : ∃ v b, n=v*2+natBit b := by
  cases parity_split n with
  | inl e => obtain ⟨v,h⟩:=e; exact ⟨v,false,h⟩
  | inr e => obtain ⟨v,h⟩:=e; exact ⟨v,true,h⟩

theorem doubled_block (q m r : Nat) (b : Bool) :
    (q*2+natBit b)*m+r=q*(m*2)+blockRest m r b := by
  cases b with
  | false =>
    change q*2*m+r=q*(m*2)+r
    rw [mul_assoc,Nat.mul_comm 2 m]
  | true =>
    change (q*2+1)*m+r=q*(m*2)+(m+r)
    rw [Nat.succ_mul,mul_assoc,Nat.mul_comm 2 m,Nat.add_assoc]

theorem add_two_odd (q s : Nat) : (q*2+1)+(s*2+1)=(q+s+1)*2 := by
  rw [Nat.succ_mul,right_distrib,Nat.succ_add,← Nat.add_assoc]

theorem lift_residue {d c m j u r : Nat} (s : Nat) (odd : c=s*2+1)
    (jmem : j<m) (original : d+j*c=u*m+r) (wanted : Bool) :
    ∃ i q, i<m*2 ∧ d+i*c=q*(m*2)+blockRest m r wanted := by
  have old : j<m*2 := (Nat.mul_two m).symm ▸ Nat.lt_of_lt_of_le jmem (Nat.le_add_right m m)
  have shifted : j+m<m*2 := (Nat.mul_two m).symm ▸ Nat.add_lt_add_right jmem m
  have newEq : d+(j+m)*c=(u+c)*m+r := by
    rw [right_distrib j m,← Nat.add_assoc,original,Nat.add_right_comm (u*m) r,
        right_distrib u c,Nat.mul_comm m c]
  obtain ⟨v,bit,split⟩:=parity_decomposition u
  cases bit with
  | false =>
    change u=v*2 at split
    cases wanted with
    | false =>
      exact ⟨j,v,old,original.trans ((congrArg (fun z => z*m+r) split).trans (doubled_block v m r false))⟩
    | true =>
      have next : u+c=(v+s)*2+natBit true := by rw [split,odd,right_distrib]; rfl
      exact ⟨j+m,v+s,shifted,newEq.trans ((congrArg (fun z => z*m+r) next).trans (doubled_block _ m r true))⟩
  | true =>
    change u=v*2+1 at split
    cases wanted with
    | true =>
      exact ⟨j,v,old,original.trans ((congrArg (fun z => z*m+r) split).trans (doubled_block v m r true))⟩
    | false =>
      have next : u+c=(v+s+1)*2+natBit false := by rw [split,odd,add_two_odd]; rfl
      exact ⟨j+m,v+s+1,shifted,newEq.trans ((congrArg (fun z => z*m+r) next).trans (doubled_block _ m r false))⟩

theorem odd_visits_every_residue (d s : Nat) : ∀ k r, r<2^k →
    ∃ j q, j<2^k ∧ d+j*(s*2+1)=q*2^k+r
  | 0,r,h => by
    have eq:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    cases eq
    exact ⟨0,d,Nat.le_refl 1,by rw [Nat.zero_mul,Nat.add_zero,Nat.pow_zero,Nat.mul_one,Nat.add_zero]⟩
  | k+1,r,h => by
    cases Nat.lt_or_ge r (2^k) with
    | inl low =>
      obtain ⟨j,q,small,eq⟩:=odd_visits_every_residue d s k r low
      exact lift_residue s rfl small eq false
    | inr high =>
      obtain ⟨v,eq⟩:=Nat.le.dest high
      rw [← eq,Nat.pow_succ,Nat.mul_two] at h
      have low:=bound_remainder h
      obtain ⟨j,q,small,base⟩:=odd_visits_every_residue d s k v low
      rw [← eq]
      exact lift_residue s rfl small base true

theorem xor_from_test (a b c : Bool) (law : c=b ↔ a=false) : c=(a ^^ b) := by
  cases a with
  | false =>
    have eq:=law.mpr rfl
    cases eq
    cases b <;> rfl
  | true =>
    cases b <;> cases c
    · exact Bool.noConfusion (law.mp rfl)
    · rfl
    · rfl
    · exact Bool.noConfusion (law.mp rfl)

theorem thue_block (k u r : Nat) (small : r<2^k) :
    thue.atN (u*2^k+r)=(thue.atN u ^^ thue.atN r) := by
  have h:=dyadic_equal thue k u 0 r small
  rw [Nat.zero_mul,Nat.zero_add] at h
  exact xor_from_test _ _ _ h

theorem xor_left_injective (b x y : Bool) (h : (b ^^ x)=(b ^^ y)) : x=y := by
  cases b <;> cases x <;> cases y <;> cases h <;> rfl

theorem terminal_defect (k d s r last : Nat) (width : last+1=2^k)
    (inside : r+(s*2+1)<2^k) (bad : thue.atN r≠thue.atN (r+(s*2+1)))
    (mono : Mono thue d (s*2+1) (2^k)) :
    ∃ q, d+last*(s*2+1)=q*2^k+r := by
  have rsmall:=Nat.lt_of_le_of_lt (Nat.le_add_right r (s*2+1)) inside
  obtain ⟨j,q,jmem,eq⟩:=odd_visits_every_residue d s k r rsmall
  cases Nat.lt_or_ge j last with
  | inr larger =>
    rw [← width] at jmem
    have same:=Nat.le_antisymm (Nat.le_of_lt_succ jmem) larger
    exact ⟨q,same ▸ eq⟩
  | inl before =>
    have jnext : j+1<2^k := width ▸ Nat.succ_lt_succ before
    have h:=(mono j jmem).trans (mono (j+1) jnext).symm
    rw [Nat.succ_mul,← Nat.add_assoc,eq,Nat.add_assoc] at h
    rw [thue_block _ _ _ rsmall,thue_block _ _ _ inside] at h
    exact False.elim (bad (xor_left_injective _ _ _ h))

theorem double_cancel {a b : Nat} (h : a*2=b*2) : a=b := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro lt
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1))
      ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right 2 lt)) h.symm
  · apply Nat.le_of_not_lt
    intro lt
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1))
      ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right 2 lt)) h

theorem even_ne_odd (a b : Nat) : a*2≠b*2+1 := by
  intro eq
  cases Nat.lt_or_ge b a with
  | inl lt =>
    have le:=Nat.mul_le_mul_right 2 lt
    rw [Nat.succ_mul,eq] at le
    exact Nat.not_succ_le_self _ le
  | inr le => exact Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.mul_le_mul_right 2 le)) eq

theorem comp_step_right (a b : Nat) : a*2+(b*2+1)+1=(a+b+1)*2 := by
  rw [Nat.succ_mul (a+b),right_distrib]
  rfl
theorem comp_step_left (a b : Nat) : (a*2+1)+b*2+1=(a+b+1)*2 := by
  rw [Nat.succ_add, Nat.succ_mul (a+b),right_distrib]

theorem complement_color : ∀ k u v, u+v+1=2^k → thue.atN v=(widthBit k ^^ thue.atN u)
  | 0,u,v,eq => by
    have z : u+v=0 := Nat.succ.inj eq
    have uz:=Nat.eq_zero_of_le_zero (z ▸ Nat.le_add_right u v)
    have vz:=Nat.eq_zero_of_le_zero (z ▸ Nat.le_add_left v u)
    rw [uz,vz]
    rfl
  | k+1,u,v,eq => by
    cases parity_split u with
    | inl left =>
      obtain ⟨a,ua⟩:=left
      cases parity_split v with
      | inl right =>
        obtain ⟨b,vb⟩:=right
        rw [ua,vb,← right_distrib] at eq
        exact False.elim (even_ne_odd (2^k) (a+b) eq.symm)
      | inr right =>
        obtain ⟨b,vb⟩:=right
        rw [ua,vb,comp_step_right] at eq
        have below:=complement_color k a b (double_cancel eq)
        rw [ua,vb,thue.even,thue.odd,below]
        change (!(widthBit k ^^ thue.atN a))=(!(widthBit k) ^^ thue.atN a)
        cases widthBit k <;> cases thue.atN a <;> rfl
    | inr left =>
      obtain ⟨a,ua⟩:=left
      cases parity_split v with
      | inl right =>
        obtain ⟨b,vb⟩:=right
        rw [ua,vb,comp_step_left] at eq
        have below:=complement_color k a b (double_cancel eq)
        rw [ua,vb,thue.odd,thue.even,below]
        change (widthBit k ^^ thue.atN a)=(!(widthBit k) ^^ !(thue.atN a))
        cases widthBit k <;> cases thue.atN a <;> rfl
      | inr right =>
        obtain ⟨b,vb⟩:=right
        rw [ua,vb,add_two_odd] at eq
        exact False.elim (even_ne_odd (2^k) (a+b+1) eq.symm)

theorem only_terminal_defect {k d s last q p : Nat} (width : last+1=2^k)
    (mono : Mono thue d (s*2+1) (2^k)) (psmall : p<2^k)
    (terminal : d+last*(s*2+1)=q*2^k+p) {r : Nat} (within : r+(s*2+1)<2^k)
    (bad : thue.atN r≠thue.atN (r+(s*2+1))) : r=p := by
  obtain ⟨v,h⟩:=terminal_defect k d s r last width within bad mono
  exact residue_unique (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) within) psmall (h.symm.trans terminal)

theorem short_residue_gap {k d s last gap : Nat} (width : last+1=2^k)
    (room : (s*2+1)+gap=2^k) (mono : Mono thue d (s*2+1) (2^k)) : gap≤9 := by
  apply Nat.le_of_not_lt
  intro long
  obtain ⟨q,p,psmall,terminal⟩:=euclidean_blocks (2^k) (Nat.two_pow_pos _) (d+last*(s*2+1))
  have localEq (r : Nat) (rsmall : r<gap) (away : r≠p) : thue.atN r=thue.atN (r+(s*2+1)) := by
    cases Bool.decEq (thue.atN r) (thue.atN (r+(s*2+1))) with
    | isTrue h => exact h
    | isFalse h =>
      have within : r+(s*2+1)<2^k := by
        rw [Nat.add_comm,← room]
        exact Nat.add_lt_add_left rsmall _
      exact False.elim (away (only_terminal_defect width mono psmall terminal within h))
  have collision (b : Nat) (fit : b+4<gap) (away : ∀ i, i<5 → b+i≠p) : False := by
    have agree (i) (hi : i<5) : thue.atN (b+i)=thue.atN ((b+(s*2+1))+i) := by
      rw [Nat.add_right_comm b (s*2+1)]
      exact localEq _ (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ hi) b) fit) (away i hi)
    have zero:=agree 0 (Nat.le_of_ble_eq_true rfl)
    change thue.atN b=thue.atN (b+(s*2+1)) at zero
    apply odd_displacement thue b s
    unfold segment5
    rw [zero,agree 1 (Nat.le_of_ble_eq_true rfl),agree 2 (Nat.le_of_ble_eq_true rfl),
        agree 3 (Nat.le_of_ble_eq_true rfl),agree 4 (Nat.le_refl 5)]
  cases Nat.lt_or_ge p 5 with
  | inl small =>
    exact collision 5 long (fun i _ => Nat.ne_of_gt (Nat.lt_of_lt_of_le small (Nat.le_add_right 5 i)))
  | inr large =>
    apply collision 0 (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true (rfl : Nat.ble 4 9=true)) long)
    intro i hi
    rw [Nat.zero_add]
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hi large)

inductive GapProfile : Bool → Nat → Nat → Prop where
  | evenOne (p : Nat) : GapProfile false 1 p
  | oddOne : GapProfile true 1 0
  | oddThree : GapProfile true 3 1
  | oddFive : GapProfile true 5 2

def finiteDefect (phase : Bool) (r v : Nat) := thue.atN r != (phase ^^ thue.atN v)

theorem unequal_of_defect (p : Bool) (r v : Nat) (h : finiteDefect p r v=true) :
    thue.atN r≠(p ^^ thue.atN v) := by
  intro identical
  unfold finiteDefect at h
  rw [identical] at h
  have identicalBit (a : Bool) : (a != a)=false := by cases a <;> rfl
  rw [identicalBit] at h
  cases h

theorem small_gap_profile : ∀ t, t≤4 → ∀ phase p,
    (∀ r v, r+v+1=t*2+1 → finiteDefect phase r v=true → p=r) → GapProfile phase (t*2+1) p
  | 0,_,false,p,_ => GapProfile.evenOne p
  | 0,_,true,p,h => by
    have eq:=h 0 0 rfl rfl
    rw [eq]
    exact GapProfile.oddOne
  | 1,_,false,p,h => by
    have eq := (h 0 2 rfl rfl).symm.trans (h 2 0 rfl rfl)
    exact False.elim (Nat.ne_of_lt (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 2=true)) eq)
  | 1,_,true,p,h => by
    have eq:=h 1 1 rfl rfl
    rw [eq]
    exact GapProfile.oddThree
  | 2,_,false,p,h => by
    have eq := (h 0 4 rfl rfl).symm.trans (h 1 3 rfl rfl)
    exact False.elim (Nat.ne_of_lt (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 1=true)) eq)
  | 2,_,true,p,h => by
    have eq:=h 2 2 rfl rfl
    rw [eq]
    exact GapProfile.oddFive
  | 3,_,false,p,h => by
    have eq := (h 1 5 rfl rfl).symm.trans (h 5 1 rfl rfl)
    exact False.elim (Nat.ne_of_lt (Nat.le_of_ble_eq_true (rfl : Nat.ble 2 5=true)) eq)
  | 3,_,true,p,h => by
    have eq := (h 0 6 rfl rfl).symm.trans (h 2 4 rfl rfl)
    exact False.elim (Nat.ne_of_lt (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 2=true)) eq)
  | 4,_,false,p,h => by
    have eq := (h 0 8 rfl rfl).symm.trans (h 2 6 rfl rfl)
    exact False.elim (Nat.ne_of_lt (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 2=true)) eq)
  | 4,_,true,p,h => by
    have eq := (h 1 7 rfl rfl).symm.trans (h 3 5 rfl rfl)
    exact False.elim (Nat.ne_of_lt (Nat.le_of_ble_eq_true (rfl : Nat.ble 2 3=true)) eq)
  | t+5,h,_,_,_ => False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 t)) h)

theorem last_profile {k d s last gap p q : Nat} (width : last+1=2^(k+1))
    (room : (s*2+1)+gap=2^(k+1)) (mono : Mono thue d (s*2+1) (2^(k+1)))
    (psmall : p<2^(k+1)) (terminal : d+last*(s*2+1)=q*2^(k+1)+p) :
    GapProfile (widthBit (k+1)) gap p := by
  have short:=short_residue_gap width room mono
  cases parity_split gap with
  | inl even =>
    obtain ⟨v,eq⟩:=even
    rw [eq,Nat.succ_add,← right_distrib] at room
    exact False.elim (even_ne_odd (2^k) (s+v) room.symm)
  | inr odd =>
    obtain ⟨v,eq⟩:=odd
    have vsmall : v≤4 := by
      apply Nat.le_of_not_lt
      intro big
      have scale:=Nat.succ_le_succ (Nat.mul_le_mul_right 2 big)
      rw [eq] at short
      exact Nat.not_le_of_gt (Nat.le_of_ble_eq_true (rfl : Nat.ble 10 11=true)) (Nat.le_trans scale short)
    rw [eq]
    apply small_gap_profile v vsmall
    intro r z complement mismatch
    have both : r+z+1=gap := complement.trans eq.symm
    have rsmall : r<gap := both ▸ Nat.lt_succ_of_le (Nat.le_add_right r z)
    have inside : r+(s*2+1)<2^(k+1) :=
      (Nat.add_comm _ _).symm ▸ room ▸ (Nat.add_lt_add_left rsmall (s*2+1))
    have reflected : z+(r+(s*2+1))+1=2^(k+1) := by
      calc z+(r+(s*2+1))+1 = (s*2+1)+(r+z+1) := by
             rw [← Nat.add_assoc,Nat.add_comm (z+r) (s*2+1),Nat.add_comm z r,Nat.add_assoc]
           _ = 2^(k+1) := (congrArg ((s*2+1)+·) both).trans room
    have neq := unequal_of_defect _ _ _ mismatch
    rw [← complement_color (k+1) z (r+(s*2+1)) reflected] at neq
    exact (only_terminal_defect width mono psmall terminal inside neq).symm

theorem cancel_right_sum {a b t : Nat} (h : a+t=b+t) : a=b := by
  rw [Nat.add_comm a t,Nat.add_comm b t] at h
  exact cancel_left_sum _ _ _ h

theorem rotate_endpoint (last c d gap : Nat) (sum : c+gap=last) :
    d+last*(c+1)=c*(last+1)+(d+gap) := by
  rw [Nat.mul_succ last c,Nat.mul_succ c last,Nat.mul_comm last c]
  calc d+(c*last+last)=d+(c*last+(c+gap)) := congrArg (fun v => d+(c*last+v)) sum.symm
       _=(c*last+c)+(d+gap) := by
         rw [← Nat.add_assoc (c*last) c,Nat.add_left_comm]

theorem offset_from_last {last c d gap p q : Nat} (positive : 0<c) (room : c+gap=last+1)
    (psmall : p<last+1) (terminal : d+last*c=q*(last+1)+p) :
    ∃ j, d+gap=j*(last+1)+p := by
  cases c with
  | zero => exact False.elim (Nat.not_lt_zero _ positive)
  | succ c =>
    rw [Nat.succ_add] at room
    have law:=rotate_endpoint last c d gap (Nat.succ.inj room)
    obtain ⟨j,r,h,eq⟩:=euclidean_blocks (last+1) (Nat.zero_lt_succ _) (d+gap)
    rw [eq,← Nat.add_assoc,← right_distrib] at law
    have same:=residue_unique h psmall (law.symm.trans terminal)
    exact ⟨j,same ▸ eq⟩

theorem before_multiple_color {k x p j : Nat} (small : p<2^k) (eq : x+(p+1)=(j+1)*2^k) :
    thue.atN x=(thue.atN j ^^ (widthBit k ^^ thue.atN p)) := by
  obtain ⟨r,fill⟩:=Nat.le.dest small
  have comp : p+r+1=2^k := (Nat.succ_add p r).symm.trans fill
  have rsmall : r<2^k := comp ▸ Nat.lt_succ_of_le (Nat.le_add_left r p)
  have z : x=j*2^k+r := by
    apply cancel_right_sum (t:=p+1)
    rw [eq,Nat.succ_mul,Nat.add_assoc,Nat.add_comm r (p+1),fill]
  rw [z,thue_block _ _ _ rsmall,complement_color k p r comp]

theorem common_phase (a b c d p : Bool)
    (h : (a ^^ (p ^^ b))=(c ^^ (p ^^ d))) : (a ^^ b)=(c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases h <;> rfl

theorem early_mismatch {k d c g p j i : Nat} (step : c+g=2^k)
    (start : d+(p+1)=(j+1)*2^k) (small : p+i*g<2^k) (index : i<2^k)
    (different : (thue.atN (j+i) ^^ thue.atN (p+i*g))≠(thue.atN j ^^ thue.atN p)) :
    ¬ Mono thue d c (2^k) := by
  intro mono
  have base:=before_multiple_color (Nat.lt_of_le_of_lt (Nat.le_add_right p (i*g)) small) start
  have moved : (d+i*c)+(p+i*g+1)=(j+i+1)*2^k := by
    calc (d+i*c)+(p+i*g+1)=(d+(p+1))+(i*c+i*g) := by
           change ((d+i*c)+(p+i*g))+1=((d+p)+1)+(i*c+i*g)
           rw [Nat.succ_add]
           apply congrArg Nat.succ
           rw [Nat.add_assoc,← Nat.add_assoc (i*c) p,Nat.add_comm (i*c) p,Nat.add_assoc p,← Nat.add_assoc]
         _=(j+i+1)*2^k := by
           rw [start,← left_distrib,step,← right_distrib,Nat.succ_add]
  have next:=before_multiple_color small moved
  have same:=mono i index
  rw [next,base] at same
  exact different (common_phase _ _ _ _ _ same)

def firstBound (phase : Bool) (last : Nat) := bif phase then last*(last+1) else last*last
theorem first_le_width (phase : Bool) (last : Nat) : firstBound phase last≤last*(last+1) := by
  cases phase with
  | false => exact Nat.mul_le_mul_left last (Nat.le_succ last)
  | true => exact Nat.le_refl _

theorem start_block_limit {last c d gap h j : Nat} (step : c+gap=last+1)
    (smallH : h+1≤gap) (start : d+(h+1)=j*(last+1))
    (fit : last*c+d<last*(last+1)) : j<gap := by
  have hi : d<last*gap := by
    apply bound_remainder (x:=last*c)
    rw [← left_distrib,step]
    exact fit
  have fewer : j*(last+1)<gap*(last+1) := by
    rw [← start,Nat.mul_comm gap (last+1),Nat.succ_mul]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi _) (Nat.add_le_add_left smallH _)
  apply Nat.lt_of_not_ge
  intro large
  exact Nat.not_le_of_gt fewer (Nat.mul_le_mul_right _ large)

def SmallWitness (p j g : Nat) := ∃ i, i<32 ∧ p+i*g<32 ∧
  (thue.atN (j+i) ^^ thue.atN (p+i*g))≠(thue.atN j ^^ thue.atN p)
theorem gap_three_witness : ∀ j, j<2 → SmallWitness 1 j 3
  | 0,_ => ⟨1,Nat.le_of_ble_eq_true rfl,Nat.le_of_ble_eq_true rfl,by decide +kernel⟩
  | 1,_ => ⟨2,Nat.le_of_ble_eq_true rfl,Nat.le_of_ble_eq_true rfl,by decide +kernel⟩
  | j+2,h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 j) h)

theorem gap_five_witness : ∀ j, j<4 → SmallWitness 2 j 5
  | 0,_ => ⟨1,Nat.le_of_ble_eq_true rfl,Nat.le_of_ble_eq_true rfl,by decide +kernel⟩
  | 1,_ => ⟨3,Nat.le_of_ble_eq_true rfl,Nat.le_of_ble_eq_true rfl,by decide +kernel⟩
  | 2,_ => ⟨1,Nat.le_of_ble_eq_true rfl,Nat.le_of_ble_eq_true rfl,by decide +kernel⟩
  | 3,_ => ⟨1,Nat.le_of_ble_eq_true rfl,Nat.le_of_ble_eq_true rfl,by decide +kernel⟩
  | j+4,h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 j) h)

theorem reject_short_start {k last c d g p j : Nat} (width : last+1=2^k) (room : 32≤2^k)
    (step : c+g=last+1) (start : d+(p+1)=(j+1)*(last+1)) (cert : SmallWitness p j g)
    (mono : Mono thue d c (2^k)) : False := by
  obtain ⟨i,small,below,different⟩:=cert
  rw [width] at start step
  exact early_mismatch step start (Nat.lt_of_lt_of_le below room) (Nat.lt_of_lt_of_le small room) different mono

theorem profile_lower {phase gap p : _} (classification : GapProfile phase gap p) {k last d c : Nat}
    (width : last+1=2^k) (room : 32≤2^k) (step : c+gap=last+1)
    (start : ∃ j, d+gap=j*(last+1)+p) (mono : Mono thue d c (2^k)) :
    firstBound phase last≤last*c+d := by
  obtain ⟨j,start⟩:=start
  cases classification with
  | evenOne =>
    have same : c=last := Nat.succ.inj step
    rw [same]
    exact Nat.le_add_right _ _
  | oddOne =>
    have same : c=last := Nat.succ.inj step
    change d+1=j*(last+1) at start
    cases j with
    | zero => rw [Nat.zero_mul] at start; cases start
    | succ j =>
      have h : last+1≤d+1 := start.symm ▸ Nat.le_mul_of_pos_left (last+1) (Nat.zero_lt_succ j)
      rw [same]
      change last*(last+1)≤last*last+d
      rw [Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.le_of_succ_le_succ h) _
  | oddThree =>
    apply Nat.le_of_not_lt
    intro shorter
    have offset : d+2=j*(last+1) := Nat.succ.inj start
    cases j with
    | zero => rw [Nat.zero_mul] at offset; cases offset
    | succ j =>
      have l:=start_block_limit step (Nat.le_of_ble_eq_true (rfl : Nat.ble 2 3=true)) offset shorter
      exact reject_short_start width room step offset (gap_three_witness j (Nat.le_of_succ_le_succ l)) mono
  | oddFive =>
    apply Nat.le_of_not_lt
    intro shorter
    have offset : d+3=j*(last+1) := Nat.succ.inj (Nat.succ.inj start)
    cases j with
    | zero => rw [Nat.zero_mul] at offset; cases offset
    | succ j =>
      have l:=start_block_limit step (Nat.le_of_ble_eq_true (rfl : Nat.ble 3 5=true)) offset shorter
      exact reject_short_start width room step offset (gap_five_witness j (Nat.le_of_succ_le_succ l)) mono

theorem endpoint_large {e last c d : Nat} (width : last+1=2^(e+1)) (room : 16≤2^e)
    (positive : 0<c) (mono : Mono thue d c (2^(e+1))) :
    firstBound (widthBit (e+1)) last ≤ last*c+d := by
  cases Nat.lt_or_ge c (last+1) with
  | inr large =>
    exact Nat.le_trans (first_le_width _ _) (Nat.le_trans (Nat.mul_le_mul_left last large) (Nat.le_add_right _ _))
  | inl small =>
    obtain ⟨gap,gs⟩:=Nat.le.dest (Nat.le_of_lt small)
    cases parity_split c with
    | inl even =>
      obtain ⟨s,eq⟩:=even
      rw [eq] at mono small
      obtain ⟨u,half⟩:=halve_step thue d s (2^(e+1)) mono
      rw [width] at small
      have ssmall:=Nat.le_of_lt (half_below small)
      cases s with
      | zero => rw [eq] at positive; exact False.elim (Nat.not_lt_zero _ positive)
      | succ s =>
        rw [Nat.pow_succ,Nat.mul_two] at half
        exact False.elim (no_long_progression thue e rfl
          (Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 8 16=true)) room)
          (s+1) (Nat.zero_lt_succ s) ssmall u half)
    | inr odd =>
      obtain ⟨s,eq⟩:=odd
      obtain ⟨q,p,ps,terminal⟩:=euclidean_blocks (last+1) (Nat.zero_lt_succ _) (d+last*c)
      have offset:=offset_from_last positive gs ps terminal
      have current:=(gs.trans width)
      rw [eq] at current mono terminal
      rw [width] at terminal ps
      have profile:=last_profile width current mono ps terminal
      rw [← eq] at mono
      have w32 : 32≤2^(e+1) := Nat.mul_le_mul_right 2 room
      exact profile_lower profile width w32 gs offset mono

def endpointTest (w target : Nat) := bounded target fun d => bounded w fun j =>
    Nat.ble target ((w-1)*(j+1)+d) ||
    !(bounded w (fun i => thue.atN (d+i*(j+1)) == thue.atN d))

theorem base_endpoint_checks :
    endpointTest 2 2=true ∧ endpointTest 4 9=true ∧ endpointTest 8 56=true ∧ endpointTest 16 225=true :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem finite_endpoint {w last target c d : Nat} (width : last+1=w) (cap : target≤last*w)
    (check : endpointTest w target=true) (positive : 0<c) (mono : Mono thue d c w) :
    target≤last*c+d := by
  apply Nat.le_of_not_lt
  intro fit
  have dsmall:=Nat.lt_of_le_of_lt (Nat.le_add_left d (last*c)) fit
  have csmall : c<w := by
    apply Nat.lt_of_not_ge
    intro big
    exact Nat.not_le_of_gt fit (Nat.le_trans cap (Nat.le_trans (Nat.mul_le_mul_left last big) (Nat.le_add_right _ _)))
  cases c with
  | zero => exact Nat.not_lt_zero _ positive
  | succ j =>
    have h:=bounded_at _ (bounded_at _ check d dsmall) j (Nat.lt_trans (Nat.lt_succ_self j) csmall)
    have same : bounded w (fun i => thue.atN (d+i*(j+1)) == thue.atN d)=true := by
      apply all_bounded
      intro i hi
      rw [mono i hi]
      cases thue.atN d <;> rfl
    change (Nat.ble target ((w-1)*(j+1)+d) || !bounded w _)=true at h
    rw [same,← width] at h
    change (Nat.ble target (last*(j+1)+d) || false)=true at h
    cases e : Nat.ble target (last*(j+1)+d) with
    | false => rw [e] at h; cases h
    | true => exact Nat.not_le_of_gt fit (Nat.le_of_ble_eq_true e)

theorem predecessor_exists (u : Nat) (positive : 0<u) : u-1+1=u := by
  cases u with
  | zero => exact False.elim (Nat.not_lt_zero _ positive)
  | succ u => rfl

theorem exact_endpoint_lower (k c d : Nat) (positive : 0<c) (mono : Mono thue d c (2^(k+1))) :
    firstBound (widthBit (k+1)) (2^(k+1)-1) ≤ (2^(k+1)-1)*c+d := by
  cases k with
  | zero => exact finite_endpoint (last:=1) rfl (Nat.le_of_ble_eq_true rfl) base_endpoint_checks.1 positive mono
  | succ k =>
    cases k with
    | zero => exact finite_endpoint (last:=3) rfl (Nat.le_of_ble_eq_true rfl) base_endpoint_checks.2.1 positive mono
    | succ k =>
      cases k with
      | zero => exact finite_endpoint (last:=7) rfl (Nat.le_of_ble_eq_true rfl) base_endpoint_checks.2.2.1 positive mono
      | succ k =>
        cases k with
        | zero => exact finite_endpoint (last:=15) rfl (Nat.le_of_ble_eq_true rfl) base_endpoint_checks.2.2.2 positive mono
        | succ k =>
          exact endpoint_large (predecessor_exists _ (Nat.two_pow_pos _))
            (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_add_left 4 k)) positive mono

theorem folded_digit {k last i : Nat} (width : last+1=2^k) (small : i<2^k) :
    thue.atN ((i+1)*last)=widthBit k := by
  obtain ⟨r,fill⟩:=Nat.le.dest small
  have comp : i+r+1=2^k := (Nat.succ_add i r).symm.trans fill
  have ir : i+r=last := Nat.succ.inj (comp.trans width.symm)
  have rest : r<2^k := comp ▸ Nat.lt_succ_of_le (Nat.le_add_left r i)
  have encode : (i+1)*last=i*2^k+r := by
    rw [Nat.succ_mul,← width,Nat.mul_succ,Nat.add_assoc,ir]
  rw [encode,thue_block _ _ _ rest,complement_color k i r comp]
  cases widthBit k <;> cases thue.atN i <;> rfl

theorem even_endpoint_attained {k last : Nat} (width : last+1=2^k) (even : widthBit k=false) :
    Mono thue 0 last (2^k) := by
  intro i hi
  cases i with
  | zero => rw [Nat.zero_mul]
  | succ i =>
    rw [Nat.zero_add,folded_digit width (Nat.lt_trans (Nat.lt_succ_self i) hi),even]
    rfl

theorem odd_endpoint_attained {k last : Nat} (width : last+1=2^k) :
    Mono thue last last (2^k) := by
  intro i hi
  have start:=folded_digit width (Nat.two_pow_pos k)
  rw [Nat.one_mul] at start
  have current:=folded_digit width hi
  rw [Nat.succ_mul,Nat.add_comm (i*last) last] at current
  exact current.trans start.symm

theorem minimum_is_achieved (k : Nat) :
    ∃ d c, 0<c ∧ Mono thue d c (2^(k+1)) ∧
      (2^(k+1)-1)*c+d=firstBound (widthBit (k+1)) (2^(k+1)-1) := by
  let last:=2^(k+1)-1
  have width : last+1=2^(k+1) := predecessor_exists _ (Nat.two_pow_pos _)
  have two : 2≤2^(k+1) := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.succ_le_succ (Nat.zero_le k))
  have positive : 0<last := Nat.le_of_succ_le_succ (Eq.subst (motive := fun z => 2≤z) width.symm two)
  cases phase : widthBit (k+1) with
  | false => exact ⟨0,last,positive,even_endpoint_attained width phase,rfl⟩
  | true => exact ⟨last,last,positive,odd_endpoint_attained width,(Nat.mul_succ last last).symm⟩

theorem sample_agrees {k d c g p j i : Nat} (step : c+g=2^k)
    (start : d+(p+1)=(j+1)*2^k) (low : p+i*g<2^k) (atI : i<2^k)
    (mono : Mono thue d c (2^k)) :
    (thue.atN (j+i) ^^ thue.atN (p+i*g))=(thue.atN j ^^ thue.atN p) := by
  cases Bool.decEq (thue.atN (j+i) ^^ thue.atN (p+i*g)) (thue.atN j ^^ thue.atN p) with
  | isTrue eq => exact eq
  | isFalse ne => exact False.elim (early_mismatch step start low atI ne mono)

theorem xor_right_injective (p a b : Bool) (h : (a ^^ p)=(b ^^ p)) : a=b := by
  cases p <;> cases a <;> cases b <;> cases h <;> rfl

theorem triple_samples {k d c g p j i : Nat} (step : c+g=2^k)
    (start : d+(p+1)=(j+1)*2^k) (room : p+(i+2)*g<2^k) (roomI : i+2<2^k)
    (lo1 : thue.atN (p+i*g)=thue.atN (p+(i+1)*g))
    (lo2 : thue.atN (p+(i+1)*g)=thue.atN (p+(i+2)*g)) :
    ¬ Mono thue d c (2^k) := by
  intro mono
  have atJ (v) (small : v≤i+2) := sample_agrees step start
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right g small) p) room)
    (Nat.lt_of_le_of_lt small roomI) mono
  have h0:=atJ i (Nat.le.step (Nat.le_succ i))
  have h1:=atJ (i+1) (Nat.le_succ _)
  have h2:=atJ (i+2) (Nat.le_refl _)
  rw [lo2] at h1
  rw [lo1,lo2] at h0
  exact triple thue (j+i) (xor_right_injective _ _ _ (h0.trans h1.symm))
    (xor_right_injective _ _ _ (h1.trans h2.symm))

theorem width32_gap_five (j : Nat) :
    ¬ Mono thue (j*32+29) 27 32 := by
  intro mono
  have get (i high low : Nat) (within : i<32) (rsmall : low<32)
      (split : 29+i*27=high*32+low) :
      (thue.atN (j+high) ^^ thue.atN low)=thue.atN (j*32+29) := by
    have eq:=mono i within
    rw [Nat.add_assoc,split,← Nat.add_assoc,← right_distrib] at eq
    exact (thue_block 5 (j+high) low rsmall).symm.trans eq
  have a:=get 5 5 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
  have b:=get 7 6 26 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
  have c:=get 8 7 21 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
  change (thue.atN (j+5) ^^ true)=_ at a
  change (thue.atN (j+6) ^^ true)=_ at b
  change (thue.atN (j+7) ^^ true)=_ at c
  exact triple thue (j+5) (xor_right_injective _ _ _ (a.trans b.symm))
    (xor_right_injective _ _ _ (b.trans c.symm))

theorem all_start_profile {phase gap p} (classification : GapProfile phase gap p) {k d c : Nat}
    (room : 8≤2^k) (regime : phase=false ∨ 2^k=32 ∨ 64≤2^k)
    (step : c+gap=2^k) (offset : ∃ j,d+gap=j*2^k+p)
    (mono : Mono thue d c (2^k)) : gap=1 := by
  obtain ⟨j,h⟩:=offset
  cases classification with
  | evenOne => rfl
  | oddOne => rfl
  | oddThree =>
    have start : d+2=j*2^k := Nat.succ.inj h
    cases j with
    | zero => rw [Nat.zero_mul] at start; cases start
    | succ j =>
      exact False.elim (triple_samples (i:=0) step start room
        (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true (rfl : Nat.ble 3 8=true)) room) rfl rfl mono)
  | oddFive =>
    have start : d+3=j*2^k := Nat.succ.inj (Nat.succ.inj h)
    cases j with
    | zero => rw [Nat.zero_mul] at start; cases start
    | succ j =>
      cases regime with
      | inl impossible => cases impossible
      | inr casesW =>
        cases casesW with
        | inr big =>
          exact False.elim (triple_samples (i:=6) step start
            (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true (rfl : Nat.ble 43 64=true)) big)
            (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true (rfl : Nat.ble 9 64=true)) big) rfl rfl mono)
        | inl is32 =>
          rw [is32] at step start mono
          have cval : c=27 := cancel_right_sum (t:=5) step
          have dval : d=j*32+29 := by
            apply cancel_right_sum (t:=3)
            rw [start,Nat.succ_mul]
          rw [cval,dval] at mono
          exact False.elim (width32_gap_five j mono)

theorem least_step_from_four (u c d : Nat) (positive : 0<c)
    (mono : Mono thue d c (2^(u+4))) : 2^(u+4)-1 ≤ c := by
  let e:=u+3
  let last:=2^(e+1)-1
  have width : last+1=2^(e+1) := predecessor_exists _ (Nat.two_pow_pos _)
  have halfroom : 8≤2^e := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_add_left 3 u)
  have regime : widthBit (u+4)=false ∨ 2^(u+4)=32 ∨ 64≤2^(u+4) := by
    cases u with
    | zero => exact .inl rfl
    | succ u =>
      cases u with
      | zero => exact .inr (.inl rfl)
      | succ u => exact .inr (.inr (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_add_left 6 u)))
  cases Nat.lt_or_ge c (last+1) with
  | inr big => exact Nat.le_trans (Nat.le_succ last) big
  | inl small =>
    obtain ⟨gap,gs⟩:=Nat.le.dest (Nat.le_of_lt small)
    cases parity_split c with
    | inl even =>
      obtain ⟨s,eq⟩:=even
      rw [eq] at mono small
      obtain ⟨v,hv⟩:=halve_step thue d s _ mono
      rw [width] at small
      have upper:=Nat.le_of_lt (half_below small)
      change Mono thue v s (2^e*2) at hv
      rw [Nat.mul_two] at hv
      cases s with
      | zero => rw [eq] at positive; exact False.elim (Nat.not_lt_zero _ positive)
      | succ s => exact False.elim (no_long_progression thue e rfl halfroom _ (Nat.zero_lt_succ s) upper v hv)
    | inr odd =>
      obtain ⟨s,eq⟩:=odd
      obtain ⟨q,p,ps,law⟩:=euclidean_blocks (last+1) (Nat.zero_lt_succ _) (d+last*c)
      have offset:=offset_from_last positive gs ps law
      have step:=gs.trans width
      rw [eq] at step mono law
      rw [width] at law ps offset
      have profile:=last_profile width step mono ps law
      have fullRoom : 8≤2^(e+1) := Nat.le_trans halfroom (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_succ e))
      have one:=all_start_profile profile fullRoom regime step offset mono
      rw [one] at gs
      exact Nat.le_of_eq (Nat.succ.inj gs).symm

theorem eight_word_small_step : Mono thue 45 3 8 := by
  intro i hi
  have all : bounded 8 (fun j => thue.atN (45+j*3) == thue.atN 45)=true := rfl
  have atI := bounded_at 8 all i hi
  cases p : thue.atN (45+i*3) <;> cases q : thue.atN 45 <;> first | rfl | (change (thue.atN (45+i*3) == thue.atN 45)=true at atI; rw [p,q] at atI; cases atI)

end MorseWidth

#print axioms MorseWidth.parity_split
#print axioms MorseWidth.left_distrib
#print axioms MorseWidth.right_distrib
#print axioms MorseWidth.mul_assoc
#print axioms MorseWidth.no_equal_flip
#print axioms MorseWidth.triple
#print axioms MorseWidth.patterns
#print axioms MorseWidth.even_segment
#print axioms MorseWidth.odd_segment
#print axioms MorseWidth.incompatible_phases
#print axioms MorseWidth.odd_displacement
#print axioms MorseWidth.half_below
#print axioms MorseWidth.dyadic_equal
#print axioms MorseWidth.euclidean_blocks
#print axioms MorseWidth.first_cross
#print axioms MorseWidth.four_blocks
#print axioms MorseWidth.bound_remainder
#print axioms MorseWidth.odd_block_conflict
#print axioms MorseWidth.large_odd
#print axioms MorseWidth.halve_step
#print axioms MorseWidth.no_long_progression
#print axioms MorseWidth.inc_even
#print axioms MorseWidth.inc_odd
#print axioms MorseWidth.digits_double
#print axioms MorseWidth.duplicate_integer_sheet
#print axioms MorseWidth.all_bounded
#print axioms MorseWidth.and_parts
#print axioms MorseWidth.bounded_at
#print axioms MorseWidth.small_bounds
#print axioms MorseWidth.affine_step_budget
#print axioms MorseWidth.small_width
#print axioms MorseWidth.affine_endpoint_optimal
#print axioms MorseWidth.inc_value
#print axioms MorseWidth.binary_value
#print axioms MorseWidth.powers_add
#print axioms MorseWidth.affine_binary_width
#print axioms MorseWidth.duplicate_fits
#print axioms MorseWidth.cancel_left_sum
#print axioms MorseWidth.residue_unique
#print axioms MorseWidth.parity_decomposition
#print axioms MorseWidth.doubled_block
#print axioms MorseWidth.add_two_odd
#print axioms MorseWidth.lift_residue
#print axioms MorseWidth.odd_visits_every_residue
#print axioms MorseWidth.xor_from_test
#print axioms MorseWidth.thue_block
#print axioms MorseWidth.xor_left_injective
#print axioms MorseWidth.terminal_defect
#print axioms MorseWidth.double_cancel
#print axioms MorseWidth.even_ne_odd
#print axioms MorseWidth.comp_step_right
#print axioms MorseWidth.comp_step_left
#print axioms MorseWidth.complement_color
#print axioms MorseWidth.only_terminal_defect
#print axioms MorseWidth.short_residue_gap
#print axioms MorseWidth.unequal_of_defect
#print axioms MorseWidth.small_gap_profile
#print axioms MorseWidth.last_profile
#print axioms MorseWidth.cancel_right_sum
#print axioms MorseWidth.rotate_endpoint
#print axioms MorseWidth.offset_from_last
#print axioms MorseWidth.before_multiple_color
#print axioms MorseWidth.common_phase
#print axioms MorseWidth.early_mismatch
#print axioms MorseWidth.first_le_width
#print axioms MorseWidth.start_block_limit
#print axioms MorseWidth.gap_three_witness
#print axioms MorseWidth.gap_five_witness
#print axioms MorseWidth.reject_short_start
#print axioms MorseWidth.profile_lower
#print axioms MorseWidth.endpoint_large
#print axioms MorseWidth.base_endpoint_checks
#print axioms MorseWidth.finite_endpoint
#print axioms MorseWidth.predecessor_exists
#print axioms MorseWidth.exact_endpoint_lower
#print axioms MorseWidth.folded_digit
#print axioms MorseWidth.even_endpoint_attained
#print axioms MorseWidth.odd_endpoint_attained
#print axioms MorseWidth.minimum_is_achieved
#print axioms MorseWidth.sample_agrees
#print axioms MorseWidth.xor_right_injective
#print axioms MorseWidth.triple_samples
#print axioms MorseWidth.width32_gap_five
#print axioms MorseWidth.all_start_profile
#print axioms MorseWidth.least_step_from_four
#print axioms MorseWidth.eight_word_small_step
