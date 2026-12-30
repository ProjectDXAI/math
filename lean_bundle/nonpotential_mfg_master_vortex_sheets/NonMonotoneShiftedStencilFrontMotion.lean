-- Numeric reflection library Z from NonMonotoneMasterStatementsSolution.lean lines 1 to 128.
namespace LayerArithmetic
/-! ### 1. Axiom-free commutative ring laws of `Int` (the core library versions depend on `propext`) -/
/-- Integer induction: a property of `0` transported by `x ↦ x + 1` in both directions holds everywhere. -/
theorem ind {P : Int → Prop} (h0 : P 0) (up : ∀ x, P x → P (x + 1)) (dn : ∀ x, P (x + 1) → P x) : ∀ x, P x
  | .ofNat n => Nat.rec (motive := fun n => P (.ofNat n)) h0 (fun n => up (.ofNat n)) n
  | .negSucc n => Nat.rec (motive := fun n => P (.negSucc n)) (dn (.negSucc 0) h0) (fun n => dn (.negSucc (n + 1))) n
theorem sub_shift (m n : Nat) : Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
  unfold Int.subNatNat; rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
theorem sub_zero (m : Nat) : Int.subNatNat m 0 = .ofNat m := by unfold Int.subNatNat; rw [Nat.zero_sub]; rfl
theorem sub_step : ∀ m n : Nat, Int.subNatNat m (n + 1) + 1 = Int.subNatNat m n
  | 0, 0 | 0, _ + 1 => rfl
  | m + 1, 0 => by rw [sub_shift, sub_zero, sub_zero]; rfl
  | m + 1, n + 1 => by rw [sub_shift, sub_shift, sub_step m n]
theorem add_succ : ∀ x y : Int, x + (y + 1) = (x + y) + 1
  | .ofNat _, .ofNat _ | .negSucc _, .negSucc 0 | .negSucc _, .negSucc (_ + 1) => rfl
  | .ofNat m, .negSucc 0 => (sub_zero m).symm.trans (sub_step m 0).symm
  | .ofNat m, .negSucc (n + 1) => (sub_step m (n + 1)).symm
  | .negSucc m, .ofNat n => (sub_shift n m).trans (sub_step n m).symm
theorem succ_pred : ∀ x : Int, (x + 1) + -1 = x
  | .ofNat n => (sub_shift n 0).trans (sub_zero n)
  | .negSucc 0 | .negSucc (_ + 1) => rfl
theorem cancel {a b : Int} : ∀ c, a + c = b + c → a = b :=
  ind (fun h => by rw [← Int.add_zero a, h, Int.add_zero])
    (fun c ih h => ih (by rw [← succ_pred (a + c), ← add_succ, h, add_succ, succ_pred]))
    (fun c ih h => ih (by rw [add_succ, h, add_succ]))
/-- Two maps with the same value at `0` and the same increment `c` agree everywhere. -/
theorem agree {f g : Int → Int} (c : Int) (h0 : f 0 = g 0) (hf : ∀ x, f (x + 1) = f x + c)
    (hg : ∀ x, g (x + 1) = g x + c) : ∀ x, f x = g x :=
  ind h0 (fun x h => by rw [hf, hg, h]) (fun x h => cancel c (by rw [← hf, ← hg, h]))
theorem zero_add : ∀ x : Int, 0 + x = x := agree 1 rfl (add_succ 0) (fun _ => rfl)
theorem add_assoc (x y : Int) : ∀ z, x + y + z = x + (y + z) :=
  agree 1 (by rw [Int.add_zero, Int.add_zero]) (add_succ _) (fun z => by rw [add_succ, add_succ])
theorem succ_add (x : Int) : ∀ y, (x + 1) + y = (x + y) + 1 :=
  agree 1 (by rw [Int.add_zero, Int.add_zero]) (add_succ _) (fun y => by rw [add_succ])
theorem add_comm (x : Int) : ∀ y, x + y = y + x :=
  agree 1 (by rw [Int.add_zero, zero_add]) (add_succ x) (fun y => succ_add y x)
theorem add_neg : ∀ m : Nat, Int.ofNat m + Int.negOfNat m = 0
  | 0 => rfl
  | m + 1 => Int.subNatNat_self (m + 1)
theorem mul_succ : ∀ x y : Int, x * (y + 1) = x * y + x
  | .ofNat _, .ofNat _ => rfl
  | .ofNat m, .negSucc n => by
      rw [show Int.ofNat m * (.negSucc n + 1) = Int.negOfNat (m * n) by cases n <;> rfl,
        show Int.ofNat m * .negSucc n = Int.negOfNat (m * n + m) from rfl, ← Int.negOfNat_add,
        add_assoc, add_comm (Int.negOfNat m), add_neg, Int.add_zero]
  | .negSucc m, .ofNat n => (Int.negOfNat_add ((m + 1) * n) (m + 1)).symm
  | .negSucc m, .negSucc n => by
      rw [show Int.negSucc m * (.negSucc n + 1) = .ofNat ((m + 1) * n) by cases n <;> rfl,
        show Int.negSucc m * .negSucc n + .negSucc m = .ofNat ((m + 1) * n) + .ofNat (m + 1)
          + Int.negOfNat (m + 1) from rfl, add_assoc, add_neg, Int.add_zero]
theorem zero_mul : ∀ x : Int, 0 * x = 0 := agree 0 rfl (mul_succ 0) (fun _ => rfl)
theorem succ_mul (x : Int) : ∀ y, (x + 1) * y = x * y + y :=
  agree (x + 1) (by rw [Int.mul_zero, Int.mul_zero]; rfl) (mul_succ _) (fun y => by
    rw [mul_succ, add_succ, add_assoc (x * y), add_comm x y, ← add_assoc, add_succ])
theorem mul_comm (x : Int) : ∀ y, x * y = y * x :=
  agree x (by rw [Int.mul_zero, zero_mul]) (mul_succ x) (fun y => succ_mul y x)
theorem mul_add (x y : Int) : ∀ z, x * (y + z) = x * y + x * z :=
  agree x (by rw [Int.add_zero, Int.mul_zero, Int.add_zero]) (fun z => by rw [add_succ, mul_succ])
    (fun z => by rw [mul_succ, add_assoc])
theorem mul_assoc (x y : Int) : ∀ z, x * y * z = x * (y * z) :=
  agree (x * y) (by rw [Int.mul_zero, Int.mul_zero, Int.mul_zero]) (mul_succ _) (fun z => by rw [mul_succ, mul_add])
theorem add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by rw [mul_comm, mul_add, mul_comm z, mul_comm z]

/-! ### 2. Polynomial identities by reflection: closed data, one variable adjoined at a time -/
/-- Closed data `α` with an integer semantics `e` (under an assignment `ρ`) respecting constants, `+`, `*`. -/
structure Alg (α : Type) where
  (e : List Int → α → Int) (c : Int → α) (add mul : α → α → α)
  ec : ∀ ρ k, e ρ (c k) = k
  ea : ∀ ρ a b, e ρ (add a b) = e ρ a + e ρ b
  em : ∀ ρ a b, e ρ (mul a b) = e ρ a * e ρ b
section
variable {α : Type} (A : Alg α)
/-- `[a₀, a₁, …]` denotes `a₀ + x * (a₁ + x * …)`. -/
def ev (x : Int) (ρ : List Int) (p : List α) : Int := p.foldr (fun a s => A.e ρ a + x * s) 0
def addL : List α → List α → List α
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => A.add a b :: addL p q
def mulL : List α → List α → List α
  | [], _ => []
  | a :: p, q => addL A (q.map (A.mul a)) (A.c 0 :: mulL p q)
variable (x : Int) (ρ : List Int)
theorem ev_cons (a : α) (p : List α) : ev A x ρ (a :: p) = A.e ρ a + x * ev A x ρ p := rfl
theorem ev_one (a : α) : ev A x ρ [a] = A.e ρ a := (congrArg _ (Int.mul_zero x)).trans (Int.add_zero _)
theorem ev_add : ∀ p q, ev A x ρ (addL A p q) = ev A x ρ p + ev A x ρ q
  | [], _ => (zero_add _).symm
  | _ :: _, [] => (Int.add_zero _).symm
  | a :: p, b :: q => by
      rw [addL, ev_cons, ev_cons, ev_cons, A.ea, ev_add p q, mul_add, add_assoc, add_assoc, ← add_assoc (A.e ρ b),
        ← add_assoc (x * _), add_comm (A.e ρ b)]
theorem ev_map (a : α) : ∀ q, ev A x ρ (q.map (A.mul a)) = A.e ρ a * ev A x ρ q
  | [] => (Int.mul_zero _).symm
  | b :: q => by rw [List.map, ev_cons, ev_cons, A.em, ev_map a q, mul_add, ← mul_assoc, ← mul_assoc, mul_comm x]
theorem ev_mul : ∀ p q, ev A x ρ (mulL A p q) = ev A x ρ p * ev A x ρ q
  | [], _ => (zero_mul _).symm
  | a :: p, q => (ev_add A x ρ _ (A.c 0 :: mulL A p q)).trans (by
      rw [ev_map, ev_cons, ev_cons, A.ec, zero_add, ev_mul p q, add_mul, mul_assoc])
def adjoin : Alg (List α) := ⟨fun ρ => ev A (ρ.headD 0) ρ.tail, fun k => [A.c k], addL A, mulL A,
  fun _ k => (ev_one A _ _ _).trans (A.ec _ k), fun _ => ev_add A _ _, fun _ => ev_mul A _ _⟩
end
def base : Alg Int := ⟨fun _ k => k, id, Int.add, Int.mul, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
class Ctx (ρ : List Int) (α : outParam Type) (A : outParam (Alg α)) where
instance : Ctx [] Int base := ⟨⟩
instance {x ρ α A} [Ctx ρ α A] : Ctx (x :: ρ) (List α) (adjoin A) := ⟨⟩
/-- `Rep A ρ x p`: the polynomial `p` evaluates to `x` under `ρ`; `p` is found by instance search. -/
class Rep {α : Type} (A : Alg α) (ρ : List Int) (x : Int) (p : outParam α) : Prop where
  eq : A.e ρ p = x
section
variable {α : Type} {A : Alg α} {ρ : List Int} {a b x : Int} {p q : α} {m n : Nat}
instance (priority := 50) : Rep A ρ (no_index (@OfNat.ofNat Int n instOfNat)) (A.c (.ofNat n)) := ⟨A.ec _ _⟩
instance (priority := 100) [h : Rep A ρ a p] : Rep (adjoin A) (x :: ρ) a [p] := ⟨(ev_one A x ρ p).trans h.eq⟩
instance : Rep (adjoin A) (x :: ρ) x [A.c 0, A.c 1] := ⟨by
  show A.e ρ _ + x * (A.e ρ _ + x * 0) = x
  rw [A.ec, A.ec, Int.mul_zero, Int.add_zero, zero_add, mul_comm, Int.one_mul]⟩
instance : Rep A ρ ((1 : Nat) : Int) (A.c 1) := ⟨A.ec _ _⟩
instance [h : Rep A ρ (m + n) p] : Rep A ρ ((m + n : Nat) : Int) p := ⟨h.eq⟩
instance [h : Rep A ρ (m * n) p] : Rep A ρ ((m * n : Nat) : Int) p := ⟨h.eq⟩
instance [h : Rep A ρ a p] [k : Rep A ρ b q] : Rep A ρ (a + b) (A.add p q) := ⟨by rw [A.ea, h.eq, k.eq]⟩
instance [h : Rep A ρ a p] [k : Rep A ρ b q] : Rep A ρ (a * b) (A.mul p q) := ⟨by rw [A.em, h.eq, k.eq]⟩
instance [h : Rep A ρ a p] : Rep A ρ (-a) (A.mul (A.c (-1)) p) :=
  ⟨by rw [A.em, A.ec, h.eq]; exact (Int.neg_eq_neg_one_mul a).symm⟩
instance [h : Rep A ρ (a + -b) p] : Rep A ρ (a - b) p := ⟨h.eq⟩
end
/-- A polynomial identity holds as soon as both sides, padded to a common shape by `0 * _`, are the same data. -/
theorem ring (ρ : List Int) {α A} [Ctx ρ α A] {a b : Int} {p q : α} [h : Rep A ρ a p] [k : Rep A ρ b q]
    (e : A.add p (A.mul (A.c 0) q) = A.add (A.mul (A.c 0) p) q) : a = b := by
  have := congrArg (A.e ρ) e
  rwa [A.ea, A.ea, A.em, A.em, A.ec, zero_mul, zero_mul, Int.add_zero, zero_add, h.eq, k.eq] at this
end LayerArithmetic
open LayerArithmetic
set_option synthInstance.maxSize 2000

/- The coordinate j counts total population in a two-colour group. Opponent
   profiles U are indexed by k=j-v(tag). Signs of the shifts are part of the theorem. -/
namespace StrategicLayer
abbrev Profile := Nat → Int → Int
def reindex (U : Profile) (v : Nat → Int) : Profile := fun c j => U c (j-v c)
def shifted (U : Profile) (v : Nat → Int) (r k : Int) (c p q : Nat) : Int :=
  let h := k + (v c-v p)
  (r + U p h - U q h) * (U c (k+(v q-v p)) - U c k)
def total (W : Profile) (v : Nat → Int) (r j : Int) (c p q : Nat) : Int :=
  let h := j + (v q-v p)
  (r + W p j - W q h) * (W c h - W c j)

theorem change_frame (U : Profile) (v : Nat → Int) (r k : Int) (c p q : Nat) :
    shifted U v r k c p q = total (reindex U v) v r (k+v c) c p q := by
  have base (x y : Int) : k+x-y = k+(x-y) := ring [k,x,y] rfl
  have dest (x y z : Int) : k+x+(y-z)-y = k+(x-z) := ring [k,x,y,z] rfl
  have focal (x y z : Int) : k+x+(y-z)-x = k+(y-z) := ring [k,x,y,z] rfl
  have undo (x : Int) : k+x-x = k := ring [k,x] rfl
  dsimp only [shifted,total,reindex]
  rw [dest, focal, undo, base]

/-- Chord in total coordinates. L moves all three components together.
    T is a genuine transverse slope and has opposite signs on the last two tags. -/
def front (B D L x : Int) := B+(D+L)*x
def rear (D L T x : Int) := (-D+L+T)*x
def right (r B D L x y : Int) := r+B+D*(x+y)-L*(y-x)
def left (r B D L z x : Int) := r-B-D*(z+x)+L*(x-z)

theorem right_pair (r B D L T x y : Int) :
    (r+front B D L x-rear D L T y) + (r+front B D L x-rear D L (-T) y) =
    2*right r B D L x y := by
  unfold front rear right
  exact ring [x,y,D,L,T,B,r] rfl

theorem left_pair (r B D L T z x : Int) :
    (r+rear D L T x-front B D L z) + (r+rear D L (-T) x-front B D L z) =
    2*left r B D L z x := by
  unfold front rear left
  exact ring [z,x,D,L,T,B,r] rfl

theorem rear_jump_difference (D L T : Int) : (rear D L T 1-rear D L T (-1)) - (rear D L (-T) 1-rear D L (-T) (-1)) = 4*T := by unfold rear; exact ring [D,L,T] rfl

/-- a,b are scaled weights on the two directions. A=a(r+B), C=b(r-B).
    P=aD, Q=bD, S=aL and H=bL. Flux endpoints may differ. -/
def flux (A C P Q x y : Int) := A*y-C*x+P*(y*y-1)+Q*(x*x-1)
def jump (A C P Q S H z x y : Int) :=
  (A+P*(x+y)-S*(y-x))*(y-x) + (C-Q*(x+z)+H*(x-z))*(z-x)
def loss (S H z x y : Int) := S*((y-x)*(y-x))+H*((x-z)*(x-z))

theorem stencil_balance (A C P Q S H z x y : Int) :
    jump A C P Q S H z x y + loss S H z x y =
      flux A C P Q x y - flux A C P Q z x := by
  have plus (a p s u v : Int) :
      (a+p*(u+v)-s*(v-u))*(v-u)+s*((v-u)*(v-u)) =
      a*v+p*(v*v-1)-(a*u+p*(u*u-1)) := ring [u,v,a,p,s] rfl
  have minus (c q h u v : Int) :
      (c-q*(v+u)+h*(v-u))*(u-v)+h*((v-u)*(v-u)) =
      q*(v*v-1)-c*v-(q*(u*u-1)-c*u) := ring [u,v,c,q,h] rfl
  have reorder (a b c d : Int) : a+b+(c+d)=a+c+(b+d) := ring [a,b,c,d] rfl
  have join (a b c d : Int) : (a-b)+(c-d)=(a+c)-(b+d) := ring [a,b,c,d] rfl
  have group (a b c d : Int) : a+c+(d-b) = a-b+c+d := ring [a,b,c,d] rfl
  unfold jump loss flux
  rw [reorder, plus, minus, join, group (A*y), group (A*x)]

theorem equilibrium (A P Q z x y : Int)
    (l : flux A A P Q z x = 0) (r : flux A A P Q x y = 0) :
    jump A A P Q 0 0 z x y = 0 := by
  have h := stencil_balance A A P Q 0 0 z x y
  unfold loss at h
  rw [zero_mul,zero_mul,Int.add_zero,Int.add_zero,r,l] at h
  exact h

/-- Summing the actual three-site evolution retains the boundary flux. -/
def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sum f n + f n
theorem summation (f : Nat → Int) (n : Nat) : sum (fun j => f (j+1) - f j) n = f n - f 0 := by
  induction n with
  | zero => rw [sum]; exact ring [f 0] rfl
  | succ n ih =>
    rw [sum, ih]; exact ring [f 0,f n,f (n+1)] rfl

theorem finite_balance (A C P Q S H : Int) (x : Nat → Int) (n : Nat) :
    sum (fun j => jump A C P Q S H (x j) (x (j+1)) (x (j+2)) +
      loss S H (x j) (x (j+1)) (x (j+2))) n =
    flux A C P Q (x n) (x (n+1)) - flux A C P Q (x 0) (x 1) := by
  have congr (f g : Nat → Int) (h : ∀ j, f j = g j) (k : Nat) : sum f k = sum g k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [sum, sum, ih, h k]
  refine Eq.trans ?_ (summation (fun j => flux A C P Q (x j) (x (j+1))) n)
  exact congr _ _ (fun j => stencil_balance A C P Q S H (x j) (x (j+1)) (x (j+2))) n

theorem entropy_edge (x y : Int) : 3*x*y*(y-x) = y*y*y-x*x*x-(y-x)*(y-x)*(y-x) := ring [x,y] rfl

theorem entropy_euler (x h f : Int) : (1-(x+h*f)*(x+h*f)) - (1-x*x) = -2*h*x*f-h*h*f*f := ring [x,h,f] rfl


theorem sum_split (f g : Nat → Int) (n : Nat) : sum (fun j => f j + g j) n = sum f n + sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum,ih,sum,sum]
    exact ring [sum f n,sum g n,f n,g n] rfl

def energy (x : Nat → Int) (j : Nat) := (x (j+1)-x j)*(x (j+1)-x j)

theorem total_loss (S H : Int) (x : Nat → Int) (n : Nat) :
    sum (fun j => loss S H (x j) (x (j+1)) (x (j+2))) n =
    (S+H)*sum (energy x) n + S*(energy x n - energy x 0) := by
  induction n with
  | zero => rw [sum, sum, Int.mul_zero]; exact ring [S,energy x 0] rfl
  | succ n ih =>
    rw [sum, ih, sum]
    change _ + (S*energy x (n+1)+H*energy x n) = _
    exact ring [S,H,energy x 0,energy x n,energy x (n+1),sum (energy x) n] rfl

/-- Finite mass change, with the quadratic correction derived from the stencil. -/
theorem front_motion (A C P Q S H : Int) (x : Nat → Int) (n : Nat)
    (l : x 0 = -1) (ll : x 1 = -1) (r : x n = 1) (rr : x (n+1) = 1) :
    sum (fun j => jump A C P Q S H (x j) (x (j+1)) (x (j+2))) n +
      (S+H)*sum (energy x) n = 2*(A-C) := by
  have h := finite_balance A C P Q S H x n
  have el : energy x 0 = 0 := by unfold energy; rw [l,show x (0+1) = -1 from ll]; rfl
  have er : energy x n = 0 := by unfold energy; rw [r,rr]; rfl
  rw [sum_split, total_loss, el, er, l, ll, r, rr] at h
  have vanish : S*(0-0)=0 := Int.mul_zero S
  rw [vanish,Int.add_zero] at h
  refine h.trans ?_
  unfold flux
  exact ring [A,C,P,Q] rfl

/-- Normal quadratic shift less the derivative of the varying mobility.
    u and v are adjacent profile slopes multiplied by D. -/
def normalQ (a b u v : Int) := 2*b*(u+v)*u - 2*a*(u+v)*v
def mobilityTerm (a b u v : Int) := (b-a)*(u+v)*(u+v)
theorem impulse_difference (a b u v : Int) : normalQ a b u v - mobilityTerm a b u v = (a+b)*(u*u)-(a+b)*(v*v) := by unfold normalQ mobilityTerm; exact ring [u,v,a,b] rfl


def stepProfile (j : Nat) : Int := match j with | 0 | 1 => -1 | _ => 1

theorem nonvacuous_shifted_stencil_witness :
    ∃ (x : Nat → Int), x 0 = -1 ∧ x 1 = -1 ∧ x 2 = 1 ∧ x 3 = 1 ∧
      sum (fun j => jump 3 1 2 2 1 1 (x j) (x (j+1)) (x (j+2))) 2 + 2 * sum (energy x) 2 = 4 ∧
      sum (energy x) 2 = 4 := by
  refine ⟨stepProfile, rfl, rfl, rfl, rfl, ?_, rfl⟩
  exact front_motion 3 1 2 2 1 1 stepProfile 2 rfl rfl rfl rfl

end StrategicLayer
