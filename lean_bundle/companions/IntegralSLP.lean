/- Signed arithmetic with kernel-only dependencies. Pair a b denotes a-b. -/
namespace R63Z

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

def pair (m n : Nat) : Int := Int.subNatNat m n

theorem shift (a b : Nat) : pair (a+1) (b+1) = pair a b := by
  unfold pair Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem cancel (a b c : Nat) : pair (a+c) (b+c) = pair a b := by
  induction c with
  | zero => rfl
  | succ i ih => exact Eq.trans (shift (a+i) (b+i)) ih

theorem pos (a : Nat) : pair a 0 = Int.ofNat a := by
  unfold pair Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem neg (b : Nat) : pair 0 b = Int.negOfNat b := by
  cases b with
  | zero => rfl
  | succ j => rfl

def up : Int → Nat
  | .ofNat i => i
  | .negSucc _ => 0

def down : Int → Nat
  | .ofNat _ => 0
  | .negSucc i => i+1

theorem rep (x : Int) : pair (up x) (down x) = x := by
  cases x with
  | ofNat i => exact pos i
  | negSucc _ => rfl

theorem swap (a b : Nat) : -pair a b = pair b a := by
  induction a generalizing b with
  | zero =>
    rw [neg, pos]
    cases b <;> rfl
  | succ i ih =>
    cases b with
    | zero => rw [pos, neg]; rfl
    | succ j => rw [shift, shift]; exact ih j

theorem addStep (a b c d : Nat) :
    pair a b + pair c d = pair (a+c) (b+d) := by
  induction a generalizing b with
  | zero =>
    induction c generalizing d with
    | zero =>
      rw [neg, neg, neg]
      cases b with
      | zero => rw [Nat.zero_add]; cases d <;> rfl
      | succ i =>
        cases d with
        | zero => rfl
        | succ j => rw [Nat.succ_add]; rfl
    | succ j ih =>
      cases d with
      | zero =>
        rw [pos, Nat.zero_add, neg]
        cases b with
        | zero => rw [pos]; exact congrArg Int.ofNat (Nat.zero_add (j+1))
        | succ _ => rfl
      | succ h =>
        rw [shift, Nat.add_succ, Nat.add_succ, shift]
        exact ih h
  | succ i ih =>
    cases b with
    | zero =>
      clear ih
      induction c generalizing d with
      | zero =>
        rw [pos, neg, Nat.zero_add]
        cases d with
        | zero => rw [pos]; rfl
        | succ _ => rfl
      | succ j hh =>
        cases d with
        | zero => rw [pos, pos, pos]; rfl
        | succ h =>
          rw [shift]
          exact Eq.trans (hh h) (shift (i.succ+j) (0+h)).symm
    | succ j =>
      rw [shift, Nat.succ_add, Nat.succ_add, shift]
      exact ih j

theorem addBox (a b c d : Nat) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c, Nat.add_assoc]

theorem timesSum (a b c : Nat) : (a + b) * c = a*c + b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem timesAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact Eq.trans (congrArg (fun z => z+a*b) ih) (Nat.mul_add a (b*k) b).symm

theorem mulStep (a b c d : Nat) :
    pair a b * pair c d = pair (a*c + b*d) (a*d + b*c) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
    induction c generalizing d with
    | zero =>
      rw [neg, neg, Nat.mul_zero, pos]
      cases b with
      | zero =>
        rw [Nat.zero_mul]
        cases d with
        | zero => rfl
        | succ t => exact congrArg Int.negOfNat (Nat.zero_mul (t+1))
      | succ i => cases d <;> rfl
    | succ j hh =>
      cases d with
      | zero =>
        rw [pos, neg, Nat.mul_zero, neg]
        cases b with
        | zero => rw [Nat.zero_mul]; exact congrArg Int.ofNat (Nat.zero_mul (j+1))
        | succ _ => rfl
      | succ h =>
        rw [shift, Nat.mul_succ, Nat.mul_succ, cancel]
        exact hh h
  | succ i ih =>
    cases b with
    | zero =>
      clear ih
      rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
      induction c generalizing d with
      | zero =>
        rw [pos, neg, Nat.mul_zero, neg]
        cases d <;> rfl
      | succ j hh =>
        cases d with
        | zero => rw [pos, pos, Nat.mul_zero, pos]; rfl
        | succ h =>
          rw [shift]
          exact Eq.trans (hh h) (cancel (i.succ*j) (i.succ*h) i.succ).symm
    | succ j =>
      rw [shift, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul,
          addBox (i*c) c, addBox (i*d) d, Nat.add_comm d c, cancel]
      exact ih j

theorem acomm (x y : Int) : x+y=y+x := by
  rw [← rep x, ← rep y, addStep, addStep, Nat.add_comm (up x), Nat.add_comm (down x)]

theorem aassoc (x y z : Int) : x+y+z=x+(y+z) := by
  rw [← rep x, ← rep y, ← rep z, addStep, addStep, addStep, addStep,
      Nat.add_assoc, Nat.add_assoc]

theorem az (x : Int) : x+0=x := Int.add_zero x

theorem za (x : Int) : 0+x=x := Eq.trans (acomm 0 x) (az x)

theorem opp (x : Int) : x + -x = 0 := by
  rw [← rep x, swap, addStep, Nat.add_comm (down x) (up x)]
  have hh := cancel 0 0 (up x + down x)
  rw [Nat.zero_add] at hh
  exact hh

theorem mcomm (x y : Int) : x*y=y*x := by
  rw [← rep x, ← rep y, mulStep, mulStep,
    Nat.mul_comm (up y) (up x), Nat.mul_comm (down y) (down x),
    Nat.mul_comm (up y) (down x), Nat.mul_comm (down y) (up x),
    Nat.add_comm (down x * up y)]

theorem zm (x : Int) : 0*x=0 := Eq.trans (mcomm 0 x) (Int.mul_zero x)

theorem mo (x : Int) : x*1=x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (n+1))

theorem om (x : Int) : 1*x=x := Eq.trans (mcomm 1 x) (mo x)

theorem dist (x y z : Int) : x*(y+z) = x*y+x*z := by
  rw [← rep x, ← rep y, ← rep z, addStep, mulStep, mulStep, mulStep, addStep,
    Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, addBox (up x*up y) (up x*up z),
    addBox (up x*down y) (up x*down z)]

theorem rdist (x y z : Int) : (x+y)*z=x*z+y*z := by
  rw [mcomm, dist, mcomm z x, mcomm z y]

theorem massoc (x y z : Int) : x*y*z=x*(y*z) := by
  rw [← rep x, ← rep y, ← rep z, mulStep, mulStep, mulStep, mulStep,
    timesSum, timesSum, timesSum, timesSum,
    Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
    timesAssoc, timesAssoc, timesAssoc, timesAssoc,
    timesAssoc, timesAssoc, timesAssoc, timesAssoc]
  rw [addBox (up x * (up y * up z)) (down x * (down y * up z)),
      addBox (up x * (up y * down z)) (down x * (down y * down z)),
      Nat.add_comm (down x * (down y * up z)),
      Nat.add_comm (down x * (down y * down z))]


theorem left (x y z : Int) : x + (y+z) = y + (x+z) := by
  rw [← aassoc, acomm x y, aassoc]

theorem regroup (x y z w : Int) : x+y+(z+w) = x+z+(y+w) := by
  rw [aassoc, left y z, aassoc]

theorem acancel {x y : Int} (z : Int) (h : x+z=y+z) : x=y := by
  have g := congrArg (fun w => w + -z) h
  change x+z + -z=y+z + -z at g
  rw [aassoc, aassoc, opp, az, az] at g
  exact g

theorem negBal (x a b : Int) (h : x+b=a) : -x+a=b := by
  rw [← h, ← aassoc, acomm (-x), opp, za]

theorem mulBal (x y a b c d : Int) (h : x+b=a) (g : y+d=c) :
    x*y+(a*d+b*c)=a*c+b*d := by
  rw [← h, ← g, rdist x b d, dist b y d, rdist x b (y+d), dist x y d]
  rw [aassoc (x*y) (x*d), aassoc (x*y), aassoc (x*d), dist b y d, aassoc (x*d),
      acomm (b*d) (b*y+b*d)]

abbrev Word := List Nat
abbrev Poly := List Word
abbrev Env := Nat → Int

def word (v : Env) : Word → Int
  | [] => 1
  | x::xs => v x * word v xs

def poly (v : Env) : Poly → Int
  | [] => 0
  | x::xs => word v x + poly v xs

def push (i : Nat) : Word → Word
  | [] => [i]
  | j::js => if i ≤ j then i::j::js else j::push i js

theorem push_ok (v : Env) (i : Nat) (w : Word) : word v (push i w) = v i * word v w := by
  induction w with
  | nil => rfl
  | cons j js ih =>
    unfold push
    split
    · rfl
    · change v j * word v (push i js)=v i * (v j * word v js)
      rw [ih, ← massoc, mcomm (v j), massoc]

def cat : Word → Word → Word
  | [], w => w
  | i::is, w => push i (cat is w)

theorem cat_ok (v : Env) (x y : Word) : word v (cat x y) = word v x * word v y := by
  induction x with
  | nil => exact (om _).symm
  | cons i xs ih =>
    change word v (push i (cat xs y)) = (v i * word v xs) * word v y
    rw [push_ok, ih, massoc]

theorem append_ok (v : Env) (a b : Poly) : poly v (a++b)=poly v a + poly v b := by
  induction a with
  | nil => exact (za _).symm
  | cons x xs ih =>
    change word v x + poly v (xs++b)= word v x + poly v xs + poly v b
    rw [ih,aassoc]

def scaleP (w : Word) : Poly → Poly
  | [] => []
  | x::xs => cat w x :: scaleP w xs

theorem scaleP_ok (v : Env) (w : Word) (b : Poly) :
    poly v (scaleP w b)=word v w * poly v b := by
  induction b with
  | nil => exact (Int.mul_zero _).symm
  | cons j js ih =>
    change word v (cat w j) + poly v (scaleP w js)=word v w * (word v j + poly v js)
    rw [cat_ok,ih,dist]

def mulP : Poly → Poly → Poly
  | [], _ => []
  | w::ws, y => scaleP w y ++ mulP ws y

theorem mulP_ok (v : Env) (x y : Poly) : poly v (mulP x y)=poly v x * poly v y := by
  induction x with
  | nil => exact (zm _).symm
  | cons w ws ih =>
    change poly v (scaleP w y ++ mulP ws y)=(word v w+poly v ws) * poly v y
    rw [append_ok, scaleP_ok, ih, rdist]

def lex : Word → Word → Bool
  | [], _ => true
  | _::_, [] => false
  | a::xs,b::ys => if a==b then lex xs ys else a < b

def insertP (w : Word) : Poly → Poly
  | [] => [w]
  | x::xs => if lex w x then w::x::xs else x::insertP w xs

theorem insertP_ok (v : Env) (w : Word) (p : Poly) :
    poly v (insertP w p)=word v w+poly v p := by
  induction p with
  | nil => rfl
  | cons y ys ih =>
    unfold insertP
    split
    · rfl
    · change word v y+poly v (insertP w ys)=word v w+(word v y + poly v ys)
      rw [ih,left]

def sortP : Poly → Poly
  | [] => []
  | w::ws => insertP w (sortP ws)

theorem sortP_ok (v : Env) (p : Poly) : poly v (sortP p)=poly v p := by
  induction p with
  | nil => rfl
  | cons y ys ih =>
    change poly v (insertP y (sortP ys))=word v y +poly v ys
    rw [insertP_ok,ih]

def constant : Nat → Poly
  | 0 => []
  | n+1 => []::constant n

theorem constant_ok (v : Env) (n : Nat) : poly v (constant n)=Int.ofNat n := by
  induction n with
  | zero => rfl
  | succ t ih =>
    change 1 + poly v (constant t)=Int.ofNat (t+1)
    rw [ih,acomm]
    rfl

inductive Expr where
  | x (i : Nat)
  | n (v : Nat)
  | plus (a b : Expr)
  | times (a b : Expr)
  | minus (a : Expr)

def eval (v : Env) : Expr → Int
  | .x i => v i
  | .n a => Int.ofNat a
  | .plus a b => eval v a + eval v b
  | .times a b => eval v a * eval v b
  | .minus a => -eval v a

def norm : Expr → Poly × Poly
  | .x i => ([[i]],[])
  | .n n => (constant n,[])
  | .plus a b => ((norm a).1 ++ (norm b).1, (norm a).2 ++ (norm b).2)
  | .times a b =>
    (mulP (norm a).1 (norm b).1 ++ mulP (norm a).2 (norm b).2,
     mulP (norm a).1 (norm b).2 ++ mulP (norm a).2 (norm b).1)
  | .minus a => ((norm a).2,(norm a).1)

theorem norm_ok (v : Env) (x : Expr) : eval v x + poly v (norm x).2 = poly v (norm x).1 := by
  induction x with
  | x i =>
    change v i + 0 = v i * 1 + 0
    rw [mo]
  | n k =>
    change Int.ofNat k + 0 = poly v (constant k)
    rw [az,constant_ok]
  | minus a ih => exact negBal _ _ _ ih
  | plus a b ih jh =>
    change eval v a + eval v b + poly v ((norm a).2 ++ (norm b).2) =
      poly v ((norm a).1 ++ (norm b).1)
    rw [append_ok, append_ok, regroup, ih, jh]
  | times a b ih jh =>
    change eval v a * eval v b + poly v (mulP (norm a).1 (norm b).2 ++ mulP (norm a).2 (norm b).1) =
      poly v (mulP (norm a).1 (norm b).1 ++ mulP (norm a).2 (norm b).2)
    rw [append_ok, append_ok, mulP_ok, mulP_ok, mulP_ok, mulP_ok]
    exact mulBal _ _ _ _ _ _ ih jh

def balanced (a b : Expr) : Poly := sortP ((norm a).1 ++ (norm b).2)

theorem reflect (v : Env) (a b : Expr) (h : balanced a b = balanced b a) : eval v a=eval v b := by
  have g := congrArg (poly v) h
  change poly v (sortP ((norm a).1 ++ (norm b).2)) =
    poly v (sortP ((norm b).1 ++ (norm a).2)) at g
  rw [sortP_ok, sortP_ok, append_ok, append_ok, ← norm_ok v a, ← norm_ok v b,
    aassoc, aassoc, acomm (poly v (norm b).2) (poly v (norm a).2)] at g
  exact acancel _ g

/- Generated identities. The final equality in each proof is definitional. -/
theorem saddle (u x v y : Int) :
    -((u-x)*(v-y))+x*y =
    -(u*v)+x*v+y*u := by
  exact reflect (fun | 0 => u | 1 => x | 2 => v | 3 => y | _ => 0)
    (.plus (.minus (.times (.plus (.x 0) (.minus (.x 1))) (.plus (.x 2) (.minus (.x 3))))) (.times (.x 1) (.x 3)))
    (.plus (.plus (.minus (.times (.x 0) (.x 2))) (.times (.x 1) (.x 2))) (.times (.x 3) (.x 0))) rfl

theorem shifted_saddle (x r y d : Int) :
    -((x+r)*(y+d))+x*(y+d)+y*(x+r) =
    x*y-r*d := by
  exact reflect (fun | 0 => x | 1 => r | 2 => y | 3 => d | _ => 0)
    (.plus (.plus (.minus (.times (.plus (.x 0) (.x 1)) (.plus (.x 2) (.x 3)))) (.times (.x 0) (.plus (.x 2) (.x 3)))) (.times (.x 2) (.plus (.x 0) (.x 1))))
    (.plus (.times (.x 0) (.x 2)) (.minus (.times (.x 1) (.x 3)))) rfl

theorem dummy_share (a y r d b s e z t f : Int) :
    (a*y-r*d)+(b*y-s*e)+((z-a-b)*y-t*f) - ((-r)*d+(-s)*e+(-t)*f) =
    z*y := by
  exact reflect (fun | 0 => a | 1 => y | 2 => r | 3 => d | 4 => b | 5 => s | 6 => e | 7 => z | 8 => t | 9 => f | _ => 0)
    (.plus (.plus (.plus (.plus (.times (.x 0) (.x 1)) (.minus (.times (.x 2) (.x 3)))) (.plus (.times (.x 4) (.x 1)) (.minus (.times (.x 5) (.x 6))))) (.plus (.times (.plus (.plus (.x 7) (.minus (.x 0))) (.minus (.x 4))) (.x 1)) (.minus (.times (.x 8) (.x 9))))) (.minus (.plus (.plus (.times (.minus (.x 2)) (.x 3)) (.times (.minus (.x 5)) (.x 6))) (.times (.minus (.x 8)) (.x 9)))))
    (.times (.x 7) (.x 1)) rfl

theorem permuted_lane (u a v : Int) :
    (u+a)*v-a*v =
    u*v := by
  exact reflect (fun | 0 => u | 1 => a | 2 => v | _ => 0)
    (.plus (.times (.plus (.x 0) (.x 1)) (.x 2)) (.minus (.times (.x 1) (.x 2))))
    (.times (.x 0) (.x 2)) rfl

theorem paired_divergence (x u y v : Int) :
    (x+u)*(y+v)-(x+u)*v-u*(y+v)+u*v =
    x*y := by
  exact reflect (fun | 0 => x | 1 => u | 2 => y | 3 => v | _ => 0)
    (.plus (.plus (.plus (.times (.plus (.x 0) (.x 1)) (.plus (.x 2) (.x 3))) (.minus (.times (.plus (.x 0) (.x 1)) (.x 3)))) (.minus (.times (.x 1) (.plus (.x 2) (.x 3))))) (.times (.x 1) (.x 3)))
    (.times (.x 0) (.x 2)) rfl

theorem kummer_difference (x z b : Int) :
    ((x-z)*(x-z))*(x*x*z*z-4*b*(x+z))-((x+z)*x*z+2*b)*((x+z)*x*z+2*b) =
    -4*(x*x*x+b)*(z*z*z+b) := by
  exact reflect (fun | 0 => x | 1 => z | 2 => b | _ => 0)
    (.plus (.times (.times (.plus (.x 0) (.minus (.x 1))) (.plus (.x 0) (.minus (.x 1)))) (.plus (.times (.times (.times (.x 0) (.x 0)) (.x 1)) (.x 1)) (.minus (.times (.times (.n 4) (.x 2)) (.plus (.x 0) (.x 1)))))) (.minus (.times (.plus (.times (.times (.plus (.x 0) (.x 1)) (.x 0)) (.x 1)) (.times (.n 2) (.x 2))) (.plus (.times (.times (.plus (.x 0) (.x 1)) (.x 0)) (.x 1)) (.times (.n 2) (.x 2))))))
    (.times (.times (.minus (.n 4)) (.plus (.times (.times (.x 0) (.x 0)) (.x 0)) (.x 2))) (.plus (.times (.times (.x 1) (.x 1)) (.x 1)) (.x 2))) rfl

theorem kummer_on_sheet (x z h b y w : Int) :
    ((x-z)*(x-z))*h-((x+z)*x*z+2*b)+2*y*w =
    ((x-z)*(x-z))*(h+x+z)-(y-w)*(y-w)+(y*y-x*x*x-b)+(w*w-z*z*z-b) := by
  exact reflect (fun | 0 => x | 1 => z | 2 => h | 3 => b | 4 => y | 5 => w | _ => 0)
    (.plus (.plus (.times (.times (.plus (.x 0) (.minus (.x 1))) (.plus (.x 0) (.minus (.x 1)))) (.x 2)) (.minus (.plus (.times (.times (.plus (.x 0) (.x 1)) (.x 0)) (.x 1)) (.times (.n 2) (.x 3))))) (.times (.times (.n 2) (.x 4)) (.x 5)))
    (.plus (.plus (.plus (.times (.times (.plus (.x 0) (.minus (.x 1))) (.plus (.x 0) (.minus (.x 1)))) (.plus (.plus (.x 2) (.x 0)) (.x 1))) (.minus (.times (.plus (.x 4) (.minus (.x 5))) (.plus (.x 4) (.minus (.x 5)))))) (.plus (.plus (.times (.x 4) (.x 4)) (.minus (.times (.times (.x 0) (.x 0)) (.x 0)))) (.minus (.x 3)))) (.plus (.plus (.times (.x 5) (.x 5)) (.minus (.times (.times (.x 1) (.x 1)) (.x 1)))) (.minus (.x 3)))) rfl

theorem jacobian_cancellation (x c a y : Int) :
    2*x*(x+c*a)-a*(y+2*c*x) =
    2*x*x-a*y := by
  exact reflect (fun | 0 => x | 1 => c | 2 => a | 3 => y | _ => 0)
    (.plus (.times (.times (.n 2) (.x 0)) (.plus (.x 0) (.times (.x 1) (.x 2)))) (.minus (.times (.x 2) (.plus (.x 3) (.times (.times (.n 2) (.x 1)) (.x 0))))))
    (.plus (.times (.times (.n 2) (.x 0)) (.x 0)) (.minus (.times (.x 2) (.x 3)))) rfl

theorem exterior_multiplicativity (a e b g c f d h : Int) :
    (a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g) =
    (a*d-b*c)*(e*h-f*g) := by
  exact reflect (fun | 0 => a | 1 => e | 2 => b | 3 => g | 4 => c | 5 => f | 6 => d | 7 => h | _ => 0)
    (.plus (.times (.plus (.times (.x 0) (.x 1)) (.times (.x 2) (.x 3))) (.plus (.times (.x 4) (.x 5)) (.times (.x 6) (.x 7)))) (.minus (.times (.plus (.times (.x 0) (.x 5)) (.times (.x 2) (.x 7))) (.plus (.times (.x 4) (.x 1)) (.times (.x 6) (.x 3))))))
    (.times (.plus (.times (.x 0) (.x 6)) (.minus (.times (.x 2) (.x 4)))) (.plus (.times (.x 1) (.x 7)) (.minus (.times (.x 5) (.x 3))))) rfl

theorem hasse_k2_operator (m u w v t : Int) :
    3*(m+2*u+w)-2*(m+3*u+3*v+t)+6*v-3*w+2*t =
    m := by
  exact reflect (fun | 0 => m | 1 => u | 2 => w | 3 => v | 4 => t | _ => 0)
    (.plus (.plus (.plus (.plus (.times (.n 3) (.plus (.plus (.x 0) (.times (.n 2) (.x 1))) (.x 2))) (.minus (.times (.n 2) (.plus (.plus (.plus (.x 0) (.times (.n 3) (.x 1))) (.times (.n 3) (.x 3))) (.x 4))))) (.times (.n 6) (.x 3))) (.minus (.times (.n 3) (.x 2)))) (.times (.n 2) (.x 4)))
    (.x 0) rfl

theorem hasse_k3_operator (m u v w x a y b : Int) :
    10*(m+3*u+3*v+w)-15*(m+4*u+6*v+4*x+a)+6*(m+5*u+10*v+10*x+5*y+b)-10*w+15*a-30*y-6*b =
    m := by
  exact reflect (fun | 0 => m | 1 => u | 2 => v | 3 => w | 4 => x | 5 => a | 6 => y | 7 => b | _ => 0)
    (.plus (.plus (.plus (.plus (.plus (.plus (.times (.n 10) (.plus (.plus (.plus (.x 0) (.times (.n 3) (.x 1))) (.times (.n 3) (.x 2))) (.x 3))) (.minus (.times (.n 15) (.plus (.plus (.plus (.plus (.x 0) (.times (.n 4) (.x 1))) (.times (.n 6) (.x 2))) (.times (.n 4) (.x 4))) (.x 5))))) (.times (.n 6) (.plus (.plus (.plus (.plus (.plus (.x 0) (.times (.n 5) (.x 1))) (.times (.n 10) (.x 2))) (.times (.n 10) (.x 4))) (.times (.n 5) (.x 6))) (.x 7)))) (.minus (.times (.n 10) (.x 3)))) (.times (.n 15) (.x 5))) (.minus (.times (.n 30) (.x 6)))) (.minus (.times (.n 6) (.x 7))))
    (.x 0) rfl

theorem dual_pad_difference (g b a : Int) :
    (g*b+a)-a =
    g*b := by
  exact reflect (fun | 0 => g | 1 => b | 2 => a | _ => 0)
    (.plus (.plus (.times (.x 0) (.x 1)) (.x 2)) (.minus (.x 2)))
    (.times (.x 0) (.x 1)) rfl

theorem two_slot_pad (g x a y b : Int) :
    (g*x+a)*(g*y+b)-a*(g*y+b)-b*(g*x+a)+a*b =
    g*g*x*y := by
  exact reflect (fun | 0 => g | 1 => x | 2 => a | 3 => y | 4 => b | _ => 0)
    (.plus (.plus (.plus (.times (.plus (.times (.x 0) (.x 1)) (.x 2)) (.plus (.times (.x 0) (.x 3)) (.x 4))) (.minus (.times (.x 2) (.plus (.times (.x 0) (.x 3)) (.x 4))))) (.minus (.times (.x 4) (.plus (.times (.x 0) (.x 1)) (.x 2))))) (.times (.x 2) (.x 4)))
    (.times (.times (.times (.x 0) (.x 0)) (.x 1)) (.x 3)) rfl

theorem nilpotent_inverse_coefficient (x y z : Int) :
    (x*y)-(x*z)-(z*y)+z*z =
    (x-z)*(y-z) := by
  exact reflect (fun | 0 => x | 1 => y | 2 => z | _ => 0)
    (.plus (.plus (.plus (.times (.x 0) (.x 1)) (.minus (.times (.x 0) (.x 2)))) (.minus (.times (.x 2) (.x 1)))) (.times (.x 2) (.x 2)))
    (.times (.plus (.x 0) (.minus (.x 2))) (.plus (.x 1) (.minus (.x 2)))) rfl

theorem triangular_offdiagonal (b x c a y z : Int) :
    b*x-c*a*y+(c*a-b)*z =
    -c*a*(y-x)+(c*a-b)*(z-x) := by
  exact reflect (fun | 0 => b | 1 => x | 2 => c | 3 => a | 4 => y | 5 => z | _ => 0)
    (.plus (.plus (.times (.x 0) (.x 1)) (.minus (.times (.times (.x 2) (.x 3)) (.x 4)))) (.times (.plus (.times (.x 2) (.x 3)) (.minus (.x 0))) (.x 5)))
    (.plus (.times (.times (.minus (.x 2)) (.x 3)) (.plus (.x 4) (.minus (.x 1)))) (.times (.plus (.times (.x 2) (.x 3)) (.minus (.x 0))) (.plus (.x 5) (.minus (.x 1))))) rfl

theorem window_order_correction (x y b c d : Int) :
    x-y+(b*c-d*c) =
    x-y-(d-b)*c := by
  exact reflect (fun | 0 => x | 1 => y | 2 => b | 3 => c | 4 => d | _ => 0)
    (.plus (.plus (.x 0) (.minus (.x 1))) (.plus (.times (.x 2) (.x 3)) (.minus (.times (.x 4) (.x 3)))))
    (.plus (.plus (.x 0) (.minus (.x 1))) (.minus (.times (.plus (.x 4) (.minus (.x 2))) (.x 3)))) rfl

theorem catalyst_2 (x u y v : Int) :
    (x+2*u)*(y+2*v)-2*((x+u)*(y+v))+x*y =
    2*u*v := by
  exact reflect (fun | 0 => x | 1 => u | 2 => y | 3 => v | _ => 0)
    (.plus (.plus (.times (.plus (.x 0) (.times (.n 2) (.x 1))) (.plus (.x 2) (.times (.n 2) (.x 3)))) (.minus (.times (.n 2) (.times (.plus (.x 0) (.x 1)) (.plus (.x 2) (.x 3)))))) (.times (.x 0) (.x 2)))
    (.times (.times (.n 2) (.x 1)) (.x 3)) rfl

theorem catalyst_3 (a x b y c z : Int) :
    (a+3*x)*(b+3*y)*(c+3*z)-3*((a+2*x)*(b+2*y)*(c+2*z))+3*((a+x)*(b+y)*(c+z))-a*b*c =
    6*x*y*z := by
  exact reflect (fun | 0 => a | 1 => x | 2 => b | 3 => y | 4 => c | 5 => z | _ => 0)
    (.plus (.plus (.plus (.times (.times (.plus (.x 0) (.times (.n 3) (.x 1))) (.plus (.x 2) (.times (.n 3) (.x 3)))) (.plus (.x 4) (.times (.n 3) (.x 5)))) (.minus (.times (.n 3) (.times (.times (.plus (.x 0) (.times (.n 2) (.x 1))) (.plus (.x 2) (.times (.n 2) (.x 3)))) (.plus (.x 4) (.times (.n 2) (.x 5))))))) (.times (.n 3) (.times (.times (.plus (.x 0) (.x 1)) (.plus (.x 2) (.x 3))) (.plus (.x 4) (.x 5))))) (.minus (.times (.times (.x 0) (.x 2)) (.x 4))))
    (.times (.times (.times (.n 6) (.x 1)) (.x 3)) (.x 5)) rfl

theorem jet_normalization (a l s b t : Int) :
    (a+l*s)*(b+l*t) =
    a*b+l*(a*t+b*s)+l*l*s*t := by
  exact reflect (fun | 0 => a | 1 => l | 2 => s | 3 => b | 4 => t | _ => 0)
    (.times (.plus (.x 0) (.times (.x 1) (.x 2))) (.plus (.x 3) (.times (.x 1) (.x 4))))
    (.plus (.plus (.times (.x 0) (.x 3)) (.times (.x 1) (.plus (.times (.x 0) (.x 4)) (.times (.x 3) (.x 2))))) (.times (.times (.times (.x 1) (.x 1)) (.x 2)) (.x 4))) rfl

theorem jet_variance (x y : Int) :
    2*(x*x+y*y)-(x+y)*(x+y) =
    (x-y)*(x-y) := by
  exact reflect (fun | 0 => x | 1 => y | _ => 0)
    (.plus (.times (.n 2) (.plus (.times (.x 0) (.x 0)) (.times (.x 1) (.x 1)))) (.minus (.times (.plus (.x 0) (.x 1)) (.plus (.x 0) (.x 1)))))
    (.times (.plus (.x 0) (.minus (.x 1))) (.plus (.x 0) (.minus (.x 1)))) rfl

theorem jet_covariance (u x v y : Int) :
    2*(u*x+v*y)-(u+v)*(x+y) =
    (u-v)*(x-y) := by
  exact reflect (fun | 0 => u | 1 => x | 2 => v | 3 => y | _ => 0)
    (.plus (.times (.n 2) (.plus (.times (.x 0) (.x 1)) (.times (.x 2) (.x 3)))) (.minus (.times (.plus (.x 0) (.x 2)) (.plus (.x 1) (.x 3)))))
    (.times (.plus (.x 0) (.minus (.x 2))) (.plus (.x 1) (.minus (.x 3)))) rfl

theorem jet_candidate_residual (z x y : Int) :
    (2*z-(x+y))*(2*z-(x+y))-(2*(x*x+y*y)-(x+y)*(x+y)) =
    4*(z-x)*(z-y) := by
  exact reflect (fun | 0 => z | 1 => x | 2 => y | _ => 0)
    (.plus (.times (.plus (.times (.n 2) (.x 0)) (.minus (.plus (.x 1) (.x 2)))) (.plus (.times (.n 2) (.x 0)) (.minus (.plus (.x 1) (.x 2))))) (.minus (.plus (.times (.n 2) (.plus (.times (.x 1) (.x 1)) (.times (.x 2) (.x 2)))) (.minus (.times (.plus (.x 1) (.x 2)) (.plus (.x 1) (.x 2)))))))
    (.times (.times (.n 4) (.plus (.x 0) (.minus (.x 1)))) (.plus (.x 0) (.minus (.x 2)))) rfl

theorem tag_numerator (u x v y : Int) :
    2*(u*x+v*y)-(u+v)*(x+y)+(x-y)*(u+v) =
    2*(x-y)*u := by
  exact reflect (fun | 0 => u | 1 => x | 2 => v | 3 => y | _ => 0)
    (.plus (.plus (.times (.n 2) (.plus (.times (.x 0) (.x 1)) (.times (.x 2) (.x 3)))) (.minus (.times (.plus (.x 0) (.x 2)) (.plus (.x 1) (.x 3))))) (.times (.plus (.x 1) (.minus (.x 3))) (.plus (.x 0) (.x 2))))
    (.times (.times (.n 2) (.plus (.x 1) (.minus (.x 3)))) (.x 0)) rfl

theorem crt_step (z m t x : Int) :
    (z+m*t)-x =
    (z-x)+m*t := by
  exact reflect (fun | 0 => z | 1 => m | 2 => t | 3 => x | _ => 0)
    (.plus (.plus (.x 0) (.times (.x 1) (.x 2))) (.minus (.x 3)))
    (.plus (.plus (.x 0) (.minus (.x 3))) (.times (.x 1) (.x 2))) rfl

theorem lift_difference (r m t : Int) :
    (r+m*t)*(r+m*t)-r*r =
    m*t*(2*r+m*t) := by
  exact reflect (fun | 0 => r | 1 => m | 2 => t | _ => 0)
    (.plus (.times (.plus (.x 0) (.times (.x 1) (.x 2))) (.plus (.x 0) (.times (.x 1) (.x 2)))) (.minus (.times (.x 0) (.x 0))))
    (.times (.times (.x 1) (.x 2)) (.plus (.times (.n 2) (.x 0)) (.times (.x 1) (.x 2)))) rfl

theorem quadratic_exchange (a m b : Int) :
    (a+m)*(a+m)+(b-m)*(b-m)-(a*a+b*b) =
    2*m*(a-b+m) := by
  exact reflect (fun | 0 => a | 1 => m | 2 => b | _ => 0)
    (.plus (.plus (.times (.plus (.x 0) (.x 1)) (.plus (.x 0) (.x 1))) (.times (.plus (.x 2) (.minus (.x 1))) (.plus (.x 2) (.minus (.x 1))))) (.minus (.plus (.times (.x 0) (.x 0)) (.times (.x 2) (.x 2)))))
    (.times (.times (.n 2) (.x 1)) (.plus (.plus (.x 0) (.minus (.x 2))) (.x 1))) rfl

theorem zero_mass_shift (x m i y j : Int) :
    (x+m*i)+(y+m*j) =
    x+y+m*(i+j) := by
  exact reflect (fun | 0 => x | 1 => m | 2 => i | 3 => y | 4 => j | _ => 0)
    (.plus (.plus (.x 0) (.times (.x 1) (.x 2))) (.plus (.x 3) (.times (.x 1) (.x 4))))
    (.plus (.plus (.x 0) (.x 3)) (.times (.x 1) (.plus (.x 2) (.x 4)))) rfl

theorem translated_variance (x z y : Int) :
    (x-z)*(x-z)+(y-z)*(y-z) =
    x*x+y*y-2*z*(x+y)+2*z*z := by
  exact reflect (fun | 0 => x | 1 => z | 2 => y | _ => 0)
    (.plus (.times (.plus (.x 0) (.minus (.x 1))) (.plus (.x 0) (.minus (.x 1)))) (.times (.plus (.x 2) (.minus (.x 1))) (.plus (.x 2) (.minus (.x 1)))))
    (.plus (.plus (.plus (.times (.x 0) (.x 0)) (.times (.x 2) (.x 2))) (.minus (.times (.times (.n 2) (.x 1)) (.plus (.x 0) (.x 2))))) (.times (.times (.n 2) (.x 1)) (.x 1))) rfl

theorem sub_diag (a : Int) :
    a-a =
    0 := by
  exact reflect (fun | 0 => a | _ => 0)
    (.plus (.x 0) (.minus (.x 0)))
    (.n 0) rfl

theorem sub_chain (b a c : Int) :
    (b-a)+(c-b) =
    c-a := by
  exact reflect (fun | 0 => b | 1 => a | 2 => c | _ => 0)
    (.plus (.plus (.x 0) (.minus (.x 1))) (.plus (.x 2) (.minus (.x 0))))
    (.plus (.x 2) (.minus (.x 1))) rfl

theorem sub_plus (b a d c : Int) :
    (b-a)+(d-c) =
    (b+d)-(a+c) := by
  exact reflect (fun | 0 => b | 1 => a | 2 => d | 3 => c | _ => 0)
    (.plus (.plus (.x 0) (.minus (.x 1))) (.plus (.x 2) (.minus (.x 3))))
    (.plus (.plus (.x 0) (.x 2)) (.minus (.plus (.x 1) (.x 3)))) rfl

theorem step_back (x : Int) :
    x+1-1 =
    x := by
  exact reflect (fun | 0 => x | _ => 0)
    (.plus (.plus (.x 0) (.n 1)) (.minus (.n 1)))
    (.x 0) rfl

theorem rev_pred (x : Int) :
    -(x-1) =
    -x+1 := by
  exact reflect (fun | 0 => x | _ => 0)
    (.minus (.plus (.x 0) (.minus (.n 1))))
    (.plus (.minus (.x 0)) (.n 1)) rfl

theorem rev_succ (x : Int) :
    -(x+1) =
    -x-1 := by
  exact reflect (fun | 0 => x | _ => 0)
    (.minus (.plus (.x 0) (.n 1)))
    (.plus (.minus (.x 0)) (.minus (.n 1))) rfl

theorem cancel_gap (a c b : Int) :
    (a+c)-(a+b) =
    c-b := by
  exact reflect (fun | 0 => a | 1 => c | 2 => b | _ => 0)
    (.plus (.plus (.x 0) (.x 1)) (.minus (.plus (.x 0) (.x 2))))
    (.plus (.x 1) (.minus (.x 2))) rfl

theorem neg_flip (x : Int) :
    (x-(-x)) =
    x+x := by
  exact reflect (fun | 0 => x | _ => 0)
    (.plus (.x 0) (.minus (.minus (.x 0))))
    (.plus (.x 0) (.x 0)) rfl

theorem neg_flip_other (x : Int) :
    -x-x =
    -x+(-x) := by
  exact reflect (fun | 0 => x | _ => 0)
    (.plus (.minus (.x 0)) (.minus (.x 0)))
    (.plus (.minus (.x 0)) (.minus (.x 0))) rfl

theorem convex_affine (a s t b c : Int) :
    (a-s*(t-1)+(b-s*(t+1)))-((c-s*t)+(c-s*t)) =
    a+b-(c+c) := by
  exact reflect (fun | 0 => a | 1 => s | 2 => t | 3 => b | 4 => c | _ => 0)
    (.plus (.plus (.plus (.x 0) (.minus (.times (.x 1) (.plus (.x 2) (.minus (.n 1)))))) (.plus (.x 3) (.minus (.times (.x 1) (.plus (.x 2) (.n 1)))))) (.minus (.plus (.plus (.x 4) (.minus (.times (.x 1) (.x 2)))) (.plus (.x 4) (.minus (.times (.x 1) (.x 2)))))))
    (.plus (.plus (.x 0) (.x 3)) (.minus (.plus (.x 4) (.x 4)))) rfl

theorem square_difference (x m t : Int) :
    (x+m*(t-1))*(x+m*(t-1))+(x+m*(t+1))*(x+m*(t+1))-((x+m*t)*(x+m*t)+(x+m*t)*(x+m*t)) =
    m*m+m*m := by
  exact reflect (fun | 0 => x | 1 => m | 2 => t | _ => 0)
    (.plus (.plus (.times (.plus (.x 0) (.times (.x 1) (.plus (.x 2) (.minus (.n 1))))) (.plus (.x 0) (.times (.x 1) (.plus (.x 2) (.minus (.n 1)))))) (.times (.plus (.x 0) (.times (.x 1) (.plus (.x 2) (.n 1)))) (.plus (.x 0) (.times (.x 1) (.plus (.x 2) (.n 1)))))) (.minus (.plus (.times (.plus (.x 0) (.times (.x 1) (.x 2))) (.plus (.x 0) (.times (.x 1) (.x 2)))) (.times (.plus (.x 0) (.times (.x 1) (.x 2))) (.plus (.x 0) (.times (.x 1) (.x 2)))))))
    (.plus (.times (.x 1) (.x 1)) (.times (.x 1) (.x 1))) rfl

theorem bracket_right (a s b : Int) :
    (a-s*1)-(b-s*0) =
    (a-b)-s := by
  exact reflect (fun | 0 => a | 1 => s | 2 => b | _ => 0)
    (.plus (.plus (.x 0) (.minus (.times (.x 1) (.n 1)))) (.minus (.plus (.x 2) (.minus (.times (.x 1) (.n 0))))))
    (.plus (.plus (.x 0) (.minus (.x 2))) (.minus (.x 1))) rfl

theorem bracket_left (a s b : Int) :
    (a-s*(-1))-(b-s*0) =
    s-(b-a) := by
  exact reflect (fun | 0 => a | 1 => s | 2 => b | _ => 0)
    (.plus (.plus (.x 0) (.minus (.times (.x 1) (.minus (.n 1))))) (.minus (.plus (.x 2) (.minus (.times (.x 1) (.n 0))))))
    (.plus (.x 1) (.minus (.plus (.x 2) (.minus (.x 0))))) rfl

theorem zero_charge (a s : Int) :
    (a-s*0) =
    a := by
  exact reflect (fun | 0 => a | 1 => s | _ => 0)
    (.plus (.x 0) (.minus (.times (.x 1) (.n 0))))
    (.x 0) rfl

theorem move_charge (a s t b : Int) :
    (a-s*t)-b =
    a-(b+s*t) := by
  exact reflect (fun | 0 => a | 1 => s | 2 => t | 3 => b | _ => 0)
    (.plus (.plus (.x 0) (.minus (.times (.x 1) (.x 2)))) (.minus (.x 3)))
    (.plus (.x 0) (.minus (.plus (.x 3) (.times (.x 1) (.x 2))))) rfl

theorem mid_sum (x m t : Int) :
    x+m*t+(x+m*t) =
    x+m*(t-1)+(x+m*(t+1)) := by
  exact reflect (fun | 0 => x | 1 => m | 2 => t | _ => 0)
    (.plus (.plus (.x 0) (.times (.x 1) (.x 2))) (.plus (.x 0) (.times (.x 1) (.x 2))))
    (.plus (.plus (.x 0) (.times (.x 1) (.plus (.x 2) (.minus (.n 1))))) (.plus (.x 0) (.times (.x 1) (.plus (.x 2) (.n 1))))) rfl

theorem mid_minus (x m t : Int) :
    -(x+m*t)+(-(x+m*t)) =
    -(x+m*(t-1))+(-(x+m*(t+1))) := by
  exact reflect (fun | 0 => x | 1 => m | 2 => t | _ => 0)
    (.plus (.minus (.plus (.x 0) (.times (.x 1) (.x 2)))) (.minus (.plus (.x 0) (.times (.x 1) (.x 2)))))
    (.plus (.minus (.plus (.x 0) (.times (.x 1) (.plus (.x 2) (.minus (.n 1)))))) (.minus (.plus (.x 0) (.times (.x 1) (.plus (.x 2) (.n 1)))))) rfl

theorem shared_mass (a s t b u : Int) :
    (a+s*t)+(b+s*u) =
    (a+b)+s*(t+u) := by
  exact reflect (fun | 0 => a | 1 => s | 2 => t | 3 => b | 4 => u | _ => 0)
    (.plus (.plus (.x 0) (.times (.x 1) (.x 2))) (.plus (.x 3) (.times (.x 1) (.x 4))))
    (.plus (.plus (.x 0) (.x 3)) (.times (.x 1) (.plus (.x 2) (.x 4)))) rfl

theorem commuting_jet (a l x b y : Int) :
    (a+l*x)*(b+l*y)-(a*b+l*(a*y+b*x)) =
    l*l*x*y := by
  exact reflect (fun | 0 => a | 1 => l | 2 => x | 3 => b | 4 => y | _ => 0)
    (.plus (.times (.plus (.x 0) (.times (.x 1) (.x 2))) (.plus (.x 3) (.times (.x 1) (.x 4)))) (.minus (.plus (.times (.x 0) (.x 3)) (.times (.x 1) (.plus (.times (.x 0) (.x 4)) (.times (.x 3) (.x 2)))))))
    (.times (.times (.times (.x 1) (.x 1)) (.x 2)) (.x 4)) rfl

theorem translated_identity (t x h : Int) :
    (1-t*t)*t+(x+h)*(x+h-1)*(1+3*t-2*(x+h))-(x+h-t)*(x+h-t-1)*(1+3*t-2*x) =
    -2*(2*t+h)*(x+h-t)*(x+h-t-1) := by
  exact reflect (fun | 0 => t | 1 => x | 2 => h | _ => 0)
    (.plus (.plus (.times (.plus (.n 1) (.minus (.times (.x 0) (.x 0)))) (.x 0)) (.times (.times (.plus (.x 1) (.x 2)) (.plus (.plus (.x 1) (.x 2)) (.minus (.n 1)))) (.plus (.plus (.n 1) (.times (.n 3) (.x 0))) (.minus (.times (.n 2) (.plus (.x 1) (.x 2))))))) (.minus (.times (.times (.plus (.plus (.x 1) (.x 2)) (.minus (.x 0))) (.plus (.plus (.plus (.x 1) (.x 2)) (.minus (.x 0))) (.minus (.n 1)))) (.plus (.plus (.n 1) (.times (.n 3) (.x 0))) (.minus (.times (.n 2) (.x 1)))))))
    (.times (.times (.times (.minus (.n 2)) (.plus (.times (.n 2) (.x 0)) (.x 2))) (.plus (.plus (.x 1) (.x 2)) (.minus (.x 0)))) (.plus (.plus (.plus (.x 1) (.x 2)) (.minus (.x 0))) (.minus (.n 1)))) rfl

theorem shift_factor (x h j : Int) :
    x+h-h*(j+1) =
    x-h*j := by
  exact reflect (fun | 0 => x | 1 => h | 2 => j | _ => 0)
    (.plus (.plus (.x 0) (.x 1)) (.minus (.times (.x 1) (.plus (.x 2) (.n 1)))))
    (.plus (.x 0) (.minus (.times (.x 1) (.x 2)))) rfl

theorem multiple_reassociation (a D x B u y v : Int) :
    a*(D*x+B*u)+(D*y+B*v) =
    D*(a*x+y)+B*(a*u+v) := by
  exact reflect (fun | 0 => a | 1 => D | 2 => x | 3 => B | 4 => u | 5 => y | 6 => v | _ => 0)
    (.plus (.times (.x 0) (.plus (.times (.x 1) (.x 2)) (.times (.x 3) (.x 4)))) (.plus (.times (.x 1) (.x 5)) (.times (.x 3) (.x 6))))
    (.plus (.times (.x 1) (.plus (.times (.x 0) (.x 2)) (.x 5))) (.times (.x 3) (.plus (.times (.x 0) (.x 4)) (.x 6)))) rfl

theorem cancel_unit (J D K B y : Int) :
    (J*D+K*B)*y =
    J*(D*y)+K*B*y := by
  exact reflect (fun | 0 => J | 1 => D | 2 => K | 3 => B | 4 => y | _ => 0)
    (.times (.plus (.times (.x 0) (.x 1)) (.times (.x 2) (.x 3))) (.x 4))
    (.plus (.times (.x 0) (.times (.x 1) (.x 4))) (.times (.times (.x 2) (.x 3)) (.x 4))) rfl

theorem transfer_multiple (J B z K y : Int) :
    J*(B*z)+K*B*y =
    B*(J*z+K*y) := by
  exact reflect (fun | 0 => J | 1 => B | 2 => z | 3 => K | 4 => y | _ => 0)
    (.plus (.times (.x 0) (.times (.x 1) (.x 2))) (.times (.times (.x 3) (.x 1)) (.x 4)))
    (.times (.x 1) (.plus (.times (.x 0) (.x 2)) (.times (.x 3) (.x 4)))) rfl

theorem mass_reassociate (x B u v : Int) :
    x+B*u+B*v =
    x+B*(u+v) := by
  exact reflect (fun | 0 => x | 1 => B | 2 => u | 3 => v | _ => 0)
    (.plus (.plus (.x 0) (.times (.x 1) (.x 2))) (.times (.x 1) (.x 3)))
    (.plus (.x 0) (.times (.x 1) (.plus (.x 2) (.x 3)))) rfl

theorem shift_reverse (x B u v : Int) :
    x+B*u-B*v =
    x+B*(u-v) := by
  exact reflect (fun | 0 => x | 1 => B | 2 => u | 3 => v | _ => 0)
    (.plus (.plus (.x 0) (.times (.x 1) (.x 2))) (.minus (.times (.x 1) (.x 3))))
    (.plus (.x 0) (.times (.x 1) (.plus (.x 2) (.minus (.x 3))))) rfl

theorem shift_succ (h t b : Int) :
    h*t+b+h =
    h*(t+1)+b := by
  exact reflect (fun | 0 => h | 1 => t | 2 => b | _ => 0)
    (.plus (.plus (.times (.x 0) (.x 1)) (.x 2)) (.x 0))
    (.plus (.times (.x 0) (.plus (.x 1) (.n 1))) (.x 2)) rfl

theorem shift_pred (h t b : Int) :
    h*(t-1)+b+h =
    h*t+b := by
  exact reflect (fun | 0 => h | 1 => t | 2 => b | _ => 0)
    (.plus (.plus (.times (.x 0) (.plus (.x 1) (.minus (.n 1)))) (.x 2)) (.x 0))
    (.plus (.times (.x 0) (.x 1)) (.x 2)) rfl

theorem undo_step (x y : Int) :
    x+y-y =
    x := by
  exact reflect (fun | 0 => x | 1 => y | _ => 0)
    (.plus (.plus (.x 0) (.x 1)) (.minus (.x 1)))
    (.x 0) rfl

theorem translate_zero (A x B i : Int) :
    A*(x+B*i)-A*x =
    B*(A*i) := by
  exact reflect (fun | 0 => A | 1 => x | 2 => B | 3 => i | _ => 0)
    (.plus (.times (.x 0) (.plus (.x 1) (.times (.x 2) (.x 3)))) (.minus (.times (.x 0) (.x 1))))
    (.times (.x 2) (.times (.x 0) (.x 3))) rfl

theorem stencil_sign (h s a H : Int) :
    (h-s)*(a+a)+2*(h+s-H)*(-a) =
    -2*(2*s-H)*a := by
  exact reflect (fun | 0 => h | 1 => s | 2 => a | 3 => H | _ => 0)
    (.plus (.times (.plus (.x 0) (.minus (.x 1))) (.plus (.x 2) (.x 2))) (.times (.times (.n 2) (.plus (.plus (.x 0) (.x 1)) (.minus (.x 3)))) (.minus (.x 2))))
    (.times (.times (.minus (.n 2)) (.plus (.times (.n 2) (.x 1)) (.minus (.x 3)))) (.x 2)) rfl

theorem stencil_aggregate (h H n a : Int) :
    (h-H*(n+1))*(a+a)+2*(h+H*n)*(-a) =
    -2*H*(2*n+1)*a := by
  exact reflect (fun | 0 => h | 1 => H | 2 => n | 3 => a | _ => 0)
    (.plus (.times (.plus (.x 0) (.minus (.times (.x 1) (.plus (.x 2) (.n 1))))) (.plus (.x 3) (.x 3))) (.times (.times (.n 2) (.plus (.x 0) (.times (.x 1) (.x 2)))) (.minus (.x 3))))
    (.times (.times (.times (.minus (.n 2)) (.x 1)) (.plus (.times (.n 2) (.x 2)) (.n 1))) (.x 3)) rfl

theorem move_split (Z X p u v : Int) :
    (Z*X+p*u)-(Z*X+p*v) =
    p*(u-v) := by
  exact reflect (fun | 0 => Z | 1 => X | 2 => p | 3 => u | 4 => v | _ => 0)
    (.plus (.plus (.times (.x 0) (.x 1)) (.times (.x 2) (.x 3))) (.minus (.plus (.times (.x 0) (.x 1)) (.times (.x 2) (.x 4)))))
    (.times (.x 2) (.plus (.x 3) (.minus (.x 4)))) rfl

theorem shift_reconstruction (f x y a r s : Int) :
    f*(x+y)+a*(r+s) =
    (f*x+a*r)+(f*y+a*s) := by
  exact reflect (fun | 0 => f | 1 => x | 2 => y | 3 => a | 4 => r | 5 => s | _ => 0)
    (.plus (.times (.x 0) (.plus (.x 1) (.x 2))) (.times (.x 3) (.plus (.x 4) (.x 5))))
    (.plus (.plus (.times (.x 0) (.x 1)) (.times (.x 3) (.x 4))) (.plus (.times (.x 0) (.x 2)) (.times (.x 3) (.x 5)))) rfl

theorem mixed_cross (u c v : Int) :
    (u+c*v)*(u+c*v) =
    u*u+c*(2*(u*v)+c*(v*v)) := by
  exact reflect (fun | 0 => u | 1 => c | 2 => v | _ => 0)
    (.times (.plus (.x 0) (.times (.x 1) (.x 2))) (.plus (.x 0) (.times (.x 1) (.x 2))))
    (.plus (.times (.x 0) (.x 0)) (.times (.x 1) (.plus (.times (.n 2) (.times (.x 0) (.x 2))) (.times (.x 1) (.times (.x 2) (.x 2)))))) rfl

theorem mixed_cubic (u c v : Int) :
    (u+c*v)*(u+c*v)*(u+c*v) =
    u*u*u+c*(3*u*u*v+c*(3*u*v*v+c*v*v*v)) := by
  exact reflect (fun | 0 => u | 1 => c | 2 => v | _ => 0)
    (.times (.times (.plus (.x 0) (.times (.x 1) (.x 2))) (.plus (.x 0) (.times (.x 1) (.x 2)))) (.plus (.x 0) (.times (.x 1) (.x 2))))
    (.plus (.times (.times (.x 0) (.x 0)) (.x 0)) (.times (.x 1) (.plus (.times (.times (.times (.n 3) (.x 0)) (.x 0)) (.x 2)) (.times (.x 1) (.plus (.times (.times (.times (.n 3) (.x 0)) (.x 2)) (.x 2)) (.times (.times (.times (.x 1) (.x 2)) (.x 2)) (.x 2))))))) rfl

theorem newton_two (x y : Int) :
    (x+y)*(x+y)-(x*x+y*y) =
    2*(x*y) := by
  exact reflect (fun | 0 => x | 1 => y | _ => 0)
    (.plus (.times (.plus (.x 0) (.x 1)) (.plus (.x 0) (.x 1))) (.minus (.plus (.times (.x 0) (.x 0)) (.times (.x 1) (.x 1)))))
    (.times (.n 2) (.times (.x 0) (.x 1))) rfl

theorem newton_three (x y z : Int) :
    (x+y+z)*(x+y+z)*(x+y+z)-3*(x+y+z)*(x*x+y*y+z*z)+2*(x*x*x+y*y*y+z*z*z) =
    6*x*y*z := by
  exact reflect (fun | 0 => x | 1 => y | 2 => z | _ => 0)
    (.plus (.plus (.times (.times (.plus (.plus (.x 0) (.x 1)) (.x 2)) (.plus (.plus (.x 0) (.x 1)) (.x 2))) (.plus (.plus (.x 0) (.x 1)) (.x 2))) (.minus (.times (.times (.n 3) (.plus (.plus (.x 0) (.x 1)) (.x 2))) (.plus (.plus (.times (.x 0) (.x 0)) (.times (.x 1) (.x 1))) (.times (.x 2) (.x 2)))))) (.times (.n 2) (.plus (.plus (.times (.times (.x 0) (.x 0)) (.x 0)) (.times (.times (.x 1) (.x 1)) (.x 1))) (.times (.times (.x 2) (.x 2)) (.x 2)))))
    (.times (.times (.times (.n 6) (.x 0)) (.x 1)) (.x 2)) rfl

theorem cubic_tag (x t y u w : Int) :
    (x*x*t+y*y*u)-(x+y)*(x*t+y*u)+x*y*(t+u+w) =
    x*y*w := by
  exact reflect (fun | 0 => x | 1 => t | 2 => y | 3 => u | 4 => w | _ => 0)
    (.plus (.plus (.plus (.times (.times (.x 0) (.x 0)) (.x 1)) (.times (.times (.x 2) (.x 2)) (.x 3))) (.minus (.times (.plus (.x 0) (.x 2)) (.plus (.times (.x 0) (.x 1)) (.times (.x 2) (.x 3)))))) (.times (.times (.x 0) (.x 2)) (.plus (.plus (.x 1) (.x 3)) (.x 4))))
    (.times (.times (.x 0) (.x 2)) (.x 4)) rfl

theorem double_tag (x w s t : Int) :
    (x*w)-x*(w+s+t) =
    (-x)*(s+t) := by
  exact reflect (fun | 0 => x | 1 => w | 2 => s | 3 => t | _ => 0)
    (.plus (.times (.x 0) (.x 1)) (.minus (.times (.x 0) (.plus (.plus (.x 1) (.x 2)) (.x 3)))))
    (.times (.minus (.x 0)) (.plus (.x 2) (.x 3))) rfl

theorem triple_tag_gap (a b : Int) :
    2*(a*a+b*b)-(a+b)*(a+b) =
    (a-b)*(a-b) := by
  exact reflect (fun | 0 => a | 1 => b | _ => 0)
    (.plus (.times (.n 2) (.plus (.times (.x 0) (.x 0)) (.times (.x 1) (.x 1)))) (.minus (.times (.plus (.x 0) (.x 1)) (.plus (.x 0) (.x 1)))))
    (.times (.plus (.x 0) (.minus (.x 1))) (.plus (.x 0) (.minus (.x 1)))) rfl

theorem variance_seam (x t : Int) :
    (x-t)*(x-t) =
    x*x-2*(x*t)+t*t := by
  exact reflect (fun | 0 => x | 1 => t | _ => 0)
    (.times (.plus (.x 0) (.minus (.x 1))) (.plus (.x 0) (.minus (.x 1))))
    (.plus (.plus (.times (.x 0) (.x 0)) (.minus (.times (.n 2) (.times (.x 0) (.x 1))))) (.times (.x 1) (.x 1))) rfl

theorem ceiling_weights (a b x y : Int) :
    (a+b)*(x+y)-(a*x+b*y) =
    a*y+b*x := by
  exact reflect (fun | 0 => a | 1 => b | 2 => x | 3 => y | _ => 0)
    (.plus (.times (.plus (.x 0) (.x 1)) (.plus (.x 2) (.x 3))) (.minus (.plus (.times (.x 0) (.x 2)) (.times (.x 1) (.x 3)))))
    (.plus (.times (.x 0) (.x 3)) (.times (.x 1) (.x 2))) rfl

theorem mul_translate (x H : Int) :
    (x+H)-H =
    x := by
  exact reflect (fun | 0 => x | 1 => H | _ => 0)
    (.plus (.plus (.x 0) (.x 1)) (.minus (.x 1)))
    (.x 0) rfl

theorem translation_cross (x H n : Int) :
    x+H-H*(n+1) =
    x-H*n := by
  exact reflect (fun | 0 => x | 1 => H | 2 => n | _ => 0)
    (.plus (.plus (.x 0) (.x 1)) (.minus (.times (.x 1) (.plus (.x 2) (.n 1)))))
    (.plus (.x 0) (.minus (.times (.x 1) (.x 2)))) rfl

theorem reorder3 (a b c : Int) :
    a*(b*c) =
    b*(a*c) := by
  exact reflect (fun | 0 => a | 1 => b | 2 => c | _ => 0)
    (.times (.x 0) (.times (.x 1) (.x 2)))
    (.times (.x 1) (.times (.x 0) (.x 2))) rfl

theorem sub_both (x H : Int) :
    (x+H)-x =
    H := by
  exact reflect (fun | 0 => x | 1 => H | _ => 0)
    (.plus (.plus (.x 0) (.x 1)) (.minus (.x 0)))
    (.x 1) rfl

theorem recur_collect (t F a W U L V R : Int) :
    (1-t*t)*(F+t*(a*W))+a*(U*W)*L-((1-t*t)*F+a*(V*W)*R) =
    ((1-t*t)*t+U*L-V*R)*a*W := by
  exact reflect (fun | 0 => t | 1 => F | 2 => a | 3 => W | 4 => U | 5 => L | 6 => V | 7 => R | _ => 0)
    (.plus (.plus (.times (.plus (.n 1) (.minus (.times (.x 0) (.x 0)))) (.plus (.x 1) (.times (.x 0) (.times (.x 2) (.x 3))))) (.times (.times (.x 2) (.times (.x 4) (.x 3))) (.x 5))) (.minus (.plus (.times (.plus (.n 1) (.minus (.times (.x 0) (.x 0)))) (.x 1)) (.times (.times (.x 2) (.times (.x 6) (.x 3))) (.x 7)))))
    (.times (.times (.plus (.plus (.times (.plus (.n 1) (.minus (.times (.x 0) (.x 0)))) (.x 0)) (.times (.x 4) (.x 5))) (.minus (.times (.x 6) (.x 7)))) (.x 2)) (.x 3)) rfl

theorem recur_scale (H k V a W : Int) :
    (-2*(2*(H*k)+H)*V)*a*W =
    H*(-2*(2*k+1)*a)*(V*W) := by
  exact reflect (fun | 0 => H | 1 => k | 2 => V | 3 => a | 4 => W | _ => 0)
    (.times (.times (.times (.times (.minus (.n 2)) (.plus (.times (.n 2) (.times (.x 0) (.x 1))) (.x 0))) (.x 2)) (.x 3)) (.x 4))
    (.times (.times (.x 0) (.times (.times (.minus (.n 2)) (.plus (.times (.n 2) (.x 1)) (.n 1))) (.x 3))) (.times (.x 2) (.x 4))) rfl

theorem invert_difference (x y : Int) :
    x+(y-x) =
    y := by
  exact reflect (fun | 0 => x | 1 => y | _ => 0)
    (.plus (.x 0) (.plus (.x 1) (.minus (.x 0))))
    (.x 1) rfl

theorem choose_next_left (t n a b : Int) :
    ((t+1)-(n+1))*(a+b) =
    (t-n)*a+((t-(n+1))*b+b) := by
  exact reflect (fun | 0 => t | 1 => n | 2 => a | 3 => b | _ => 0)
    (.times (.plus (.plus (.x 0) (.n 1)) (.minus (.plus (.x 1) (.n 1)))) (.plus (.x 2) (.x 3)))
    (.plus (.times (.plus (.x 0) (.minus (.x 1))) (.x 2)) (.plus (.times (.plus (.x 0) (.minus (.plus (.x 1) (.n 1)))) (.x 3)) (.x 3))) rfl

theorem choose_next_right (n b c : Int) :
    (n+1)*b+((n+1+1)*c+b) =
    (n+1+1)*(b+c) := by
  exact reflect (fun | 0 => n | 1 => b | 2 => c | _ => 0)
    (.plus (.times (.plus (.x 0) (.n 1)) (.x 1)) (.plus (.times (.plus (.plus (.x 0) (.n 1)) (.n 1)) (.x 2)) (.x 1)))
    (.times (.plus (.plus (.x 0) (.n 1)) (.n 1)) (.plus (.x 1) (.x 2))) rfl

theorem choose_top_left (t a : Int) :
    ((t+1)-0)*a =
    a+(t-0)*a := by
  exact reflect (fun | 0 => t | 1 => a | _ => 0)
    (.times (.plus (.plus (.x 0) (.n 1)) (.minus (.n 0))) (.x 1))
    (.plus (.x 1) (.times (.plus (.x 0) (.minus (.n 0))) (.x 1))) rfl

theorem choose_neg_left (t n u x : Int) :
    (t-1-(n+1))*(u-x) =
    (t-(n+1))*u-(t-1-n)*x-(u-x) := by
  exact reflect (fun | 0 => t | 1 => n | 2 => u | 3 => x | _ => 0)
    (.times (.plus (.plus (.x 0) (.minus (.n 1))) (.minus (.plus (.x 1) (.n 1)))) (.plus (.x 2) (.minus (.x 3))))
    (.plus (.plus (.times (.plus (.x 0) (.minus (.plus (.x 1) (.n 1)))) (.x 2)) (.minus (.times (.plus (.plus (.x 0) (.minus (.n 1))) (.minus (.x 1))) (.x 3)))) (.minus (.plus (.x 2) (.minus (.x 3))))) rfl

theorem choose_neg_right (n v y : Int) :
    (n+1+1)*v-(n+1)*y-y =
    (n+1+1)*(v-y) := by
  exact reflect (fun | 0 => n | 1 => v | 2 => y | _ => 0)
    (.plus (.plus (.times (.plus (.plus (.x 0) (.n 1)) (.n 1)) (.x 1)) (.minus (.times (.plus (.x 0) (.n 1)) (.x 2)))) (.minus (.x 2)))
    (.times (.plus (.plus (.x 0) (.n 1)) (.n 1)) (.plus (.x 1) (.minus (.x 2)))) rfl

theorem choose_neg_first (t a : Int) :
    (t-1-0)*a =
    (t-0)*a-a := by
  exact reflect (fun | 0 => t | 1 => a | _ => 0)
    (.times (.plus (.plus (.x 0) (.minus (.n 1))) (.minus (.n 0))) (.x 1))
    (.plus (.times (.plus (.x 0) (.minus (.n 0))) (.x 1)) (.minus (.x 1))) rfl

theorem choose_ratio (n a b : Int) :
    (n+1)*(a+b) =
    (n+1)*a+(n+1)*b := by
  exact reflect (fun | 0 => n | 1 => a | 2 => b | _ => 0)
    (.times (.plus (.x 0) (.n 1)) (.plus (.x 1) (.x 2)))
    (.plus (.times (.plus (.x 0) (.n 1)) (.x 1)) (.times (.plus (.x 0) (.n 1)) (.x 2))) rfl

theorem choose_top_right (n a t : Int) :
    (n+1)*a+(t-n)*a =
    (t+1)*a := by
  exact reflect (fun | 0 => n | 1 => a | 2 => t | _ => 0)
    (.plus (.times (.plus (.x 0) (.n 1)) (.x 1)) (.times (.plus (.x 2) (.minus (.x 0))) (.x 1)))
    (.times (.plus (.x 2) (.n 1)) (.x 1)) rfl

theorem step_one (t n : Int) :
    (t+1)-(n+1) =
    t-n := by
  exact reflect (fun | 0 => t | 1 => n | _ => 0)
    (.plus (.plus (.x 0) (.n 1)) (.minus (.plus (.x 1) (.n 1))))
    (.plus (.x 0) (.minus (.x 1))) rfl

theorem weight_reassoc (H t n w M c r : Int) :
    (H*(t-n)*w)*(M*c*r) =
    (H*M)*((t-n)*c)*(w*r) := by
  exact reflect (fun | 0 => H | 1 => t | 2 => n | 3 => w | 4 => M | 5 => c | 6 => r | _ => 0)
    (.times (.times (.times (.x 0) (.plus (.x 1) (.minus (.x 2)))) (.x 3)) (.times (.times (.x 4) (.x 5)) (.x 6)))
    (.times (.times (.times (.x 0) (.x 4)) (.times (.plus (.x 1) (.minus (.x 2))) (.x 5))) (.times (.x 3) (.x 6))) rfl

theorem weight_recast (H M n a b : Int) :
    (H*M)*((n+1)*a)*b =
    (H*(n+1)*M)*a*b := by
  exact reflect (fun | 0 => H | 1 => M | 2 => n | 3 => a | 4 => b | _ => 0)
    (.times (.times (.times (.x 0) (.x 1)) (.times (.plus (.x 2) (.n 1)) (.x 3))) (.x 4))
    (.times (.times (.times (.times (.x 0) (.plus (.x 2) (.n 1))) (.x 1)) (.x 3)) (.x 4)) rfl

theorem weight_zero (H t n : Int) :
    H*t+0-H*n =
    H*(t-n) := by
  exact reflect (fun | 0 => H | 1 => t | 2 => n | _ => 0)
    (.plus (.plus (.times (.x 0) (.x 1)) (.n 0)) (.minus (.times (.x 0) (.x 2))))
    (.times (.x 0) (.plus (.x 1) (.minus (.x 2)))) rfl

theorem weight_one (H t n : Int) :
    H*t+1-H*n-1 =
    H*(t-n) := by
  exact reflect (fun | 0 => H | 1 => t | 2 => n | _ => 0)
    (.plus (.plus (.plus (.times (.x 0) (.x 1)) (.n 1)) (.minus (.times (.x 0) (.x 2)))) (.minus (.n 1)))
    (.times (.x 0) (.plus (.x 1) (.minus (.x 2)))) rfl

theorem triple_scaling (d a b : Int) :
    d*a*b =
    d*(a*b) := by
  exact reflect (fun | 0 => d | 1 => a | 2 => b | _ => 0)
    (.times (.times (.x 0) (.x 1)) (.x 2))
    (.times (.x 0) (.times (.x 1) (.x 2))) rfl

theorem ztwice (a : Int) :
    a+a =
    2*a := by
  exact reflect (fun | 0 => a | _ => 0)
    (.plus (.x 0) (.x 0))
    (.times (.n 2) (.x 0)) rfl

theorem reorder_product (t a : Int) :
    (t+1)*(2*a) =
    2*(t+1)*a := by
  exact reflect (fun | 0 => t | 1 => a | _ => 0)
    (.times (.plus (.x 0) (.n 1)) (.times (.n 2) (.x 1)))
    (.times (.times (.n 2) (.plus (.x 0) (.n 1))) (.x 1)) rfl

theorem double_index (a : Int) :
    a+a+1+1 =
    2*(a+1) := by
  exact reflect (fun | 0 => a | _ => 0)
    (.plus (.plus (.plus (.x 0) (.x 0)) (.n 1)) (.n 1))
    (.times (.n 2) (.plus (.x 0) (.n 1))) rfl

theorem sign_recur (s t a : Int) :
    -s*(2*t*a) =
    -2*t*(s*a) := by
  exact reflect (fun | 0 => s | 1 => t | 2 => a | _ => 0)
    (.times (.minus (.x 0)) (.times (.times (.n 2) (.x 1)) (.x 2)))
    (.times (.times (.minus (.n 2)) (.x 1)) (.times (.x 0) (.x 2))) rfl

theorem height_update (H t a k P : Int) :
    H*(-2*t*a)*(H*k*P) =
    -2*H*t*(H*(k*a)*P) := by
  exact reflect (fun | 0 => H | 1 => t | 2 => a | 3 => k | 4 => P | _ => 0)
    (.times (.times (.x 0) (.times (.times (.minus (.n 2)) (.x 1)) (.x 2))) (.times (.times (.x 0) (.x 3)) (.x 4)))
    (.times (.times (.times (.minus (.n 2)) (.x 0)) (.x 1)) (.times (.times (.x 0) (.times (.x 3) (.x 2))) (.x 4))) rfl

theorem add_subtract (a b : Int) :
    a+b-b =
    a := by
  exact reflect (fun | 0 => a | 1 => b | _ => 0)
    (.plus (.plus (.x 0) (.x 1)) (.minus (.x 1)))
    (.x 0) rfl

theorem linear_opposite (a t x : Int) :
    (0-a)*(t-x) =
    a*(x-t) := by
  exact reflect (fun | 0 => a | 1 => t | 2 => x | _ => 0)
    (.times (.plus (.n 0) (.minus (.x 0))) (.plus (.x 1) (.minus (.x 2))))
    (.times (.x 0) (.plus (.x 2) (.minus (.x 1)))) rfl

theorem power_zero_equal (f x g : Int) :
    f*x+g*x =
    (f+g)*x := by
  exact reflect (fun | 0 => f | 1 => x | 2 => g | _ => 0)
    (.plus (.times (.x 0) (.x 1)) (.times (.x 2) (.x 1)))
    (.times (.plus (.x 0) (.x 2)) (.x 1)) rfl

theorem mul_eq_sub (a t b : Int) :
    a*t-b*t =
    (a-b)*t := by
  exact reflect (fun | 0 => a | 1 => t | 2 => b | _ => 0)
    (.plus (.times (.x 0) (.x 1)) (.minus (.times (.x 2) (.x 1))))
    (.times (.plus (.x 0) (.minus (.x 2))) (.x 1)) rfl

theorem translated_basis (x t : Int) :
    x*(x*t) =
    x*x*t := by
  exact reflect (fun | 0 => x | 1 => t | _ => 0)
    (.times (.x 0) (.times (.x 0) (.x 1)))
    (.times (.times (.x 0) (.x 0)) (.x 1)) rfl

theorem linear_dist (c a b u v : Int) :
    c*(a+b)+(u+v) =
    (c*a+u)+(c*b+v) := by
  exact reflect (fun | 0 => c | 1 => a | 2 => b | 3 => u | 4 => v | _ => 0)
    (.plus (.times (.x 0) (.plus (.x 1) (.x 2))) (.plus (.x 3) (.x 4)))
    (.plus (.plus (.times (.x 0) (.x 1)) (.x 3)) (.plus (.times (.x 0) (.x 2)) (.x 4))) rfl

theorem scale_action (c a b d : Int) :
    c*(a*b)+a*d =
    a*(c*b+d) := by
  exact reflect (fun | 0 => c | 1 => a | 2 => b | 3 => d | _ => 0)
    (.plus (.times (.x 0) (.times (.x 1) (.x 2))) (.times (.x 1) (.x 3)))
    (.times (.x 1) (.plus (.times (.x 0) (.x 2)) (.x 3))) rfl

theorem sub_as_plus (c a x : Int) :
    c-a*x =
    c+(-a)*x := by
  exact reflect (fun | 0 => c | 1 => a | 2 => x | _ => 0)
    (.plus (.x 0) (.minus (.times (.x 1) (.x 2))))
    (.plus (.x 0) (.times (.minus (.x 1)) (.x 2))) rfl

theorem scale_index (x y n : Int) :
    x*y =
    (x-n)*y+n*y := by
  exact reflect (fun | 0 => x | 1 => y | 2 => n | _ => 0)
    (.times (.x 0) (.x 1))
    (.plus (.times (.plus (.x 0) (.minus (.x 2))) (.x 1)) (.times (.x 2) (.x 1))) rfl

theorem extend_pascal (x r t : Int) :
    x*(r*t) =
    (x*t)*r := by
  exact reflect (fun | 0 => x | 1 => r | 2 => t | _ => 0)
    (.times (.x 0) (.times (.x 1) (.x 2)))
    (.times (.times (.x 0) (.x 2)) (.x 1)) rfl

theorem change_pascal (x n a : Int) :
    (x-n)*a+n*a =
    x*a := by
  exact reflect (fun | 0 => x | 1 => n | 2 => a | _ => 0)
    (.plus (.times (.plus (.x 0) (.minus (.x 1))) (.x 2)) (.times (.x 1) (.x 2)))
    (.times (.x 0) (.x 2)) rfl

theorem basis_product (x y v z u : Int) :
    (x*y)*v+(z*y)*u =
    (x*v+z*u)*y := by
  exact reflect (fun | 0 => x | 1 => y | 2 => v | 3 => z | 4 => u | _ => 0)
    (.plus (.times (.times (.x 0) (.x 1)) (.x 2)) (.times (.times (.x 3) (.x 1)) (.x 4)))
    (.times (.plus (.times (.x 0) (.x 2)) (.times (.x 3) (.x 4))) (.x 1)) rfl

theorem stencil_x (T h x a B v b w : Int) :
    (T-h)*(x*a+B*v)-B*((x+h)*b+(T-h)*w) =
    x*((T-h)*a-B*b)-T*B*b+(T-h)*B*(v-w+b) := by
  exact reflect (fun | 0 => T | 1 => h | 2 => x | 3 => a | 4 => B | 5 => v | 6 => b | 7 => w | _ => 0)
    (.plus (.times (.plus (.x 0) (.minus (.x 1))) (.plus (.times (.x 2) (.x 3)) (.times (.x 4) (.x 5)))) (.minus (.times (.x 4) (.plus (.times (.plus (.x 2) (.x 1)) (.x 6)) (.times (.plus (.x 0) (.minus (.x 1))) (.x 7))))))
    (.plus (.plus (.times (.x 2) (.plus (.times (.plus (.x 0) (.minus (.x 1))) (.x 3)) (.minus (.times (.x 4) (.x 6))))) (.minus (.times (.times (.x 0) (.x 4)) (.x 6)))) (.times (.times (.plus (.x 0) (.minus (.x 1))) (.x 4)) (.plus (.plus (.x 5) (.minus (.x 7))) (.x 6)))) rfl

theorem odd_x (u h f A B w g C v : Int) :
    ((u+h)*f-A*B*w)-(u*g-A*C*v) =
    u*(f-g)+(h+A)*f+A*(C*v-B*w-f) := by
  exact reflect (fun | 0 => u | 1 => h | 2 => f | 3 => A | 4 => B | 5 => w | 6 => g | 7 => C | 8 => v | _ => 0)
    (.plus (.plus (.times (.plus (.x 0) (.x 1)) (.x 2)) (.minus (.times (.times (.x 3) (.x 4)) (.x 5)))) (.minus (.plus (.times (.x 0) (.x 6)) (.minus (.times (.times (.x 3) (.x 7)) (.x 8))))))
    (.plus (.plus (.times (.x 0) (.plus (.x 2) (.minus (.x 6)))) (.times (.plus (.x 1) (.x 3)) (.x 2))) (.times (.x 3) (.plus (.plus (.times (.x 7) (.x 8)) (.minus (.times (.x 4) (.x 5)))) (.minus (.x 2))))) rfl

theorem flip_offset (H n h : Int) :
    H*(n+1)-(H-h) =
    h+H*n := by
  exact reflect (fun | 0 => H | 1 => n | 2 => h | _ => 0)
    (.plus (.times (.x 0) (.plus (.x 1) (.n 1))) (.minus (.plus (.x 0) (.minus (.x 2)))))
    (.plus (.x 2) (.times (.x 0) (.x 1))) rfl

theorem flip_other (H h n : Int) :
    (H-h)+H*n =
    H*(n+1)-h := by
  exact reflect (fun | 0 => H | 1 => h | 2 => n | _ => 0)
    (.plus (.plus (.x 0) (.minus (.x 1))) (.times (.x 0) (.x 2)))
    (.plus (.times (.x 0) (.plus (.x 2) (.n 1))) (.minus (.x 1))) rfl

theorem jet_reversal (x h H : Int) :
    x+h+(H-h) =
    x+H := by
  exact reflect (fun | 0 => x | 1 => h | 2 => H | _ => 0)
    (.plus (.plus (.x 0) (.x 1)) (.plus (.x 2) (.minus (.x 1))))
    (.plus (.x 0) (.x 2)) rfl

theorem stencil_response (H n h a b c : Int) :
    (H*(n+1)-h)*(a*(b-c))-(h+H*n)*(a*(c-b)) =
    H*(2*n+1)*a*(b-c) := by
  exact reflect (fun | 0 => H | 1 => n | 2 => h | 3 => a | 4 => b | 5 => c | _ => 0)
    (.plus (.times (.plus (.times (.x 0) (.plus (.x 1) (.n 1))) (.minus (.x 2))) (.times (.x 3) (.plus (.x 4) (.minus (.x 5))))) (.minus (.times (.plus (.x 2) (.times (.x 0) (.x 1))) (.times (.x 3) (.plus (.x 5) (.minus (.x 4)))))))
    (.times (.times (.times (.x 0) (.plus (.times (.n 2) (.x 1)) (.n 1))) (.x 3)) (.plus (.x 4) (.minus (.x 5)))) rfl

theorem response_double (H n a c b : Int) :
    H*(2*n+1)*a*(c-b)-H*(2*n+1)*a*(b-c) =
    (-2*H*(2*n+1)*a)*(b-c) := by
  exact reflect (fun | 0 => H | 1 => n | 2 => a | 3 => c | 4 => b | _ => 0)
    (.plus (.times (.times (.times (.x 0) (.plus (.times (.n 2) (.x 1)) (.n 1))) (.x 2)) (.plus (.x 3) (.minus (.x 4)))) (.minus (.times (.times (.times (.x 0) (.plus (.times (.n 2) (.x 1)) (.n 1))) (.x 2)) (.plus (.x 4) (.minus (.x 3))))))
    (.times (.times (.times (.times (.minus (.n 2)) (.x 0)) (.plus (.times (.n 2) (.x 1)) (.n 1))) (.x 2)) (.plus (.x 4) (.minus (.x 3)))) rfl

theorem neg_pressure (H n p : Int) :
    (-2*H*(2*n+1))*(-2*p) =
    -2*(-2*H*(2*n+1)*p) := by
  exact reflect (fun | 0 => H | 1 => n | 2 => p | _ => 0)
    (.times (.times (.times (.minus (.n 2)) (.x 0)) (.plus (.times (.n 2) (.x 1)) (.n 1))) (.times (.minus (.n 2)) (.x 2)))
    (.times (.minus (.n 2)) (.times (.times (.times (.minus (.n 2)) (.x 0)) (.plus (.times (.n 2) (.x 1)) (.n 1))) (.x 2))) rfl

theorem mirror (H h : Int) :
    H-(H-h) =
    h := by
  exact reflect (fun | 0 => H | 1 => h | _ => 0)
    (.plus (.x 0) (.minus (.plus (.x 0) (.minus (.x 1)))))
    (.x 1) rfl

theorem gap_inv (v w : Int) :
    v-w+(w-v) =
    0 := by
  exact reflect (fun | 0 => v | 1 => w | _ => 0)
    (.plus (.plus (.x 0) (.minus (.x 1))) (.plus (.x 1) (.minus (.x 0))))
    (.n 0) rfl

theorem step_o (u h y x : Int) :
    (u+h)*y-u*x =
    u*(y-x)+h*y := by
  exact reflect (fun | 0 => u | 1 => h | 2 => y | 3 => x | _ => 0)
    (.plus (.times (.plus (.x 0) (.x 1)) (.x 2)) (.minus (.times (.x 0) (.x 3))))
    (.plus (.times (.x 0) (.plus (.x 2) (.minus (.x 3)))) (.times (.x 1) (.x 2))) rfl

theorem initial_zero (h H : Int) :
    h+H*0 =
    h := by
  exact reflect (fun | 0 => h | 1 => H | _ => 0)
    (.plus (.x 0) (.times (.x 1) (.n 0)))
    (.x 0) rfl

theorem add_drop (x : Int) :
    x+0 =
    x := by
  exact reflect (fun | 0 => x | _ => 0)
    (.plus (.x 0) (.n 0))
    (.x 0) rfl

theorem m_zero (x : Int) :
    x-0 =
    x := by
  exact reflect (fun | 0 => x | _ => 0)
    (.plus (.x 0) (.minus (.n 0)))
    (.x 0) rfl

theorem simple_period (x h H : Int) :
    x+h+(H-h) =
    x+H := by
  exact reflect (fun | 0 => x | 1 => h | 2 => H | _ => 0)
    (.plus (.plus (.x 0) (.x 1)) (.plus (.x 2) (.minus (.x 1))))
    (.plus (.x 0) (.x 2)) rfl

theorem cofactor_regroup (a b c d M z : Int) :
    a*(b*c)+d*M*z =
    a*(b*c)+M*(d*z) := by
  exact reflect (fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => M | 5 => z | _ => 0)
    (.plus (.times (.x 0) (.times (.x 1) (.x 2))) (.times (.times (.x 3) (.x 4)) (.x 5)))
    (.plus (.times (.x 0) (.times (.x 1) (.x 2))) (.times (.x 4) (.times (.x 3) (.x 5)))) rfl

theorem shift_eval (x : Int) :
    x-1+1 =
    x := by
  exact reflect (fun | 0 => x | _ => 0)
    (.plus (.plus (.x 0) (.minus (.n 1))) (.n 1))
    (.x 0) rfl

theorem subtract_if_zero (x a : Int) :
    x-(a-a) =
    x := by
  exact reflect (fun | 0 => x | 1 => a | _ => 0)
    (.plus (.x 0) (.minus (.plus (.x 1) (.minus (.x 1)))))
    (.x 0) rfl

theorem tag_zero (x t u : Int) :
    2*(x*0+t)-(x*1+u) =
    (-x)+(2*t-u) := by
  exact reflect (fun | 0 => x | 1 => t | 2 => u | _ => 0)
    (.plus (.times (.n 2) (.plus (.times (.x 0) (.n 0)) (.x 1))) (.minus (.plus (.times (.x 0) (.n 1)) (.x 2))))
    (.plus (.minus (.x 0)) (.plus (.times (.n 2) (.x 1)) (.minus (.x 2)))) rfl

theorem tag_one (x t u : Int) :
    2*(x*1+t)-(x*1+u) =
    x+(2*t-u) := by
  exact reflect (fun | 0 => x | 1 => t | 2 => u | _ => 0)
    (.plus (.times (.n 2) (.plus (.times (.x 0) (.n 1)) (.x 1))) (.minus (.plus (.times (.x 0) (.n 1)) (.x 2))))
    (.plus (.x 0) (.plus (.times (.n 2) (.x 1)) (.minus (.x 2)))) rfl

theorem tag_zero_rev (x t u : Int) :
    -(2*(x*0+t)-(x*1+u)) =
    x+(-(2*t-u)) := by
  exact reflect (fun | 0 => x | 1 => t | 2 => u | _ => 0)
    (.minus (.plus (.times (.n 2) (.plus (.times (.x 0) (.n 0)) (.x 1))) (.minus (.plus (.times (.x 0) (.n 1)) (.x 2)))))
    (.plus (.x 0) (.minus (.plus (.times (.n 2) (.x 1)) (.minus (.x 2))))) rfl

theorem tag_one_rev (x t u : Int) :
    -(2*(x*1+t)-(x*1+u)) =
    -x+(-(2*t-u)) := by
  exact reflect (fun | 0 => x | 1 => t | 2 => u | _ => 0)
    (.minus (.plus (.times (.n 2) (.plus (.times (.x 0) (.n 1)) (.x 1))) (.minus (.plus (.times (.x 0) (.n 1)) (.x 2)))))
    (.plus (.minus (.x 0)) (.minus (.plus (.times (.n 2) (.x 1)) (.minus (.x 2))))) rfl

theorem neg_double (x : Int) :
    -(2*x) =
    2*(-x) := by
  exact reflect (fun | 0 => x | _ => 0)
    (.minus (.times (.n 2) (.x 0)))
    (.times (.n 2) (.minus (.x 0))) rfl

theorem add2 (x : Int) :
    x+x =
    2*x := by
  exact reflect (fun | 0 => x | _ => 0)
    (.plus (.x 0) (.x 0))
    (.times (.n 2) (.x 0)) rfl

theorem summand_shift (a u v s : Int) :
    a*((u+v)*s) =
    a*(u*s)+a*(v*s) := by
  exact reflect (fun | 0 => a | 1 => u | 2 => v | 3 => s | _ => 0)
    (.times (.x 0) (.times (.plus (.x 1) (.x 2)) (.x 3)))
    (.plus (.times (.x 0) (.times (.x 1) (.x 3))) (.times (.x 0) (.times (.x 2) (.x 3)))) rfl

theorem mask_mix (g X p Y : Int) :
    g*X+p*Y =
    p*Y+g*X := by
  exact reflect (fun | 0 => g | 1 => X | 2 => p | 3 => Y | _ => 0)
    (.plus (.times (.x 0) (.x 1)) (.times (.x 2) (.x 3)))
    (.plus (.times (.x 2) (.x 3)) (.times (.x 0) (.x 1))) rfl

theorem lift_monomial (t j a : Int) :
    (t-j)*a =
    t*a-j*a := by
  exact reflect (fun | 0 => t | 1 => j | 2 => a | _ => 0)
    (.times (.plus (.x 0) (.minus (.x 1))) (.x 2))
    (.plus (.times (.x 0) (.x 2)) (.minus (.times (.x 1) (.x 2)))) rfl

theorem gram_sub (x y z : Int) :
    (x*y-z)*(x*y-z) =
    x*x*(y*y)-2*x*y*z+z*z := by
  exact reflect (fun | 0 => x | 1 => y | 2 => z | _ => 0)
    (.times (.plus (.times (.x 0) (.x 1)) (.minus (.x 2))) (.plus (.times (.x 0) (.x 1)) (.minus (.x 2))))
    (.plus (.plus (.times (.times (.x 0) (.x 0)) (.times (.x 1) (.x 1))) (.minus (.times (.times (.times (.n 2) (.x 0)) (.x 1)) (.x 2)))) (.times (.x 2) (.x 2))) rfl

theorem rr_center (r x t : Int) :
    r*x*x-2*r*t*x+r*t*t =
    r*((x-t)*(x-t)) := by
  exact reflect (fun | 0 => r | 1 => x | 2 => t | _ => 0)
    (.plus (.plus (.times (.times (.x 0) (.x 1)) (.x 1)) (.minus (.times (.times (.times (.n 2) (.x 0)) (.x 2)) (.x 1)))) (.times (.times (.x 0) (.x 2)) (.x 2)))
    (.times (.x 0) (.times (.plus (.x 1) (.minus (.x 2))) (.plus (.x 1) (.minus (.x 2))))) rfl

theorem particle_mismatch (a b c : Int) :
    a*b+b*c =
    b*(a+c) := by
  exact reflect (fun | 0 => a | 1 => b | 2 => c | _ => 0)
    (.plus (.times (.x 0) (.x 1)) (.times (.x 1) (.x 2)))
    (.times (.x 1) (.plus (.x 0) (.x 2))) rfl

theorem coset_return (x t H : Int) :
    x+((t+1)*H+0) =
    x+(H*t+1+(H-1)) := by
  exact reflect (fun | 0 => x | 1 => t | 2 => H | _ => 0)
    (.plus (.x 0) (.plus (.times (.plus (.x 1) (.n 1)) (.x 2)) (.n 0)))
    (.plus (.x 0) (.plus (.plus (.times (.x 2) (.x 1)) (.n 1)) (.plus (.x 2) (.minus (.n 1))))) rfl

theorem coset_up (H t : Int) :
    H*t+0+1 =
    H*t+1 := by
  exact reflect (fun | 0 => H | 1 => t | _ => 0)
    (.plus (.plus (.times (.x 0) (.x 1)) (.n 0)) (.n 1))
    (.plus (.times (.x 0) (.x 1)) (.n 1)) rfl

theorem coset_down (H t : Int) :
    H*t+1+(H-1) =
    H*(t+1)+0 := by
  exact reflect (fun | 0 => H | 1 => t | _ => 0)
    (.plus (.plus (.times (.x 0) (.x 1)) (.n 1)) (.plus (.x 0) (.minus (.n 1))))
    (.plus (.times (.x 0) (.plus (.x 1) (.n 1))) (.n 0)) rfl

theorem coset_continue (H t b : Int) :
    H*(t+1)+b =
    H*t+b+H := by
  exact reflect (fun | 0 => H | 1 => t | 2 => b | _ => 0)
    (.plus (.times (.x 0) (.plus (.x 1) (.n 1))) (.x 2))
    (.plus (.plus (.times (.x 0) (.x 1)) (.x 2)) (.x 0)) rfl

theorem operator_subzero (a : Int) :
    a-a =
    0 := by
  exact reflect (fun | 0 => a | _ => 0)
    (.plus (.x 0) (.minus (.x 0)))
    (.n 0) rfl

theorem sub_as_sum (x y : Int) :
    x-y =
    x+(-1)*y := by
  exact reflect (fun | 0 => x | 1 => y | _ => 0)
    (.plus (.x 0) (.minus (.x 1)))
    (.plus (.x 0) (.times (.minus (.n 1)) (.x 1))) rfl

theorem abs_jet (c z : Int) :
    (c+z)*(c+z)-(c-z)*(c-z) =
    4*c*z := by
  exact reflect (fun | 0 => c | 1 => z | _ => 0)
    (.plus (.times (.plus (.x 0) (.x 1)) (.plus (.x 0) (.x 1))) (.minus (.times (.plus (.x 0) (.minus (.x 1))) (.plus (.x 0) (.minus (.x 1))))))
    (.times (.times (.n 4) (.x 0)) (.x 1)) rfl

/- Integer convexity. Scalar order is the actual Lean Int order. -/

theorem transfer {a b c d : Int} (h : b-a=d-c) (t : c ≤ d) : a ≤ b := by
  change Int.NonNeg (b-a)
  rw [h]
  exact t

theorem reflZ (x : Int) : x ≤ x := by
  change Int.NonNeg (x-x)
  rw [sub_diag]
  exact Int.NonNeg.mk 0

theorem sumNN {x y : Int} (h : Int.NonNeg x) (k : Int.NonNeg y) :
    Int.NonNeg (x+y) := by
  cases h with
  | mk i =>
    cases k with
    | mk j => exact Int.NonNeg.mk (i+j)

theorem transZ {x y z : Int} (h : x ≤ y) (k : y ≤ z) : x ≤ z := by
  change Int.NonNeg (z-x)
  rw [← sub_chain y x z]
  exact sumNN h k

theorem sumZ {a b c d : Int} (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d := by
  change Int.NonNeg (b+d-(a+c))
  rw [← sub_plus b a d c]
  exact sumNN h k

theorem absUpper (x : Int) : x ≤ Int.ofNat x.natAbs := by
  cases x with
  | ofNat i => exact reflZ _
  | negSucc i => exact Int.NonNeg.mk ((i+1)+(i+1))

theorem absUpperNeg (x : Int) : -x ≤ Int.ofNat x.natAbs := by
  cases x with
  | ofNat i =>
    cases i with
    | zero => exact reflZ 0
    | succ j => exact Int.NonNeg.mk ((j+1)+(j+1))
  | negSucc i => exact reflZ _

def absZ (x : Int) := Int.ofNat x.natAbs
def sqZ (x : Int) := x*x

theorem self_sign (x : Int) : absZ x=x ∨ absZ x= -x := by
  cases x with
  | ofNat _ => exact Or.inl rfl
  | negSucc _ => exact Or.inr rfl

theorem squareNN (x : Int) : Int.NonNeg (x*x) := by
  cases x with
  | ofNat i => exact Int.NonNeg.mk (i*i)
  | negSucc j => exact Int.NonNeg.mk ((j+1)*(j+1))

def Convex (f : Int → Int) := ∀ t, f t + f t ≤ f (t-1) + f (t+1)

theorem abs_convex (x m : Int) : Convex (fun t => absZ (x+m*t)) := by
  intro t
  change absZ (x+m*t)+absZ (x+m*t) ≤ absZ (x+m*(t-1))+absZ (x+m*(t+1))
  cases self_sign (x+m*t) with
  | inl h =>
    rw [h,mid_sum]
    exact sumZ (absUpper _) (absUpper _)
  | inr h =>
    rw [h,mid_minus]
    exact sumZ (absUpperNeg _) (absUpperNeg _)

theorem square_convex (x m : Int) : Convex (fun t => sqZ (x+m*t)) := by
  intro t
  change Int.NonNeg ((x+m*(t-1))*(x+m*(t-1))+(x+m*(t+1))*(x+m*(t+1))-
                    ((x+m*t)*(x+m*t)+(x+m*t)*(x+m*t)))
  rw [square_difference]
  exact sumNN (squareNN m) (squareNN m)

theorem rise {a b c : Int} (h : a ≤ b) (k : b+b ≤ a+c) : b ≤ c :=
  transfer (cancel_gap a c b).symm (transZ (sumZ h (reflZ b)) k)

theorem forward_steps {f : Int → Int} (h : Convex f) (z : f 0 ≤ f 1) (i : Nat) :
    f (Int.ofNat i) ≤ f (Int.ofNat (i+1)) := by
  induction i with
  | zero => exact z
  | succ i ih =>
    have k := h (Int.ofNat i + 1)
    rw [step_back] at k
    exact rise ih k

theorem forward_min {f : Int → Int} (h : Convex f) (z : f 0 ≤ f 1) (i : Nat) :
    f 0 ≤ f (Int.ofNat i) := by
  induction i with
  | zero => exact reflZ _
  | succ j ih => exact transZ ih (forward_steps h z j)

theorem reverse_convex {f : Int → Int} (h : Convex f) : Convex (fun x => f (-x)) := by
  intro t
  change f (-t)+f (-t) ≤ f (-(t-1))+f (-(t+1))
  rw [rev_pred, rev_succ, acomm (f (-t+1))]
  exact h (-t)

theorem global_min {f : Int → Int} (h : Convex f) (z : f 0 ≤ f 1) (l : f 0 ≤ f (-1))
    (t : Int) : f 0 ≤ f t := by
  cases t with
  | ofNat i => exact forward_min h z i
  | negSucc j => exact forward_min (reverse_convex h) l (j+1)

def Bracket (f : Int → Int) (s : Int) := f 0-f (-1) ≤ s ∧ s ≤ f 1-f 0

theorem tangent {f : Int → Int} {s : Int} (h : Convex f) (q : Bracket f s) (t : Int) :
    f 0+s*t ≤ f t := by
  let g : Int → Int := fun x => f x-s*x
  have cv : Convex g := by
    intro x
    exact transfer (convex_affine (f (x-1)) s x (f (x+1)) (f x)) (h x)
  have l : g 0 ≤ g (-1) := transfer (bracket_left (f (-1)) s (f 0)) q.1
  have r : g 0 ≤ g 1 := transfer (bracket_right (f 1) s (f 0)) q.2
  have k : f 0-s*0 ≤ f t-s*t := global_min cv r l t
  rw [zero_charge] at k
  exact transfer (move_charge (f t) s t (f 0)).symm k

abbrev Moves := List (Int × Int)

def original (p : Int → Int) : Moves → Int
  | [] => 0
  | (v,_)::xs => p v + original p xs

def adjusted (p : Int → Int) (m : Int) : Moves → Int
  | [] => 0
  | (v,a)::xs => p (v+m*a)+adjusted p m xs

def massMove : Moves → Int
  | [] => 0
  | (_,a)::xs => a+massMove xs

def certificate (p : Int → Int) (m s : Int) : Moves → Prop
  | [] => True
  | (v,_)::xs => Bracket (fun t => p (v+m*t)) s ∧ certificate p m s xs

theorem summed_tangents {p : Int → Int} {m s : Int} (xs : Moves)
    (cv : ∀ x, Convex (fun t => p (x+m*t))) (h : certificate p m s xs) :
    original p xs + s*massMove xs ≤ adjusted p m xs := by
  induction xs with
  | nil =>
    change 0+s*0 ≤ 0
    rw [Int.mul_zero,az]
    exact reflZ _
  | cons x xs ih =>
    cases x with
    | mk v a =>
      have z := tangent (cv v) h.1 a
      change p (v+m*0)+s*a ≤ p (v+m*a) at z
      rw [Int.mul_zero, az] at z
      have r := sumZ z (ih h.2)
      rw [shared_mass] at r
      exact r

theorem same_mass_minimum {p : Int → Int} {m s : Int} {xs : Moves}
    (cv : ∀ x, Convex (fun t => p (x+m*t))) (h : certificate p m s xs)
    (balance : massMove xs=0) : original p xs ≤ adjusted p m xs := by
  have t := summed_tangents xs cv h
  rw [balance,Int.mul_zero,az] at t
  exact t

theorem adelic_l1_minimum {m s : Int} {xs : Moves}
    (h : certificate absZ m s xs) (mass : massMove xs=0) :
    original absZ xs ≤ adjusted absZ m xs :=
  same_mass_minimum (fun x => abs_convex x m) h mass

theorem adelic_l2_minimum {m s : Int} {xs : Moves}
    (h : certificate sqZ m s xs) (mass : massMove xs=0) :
    original sqZ xs ≤ adjusted sqZ m xs :=
  same_mass_minimum (fun x => square_convex x m) h mass




/- A two-coset transfer theorem over the actual integers. The period witness
   in this theorem is supplied by the translation polynomial. -/
def Cong (B x y : Int) := ∃ a : Int, x=y+B*a

theorem cong_refl (B x : Int) : Cong B x x :=
  ⟨0,(Eq.trans (congrArg (fun v => x+v) (Int.mul_zero B)) (az x)).symm⟩

theorem cong_trans {B x y z : Int} (h : Cong B x y) (k : Cong B y z) :
    Cong B x z := by
  cases h with
  | intro a h =>
    cases k with
    | intro b k =>
      exact ⟨b+a,Eq.trans h (Eq.trans (congrArg (fun w => w+B*a) k) (mass_reassociate z B b a))⟩

theorem cong_symm {B x y : Int} (h : Cong B x y) : Cong B y x := by
  cases h with
  | intro a h =>
    refine ⟨0-a, ?_⟩
    rw [h]
    have e := shift_reverse (y+B*a) B 0 a
    rw [Int.mul_zero,az,undo_step] at e
    exact e

theorem cong_rescale {B F x y : Int} (h : Cong (B*F) x y) : Cong B x y := by
  cases h with
  | intro a h =>
    refine ⟨F*a, ?_⟩
    rw [h,massoc]

theorem cong_mul {B x y : Int} (h : Cong B x y) (a : Int) : Cong B (a*x) (a*y) := by
  cases h with
  | intro t h =>
    refine ⟨a*t, ?_⟩
    rw [h,dist,←massoc a B t,mcomm a B,massoc]

theorem cong_cancel_unit {B x D : Int} (J K : Int) (unit : J*D+K*B=1)
    (h : Cong B (D*x) 0) : Cong B x 0 := by
  cases h with
  | intro z h =>
    refine ⟨J*z+K*x, ?_⟩
    rw [za] at h
    have u := cancel_unit J D K B x
    rw [unit,om,h,transfer_multiple] at u
    rw [za]
    exact u

theorem walk_positive (F : Int → Int) (B H h : Int)
    (step : ∀ t : Int, Cong B (F (H*t+h+H)) (F (H*t+h))) (n : Nat) :
    Cong B (F (H*Int.ofNat n+h)) (F h) := by
  induction n with
  | zero =>
    change Cong B (F (H*0+h)) (F h)
    rw [Int.mul_zero,za]
    exact cong_refl _ _
  | succ i ih =>
    have a := step (Int.ofNat i)
    rw [shift_succ] at a
    exact cong_trans a ih

theorem walk_negative (F : Int → Int) (B H h : Int)
    (step : ∀ t : Int, Cong B (F (H*t+h+H)) (F (H*t+h))) (n : Nat) :
    Cong B (F (H*(-Int.ofNat n)+h)) (F h) := by
  induction n with
  | zero =>
    change Cong B (F (H*0+h)) (F h)
    rw [Int.mul_zero,za]
    exact cong_refl _ _
  | succ i ih =>
    have a := step (-(Int.ofNat i)-1)
    rw [shift_pred, ← rev_succ] at a
    exact cong_trans (cong_symm a) ih

theorem walk_all (F : Int → Int) (B H h : Int)
    (step : ∀ t : Int, Cong B (F (H*t+h+H)) (F (H*t+h))) (t : Int) :
    Cong B (F (H*t+h)) (F h) := by
  cases t with
  | ofNat n => exact walk_positive F B H h step n
  | negSucc n => exact walk_negative F B H h step (n+1)

def bitZ : Bool → Int
  | false => 0
  | true => 1

structure Placed where
  label : Bool
  pos : Int
  mass : Int

def coordinate (H : Int) (a : Placed) := H*a.pos+bitZ a.label

def action (f : Placed → Int) : List Placed → Int
  | [] => 0
  | x::xs => x.mass*f x+action f xs

def signal (a : Placed) := bitZ a.label

theorem mask_telescope (F : Int → Int) (B H D : Int)
    (base : ∀ b, F (bitZ b)=D*bitZ b)
    (step : ∀ (b : Bool) (t : Int),
      Cong B (F (H*t+bitZ b+H)) (F (H*t+bitZ b))) (xs : List Placed) :
    Cong B (action (fun a => F (coordinate H a)) xs) (D*action signal xs) := by
  induction xs with
  | nil =>
    change Cong B 0 (D*0)
    rw [Int.mul_zero]
    exact cong_refl _ _
  | cons x xs ih =>
    have t := walk_all F B H (bitZ x.label) (step x.label) x.pos
    cases t with
    | intro z h =>
      cases ih with
      | intro y k =>
        rw [base] at h
        refine ⟨x.mass*z+y,?_⟩
        change x.mass*F (H*x.pos+bitZ x.label)+action (fun a => F (coordinate H a)) xs =
          D*(x.mass*bitZ x.label + action signal xs)+B*(x.mass*z+y)
        rw [h,k,multiple_reassociation]

theorem projected_divisibility (F : Int → Int) (B H D J K : Int)
    (base : ∀ b, F (bitZ b)=D*bitZ b)
    (step : ∀ (b : Bool) (t : Int),
      Cong B (F (H*t+bitZ b+H)) (F (H*t+bitZ b)))
    (unit : J*D+K*B=1) (xs : List Placed)
    (test : Cong B (action (fun a => F (coordinate H a)) xs) 0) :
    Cong B (action signal xs) 0 :=
  cong_cancel_unit J K unit (cong_trans (cong_symm (mask_telescope F B H D base step xs)) test)

theorem abs_mulZ (x y : Int) : (x*y).natAbs = x.natAbs*y.natAbs := by
  have h : ∀ a : Nat, (Int.negOfNat a).natAbs=a := by
    intro a
    cases a <;> rfl
  cases x with
  | ofNat a =>
    cases y with
    | ofNat _ => rfl
    | negSucc b => exact h (a*(b+1))
  | negSucc a =>
    cases y with
    | ofNat b => exact h ((a+1)*b)
    | negSucc _ => rfl

theorem abs_minZ (x : Int) (h : x≠0) : 1 ≤ x.natAbs := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (h rfl)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  | negSucc k => exact Nat.succ_le_succ (Nat.zero_le k)

theorem projected_height {x b : Int} (h : Cong b x 0) (nonzero : x≠0) :
    b.natAbs ≤ x.natAbs := by
  cases h with
  | intro t eq =>
    rw [za] at eq
    have h' : t≠0 := by
      intro j
      rw [j,Int.mul_zero] at eq
      exact nonzero eq
    rw [eq,abs_mulZ]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ (abs_minZ t h'))




/- Integer binomial coefficients on both half lines. -/
def zi (i : Nat) : Int := Int.ofNat i

theorem zSucc (i : Nat) : zi (i+1)=zi i+1 := rfl
theorem zSum (i j : Nat) : zi (i+j)=zi i+zi j := rfl

def Ratio (t : Int) (c : Nat → Int) : Prop :=
  ∀ j, (t-zi j)*c j=(zi j+1)*c (j+1)

def riseRow (c : Nat → Int) : Nat → Int
  | 0 => 1
  | n+1 => c n+c (n+1)

def fallRow (c : Nat → Int) : Nat → Int
  | 0 => 1
  | n+1 => c (n+1)-fallRow c n

def initial : Nat → Int
  | 0 => 1
  | _+1 => 0

theorem initial_ratio : Ratio 0 initial := by
  intro j
  cases j with
  | zero => rfl
  | succ k =>
    change (0-zi (k+1))*0=(zi (k+1)+1)*0
    rw [Int.mul_zero,Int.mul_zero]

theorem rising_ratio {c : Nat → Int} {t : Int} (h : Ratio t c) (o : c 0=1) :
    Ratio (t+1) (riseRow c) := by
  intro j
  cases j with
  | zero =>
    change (t+1-0)*1=(0+1)*(c 0+c 1)
    have g := h 0
    rw [o] at g
    change (t-0)*1=1*c 1 at g
    rw [choose_top_left,g,om,o]
    exact (om _).symm
  | succ n =>
    change (t+1-(zi n+1))*(c n+c (n+1)) =
      (zi n+1+1)*(c (n+1)+c (n+1+1))
    have g : (t-(zi n+1))*c (n+1)=(zi n+1+1)*c (n+1+1) := h (n+1)
    rw [choose_next_left,h n,g,choose_next_right]

theorem falling_ratio {c : Nat → Int} {t : Int} (h : Ratio t c) (o : c 0=1) :
    Ratio (t-1) (fallRow c) := by
  intro j
  induction j with
  | zero =>
    change (t-1-0)*1=1*(c 1-1)
    have g := h 0
    rw [o] at g
    change (t-0)*1=1*c 1 at g
    rw [choose_neg_first,g,om,om]
  | succ n ih =>
    change (t-1-(zi n+1))*(c (n+1)-fallRow c n) =
      (zi n+1+1)*(c (n+1+1)-fallRow c (n+1))
    have g : (t-(zi n+1))*c (n+1)=(zi n+1+1)*c (n+1+1) := h (n+1)
    rw [choose_neg_left,g,ih]
    exact choose_neg_right _ _ (fallRow c (n+1))

def positive : Nat → Nat → Int
  | 0 => initial
  | i+1 => riseRow (positive i)

def negative : Nat → Nat → Int
  | 0 => initial
  | i+1 => fallRow (negative i)

theorem positive_zero (n : Nat) : positive n 0=1 := by cases n <;> rfl

theorem negative_zero (n : Nat) : negative n 0=1 := by cases n <;> rfl

theorem positive_ratio (n : Nat) : Ratio (zi n) (positive n) := by
  induction n with
  | zero => exact initial_ratio
  | succ i ih => exact rising_ratio ih (positive_zero i)

theorem negative_ratio (n : Nat) : Ratio (-zi n) (negative n) := by
  induction n with
  | zero => exact initial_ratio
  | succ i ih =>
    rw [zSucc,rev_succ]
    exact falling_ratio ih (negative_zero i)

def signedChoose : Int → Nat → Int
  | .ofNat i => positive i
  | .negSucc j => negative (j+1)

theorem integer_ratio (x : Int) : Ratio x (signedChoose x) := by
  cases x with
  | ofNat i => exact positive_ratio i
  | negSucc j => exact negative_ratio (j+1)

theorem integer_zero (x : Int) : signedChoose x 0=1 := by
  cases x with
  | ofNat i => exact positive_zero i
  | negSucc j => exact negative_zero (j+1)

def gatePair (x : Int) := x*(x-1)

def paired (H : Int) : Nat → Int → Int
  | 0,_ => 1
  | i+1,x => gatePair (x-H*zi i)*paired H i x

def cleared (H : Int) : Nat → Int
  | 0 => 1
  | i+1 => H*(zi i+1)*cleared H i

theorem paired_translate (H x : Int) (n : Nat) :
    paired H (n+1) (x+H)=gatePair (x+H)*paired H n x := by
  induction n with
  | zero =>
    change gatePair (x+H-H*0)*1=gatePair (x+H)*1
    rw [Int.mul_zero,Int.sub_eq_add_neg,Int.neg_zero,az]
  | succ j ih =>
    change gatePair (x+H-H*zi (j+1))*paired H (j+1) (x+H)=
           gatePair (x+H)*(gatePair (x-H*zi j)*paired H j x)
    rw [zSucc,translation_cross,ih,reorder3]

theorem paired_origin (H : Int) (b : Bool) (n : Nat) :
    paired H (n+1) (bitZ b)=0 := by
  induction n with
  | zero =>
    change gatePair (bitZ b-H*0)*1=0
    rw [Int.mul_zero]
    cases b <;> rfl
  | succ i ih =>
    change gatePair (bitZ b-H*zi (i+1))*paired H (i+1) (bitZ b)=0
    rw [ih,Int.mul_zero]

theorem pair_wire_factor (H t n : Int) (b : Bool) :
    ∃ v : Int, gatePair (H*t+bitZ b-H*n)=H*(t-n)*v := by
  unfold gatePair
  cases b with
  | false =>
    change ∃ v, (H*t+0-H*n)*(H*t+0-H*n-1)=H*(t-n)*v
    exact ⟨_,congrArg (fun w => w*(H*t+0-H*n-1)) (weight_zero H t n)⟩
  | true =>
    change ∃ v, (H*t+1-H*n)*(H*t+1-H*n-1)=H*(t-n)*v
    exact ⟨_,Eq.trans (mcomm _ _) (congrArg (fun w => w*(H*t+1-H*n)) (weight_one H t n))⟩

theorem paired_factorial (H t : Int) (b : Bool) (n : Nat) :
    ∃ w : Int, paired H n (H*t+bitZ b)=cleared H n * signedChoose t n * w := by
  induction n with
  | zero =>
    refine ⟨1,?_⟩
    rw [integer_zero]
    rfl
  | succ i ih =>
    cases ih with
    | intro r h =>
      cases pair_wire_factor H t (zi i) b with
      | intro u step =>
        refine ⟨u*r,?_⟩
        change gatePair (H*t+bitZ b-H*zi i)*paired H i (H*t+bitZ b)=
          H*(zi i+1)*cleared H i * signedChoose t (i+1)*(u*r)
        rw [h,step,weight_reassoc,integer_ratio t i,weight_recast]



/- Balanced masks. Index n represents degree 2n+1 and k=n+1. -/
def maskF (c : Nat → Int) (H : Int) : Nat → Int → Int
  | 0,x => x
  | n+1,x =>
    (1-(H*(zi n+1))*(H*(zi n+1)))*maskF c H n x + c n*paired H (n+1) x*(1+3*(H*(zi n+1))-2*x)

def maskD (H : Int) : Nat → Int
  | 0 => 1
  | n+1 =>
    (1-(H*(zi n+1))*(H*(zi n+1)))*maskD H n

def CoefficientLaw (c : Nat → Int) := c 0=1 ∧
    ∀ n, (zi n+1+1)*c (n+1)= -2*(2*(zi n+1)+1)*c n

theorem mask_base (c : Nat → Int) (H : Int) (n : Nat) (b : Bool) :
    maskF c H n (bitZ b)=maskD H n*bitZ b := by
  induction n with
  | zero => exact (om _).symm
  | succ j ih =>
    rw [maskF,maskD,paired_origin,Int.mul_zero,zm,az,ih,massoc _ (maskD H j) (bitZ b)]

theorem mask_translation {c : Nat → Int} (h : CoefficientLaw c) (H x : Int) (n : Nat) :
    maskF c H n (x+H)-maskF c H n x = H*((zi n+1)*c n)*paired H n x := by
  induction n with
  | zero =>
    change (x+H)-x=H*(1*c 0)*1
    rw [h.1,om,mo,mo,sub_both]
  | succ j ih =>
    have sub : maskF c H j (x+H)=maskF c H j x+(H*(zi j+1))*(c j*paired H j x) := by
      apply Eq.trans (invert_difference (maskF c H j x) (maskF c H j (x+H))).symm
      rw [ih,massoc H,massoc H,massoc (zi j+1)]
    rw [maskF,maskF,sub,paired_translate]
    rw [show paired H (j+1) x=gatePair (x+H-H*(zi j+1))*paired H j x from by
          rw [translation_cross]; rfl]
    rw [recur_collect]
    unfold gatePair
    rw [translated_identity,massoc (-2 * (2 * (H * (zi j+1)) + H)) _ _,recur_scale H (zi j+1) _ (c j) (paired H j x),zSucc,h.2]

def pressure (c : Nat → Int) (H : Int) (n : Nat) :=
  H*((zi n+1)*c n)*cleared H n

theorem mask_period {c : Nat → Int} (h : CoefficientLaw c) (H : Int) (n : Nat)
    (b : Bool) (t : Int) :
    Cong (pressure c H n) (maskF c H n (H*t+bitZ b+H)) (maskF c H n (H*t+bitZ b)) := by
  cases paired_factorial H t b n with
  | intro w u =>
    refine ⟨signedChoose t n*w,?_⟩
    apply Eq.trans (invert_difference _ _).symm
    rw [mask_translation h,u,pressure,massoc (cleared H n),massoc _ (cleared H n) (signedChoose t n*w)]

theorem mask_lower_bound {c : Nat → Int} (h : CoefficientLaw c) (H : Int) (n : Nat)
    (B L J K : Int) (factor : pressure c H n=B*L)
    (unit : J*maskD H n+K*B=1) (xs : List Placed)
    (measurement : Cong B (action (fun a => maskF c H n (coordinate H a)) xs) 0)
    (mismatch' : action signal xs ≠ 0) :
    B.natAbs ≤ (action signal xs).natAbs := by
  have step : ∀ b t, Cong B (maskF c H n (H*t+bitZ b+H)) (maskF c H n (H*t+bitZ b)) := by
    intro b t
    have p := mask_period h H n b t
    rw [factor] at p
    exact cong_rescale p
  exact projected_height
    (projected_divisibility _ _ _ _ _ _ (mask_base c H n) step unit xs measurement) mismatch'




/- The explicit Pascal solution to CoefficientLaw. -/
theorem beyond (n k : Nat) : positive n (n+k+1)=0 := by
  induction n generalizing k with
  | zero => rfl
  | succ i ih =>
    rw [Nat.succ_add]
    change positive i (i+k+1)+positive i (i+k+1+1)=0
    rw [ih k,show positive i (i+k+1+1)=0 from ih (k+1)]
    rfl

theorem leading (n : Nat) : positive n n=1 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change positive i i+positive i (i+1)=1
    rw [ih,show positive i (i+1)=0 from beyond i 0]
    rfl

theorem pascal_sym (i j : Nat) : positive (i+j) i=positive (i+j) j := by
  induction i generalizing j with
  | zero => rw [Nat.zero_add,positive_zero,leading]
  | succ i hi =>
    induction j with
    | zero => rw [Nat.add_zero,positive_zero,leading]
    | succ j hj =>
      have u := hi (j+1)
      rw [Nat.succ_add] at hj
      rw [Nat.succ_add]
      change positive (i+j+1) i + positive (i+j+1) (i+1) =
             positive (i+j+1) j + positive (i+j+1) (j+1)
      rw [show positive (i+j+1) i = positive (i+j+1) (j+1) from u, hj,acomm]

theorem upper_pascal (m r : Nat) :
    (zi r+1)*positive (m+1) (r+1)=(zi m+1)*positive m r := by
  change (zi r+1)*(positive m r+positive m (r+1))=_
  rw [dist,←positive_ratio m r,choose_top_right]

def middle (n : Nat) := positive (n+n+1) (n+1)

theorem even_middle (n : Nat) : positive (n+n+1+1) (n+1)=2*middle n := by
  change positive (n+n+1) n+positive (n+n+1) (n+1)=2*positive (n+n+1) (n+1)
  rw [show positive (n+n+1) n=positive (n+n+1) (n+1) from pascal_sym n (n+1),ztwice]

theorem middle_recur (n : Nat) :
    (zi n+1+1)*middle (n+1)=2*(2*(zi n+1)+1)*middle n := by
  have u := upper_pascal (n+n+1+1) (n+1)
  rw [even_middle,reorder_product,zSucc n] at u
  unfold middle
  rw [Nat.succ_add]
  rw [show zi (n+n+1+1)=2*(zi n+1) from double_index (zi n)] at u
  exact u

def alternating : Nat → Int
  | 0 => 1
  | i+1 => -alternating i

def actual (i : Nat) := alternating i * middle i

theorem actual_law : CoefficientLaw actual := by
  refine ⟨rfl,?_⟩
  intro n
  change (zi n+1+1)*(-alternating n*middle (n+1))=
      -2*(2*(zi n+1)+1)*(alternating n*middle n)
  rw [reorder3,middle_recur,sign_recur]

theorem pressure_first (H : Int) : pressure actual H 0=H := by
  change H*1*1=H
  rw [mo,mo]

theorem pressure_next (H : Int) (n : Nat) :
    pressure actual H (n+1)= -2*H*(2*(zi n+1)+1)*pressure actual H n := by
  unfold pressure
  rw [zSucc,actual_law.2,cleared,height_update]

theorem explicit_mask_height (H : Int) (n : Nat)
    (B L J K : Int) (factor : pressure actual H n=B*L)
    (unit : J*maskD H n+K*B=1) (xs : List Placed)
    (measurement : Cong B (action (fun a => maskF actual H n (coordinate H a)) xs) 0)
    (different : action signal xs ≠ 0) :
    B.natAbs ≤ (action signal xs).natAbs :=
  mask_lower_bound actual_law H n B L J K factor unit xs measurement different





/- Moment closure without any equality of functions as an intermediate fact. -/
structure FilterZ where
  good : (Int → Int) → Prop
  replace : ∀ {f g}, (∀ x, f x = g x) → good f → good g
  plus : ∀ {f g}, good f → good g → good (fun x => f x + g x)
  scalar : ∀ t, ∀ {f}, good f → good (fun x => t*f x)

def mon : Nat → Int → Int
  | 0,_ => 1
  | i+1,x => x*mon i x

theorem mon_add (m n : Nat) (x : Int) : mon (m+n) x=mon m x * mon n x := by
  induction n with
  | zero => exact (mo _).symm
  | succ j ih =>
    change x*mon (m+j) x=mon m x*(x*mon j x)
    rw [ih,reorder3]

def Width (n : Nat) (f : Int → Int) : Prop :=
  ∀ L : FilterZ, (∀ j, j ≤ n → L.good (mon j)) → L.good f

def tilt (L : FilterZ) (g : Int → Int) : FilterZ where
  good f := L.good (fun x => f x * g x)
  replace h z := L.replace (fun x => congrArg (fun t => t*g x) (h x)) z
  plus a b := L.replace (fun _ => (rdist _ _ _).symm) (L.plus a b)
  scalar := by
    intro t f v
    exact L.replace (fun _ => (massoc _ _ _).symm) (L.scalar t v)

theorem wider {m n : Nat} {f} (h : m ≤ n) (g : Width m f) : Width n f :=
  fun L w => g L (fun i k => w i (Nat.le_trans k h))

theorem width_const (x : Int) (n : Nat) : Width n (fun _ => x) := by
  intro L w
  exact L.replace (fun _ => mo x) (L.scalar x (w 0 (Nat.zero_le n)))

theorem width_linear (c d : Int) : Width 1 (fun x => c+d*x) := by
  intro L w
  have h : L.good (fun x => x) := L.replace (fun x => mo x) (w 1 (Nat.le_refl _))
  exact L.plus (width_const c 1 L w) (L.scalar d h)

theorem width_add {n : Nat} {f g} (h : Width n f) (k : Width n g) :
    Width n (fun x => f x+g x) := fun L w => L.plus (h L w) (k L w)

theorem width_scale {n : Nat} {f} (c : Int) (h : Width n f) :
    Width n (fun x => c*f x) := fun L w => L.scalar c (h L w)

theorem width_product {m n : Nat} {f g} (h : Width m f) (k : Width n g) :
    Width (m+n) (fun x => f x*g x) := by
  intro L w
  apply h (tilt L g)
  intro i a
  have B : L.good (fun x => g x*mon i x) := by
    apply k (tilt L (mon i))
    intro j b
    exact L.replace (fun x => Eq.trans (mon_add i j x) (mcomm _ _)) (w (i+j) (Nat.add_le_add a b))
  exact L.replace (fun _ => mcomm _ _) B

theorem width_pair (H : Int) (n : Nat) : Width (n+n) (paired H n) := by
  induction n with
  | zero => exact width_const 1 0
  | succ j ih =>
    have h : Width 1 (fun x => x-H*zi j) := by
      intro L w
      exact L.replace (fun x =>
        Eq.trans (congrArg (fun r => -(H*zi j)+r) (om x)) (acomm _ _))
        (width_linear (-(H*zi j)) 1 L w)
    have k := width_add h (width_const (-1) 1)
    have U := width_product (width_product h k) ih
    rw [Nat.add_comm (1+1)] at U
    rw [Nat.succ_add]
    exact U

theorem width_mask (c : Nat → Int) (H : Int) (n : Nat) :
    Width (n+n+1) (maskF c H n) := by
  induction n with
  | zero =>
    intro L w
    exact L.replace (fun x => mo x) (w 1 (Nat.le_refl _))
  | succ i ih =>
    let a := H*(zi i+1)
    have term : Width 1 (fun x => 1+3*a-2*x) := by
      intro L w
      exact L.replace (fun x => (sub_as_plus _ _ _).symm) (width_linear (1+3*a) (-2) L w)
    have lift : i+i+1 ≤ (i+1)+(i+1)+1 := Nat.succ_le_succ
      (Nat.add_le_add (Nat.le_succ i) (Nat.le_succ i))
    exact width_add (width_scale (1-a*a) (wider lift ih))
      (width_product (width_scale (c i) (width_pair H (i+1))) term)

theorem ext_action (xs : List Placed) {f g : Placed → Int} (h : ∀ a, f a=g a) :
    action f xs=action g xs := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change a.mass*f a+action f l=a.mass*g a+action g l
    rw [h,ih]

theorem add_action (xs : List Placed) (f g : Placed → Int) :
    action (fun a => f a+g a) xs=action f xs+action g xs := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change a.mass*(f a+g a)+action _ l=(a.mass*f a+action f l)+(a.mass*g a+action g l)
    rw [ih,linear_dist]

theorem scaled_action (xs : List Placed) (f : Placed → Int) (c : Int) :
    action (fun a => c*f a) xs=c*action f xs := by
  induction xs with
  | nil => exact (Int.mul_zero _).symm
  | cons a l ih =>
    change a.mass*(c*f a)+action _ l=c*(a.mass*f a+action f l)
    rw [ih,scale_action]

def testZ (B H : Int) (xs : List Placed) : FilterZ where
  good f := Cong B (action (fun a => f (coordinate H a)) xs) 0
  replace := by
    intro f g eq t
    rw [ext_action xs (f:=fun a => f (coordinate H a)) (g:=fun a => g (coordinate H a))
       (fun a => eq (coordinate H a))] at t
    exact t
  plus := by
    intro f g u v
    cases u with
    | intro a h =>
      cases v with
      | intro b k =>
        refine ⟨a+b,?_⟩
        rw [add_action,h,k,za,za,za,dist]
  scalar := by
    intro t f h
    have v := cong_mul h t
    rw [Int.mul_zero] at v
    change Cong B (action (fun a => t*f (coordinate H a)) xs) 0
    rw [scaled_action]
    exact v

theorem lifted_moment (L : FilterZ) (d : Nat)
    (given : ∀ i, i ≤ d → L.good (fun x => signedChoose x i)) (n j : Nat) (bound : n+j ≤ d) :
    L.good (fun x => mon n x * signedChoose x j) := by
  induction n generalizing j with
  | zero =>
    rw [Nat.zero_add] at bound
    exact L.replace (fun _ => (om _).symm) (given j bound)
  | succ k ih =>
    rw [Nat.succ_add] at bound
    have x := ih (j+1) bound
    have y := ih j (Nat.le_trans (Nat.le_succ _) bound)
    have v := L.plus (L.scalar (zi j+1) x) (L.scalar (zi j) y)
    apply L.replace _ v
    intro t
    change (zi j+1)*(mon k t*signedChoose t (j+1))+
        zi j*(mon k t*signedChoose t j)=t*mon k t*signedChoose t j
    rw [reorder3 (zi j+1),reorder3 (zi j),← dist,←integer_ratio,change_pascal,
      ←massoc,mcomm (mon k t) t]

theorem hasse_generates_powers (L : FilterZ) (d : Nat)
    (given : ∀ i, i ≤ d → L.good (fun x => signedChoose x i)) :
    ∀ i, i ≤ d → L.good (mon i) := by
  intro i b
  have a := lifted_moment L d given i 0 b
  apply L.replace _ a
  intro t
  change mon i t * signedChoose t 0=mon i t
  rw [integer_zero,mo]

theorem hasse_mask_bound (n : Nat) (H B J K L : Int)
    (factor : pressure actual H n=B*L) (unit : J*maskD H n+K*B=1)
    (xs : List Placed)
    (measure : ∀ i, i ≤ n+n+1 → (testZ B H xs).good (fun x => signedChoose x i))
    (different : action signal xs≠0) :
    B.natAbs ≤ (action signal xs).natAbs :=
  explicit_mask_height H n B L J K factor unit xs
    (width_mask actual H n _ (hasse_generates_powers _ _ measure)) different




/- Constructive upper witness. These paired divided differences use only
   translations, additions and integer scalar operations. -/
def evenDiff (H : Int) : Nat → Int → Int → (Int → Int) → Int
  | 0, _,u,f => f u
  | n+1,h,u,f =>
    (H*(zi n+1)-h) * (evenDiff H n (H-h) (u+h) f-evenDiff H n h u f) -
    (h+H*zi n) * (evenDiff H n h (u+H) f-evenDiff H n (H-h) (u+h) f)

def oddDiff (H : Int) (n : Nat) (h u : Int) (f : Int → Int) :=
  evenDiff H n (H-h) (u+h) f-evenDiff H n h u f

def timesX (f : Int → Int) (x : Int) := x*f x

theorem even_step (H : Int) (n : Nat) (h u : Int) (f : Int → Int) :
    evenDiff H (n+1) h u f =
      (H*(zi n+1)-h)*oddDiff H n h u f-(h+H*zi n)*oddDiff H n (H-h) (u+h) f := by
  unfold oddDiff
  rw [mirror,jet_reversal]
  rfl

theorem odd_X (H : Int) (n : Nat) (h u : Int) (f : Int → Int) :
    oddDiff H n h u (timesX f)=
       u*oddDiff H n h u f+(h+H*zi n)*evenDiff H n (H-h) (u+h) f := by
  induction n generalizing h u with
  | zero =>
    change (u+h)*f (u+h)-u*f u = u*(f (u+h)-f u)+(h+H*0)*f (u+h)
    rw [initial_zero,step_o]
  | succ n ih =>
    have Z : ∀ a x, evenDiff H (n+1) a x (timesX f)=
        x*evenDiff H (n+1) a x f - H*(zi n+1)*(a+H*zi n)*oddDiff H n (H-a) (x+a) f := by
      intro a x
      rw [even_step,even_step H n a x f,ih,ih,flip_other,stencil_x]
      have zero : evenDiff H n (H-a) (x+a) f-evenDiff H n (H-(H-a)) (x+a+(H-a)) f+
          oddDiff H n (H-a) (x+a) f=0 := gap_inv _ _
      rw [zero,Int.mul_zero,az]
    have Y : (h+H*zi n)*oddDiff H n (H-h) (u+h) f -
        (H-h+H*zi n)*oddDiff H n (H-(H-h)) (u+h+(H-h)) f =
        evenDiff H (n+1) (H-h) (u+h) f := by
      rw [even_step,flip_offset]
    change evenDiff H (n+1) (H-h) (u+h) (timesX f)-evenDiff H (n+1) h u (timesX f)=_
    rw [Z,Z,odd_x,Y,sub_diag,Int.mul_zero,az,zSucc]
    rfl

theorem even_X (H : Int) (n : Nat) (a u : Int) (f : Int → Int) :
    evenDiff H (n+1) a u (timesX f)=u*evenDiff H (n+1) a u f-
      H*(zi n+1)*(a+H*zi n)*oddDiff H n (H-a) (u+a) f := by
  rw [even_step,even_step H n a u f,odd_X,odd_X,flip_other,stencil_x]
  have z : evenDiff H n (H-a) (u+a) f-evenDiff H n (H-(H-a)) (u+a+(H-a)) f+
          oddDiff H n (H-a) (u+a) f=0 := gap_inv _ _
  rw [z,Int.mul_zero,az]

def Dead (D : Int → Int → (Int → Int) → Int) (m : Nat) :=
  ∀ j, j ≤ m → ∀ h u, D h u (mon j)=0

theorem even_kill (H : Int) (n : Nat) (old : Dead (oddDiff H n) (n+n)) :
    Dead (evenDiff H (n+1)) (n+n+1) := by
  intro j hj h u
  induction j with
  | zero =>
    rw [even_step,old 0 (Nat.zero_le _),old 0 (Nat.zero_le _),Int.mul_zero,Int.mul_zero,sub_diag]
  | succ j ih =>
    have b := Nat.le_of_succ_le_succ hj
    change evenDiff H (n+1) h u (timesX (mon j))=0
    rw [even_X,ih (Nat.le_trans b (Nat.le_succ _)),old j b,Int.mul_zero,Int.mul_zero,sub_diag]

theorem stencil_annihilation (H : Int) (n : Nat) : Dead (oddDiff H n) (n+n) := by
  induction n with
  | zero =>
    intro j b h u
    have f : j=0 := Nat.le_antisymm b (Nat.zero_le j)
    subst j
    rfl
  | succ n ih =>
    have e := even_kill H n ih
    intro j b h u
    rw [Nat.succ_add] at b
    induction j with
    | zero =>
      unfold oddDiff
      rw [e 0 (Nat.zero_le _),e 0 (Nat.zero_le _),sub_diag]
    | succ j hj =>
      have t : j ≤ n+n+1 := Nat.le_of_succ_le_succ b
      change oddDiff H (n+1) h u (timesX (mon j))=0
      rw [odd_X,hj (Nat.le_trans t (Nat.le_succ _)),e j t,Int.mul_zero,Int.mul_zero,az]

def imbalance (H : Int) : Nat → Int
  | 0 => 1
  | n+1 => -2*H*(2*zi n+1)*imbalance H n

theorem stencil_signal (H : Int) (n : Nat) (h u : Int) (f : Int → Int)
    (periodic : ∀ x, f (x+H)=f x) :
    oddDiff H n h u f = imbalance H n * (f (u+h)-f u) := by
  induction n generalizing h u with
  | zero => exact (om _).symm
  | succ n ih =>
    have Z : ∀ a x, evenDiff H (n+1) a x f =
        H*(2*zi n+1)*imbalance H n*(f (x+a)-f x) := by
      intro a x
      rw [even_step,ih,ih,jet_reversal,periodic,stencil_response]
    unfold oddDiff
    rw [Z,Z,jet_reversal,periodic,response_double]
    rfl

theorem stencil_pressure (H : Int) (n : Nat) :
    imbalance H (n+1)= -2*pressure actual H n := by
  induction n with
  | zero =>
    rw [pressure_first]
    change -2*H*(2*0+1)*1= -2*H
    rw [Int.mul_zero,za,mo,mo]
  | succ i ih =>
    rw [imbalance,ih,pressure_next,zSucc,neg_pressure]

def achieve (H : Int) (n : Nat) (a b M : Int) (f : Int → Int) :=
  a*oddDiff H (n+1) 1 0 f + b*M*(f 1-f 0)

theorem witness_value (H : Int) (n : Nat) (a b M B : Int)
    (bez : a*(-2*pressure actual H n)+b*M=B)
    (f : Int → Int) (per : ∀ t, f (t+H)=f t) (tag : f 1-f 0=1) :
    achieve H n a b M f=B := by
  unfold achieve
  rw [stencil_signal _ _ _ _ _ per,stencil_pressure]
  change a*(-2*pressure actual H n*(f 1-f 0))+b*M*(f 1-f 0)=B
  rw [tag,mo,mo,bez]

theorem witness_moments (H : Int) (n : Nat) (a b M : Int) (j : Nat)
    (hj : j ≤ (n+1)+(n+1)) : Cong M (achieve H n a b M (mon j)) 0 := by
  unfold achieve
  rw [stencil_annihilation H (n+1) j hj,Int.mul_zero]
  refine ⟨b*(mon j 1-mon j 0),?_⟩
  rw [mcomm b M,massoc]

theorem witness_mass (H : Int) (n : Nat) (a b M : Int) :
    achieve H n a b M (mon 0)=0 := by
  unfold achieve
  rw [stencil_annihilation H (n+1) 0 (Nat.zero_le _),Int.mul_zero]
  change 0+b*M*(1-1)=0
  rw [sub_diag,Int.mul_zero,az]




/- The full variation is at least twice the imbalance on a mass-zero list. -/
def variation : List Placed → Int
  | [] => 0
  | a::xs => absZ a.mass + variation xs

def constantOne (_ : Placed) : Int := 1

theorem tagged_sides (xs : List Placed) :
    2*action signal xs - action constantOne xs ≤ variation xs ∧
    -(2*action signal xs - action constantOne xs) ≤ variation xs := by
  induction xs with
  | nil => exact ⟨reflZ 0,reflZ 0⟩
  | cons a xs ih =>
    cases a with
    | mk b t w =>
      change 2*(w*bitZ b+action signal xs)-(w*1+action constantOne xs) ≤ absZ w+variation xs ∧
        -(2*(w*bitZ b+action signal xs)-(w*1+action constantOne xs)) ≤ absZ w+variation xs
      cases b with
      | false =>
        constructor
        · rw [bitZ,tag_zero]
          exact sumZ (absUpperNeg w) ih.1
        · rw [bitZ,tag_zero_rev]
          exact sumZ (absUpper w) ih.2
      | true =>
        constructor
        · rw [bitZ,tag_one]
          exact sumZ (absUpper w) ih.1
        · rw [bitZ,tag_one_rev]
          exact sumZ (absUpperNeg w) ih.2

theorem mass_variation (xs : List Placed) (balance : action constantOne xs=0) :
    2*absZ (action signal xs) ≤ variation xs := by
  have z:=tagged_sides xs
  rw [balance,m_zero,neg_double] at z
  cases self_sign (action signal xs) with
  | inl a => rw [a]; exact z.1
  | inr a => rw [a]; exact z.2

theorem nonnegative_add {a b : Int} (h : Int.NonNeg b) : a ≤ a+b := by
  change Int.NonNeg (a+b-a)
  have t:=cancel_gap a b 0
  rw [az,m_zero] at t
  rw [t]
  exact h

theorem ofnat_le {m n : Nat} (h : m ≤ n) : Int.ofNat m ≤ Int.ofNat n := by
  induction h with
  | refl => exact reflZ _
  | @step j h ih =>
    exact transZ ih (nonnegative_add (a:=Int.ofNat j) (Int.NonNeg.mk 1))

theorem mask_total_variation (n : Nat) (H B J K L : Int)
    (factor : pressure actual H n=B*L) (unit : J*maskD H n+K*B=1)
    (xs : List Placed) (balance : action constantOne xs=0)
    (measure : ∀ i, i ≤ n+n+1 → (testZ B H xs).good (fun x => signedChoose x i))
    (different : action signal xs≠0) :
    2*absZ B ≤ variation xs := by
  have bound : absZ B ≤ absZ (action signal xs) :=
    ofnat_le (hasse_mask_bound n H B J K L factor unit xs measure different)
  have d:=sumZ bound bound
  rw [add2,add2] at d
  exact transZ d (mass_variation xs balance)

theorem concat_action (f : Placed → Int) (u v : List Placed) :
    action f (u++v)=action f u+action f v := by
  induction u with
  | nil => exact (za _).symm
  | cons a xs ih =>
    change a.mass*f a+action f (xs++v)=a.mass*f a+action f xs+action f v
    rw [ih,aassoc]

def scaleAtoms (q : Int) : List Placed → List Placed
  | [] => []
  | a::xs => ⟨a.label,a.pos,q*a.mass⟩ :: scaleAtoms q xs

def measurement (H : Int) (f : Int → Int) (l : List Placed) :=
  action (fun a => f (coordinate H a)) l

theorem scale_measurement (q H : Int) (f : Int → Int) (xs : List Placed) :
    measurement H f (scaleAtoms q xs)=q*measurement H f xs := by
  induction xs with
  | nil => exact (Int.mul_zero _).symm
  | cons a l ih =>
    change (q*a.mass)*f (coordinate H a)+measurement H f (scaleAtoms q l)=
           q*(a.mass*f (coordinate H a)+measurement H f l)
    rw [ih,dist,massoc]

theorem scale_signal (q : Int) (xs : List Placed) :
    action signal (scaleAtoms q xs)=q*action signal xs := by
  induction xs with
  | nil => exact (Int.mul_zero _).symm
  | cons a l ih =>
    change (q*a.mass)*signal a+action signal (scaleAtoms q l)=q*(a.mass*signal a+action signal l)
    rw [ih,dist,massoc]

def scaledDifference (a b : Int) (u v : List Placed) :=
  scaleAtoms a u ++ scaleAtoms (-b) v

theorem neg_mul (b v : Int) : -b*v= -(b*v) := by
  apply acancel (b*v)
  have z : -b+b=0 := Eq.trans (acomm _ _) (opp b)
  rw [←rdist,z,zm,acomm,opp]

theorem diff_measure (H a b : Int) (u v : List Placed) (f : Int → Int) :
    measurement H f (scaledDifference a b u v) =
    a*measurement H f u-b*measurement H f v := by
  unfold scaledDifference measurement
  rw [concat_action]
  change measurement H f (scaleAtoms a u)+measurement H f (scaleAtoms (-b) v)=_
  rw [scale_measurement,scale_measurement,neg_mul]
  rfl

theorem diff_signal (a b : Int) (u v : List Placed) :
    action signal (scaledDifference a b u v)=a*action signal u-b*action signal v := by
  unfold scaledDifference
  rw [concat_action,scale_signal,scale_signal,neg_mul]
  rfl



/- Realization of the stencil by a list of integer-weighted coset nodes. -/
def flipTag : Bool → Bool
  | false => true
  | true => false

def nextSite : Bool → Int → Int
  | false,t => t
  | true,t => t+1

def gapStep (H : Int) : Bool → Int
  | false => 1
  | true => H-1

def spot (H : Int) (b : Bool) (t : Int) := H*t+bitZ b

theorem one_move (H : Int) (b : Bool) (t : Int) :
    spot H (flipTag b) (nextSite b t)=spot H b t+gapStep H b := by
  cases b with
  | false => exact (coset_up H t).symm
  | true => exact (coset_down H t).symm

theorem two_moves (H : Int) (b : Bool) (t : Int) :
    spot H b (t+1)=spot H b t+H := coset_continue _ _ _

theorem other_gap (H : Int) (b : Bool) : gapStep H (flipTag b)=H-gapStep H b := by
  cases b with
  | false => rfl
  | true => exact (mirror H 1).symm

def evenAtoms (H : Int) : Nat → Bool → Int → List Placed
  | 0,b,t => [⟨b,t,1⟩]
  | i+1,b,t =>
    let U := evenAtoms H i b t
    let V := evenAtoms H i (flipTag b) (nextSite b t)
    let W := evenAtoms H i b (t+1)
    scaledDifference (H*(zi i+1)-gapStep H b) (gapStep H b+H*zi i)
      (scaledDifference 1 1 V U) (scaledDifference 1 1 W V)

def oddAtoms (H : Int) (n : Nat) (b : Bool) (t : Int) :=
  scaledDifference 1 1 (evenAtoms H n (flipTag b) (nextSite b t)) (evenAtoms H n b t)

theorem even_realization (H : Int) (n : Nat) (b : Bool) (t : Int) (f : Int → Int) :
    measurement H f (evenAtoms H n b t)=evenDiff H n (gapStep H b) (spot H b t) f := by
  induction n generalizing b t with
  | zero =>
    change 1*f (spot H b t)+0=f (spot H b t)
    rw [az,om]
  | succ i ih =>
    rw [evenAtoms,diff_measure,diff_measure,diff_measure,om,om,om,ih,ih,ih,
      one_move,two_moves,other_gap]
    rfl

theorem odd_realization (H : Int) (n : Nat) (b : Bool) (t : Int) (f : Int → Int) :
    measurement H f (oddAtoms H n b t)=oddDiff H n (gapStep H b) (spot H b t) f := by
  rw [oddAtoms,diff_measure,om,om,even_realization,even_realization,one_move,other_gap]
  rfl

theorem even_atom_signal (H : Int) (n : Nat) (b : Bool) (t : Int) :
    action signal (evenAtoms H n (flipTag b) (nextSite b t))-
      action signal (evenAtoms H n b t)=imbalance H n*(bitZ (flipTag b)-bitZ b) := by
  induction n generalizing b t with
  | zero =>
    change 1*bitZ (flipTag b)+0-(1*bitZ b+0)=1*_
    rw [az,az,om,om,om]
  | succ i ih =>
    have h : ∀ c z, action signal (evenAtoms H (i+1) c z)=
        H*(2*zi i+1)*imbalance H i*(bitZ (flipTag c)-bitZ c) := by
      intro c z
      have r : action signal (evenAtoms H i c (z+1))-
          action signal (evenAtoms H i (flipTag c) (nextSite c z))=
          imbalance H i*(bitZ c-bitZ (flipTag c)) := by
        cases c with
        | false => exact ih true z
        | true => exact ih false (z+1)
      rw [evenAtoms,diff_signal,diff_signal,diff_signal,om,om,om,ih,r,stencil_response]
    rw [h,h,show flipTag (flipTag b)=b from by cases b <;> rfl,response_double]
    rfl

theorem odd_atom_signal (H : Int) (n : Nat) :
    action signal (oddAtoms H n false 0)=imbalance H n := by
  rw [oddAtoms,diff_signal,om,om,even_atom_signal]
  change imbalance H n*1=_
  exact mo _

def realize (H : Int) (n : Nat) (a b M : Int) :=
    scaleAtoms a (oddAtoms H (n+1) false 0) ++ scaleAtoms (b*M) (oddAtoms H 0 false 0)

theorem realize_measure (H : Int) (n : Nat) (a b M : Int) (f : Int → Int) :
    measurement H f (realize H n a b M)=achieve H n a b M f := by
  unfold realize measurement
  rw [concat_action]
  change measurement H f (scaleAtoms a (oddAtoms H (n+1) false 0))+
         measurement H f (scaleAtoms (b*M) (oddAtoms H 0 false 0))=_
  rw [scale_measurement,scale_measurement,odd_realization,odd_realization]
  have h : spot H false 0=0 := by
    change H*0+0=0
    rw [Int.mul_zero,az]
  rw [h]
  rfl

theorem realize_imbalance (H : Int) (n : Nat) (a b M B : Int)
    (h : a*(-2*pressure actual H n)+b*M=B) :
    action signal (realize H n a b M)=B := by
  rw [realize,concat_action,scale_signal,scale_signal,odd_atom_signal,odd_atom_signal,stencil_pressure]
  change a*(-2*pressure actual H n)+b*M*1=B
  rw [mo,h]

theorem constructed_mask (H : Int) (n : Nat) (a b M B : Int)
    (h : a*(-2*pressure actual H n)+b*M=B) :
    ∃ xs : List Placed,
      action constantOne xs=0 ∧ action signal xs=B ∧
      ∀ j, j ≤ (n+1)+(n+1) → Cong M (measurement H (mon j) xs) 0 := by
  refine ⟨realize H n a b M,?_,realize_imbalance H n a b M B h,?_⟩
  · change measurement H (mon 0) (realize H n a b M)=0
    exact Eq.trans (realize_measure _ _ _ _ _ _) (witness_mass _ _ _ _ _)
  · intro j hj
    rw [realize_measure]
    exact witness_moments H n a b M j hj

theorem sharp_single_test (H B J K L G a b M : Int) (n : Nat)
    (factor : pressure actual H n=B*L)
    (wire : M=B*G)
    (unit : J*maskD H n+K*B=1)
    (bez : a*(-2*pressure actual H n)+b*M=B) :
    (∀ xs, (∀ i, i≤n+n+1 → Cong M (measurement H (mon i) xs) 0) →
       action signal xs≠0 → B.natAbs ≤ (action signal xs).natAbs) ∧
    (∃ xs : List Placed, action constantOne xs=0 ∧ action signal xs=B ∧
      ∀ i, i≤(n+1)+(n+1) → Cong M (measurement H (mon i) xs) 0) := by
  refine ⟨?_,constructed_mask H n a b M B bez⟩
  intro xs test nz
  have w : ∀ i, i ≤ n+n+1 → (testZ B H xs).good (mon i) := by
    intro i j
    have h:=test i j
    rw [wire] at h
    exact cong_rescale h
  exact explicit_mask_height H n B L J K factor unit xs (width_mask actual H n _ w) nz


end R63Z

#print axioms R63Z.shift
#print axioms R63Z.cancel
#print axioms R63Z.pos
#print axioms R63Z.neg
#print axioms R63Z.rep
#print axioms R63Z.swap
#print axioms R63Z.addStep
#print axioms R63Z.addBox
#print axioms R63Z.timesSum
#print axioms R63Z.timesAssoc
#print axioms R63Z.mulStep
#print axioms R63Z.acomm
#print axioms R63Z.aassoc
#print axioms R63Z.az
#print axioms R63Z.za
#print axioms R63Z.opp
#print axioms R63Z.mcomm
#print axioms R63Z.zm
#print axioms R63Z.mo
#print axioms R63Z.om
#print axioms R63Z.dist
#print axioms R63Z.rdist
#print axioms R63Z.massoc
#print axioms R63Z.left
#print axioms R63Z.regroup
#print axioms R63Z.acancel
#print axioms R63Z.negBal
#print axioms R63Z.mulBal
#print axioms R63Z.push_ok
#print axioms R63Z.cat_ok
#print axioms R63Z.append_ok
#print axioms R63Z.scaleP_ok
#print axioms R63Z.mulP_ok
#print axioms R63Z.insertP_ok
#print axioms R63Z.sortP_ok
#print axioms R63Z.constant_ok
#print axioms R63Z.norm_ok
#print axioms R63Z.reflect
#print axioms R63Z.saddle
#print axioms R63Z.shifted_saddle
#print axioms R63Z.dummy_share
#print axioms R63Z.permuted_lane
#print axioms R63Z.paired_divergence
#print axioms R63Z.kummer_difference
#print axioms R63Z.kummer_on_sheet
#print axioms R63Z.jacobian_cancellation
#print axioms R63Z.exterior_multiplicativity
#print axioms R63Z.hasse_k2_operator
#print axioms R63Z.hasse_k3_operator
#print axioms R63Z.dual_pad_difference
#print axioms R63Z.two_slot_pad
#print axioms R63Z.nilpotent_inverse_coefficient
#print axioms R63Z.triangular_offdiagonal
#print axioms R63Z.window_order_correction
#print axioms R63Z.catalyst_2
#print axioms R63Z.catalyst_3
#print axioms R63Z.jet_normalization
#print axioms R63Z.jet_variance
#print axioms R63Z.jet_covariance
#print axioms R63Z.jet_candidate_residual
#print axioms R63Z.tag_numerator
#print axioms R63Z.crt_step
#print axioms R63Z.lift_difference
#print axioms R63Z.quadratic_exchange
#print axioms R63Z.zero_mass_shift
#print axioms R63Z.translated_variance
#print axioms R63Z.sub_diag
#print axioms R63Z.sub_chain
#print axioms R63Z.sub_plus
#print axioms R63Z.step_back
#print axioms R63Z.rev_pred
#print axioms R63Z.rev_succ
#print axioms R63Z.cancel_gap
#print axioms R63Z.neg_flip
#print axioms R63Z.neg_flip_other
#print axioms R63Z.convex_affine
#print axioms R63Z.square_difference
#print axioms R63Z.bracket_right
#print axioms R63Z.bracket_left
#print axioms R63Z.zero_charge
#print axioms R63Z.move_charge
#print axioms R63Z.mid_sum
#print axioms R63Z.mid_minus
#print axioms R63Z.shared_mass
#print axioms R63Z.commuting_jet
#print axioms R63Z.translated_identity
#print axioms R63Z.shift_factor
#print axioms R63Z.multiple_reassociation
#print axioms R63Z.cancel_unit
#print axioms R63Z.transfer_multiple
#print axioms R63Z.mass_reassociate
#print axioms R63Z.shift_reverse
#print axioms R63Z.shift_succ
#print axioms R63Z.shift_pred
#print axioms R63Z.undo_step
#print axioms R63Z.translate_zero
#print axioms R63Z.stencil_sign
#print axioms R63Z.stencil_aggregate
#print axioms R63Z.move_split
#print axioms R63Z.shift_reconstruction
#print axioms R63Z.mixed_cross
#print axioms R63Z.mixed_cubic
#print axioms R63Z.newton_two
#print axioms R63Z.newton_three
#print axioms R63Z.cubic_tag
#print axioms R63Z.double_tag
#print axioms R63Z.triple_tag_gap
#print axioms R63Z.variance_seam
#print axioms R63Z.ceiling_weights
#print axioms R63Z.mul_translate
#print axioms R63Z.translation_cross
#print axioms R63Z.reorder3
#print axioms R63Z.sub_both
#print axioms R63Z.recur_collect
#print axioms R63Z.recur_scale
#print axioms R63Z.invert_difference
#print axioms R63Z.choose_next_left
#print axioms R63Z.choose_next_right
#print axioms R63Z.choose_top_left
#print axioms R63Z.choose_neg_left
#print axioms R63Z.choose_neg_right
#print axioms R63Z.choose_neg_first
#print axioms R63Z.choose_ratio
#print axioms R63Z.choose_top_right
#print axioms R63Z.step_one
#print axioms R63Z.weight_reassoc
#print axioms R63Z.weight_recast
#print axioms R63Z.weight_zero
#print axioms R63Z.weight_one
#print axioms R63Z.triple_scaling
#print axioms R63Z.ztwice
#print axioms R63Z.reorder_product
#print axioms R63Z.double_index
#print axioms R63Z.sign_recur
#print axioms R63Z.height_update
#print axioms R63Z.add_subtract
#print axioms R63Z.linear_opposite
#print axioms R63Z.power_zero_equal
#print axioms R63Z.mul_eq_sub
#print axioms R63Z.translated_basis
#print axioms R63Z.linear_dist
#print axioms R63Z.scale_action
#print axioms R63Z.sub_as_plus
#print axioms R63Z.scale_index
#print axioms R63Z.extend_pascal
#print axioms R63Z.change_pascal
#print axioms R63Z.basis_product
#print axioms R63Z.stencil_x
#print axioms R63Z.odd_x
#print axioms R63Z.flip_offset
#print axioms R63Z.flip_other
#print axioms R63Z.jet_reversal
#print axioms R63Z.stencil_response
#print axioms R63Z.response_double
#print axioms R63Z.neg_pressure
#print axioms R63Z.mirror
#print axioms R63Z.gap_inv
#print axioms R63Z.step_o
#print axioms R63Z.initial_zero
#print axioms R63Z.add_drop
#print axioms R63Z.m_zero
#print axioms R63Z.simple_period
#print axioms R63Z.cofactor_regroup
#print axioms R63Z.shift_eval
#print axioms R63Z.subtract_if_zero
#print axioms R63Z.tag_zero
#print axioms R63Z.tag_one
#print axioms R63Z.tag_zero_rev
#print axioms R63Z.tag_one_rev
#print axioms R63Z.neg_double
#print axioms R63Z.add2
#print axioms R63Z.summand_shift
#print axioms R63Z.mask_mix
#print axioms R63Z.lift_monomial
#print axioms R63Z.gram_sub
#print axioms R63Z.rr_center
#print axioms R63Z.particle_mismatch
#print axioms R63Z.coset_return
#print axioms R63Z.coset_up
#print axioms R63Z.coset_down
#print axioms R63Z.coset_continue
#print axioms R63Z.operator_subzero
#print axioms R63Z.sub_as_sum
#print axioms R63Z.abs_jet
#print axioms R63Z.transfer
#print axioms R63Z.reflZ
#print axioms R63Z.sumNN
#print axioms R63Z.transZ
#print axioms R63Z.sumZ
#print axioms R63Z.absUpper
#print axioms R63Z.absUpperNeg
#print axioms R63Z.self_sign
#print axioms R63Z.squareNN
#print axioms R63Z.abs_convex
#print axioms R63Z.square_convex
#print axioms R63Z.rise
#print axioms R63Z.forward_steps
#print axioms R63Z.forward_min
#print axioms R63Z.reverse_convex
#print axioms R63Z.global_min
#print axioms R63Z.tangent
#print axioms R63Z.summed_tangents
#print axioms R63Z.same_mass_minimum
#print axioms R63Z.adelic_l1_minimum
#print axioms R63Z.adelic_l2_minimum
#print axioms R63Z.cong_refl
#print axioms R63Z.cong_trans
#print axioms R63Z.cong_symm
#print axioms R63Z.cong_rescale
#print axioms R63Z.cong_mul
#print axioms R63Z.cong_cancel_unit
#print axioms R63Z.walk_positive
#print axioms R63Z.walk_negative
#print axioms R63Z.walk_all
#print axioms R63Z.mask_telescope
#print axioms R63Z.projected_divisibility
#print axioms R63Z.abs_mulZ
#print axioms R63Z.abs_minZ
#print axioms R63Z.projected_height
#print axioms R63Z.zSucc
#print axioms R63Z.zSum
#print axioms R63Z.initial_ratio
#print axioms R63Z.rising_ratio
#print axioms R63Z.falling_ratio
#print axioms R63Z.positive_zero
#print axioms R63Z.negative_zero
#print axioms R63Z.positive_ratio
#print axioms R63Z.negative_ratio
#print axioms R63Z.integer_ratio
#print axioms R63Z.integer_zero
#print axioms R63Z.paired_translate
#print axioms R63Z.paired_origin
#print axioms R63Z.pair_wire_factor
#print axioms R63Z.paired_factorial
#print axioms R63Z.mask_base
#print axioms R63Z.mask_translation
#print axioms R63Z.mask_period
#print axioms R63Z.mask_lower_bound
#print axioms R63Z.beyond
#print axioms R63Z.leading
#print axioms R63Z.pascal_sym
#print axioms R63Z.upper_pascal
#print axioms R63Z.even_middle
#print axioms R63Z.middle_recur
#print axioms R63Z.actual_law
#print axioms R63Z.pressure_first
#print axioms R63Z.pressure_next
#print axioms R63Z.explicit_mask_height
#print axioms R63Z.mon_add
#print axioms R63Z.wider
#print axioms R63Z.width_const
#print axioms R63Z.width_linear
#print axioms R63Z.width_add
#print axioms R63Z.width_scale
#print axioms R63Z.width_product
#print axioms R63Z.width_pair
#print axioms R63Z.width_mask
#print axioms R63Z.ext_action
#print axioms R63Z.add_action
#print axioms R63Z.scaled_action
#print axioms R63Z.lifted_moment
#print axioms R63Z.hasse_generates_powers
#print axioms R63Z.hasse_mask_bound
#print axioms R63Z.even_step
#print axioms R63Z.odd_X
#print axioms R63Z.even_X
#print axioms R63Z.even_kill
#print axioms R63Z.stencil_annihilation
#print axioms R63Z.stencil_signal
#print axioms R63Z.stencil_pressure
#print axioms R63Z.witness_value
#print axioms R63Z.witness_moments
#print axioms R63Z.witness_mass
#print axioms R63Z.tagged_sides
#print axioms R63Z.mass_variation
#print axioms R63Z.nonnegative_add
#print axioms R63Z.ofnat_le
#print axioms R63Z.mask_total_variation
#print axioms R63Z.concat_action
#print axioms R63Z.scale_measurement
#print axioms R63Z.scale_signal
#print axioms R63Z.neg_mul
#print axioms R63Z.diff_measure
#print axioms R63Z.diff_signal
#print axioms R63Z.one_move
#print axioms R63Z.two_moves
#print axioms R63Z.other_gap
#print axioms R63Z.even_realization
#print axioms R63Z.odd_realization
#print axioms R63Z.even_atom_signal
#print axioms R63Z.odd_atom_signal
#print axioms R63Z.realize_measure
#print axioms R63Z.realize_imbalance
#print axioms R63Z.constructed_mask
#print axioms R63Z.sharp_single_test
