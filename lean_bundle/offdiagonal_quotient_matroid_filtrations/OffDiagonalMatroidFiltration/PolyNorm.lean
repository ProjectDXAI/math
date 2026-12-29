-- Off-Diagonal Quotient-Matroid Filtration Suite Internal Polynomial Normalizer Syntax & Evaluation.
-- Pure zero-axiom commutative semiring syntax over Nat with readable `+`, `*`, and numerals.
import OffDiagonalMatroidFiltration.NatCore

namespace OffDiagonalMatroidFiltration.Internal

inductive PExpr where
  | c : Nat -> PExpr
  | v : Nat -> PExpr
  | add : PExpr -> PExpr -> PExpr
  | mul : PExpr -> PExpr -> PExpr

instance : Add PExpr := ⟨PExpr.add⟩
instance : Mul PExpr := ⟨PExpr.mul⟩
instance (n : Nat) : OfNat PExpr n := ⟨PExpr.c n⟩

def PExpr.eval (env : Nat -> Nat) : PExpr -> Nat
  | .c k => k
  | .v i => env i
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env

abbrev Mono := List Nat
abbrev Poly := List (Nat × Mono)

def insertVar (x : Nat) : Mono -> Mono
  | [] => [x]
  | y :: ys => match Nat.ble x y with | true => x :: y :: ys | false => y :: insertVar x ys

def mergeVars : Mono -> Mono -> Mono
  | [], ys => ys
  | x :: xs, ys => insertVar x (mergeVars xs ys)

def eqVars : Mono -> Mono -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => match Nat.beq x y with | true => eqVars xs ys | false => false

def ltVars : Mono -> Mono -> Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => match Nat.beq x y with | true => ltVars xs ys | false => Nat.ble x y

def insertTermPos (k : Nat) (vs : Mono) : Poly -> Poly
  | [] => [(k, vs)]
  | (k2, vs2) :: tl =>
      match eqVars vs vs2 with
      | true => (k + k2, vs2) :: tl
      | false => match ltVars vs vs2 with
                 | true => (k, vs) :: (k2, vs2) :: tl
                 | false => (k2, vs2) :: insertTermPos k vs tl

def insertTerm : Nat -> Mono -> Poly -> Poly
  | 0, _, p => p
  | k + 1, vs, p => insertTermPos (k + 1) vs p

def addPoly : Poly -> Poly -> Poly
  | [], q => q
  | (k, vs) :: p, q => insertTerm k vs (addPoly p q)

def mulTermPoly (k : Nat) (vs : Mono) : Poly -> Poly
  | [] => []
  | (k2, vs2) :: tl => insertTerm (k * k2) (mergeVars vs vs2) (mulTermPoly k vs tl)

def mulPoly : Poly -> Poly -> Poly
  | [], _ => []
  | (k, vs) :: p, q => addPoly (mulTermPoly k vs q) (mulPoly p q)

def normExpr : PExpr -> Poly
  | .c 0 => []
  | .c (k + 1) => [(k + 1, [])]
  | .v i => [(1, [i])]
  | .add a b => addPoly (normExpr a) (normExpr b)
  | .mul a b => mulPoly (normExpr a) (normExpr b)

def evalVars (env : Nat -> Nat) : Mono -> Nat
  | [] => 1
  | x :: xs => env x * evalVars env xs

def evalPoly (env : Nat -> Nat) : Poly -> Nat
  | [] => 0
  | (k, vs) :: tl => k * evalVars env vs + evalPoly env tl

def polyLeAux : Poly -> Poly -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | (k2, vs2) :: qtl, p =>
      match p with
      | [] => true
      | (k1, vs1) :: ptl =>
          match eqVars vs1 vs2 with
          | true => match Nat.ble k1 k2 with | true => polyLeAux qtl ptl | false => false
          | false => match ltVars vs2 vs1 with | true => polyLeAux qtl ((k1, vs1) :: ptl) | false => false

def polyLe (p q : Poly) : Bool := polyLeAux q p

theorem eqVars_sound : ∀ {xs ys : Mono}, eqVars xs ys = true -> xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      dsimp [eqVars] at h
      cases hxy : Nat.beq x y with
      | false => rw [hxy] at h; cases h
      | true => rw [hxy] at h; rw [nat_eq_of_beq_true hxy, eqVars_sound h]

theorem evalVars_insertVar (env : Nat -> Nat) (x : Nat) (ys : Mono) :
    evalVars env (insertVar x ys) = env x * evalVars env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      dsimp [insertVar]
      cases Nat.ble x y with
      | true => rfl
      | false => dsimp [evalVars]; rw [ih, mul_left_comm_p]

theorem evalVars_mergeVars (env : Nat -> Nat) (xs ys : Mono) :
    evalVars env (mergeVars xs ys) = evalVars env xs * evalVars env ys := by
  induction xs with
  | nil => dsimp [mergeVars, evalVars]; rw [Nat.one_mul]
  | cons x xs ih => dsimp [mergeVars, evalVars]; rw [evalVars_insertVar, ih, mul_assoc_p]

end OffDiagonalMatroidFiltration.Internal
