/-
Paper LXII Standalone Leaf 1: Necessary and Sufficient Left-Involutive Magma
Characterization of Lossless Difference Pyramids, Non-Abelian S_3 Loos Core
Certification, Equivariance, and Invariance-to-Apex Localization.

Zero explicit imports (Lean 4.37.1 Init prelude only), zero sorry, zero axiom,
literal [] axiom footprint across all 5 checkers.
-/

namespace PaperLXII
namespace LeftInvolutiveMagmaSierpinski

def lenM {M : Type} : List M -> Nat
  | [] => 0
  | _ :: xs => lenM xs + 1

def mapM {A B : Type} (f : A -> B) : List A -> List B
  | [] => []
  | x :: xs => f x :: mapM f xs

def diffStepM {M : Type} (op : M -> M -> M) : List M -> List M
  | [] => []
  | [_] => []
  | a :: b :: rest => op a b :: diffStepM op (b :: rest)

private theorem diffStepM_len {M : Type} (op : M -> M -> M) :
    ∀ (a : M) (rest : List M), lenM (diffStepM op (a :: rest)) = lenM rest
  | _, [] => rfl
  | _, b :: rest => by
      change lenM (diffStepM op (b :: rest)) + 1 = lenM rest + 1
      rw [diffStepM_len op b rest]

def sierpinskiMAux {M : Type} (op : M -> M -> M) : Nat -> List M -> List M
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, a :: rest => a :: sierpinskiMAux op fuel (diffStepM op (a :: rest))

def sierpinskiM {M : Type} (op : M -> M -> M) (v : List M) : List M :=
  sierpinskiMAux op (lenM v) v

private theorem sierpinskiM_cons {M : Type} (op : M -> M -> M) (a : M) (rest : List M) :
    sierpinskiM op (a :: rest) = a :: sierpinskiM op (diffStepM op (a :: rest)) := by
  change a :: sierpinskiMAux op (lenM rest) (diffStepM op (a :: rest)) =
         a :: sierpinskiMAux op (lenM (diffStepM op (a :: rest))) (diffStepM op (a :: rest))
  rw [diffStepM_len op a rest]

private theorem diffStepM_sierpinskiM_cons {M : Type} (op : M -> M -> M)
    (hcancel : ∀ a b : M, op a (op a b) = b) :
    ∀ (n : Nat) (v : List M) (a : M),
      lenM v = n -> diffStepM op (sierpinskiM op (a :: v)) = sierpinskiM op v
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => False.elim (Nat.noConfusion h)
  | _ + 1, [], _, h => False.elim (Nat.noConfusion h)
  | n + 1, b :: rest, a, h => by
      have hrest : lenM rest = n := Nat.succ.inj h
      rw [sierpinskiM_cons op a (b :: rest)]
      change diffStepM op (a :: sierpinskiM op (op a b :: diffStepM op (b :: rest))) = _
      rw [sierpinskiM_cons op (op a b) (diffStepM op (b :: rest))]
      change op a (op a b) ::
             diffStepM op (op a b :: sierpinskiM op (diffStepM op (op a b :: diffStepM op (b :: rest)))) = _
      rw [hcancel a b, ← sierpinskiM_cons op (op a b) (diffStepM op (b :: rest))]
      have hlen2 : lenM (diffStepM op (b :: rest)) = n := by
        rw [diffStepM_len op b rest]; exact hrest
      rw [diffStepM_sierpinskiM_cons op hcancel n (diffStepM op (b :: rest)) (op a b) hlen2,
          ← sierpinskiM_cons op b rest]

private theorem sierpinski_inv_aux {M : Type} (op : M -> M -> M)
    (hcancel : ∀ a b : M, op a (op a b) = b) :
    ∀ (n : Nat) (v : List M), lenM v = n -> sierpinskiM op (sierpinskiM op v) = v
  | 0, [], _ => rfl
  | 0, _ :: _, h => False.elim (Nat.noConfusion h)
  | _ + 1, [], h => False.elim (Nat.noConfusion h)
  | n + 1, a :: rest, h => by
      have hrest : lenM rest = n := Nat.succ.inj h
      have hs1 := sierpinskiM_cons op a rest
      rw [hs1, sierpinskiM_cons op a (sierpinskiM op (diffStepM op (a :: rest))), ← hs1,
          diffStepM_sierpinskiM_cons op hcancel n rest a hrest,
          sierpinski_inv_aux op hcancel n rest hrest]

/-- Theorem 1 (Universal Sufficiency: Left-Involutivity Implies All-Dimension Involution). -/
theorem universal_magma_sierpinski_involutive {M : Type} (op : M -> M -> M)
    (hcancel : ∀ a b : M, op a (op a b) = b) (v : List M) :
    sierpinskiM op (sierpinskiM op v) = v :=
  sierpinski_inv_aux op hcancel (lenM v) v rfl

def secondOr {M : Type} (d : M) : List M -> M
  | [] => d
  | [_] => d
  | _ :: y :: _ => y

/-- Theorem 2 (Exact Iff Characterization: Pyramid Involution Holds iff a ⊖ (a ⊖ b) = b). -/
theorem sierpinski_involutive_iff_left_involutive {M : Type} (op : M -> M -> M) :
    (∀ v : List M, sierpinskiM op (sierpinskiM op v) = v) ↔
    (∀ a b : M, op a (op a b) = b) := by
  refine ⟨?_, universal_magma_sierpinski_involutive op⟩
  intro h a b
  have h2 : [a, op a (op a b)] = [a, b] := h [a, b]
  exact congrArg (secondOr a) h2

private theorem diffStepM_invariant {M : Type} (op : M -> M -> M) (tau : M -> M)
    (hinv : ∀ a b : M, op (tau a) (tau b) = op a b) :
    ∀ (v : List M), diffStepM op (mapM tau v) = diffStepM op v
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      change op (tau a) (tau b) :: diffStepM op (mapM tau (b :: rest)) =
             op a b :: diffStepM op (b :: rest)
      rw [hinv a b, diffStepM_invariant op tau hinv (b :: rest)]

def applyApex {M : Type} (tau : M -> M) : List M -> List M
  | [] => []
  | a :: rest => tau a :: rest

/-- Theorem 3 (Universal Invariance-to-Apex Localization: Global Invariant Shifts Move Only Apex 0). -/
theorem invariance_localizes_to_apex {M : Type} (op : M -> M -> M) (tau : M -> M)
    (hinv : ∀ a b : M, op (tau a) (tau b) = op a b) :
    ∀ (v : List M), sierpinskiM op (mapM tau v) = applyApex tau (sierpinskiM op v)
  | [] => rfl
  | a :: rest => by
      change sierpinskiM op (tau a :: mapM tau rest) = applyApex tau (sierpinskiM op (a :: rest))
      rw [sierpinskiM_cons op (tau a) (mapM tau rest), sierpinskiM_cons op a rest]
      have hd : diffStepM op (tau a :: mapM tau rest) = diffStepM op (a :: rest) :=
        diffStepM_invariant op tau hinv (a :: rest)
      rw [hd]
      rfl

private theorem diffStepM_hom {M N : Type} (opM : M -> M -> M) (opN : N -> N -> N) (phi : M -> N)
    (hhom : ∀ a b : M, phi (opM a b) = opN (phi a) (phi b)) :
    ∀ (v : List M), mapM phi (diffStepM opM v) = diffStepM opN (mapM phi v)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      change phi (opM a b) :: mapM phi (diffStepM opM (b :: rest)) =
             opN (phi a) (phi b) :: diffStepM opN (mapM phi (b :: rest))
      rw [hhom a b, diffStepM_hom opM opN phi hhom (b :: rest)]

/-- Theorem 4 (Universal Magma Homomorphism / Isometry Equivariance Across All Pyramid Levels). -/
theorem homomorphism_equivariance_sierpinski {M N : Type}
    (opM : M -> M -> M) (opN : N -> N -> N) (phi : M -> N)
    (hhom : ∀ a b : M, phi (opM a b) = opN (phi a) (phi b)) :
    ∀ (n : Nat) (v : List M), lenM v = n ->
      mapM phi (sierpinskiM opM v) = sierpinskiM opN (mapM phi v)
  | 0, [], _ => rfl
  | 0, _ :: _, h => False.elim (Nat.noConfusion h)
  | _ + 1, [], h => False.elim (Nat.noConfusion h)
  | n + 1, a :: rest, h => by
      have hrest : lenM rest = n := Nat.succ.inj h
      rw [sierpinskiM_cons opM a rest]
      change phi a :: mapM phi (sierpinskiM opM (diffStepM opM (a :: rest))) =
             sierpinskiM opN (phi a :: mapM phi rest)
      rw [sierpinskiM_cons opN (phi a) (mapM phi rest)]
      have hlen : lenM (diffStepM opM (a :: rest)) = n := by
        rw [diffStepM_len opM a rest]; exact hrest
      rw [homomorphism_equivariance_sierpinski opM opN phi hhom n _ hlen,
          diffStepM_hom opM opN phi hhom (a :: rest)]
      rfl

def s3Mul (x y : Nat) : Nat :=
  match x with
  | 0 => y
  | 1 => match y with | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | _ + 5 => 3
  | 2 => match y with | 0 => 2 | 1 => 5 | 2 => 0 | 3 => 4 | 4 => 3 | _ + 5 => 1
  | 3 => match y with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ + 5 => 2
  | 4 => match y with | 0 => 4 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 5 | _ + 5 => 0
  | _ + 5 => match y with | 0 => 5 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 0 | _ + 5 => 4

def s3Inv : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 4
  | k + 6 => k + 6

def s3Core (a b : Nat) : Nat :=
  s3Mul a (s3Mul (s3Inv b) a)

def allSix (p : Nat -> Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5

def eqListNat : List Nat -> List Nat -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => Nat.beq x y && eqListNat xs ys

def checkNonAbelianS3Sierpinski : Bool :=
  let nonAbelian := !Nat.beq (s3Mul 1 2) (s3Mul 2 1)
  let leftInvol := allSix (fun a => allSix (fun b => Nat.beq (s3Core a (s3Core a b)) b))
  let leftTransHom := allSix (fun g => allSix (fun a => allSix (fun b =>
    Nat.beq (s3Mul g (s3Core a b)) (s3Core (s3Mul g a) (s3Mul g b)))))
  let seq := [1, 4, 2, 5, 3, 0]
  let involSeq := eqListNat (sierpinskiM s3Core (sierpinskiM s3Core seq)) seq
  nonAbelian && leftInvol && leftTransHom && involSeq

/-- Theorem 5 (Bare-Kernel Certification of Non-Abelian S_3 Loos Core Involution & Equivariance). -/
theorem nonabelian_S3_sierpinski_involution_certified :
    checkNonAbelianS3Sierpinski = true := rfl

end LeftInvolutiveMagmaSierpinski
end PaperLXII
