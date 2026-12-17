/- An eight by eight example for validating pair reports.
   Each entry belongs to precisely one of the two candidate matrices. -/
namespace ToeplitzFrontier74

def marginSide : Nat → Bool
  | 0 => true
  | 3 => true
  | 5 => true
  | 6 => true
  | _ => false

def marginCell (flip : Bool) (i j : Nat) : Bool :=
  (marginSide i == marginSide j) != flip

def marginWeight (d i : Nat) : Nat :=
  match d with
  | 0 => 1
  | 1 => i
  | 2 => i * i
  | _ => i * i * i

def contribution74 (f : Nat → Bool) (d j : Nat) : Nat :=
  if f j then marginWeight d j else 0

def momentEight (f : Nat → Bool) (d : Nat) : Nat :=
  let w := contribution74 f d
  w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7

def marginTriple (f : Nat → Bool) : Nat × Nat × Nat :=
  (momentEight f 0, momentEight f 1, momentEight f 2)

theorem margin_cell_complement (i j : Nat) :
    marginCell false i j ≠ marginCell true i j := by
  unfold marginCell
  cases marginSide i <;> cases marginSide j <;> intro h <;> cases h

theorem margin_cell_symmetry (b : Bool) (i j : Nat) :
    marginCell b i j = marginCell b j i := by
  unfold marginCell
  cases marginSide i <;> cases marginSide j <;> rfl

theorem common_row_moments (b : Bool) (i : Nat) :
    marginTriple (marginCell b i) = (4,14,70) := by
  change marginTriple (fun j => (marginSide i == marginSide j) != b) = _
  cases b <;> cases marginSide i <;> rfl

theorem common_column_moments (b : Bool) (j : Nat) :
    marginTriple (fun i => marginCell b i j) = (4,14,70) := by
  change marginTriple (fun i => (marginSide i == marginSide j) != b) = _
  cases b <;> cases marginSide j <;> rfl

theorem row_pair_indistinguishable (i : Nat) :
    marginTriple (marginCell false i) = marginTriple (marginCell true i) :=
  (common_row_moments false i).trans (common_row_moments true i).symm

theorem column_pair_indistinguishable (j : Nat) :
    marginTriple (fun i => marginCell false i j) = marginTriple (fun i => marginCell true i j) :=
  (common_column_moments false j).trans (common_column_moments true j).symm

theorem margin_cubic_separates (i : Nat) :
    momentEight (marginCell false i) 3 ≠ momentEight (marginCell true i) 3 := by
  change momentEight (fun j => (marginSide i == marginSide j) != false) 3 ≠
         momentEight (fun j => (marginSide i == marginSide j) != true) 3
  cases marginSide i <;> decide

theorem both_margins_insufficient :
    (∀ i, marginTriple (marginCell false i) = marginTriple (marginCell true i)) ∧
    (∀ j, marginTriple (fun i => marginCell false i j) = marginTriple (fun i => marginCell true i j)) ∧
    (∀ i j, marginCell false i j ≠ marginCell true i j) :=
  ⟨row_pair_indistinguishable,column_pair_indistinguishable,margin_cell_complement⟩

end ToeplitzFrontier74
#print axioms ToeplitzFrontier74.marginSide
#print axioms ToeplitzFrontier74.marginCell
#print axioms ToeplitzFrontier74.marginWeight
#print axioms ToeplitzFrontier74.contribution74
#print axioms ToeplitzFrontier74.momentEight
#print axioms ToeplitzFrontier74.marginTriple
#print axioms ToeplitzFrontier74.margin_cell_complement
#print axioms ToeplitzFrontier74.margin_cell_symmetry
#print axioms ToeplitzFrontier74.common_row_moments
#print axioms ToeplitzFrontier74.common_column_moments
#print axioms ToeplitzFrontier74.row_pair_indistinguishable
#print axioms ToeplitzFrontier74.column_pair_indistinguishable
#print axioms ToeplitzFrontier74.margin_cubic_separates
#print axioms ToeplitzFrontier74.both_margins_insufficient
