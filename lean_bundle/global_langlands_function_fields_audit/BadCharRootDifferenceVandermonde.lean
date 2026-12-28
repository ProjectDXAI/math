/-
  Paper XXXIX (Leaf 5): BadCharRootDifferenceVandermonde.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes the frame-free coadjoint Borel root-projection lemma (`Theorem 40.8`, p. 2273),
  the Vandermonde root-hyperplane vanishing theorem over any commutative ring `R`, and
  exhaustive root-difference coverage certificates across `G_2` (`6 -> 12`), `F_4` (`24 -> 48`),
  and minuscule `E_6` (`27 -> 72`).
-/

namespace PaperXXXIX.BadCharRootDifferenceVandermonde

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | false => exact nomatch h | true => rfl
private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | false => exact nomatch h | true => exact h
private theorem nat_eq_of_beq : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq a b h)

private theorem list_all_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = true → ∀ x ∈ xs, p x = true
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
    unfold List.all at h
    cases hx with
    | head => exact bool_and_left h
    | tail _ ht => exact list_all_mem p as (bool_and_right h) x ht

private theorem list_any_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.any p = true → ∃ x ∈ xs, p x = true
  | [], h => nomatch h
  | a :: as, h => by
    unfold List.any at h
    cases hp : p a with
    | true => exact ⟨a, List.Mem.head as, hp⟩
    | false =>
      rw [hp] at h
      cases list_any_mem p as h with
      | intro x hx => exact ⟨x, List.Mem.tail a hx.1, hx.2⟩

/-- Theorem 1 (`liuxiv:2612.0205` Theorem 40.8, p. 2273).
    Frame-free torus-fixed Borel coadjoint root-projection lemma: if a nonzero coadjoint
    section `(toral, roots)` annihilates some Borel `B_0`, and every nonempty `T`-invariant
    closed subvariety `{B | KillsBorel t 0 B}` contains a `T`-fixed Borel `B_T` (which contains
    `Lie(T)`, forcing `t = 0`), then `roots != 0` in EVERY characteristic `p` regardless of
    whether `p` divides `det(Cartan_G)`. -/
theorem coadjoint_some_borel_nonzero_root_projection
    {ToralDual RootDual BorelFlag : Type}
    (zeroT : ToralDual) (zeroR : RootDual)
    (KillsBorel : ToralDual → RootDual → BorelFlag → Prop)
    (IsTorusFixedBorel : BorelFlag → Prop)
    (hTorusFixedLimit :
      ∀ (t : ToralDual) (B0 : BorelFlag),
        KillsBorel t zeroR B0 → ∃ BT : BorelFlag, IsTorusFixedBorel BT ∧ KillsBorel t zeroR BT)
    (hTorusFixedContainsCartan :
      ∀ (t : ToralDual) (BT : BorelFlag),
        IsTorusFixedBorel BT → KillsBorel t zeroR BT → t = zeroT)
    (toral : ToralDual) (roots : RootDual) (B0 : BorelFlag)
    (hNeZero : (toral, roots) ≠ (zeroT, zeroR))
    (hKillsSomeBorel : KillsBorel toral roots B0) :
    roots ≠ zeroR := by
  intro hRootsZero
  rw [hRootsZero] at hKillsSomeBorel
  cases hTorusFixedLimit toral B0 hKillsSomeBorel with
  | intro BT hBT =>
    have hToralZero : toral = zeroT := hTorusFixedContainsCartan toral BT hBT.1 hBT.2
    apply hNeZero
    rw [hToralZero, hRootsZero]

class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing
def sub {R : Type} [CRing R] (a b : R) : R := add a (neg b)

section Vandermonde
variable {R : Type} [CRing R]
private theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
private theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
private theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1; exact h1
private theorem mul_zero (a : R) : mul a zero = zero :=
  add_left_cancel (a := mul a zero) (by rw [← left_distrib, add_zero, add_zero])
private theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]

def pairDiffSqProd {V : Type} (eval : V → R) (u : V) : List V → R
  | [] => one
  | w :: ws => mul (mul (sub (eval u) (eval w)) (sub (eval u) (eval w))) (pairDiffSqProd eval u ws)

def vandermondeSq {V : Type} (eval : V → R) : List V → R
  | [] => one
  | u :: us => mul (pairDiffSqProd eval u us) (vandermondeSq eval us)

private theorem pairDiffSqProd_zero_of_mem {V : Type} (eval : V → R) (u w : V) :
    ∀ (ws : List V), w ∈ ws → eval u = eval w → pairDiffSqProd eval u ws = zero
  | [], hMem, _ => nomatch hMem
  | head :: tail, hMem, hEq => by
    unfold pairDiffSqProd
    cases hMem with
    | head =>
      unfold sub; rw [hEq, add_neg, zero_mul, zero_mul]
    | tail _ hTail =>
      rw [pairDiffSqProd_zero_of_mem eval u w tail hTail hEq, mul_zero]

/-- Theorem 2 (Universal Vandermonde Root-Hyperplane Vanishing).
    Over any commutative ring `R`, if `orbit = prefix ++ u :: mid ++ w :: suffix` contains
    two weight slots `u, w` with `eval u = eval w` (so the root `mu_u - mu_w` vanishes),
    then `vandermondeSq eval orbit = 0` in `R`. -/
theorem vandermondeSq_eq_zero_of_split {V : Type} (eval : V → R)
    (pref mid suff : List V) (u w : V) (hEq : eval u = eval w) :
    vandermondeSq eval (pref ++ (u :: (mid ++ (w :: suff)))) = zero := by
  induction pref with
  | nil =>
    change vandermondeSq eval (u :: (mid ++ (w :: suff))) = zero
    unfold vandermondeSq
    have hMem : w ∈ mid ++ (w :: suff) := by
      clear hEq; induction mid with
      | nil => exact List.Mem.head suff
      | cons _ ms ih => exact List.Mem.tail _ ih
    rw [pairDiffSqProd_zero_of_mem eval u w (mid ++ (w :: suff)) hMem hEq, zero_mul]
  | cons p ps ih =>
    change vandermondeSq eval (p :: (ps ++ (u :: (mid ++ (w :: suff))))) = zero
    unfold vandermondeSq
    rw [ih, mul_zero]
end Vandermonde
end CRing

/-- Canonical signed integers `(pos, neg)` normalized so at least one coordinate is `0` (`[]` axioms). -/
structure SInt where (pos : Nat) (neg : Nat)
def SInt.norm (c : SInt) : SInt :=
  match Nat.ble c.neg c.pos with | true => ⟨c.pos - c.neg, 0⟩ | false => ⟨0, c.neg - c.pos⟩
def SInt.sub (a b : SInt) : SInt := SInt.norm ⟨a.pos + b.neg, a.neg + b.pos⟩
def SInt.mul (a b : SInt) : SInt := SInt.norm ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩
def SInt.beq (a b : SInt) : Bool := Nat.beq a.pos b.pos && Nat.beq a.neg b.neg
private theorem sint_eq_of_beq (a b : SInt) (h : SInt.beq a b = true) : a = b := by
  unfold SInt.beq at h
  have hp := nat_eq_of_beq _ _ (bool_and_left h)
  have hn := nat_eq_of_beq _ _ (bool_and_right h)
  cases a; cases b; dsimp only at hp hn; rw [hp, hn]

private def p0 : SInt := ⟨0, 0⟩
private def p1 : SInt := ⟨1, 0⟩
private def m1 : SInt := ⟨0, 1⟩
private def p2 : SInt := ⟨2, 0⟩
private def m2 : SInt := ⟨0, 2⟩
private def p3 : SInt := ⟨3, 0⟩
private def m3 : SInt := ⟨0, 3⟩
private def p4 : SInt := ⟨4, 0⟩

structure Vec6 where (x1 x2 x3 x4 x5 u : SInt)
private def eqVec6 (a b : Vec6) : Bool :=
  SInt.beq a.x1 b.x1 && SInt.beq a.x2 b.x2 && SInt.beq a.x3 b.x3 &&
  SInt.beq a.x4 b.x4 && SInt.beq a.x5 b.x5 && SInt.beq a.u b.u
def subVec6 (a b : Vec6) : Vec6 :=
  ⟨SInt.sub a.x1 b.x1, SInt.sub a.x2 b.x2, SInt.sub a.x3 b.x3,
   SInt.sub a.x4 b.x4, SInt.sub a.x5 b.x5, SInt.sub a.u b.u⟩
private theorem vec6_eq_of_bool (a b : Vec6) (h : eqVec6 a b = true) : a = b := by
  unfold eqVec6 at h
  have h5 := bool_and_left h; have eu := sint_eq_of_beq _ _ (bool_and_right h)
  have h4 := bool_and_left h5; have e5 := sint_eq_of_beq _ _ (bool_and_right h5)
  have h3 := bool_and_left h4; have e4 := sint_eq_of_beq _ _ (bool_and_right h4)
  have h2 := bool_and_left h3; have e3 := sint_eq_of_beq _ _ (bool_and_right h3)
  have e1 := sint_eq_of_beq _ _ (bool_and_left h2); have e2 := sint_eq_of_beq _ _ (bool_and_right h2)
  cases a; cases b; dsimp only at e1 e2 e3 e4 e5 eu; rw [e1, e2, e3, e4, e5, eu]

def g2Short6 : List Vec6 :=
  [⟨p1,m1,p0,p0,p0,p0⟩, ⟨m1,p1,p0,p0,p0,p0⟩, ⟨p1,p0,m1,p0,p0,p0⟩,
   ⟨m1,p0,p1,p0,p0,p0⟩, ⟨p0,p1,m1,p0,p0,p0⟩, ⟨p0,m1,p1,p0,p0,p0⟩]
def g2All12 : List Vec6 :=
  g2Short6 ++ [⟨p2,m1,m1,p0,p0,p0⟩, ⟨m2,p1,p1,p0,p0,p0⟩, ⟨m1,p2,m1,p0,p0,p0⟩,
               ⟨p1,m2,p1,p0,p0,p0⟩, ⟨m1,m1,p2,p0,p0,p0⟩, ⟨p1,p1,m2,p0,p0,p0⟩]

def f4Short24 : List Vec6 :=
  let s : List SInt := [m1, p1]
  [⟨m2,p0,p0,p0,p0,p0⟩, ⟨p2,p0,p0,p0,p0,p0⟩, ⟨p0,m2,p0,p0,p0,p0⟩, ⟨p0,p2,p0,p0,p0,p0⟩,
   ⟨p0,p0,m2,p0,p0,p0⟩, ⟨p0,p0,p2,p0,p0,p0⟩, ⟨p0,p0,p0,m2,p0,p0⟩, ⟨p0,p0,p0,p2,p0,p0⟩] ++
  (s.flatMap fun a => s.flatMap fun b => s.flatMap fun c => s.map fun d => Vec6.mk a b c d p0 p0)

def f4All48 : List Vec6 :=
  let s2 : List SInt := [m2, p2]
  f4Short24 ++
  (s2.flatMap fun a => s2.map fun b => Vec6.mk a b p0 p0 p0 p0) ++
  (s2.flatMap fun a => s2.map fun b => Vec6.mk a p0 b p0 p0 p0) ++
  (s2.flatMap fun a => s2.map fun b => Vec6.mk a p0 p0 b p0 p0) ++
  (s2.flatMap fun a => s2.map fun b => Vec6.mk p0 a b p0 p0 p0) ++
  (s2.flatMap fun a => s2.map fun b => Vec6.mk p0 a p0 b p0 p0) ++
  (s2.flatMap fun a => s2.map fun b => Vec6.mk p0 p0 a b p0 p0)

private def prod5Sign (v : Vec6) : SInt :=
  SInt.mul v.x1 (SInt.mul v.x2 (SInt.mul v.x3 (SInt.mul v.x4 v.x5)))

def e6Minuscule27 : List Vec6 :=
  let s : List SInt := [m1, p1]
  let vec10 : List Vec6 :=
    [⟨m2,p0,p0,p0,p0,m2⟩, ⟨p2,p0,p0,p0,p0,m2⟩, ⟨p0,m2,p0,p0,p0,m2⟩, ⟨p0,p2,p0,p0,p0,m2⟩,
     ⟨p0,p0,m2,p0,p0,m2⟩, ⟨p0,p0,p2,p0,p0,m2⟩, ⟨p0,p0,p0,m2,p0,m2⟩, ⟨p0,p0,p0,p2,p0,m2⟩,
     ⟨p0,p0,p0,p0,m2,m2⟩, ⟨p0,p0,p0,p0,p2,m2⟩]
  let spin16 : List Vec6 :=
    (s.flatMap fun s1 => s.flatMap fun s2 => s.flatMap fun s3 =>
     s.flatMap fun s4 => s.map fun s5 => Vec6.mk s1 s2 s3 s4 s5 p1).filter
      (fun v => SInt.beq (prod5Sign v) p1)
  (⟨p0,p0,p0,p0,p0,p4⟩ :: vec10) ++ spin16

def e6All72 : List Vec6 :=
  let s2 : List SInt := [m2, p2]
  let s : List SInt := [m1, p1]
  let d5 : List Vec6 :=
    (s2.flatMap fun a => s2.map fun b => Vec6.mk a b p0 p0 p0 p0) ++
    (s2.flatMap fun a => s2.map fun b => Vec6.mk a p0 b p0 p0 p0) ++
    (s2.flatMap fun a => s2.map fun b => Vec6.mk a p0 p0 b p0 p0) ++
    (s2.flatMap fun a => s2.map fun b => Vec6.mk a p0 p0 p0 b p0) ++
    (s2.flatMap fun a => s2.map fun b => Vec6.mk p0 a b p0 p0 p0) ++
    (s2.flatMap fun a => s2.map fun b => Vec6.mk p0 a p0 b p0 p0) ++
    (s2.flatMap fun a => s2.map fun b => Vec6.mk p0 a p0 p0 b p0) ++
    (s2.flatMap fun a => s2.map fun b => Vec6.mk p0 p0 a b p0 p0) ++
    (s2.flatMap fun a => s2.map fun b => Vec6.mk p0 p0 a p0 b p0) ++
    (s2.flatMap fun a => s2.map fun b => Vec6.mk p0 p0 p0 a b p0)
  let spPos : List Vec6 :=
    (s.flatMap fun s1 => s.flatMap fun s2 => s.flatMap fun s3 =>
     s.flatMap fun s4 => s.map fun s5 => Vec6.mk s1 s2 s3 s4 s5 p3).filter
      (fun v => SInt.beq (prod5Sign v) m1)
  let spNeg : List Vec6 :=
    (s.flatMap fun s1 => s.flatMap fun s2 => s.flatMap fun s3 =>
     s.flatMap fun s4 => s.map fun s5 => Vec6.mk s1 s2 s3 s4 s5 m3).filter
      (fun v => SInt.beq (prod5Sign v) p1)
  d5 ++ spPos ++ spNeg

private def coversByDiff (weights roots : List Vec6) : Bool :=
  roots.all (fun r => weights.any (fun a => weights.any (fun b => eqVec6 (subVec6 a b) r)))

private theorem coversByDiff_sound (weights roots : List Vec6)
    (h : coversByDiff weights roots = true) :
    ∀ r ∈ roots, ∃ a ∈ weights, ∃ b ∈ weights, subVec6 a b = r := by
  intro r hr
  have h1 := list_all_mem _ roots h r hr
  cases list_any_mem _ weights h1 with
  | intro a ha =>
    cases list_any_mem _ weights ha.2 with
    | intro b hb =>
      exact ⟨a, ha.1, b, hb.1, vec6_eq_of_bool _ _ hb.2⟩

/-- Theorem 3 (Exhaustive Root-Difference Coverage for `G_2`, `F_4`, and Minuscule `E_6`).
    Every one of the `12` roots of `G_2` is a difference of two of the `6` short roots,
    every one of the `48` short and long roots of `F_4` is a difference of two of the `24`
    short roots in `V_{26}(omega_4)`, and every one of the `72` roots of `E_6` is a difference
    of two of the `27` minuscule weights in `V_{27}(omega_1)`. -/
theorem exceptional_root_difference_vandermonde_coverage :
    g2Short6.length = 6 ∧ g2All12.length = 12 ∧
    (∀ r ∈ g2All12, ∃ a ∈ g2Short6, ∃ b ∈ g2Short6, subVec6 a b = r) ∧
    f4Short24.length = 24 ∧ f4All48.length = 48 ∧
    (∀ r ∈ f4All48, ∃ a ∈ f4Short24, ∃ b ∈ f4Short24, subVec6 a b = r) ∧
    e6Minuscule27.length = 27 ∧ e6All72.length = 72 ∧
    (∀ r ∈ e6All72, ∃ a ∈ e6Minuscule27, ∃ b ∈ e6Minuscule27, subVec6 a b = r) :=
  ⟨rfl, rfl, coversByDiff_sound g2Short6 g2All12 rfl,
   rfl, rfl, coversByDiff_sound f4Short24 f4All48 rfl,
   rfl, rfl, coversByDiff_sound e6Minuscule27 e6All72 rfl⟩

end PaperXXXIX.BadCharRootDifferenceVandermonde
