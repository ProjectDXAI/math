/- Scalar recombination at a projected mark. The constant part, the
   normal derivative, and the one surviving top jet are kept separate. -/
namespace Weights

structure Rules (K : Type) where
  zero : K
  add : K → K → K
  mul : K → K → K
  zeroAdd : ∀ a, add zero a = a
  mulZero : ∀ a, mul a zero = zero
  distr : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  interchange : ∀ a b c, mul a (mul b c) = mul b (mul a c)
  shuffle : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)

variable {K : Type} (r : Rules K)

def fold (f : Nat → K) : Nat → K
  | 0 => r.zero
  | m+1 => r.add (fold f m) (f m)

def weighted (m : Nat) (w a : Nat → K) := fold r (fun j => r.mul (w j) (a j)) m

theorem combine (m : Nat) (a b c w : Nat → K) (z g : K) :
    fold r (fun j => r.mul (w j)
      (r.add (a j) (r.add (r.mul z (b j)) (r.mul g (c j))))) m =
    r.add (weighted r m w a)
      (r.add (r.mul z (weighted r m w b)) (r.mul g (weighted r m w c))) := by
  unfold weighted
  induction m with
  | zero =>
    change r.zero = r.add r.zero (r.add (r.mul z r.zero) (r.mul g r.zero))
    rw [r.mulZero, r.mulZero, r.zeroAdd, r.zeroAdd]
  | succ m ih =>
    simp only [fold, ih]
    rw [r.distr (w m), r.distr (w m), r.interchange (w m) z, r.interchange (w m) g,
        r.shuffle, r.shuffle (r.mul z _), r.distr z, r.distr g]

#print axioms combine
end Weights
