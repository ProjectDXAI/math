/-
Paper XXXIV — Leaf 3: Rank-3 Appell-Lerch Twisted BVP Outer-Product Collapse,
Kronecker-Szego Rank-2 Kernel, Purely-Odd Affine Elliptic Gauss Sums, and
Cubic Green Delta_3 Anomalous Linear-DLog Kernel.
Zero explicit imports, literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXXIV.AppellLerchRankThreeAndGaussSum

structure CR (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section Helpers
variable {R : Type} {C : CR R}

def sub (C : CR R) (a b : R) : R := C.add a (C.neg b)

private theorem add_zero (a : R) : C.add a C.zero = a := by rw [C.add_comm, C.zero_add]
private theorem add_right_neg (a : R) : C.add a (C.neg a) = C.zero := by rw [C.add_comm, C.add_left_neg]
private theorem add_left_comm (a b c : R) : C.add a (C.add b c) = C.add b (C.add a c) := by
  rw [← C.add_assoc, C.add_comm a b, C.add_assoc]
private theorem add_swap_mid (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc a b, add_left_comm b c d, ← C.add_assoc a c]
private theorem right_distrib (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
private theorem mul_one (a : R) : C.mul a C.one = a := by rw [C.mul_comm, C.one_mul]
private theorem mul_zero (a : R) : C.mul a C.zero = C.zero := by
  have h1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.mul a C.zero := by
    rw [← C.left_distrib, C.zero_add]
  have h2 := congrArg (C.add (C.neg (C.mul a C.zero))) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add] at h2; exact h2
private theorem mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have h1 : C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero := by
    rw [← C.left_distrib, add_right_neg, mul_zero]
  have h2 := congrArg (C.add (C.neg (C.mul a b))) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero] at h2; exact h2
private theorem neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, mul_neg, C.mul_comm]
private theorem neg_add (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h1 : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    rw [add_swap_mid, add_right_neg, add_right_neg, C.zero_add]
  have h2 := congrArg (C.add (C.neg (C.add a b))) h1
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, add_zero] at h2; exact h2.symm
private theorem neg_neg (a : R) : C.neg (C.neg a) = a := by
  have h : C.add (C.neg a) (C.neg (C.neg a)) = C.add (C.neg a) a := by rw [add_right_neg, C.add_left_neg]
  have h2 := congrArg (C.add a) h
  rw [← C.add_assoc, ← C.add_assoc, add_right_neg, C.zero_add, C.zero_add] at h2; exact h2
private theorem neg_zero : C.neg C.zero = C.zero := by
  have h := C.zero_add (C.neg C.zero); rw [add_right_neg] at h; exact h.symm
end Helpers

section Theorems
variable {R : Type} (C : CR R)

/-- Theorem 1 (Exact Rank-2 Cleared Kronecker-Szego Kernel Factorization):
    Whenever `T, W = A - T, -A` are collinear (`y_W - lam_TW*x_W = -y_A - lam_TW*x_A`)
    and `(x_P - x_W)*lam_PW = y_P - y_W`, clearing `c_T(P, A) = lam_TW - lam_PW` by `(x_P - x_W)`
    collapses identically into two pure outer products:
      `(x_P - x_W) * (lam_TW - lam_PW) = (x_P - x_A) * lam_TW - (y_P + y_A)`. -/
theorem kronecker_szego_rank2_factorization (xP yP xA yA xW yW lam_TW lam_PW : R)
    (hcol : sub C yW (C.mul lam_TW xW) = sub C (C.neg yA) (C.mul lam_TW xA))
    (hPW : C.mul (sub C xP xW) lam_PW = sub C yP yW) :
    C.mul (sub C xP xW) (sub C lam_TW lam_PW) =
    sub C (C.mul (sub C xP xA) lam_TW) (C.add yP yA) := by
  unfold sub at *
  rw [C.left_distrib, mul_neg, hPW, neg_add, neg_neg, right_distrib, neg_mul,
      C.add_assoc (C.mul xP lam_TW), C.add_comm (C.neg (C.mul xW lam_TW)),
      C.add_assoc (C.neg yP), C.add_comm yW (C.neg (C.mul xW lam_TW)),
      C.mul_comm xW lam_TW, C.add_comm (C.neg (C.mul lam_TW xW)) yW, hcol,
      C.mul_comm lam_TW xA, right_distrib, neg_mul, neg_add, C.add_assoc (C.mul xP lam_TW)]
  apply congrArg (C.add (C.mul xP lam_TW))
  rw [C.add_comm (C.neg yA) (C.neg (C.mul xA lam_TW)),
      add_left_comm (C.neg yP) (C.neg (C.mul xA lam_TW))]

/-- Theorem 2 (Exact Rank-3 Appell-Lerch Twisted BVP Outer-Product Collapse):
    For any spectral multiplier `alpha_T`, clearing `alpha_T * c_T(P, A) - 1` by `(x_P - x_W)`
    factors identically into THREE rank-1 outer products in `(P, T)`:
      `(x_P - x_A)*(alpha_T*lam_TW - 1) - (y_P + y_A)*alpha_T + (x_W - x_A)`. -/
theorem appell_lerch_twisted_bvp_rank3_collapse (xP yP xA yA xW yW lam_TW lam_PW alpha_T : R)
    (hcol : sub C yW (C.mul lam_TW xW) = sub C (C.neg yA) (C.mul lam_TW xA))
    (hPW : C.mul (sub C xP xW) lam_PW = sub C yP yW) :
    C.mul (sub C xP xW) (sub C (C.mul alpha_T (sub C lam_TW lam_PW)) C.one) =
    C.add (sub C (C.mul (sub C xP xA) (sub C (C.mul alpha_T lam_TW) C.one))
                 (C.mul (C.add yP yA) alpha_T))
          (sub C xW xA) := by
  have hk2 := kronecker_szego_rank2_factorization C xP yP xA yA xW yW lam_TW lam_PW hcol hPW
  have h1 : C.mul (sub C xP xW) (C.mul alpha_T (sub C lam_TW lam_PW)) =
            C.mul alpha_T (sub C (C.mul (sub C xP xA) lam_TW) (C.add yP yA)) := by
    rw [← C.mul_assoc, C.mul_comm (sub C xP xW) alpha_T, C.mul_assoc, hk2]
  have hsplit : C.neg (sub C xP xW) = C.add (C.neg (sub C xP xA)) (sub C xW xA) := by
    unfold sub
    rw [neg_add, neg_neg, neg_add, neg_neg, C.add_assoc (C.neg xP),
        C.add_comm xA (C.add xW (C.neg xA)), C.add_assoc xW (C.neg xA) xA, C.add_left_neg, add_zero]
  unfold sub at *
  rw [C.left_distrib, mul_neg, mul_one, h1, C.left_distrib alpha_T, mul_neg,
      ← C.mul_assoc alpha_T, C.mul_comm alpha_T (C.add xP (C.neg xA)), C.mul_assoc,
      C.mul_comm alpha_T (C.add yP yA), hsplit,
      C.left_distrib (C.add xP (C.neg xA)), mul_neg, mul_one,
      C.add_assoc (C.mul (C.add xP (C.neg xA)) (C.mul alpha_T lam_TW)),
      ← C.add_assoc (C.neg (C.mul (C.add yP yA) alpha_T)),
      C.add_comm (C.neg (C.mul (C.add yP yA) alpha_T)) (C.neg (C.add xP (C.neg xA))),
      C.add_assoc (C.neg (C.add xP (C.neg xA))), ← C.add_assoc, ← C.add_assoc]

/-- Finite Appell-Lerch twisted sum `M_{L, mu}(j) = sum_{k=0}^{L-1} mu^k * f(j + k)`. -/
def twistedSum (mu : R) (f : Nat → R) (j : Nat) : Nat → R
  | 0 => C.zero
  | L + 1 => C.add (f j) (C.mul mu (twistedSum mu f (j + 1) L))

/-- Ring power `a^k`. -/
def rpow (a : R) : Nat → R
  | 0 => C.one
  | k + 1 => C.mul a (rpow a k)

/-- Theorem 3 (Exact Inductive 1-Step Appell-Lerch Twisted BVP Telescoping):
    `mu * M_{L, mu}(j + 1) - M_{L, mu}(j) = mu^L * f(j + L) - f(j)`. -/
theorem appell_lerch_twisted_bvp_telescoping (mu : R) (f : Nat → R) (L : Nat) :
    ∀ j : Nat,
    sub C (C.mul mu (twistedSum C mu f (j + 1) L)) (twistedSum C mu f j L) =
    sub C (C.mul (rpow C mu L) (f (j + L))) (f j) := by
  induction L with
  | zero =>
    intro j; unfold twistedSum rpow sub
    rw [mul_zero, C.one_mul, C.zero_add, neg_zero, Nat.add_zero, add_right_neg]
  | succ k ih =>
    intro j
    have hstep := ih (j + 1)
    change sub C (C.mul mu (C.add (f (j + 1)) (C.mul mu (twistedSum C mu f (j + 2) k))))
                 (C.add (f j) (C.mul mu (twistedSum C mu f (j + 1) k))) =
           sub C (C.mul (C.mul mu (rpow C mu k)) (f (j + (k + 1)))) (f j)
    unfold sub at *
    have hmid : C.add (C.mul mu (C.mul mu (twistedSum C mu f (j + 2) k)))
                      (C.neg (C.mul mu (twistedSum C mu f (j + 1) k))) =
                C.add (C.mul (C.mul mu (rpow C mu k)) (f (j + (k + 1))))
                      (C.neg (C.mul mu (f (j + 1)))) := by
      rw [← mul_neg, ← C.left_distrib mu, hstep, C.left_distrib mu, mul_neg,
          C.mul_assoc mu (rpow C mu k),
          show j + 1 + k = j + (k + 1) by rw [Nat.add_assoc, Nat.add_comm 1 k]]
    rw [C.left_distrib, neg_add, add_swap_mid, C.add_comm (C.mul mu (f (j + 1))) (C.neg (f j)),
        C.add_assoc (C.neg (f j)), hmid, add_left_comm (C.mul mu (f (j + 1))),
        add_right_neg, add_zero, C.add_comm (C.neg (f j))]

/-- Signed sum over a finite list of antipodal pairs `(v_plus, v_minus)`. -/
def pairSum : List (R × R) → R
  | [] => C.zero
  | (a, b) :: xs => C.add (C.add a b) (pairSum xs)

/-- Theorem 4 (Purely-Odd Affine Elliptic Gauss Sum Cancellation):
    Whenever every antipodal pair satisfies `Theta_{-T}(-P) = -Theta_T(P)`,
    summing over paired affine orbits gives `C_aff(-T) = -C_aff(T)`. -/
theorem affine_gauss_sum_purely_odd :
    ∀ (ps neg_ps : List (R × R)),
    (∀ p np, (p, np) ∈ List.zip ps neg_ps → np.1 = C.neg p.2 ∧ np.2 = C.neg p.1) →
    ps.length = neg_ps.length →
    pairSum C neg_ps = C.neg (pairSum C ps) := by
  intro ps
  induction ps with
  | nil =>
    intro neg_ps _ hlen
    cases neg_ps with
    | nil => unfold pairSum; exact (neg_zero (C := C)).symm
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | cons p ps' ih =>
    intro neg_ps hrel hlen
    cases neg_ps with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons np neg_ps' =>
      have hhead := hrel p np (List.Mem.head _)
      have htail : ∀ q nq, (q, nq) ∈ List.zip ps' neg_ps' → nq.1 = C.neg q.2 ∧ nq.2 = C.neg q.1 :=
        fun q nq hm => hrel q nq (List.Mem.tail _ hm)
      have ih_res := ih neg_ps' htail (Nat.succ.inj hlen)
      unfold pairSum
      rw [hhead.1, hhead.2, ih_res, neg_add, neg_add, C.add_comm (C.neg p.2) (C.neg p.1)]

/-- Theorem 5 (Cubic Difference Operator `Delta_3` Anomalous Linear-DLog Kernel):
    When `1 + w + w^2 = 0`, `Delta_3` annihilates every affine-linear function `f(k) = c*k + d`. -/
theorem delta3_annihilates_linear_dlog (c d k w : R)
    (hw : C.add (C.add C.one w) (C.mul w w) = C.zero) :
    let f := fun t => C.add (C.mul c t) d
    C.add (C.add (f (C.add k C.one)) (f (C.add k w))) (f (C.add k (C.mul w w))) =
    C.add (C.add (f (sub C k C.one)) (f (sub C k w))) (f (sub C k (C.mul w w))) := by
  intro f
  have hsum3 : ∀ u1 u2 u3 : R,
      C.add (C.add (f (C.add k u1)) (f (C.add k u2))) (f (C.add k u3)) =
      C.add (C.add (C.add (f k) (f k)) (f k)) (C.mul c (C.add (C.add u1 u2) u3)) := by
    intro u1 u2 u3; dsimp only [f]
    let K := C.add (C.mul c k) d
    have hrw : ∀ u : R, C.add (C.mul c (C.add k u)) d = C.add K (C.mul c u) := by
      intro u; dsimp only [K]; rw [C.left_distrib, C.add_assoc, C.add_comm (C.mul c u) d, ← C.add_assoc]
    rw [hrw u1, hrw u2, hrw u3, C.left_distrib c, C.left_distrib c]
    change C.add (C.add (C.add K (C.mul c u1)) (C.add K (C.mul c u2))) (C.add K (C.mul c u3)) =
           C.add (C.add (C.add K K) K) (C.add (C.add (C.mul c u1) (C.mul c u2)) (C.mul c u3))
    rw [add_swap_mid K (C.mul c u1) K (C.mul c u2),
        add_swap_mid (C.add K K) (C.add (C.mul c u1) (C.mul c u2)) K (C.mul c u3)]
  have hnegw : C.add (C.add (C.neg C.one) (C.neg w)) (C.neg (C.mul w w)) = C.zero := by
    rw [← neg_add, ← neg_add, hw, neg_zero]
  unfold sub
  rw [hsum3 C.one w (C.mul w w), hsum3 (C.neg C.one) (C.neg w) (C.neg (C.mul w w)), hw, hnegw]

end Theorems

end PaperXXXIV.AppellLerchRankThreeAndGaussSum
