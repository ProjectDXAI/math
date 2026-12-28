/-
Paper XXXII, Leaf 3: O(W) Elliptic Divisibility Sequence (EDS) Sliding-Factorial
Barycentric Factorization and Autonomous Somos-4 Elliptic-Net Gauge Identities.
Zero explicit imports (implicit `Init` only), literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXXII.EdsSlidingFactorial

/-- Minimal polymorphic commutative ring (zero imports, literal `[]` axioms). -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R -> R -> R
  neg : R -> R
  mul : R -> R -> R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

section RingOps
variable {R : Type} (C : CRing R)

def sub (x y : R) : R := C.add x (C.neg y)

def rpow (x : R) : Nat -> R
  | 0 => C.one
  | n + 1 => C.mul (rpow x n) x

/-- Finite product `prod_{i=0}^{n-1} f i` over any `CRing R`. -/
def prodFin (f : Nat -> R) : Nat -> R
  | 0 => C.one
  | n + 1 => C.mul (prodFin f n) (f n)

private theorem mul_one (x : R) : C.mul x C.one = x := by rw [C.mul_comm, C.one_mul]
private theorem add_zero (x : R) : C.add x C.zero = x := by rw [C.add_comm, C.zero_add]

private theorem mul_zero (x : R) : C.mul x C.zero = C.zero := by
  have h1 : C.add (C.mul x C.zero) (C.mul x C.zero) = C.mul x C.zero := by
    rw [← C.mul_add, C.zero_add]
  have h2 := congrArg (fun t => C.add t (C.neg (C.mul x C.zero))) h1
  rw [C.add_assoc, C.add_neg, add_zero C] at h2
  exact h2

private theorem neg_eq_of_add_eq_zero {x y : R} (h : C.add x y = C.zero) : C.neg x = y := by
  have h1 := congrArg (fun t => C.add (C.neg x) t) h
  rw [← C.add_assoc, C.add_comm (C.neg x) x, C.add_neg, C.zero_add, add_zero C] at h1
  exact h1.symm

private theorem mul_neg (x y : R) : C.mul x (C.neg y) = C.neg (C.mul x y) := by
  apply (neg_eq_of_add_eq_zero C ?_).symm
  rw [← C.mul_add, C.add_neg, mul_zero C]

private theorem mul_sub (x y z : R) : C.mul x (sub C y z) = sub C (C.mul x y) (C.mul x z) := by
  unfold sub; rw [C.mul_add, mul_neg C]

private theorem rpow_add (x : R) (a : Nat) : ∀ b, rpow C x (a + b) = C.mul (rpow C x a) (rpow C x b)
  | 0 => by rw [Nat.add_zero]; exact (mul_one C _).symm
  | b + 1 => by
    change C.mul (rpow C x (a + b)) x = C.mul (rpow C x a) (C.mul (rpow C x b) x)
    rw [rpow_add x a b, C.mul_assoc]

private theorem prodFin_congr (f g : Nat -> R) :
    ∀ n, (∀ i, i < n -> f i = g i) -> prodFin C f n = prodFin C g n
  | 0, _ => rfl
  | n + 1, h => by
    change C.mul (prodFin C f n) (f n) = C.mul (prodFin C g n) (g n)
    rw [prodFin_congr f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem prodFin_split (f : Nat -> R) (a : Nat) :
    ∀ b, prodFin C f (a + b) = C.mul (prodFin C f a) (prodFin C (fun i => f (a + i)) b)
  | 0 => by rw [Nat.add_zero]; exact (mul_one C _).symm
  | b + 1 => by
    change C.mul (prodFin C f (a + b)) (f (a + b)) =
      C.mul (prodFin C f a) (C.mul (prodFin C (fun i => f (a + i)) b) (f (a + b)))
    rw [prodFin_split f a b, C.mul_assoc]

private theorem prodFin_front (g : Nat -> R) :
    ∀ m, prodFin C g (m + 1) = C.mul (g 0) (prodFin C (fun i => g (i + 1)) m)
  | 0 => by
    change C.mul C.one (g 0) = C.mul (g 0) C.one
    rw [C.one_mul, mul_one C]
  | m + 1 => by
    change C.mul (prodFin C g (m + 1)) (g (m + 1)) =
      C.mul (g 0) (C.mul (prodFin C (fun i => g (i + 1)) m) (g (m + 1)))
    rw [prodFin_front g m, C.mul_assoc]

private theorem nAddRightCancel {a b : Nat} : ∀ c, a + c = b + c -> a = b
  | 0, h => h
  | c + 1, h => nAddRightCancel c (Nat.succ.inj h)
private theorem nAddSubCancel (a : Nat) : ∀ b, (a + b) - b = a
  | 0 => rfl
  | b + 1 => by change (a + b).succ - b.succ = a; rw [Nat.succ_sub_succ]; exact nAddSubCancel a b
private theorem nSubSub (a b : Nat) : ∀ c, (a - b) - c = a - (b + c)
  | 0 => rfl
  | c + 1 => by change ((a - b) - c) - 1 = a - (b + c + 1); rw [nSubSub a b c]; rfl
private theorem nSubAddCancel : ∀ {a b : Nat}, b <= a -> (a - b) + b = a
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    change ((a + 1) - (b + 1) + b).succ = a.succ
    rw [Nat.succ_sub_succ, nSubAddCancel (Nat.le_of_succ_le_succ h)]
private theorem nSubLeSubLeft (c : Nat) : ∀ {a b : Nat}, a <= b -> c - b <= c - a
  | 0, _, _ => Nat.sub_le c _
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    cases c with
    | zero => rw [Nat.zero_sub, Nat.zero_sub]; exact Nat.le_refl 0
    | succ c =>
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact nSubLeSubLeft c (Nat.le_of_succ_le_succ h)

private theorem prodFin_rev (f : Nat -> R) :
    ∀ n, prodFin C (fun i => f (n - 1 - i)) n = prodFin C f n
  | 0 => rfl
  | n + 1 => by
    have h1 : prodFin C (fun i => f (n + 1 - 1 - i)) (n + 1) = prodFin C (fun i => f (n - i)) (n + 1) :=
      prodFin_congr C _ _ (n + 1) (fun i _ => by rw [nAddSubCancel n 1])
    rw [h1, prodFin_front C (fun i => f (n - i)) n, Nat.sub_zero]
    have h2 : prodFin C (fun i => f (n - (i + 1))) n = prodFin C (fun i => f (n - 1 - i)) n :=
      prodFin_congr C _ _ n (fun i _ => by rw [Nat.add_comm i 1, ← nSubSub])
    rw [h2, prodFin_rev f n, C.mul_comm]
    rfl

/-- Even EDS prefix factorial `E(r) = prod_{s=1}^{r} psi(2*s)`. -/
def edsEvenFac (psi : Nat -> R) (r : Nat) : R :=
  prodFin C (fun s => psi (2 * (s + 1))) r

/-- Odd pole index `m_k = 2*W + 1 - 2*k`. -/
def oddIdx (W k : Nat) : Nat := 2 * W + 1 - 2 * k

/-- Theorem 1 (Exact Odd-Index Sum & Difference Identities for Symmetric Poles):
    For `j, k < W`, `m_k + m_j = 2 * (2*W + 1 - k - j)` and when `j < k`,
    `m_j - m_k = 2 * (k - j)`, placing every pairwise abscissa difference onto even EDS indices. -/
theorem eds_odd_index_arithmetic (W k j : Nat) (hk : k < W) (hj : j < W) :
    oddIdx W k + oddIdx W j = 2 * (2 * W + 1 - k - j) ∧
    (j < k -> oddIdx W j - oddIdx W k = 2 * (k - j)) := by
  have hk2 : 2 * k <= 2 * W + 1 := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt hk)) (Nat.le_succ _)
  have hj2 : 2 * j <= 2 * W + 1 := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt hj)) (Nat.le_succ _)
  refine ⟨?_, ?_⟩
  · unfold oddIdx
    have hkj : k + j <= 2 * W + 1 := by
      have h1 : k + j <= W + W := Nat.add_le_add (Nat.le_of_lt hk) (Nat.le_of_lt hj)
      rw [← Nat.two_mul] at h1
      exact Nat.le_trans h1 (Nat.le_succ _)
    have hsum : (2 * W + 1 - 2 * k) + (2 * W + 1 - 2 * j) + 2 * (k + j) = 2 * (2 * W + 1) := by
      rw [Nat.mul_add, Nat.add_assoc (2 * W + 1 - 2 * k),
          ← Nat.add_assoc (2 * W + 1 - 2 * j) (2 * k) (2 * j),
          Nat.add_comm (2 * W + 1 - 2 * j) (2 * k),
          Nat.add_assoc (2 * k) (2 * W + 1 - 2 * j) (2 * j),
          nSubAddCancel hj2,
          ← Nat.add_assoc (2 * W + 1 - 2 * k) (2 * k) (2 * W + 1),
          nSubAddCancel hk2, ← Nat.two_mul (2 * W + 1)]
    have hsub : 2 * (2 * W + 1 - k - j) + 2 * (k + j) = 2 * (2 * W + 1) := by
      rw [← Nat.mul_add, nSubSub, nSubAddCancel hkj]
    exact nAddRightCancel (2 * (k + j)) (Eq.trans hsum hsub.symm)
  · intro hjk
    unfold oddIdx
    have hle : 2 * W + 1 - 2 * k <= 2 * W + 1 - 2 * j :=
      nSubLeSubLeft (2 * W + 1) (Nat.mul_le_mul_left 2 (Nat.le_of_lt hjk))
    have h1 : (2 * W + 1 - 2 * j - (2 * W + 1 - 2 * k)) + (2 * W + 1 - 2 * k) + 2 * j = 2 * W + 1 := by
      rw [nSubAddCancel hle, nSubAddCancel hj2]
    have h2 : 2 * (k - j) + (2 * W + 1 - 2 * k) + 2 * j = 2 * W + 1 := by
      rw [Nat.add_assoc, Nat.add_comm (2 * W + 1 - 2 * k) (2 * j), ← Nat.add_assoc,
          ← Nat.mul_add, nSubAddCancel (Nat.le_of_lt hjk), Nat.add_comm (2 * k),
          nSubAddCancel hk2]
    exact nAddRightCancel (2 * W + 1 - 2 * k) (nAddRightCancel (2 * j) (Eq.trans h1 h2.symm))

/-- Theorem 2 (Exact EDS Sliding-Factorial Sum-Index Product Identity):
    For every `W : Nat` and `k < W`, multiplying `psi(2 * (2*W + 1 - k - j))` over ALL
    `j = 0 .. W - 1` equals `E(2*W + 1 - k) / E(W + 1 - k)` (proved division-free over any `CRing R`). -/
theorem eds_sum_index_factorial_ratio (psi : Nat -> R) (W k : Nat) (hk : k < W) :
    C.mul (edsEvenFac C psi (W + 1 - k))
          (prodFin C (fun j => psi (2 * (2 * W + 1 - k - j))) W) =
    edsEvenFac C psi (2 * W + 1 - k) := by
  unfold edsEvenFac
  have hadd : (W + 1 - k) + W = 2 * W + 1 - k := by
    have hle : k <= W + 1 := Nat.le_trans (Nat.le_of_lt hk) (Nat.le_succ W)
    have h1 : (W + 1 - k) + W + k = 2 * W + 1 := by
      rw [Nat.add_assoc, Nat.add_comm W k, ← Nat.add_assoc, nSubAddCancel hle,
          Nat.add_assoc W 1 W, Nat.add_comm 1 W, ← Nat.add_assoc W W 1, ← Nat.two_mul]
    have h2 : (2 * W + 1 - k) + k = 2 * W + 1 :=
      nSubAddCancel (Nat.le_trans hle (by rw [Nat.two_mul]; exact Nat.add_le_add_right (Nat.le_add_right W W) 1))
    exact nAddRightCancel k (Eq.trans h1 h2.symm)
  rw [← prodFin_rev C (fun j => psi (2 * (2 * W + 1 - k - j))) W]
  have hEq : prodFin C (fun j => psi (2 * (2 * W + 1 - k - (W - 1 - j)))) W =
      prodFin C (fun s => psi (2 * ((W + 1 - k) + s + 1))) W := by
    apply prodFin_congr C _ _ W
    intro j hj
    have hle2 : W - 1 - j <= 2 * W + 1 - k := by
      have ha : W - 1 - j <= W := Nat.le_trans (Nat.sub_le (W - 1) j) (Nat.sub_le W 1)
      have hb : W <= 2 * W + 1 - k := by rw [← hadd]; exact Nat.le_add_left W (W + 1 - k)
      exact Nat.le_trans ha hb
    have h1 : (2 * W + 1 - k - (W - 1 - j)) + (W - 1 - j) = 2 * W + 1 - k := nSubAddCancel hle2
    have h2 : ((W + 1 - k) + j + 1) + (W - 1 - j) = 2 * W + 1 - k := by
      have hw : (j + 1) + (W - 1 - j) = W := by
        rw [nSubSub, Nat.add_comm 1 j, Nat.add_comm (j + 1), nSubAddCancel hj]
      rw [Nat.add_assoc (W + 1 - k) j 1, Nat.add_assoc (W + 1 - k) (j + 1) (W - 1 - j), hw, hadd]
    rw [nAddRightCancel (W - 1 - j) (Eq.trans h1 h2.symm)]
  rw [hEq, ← prodFin_split C (fun s => psi (2 * (s + 1))) (W + 1 - k) W, hadd]

/-- Theorem 3 (Exact EDS Difference-Index Product Identity):
    For `0 <= j < k`, `2*(k - j)` sweeps `E(k)` in reverse, and for `k < j < W`,
    `2*(j - k)` sweeps `E(W - 1 - k)`, yielding exact `O(W)` sliding-factorial denominators. -/
theorem eds_diff_index_factorial_split (psi : Nat -> R) (W k : Nat) :
    prodFin C (fun j => psi (2 * (k - j))) k = edsEvenFac C psi k ∧
    prodFin C (fun d => psi (2 * (d + 1))) (W - 1 - k) = edsEvenFac C psi (W - 1 - k) := by
  refine ⟨?_, rfl⟩
  unfold edsEvenFac
  rw [← prodFin_rev C (fun s => psi (2 * (s + 1))) k]
  apply prodFin_congr C _ _ k
  intro j hj
  have h1 : k - 1 - j + 1 = k - j := by
    rw [nSubSub, Nat.add_comm 1 j]
    have ha : (k - (j + 1)) + 1 + j = k := by
      rw [Nat.add_assoc, Nat.add_comm 1 j, nSubAddCancel hj]
    have hb : (k - j) + j = k := nSubAddCancel (Nat.le_of_lt hj)
    exact nAddRightCancel j (Eq.trans ha hb.symm)
  rw [h1]

/-- Theorem 4 (Autonomous Somos-4 Bilinear Scale Invariance):
    Rescaling any Somos-4 sequence `s_u` by `t_u = lam * mu^u * s_u` preserves the exact
    autonomous Somos-4 recurrence `s_{u+2}*s_{u-2} = c1*s_{u+1}*s_{u-1} - c2*s_u^2` identically
    with invariant curve coefficients `(c1, c2)`. -/
theorem somos4_exponential_gauge_invariance (c1 c2 lam mu s0 s1 s2 s3 s4 : R) (u : Nat)
    (hrec : C.mul s4 s0 = sub C (C.mul (C.mul c1 s3) s1) (C.mul c2 (C.mul s2 s2))) :
    let t := fun (k : Nat) (sv : R) => C.mul (C.mul lam (rpow C mu k)) sv
    C.mul (t (u + 4) s4) (t u s0) =
      sub C (C.mul (C.mul c1 (t (u + 3) s3)) (t (u + 1) s1))
            (C.mul c2 (C.mul (t (u + 2) s2) (t (u + 2) s2))) := by
  dsimp only
  have hpair : ∀ a b x y,
      C.mul (C.mul (C.mul lam (rpow C mu a)) x) (C.mul (C.mul lam (rpow C mu b)) y) =
      C.mul (C.mul (C.mul lam lam) (rpow C mu (a + b))) (C.mul x y) := by
    intro a b x y
    rw [C.mul_assoc (C.mul lam (rpow C mu a)) x,
        ← C.mul_assoc x (C.mul lam (rpow C mu b)) y,
        C.mul_comm x (C.mul lam (rpow C mu b)),
        C.mul_assoc (C.mul lam (rpow C mu b)) x y,
        ← C.mul_assoc (C.mul lam (rpow C mu a)) (C.mul lam (rpow C mu b)) (C.mul x y),
        C.mul_assoc lam (rpow C mu a) (C.mul lam (rpow C mu b)),
        ← C.mul_assoc (rpow C mu a) lam (rpow C mu b),
        C.mul_comm (rpow C mu a) lam,
        C.mul_assoc lam (rpow C mu a) (rpow C mu b),
        ← C.mul_assoc lam lam, ← rpow_add C mu a b]
  have h40 : u + 4 + u = 2 * u + 4 := by
    rw [Nat.add_comm (u + 4) u, ← Nat.add_assoc, ← Nat.two_mul]
  have h31 : u + 3 + (u + 1) = 2 * u + 4 := by
    rw [← Nat.add_assoc, Nat.add_assoc u 3 u, Nat.add_comm 3 u, ← Nat.add_assoc u u 3,
        ← Nat.two_mul, Nat.add_assoc]
  have h22 : u + 2 + (u + 2) = 2 * u + 4 := by
    rw [← Nat.add_assoc, Nat.add_assoc u 2 u, Nat.add_comm 2 u, ← Nat.add_assoc u u 2,
        ← Nat.two_mul, Nat.add_assoc]
  rw [hpair (u + 4) u s4 s0, h40, hrec, mul_sub C,
      C.mul_assoc c1 (C.mul (C.mul lam (rpow C mu (u + 3))) s3),
      hpair (u + 3) (u + 1) s3 s1, h31,
      hpair (u + 2) (u + 2) s2 s2, h22]
  have hL : ∀ G : R, C.mul G (C.mul (C.mul c1 s3) s1) = C.mul c1 (C.mul G (C.mul s3 s1)) := by
    intro G
    rw [C.mul_assoc c1 s3 s1, ← C.mul_assoc G c1 (C.mul s3 s1), C.mul_comm G c1, C.mul_assoc]
  have hR : ∀ G : R, C.mul G (C.mul c2 (C.mul s2 s2)) = C.mul c2 (C.mul G (C.mul s2 s2)) := by
    intro G
    rw [← C.mul_assoc G c2 (C.mul s2 s2), C.mul_comm G c2, C.mul_assoc]
  rw [hL _, hR _]

end RingOps
end PaperXXXII.EdsSlidingFactorial
