/-
Paper XXX — Leaf 3: Tensor Beurling-Selberg x Holt-Vaaler Annulus Telescoping,
Nonnegative Cosine Bandlimited Fiber Kernels, and Right-to-Left Layer-Cake Envelopes.
Zero explicit imports (implicit `Init` only), literal `[]` axioms, <= 240 active LOC.
-/

namespace PaperXXX.TensorCylinderAndCosineFiber

private def nMax (a b : Nat) : Nat :=
  match Nat.decLe a b with
  | isTrue _ => b
  | isFalse _ => a

private theorem nAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nSubAddCancel : ∀ {a b : Nat}, b <= a -> (a - b) + b = a
  | a, 0, _ => Nat.add_zero a
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, ← Nat.add_assoc, nSubAddCancel (Nat.le_of_succ_le_succ h)]

private theorem nAddCancelRight {a b : Nat} : ∀ {c : Nat}, a + c = b + c -> a = b
  | 0, h => h
  | _ + 1, h => nAddCancelRight (Nat.succ.inj h)

private theorem nLeOfAddRight {a b : Nat} : ∀ {c : Nat}, a + c <= b + c -> a <= b
  | 0, h => h
  | _ + 1, h => nLeOfAddRight (Nat.le_of_succ_le_succ h)

private theorem sub_mul_left (a b c : Nat) (hab : b <= a) :
    (a - b) * c + b * c = a * c := by
  rw [← nAddMul, nSubAddCancel hab]

/-- Theorem 1 (2-Step Tensor Cosine x Holt-Vaaler Fourier Support Inclusion):
    If `x1 <= d1a`, `x2 <= d1b`, `xp <= d2`, `d1a + d1b <= d1`, and `d1 + d2 <= lamSq`,
    then `x1 + x2 + xp <= lamSq` (all nonzero dual lattice points lie outside the support). -/
theorem cos_2d_tensor_fourier_inclusion
    (x1 x2 xp d1a d1b d1 d2 lamSq : Nat)
    (h1 : x1 <= d1a) (h2 : x2 <= d1b) (hp : xp <= d2)
    (h12 : d1a + d1b <= d1) (hsum : d1 + d2 <= lamSq) :
    x1 + x2 + xp <= lamSq :=
  Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.add_le_add h1 h2) h12) hp) hsum

/-- Theorem 2 (Holt-Vaaler Annulus Dominance and Exact Zero-Origin Cancellation):
    Given `mMinus <= chiLo <= chiHi <= mPlus` with `m0Plus = m0Minus = 1`,
    the difference `mPlus - mMinus` pointwise dominates `chiHi - chiLo` and vanishes at `0`. -/
theorem hv_annulus_dominance_and_zero_origin
    (chiLo chiHi mMinus mPlus m0Plus m0Minus : Nat)
    (hchi : chiLo <= chiHi) (hlo : mMinus <= chiLo) (hhi : chiHi <= mPlus)
    (h0p : m0Plus = 1) (h0m : m0Minus = 1) :
    mMinus <= mPlus ∧ (chiHi - chiLo) <= (mPlus - mMinus) ∧ (m0Plus - m0Minus = 0) := by
  have hmp : mMinus <= mPlus := Nat.le_trans hlo (Nat.le_trans hchi hhi)
  have hdom : chiHi - chiLo <= mPlus - mMinus := by
    have ha : (chiHi - chiLo) + mMinus <= (chiHi - chiLo) + chiLo :=
      Nat.add_le_add_left hlo (chiHi - chiLo)
    rw [nSubAddCancel hchi] at ha
    have hb := Nat.le_trans ha hhi
    rw [← nSubAddCancel hmp] at hb
    exact nLeOfAddRight hb
  exact ⟨hmp, hdom, by rw [h0p, h0m]⟩

/-- Discrete Layer-Cake sum `sum_{j=0}^{k-1} (g j - g (j+1)) * (Vp (j+1) - Vm0)`. -/
def layerCakeSum (g Vp : Nat -> Nat) (Vm0 : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => layerCakeSum g Vp Vm0 k + (g k - g (k + 1)) * (Vp (k + 1) - Vm0)

/-- Telescoped bin-difference sum `sum_{j=1}^k g j * (Vp (j+1) - Vp j)`. -/
def hvTelescopeBody (g Vp : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => hvTelescopeBody g Vp k + g (k + 1) * (Vp (k + 2) - Vp (k + 1))

/-- Theorem 3 (Exact Holt-Vaaler Annulus Abel-Summation Telescoping Identity):
    For any non-increasing `g` and non-decreasing `Vp` with `Vm0 <= Vp 1`,
    reduces Layer-Cake annulus summation to one inner collar plus exact bin differences. -/
theorem hv_annulus_telescoping_identity (g Vp : Nat -> Nat) (Vm0 : Nat)
    (hg : ∀ j, g (j + 1) <= g j)
    (hV : ∀ j, Vp (j + 1) <= Vp (j + 2))
    (hVm : Vm0 <= Vp 1) :
    ∀ k : Nat,
      layerCakeSum g Vp Vm0 (k + 1) + g (k + 1) * (Vp (k + 1) - Vm0) =
      g 0 * (Vp 1 - Vm0) + hvTelescopeBody g Vp k
  | 0 => by
    change 0 + (g 0 - g 1) * (Vp 1 - Vm0) + g 1 * (Vp 1 - Vm0) = g 0 * (Vp 1 - Vm0) + 0
    rw [Nat.zero_add, Nat.add_zero]
    exact sub_mul_left (g 0) (g 1) (Vp 1 - Vm0) (hg 0)
  | m + 1 => by
    have ih := hv_annulus_telescoping_identity g Vp Vm0 hg hV hVm m
    have hVm_m1 : Vm0 <= Vp (m + 1) := by
      clear ih
      induction m with
      | zero => exact hVm
      | succ t iht => exact Nat.le_trans iht (hV t)
    have hVm_m2 : Vm0 <= Vp (m + 2) := Nat.le_trans hVm_m1 (hV m)
    have hdiff : (Vp (m + 1) - Vm0) + (Vp (m + 2) - Vp (m + 1)) = Vp (m + 2) - Vm0 := by
      apply nAddCancelRight (c := Vm0)
      rw [Nat.add_assoc, Nat.add_comm (Vp (m + 2) - Vp (m + 1)) Vm0, ← Nat.add_assoc,
          nSubAddCancel hVm_m1, Nat.add_comm (Vp (m + 1)) (Vp (m + 2) - Vp (m + 1)),
          nSubAddCancel (hV m), nSubAddCancel hVm_m2]
    change (layerCakeSum g Vp Vm0 (m + 1) + (g (m + 1) - g (m + 2)) * (Vp (m + 2) - Vm0)) +
           g (m + 2) * (Vp (m + 2) - Vm0) =
           g 0 * (Vp 1 - Vm0) + (hvTelescopeBody g Vp m + g (m + 1) * (Vp (m + 2) - Vp (m + 1)))
    rw [Nat.add_assoc (layerCakeSum g Vp Vm0 (m + 1)),
        sub_mul_left (g (m + 1)) (g (m + 2)) (Vp (m + 2) - Vm0) (hg (m + 1)),
        ← hdiff, Nat.mul_add (g (m + 1)),
        ← Nat.add_assoc (layerCakeSum g Vp Vm0 (m + 1)), ih,
        Nat.add_assoc (g 0 * (Vp 1 - Vm0))]

/-- Weighted finite sum over `(weight, value)` pairs. -/
def wSum : List (Nat × Nat) -> Nat
  | [] => 0
  | (w, v) :: rest => w * v + wSum rest

/-- Total weight of a `(weight, value)` list. -/
def weightTotal : List (Nat × Nat) -> Nat
  | [] => 0
  | (w, _) :: rest => w + weightTotal rest

/-- Theorem 4 (Pointwise-Nonnegative Kernel Monotone Nesting):
    Nonnegative kernel convolution (`K_cos >= 0`) preserves pointwise dominance. -/
theorem nonneg_kernel_conv_monotone_nesting :
    ∀ (xs ys : List (Nat × Nat)),
      xs.length = ys.length ->
      (∀ i, (h1 : i < xs.length) -> (h2 : i < ys.length) ->
        (xs.get ⟨i, h1⟩).1 = (ys.get ⟨i, h2⟩).1 ∧
        (xs.get ⟨i, h1⟩).2 <= (ys.get ⟨i, h2⟩).2) ->
      wSum xs <= wSum ys
  | [], [], _, _ => Nat.le_refl 0
  | [], _ :: _, hlen, _ => False.elim (Nat.noConfusion hlen)
  | _ :: _, [], hlen, _ => False.elim (Nat.noConfusion hlen)
  | (w1, a1) :: r1, (w2, a2) :: r2, hlen, hpt => by
    have h0 := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hw : w1 = w2 := h0.1
    have ha : a1 <= a2 := h0.2
    have hrest := nonneg_kernel_conv_monotone_nesting r1 r2 (Nat.succ.inj hlen)
      (fun i h1 h2 => hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    change w1 * a1 + wSum r1 <= w2 * a2 + wSum r2
    rw [hw]
    exact Nat.add_le_add (Nat.mul_le_mul_left w2 ha) hrest

/-- Theorem 5 (Core-Window Convolution Majorization for Nonnegative Kernels):
    If `G <= v_i` across the core window, `weightTotal core * G <= wSum core + tail`. -/
theorem nonneg_kernel_core_majorant (G tail : Nat) :
    ∀ (core : List (Nat × Nat)),
      (∀ i, (h : i < core.length) -> G <= (core.get ⟨i, h⟩).2) ->
      weightTotal core * G <= wSum core + tail
  | [], _ => by
    change 0 * G <= 0 + tail
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | (w, v) :: rest, hcore => by
    have hv := hcore 0 (Nat.zero_lt_succ _)
    have hih := nonneg_kernel_core_majorant G tail rest
      (fun i h => hcore (i + 1) (Nat.succ_lt_succ h))
    change (w + weightTotal rest) * G <= (w * v + wSum rest) + tail
    rw [nAddMul w (weightTotal rest) G, Nat.add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left w hv) hih

/-- Theorem 6 (Exact Discrete Fubini Factorization for Translation-Invariant Kernels):
    Eliminates linear-in-`L` collar accumulation across `L` fiber bins. -/
theorem cos_kernel_fubini_factor (M_K : Nat) :
    ∀ (ws : List Nat),
      wSum (ws.map (fun v => (M_K, v))) = M_K * ws.foldr (· + ·) 0
  | [] => rfl
  | v :: rest => by
    change M_K * v + wSum (rest.map (fun x => (M_K, x))) = M_K * (v + rest.foldr (· + ·) 0)
    rw [cos_kernel_fubini_factor M_K rest, Nat.mul_add]

/-- Theorem 7 (Sparse-Node Holt-Vaaler Dilation Power Scaling Across All Dimensions `d`):
    For `z_k <= R`, `z_k^d <= R^d` for every dimension `d`. -/
theorem hv_sparse_dilation_pow_monotone (zk R : Nat) (h : zk <= R) :
    ∀ d : Nat, zk ^ d <= R ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => Nat.mul_le_mul (hv_sparse_dilation_pow_monotone zk R h d) h

/-- Constructive right-to-left suffix-maximum envelope over `[i .. i + k]`. -/
def rightEnv (f : Nat -> Nat) : Nat -> Nat -> Nat
  | i, 0 => f i
  | i, k + 1 => nMax (f i) (rightEnv f (i + 1) k)

/-- Theorem 8 (Right-Envelope Majorization, Monotonicity, and 2-Step `z`-Budget Identity):
    Certifies `f i <= rightEnv f i k`, `rightEnv f (i+1) k <= rightEnv f i (k+1)`, and
    `0 + 1 + 2 * (q - 2) = q + (q - 3)` for every `q >= 3`. -/
theorem right_envelope_and_gc_z_budget (f : Nat -> Nat) (i k q : Nat) (hq : 3 <= q) :
    f i <= rightEnv f i k ∧
    rightEnv f (i + 1) k <= rightEnv f i (k + 1) ∧
    0 + 1 + 2 * (q - 2) = q + (q - 3) := by
  have hgeL : ∀ a b, a <= nMax a b := fun a b => by
    unfold nMax; cases h : Nat.decLe a b with | isTrue hle => exact hle | isFalse _ => exact Nat.le_refl a
  have hgeR : ∀ a b, b <= nMax a b := fun a b => by
    unfold nMax; cases h : Nat.decLe a b with
    | isTrue _ => exact Nat.le_refl b
    | isFalse hnot => exact Nat.le_of_lt (Nat.lt_of_not_ge hnot)
  refine ⟨?_, hgeR _ _, ?_⟩
  · cases k with | zero => exact Nat.le_refl _ | succ m => exact hgeL _ _
  · have h2 : 2 <= q := Nat.le_trans (Nat.le.step (Nat.le_refl 2)) hq
    have hq3 : (q - 3) + 3 = q := nSubAddCancel hq
    have hq2 : q - 2 = (q - 3) + 1 := by
      apply nAddCancelRight (c := 2)
      rw [nSubAddCancel h2, Nat.add_assoc, hq3]
    rw [Nat.zero_add, hq2, Nat.mul_add, Nat.mul_one, Nat.two_mul (q - 3)]
    generalize q - 3 = a at hq3 ⊢
    rw [← hq3, Nat.add_comm 1, Nat.add_assoc (a + a) 2 1, Nat.add_assoc a a 3, Nat.add_comm a (a + 3)]

end PaperXXX.TensorCylinderAndCosineFiber
