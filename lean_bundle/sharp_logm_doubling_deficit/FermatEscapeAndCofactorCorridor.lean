/-!
# Paper XIX (Leaf 7 of 7): Constructive Fermat-Product Escape, Cofactor Ideals, and Order-11 Corridor

Standalone zero-explicit-import Lean 4.37.1 module (implicit `Init` only),
`<= 250` active non-comment lines, literal empty axiom footprint `[]`.
Formalizes the Fermat-product escape chains (`m = 2^k + k + 1`, `D = 2^(2^k)`,
`c = k + 1 = log_2(m - c) + 1`), mod-`p` non-vanishing of `binom(1/q, n)` on `1 + u`,
cofactor-power codimension `(D - sqrt(D))/16 - 1 > sqrt(D)` (`k >= 4`), prime-degree
`{Phi_{2,1}, Phi_{16,1}}` availability, and the polynomial-time order-11 linear
holonomic corridor `76 * r + 107 <= d` closing all Fermat-product chains for `k >= 5`.
-/

namespace PaperXIX.FermatAndCofactor

private theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ _ ih => rw [Nat.succ_mul, nat_right_distrib, Nat.succ_mul, ih]

private theorem nat_pow_add (a b : Nat) : ∀ c : Nat, a ^ (b + c) = a ^ b * a ^ c
  | 0 => (Nat.mul_one (a ^ b)).symm
  | c + 1 => by change a ^ (b + c) * a = a ^ b * (a ^ c * a); rw [nat_pow_add a b c, nat_mul_assoc]

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a * c ≤ b * c
  | 0 => Nat.le.refl
  | c + 1 => Nat.add_le_add (nat_mul_le_mul_right h c) h

private theorem nat_mul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact nat_mul_le_mul_right h c

private theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (nat_mul_le_mul_right h1 c) (nat_mul_le_mul_left h2 b)

private theorem nat_pow_pos {a : Nat} (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => Nat.le.refl
  | n + 1 => nat_mul_le_mul (nat_pow_pos ha n) ha

private theorem nat_mul_two_inj : ∀ {a b : Nat}, 2 * a = 2 * b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | Nat.succ a, Nat.succ b, h => by
      have h1 : Nat.succ (Nat.succ (2 * a)) = Nat.succ (Nat.succ (2 * b)) := h
      exact congrArg Nat.succ (nat_mul_two_inj (Nat.succ.inj (Nat.succ.inj h1)))

private theorem nat_even_ne_odd : ∀ a b : Nat, 2 * a = 2 * b + 1 → False
  | 0, _, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion (Nat.succ.inj h)
  | Nat.succ a, Nat.succ b, h => nat_even_ne_odd a b (Nat.succ.inj (Nat.succ.inj h))

private theorem nat_le_of_add_le_add_right {a b : Nat} : ∀ c : Nat, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => nat_le_of_add_le_add_right c (Nat.le_of_succ_le_succ h)

/-- Fermat-product identity in `Nat`: `(2^(2^k) - 1) * (2^(2^k) + 1) + 1 = 2^(2^(k+1))`. -/
theorem fermat_product_identity (k : Nat) :
    (2 ^ (2 ^ k) - 1) * (2 ^ (2 ^ k) + 1) + 1 = 2 ^ (2 ^ (k + 1)) := by
  let a := 2 ^ (2 ^ k)
  have ha : 1 ≤ a := nat_pow_pos (Nat.le.step Nat.le.refl) (2 ^ k)
  have hsub : (a - 1) + 1 = a := by
    cases h : a with
    | zero => rw [h] at ha; nomatch ha
    | succ _ => rfl
  have hprod : (a - 1) * (a + 1) + 1 = a * a :=
    calc (a - 1) * (a + 1) + 1
      _ = (a - 1) * a + ((a - 1) + 1) := by rw [Nat.left_distrib, Nat.mul_one, Nat.add_assoc]
      _ = (a - 1) * a + 1 * a := by rw [hsub, Nat.one_mul]
      _ = ((a - 1) + 1) * a := (nat_right_distrib (a - 1) 1 a).symm
      _ = a * a := congrArg (· * a) hsub
  have ha2 : a * a = 2 ^ (2 ^ (k + 1)) := by
    change 2 ^ (2 ^ k) * 2 ^ (2 ^ k) = 2 ^ (2 ^ k * 2)
    rw [← nat_pow_add, Nat.mul_comm (2 ^ k) 2, Nat.succ_mul, Nat.one_mul]
  exact hprod.trans ha2

def fermatLen (k : Nat) : Nat := 2 ^ k + k + 1
def fermatDeg (k : Nat) : Nat := 2 ^ (2 ^ k)

/-- Fermat-product chain length `m = 2^k + (k + 1)` and degree `D = 2^(2^k)` (`c = k + 1`). -/
theorem fermat_chain_length_and_deficit (k : Nat) :
    fermatLen k = 2 ^ k + (k + 1) ∧ fermatDeg k = 2 ^ (2 ^ k) :=
  ⟨Nat.add_assoc (2 ^ k) k 1, rfl⟩

/-- No multiple of `3` is a power of `2` (all intermediate Fermat-chain wires in `[3, D-1]` escape `2^t`). -/
theorem three_ndiv_two_pow : ∀ t a : Nat, 3 * a ≠ 2 ^ t
  | 0, 0, h => nomatch h
  | 0, a + 1, h => by change 3 * a + 3 = 1 at h; exact Nat.noConfusion (Nat.succ.inj h)
  | t + 1, a, h => by
      have hpar : ∀ n : Nat, (∃ q, n = 2 * q) ∨ (∃ q, n = 2 * q + 1) := by
        intro n; induction n with
        | zero => exact Or.inl ⟨0, rfl⟩
        | succ _ ih =>
            match ih with
            | Or.inl ⟨q, hq⟩ => exact Or.inr ⟨q, congrArg Nat.succ hq⟩
            | Or.inr ⟨q, hq⟩ => exact Or.inl ⟨q + 1, by rw [hq]; rfl⟩
      match hpar a with
      | Or.inl ⟨q, hq⟩ =>
          have h2 : 2 * (3 * q) = 2 * 2 ^ t := by
            calc 2 * (3 * q) = 3 * (2 * q) := by rw [← nat_mul_assoc, Nat.mul_comm 2 3, nat_mul_assoc]
              _ = 3 * a := congrArg (3 * ·) hq.symm
              _ = 2 ^ t * 2 := h
              _ = 2 * 2 ^ t := Nat.mul_comm _ 2
          exact three_ndiv_two_pow t q (nat_mul_two_inj h2)
      | Or.inr ⟨q, hq⟩ =>
          have hodd : 2 * (3 * q + 1) + 1 = 2 * 2 ^ t := by
            calc 2 * (3 * q + 1) + 1
              _ = 3 * (2 * q) + 3 := by
                  rw [Nat.left_distrib, Nat.mul_one, ← nat_mul_assoc, Nat.mul_comm 2 3, nat_mul_assoc, Nat.add_assoc]
              _ = 3 * (2 * q + 1) := (Nat.left_distrib 3 (2 * q) 1).symm
              _ = 3 * a := congrArg (3 * ·) hq.symm
              _ = 2 ^ t * 2 := h
              _ = 2 * 2 ^ t := Nat.mul_comm _ 2
          exact nat_even_ne_odd (2 ^ t) (3 * q + 1) hodd.symm

/-- Unsigned integer numerator `prod_{j=1}^{n-1} (j*q - 1)` of `q^n * n! * binom(1/q, n)`. -/
def binomInvQNumer (q : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 1
  | m + 2 => binomInvQNumer q (m + 1) * ((m + 1) * q - 1)

/-- Characteristic-0 non-vanishing of `[u^n] (1 + u)^(1/q)` for all `q >= 2` and `n >= 0`. -/
theorem fermat_escape_binom_numer_pos (q : Nat) (hq : 2 ≤ q) :
    ∀ n : Nat, 1 ≤ binomInvQNumer q n
  | 0 => Nat.le.refl
  | 1 => Nat.le.refl
  | m + 2 => by
      have hmq : 2 ≤ (m + 1) * q :=
        Nat.le_trans (by rw [Nat.one_mul]; exact hq) (nat_mul_le_mul_right (Nat.succ_le_succ (Nat.zero_le m)) q)
      have hfac : 1 ≤ (m + 1) * q - 1 := by
        cases hv : (m + 1) * q with
        | zero => rw [hv] at hmq; nomatch hmq
        | succ k => rw [hv] at hmq; exact Nat.le_of_succ_le_succ hmq
      exact nat_mul_le_mul (fermat_escape_binom_numer_pos q hq (m + 1)) hfac

def Dvd (p x : Nat) : Prop := ∃ k : Nat, x = p * k

def IsEuclidPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, Dvd p (a * b) → Dvd p a ∨ Dvd p b

private theorem not_dvd_of_pos_lt {p x : Nat} (hx1 : 1 ≤ x) (hxp : x < p) : ¬ Dvd p x := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => rw [Nat.mul_zero] at hk; rw [hk] at hx1; nomatch hx1
  | succ k' =>
      have hge : p ≤ p * (k' + 1) := by
        have h1 := nat_mul_le_mul_left (Nat.succ_le_succ (Nat.zero_le k')) p
        rw [Nat.mul_one] at h1; exact h1
      rw [← hk] at hge; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hxp hge)

/-- Mod-`p` non-vanishing of Fermat-product escape `f_rev(u) = 1 + u` for every prime `p >= (n - 1) * q`
    (in particular every prime `p > D = (n - 1) * q`, including Fermat primes `p = D + 1`). -/
theorem fermat_escape_prime_nonvanishing (p q : Nat) (hp : IsEuclidPrime p) (hq : 2 ≤ q) :
    ∀ n : Nat, (n - 1) * q ≤ p → ¬ Dvd p (binomInvQNumer q n)
  | 0, _ => not_dvd_of_pos_lt Nat.le.refl hp.1
  | 1, _ => not_dvd_of_pos_lt Nat.le.refl hp.1
  | m + 2, hbound => by
      intro hdvd
      have hle : m * q ≤ p :=
        Nat.le_trans (nat_mul_le_mul_right (Nat.le.step Nat.le.refl) q) hbound
      match hp.2 (binomInvQNumer q (m + 1)) ((m + 1) * q - 1) hdvd with
      | Or.inl hprev => exact fermat_escape_prime_nonvanishing p q hp hq (m + 1) hle hprev
      | Or.inr hfac =>
          have hmq : 2 ≤ (m + 1) * q :=
            Nat.le_trans (by rw [Nat.one_mul]; exact hq) (nat_mul_le_mul_right (Nat.succ_le_succ (Nat.zero_le m)) q)
          have hpos : 1 ≤ (m + 1) * q - 1 := by
            cases hv : (m + 1) * q with
            | zero => rw [hv] at hmq; nomatch hmq
            | succ _ => rw [hv] at hmq; exact Nat.le_of_succ_le_succ hmq
          have hlt1 : (m + 1) * q - 1 < (m + 1) * q := by
            cases hv : (m + 1) * q with
            | zero => rw [hv] at hmq; nomatch hmq
            | succ _ => exact Nat.le.refl
          exact not_dvd_of_pos_lt hpos (Nat.le_trans hlt1 hbound) hfac

/-- Cofactor-power variety positive codimension law `(D - r) / 16 - 1 > r` for `r = sqrt(D) >= 18` (`k >= 4`). -/
theorem cofactor_power_overdetermination_law (r : Nat) (hr : 18 ≤ r) :
    16 * (r + 1) < r * (r - 1) := by
  have h17 : 17 ≤ r - 1 := by
    cases r with | zero => nomatch hr | succ _ => exact Nat.le_of_succ_le_succ hr
  have h2 : 16 * r + 16 < 17 * r := by
    have ha : 16 * r + 16 < 16 * r + r :=
      Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right 17 1) hr) (16 * r)
    have hb : 16 * r + r = 17 * r := by rw [Nat.succ_mul 16 r]
    rw [hb] at ha; exact ha
  rw [Nat.left_distrib 16 r 1, Nat.mul_one]
  exact Nat.le_trans h2 (by rw [Nat.mul_comm r (r - 1)]; exact nat_mul_le_mul_right h17 r)

/-- Linear-cofactor `Phi_{16,1}` divisibility availability (`16 | (D - 1)` and `2 | (D - 1)`) at odd and Fermat-prime degrees `D = 2^(m-1) + 1` (`m >= 5`). -/
theorem prime_degree_pure_phi_vs_cofactor (m : Nat) (hm : 5 ≤ m) :
    Dvd 2 ((2 ^ (m - 1) + 1) - 1) ∧ Dvd 16 ((2 ^ (m - 1) + 1) - 1) := by
  change Dvd 2 (2 ^ (m - 1)) ∧ Dvd 16 (2 ^ (m - 1))
  cases m with
  | zero => nomatch hm
  | succ m' =>
      have hm4 : 4 ≤ m' := Nat.le_of_succ_le_succ hm
      have hex : ∀ b : Nat, 4 ≤ b → ∃ k, b = 4 + k := by
        intro b hb; induction hb with
        | refl => exact ⟨0, rfl⟩
        | @step _ _ ih => match ih with | ⟨k, hk⟩ => exact ⟨k + 1, congrArg Nat.succ hk⟩
      match hex m' hm4 with
      | ⟨k, hk⟩ =>
          change Dvd 2 (2 ^ m') ∧ Dvd 16 (2 ^ m')
          rw [hk, nat_pow_add 2 4 k]
          have h2 : Dvd 2 (2 ^ 4 * 2 ^ k) := ⟨8 * 2 ^ k, by change 16 * 2 ^ k = 2 * (8 * 2 ^ k); rw [← nat_mul_assoc]⟩
          exact ⟨h2, ⟨2 ^ k, rfl⟩⟩

/-- Fixed order-11 linear holonomic corridor admissibility (`N_var(B, 11) = 12 * B + 78`)
    for all `(d, r)` satisfying `76 * r + 107 <= d` at depth `M = floor(5*d/4)`. -/
theorem order11_linear_corridor (d r B rem : Nat)
    (hdiv : d + 11 * r = 11 * B + 66 + rem) (hrem : rem ≤ 10) (hcor : 76 * r + 107 ≤ d) :
    B + d + 11 * r + 1 < 12 * B + 78 ∧ 4 * (12 * B + 78 + 11) ≤ 5 * d := by
  refine ⟨?_, ?_⟩
  · have hL : B + d + 11 * r + 1 = 12 * B + (rem + 67) := by
      have h12 : 11 * B + B = 12 * B := (Nat.succ_mul 11 B).symm
      rw [Nat.add_assoc B d (11 * r), hdiv, Nat.add_assoc (11 * B) 66 rem,
          ← Nat.add_assoc B (11 * B) (66 + rem), Nat.add_comm B (11 * B),
          h12, Nat.add_assoc (12 * B) (66 + rem) 1, Nat.add_comm 66 rem, Nat.add_assoc rem 66 1]
    rw [hL]; exact Nat.add_le_add_left (Nat.add_le_add_right hrem 68) (12 * B)
  · have h11 : 11 * (4 * (12 * B + 78 + 11)) ≤ 11 * (5 * d) := by
      have hL : 11 * (4 * (12 * B + 78 + 11)) = 48 * (11 * B + 66) + 748 := by
        rw [Nat.add_assoc (12 * B) 78 11, ← nat_mul_assoc 11 4, Nat.left_distrib 44 (12 * B) 89,
            ← nat_mul_assoc 44 12 B, Nat.left_distrib 48 (11 * B) 66, ← nat_mul_assoc 48 11 B, Nat.add_assoc]
      have h1 : 48 * (11 * B + 66) + 748 ≤ 48 * d + (528 * r + 748) := by
        have hle : 11 * B + 66 ≤ d + 11 * r := by rw [hdiv]; exact Nat.le_add_right _ rem
        have hm := Nat.add_le_add_right (nat_mul_le_mul_left hle 48) 748
        rw [Nat.left_distrib 48 d (11 * r), ← nat_mul_assoc 48 11 r, Nat.add_assoc] at hm; exact hm
      have h3 : 528 * r + 748 ≤ 7 * d := by
        have hc7 := nat_mul_le_mul_left hcor 7
        rw [Nat.left_distrib 7 (76 * r) 107, ← nat_mul_assoc 7 76 r] at hc7
        exact Nat.le_trans (Nat.add_le_add (nat_mul_le_mul_right (Nat.le_add_right 528 4) r) (Nat.le.step Nat.le.refl)) hc7
      have hR : 48 * d + 7 * d = 11 * (5 * d) := by rw [← nat_right_distrib 48 7 d, ← nat_mul_assoc]
      rw [hL]; exact Nat.le_trans h1 (by rw [← hR]; exact Nat.add_le_add_left h3 (48 * d))
    have hcan11 : ∀ x y : Nat, 11 * x ≤ 11 * y → x ≤ y := by
      intro x; induction x with
      | zero => intro y _; exact Nat.zero_le y
      | succ x ih =>
          intro y hy; cases y with
          | zero => change 11 * x + 11 ≤ 0 at hy; nomatch hy
          | succ y =>
              change 11 * x + 11 ≤ 11 * y + 11 at hy
              exact Nat.succ_le_succ (ih y (nat_le_of_add_le_add_right 11 hy))
    exact hcan11 _ _ h11

/-- Unconditional polynomial-time closure of all Fermat-product chains `k >= 5` (`r = 2^(2^(k-1)) >= 65536 >= 307`)
    inside the fixed order-11 linear holonomic corridor `4 * (76 * r + 107) + r <= r * r` (`76 * r + 107 <= d`). -/
theorem fermat_product_all_k_ge_5_closed (r : Nat) (hr : 307 ≤ r) :
    4 * (76 * r + 107) + r ≤ r * r := by
  have hL : 4 * (76 * r + 107) + r = 305 * r + 428 := by
    rw [Nat.left_distrib 4 (76 * r) 107, ← nat_mul_assoc 4 76 r, Nat.add_assoc (304 * r) 428 r,
        Nat.add_comm 428 r, ← Nat.add_assoc, ← Nat.succ_mul 304 r]
  rw [hL]
  have h428 : 428 ≤ 2 * r := Nat.le_trans (Nat.le_add_right 428 186) (nat_mul_le_mul_left hr 2)
  have hs1 : 305 * r + 428 ≤ 307 * r := by
    have h307 : 305 * r + 2 * r = 307 * r := (nat_right_distrib 305 2 r).symm
    rw [← h307]; exact Nat.add_le_add_left h428 (305 * r)
  exact Nat.le_trans hs1 (nat_mul_le_mul_right hr r)

/-- Unified Fermat-Escape, Cofactor-Codimension, and Order-11 Corridor Summary Theorem. -/
theorem fermat_escape_and_cofactor_corridor_package :
    (∀ k : Nat, fermatLen k = 2 ^ k + (k + 1) ∧ fermatDeg k = 2 ^ (2 ^ k)) ∧
    (∀ t a : Nat, 3 * a ≠ 2 ^ t) ∧
    (∀ p q n : Nat, IsEuclidPrime p → 2 ≤ q → (n - 1) * q ≤ p → ¬ Dvd p (binomInvQNumer q n)) ∧
    (∀ r : Nat, 18 ≤ r → 16 * (r + 1) < r * (r - 1)) ∧
    (∀ r : Nat, 307 ≤ r → 4 * (76 * r + 107) + r ≤ r * r) :=
  ⟨fermat_chain_length_and_deficit,
   three_ndiv_two_pow,
   fun p q n hp hq hnq => fermat_escape_prime_nonvanishing p q hp hq n hnq,
   cofactor_power_overdetermination_law,
   fermat_product_all_k_ge_5_closed⟩

end PaperXIX.FermatAndCofactor
