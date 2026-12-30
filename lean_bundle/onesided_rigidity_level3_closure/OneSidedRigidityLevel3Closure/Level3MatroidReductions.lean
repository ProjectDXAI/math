/-
Paper LIII Standalone Leaf 3: Level-3 Matroidal Reductions & Heavy-Flat Switch.

Zero explicit imports (implicit Lean 4.37.1 `Init` prelude only), zero `sorry`,
zero `axiom`, zero `native_decide`, literal `[]` axioms across all exported theorems.
-/

namespace PaperLIII
namespace Level3MatroidReductions

private theorem le_of_add_r : forall {a b k : Nat}, a + k <= b + k -> a <= b
  | _, _, 0, h => h
  | _, _, _ + 1, h => le_of_add_r (Nat.le_of_succ_le_succ h)

private theorem le_of_add_l {k a b : Nat} (h : k + a <= k + b) : a <= b :=
  le_of_add_r (by rw [Nat.add_comm a k, Nat.add_comm b k]; exact h)

private theorem mul_two_add (a b : Nat) : 2 * (a + b) = 2 * a + 2 * b := by
  rw [Nat.two_mul, Nat.two_mul, Nat.two_mul, Nat.add_assoc a b (a + b),
      ← Nat.add_assoc b a b, Nat.add_comm b a, Nat.add_assoc a b b, ← Nat.add_assoc a a (b + b)]

private theorem le_of_two_mul_le {a b : Nat} (h : 2 * a <= 2 * b) : a <= b := by
  cases Nat.lt_trichotomy a b with
  | inl hlt => exact Nat.le_of_lt hlt
  | inr hge =>
      cases hge with
      | inl heq => rw [heq]; exact Nat.le_refl b
      | inr hgt =>
          have hlt : 2 * b < 2 * a := by rw [Nat.two_mul, Nat.two_mul]; exact Nat.add_lt_add hgt hgt
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt h))

private theorem sub_add_eq : forall {a b : Nat}, b <= a -> (a - b) + b = a
  | a, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => by
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, sub_add_eq (Nat.le_of_succ_le_succ h)]

private theorem add_sub_eq : forall (a b : Nat), (a + b) - b = a
  | _, 0 => rfl
  | a, b + 1 => by rw [← Nat.add_assoc, Nat.succ_sub_succ]; exact add_sub_eq a b

-- 1. Branch-3 odd-parity forcing.
def listSum : List Nat -> Nat
  | [] => 0
  | x :: xs => x + listSum xs

def isEven (n : Nat) : Prop := exists t, n = 2 * t

theorem even_list_sum_even :
    forall (cs : List Nat), (forall c, c ∈ cs -> isEven c) -> isEven (listSum cs)
  | [], _ => ⟨0, rfl⟩
  | c :: cs, hall => by
      cases hall c (List.Mem.head cs) with
      | intro t1 ht1 =>
          cases even_list_sum_even cs (fun x hx => hall x (List.Mem.tail c hx)) with
          | intro t2 ht2 =>
              refine ⟨t1 + t2, ?_⟩
              change c + listSum cs = 2 * (t1 + t2)
              rw [ht1, ht2, mul_two_add]

private theorem two_mul_add_one_ne_two_mul : forall (m t : Nat), 2 * m + 1 ≠ 2 * t
  | 0, 0, h => by cases h
  | 0, t + 1, h => by
      rw [Nat.mul_zero, Nat.zero_add, mul_two_add t 1] at h
      have h0 : 0 = 2 * t + 1 := Nat.succ.inj h; cases h0
  | m + 1, 0, h => by rw [mul_two_add m 1, Nat.mul_zero] at h; cases h
  | m + 1, t + 1, h => by
      rw [mul_two_add m 1, mul_two_add t 1] at h
      rw [Nat.add_assoc (2 * m) 2 1, Nat.add_comm 2 1, ← Nat.add_assoc (2 * m) 1 2] at h
      exact two_mul_add_one_ne_two_mul m t (Nat.succ.inj (Nat.succ.inj h))

theorem branch3_complement_odd_forces_unpaired
    (k rB s0 : Nat) (cs : List Nat)
    (hpart : (2 * rB + 1) + s0 = 2 * k)
    (hsum : listSum cs = s0)
    (hall : forall c, c ∈ cs -> isEven c) : False := by
  have hev : isEven s0 := by rw [← hsum]; exact even_list_sum_even cs hall
  cases hev with
  | intro t ht =>
      rw [ht] at hpart
      have h1 : 2 * (rB + t) + 1 = 2 * k := by
        rw [mul_two_add, Nat.add_assoc (2 * rB) 1 (2 * t), Nat.add_comm 1 (2 * t), ← Nat.add_assoc] at *
        exact hpart
      exact two_mul_add_one_ne_two_mul (rB + t) k h1

-- 2. Rank-1 unpaired class-size dichotomy.
def countEq2 : List Nat -> Nat
  | [] => 0
  | x :: xs => (match x with | 0 => 0 | 1 => 0 | 2 => 1 | _ + 3 => 0) + countEq2 xs

def countGe4 : List Nat -> Nat
  | [] => 0
  | x :: xs => (match x with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | _ + 4 => 1) + countGe4 xs

private theorem even_ge2_len_split :
    forall (cs : List Nat), (forall c, c ∈ cs -> 2 <= c /\ isEven c) ->
      countEq2 cs + countGe4 cs = cs.length /\ 2 * cs.length + 2 * countGe4 cs <= listSum cs
  | [], _ => ⟨rfl, Nat.le_refl 0⟩
  | c :: cs, hall => by
      have hc := hall c (List.Mem.head cs)
      have hrest := even_ge2_len_split cs (fun x hx => hall x (List.Mem.tail c hx))
      cases hc.2 with
      | intro t ht =>
          cases t with
          | zero =>
              rw [Nat.mul_zero] at ht
              have h2 := hc.1; rw [ht] at h2; exact False.elim (Nat.not_lt_zero 1 h2)
          | succ t1 =>
              cases t1 with
              | zero =>
                  have hc2 : c = 2 := ht
                  rw [hc2]
                  refine ⟨?_, ?_⟩
                  · change (1 + countEq2 cs) + (0 + countGe4 cs) = cs.length + 1
                    rw [Nat.zero_add, Nat.add_comm 1 (countEq2 cs), Nat.add_assoc,
                        Nat.add_comm 1 (countGe4 cs), ← Nat.add_assoc, hrest.1]
                  · change 2 * (cs.length + 1) + 2 * (0 + countGe4 cs) <= 2 + listSum cs
                    rw [Nat.zero_add, mul_two_add cs.length 1, Nat.add_assoc (2 * cs.length) 2 (2 * countGe4 cs),
                        Nat.add_comm 2 (2 * countGe4 cs), ← Nat.add_assoc, Nat.add_comm (2 * cs.length + 2 * countGe4 cs) 2]
                    exact Nat.add_le_add_left hrest.2 2
              | succ t2 =>
                  have hc4 : c = 2 * t2 + 4 := by
                    rw [ht, mul_two_add (t2 + 1) 1, mul_two_add t2 1, Nat.add_assoc]
                  rw [hc4]
                  refine ⟨?_, ?_⟩
                  · change (0 + countEq2 cs) + (1 + countGe4 cs) = cs.length + 1
                    rw [Nat.zero_add, Nat.add_comm 1 (countGe4 cs), ← Nat.add_assoc, hrest.1]
                  · change 2 * (cs.length + 1) + 2 * (1 + countGe4 cs) <= (2 * t2 + 4) + listSum cs
                    have hl : 2 * (cs.length + 1) + 2 * (1 + countGe4 cs) =
                              4 + (2 * cs.length + 2 * countGe4 cs) := by
                      rw [mul_two_add cs.length 1, mul_two_add 1 (countGe4 cs),
                          Nat.add_assoc (2 * cs.length) 2 (2 + 2 * countGe4 cs),
                          ← Nat.add_assoc 2 2 (2 * countGe4 cs),
                          Nat.add_comm (2 * cs.length) (4 + 2 * countGe4 cs),
                          Nat.add_assoc 4 (2 * countGe4 cs) (2 * cs.length),
                          Nat.add_comm (2 * countGe4 cs) (2 * cs.length)]
                    rw [hl]
                    exact Nat.add_le_add (Nat.le_add_left 4 (2 * t2)) hrest.2

theorem rk_unp_one_class_size_dichotomy
    (k : Nat) (cs : List Nat)
    (hk : 3 <= k) (hmin : k - 1 <= cs.length) (hsum : listSum cs = 2 * k)
    (hall : forall c, c ∈ cs -> 2 <= c /\ isEven c) :
    (cs.length = k - 1 /\ 1 <= countEq2 cs) \/ (cs.length = k /\ countEq2 cs = k) := by
  have hsp := even_ge2_len_split cs hall
  have hlen_plus : cs.length + countGe4 cs <= k :=
    le_of_two_mul_le (by rw [mul_two_add, ← hsum]; exact hsp.2)
  have hlen_le : cs.length <= k := Nat.le_trans (Nat.le_add_right _ _) hlen_plus
  cases Nat.eq_or_lt_of_le hlen_le with
  | inl heq =>
      right
      have hge4_0 : countGe4 cs = 0 := by
        rw [heq] at hlen_plus
        exact Nat.le_antisymm (le_of_add_l (by rw [Nat.add_zero]; exact hlen_plus)) (Nat.zero_le _)
      have h1 := hsp.1; rw [heq, hge4_0, Nat.add_zero] at h1; exact ⟨heq, h1⟩
  | inr hlt =>
      left
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero _ hk)
      | succ k' =>
          have hlen_eq : cs.length = k' := Nat.le_antisymm (Nat.le_of_succ_le_succ hlt) hmin
          have hge4_le1 : countGe4 cs <= 1 := by rw [hlen_eq] at hlen_plus; exact le_of_add_l hlen_plus
          have h2k' : 2 <= k' := Nat.le_of_succ_le_succ hk
          have h1 : countEq2 cs + countGe4 cs = k' := by rw [← hlen_eq]; exact hsp.1
          have hup : 2 <= countEq2 cs + 1 :=
            Nat.le_trans h2k' (by rw [← h1]; exact Nat.add_le_add_left hge4_le1 _)
          exact ⟨hlen_eq, Nat.le_of_succ_le_succ hup⟩

-- 3. Eisenstein quadratic form bound (3 M^2 < p rules out y = +- omega * x mod p).
private theorem sq_lt_sq {a b : Nat} (h : a < b) : a * a < b * b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_right h (Nat.lt_of_le_of_lt (Nat.zero_le a) h))

theorem eisenstein_plus_lt_p (x y M p : Nat)
    (hx : x < M) (hy : y < M) (h3 : 3 * (M * M) < p) :
    x * x + x * y + y * y < p := by
  have hxy : x * y < M * M := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy))
    (Nat.mul_lt_mul_of_pos_right hx (Nat.lt_of_le_of_lt (Nat.zero_le y) hy))
  have hsum := Nat.add_lt_add (Nat.add_lt_add (sq_lt_sq hx) hxy) (sq_lt_sq hy)
  have h3M : M * M + M * M + M * M = 3 * (M * M) := by rw [Nat.succ_mul 2, Nat.two_mul]
  rw [h3M] at hsum; exact Nat.lt_trans hsum h3

private theorem sub_pos_of_lt_nat : forall {a b : Nat}, a < b -> 0 < b - a
  | 0, b, h => h
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ]; exact sub_pos_of_lt_nat (Nat.lt_of_succ_lt_succ h)

private theorem sub_le_self_nat : forall (a b : Nat), a - b <= a
  | a, 0 => Nat.le_refl a
  | 0, b + 1 => by rw [Nat.zero_sub]; exact Nat.le_refl 0
  | a + 1, b + 1 => by rw [Nat.succ_sub_succ]; exact Nat.le_trans (sub_le_self_nat a b) (Nat.le_succ a)

theorem eisenstein_minus_pos_and_lt_p (x y M p : Nat)
    (hxy_le : y <= x) (hx_pos : 0 < x) (hx : x < M) (h3 : 3 * (M * M) < p) :
    0 < x * x + y * y - x * y /\ x * x + y * y - x * y < p := by
  have hdiff_pos : 0 < x * x + y * y - x * y := by
    cases Nat.eq_or_lt_of_le hxy_le with
    | inl heq => rw [heq, add_sub_eq]; exact Nat.mul_pos hx_pos hx_pos
    | inr hlt =>
        have hlt_sum : x * y < x * x + y * y :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hx_pos) (Nat.le_add_right _ _)
        exact sub_pos_of_lt_nat hlt_sum
  have hle_plus : x * x + y * y - x * y <= x * x + x * y + y * y := by
    refine Nat.le_trans (sub_le_self_nat _ _) ?_
    rw [Nat.add_assoc, Nat.add_comm (x * y) (y * y), ← Nat.add_assoc]
    exact Nat.le_add_right _ _
  exact ⟨hdiff_pos, Nat.lt_of_le_of_lt hle_plus (eisenstein_plus_lt_p x y M p hx (Nat.lt_of_le_of_lt hxy_le hx) h3)⟩

-- 4. Edmonds-Sylvester-Gallai Heavy-Flat Slack Inequality & Switch Lemma.
theorem heavy_flat_slack_le_three
    (k c1_ex m extraFlat dep rK : Nat)
    (hrK : rK + dep = 1 + m) (hrK_le : rK <= k - 1) (hk1 : 1 <= k)
    (hpack : (c1_ex + 1) + (3 * m + extraFlat) + 2 * ((k - 1) - rK) <= 2 * k) :
    c1_ex + extraFlat + 2 * dep + m <= 3 := by
  have h2k : 2 * k = 2 * ((k - 1) - rK) + 2 * rK + 2 := by
    have h1 : 2 * k = 2 * (k - 1) + 2 := by
      have hm := congrArg (fun z => 2 * z) (sub_add_eq hk1); rw [mul_two_add] at hm; exact hm.symm
    have h2 : 2 * (k - 1) = 2 * ((k - 1) - rK) + 2 * rK := by
      have hm := congrArg (fun z => 2 * z) (sub_add_eq hrK_le); rw [mul_two_add] at hm; exact hm.symm
    rw [h1, h2]
  have h2rK : 2 * rK + 2 * dep = 2 + 2 * m := by rw [← mul_two_add, hrK, mul_two_add]
  have hadd := Nat.add_le_add_right hpack (2 * dep)
  rw [h2k] at hadd
  have hR : (2 * ((k - 1) - rK) + 2 * rK + 2) + 2 * dep = 2 * ((k - 1) - rK) + (4 + 2 * m) := by
    rw [Nat.add_assoc (2 * ((k - 1) - rK)) (2 * rK) 2, Nat.add_assoc (2 * ((k - 1) - rK)) (2 * rK + 2) (2 * dep),
        Nat.add_assoc (2 * rK) 2 (2 * dep), Nat.add_comm 2 (2 * dep), ← Nat.add_assoc (2 * rK) (2 * dep) 2,
        h2rK, Nat.add_comm 2 (2 * m), Nat.add_assoc (2 * m) 2 2, Nat.add_comm (2 * m) 4]
  have hL : ((c1_ex + 1) + (3 * m + extraFlat) + 2 * ((k - 1) - rK)) + 2 * dep =
            2 * ((k - 1) - rK) + ((c1_ex + extraFlat + 2 * dep + m + 1) + 2 * m) := by
    have h3m : 3 * m = m + 2 * m := by rw [Nat.succ_mul 2, Nat.add_comm]
    rw [h3m]
    have ha : (c1_ex + 1) + ((m + 2 * m) + extraFlat) = (c1_ex + extraFlat + m + 1) + 2 * m := by
      rw [Nat.add_comm (m + 2 * m) extraFlat, ← Nat.add_assoc (c1_ex + 1) extraFlat (m + 2 * m),
          Nat.add_assoc c1_ex 1 extraFlat, Nat.add_comm 1 extraFlat, ← Nat.add_assoc c1_ex extraFlat 1,
          ← Nat.add_assoc (c1_ex + extraFlat + 1) m (2 * m), Nat.add_assoc (c1_ex + extraFlat) 1 m,
          Nat.add_comm 1 m, ← Nat.add_assoc (c1_ex + extraFlat) m 1]
    rw [ha, Nat.add_assoc ((c1_ex + extraFlat + m + 1) + 2 * m) (2 * ((k - 1) - rK)) (2 * dep),
        Nat.add_comm (2 * ((k - 1) - rK)) (2 * dep),
        ← Nat.add_assoc ((c1_ex + extraFlat + m + 1) + 2 * m) (2 * dep) (2 * ((k - 1) - rK)),
        Nat.add_comm (((c1_ex + extraFlat + m + 1) + 2 * m) + 2 * dep) (2 * ((k - 1) - rK))]
    apply congrArg (fun z => 2 * ((k - 1) - rK) + z)
    rw [Nat.add_assoc (c1_ex + extraFlat + m + 1) (2 * m) (2 * dep), Nat.add_comm (2 * m) (2 * dep),
        ← Nat.add_assoc (c1_ex + extraFlat + m + 1) (2 * dep) (2 * m)]
    apply congrArg (fun z => z + 2 * m)
    rw [Nat.add_assoc (c1_ex + extraFlat + m) 1 (2 * dep), Nat.add_comm 1 (2 * dep),
        ← Nat.add_assoc (c1_ex + extraFlat + m) (2 * dep) 1, Nat.add_assoc (c1_ex + extraFlat) m (2 * dep),
        Nat.add_comm m (2 * dep), ← Nat.add_assoc (c1_ex + extraFlat) (2 * dep) m]
  rw [hL, hR] at hadd
  exact Nat.le_of_succ_le_succ (le_of_add_r (le_of_add_l hadd))

theorem heavy_flat_switch_m2_m3 (c1_ex extraFlat dep m : Nat)
    (hslack : c1_ex + extraFlat + 2 * dep + m <= 3) :
    m <= 3 /\
    (m = 2 -> dep = 0 /\ c1_ex + extraFlat <= 1) /\
    (m = 3 -> dep = 0 /\ c1_ex = 0 /\ extraFlat = 0) := by
  refine ⟨Nat.le_trans (Nat.le_add_left _ _) hslack, ?_, ?_⟩
  · intro hm2; rw [hm2] at hslack
    have hle1 : c1_ex + extraFlat + 2 * dep <= 1 := le_of_add_r hslack
    have h2d : 2 * dep <= 1 := Nat.le_trans (Nat.le_add_left _ _) hle1
    have hd0 : dep = 0 := by
      cases dep with
      | zero => rfl
      | succ d' =>
          rw [mul_two_add d' 1] at h2d
          exact False.elim (Nat.not_lt_zero 0 (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_left 2 (2 * d')) h2d)))
    rw [hd0, Nat.mul_zero, Nat.add_zero] at hle1; exact ⟨hd0, hle1⟩
  · intro hm3; rw [hm3] at hslack
    have hle0 : c1_ex + extraFlat + 2 * dep <= 0 := le_of_add_r (by rw [Nat.zero_add]; exact hslack)
    have h2d0 : 2 * dep = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _) hle0) (Nat.zero_le _)
    have hd0 : dep = 0 := by cases dep with | zero => rfl | succ d' => rw [mul_two_add] at h2d0; cases h2d0
    rw [hd0, Nat.mul_zero, Nat.add_zero] at hle0
    have hex0 : extraFlat = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _) hle0) (Nat.zero_le _)
    rw [hex0, Nat.add_zero] at hle0
    exact ⟨hd0, Nat.le_antisymm hle0 (Nat.zero_le _), hex0⟩

end Level3MatroidReductions
end PaperLIII
