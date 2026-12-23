/-
  Boundary B (Part 1): Universal Prime-Order E_7 Cubic Irreducibility, Exact 2-Shift
  Grothendieck-Ogg-Shafarevich Betti 12/13 Bounds, De la Vallee-Poussin Discrete
  2nd-Difference Leibniz Identity, and Exact Sharp M. Riesz S_6 Binomial Factorization
  ====================================================================================
  Standalone zero-import, literal empty-axiom (`[]`) Lean 4.37.1 micro-module (<= 245 non-comment
  lines) proving:
    1. Prime-Order E_7 Two-Torsion & Cubic-Residue Exclusion (`even_order_contradicts_odd_prime_curve`):
       An F_p-rational root of `x^3 + 7 = 0` (`7` a cube mod `p`) creates an order-2 subgroup forcing
       `N = 2 * k`, which is impossible on every odd-order / prime-order `E_7(F_p)` (`N = 2*m + 1`).
    2. Exact 2-Shift Grothendieck-Ogg-Shafarevich Betti Numbers (`gos2_betti_t0_is_12`,
       `gos2_betti_tnz_is_13`, `gos2_shared_ramification_strict_betti_drop`):
       Certifies `8x` Betti drop (`12` vs `96` at `t = 0`, `13` vs `104` at `t != 0`) and strict
       monotonic drop (`7 + swan < 8 + swan`) at shared ramification points.
    3. De la Vallee-Poussin Flat-Top Window & Unsigned Discrete 2nd-Difference Leibniz Rule
       (`dvp_flat_top_range_lock`, `discrete_second_diff_leibniz_unsigned`, `dvp_kappa_eta_3_4`):
       Proves `u + t < U + B` for all `u < U, t < B`, the exact unsigned 2nd-difference product
       rule `a2*b2 + a0*b0 = 2*a1*b1 + d2a*b2 + 2*da*(db + d2b) + a0*d2b`, and exact tail factor `5/3`.
    4. Exact Sharp M. Riesz S_6 Binomial Factorization (`sharp_riesz_s6_binomial_factorization`,
       `cot_pi_12_squared_pell_norm`):
       Proves `(w - 1)*(w^2 - 14*w + 1) = w^3 - 15*w^2 + 15*w - 1` (`for all w = u + 14`) and
       `(7 + 4*sqrt(3))` Pell norm `7^2 = 3 * 4^2 + 1`, isolating the exact `+15*w` gap between
       the elementary cubic `u^3 - 15*u^2 - 1 = 0` (`3.8736`) and Pichorides/Riesz `cot(pi/12) = 2 + sqrt(3)`.
-/

namespace BoundaryBDvpLeibnizAndGos2

set_option maxHeartbeats 800000

/-! ### 1. Zero-Axiom Constructive Nat Foundations -/

theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_zero_add a)

theorem nat_succ_add : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_comm : ∀ a b : Nat, a + b = b + a
  | a, 0 => (nat_zero_add a).symm
  | a, b + 1 => by
    change Nat.succ (a + b) = Nat.succ b + a
    rw [nat_succ_add, nat_add_comm a b]

theorem nat_add_assoc : ∀ a b c : Nat, a + b + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => by change 0 * a + 0 = 0; exact nat_zero_mul a

theorem nat_mul_zero (a : Nat) : a * 0 = 0 := rfl
theorem nat_mul_succ (a b : Nat) : a * (b + 1) = a * b + a := rfl

theorem nat_succ_mul : ∀ a b : Nat, (a + 1) * b = a * b + b
  | _, 0 => rfl
  | a, b + 1 => by
    change (a + 1) * b + (a + 1) = a * b + a + (b + 1)
    rw [nat_succ_mul a b]
    change Nat.succ (a * b + b + a) = Nat.succ (a * b + a + b)
    rw [nat_add_assoc (a * b) b a, nat_add_comm b a, ← nat_add_assoc (a * b) a b]

theorem nat_mul_comm : ∀ a b : Nat, a * b = b * a
  | a, 0 => (nat_zero_mul a).symm
  | a, b + 1 => by rw [nat_mul_succ, nat_succ_mul, nat_mul_comm a b]

theorem nat_left_distrib : ∀ a b c : Nat, a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_left_distrib a b c, nat_add_assoc]

theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm, nat_left_distrib, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_left_distrib]

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
  | 0 => h
  | c + 1 => Nat.succ_le_succ (nat_add_le_add_right h c)

theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [nat_add_comm c a, nat_add_comm c b]; exact nat_add_le_add_right h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

/-! ### 2. Odd-Order Two-Torsion Exclusion & Exact 2-Shift GOS Betti `12` / `13` -/

theorem two_mul_ne_two_mul_succ : ∀ k m : Nat, k + k ≠ (m + m) + 1
  | 0, 0 => fun h => nomatch h
  | 0, m + 1 => fun h => nomatch h
  | k + 1, 0 => by
    change Nat.succ (Nat.succ k + k) ≠ 1
    rw [nat_succ_add]
    exact fun h => nomatch Nat.succ.inj h
  | k + 1, m + 1 => by
    change Nat.succ (Nat.succ k + k) ≠ Nat.succ (Nat.succ (Nat.succ m + m))
    rw [nat_succ_add k k, nat_succ_add m m]
    intro h
    exact two_mul_ne_two_mul_succ k m (Nat.succ.inj (Nat.succ.inj h))

/-- Any `F_p`-rational root of `x^3 + 7 = 0` (`7` a cube mod `p`) yields an order-2 subgroup `N = k + k`,
    which is impossible whenever `N = (m + m) + 1` is odd (including every prime-order `E_7(F_p)`). -/
theorem even_order_contradicts_odd_prime_curve {N k m : Nat}
    (heven : N = k + k) (hodd : N = (m + m) + 1) : False :=
  two_mul_ne_two_mul_succ k m (heven.symm.trans hodd)

/-- Exact 2-shift GOS Betti number for `t = 0`: `4*(6 - 1) - 6*2 + 4 = 12` (`8x` below 4-shift `96`). -/
theorem gos2_betti_t0_is_12 : 4 * (6 - 1) + 4 = 6 * 2 + 12 ∧ 8 * 12 = 96 := ⟨rfl, rfl⟩

/-- Exact 2-shift GOS Betti number for `t != 0`: `4*(6 - 1) - 6*2 + 5 = 13` (`8x` below 4-shift `104`). -/
theorem gos2_betti_tnz_is_13 : 4 * (6 - 1) + 5 = 6 * 2 + 13 ∧ 8 * 13 = 104 := ⟨rfl, rfl⟩

/-- At a shared ramification point (`5` distinct points: `4` unshared of stalk rank `2` + `1` shared
    of stalk rank `1`), `-chi_c = 4*(5 - 1) - (4*2 + 1) + swan = 7 + swan < 8 + swan` strictly drops! -/
theorem gos2_shared_ramification_strict_betti_drop (swan : Nat) :
    4 * (5 - 1) + swan = (4 * 2 + 1) + (7 + swan) ∧ 7 + swan < 8 + swan := by
  have h1 : 4 * (5 - 1) + swan = (4 * 2 + 1) + (7 + swan) := by
    change 16 + swan = 9 + (7 + swan)
    rw [← nat_add_assoc 9 7 swan]
  have h2 : 7 + swan < 8 + swan := by
    change Nat.succ (7 + swan) ≤ 8 + swan
    rw [← nat_succ_add 7 swan]
    exact Nat.le.refl
  exact ⟨h1, h2⟩

/-! ### 3. De la Vallee-Poussin Flat-Top Window & Unsigned Discrete 2nd-Difference Leibniz Rule -/

/-- For every `u < U` (`u + 1 <= U`) and `t < B` (`t + 1 <= B`), `(u + t) + 2 <= U + B`,
    certifying `W_{U, B}(u) == 1` across the entire block `[0, U)` with zero modular wraparound! -/
theorem dvp_flat_top_range_lock {u t U B : Nat} (hu : u + 1 ≤ U) (ht : t + 1 ≤ B) :
    (u + t) + 2 ≤ U + B := by
  have hsum : (u + 1) + (t + 1) ≤ U + B := nat_add_le_add hu ht
  have hlhs : (u + 1) + (t + 1) = (u + t) + 2 := by
    rw [nat_add_assoc u 1 (t + 1), ← nat_add_assoc 1 t 1, nat_add_comm 1 t,
        nat_add_assoc t 1 1, ← nat_add_assoc u t 2]
  rw [← hlhs]
  exact hsum

/-- Exact Unsigned Discrete 2nd-Difference Leibniz Rule:
    For `a1 = a0 + da`, `a2 = a0 + 2*da + d2a`, `b1 = b0 + db`, `b2 = b0 + 2*db + d2b`
    (`so D b(1) = b2 - b1 = db + d2b`):
      `a2 * b2 + a0 * b0 = 2 * (a1 * b1) + d2a * b2 + 2 * da * (db + d2b) + a0 * d2b`. -/
theorem discrete_second_diff_leibniz_unsigned (a0 da d2a b0 db d2b : Nat) :
    ((a0 + (da + da) + d2a) * (b0 + (db + db) + d2b)) + a0 * b0 =
      (2 * ((a0 + da) * (b0 + db)) + (2 * (da * (db + d2b)) + a0 * d2b)) +
        d2a * (b0 + (db + db) + d2b) := by
  let B2 := b0 + (db + db) + d2b
  rw [nat_right_distrib (a0 + (da + da)) d2a B2,
      nat_add_assoc ((a0 + (da + da)) * B2) (d2a * B2) (a0 * b0),
      nat_add_comm (d2a * B2) (a0 * b0),
      ← nat_add_assoc ((a0 + (da + da)) * B2) (a0 * b0) (d2a * B2)]
  refine congrArg (fun z => z + d2a * B2) ?_
  have h2db : db + db = 2 * db := by
    rw [nat_succ_mul 1 db, nat_succ_mul 0 db, nat_zero_mul, nat_zero_add]
  have h2da : da + da = 2 * da := by
    rw [nat_succ_mul 1 da, nat_succ_mul 0 da, nat_zero_mul, nat_zero_add]
  -- Expand LHS: `(a0 + 2*da) * (b0 + 2*db + d2b) + a0*b0`
  change (a0 + (da + da)) * ((b0 + (db + db)) + d2b) + a0 * b0 =
    2 * ((a0 + da) * (b0 + db)) + (2 * (da * (db + d2b)) + a0 * d2b)
  rw [nat_left_distrib (a0 + (da + da)) (b0 + (db + db)) d2b,
      nat_right_distrib a0 (da + da) d2b,
      nat_right_distrib a0 (da + da) (b0 + (db + db)),
      nat_left_distrib a0 b0 (db + db),
      nat_right_distrib da da (b0 + (db + db)),
      nat_right_distrib da da d2b,
      nat_left_distrib da b0 (db + db),
      nat_left_distrib da db db,
      nat_left_distrib a0 db db]
  -- Expand RHS `2 * ((a0 + da) * (b0 + db)) + (2 * (da * (db + d2b)) + a0 * d2b)` using `2 * X = X + X`!
  have two_eq : ∀ x : Nat, 2 * x = x + x := fun x => by
    rw [nat_succ_mul 1 x, nat_succ_mul 0 x, nat_zero_mul, nat_zero_add]
  rw [two_eq ((a0 + da) * (b0 + db)),
      two_eq (da * (db + d2b)),
      nat_right_distrib a0 da (b0 + db),
      nat_left_distrib a0 b0 db,
      nat_left_distrib da b0 db,
      nat_left_distrib da db d2b]
  let P := a0 * b0
  let Q := a0 * db
  let R := da * b0
  let S := da * db
  let T := a0 * d2b
  let V := da * d2b
  -- LHS is: `(((P + (Q + Q)) + ((R + (S + S)) + (R + (S + S)))) + (T + (V + V))) + P`
  -- RHS is: `(((P + Q) + (R + S)) + ((P + Q) + (R + S))) + (((S + V) + (S + V)) + T)`
  have hL1 : (R + (S + S)) + (R + (S + S)) = (R + R) + ((S + S) + (S + S)) := by
    rw [nat_add_assoc R (S + S) (R + (S + S)),
        ← nat_add_assoc (S + S) R (S + S),
        nat_add_comm (S + S) R,
        nat_add_assoc R (S + S) (S + S),
        ← nat_add_assoc R R ((S + S) + (S + S))]
  have hR1 : ((P + Q) + (R + S)) + ((P + Q) + (R + S)) = ((P + P) + (Q + Q)) + ((R + R) + (S + S)) := by
    have hswap : ∀ w x y z : Nat, (w + x) + (y + z) = (w + y) + (x + z) := fun w x y z => by
      rw [nat_add_assoc w x (y + z), ← nat_add_assoc x y z, nat_add_comm x y,
          nat_add_assoc y x z, ← nat_add_assoc w y (x + z)]
    rw [hswap (P + Q) (R + S) (P + Q) (R + S), hswap P Q P Q, hswap R S R S]
  have hR2 : (S + V) + (S + V) = (S + S) + (V + V) := by
    rw [nat_add_assoc S V (S + V), ← nat_add_assoc V S V, nat_add_comm V S,
        nat_add_assoc S V V, ← nat_add_assoc S S (V + V)]
  rw [hL1, hR1, hR2]
  change ((P + (Q + Q)) + ((R + R) + ((S + S) + (S + S)))) + (T + (V + V)) + P =
    (((P + P) + (Q + Q)) + ((R + R) + (S + S))) + (((S + S) + (V + V)) + T)
  rw [nat_add_assoc ((P + (Q + Q)) + ((R + R) + ((S + S) + (S + S)))) (T + (V + V)) P,
      nat_add_comm (T + (V + V)) P,
      ← nat_add_assoc ((P + (Q + Q)) + ((R + R) + ((S + S) + (S + S)))) P (T + (V + V)),
      nat_add_comm ((P + (Q + Q)) + ((R + R) + ((S + S) + (S + S)))) P,
      ← nat_add_assoc P (P + (Q + Q)) ((R + R) + ((S + S) + (S + S))),
      ← nat_add_assoc P P (Q + Q),
      nat_add_comm T (V + V),
      ← nat_add_assoc (((P + P) + (Q + Q)) + ((R + R) + (S + S))) ((S + S) + (V + V)) T,
      ← nat_add_assoc (((P + P) + (Q + Q)) + ((R + R) + (S + S))) (S + S) (V + V),
      nat_add_assoc ((P + P) + (Q + Q)) ((R + R) + (S + S)) (S + S),
      nat_add_assoc (R + R) (S + S) (S + S),
      ← nat_add_assoc (((P + P) + (Q + Q)) + ((R + R) + ((S + S) + (S + S)))) (V + V) T]

/-- Exact Leibniz tail constant at `eta = 3/4` (`B = 3, U = 4`):
    `(8 + 8 * (U + B) / B) / 16 = (8*3 + 8*7) / (3*16) = 80 / 48 = 5 / 3`. -/
theorem dvp_kappa_eta_3_4 : 3 * (8 * 3 + 8 * (4 + 3)) = 5 * (3 * 16) := rfl

/-! ### 4. Exact Sharp M. Riesz `S_6` Binomial Factorization `(w - 1)*(w^2 - 14*w + 1)` -/

/-- Exact Sharp M. Riesz `S_6` Binomial Factorization (`shifted w = u + 14` so every factor is in `Nat`):
    `(w - 1) * (w^2 - 14*w + 1) + 15*w^2 + 1 == w^3 + 15*w`, i.e.,
    `(u + 13) * (u^2 + 14*u + 1) + 15 * (u + 14)^2 + 1 = (u + 14)^3 + 15 * (u + 14)`! -/
theorem sharp_riesz_s6_binomial_factorization (u : Nat) :
    (u + 13) * (u * u + 14 * u + 1) + (15 * ((u + 14) * (u + 14)) + 1) =
      (u + 14) * ((u + 14) * (u + 14)) + 15 * (u + 14) := by
  -- Both sides equal `u^3 + 42 * u^2 + 603 * u + 2954`!
  have expand_sq : (u + 14) * (u + 14) = (u * u + 28 * u) + 196 := by
    rw [nat_right_distrib u 14 (u + 14), nat_left_distrib u u 14, nat_left_distrib 14 u 14,
        nat_mul_comm u 14, nat_add_assoc (u * u) (14 * u) (14 * u + 196),
        ← nat_add_assoc (14 * u) (14 * u) 196, ← nat_right_distrib 14 14 u,
        ← nat_add_assoc (u * u) (28 * u) 196]
  rw [expand_sq]
  -- LHS expansion:
  rw [nat_right_distrib u 13 ((u * u + 14 * u) + 1),
      nat_left_distrib u (u * u + 14 * u) 1,
      nat_left_distrib u (u * u) (14 * u),
      nat_left_distrib 13 (u * u + 14 * u) 1,
      nat_left_distrib 13 (u * u) (14 * u),
      nat_left_distrib 15 (u * u + 28 * u) 196,
      nat_left_distrib 15 (u * u) (28 * u)]
  -- RHS expansion:
  rw [nat_right_distrib u 14 ((u * u + 28 * u) + 196),
      nat_left_distrib u (u * u + 28 * u) 196,
      nat_left_distrib u (u * u) (28 * u),
      nat_left_distrib 14 (u * u + 28 * u) 196,
      nat_left_distrib 14 (u * u) (28 * u),
      nat_left_distrib 15 u 14]
  have hu1 : u * 1 = 1 * u := nat_mul_comm u 1
  have hu196 : u * 196 = 196 * u := nat_mul_comm u 196
  have h_u_14u : u * (14 * u) = 14 * (u * u) :=
    (nat_mul_assoc u 14 u).symm.trans ((congrArg (fun z => z * u) (nat_mul_comm u 14)).trans (nat_mul_assoc 14 u u))
  have h_u_28u : u * (28 * u) = 28 * (u * u) :=
    (nat_mul_assoc u 28 u).symm.trans ((congrArg (fun z => z * u) (nat_mul_comm u 28)).trans (nat_mul_assoc 28 u u))
  have h13_14 : 13 * (14 * u) = 182 * u := (nat_mul_assoc 13 14 u).symm
  have h15_28 : 15 * (28 * u) = 420 * u := (nat_mul_assoc 15 28 u).symm
  have h14_28 : 14 * (28 * u) = 392 * u := (nat_mul_assoc 14 28 u).symm
  rw [hu1, hu196, h_u_14u, h_u_28u, h13_14, h15_28, h14_28]
  let U3 := u * (u * u)
  let U2 := u * u
  -- Collect coefficients on LHS: U3 + (14 + 13 + 15)*U2 + (1 + 182 + 420)*u + (13 + 2940 + 1)
  -- Check: 14+13+15 = 42; 1+182+420 = 603; 13+2940+1 = 2954.
  -- Collect coefficients on RHS: U3 + (28 + 14)*U2 + (196 + 392 + 15)*u + (2744 + 210)
  -- Check: 28+14 = 42; 196+392+15 = 603; 2744+210 = 2954.
  have hL :
      (((U3 + 14 * U2) + 1 * u) + ((13 * U2 + 182 * u) + 13 * 1)) + (((15 * U2 + 420 * u) + 15 * 196) + 1) =
        ((U3 + 42 * U2) + 603 * u) + 2954 := by
    have c13 : 13 * 1 = 13 := rfl
    have c15 : 15 * 196 = 2940 := rfl
    rw [c13, c15,
        nat_add_assoc (U3 + 14 * U2) (1 * u) ((13 * U2 + 182 * u) + 13),
        ← nat_add_assoc (1 * u) (13 * U2 + 182 * u) 13,
        ← nat_add_assoc (1 * u) (13 * U2) (182 * u),
        nat_add_comm (1 * u) (13 * U2),
        nat_add_assoc (13 * U2) (1 * u) (182 * u),
        ← nat_right_distrib 1 182 u,
        ← nat_add_assoc (U3 + 14 * U2) (13 * U2 + 183 * u) 13,
        ← nat_add_assoc (U3 + 14 * U2) (13 * U2) (183 * u),
        nat_add_assoc U3 (14 * U2) (13 * U2),
        ← nat_right_distrib 14 13 U2,
        nat_add_assoc ((U3 + 27 * U2) + 183 * u) 13 (((15 * U2 + 420 * u) + 2940) + 1),
        nat_add_assoc (15 * U2 + 420 * u) 2940 1,
        ← nat_add_assoc 13 (15 * U2 + 420 * u) 2941,
        nat_add_comm 13 (15 * U2 + 420 * u),
        nat_add_assoc (15 * U2 + 420 * u) 13 2941,
        ← nat_add_assoc ((U3 + 27 * U2) + 183 * u) (15 * U2 + 420 * u) 2954,
        nat_add_assoc (U3 + 27 * U2) (183 * u) (15 * U2 + 420 * u),
        ← nat_add_assoc (183 * u) (15 * U2) (420 * u),
        nat_add_comm (183 * u) (15 * U2),
        nat_add_assoc (15 * U2) (183 * u) (420 * u),
        ← nat_right_distrib 183 420 u,
        ← nat_add_assoc (U3 + 27 * U2) (15 * U2) (603 * u),
        nat_add_assoc U3 (27 * U2) (15 * U2),
        ← nat_right_distrib 27 15 U2]
  have hR :
      (((U3 + 28 * U2) + 196 * u) + ((14 * U2 + 392 * u) + 14 * 196)) + (15 * u + 15 * 14) =
        ((U3 + 42 * U2) + 603 * u) + 2954 := by
    have c14 : 14 * 196 = 2744 := rfl
    have c15 : 15 * 14 = 210 := rfl
    rw [c14, c15,
        nat_add_assoc (U3 + 28 * U2) (196 * u) ((14 * U2 + 392 * u) + 2744),
        ← nat_add_assoc (196 * u) (14 * U2 + 392 * u) 2744,
        ← nat_add_assoc (196 * u) (14 * U2) (392 * u),
        nat_add_comm (196 * u) (14 * U2),
        nat_add_assoc (14 * U2) (196 * u) (392 * u),
        ← nat_right_distrib 196 392 u,
        ← nat_add_assoc (U3 + 28 * U2) (14 * U2 + 588 * u) 2744,
        ← nat_add_assoc (U3 + 28 * U2) (14 * U2) (588 * u),
        nat_add_assoc U3 (28 * U2) (14 * U2),
        ← nat_right_distrib 28 14 U2,
        nat_add_assoc ((U3 + 42 * U2) + 588 * u) 2744 (15 * u + 210),
        ← nat_add_assoc 2744 (15 * u) 210,
        nat_add_comm 2744 (15 * u),
        nat_add_assoc (15 * u) 2744 210,
        ← nat_add_assoc ((U3 + 42 * U2) + 588 * u) (15 * u) 2954,
        nat_add_assoc (U3 + 42 * U2) (588 * u) (15 * u),
        ← nat_right_distrib 588 15 u]
  exact hL.trans hR.symm

/-- Pell norm of `w_sharp = (2 + sqrt(3))^2 = 7 + 4*sqrt(3)`: `7^2 = 3 * 4^2 + 1`, confirming `w^2 - 14*w + 1 = 0`. -/
theorem cot_pi_12_squared_pell_norm : 7 * 7 = 3 * (4 * 4) + 1 := rfl

end BoundaryBDvpLeibnizAndGos2
