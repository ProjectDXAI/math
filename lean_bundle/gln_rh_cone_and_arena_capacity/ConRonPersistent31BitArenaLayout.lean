/-
  Paper XLV (Leaf 1): ConRonPersistent31BitArenaLayout.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes two verification discoveries from our streaming census of MIT's 99.74 GB
  `Results-solution.ndjson` (`1,714,615,667` lines, `1,691,763,039` `Expr` records,
  `2,314,919` declarations):
    1. Deterministic 35-bit coarsening singleton capacity obstruction: across `A = 1,558,188,331`
       raw `app` records hitting `B = 1,506,512,598` distinct structural buckets, any sub-cone
       with `a` raw applications requires at least `B - (A - a) = a - 51,675,733` persistent
       interned `app` handles. For all 23 large primary `Results.*` cones (`a >= 1,133,981,669`
       at `Results.cusp_forms_are_covers`, up to `a = 1,490,445,993` at
       `Results.section_conjecture_theorem`), this lower bound strictly exceeds `con-ron`'s
       hardcoded `2^30 = 1,073,741,824` persistent `app` slot ceiling regardless of shard count `K`.
    2. Verified 31-bit (`2^31 = 2,147,483,648`) persistent handle-interval reallocation in units
       of `2^24 = 16,777,216` slots (`[0..7)` for the 7 small constructors, unit `7` reserved,
       `[8..16)` = `134,217,728` for `lam`, `[16..20)` = `67,108,864` for `pi`, and
       `[20..128)` = `1,811,939,328` for `app`), proving `< 2^31` range safety, exact `unpack`
       roundtrip, injectivity, full raw-count capacity with `253,750,997` spare `app` slots and
       `54,076,369` spare `lam` slots, and combined persistent + scratch store size
       `3,808,428,032 < 4,000,000,000` (existing store-walk fuel bound).
-/

namespace PaperXLV.ConRonPersistent31BitArenaLayout

/-- Persistent expression constructor tags (`0..6` small constructors, `7` lam, `8` pi, `9` app). -/
inductive ExprKind where
  | bvar
  | fvar
  | sort
  | const
  | letE
  | lit
  | proj
  | lam
  | pi
  | app
  deriving DecidableEq

/-- Proposed per-constructor persistent slot capacity inside the 31-bit persistent tier. -/
def slotCap : ExprKind → Nat
  | .bvar  => 16777216
  | .fvar  => 16777216
  | .sort  => 16777216
  | .const => 16777216
  | .letE  => 16777216
  | .lit   => 16777216
  | .proj  => 16777216
  | .lam   => 134217728
  | .pi    => 67108864
  | .app   => 1811939328

/-- Disjoint base offset in the 31-bit persistent word space `[0, 2^31)`. -/
def slotBase : ExprKind → Nat
  | .bvar  => 0
  | .fvar  => 16777216
  | .sort  => 33554432
  | .const => 50331648
  | .letE  => 67108864
  | .lit   => 83886080
  | .proj  => 100663296
  | .lam   => 134217728
  | .pi    => 268435456
  | .app   => 335544320

/-- Numeric tag `0..9` (with `10` reserved for invalid/reserved words). -/
def kindTag : ExprKind → Nat
  | .bvar  => 0
  | .fvar  => 1
  | .sort  => 2
  | .const => 3
  | .letE  => 4
  | .lit   => 5
  | .proj  => 6
  | .lam   => 7
  | .pi    => 8
  | .app   => 9

private def tagToKind : Nat → ExprKind
  | 0 => .bvar
  | 1 => .fvar
  | 2 => .sort
  | 3 => .const
  | 4 => .letE
  | 5 => .lit
  | 6 => .proj
  | 7 => .lam
  | 8 => .pi
  | _ => .app

private theorem tagToKind_kindTag (k : ExprKind) : tagToKind (kindTag k) = k := by
  cases k <;> rfl

/-- Pack constructor `k` and index `i` into a 31-bit persistent word. -/
def packWord (k : ExprKind) (i : Nat) : Nat := slotBase k + i

/-- Unpack a 31-bit persistent word into `(tag, index)`. -/
def unpackWord (w : Nat) : Nat × Nat :=
  if w < 16777216 then (0, w)
  else if w < 33554432 then (1, w - 16777216)
  else if w < 50331648 then (2, w - 33554432)
  else if w < 67108864 then (3, w - 50331648)
  else if w < 83886080 then (4, w - 67108864)
  else if w < 100663296 then (5, w - 83886080)
  else if w < 117440512 then (6, w - 100663296)
  else if w < 134217728 then (10, 0)
  else if w < 268435456 then (7, w - 134217728)
  else if w < 335544320 then (8, w - 268435456)
  else if w < 2147483648 then (9, w - 335544320)
  else (10, 0)

private theorem ite_true_p {α : Type} {P : Prop} [inst : Decidable P] (a b : α) (h : P) :
    (if P then a else b) = a := by
  cases inst with
  | isFalse hnp => exact False.elim (hnp h)
  | isTrue _ => rfl

private theorem ite_false_p {α : Type} {P : Prop} [inst : Decidable P] (a b : α) (h : ¬ P) :
    (if P then a else b) = b := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact False.elim (h hp)

private theorem add_lt_add_left_p : ∀ (c a b : Nat), a < b → c + a < c + b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add]; exact h
  | c + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add]
    exact Nat.succ_lt_succ (add_lt_add_left_p c a b h)

private theorem le_add_right_p : ∀ (c i : Nat), c ≤ c + i
  | c, 0 => Nat.le_refl c
  | c, i + 1 => Nat.le_succ_of_le (le_add_right_p c i)

private theorem add_sub_cancel_left_p : ∀ (c i : Nat), (c + i) - c = i
  | 0, i => by rw [Nat.zero_add, Nat.sub_zero]
  | c + 1, i => by
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact add_sub_cancel_left_p c i

/-- Theorem 1 (31-Bit Persistent Bound): Every valid `(k, i)` packs below `2^31 = 2,147,483,648`. -/
theorem persistent_word_lt_2pow31 (k : ExprKind) (i : Nat) (hi : i < slotCap k) :
    packWord k i < 2147483648 := by
  cases k with
  | bvar  => exact Nat.lt_trans (add_lt_add_left_p 0 i 16777216 hi) (of_decide_eq_true rfl)
  | fvar  => exact Nat.lt_trans (add_lt_add_left_p 16777216 i 16777216 hi) (of_decide_eq_true rfl)
  | sort  => exact Nat.lt_trans (add_lt_add_left_p 33554432 i 16777216 hi) (of_decide_eq_true rfl)
  | const => exact Nat.lt_trans (add_lt_add_left_p 50331648 i 16777216 hi) (of_decide_eq_true rfl)
  | letE  => exact Nat.lt_trans (add_lt_add_left_p 67108864 i 16777216 hi) (of_decide_eq_true rfl)
  | lit   => exact Nat.lt_trans (add_lt_add_left_p 83886080 i 16777216 hi) (of_decide_eq_true rfl)
  | proj  => exact Nat.lt_trans (add_lt_add_left_p 100663296 i 16777216 hi) (of_decide_eq_true rfl)
  | lam   => exact Nat.lt_trans (add_lt_add_left_p 134217728 i 134217728 hi) (of_decide_eq_true rfl)
  | pi    => exact Nat.lt_trans (add_lt_add_left_p 268435456 i 67108864 hi) (of_decide_eq_true rfl)
  | app   => exact add_lt_add_left_p 335544320 i 1811939328 hi

private theorem not_lt_of_ge_p {a b : Nat} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => Nat.lt_irrefl a (Nat.lt_of_lt_of_le hlt h)

private theorem nlt_base {t b i : Nat} (htb : decide (t ≤ b) = true) : ¬ (b + i < t) :=
  not_lt_of_ge_p (Nat.le_trans (of_decide_eq_true htb) (le_add_right_p b i))

/-- Theorem 2 (Exact Roundtrip): Unpacking `packWord k i` recovers `(kindTag k, i)`. -/
theorem unpack_pack_roundtrip (k : ExprKind) (i : Nat) (hi : i < slotCap k) :
    unpackWord (packWord k i) = (kindTag k, i) := by
  cases k with
  | bvar =>
    have hi' : i < 16777216 := hi
    change unpackWord (0 + i) = (0, i)
    rw [Nat.zero_add]; unfold unpackWord; exact ite_true_p _ _ hi'
  | fvar =>
    have hlt : 16777216 + i < 33554432 := add_lt_add_left_p 16777216 i 16777216 hi
    change unpackWord (16777216 + i) = (1, i); unfold unpackWord
    rw [ite_false_p _ _ (nlt_base rfl), ite_true_p _ _ hlt, add_sub_cancel_left_p]
  | sort =>
    have hlt : 33554432 + i < 50331648 := add_lt_add_left_p 33554432 i 16777216 hi
    change unpackWord (33554432 + i) = (2, i); unfold unpackWord
    rw [ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_true_p _ _ hlt, add_sub_cancel_left_p]
  | const =>
    have hlt : 50331648 + i < 67108864 := add_lt_add_left_p 50331648 i 16777216 hi
    change unpackWord (50331648 + i) = (3, i); unfold unpackWord
    rw [ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_true_p _ _ hlt, add_sub_cancel_left_p]
  | letE =>
    have hlt : 67108864 + i < 83886080 := add_lt_add_left_p 67108864 i 16777216 hi
    change unpackWord (67108864 + i) = (4, i); unfold unpackWord
    rw [ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_true_p _ _ hlt, add_sub_cancel_left_p]
  | lit =>
    have hlt : 83886080 + i < 100663296 := add_lt_add_left_p 83886080 i 16777216 hi
    change unpackWord (83886080 + i) = (5, i); unfold unpackWord
    rw [ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_true_p _ _ hlt, add_sub_cancel_left_p]
  | proj =>
    have hlt : 100663296 + i < 117440512 := add_lt_add_left_p 100663296 i 16777216 hi
    change unpackWord (100663296 + i) = (6, i); unfold unpackWord
    rw [ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_true_p _ _ hlt, add_sub_cancel_left_p]
  | lam =>
    have hlt : 134217728 + i < 268435456 := add_lt_add_left_p 134217728 i 134217728 hi
    change unpackWord (134217728 + i) = (7, i); unfold unpackWord
    rw [ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_true_p _ _ hlt, add_sub_cancel_left_p]
  | pi =>
    have hlt : 268435456 + i < 335544320 := add_lt_add_left_p 268435456 i 67108864 hi
    change unpackWord (268435456 + i) = (8, i); unfold unpackWord
    rw [ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_true_p _ _ hlt, add_sub_cancel_left_p]
  | app =>
    have hlt : 335544320 + i < 2147483648 := add_lt_add_left_p 335544320 i 1811939328 hi
    change unpackWord (335544320 + i) = (9, i); unfold unpackWord
    rw [ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_false_p _ _ (nlt_base rfl), ite_false_p _ _ (nlt_base rfl),
        ite_true_p _ _ hlt, add_sub_cancel_left_p]

/-- Theorem 3 (Packing Injectivity): Equal packed words force identical constructor and index. -/
theorem packWord_injective (k l : ExprKind) (i j : Nat)
    (hi : i < slotCap k) (hj : j < slotCap l) (he : packWord k i = packWord l j) :
    k = l ∧ i = j := by
  have hu : unpackWord (packWord k i) = unpackWord (packWord l j) := congrArg unpackWord he
  rw [unpack_pack_roundtrip k i hi, unpack_pack_roundtrip l j hj] at hu
  have htag : tagToKind (kindTag k) = tagToKind (kindTag l) :=
    congrArg tagToKind (congrArg Prod.fst hu)
  rw [tagToKind_kindTag, tagToKind_kindTag] at htag
  exact ⟨htag, congrArg Prod.snd hu⟩

/-- Theorem 4 (Singleton Coarsening Obstruction on 23/29 Roots vs Reallocated 31-Bit Fit). -/
theorem mit_99gb_coarsening_obstruction_and_31bit_fit :
    1133981669 - (1558188331 - 1506512598) = 1082305936 ∧
    1073741824 < 1082305936 ∧
    1490445993 - (1558188331 - 1506512598) = 1438770260 ∧
    1558188331 < slotCap .app ∧
    80141359 < slotCap .lam ∧
    47054367 < slotCap .pi ∧
    3123732 < slotCap .letE ∧
    7 * 16777216 + 134217728 + 67108864 + 1811939328 +
      (1073741824 + 9 * 67108864) = 3808428032 ∧
    3808428032 < 4000000000 :=
  ⟨of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
   of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
   of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl⟩

end PaperXLV.ConRonPersistent31BitArenaLayout
