/-!
# Layer 0 of the RH engine, finite skeleton: the 4-wire crossing tensor is a permutation pattern
# and permutation patterns need `n` combinatorial rectangles (zero-import, axiom-free)

`PlanarCrossing/Defs.lean` studies `crossing N x = 1[x₀ = x₂ ∧ x₁ = x₃]` on four wires over an
alphabet of size `N = 2^k`, and `Seed.claim` says no family of `≤ 2^{δk}` *thin* square contractions
(diagonal widths `ac, bd ≤ 2^{δk}`) comes `ℓ∞`-close to its rational span.  The finite skeleton:

1. In the flattening `(x₀,x₁) | (x₂,x₃)` the crossing tensor is the identity pattern (`crossing_iff`),
   and in the flattening `(x₁,x₂) | (x₃,x₀)` it is again a permutation pattern (`crossing_iff'`).
2. The support of a square contraction is covered by `bc·da·ac·bd` combinatorial rectangles in the
   first flattening (indices `j, l, p, q` crossing the cut) and by `ab·cd·ac·bd` in the second
   (`squareSupport_rect`, `squareSupport_rect'`).
3. `rect_cover_identity` / `rect_cover_perm`: an exact rectangle cover of a permutation pattern on
   `n` points needs `n ≤ w` rectangles.  Hence one square contraction with the crossing support needs
   `N² ≤ bc·da·ac·bd` and `N² ≤ ab·cd·ac·bd`; with thin diagonals `ac·bd ≤ 2^{2δk}` both side
   products must be `≥ 2^{(2-2δ)k}`, impossible for a thin tensor when `δ < 1/4`
   (`ab·cd ≤ 2^{2(θ+δ)k}`, `bc·da ≤ 2^{2(1-θ+δ)k}`, product `≤ 2^{(2+4δ)k} < 2^{(4-4δ)k}`).
   This is the single-tensor, support-level (Boolean) shadow of `Seed.claim`; the library's real
   content is the passage to *approximate real spans of sums* of thin tensors.

The pigeonhole `le_of_rel` is proved by induction on the number of rectangles for a decidable
relation, with a hand-rolled decision procedure for `∃ a : Fin n, p a`, so no choice principle is
used; wires are indexed by an inductive type because nonzero `Fin 4` literals carry `propext`.
-/
namespace CrossingTensor

/-- The four wires. -/
inductive Wire | w0 | w1 | w2 | w3

/-- The 4-wire crossing (swap) tensor `1[x₀ = x₂ ∧ x₁ = x₃]` on alphabet `Fin N`. -/
def crossing (N : Nat) (x : Wire → Fin N) : Bool :=
  decide (x .w0 = x .w2) && decide (x .w1 = x .w3)

/-- A 4-tuple as a function on the four wires. -/
def tup {N : Nat} (a b c d : Fin N) : Wire → Fin N
  | .w0 => a | .w1 => b | .w2 => c | .w3 => d

theorem crossing_tup {N : Nat} (a b c d : Fin N) :
    crossing N (tup a b c d) = (decide (a = c) && decide (b = d)) := rfl

theorem and_eq_true' {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

theorem and_eq_true_of {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by
  rw [hx, hy]; rfl

/-- Flattening `(x₀,x₁) | (x₂,x₃)`: the crossing tensor is the identity pattern on pairs. -/
theorem crossing_iff {N : Nat} (a b c d : Fin N) :
    crossing N (tup a b c d) = true ↔ (a = c ∧ b = d) := by
  rw [crossing_tup]
  constructor
  · intro h
    have h' := and_eq_true' h
    exact ⟨of_decide_eq_true h'.1, of_decide_eq_true h'.2⟩
  · intro h
    exact and_eq_true_of (decide_eq_true h.1) (decide_eq_true h.2)

/-- Flattening `(x₁,x₂) | (x₃,x₀)`: again a permutation pattern, `(b, c) = (d, a)`. -/
theorem crossing_iff' {N : Nat} (a b c d : Fin N) :
    crossing N (tup a b c d) = true ↔ (b = d ∧ c = a) :=
  Iff.trans (crossing_iff a b c d) ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩

/-- Order embedding `Fin k → Fin (k+1)` missing `a₀`. -/
def skip {k : Nat} (a₀ : Fin (k + 1)) (b : Fin k) : Fin (k + 1) :=
  if b.val < a₀.val then ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ else ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩

theorem skip_val_lt {k : Nat} (a₀ : Fin (k + 1)) (b : Fin k) (h : b.val < a₀.val) :
    (skip a₀ b).val = b.val := by
  unfold skip; rw [ite_eq_left h]

theorem skip_val_ge {k : Nat} (a₀ : Fin (k + 1)) (b : Fin k) (h : ¬ b.val < a₀.val) :
    (skip a₀ b).val = b.val + 1 := by
  unfold skip; rw [ite_eq_right h]

theorem skip_ne {k : Nat} (a₀ : Fin (k + 1)) (b : Fin k) : skip a₀ b ≠ a₀ := by
  intro e
  have ev := Fin.val_eq_of_eq e
  cases Nat.lt_or_ge b.val a₀.val with
  | inl h => rw [skip_val_lt a₀ b h] at ev; exact absurd (ev ▸ h) (Nat.lt_irrefl _)
  | inr h =>
    rw [skip_val_ge a₀ b (Nat.not_lt.2 h)] at ev
    exact absurd (ev ▸ Nat.lt_succ_of_le h) (Nat.lt_irrefl _)

theorem skip_inj {k : Nat} (a₀ : Fin (k + 1)) {b c : Fin k} (e : skip a₀ b = skip a₀ c) : b = c := by
  have ev := Fin.val_eq_of_eq e
  apply Fin.ext
  cases Nat.lt_or_ge b.val a₀.val with
  | inl hb =>
    rw [skip_val_lt a₀ b hb] at ev
    cases Nat.lt_or_ge c.val a₀.val with
    | inl hc => rw [skip_val_lt a₀ c hc] at ev; exact ev
    | inr hc =>
      rw [skip_val_ge a₀ c (Nat.not_lt.2 hc)] at ev
      exact absurd (Nat.lt_of_lt_of_le hb (ev ▸ Nat.le_succ_of_le hc)) (Nat.lt_irrefl _)
  | inr hb =>
    rw [skip_val_ge a₀ b (Nat.not_lt.2 hb)] at ev
    cases Nat.lt_or_ge c.val a₀.val with
    | inl hc =>
      rw [skip_val_lt a₀ c hc] at ev
      exact absurd (Nat.lt_of_lt_of_le hc (ev ▸ Nat.le_succ_of_le hb)) (Nat.lt_irrefl _)
    | inr hc => rw [skip_val_ge a₀ c (Nat.not_lt.2 hc)] at ev; exact Nat.succ.inj ev

/-- Hand-rolled decision procedure for `∃ a : Fin n, p a` (the library instance uses `propext`). -/
def decExistsFin : ∀ (n : Nat) (p : Fin n → Prop) [DecidablePred p], Decidable (∃ a, p a)
  | 0, _, _ => isFalse fun ⟨a, _⟩ => Fin.elim0 a
  | n + 1, p, _ =>
    match decExistsFin n (fun a => p (Fin.castSucc a)) with
    | isTrue h => isTrue (match h with | ⟨a, ha⟩ => ⟨Fin.castSucc a, ha⟩)
    | isFalse hn =>
      if hl : p (Fin.last n) then isTrue ⟨Fin.last n, hl⟩
      else isFalse fun ⟨a, ha⟩ =>
        if hlt : a.val < n then
          hn ⟨⟨a.val, hlt⟩, by
            have : Fin.castSucc ⟨a.val, hlt⟩ = a := Fin.ext rfl
            rw [this]; exact ha⟩
        else
          have : a = Fin.last n := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ a.isLt) (Nat.not_lt.1 hlt))
          hl (this ▸ ha)

/-- Pigeonhole for decidable relations: if every `a : Fin n` has a witness `i : Fin w` and no `i`
witnesses two different points, then `n ≤ w`.  Induction on `w`, no choice. -/
theorem le_of_rel : ∀ (w n : Nat) (R : Fin n → Fin w → Prop) [∀ a i, Decidable (R a i)],
    (∀ a, ∃ i, R a i) → (∀ a b i, R a i → R b i → a = b) → n ≤ w
  | 0, 0, _, _, _, _ => Nat.le_refl 0
  | 0, n + 1, _, _, ex, _ => match ex ⟨0, Nat.zero_lt_succ n⟩ with | ⟨i, _⟩ => Fin.elim0 i
  | w + 1, n, R, _, ex, inj =>
    match decExistsFin n (fun a => R a (Fin.last w)) with
    | isTrue hl =>
      match n, R, ‹∀ a i, Decidable (R a i)›, ex, inj, hl with
      | 0, _, _, _, _, ⟨a, _⟩ => Fin.elim0 a
      | k + 1, R, _, ex, inj, ⟨a₀, h₀⟩ =>
        let R' : Fin k → Fin w → Prop := fun b j => R (skip a₀ b) (Fin.castSucc j)
        have ex' : ∀ b, ∃ j, R' b j := fun b =>
          match ex (skip a₀ b) with
          | ⟨i, hi⟩ =>
            if hlast : i.val < w then
              ⟨⟨i.val, hlast⟩, by
                show R (skip a₀ b) (Fin.castSucc ⟨i.val, hlast⟩)
                have : Fin.castSucc ⟨i.val, hlast⟩ = i := Fin.ext rfl
                rw [this]; exact hi⟩
            else
              have ilast : i = Fin.last w :=
                Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.1 hlast))
              absurd (inj _ _ _ (ilast ▸ hi) h₀) (skip_ne a₀ b)
        have inj' : ∀ b c j, R' b j → R' c j → b = c := fun b c _ hb hc =>
          skip_inj a₀ (inj _ _ _ hb hc)
        Nat.succ_le_succ (le_of_rel w k R' ex' inj')
    | isFalse hl =>
      let R' : Fin n → Fin w → Prop := fun a j => R a (Fin.castSucc j)
      have ex' : ∀ a, ∃ j, R' a j := fun a =>
        match ex a with
        | ⟨i, hi⟩ =>
          if hlast : i.val < w then
            ⟨⟨i.val, hlast⟩, by
              show R a (Fin.castSucc ⟨i.val, hlast⟩)
              have : Fin.castSucc ⟨i.val, hlast⟩ = i := Fin.ext rfl
              rw [this]; exact hi⟩
          else
            have ilast : i = Fin.last w :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.1 hlast))
            absurd ⟨a, ilast ▸ hi⟩ hl
      have inj' : ∀ a b j, R' a j → R' b j → a = b := fun a b _ ha hb => inj _ _ _ ha hb
      Nat.le_succ_of_le (le_of_rel w n R' ex' inj')

/-- An exact cover of the identity pattern on `Fin n` by `w` combinatorial rectangles `Sᵢ × Tᵢ`
needs `n ≤ w` rectangles (each rectangle inside the diagonal is a single point). -/
theorem rect_cover_identity (n w : Nat) (S T : Fin w → Fin n → Bool)
    (cover : ∀ a b : Fin n, (∃ i, S i a = true ∧ T i b = true) ↔ a = b) : n ≤ w :=
  le_of_rel w n (fun a i => S i a = true ∧ T i a = true)
    (fun a => (cover a a).2 rfl)
    (fun a b i ha hb => (cover a b).1 ⟨i, ha.1, hb.2⟩)

/-- The same bound for any permutation pattern `a ↦ σ a` (σ injective). -/
theorem rect_cover_perm (n w : Nat) (σ : Fin n → Fin n) (hσ : ∀ a b, σ a = σ b → a = b)
    (S T : Fin w → Fin n → Bool)
    (cover : ∀ a b : Fin n, (∃ i, S i a = true ∧ T i b = true) ↔ σ a = b) : n ≤ w :=
  le_of_rel w n (fun a i => S i a = true ∧ T i (σ a) = true)
    (fun a => (cover a (σ a)).2 rfl)
    (fun a b i ha hb => hσ a b ((cover a (σ b)).1 ⟨i, ha.1, hb.2⟩))

/-- Square contraction support (Boolean version of `Seed.IsSquare`): wires `x₀..x₃` attached to
arrays `A, B, C, D`, side indices `i j k l` (widths `ab bc cd da`), diagonal indices `p q`
(widths `ac bd`). -/
def squareSupport {N ab bc cd da ac bd : Nat}
    (A : Fin N → Fin da → Fin ab → Fin ac → Bool) (B : Fin N → Fin ab → Fin bc → Fin bd → Bool)
    (C : Fin N → Fin bc → Fin cd → Fin ac → Bool) (D : Fin N → Fin cd → Fin da → Fin bd → Bool)
    (x : Wire → Fin N) : Prop :=
  ∃ i j k l p q, A (x .w0) l i p = true ∧ B (x .w1) i j q = true ∧
    C (x .w2) j k p = true ∧ D (x .w3) k l q = true

/-- Cut `(x₀,x₁) | (x₂,x₃)`: fixing the cut indices `(j, l, p, q)` the support is a rectangle
`S_{jlpq}(x₀,x₁) × T_{jlpq}(x₂,x₃)`; the support is a union of `bc·da·ac·bd` rectangles. -/
theorem squareSupport_rect {N ab bc cd da ac bd : Nat}
    (A : Fin N → Fin da → Fin ab → Fin ac → Bool) (B : Fin N → Fin ab → Fin bc → Fin bd → Bool)
    (C : Fin N → Fin bc → Fin cd → Fin ac → Bool) (D : Fin N → Fin cd → Fin da → Fin bd → Bool)
    (a b c d : Fin N) :
    squareSupport A B C D (tup a b c d) ↔
      ∃ (j : Fin bc) (l : Fin da) (p : Fin ac) (q : Fin bd),
        (∃ i, A a l i p = true ∧ B b i j q = true) ∧ (∃ k, C c j k p = true ∧ D d k l q = true) :=
  ⟨fun ⟨i, j, k, l, p, q, h⟩ => ⟨j, l, p, q, ⟨i, h.1, h.2.1⟩, ⟨k, h.2.2.1, h.2.2.2⟩⟩,
   fun ⟨j, l, p, q, ⟨i, hi⟩, ⟨k, hk⟩⟩ => ⟨i, j, k, l, p, q, hi.1, hi.2, hk.1, hk.2⟩⟩

/-- Cut `(x₁,x₂) | (x₃,x₀)`: cut indices `(i, k, p, q)`; a union of `ab·cd·ac·bd` rectangles. -/
theorem squareSupport_rect' {N ab bc cd da ac bd : Nat}
    (A : Fin N → Fin da → Fin ab → Fin ac → Bool) (B : Fin N → Fin ab → Fin bc → Fin bd → Bool)
    (C : Fin N → Fin bc → Fin cd → Fin ac → Bool) (D : Fin N → Fin cd → Fin da → Fin bd → Bool)
    (a b c d : Fin N) :
    squareSupport A B C D (tup a b c d) ↔
      ∃ (i : Fin ab) (k : Fin cd) (p : Fin ac) (q : Fin bd),
        (∃ j, B b i j q = true ∧ C c j k p = true) ∧ (∃ l, D d k l q = true ∧ A a l i p = true) :=
  ⟨fun ⟨i, j, k, l, p, q, h⟩ => ⟨i, k, p, q, ⟨j, h.2.1, h.2.2.1⟩, ⟨l, h.2.2.2, h.1⟩⟩,
   fun ⟨i, k, p, q, ⟨j, hj⟩, ⟨l, hl⟩⟩ => ⟨i, j, k, l, p, q, hl.2, hj.1, hj.2, hl.1⟩⟩

end CrossingTensor
