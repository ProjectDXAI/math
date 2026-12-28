/-
Paper XXVI Leaf 3: Linear Expander Mixing Wire Bound and Unbalanced Zarankiewicz Wire Bounds.
Upgrades spectral rectangle wire bounds to the exact linear inequality
2 * rho * Z <= ||W||_op * W_0 (and symmetrically 2 * (1 - rho) * N_1 <= ||W||_op * W_1)
directly from per-rectangle EML (rho^2 * a * b <= lam^2) and AM-GM (4 * a * b <= (a + b)^2)
via Nat square-root monotonicity, together with unbalanced K_{s+1, t+1}-free and sharpened
nonempty-rectangle Zarankiewicz wire lower bounds.
Standalone zero-explicit-import (implicit Init), literal empty axiom footprint ([]), Lean 4.37.1.
-/

namespace PaperXXVI.SpectralAndZarankiewiczWire

private theorem mul_right_distrib_p (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_p (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

private theorem le_trans_p {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

private theorem le_add_right_p (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

private theorem add_le_add_left_p {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

private theorem add_le_add_p {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hL : a + c ≤ b + c := by
    rw [Nat.add_comm a c, Nat.add_comm b c]
    exact add_le_add_left_p h1 c
  exact le_trans_p hL (add_le_add_left_p h2 b)

private theorem mul_le_mul_left_p (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih =>
    rw [Nat.mul_succ]
    exact le_trans_p ih (add_le_add_left_p (Nat.zero_le c) (c * _))

private theorem mul_le_mul_right_p {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact mul_le_mul_left_p c h

private theorem mul_le_mul_p {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  le_trans_p (mul_le_mul_right_p h1 c) (mul_le_mul_left_p b h2)

private theorem mul_lt_mul_right_p {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := mul_le_mul_right_p h c
  rw [mul_right_distrib_p, Nat.one_mul] at h1
  exact le_trans_p (add_le_add_left_p hc (a * c)) h1

/-- Theorem 1 (Exact Nat Square-Root Monotonicity: x * x <= y * y -> x <= y). -/
theorem nat_le_of_sq_le_sq {x y : Nat} (h : x * x ≤ y * y) : x ≤ y := by
  match Nat.le_total x y with
  | Or.inl hxy => exact hxy
  | Or.inr hyx =>
    match Nat.eq_or_lt_of_le hyx with
    | Or.inl heq => rw [heq]; exact Nat.le.refl
    | Or.inr hlt =>
      have hxpos : 0 < x := le_trans_p (Nat.succ_le_succ (Nat.zero_le y)) hlt
      have h1 : y * y ≤ y * x := mul_le_mul_left_p y hyx
      have h2 : y * x < x * x := mul_lt_mul_right_p hlt hxpos
      have h3 : y * y < x * x := le_trans_p (Nat.succ_le_succ h1) h2
      exact False.elim (Nat.lt_irrefl (x * x) (le_trans_p (Nat.succ_le_succ h) h3))

def sumArea : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => a * b + sumArea rest

def sumRows : List (Nat × Nat) → Nat
  | [] => 0
  | (a, _) :: rest => a + sumRows rest

def sumCols : List (Nat × Nat) → Nat
  | [] => 0
  | (_, b) :: rest => b + sumCols rest

def sumWire : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => (a + b) + sumWire rest

def allUnbalFree (s t : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: rest => (a ≤ s ∨ b ≤ t) ∧ allUnbalFree s t rest

def allNonemptyUnbalFree (s : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: rest => (1 ≤ a ∧ 1 ≤ b) ∧ (a ≤ s ∨ b ≤ s) ∧ allNonemptyUnbalFree s rest

def allEmlRectBound (rho lam : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: rest => rho * rho * (a * b) ≤ lam * lam ∧ allEmlRectBound rho lam rest

/-- Theorem 2 (AM-GM Inequality on Nat: 4 * a * b <= (a + b)^2). -/
theorem amgm_four_ab (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have hcase : ∀ u v : Nat, u ≤ v → 4 * (u * v) ≤ (u + v) * (u + v) := by
    intro u v huv
    have hex : ∃ d, v = u + d := by
      induction huv with
      | refl => exact ⟨0, rfl⟩
      | @step m _ ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, congrArg Nat.succ hd⟩
    rcases hex with ⟨d, rfl⟩
    have hl : 4 * (u * (u + d)) = 4 * (u * u) + 4 * (u * d) := by
      rw [Nat.left_distrib, Nat.left_distrib]
    have hr : (u + (u + d)) * (u + (u + d)) = (4 * (u * u) + 4 * (u * d)) + d * d := by
      have h2u : u + u = 2 * u := by rw [mul_right_distrib_p 1 1 u, Nat.one_mul]
      rw [← Nat.add_assoc u u d, h2u, mul_right_distrib_p (2 * u) d (2 * u + d),
          Nat.left_distrib (2 * u) (2 * u) d, Nat.left_distrib d (2 * u) d,
          ← mul_assoc_p (2 * u) 2 u, Nat.mul_comm (2 * u) 2, ← mul_assoc_p 2 2 u,
          mul_assoc_p 4 u u, mul_assoc_p 2 u d, Nat.mul_comm d (2 * u), mul_assoc_p 2 u d,
          ← Nat.add_assoc, Nat.add_assoc (4 * (u * u)),
          ← mul_right_distrib_p 2 2 (u * d)]
    rw [hl, hr]
    exact le_add_right_p _ _
  match Nat.le_total a b with
  | Or.inl h1 => exact hcase a b h1
  | Or.inr h2 => rw [Nat.mul_comm a b, Nat.add_comm a b]; exact hcase b a h2

/-- Theorem 3 (Exact Single-Rectangle Linear EML + AM-GM Wire Bound):
    From rho^2 * (a * b) <= lam^2 and 4 * a * b <= (a + b)^2,
    derive the exact linear inequality 2 * rho * (a * b) <= lam * (a + b). -/
theorem eml_linear_rect_wire_bound (a b rho lam : Nat)
    (heml : rho * rho * (a * b) ≤ lam * lam) :
    2 * rho * (a * b) ≤ lam * (a + b) := by
  have hsq_le : (rho * rho * (a * b)) * (4 * (a * b)) ≤ (lam * lam) * ((a + b) * (a + b)) :=
    mul_le_mul_p heml (amgm_four_ab a b)
  have hL : (2 * rho * (a * b)) * (2 * rho * (a * b)) = (rho * rho * (a * b)) * (4 * (a * b)) := by
    have h4 : 2 * 2 = 4 := rfl
    rw [mul_assoc_p (2 * rho) (a * b) (2 * rho * (a * b)),
        ← mul_assoc_p (a * b) (2 * rho) (a * b), Nat.mul_comm (a * b) (2 * rho),
        mul_assoc_p (2 * rho) (a * b) (a * b), ← mul_assoc_p (2 * rho) (2 * rho) ((a * b) * (a * b)),
        mul_assoc_p 2 rho (2 * rho), ← mul_assoc_p rho 2 rho, Nat.mul_comm rho 2,
        mul_assoc_p 2 rho rho, ← mul_assoc_p 2 2 (rho * rho), h4,
        mul_assoc_p 4 (rho * rho) ((a * b) * (a * b)),
        Nat.mul_comm 4 (rho * rho * ((a * b) * (a * b))),
        ← mul_assoc_p (rho * rho) (a * b) (a * b),
        mul_assoc_p (rho * rho * (a * b)) (a * b) 4, Nat.mul_comm (a * b) 4]
  have hR : (lam * (a + b)) * (lam * (a + b)) = (lam * lam) * ((a + b) * (a + b)) := by
    rw [mul_assoc_p lam (a + b) (lam * (a + b)), ← mul_assoc_p (a + b) lam (a + b),
        Nat.mul_comm (a + b) lam, mul_assoc_p lam (a + b) (a + b),
        ← mul_assoc_p lam lam ((a + b) * (a + b))]
  rw [← hL, ← hR] at hsq_le
  exact nat_le_of_sq_le_sq hsq_le

private theorem eml_linear_sumArea_le (rho lam : Nat) (rs : List (Nat × Nat))
    (heml : allEmlRectBound rho lam rs) :
    2 * rho * sumArea rs ≤ lam * sumWire rs := by
  induction rs with
  | nil => rw [sumArea, sumWire, Nat.mul_zero, Nat.mul_zero]; exact Nat.le.refl
  | cons p rest ih =>
    cases p with
    | mk a b =>
      rcases heml with ⟨hp, hrest⟩
      change 2 * rho * (a * b + sumArea rest) ≤ lam * ((a + b) + sumWire rest)
      rw [Nat.left_distrib, Nat.left_distrib]
      exact add_le_add_p (eml_linear_rect_wire_bound a b rho lam hp) (ih hrest)

/-- Theorem 4 (Global Linear Expander Mixing Wire Lower Bound):
    2 * rho * Z <= lam * W_0 (and symmetrically 2 * (1 - rho) * N_1 <= lam * W_1). -/
theorem eml_linear_cover_wire_lb (Z rho lam : Nat) (rs : List (Nat × Nat))
    (hcov : Z ≤ sumArea rs)
    (heml : allEmlRectBound rho lam rs) :
    2 * rho * Z ≤ lam * sumWire rs :=
  le_trans_p (mul_le_mul_left_p (2 * rho) hcov) (eml_linear_sumArea_le rho lam rs heml)

theorem sumWire_eq_rows_plus_cols (rs : List (Nat × Nat)) :
    sumWire rs = sumRows rs + sumCols rs := by
  induction rs with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk a b =>
      change (a + b) + sumWire rest = (a + sumRows rest) + (b + sumCols rest)
      rw [ih, Nat.add_assoc a b (sumRows rest + sumCols rest),
          ← Nat.add_assoc b (sumRows rest) (sumCols rest), Nat.add_comm b (sumRows rest),
          Nat.add_assoc (sumRows rest) b (sumCols rest), ← Nat.add_assoc a (sumRows rest)]

private theorem unbal_zarankiewicz_sumArea_le (s t : Nat) (rs : List (Nat × Nat))
    (hfree : allUnbalFree s t rs) :
    sumArea rs ≤ s * sumCols rs + t * sumRows rs := by
  induction rs with
  | nil => exact Nat.le.refl
  | cons p rest ih =>
    cases p with
    | mk a b =>
      rcases hfree with ⟨hab, hrest⟩
      have hrect : a * b ≤ s * b + t * a := by
        cases hab with
        | inl ha => exact le_trans_p (mul_le_mul_right_p ha b) (le_add_right_p (s * b) (t * a))
        | inr hb =>
          have h1 : a * b ≤ t * a := by rw [Nat.mul_comm t a]; exact mul_le_mul_left_p a hb
          rw [Nat.add_comm (s * b) (t * a)]; exact le_trans_p h1 (le_add_right_p (t * a) (s * b))
      change a * b + sumArea rest ≤ s * (b + sumCols rest) + t * (a + sumRows rest)
      rw [Nat.left_distrib s b (sumCols rest), Nat.left_distrib t a (sumRows rest),
          Nat.add_assoc (s * b) (s * sumCols rest), ← Nat.add_assoc (s * sumCols rest) (t * a),
          Nat.add_comm (s * sumCols rest) (t * a), Nat.add_assoc (t * a) (s * sumCols rest),
          ← Nat.add_assoc (s * b) (t * a)]
      exact add_le_add_p hrect (ih hrest)

/-- Theorem 5 (Exact Unbalanced K_{s+1, t+1}-Free Zarankiewicz Rectangle Cover Bound). -/
theorem unbal_zarankiewicz_cover_lb (Z s t : Nat) (rs : List (Nat × Nat))
    (hcov : Z ≤ sumArea rs)
    (hfree : allUnbalFree s t rs) :
    Z ≤ s * sumCols rs + t * sumRows rs :=
  le_trans_p hcov (unbal_zarankiewicz_sumArea_le s t rs hfree)

/-- Theorem 6 (Symmetric K_{s+1, s+1}-Free Zarankiewicz Wire Lower Bound: Z <= s * sumWire rs). -/
theorem sym_zarankiewicz_wire_lb (Z s : Nat) (rs : List (Nat × Nat))
    (hcov : Z ≤ sumArea rs)
    (hfree : allUnbalFree s s rs) :
    Z ≤ s * sumWire rs := by
  have h1 := unbal_zarankiewicz_cover_lb Z s s rs hcov hfree
  rw [← Nat.left_distrib s (sumCols rs) (sumRows rs), Nat.add_comm (sumCols rs) (sumRows rs),
      ← sumWire_eq_rows_plus_cols rs] at h1
  exact h1

private theorem nonempty_zarankiewicz_sumArea_le (s : Nat) (rs : List (Nat × Nat))
    (hfree : allNonemptyUnbalFree s rs) :
    sumArea rs + s * rs.length ≤ s * sumWire rs := by
  induction rs with
  | nil => exact Nat.le.refl
  | cons p rest ih =>
    cases p with
    | mk a b =>
      rcases hfree with ⟨⟨ha1, hb1⟩, hab, hrest⟩
      have hrect : a * b + s ≤ s * (a + b) := by
        rw [Nat.left_distrib s a b]
        cases hab with
        | inl ha =>
          have h1 : a * b ≤ s * b := mul_le_mul_right_p ha b
          have h2 : s ≤ s * a := by
            have hm := mul_le_mul_left_p s ha1; rw [Nat.mul_one] at hm; exact hm
          rw [Nat.add_comm (s * a) (s * b)]
          exact add_le_add_p h1 h2
        | inr hb =>
          have h1 : a * b ≤ s * a := by rw [Nat.mul_comm s a]; exact mul_le_mul_left_p a hb
          have h2 : s ≤ s * b := by
            have hm := mul_le_mul_left_p s hb1; rw [Nat.mul_one] at hm; exact hm
          exact add_le_add_p h1 h2
      change (a * b + sumArea rest) + s * (rest.length + 1) ≤ s * ((a + b) + sumWire rest)
      rw [Nat.mul_succ, Nat.left_distrib s (a + b) (sumWire rest),
          Nat.add_assoc (a * b) (sumArea rest) (s * rest.length + s),
          ← Nat.add_assoc (sumArea rest) (s * rest.length) s,
          Nat.add_comm (sumArea rest + s * rest.length) s,
          ← Nat.add_assoc (a * b) s (sumArea rest + s * rest.length)]
      exact add_le_add_p hrect (ih hrest)

/-- Theorem 7 (Sharpened Nonempty-Rectangle Zarankiewicz Bound: Z + s * |rs| <= s * sumWire rs). -/
theorem sharpened_nonempty_zarankiewicz_wire_lb (Z s : Nat) (rs : List (Nat × Nat))
    (hcov : Z ≤ sumArea rs)
    (hfree : allNonemptyUnbalFree s rs) :
    Z + s * rs.length ≤ s * sumWire rs :=
  le_trans_p (add_le_add_p hcov Nat.le.refl) (nonempty_zarankiewicz_sumArea_le s rs hfree)

end PaperXXVI.SpectralAndZarankiewiczWire
