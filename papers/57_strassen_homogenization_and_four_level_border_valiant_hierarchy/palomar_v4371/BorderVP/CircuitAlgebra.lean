module

public import BorderVP.Defs

@[expose] public section

namespace BorderVP

open MvPolynomial

variable {R S σ τ υ A B : Type*} {n : ℕ}

def Ref.subst (φ : Projection S σ τ) (f : R → S) : Ref R σ n → Ref S τ n
  | .var i => (φ i).elim Ref.var Ref.const
  | .const r => .const (f r)
  | .gate i => .gate i

def Program.subst (φ : Projection S σ τ) (f : R → S) :
    {n : ℕ} → Program R σ n → Program S τ n
  | _, .nil => .nil
  | _, .snoc p op a b => .snoc (p.subst φ f) op (a.subst φ f) (b.subst φ f)

def Circuit.subst (c : Circuit R σ n) (φ : Projection S σ τ) (f : R → S) : Circuit S τ n :=
  ⟨c.program.subst φ f, c.output.subst φ f⟩

def Circuit.mapConstants (c : Circuit R σ n) (f : R → S) : Circuit S σ n :=
  c.subst Sum.inl f

def Projection.comp (ψ : Projection R τ υ) (φ : Projection R σ τ) : Projection R σ υ :=
  fun i => (φ i).elim ψ Sum.inr

def Projection.mapScalars (f : R → S) (φ : Projection R σ τ) : Projection S σ τ :=
  fun i => (φ i).map id f

theorem Projection.comp_hom [CommSemiring R] (ψ : Projection R τ υ) (φ : Projection R σ τ)
    (p : MvPolynomial σ R) : (ψ.comp φ).hom p = ψ.hom (φ.hom p) := by
  have h : (ψ.comp φ).hom = ψ.hom.comp φ.hom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [Projection.hom]
    · intro i
      cases hφ : φ i <;> simp [Projection.comp, Projection.hom, hφ]
  exact congrArg (fun f => f p) h

theorem Projection.map_hom [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (φ : Projection R σ τ) (p : MvPolynomial σ R) :
    MvPolynomial.map f (φ.hom p) = (φ.mapScalars f).hom (MvPolynomial.map f p) := by
  have h : (MvPolynomial.map f).comp φ.hom = (φ.mapScalars f).hom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [Projection.hom]
    · intro i
      cases hφ : φ i <;> simp [Projection.mapScalars, Projection.hom, hφ]
  exact congrArg (fun g => g p) h

private theorem Ref.read_subst (φ : Projection S σ τ) (f : R → S)
    (s : S → A) (x : τ → A) (w : Fin n → A) (r : Ref R σ n) :
    (r.subst φ f).read s x w = r.read (s ∘ f) (fun i => (φ i).elim x s) w := by
  cases r with
  | var i => cases h : φ i <;> simp [Ref.subst, Ref.read, h]
  | const | gate => rfl

private theorem Program.run_subst [Ring A] (φ : Projection S σ τ) (f : R → S)
    (s : S → A) (x : τ → A) (p : Program R σ n) :
    (p.subst φ f).run s x = p.run (s ∘ f) (fun i => (φ i).elim x s) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp only [Program.subst, Program.run, ih, Ref.read_subst]

theorem Circuit.eval_subst [Ring A] (c : Circuit R σ n) (φ : Projection S σ τ)
    (f : R → S) (s : S → A) (x : τ → A) :
    (c.subst φ f).eval s x = c.eval (s ∘ f) (fun i => (φ i).elim x s) := by
  simp only [Circuit.eval, Circuit.subst, Program.run_subst, Ref.read_subst]

private theorem Ref.read_hom [Ring A] [Ring B] (h : A →+* B) (s : R → A) (x : σ → A)
    (w : Fin n → A) (r : Ref R σ n) :
    h (r.read s x w) = r.read (h ∘ s) (h ∘ x) (h ∘ w) := by cases r <;> rfl

private theorem Program.run_hom [Ring A] [Ring B] (h : A →+* B) (s : R → A) (x : σ → A)
    (p : Program R σ n) : h ∘ p.run s x = p.run (h ∘ s) (h ∘ x) := by
  induction p with
  | nil => funext j; exact j.elim0
  | snoc p op a b ih =>
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Function.comp_apply, Program.run, Fin.lastCases_last]
      cases op <;> simp [BinOp.apply, Ref.read_hom, ih]
    · simpa [Program.run, Function.comp_def] using congrFun ih i

theorem Circuit.eval_hom [Ring A] [Ring B] (c : Circuit R σ n) (h : A →+* B)
    (s : R → A) (x : σ → A) : h (c.eval s x) = c.eval (h ∘ s) (h ∘ x) := by
  simp only [Circuit.eval, Ref.read_hom, Program.run_hom]

theorem Circuit.map_polynomial [CommRing R] [CommRing S] (c : Circuit R σ n) (f : R →+* S) :
    (c.mapConstants f).polynomial = MvPolynomial.map f c.polynomial := by
  rw [Circuit.mapConstants, Circuit.polynomial, Circuit.eval_subst, Circuit.polynomial,
    Circuit.eval_hom]
  congr 1 <;> funext i <;> simp

theorem Circuit.project_polynomial [CommRing R] (c : Circuit R σ n) (φ : Projection R σ τ) :
    (c.subst φ id).polynomial = φ.hom c.polynomial := by
  rw [Circuit.polynomial, Circuit.eval_subst, Circuit.polynomial, Circuit.eval_hom]
  congr 1 <;> funext i <;> simp [Projection.hom]

theorem Computes.mono [CommRing R] {s t : ℕ} {p : MvPolynomial σ R}
    (h : Computes s p) (hst : s ≤ t) : Computes t p := by
  obtain ⟨m, hm, c, hc⟩ := h
  exact ⟨m, hm.trans hst, c, hc⟩

theorem Computes.project [CommRing R] {s : ℕ} {p : MvPolynomial σ R}
    (h : Computes s p) (φ : Projection R σ τ) : Computes s (φ.hom p) := by
  obtain ⟨m, hm, c, rfl⟩ := h
  exact ⟨m, hm, c.subst φ id, c.project_polynomial φ⟩

theorem Computes.map [CommRing R] [CommRing S] {s : ℕ} {p : MvPolynomial σ R}
    (h : Computes s p) (f : R →+* S) : Computes s (MvPolynomial.map f p) := by
  obtain ⟨m, hm, c, rfl⟩ := h
  exact ⟨m, hm, c.mapConstants f, c.map_polynomial f⟩

theorem Computes.const [CommRing R] (r : R) : Computes 0 (MvPolynomial.C r : MvPolynomial σ R) :=
  ⟨0, le_rfl, ⟨.nil, .const r⟩, rfl⟩

theorem Computes.var [CommRing R] (i : σ) : Computes 0 (MvPolynomial.X i : MvPolynomial σ R) :=
  ⟨0, le_rfl, ⟨.nil, .var i⟩, rfl⟩

end BorderVP

end
