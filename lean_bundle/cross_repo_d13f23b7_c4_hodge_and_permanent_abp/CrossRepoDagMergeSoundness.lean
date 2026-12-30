/-
  Track 2 Core D: Cross-Repository DAG Merge & Namespace-Prefix Isolation Soundness.
  Zero explicit imports (implicit `Init` only), literal `[]` axiom footprint.
  Formalizes kernel-environment DAG merging across two independent formalizations
  `E₁, E₂` sharing a closed base prefix `inB` (e.g. `Init + Mathlib d13f23b7`):
    1. Injective namespace-prefix isolation (`PrefixMap`) fixing `inB` pointwise
       preserves base agreement, base closure, well-formedness, acyclicity, and axioms.
    2. Deduplicated union `mergeEnv E₁ E₂` extends both `E₁` and `E₂`, preserves every
       declaration's type and monotone typing judgment, is strictly acyclic via path
       confinement, and introduces zero new axioms beyond `axioms(E₁) ∪ axioms(E₂)`.
    3. Planted-fault countermodel proves non-base collision breaks type preservation.
-/

namespace OvernightDualTrack.CrossRepoDagMergeSoundness

structure Decl (Name Ty : Type) where
  ty : Ty
  isAxiom : Bool
  dep : Name → Prop

structure Env (Name Ty : Type) where lookup : Name → Option (Decl Name Ty)

def Edge {Name Ty : Type} (E : Env Name Ty) (u v : Name) : Prop := ∃ d, E.lookup u = some d ∧ d.dep v

inductive PathPlus {Name : Type} (R : Name → Name → Prop) : Name → Name → Prop where
  | single {u v : Name} : R u v → PathPlus R u v
  | step {u v w : Name} : R u v → PathPlus R v w → PathPlus R u w

def Acyclic {Name Ty : Type} (E : Env Name Ty) : Prop := ∀ u, PathPlus (Edge E) u u → False
def WellFormed {Name Ty : Type} (E : Env Name Ty) : Prop := ∀ u d v, E.lookup u = some d → d.dep v → ∃ dv, E.lookup v = some dv
def ClosedIn {Name Ty : Type} (E : Env Name Ty) (inB : Name → Bool) : Prop := ∀ u d v, inB u = true → E.lookup u = some d → d.dep v → inB v = true
def AgreeOnBase {Name Ty : Type} (E₁ E₂ : Env Name Ty) (inB : Name → Bool) : Prop := ∀ u, inB u = true → E₁.lookup u = E₂.lookup u
def DisjointOutsideBase {Name Ty : Type} (E₁ E₂ : Env Name Ty) (inB : Name → Bool) : Prop := ∀ u, inB u = false → E₁.lookup u = none ∨ E₂.lookup u = none
def Extends {Name Ty : Type} (E E' : Env Name Ty) : Prop := ∀ u d, E.lookup u = some d → E'.lookup u = some d
def IsAxiom {Name Ty : Type} (E : Env Name Ty) (u : Name) : Prop := ∃ d, E.lookup u = some d ∧ d.isAxiom = true

structure MonotoneTyping (Name Ty : Type) where
  HasType : Env Name Ty → Name → Ty → Prop
  mono : ∀ E E', Extends E E' → ∀ u t, HasType E u t → HasType E' u t

def mergeEnv {Name Ty : Type} (E₁ E₂ : Env Name Ty) : Env Name Ty :=
  ⟨fun u => match E₁.lookup u with | some d => some d | none => E₂.lookup u⟩

structure PrefixMap (Name : Type) (inB : Name → Bool) where
  encode : Name → Name
  decode : Name → Option Name
  fix_base : ∀ u, inB u = true → encode u = u
  decode_encode : ∀ u, decode (encode u) = some u
  encode_decode : ∀ v u, decode v = some u → encode u = v
  outside_pres : ∀ u, inB u = false → inB (encode u) = false

theorem prefix_encode_injective {Name : Type} {inB : Name → Bool}
    (pm : PrefixMap Name inB) {u₁ u₂ : Name} (h : pm.encode u₁ = pm.encode u₂) : u₁ = u₂ := by
  have h1 := pm.decode_encode u₁; rw [h] at h1
  exact Option.some.inj (Eq.trans h1.symm (pm.decode_encode u₂))

def renameDecl {Name Ty : Type} {inB : Name → Bool}
    (pm : PrefixMap Name inB) (d : Decl Name Ty) : Decl Name Ty :=
  { ty := d.ty, isAxiom := d.isAxiom, dep := fun v => ∃ w, d.dep w ∧ pm.encode w = v }

def renameEnv {Name Ty : Type} (inB : Name → Bool)
    (pm : PrefixMap Name inB) (E : Env Name Ty) : Env Name Ty :=
  ⟨fun v => match inB v with
    | true => E.lookup v
    | false => match pm.decode v with
      | none => none
      | some u => match E.lookup u with
        | none => none | some d => some (renameDecl pm d)⟩

private theorem renameEnv_base {Name Ty : Type} {inB : Name → Bool}
    (pm : PrefixMap Name inB) (E : Env Name Ty) {v : Name} (hb : inB v = true) :
    (renameEnv inB pm E).lookup v = E.lookup v := by
  change (match inB v with | true => E.lookup v | false => _) = E.lookup v; rw [hb]

private theorem renameEnv_nonbase {Name Ty : Type} {inB : Name → Bool}
    (pm : PrefixMap Name inB) (E : Env Name Ty) {v : Name} (hb : inB v = false) :
    (renameEnv inB pm E).lookup v = match pm.decode v with
      | none => none | some u => match E.lookup u with
        | none => none | some d => some (renameDecl pm d) := by
  change (match inB v with | true => E.lookup v | false => _) = _; rw [hb]

theorem renameEnv_lookup_encode {Name Ty : Type} {inB : Name → Bool}
    (pm : PrefixMap Name inB) (E : Env Name Ty) {u : Name} {d : Decl Name Ty}
    (hE : E.lookup u = some d) :
    ∃ d', (renameEnv inB pm E).lookup (pm.encode u) = some d' ∧
          d'.ty = d.ty ∧ d'.isAxiom = d.isAxiom := by
  cases hb : inB u with
  | true => rw [pm.fix_base u hb, renameEnv_base pm E hb, hE]; exact ⟨d, rfl, rfl, rfl⟩
  | false =>
    rw [renameEnv_nonbase pm E (pm.outside_pres u hb), pm.decode_encode u]
    dsimp only; rw [hE]; exact ⟨renameDecl pm d, rfl, rfl, rfl⟩

private theorem renameEnv_edge_pullback {Name Ty : Type} {inB : Name → Bool}
    (pm : PrefixMap Name inB) (E : Env Name Ty) (hCl : ClosedIn E inB)
    {v₁ v₂ : Name} (hEdge : Edge (renameEnv inB pm E) v₁ v₂) :
    ∃ u₁ u₂, pm.encode u₁ = v₁ ∧ pm.encode u₂ = v₂ ∧ Edge E u₁ u₂ := by
  match hEdge with
  | ⟨d', hL, hDep⟩ =>
    cases hb : inB v₁ with
    | true =>
      rw [renameEnv_base pm E hb] at hL
      exact ⟨v₁, v₂, pm.fix_base v₁ hb, pm.fix_base v₂ (hCl v₁ d' v₂ hb hL hDep), ⟨d', hL, hDep⟩⟩
    | false =>
      rw [renameEnv_nonbase pm E hb] at hL
      cases hdec : pm.decode v₁ with
      | none => rw [hdec] at hL; cases hL
      | some u₁ =>
        rw [hdec] at hL; dsimp only at hL
        cases hEu : E.lookup u₁ with
        | none => rw [hEu] at hL; cases hL
        | some d =>
          rw [hEu] at hL; dsimp only at hL; rw [← Option.some.inj hL] at hDep
          match hDep with
          | ⟨u₂, hdu, henc2⟩ => exact ⟨u₁, u₂, pm.encode_decode v₁ u₁ hdec, henc2, ⟨d, hEu, hdu⟩⟩

private theorem renameEnv_path_pullback {Name Ty : Type} {inB : Name → Bool}
    (pm : PrefixMap Name inB) (E : Env Name Ty) (hCl : ClosedIn E inB) :
    ∀ {v₁ v₂ : Name}, PathPlus (Edge (renameEnv inB pm E)) v₁ v₂ →
      ∀ u₁, pm.encode u₁ = v₁ → ∃ u₂, pm.encode u₂ = v₂ ∧ PathPlus (Edge E) u₁ u₂
  | _, _, PathPlus.single hE, u₁, h1 => by
    match renameEnv_edge_pullback pm E hCl hE with
    | ⟨a₁, a₂, ha1, ha2, hEdge⟩ =>
      rw [prefix_encode_injective pm (Eq.trans h1 ha1.symm)]
      exact ⟨a₂, ha2, PathPlus.single hEdge⟩
  | _, _, PathPlus.step hE hRest, u₁, h1 => by
    match renameEnv_edge_pullback pm E hCl hE with
    | ⟨a₁, a₂, ha1, ha2, hEdge⟩ =>
      match renameEnv_path_pullback pm E hCl hRest a₂ ha2 with
      | ⟨u₃, h3, hP⟩ =>
        rw [prefix_encode_injective pm (Eq.trans h1 ha1.symm)]
        exact ⟨u₃, h3, PathPlus.step hEdge hP⟩

theorem renameEnv_preserves_invariants {Name Ty : Type} {inB : Name → Bool}
    (pm : PrefixMap Name inB) (E : Env Name Ty)
    (hWF : WellFormed E) (hCl : ClosedIn E inB) (hAc : Acyclic E) :
    WellFormed (renameEnv inB pm E) ∧ ClosedIn (renameEnv inB pm E) inB ∧
    Acyclic (renameEnv inB pm E) ∧
    (∀ v, IsAxiom (renameEnv inB pm E) v → ∃ u, pm.encode u = v ∧ IsAxiom E u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v₁ d' v₂ hL hDep
    match renameEnv_edge_pullback pm E hCl ⟨d', hL, hDep⟩ with
    | ⟨u₁, u₂, _, h2, ⟨d₁, hEu1, hdu⟩⟩ =>
      match hWF u₁ d₁ u₂ hEu1 hdu with
      | ⟨d₂, hEu2⟩ => match renameEnv_lookup_encode pm E hEu2 with
        | ⟨d₂', hL2, _, _⟩ => rw [← h2]; exact ⟨d₂', hL2⟩
  · intro v₁ d' v₂ hb hL hDep
    rw [renameEnv_base pm E hb] at hL; exact hCl v₁ d' v₂ hb hL hDep
  · intro v hCyc
    cases hCyc with
    | single hE => match renameEnv_edge_pullback pm E hCl hE with
      | ⟨u₁, u₂, h1, h2, hEdge⟩ =>
        rw [← prefix_encode_injective pm (Eq.trans h1 h2.symm)] at hEdge
        exact hAc u₁ (PathPlus.single hEdge)
    | step hE hRest => match renameEnv_edge_pullback pm E hCl hE with
      | ⟨u₁, u₂, h1, h2, hEdge⟩ => match renameEnv_path_pullback pm E hCl hRest u₂ h2 with
        | ⟨u₃, h3, hP⟩ =>
          rw [prefix_encode_injective pm (Eq.trans h3 h1.symm)] at hP
          exact hAc u₁ (PathPlus.step hEdge hP)
  · intro v ⟨d', hL, hAx⟩
    cases hb : inB v with
    | true => rw [renameEnv_base pm E hb] at hL; exact ⟨v, pm.fix_base v hb, ⟨d', hL, hAx⟩⟩
    | false =>
      rw [renameEnv_nonbase pm E hb] at hL
      cases hdec : pm.decode v with
      | none => rw [hdec] at hL; cases hL
      | some u =>
        rw [hdec] at hL; dsimp only at hL
        cases hEu : E.lookup u with
        | none => rw [hEu] at hL; cases hL
        | some d =>
          rw [hEu] at hL; dsimp only at hL; rw [← Option.some.inj hL] at hAx
          exact ⟨u, pm.encode_decode v u hdec, ⟨d, hEu, hAx⟩⟩

theorem merge_extends_both {Name Ty : Type} {inB : Name → Bool}
    (E₁ E₂ : Env Name Ty) (hAg : AgreeOnBase E₁ E₂ inB) (hDis : DisjointOutsideBase E₁ E₂ inB) :
    Extends E₁ (mergeEnv E₁ E₂) ∧ Extends E₂ (mergeEnv E₁ E₂) := by
  refine ⟨fun u d h1 => ?_, fun u d h2 => ?_⟩
  · change (match E₁.lookup u with | some x => some x | none => E₂.lookup u) = some d; rw [h1]
  · change (match E₁.lookup u with | some x => some x | none => E₂.lookup u) = some d
    cases hb : inB u with
    | true => rw [hAg u hb, h2]
    | false => cases hDis u hb with
      | inl hN1 => rw [hN1, h2] | inr hN2 => rw [hN2] at h2; cases h2

private theorem path_confined_ext {Name Ty : Type} (E M : Env Name Ty)
    (hWF : WellFormed E) (hExt : Extends E M) :
    ∀ {u w : Name}, PathPlus (Edge M) u w → (∃ d, E.lookup u = some d) → PathPlus (Edge E) u w
  | u, _, PathPlus.single ⟨_, hM, hDep⟩, ⟨d, hE⟩ => by
    rw [hExt u d hE] at hM; rw [← Option.some.inj hM] at hDep; exact PathPlus.single ⟨d, hE, hDep⟩
  | u, _, PathPlus.step ⟨_, hM, hDep⟩ hRest, ⟨d, hE⟩ => by
    rw [hExt u d hE] at hM; rw [← Option.some.inj hM] at hDep
    exact PathPlus.step ⟨d, hE, hDep⟩ (path_confined_ext E M hWF hExt hRest (hWF u d _ hE hDep))

theorem mergeEnv_soundness {Name Ty : Type} {inB : Name → Bool}
    (E₁ E₂ : Env Name Ty) (J : MonotoneTyping Name Ty)
    (hWF1 : WellFormed E₁) (hWF2 : WellFormed E₂)
    (hAg : AgreeOnBase E₁ E₂ inB) (hDis : DisjointOutsideBase E₁ E₂ inB)
    (hAc1 : Acyclic E₁) (hAc2 : Acyclic E₂) :
    Acyclic (mergeEnv E₁ E₂) ∧ WellFormed (mergeEnv E₁ E₂) ∧
    (∀ u t, J.HasType E₁ u t → J.HasType (mergeEnv E₁ E₂) u t) ∧
    (∀ u t, J.HasType E₂ u t → J.HasType (mergeEnv E₁ E₂) u t) ∧
    (∀ u, IsAxiom (mergeEnv E₁ E₂) u → IsAxiom E₁ u ∨ IsAxiom E₂ u) := by
  have hExt := merge_extends_both E₁ E₂ hAg hDis
  refine ⟨?_, ?_, (fun u t h => J.mono E₁ _ hExt.1 u t h), (fun u t h => J.mono E₂ _ hExt.2 u t h), ?_⟩
  · intro u hCyc
    cases h1 : E₁.lookup u with
    | some d₁ => exact hAc1 u (path_confined_ext E₁ _ hWF1 hExt.1 hCyc ⟨d₁, h1⟩)
    | none => cases h2 : E₂.lookup u with
      | some d₂ => exact hAc2 u (path_confined_ext E₂ _ hWF2 hExt.2 hCyc ⟨d₂, h2⟩)
      | none =>
        have hNone : ∀ v, Edge (mergeEnv E₁ E₂) u v → False := fun _ ⟨d, hM, _⟩ => by
          change (match E₁.lookup u with | some x => some x | none => E₂.lookup u) = some d at hM
          rw [h1, h2] at hM; cases hM
        cases hCyc with | single hE => exact hNone _ hE | step hE _ => exact hNone _ hE
  · intro u d v hM hDep
    change (match E₁.lookup u with | some x => some x | none => E₂.lookup u) = some d at hM
    cases h1 : E₁.lookup u with
    | some d₁ =>
      rw [h1] at hM; dsimp only at hM; rw [← Option.some.inj hM] at hDep
      match hWF1 u d₁ v h1 hDep with | ⟨dv, h1v⟩ => exact ⟨dv, hExt.1 v dv h1v⟩
    | none =>
      rw [h1] at hM; dsimp only at hM
      match hWF2 u d v hM hDep with | ⟨dv, h2v⟩ => exact ⟨dv, hExt.2 v dv h2v⟩
  · intro u ⟨d, hM, hAx⟩
    change (match E₁.lookup u with | some x => some x | none => E₂.lookup u) = some d at hM
    cases h1 : E₁.lookup u with
    | some d₁ => rw [h1] at hM; dsimp only at hM; rw [← Option.some.inj hM] at hAx; exact Or.inl ⟨d₁, h1, hAx⟩
    | none => rw [h1] at hM; dsimp only at hM; exact Or.inr ⟨d, hM, hAx⟩

theorem prefixed_cross_repo_merge_sound {Name Ty : Type} {inB : Name → Bool}
    (E₁ E₂ : Env Name Ty) (pm₁ pm₂ : PrefixMap Name inB) (J : MonotoneTyping Name Ty)
    (hWF1 : WellFormed E₁) (hWF2 : WellFormed E₂) (hCl1 : ClosedIn E₁ inB) (hCl2 : ClosedIn E₂ inB)
    (hAg : AgreeOnBase E₁ E₂ inB) (hAc1 : Acyclic E₁) (hAc2 : Acyclic E₂)
    (hDisDec : ∀ v, inB v = false → pm₁.decode v = none ∨ pm₂.decode v = none) :
    let R₁ := renameEnv inB pm₁ E₁; let R₂ := renameEnv inB pm₂ E₂; let M := mergeEnv R₁ R₂
    Acyclic M ∧ WellFormed M ∧
    (∀ u d, E₁.lookup u = some d → ∃ d', M.lookup (pm₁.encode u) = some d' ∧ d'.ty = d.ty) ∧
    (∀ u d, E₂.lookup u = some d → ∃ d', M.lookup (pm₂.encode u) = some d' ∧ d'.ty = d.ty) ∧
    (∀ u t, J.HasType R₁ u t → J.HasType M u t) ∧ (∀ u t, J.HasType R₂ u t → J.HasType M u t) ∧
    (∀ v, IsAxiom M v → (∃ u, pm₁.encode u = v ∧ IsAxiom E₁ u) ∨ (∃ u, pm₂.encode u = v ∧ IsAxiom E₂ u)) := by
  have hI1 := renameEnv_preserves_invariants pm₁ E₁ hWF1 hCl1 hAc1
  have hI2 := renameEnv_preserves_invariants pm₂ E₂ hWF2 hCl2 hAc2
  have hAgR : AgreeOnBase (renameEnv inB pm₁ E₁) (renameEnv inB pm₂ E₂) inB := fun u hb => by
    rw [renameEnv_base pm₁ E₁ hb, renameEnv_base pm₂ E₂ hb, hAg u hb]
  have hDisR : DisjointOutsideBase (renameEnv inB pm₁ E₁) (renameEnv inB pm₂ E₂) inB := fun v hnb =>
    match hDisDec v hnb with
    | Or.inl hN1 => Or.inl (by rw [renameEnv_nonbase pm₁ E₁ hnb, hN1])
    | Or.inr hN2 => Or.inr (by rw [renameEnv_nonbase pm₂ E₂ hnb, hN2])
  have hExt := merge_extends_both _ _ hAgR hDisR
  have hS := mergeEnv_soundness _ _ J hI1.1 hI2.1 hAgR hDisR hI1.2.2.1 hI2.2.2.1
  refine ⟨hS.1, hS.2.1, ?_, ?_, hS.2.2.1, hS.2.2.2.1, ?_⟩
  · intro u d h1; match renameEnv_lookup_encode pm₁ E₁ h1 with | ⟨d', hL, hTy, _⟩ => exact ⟨d', hExt.1 _ d' hL, hTy⟩
  · intro u d h2; match renameEnv_lookup_encode pm₂ E₂ h2 with | ⟨d', hL, hTy, _⟩ => exact ⟨d', hExt.2 _ d' hL, hTy⟩
  · intro v hAx; cases hS.2.2.2.2 v hAx with | inl h1 => exact Or.inl (hI1.2.2.2 v h1) | inr h2 => exact Or.inr (hI2.2.2.2 v h2)

def RenamingEquivariant {Name Ty : Type} (inB : Name → Bool) (J : MonotoneTyping Name Ty) : Prop :=
  ∀ (pm : PrefixMap Name inB) (E : Env Name Ty), ClosedIn E inB → ∀ u t, J.HasType E u t → J.HasType (renameEnv inB pm E) (pm.encode u) t

theorem end_to_end_prefixed_typing_transfer {Name Ty : Type} {inB : Name → Bool}
    (E₁ E₂ : Env Name Ty) (pm₁ pm₂ : PrefixMap Name inB) (J : MonotoneTyping Name Ty)
    (hEqv : RenamingEquivariant inB J) (hWF1 : WellFormed E₁) (hWF2 : WellFormed E₂)
    (hCl1 : ClosedIn E₁ inB) (hCl2 : ClosedIn E₂ inB) (hAg : AgreeOnBase E₁ E₂ inB)
    (hAc1 : Acyclic E₁) (hAc2 : Acyclic E₂) (hDisDec : ∀ v, inB v = false → pm₁.decode v = none ∨ pm₂.decode v = none) :
    let M := mergeEnv (renameEnv inB pm₁ E₁) (renameEnv inB pm₂ E₂)
    (∀ u t, J.HasType E₁ u t → J.HasType M (pm₁.encode u) t) ∧ (∀ u t, J.HasType E₂ u t → J.HasType M (pm₂.encode u) t) := by
  have hS := prefixed_cross_repo_merge_sound E₁ E₂ pm₁ pm₂ J hWF1 hWF2 hCl1 hCl2 hAg hAc1 hAc2 hDisDec
  exact ⟨fun u t h => hS.2.2.2.2.1 _ t (hEqv pm₁ E₁ hCl1 u t h), fun u t h => hS.2.2.2.2.2.1 _ t (hEqv pm₂ E₂ hCl2 u t h)⟩

theorem merge_collision_type_overwrite_countermodel :
    ∃ (E₁ E₂ : Env Nat Nat) (d₂ : Decl Nat Nat),
      WellFormed E₁ ∧ WellFormed E₂ ∧ Acyclic E₁ ∧ Acyclic E₂ ∧
      E₂.lookup Nat.zero = some d₂ ∧ (∀ dM, (mergeEnv E₁ E₂).lookup Nat.zero = some dM → dM.ty ≠ d₂.ty) := by
  let d1 : Decl Nat Nat := { ty := Nat.zero, isAxiom := false, dep := fun _ => False }
  let d2 : Decl Nat Nat := { ty := Nat.succ Nat.zero, isAxiom := false, dep := fun _ => False }
  let E1 : Env Nat Nat := ⟨fun n => match n with | Nat.zero => some d1 | Nat.succ _ => none⟩
  let E2 : Env Nat Nat := ⟨fun n => match n with | Nat.zero => some d2 | Nat.succ _ => none⟩
  have noE1 : ∀ u v, Edge E1 u v → False := fun u _ ⟨d, hL, hD⟩ => by
    cases u with | zero => rw [← Option.some.inj hL] at hD; exact hD | succ _ => cases hL
  have noE2 : ∀ u v, Edge E2 u v → False := fun u _ ⟨d, hL, hD⟩ => by
    cases u with | zero => rw [← Option.some.inj hL] at hD; exact hD | succ _ => cases hL
  refine ⟨E1, E2, d2, (fun u d v hL hD => False.elim (noE1 u v ⟨d, hL, hD⟩)),
    (fun u d v hL hD => False.elim (noE2 u v ⟨d, hL, hD⟩)),
    (fun _ hP => match hP with | .single h => noE1 _ _ h | .step h _ => noE1 _ _ h),
    (fun _ hP => match hP with | .single h => noE2 _ _ h | .step h _ => noE2 _ _ h), rfl, ?_⟩
  intro dM hM hTy; rw [← Option.some.inj hM] at hTy; cases hTy

end OvernightDualTrack.CrossRepoDagMergeSoundness
