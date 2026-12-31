module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

public section

open scoped Matrix

namespace LiuV3Spine.Thm25_7Dispatch

/-- Every subgroup `H ≤ S_3` of cardinality 2 equals `zpowers τ` for a transposition `τ`. -/
theorem s3_order2_subgroup_eq_zpowers (H : Subgroup (Equiv.Perm (Fin 3)))
    (hcard : Nat.card H = 2) :
    H = Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ∨
    H = Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2) ∨
    H = Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have : IsCyclic H := isCyclic_of_prime_card hcard
  obtain ⟨⟨g, hgH⟩, hgen⟩ := IsCyclic.exists_generator (α := H)
  have hord : orderOf g = 2 := by
    have hordH : orderOf (⟨g, hgH⟩ : H) = 2 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hgen, hcard]
    simpa [Subgroup.orderOf_mk] using hordH
  have hg_ne1 : g ≠ 1 := by intro h; subst h; simp at hord
  have hg_sq : g ^ 2 = 1 := hord ▸ pow_orderOf_eq_one g
  have hH_eq : H = Subgroup.zpowers g := by
    ext x; refine ⟨fun hx => ?_, fun ⟨n, hn⟩ => hn ▸ Subgroup.zpow_mem H hgH n⟩
    rcases hgen ⟨x, hx⟩ with ⟨n, hn⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hg_cases : g = Equiv.swap 0 1 ∨ g = Equiv.swap 0 2 ∨ g = Equiv.swap 1 2 := by
    revert hg_ne1 hg_sq; fin_cases g <;> decide
  rcases hg_cases with rfl | rfl | rfl
  · exact Or.inl hH_eq
  · exact Or.inr (Or.inl hH_eq)
  · exact Or.inr (Or.inr hH_eq)

/-- `Theorem 25.7` Proof (`liuxiv:2612.0205v3`, p. 525): all order-2 subgroups of `S_3` are conjugate. -/
theorem s3_order2_subgroups_conjugate (H₁ H₂ : Subgroup (Equiv.Perm (Fin 3)))
    (h1 : Nat.card H₁ = 2) (h2 : Nat.card H₂ = 2) :
    ∃ g : Equiv.Perm (Fin 3), H₂ = H₁.map (MulAut.conj g).toMonoidHom := by
  have hmap : ∀ (g τ : Equiv.Perm (Fin 3)),
      (Subgroup.zpowers τ).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (g * τ * g⁻¹) :=
    fun g τ => by rw [MonoidHom.map_zpowers]; rfl
  suffices h01 : ∀ H : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = 2 →
      ∃ g, H = (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).map (MulAut.conj g).toMonoidHom by
    obtain ⟨g₁, rfl⟩ := h01 H₁ h1; obtain ⟨g₂, rfl⟩ := h01 H₂ h2
    refine ⟨g₂ * g₁⁻¹, ?_⟩; rw [Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply, mul_assoc]
  intro H hH
  rcases s3_order2_subgroup_eq_zpowers H hH with rfl | rfl | rfl
  · refine ⟨1, ?_⟩; rw [hmap]; simp
  · refine ⟨Equiv.swap 1 2, ?_⟩; rw [hmap]
    exact congrArg Subgroup.zpowers
      (by decide : Equiv.swap (0 : Fin 3) 2 = Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹)
  · refine ⟨Equiv.swap 0 2, ?_⟩; rw [hmap]
    exact congrArg Subgroup.zpowers
      (by decide : Equiv.swap (1 : Fin 3) 2 = Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹)

private theorem cartan_aut_row_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (θ : Equiv.Perm (Fin n))
    (hθ : ∀ i j : Fin n, M (θ i) (θ j) = M i j) (i : Fin n) :
    (∑ j : Fin n, M (θ i) j) = ∑ j : Fin n, M i j := by
  calc (∑ j : Fin n, M (θ i) j) = ∑ j : Fin n, M (θ i) (θ j) :=
        (Equiv.sum_comp θ (fun j => M (θ i) j)).symm
    _ = ∑ j : Fin n, M i j := Finset.sum_congr rfl fun j _ => hθ i j

private theorem perm_apply_ne {n : ℕ} {θ : Equiv.Perm (Fin n)} {i j y : Fin n}
    (hij : i ≠ j) (hj : θ j = y) : θ i ≠ y :=
  fun h => hij (θ.injective (h.trans hj.symm))

/-- Structural proof that `Aut(E_7) = {1}` via unique degree-3 vertex `3` and branch lengths `1,2,3`. -/
theorem cartan_E7_aut_eq_one (θ : Equiv.Perm (Fin 7))
    (hθ : ∀ i j : Fin 7, CartanMatrix.E 7 (θ i) (θ j) = CartanMatrix.E 7 i j) : θ = 1 := by
  have hrow := cartan_aut_row_sum (CartanMatrix.E 7) θ hθ
  have h3 : θ 3 = 3 := by have hr := hrow 3; generalize θ 3 = x at hr; revert hr; fin_cases x <;> decide
  have h1 : θ 1 = 1 := by
    have hr := hrow 1; have ha := hθ 1 3; rw [h3] at ha
    generalize θ 1 = x at hr ha; revert hr ha; fin_cases x <;> decide
  have h2 : θ 2 = 2 := by
    have hr := hrow 2; have ha := hθ 2 3; rw [h3] at ha; have hr0 := hrow 0; have ha0 := hθ 0 2
    generalize θ 2 = x at hr ha ha0; generalize θ 0 = y at hr0 ha0
    revert hr ha hr0 ha0; fin_cases x <;> fin_cases y <;> decide
  have h0 : θ 0 = 0 := by
    have ha0 := hθ 0 2; rw [h2] at ha0; have hr0 := hrow 0
    generalize θ 0 = y at hr0 ha0; revert hr0 ha0; fin_cases y <;> decide
  have h4 : θ 4 = 4 := by
    have ha := hθ 4 3; rw [h3] at ha
    have hn1 := perm_apply_ne (by decide : (4 : Fin 7) ≠ 1) h1
    have hn2 := perm_apply_ne (by decide : (4 : Fin 7) ≠ 2) h2
    generalize θ 4 = x at ha hn1 hn2; revert ha hn1 hn2; fin_cases x <;> decide
  have h5 : θ 5 = 5 := by
    have ha := hθ 5 4; rw [h4] at ha; have hn3 := perm_apply_ne (by decide : (5 : Fin 7) ≠ 3) h3
    generalize θ 5 = x at ha hn3; revert ha hn3; fin_cases x <;> decide
  have h6 : θ 6 = 6 := by
    have ha := hθ 6 5; rw [h5] at ha; have hn4 := perm_apply_ne (by decide : (6 : Fin 7) ≠ 4) h4
    generalize θ 6 = x at ha hn4; revert ha hn4; fin_cases x <;> decide
  apply Equiv.ext; intro i; fin_cases i <;> assumption

/-- Structural proof that `Aut(E_8) = {1}` via unique degree-3 vertex `3` and branch lengths `1,2,4`. -/
theorem cartan_E8_aut_eq_one (θ : Equiv.Perm (Fin 8))
    (hθ : ∀ i j : Fin 8, CartanMatrix.E 8 (θ i) (θ j) = CartanMatrix.E 8 i j) : θ = 1 := by
  have hrow := cartan_aut_row_sum (CartanMatrix.E 8) θ hθ
  have h3 : θ 3 = 3 := by have hr := hrow 3; generalize θ 3 = x at hr; revert hr; fin_cases x <;> decide
  have h1 : θ 1 = 1 := by
    have hr := hrow 1; have ha := hθ 1 3; rw [h3] at ha
    generalize θ 1 = x at hr ha; revert hr ha; fin_cases x <;> decide
  have h2 : θ 2 = 2 := by
    have hr := hrow 2; have ha := hθ 2 3; rw [h3] at ha; have hr0 := hrow 0; have ha0 := hθ 0 2
    generalize θ 2 = x at hr ha ha0; generalize θ 0 = y at hr0 ha0
    revert hr ha hr0 ha0; fin_cases x <;> fin_cases y <;> decide
  have h0 : θ 0 = 0 := by
    have ha0 := hθ 0 2; rw [h2] at ha0; have hr0 := hrow 0
    generalize θ 0 = y at hr0 ha0; revert hr0 ha0; fin_cases y <;> decide
  have h4 : θ 4 = 4 := by
    have ha := hθ 4 3; rw [h3] at ha
    have hn1 := perm_apply_ne (by decide : (4 : Fin 8) ≠ 1) h1
    have hn2 := perm_apply_ne (by decide : (4 : Fin 8) ≠ 2) h2
    generalize θ 4 = x at ha hn1 hn2; revert ha hn1 hn2; fin_cases x <;> decide
  have h5 : θ 5 = 5 := by
    have ha := hθ 5 4; rw [h4] at ha; have hn3 := perm_apply_ne (by decide : (5 : Fin 8) ≠ 3) h3
    generalize θ 5 = x at ha hn3; revert ha hn3; fin_cases x <;> decide
  have h6 : θ 6 = 6 := by
    have ha := hθ 6 5; rw [h5] at ha; have hn4 := perm_apply_ne (by decide : (6 : Fin 8) ≠ 4) h4
    generalize θ 6 = x at ha hn4; revert ha hn4; fin_cases x <;> decide
  have h7 : θ 7 = 7 := by
    have ha := hθ 7 6; rw [h6] at ha; have hn5 := perm_apply_ne (by decide : (7 : Fin 8) ≠ 5) h5
    generalize θ 7 = x at ha hn5; revert ha hn5; fin_cases x <;> decide
  apply Equiv.ext; intro i; fin_cases i <;> assumption

/-- Structural classification of `Aut(E_6)`: every Cartan automorphism is `1` or `(0 ↔ 5)(2 ↔ 4)`. -/
theorem cartan_E6_aut_card :
    Nat.card {θ : Equiv.Perm (Fin 6) // ∀ i j, CartanMatrix.E 6 (θ i) (θ j) = CartanMatrix.E 6 i j} = 2 := by
  let τ : Equiv.Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 2 4
  have hτ_aut : ∀ i j : Fin 6, CartanMatrix.E 6 (τ i) (τ j) = CartanMatrix.E 6 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have h_only : ∀ θ : Equiv.Perm (Fin 6),
      (∀ i j, CartanMatrix.E 6 (θ i) (θ j) = CartanMatrix.E 6 i j) → θ = 1 ∨ θ = τ := by
    intro θ hθ
    have hrow := cartan_aut_row_sum (CartanMatrix.E 6) θ hθ
    have h3 : θ 3 = 3 := by have hr := hrow 3; generalize θ 3 = x at hr; revert hr; fin_cases x <;> decide
    have h1 : θ 1 = 1 := by
      have hr := hrow 1; have ha := hθ 1 3; rw [h3] at ha
      generalize θ 1 = x at hr ha; revert hr ha; fin_cases x <;> decide
    have h0_cases : θ 0 = 0 ∨ θ 0 = 5 := by
      have hr0 := hrow 0; have hn1 := perm_apply_ne (by decide : (0 : Fin 6) ≠ 1) h1
      generalize θ 0 = x at hr0 hn1; revert hr0 hn1; fin_cases x <;> decide
    rcases h0_cases with h0 | h0
    · left
      have h2 : θ 2 = 2 := by have ha := hθ 2 0; rw [h0] at ha; generalize θ 2 = x at ha; revert ha; fin_cases x <;> decide
      have h4 : θ 4 = 4 := by
        have ha := hθ 4 3; rw [h3] at ha
        have hn1 := perm_apply_ne (by decide : (4 : Fin 6) ≠ 1) h1
        have hn2 := perm_apply_ne (by decide : (4 : Fin 6) ≠ 2) h2
        generalize θ 4 = x at ha hn1 hn2; revert ha hn1 hn2; fin_cases x <;> decide
      have h5 : θ 5 = 5 := by
        have ha := hθ 5 4; rw [h4] at ha; have hn3 := perm_apply_ne (by decide : (5 : Fin 6) ≠ 3) h3
        generalize θ 5 = x at ha hn3; revert ha hn3; fin_cases x <;> decide
      apply Equiv.ext; intro i; fin_cases i <;> assumption
    · right
      have h2 : θ 2 = 4 := by have ha := hθ 2 0; rw [h0] at ha; generalize θ 2 = x at ha; revert ha; fin_cases x <;> decide
      have h4 : θ 4 = 2 := by
        have ha := hθ 4 3; rw [h3] at ha
        have hn1 := perm_apply_ne (by decide : (4 : Fin 6) ≠ 1) h1
        have hn4 := perm_apply_ne (by decide : (4 : Fin 6) ≠ 2) h2
        generalize θ 4 = x at ha hn1 hn4; revert ha hn1 hn4; fin_cases x <;> decide
      have h5 : θ 5 = 0 := by
        have ha := hθ 5 4; rw [h4] at ha; have hn3 := perm_apply_ne (by decide : (5 : Fin 6) ≠ 3) h3
        generalize θ 5 = x at ha hn3; revert ha hn3; fin_cases x <;> decide
      apply Equiv.ext; intro i; fin_cases i
      exacts [h0, h1, h2, h3, h4, h5]
  let e : Bool ≃ {θ : Equiv.Perm (Fin 6) // ∀ i j, CartanMatrix.E 6 (θ i) (θ j) = CartanMatrix.E 6 i j} :=
    { toFun := fun b => if b then ⟨τ, hτ_aut⟩ else ⟨1, fun _ _ => rfl⟩
      invFun := fun x => decide (x.1 = τ)
      left_inv := fun b => by cases b <;> [(simp; decide); simp]
      right_inv := fun ⟨θ, hθ⟩ => by
        rcases h_only θ hθ with rfl | rfl
        · have hne : (1 : Equiv.Perm (Fin 6)) ≠ τ := by decide
          simp [hne]
        · simp }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]; rfl

@[instance_reducible]
private def cartanAutFintype {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    Fintype {θ : Equiv.Perm (Fin n) // ∀ i j, M (θ i) (θ j) = M i j} :=
  let dec : DecidablePred (fun θ : Equiv.Perm (Fin n) => ∀ i j, M (θ i) (θ j) = M i j) :=
    fun _ => @Fintype.decidableForallFintype (Fin n) _
      (fun _ => @Fintype.decidableForallFintype (Fin n) _ (fun _ => inferInstance) _) _
  @Subtype.fintype _ _ dec _

theorem thm25_7_quasisplit_simply_connected_dispatch_proof :
    Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
    (∀ (H₁ H₂ : Subgroup (Equiv.Perm (Fin 3))),
      Nat.card H₁ = 2 → Nat.card H₂ = 2 →
      ∃ g : Equiv.Perm (Fin 3), H₂ = H₁.map (MulAut.conj g).toMonoidHom) ∧
    Nat.card {θ : Equiv.Perm (Fin 1) // ∀ i j, CartanMatrix.A 1 (θ i) (θ j) = CartanMatrix.A 1 i j} = 1 ∧
    Nat.card {θ : Equiv.Perm (Fin 4) // ∀ i j, CartanMatrix.D 4 (θ i) (θ j) = CartanMatrix.D 4 i j} = 6 ∧
    Nat.card {θ : Equiv.Perm (Fin 6) // ∀ i j, CartanMatrix.E 6 (θ i) (θ j) = CartanMatrix.E 6 i j} = 2 ∧
    Nat.card {θ : Equiv.Perm (Fin 7) // ∀ i j, CartanMatrix.E 7 (θ i) (θ j) = CartanMatrix.E 7 i j} = 1 ∧
    Nat.card {θ : Equiv.Perm (Fin 8) // ∀ i j, CartanMatrix.E 8 (θ i) (θ j) = CartanMatrix.E 8 i j} = 1 ∧
    Nat.card {θ : Equiv.Perm (Fin 4) // ∀ i j, CartanMatrix.F₄ (θ i) (θ j) = CartanMatrix.F₄ i j} = 1 ∧
    Nat.card {θ : Equiv.Perm (Fin 2) // ∀ i j, CartanMatrix.G₂ (θ i) (θ j) = CartanMatrix.G₂ i j} = 1 ∧
    CartanMatrix.B 1 = CartanMatrix.A 1 ∧
    CartanMatrix.C 1 = CartanMatrix.A 1 ∧
    (∃ σ₂ : Equiv.Perm (Fin 2), (CartanMatrix.B 2).submatrix σ₂ σ₂ = CartanMatrix.C 2) ∧
    (∃ σ₃ : Equiv.Perm (Fin 3), (CartanMatrix.D 3).submatrix σ₃ σ₃ = CartanMatrix.A 3) ∧
    (∀ (Occ : Fin 9 → ℕ → ℕ → Prop),
      (∀ n, 2 ≤ n → Occ 0 (n - 1) 1) → (∀ n, 3 ≤ n → Occ 0 (n - 1) 2) →
      (∀ n, 2 ≤ n → Occ 1 n 1) → (∀ n, 3 ≤ n → Occ 2 n 1) →
      (∀ n, 4 ≤ n → Occ 3 n 1) → (∀ n, 4 ≤ n → Occ 3 n 2) →
      (Occ 3 4 3 ∧ Occ 3 4 6) →
      (Occ 4 6 1 ∧ Occ 4 6 2 ∧ Occ 5 7 1 ∧ Occ 6 8 1 ∧ Occ 7 4 1 ∧ Occ 8 2 1) →
      ∀ (fam : Fin 9) (r d : ℕ),
        ((fam = 0 ∧ ((2 ≤ r + 1 ∧ d = 1) ∨ (3 ≤ r + 1 ∧ d = 2))) ∨
         (fam = 1 ∧ 2 ≤ r ∧ d = 1) ∨ (fam = 2 ∧ 3 ≤ r ∧ d = 1) ∨
         (fam = 3 ∧ ((4 ≤ r ∧ (d = 1 ∨ d = 2)) ∨ (r = 4 ∧ (d = 3 ∨ d = 6)))) ∨
         (fam = 4 ∧ r = 6 ∧ (d = 1 ∨ d = 2)) ∨ (fam = 5 ∧ r = 7 ∧ d = 1) ∨
         (fam = 6 ∧ r = 8 ∧ d = 1) ∨ (fam = 7 ∧ r = 4 ∧ d = 1) ∨
         (fam = 8 ∧ r = 2 ∧ d = 1)) → Occ fam r d) := by
  refine ⟨by decide, s3_order2_subgroups_conjugate,
    by rw [@Nat.card_eq_fintype_card _ (cartanAutFintype (CartanMatrix.A 1))]; decide,
    by rw [@Nat.card_eq_fintype_card _ (cartanAutFintype (CartanMatrix.D 4))]; decide,
    cartan_E6_aut_card, ?_, ?_,
    by rw [@Nat.card_eq_fintype_card _ (cartanAutFintype CartanMatrix.F₄)]; decide,
    by rw [@Nat.card_eq_fintype_card _ (cartanAutFintype CartanMatrix.G₂)]; decide,
    by decide, by decide, ⟨Equiv.swap 0 1, by decide⟩, ⟨Equiv.swap 1 2, by decide⟩, ?_⟩
  · have : Unique {θ : Equiv.Perm (Fin 7) // ∀ i j, CartanMatrix.E 7 (θ i) (θ j) = CartanMatrix.E 7 i j} :=
      { default := ⟨1, fun _ _ => rfl⟩, uniq := fun ⟨θ, hθ⟩ => Subtype.ext (cartan_E7_aut_eq_one θ hθ) }
    exact Nat.card_unique
  · have : Unique {θ : Equiv.Perm (Fin 8) // ∀ i j, CartanMatrix.E 8 (θ i) (θ j) = CartanMatrix.E 8 i j} :=
      { default := ⟨1, fun _ _ => rfl⟩, uniq := fun ⟨θ, hθ⟩ => Subtype.ext (cartan_E8_aut_eq_one θ hθ) }
    exact Nat.card_unique
  · intro Occ hA1 hA2 hB hC hD1 hD2 hTri hExc fam r d hcases
    rcases hcases with ⟨rfl, ⟨hr, rfl⟩ | ⟨hr, rfl⟩⟩ | ⟨rfl, hr, rfl⟩ | ⟨rfl, hr, rfl⟩ |
      ⟨rfl, ⟨hr, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ | ⟨rfl, rfl, rfl | rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    exacts [hA1 (r + 1) hr, hA2 (r + 1) hr, hB r hr, hC r hr, hD1 r hr, hD2 r hr,
      hTri.1, hTri.2, hExc.1, hExc.2.1, hExc.2.2.1, hExc.2.2.2.1, hExc.2.2.2.2.1, hExc.2.2.2.2.2]

end LiuV3Spine.Thm25_7Dispatch

end
