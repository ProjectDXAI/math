module

public import BorderVP.CircuitAlgebra

public section

namespace BorderVP

open Equiv Equiv.Perm MvPolynomial
open scoped BigOperators

section HamiltonianPadding

private def subdivideCycle {m : ℕ} (a : Fin m) (π : Perm (Fin m)) : Perm (Fin (m + 1)) :=
  decomposeFin.symm ((π a).succ, π)

private theorem subdivideCycle_zero {m : ℕ} (a : Fin m) (π : Perm (Fin m)) :
    subdivideCycle a π 0 = (π a).succ := by simp [subdivideCycle]

private theorem subdivideCycle_at {m : ℕ} (a : Fin m) (π : Perm (Fin m)) :
    subdivideCycle a π a.succ = 0 := by simp [subdivideCycle]

private theorem subdivideCycle_away {m : ℕ} (a : Fin m) (π : Perm (Fin m))
    {i : Fin m} (hi : i ≠ a) : subdivideCycle a π i.succ = (π i).succ := by
  simp [subdivideCycle, swap_apply_of_ne_of_ne, hi]

private theorem subdivideCycle_injective {m : ℕ} (a : Fin m) :
    Function.Injective (subdivideCycle a) := fun _ _ h =>
  congrArg Prod.snd (decomposeFin.symm.injective h)

private theorem range_subdivideCycle {m : ℕ} (a : Fin m) (σ : Perm (Fin (m + 1))) :
    (∃ π, subdivideCycle a π = σ) ↔ σ a.succ = 0 := by
  constructor
  · rintro ⟨π, rfl⟩; exact subdivideCycle_at _ _
  · obtain ⟨⟨p, π⟩, rfl⟩ := decomposeFin.symm.surjective σ
    intro h
    rw [decomposeFin_symm_apply_succ] at h
    have heq : (π a).succ = p := (swap 0 p).injective (by simpa using h)
    exact ⟨π, by simp [subdivideCycle, heq]⟩

private theorem map_sameCycle {α β : Type*} [Finite α] (f : Perm α) (g : Perm β)
    (mp : α → β) (step : ∀ i, g.SameCycle (mp i) (mp (f i)))
    {x y : α} (h : f.SameCycle x y) : g.SameCycle (mp x) (mp y) := by
  obtain ⟨k, hk, rfl⟩ := h.exists_pow_eq'
  clear hk h
  induction k with
  | zero => exact SameCycle.rfl
  | succ k ih => rw [pow_succ', mul_apply]; exact ih.trans (step _)

private theorem subdivideCycle_isCycleOn_iff {m : ℕ} (a : Fin m) (π : Perm (Fin m)) :
    (subdivideCycle a π).IsCycleOn Set.univ ↔ π.IsCycleOn Set.univ := by
  let σ := subdivideCycle a π
  let contract : Fin (m + 1) → Fin m := Fin.cases a id
  have hσ0 : σ 0 = (π a).succ := subdivideCycle_zero a π
  have hσa : σ a.succ = 0 := subdivideCycle_at a π
  have hσaway {i : Fin m} (h : i ≠ a) : σ i.succ = (π i).succ := subdivideCycle_away a π h
  constructor
  · intro h
    refine ⟨π.bijective.bijOn_univ, fun x _ y _ => ?_⟩
    have step (i : Fin (m + 1)) : π.SameCycle (contract i) (contract (σ i)) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hσ0]; exact SameCycle.rfl.apply_right
      · by_cases hj : j = a
        · subst j; rw [hσa]; exact SameCycle.rfl
        · rw [hσaway hj]; exact SameCycle.rfl.apply_right
    exact map_sameCycle σ π contract step (h.2 (Set.mem_univ x.succ) (Set.mem_univ y.succ))
  · intro h
    have step (i : Fin m) : σ.SameCycle i.succ (π i).succ := by
      by_cases hi : i = a
      · subst i; rw [← hσ0, ← hσa]; exact SameCycle.rfl.apply_right.apply_right
      · rw [← hσaway hi]; exact SameCycle.rfl.apply_right
    have same (i j : Fin m) : σ.SameCycle i.succ j.succ :=
      map_sameCycle π σ Fin.succ step (h.2 (Set.mem_univ i) (Set.mem_univ j))
    have all (i : Fin (m + 1)) : σ.SameCycle a.succ i := by
      refine Fin.cases ?_ (same a) i
      rw [← hσa]; exact SameCycle.rfl.apply_right
    exact ⟨σ.bijective.bijOn_univ, fun x _ y _ => (all x).symm.trans (all y)⟩

def cyclePaddingProjection {m : ℕ} (R : Type*) [CommSemiring R] (a : Fin m) :
    Projection R (Fin (m + 1) × Fin (m + 1)) (Fin m × Fin m) := fun edge =>
  Fin.cases
    (Fin.cases (.inr 0) (fun j => if j = a then .inr 0 else .inl (a, j)))
    (fun i => Fin.cases (if i = a then .inr 1 else .inr 0)
      (fun j => if i = a then .inr 0 else .inl (i, j)))
    edge.1 edge.2

private theorem subdivideCycle_weight {R : Type*} [CommSemiring R] {m : ℕ} (hm : 2 ≤ m)
    (a : Fin m) (π : Equiv.Perm (Fin m)) (hπ : π.IsCycleOn Set.univ) :
    (∏ i, (cyclePaddingProjection R a (i, subdivideCycle a π i)).elim X C) =
      ∏ i, X (i, π i) := by
  classical
  let : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hne : π a ≠ a := hπ.apply_ne Set.nontrivial_univ (Set.mem_univ a)
  rw [Fin.prod_univ_succ]
  simp only [subdivideCycle_zero, cyclePaddingProjection, Fin.cases_zero, Fin.cases_succ,
    ite_eq_right hne, Sum.elim_inl]
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m => (X (i, π i) :
    MvPolynomial (Fin m × Fin m) R)) (Finset.mem_univ a)]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [subdivideCycle_at, Fin.cases_zero, ite_true, Sum.elim_inr, map_one, one_mul]
  apply Finset.prod_congr rfl
  intro i hi
  have hia := (Finset.mem_erase.mp hi).1
  simp [subdivideCycle_away a π hia, hia]

theorem hamiltonianCyclePolynomial_pad {R : Type*} [CommSemiring R] {m : ℕ} (hm : 2 ≤ m)
    (a : Fin m) :
    (cyclePaddingProjection R a).hom (hamiltonianCyclePolynomial R (m + 1)) =
      hamiltonianCyclePolynomial R m := by
  classical
  simp only [hamiltonianCyclePolynomial, Projection.hom, map_sum, map_prod, eval₂Hom_X']
  have hmpos : 0 < m := by omega
  have subset : (spanningCycles m).image (subdivideCycle a) ⊆ spanningCycles (m + 1) := by
    intro σ hσ
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hσ
    simpa [spanningCycles, subdivideCycle_isCycleOn_iff, hmpos] using hπ
  rw [← Finset.sum_subset subset, Finset.sum_image (subdivideCycle_injective a).injOn]
  · apply Finset.sum_congr rfl
    intro π hπ
    exact subdivideCycle_weight hm a π (by simpa [spanningCycles, hmpos] using hπ)
  · intro σ hσ hmiss
    apply Finset.prod_eq_zero (Finset.mem_univ a.succ)
    have hne : σ a.succ ≠ 0 := by
      intro hforced
      obtain ⟨π, rfl⟩ := (range_subdivideCycle a σ).2 hforced
      apply hmiss
      exact Finset.mem_image.mpr ⟨π, by
        simpa [spanningCycles, subdivideCycle_isCycleOn_iff, hmpos] using hσ, rfl⟩
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hne
    simp [← hj, cyclePaddingProjection]

end HamiltonianPadding

end BorderVP

end
