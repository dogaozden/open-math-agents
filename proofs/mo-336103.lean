import OMAStatements.S_mo_336103
import Mathlib

namespace MO336103
open scoped Pointwise

lemma big : ∀ X : Finset (Equiv.Perm (Fin 3)), 3 < X.card → X * X * X = Finset.univ := by
  decide +kernel

/-- the three transpositions -/
def X3 : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}

lemma X3_eq : (X3 : Set (Equiv.Perm (Fin 3))) = {σ | σ.IsSwap} := by
  ext σ
  simp only [Finset.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro h
    simp only [X3, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    exacts [⟨0, 1, by decide, rfl⟩, ⟨0, 2, by decide, rfl⟩, ⟨1, 2, by decide, rfl⟩]
  · rintro ⟨x, y, hxy, rfl⟩
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide

lemma X3_gen : Subgroup.closure (X3 : Set (Equiv.Perm (Fin 3))) = ⊤ := by
  rw [X3_eq]; exact Equiv.Perm.closure_isSwap

lemma X3_card : X3.card = 3 := by decide +kernel

lemma X3_cube : X3 * X3 * X3 ≠ Finset.univ := by decide +kernel

theorem solution : type_of% @OMA.S_mo_336103.main := by
  refine ⟨fun X hX _ => big X hX, ?_⟩
  intro t ht
  by_contra h
  push Not at h
  exact X3_cube (ht X3 (by rw [X3_card]; omega) X3_gen)

end MO336103

theorem OMA.solution : type_of% @OMA.S_mo_336103.main := MO336103.solution
