import OMAReductions.R_opg_unfriendly_partitions_R2
import Mathlib

open OMA.S_opg_unfriendly_partitions

/-! A proper `2`-colouring `C` gives the partition `v ↦ (C v = 0)`: adjacent vertices get different
classes, so every vertex has no neighbour in its own class. -/

theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R2.H1 := by
  intro V _ _ G hG
  obtain ⟨C⟩ := hG
  have key : ∀ a b : Fin 2, a ≠ b → (b = 0 ↔ a = 0) → False := by decide
  refine ⟨fun v => decide (C v = 0), fun v => ?_⟩
  haveI : IsEmpty {w : V // G.Adj v w ∧
      (fun v => decide (C v = 0)) w = (fun v => decide (C v = 0)) v} :=
    ⟨fun ⟨w, hadj, hc⟩ => key _ _ (C.valid hadj) (by simpa using hc)⟩
  rw [Cardinal.mk_eq_zero]
  exact zero_le
