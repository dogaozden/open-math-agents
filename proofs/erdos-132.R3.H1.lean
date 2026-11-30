import OMAReductions.R_erdos_132_R3
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_erdos_132_R3.H1 := by
  unfold OMA.R_erdos_132_R3.H1
  rintro ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have key : ∀ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop, M ≤ OMA.S_erdos_132.minRareCount n := by
    intro M
    filter_upwards [h2 M] with n hn
    unfold OMA.S_erdos_132.minRareCount
    obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) n
    refine le_csInf ⟨_, A, hA, rfl⟩ ?_
    rintro k ⟨B, hB, rfl⟩
    exact hn B hB
  exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop.mpr key)
