import OMAStatements.S_mo_284505

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  have hc : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (0 : ℝ) ∉ Ioo 0 1 := fun h => (lt_irrefl (0 : ℝ)) h.1
  refine ⟨Measure.dirac_apply_of_mem hc, ?_, ?_, ?_⟩
  · rw [Measure.dirac_apply, indicator_of_notMem ho]
  · rw [integral_dirac, indicator_of_mem hc]
  · rw [integral_dirac, indicator_of_notMem ho]
