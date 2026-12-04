import OMAStatements.S_mo_81250

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_81250.main := by
  intro n a w hw
  refine ⟨fun i => ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  intro f hf
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  obtain ⟨h₀,h₁⟩ := hf i
  by_cases ha : a i ≤ 0
  · rw [max_eq_left ha, min_eq_right (by norm_num)]
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr ha), sq_nonneg (f i)]
  · rw [max_eq_right (le_of_not_ge ha)]
    by_cases hb : a i ≤ 1
    · rw [min_eq_right hb, sub_self]
      simpa using sq_nonneg (f i-a i)
    · rw [min_eq_left (le_of_not_ge hb)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr (le_of_not_ge hb)), sq_nonneg (1-f i)]
