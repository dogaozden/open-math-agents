import OMAStatements.S_mo_260021

theorem OMA.solution : type_of% @OMA.S_mo_260021.main := by
  intro g a r hg
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [← Real.exp_add]
  congr 1
  have h : g ≠ 0 := ne_of_gt hg
  field_simp
  ring
