import OMAStatements.S_mo_187460

theorem OMA.solution : type_of% @OMA.S_mo_187460.main := by
  intro L C hL
  refine ⟨by ring, ?_⟩
  simp only [one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  intro h
  by_contra! h'
  nlinarith [mul_pos hL (sub_pos.mpr h')]
