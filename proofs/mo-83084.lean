import OMAStatements.S_mo_83084

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc h
  have hp : 0 < (Real.sqrt a * Real.sqrt c)^2 := by positivity
  have hq : (b/(Real.sqrt a * Real.sqrt c))^2 ≤ 1 := by
    rw [div_pow, div_le_one hp, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
    exact h
  refine ⟨?_, sub_nonneg.mpr hq⟩
  apply abs_le.mpr
  constructor <;> nlinarith
