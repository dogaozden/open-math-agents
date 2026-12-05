import OMAStatements.S_mo_438471

open OMA.S_mo_438471

theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · intro A h
    have entry (i j : Fin 2) : A j i = -A i j :=
      congrArg (fun B : Mat => B i j) h
    have h00 : A 0 0 = 0 := by linarith [entry 0 0]
    have h11 : A 1 1 = 0 := by linarith [entry 1 1]
    have h10 := entry 0 1
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [J, Matrix.smul_apply, smul_eq_mul, h00, h11, h10]
    · rw [Matrix.det_fin_two, h00, h11, h10]
      ring
  · ext t
    change (0 < t ∨ t < 0) ↔ t ≠ 0
    constructor
    · rintro (ht | ht) <;> linarith
    · intro ht
      rcases lt_or_gt_of_ne ht with h | h
      · exact Or.inr h
      · exact Or.inl h
