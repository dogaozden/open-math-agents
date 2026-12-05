import OMAStatements.S_mo_413328

open OMA.S_mo_413328 (flow)

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨?_, ?_, ?_, mul_ne_zero (by norm_num) Real.pi_ne_zero⟩
  · intro t x y
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    unfold flow
    dsimp only
    linear_combination (x^2 + y^2) * h
  · intro x y
    simp [flow]
  · have he : (fun t : ℝ => (flow t 1 0).2) =
        (fun t : ℝ => Real.sin (2 * Real.pi * t)) := by
      funext t
      simp [flow]
    rw [he]
    have h := (Real.hasDerivAt_sin (2 * Real.pi * (0 : ℝ))).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
    exact h.congr_deriv (by simp [id])
