import OMAStatements.S_mo_254138

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  have h (z : ℝ) : 2 * max z 0 = |z| + z := by
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz, abs_of_nonpos hz]
      ring
    · rw [max_eq_left hz, abs_of_nonneg hz]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [h (x (n+1)-x n)]
