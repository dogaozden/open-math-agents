import OMAStatements.S_mo_382553

theorem OMA.solution : type_of% @OMA.S_mo_382553.main := by
  intro r hr
  have hn : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hz : (r : ℂ) ∈ Metric.sphere 0 r := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hn
  have hw : -(r : ℂ) ∈ Metric.sphere 0 r := by
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_neg] using hn
  refine ⟨by simpa using hr, (r : ℂ), -(r : ℂ), ?_, hz, hw, ?_, ?_⟩
  · intro h
    have he := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re] at he
    linarith
  · intro u hu
    rw [Metric.mem_sphere'.1 hz, Metric.mem_sphere'.1 hu]
  · intro u hu
    rw [Metric.mem_sphere'.1 hw, Metric.mem_sphere'.1 hu]
