import OMAStatements.S_mo_433664

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  let d : ℝ → ℝ := fun t => Real.pi * Real.sqrt (t * (1 - t))
  have hd : Continuous d := by
    dsimp [d]
    fun_prop
  have hz : d 0 = 0 := by simp [d]
  have hd₀ : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 (d 0)) :=
    (hd.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [hz] using hd₀
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < d t := by
    have hl : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
    have hu : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hl, hu] with t h₁ h₂
    exact mul_pos Real.pi_pos (Real.sqrt_pos.2 (mul_pos h₁ (sub_pos.2 h₂)))
  have hright : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, hpos⟩
  simpa only [Function.comp_def, one_div, d] using tendsto_inv_nhdsGT_zero.comp hright
