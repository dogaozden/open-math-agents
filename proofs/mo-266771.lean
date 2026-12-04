import OMAStatements.S_mo_266771

open MeasureTheory
open scoped Pointwise Topology

theorem OMA.solution : type_of% @OMA.S_mo_266771.main := by
  intro Y t hY hL hR
  let L := Y ∩ Set.Iio t
  let R := Y ∩ Set.Ioi t
  have hLn : L - L ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume L (hY.inter measurableSet_Iio) hL
  have hRn : R - R ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume R (hY.inter measurableSet_Ioi) hR
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hLn hRn)
  let d := ρ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hb : d ∈ Metric.ball (0 : ℝ) ρ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
    dsimp [d]
    linarith
  obtain ⟨hleft, hright⟩ := hsub hb
  obtain ⟨b, hbL, a, haL, hba⟩ := Set.mem_sub.mp hleft
  obtain ⟨e, heR, c, hcR, hec⟩ := Set.mem_sub.mp hright
  have hbt : b < t := hbL.2
  have htc : t < c := hcR.2
  exact ⟨a, haL.1, b, hbL.1, c, hcR.1, e, heR.1, by linarith,
    hbt.trans htc, by linarith, hba.trans hec.symm⟩
