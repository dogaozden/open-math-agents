import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3.H3
  refine ⟨0, ?_⟩
  intro n _ _ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz
  obtain ⟨z, hzS, h13313, _⟩ := hz
  have hz128 : 128 ≤ z := by omega
  have hz2 : 2 ≤ z := by omega
  have hpos : (0 : ℚ) < (z : ℚ) - 2 := by
    have : (2 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz2
    linarith
  have hzpos : (0 : ℚ) < (z : ℚ) := by
    have : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
    exact this
  have : 0 < padicValNat 2 n := by omega
  exact this
