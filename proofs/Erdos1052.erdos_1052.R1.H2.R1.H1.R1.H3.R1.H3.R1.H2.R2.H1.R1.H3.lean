import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n _ S _ _ _ _ _ _ _ _
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  omega
