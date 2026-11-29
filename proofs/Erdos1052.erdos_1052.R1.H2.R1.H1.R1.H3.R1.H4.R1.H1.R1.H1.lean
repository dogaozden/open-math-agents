import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1

-- In this branch the hypotheses are inconsistent: 5 must lie in S, while the
-- negated thin-support condition forces every element of S to be at least 128.
-- Hence the implication holds vacuously, for any bound A (take A = 0).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n _hn S _hS _hcard hthin _h3 _h130 _h1 _h2 _hex _hpar _hsq _hmod _h5 _h41 _hlast
  exact absurd (hthin 5 h5).1 (by omega)
