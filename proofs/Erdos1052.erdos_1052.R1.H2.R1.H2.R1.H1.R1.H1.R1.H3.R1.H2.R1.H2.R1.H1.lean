import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p hp
  refine ⟨0, ?_⟩
  intro n hn S hS hSmin hSprod hN hsmall hdiv h5prod hmod hcop hSeq hpmem hpmin h1 h2 h3 h4 h5 h6 h7 h8 h9
  omega
