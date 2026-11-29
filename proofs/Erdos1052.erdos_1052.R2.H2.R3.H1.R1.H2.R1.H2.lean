import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.H2 := by
  intro c hc hfac
  refine ⟨0, ?_⟩
  intro a S b u ha hcard hsub hprime heq
  have key : ∀ p ∈ S, ¬ (3 ≤ cardFactors (ordCompl[2] (1 + p))) := by
    intro p hp
    exact absurd hp (by simp)
  have hempty : S.filter (fun p => 3 ≤ cardFactors (ordCompl[2] (1 + p))) = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hps, hpf⟩ := Finset.mem_filter.mp hp
    exact key p hps hpf
  rw [hempty]
  simp
