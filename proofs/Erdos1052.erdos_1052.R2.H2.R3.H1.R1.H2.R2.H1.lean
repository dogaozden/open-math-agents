import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.H1 := by
  intro c hc hc2
  refine ⟨0, ?_⟩
  intro a S b u children smaller marked high edge ha hcard hsub hprime heq A hA hanti
  have hA0 : A = ∅ := by
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hmem : e ∈ A := he
    exact hanti e hmem e hmem rfl (Relation.ReflTransGen.refl)
  simp [hA0]
