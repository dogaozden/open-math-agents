import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3

-- Credit: @dogaozden

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3.H1 := by
  intro V _ G _ hc
  refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
  intro v c _
  have hc' : (G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).Colorable 2 :=
    hc.mono_left (SimpleGraph.deleteEdges_le _)
  exact SimpleGraph.two_colorable_iff_forall_loop_even.mp hc' v c
