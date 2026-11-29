import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2

-- Credit: @dogaozden

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2.H1 := by
  intro V _ G hG hn
  refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
  intro v c hc
  have hG' : (G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).CliqueFree 3 :=
    hG.anti (SimpleGraph.deleteEdges_le _)
  have h3 := hc.three_le_length
  have hle : c.length ≤ Fintype.card V := by
    have := hc.support_nodup.length_le_card
    rwa [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel] at this
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨k, hk⟩ := hodd
  have hc3 : c.length = 3 := by omega
  obtain ⟨s, hs⟩ := SimpleGraph.is3Clique_iff_exists_cycle_length_three.mpr ⟨v, c, hc, hc3⟩
  exact hG' s hs
