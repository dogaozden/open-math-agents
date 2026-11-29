import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro E
  refine ⟨E + 1, ?_⟩
  intro n _ _ _ _ _
  have hcard : ((n.primeFactors.erase 2).filter (fun p => p ≠ 3)).card ≤ n.primeFactors.card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_erase_le (s := n.primeFactors) (a := 2))
    intro x hx
    simp only [Finset.mem_filter] at hx
    exact hx.1
  have hle : n.primeFactors.card ≤ n + 1 := by
    have h := Finset.card_primeFactors_le n
    omega
  omega
