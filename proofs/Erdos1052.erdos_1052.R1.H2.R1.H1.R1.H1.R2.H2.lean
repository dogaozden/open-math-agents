import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro E
  refine ⟨E + 1, ?_⟩
  intro n hn hsq hexp hmod hE
  dsimp only
  have hcard : ((n.primeFactors.erase 2).filter (fun p => p ≠ 3)).card ≤ E + 1 := by
    have h1 : ((n.primeFactors.erase 2).filter (fun p => p ≠ 3)).card ≤ (n.primeFactors.erase 2).card := by
      apply Finset.card_filter_le
    have h2 : (n.primeFactors.erase 2).card ≤ n.primeFactors.card := by
      apply Finset.card_erase_le
    have h3 : n.primeFactors.card ≤ n.factorization 3 + 1 := by
      have := Finset.card_primeFactors_le n
      omega
    omega
  have h4 : ((n.primeFactors.erase 2).filter (fun p => p ≠ 3)).filter
      (fun p => p % 3 = 1 ∧ ∀ q ∈ (n.primeFactors.erase 2).filter (fun p => p ≠ 3), q % 3 = 2 → ¬ q ∣ p+1) |>.card
      ≤ ((n.primeFactors.erase 2).filter (fun p => p ≠ 3)).card := by
    apply Finset.card_filter_le
  omega
