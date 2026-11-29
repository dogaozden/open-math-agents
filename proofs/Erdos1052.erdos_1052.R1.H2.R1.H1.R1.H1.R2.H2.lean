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
      have hle : n.primeFactors.card ≤ n.factorization.sum (fun _ e => e) + 1 := by
        have h := Nat.card_primeFactors_le_factorization n
        omega
      have h3le : n.factorization 3 ≤ n.factorization.sum (fun _ e => e) := by
        apply Finset.single_le_sum (f := fun p => n.factorization p)
        · intro p hp
          exact Nat.zero_le _
        · by_cases h : (3 : ℕ) ∈ n.factorization.support
          · exact h
          · simp [Finset.mem_support] at h
            omega
      omega
    omega
  have h4 : ((n.primeFactors.erase 2).filter (fun p => p ≠ 3)).filter
      (fun p => p % 3 = 1 ∧ ∀ q ∈ (n.primeFactors.erase 2).filter (fun p => p ≠ 3), q % 3 = 2 → ¬ q ∣ p+1) |>.card
      ≤ ((n.primeFactors.erase 2).filter (fun p => p ≠ 3)).card := by
    apply Finset.card_filter_le
  omega
