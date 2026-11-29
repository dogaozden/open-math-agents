import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro E
  refine ⟨E + 1, ?_⟩
  intro n hn hsq hexp hmod hE
  dsimp only
  have h4 : ((n.primeFactors.erase 2).filter (fun p => p ≠ 3)).filter
      (fun p => p % 3 = 1 ∧ ∀ q ∈ (n.primeFactors.erase 2).filter (fun p => p ≠ 3), q % 3 = 2 → ¬ q ∣ p+1) |>.card
      ≤ ((n.primeFactors.erase 2).filter (fun p => p ≠ 3)).card := by
    apply Finset.card_filter_le
  have h2 : (n.primeFactors.erase 2).card ≤ n.primeFactors.card := by
    apply Finset.card_erase_le
  have h3 : n.primeFactors.card ≤ n.factorization.sum (fun _ e => e) := by
    have hmem : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      exact Nat.one_le_iff_ne_zero.mpr (Nat.factorization_eq_zero_iff_not_dvd.mpr (by
        intro hdvd
        exact hp.2.2.ne_zero (Nat.eq_zero_of_dvd_of_lt hdvd ?_)))
    calc n.primeFactors.card = ∑ p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, n.factorization p := by
          apply Finset.sum_le_sum
          exact hmem
      _ ≤ ∑ p ∈ n.factorization.support, n.factorization p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [Nat.mem_primeFactors] at hp
            rw [Finset.mem_support]
            exact Nat.Prime.ne_zero hp.1
          · intro p hp _; exact Nat.zero_le _
      _ = n.factorization.sum (fun _ e => e) := rfl
  omega
