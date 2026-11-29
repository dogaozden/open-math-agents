import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2
-- Credit: @dogaozden
-- H2 := ∀ K z : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧       ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →     S.card ≤ K → z ∈ S → padicValNat 2 n ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2.H2
  intro K z
  refine ⟨0, ?_⟩
  intro n _ _ S _ _ _ _
  exact Nat.zero_le _
