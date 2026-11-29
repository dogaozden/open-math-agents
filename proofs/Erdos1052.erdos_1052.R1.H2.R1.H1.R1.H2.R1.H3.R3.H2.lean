import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3
-- Credit: @dogaozden
-- H2 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →     (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →     (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),       n.factorization 5 % (2 * d) ≠ d) →     padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 → padicValNat 2 n % 10 ≠ 5 →     padicValNat 2 n % 14 ≠ 7 →     (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),       padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →     (¬ 8 ∣ n.factorization 5) →     (∀ l ∈ ({11497, 18013, 11071} : Finset ℕ), ¬ l ∣ n.factorization 5) →     padicValNat 2 n ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.H2 := by
  refine ⟨0, ?_⟩
  intro n _ _ _ _ _ _ _ _ _ _ _ _
  exact Nat.zero_le _
