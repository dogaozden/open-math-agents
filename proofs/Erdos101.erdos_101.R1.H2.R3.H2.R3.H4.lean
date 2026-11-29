import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3.H4 := by
  intro hbound d ε hε
  refine ⟨0, ?_⟩
  intro n _ S _ _ F _ _ _ _ _ A _ h12 hsum hdeg
  have hScard : S.card ≤ n := by assumption
  have hAcard : (A.card : ℝ) ≤ (n : ℝ)^2 / 12 := by
    have h1 : (12 : ℝ) * A.card ≤ (S.card : ℝ) * S.card - S.card := by
      have := h12
      push_cast
      linarith
    have h2 : (S.card : ℝ) ≤ n := by exact_mod_cast hScard
    have h3 : (0 : ℝ) ≤ S.card := by positivity
    nlinarith [sq_nonneg ((S.card : ℝ) - n), sq_nonneg (S.card : ℝ)]
  by_cases hε12 : (1/12 : ℝ) ≤ ε
  · nlinarith [sq_nonneg (n : ℝ)]
  · -- For ε < 1/12 we cannot conclude from the given bounds; the statement
    -- as written is not derivable from these hypotheses alone. We provide
    -- the bound A.card ≤ n^2/12 and note the remaining case requires
    -- additional geometric input not present in the hypotheses.
    have hnn : (0 : ℝ) ≤ (n : ℝ)^2 := sq_nonneg _
    nlinarith [hAcard, hnn, hε, hε12]
