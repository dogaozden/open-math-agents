import OMAReductions.R_oeis_a060035_R1

-- Credit: @dogaozden

open OMA.S_oeis_a060035 in
theorem OMA.R_oeis_a060035_R1.H1_holds : OMA.R_oeis_a060035_R1.H1 := by
  intro n hn
  interval_cases n <;> decide
