import OMAReductions.R_oeis_a214495_R1

-- Credit: @dogaozden

open OMA.S_oeis_a214495 in
theorem OMA.R_oeis_a214495_R1.H1_holds : OMA.R_oeis_a214495_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨31, by norm_num, by norm_num, by norm_num⟩
