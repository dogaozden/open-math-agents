import OMAReductions.R_oeis_a083414_R1

-- Credit: @dogaozden

open OMA.S_oeis_a083414 in
theorem OMA.R_oeis_a083414_R1.H1_holds : OMA.R_oeis_a083414_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro h; omega
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨6, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨10, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
  · intro _ k hk1 hk2 hc
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact absurd hc (by norm_num)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hc (by norm_num)
