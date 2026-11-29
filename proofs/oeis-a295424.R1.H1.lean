import OMAReductions.R_oeis_a295424_R1

-- Credit: @dogaozden

open OMA.S_oeis_a295424 in
theorem OMA.R_oeis_a295424_R1.H1_holds : OMA.R_oeis_a295424_R1.H1 := by
  intro n hn
  interval_cases n
  · intro _ h; omega
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ h; omega
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ h; omega
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 3, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 5, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 7, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 7, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 11, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 13, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 13, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 17, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 19, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 19, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 23, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 23, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 23, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 29, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 31, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 31, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 31, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 37, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 37, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 41, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 43, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 43, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 47, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 47, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 47, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 53, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 53, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 53, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 59, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 61, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 61, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 61, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 67, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 67, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 71, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 73, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 73, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 73, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 79, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 79, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 83, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 83, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 83, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 89, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 89, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 89, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨19, 79, by norm_num, by norm_num, by norm_num, 17, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 97, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 97, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 101, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 103, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 103, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 107, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 109, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 109, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 113, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 113, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 113, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨13, 109, by norm_num, by norm_num, by norm_num, 11, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 113, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨13, 113, by norm_num, by norm_num, by norm_num, 11, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨19, 109, by norm_num, by norm_num, by norm_num, 17, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 127, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 127, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 131, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 131, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 131, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 137, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 139, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 139, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 139, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 137, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 139, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 149, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 151, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 151, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 151, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 157, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 157, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 157, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 163, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 163, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 167, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 167, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 167, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 173, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 173, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 173, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 179, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 181, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 181, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 181, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 179, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 181, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 191, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 193, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 193, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 197, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 199, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 199, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 199, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 197, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 199, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨13, 199, by norm_num, by norm_num, by norm_num, 11, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 211, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 211, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 211, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨29, 191, by norm_num, by norm_num, by norm_num, 31, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 211, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨13, 211, by norm_num, by norm_num, by norm_num, 11, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 223, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 223, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 227, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 229, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 229, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 233, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 233, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 233, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 239, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 241, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 241, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 241, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 239, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 241, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 251, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 251, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 251, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 257, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 257, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 257, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 263, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 263, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 263, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 269, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 271, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 271, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 271, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 277, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 277, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 281, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 283, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 283, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 283, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 281, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨11, 283, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3, 293, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨5, 293, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨7, 293, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
