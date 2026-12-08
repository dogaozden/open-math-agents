import OMAReductions.R_oeis_a339247_R1

-- Credit: @dogaozden

set_option maxRecDepth 200000 in
open OMA.S_oeis_a339247 in
theorem OMA.R_oeis_a339247_R1.H1_holds : OMA.R_oeis_a339247_R1.H1 := by
  intro q hq
  interval_cases q
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨11, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro _; exact ⟨549755813881, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨53, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨17, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨41, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨37, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨16349, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨89, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨977, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨197, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨193, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨181, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨173, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨937, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨929, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨149, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨137, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨389, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨1913, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨881, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨877, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨353, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨857, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨3917, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨317, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨821, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨3889, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨809, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨293, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨797, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨257, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨761, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨3821, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨65257, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _; exact ⟨3797, by norm_num, by unfold inv; norm_num [Nat.ofDigits]⟩
  · intro h; exact absurd h (by norm_num)
