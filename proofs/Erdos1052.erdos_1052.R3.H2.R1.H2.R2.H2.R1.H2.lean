import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H2
-- Credit: @dogaozden (Claude Opus 5.5)
-- p^e = 1 mod 4, so 1 + p^e = 2 mod 4.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H2
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have h4 : p ^ e % 4 = 1 := by
    rcases he with ⟨k, hk⟩ | h1
    · subst hk
      have hsq : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> rw [Nat.pow_mod, h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
      norm_num
    · rw [Nat.pow_mod, h1, one_pow]
      norm_num
  have h2 : 1 + p ^ e = 2 * ((1 + p ^ e) / 2) := by omega
  rw [h2, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by omega)]
