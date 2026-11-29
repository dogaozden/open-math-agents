import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2_H2

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2.H2
  intro p e hp hp2 hp4 he
  have hsq : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp4]
  have h1 : p ^ e % 4 = 3 := by
    obtain ⟨k, rfl⟩ := he
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp4] <;> norm_num
  have hne : 1 + p ^ e ≠ 0 := by omega
  have h4 : 2 ^ 2 ∣ 1 + p ^ e := Nat.dvd_of_mod_eq_zero (show (1 + p ^ e) % 4 = 0 by omega)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h4

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2.H2 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2_H2.leaf
