import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R3
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H3

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H3
  intro n ha hprod
  have hn : n ≠ 0 := by
    rintro rfl
    simp at ha
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2
  have hn' : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hd2 : 1 + 2 ^ n.factorization 2 ∣
      2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    have e : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
      rw [pow_succ]
      conv_lhs => rw [← hn']
      ring
    rw [← e]
    exact hd
  have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    intro h
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    rw [add_comm] at h
    have := (Nat.dvd_add_right h2p).mp h
    omega
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm
  rw [add_comm]
  first
    | exact hcop.dvd_of_dvd_mul_left hd2
    | exact hcop.dvd_of_dvd_mul_right hd2
    | exact hcop.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd2)
    | exact hcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd2)

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H3 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H3.leaf
