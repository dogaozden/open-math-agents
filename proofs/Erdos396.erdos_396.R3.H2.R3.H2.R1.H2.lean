import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1

open Nat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1.H2 := by
  intro k
  refine ⟨k + 1, Nat.lt_succ_self k, ?_⟩
  intro p hp
  have h1 : ∀ i ∈ Finset.range (k + 1), padicValNat p (k + 1 - i) = 0 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have hpos : 0 < k + 1 - i := by omega
    have hlt : k + 1 - i ≤ k := by omega
    by_cases h : p ∣ (k + 1 - i)
    · have hp2 : 2 ≤ p := hp.two_le
      have hle : p ≤ k + 1 - i := Nat.le_of_dvd hpos h
      omega
    · exact padicValNat.eq_zero_of_not_dvd h
  have h2 : ∑ i ∈ Finset.range (k + 1), padicValNat p (k + 1 - i) = 0 := by
    apply Finset.sum_eq_zero
    exact h1
  rw [h2]
  exact Nat.zero_le _
