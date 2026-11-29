import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1

open Erdos1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS
  simp only [Finset.card_eq_zero]
  by_contra hne
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  simp only [Finset.mem_filter] at hp
  obtain ⟨hpf, hp2, hpdvd⟩ := hp
  exact absurd hpdvd (by
    intro h
    have := Nat.prime_of_mem_primeFactors hpf
    exact absurd h (Nat.Prime.not_dvd_one this.ne_one) )
