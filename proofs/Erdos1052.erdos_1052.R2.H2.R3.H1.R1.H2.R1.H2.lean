import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.H2 := by
  intro c hc hsq
  refine ⟨0, ?_⟩
  intro a S b u ha hS hsub hprime heq
  apply Finset.sum_nonpos
  intro p hp
  simp only [Finset.mem_filter] at hp
  have hpp : p.Prime := (hprime p hp.1).1
  have hpdvd : ¬ p ∣ 1 + p := by
    intro h
    have h1 : p ∣ (1 + p) - p := Nat.dvd_sub h (dvd_refl p)
    have h2 : (1 + p) - p = 1 := by omega
    rw [h2] at h1
    exact hpp.not_dvd_one h1
  have hle : (S.filter (fun r => r ∣ 1 + p)).card ≤ 1 := by
    have hmem : ∀ r ∈ S.filter (fun r => r ∣ 1 + p), r = p := by
      intro r hr
      simp only [Finset.mem_filter] at hr
      obtain ⟨hrS, hrdvd⟩ := hr
      have hrprime : r.Prime := (hprime r hrS).1
      by_contra hne
      have hrp : r * p ∣ 1 + p := by
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
        · rw [hrprime.coprime_iff_not_dvd]
          intro h
          exact hne (hrprime.dvd_iff_eq hpp.ne_one h)
        · exact hrdvd
        · exact dvd_refl _
      have hlt : 1 + p < r * p := by
        have hr2 : 2 ≤ r := hrprime.two_le
        have hp2 : 2 ≤ p := hpp.two_le
        have hne' : r ≠ p := hne
        -- r ≠ p, both ≥ 2, so r*p ≥ 2*3 = 6, and 1+p < r*p
        nlinarith [hr2, hp2]
      exact absurd (Nat.le_of_dvd (by omega) hrp) (by omega)
    calc (S.filter (fun r => r ∣ 1 + p)).card
        ≤ ({p} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro r hr
          simp only [Finset.mem_singleton]
          exact hmem r hr
      _ = 1 := Finset.card_singleton p
  omega
