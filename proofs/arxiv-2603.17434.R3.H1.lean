import OMAReductions.R_arxiv_2603_17434_R3

-- Credit: @dogaozden

theorem OMA.solution : OMA.R_arxiv_2603_17434_R3.H1 := by
  intro p hp
  have hsub : OMA.S_arxiv_2603_17434.setA p ⊆ ({1, p - 1} : Finset ℕ) := by
    intro a ha
    simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
    obtain ⟨⟨h1, h2⟩, hd, -⟩ := ha
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have he : (b + 1) ^ 2 - 1 = b * (b + 2) := by
      have : (b + 1) ^ 2 = b * (b + 2) + 1 := by ring
      omega
    rw [he] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · have hb : b = 0 := Nat.eq_zero_of_dvd_of_lt h (by omega)
      simp [hb]
    · have hle := Nat.le_of_dvd (by omega) h
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right; omega
  calc (OMA.S_arxiv_2603_17434.setA p).card ≤ ({1, p - 1} : Finset ℕ).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two
    _ ≤ 3 := by norm_num
