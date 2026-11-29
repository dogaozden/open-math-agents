import OMAReductions.R_oeis_a109095_R1_H2_R1

-- Step oeis-a109095.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a109095.R1.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_oeis_a109095_R1_H2_R1.H1 := by
  intro N a b _ _ _ _ hf hab hp
  obtain ⟨p, pp, hbp, hpN⟩ := hp
  have h1 : p ∣ Nat.factorial N := (Nat.Prime.dvd_factorial pp).mpr hpN
  rw [hf] at h1
  rcases (Nat.Prime.dvd_mul pp).mp h1 with h | h
  · have := (Nat.Prime.dvd_factorial pp).mp h
    omega
  · have := (Nat.Prime.dvd_factorial pp).mp h
    omega
