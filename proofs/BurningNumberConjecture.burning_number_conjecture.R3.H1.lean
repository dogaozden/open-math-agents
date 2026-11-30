import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R3
import Mathlib

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R3.H1 := by
  intro hcore V _ G hG
  have hne : Nonempty V := hG.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  refine le_trans (hcore G hG) ?_
  set n : ℕ := Fintype.card V with hn
  set s : ℕ := Nat.sqrt (n - 1) with hs
  have hss : s * s ≤ n - 1 := Nat.sqrt_le (n - 1)
  have hsn : s * s < n := by omega
  have hsR : ((s : ℝ)) ^ 2 < (n : ℝ) := by
    rw [sq]; exact_mod_cast hsn
  have hlt : (s : ℝ) < Real.sqrt (n : ℝ) :=
    (Real.lt_sqrt (Nat.cast_nonneg _)).mpr hsR
  have : s < ⌈Real.sqrt (n : ℝ)⌉₊ := Nat.lt_ceil.mpr hlt
  omega
