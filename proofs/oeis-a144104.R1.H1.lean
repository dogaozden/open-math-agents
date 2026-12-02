import OMAReductions.R_oeis_a144104_R1
import Mathlib

open OMA.S_oeis_a144104

theorem OMA.solution : OMA.R_oeis_a144104_R1.H1 := by
  intro hcore n hn
  obtain ⟨hc, h2⟩ := hcore n hn
  refine ⟨?_, h2⟩
  have hR : ((prime (n + 1) : ℕ) : ℝ) ^ n < ((prime n : ℕ) : ℝ) ^ (n + 1) := by exact_mod_cast hc
  have hx0 : (0 : ℝ) ≤ (prime (n + 1) : ℝ) := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ (prime n : ℝ) := Nat.cast_nonneg _
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ea : ((prime (n + 1) : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^ (n * (n + 1)) = (prime (n + 1) : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have eb : ((prime n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ (n * (n + 1)) = (prime n : ℝ) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  apply lt_of_pow_lt_pow_left₀ (n * (n + 1)) (Real.rpow_nonneg hy0 _)
  rw [ea, eb]
  exact hR
