import OMAReductions.R_erdos_576_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_erdos_576_R2.H1 := by
  unfold OMA.R_erdos_576_R2.H1
  rintro ⟨a, b, ha, h⟩
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  refine ⟨1 / (a : ℝ), by positivity, (b : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨h1, h2⟩ := hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hX0 : (0 : ℝ) ≤ (n : ℝ) ^ ((8 : ℝ) / 5) := Real.rpow_nonneg hn0 _
  have e : ((n : ℝ) ^ ((8 : ℝ) / 5)) ^ 5 = (n : ℝ) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    first
      | norm_num
      | (rw [show ((8 : ℝ) / 5 * ((5 : ℕ) : ℝ)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hE0 : (0 : ℝ) ≤ (OMA.S_erdos_576.ex n : ℝ) := Nat.cast_nonneg _
  have h1' : ((n : ℝ) ^ ((8 : ℝ) / 5)) ^ 5 ≤ ((a : ℝ) * (OMA.S_erdos_576.ex n : ℝ)) ^ 5 := by
    rw [e, mul_pow]
    exact_mod_cast h1
  have h2' : (OMA.S_erdos_576.ex n : ℝ) ^ 5 ≤ ((b : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 5)) ^ 5 := by
    rw [mul_pow, e]
    exact_mod_cast h2
  have k1 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1'
  have k2 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2'
  constructor
  · rw [one_div_mul_eq_div, div_le_iff₀ ha0]
    linarith [mul_comm (a : ℝ) (OMA.S_erdos_576.ex n : ℝ)]
  · nlinarith
