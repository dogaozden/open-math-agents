import OMAReductions.R_oeis_a276771_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_oeis_a276771_R1.H1 := by
  intro h2
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hcM : 1 < c * M := by rw [div_lt_iff₀ hc] at hM; linarith
  filter_upwards [h2 M] with n hx
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hx hc.le,
    mul_nonneg (sub_nonneg.mpr hcM.le) (abs_nonneg (((∑ k ∈ Finset.Icc 1 n, OMA.S_oeis_a276771.a k : ℕ) : ℝ) - ((n : ℝ) * Real.log n / 2 - (n : ℝ) / 2)))]
