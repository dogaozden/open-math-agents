import OMAReductions.R_Erdos1137_erdos_1137_R2
import Mathlib

open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R2.H1 := by
  intro h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h2 (m + 1)
  refine ⟨N, fun x hx => ?_⟩
  have hR : ((m : ℝ) + 1) * (((range x).sup (fun n ↦ (primeGap n) * (primeGap (n - 1))) : ℕ) : ℝ) ≤
      (((range x).sup primeGap : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hN x hx
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hle : (((range x).sup (fun n ↦ (primeGap n) * (primeGap (n - 1))) : ℕ) : ℝ) /
      (((range x).sup primeGap : ℕ) : ℝ) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm1]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt hle hm
