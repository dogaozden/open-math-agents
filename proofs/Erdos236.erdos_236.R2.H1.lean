import OMAReductions.R_Erdos236_erdos_236_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R2.H1 := by
  intro h2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := h2 (2 * (m + 1))
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hR : (2 * ((m : ℝ) + 1)) * (Erdos236.f n : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast hN n hnN
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2pos : 0 < Real.log 2 := by linarith
  have hL : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have := Real.natLog_le_logb n 2
    push_cast at this
    rw [Real.logb, le_div_iff₀ hl2pos] at this
    exact this
  have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hm2 := mul_le_mul_of_nonneg_left hl2.le hL0
  have hL2 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogn0]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hf : ((m : ℝ) + 1) * (Erdos236.f n : ℝ) ≤ Real.log n := by linarith
  calc (Erdos236.f n : ℝ) = (1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * (Erdos236.f n : ℝ)) := by
        rw [← mul_assoc, one_div_mul_cancel hm1.ne', one_mul]
    _ ≤ (1 / ((m : ℝ) + 1)) * Real.log n := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ c * Real.log n := mul_le_mul_of_nonneg_right hm.le hlogn0
