import OMAReductions.R_Erdos544_erdos_544_parts_ii_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R2.H1 := by
  intro h2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := h2 (m + 1)
  rw [eventually_atTop]
  refine ⟨N, fun k hk => ?_⟩
  have hR : ((m : ℝ) + 1) * |(SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) -
      (SimpleGraph.classicalRamsey 3 k : ℝ)| ≤ (k : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr (hN k hk)
    push_cast at this
    exact this
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc |(SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) - (SimpleGraph.classicalRamsey 3 k : ℝ)|
        = (1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * |(SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) -
          (SimpleGraph.classicalRamsey 3 k : ℝ)|) := by
          rw [← mul_assoc, one_div_mul_cancel hm1.ne', one_mul]
    _ ≤ (1 / ((m : ℝ) + 1)) * (k : ℝ) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ ≤ c * (k : ℝ) := mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg _)
