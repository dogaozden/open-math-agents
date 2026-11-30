import OMAReductions.R_Hall_weak_hall_conjecture_R1
import Mathlib

theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R1.H1 := by
  rintro ⟨C, hC, hineq⟩ ε hε
  refine ⟨min C (1 / 2), lt_min hC (by norm_num), ?_⟩
  intro x y hxy
  have h := hineq x y hxy
  push_cast at h ⊢
  have hm0 : (0 : ℝ) ≤ min C (1 / 2) := le_of_lt (lt_min hC (by norm_num))
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact hxy (by simp)
    have hy1 : (1 : ℤ) ≤ y ^ 2 := by
      have h1 := Int.one_le_abs hy
      nlinarith [sq_abs y, abs_nonneg y]
    have hy1' : (1 : ℝ) ≤ (y : ℝ) ^ 2 := by exact_mod_cast hy1
    have hz : (0 : ℝ) ^ (2⁻¹ - ε) ≤ 1 := Real.zero_rpow_le_one _
    have hz0 : (0 : ℝ) ≤ (0 : ℝ) ^ (2⁻¹ - ε) := Real.rpow_nonneg le_rfl _
    simp only [Int.cast_zero, abs_zero, ne_eq] at *
    have habs : (y : ℝ) ^ 2 ≤ |(y : ℝ) ^ 2 - 0 ^ 3| := by
      simp [abs_of_nonneg (sq_nonneg (y : ℝ))]
    have hmin : min C (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
    calc min C (1 / 2) * (0 : ℝ) ^ (2⁻¹ - ε) ≤ (1 / 2) * 1 :=
          mul_le_mul hmin hz hz0 (by norm_num)
      _ < 1 := by norm_num
      _ ≤ (y : ℝ) ^ 2 := hy1'
      _ ≤ _ := habs
  · have hA1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      have := Int.one_le_abs hx
      exact_mod_cast this
    refine lt_of_le_of_lt ?_ h
    apply mul_le_mul (min_le_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)) (Real.rpow_nonneg (abs_nonneg _) _)
      hC.le
