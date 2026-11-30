import OMAReductions.R_Green86_green_86_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Green86_green_86_R2.H1 := by
  intro hcore c hc
  obtain ⟨j, hj0, hjc⟩ : ∃ j : ℕ, 0 < j ∧ (1 : ℝ) / j ≤ c := by
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / c)
    have hj0 : (0 : ℝ) < j := lt_trans (by positivity) hj
    refine ⟨j, by exact_mod_cast hj0, ?_⟩
    rw [div_le_iff₀ hj0]
    rw [div_lt_iff₀ hc] at hj
    linarith
  obtain ⟨n₀, hn₀⟩ := hcore j hj0
  refine ⟨max n₀ 1, fun A hA => ?_⟩
  obtain ⟨θ, hθ⟩ := hn₀ A (le_trans (le_max_left _ _) hA)
  refine ⟨θ, fun t => ?_⟩
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hA
  have hA0 : (0 : ℝ) ≤ (#A : ℝ) := by linarith
  set x := Green86.numInInterval A θ t
  have hx : ((x : ℝ)) ^ j ≤ (#A : ℝ) := by exact_mod_cast hθ t
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  calc (x : ℝ) = ((x : ℝ) ^ j) ^ (1 / (j : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg x) (by omega)]
    _ ≤ (#A : ℝ) ^ (1 / (j : ℝ)) := Real.rpow_le_rpow (by positivity) hx (by positivity)
    _ ≤ (#A : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le hA1 hjc
