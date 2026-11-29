import OMAReductions.R_Erdos32_erdos_32_variants_log_bound_R1
import Mathlib

open Filter Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos32_erdos_32_variants_log_bound_R1.H1 := by
  rintro ⟨A, C, N₀, hC, hcomp, hcard⟩
  refine ⟨A, ?_, ?_⟩
  · unfold Erdos32.IsAdditiveComplementToPrimes
    rw [eventually_atTop]
    exact ⟨N₀, hcomp⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C / Real.log 2, ?_⟩
    rw [eventually_atTop]
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN0 := le_trans (le_max_left _ _) hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogN]
    have h1 : (((Finset.Icc 1 N).filter (fun a => a ∈ A)).card : ℝ) ≤ C * (Nat.log 2 N : ℝ) := by
      exact_mod_cast hcard N hN0
    have h2 : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
      have := Real.natLog_le_logb N 2
      simpa [Real.logb] using this
    have hC0 : (0:ℝ) ≤ C := Nat.cast_nonneg _
    calc _ ≤ C * (Nat.log 2 N : ℝ) := h1
      _ ≤ C * (Real.log N / Real.log 2) := by gcongr
      _ = C / Real.log 2 * Real.log N := by ring
