import OMAReductions.R_Erdos82_erdos_82_R2
import Mathlib

open SimpleGraph Filter

theorem OMA.solution : OMA.R_Erdos82_erdos_82_R2.H1 := by
  intro h2
  rw [tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h2 ⌈b⌉₊
  rw [eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hR : (⌈b⌉₊ : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤ (Erdos82.F n : ℝ) := by
    exact_mod_cast hN n hnN
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : Real.log (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := by
    have hp : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
    have := Real.log_lt_log (by positivity) hp
    rw [Real.log_pow] at this
    push_cast at this
    have hL0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by positivity
    nlinarith
  have hb : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  have hc0 : (0 : ℝ) ≤ (⌈b⌉₊ : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hlogpos]
  have : (⌈b⌉₊ : ℝ) * Real.log n ≤ (⌈b⌉₊ : ℝ) * ((Nat.log 2 n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hlt.le hc0
  nlinarith
