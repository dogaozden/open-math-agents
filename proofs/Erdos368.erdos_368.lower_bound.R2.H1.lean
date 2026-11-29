import OMAReductions.R_Erdos368_erdos_368_lower_bound_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos368_erdos_368_lower_bound_R2.H1 := by
  rintro ⟨C, hC, hb⟩
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨1 / (4 * (C : ℝ)), by positivity, fun n hn => ?_⟩
  have hF0 : (0 : ℝ) ≤ (Erdos368.F n : ℝ) := Nat.cast_nonneg _
  rcases Nat.eq_or_lt_of_le hn with h1 | h2
  · subst h1; simp
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hnp : (0 : ℝ) < n := by linarith
  set L : ℕ := Nat.log 2 n with hL
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hL1 : 1 ≤ L := by
    by_contra h0
    have : L = 0 := by omega
    rw [this] at hlt; omega
  have hlogn : Real.log n < (L + 1 : ℝ) * Real.log 2 := by
    rw [show ((L + 1 : ℝ)) = ((L + 1 : ℕ) : ℝ) by push_cast; ring, ← Real.log_pow]
    exact Real.log_lt_log hnp (by exact_mod_cast hlt)
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hle : Real.log n ≤ 2 * (L : ℝ) := by nlinarith
  have hsq : Real.log n ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by nlinarith
  have hb' : (L : ℝ) ^ 2 ≤ (C : ℝ) * (Erdos368.F n : ℝ) := by exact_mod_cast hb n hn
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith
