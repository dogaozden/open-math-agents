import OMAReductions.R_CramerConjecture_cramer_conjecture_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2.H1 := by
  rintro ⟨C, N, hb⟩
  refine Asymptotics.IsBigO.of_bound (4 * (C : ℝ)) ?_
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  set p : ℕ := Nat.nth Nat.Prime n with hp
  have hpp : p.Prime := Nat.prime_nth_prime n
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  set L : ℕ := Nat.log 2 p with hL
  have hpowL : 2 ^ L ≤ p := Nat.pow_log_le_self 2 hpp.ne_zero
  have hLlog : (L : ℝ) * Real.log 2 ≤ Real.log p := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpowL)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL2 : (L : ℝ) ≤ 2 * Real.log p := by nlinarith
  have hb' : (primeGap n : ℝ) ≤ (C : ℝ) * (L : ℝ) ^ 2 := by exact_mod_cast hb n hn
  have hsq : (L : ℝ) ^ 2 ≤ 4 * Real.log p ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  calc (primeGap n : ℝ) ≤ (C : ℝ) * (L : ℝ) ^ 2 := hb'
    _ ≤ (C : ℝ) * (4 * Real.log p ^ 2) := mul_le_mul_of_nonneg_left hsq hC0
    _ = 4 * (C : ℝ) * Real.log p ^ 2 := by ring
