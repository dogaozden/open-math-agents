import OMAReductions.R_Erdos241_erdos_241_R2
import Mathlib

open Filter
open scoped Asymptotics

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R2.H1 := by
  intro hcore
  unfold Asymptotics.IsEquivalent
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  obtain ⟨M, hM⟩ := hcore m
  rw [eventually_atTop]
  refine ⟨M, fun N hN => ?_⟩
  obtain ⟨hlo, hhi⟩ := hM N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hN0 _
  have ht3 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have hF0 : (0 : ℝ) ≤ (Erdos241.f N 3 : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hlo' : ((m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (((m : ℝ) + 1) * Erdos241.f N 3) ^ 3 := by
    rw [mul_pow, mul_pow, ht3]; exact_mod_cast hlo
  have hhi' : (((m : ℝ) + 1) * Erdos241.f N 3) ^ 3 ≤ (((m : ℝ) + 2) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [mul_pow, mul_pow, ht3]; exact_mod_cast hhi
  have A : (m : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ ((m : ℝ) + 1) * Erdos241.f N 3 := by
    by_contra h; push_neg at h
    have := pow_lt_pow_left₀ h (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have B : ((m : ℝ) + 1) * Erdos241.f N 3 ≤ ((m : ℝ) + 2) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    by_contra h; push_neg at h
    have := pow_lt_pow_left₀ h (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hmc : 1 < ((m : ℝ) + 1) * c := by
    have := (div_lt_iff₀ hc).mp hm
    nlinarith
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg ht0, abs_le]
  constructor <;> nlinarith
