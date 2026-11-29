import OMAReductions.R_Erdos159_erdos_159_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R3.H1 := by
  rintro ⟨k, C, hk, hb⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), one_div_pos.mpr hkR, (C : ℝ), fun n hn => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  set R : ℝ := ((SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
      (SimpleGraph.completeGraph (Fin n)) : ℕ) : ℝ) with hR
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  set B : ℝ := (C : ℝ) * (n : ℝ) ^ (2 - 1 / (k : ℝ)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hpow : B ^ k = (C : ℝ) ^ k * (n : ℝ) ^ (2 * k - 1 : ℕ) := by
    rw [hB, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 - 1 / (k : ℝ))), ← Real.rpow_mul hn0,
      ← Real.rpow_natCast (n : ℝ)]
    congr 2
    have hk1 : 1 ≤ k := hk
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have hbR : R ^ k ≤ B ^ k := by
    rw [hpow, hR]
    exact_mod_cast hb n hn
  by_contra hlt
  push_neg at hlt
  have := pow_lt_pow_left₀ hlt hB0 (Nat.pos_iff_ne_zero.mp hk)
  linarith
