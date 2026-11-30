import OMAReductions.R_Erdos572_erdos_572_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R2.H1 := by
  intro hcore k hk
  obtain ⟨C, N, hC, hb⟩ := hcore k hk
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨1 / (C : ℝ), by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hE0 : (0 : ℝ) ≤ (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ) :=
    Nat.cast_nonneg _
  have e : ((1 / (C : ℝ)) * (n : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = (n : ℝ) ^ (k + 1) / (C : ℝ) ^ k := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 + 1 / (k : ℝ))), ← Real.rpow_mul hn0]
    have h1 : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; try ring
    rw [h1, Real.rpow_natCast, div_pow, one_pow]
    ring
  have hb' : (n : ℝ) ^ (k + 1) ≤ (C : ℝ) ^ k *
      (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ) ^ k := by
    exact_mod_cast hb n hn
  by_contra hlt
  push_neg at hlt
  have h2 := pow_lt_pow_left₀ hlt hE0 (by omega : k ≠ 0)
  rw [e, lt_div_iff₀ (by positivity)] at h2
  nlinarith [h2, hb']
