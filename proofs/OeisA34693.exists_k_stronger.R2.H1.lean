import OMAReductions.R_OeisA34693_exists_k_stronger_R2
import Mathlib

theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R2.H1 := by
  intro hcore n hn
  obtain ⟨k, hk, hp⟩ := hcore n hn
  refine ⟨k, ?_, hp⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : Real.nthRoot 4 (n : ℝ) = (n : ℝ) ^ ((4 : ℝ)⁻¹) := by
    simp [Real.nthRoot]
    rintro ⟨m, hm⟩
    omega
  rw [hx]
  set x := (n : ℝ) ^ ((4 : ℝ)⁻¹) with hxdef
  have hx0 : 0 < x := Real.rpow_pos_of_pos hnR _
  have hx4 : x ^ 4 = n := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
  rcases Nat.lt_or_ge 1 k with h1 | h1
  · have hR : (((k - 1 : ℕ) : ℝ)) ^ 4 < (n : ℝ) ^ 3 := by exact_mod_cast hk
    have hc : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub h1.le]; norm_num
    rw [hc] at hR
    have e : (n : ℝ) ^ 3 = (x ^ 3) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul, hx4]
    rw [e] at hR
    have := lt_of_pow_lt_pow_left₀ 4 (by positivity) hR
    linarith
  · have : (k : ℝ) ≤ 1 := by exact_mod_cast h1
    have : 0 < x ^ 3 := by positivity
    linarith
