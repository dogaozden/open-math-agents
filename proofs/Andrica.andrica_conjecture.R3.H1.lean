import OMAReductions.R_Andrica_andrica_conjecture_R3
import Mathlib

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R3.H1 := by
  intro hcore n
  set a : ℕ := n.nth Nat.Prime with ha
  set b : ℕ := (n + 1).nth Nat.Prime with hb
  have hab : a < b := Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self n)
  have hc := hcore n
  rw [← ha, ← hb] at hc
  have hcast : (((b - a - 1 : ℕ) : ℝ)) = (b : ℝ) - a - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hab.le]; push_cast; ring
  have hcR : ((b : ℝ) - a - 1) ^ 2 < 4 * (a : ℝ) := by
    rw [← hcast]; exact_mod_cast hc
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hsa := Real.sq_sqrt ha0
  have hs0 : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
  have hg0 : (0 : ℝ) ≤ (b : ℝ) - a - 1 := by
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith
  have hg : (b : ℝ) - a - 1 < 2 * Real.sqrt (a : ℝ) := by
    by_contra h
    push_neg at h
    have := mul_le_mul h h (by positivity) hg0
    nlinarith
  have hlt : Real.sqrt (b : ℝ) < 1 + Real.sqrt (a : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith
