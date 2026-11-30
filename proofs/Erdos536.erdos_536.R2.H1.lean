import OMAReductions.R_Erdos536_erdos_536_R2
import Mathlib

open Finset Nat Filter

theorem OMA.solution : OMA.R_Erdos536_erdos_536_R2.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN⟩ := h (m + 1) (Nat.succ_pos m)
  rw [eventually_atTop]
  refine ⟨N₀, fun N hNN A hA hcard => hN N hNN A hA ?_⟩
  have hk0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hkε : 1 < ((m : ℝ) + 1) * ε := by
    have := (div_lt_iff₀ hk0).mp hm
    linarith
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have h1 : (N : ℝ) ≤ ((m : ℝ) + 1) * ε * N := by nlinarith
  have h2 : ((m : ℝ) + 1) * (ε * N) ≤ ((m : ℝ) + 1) * (A.card : ℝ) :=
    mul_le_mul_of_nonneg_left hcard hk0.le
  have hcast : ((N : ℕ) : ℝ) ≤ (((m + 1) * A.card : ℕ) : ℝ) := by
    push_cast; nlinarith
  exact_mod_cast hcast
