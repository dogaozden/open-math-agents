import OMAReductions.R_Erdos367_erdos_367_parts_i_R3
import Mathlib

open Asymptotics Filter

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R3.H1 := by
  intro h2 k hk
  set Pf : ℕ → ℕ := fun n => ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m with hPf
  show ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ᶠ n in atTop, ((Pf n : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)
  refine ⟨fun n => max 0 (Real.log (Pf n : ℝ) / Real.log n - 2), ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, Asymptotics.isLittleO_one_iff,
      Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₀, hN⟩ := h2 k hk j
    refine ⟨max N₀ 2, fun n hn => ?_⟩
    have h1 : 1 ≤ Pf n := (hN n (le_of_max_le_left hn)).1
    have h2' : Pf n ^ (j + 1) ≤ n ^ (2 * (j + 1) + 1) := (hN n (le_of_max_le_left hn)).2
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hP : (0 : ℝ) < (Pf n : ℝ) := by exact_mod_cast h1
    have a : (Pf n : ℝ) ^ (j + 1) ≤ (n : ℝ) ^ (2 * (j + 1) + 1) := by exact_mod_cast h2'
    have b := Real.log_le_log (by positivity) a
    rw [Real.log_pow, Real.log_pow] at b
    push_cast at b
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have key : ((j : ℝ) + 1) * ((2 + 1 / ((j : ℝ) + 1)) * Real.log n) =
        (2 * ((j : ℝ) + 1) + 1) * Real.log n := by
      rw [← mul_assoc, mul_add, mul_one_div_cancel hj1.ne']
      ring
    have hlp : Real.log (Pf n : ℝ) ≤ (2 + 1 / ((j : ℝ) + 1)) * Real.log n := by
      refine le_of_mul_le_mul_left ?_ hj1
      rw [key]
      linarith
    have hdiv : Real.log (Pf n : ℝ) / Real.log n - 2 ≤ 1 / ((j : ℝ) + 1) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hln]
      linarith
    have h0 : 0 ≤ max 0 (Real.log (Pf n : ℝ) / Real.log n - 2) := le_max_left _ _
    have hle : max 0 (Real.log (Pf n : ℝ) / Real.log n - 2) ≤ 1 / ((j : ℝ) + 1) :=
      max_le (by positivity) hdiv
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  · rw [eventually_atTop]
    obtain ⟨N₀, hN⟩ := h2 k hk 0
    refine ⟨max N₀ 2, fun n hn => ?_⟩
    have h1 : 1 ≤ Pf n := (hN n (le_of_max_le_left hn)).1
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hP : (0 : ℝ) < (Pf n : ℝ) := by exact_mod_cast h1
    have hid : (n : ℝ) ^ (Real.log (Pf n : ℝ) / Real.log n) = (Pf n : ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hln.ne', Real.exp_log hP]
    show (Pf n : ℝ) ≤ (n : ℝ) ^ (2 + max 0 (Real.log (Pf n : ℝ) / Real.log n - 2))
    conv_lhs => rw [← hid]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have := le_max_right 0 (Real.log (Pf n : ℝ) / Real.log n - 2)
    linarith
