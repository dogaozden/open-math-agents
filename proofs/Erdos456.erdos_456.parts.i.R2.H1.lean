import OMAReductions.R_Erdos456_erdos_456_parts_i_R2
import Mathlib

open Nat Filter
open scoped Topology Asymptotics Classical

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_i_R2.H1 := by
  intro h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN⟩ := h2 (k + 1)
  refine ⟨max N₀ 1, fun N hN1 => ?_⟩
  have hc : count (fun n ↦ Erdos456.m n < Erdos456.p n) N ≤ N := Nat.count_le _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hR : ((k : ℝ) + 1) * (N : ℝ) ≤
      ((k : ℝ) + 1) * (count (fun n ↦ Erdos456.m n < Erdos456.p n) N : ℝ) + (N : ℝ) := by
    exact_mod_cast hN N (le_of_max_le_left hN1)
  have hcR : (count (fun n ↦ Erdos456.m n < Erdos456.p n) N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hc
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one hNpos]; exact hcR)]
  have hle : 1 - (count (fun n ↦ Erdos456.m n < Erdos456.p n) N : ℝ) / (N : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
    rw [one_sub_div hNpos.ne', div_le_div_iff₀ hNpos (by positivity)]
    linarith
  linarith
