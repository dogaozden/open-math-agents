import OMAReductions.R_Erdos624_erdos_624_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos624_erdos_624_R1.H1 := by
  intro h
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨k, hk⟩ := exists_nat_ge b
  obtain ⟨N₀, hN⟩ := h k
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn0 : N₀ ≤ n := le_of_max_le_left hn
  have hn1 : 0 < n := by have := le_of_max_le_right hn; omega
  have hmem : ∀ m, Erdos624.ExistsEventuallySurjective n m → n * 2 ^ k ≤ 2 ^ m := by
    rintro m ⟨f, hf⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨Y, hY, x, hx⟩ := hN n hn0 m hlt f
    have himg := hf Y hY
    have hxmem : x ∈ Y.powerset.image f := by rw [himg]; exact Finset.mem_univ x
    obtain ⟨A, hA, hfA⟩ := Finset.mem_image.mp hxmem
    exact hx A (Finset.mem_powerset.mp hA) hfA
  have hne : Erdos624.ExistsEventuallySurjective n (n + 1) := by
    refine ⟨fun _ => ⟨0, hn1⟩, fun Y hY => ?_⟩
    exfalso
    have := Finset.card_le_univ Y
    simp only [Fintype.card_fin] at this
    omega
  have hHdef : Erdos624.H n = sInf {m | Erdos624.ExistsEventuallySurjective n m} := by
    unfold Erdos624.H
    rw [if_pos hn1]
  have hH : n * 2 ^ k ≤ 2 ^ Erdos624.H n := by
    have hs := Nat.sInf_mem (s := {m | Erdos624.ExistsEventuallySurjective n m})
      ⟨n + 1, by rw [Set.mem_setOf_eq]; exact hne⟩
    rw [Set.mem_setOf_eq] at hs
    rw [hHdef]
    exact hmem _ hs
  have hR : (n : ℝ) * 2 ^ k ≤ (2 : ℝ) ^ (Erdos624.H n) := by exact_mod_cast hH
  have key : Real.logb 2 n ≤ (Erdos624.H n : ℝ) - k := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast hn1), Real.rpow_sub two_pos,
      Real.rpow_natCast, Real.rpow_natCast, le_div_iff₀ (by positivity)]
    exact hR
  show b ≤ (Erdos624.H n : ℝ) - Real.logb 2 n
  linarith
