import OMAReductions.R_Erdos564_erdos_564_R3
import Mathlib

open Filter Combinatorics

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R3.H1 := by
  rintro ⟨c, hc, N, hN⟩
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨1 / (2 * (c : ℝ)), one_div_pos.mpr (by linarith), ?_⟩
  rw [eventually_atTop]
  refine ⟨max N c, fun n hn => ?_⟩
  have hNn : N ≤ n := le_trans (le_max_left _ _) hn
  have hcn : c ≤ n := le_trans (le_max_right _ _) hn
  have key := hN n hNn
  set q := n / c with hq
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff hc).mpr hcn
  have hlt : n < q * c + c := by rw [hq]; exact Nat.lt_div_mul_add hc
  have hcq : c ≤ q * c := Nat.le_mul_of_pos_left c hq1
  have hnat : n ≤ 2 * (q * c) := by omega
  have hreal : (n : ℝ) ≤ 2 * ((q : ℝ) * c) := by exact_mod_cast hnat
  have hdiv : 1 / (2 * (c : ℝ)) * n ≤ (q : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    linarith
  have e1 : (2 : ℝ) ^ (2 : ℝ) ^ (q : ℝ) = ((2 ^ 2 ^ q : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have h2 : ((2 : ℝ) ^ q) = ((2 ^ q : ℕ) : ℝ) := by push_cast; ring
    rw [h2, Real.rpow_natCast]
    push_cast; ring
  calc (2 : ℝ) ^ (2 : ℝ) ^ (1 / (2 * (c : ℝ)) * n) ≤ (2 : ℝ) ^ (2 : ℝ) ^ (q : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
    _ = ((2 ^ 2 ^ q : ℕ) : ℝ) := e1
    _ ≤ (hypergraphRamsey 3 n : ℝ) := by exact_mod_cast key
