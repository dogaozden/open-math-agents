import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1
import Mathlib

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1.H1 := by
  intro h m hm
  obtain ⟨N, hN⟩ := h (2 * m) (by omega)
  refine ⟨max N 16, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn16 : 16 ≤ n := le_of_max_le_right hn
  have hC := hN n hnN
  have hsub : (n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n) ⊆
      (n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    obtain ⟨hkd, hks, hkσ⟩ := hk
    rw [ArithmeticFunction.sigma_one_apply] at hkσ
    refine ⟨hkd, ?_, hks, hkσ⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [Nat.mem_divisors] at hkd
      obtain ⟨h0, hn0⟩ := hkd
      rw [zero_dvd_iff] at h0
      exact hn0 h0
    by_contra hk2
    push_neg at hk2
    have hk1 : k = 1 := by omega
    subst hk1
    simp at hkσ
    omega
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2lt : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set L := Nat.log 2 n with hLdef
  set L2 := Nat.log 2 L with hL2def
  have hL : 4 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hL2 : 2 ≤ L2 := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hln : 1 < Real.log n := by
    have h1 : Real.log 16 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hlnln : 0 < Real.log (Real.log n) := Real.log_pos hln
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlt2 : L < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  have hA : Real.log n < (2 : ℝ) ^ (L2 + 1) * Real.log 2 := by
    have h1 := Real.log_lt_log (by positivity) (show (n : ℝ) < (2 : ℝ) ^ (L + 1) by exact_mod_cast hlt)
    rw [Real.log_pow] at h1
    have h2 : ((L : ℝ) + 1) ≤ (2 : ℝ) ^ (L2 + 1) := by exact_mod_cast hlt2
    push_cast at h1
    nlinarith
  have hB : Real.log (Real.log n) < (L2 + 1) * Real.log 2 := by
    have h1 := Real.log_lt_log (by linarith) hA
    rw [Real.log_mul (by positivity) hl2.ne', Real.log_pow] at h1
    have : Real.log (Real.log 2) < 0 := Real.log_neg hl2 hl2lt
    push_cast at h1
    linarith
  have hL2R : (2 : ℝ) ≤ L2 := by exact_mod_cast hL2
  have hC2 : Real.log (Real.log n) ≤ 2 * L2 := by nlinarith
  have hcardle : (((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card : ℕ) : ℝ) ≤
      ((n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  set C := (n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n).card
  have hCpow : (C : ℝ) ^ (2 * m * L2) ≤ n := by exact_mod_cast hC
  have hmpos : 0 < m := by omega
  have hCle : (C : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / ((2 * m * L2 : ℕ) : ℝ)) := by
    have := Real.rpow_le_rpow (by positivity) hCpow
      (by positivity : (0 : ℝ) ≤ ((2 * m * L2 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by positivity)] at this
    rwa [one_div]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hexp : (1 : ℝ) / ((2 * m * L2 : ℕ) : ℝ) ≤ 1 / ((m : ℝ) * Real.log (Real.log n)) := by
    apply one_div_le_one_div_of_le (mul_pos (by linarith) hlnln)
    push_cast
    nlinarith
  calc _ ≤ (C : ℝ) := hcardle
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / ((2 * m * L2 : ℕ) : ℝ)) := hCle
    _ ≤ (n : ℝ) ^ (1 / ((m : ℝ) * Real.log (Real.log n))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
