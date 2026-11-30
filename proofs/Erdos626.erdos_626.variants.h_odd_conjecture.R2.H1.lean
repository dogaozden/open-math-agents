import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2.H1 := by
  intro h2 m hm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h2 m hm (K + 1) (Nat.succ_pos K)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  obtain ⟨hlo, hhi⟩ := hN n hnN
  have hh : 0 < Erdos626.h m n := by
    rcases Nat.eq_zero_or_pos (Erdos626.h m n) with h0 | h0
    · exfalso
      rw [h0, zero_pow (by positivity : (K + 1) * (m + 1) ≠ 0), zero_mul] at hlo
      have : 0 < n ^ (2 * (K + 1)) := pow_pos (by omega) _
      omega
    · exact h0
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh0 : (0 : ℝ) < (Erdos626.h m n : ℝ) := by exact_mod_cast hh
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have e1 : (n : ℝ) ^ (2 * (K + 1)) ≤
      (Erdos626.h m n : ℝ) ^ ((K + 1) * (m + 1)) * (n : ℝ) ^ (m + 1) := by exact_mod_cast hlo
  have e2 : (Erdos626.h m n : ℝ) ^ ((K + 1) * (m + 1)) ≤ (n : ℝ) ^ (2 * (K + 1) + (m + 1)) := by
    exact_mod_cast hhi
  have l1 := Real.log_le_log (pow_pos hn0 _) e1
  rw [Real.log_mul (pow_pos hh0 _).ne' (pow_pos hn0 _).ne', Real.log_pow, Real.log_pow,
    Real.log_pow] at l1
  have l2 := Real.log_le_log (pow_pos hh0 _) e2
  rw [Real.log_pow, Real.log_pow] at l2
  push_cast at l1 l2
  set L := Real.log (n : ℝ) with hLdef
  set t := Real.log (Erdos626.h m n : ℝ) / L with htdef
  have hth : Real.log (Erdos626.h m n : ℝ) = t * L := (div_mul_cancel₀ _ hL.ne').symm
  rw [hth] at l1 l2
  set a : ℝ := (m : ℝ) + 1 with ha
  set kk : ℝ := (K : ℝ) + 1 with hkk
  have ha0 : 0 < a := by positivity
  have hk0 : 0 < kk := by positivity
  have hlow : (2 * kk) * L ≤ (kk * a * t + a) * L := by linarith
  have hup : (kk * a * t) * L ≤ (2 * kk + a) * L := by linarith
  have hlow' := le_of_mul_le_mul_right hlow hL
  have hup' := le_of_mul_le_mul_right hup hL
  have b1 : 2 / a - 1 / kk ≤ t := by
    rw [div_sub_div _ _ ha0.ne' hk0.ne', div_le_iff₀ (by positivity)]
    linarith
  have b2 : t ≤ 2 / a + 1 / kk := by
    rw [div_add_div _ _ ha0.ne' hk0.ne', le_div_iff₀ (by positivity)]
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hK' : 1 / kk < ε := by rw [hkk]; exact hK
  constructor <;> linarith
