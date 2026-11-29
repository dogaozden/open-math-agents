import OMAReductions.R_Erdos700_erdos_700_parts_iii_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos700_erdos_700_parts_iii_R2.H1 := by
  intro hcore A hA
  set k : ℕ := ⌈A⌉₊ with hk
  obtain ⟨C, hb⟩ := hcore k
  have hAk : A ≤ (k : ℝ) := Nat.le_ceil A
  refine ⟨2 ^ k * (C : ℝ) + 1, by positivity, fun n hnp hn1 => ?_⟩
  have hn4 : 4 ≤ n := by
    by_contra h
    interval_cases n <;> norm_num at hnp
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have := Real.exp_one_lt_d9; linarith
  have hlogp : 0 < Real.log (n : ℝ) := by linarith
  set L : ℕ := Nat.log 2 n with hL
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hL1 : 1 ≤ L := by
    by_contra h0
    have : L = 0 := by omega
    rw [this] at hlt; omega
  have hlogn : Real.log n < (L + 1 : ℝ) * Real.log 2 := by
    rw [show ((L + 1 : ℝ)) = ((L + 1 : ℕ) : ℝ) by push_cast; ring, ← Real.log_pow]
    exact Real.log_lt_log hnpos (by exact_mod_cast hlt)
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hle : Real.log n ≤ 2 * (L : ℝ) := by nlinarith
  have hpowA : Real.log n ^ A ≤ Real.log n ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 hAk
  have hpowk : Real.log n ^ (k : ℝ) ≤ 2 ^ k * (L : ℝ) ^ k := by
    rw [Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ hlogp.le hle k
  have hb' : (Erdos700.f n : ℝ) * (L : ℝ) ^ k ≤ (C : ℝ) * n := by exact_mod_cast hb n hnp hn1
  have hF0 : (0 : ℝ) ≤ (Erdos700.f n : ℝ) := Nat.cast_nonneg _
  have hden : 0 < Real.log n ^ A := Real.rpow_pos_of_pos hlogp _
  rw [le_div_iff₀ hden]
  have h1 : (Erdos700.f n : ℝ) * Real.log n ^ A ≤ (Erdos700.f n : ℝ) * (2 ^ k * (L : ℝ) ^ k) :=
    mul_le_mul_of_nonneg_left (hpowA.trans hpowk) hF0
  have h2 : (Erdos700.f n : ℝ) * (2 ^ k * (L : ℝ) ^ k) ≤ 2 ^ k * ((C : ℝ) * n) := by
    have := mul_le_mul_of_nonneg_left hb' (by positivity : (0 : ℝ) ≤ 2 ^ k)
    linarith
  nlinarith
