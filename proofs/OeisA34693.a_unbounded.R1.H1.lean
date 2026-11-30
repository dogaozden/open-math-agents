import OMAReductions.R_OeisA34693_a_unbounded_R1
import Mathlib

open OeisA34693

theorem OMA.solution : OMA.R_OeisA34693_a_unbounded_R1.H1 := by
  rintro hcore ⟨B, hB⟩
  obtain ⟨n, hn16, hC⟩ := hcore ⌈B⌉₊
  have hmem := hB ⟨n, rfl⟩
  simp only at hmem
  set L := Nat.log 2 n with hL
  set LL := Nat.log 2 (L + 1) with hLL
  have hl2 := Real.log_two_lt_d9
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hlog1 : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hln_lt : Real.log n < L + 1 := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have h' : (n : ℝ) < 2 ^ (L + 1) := by exact_mod_cast h
    have := Real.log_lt_log (by linarith) h'
    rw [Real.log_pow] at this
    push_cast at this
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith
  have hlnln_pos : 0 < Real.log (Real.log n) := Real.log_pos hlog1
  have hlnln_lt : Real.log (Real.log n) < LL + 1 := by
    have h1 := Real.log_lt_log (by linarith) hln_lt
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (L + 1)
    have h' : ((L + 1 : ℕ) : ℝ) < 2 ^ (LL + 1) := by exact_mod_cast h
    push_cast at h'
    have := Real.log_lt_log (by positivity) h'
    rw [Real.log_pow] at this
    push_cast at this
    have hLL0 : (0 : ℝ) ≤ LL := Nat.cast_nonneg _
    nlinarith
  set D := Real.log n * Real.log (Real.log n) with hD
  have hD0 : 0 < D := mul_pos (by linarith) hlnln_pos
  have hDP : D < ((L : ℝ) + 1) * ((LL : ℝ) + 1) :=
    mul_lt_mul'' hln_lt hlnln_lt (by linarith) hlnln_pos.le
  have hCR : (⌈B⌉₊ : ℝ) * (((L : ℝ) + 1) * ((LL : ℝ) + 1)) < (a n : ℝ) := by exact_mod_cast hC
  have hmem' : (a n : ℝ) ≤ B * D := by
    rw [div_le_iff₀ hD0] at hmem; linarith
  have hBC : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
  have hP0 : 0 < ((L : ℝ) + 1) * ((LL : ℝ) + 1) := by positivity
  by_cases hB0 : 0 ≤ B
  · have h1 : B * D ≤ B * (((L : ℝ) + 1) * ((LL : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hDP.le hB0
    have h2 : B * (((L : ℝ) + 1) * ((LL : ℝ) + 1)) ≤ (⌈B⌉₊ : ℝ) * (((L : ℝ) + 1) * ((LL : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hBC hP0.le
    linarith
  · push_neg at hB0
    have h1 : B * D < 0 := mul_neg_of_neg_of_pos hB0 hD0
    have h2 : (0 : ℝ) ≤ (⌈B⌉₊ : ℝ) * (((L : ℝ) + 1) * ((LL : ℝ) + 1)) := by positivity
    linarith
